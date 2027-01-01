/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Compact

/-!
# One private measurement record per reserved tree

At fixed physical faults the private draws of disjoint trees form
a product. Reveal one component at a T load. The continuation only
requests later components, so replacing the revealed component by
a fresh draw leaves the result unchanged. This is an identity of
finite sums, including all erasures and corrupted acceptances.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Draw

variable {I A : Type} [Fintype I] [DecidableEq I]

/-- Reveal a component of a product of private instruments without
changing the distribution of the other components. -/
theorem refresh (S : I → Draw A) (c : I) (f : (I → A) → ℝ) :
    (all S).expect f = (S c).expect fun a =>
      (all S).expect fun x => f (Function.update x c a) := by
  let Z := (S c).Tape × (∀ i, (S i).Tape)
  let swap : Z → Z := fun z => (z.2 c, Function.update z.2 c z.1)
  have inv : Function.Involutive swap := by
    rintro ⟨a, t⟩
    simp [swap]
  let e : Z ≃ Z := ⟨swap, swap, inv, inv⟩
  let term := fun z : Z =>
    (S c).weight z.1 * ((∏ i, (S i).weight (z.2 i)) * f (fun i => (S i).value (z.2 i)))
  have first : (all S).expect f = ∑ z : Z, term z := by
    rw [Fintype.sum_prod_type]
    simp only [term, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul]
    rfl
  rw [first, ← e.sum_comp, Fintype.sum_prod_type, expect]
  refine sum_congr rfl fun a _ => ?_
  rw [expect, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  change (S c).weight (t c) * ((∏ i, (S i).weight (Function.update t c a i)) *
      f (fun i => (S i).value (Function.update t c a i))) =
    (S c).weight a * ((∏ i, (S i).weight (t i)) *
      f (Function.update (fun i => (S i).value (t i)) c ((S c).value a)))
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  · rw [← mul_prod_erase _ _ (mem_univ c), ← mul_prod_erase univ
      (fun i => (S i).weight (t i)) (mem_univ c), Function.update_self, mul_left_comm]
    congr 2
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  · apply congrArg f
    funext i
    by_cases h : i = c
    · subst i; simp
    · simp [Function.update_of_ne h]

theorem at_point (x : A) (f : A → ℝ) : (point x).expect f = f x := by
  change (∑ _ : Unit, 1 * f x) = f x
  simp

end Draw

namespace Sweep.Latency.Concurrent

variable {K m n W o k t : ℕ} {Y : Type} [DecidableEq Y]

/-- Evaluate the same register program using the given private
outcomes. No further randomness is drawn by a T request. -/
noncomputable def known (D : Rows m) (v : ℕ → Patch m) : Rows m :=
  fun i => ⟨(D i).device, Draw.point (v i)⟩

theorem protect_known (D : Rows m) (v : ℕ → Patch m) (hn : 0 < n)
    (o j w : ℕ) (C : Vector n m → ℝ) :
    protect (known D v) hn o j w C = protect D hn o j w C := by
  induction w generalizing o j with
  | zero => funext ψ; rw [protect, protect]
  | succ w ih =>
    funext ψ
    rw [protect, protect, ih]
    rfl

theorem known_short (D : Rows m) (v : ℕ → Patch m) (hn : 0 < n)
    (W b : ℕ) (C : ℕ → F2 → Vector n m → ℝ) (ψ : Vector n m)
    (a : Act (n + 1)) (free : Device.Clifford a) :
    execute (known D v) hn W b C ψ a = (a.actual (D b).device.plain).eval (C (b + 1)) ψ := by
  cases a with
  | gate | merge => rfl
  | read i dst =>
    cases dst with
    | zero | plus | y => rfl
    | t => exact (free rfl).elim

theorem known_load (D : Rows m) (v : ℕ → Patch m) (hn : 0 < n)
    (W b : ℕ) (C : ℕ → F2 → Vector n m → ℝ) (ψ : Vector n m)
    (i : Fin (n + 1)) :
    execute (known D v) hn W b C ψ (.read i .t) =
      let t := b + W * width n
      byTick D hn W b (fun φ =>
        ((Act.read i .t).actual ((D t).device.site (v t))).eval (C (t + 1)) φ) ψ := by
  simp only [execute, protect_known]
  simp only [protect_ticks, known, Draw.at_point]

/-- Only the rows beyond the next possible load constrain the private
table. Earlier trees may already have been used. -/
def Future (n W k o : ℕ) (read : (Fin (8 * k) → Patch m) → ℕ → Patch m) : Prop :=
  ∀ x (i : Fin (steps n W k)), o + block n W ≤ i.val + 1 → read x i.val = x (group i)

theorem Future.after_load {read : (Fin (8 * k) → Patch m) → ℕ → Patch m}
    (h : Future n W k o read) (a : Patch m) (j : Fin (steps n W k))
    (hj : o + block n W = j.val + 1) :
    Future n W k (j.val + 1) (fun x => read (Function.update x (group j) a)) := by
  intro x i hi
  have ne : group i ≠ group j := by
    have gap : j.val + block n W ≤ i.val := by omega
    have lt : (group j).val < (group i).val := by
      refine lt_of_lt_of_le ?_ (Nat.div_le_div_right gap)
      rw [Nat.add_div_right _ (block_pos _ _)]
      exact Nat.lt_succ_self _
    exact fun e => lt.ne (congrArg Fin.val e.symm)
  exact (h (Function.update x (group j) a) i (by omega)).trans (Function.update_of_ne ne _ _)

/-- The full adaptive law is unchanged if a single private record
is drawn per physical block. The proof works at every physical seed. -/
theorem Executes.shared {D : Rows (K + 1)} {hn : 0 < n}
    {P : Controller (n + 1) 1 Y t} {U : Vector n (K + 1) → Y → ℝ}
    (e : Executes hn K W (steps n W k) D P o U)
    (S : Fin (8 * k) → Draw (Patch (K + 1)))
    (eq : ∀ i : Fin (steps n W k), (D i.val).supply = S (group i))
    (read : (Fin (8 * k) → Patch (K + 1)) → ℕ → Patch (K + 1))
    (fresh : Future n W k o read) (ψ : Vector n (K + 1)) (y : Y) :
    (Draw.all S).expect (fun x => run (known D (read x)) hn W P o ψ y) = U ψ y := by
  induction e generalizing read ψ with
  | out z fit => simp only [run, Draw.expect_const]
  | @ordinary d o c a free next U fit tail ih =>
    simp only [run, protect_known, known_short _ _ _ _ _ _ _ _ free]
    rw [overlap]
    apply congrArg (fun C => protect D hn o 0 (width n) C ψ)
    funext φ
    rw [Draw.expect_instrument]
    congr 1
    funext b χ
    exact ih b read (fun x i hi => fresh x i (by omega)) χ
  | @load d o c i next U fit ready tail ih =>
    let j : Fin (steps n W k) := ⟨o + width n + W * width n, fit⟩
    have pos : o + block n W = j.val + 1 := by unfold block pairs; dsimp [j]; omega
    simp only [run, protect_known, known_load]
    rw [overlap]
    apply congrArg (fun C => protect D hn o 0 (width n) C ψ)
    funext φ
    rw [Draw.refresh S (group j), show (D (o + width n + W * width n)).supply =
      S (group j) from eq j]
    apply congrArg (Draw.expect (S (group j)))
    funext a
    have here (x : Fin (8 * k) → Patch (K + 1)) :
        read (Function.update x (group j) a) (o + width n + W * width n) = a :=
      (fresh _ j pos.le).trans (Function.update_self _ _ _)
    simp only [here, ← protect_ticks]
    rw [overlap]
    apply congrArg (fun C => protect D hn (o + width n) (width n) (W * width n) C φ)
    funext χ
    rw [Draw.expect_instrument]
    congr 1
    funext b ξ
    exact ih b _ (fresh.after_load a j pos) ξ

end Sweep.Latency.Concurrent

end LatticeSurgery.Seam.Parallel.Register.Factory
