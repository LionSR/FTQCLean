/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.BareExtraction.NestedRead

/-! # Exact output law of two successive levels of destructive Steane readout

The sums below marginalize the quantum measurement records of a fixed fault
history. The seven lower blocks emit conditionally normalized raw records for
each bit of the outer codeword. No independence of the physical faults enters
the calculation. -/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.PauliHistory
open Steane713.Syndrome.Extraction

namespace Steane713.Syndrome.BareRead.Nested

open Steane713.Ancilla.Preparation.Nested (Words)

private theorem sum_fibers {X Y : Type*} [Fintype X] [Fintype Y]
    (key : X → Y) (w : X → Y → ℝ) (off : ∀ x y, y ≠ key x → w x y = 0)
    (unit : ∀ y, ∑ x, w x y = 1) (f : Y → ℝ) :
    ∑ x, w x (key x) * f (key x) = ∑ y, f y := by
  classical
  have row (x : X) : w x (key x) * f (key x) = ∑ y, w x y * f y := by
    rw [sum_eq_single (key x)]
    · intro y _ ne
      simp [off x y ne]
    · simp
  simp_rw [row]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [← sum_mul, unit, one_mul]

private noncomputable def weight (P : Pauli Wire) (m : Word) (b : F2) : ℝ :=
  Complex.normSq (bitKet b (m - P.x))

private theorem weight_off (P : Pauli Wire) (m : Word) (b : F2)
    (ne : b ≠ parity (m - P.x)) : weight P m b = 0 := by
  simp [weight, show bitKet b (m - P.x) = 0 from by_contra fun nz => ne (bitKet_support nz).symm]

private theorem weight_sum (P : Pauli Wire) (b : F2) : ∑ m, weight P m b = 1 := by
  rw [← Equiv.sum_comp (Equiv.addRight P.x) (fun m => weight P m b)]
  simpa only [weight, Equiv.coe_addRight, add_sub_cancel_right, vecNormSq] using bitKet_mass b

theorem sum_inner (a : Axis) (v : Seed) (f : Word → ℝ) :
    ∑ m, Complex.normSq (factor a v m) * f (word a v m) = ∑ u, f u := by
  let w (m : Words) (u : Word) := ∏ j, weight (inner a v j) (m j) (u j)
  have off (m : Words) (u : Word) (ne : u ≠ word a v m) : w m u = 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ j) (weight_off _ _ _ hj)
  have total (u : Word) : ∑ m, w m u = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun (j : Wire) (m : Word) => weight (inner a v j) m (u j))]
    simp [weight_sum]
  have same (m : Words) : Complex.normSq (factor a v m) = w m (word a v m) := by
    simp [w, weight, factor, word, rawAmp, Complex.normSq_mul]
  simp only [same]
  exact sum_fibers (word a v) w off total f

/-- Exact two-level simulation before averaging any original seed weights.
The continuation can use the final logical report and arbitrary live systems. -/
theorem adaptive_read {R : Type*} (a : Axis) (v : Seed) (z : R → F2 → ℂ)
    (K : F2 → (R → ℂ) →ₗ[ℂ] ℂ) :
    ∑ m, Complex.normSq (K (display m) (branch a v m z)) =
      ∑ b, Complex.normSq (K (b + reported (flips a v)) (slice a z b)) := by
  let f (b : F2) := Complex.normSq (K (b + reported (flips a v)) (slice a z b))
  let g (u : Word) := Complex.normSq (bitKet (parity u) u) * f (parity u)
  have term (m : Words) : Complex.normSq (K (display m) (branch a v m z)) =
      Complex.normSq (factor a v m) * g (word a v m) := by
    rw [branch_eq, map_smul, smul_eq_mul, Complex.normSq_mul, Complex.normSq_mul, mul_assoc]
    by_cases live : factor a v m * bitKet (parity (word a v m)) (word a v m) ≠ 0
    · rw [display_eq a v m live]
    · rcases mul_eq_zero.mp (not_ne_iff.mp live) with h | h <;> simp [g,h]
  simp only [term, sum_inner]
  apply sum_fibers parity (fun u b => Complex.normSq (bitKet b u)) _ bitKet_mass f
  intro u b ne
  simp [show bitKet b u = 0 from by_contra fun nz => ne (bitKet_support nz).symm]

/-- The law is summed over the same classical seed, including when labels on
different inner blocks are correlated. -/
theorem mixture {I R : Type*} [Fintype I] (w : I → ℝ) (a : Axis) (v : I → Seed)
    (z : R → F2 → ℂ) (K : I → F2 → (R → ℂ) →ₗ[ℂ] ℂ) :
    (∑ i, w i * ∑ m, Complex.normSq (K i (display m) (branch a (v i) m z))) =
      ∑ i, w i * ∑ b, Complex.normSq (K i (b + reported (flips a (v i))) (slice a z b)) := by
  simp only [adaptive_read]

/-- The decoded bit distribution after tracing out a finite reference. -/
theorem output {R : Type*} [Fintype R] (a : Axis) (v : Seed) (z : R → F2 → ℂ) (o : F2) :
    (∑ t, ∑ m, if display m = o then Complex.normSq (branch a v m z t) else 0) =
      ∑ t, Complex.normSq (slice a z (o - reported (flips a v)) t) := by
  apply sum_congr rfl
  intro t _
  let K (b : F2) : (R → ℂ) →ₗ[ℂ] ℂ := if b = o then LinearMap.proj t else 0
  have eval (b : F2) (k : R → ℂ) :
      Complex.normSq (K b k) = if b = o then Complex.normSq (k t) else 0 := by
    by_cases eq : b = o <;> simp [K, eq]
  have law := adaptive_read a v z K
  simp only [eval] at law
  rw [law, sum_eq_single (o - reported (flips a v))]
  · simp
  · intro b _ ne
    rw [ite_eq_right (fun h => ne (eq_sub_iff_add_eq.mpr h))]
  · simp

end Steane713.Syndrome.BareRead.Nested
