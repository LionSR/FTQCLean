/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Bell
import FTQCLean.FT.Threshold.Fibonacci.FixedPoint

/-!
# The value of a word from one qubit and the subblocks beside it

A codeword of the concatenated four-qubit code of value `u` satisfies `u = c₀ + ∑ u_i`, where `c₀`
is its first bit and `u_i`, for `i < j`, are the values of the subblocks of level `i` beside the
path to the first bit. So the value is found from one bit and the decoded subblocks
(`BiasedDirect.pathV`), and the first bit may be joined with a bare qubit: this is the decoder that
teleports an encoded half of a Bell pair to a bare qubit. Its errors are an error of the first bit,
an error of a block on the path, and an error of one of the decoded subblocks
(`BiasedDirect.pathV_vec_add`). The last two have the weights `BiasedDirect.sideN_test` and
`BiasedDirect.pathTop_test`.

## Main definitions

* `BiasedDirect.prt`, `BiasedDirect.org`: the subblock beside the path, and the first qubit.
* `BiasedDirect.sideV`, `BiasedDirect.pathV`: the decoded values of the subblocks beside the path,
  and the value of the word.
* `BiasedDirect.sideN`, `BiasedDirect.pathTop`: the errors.

## Main statements

* `BiasedDirect.pathV_vec_add`: the value of a codeword with errors.
* `BiasedDirect.sideN_test`, `BiasedDirect.pathTop_test`: the weights of the errors.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V (injection by teleportation); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (draft of 31 March 2026), Sections 13.4 and 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open FibonacciScheme

/-! ### The decoder -/

/-- The subblock whose value, together with that of the first subblock, gives the logical value in
the picture `m`. -/
def prt (m : Bool) : Fin 4 := if m then 1 else 2

/-- **The first qubit** of a block. -/
def org : ∀ {j : ℕ}, Addr j
  | 0 => ()
  | _ + 1 => Addr.cons 0 org

/-- **The decoded values of the subblocks beside the path** to the first qubit. -/
def sideV (m : Bool) : ∀ {j : ℕ}, (Addr j → Bool) → Bool
  | 0, _ => 0
  | _ + 1, c => sideV m (fun a => c (Addr.cons 0 a)) + (dec m fun a => c (Addr.cons (prt m) a)).2

/-- **The value of a word from its first bit** and the subblocks beside the path to it. -/
def pathV (m : Bool) {j : ℕ} (c : Addr j → Bool) : Bool := c org + sideV m c

/-- The errors of the decoded subblocks beside the path. -/
def sideN (m : Bool) : ∀ {j : ℕ}, Noise j → Bool
  | 0, _ => 0
  | _ + 1, n => sideN m (n.sub 0) + (decN m (n.sub (prt m))).2

/-- The errors of the blocks on the path, including the first qubit. -/
def pathTop : ∀ {j : ℕ}, Noise j → Bool
  | 0, n => n.top
  | _ + 1, n => pathTop (n.sub 0) + n.top

theorem pathTop_add : ∀ {j : ℕ} (n n' : Noise j), pathTop (n + n') = pathTop n + pathTop n'
  | 0, n, n' => Noise.top_add n n'
  | _ + 1, n, n' => by
    simp only [pathTop, Noise.sub_add, Noise.top_add, pathTop_add]
    ring

theorem pathTop_leafN : ∀ {j : ℕ} (v : Addr j → Bool), pathTop (leafN v) = v org
  | 0, _ => rfl
  | _ + 1, v => (add_zero _).trans (pathTop_leafN fun a => v (Addr.cons 0 a))

theorem sideV_zero (m : Bool) (c : Addr 0 → Bool) : sideV m c = 0 := rfl

theorem pathV_succ (m : Bool) {j : ℕ} (c : Addr (j + 1) → Bool) : pathV m c =
    pathV m (fun a => c (Addr.cons 0 a)) + (dec m fun a => c (Addr.cons (prt m) a)).2 :=
  (add_assoc _ _ _).symm

/-- **The leading digit of an address**: the first digit that is not zero, and zero for the first
qubit. -/
def lead : ∀ {j : ℕ}, Addr j → Fin 4
  | 0, _ => 0
  | _ + 1, a => if a.fst = 0 then lead a.snd else a.fst

theorem prt_ne_zero : ∀ m, prt m ≠ 0 := by decide

theorem lead_cons_zero {j : ℕ} (a : Addr j) : lead (Addr.cons 0 a) = lead a := ite_eq_left rfl

theorem lead_cons {j : ℕ} {k : Fin 4} (hk : k ≠ 0) (a : Addr j) : lead (Addr.cons k a) = k :=
  ite_eq_right hk

theorem lead_org : ∀ {j : ℕ}, lead (org : Addr j) = 0
  | 0 => rfl
  | _ + 1 => (lead_cons_zero _).trans lead_org

theorem eq_org_of_lead : ∀ {j : ℕ} {a : Addr j}, lead a = 0 → a = org
  | 0, _, _ => rfl
  | j + 1, a, h => by
    rw [lead] at h
    split_ifs at h with h0
    · exact (Addr.cons_eta a).symm.trans (congrArg₂ (fun k b => Addr.cons k b) h0
        (eq_org_of_lead h))
    · exact absurd h h0

/-- **The subblocks beside the path** are those of the addresses with the leading digit
`BiasedDirect.prt`. -/
theorem sideV_congr (m : Bool) : ∀ {j : ℕ} {c c' : Addr j → Bool},
    (∀ a, lead a = prt m → c a = c' a) → sideV m c = sideV m c'
  | 0, _, _, _ => rfl
  | j + 1, c, c', h => by
    have h1 : sideV m (fun a => c (Addr.cons 0 a)) = sideV m fun a => c' (Addr.cons 0 a) :=
      sideV_congr m fun a ha => h _ ((lead_cons_zero a).trans ha)
    have h2 : (fun a => c (Addr.cons (prt m) a)) = fun a => c' (Addr.cons (prt m) a) :=
      funext fun a => h _ (lead_cons (prt_ne_zero m) a)
    rw [sideV, sideV, h1, h2]

theorem pathV_congr (m : Bool) {j : ℕ} {c c' : Addr j → Bool}
    (h : ∀ a, lead a = 0 ∨ lead a = prt m → c a = c' a) : pathV m c = pathV m c' :=
  congrArg₂ (· + ·) (h _ (Or.inl lead_org)) (sideV_congr m fun a ha => h a (Or.inr ha))

/-- **The errors of the decoded subblocks** see single-qubit errors only beside the path. -/
theorem sideN_congr (m : Bool) : ∀ {j : ℕ} (n : Noise j) {v v' : Addr j → Bool},
    (∀ a, lead a = prt m → v a = v' a) → sideN m (n + leafN v) = sideN m (n + leafN v')
  | 0, _, _, _, _ => rfl
  | j + 1, n, v, v', h => by
    have h1 : sideN m (n.sub 0 + leafN fun a => v (Addr.cons 0 a)) =
        sideN m (n.sub 0 + leafN fun a => v' (Addr.cons 0 a)) :=
      sideN_congr m _ fun a ha => h _ ((lead_cons_zero a).trans ha)
    have h2 : (fun a => v (Addr.cons (prt m) a)) = fun a => v' (Addr.cons (prt m) a) :=
      funext fun a => h _ (lead_cons (prt_ne_zero m) a)
    change sideN m (n.sub 0 + leafN fun a => v (Addr.cons 0 a)) +
        (decN m (n.sub (prt m) + leafN fun a => v (Addr.cons (prt m) a))).2 =
      sideN m (n.sub 0 + leafN fun a => v' (Addr.cons 0 a)) +
        (decN m (n.sub (prt m) + leafN fun a => v' (Addr.cons (prt m) a))).2
    rw [h1, h2]

/-- **The value of a codeword with errors**, from its first bit and the subblocks beside it. -/
theorem pathV_vec_add (m : Bool) : ∀ {j : ℕ} (n : Noise j) {c : Addr j → Bool} {u : Bool},
    IsCw m c u → pathV m (fun a => vec m n a + c a) = pathTop n + sideN m n + u
  | 0, n, c, u, h => by
    have h : c () = u := h
    change n.top + c () + 0 = n.top + 0 + u
    rw [h, add_zero, add_zero]
  | j + 1, n, c, u, ⟨y, hy, hu, h⟩ => by
    have h0 : ∀ k, IsCw m (fun a => n.top * lv m k * lvec m a + c (Addr.cons k a))
        (n.top * lv m k + y k) := fun k => (isCw_mul_lvec m (n.top * lv m k)).add (h k)
    have h1 : ∀ k, (fun a => vec m n (Addr.cons k a) + c (Addr.cons k a)) = fun a =>
        vec m (n.sub k) a + (n.top * lv m k * lvec m a + c (Addr.cons k a)) := fun k => by
      funext a
      simp only [vec, lvec, Addr.fst_cons, Addr.snd_cons]
      ring
    rw [pathV_succ, h1, h1, pathV_vec_add m _ (h0 0), dec_vec_add m _ (h0 (prt m)), ← hu, pathTop,
      sideN, lg]
    change _ = _ + (y 0 + y (prt m))
    have h2 : lv m 0 = 1 := by cases m <;> decide
    have h3 : lv m (prt m) = 0 := by cases m <;> decide
    rw [h2, h3]
    simp only [mul_one, mul_zero, zero_add]
    ring

theorem pathV_of_carries {m : Bool} {j : ℕ} {w : Addr j → Bool} {n : Noise j} {u : Bool}
    (h : Carries m w n u) : pathV m w = pathTop n + sideN m n + u := by
  obtain ⟨c, hc, h1⟩ := h
  rw [← pathV_vec_add m n hc]
  exact congrArg _ (funext h1)

/-! ### The weights of the errors -/

/-- The weight of an error of the decoded subblocks beside the path. -/
def sideW {R : Type*} [CommSemiring R] (y : ℕ → R) : ℕ → R
  | 0 => 0
  | j + 1 => sideW y j + ((decW y j).2.1 + (decW y j).2.2)

/-- An event of one subblock. -/
theorem test1_sub {j : ℕ} (y : ℕ → ℝ≥0∞) {E : Set (Noise j)} {v : ℝ≥0∞} (k : Fin 4)
    (h : Test1 y E v) : Test1 y {n : Noise (j + 1) | n.sub k ∈ E} v := by
  have h1 := test1_node y (E := fun k' => if k' = k then E else Set.univ)
    (v := fun k' => if k' = k then v else 1) fun k' => by
      split_ifs
      · exact h
      · exact test1_univ y
  refine h1.mono (fun n hn k' => ?_) (le_of_eq (by simp))
  split_ifs with hk
  · rw [hk]
    exact hn
  · exact Set.mem_univ _

theorem bool_or_of_add {a b : Bool} (h : a + b = true) : a = true ∨ b = true := by
  revert a b
  decide

/-- **The weight of an error of the decoded subblocks.** -/
theorem sideN_test (m : Bool) (y : ℕ → ℝ≥0∞) : ∀ j : ℕ,
    Test1 y {n : Noise j | sideN m n = true} (sideW y j)
  | 0 => Dom.empty.mono (fun _ hn => Bool.false_ne_true hn) le_rfl
  | j + 1 => by
    have h1 : Test1 y {n : Noise j | (decN m n).2 = true} ((decW y j).2.1 + (decW y j).2.2) :=
      ((decN_test m y j).2.1.union (decN_test m y j).2.2).mono (fun n hn => by
        cases hf : (decN m n).1
        · exact Or.inr ⟨hf, hn⟩
        · exact Or.inl ⟨hf, hn⟩) le_rfl
    exact ((test1_sub y 0 (sideN_test m y j)).union (test1_sub y (prt m) h1)).mono
      (fun n hn => bool_or_of_add hn) le_rfl

/-- **The weight of an error of the blocks on the path.** -/
theorem pathTop_test (y : ℕ → ℝ≥0∞) : ∀ j : ℕ,
    Test1 y {n : Noise j | pathTop n = true} (∑ l ∈ range (j + 1), y l)
  | 0 => (test1_top y).mono (fun _ hn => hn) (by simp)
  | j + 1 => by
    rw [sum_range_succ]
    exact ((test1_sub y 0 (pathTop_test y j)).union (test1_top y)).mono
      (fun n hn => bool_or_of_add hn) le_rfl

/-! ### Fixed-point numbers -/

/-- The weight of the decoded subblocks, rounded up. -/
def sideUp (y : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sideUp y j + ((decUp y j).2.1 + (decUp y j).2.2)

theorem sideW_le_sideUp {y : ℕ → ℝ≥0∞} {a : ℕ → ℕ} : ∀ {j : ℕ}, (∀ i < j, y i ≤ up (a i)) →
    sideW y j ≤ up (sideUp a j)
  | 0, _ => zero_le
  | j + 1, h => by
    have h1 := decW_le_decUp (y := y) (a := a) (j := j) fun i hi => h i (Nat.lt_succ_of_le hi)
    rw [sideW, sideUp, up_add, up_add]
    exact add_le_add (sideW_le_sideUp fun i hi => h i (Nat.lt_succ_of_lt hi))
      (add_le_add h1.2.1 h1.2.2)

theorem up_sum (s : Finset ℕ) (a : ℕ → ℕ) : up (∑ i ∈ s, a i) = ∑ i ∈ s, up (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact up_zero
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, up_add, ih]

end BiasedDirect
