/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Counting self-avoiding walks on a lattice by a certified transfer matrix

The generic form of `FTQCLean.ForMathlib.Combinatorics.Walks.SelfAvoidingWords`: a walk is a word
over `k` steps `step : Fin k → G` in an abelian group `G`. It is *self-avoiding* if no nonempty
consecutive piece of the word has zero displacement.

A walk of length `m - 1 + n` is cut into its first `m - 1` steps (a *state*) and `n` more steps.
Each further step only has to keep the last `m` steps self-avoiding, so the number of
continuations is at most a sum over the states, weighted by the powers of a finite transfer
matrix. A positive vector `v` with `b · ∑_{s → t} v t ≤ a · v s` for every state `s` (a
certificate for the spectral radius `≤ a / b`) bounds the count by `#states · vmax / vmin ·
(a / b) ^ n`.

## Main definitions

* `LatWalk.disp`, `LatWalk.SA`: displacement and self-avoidance of a word.

## Main statements

* `LatWalk.card_SA_le_of_cert`: the count of self-avoiding words from a certificate.
-/

open Finset

namespace LatWalk

variable {k : ℕ} {G : Type*} [AddCommGroup G] (step : Fin k → G)

/-- The displacement of a word. -/
def disp (w : List (Fin k)) : G := (w.map step).sum

@[simp] theorem disp_nil : disp step [] = 0 := rfl

theorem disp_append (u v : List (Fin k)) : disp step (u ++ v) = disp step u + disp step v := by
  simp [disp]

theorem disp_cons (d : Fin k) (u : List (Fin k)) : disp step (d :: u) = step d + disp step u := by
  simp [disp]

/-- A word is self-avoiding if no nonempty infix has zero displacement. -/
def SA (w : List (Fin k)) : Prop := ∀ v, v <:+: w → v ≠ [] → disp step v ≠ 0

variable {step} in
theorem SA.infix {v w : List (Fin k)} (h : SA step w) (hv : v <:+: w) : SA step v :=
  fun u hu => h u (hu.trans hv)

variable [DecidableEq G]

/-- The computable test: every nonempty prefix of every suffix has nonzero displacement. -/
def saB (w : List (Fin k)) : Bool :=
  w.tails.all fun t => t.inits.all fun i => i.isEmpty || decide (disp step i ≠ 0)

theorem saB_iff (w : List (Fin k)) : saB step w = true ↔ SA step w := by
  simp only [saB, List.all_eq_true, List.mem_tails, List.mem_inits, Bool.or_eq_true,
    List.isEmpty_iff, decide_eq_true_eq, SA]
  constructor
  · intro h v hv hne
    obtain ⟨t, ht1, ht2⟩ := List.infix_iff_prefix_suffix.1 hv
    exact (h t ht2 v ht1).resolve_left hne
  · intro h t ht i hi
    by_cases hne : i = []
    · exact Or.inl hne
    · exact Or.inr (h i (hi.isInfix.trans ht.isInfix) hne)

instance : DecidablePred (SA step) := fun w => decidable_of_iff _ (saB_iff step w)

variable {step}

/-- The words of length `n`. -/
def words : ℕ → Finset (List (Fin k))
  | 0 => {[]}
  | n + 1 => (univ ×ˢ words n).image fun p => p.1 :: p.2

theorem mem_words {n : ℕ} {w : List (Fin k)} : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [words, mem_image, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨d, u, hu, rfl⟩
      simp [ih.1 hu]
    · intro hw
      match w, hw with
      | d :: u, hw => exact ⟨d, u, ih.2 (by simpa using hw), rfl⟩

variable (step) in
/-- The continuations of `n` steps from the state `s`: each step keeps the window of the state
and the new step self-avoiding. -/
def acc : List (Fin k) → ℕ → Finset (List (Fin k))
  | _, 0 => {[]}
  | s, n + 1 => univ.biUnion fun d =>
      if SA step (s ++ [d]) then (acc (s ++ [d]).tail n).image (d :: ·) else ∅

theorem mem_acc_of_SA {n : ℕ} {s u : List (Fin k)} (hs : s ≠ []) (hu : u.length = n)
    (h : SA step (s ++ u)) : u ∈ acc step s n := by
  induction n generalizing s u with
  | zero =>
    rw [List.length_eq_zero_iff] at hu
    subst hu
    simp [acc]
  | succ n ih =>
    match u, hu with
    | d :: u, hu =>
      simp only [acc, mem_biUnion, mem_univ, true_and]
      have h1 : SA step (s ++ [d]) := h.infix (by
        rw [show s ++ d :: u = (s ++ [d]) ++ u by simp]
        exact List.prefix_append _ _ |>.isInfix)
      refine ⟨d, ?_⟩
      simp only [h1, ite_true]
      obtain ⟨a, s', rfl⟩ := List.exists_cons_of_ne_nil hs
      refine mem_image.2 ⟨u, ih (by simp) (by simpa using hu) (h.infix ?_), rfl⟩
      refine ⟨[a], [], ?_⟩
      simp

/-- **Transfer bound.** If `v` is a weight on words with `vmin ≤ v s` on the states `S`, and
`b ∑_{d} [SA step (s ++ [d])] v (tail (s ++ [d])) ≤ a · v s` for every state, where the states are
closed under the transition, then every state has at most `(a / b) ^ n · v s / vmin`
continuations of length `n`. -/
theorem card_acc_le {S : Finset (List (Fin k))} {v : List (Fin k) → ℕ} {a b vmin : ℕ}
    (hb : 0 < b) (hvmin : 0 < vmin) (hmin : ∀ s ∈ S, vmin ≤ v s)
    (hclosed : ∀ s ∈ S, ∀ d, SA step (s ++ [d]) → (s ++ [d]).tail ∈ S)
    (hcert : ∀ s ∈ S, b * ∑ d : Fin k, (if SA step (s ++ [d]) then v (s ++ [d]).tail else 0) ≤
      a * v s) (n : ℕ) :
    ∀ s ∈ S, (#(acc step s n) : ℝ) * vmin ≤ ((a : ℝ) / b) ^ n * v s := by
  induction n with
  | zero =>
    intro s hs
    simp only [acc, card_singleton, Nat.cast_one, one_mul, pow_zero]
    exact_mod_cast hmin s hs
  | succ n ih =>
    intro s hs
    have hcard : (#(acc step s (n + 1)) : ℝ) ≤
        ∑ d : Fin k, if SA step (s ++ [d]) then (#(acc step (s ++ [d]).tail n) : ℝ) else 0 := by
      simp only [acc]
      refine (Nat.cast_le.2 card_biUnion_le).trans ?_
      push_cast
      refine sum_le_sum fun d _ => ?_
      split_ifs
      · exact_mod_cast card_image_le
      · simp
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hc := hcert s hs
    have hc' : (b : ℝ) * ∑ d : Fin k, (if SA step (s ++ [d]) then (v (s ++ [d]).tail : ℝ) else 0) ≤
        a * v s := by
      have : ((b * ∑ d : Fin k, (if SA step (s ++ [d]) then v (s ++ [d]).tail else 0) : ℕ) : ℝ) ≤
          ((a * v s : ℕ) : ℝ) := by exact_mod_cast hc
      push_cast at this
      simpa [Nat.cast_ite] using this
    calc (#(acc step s (n + 1)) : ℝ) * vmin
        ≤ ∑ d : Fin k,
            (if SA step (s ++ [d]) then (#(acc step (s ++ [d]).tail n) : ℝ) * vmin else 0) := by
          refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
          rw [sum_mul]
          refine sum_congr rfl fun d _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ d : Fin k,
            (if SA step (s ++ [d]) then ((a : ℝ) / b) ^ n * v (s ++ [d]).tail else 0) := by
          refine sum_le_sum fun d _ => ?_
          split_ifs with h
          · exact ih _ (hclosed s hs d h)
          · exact le_rfl
      _ = ((a : ℝ) / b) ^ n *
            ∑ d : Fin k, (if SA step (s ++ [d]) then (v (s ++ [d]).tail : ℝ) else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun d _ => ?_
          split_ifs <;> simp
      _ ≤ ((a : ℝ) / b) ^ n * (a / b * v s) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_mul_eq_mul_div, le_div_iff₀ hb', mul_comm]
          exact hc'
      _ = ((a : ℝ) / b) ^ (n + 1) * v s := by ring

/-- Every self-avoiding word of length `k + n` is a state followed by a continuation. -/
theorem card_SA_le_sum' {S : Finset (List (Fin k))} {j : ℕ} (hk : 1 ≤ j)
    (hS : ∀ w, w.length = j → SA step w → w ∈ S) (n : ℕ) :
    #((words (j + n)).filter (SA step)) ≤ ∑ s ∈ S, #(acc step s n) := by
  refine (card_le_card (t := S.biUnion fun s => (acc step s n).image (s ++ ·)) ?_).trans
    (card_biUnion_le.trans (sum_le_sum fun s _ => card_image_le))
  intro w hw
  rw [mem_filter, mem_words] at hw
  rw [mem_biUnion]
  have htk : (w.take j).length = j := by rw [List.length_take]; omega
  refine ⟨w.take j, hS _ htk (hw.2.infix (List.take_prefix _ _).isInfix), mem_image.2
    ⟨w.drop j, mem_acc_of_SA ?_ (by rw [List.length_drop]; omega) ?_, List.take_append_drop _ _⟩⟩
  · intro h; rw [h] at htk; simp at htk; omega
  · rw [List.take_append_drop]; exact hw.2

/-- **The count of self-avoiding words from a transfer-matrix certificate.** -/
theorem card_SA_le_of_cert {S : Finset (List (Fin k))} {v : List (Fin k) → ℕ}
    {j a b vmin vmax : ℕ} (hk : 1 ≤ j) (hb : 0 < b) (hvmin : 0 < vmin)
    (hS : ∀ w, w.length = j → SA step w → w ∈ S)
    (hmin : ∀ s ∈ S, vmin ≤ v s) (hmax : ∀ s ∈ S, v s ≤ vmax)
    (hclosed : ∀ s ∈ S, ∀ d, SA step (s ++ [d]) → (s ++ [d]).tail ∈ S)
    (hcert : ∀ s ∈ S, b * ∑ d : Fin k, (if SA step (s ++ [d]) then v (s ++ [d]).tail else 0) ≤
      a * v s) (n : ℕ) :
    (#((words (j + n)).filter (SA step)) : ℝ) ≤ #S * vmax / vmin * ((a : ℝ) / b) ^ n := by
  have hv : (0 : ℝ) < vmin := by exact_mod_cast hvmin
  refine (Nat.cast_le.2 (card_SA_le_sum' hk hS n)).trans ?_
  push_cast
  rw [mul_div_assoc, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun s hs => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  calc (#(acc step s n) : ℝ) * vmin ≤ ((a : ℝ) / b) ^ n * v s :=
        card_acc_le hb hvmin hmin hclosed hcert n s hs
    _ ≤ ((a : ℝ) / b) ^ n * vmax := by
        refine mul_le_mul_of_nonneg_left (by exact_mod_cast hmax s hs) (by positivity)
    _ = vmax * ((a : ℝ) / b) ^ n := by ring

end LatWalk
