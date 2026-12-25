/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicFactories

/-!
# Leading-order output errors of the Bravyi–Haah codes

Bravyi and Haah's distillation subroutine measures the stabilizers of the code of a triorthogonal
matrix on `n` noisy magic states with independent `Z` errors of rate `p`, and accepts on the
trivial syndrome. They state that the acceptance probability is `1 − n p + O(p²)` and that each
output is wrong, given acceptance, with probability `(1 + 3k) p² + O(p³)` for their family
`[[3k + 8, k, 2]]`; Litinski quotes `7 p²` for 14-to-2 and `22 p²` for 20-to-4 as the probability
that some output fails.

The library's exact sums over fault paths (`CSSCode.acceptProb`, `CSSCode.logicalZErrProb`) are
expanded here to leading order with explicit remainders, for an arbitrary CSS code: an event on
fault paths that only occurs for at least two faults has probability `N₂ p² + O(p³)`, with `N₂`
the number of weight-two fault paths in the event, and the acceptance probability is
`1 − n p + O(p²)` once every single fault is detected. The leading coefficients of the
Bravyi–Haah codes `bravyiHaah 1` (14-to-2) and `bravyiHaah 2` (20-to-4) are then finite counts,
checked by `decide`: `7` and `22` for "some output fails", and `1 + 3k` (`7` and `13`) for each
single output.

Source: S. Bravyi, J. Haah, *Magic state distillation with low overhead*, PRA 86 (2012) 052329,
arXiv:1209.2426v1, §4 (the distillation subroutine, `P_s = 1 − (8 + 3k)p + O(p²)` and
`q_a = (1 + 3k)p² + O(p³)`); D. Litinski, *A Game of Surface Codes*, arXiv:1808.02892v3, §3.2
(`7p²` for 14-to-2, `22p²` for 20-to-4).

**Local fix (Litinski §3.2, 20-to-4 output error):** Litinski treats `22 p²` as `5.5 p²` per
magic state. `22 p²` is the probability that some output fails
(`bravyiHaah_two_logicalZErrProb_expansion`); the marginal error of each output is
`13 p² = (1 + 3k) p²` (`bravyiHaah_two_outputErrProb_expansion`), and `5.5 = 22/4` is neither.
See `docs/paper-gaps/litinski19_twenty_to_four_output_error.tex`.

## Main definitions

* `CSSCode.outputErrProb C f p`: the probability that the syndrome is trivial and the `Z` error
  anticommutes with the logical `X(f)`, so that the output read by `f` is wrong.

## Main statements

* `CSSCode.abs_sum_faultWeight_sub_le`: an event of fault paths of weight at least two has
  probability `N₂ p² + O(p³)`, with an explicit remainder.
* `CSSCode.abs_acceptProb_sub_le`: `P_s = 1 − n p + O(p²)` when single faults are detected.
* `CSSCode.abs_logicalZErrProb_sub_le`, `CSSCode.abs_outputErrProb_sub_le`: the total and
  per-output undetected error, to order `p²`.
* `CSSCode.abs_div_acceptProb_sub_le`: the same for the errors conditioned on acceptance.
* `bravyiHaah_abs_acceptProb_sub_le`: `P_s = 1 − (6m + 8) p + O(p²)` for every member
  `[[6m + 8, 2m, 2]]` of the family (BH §4: `1 − (8 + 3k)p`).
* `bravyiHaah_one_logicalZErrProb_expansion`, `bravyiHaah_two_logicalZErrProb_expansion`:
  `7 p² + O(p³)` and `22 p² + O(p³)`.
* `bravyiHaah_one_outputErrProb_expansion`, `bravyiHaah_two_outputErrProb_expansion`: each
  output has error `7 p² + O(p³)` and `13 p² + O(p³)`, that is `(1 + 3k) p²`.
* `bravyiHaah_one_postSelected_expansion`, `bravyiHaah_two_postSelected_expansion`,
  `bravyiHaah_two_postSelected_output_expansion`: `7 p²`, `22 p²` and `13 p²` (per output)
  `+ O(p³)` after post-selection.
* `CSSCode.abs_logicalZErrProb_sub_le_pow`, `CSSCode.abs_div_acceptProb_sub_le_pow`: the same
  expansions to any order `d`, for a code of `Z`-distance at least `d`.
* `bravyiHaah_card_logical`, `bravyiHaah_card_output`: for every `k = 2m ≥ 2`, the code has
  `3k(k − 1)/2 + 4` undetected weight-two logical errors, and each output is flipped by `3k + 1`
  of them (`Finset.two_mul_card_pairs` counts unordered pairs by ordered ones).
* `bravyiHaah_logicalZErrProb_expansion`, `bravyiHaah_outputErrProb_expansion`,
  `bravyiHaah_postSelected_expansion`, `bravyiHaah_postSelected_output_expansion`: the
  corresponding `p²` expansions for every member of the family, before and after
  post-selection.
-/

open Finset Matrix

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Fault paths of one weight -/

theorem faultWeight_const (p : ℝ) (Φ : Finset ι) :
    faultWeight (fun _ => p) Φ = p ^ #Φ * (1 - p) ^ (Fintype.card ι - #Φ) := by
  rw [faultWeight, prod_const, prod_const, card_compl]

theorem faultWeight_const_le_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Φ : Finset ι) :
    faultWeight (fun _ => p) Φ ≤ p ^ #Φ := by
  rw [faultWeight_const]
  exact mul_le_of_le_one_right (pow_nonneg hp0 _) (pow_le_one₀ (by linarith) (by linarith))

/-- Bernoulli's inequality and its second-order converse: `0 ≤ (1 − p)^n − (1 − n p) ≤ n² p²`
for `0 ≤ p ≤ 1`. -/
theorem one_sub_pow_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ (1 - p) ^ n - (1 - n * p) ∧ (1 - p) ^ n - (1 - n * p) ≤ (n : ℝ) ^ 2 * p ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    have hrec : (1 - p) ^ (n + 1) - (1 - ((n + 1 : ℕ) : ℝ) * p) =
        (1 - p) * ((1 - p) ^ n - (1 - n * p)) + n * p ^ 2 := by
      push_cast; ring
    rw [hrec]
    have hq : 0 ≤ 1 - p := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor
    · positivity
    · have : (1 - p) * ((1 - p) ^ n - (1 - n * p)) ≤ (n : ℝ) ^ 2 * p ^ 2 :=
        (mul_le_of_le_one_left h0 (by linarith)).trans h1
      push_cast
      nlinarith [sq_nonneg p]

/-- **Leading-order probability of an event of at least two faults.** If every fault path in
`S` has at least two faults, then under independent faults of rate `p`,
`|P(S) − N₂ p²| ≤ (n N₂ + |S|) p³`, where `N₂` is the number of fault paths in `S` with exactly
two faults (Bravyi–Haah, arXiv:1209.2426v1, §4, the expansions in `p`). -/
theorem abs_sum_faultWeight_sub_le (S : Finset (Finset ι)) (hS : ∀ Φ ∈ S, 2 ≤ #Φ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |∑ Φ ∈ S, faultWeight (fun _ => p) Φ - #(S.filter fun Φ => #Φ = 2) * p ^ 2| ≤
      (Fintype.card ι * #(S.filter fun Φ => #Φ = 2) + #S) * p ^ 3 := by
  set n := Fintype.card ι
  set N := #(S.filter fun Φ => #Φ = 2)
  rw [← sum_filter_add_sum_filter_not S (fun Φ => #Φ = 2)]
  have h2 : ∑ Φ ∈ S.filter (fun Φ => #Φ = 2), faultWeight (fun _ => p) Φ =
      N * (p ^ 2 * (1 - p) ^ (n - 2)) := by
    rw [sum_congr rfl fun Φ hΦ => by rw [faultWeight_const, (mem_filter.1 hΦ).2], sum_const,
      nsmul_eq_mul]
  have hrest : ∑ Φ ∈ S.filter (fun Φ => ¬ #Φ = 2), faultWeight (fun _ => p) Φ ≤ #S * p ^ 3 := by
    calc ∑ Φ ∈ S.filter (fun Φ => ¬ #Φ = 2), faultWeight (fun _ => p) Φ
        ≤ ∑ _Φ ∈ S.filter (fun Φ => ¬ #Φ = 2), p ^ 3 := by
          refine sum_le_sum fun Φ hΦ => ?_
          obtain ⟨hmem, hne⟩ := mem_filter.1 hΦ
          refine (faultWeight_const_le_pow hp0 hp1 Φ).trans ?_
          exact pow_le_pow_of_le_one hp0 hp1 (by have := hS Φ hmem; omega)
      _ = #(S.filter fun Φ => ¬ #Φ = 2) * p ^ 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ #S * p ^ 3 := by
          gcongr
          exact filter_subset _ _
  have hrest0 : 0 ≤ ∑ Φ ∈ S.filter (fun Φ => ¬ #Φ = 2), faultWeight (fun _ => p) Φ :=
    sum_nonneg fun Φ _ => faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ
  obtain ⟨hb0, hb1⟩ := one_sub_pow_bounds hp0 hp1 (n - 2)
  have hq : (1 - p) ^ (n - 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hn2 : ((n - 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlow : 1 - n * p ≤ (1 - p) ^ (n - 2) := by nlinarith
  rw [h2, abs_le]
  constructor
  · have : (N : ℝ) * p ^ 2 * (1 - n * p) ≤ N * (p ^ 2 * (1 - p) ^ (n - 2)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlow (by positivity)
    nlinarith [pow_nonneg hp0 3, Nat.cast_nonneg (α := ℝ) #S]
  · have : (N : ℝ) * (p ^ 2 * (1 - p) ^ (n - 2)) ≤ N * p ^ 2 := by
      rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hq
    have hn0 : (0 : ℝ) ≤ n * N * p ^ 3 := by positivity
    nlinarith

/-! ### Acceptance -/

open Classical in
/-- **The acceptance probability to first order** (Bravyi–Haah, arXiv:1209.2426v1, §4,
`P_s = 1 − (8 + 3k)p + O(p²)`): if every single `Z` fault is detected, then
`|P_s − (1 − n p)| ≤ (n² + 2^n) p²`. -/
theorem abs_acceptProb_sub_le (C : CSSCode ι) (h1 : ∀ q, faultVec {q} ∉ C.C_X.dual) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |C.acceptProb p - (1 - Fintype.card ι * p)| ≤
      ((Fintype.card ι : ℝ) ^ 2 + 2 ^ Fintype.card ι) * p ^ 2 := by
  set n := Fintype.card ι
  set S := (univ : Finset (Finset ι)).filter fun Φ => faultVec Φ ∈ C.C_X.dual
  have hmem : (∅ : Finset ι) ∈ S := by simp [S, C.C_X.dual.zero_mem]
  have hacc : C.acceptProb p = faultWeight (fun _ => p) (∅ : Finset ι) +
      ∑ Φ ∈ S.erase ∅, faultWeight (fun _ => p) Φ := by
    rw [acceptProb, add_sum_erase _ _ hmem]
  have hempty : faultWeight (fun _ => p) (∅ : Finset ι) = (1 - p) ^ n := by
    simp [faultWeight_const, n]
  have hrest : ∑ Φ ∈ S.erase ∅, faultWeight (fun _ => p) Φ ≤ 2 ^ n * p ^ 2 := by
    calc ∑ Φ ∈ S.erase ∅, faultWeight (fun _ => p) Φ ≤ ∑ _Φ ∈ S.erase ∅, p ^ 2 := by
          refine sum_le_sum fun Φ hΦ => (faultWeight_const_le_pow hp0 hp1 Φ).trans ?_
          refine pow_le_pow_of_le_one hp0 hp1 ?_
          obtain ⟨hne, hΦS⟩ := mem_erase.1 hΦ
          by_contra hlt
          push Not at hlt
          have hpos : 0 < #Φ := card_pos.2 (ne_empty_iff_nonempty.1 hne)
          obtain ⟨q, rfl⟩ := card_eq_one.1 (le_antisymm (Nat.lt_succ_iff.mp hlt) hpos)
          exact h1 q (mem_filter.1 hΦS).2
      _ = #(S.erase ∅) * p ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ n * p ^ 2 := by
          gcongr
          calc (#(S.erase ∅) : ℝ) ≤ #(univ : Finset (Finset ι)) := by
                exact_mod_cast card_le_card (subset_univ _)
            _ = 2 ^ n := by rw [card_univ, Fintype.card_finset]; push_cast; rfl
  have hrest0 : 0 ≤ ∑ Φ ∈ S.erase ∅, faultWeight (fun _ => p) Φ :=
    sum_nonneg fun Φ _ => faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ
  obtain ⟨hb0, hb1⟩ := one_sub_pow_bounds hp0 hp1 n
  rw [hacc, hempty, abs_le]
  constructor <;> nlinarith [pow_nonneg hp0 2]

/-! ### Undetected errors -/

open Classical in
/-- The probability that the syndrome is trivial and the `Z` error `e` has `f ⬝ e = 1`: for the
logical `X̄ = X(f)` of an output, the probability that this output is wrong (Bravyi–Haah,
arXiv:1209.2426v1, §4, the per-output error `q_a` before normalization). -/
noncomputable def outputErrProb (C : CSSCode ι) (f : ι → F2) (p : ℝ) : ℝ :=
  ∑ Φ with faultVec Φ ∈ C.C_X.dual ∧ f ⬝ᵥ faultVec Φ = 1, faultWeight (fun _ => p) Φ

open Classical in
/-- **Total undetected logical error to second order**: for a code with `Z`-distance at least
two, `|P_L − N₂ p²| ≤ (n N₂ + 2^n) p³`, where `N₂` is the number of undetected logical errors of
weight two (Litinski, arXiv:1808.02892v3, §3.2: `N₂ = 7` for 14-to-2 and `22` for 20-to-4). -/
theorem abs_logicalZErrProb_sub_le (C : CSSCode ι) (hd : C.ZDistGE 2) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |C.logicalZErrProb p - #({Φ | #Φ = 2 ∧ faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z} :
        Finset (Finset ι)) * p ^ 2| ≤
      (Fintype.card ι * #({Φ | #Φ = 2 ∧ faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z} :
        Finset (Finset ι)) + 2 ^ Fintype.card ι) * p ^ 3 := by
  set S := (univ : Finset (Finset ι)).filter fun Φ => faultVec Φ ∈ C.C_X.dual ∧
    faultVec Φ ∉ C.C_Z
  have hS : ∀ Φ ∈ S, 2 ≤ #Φ := fun Φ hΦ => by
    obtain ⟨hmem, hnot⟩ := (mem_filter.1 hΦ).2
    by_contra hlt
    push Not at hlt
    exact hnot (hd _ hmem (by rw [hammingNorm_faultVec]; exact hlt))
  have hfilt : S.filter (fun Φ => #Φ = 2) =
      ({Φ | #Φ = 2 ∧ faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z} : Finset (Finset ι)) := by
    ext Φ; simp [S, and_comm]
  have h := abs_sum_faultWeight_sub_le S hS hp0 hp1
  rw [hfilt] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 3))
  gcongr
  calc (#S : ℝ) ≤ #(univ : Finset (Finset ι)) := by exact_mod_cast card_le_card (subset_univ _)
    _ = 2 ^ Fintype.card ι := by rw [card_univ, Fintype.card_finset]; push_cast; rfl

open Classical in
/-- **Per-output undetected error to second order** (Bravyi–Haah, arXiv:1209.2426v1, §4,
`q_a = (1 + 3k)p² + O(p³)`): if `f` is the support of a logical `X` operator (`f ∈ C_Z^⊥`) and the
code has `Z`-distance at least two, the probability that the output read by `f` is wrong is
`N₂ p²` up to `(n N₂ + 2^n) p³`. -/
theorem abs_outputErrProb_sub_le (C : CSSCode ι) (hd : C.ZDistGE 2) {f : ι → F2}
    (hf : f ∈ C.C_Z.dual) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |C.outputErrProb f p - #({Φ | #Φ = 2 ∧ faultVec Φ ∈ C.C_X.dual ∧ f ⬝ᵥ faultVec Φ = 1} :
        Finset (Finset ι)) * p ^ 2| ≤
      (Fintype.card ι * #({Φ | #Φ = 2 ∧ faultVec Φ ∈ C.C_X.dual ∧ f ⬝ᵥ faultVec Φ = 1} :
        Finset (Finset ι)) + 2 ^ Fintype.card ι) * p ^ 3 := by
  set S := (univ : Finset (Finset ι)).filter fun Φ => faultVec Φ ∈ C.C_X.dual ∧
    f ⬝ᵥ faultVec Φ = 1
  have hS : ∀ Φ ∈ S, 2 ≤ #Φ := fun Φ hΦ => by
    obtain ⟨hmem, hone⟩ := (mem_filter.1 hΦ).2
    by_contra hlt
    push Not at hlt
    have hZ := hd _ hmem (by rw [hammingNorm_faultVec]; exact hlt)
    have h0 : f ⬝ᵥ faultVec Φ = 0 := by
      rw [dotProduct_comm]; exact (LinearCode.mem_dual.1 hf) _ hZ
    rw [h0] at hone
    exact zero_ne_one hone
  have hfilt : S.filter (fun Φ => #Φ = 2) =
      ({Φ | #Φ = 2 ∧ faultVec Φ ∈ C.C_X.dual ∧ f ⬝ᵥ faultVec Φ = 1} : Finset (Finset ι)) := by
    ext Φ; simp [S, and_comm]
  have h := abs_sum_faultWeight_sub_le S hS hp0 hp1
  rw [hfilt] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 3))
  gcongr
  calc (#S : ℝ) ≤ #(univ : Finset (Finset ι)) := by exact_mod_cast card_le_card (subset_univ _)
    _ = 2 ^ Fintype.card ι := by rw [card_univ, Fintype.card_finset]; push_cast; rfl

/-- **Errors conditioned on acceptance.** If an unnormalized error probability is `N p²` up to
`A p³`, and the acceptance probability is `1 − n p` up to `B p²`, then for `n p ≤ 1/2` and
`p ≤ 1` the error conditioned on acceptance is `N p²` up to `2 (A + N (n + B)) p³`. This turns
`abs_logicalZErrProb_sub_le` and `abs_outputErrProb_sub_le` into the post-selected rates of
Bravyi–Haah (arXiv:1209.2426v1, §4) and Litinski (arXiv:1808.02892v3, §3.2). -/
theorem abs_div_acceptProb_sub_le {E P N A n B p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hN : 0 ≤ N) (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hE : |E - N * p ^ 2| ≤ A * p ^ 3) (hP : |P - (1 - n * p)| ≤ B * p ^ 2)
    (hPpos : 1 / 2 ≤ P) :
    |E / P - N * p ^ 2| ≤ 2 * (A + N * (n + B)) * p ^ 3 := by
  have hP0 : 0 < P := by linarith
  have hkey : E / P - N * p ^ 2 = ((E - N * p ^ 2) + N * p ^ 2 * (1 - P)) / P := by
    field_simp; ring
  have h1P : |1 - P| ≤ n * p + B * p ^ 2 := by
    have hnp0 : 0 ≤ n * p := mul_nonneg hn hp0
    rw [abs_le] at hP ⊢
    constructor <;> linarith [hP.1, hP.2]
  rw [hkey, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
  have hp2 : p ^ 2 ≤ p := by nlinarith
  have hA : 0 ≤ (A + N * (n + B)) * p ^ 3 := by
    have h0 := (abs_nonneg _).trans hE
    have hNB : 0 ≤ N * (n + B) * p ^ 3 := by positivity
    nlinarith
  calc |E - N * p ^ 2 + N * p ^ 2 * (1 - P)|
      ≤ |E - N * p ^ 2| + |N * p ^ 2 * (1 - P)| := abs_add_le _ _
    _ = |E - N * p ^ 2| + N * p ^ 2 * |1 - P| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ N * p ^ 2 by positivity)]
    _ ≤ A * p ^ 3 + N * p ^ 2 * (n * p + B * p ^ 2) := by gcongr
    _ ≤ A * p ^ 3 + N * p ^ 2 * (n * p + B * p) := by gcongr
    _ = (A + N * (n + B)) * p ^ 3 := by ring
    _ ≤ 2 * (A + N * (n + B)) * p ^ 3 * P := by nlinarith

end CSSCode

/-! ### Codes of triorthogonal matrices -/

namespace TriorthogonalMatrix

variable {κ σ ι : Type*} [Fintype κ] [Fintype σ] [Fintype ι]

theorem mem_C_X_dual_iff (T : TriorthogonalMatrix κ σ ι) (e : ι → F2) :
    e ∈ T.toCSSCode.C_X.dual ↔ T.G₀ *ᵥ e = 0 := by
  rw [toCSSCode_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

/-- A trivial-syndrome `Z` error is a logical error iff it anticommutes with some logical `X`. -/
theorem notMem_C_Z_iff (T : TriorthogonalMatrix κ σ ι) {e : ι → F2}
    (he : e ∈ T.toCSSCode.C_X.dual) : e ∉ T.toCSSCode.C_Z ↔ T.G₁ *ᵥ e ≠ 0 := by
  rw [mem_C_X_dual_iff] at he
  rw [toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, not_iff_not]
  constructor
  · intro h
    ext j
    have := congrFun h (Sum.inl j)
    simpa [fullMatrix, mulVec, dotProduct] using this
  · intro h
    ext (j | i)
    · simpa [fullMatrix, mulVec, dotProduct] using congrFun h j
    · simpa [fullMatrix, mulVec, dotProduct] using congrFun he i

/-- The logical rows are supports of logical `X` operators. -/
theorem row_G₁_mem_C_Z_dual (T : TriorthogonalMatrix κ σ ι) (a : κ) :
    T.G₁.row a ∈ T.toCSSCode.C_Z.dual := by
  rw [toCSSCode_dual_C_Z]
  exact LinearCode.row_mem_ofGenerator T.fullMatrix (Sum.inl a)

end TriorthogonalMatrix

/-! ### The Bravyi–Haah family -/

section BravyiHaah

open TriorthogonalMatrix CSSCode

/-- Every single `Z` fault on a Bravyi–Haah code is detected: every column of `G₀` is
nonzero. -/
theorem bravyiHaah_single_detected (m : ℕ) (q : BHQubit m) :
    faultVec {q} ∉ (bravyiHaah m).C_X.dual := by
  rw [bravyiHaah, mem_C_X_dual_iff, bravyiHaahTriorthogonal_G₀]
  intro h
  have hcol : ∀ r, bhG₀ m r q = 0 := fun r => by
    have := congrFun h r
    simpa [faultVec, mulVec, dotProduct, Finset.mem_singleton] using this
  rcases q with ⟨j, t⟩ | d
  · fin_cases t
    · exact absurd (hcol 0) (by simp [bhG₀])
    · exact absurd (hcol 0) (by simp [bhG₀])
    · exact absurd (hcol 1) (by simp [bhG₀])
  · exact absurd (hcol 2) (by simp [bhG₀])

/-- **Acceptance probability of the Bravyi–Haah family** (Bravyi–Haah, arXiv:1209.2426v1, §4,
`P_s = 1 − (8 + 3k)p + O(p²)` with `k = 2m`): for `[[6m + 8, 2m, 2]]` and `0 ≤ p ≤ 1`,
`|P_s − (1 − (6m + 8) p)| ≤ ((6m + 8)² + 2^{6m+8}) p²`. -/
theorem bravyiHaah_abs_acceptProb_sub_le (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |(bravyiHaah m).acceptProb p - (1 - (6 * m + 8 : ℕ) * p)| ≤
      (((6 * m + 8 : ℕ) : ℝ) ^ 2 + 2 ^ (6 * m + 8)) * p ^ 2 := by
  have h := (bravyiHaah m).abs_acceptProb_sub_le (bravyiHaah_single_detected m) hp0 hp1
  rwa [bravyiHaah_card] at h

open Classical in
private theorem bh_filter_logical (m : ℕ) :
    (({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah m).C_X.dual ∧ faultVec Φ ∉ (bravyiHaah m).C_Z} :
        Finset (Finset (BHQubit m)))) =
      ((univ : Finset (BHQubit m)).powersetCard 2).filter fun Φ =>
        bhG₀ m *ᵥ faultVec Φ = 0 ∧ bhG₁ m *ᵥ faultVec Φ ≠ 0 := by
  classical
  ext Φ
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  constructor
  · rintro ⟨h2, hX, hZ⟩
    have hX' := (mem_C_X_dual_iff _ _).1 hX
    exact ⟨h2, hX', (notMem_C_Z_iff (bravyiHaahTriorthogonal m) hX).1 hZ⟩
  · rintro ⟨h2, hX, hZ⟩
    have hX' : faultVec Φ ∈ (bravyiHaah m).C_X.dual := (mem_C_X_dual_iff _ _).2 hX
    exact ⟨h2, hX', (notMem_C_Z_iff (bravyiHaahTriorthogonal m) hX').2 hZ⟩

open Classical in
private theorem bh_filter_output (m : ℕ) (a : Fin (2 * m)) :
    (({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah m).C_X.dual ∧
        (bhG₁ m).row a ⬝ᵥ faultVec Φ = 1} : Finset (Finset (BHQubit m)))) =
      ((univ : Finset (BHQubit m)).powersetCard 2).filter fun Φ =>
        bhG₀ m *ᵥ faultVec Φ = 0 ∧ (bhG₁ m *ᵥ faultVec Φ) a = 1 := by
  classical
  ext Φ
  simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  rw [show (bravyiHaah m).C_X = (bravyiHaahTriorthogonal m).toCSSCode.C_X from rfl,
    mem_C_X_dual_iff]
  rfl

open Classical in
/-- The 14-to-2 code (`m = 1`) has `7` undetected logical errors of weight two. -/
theorem bravyiHaah_one_card_logical :
    #(({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah 1).C_X.dual ∧ faultVec Φ ∉ (bravyiHaah 1).C_Z} :
        Finset (Finset (BHQubit 1)))) = 7 := by
  rw [bh_filter_logical]
  decide

open Classical in
/-- The 20-to-4 code (`m = 2`) has `22` undetected logical errors of weight two. -/
theorem bravyiHaah_two_card_logical :
    #(({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah 2).C_X.dual ∧ faultVec Φ ∉ (bravyiHaah 2).C_Z} :
        Finset (Finset (BHQubit 2)))) = 22 := by
  rw [bh_filter_logical]
  decide

open Classical in
/-- Each output of the 14-to-2 code is wrong for `7 = 1 + 3k` undetected weight-two errors. -/
theorem bravyiHaah_one_card_output (a : Fin (2 * 1)) :
    #(({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah 1).C_X.dual ∧
        (bhG₁ 1).row a ⬝ᵥ faultVec Φ = 1} : Finset (Finset (BHQubit 1)))) = 7 := by
  rw [bh_filter_output]
  revert a
  decide

open Classical in
/-- Each output of the 20-to-4 code is wrong for `13 = 1 + 3k` undetected weight-two errors. -/
theorem bravyiHaah_two_card_output (a : Fin (2 * 2)) :
    #(({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah 2).C_X.dual ∧
        (bhG₁ 2).row a ⬝ᵥ faultVec Φ = 1} : Finset (Finset (BHQubit 2)))) = 13 := by
  rw [bh_filter_output]
  revert a
  decide

/-- **14-to-2: `7 p²`** (Litinski, arXiv:1808.02892v3, §3.2): the probability that some output
of `bravyiHaah 1` is wrong while the syndrome is trivial is `7 p² + O(p³)`. -/
theorem bravyiHaah_one_logicalZErrProb_expansion {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |(bravyiHaah 1).logicalZErrProb p - 7 * p ^ 2| ≤ (14 * 7 + 2 ^ 14) * p ^ 3 := by
  have h := (bravyiHaah 1).abs_logicalZErrProb_sub_le (bravyiHaah_zDistGE_two 1) hp0 hp1
  rw [bravyiHaah_one_card_logical, bravyiHaah_card] at h
  exact_mod_cast h

/-- **20-to-4: `22 p²`** (Litinski, arXiv:1808.02892v3, §3.2): the probability that some
output of `bravyiHaah 2` is wrong while the syndrome is trivial is `22 p² + O(p³)`. -/
theorem bravyiHaah_two_logicalZErrProb_expansion {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |(bravyiHaah 2).logicalZErrProb p - 22 * p ^ 2| ≤ (20 * 22 + 2 ^ 20) * p ^ 3 := by
  have h := (bravyiHaah 2).abs_logicalZErrProb_sub_le (bravyiHaah_zDistGE_two 2) hp0 hp1
  rw [bravyiHaah_two_card_logical, bravyiHaah_card] at h
  exact_mod_cast h

/-- **Per-output error of 14-to-2: `(1 + 3k) p² = 7 p²`** (Bravyi–Haah, arXiv:1209.2426v1, §4,
with `k = 2`). -/
theorem bravyiHaah_one_outputErrProb_expansion (a : Fin (2 * 1)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    |(bravyiHaah 1).outputErrProb ((bhG₁ 1).row a) p - 7 * p ^ 2| ≤
      (14 * 7 + 2 ^ 14) * p ^ 3 := by
  have h := (bravyiHaah 1).abs_outputErrProb_sub_le (bravyiHaah_zDistGE_two 1)
    (f := (bhG₁ 1).row a) ((bravyiHaahTriorthogonal 1).row_G₁_mem_C_Z_dual a) hp0 hp1
  rw [bravyiHaah_one_card_output, bravyiHaah_card] at h
  exact_mod_cast h

/-- **Per-output error of 20-to-4: `(1 + 3k) p² = 13 p²`** (Bravyi–Haah, arXiv:1209.2426v1,
§4, with `k = 4`; the marginal error that Litinski's §3.2 replaces by `5.5 p²`). -/
theorem bravyiHaah_two_outputErrProb_expansion (a : Fin (2 * 2)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    |(bravyiHaah 2).outputErrProb ((bhG₁ 2).row a) p - 13 * p ^ 2| ≤
      (20 * 13 + 2 ^ 20) * p ^ 3 := by
  have h := (bravyiHaah 2).abs_outputErrProb_sub_le (bravyiHaah_zDistGE_two 2)
    (f := (bhG₁ 2).row a) ((bravyiHaahTriorthogonal 2).row_G₁_mem_C_Z_dual a) hp0 hp1
  rw [bravyiHaah_two_card_output, bravyiHaah_card] at h
  exact_mod_cast h

/-- The acceptance probability of `bravyiHaah m` is at least `1/2` once `(6m+8) p ≤ 1/2`. -/
private theorem bravyiHaah_half_le_acceptProb (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : ((6 * m + 8 : ℕ) : ℝ) * p ≤ 1 / 2) : 1 / 2 ≤ (bravyiHaah m).acceptProb p := by
  have hge := (bravyiHaah m).acceptProb_ge hp0 hp1
  rw [bravyiHaah_card] at hge
  have hbern := (one_sub_pow_bounds hp0 hp1 (6 * m + 8)).1
  linarith

/-- **14-to-2 after post-selection** (Litinski, arXiv:1808.02892v3, §3.2: output error `7p²`):
`|P(logical error) / P(accept) − 7 p²| ≤ C p³` for `0 ≤ p ≤ 1/28`. -/
theorem bravyiHaah_one_postSelected_expansion {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 28) :
    |(bravyiHaah 1).logicalZErrProb p / (bravyiHaah 1).acceptProb p - 7 * p ^ 2| ≤
      2 * ((14 * 7 + 2 ^ 14) + 7 * (14 + (14 ^ 2 + 2 ^ 14))) * p ^ 3 := by
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hhalf := bravyiHaah_half_le_acceptProb 1 hp0 hp1 (by push_cast; linarith)
  refine abs_div_acceptProb_sub_le hp0 hp1 (by norm_num) (by norm_num) (by positivity)
    (bravyiHaah_one_logicalZErrProb_expansion hp0 hp1) ?_ hhalf
  convert bravyiHaah_abs_acceptProb_sub_le 1 hp0 hp1 using 2

/-- **20-to-4 after post-selection** (Litinski, arXiv:1808.02892v3, §3.2: `22p²`, the
probability that some output fails): `|P(logical error) / P(accept) − 22 p²| ≤ C p³` for
`0 ≤ p ≤ 1/40`. -/
theorem bravyiHaah_two_postSelected_expansion {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 40) :
    |(bravyiHaah 2).logicalZErrProb p / (bravyiHaah 2).acceptProb p - 22 * p ^ 2| ≤
      2 * ((20 * 22 + 2 ^ 20) + 22 * (20 + (20 ^ 2 + 2 ^ 20))) * p ^ 3 := by
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hhalf := bravyiHaah_half_le_acceptProb 2 hp0 hp1 (by push_cast; linarith)
  refine abs_div_acceptProb_sub_le hp0 hp1 (by norm_num) (by norm_num) (by positivity)
    (bravyiHaah_two_logicalZErrProb_expansion hp0 hp1) ?_ hhalf
  convert bravyiHaah_abs_acceptProb_sub_le 2 hp0 hp1 using 2

/-- **Each output of 20-to-4 after post-selection** (BH, arXiv:1209.2426v1, §4:
`q_a = (1 + 3k) p²`, here `k = 4`): `|P(output a wrong) / P(accept) − 13 p²| ≤ C p³` for
`0 ≤ p ≤ 1/40`. -/
theorem bravyiHaah_two_postSelected_output_expansion (a : Fin (2 * 2)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / 40) :
    |(bravyiHaah 2).outputErrProb ((bhG₁ 2).row a) p / (bravyiHaah 2).acceptProb p -
        13 * p ^ 2| ≤
      2 * ((20 * 13 + 2 ^ 20) + 13 * (20 + (20 ^ 2 + 2 ^ 20))) * p ^ 3 := by
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hhalf := bravyiHaah_half_le_acceptProb 2 hp0 hp1 (by push_cast; linarith)
  refine abs_div_acceptProb_sub_le hp0 hp1 (by norm_num) (by norm_num) (by positivity)
    (bravyiHaah_two_outputErrProb_expansion a hp0 hp1) ?_ hhalf
  convert bravyiHaah_abs_acceptProb_sub_le 2 hp0 hp1 using 2

end BravyiHaah

/-! ### Expansions to any order -/

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Leading-order probability of an event of at least `d` faults.** If every fault path in `S`
has at least `d` faults, then under independent faults of rate `p`,
`|P(S) − N_d p^d| ≤ (n N_d + |S|) p^{d+1}`, where `N_d` is the number of fault paths in `S` with
exactly `d` faults (Bravyi–Haah, arXiv:1209.2426v1, Appendix `app49`: the leading term
`q₄₉(p) = 1411 p⁵ + ⋯`). For `d = 2` this is `abs_sum_faultWeight_sub_le`. -/
theorem abs_sum_faultWeight_sub_le_pow (S : Finset (Finset ι)) (d : ℕ) (hS : ∀ Φ ∈ S, d ≤ #Φ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |∑ Φ ∈ S, faultWeight (fun _ => p) Φ - #(S.filter fun Φ => #Φ = d) * p ^ d| ≤
      (Fintype.card ι * #(S.filter fun Φ => #Φ = d) + #S) * p ^ (d + 1) := by
  set n := Fintype.card ι
  set N := #(S.filter fun Φ => #Φ = d)
  rw [← sum_filter_add_sum_filter_not S (fun Φ => #Φ = d)]
  have h2 : ∑ Φ ∈ S.filter (fun Φ => #Φ = d), faultWeight (fun _ => p) Φ =
      N * (p ^ d * (1 - p) ^ (n - d)) := by
    rw [sum_congr rfl fun Φ hΦ => by rw [faultWeight_const, (mem_filter.1 hΦ).2], sum_const,
      nsmul_eq_mul]
  have hrest : ∑ Φ ∈ S.filter (fun Φ => ¬ #Φ = d), faultWeight (fun _ => p) Φ ≤
      #S * p ^ (d + 1) := by
    calc ∑ Φ ∈ S.filter (fun Φ => ¬ #Φ = d), faultWeight (fun _ => p) Φ
        ≤ ∑ _Φ ∈ S.filter (fun Φ => ¬ #Φ = d), p ^ (d + 1) := by
          refine sum_le_sum fun Φ hΦ => ?_
          obtain ⟨hmem, hne⟩ := mem_filter.1 hΦ
          refine (faultWeight_const_le_pow hp0 hp1 Φ).trans ?_
          exact pow_le_pow_of_le_one hp0 hp1 (by have := hS Φ hmem; omega)
      _ = #(S.filter fun Φ => ¬ #Φ = d) * p ^ (d + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ #S * p ^ (d + 1) := by
          gcongr
          exact filter_subset _ _
  have hrest0 : 0 ≤ ∑ Φ ∈ S.filter (fun Φ => ¬ #Φ = d), faultWeight (fun _ => p) Φ :=
    sum_nonneg fun Φ _ => faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ
  obtain ⟨hb0, hb1⟩ := one_sub_pow_bounds hp0 hp1 (n - d)
  have hq : (1 - p) ^ (n - d) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hn2 : ((n - d : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n d
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlow : 1 - n * p ≤ (1 - p) ^ (n - d) := by nlinarith
  have hpd : 0 ≤ p ^ d := pow_nonneg hp0 d
  have hpd1 : p ^ (d + 1) = p ^ d * p := pow_succ p d
  rw [h2, abs_le]
  constructor
  · have : (N : ℝ) * p ^ d * (1 - n * p) ≤ N * (p ^ d * (1 - p) ^ (n - d)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hlow (by positivity)
    have hS0 : (0 : ℝ) ≤ #S * p ^ (d + 1) := by positivity
    rw [hpd1] at hS0 ⊢
    nlinarith
  · have : (N : ℝ) * (p ^ d * (1 - p) ^ (n - d)) ≤ N * p ^ d := by
      rw [← mul_assoc]; exact mul_le_of_le_one_right (by positivity) hq
    have hn0 : (0 : ℝ) ≤ n * N * p ^ (d + 1) := by positivity
    nlinarith

open Classical in
/-- **Total undetected logical error to order `d`**: for a code with `Z`-distance at least `d`,
`|P_L − N_d p^d| ≤ (n N_d + 2^n) p^{d+1}`, where `N_d` is the number of undetected logical errors
of weight `d`. -/
theorem abs_logicalZErrProb_sub_le_pow (C : CSSCode ι) {d : ℕ} (hd : C.ZDistGE d) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |C.logicalZErrProb p - #({Φ | #Φ = d ∧ faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z} :
        Finset (Finset ι)) * p ^ d| ≤
      (Fintype.card ι * #({Φ | #Φ = d ∧ faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z} :
        Finset (Finset ι)) + 2 ^ Fintype.card ι) * p ^ (d + 1) := by
  set S := (univ : Finset (Finset ι)).filter fun Φ => faultVec Φ ∈ C.C_X.dual ∧
    faultVec Φ ∉ C.C_Z
  have hS : ∀ Φ ∈ S, d ≤ #Φ := fun Φ hΦ => by
    obtain ⟨hmem, hnot⟩ := (mem_filter.1 hΦ).2
    by_contra hlt
    push Not at hlt
    exact hnot (hd _ hmem (by rw [hammingNorm_faultVec]; exact hlt))
  have hfilt : S.filter (fun Φ => #Φ = d) =
      ({Φ | #Φ = d ∧ faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z} : Finset (Finset ι)) := by
    ext Φ; simp [S, and_comm]
  have h := abs_sum_faultWeight_sub_le_pow S d hS hp0 hp1
  rw [hfilt] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _))
  gcongr
  calc (#S : ℝ) ≤ #(univ : Finset (Finset ι)) := by exact_mod_cast card_le_card (subset_univ _)
    _ = 2 ^ Fintype.card ι := by rw [card_univ, Fintype.card_finset]; push_cast; rfl

/-- **Errors conditioned on acceptance, to order `d ≥ 1`.** If an unnormalized error
probability is `N p^d` up to `A p^{d+1}`, and the acceptance probability is `1 − n p` up to
`B p²`, then for `1/2 ≤ P` and `0 ≤ p ≤ 1` the error conditioned on acceptance is `N p^d` up to
`2 (A + N (n + B)) p^{d+1}`. For `d = 2` this is `abs_div_acceptProb_sub_le`. -/
theorem abs_div_acceptProb_sub_le_pow {E P N A n B p : ℝ} {d : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hN : 0 ≤ N) (hn : 0 ≤ n) (hB : 0 ≤ B)
    (hE : |E - N * p ^ d| ≤ A * p ^ (d + 1)) (hP : |P - (1 - n * p)| ≤ B * p ^ 2)
    (hPpos : 1 / 2 ≤ P) :
    |E / P - N * p ^ d| ≤ 2 * (A + N * (n + B)) * p ^ (d + 1) := by
  have hP0 : 0 < P := by linarith
  have hkey : E / P - N * p ^ d = ((E - N * p ^ d) + N * p ^ d * (1 - P)) / P := by
    field_simp; ring
  have h1P : |1 - P| ≤ n * p + B * p ^ 2 := by
    have hnp0 : 0 ≤ n * p := mul_nonneg hn hp0
    rw [abs_le] at hP ⊢
    constructor <;> linarith [hP.1, hP.2]
  rw [hkey, abs_div, abs_of_pos hP0, div_le_iff₀ hP0]
  have hp2 : p ^ 2 ≤ p := by nlinarith
  have hpd : 0 ≤ p ^ d := pow_nonneg hp0 d
  have hA : 0 ≤ (A + N * (n + B)) * p ^ (d + 1) := by
    have h0 := (abs_nonneg _).trans hE
    have hNB : 0 ≤ N * (n + B) * p ^ (d + 1) := by positivity
    nlinarith
  calc |E - N * p ^ d + N * p ^ d * (1 - P)|
      ≤ |E - N * p ^ d| + |N * p ^ d * (1 - P)| := abs_add_le _ _
    _ = |E - N * p ^ d| + N * p ^ d * |1 - P| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ N * p ^ d by positivity)]
    _ ≤ A * p ^ (d + 1) + N * p ^ d * (n * p + B * p ^ 2) := by gcongr
    _ ≤ A * p ^ (d + 1) + N * p ^ d * (n * p + B * p) := by gcongr
    _ = (A + N * (n + B)) * p ^ (d + 1) := by ring
    _ ≤ 2 * (A + N * (n + B)) * p ^ (d + 1) * P := by nlinarith

end CSSCode

/-! ### Counting unordered pairs -/

/-- **Unordered pairs from ordered pairs.** For a symmetric irreflexive relation `R`, the
two-element sets `{x, y}` with `R x y` are half as many as the ordered pairs. -/
theorem Finset.two_mul_card_pairs {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop)
    [DecidableRel R] (hsymm : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x) :
    2 * #((univ : Finset (Finset α)).filter fun Φ => ∃ x y, R x y ∧ Φ = {x, y}) =
      #((univ : Finset (α × α)).filter fun p => R p.1 p.2) := by
  set P := (univ : Finset (α × α)).filter fun p => R p.1 p.2
  set S := (univ : Finset (Finset α)).filter fun Φ => ∃ x y, R x y ∧ Φ = {x, y}
  have hmaps : ∀ p ∈ P, ({p.1, p.2} : Finset α) ∈ S := fun p hp => by
    simp only [P, S, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨p.1, p.2, hp, rfl⟩
  rw [card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun Φ hΦ => ?_
  simp only [S, mem_filter, mem_univ, true_and] at hΦ
  obtain ⟨x, y, hxy, rfl⟩ := hΦ
  have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
  have hfib : P.filter (fun p => ({p.1, p.2} : Finset α) = {x, y}) = {(x, y), (y, x)} := by
    ext ⟨a, b⟩
    simp only [P, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, h⟩
      have hab' : a ≠ b := fun h' => hirr a (h' ▸ hab)
      have ha : a ∈ ({x, y} : Finset α) := h ▸ mem_insert_self _ _
      have hb : b ∈ ({x, y} : Finset α) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hxy, rfl⟩
      · exact ⟨hsymm _ _ hxy, pair_comm _ _⟩
  rw [hfib, card_pair (by simp [hne])]

/-! ### The weight-two logical errors of the Bravyi–Haah family -/

section BravyiHaahGeneral

open TriorthogonalMatrix CSSCode

/-- Two distinct qubits of `bravyiHaah m` with equal columns of `G₀`: the same position `t` of
two different triples, or the core qubits `d` and `d + 4`. -/
def bhPartner (m : ℕ) : BHQubit m → BHQubit m → Prop
  | .inl p, .inl p' => p.2 = p'.2 ∧ p.1 ≠ p'.1
  | .inr d, .inr d' => d.val % 4 = d'.val % 4 ∧ d ≠ d'
  | _, _ => False

instance (m : ℕ) : DecidableRel (bhPartner m) := fun x y => by
  cases x <;> cases y <;> unfold bhPartner <;> infer_instance

theorem bhPartner_symm (m : ℕ) (x y : BHQubit m) (h : bhPartner m x y) : bhPartner m y x := by
  cases x <;> cases y <;> simp only [bhPartner] at h ⊢ <;> exact ⟨h.1.symm, Ne.symm h.2⟩

theorem bhPartner_irrefl (m : ℕ) (x : BHQubit m) : ¬ bhPartner m x x := by
  cases x <;> simp [bhPartner]

theorem CSSCode.mulVec_faultVec_pair {κ ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix κ ι F2)
    {x y : ι} (hxy : x ≠ y) : M *ᵥ faultVec {x, y} = fun r => M r x + M r y := by
  ext r
  simp only [mulVec, dotProduct, faultVec, mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter, sum_pair hxy]

private theorem bhG₀_inl_eq (m : ℕ) (r : Fin 3) (j : Fin (2 * m)) (t : Fin 3) :
    bhG₀ m r (.inl (j, t)) = bhG₀ 1 r (.inl (0, t)) := by
  fin_cases r <;> rfl

private theorem bhG₀_inr_eq (m : ℕ) (r : Fin 3) (d : Fin 8) :
    bhG₀ m r (.inr d) = bhG₀ 0 r (.inr d) := by
  fin_cases r <;> rfl

/-- Two distinct qubits have the same `G₀` column iff they are partners. -/
theorem bhG₀_mulVec_pair_eq_zero_iff (m : ℕ) {x y : BHQubit m} (hxy : x ≠ y) :
    bhG₀ m *ᵥ faultVec {x, y} = 0 ↔ bhPartner m x y := by
  rw [mulVec_faultVec_pair _ hxy, funext_iff]
  simp only [Pi.zero_apply]
  rcases x with ⟨j, t⟩ | d <;> rcases y with ⟨j', t'⟩ | d'
  · have key : ∀ t t' : Fin 3,
        (∀ r : Fin 3, bhG₀ 1 r (.inl (0, t)) + bhG₀ 1 r (.inl (0, t')) = 0) ↔ t = t' := by
      decide
    simp only [bhPartner, bhG₀_inl_eq m _ j, bhG₀_inl_eq m _ j', key]
    have hjt : t = t' → j ≠ j' := fun h hj => hxy (by rw [h, hj])
    exact ⟨fun h => ⟨h, hjt h⟩, fun h => h.1⟩
  · simp only [bhPartner, iff_false, not_forall]
    exact ⟨2, by rw [bhG₀_inl_eq, bhG₀_inr_eq]; exact (by decide : ∀ (t : Fin 3) (d : Fin 8),
      ¬bhG₀ 1 2 (.inl (0, t)) + bhG₀ 0 2 (.inr d) = 0) t d'⟩
  · simp only [bhPartner, iff_false, not_forall]
    exact ⟨2, by rw [bhG₀_inl_eq, bhG₀_inr_eq]; exact (by decide : ∀ (t : Fin 3) (d : Fin 8),
      ¬bhG₀ 0 2 (.inr d) + bhG₀ 1 2 (.inl (0, t)) = 0) t' d⟩
  · have key : ∀ d d' : Fin 8, d ≠ d' →
        ((∀ r : Fin 3, bhG₀ 0 r (.inr d) + bhG₀ 0 r (.inr d') = 0) ↔
          d.val % 4 = d'.val % 4) := by
      decide
    have hd : d ≠ d' := fun h => hxy (by rw [h])
    simp only [bhPartner, bhG₀_inr_eq m, key d d' hd]
    exact ⟨fun h => ⟨h, hd⟩, fun h => h.1⟩

/-- Partners are a logical error when there is at least one output. -/
theorem bhG₁_mulVec_pair_ne_zero (m : ℕ) (hm : 0 < m) {x y : BHQubit m}
    (h : bhPartner m x y) : bhG₁ m *ᵥ faultVec {x, y} ≠ 0 := by
  have hxy : x ≠ y := fun h' => bhPartner_irrefl m x (h' ▸ h)
  rw [mulVec_faultVec_pair _ hxy]
  intro h0
  rcases x with ⟨j, t⟩ | d <;> rcases y with ⟨j', t'⟩ | d' <;> simp only [bhPartner] at h
  · have := congrFun h0 j
    simp [bhG₁, h.2] at this
  · have := congrFun h0 ⟨0, by omega⟩
    simp only [bhG₁, Matrix.of_apply, Pi.zero_apply] at this
    revert this h
    fin_cases d <;> fin_cases d' <;> decide

theorem card_partner_inl (m : ℕ) (j : Fin (2 * m)) (t : Fin 3) :
    #(univ.filter (bhPartner m (.inl (j, t)))) = 2 * m - 1 := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [bhPartner, ite_and, Finset.sum_ite_eq, eq_comm (a := j), Finset.sum_ite,
    Finset.filter_ne']

theorem card_partner_inr (m : ℕ) (d : Fin 8) :
    #(univ.filter (bhPartner m (.inr d))) = 1 := by
  rw [card_filter, Fintype.sum_sum_type]
  simp only [bhPartner, ite_false, sum_const_zero, zero_add]
  have key : ∀ d : Fin 8,
      (∑ d' : Fin 8, if d.val % 4 = d'.val % 4 ∧ d ≠ d' then 1 else 0) = 1 := by
    decide
  exact key d

theorem card_partner_ordered (m : ℕ) :
    #((univ : Finset (BHQubit m × BHQubit m)).filter fun p => bhPartner m p.1 p.2) =
      6 * m * (2 * m - 1) + 8 := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [card_partner_inl, card_partner_inr, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- The undetected errors whose effect on output `a` is a flip: partners `x, y` with
`G₁ a x + G₁ a y = 1`. -/
def bhOutPartner (m : ℕ) (a : Fin (2 * m)) (x y : BHQubit m) : Prop :=
  bhPartner m x y ∧ bhG₁ m a x + bhG₁ m a y = 1

instance (m : ℕ) (a : Fin (2 * m)) : DecidableRel (bhOutPartner m a) := fun _ _ => by
  unfold bhOutPartner; infer_instance

theorem card_outPartner_inl (m : ℕ) (a j : Fin (2 * m)) (t : Fin 3) :
    #(univ.filter (bhOutPartner m a (.inl (j, t)))) = if j = a then 2 * m - 1 else 1 := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [bhOutPartner, bhPartner, ne_eq, eq_comm (a := j), bhG₁, of_apply, ite_and, ite_not,
    sum_ite_eq, mem_univ, ↓reduceIte, sum_ite, sum_const_zero, filter_ne', sum_const,
    smul_eq_mul, mul_one, zero_add, false_and, add_zero]
  by_cases h : a = j
  · subst h
    simp only [ite_true]
    rw [filter_true_of_mem, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    intro x hx
    simp [(ne_of_mem_erase hx).symm]
  · simp only [h, ite_false, zero_add]
    rw [card_eq_one]
    refine ⟨a, ?_⟩
    ext x
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_singleton]
    constructor
    · rintro ⟨-, hx⟩
      by_contra hne
      simp [Ne.symm hne] at hx
    · rintro rfl
      exact ⟨h, by simp⟩

theorem card_outPartner_inr (m : ℕ) (a : Fin (2 * m)) (d : Fin 8) :
    #(univ.filter (bhOutPartner m a (.inr d))) = 1 := by
  rw [card_filter, Fintype.sum_sum_type]
  simp only [bhOutPartner, bhPartner, false_and, ite_false, sum_const_zero, zero_add]
  simp only [bhG₁, Matrix.of_apply]
  have key : ∀ d : Fin 8, (∑ d' : Fin 8, if (d.val % 4 = d'.val % 4 ∧ d ≠ d') ∧
      (if d.val < 4 then (1 : F2) else 0) + (if d'.val < 4 then 1 else 0) = 1 then 1 else 0) =
        1 := by
    decide
  exact key d

theorem card_outPartner_ordered (m : ℕ) (a : Fin (2 * m)) :
    #((univ : Finset (BHQubit m × BHQubit m)).filter fun p => bhOutPartner m a p.1 p.2) =
      6 * (2 * m - 1) + 8 := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [← card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [card_outPartner_inl, card_outPartner_inr, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  rw [← Finset.mul_sum, Finset.sum_ite]
  simp [Finset.filter_eq', Finset.filter_ne']
  ring

open Classical in
private theorem bh_filter_logical_eq_pairs (m : ℕ) (hm : 0 < m) :
    (({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah m).C_X.dual ∧ faultVec Φ ∉ (bravyiHaah m).C_Z} :
        Finset (Finset (BHQubit m)))) =
      (univ : Finset (Finset (BHQubit m))).filter fun Φ => ∃ x y, bhPartner m x y ∧ Φ = {x, y} := by
  ext Φ
  simp only [mem_filter, mem_univ, true_and]
  have hdual : ∀ e, e ∈ (bravyiHaah m).C_X.dual ↔ bhG₀ m *ᵥ e = 0 := fun e => by
    rw [show (bravyiHaah m).C_X = (bravyiHaahTriorthogonal m).toCSSCode.C_X from rfl,
      mem_C_X_dual_iff, bravyiHaahTriorthogonal_G₀]
  constructor
  · rintro ⟨h2, hX, -⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    exact ⟨x, y, (bhG₀_mulVec_pair_eq_zero_iff m hxy).1 ((hdual _).1 hX), rfl⟩
  · rintro ⟨x, y, hp, rfl⟩
    have hxy : x ≠ y := fun h => bhPartner_irrefl m x (h ▸ hp)
    have hX : faultVec {x, y} ∈ (bravyiHaah m).C_X.dual :=
      (hdual _).2 ((bhG₀_mulVec_pair_eq_zero_iff m hxy).2 hp)
    refine ⟨card_pair hxy, hX, ?_⟩
    rw [bravyiHaah, notMem_C_Z_iff (bravyiHaahTriorthogonal m) hX, bravyiHaahTriorthogonal_G₁]
    exact bhG₁_mulVec_pair_ne_zero m hm hp

open Classical in
private theorem bh_filter_output_eq_pairs (m : ℕ) (a : Fin (2 * m)) :
    (({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah m).C_X.dual ∧
        (bhG₁ m).row a ⬝ᵥ faultVec Φ = 1} : Finset (Finset (BHQubit m)))) =
      (univ : Finset (Finset (BHQubit m))).filter fun Φ =>
        ∃ x y, bhOutPartner m a x y ∧ Φ = {x, y} := by
  ext Φ
  simp only [mem_filter, mem_univ, true_and]
  have hdual : ∀ e, e ∈ (bravyiHaah m).C_X.dual ↔ bhG₀ m *ᵥ e = 0 := fun e => by
    rw [show (bravyiHaah m).C_X = (bravyiHaahTriorthogonal m).toCSSCode.C_X from rfl,
      mem_C_X_dual_iff, bravyiHaahTriorthogonal_G₀]
  have hrow : ∀ {x y : BHQubit m}, x ≠ y →
      (bhG₁ m).row a ⬝ᵥ faultVec {x, y} = bhG₁ m a x + bhG₁ m a y := fun hxy => by
    have := congrFun (mulVec_faultVec_pair (bhG₁ m) hxy) a
    exact this
  constructor
  · rintro ⟨h2, hX, h1⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 h2
    exact ⟨x, y, ⟨(bhG₀_mulVec_pair_eq_zero_iff m hxy).1 ((hdual _).1 hX), (hrow hxy) ▸ h1⟩,
      rfl⟩
  · rintro ⟨x, y, ⟨hp, h1⟩, rfl⟩
    have hxy : x ≠ y := fun h => bhPartner_irrefl m x (h ▸ hp)
    exact ⟨card_pair hxy, (hdual _).2 ((bhG₀_mulVec_pair_eq_zero_iff m hxy).2 hp),
      (hrow hxy).trans h1⟩

open Classical in
/-- **The weight-two logical errors of the Bravyi–Haah family**: for `k = 2m ≥ 2` outputs, the
code `[[3k + 8, k, 2]]` has `3k(k − 1)/2 + 4 = 3m(2m − 1) + 4` undetected logical `Z` errors of
weight two: two equal positions of two triples (`3 · C(k, 2)`) and the core pairs `{d, d + 4}`
(`4`). For `k = 2, 4` this is Litinski's `7` and `22` (arXiv:1808.02892v3, §3.2). -/
theorem bravyiHaah_card_logical (m : ℕ) (hm : 0 < m) :
    #(({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah m).C_X.dual ∧ faultVec Φ ∉ (bravyiHaah m).C_Z} :
        Finset (Finset (BHQubit m)))) = 3 * m * (2 * m - 1) + 4 := by
  rw [bh_filter_logical_eq_pairs m hm]
  have h := Finset.two_mul_card_pairs (bhPartner m) (bhPartner_symm m) (bhPartner_irrefl m)
  rw [card_partner_ordered] at h
  have h2 : 6 * m * (2 * m - 1) + 8 = 2 * (3 * m * (2 * m - 1) + 4) := by ring
  rw [h2] at h
  convert (Nat.eq_of_mul_eq_mul_left (by norm_num) h)

open Classical in
/-- **Each output of the Bravyi–Haah family** is flipped by `1 + 3k = 6m + 1` undetected
weight-two errors (Bravyi–Haah, arXiv:1209.2426v1, §4, `q_a = (1 + 3k) p² + O(p³)`): the
`3(k − 1)` pairs of equal positions in triple `a` and another triple, and the `4` core
pairs. -/
theorem bravyiHaah_card_output (m : ℕ) (a : Fin (2 * m)) :
    #(({Φ | #Φ = 2 ∧ faultVec Φ ∈ (bravyiHaah m).C_X.dual ∧
        (bhG₁ m).row a ⬝ᵥ faultVec Φ = 1} : Finset (Finset (BHQubit m)))) = 6 * m + 1 := by
  rw [bh_filter_output_eq_pairs m a]
  have hsymm : ∀ x y, bhOutPartner m a x y → bhOutPartner m a y x := fun x y h =>
    ⟨bhPartner_symm m x y h.1, by rw [add_comm]; exact h.2⟩
  have h := Finset.two_mul_card_pairs (bhOutPartner m a) hsymm
    (fun x hx => bhPartner_irrefl m x hx.1)
  rw [card_outPartner_ordered] at h
  have hm : 0 < m := by have := a.pos; omega
  have h2 : 6 * (2 * m - 1) + 8 = 2 * (6 * m + 1) := by omega
  rw [h2] at h
  convert (Nat.eq_of_mul_eq_mul_left (by norm_num) h)

/-- **Total output error of the Bravyi–Haah family to order `p²`**: with `k = 2m ≥ 2`, the
probability that some output is wrong while the syndrome is trivial is
`(3k(k − 1)/2 + 4) p² + O(p³)`. -/
theorem bravyiHaah_logicalZErrProb_expansion (m : ℕ) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    |(bravyiHaah m).logicalZErrProb p - ((3 * m * (2 * m - 1) + 4 : ℕ) : ℝ) * p ^ 2| ≤
      ((6 * m + 8 : ℕ) * ((3 * m * (2 * m - 1) + 4 : ℕ) : ℝ) + 2 ^ (6 * m + 8)) * p ^ 3 := by
  have h := (bravyiHaah m).abs_logicalZErrProb_sub_le (bravyiHaah_zDistGE_two m) hp0 hp1
  rwa [bravyiHaah_card_logical m hm, bravyiHaah_card] at h

/-- **Per-output error of the Bravyi–Haah family to order `p²`** (Bravyi–Haah,
arXiv:1209.2426v1, §4: `q_a = (1 + 3k) p² + O(p³)`, here with `k = 2m`). -/
theorem bravyiHaah_outputErrProb_expansion (m : ℕ) (a : Fin (2 * m)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    |(bravyiHaah m).outputErrProb ((bhG₁ m).row a) p - ((6 * m + 1 : ℕ) : ℝ) * p ^ 2| ≤
      ((6 * m + 8 : ℕ) * ((6 * m + 1 : ℕ) : ℝ) + 2 ^ (6 * m + 8)) * p ^ 3 := by
  have h := (bravyiHaah m).abs_outputErrProb_sub_le (bravyiHaah_zDistGE_two m)
    (f := (bhG₁ m).row a) ((bravyiHaahTriorthogonal m).row_G₁_mem_C_Z_dual a) hp0 hp1
  rwa [bravyiHaah_card_output m a, bravyiHaah_card] at h

/-- **Per-output error after post-selection** (Bravyi–Haah, arXiv:1209.2426v1, §4: the output
error `(1 + 3k) p² + O(p³)` conditioned on acceptance), for `(6m + 8) p ≤ 1/2`. -/
theorem bravyiHaah_postSelected_output_expansion (m : ℕ) (a : Fin (2 * m)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : ((6 * m + 8 : ℕ) : ℝ) * p ≤ 1 / 2) :
    |(bravyiHaah m).outputErrProb ((bhG₁ m).row a) p / (bravyiHaah m).acceptProb p -
        ((6 * m + 1 : ℕ) : ℝ) * p ^ 2| ≤
      2 * (((6 * m + 8 : ℕ) * ((6 * m + 1 : ℕ) : ℝ) + 2 ^ (6 * m + 8)) +
        ((6 * m + 1 : ℕ) : ℝ) * ((6 * m + 8 : ℕ) + (((6 * m + 8 : ℕ) : ℝ) ^ 2 +
          2 ^ (6 * m + 8)))) * p ^ 3 := by
  have h8 : (1 : ℝ) ≤ ((6 * m + 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 6 * m + 8)
  have hp1 : p ≤ 1 := by nlinarith
  have hhalf := bravyiHaah_half_le_acceptProb m hp0 hp1 hp
  exact abs_div_acceptProb_sub_le hp0 hp1 (by positivity) (by positivity) (by positivity)
    (bravyiHaah_outputErrProb_expansion m a hp0 hp1) (bravyiHaah_abs_acceptProb_sub_le m hp0 hp1)
    hhalf

/-- **Total output error after post-selection**, for `k = 2m ≥ 2` and `(6m + 8) p ≤ 1/2`:
`(3k(k − 1)/2 + 4) p² + O(p³)`. -/
theorem bravyiHaah_postSelected_expansion (m : ℕ) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ((6 * m + 8 : ℕ) : ℝ) * p ≤ 1 / 2) :
    |(bravyiHaah m).logicalZErrProb p / (bravyiHaah m).acceptProb p -
        ((3 * m * (2 * m - 1) + 4 : ℕ) : ℝ) * p ^ 2| ≤
      2 * (((6 * m + 8 : ℕ) * ((3 * m * (2 * m - 1) + 4 : ℕ) : ℝ) + 2 ^ (6 * m + 8)) +
        ((3 * m * (2 * m - 1) + 4 : ℕ) : ℝ) * ((6 * m + 8 : ℕ) + (((6 * m + 8 : ℕ) : ℝ) ^ 2 +
          2 ^ (6 * m + 8)))) * p ^ 3 := by
  have h8 : (1 : ℝ) ≤ ((6 * m + 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 6 * m + 8)
  have hp1 : p ≤ 1 := by nlinarith
  have hhalf := bravyiHaah_half_le_acceptProb m hp0 hp1 hp
  exact abs_div_acceptProb_sub_le hp0 hp1 (by positivity) (by positivity) (by positivity)
    (bravyiHaah_logicalZErrProb_expansion m hm hp0 hp1)
    (bravyiHaah_abs_acceptProb_sub_le m hp0 hp1) hhalf

end BravyiHaahGeneral
