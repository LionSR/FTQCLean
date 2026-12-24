/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicFactories

/-!
# Leading-order expansions of the error probabilities of a CSS code

Under independent `Z` errors of rate `p` on `n` qubits, the probabilities that a CSS code accepts
(`CSSCode.acceptProb`) and that it accepts a nontrivial logical error
(`CSSCode.logicalZErrProb`) are exact sums over fault paths. This file expands them to leading
order with explicit remainders, for an arbitrary CSS code: an event on fault paths that only
occurs for at least `d` faults has probability `N_d p^d + O(p^{d+1})`, with `N_d` the number of
fault paths of weight `d` in the event, and the acceptance probability is `1 − n p + O(p²)` once
every single fault is detected.

Source: S. Bravyi, J. Haah, *Magic state distillation with low overhead*, PRA 86 (2012) 052329,
arXiv:1209.2426v1, §4 and Appendix `app49`, where these expansions are used.

## Main definitions

* `CSSCode.outputErrProb C f p`: the probability that the syndrome is trivial and the `Z` error
  anticommutes with the logical `X(f)`, so that the output read by `f` is wrong.

## Main statements

* `CSSCode.abs_sum_faultWeight_sub_le_pow`: an event of fault paths of weight at least `d` has
  probability `N_d p^d + O(p^{d+1})`; `CSSCode.abs_sum_faultWeight_sub_le` is the case `d = 2`.
* `CSSCode.abs_acceptProb_sub_le`: `P_s = 1 − n p + O(p²)` when single faults are detected.
* `CSSCode.abs_logicalZErrProb_sub_le`, `CSSCode.abs_outputErrProb_sub_le`: the total and
  per-output undetected error, to order `p²`; `CSSCode.abs_logicalZErrProb_sub_le_pow`: to order
  `p^d` for a code of `Z`-distance at least `d`.
* `CSSCode.abs_div_acceptProb_sub_le`, `CSSCode.abs_div_acceptProb_sub_le_pow`: the same for the
  errors conditioned on acceptance.
* `Finset.two_mul_card_pairs`: unordered pairs counted by ordered ones.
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
