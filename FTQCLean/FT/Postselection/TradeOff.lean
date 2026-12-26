/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.ExclusiveLower
import FTQCLean.FT.Postselection.Optimal

/-!
# The trade-off between rejection and failure, for every decoder

Let a decoding problem have a logical operator of weight `d`, and let the faults be independent with
rate `p`. **Every decoder and every rule that rejects syndromes** satisfy, for all `2 j ≤ d`,

  `p ^ j ≤ P(rejected) + 2 P(accepted and fail) / p ^ (d - 2 j)`

(`DistProblem.pow_le_rejected_add`). So if a run is rejected with probability at most `p ^ j / 2`,
it is accepted and fails with probability at least `p ^ (d - j) / 4`
(`DistProblem.acceptedFail_ge`). With `j` close to `(1 - g) d / 2` the exponent of a failure is at
most about `(1 + g) d / 2`: no rule does better than the gap in the exponent. The bounds do not
depend on the number of locations.

`DistProblem.exclusive_pow_le_rejected_add` is the same for exclusive noise, where every operation
of a circuit has several possible errors, as for depolarizing noise.

## The argument

Add the logical operator to the set of faults. The syndrome stays the same, so the decoder and the
rule do the same, but a success becomes a failure. If at least `j` faults lie on the logical
operator, this changes the probability of the fault set by a factor of at least `p ^ (d - 2 j)`. And
at least `j` faults lie on the logical operator with probability at least `p ^ j`.

`Decoding.sum_le_rejected_add` is the abstract form, for a map of a sample space that keeps the
syndrome.

## Comparison

Exchanging the logical classes at a fixed syndrome is also the origin of the symmetry
`P(ΔF) = P(-ΔF) exp ΔF` for the optimal decoder and independent errors, which Chen et al.,
arXiv:2510.05222, use to relate the exponents of rejection and failure. For a given probability of
acceptance the best rule is known: accept the syndromes with the largest posterior probability of
the best class (Chow 1970; English et al., arXiv:2410.07598). The bounds here are explicit, hold for
every decoder and every rule, and need no large-deviation principle. We found no such explicit bound
in the literature.
-/

open Finset Matrix

/-! ### The abstract argument -/

namespace Decoding

open Classical in
/-- **The trade-off for a map `s` of the sample space that keeps the syndrome.** Let `s` be
injective. On the points of positive weight, let it keep rejection, turn every success into a
failure, and change the weight of a point of the event `A` by a factor of at least `r`. Then
`P(A) ≤ P(rejected) + (1 + 1 / r) P(accepted and fail)`. -/
theorem sum_le_rejected_add {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} {s : Ω → Ω}
    {Rej Bad A : Ω → Prop} {r : ℝ} (hW : ∀ x, 0 ≤ W x) (hs : Function.Injective s)
    (hrej : ∀ x, W x ≠ 0 → (Rej (s x) ↔ Rej x)) (hbad : ∀ x, W x ≠ 0 → ¬ Bad x → Bad (s x))
    (hr : 0 < r) (hA : ∀ x, A x → r * W x ≤ W (s x)) :
    ∑ x with A x, W x ≤ ∑ x with Rej x, W x + (1 + 1 / r) * ∑ x with ¬ Rej x ∧ Bad x, W x := by
  have h1 : ∑ x with A x, W x ≤ ∑ x with Rej x, W x + (∑ x with ¬ Rej x ∧ Bad x, W x +
      ∑ x with A x ∧ ¬ Rej x ∧ ¬ Bad x ∧ W x ≠ 0, W x) := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := hW x
    by_cases a : A x <;> by_cases b : Rej x <;> by_cases c : Bad x <;> by_cases d : W x = 0 <;>
      simp [a, b, c, d, this]
  have h2 : r * ∑ x with A x ∧ ¬ Rej x ∧ ¬ Bad x ∧ W x ≠ 0, W x ≤
      ∑ x with ¬ Rej x ∧ Bad x, W x := by
    rw [mul_sum]
    refine (sum_le_sum fun x hx => hA x (mem_filter.1 hx).2.1).trans ?_
    rw [← sum_image (f := W) hs.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun x _ _ => hW x
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨-, -, h3, h4, h5⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, by rwa [hrej x h5], hbad x h5 h4⟩
  have h3 : ∑ x with A x ∧ ¬ Rej x ∧ ¬ Bad x ∧ W x ≠ 0, W x ≤
      1 / r * ∑ x with ¬ Rej x ∧ Bad x, W x := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr, mul_comm]
    exact h2
  linarith

end Decoding

/-! ### Independent faults -/

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
  {P : DistProblem Con Obs ι} {p : ℝ} {ℓ : Finset ι} {j : ℕ}

omit [Fintype ι] in
theorem indicator_symmDiff (A B : Finset ι) :
    F2.indicator (symmDiff A B) = F2.indicator A + F2.indicator B := by
  funext i
  simp only [Pi.add_apply, F2.indicator_apply, mem_symmDiff]
  by_cases h1 : i ∈ A <;> by_cases h2 : i ∈ B <;> simp [h1, h2, CharTwo.add_self_eq_zero]

/-- Exchanging `k ≥ j` faults and `m` places without a fault changes the weight by a factor of at
least `p ^ (m + k - 2 j)`. -/
theorem pow_mul_pow_mul_pow_le {k m : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hj : 2 * j ≤ m + k)
    (hk : j ≤ k) : p ^ (m + k - 2 * j) * (p ^ k * (1 - p) ^ m) ≤ p ^ m * (1 - p) ^ k := by
  have hq : 0 < 1 - p := by linarith
  rcases le_total k m with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    calc p ^ (k + c + k - 2 * j) * (p ^ k * (1 - p) ^ (k + c))
        ≤ p ^ c * (p ^ k * (1 - p) ^ k) := by
          refine mul_le_mul (pow_le_pow_of_le_one hp0.le (by linarith) (by omega))
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le (by linarith) (by omega))
              (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    calc p ^ (m + (m + c) - 2 * j) * (p ^ (m + c) * (1 - p) ^ m)
        ≤ 1 * (p ^ (m + c) * (1 - p) ^ m) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hp0.le (by linarith)) (by positivity)
      _ = p ^ m * (1 - p) ^ m * p ^ c := by ring
      _ ≤ p ^ m * (1 - p) ^ m * (1 - p) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le (by linarith) c) (by positivity)
      _ = _ := by ring

/-- Adding a set `ℓ` with at least `j` faults to the faults changes the probability by a factor of
at least `p ^ (|ℓ| - 2 j)`. -/
theorem pow_mul_faultWeight_le (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hj : 2 * j ≤ #ℓ) {Φ : Finset ι}
    (hΦ : j ≤ #(Φ ∩ ℓ)) :
    p ^ (#ℓ - 2 * j) * faultWeight (fun _ => p) Φ ≤ faultWeight (fun _ => p) (symmDiff Φ ℓ) := by
  have hq : 0 < 1 - p := by linarith
  have hw : ∀ A : Finset ι, faultWeight (fun _ => p) A = p ^ #A * (1 - p) ^ (Fintype.card ι - #A) :=
    fun A => by simp [faultWeight, card_compl]
  have h1 := card_sdiff_add_card_inter Φ ℓ
  have h2 := card_sdiff_add_card_inter ℓ Φ
  rw [inter_comm] at h2
  have h3 : #(symmDiff Φ ℓ) = #(Φ \ ℓ) + #(ℓ \ Φ) :=
    card_union_of_disjoint disjoint_sdiff_sdiff
  have h4 : #(Φ ∪ ℓ) = #(Φ \ ℓ) + #ℓ := by rw [← card_sdiff_add_card]
  have h5 := card_le_univ (Φ ∪ ℓ)
  rw [hw, hw]
  -- common factors
  obtain ⟨a, ha⟩ : ∃ a, a = #(Φ \ ℓ) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = #(Φ ∩ ℓ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = #(ℓ \ Φ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = a + k + m + n := ⟨Fintype.card ι - (a + k + m), by omega⟩
  rw [show #Φ = a + k by omega, show #(symmDiff Φ ℓ) = a + m by omega,
    show Fintype.card ι - (a + k) = n + m by omega, show Fintype.card ι - (a + m) = n + k by omega,
    show #ℓ - 2 * j = m + k - 2 * j by omega]
  have key := pow_mul_pow_mul_pow_le (m := m) (k := k) (j := j) hp0 hp1 (by omega) (by omega)
  calc p ^ (m + k - 2 * j) * (p ^ (a + k) * (1 - p) ^ (n + m))
      = p ^ a * (1 - p) ^ n * (p ^ (m + k - 2 * j) * (p ^ k * (1 - p) ^ m)) := by ring
    _ ≤ p ^ a * (1 - p) ^ n * (p ^ m * (1 - p) ^ k) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- **The trade-off between rejection and failure.** Let `ℓ` be the support of a logical operator,
and let the faults be independent with rate `p ≤ 1/2`. Every decoder `dec` and every set `rej` of
rejected syndromes satisfy `p ^ j ≤ P(rejected) + 2 P(accepted and fail) / p ^ (|ℓ| - 2 j)` for all
`2 j ≤ |ℓ|`. -/
theorem pow_le_rejected_add (hℓ : P.IsLogical (F2.indicator ℓ)) (hj : 2 * j ≤ #ℓ) (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) (dec : Decoder P) (rej : (Con → F2) → Prop) :
    p ^ j ≤ eventProb (faultWeight fun _ => p) (fun Φ => rej (P.H *ᵥ F2.indicator Φ)) +
      2 / p ^ (#ℓ - 2 * j) * eventProb (faultWeight fun _ => p) (fun Φ =>
        ¬ rej (P.H *ᵥ F2.indicator Φ) ∧
          P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) := by
  classical
  have hw0 := faultWeight_nonneg (Loc := ι) (p := fun _ => p) (fun _ => hp0.le)
    fun _ => by linarith
  have hr : 0 < p ^ (#ℓ - 2 * j) := by positivity
  have hsyn : ∀ Φ, P.H *ᵥ F2.indicator (symmDiff Φ ℓ) = P.H *ᵥ F2.indicator Φ := fun Φ => by
    rw [indicator_symmDiff, mulVec_add, hℓ.1, add_zero]
  have h1 := Decoding.sum_le_rejected_add (s := fun Φ => symmDiff Φ ℓ)
    (Rej := fun Φ => rej (P.H *ᵥ F2.indicator Φ))
    (Bad := fun Φ => P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0)
    (A := fun Φ => j ≤ #(Φ ∩ ℓ)) hw0 (symmDiff_left_injective ℓ)
    (fun Φ _ => by rw [hsyn]) (fun Φ _ h => by
      have h' := not_not.1 h
      rw [hsyn, indicator_symmDiff, add_right_comm, mulVec_add, h', zero_add]
      exact hℓ.2) hr fun Φ hΦ => pow_mul_faultWeight_le hp0 hp1 hj hΦ
  simp only [sum_filter_eq_eventProb] at h1
  obtain ⟨E, hE, hk⟩ := exists_subset_card_eq (s := ℓ) (n := j) (by omega)
  have h2 : p ^ j ≤ eventProb (faultWeight fun _ => p) fun Φ => j ≤ #(Φ ∩ ℓ) := by
    have h3 := sum_faultWeight_superset (fun _ : ι => p) E
    rw [prod_const, hk, sum_filter_eq_eventProb] at h3
    rw [← h3]
    exact eventProb_mono hw0 fun Φ hΦ => hk ▸ card_le_card (subset_inter hΦ hE)
  have hF : 0 ≤ eventProb (faultWeight fun _ => p) (fun Φ => ¬ rej (P.H *ᵥ F2.indicator Φ) ∧
    P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) :=
    Finset.sum_nonneg fun Φ _ => hw0 Φ
  have h4 : 1 + 1 / p ^ (#ℓ - 2 * j) ≤ 2 / p ^ (#ℓ - 2 * j) := by
    have h5 : 1 ≤ 1 / p ^ (#ℓ - 2 * j) :=
      one_le_one_div hr (pow_le_one₀ hp0.le (by linarith))
    have h6 : 2 / p ^ (#ℓ - 2 * j) = 1 / p ^ (#ℓ - 2 * j) + 1 / p ^ (#ℓ - 2 * j) := by ring
    linarith
  exact h2.trans (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 hF)))

/-- **No rejection rule beats the exponent of the gap.** If a rule rejects with probability at most
`p ^ j / 2`, a run is accepted and fails with probability at least `p ^ (|ℓ| - j) / 4`, for every
decoder. -/
theorem acceptedFail_ge (hℓ : P.IsLogical (F2.indicator ℓ)) (hj : 2 * j ≤ #ℓ) (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) (dec : Decoder P) (rej : (Con → F2) → Prop)
    (hR : eventProb (faultWeight fun _ => p) (fun Φ => rej (P.H *ᵥ F2.indicator Φ)) ≤ p ^ j / 2) :
    p ^ (#ℓ - j) / 4 ≤ eventProb (faultWeight fun _ => p) (fun Φ =>
      ¬ rej (P.H *ᵥ F2.indicator Φ) ∧
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) := by
  have h := pow_le_rejected_add hℓ hj hp0 hp1 dec rej
  set F := eventProb (faultWeight fun _ => p) (fun Φ => ¬ rej (P.H *ᵥ F2.indicator Φ) ∧
    P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0)
  have hr : 0 < p ^ (#ℓ - 2 * j) := by positivity
  have h1 : p ^ j / 2 ≤ 2 / p ^ (#ℓ - 2 * j) * F := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hr] at h1
  have h2 : p ^ (#ℓ - j) = p ^ j * p ^ (#ℓ - 2 * j) := by
    rw [← pow_add]; congr 1; omega
  rw [h2]
  linarith

/-- **A small failure probability forces rejections.** If a run is accepted and fails with
probability at most `p ^ (|ℓ| - j) / 4`, the rule rejects with probability at least `p ^ j / 2`. -/
theorem rejected_ge (hℓ : P.IsLogical (F2.indicator ℓ)) (hj : 2 * j ≤ #ℓ) (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) (dec : Decoder P) (rej : (Con → F2) → Prop)
    (hF : eventProb (faultWeight fun _ => p) (fun Φ => ¬ rej (P.H *ᵥ F2.indicator Φ) ∧
        P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) ≤
      p ^ (#ℓ - j) / 4) :
    p ^ j / 2 ≤ eventProb (faultWeight fun _ => p) (fun Φ => rej (P.H *ᵥ F2.indicator Φ)) := by
  have h := pow_le_rejected_add hℓ hj hp0 hp1 dec rej
  have hr : 0 < p ^ (#ℓ - 2 * j) := by positivity
  have h2 : p ^ (#ℓ - j) = p ^ j * p ^ (#ℓ - 2 * j) := by
    rw [← pow_add]; congr 1; omega
  have h3 := mul_le_mul_of_nonneg_left hF (div_nonneg zero_le_two hr.le)
  have h4 : 2 / p ^ (#ℓ - 2 * j) * (p ^ (#ℓ - j) / 4) = p ^ j / 2 := by
    rw [h2]; field_simp; norm_num
  linarith

/-! ### Exclusive noise -/

section Exclusive

variable {Site : Type*} [Fintype Site] [DecidableEq Site] {σ : ι → Site} {q : ι → ℝ}

/-- Exchange the faults of `ℓ` with "no fault" in a choice of one mechanism per site. -/
noncomputable def toggle (σ : ι → Site) (ℓ : Finset ι) (c : Site → Option ι) (s : Site) :
    Option ι :=
  match choiceOf σ ℓ s with
  | none => c s
  | some μ => if c s = none then some μ else if c s = some μ then none else c s

omit [Fintype ι] [Fintype Site] in
theorem toggle_toggle (ℓ : Finset ι) (c : Site → Option ι) :
    toggle σ ℓ (toggle σ ℓ c) = c := by
  funext s
  unfold toggle
  cases choiceOf σ ℓ s with
  | none => rfl
  | some μ =>
    by_cases h1 : c s = none
    · simp [h1]
    · by_cases h2 : c s = some μ <;> simp [h1, h2]

omit [Fintype ι] [Fintype Site] in
theorem toggle_of_mem (hinj : Set.InjOn σ ℓ) (c : Site → Option ι) {μ : ι} (hμ : μ ∈ ℓ) :
    toggle σ ℓ c (σ μ) =
      if c (σ μ) = none then some μ else if c (σ μ) = some μ then none else c (σ μ) := by
  unfold toggle
  rw [choiceOf_of_mem hinj hμ]

omit [Fintype ι] [Fintype Site] in
theorem toggle_of_notMem (c : Site → Option ι) {s : Site} (hs : ∀ l ∈ ℓ, σ l ≠ s) :
    toggle σ ℓ c s = c s := by
  unfold toggle
  rw [choiceOf_of_not_mem hs]

/-- All faults of a set `E` with at most one fault per site occur together with probability at least
the product of their rates. -/
theorem prod_le_sum_superset (hq0 : ∀ l, 0 ≤ q l) (hq1 : ∀ s, ∑ l with σ l = s, q l ≤ 1)
    {E : Finset ι} (hinj : Set.InjOn σ E) :
    ∏ l ∈ E, q l ≤ ∑ c : Site → Option ι with E ⊆ choicePath σ c, ∏ s, siteProb σ q s (c s) := by
  classical
  have hc : ∀ c : Site → Option ι,
      (if E ⊆ choicePath σ c then ∏ s, siteProb σ q s (c s) else 0) =
        ∏ s, siteProb σ q s (c s) *
          (if ∀ l ∈ E, σ l = s → c s = some l then (1 : ℝ) else 0) := fun c => by
    rw [prod_mul_distrib, Fintype.prod_boole]
    have hiff : E ⊆ choicePath σ c ↔ ∀ s, ∀ l ∈ E, σ l = s → c s = some l :=
      ⟨fun h s l hl hs => hs ▸ mem_choicePath.1 (h hl),
        fun h l hl => mem_choicePath.2 (h _ l hl rfl)⟩
    by_cases h : E ⊆ choicePath σ c
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h), mul_one]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), mul_zero]
  rw [sum_filter, sum_congr rfl fun c _ => hc c]
  rw [← Fintype.prod_sum (fun s o => siteProb σ q s o *
    (if ∀ l ∈ E, σ l = s → o = some l then (1 : ℝ) else 0)), ← prod_fiberwise E σ q]
  refine prod_le_prod₀ (fun s _ => prod_nonneg fun l _ => hq0 l) fun s _ => ?_
  have hterm : ∀ o, 0 ≤ siteProb σ q s o *
      (if ∀ l ∈ E, σ l = s → o = some l then (1 : ℝ) else 0) := fun o =>
    mul_nonneg (siteProb_nonneg hq0 hq1 s o) (by split_ifs <;> norm_num)
  by_cases h : ∃ l ∈ E, σ l = s
  · obtain ⟨l, hl, rfl⟩ := h
    have hfil : E.filter (fun l' => σ l' = σ l) = {l} := by
      ext l'
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => hinj h.1 hl h.2, by rintro rfl; exact ⟨hl, rfl⟩⟩
    rw [hfil, prod_singleton]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun o _ => hterm o) (mem_univ (some l)))
    have hcond : ∀ l' ∈ E, σ l' = σ l → some l = some l' := fun l' hl' h =>
      congrArg some (hinj hl hl' h.symm)
    rw [ite_eq_left hcond, mul_one]
    simp [siteProb]
  · push Not at h
    rw [filter_eq_empty_iff.2 fun l hl => h l hl, prod_empty]
    refine le_of_eq ((sum_siteProb (σ := σ) (q := q) s).symm.trans (sum_congr rfl fun o _ => ?_))
    have hcond : ∀ l ∈ E, σ l = s → o = some l := fun l hl h' => absurd h' (h l hl)
    rw [ite_eq_left hcond, mul_one]

/-- **The trade-off between rejection and failure for exclusive noise.** Every site of a circuit
independently has one of its faults or none. Let `ℓ` be the support of a logical operator with at
most one fault per site, each of rate `p ≤ 1/2`, and let the other faults of these sites have rate
`0`. Then the bound of `pow_le_rejected_add` holds, for every decoder and every rule. -/
theorem exclusive_pow_le_rejected_add (hq0 : ∀ l, 0 ≤ q l)
    (hq1 : ∀ s, ∑ l with σ l = s, q l ≤ 1) (hinj : Set.InjOn σ ℓ) (hqp : ∀ μ ∈ ℓ, q μ = p)
    (hother : ∀ μ ∈ ℓ, ∀ ν, σ ν = σ μ → ν ≠ μ → q ν = 0)
    (hℓ : P.IsLogical (F2.indicator ℓ)) (hj : 2 * j ≤ #ℓ) (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 2) (dec : Decoder P) (rej : (Con → F2) → Prop) :
    p ^ j ≤ eventProb (exclusiveWeight σ q) (fun Φ => rej (P.H *ᵥ F2.indicator Φ)) +
      2 / p ^ (#ℓ - 2 * j) * eventProb (exclusiveWeight σ q) (fun Φ =>
        ¬ rej (P.H *ᵥ F2.indicator Φ) ∧
          P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) := by
  classical
  have hq : 0 < 1 - p := by linarith
  have hr : 0 < p ^ (#ℓ - 2 * j) := by positivity
  set W : (Site → Option ι) → ℝ := fun c => ∏ s, siteProb σ q s (c s) with hWdef
  have hW0 : ∀ c, 0 ≤ W c := fun c => prod_nonneg fun s _ => siteProb_nonneg hq0 hq1 s _
  have hev : ∀ E : Finset ι → Prop, eventProb (exclusiveWeight σ q) E =
      ∑ c with E (choicePath σ c), W c := fun E => by
    rw [← sum_filter_eq_eventProb, sum_exclusiveWeight, sum_filter]
  -- the probabilities at a site of `ℓ`
  have hsite : ∀ μ ∈ ℓ, ∑ l with σ l = σ μ, q l = p := fun μ hμ => by
    rw [sum_eq_single_of_mem μ (by simp) fun ν hν hne =>
      hother μ hμ ν (mem_filter.1 hν).2 hne, hqp μ hμ]
  have hnone : ∀ μ ∈ ℓ, siteProb σ q (σ μ) none = 1 - p := fun μ hμ => by
    simp only [siteProb, hsite μ hμ]
  have hsome : ∀ μ ∈ ℓ, siteProb σ q (σ μ) (some μ) = p := fun μ hμ => by
    simp only [siteProb, ite_true, hqp μ hμ]
  have hbadsite : ∀ μ ∈ ℓ, ∀ o, o ≠ none → o ≠ some μ → siteProb σ q (σ μ) o = 0 := by
    intro μ hμ o h1 h2
    obtain ⟨ν, rfl⟩ := Option.ne_none_iff_exists'.1 h1
    simp only [siteProb]
    split_ifs with h
    · exact hother μ hμ ν h fun h' => h2 (h' ▸ rfl)
    · rfl
  -- points of positive weight
  have hpos : ∀ c, W c ≠ 0 → ∀ μ ∈ ℓ, c (σ μ) = none ∨ c (σ μ) = some μ := by
    intro c hc μ hμ
    by_contra h
    push Not at h
    exact hc (prod_eq_zero (mem_univ (σ μ)) (hbadsite μ hμ _ h.1 h.2))
  have hpath : ∀ c, W c ≠ 0 →
      choicePath σ (toggle σ ℓ c) = symmDiff (choicePath σ c) ℓ := by
    intro c hc
    ext l
    rw [mem_symmDiff, mem_choicePath, mem_choicePath]
    by_cases hl : l ∈ ℓ
    · rw [toggle_of_mem hinj c hl]
      rcases hpos c hc l hl with h | h <;> simp [h, hl]
    · by_cases hs : ∃ μ ∈ ℓ, σ μ = σ l
      · obtain ⟨μ, hμ, hs⟩ := hs
        have hne : l ≠ μ := fun h => hl (h ▸ hμ)
        have h1 := toggle_of_mem hinj c hμ
        have h2 := hpos c hc μ hμ
        rw [hs] at h1 h2
        rw [h1]
        rcases h2 with h | h <;> simp [h, hl, Ne.symm hne]
      · push Not at hs
        rw [toggle_of_notMem c hs]
        simp [hl]
  -- the weight in terms of the sites of `ℓ`
  have hsplit : ∀ c, W c = (∏ μ ∈ ℓ, siteProb σ q (σ μ) (c (σ μ))) *
      ∏ s ∈ (ℓ.image σ)ᶜ, siteProb σ q s (c s) := fun c => by
    change ∏ s, siteProb σ q s (c s) = _
    rw [← prod_mul_prod_compl (ℓ.image σ), prod_image hinj]
  have hA : ∀ c, j ≤ #(choicePath σ c ∩ ℓ) →
      p ^ (#ℓ - 2 * j) * W c ≤ W (toggle σ ℓ c) := by
    intro c hc
    by_cases h0 : W c = 0
    · rw [h0, mul_zero]
      exact hW0 _
    have h1 := hpos c h0
    have hin : ∏ μ ∈ ℓ, siteProb σ q (σ μ) (c (σ μ)) =
        p ^ #(ℓ.filter fun μ => c (σ μ) = some μ) *
          (1 - p) ^ #(ℓ.filter fun μ => ¬ c (σ μ) = some μ) := by
      rw [← prod_const, ← prod_const, ← prod_filter_mul_prod_filter_not ℓ
        (fun μ => c (σ μ) = some μ)]
      congr 1
      · refine prod_congr rfl fun μ hμ => ?_
        obtain ⟨hμ, h⟩ := mem_filter.1 hμ
        rw [h, hsome μ hμ]
      · refine prod_congr rfl fun μ hμ => ?_
        obtain ⟨hμ, h⟩ := mem_filter.1 hμ
        rw [(h1 μ hμ).resolve_right h, hnone μ hμ]
    have hin' : ∏ μ ∈ ℓ, siteProb σ q (σ μ) (toggle σ ℓ c (σ μ)) =
        (1 - p) ^ #(ℓ.filter fun μ => c (σ μ) = some μ) *
          p ^ #(ℓ.filter fun μ => ¬ c (σ μ) = some μ) := by
      rw [← prod_const, ← prod_const, ← prod_filter_mul_prod_filter_not ℓ
        (fun μ => c (σ μ) = some μ)]
      congr 1
      · refine prod_congr rfl fun μ hμ => ?_
        obtain ⟨hμ, h⟩ := mem_filter.1 hμ
        rw [toggle_of_mem hinj c hμ, h]
        simp [hnone μ hμ]
      · refine prod_congr rfl fun μ hμ => ?_
        obtain ⟨hμ, h⟩ := mem_filter.1 hμ
        rw [toggle_of_mem hinj c hμ, (h1 μ hμ).resolve_right h]
        simp [hsome μ hμ]
    have hout : ∏ s ∈ (ℓ.image σ)ᶜ, siteProb σ q s (toggle σ ℓ c s) =
        ∏ s ∈ (ℓ.image σ)ᶜ, siteProb σ q s (c s) := by
      refine prod_congr rfl fun s hs => ?_
      rw [toggle_of_notMem c fun l hl h => mem_compl.1 hs (mem_image.2 ⟨l, hl, h⟩)]
    have hk : ℓ.filter (fun μ => c (σ μ) = some μ) = choicePath σ c ∩ ℓ := by
      ext μ
      rw [mem_filter, mem_inter, mem_choicePath, and_comm]
    have hcard := card_filter_add_card_filter_not (s := ℓ) fun μ => c (σ μ) = some μ
    rw [hk] at hcard hin hin'
    rw [hsplit c, hsplit (toggle σ ℓ c), hin, hin', hout, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun s _ => siteProb_nonneg hq0 hq1 s _)
    have hkey := pow_mul_pow_mul_pow_le (j := j) (k := #(choicePath σ c ∩ ℓ))
      (m := #(ℓ.filter fun μ => ¬ c (σ μ) = some μ)) hp0 hp1 (by omega) hc
    rw [mul_comm ((1 - p) ^ _)]
    rwa [show #ℓ - 2 * j = #(ℓ.filter fun μ => ¬ c (σ μ) = some μ) +
      #(choicePath σ c ∩ ℓ) - 2 * j by omega]
  have hsyn : ∀ c, W c ≠ 0 → P.H *ᵥ F2.indicator (choicePath σ (toggle σ ℓ c)) =
      P.H *ᵥ F2.indicator (choicePath σ c) := fun c hc => by
    rw [hpath c hc, indicator_symmDiff, mulVec_add, hℓ.1, add_zero]
  have h1 := Decoding.sum_le_rejected_add (W := W) (s := toggle σ ℓ)
    (Rej := fun c => rej (P.H *ᵥ F2.indicator (choicePath σ c)))
    (Bad := fun c => P.L *ᵥ (F2.indicator (choicePath σ c) +
      dec.decode (P.H *ᵥ F2.indicator (choicePath σ c))) ≠ 0)
    (A := fun c => j ≤ #(choicePath σ c ∩ ℓ)) hW0
    (Function.LeftInverse.injective (toggle_toggle ℓ)) (fun c hc => by rw [hsyn c hc])
    (fun c hc h => by
      have h' := not_not.1 h
      rw [hsyn c hc, hpath c hc, indicator_symmDiff, add_right_comm, mulVec_add, h', zero_add]
      exact hℓ.2) hr hA
  have h2 : p ^ j ≤ ∑ c with j ≤ #(choicePath σ c ∩ ℓ), W c := by
    obtain ⟨E, hE, hk⟩ := exists_subset_card_eq (s := ℓ) (n := j) (by omega)
    have h3 := prod_le_sum_superset hq0 hq1 (hinj.mono (coe_subset.2 hE))
    rw [prod_congr rfl fun μ hμ => hqp μ (hE hμ), prod_const, hk] at h3
    refine h3.trans (sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => hW0 c)
    exact mem_filter.2 ⟨mem_univ _,
      hk ▸ card_le_card (subset_inter (mem_filter.1 hc).2 hE)⟩
  have hF : 0 ≤ eventProb (exclusiveWeight σ q) (fun Φ =>
    ¬ rej (P.H *ᵥ F2.indicator Φ) ∧
      P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) :=
    Finset.sum_nonneg fun Φ _ => (isLocalStochastic_exclusiveWeight hq0 hq1).nonneg Φ
  have h4 : 1 + 1 / p ^ (#ℓ - 2 * j) ≤ 2 / p ^ (#ℓ - 2 * j) := by
    have h5 : 1 ≤ 1 / p ^ (#ℓ - 2 * j) :=
      one_le_one_div hr (pow_le_one₀ hp0.le (by linarith))
    have h6 : 2 / p ^ (#ℓ - 2 * j) = 1 / p ^ (#ℓ - 2 * j) + 1 / p ^ (#ℓ - 2 * j) := by ring
    linarith
  rw [hev] at hF ⊢
  rw [hev]
  have h5 := (h2.trans_eq (by congr!)).trans (h1.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right h4
    (sum_nonneg fun c _ => hW0 c))))
  convert h5

end Exclusive

end DistProblem
