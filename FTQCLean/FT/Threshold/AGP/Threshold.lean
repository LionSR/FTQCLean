/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.MalignantCount
import FTQCLean.FT.Threshold.ThresholdValue

/-!
# The threshold `p_T ≥ 2.7 × 10⁻⁵` from the malignant pairs of the AGP `CNOT` exRec

Gottesman (§14.7.4) quotes the threshold `p_T ≥ 2.7 × 10⁻⁵` for the `[[7, 1, 3]]` code, obtained
"by counting malignant sets carefully", and uses `p_T = 2.7 × 10⁻⁵` in Table 14.1. The count is
that of Aliferis, Gottesman and Preskill (AGP, arXiv:quant-ph/0504218, §8): the largest extended
rectangle, the `CNOT` exRec with Steane error correction and verified ancillas, has `575`
locations and `A = 35 235` malignant pairs (`AGP.card_malignantPairs`). This file draws the
threshold from it.

1. **Eq. (14.32) for the AGP exRec.** Under local stochastic noise of rates at most `q` on its
   `575` locations, the probability that the faults contain a malignant set is at most
   `35235 q² + C(575, 3) q³` (`AGP.sum_malignant_le`): the malignant pairs are counted exactly,
   every triple is counted as malignant, and no single location is malignant.
2. **The bound with post-selection** (AGP §8.3): conditioning on the acceptance of the `8` verified
   ancillas of the exRec, each rejected with probability at most `50 q`, divides by `(1 - 50 q)⁸`;
   `AGP.bound q = (35235 q² + C(575, 3) q³) / (1 - 50 q)⁸`. For `q ≤ 1 / 36500` it is below
   `36500 q²` (`AGP.bound_lt`), so its positive fixed point exceeds `1 / 36500 ≈ 2.7397 × 10⁻⁵`
   (`AGP.lt_of_bound_eq`); AGP state `2.73 × 10⁻⁵`.
3. **The threshold** (Definition 14.10): a family of protocols each of whose levels reduces the
   rate by this bound, and multiplies the number of locations by a bounded factor, has threshold at
   least `1 / 36500`, hence above `2.73 × 10⁻⁵` and above the book's `2.7 × 10⁻⁵`
   (`AGP.threshold_ge`, `AGP.threshold_gt`).

**Scope restriction (level reduction with post-selection):** the reduction of a level by the
bound, AGP's Theorem 2 together with the Bayes factor of the post-selected ancillas (AGP §§5,
8.3), is a hypothesis of `AGP.threshold_ge` and `AGP.threshold_gt`; the library's level
reduction (`FTQCLean.FT.Threshold.LevelReduction`) is stated for gadgets without rejection. The
count `A = 35 235` and the bound of the first item are proved.

## Main statements

* `AGP.card_malignantPairs_powersetCard`: `35 235` malignant sets of two locations.
* `AGP.sum_malignant_le`: eq. (14.32) for the AGP `CNOT` exRec.
* `AGP.bound_lt`, `AGP.lt_of_bound_eq`: the bound and its fixed point.
* `AGP.threshold_ge`, `AGP.threshold_gt`: the threshold.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218, §8.3 and Theorem 3; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), eq. (14.32), §14.7.4,
Table 14.1.
-/

universe u v w x

namespace AGP

open Finset

/-! ### Malignant sets of two locations -/

/-- A superset of a malignant set of locations is malignant: the faults may act trivially on the
added locations. -/
theorem IsMalignant.mono {S T : Finset ℕ} (hST : S ⊆ T) (h : IsMalignant S) : IsMalignant T := by
  obtain ⟨uX, uZ, φX, φZ, huX, huZ, hs, hrest⟩ := h
  exact ⟨uX, uZ, φX, φZ, huX, huZ, fun l hl => hs l fun h => hl (hST h), hrest⟩

/-- The empty set of locations is not malignant. -/
theorem not_isMalignant_empty : ¬ IsMalignant ∅ := fun h =>
  not_isMalignant_singleton (a := 0) (by decide) (h.mono (empty_subset _))

/-- Ordered pairs `a < b` below `n` correspond to the sets of two elements below `n`. -/
theorem card_filter_lt_eq_card_powersetCard (n : ℕ) (P : Finset ℕ → Prop) [DecidablePred P] :
    ((range n ×ˢ range n).filter fun q => q.1 < q.2 ∧ P {q.1, q.2}).card =
      (((range n).powersetCard 2).filter P).card := by
  refine card_bij (fun q _ => ({q.1, q.2} : Finset ℕ)) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_product, mem_range] at hq
    obtain ⟨⟨ha, hb⟩, hlt, hP⟩ := hq
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun y hy => ?_, card_pair hlt.ne⟩, hP⟩
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl <;> simpa
  · intro q hq q' hq' h
    simp only [mem_filter] at hq hq'
    have h1 := h ▸ mem_insert_self q.1 {q.2}
    have h2 := h ▸ mem_insert_of_mem (mem_singleton_self q.2)
    have h3 := h.symm ▸ mem_insert_self q'.1 {q'.2}
    have h4 := h.symm ▸ mem_insert_of_mem (mem_singleton_self q'.2)
    simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
    exact Prod.ext (by omega) (by omega)
  · intro S hS
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    have ha := mem_range.mp (hsub (mem_insert_self a {b}))
    have hb := mem_range.mp (hsub (mem_insert_of_mem (mem_singleton_self b)))
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hb⟩, hlt,
        (mem_filter.mp hS).2⟩, rfl⟩
    · refine ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hb, mem_range.mpr ha⟩, hlt,
        ?_⟩, pair_comm b a⟩
      rw [pair_comm]
      exact (mem_filter.mp hS).2

/-- Sets of `k` locations of `Fin n` correspond to sets of `k` elements below `n`. -/
theorem card_filter_powersetCard_fin (n k : ℕ) (P : Finset ℕ → Prop) [DecidablePred P] :
    (((univ : Finset (Fin n)).powersetCard k).filter fun S => P (S.map Fin.valEmbedding)).card =
      (((range n).powersetCard k).filter P).card := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, powersetCard_map, filter_map, card_map]
  rfl

open scoped Classical in
/-- **AGP's count as sets**: `35 235` of the sets of two locations of the `CNOT` exRec are
malignant (AGP §8.3, `A = 35 235`). -/
theorem card_malignantPairs_powersetCard :
    (((range 575).powersetCard 2).filter IsMalignant).card = 35235 := by
  rw [← card_filter_lt_eq_card_powersetCard, card_malignantPairs]

/-- A malignant set of locations of `Fin n`, for `n ≤ 575`, has at least two elements. -/
theorem two_le_card_of_isMalignant {n : ℕ} (hn : n ≤ 575) {Φ : Finset (Fin n)}
    (h : IsMalignant (Φ.map Fin.valEmbedding)) : 2 ≤ #Φ := by
  by_contra hlt
  rcases Nat.lt_succ_iff.mp (not_le.mp hlt) |>.lt_or_eq with h0 | h1
  · rw [Nat.lt_one_iff, card_eq_zero] at h0
    subst h0
    exact not_isMalignant_empty h
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
    rw [map_singleton] at h
    exact not_isMalignant_singleton (by simp only [Fin.valEmbedding_apply]; omega) h

open scoped Classical in
/-- **Eq. (14.32) for the AGP `CNOT` exRec** (Gottesman, Section 14.5.1; AGP §8.3): under local
stochastic noise of rates at most `q` on the `575` locations, the probability that the faults
contain a malignant set of locations is at most `35235 q² + C(575, 3) q³`. -/
theorem sum_malignant_le {w : Finset (Fin 575) → ℝ} {p : Fin 575 → ℝ}
    (hw : IsLocalStochastic w p) {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ l, p l ≤ q) :
    ∑ Φ with IsMalignant (Φ.map Fin.valEmbedding), w Φ ≤
      35235 * q ^ 2 + (Nat.choose 575 3 : ℝ) * q ^ 3 := by
  have h := hw.sum_mal_le_truncated univ 1 (fun Φ => IsMalignant (Φ.map Fin.valEmbedding))
    (fun Φ hΦ => by rw [inter_univ]; exact two_le_card_of_isMalignant le_rfl hΦ)
    (fun Φ hΦ => by rwa [inter_univ]) (A := 575) (by simp) hq0 hq
  rw [card_filter_powersetCard_fin 575 (1 + 1) IsMalignant, card_malignantPairs_powersetCard]
    at h
  exact h

theorem choose_575_three : Nat.choose 575 3 = 31519775 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  rfl

/-! ### The bound and its fixed point -/

/-- **AGP's bound on a bad `CNOT` exRec** with post-selected ancillas (AGP §8.3): the count of
`AGP.sum_malignant_le` divided by the probability `(1 - 50 q)⁸` that the `8` verified ancillas of
the exRec, each with `50` locations, are accepted. -/
noncomputable def bound (q : ℝ) : ℝ :=
  (35235 * q ^ 2 + (Nat.choose 575 3 : ℝ) * q ^ 3) / (1 - 50 * q) ^ 8

/-- Bernoulli's inequality for the denominator: `(1 - 50 q)⁸ ≥ 1 - 400 q`. -/
theorem one_sub_le_pow {q : ℝ} (hq : q ≤ 1 / 50) : 1 - 400 * q ≤ (1 - 50 * q) ^ 8 := by
  have h := one_add_mul_le_pow (a := -(50 * q)) (by linarith) 8
  push_cast at h
  linarith

/-- **The bound is below `36500 q²`** for `0 < q ≤ 1 / 36500`. -/
theorem bound_lt {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 36500) : bound q < 36500 * q ^ 2 := by
  have hb := one_sub_le_pow (q := q) (by linarith)
  have hpos : 0 < (1 - 50 * q) ^ 8 := by linarith
  rw [bound, choose_575_three, div_lt_iff₀ hpos, Nat.cast_ofNat]
  have hq2 : 0 < q ^ 2 := by positivity
  have h1 : 35235 + (31519775 : ℝ) * q < 36500 * (1 - 400 * q) := by linarith
  have h2 : 36500 * (1 - 400 * q) * q ^ 2 ≤ 36500 * q ^ 2 * (1 - 50 * q) ^ 8 := by nlinarith
  have h3 := mul_lt_mul_of_pos_right h1 hq2
  linarith

theorem bound_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 36500) : bound q ≤ 36500 * q ^ 2 := by
  rcases eq_or_lt_of_le hq0 with rfl | hq0'
  · rw [bound, choose_575_three]
    norm_num
  · exact (bound_lt hq0' hq).le

/-- **The fixed point** (AGP §8.3: "`ε₀ ≥ 1 / A'' ≈ 2.73 × 10⁻⁵`"): a positive fixed point of the
bound exceeds `1 / 36500 ≈ 2.7397 × 10⁻⁵`. -/
theorem lt_of_bound_eq {p : ℝ} (hp0 : 0 < p) (h : bound p = p) : 1 / 36500 < p := by
  by_contra hle
  have hle' : p ≤ 1 / 36500 := not_lt.mp hle
  have h1 := bound_lt hp0 hle'
  rw [h] at h1
  nlinarith

/-- Below `1 / 36500` the bound contracts. -/
theorem bound_lt_self {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 36500) : bound p < p := by
  have h := bound_lt hp0 hp
  nlinarith

/-! ### The threshold -/

/-- **`p_T ≥ 1 / 36500` for the AGP protocol** (Definition 14.10; AGP Theorem 3): a family of
protocols each of whose levels reduces the rate `q` to the bound of the AGP `CNOT` exRec, and
multiplies the number of locations by a bounded factor, has threshold at least `1 / 36500`.

**Scope restriction (level reduction with post-selection):** the level reduction `hred` is a
hypothesis (AGP Theorem 2 with the Bayes factor of AGP §8.3); see the module docstring. -/
theorem threshold_ge (F : ProtocolFamily.{u, v, w, x})
    (hred : ∀ (I : Type) [Fintype I] (C : F.Circ) k q, 0 ≤ q → q < 1 / 36500 →
      LevelReduces I (F.tower C (k + 1)) (F.tower C k) q (bound q))
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k)) :
    1 / 36500 ≤ F.threshold := by
  have h := F.min_one_inv_le_threshold (c := 36500) (by norm_num)
    (fun I _ C k q hq hq' => (hred I C k q hq hq').mono_right (bound_le hq hq'.le)) hB1 hB
  rwa [min_eq_right (by norm_num)] at h

/-- **`p_T > 2.73 × 10⁻⁵`** (AGP §8.3, Theorem 3; Gottesman §14.7.4 and Table 14.1:
`p_T = 2.7 × 10⁻⁵`) for a family of protocols whose levels reduce the rate by the bound of the
AGP `CNOT` exRec.

**Scope restriction (level reduction with post-selection):** the level reduction `hred` is a
hypothesis; see the module docstring. -/
theorem threshold_gt (F : ProtocolFamily.{u, v, w, x})
    (hred : ∀ (I : Type) [Fintype I] (C : F.Circ) k q, 0 ≤ q → q < 1 / 36500 →
      LevelReduces I (F.tower C (k + 1)) (F.tower C k) q (bound q))
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k)) :
    273 / 10000000 < F.threshold :=
  lt_of_lt_of_le (by norm_num) (threshold_ge F hred hB1 hB)

end AGP
