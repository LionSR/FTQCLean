/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.LeadingRisk

/-!
# Exact low-rate recovery for one-site rivals

Suppose every single site can be erased, but a fixed syndrome
has distinct actions arising from every site. When the rates
sum to at most one, an optimal recovery protects a site of
largest rate. Its exact minimax error is the sum of all other
rates, with no correction term for multiple faults.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise Capacity FinitePacking QCode

namespace StabCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι} {V : Encoder S.codeSpace B} {D : KrausFamily (ι → F2) B}
    {U : ι → Pauli ι} {p : ι → ℝ} {r : ℝ}

/-- Protect a fixed region and pay the marginal fault rates elsewhere. -/
theorem decoder_protecting [Nonempty B] (V : Encoder S.codeSpace B) (p : ι → ℝ)
    {R : Finset ι} (hR : S.codeSpace.Detects (supportedOperators (fun _ : ι => F2) R)) :
    ∃ D, D.IsTP ∧ HandlesMasks V id (fun A => ∏ i ∈ A, p i) D (∑ i ∈ Rᶜ, p i) := by
  have hc : S.codeSpace.Corrects
      (supportedOperators (fun _ : ι => F2) R : Set (Matrix (ι → F2) _ ℂ)) :=
    fun _ he _ hf => hR (mul_mem (star_mem he) hf)
  obtain ⟨D, hd⟩ := V.isQECC_iff.mpr hc
  refine ⟨D, hd.isTP, ?_⟩
  intro Ω _ T v hv ht hm K hk hs
  refine (hd.half_diamondNorm_le V.isometry (fun a => T a ⊆ R) hv ht hk
    fun a ha k => Submodule.subset_span ((hs a k).mono ha)).trans ?_
  have he (a) : ¬ T a ⊆ R ↔ ∃ i ∈ Rᶜ, i ∈ T a := by
    simp [Finset.not_subset, and_comm]
  simp_rw [he]
  refine (sum_filter_exists_le Rᶜ (fun i a => i ∈ T a) v hv).trans ?_
  exact sum_le_sum fun i _ => by simpa using hm {i}

private theorem single_adversary [Nonempty B] (V : Encoder S.codeSpace B)
    (hu : S.Rivals U univ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1)
    (j : ι) (hj : ∀ i, p i ≤ p j) :
    let w : Option ι → ℝ := (Option.elim · (1 - ∑ i, p i) p)
    Forces V (Option.elim · 1 U) w (∑ i, p i - p j) := by
  intro w D hd
  have hw : ∀ a, 0 ≤ w a := by
    rintro (_ | i)
    · exact sub_nonneg.mpr ht
    · exact hp i
  have hs := sum_score_le V hd hu.sector hu.distinct
  have hl : ∑ i, p i * D.score (toMatrix (U i) * V.toMatrix) ≤ p j := by
    refine le_trans ?_ (mul_le_of_le_one_right (hp j) hs)
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hj i) (score_nonneg ..)
  have hn := mul_le_of_le_one_right (sub_nonneg.mpr ht) (hd.score_le_one (error_isometry V 1))
  rw [entFidelity_comp_mixture hw, Fintype.sum_option]
  simp only [w, Option.elim_none, Option.elim_some]
  linarith

/-- Even a decoder with arbitrary coherent processing loses at least
the sum of all rates except the largest. -/
theorem HandlesMasks.oneSite_converse [Nonempty B]
    (hd : HandlesMasks V id (fun A => ∏ i ∈ A, p i) D r) (hD : D.IsTP)
    (hu : S.Rivals U univ) (hs : ∀ i, (U i).support ⊆ {i})
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i ≤ 1) (j : ι) (hj : ∀ i, p i ≤ p j) :
    ∑ i, p i - p j ≤ r := by
  let C : Option ι → Finset ι := (Option.elim · ∅ (fun i => {i}))
  let w : Option ι → ℝ := (Option.elim · (1 - ∑ i, p i) p)
  have hw : ∀ a, 0 ≤ w a := by
    rintro (_ | i)
    · exact sub_nonneg.mpr ht
    · exact hp i
  have he : ∑ a, w a = 1 := by simp [w, Fintype.sum_option]
  refine hd.converse (C := C) hD ?_ hw he ?_ (single_adversary V hu hp ht j hj)
  · rintro (_ | i)
    · simp [C, GenPauli.support_def]
    · exact hs i
  · intro A
    rcases A.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · simp [h, he]
    by_cases ha : A = {i}
    · simp [ha, C, Fintype.sum_option, sum_filter, w]
    · have hn (a) : ¬ A ⊆ C a := by
        rintro hs
        cases a with
        | none => exact notMem_empty _ (hs hi)
        | some k =>
          have hki : i = k := mem_singleton.mp (hs hi)
          subst k
          exact ha (Subset.antisymm hs (singleton_subset_iff.mpr hi))
      simpa [hn] using prod_nonneg (s := A) (fun i _ => hp i)

/-- The uniform minimax value for codes with one-site rivals. -/
theorem localRisk_of_oneSite [Nonempty ι]
    (h : S.DistGE 2) (hu : S.Rivals U univ) (hs : ∀ i, (U i).support ⊆ {i})
    {q : ℝ} (hp : 0 ≤ q) (ht : Fintype.card ι * q ≤ 1) :
    S.localRisk q = (Fintype.card ι - 1 : ℝ) * q := by
  have : Nonempty (Fin (Module.finrank ℂ S.codeSpace)) := by
    rw [S.finrank_codeSpace]
    exact Fin.pos_iff_nonempty.mp (by positivity)
  obtain ⟨V⟩ := S.codeSpace.nonempty_encoder
  let j := Classical.arbitrary ι
  obtain ⟨w, D, hw, htot, hm, hd, hf, hr⟩ := localRisk_spec V hp
  obtain ⟨R, hR, hrec⟩ := decoder_protecting V (fun _ => q)
    (distGE_codeSpace_iff.mpr h {j} (by simp))
  rw [show (fun A : Finset ι => q ^ A.card) = (fun A => ∏ _ ∈ A, q)
    by funext; simp] at hr
  have hl := hr.oneSite_converse hd hu hs (fun _ => hp) (by simpa using ht) j
    (fun _ => le_rfl)
  have hb := hrec.converse (C := GenPauli.support) hR (fun _ => le_rfl) hw htot
    (by simpa using hm) hf
  rw [sum_const, card_compl, card_singleton, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hb
  refine le_antisymm hb ?_
  simpa [sub_mul] using hl

/-- Unit prices on sites, rescaled by distance, cover all logical
cuts. In particular distance two gives an upper bound of half the
sum of the rates on the split packing. -/
theorem site_cut_bound {d : ℕ} (h : S.DistGE d) (hd : 0 < d)
    {b : Finset ι → ℝ} {x : S.codeSpace.logicalRegions.Split → ℝ}
    (hx : Packs S.codeSpace.logicalRegions.cutLoad b x) :
    ∑ L, x L ≤ (∑ i, b {i}) / d := by
  let e : ι → Finset ι := fun i => {i}
  let z := fun A => if A ∈ univ.image e then (d : ℝ)⁻¹ else 0
  have hi : Function.Injective e := fun _ _ h => singleton_injective h
  have he (f : Finset ι → ℝ) :
      ∑ A, z A * f A = (∑ i, f {i}) / d := by
    simp only [z, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_image hi.injOn, ← Finset.mul_sum, inv_mul_eq_div]
  have hp (T : Finset ι) : price z T = (T.card : ℝ) / d := by
    rw [price, he]
    simp [maskCharge]
  refine le_trans (weak hx (z := z) ?_) (he b).le
  refine BadFamily.cutCover_iff.mpr ⟨fun _ => ite_nonneg (by positivity) le_rfl,
    fun R hR T ht => ?_⟩
  rw [hp, hp, ← add_div, ← Nat.cast_add, card_sdiff_of_subset ht,
    Nat.add_sub_of_le (card_le_card ht), le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast le_of_not_gt fun hlt =>
    (mem_logicalRegions.mp hR).1 (distGE_codeSpace_iff.mpr h _ hlt)

end StabCode
