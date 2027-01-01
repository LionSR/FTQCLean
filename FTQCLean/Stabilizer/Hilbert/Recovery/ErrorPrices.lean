/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.LeadingPrices

/-!
# Pricing individual errors at the critical order

For a specified noise law, two errors on a single mask can have
different prices. A decoder gives a feasible price on each Pauli:
its entanglement infidelity for that Pauli alone. Below the distance
we can drop the identity's price, so disjoint lines can be charged
separately even when the lower-weight words count.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise

namespace StabCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B] [Nonempty B]
  {S : StabCode ι} {t d c : ℕ} {U : Finset ι → Pauli ι} {w : Pauli ι → ℝ}
  {V : Encoder S.codeSpace B} {D : KrausFamily (ι → F2) B}

/-- Lower-bound constraints on losses of weight at most `t`. -/
structure ErrorPrices (S : StabCode ι) (t : ℕ) (w : Pauli ι → ℝ) : Prop where
  nonneg : ∀ P, 0 ≤ w P
  empty : ∀ P : Pauli ι, P.support = ∅ → w P = 0
  rivals : ∀ T, S.Rivals id T → (∀ P ∈ T, P.support.card ≤ t) →
    (T.card : ℝ) - 1 ≤ ∑ P ∈ T, w P

omit [DecidableEq ι] in
/-- Repeated labels are allowed, but a rival list can never repeat a Pauli. -/
theorem ErrorPrices.reindex {I : Type} {A : I → Pauli ι} (hw : S.ErrorPrices t w)
    {T : Finset I} (h : S.Rivals A T) (ht : ∀ i ∈ T, (A i).support.card ≤ t) :
    (T.card : ℝ) - 1 ≤ ∑ i ∈ T, w (A i) := by
  classical
  have hinj : Set.InjOn A (T : Set I) := by
    intro i hi j hj he
    by_contra hn
    exact h.distinct hi hj hn (action_coset_iff.mp
      (congrArg (fun P : Pauli ι => S.hat.mkQ P.toSymp) he))
  have hr : S.Rivals id (T.image A) := by
    constructor
    · intro P hp Q hq
      obtain ⟨i, ha, rfl⟩ := mem_image.mp hp
      obtain ⟨j, hb, rfl⟩ := mem_image.mp hq
      exact h.sector _ ha _ hb
    · intro P hp Q hq hn
      obtain ⟨i, ha, rfl⟩ := mem_image.mp hp
      obtain ⟨j, hb, rfl⟩ := mem_image.mp hq
      exact h.distinct ha hb (mt (congrArg A) hn)
  have he := hw.rivals _ hr (by
    intro P hp
    obtain ⟨i, ha, rfl⟩ := mem_image.mp hp
    exact ht _ ha)
  rwa [card_image_of_injOn hinj, sum_image hinj] at he

omit [DecidableEq ι] in
theorem ErrorPrices.pair (hw : S.ErrorPrices t w) {P Q : Pauli ι}
    (hp : P.support.card ≤ t) (hq : Q.support.card ≤ t)
    (hs : P⁻¹ * Q ∈ S.normalizer) (ha : (P⁻¹ * Q).toSymp ∉ S.hat) :
    1 ≤ w P + w Q := by
  classical
  have hn : P ≠ Q := fun h => ha (action_coset_iff.mp
    (congrArg (fun P : Pauli ι => S.hat.mkQ P.toSymp) h))
  have he := hw.rivals _ (pair_rivals hs ha) (by
    intro R hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption)
  rw [card_pair hn, sum_pair hn] at he
  norm_num at he
  exact he

omit [DecidableEq ι] in
/-- The support-only prices of the robust problem are a special case. -/
theorem LayerPrices.toErrorPrices {z : Finset ι → ℝ} (hz : S.LayerPrices t z) (ht : 0 < t) :
    S.ErrorPrices t (fun P => FinitePacking.layerCap t z P.support) :=
  ⟨fun _ => FinitePacking.layerCap_nonneg hz.nonneg _ _,
    fun P h => by simp [FinitePacking.layerCap, h, ht.ne], hz.rivals⟩

omit [DecidableEq ι] in
/-- A rival list at weights strictly below the distance is a singleton
if one of the listed errors acts trivially. -/
private theorem no_empty (hd : S.DistGE d) (ht : t < d) {T : Finset (Pauli ι)}
    (hr : S.Rivals id T) (hl : ∀ P ∈ T, P.support.card ≤ t) (hc : 1 < T.card)
    {P} (hp : P ∈ T) : P.support ≠ ∅ := by
  classical
  intro h
  obtain ⟨Q, hq, hn⟩ := (one_lt_card_iff_nontrivial.mp hc).exists_ne P
  have ha := (S.rivals_iff_union P.support Q.support).mpr
    ⟨P, Q, le_rfl, le_rfl, hr.sector _ hp _ hq, hr.distinct hp hq hn.symm⟩
  rw [h, empty_union] at ha
  exact ha (QCode.detects_iff_avoiding.mp
    (distGE_codeSpace_iff.mpr hd _ ((hl Q hq).trans_lt ht)))

/-- Prices induced by an arbitrary quantum recovery. -/
noncomputable def errorPrice (V : Encoder S.codeSpace B) (D : KrausFamily (ι → F2) B)
    (P : Pauli ι) : ℝ := if P.support = ∅ then 0 else 1 - D.score (toMatrix P * V.toMatrix)

theorem errorPrices (hd : S.DistGE d) (ht : t < d) (V : Encoder S.codeSpace B)
    (hD : D.IsTP) : S.ErrorPrices t (errorPrice V D) := by
  have hn (P) : 0 ≤ errorPrice V D P := by
    unfold errorPrice
    exact ite_nonneg le_rfl (sub_nonneg.mpr (hD.score_le_one (error_isometry V P)))
  refine ⟨hn, fun P h => by simp [errorPrice, h], fun T hr hl => ?_⟩
  rcases le_or_gt T.card 1 with h | h
  · exact (sub_nonpos.mpr (by exact_mod_cast h)).trans (sum_nonneg fun P _ => hn P)
  have he := sum_score_le V hD hr.sector hr.distinct
  simp only [id_eq] at he
  calc
    _ ≤ (T.card : ℝ) - ∑ P ∈ T, D.score (toMatrix P * V.toMatrix) :=
      sub_le_sub_left he _
    _ = ∑ P ∈ T, errorPrice V D P := by
      have heq : (T.card : ℝ) = ∑ _ ∈ T, (1 : ℝ) := by simp
      rw [heq, ← sum_sub_distrib]
      exact sum_congr rfl fun P hp => by simp [errorPrice, no_empty hd ht hr hl h hp]

end StabCode
