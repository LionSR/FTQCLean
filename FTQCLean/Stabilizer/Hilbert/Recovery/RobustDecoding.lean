/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.DecoderProfile
import FTQCLean.ForMathlib.Analysis.ListPacking

/-!
# An exact finite minimax principle for stabilizer decoding

Rows label physical Paulis. Columns specify nonnegative charges with
upper bounds on their expectations. The adversary may randomize over
arbitrary charge vectors. Conditional on one vector, its channel may
have any Kraus operators in the coherent span of affordable rows.
The decoder has no access to the vector.

The optimum half-diamond error is exactly the fractional packing
of rival lists (same syndrome and distinct actions). One fixed Pauli
mixture forces this value even for entanglement infidelity. Both the
decoder and the adversary attain their optima.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise Capacity FinitePacking

namespace StabCode

variable {ι B I J : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι} {D : KrausFamily (ι → F2) B}
    {V : Encoder S.codeSpace B} {U : I → Pauli ι}
    {M : I → J → ℝ} {b z : J → ℝ} {w : I → ℝ} {r : ℝ}

omit [DecidableEq ι] in
theorem Rivals.mono {T T' : Finset I} (h : S.Rivals U T) (ht : T' ⊆ T) :
    S.Rivals U T' :=
  ⟨fun i hi j hj => h.sector i (ht hi) j (ht hj),
    fun _ hi _ hj => h.distinct (ht hi) (ht hj)⟩

/-- The adversary uses a single distribution over the labeled Paulis,
with no adaptation to the decoder. -/
def Forces [Fintype I] (V : Encoder S.codeSpace B) (U : I → Pauli ι)
    (w : I → ℝ) (r : ℝ) : Prop :=
  ∀ D : KrausFamily (ι → F2) B, D.IsTP →
    r ≤ 1 - entFidelity (D.comp (mixture w fun i => toMatrix (U i) * V.toMatrix)).map

/-- Each sample has a vector of charges, with bounded expectations.
The channel on a sample can use the entire span of the isometries
that fit in this vector. Only the channel output reaches the decoder. -/
def Withstands (V : Encoder S.codeSpace B) (U : I → Pauli ι)
    (M : I → J → ℝ) (b : J → ℝ) (D : KrausFamily (ι → F2) B) (r : ℝ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (A : Ω → J → ℝ) (v : Ω → ℝ),
    (∀ a j, 0 ≤ A a j) → Packs A b v → ∑ a, v a = 1 →
    ∀ E : Ω → KrausFamily B (ι → F2), (∀ a, (E a).IsTP) →
      (∀ a k, (E a).op k ∈ Submodule.span ℂ
        ((fun i => toMatrix (U i) * V.toMatrix) '' {i | ∀ j, M i j ≤ A a j})) →
      diamondNorm (LinearMap.id - (D.comp (weightedSum v E)).map) / 2 ≤ r

/-- An upper guarantee against coherent channels also holds against
a mixture of the labeled Pauli rows. -/
theorem Withstands.le [Fintype I] (hd : Withstands V U M b D r)
    (hm : ∀ i j, 0 ≤ M i j) (hw : Packs M b w) (ht : ∑ i, w i = 1) :
    diamondNorm (LinearMap.id -
      (D.comp (mixture w fun i => toMatrix (U i) * V.toMatrix)).map) / 2 ≤ r := by
  let W i := toMatrix (U i) * V.toMatrix
  have hi (i) : (KrausFamily.single (W i)).IsTP :=
    isTP_iff_effect_eq_one.mpr ((effect_single _).trans (error_isometry V _))
  have h := hd M w hm hw ht (fun i => KrausFamily.single (W i)) hi
    (fun i _ => Submodule.subset_span ⟨i, fun _ => le_rfl, rfl⟩)
  rw [map_comp_weightedSum hw.1] at h
  rw [map_comp_mixture hw.1]
  exact h

/-- The two guarantees at the same value certify the exact error in
both metrics at their intersection. -/
theorem Withstands.saddle [Fintype I] [Nonempty B] (hd : Withstands V U M b D r)
    (hf : Forces V U w r) (hD : D.IsTP) (hm : ∀ i j, 0 ≤ M i j)
    (hw : Packs M b w) (ht : ∑ i, w i = 1) :
    let K := D.comp (mixture w fun i => toMatrix (U i) * V.toMatrix)
    1 - entFidelity K.map = r ∧ diamondNorm (LinearMap.id - K.map) / 2 = r := by
  have h := one_sub_entFidelity_le_half_diamondNorm
    (hD.comp (isTP_mixture (U := fun i => toMatrix (U i) * V.toMatrix)
      hw.1 ht fun _ => error_isometry V _))
  have hu := hd.le hm hw ht
  exact ⟨le_antisymm (h.trans hu) (hf D hD), le_antisymm hu ((hf D hD).trans h)⟩

open scoped Classical in
/-- A feasible packing certifies irreducible error. -/
theorem adversary_of_packing [Fintype I] [Nonempty B] (V : Encoder S.codeSpace B)
    {p : Contest (S.Rivals U) → ℝ} (h : Budget M b)
    (hp : Packs (demand (S.Rivals U) M) b p) :
    ∃ w, Packs M b w ∧ ∑ i, w i = 1 ∧ Forces V U w (∑ L, p L) := by
  obtain ⟨w, hw, ht, hf⟩ := hp.exists_law h
  refine ⟨w, hw, ht, fun D hd => ?_⟩
  rw [entFidelity_comp_mixture hw.1]
  exact hf _ (fun _ => hd.score_le_one (error_isometry V _)) fun _ hl =>
    sum_score_le V hd hl.sector hl.distinct

/-- Any feasible prices yield one universal decoder. No independence,
Pauli diagonality or stochastic approximation inside a branch is needed. -/
theorem decoder_of_cover [Finite I] [Fintype J] [Nonempty B] (V : Encoder S.codeSpace B)
    (hm : ∀ i j, 0 ≤ M i j) (hz : Covers (demand (S.Rivals U) M) z) (b : J → ℝ) :
    ∃ D, D.IsTP ∧ Withstands V U M b D (∑ j, z j * b j) := by
  obtain ⟨D, hd, hr⟩ := exists_profile_decoder (U := U) V (fun _ => le_max_right _ _)
    (hz.scores hm fun _ _ ht h => h.mono ht)
  refine ⟨D, hd, fun {Ω} _ A v ha hv ht E he hs => ?_⟩
  rw [map_comp_weightedSum hv.1]
  apply (half_diamondNorm_average_le hv.1 ht _).trans
  calc
    _ ≤ ∑ a, v a * ∑ j, z j * A a j := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hv.1 a)
      have hn : 0 ≤ ∑ j, z j * A a j :=
        sum_nonneg fun j _ => mul_nonneg (hz.1 j) (ha a j)
      refine (hr (E a) (he a) _ (sub_le_self 1 hn) fun k => ?_).trans_eq (sub_sub_cancel ..)
      refine Submodule.span_mono (Set.image_mono ?_) (hs a k)
      intro i hi
      exact (sub_le_sub_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hi j) (hz.1 j)) 1).trans (le_max_left _ _)
    _ = ∑ j, z j * ∑ a, v a * A a j := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv.2 j) (hz.1 j)

open scoped Classical in
/-- **Exact minimax decoding.** Both certificates are attained. Against
the decoder even coherent random branches cost at most the dual price.
Against any decoder a fixed Pauli law forces at least the primal value,
already on a maximally entangled input. -/
theorem minimax [Fintype I] [Fintype J] [Nonempty B] (V : Encoder S.codeSpace B)
    (U : I → Pauli ι) (h : Budget M b) :
    ∃ p z w, ∃ D : KrausFamily (ι → F2) B,
      Packs (demand (S.Rivals U) M) b p ∧ Covers (demand (S.Rivals U) M) z ∧
      ∑ L, p L = ∑ j, z j * b j ∧
      Packs M b w ∧ ∑ i, w i = 1 ∧ D.IsTP ∧
      Forces V U w (∑ L, p L) ∧ Withstands V U M b D (∑ L, p L) := by
  obtain ⟨p, z, hp, hz, he⟩ := h.exists_equal_lists (S.Rivals U)
  obtain ⟨w, hw, ht, hf⟩ := adversary_of_packing V h hp
  obtain ⟨D, hd, hu⟩ := decoder_of_cover V h.nonneg hz b
  exact ⟨p, z, w, D, hp, hz, he, hw, ht, hd, hf, he.symm ▸ hu⟩

end StabCode
