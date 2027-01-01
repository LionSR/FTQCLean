/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.DecoderScore
import FTQCLean.Quantum.Channel.Recovery.WeightedInverse
import FTQCLean.ForMathlib.Matrix.PinchedComparison

/-!
# The entire attainable stabilizer decoder profile

For a list of physical errors with promised success weights, test
each syndrome separately. The sum of the maximum promises in its
distinct action classes must be at most one. This is also sufficient
to protect **coherent spans** in normalized diamond distance.
-/

open Finset Matrix Pauli KrausFamily IndependentNoise
open scoped ComplexOrder MatrixOrder

namespace StabCode

variable {ι B I : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι} {D : KrausFamily (ι → F2) B}
    {V : Encoder S.codeSpace B} {U : I → Pauli ι} {T : Finset I} {q : I → ℝ}

omit [DecidableEq ι] in
/-- Competitors arrive at one syndrome with pairwise distinct logical
actions. Different labels for one physical error are allowed. -/
structure Rivals (S : StabCode ι) (U : I → Pauli ι) (T : Finset I) : Prop where
  sector : ∀ i ∈ T, ∀ j ∈ T, (U i)⁻¹ * U j ∈ S.normalizer
  distinct : (T : Set I).Pairwise fun i j => ((U i)⁻¹ * U j).toSymp ∉ S.hat

private theorem compressed_scalar (V : Encoder S.codeSpace B) {P Q : Pauli ι}
    (h : P⁻¹ * Q ∈ S.normalizer → (P⁻¹ * Q).toSymp ∈ S.hat) :
    ∃ c : ℂ, (toMatrix P * V.toMatrix)ᴴ * (toMatrix Q * V.toMatrix) = c • 1 := by
  rw [conjTranspose_mul, conjTranspose_toMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (toMatrix P⁻¹), ← map_mul, ← Matrix.mul_assoc]
  exact V.mem_detectable_iff.mp (toMatrix_mem_detectable_iff.mpr h)

private theorem different_sector [Nonempty B] (V : Encoder S.codeSpace B) {P Q : Pauli ι}
    (h : P⁻¹ * Q ∉ S.normalizer) :
    toMatrix P * V.toMatrix * (toMatrix P * V.toMatrix)ᴴ * (toMatrix Q * V.toMatrix) =
      0 := by
  obtain ⟨c, hc⟩ := compressed_scalar V fun hd => (h hd).elim
  have ht := distinct_actions V (P := P) (Q := Q) fun ha =>
    h (mem_normalizer_iff_toSymp.mpr (S.hat_le_dual ha))
  rw [hc, trace_smul, trace_one, smul_eq_mul] at ht
  rw [Matrix.mul_assoc, hc, (mul_eq_zero.mp ht).resolve_right (by positivity), zero_smul,
    Matrix.mul_zero]

private theorem same_action (V : Encoder S.codeSpace B) {P Q : Pauli ι}
    (h : S.hat.mkQ P.toSymp = S.hat.mkQ Q.toSymp) :
    ∃ c : ℂ, toMatrix Q * V.toMatrix = c • (toMatrix P * V.toMatrix) := by
  have ha := action_coset_iff.mp h
  obtain ⟨c, hc⟩ := compressed_scalar V (P := P) (Q := Q) fun _ => ha
  refine ⟨c, ?_⟩
  have he := same_sector V (P := P) (Q := Q)
    (mem_normalizer_iff_toSymp.mpr (S.hat_le_dual ha))
  rwa [Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one, eq_comm] at he

open scoped Classical in
private theorem projection_sum_le [Fintype I] [Nonempty B] (V : Encoder S.codeSpace B)
    (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, ∑ j with (U j)⁻¹ * U i ∈ S.normalizer, q j ≤ 1) :
    ∑ i, (q i : ℂ) • ((toMatrix (U i) * V.toMatrix) * (toMatrix (U i) * V.toMatrix)ᴴ) ≤ 1 := by
  let W := fun i => toMatrix (U i) * V.toMatrix
  let H := ∑ i, (q i : ℂ) • (W i * (W i)ᴴ)
  let s := fun i => ∑ j with (U j)⁻¹ * U i ∈ S.normalizer, q j
  have hh : H.IsHermitian := by
    simp [H, Matrix.IsHermitian, conjTranspose_sum]
  have hw (i) : H * W i = (s i : ℂ) • W i := by
    dsimp only [H, s]
    rw [Matrix.sum_mul, Complex.ofReal_sum, Finset.sum_smul, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul]
    by_cases h : (U j)⁻¹ * U i ∈ S.normalizer
    · rw [ite_eq_left h, show W j * (W j)ᴴ * W i = W i from same_sector V h]
    · rw [ite_eq_right h, show W j * (W j)ᴴ * W i = 0 from different_sector V h, smul_zero]
  refine hh.le_one_of_mul_le ?_
  change H * (∑ i, (q i : ℂ) • (W i * (W i)ᴴ)) ≤ _
  rw [Matrix.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hw, Matrix.smul_mul, smul_smul,
    ← Complex.ofReal_mul, ← sub_nonneg, ← sub_smul, ← Complex.ofReal_sub]
  exact ((posSemidef_self_mul_conjTranspose _).smul (Complex.nonneg_iff.mpr
    ⟨sub_nonneg.mpr (mul_le_of_le_one_right (hq i) (hs i)), rfl⟩)).nonneg

variable [Finite I]

/-- **Simultaneous stabilizer decoding.** The only constraints are
unit budgets for collections of rival actions. For every cutoff the
entire span above it enjoys the same success guarantee. -/
theorem exists_profile_decoder [Nonempty B] (V : Encoder S.codeSpace B)
    (hq : ∀ i, 0 ≤ q i) (hs : ∀ T, S.Rivals U T → ∑ i ∈ T, q i ≤ 1) :
    ∃ D : KrausFamily (ι → F2) B, D.IsTP ∧ ∀ E : KrausFamily B (ι → F2), E.IsTP →
      ∀ r : ℝ, r ≤ 1 →
      (∀ a, E.op a ∈ Submodule.span ℂ
        ((fun i => toMatrix (U i) * V.toMatrix) '' {i | r ≤ q i})) →
      diamondNorm (LinearMap.id - (D.comp E).map) / 2 ≤ 1 - r := by
  classical
  let := Fintype.ofFinite I
  let f := fun i => S.hat.mkQ (U i).toSymp
  let L := Set.range f
  let : Fintype L := Fintype.ofFinite _
  have ht (l : L) : (univ.filter fun i => f i = l.val).Nonempty := by
    obtain ⟨i, hi⟩ := l.property
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  choose R hR hmax using fun l => exists_max_image _ q (ht l)
  have hr (l) : f (R l) = l.val := (mem_filter.mp (hR l)).2
  have hi : Function.Injective R := fun i j he => Subtype.ext <|
    (hr i).symm.trans ((congrArg f he).trans (hr j))
  have hd (i j) (hij : i ≠ j) : ((U (R i))⁻¹ * U (R j)).toSymp ∉ S.hat := by
    rw [← action_coset_iff]
    exact fun h => hij <| Subtype.ext <| (hr i).symm.trans (h.trans (hr j))
  let W (l) := toMatrix (U (R l)) * V.toMatrix
  have hp : ∑ i, (q (R i) : ℂ) • (W i * (W i)ᴴ) ≤ 1 := by
    refine projection_sum_le (U := U ∘ R) (q := q ∘ R) V (fun i => hq _) fun i => ?_
    let T := univ.filter fun j => (U (R j))⁻¹ * U (R i) ∈ S.normalizer
    have hc : S.Rivals U (T.image R) := by
      constructor
      · intro a ha b hb
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hb
        exact syndrome_coset_iff.mp ((syndrome_coset_iff.mpr (mem_filter.mp hj).2).trans
          (syndrome_coset_iff.mpr (mem_filter.mp hk).2).symm)
      · intro a ha b hb hn
        obtain ⟨j, _, rfl⟩ := mem_image.mp ha
        obtain ⟨k, _, rfl⟩ := mem_image.mp hb
        exact hd j k (mt (congrArg R) hn)
    exact (sum_image (f := q) (s := T) hi.injOn).symm.le.trans (hs _ hc)
  obtain ⟨D, hD, he⟩ := exists_weighted_inverse (U := W) (q := q ∘ R)
    (fun i => error_isometry V _) (fun i j hn => distinct_actions V (hd i j hn))
    (fun i => hq _) hp
  refine ⟨D, hD, fun E hE r hr' ha => he E hE r hr' fun a => ?_⟩
  refine Submodule.span_le.mpr ?_ (ha a)
  rintro _ ⟨i, hi', rfl⟩
  let l : L := ⟨f i, i, rfl⟩
  obtain ⟨c, hc⟩ := same_action V (P := U (R l)) (Q := U i) (hr l)
  change toMatrix (U i) * V.toMatrix ∈ Submodule.span ℂ _
  rw [hc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨l, le_trans hi' (hmax l i (mem_filter.mpr ⟨mem_univ _, rfl⟩)), rfl⟩)

/-- Turn any decoder into one retaining its Pauli entanglement
fidelity guarantees uniformly in diamond distance on coherent spans. -/
theorem upgrade_decoder [Nonempty B] (V : Encoder S.codeSpace B) (hd : D.IsTP)
    (U : I → Pauli ι) :
    ∃ R : KrausFamily (ι → F2) B, R.IsTP ∧ ∀ E : KrausFamily B (ι → F2), E.IsTP →
      ∀ r : ℝ, r ≤ 1 →
      (∀ a, E.op a ∈ Submodule.span ℂ
        ((fun i => toMatrix (U i) * V.toMatrix) ''
          {i | r ≤ D.score (toMatrix (U i) * V.toMatrix)})) →
      diamondNorm (LinearMap.id - (R.comp E).map) / 2 ≤ 1 - r :=
  exists_profile_decoder (U := U) (q := fun i => D.score (toMatrix (U i) * V.toMatrix)) V
    (fun _ => score_nonneg ..) fun _ h => sum_score_le V hd h.sector h.distinct

end StabCode
