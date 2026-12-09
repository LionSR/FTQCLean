/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactorySimultaneousBackAction
import FTQCLean.FT.AharonovBenOr.RecoveryVerifiedTarget
import FTQCLean.FT.AharonovBenOr.RecoveryTargetPhaseWitness

/-!
# Back-action in an unprotected two-basis verifier

A nondestructive code-membership comparison can accept every reported
word and still transfer a phase from the verifier into the candidate.
The verifier here uses an independently prepared uniform auxiliary
word and the actual addressed SUM schedule in each basis.
-/

open Matrix QuantumCircuit ManyBody
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.RecoveryTargetVerification

open PreparedFactory FactoryProbes JointPhaseExtractionFault RecoveryResourceBoundary
open RecoveryFaultLocations RecoveryVerifiedTarget RecoveryFaultSets

variable {I : Type} [Fintype I] [DecidableEq I]
variable {p : ℕ} [Fact p.Prime]
variable {R : Type}

local notation "W" => I → ZMod p

/-- A single independently prepared verifier word is a one-lane
instance of the addressed recovery SUM program. -/
noncomputable def comparisonVisits (I : Type) [Fintype I] : List (Unit × I) :=
  Finset.univ.toList

/-- Fixed computational readout of the verifier word after the SUMs.
The live reference can be entangled with the incoming candidate. -/
noncomputable def comparison (β : W → ℂ) (report : W) (ψ : R × W → ℂ) : R × W → ℂ :=
  fun y => ψ y * β (report - y.2)

theorem comparison_physical [Fintype R] [DecidableEq R]
    (β : W → ℂ) (report : W) (ψ : R × W → ℂ) (r : R) (x : W) :
    (((1 : Matrix R R ℂ) ⊗ₖ
      AddressedFaultSupport.eval (RepeatedExtraction.addressedExtraction
        (p := p) (comparisonVisits I))).mulVec
        (fun y => ψ (y.1, (RepeatedExtraction.wordBasis y.2).1) *
          β ((RepeatedExtraction.wordBasis y.2).2 ())))
      (r, RepeatedExtraction.wordBasis.symm (x, fun _ : Unit => report)) =
      comparison β report ψ (r, x) := by
  classical
  exact RepeatedExtraction.extraction_raw_branch (comparisonVisits I)
    (Finset.nodup_toList _) (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))
    (fun y => ψ (y.1, y.2.1) * β (y.2.2 ())) r x (fun _ => report)

/-- The two comparisons with an actual weighted Fourier between them.
Final amplitudes are in the rotated basis, ready for use as a target. -/
noncomputable def verification (c : I → (ZMod p)ˣ)
    (β₁ β₂ : W → ℂ) (a b : W) (ψ : R × W → ℂ) : R × W → ℂ :=
  comparison β₂ b (wordAction (weightedFourierCircuit p c).op (comparison β₁ a ψ))

omit [Fintype I] [DecidableEq I] in
open scoped Classical in
private theorem comparison_clean (C : AddSubgroup W) (report : W) (hr : report ∈ C)
    (ψ : R × W → ℂ) :
    comparison (syndromeTarget C) report ψ =
      fun y => if y.2 ∈ C then syndromeAmplitude C * ψ y else 0 := by
  funext y
  have h : report - y.2 ∈ C ↔ y.2 ∈ C := by
    constructor
    · intro h
      simpa using C.sub_mem hr h
    · exact C.sub_mem hr
  simp [comparison, syndromeTarget, h, mul_ite, mul_comm]

open scoped Classical in
/-- The ideal two comparisons project arbitrary incoming amplitudes
onto the required uniform word. Every accepting pair of records is
handled separately. The coefficient still depends on the reference. -/
theorem ideal_verification (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {k : ℕ} (hk : k < Fintype.card I) :
    let C := (zeroLabelCode α h₀ k).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
    let c := polynomialFourierWeights p α ha h₀
    ∀ a ∈ C, ∀ b ∈ D, ∀ ψ : R × W → ℂ,
      verification c (syndromeTarget C) (syndromeTarget D) a b ψ =
        fun y => ((weightedFourierCircuit p c).op 0 0 *
          ∑ x ∈ Finset.univ.filter (· ∈ C), syndromeAmplitude C * ψ (y.1, x)) *
            syndromeTarget D y.2 := by
  classical
  intro C D c a ha' b hb' ψ
  let U := (weightedFourierCircuit p c).op
  have hU (x y : W) (hx : x ∈ C) (hy : y ∈ D) : U y x = U 0 0 := by
    have hann := (weightedAnnihilator_iff_reedSolomon α ha h₀ hk y).mpr hy x hx
    change (∑ i, x i * ((c i : ZMod p) * y i)) = 0 at hann
    have he : (∑ i, y i * ((c i : ZMod p) * x i)) = 0 := by
      rw [← hann]
      exact Finset.sum_congr rfl fun i _ => by ring
    change (weightedFourierCircuit p c).op y x = (weightedFourierCircuit p c).op 0 0
    simp only [weightedFourierCircuit_op, Finset.prod_mul_distrib, ← AddChar.map_sum_eq_prod,
      he, AddChar.map_zero_eq_one, Pi.zero_apply, mul_zero, Finset.prod_const_one]
  simp only [verification, comparison_clean C a ha', comparison_clean D b hb']
  funext y
  by_cases hy : y.2 ∈ D
  · rw [ite_eq_left hy, syndromeTarget, ite_eq_left hy]
    change syndromeAmplitude D *
      (U *ᵥ (fun x => if x ∈ C then syndromeAmplitude C * ψ (y.1, x) else 0)) y.2 = _
    rw [Matrix.mulVec, dotProduct]
    simp only [mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    rw [show (∑ x ∈ Finset.univ.filter (· ∈ C),
        U y.2 x * (syndromeAmplitude C * ψ (y.1, x))) =
        U 0 0 * ∑ x ∈ Finset.univ.filter (· ∈ C), syndromeAmplitude C * ψ (y.1, x)
      from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx => by rw [hU x y.2 (Finset.mem_filter.mp hx).2 hy]]
    exact mul_comm _ _
  · simp [hy, syndromeTarget]

omit [DecidableEq I] in
private theorem comparison_phased (C : AddSubgroup W) (z : W) (report : W)
    (ψ : R × W → ℂ) :
    comparison (fun x => QuditPauli.phaseChar p (z ⬝ᵥ x) * syndromeTarget C x) report ψ =
      QuditPauli.phaseChar p (z ⬝ᵥ report) •
        dataWeyl 0 (-z) (comparison (syndromeTarget C) report ψ) := by
  funext y
  simp only [comparison, dataWeyl, sub_zero, Pi.smul_apply, smul_eq_mul]
  rw [dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, neg_dotProduct]
  ring

/-- Returning to the source basis shows a two-site translation, with
the full accepted record's scalar and reference amplitudes retained. -/
theorem verification_phase_pullback (c : I → (ZMod p)ˣ)
    (C D : AddSubgroup W) (hFourier : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C =
      syndromeTarget D)
    (a b : W) (ha : a ∈ C) (hb : b ∈ D) (v : R → ℂ) (z : W) :
    let ψ := fun (y : R × W) => v y.1 * syndromeTarget C y.2
    wordAction (weightedFourierCircuit p c).adjoint.op
      (verification c (syndromeTarget C)
        (fun x => QuditPauli.phaseChar p (z ⬝ᵥ x) * syndromeTarget D x) a b ψ) =
      (QuditPauli.phaseChar p (z ⬝ᵥ b) * (syndromeAmplitude D * syndromeAmplitude C)) •
        dataWeyl (inverseShift c (-z)) 0 ψ := by
  classical
  intro ψ
  have h₁ : comparison (syndromeTarget C) a ψ = syndromeAmplitude C • ψ := by
    rw [comparison_clean C a ha]
    funext y
    by_cases h : y.2 ∈ C
    · simp [h]
    · simp [h, ψ, syndromeTarget]
  have hφ : wordAction (weightedFourierCircuit p c).op ψ =
      fun y => v y.1 * syndromeTarget D y.2 := by
    funext y
    change ((weightedFourierCircuit p c).op *ᵥ (v y.1 • syndromeTarget C)) y.2 = _
    rw [Matrix.mulVec_smul, hFourier]
    rfl
  have h₂ : comparison (syndromeTarget D) b (wordAction (weightedFourierCircuit p c).op ψ) =
      syndromeAmplitude D • wordAction (weightedFourierCircuit p c).op ψ := by
    rw [comparison_clean D b hb, hφ]
    funext y
    by_cases h : y.2 ∈ D
    · simp [h]
    · simp [h, syndromeTarget]
  have hs (s : ℂ) (φ : R × W → ℂ) :
      comparison (syndromeTarget D) b (s • φ) = s • comparison (syndromeTarget D) b φ := by
    ext y
    simp only [comparison, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hw (s : ℂ) (φ : R × W → ℂ) :
      dataWeyl (p := p) 0 (-z) (s • φ) = s • dataWeyl 0 (-z) φ := by
    ext y
    simp only [dataWeyl, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [verification, comparison_phased D z b, h₁]
  simp only [map_smul]
  rw [hs, h₂, hw, hw]
  simp only [map_smul]
  rw [inverseFourier_dataWeyl, wordFourier_cancel]
  have hzero : inversePhase c (0 : W) = 0 := funext fun i => mul_zero _
  simp [hzero, dotProduct_zero, smul_smul, mul_comm (syndromeAmplitude C)]

/-- A one-site error cannot reach a word at distance greater than
one from the support of a ket, including with coherent errors. -/
private theorem one_site_vanishes (C : AddSubgroup W) (a : W)
    (hfar : ∀ x ∈ C, 1 < hammingNorm (a - x)) (E : Matrix W W ℂ)
    (hE : E ∈ siteErrors (fun _ : I => ZMod p) 1) :
    (E *ᵥ syndromeTarget C) a = 0 := by
  let L : Matrix W W ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun E => (E *ᵥ syndromeTarget C) a
      map_add' := fun F G => congrFun (Matrix.add_mulVec F G _) _
      map_smul' := fun z F => congrFun (Matrix.smul_mulVec z F _) _ }
  have h : siteErrors (fun _ : I => ZMod p) 1 ≤ LinearMap.ker L := by
    rw [siteErrors_eq_span]
    refine Submodule.span_le.mpr fun F hF => ?_
    classical
    change (F *ᵥ syndromeTarget C) a = 0
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x ∈ C
    · have hne : ∃ i ∉ F.opSupport, a i ≠ x i := by
        by_contra! he
        have hle := hammingNorm_le_card_of_forall_notMem (x := a - x)
          (fun i hi => sub_eq_zero.mpr (he i hi))
        exact (not_le_of_gt (hfar x hx)) (hle.trans hF)
      rw [(isSupportedOn_opSupport F).1 _ _ hne, zero_mul]
    · rw [syndromeTarget, ite_eq_right hx, mul_zero]
  exact h hE

omit [DecidableEq I] in
private theorem inverseShift_neg_weight (c : I → (ZMod p)ˣ) (z : W) :
    hammingNorm (inverseShift c (-z)) = hammingNorm z := by
  classical
  rw [hammingNorm_eq_support_card, hammingNorm_eq_support_card]
  congr 1
  ext i
  simp only [mem_wordSupport, inverseShift, Pi.neg_apply, div_ne_zero_iff, neg_ne_zero]
  exact and_iff_left (c i).ne_zero

omit [DecidableEq I] in
private theorem twiceDegree_far (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : 2 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (a : W) (hw : hammingNorm a = 2) :
    ∀ x ∈ (zeroLabelCode α h₀ (2 * d)).toAddSubgroup, 1 < hammingNorm (a - x) := by
  intro x hx
  by_contra! h
  have hxw : hammingNorm x ≤ 3 := by
    have hle := hammingNorm_add_le (x - a) a
    have hn : hammingNorm (x - a) = hammingNorm (a - x) := by
      rw [← hammingDist_eq_hammingNorm_sub, hammingDist_comm, hammingDist_eq_hammingNorm_sub]
    rw [sub_add_cancel, hn, hw] at hle
    omega
  by_cases hn : x = 0
  · rw [hn, sub_zero, hw] at h
    omega
  · have hh := zeroLabel_nonzero_weight p α ha h₀ (d := 2 * d) hx hn
    omega

private theorem syndromeAmplitude_ne {A : Type} [AddCommGroup A] [Finite A]
    (C : AddSubgroup A) : syndromeAmplitude C ≠ 0 := by
  have hz := target_zero_ne C
  rwa [syndromeTarget, ite_eq_left (C.zero_mem)] at hz

/-- In the dit-half target construction, raw SUM membership checks
in both bases can accept a physical two-site residual. The one
fault is in the second verifier's native RS fill, with the incoming
candidate and first verifier ideal. Every accepted pair of reports
has a nonzero branch on each nonzero reference amplitude, and the
branch lies outside the linear one-site error span of the target. -/
theorem dit_target_verifier_counterexample (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : 2 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (seeds : Fin (d + 1) ↪ I) (i : ZeroLabelEncoder.Outside seeds) :
    let C := (zeroLabelCode α h₀ (2 * d)).toAddSubgroup
    let D := (reedSolomon α (d + 1)).toAddSubgroup
    let c := polynomialFourierWeights p α ha h₀
    ∃ f : TargetFault α ha h₀ seeds, ∀ a ∈ C, ∀ b ∈ D, ∀ (v : R → ℂ) (r : R), v r ≠ 0 →
      ¬ SelectedSupport p (syndromeTarget D)
        (fun x => verification c (syndromeTarget C) f.ket a b
          (fun y => v y.1 * syndromeTarget C y.2) (r, x)) := by
  intro C D c
  obtain ⟨f, z, hz, hf⟩ := native_fill_phase_support_two α ha h₀ seeds (by omega) i
  refine ⟨f, fun a haC b hbD v r hr hs => ?_⟩
  let ψ : R × W → ℂ := fun y => v y.1 * syndromeTarget C y.2
  have hF : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D := by
    rw [show syndromeTarget C = polynomialLabelKet α h₀ (2 * d) 0 from
      (FactoryProbes.labelZero_eq p α h₀ (2 * d)).symm]
    exact polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm
  have hI : (weightedFourierCircuit p c).adjoint.op *ᵥ syndromeTarget D = syndromeTarget C := by
    have hu : (weightedFourierCircuit p c).opᴴ * (weightedFourierCircuit p c).op = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p c).op_mem_unitaryGroup
    rw [← hF, Matrix.mulVec_mulVec, UnitaryCircuit.op_adjoint, hu, Matrix.one_mulVec]
  have hfault := rotate_support p .inverse c hs
  rw [fourierLayer_inverse, hI] at hfault
  obtain ⟨E, hE, hEq⟩ := hfault
  let u := inverseShift c (-z)
  have hu₂ : hammingNorm u = 2 := (inverseShift_neg_weight c z).trans hz
  have hv := one_site_vanishes C u (twiceDegree_far α ha h₀ hd hm u hu₂) E hE
  have hph := verification_phase_pullback c C D hF a b haC hbD v z
  rw [← hf] at hph
  have hbranch := congrFun hph (r, u)
  change ((weightedFourierCircuit p c).adjoint.op *ᵥ
    (fun x => verification c (syndromeTarget C) f.ket a b ψ (r, x))) u = _ at hbranch
  rw [congrFun hEq u, hv] at hbranch
  simp only [u, dataWeyl, sub_self, dotProduct_zero, AddChar.map_zero_eq_one, one_mul,
    Pi.smul_apply, smul_eq_mul] at hbranch
  have hχ : QuditPauli.phaseChar p (z ⬝ᵥ b) ≠ 0 := by
    intro hn
    have he : QuditPauli.phaseChar p (z ⬝ᵥ b) *
        QuditPauli.phaseChar p (-(z ⬝ᵥ b)) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    rw [hn, zero_mul] at he
    exact zero_ne_one he
  exact (mul_ne_zero (mul_ne_zero hχ (mul_ne_zero (syndromeAmplitude_ne D)
    (syndromeAmplitude_ne C))) (mul_ne_zero hr (target_zero_ne C))) hbranch.symm

end FTQCLean.AharonovBenOr.RecoveryTargetVerification
