/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.RecoveryMarkedTarget
import FTQCLean.FT.AharonovBenOr.FactoryCompiledInstrument

/-!
# Coherent transport of a marked target error through both halves

The marked word enters the same addressed dit circuit as before. The
first bank stays live during the clean complementary half. The final
span records only dit shifts, but it does not dephase alternatives or
discard amplitudes of either raw bank.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryCoherentMarkedTarget

open JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultSets
open RecoveryFaultLocations (Schedule idealSpectator)
open CompiledRecoveryAttachment
open FactoryCompiledRecovery (dataSlice)
open FactoryCompiledInstrument (bankReport selectBoth_dataSlice)
open ManyBody PreparedFactory

variable {I R : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "SOut" => ((R × Env) × Out)
local notation "Banks" => Env × Env

/-- After an ideal complementary half, the residual generators are
shift-only. Both banks may retain arbitrary joint amplitudes. -/
noncomputable def shifted (D : Finset I) (v : R × W → ℂ) :
    Submodule ℂ (SOut → ℂ) :=
  Submodule.span ℂ {w | ∃ a : W, wordSupport a ⊆ D ∧
    ∃ η : Banks → ℂ, w = bothSpectators (dataWeyl a 0 v) η}

/-- The linear sum of the one-site shift spaces. It does not impose
one common residual site on every coherent summand. -/
noncomputable def oneSiteShifted (v : R × W → ℂ) : Submodule ℂ (SOut → ℂ) :=
  ⨆ i : I, shifted p {i} v

/-- The actual complementary phase operation, with all earlier bank
ports regrouped into the live reference. -/
noncomputable def finish (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (b : W) :
    (R × Out → ℂ) →ₗ[ℂ] (SOut → ℂ) :=
  (phaseRun p s C q c b).comp keepEarlierPorts

/-- An exact first-bank Weyl generator leaves a shift and a known
coherent spectator amplitude after the clean second half. -/
theorem finish_generator (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (a t z b : W)
    (ht : hammingNorm (t + z) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (η : Env → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C) :
    finish p s C q c b (dataSpectator (dataWeyl a t (dataWeyl 0 z v)) η) =
      let e := weightedFourierPhaseShift p c (t + z)
      QuditPauli.phaseChar p (forwardPhase c a ⬝ᵥ e) •
        bothSpectators (dataWeyl a 0 v)
          (fun u => η u.1 * idealSpectator C q e b u.2) := by
  simp only [finish, LinearMap.comp_apply, dataWeyl_phase_dataWeyl]
  rw [keepEarlierPorts_dataWeyl,
    phaseRun_weyl p s C q c a (t + z) b ht hd _
      (attachEarlier_rotated_support p C c v η hF)]
  dsimp only
  have hw : dataWeyl a 0 (attachEarlier v η) = attachEarlier (dataWeyl a 0 v) η := by
    funext y
    simp only [dataWeyl, attachEarlier, mul_assoc]
  rw [hw, bothSpectators_product]

/-- Linear transport, not independent treatment of each measured
fault: the whole earlier Weyl span maps into the shift-only span.
The `phaseBudget` includes the incoming phase and every permitted
residual phase on the disturbed coordinates. -/
theorem finish_mem (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (z b : W) (D : Finset I)
    (hz : phaseBudget D z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C)
    (w : R × Out → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z v)) :
    finish p s C q c b w ∈ shifted p D v := by
  change w ∈ (shifted p D v).comap (finish p s C q c b)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, t, ha, ht, η, rfl⟩
  change finish p s C q c b _ ∈ shifted p D v
  rw [finish_generator p s C q c a t z b
    ((hammingNorm_add_le_phaseBudget D z t ht).trans hz) hd v η hF]
  exact (shifted p D v).smul_mem _ (Submodule.subset_span ⟨a, ha, _, rfl⟩)

/-- The two physical raw projections preserve the shift-only span:
they act on the two banks, not on the data. -/
theorem selectBoth_shifted (rawX rawZ : Raw I p) (D : Finset I) (v : R × W → ℂ)
    (w : SOut → ℂ) (hw : w ∈ shifted p D v) :
    selectBoth p rawX rawZ w ∈ shifted p D v := by
  change w ∈ (shifted p D v).comap (selectBoth p rawX rawZ)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, ha, η, rfl⟩
  apply Submodule.subset_span
  refine ⟨a, ha, fun u => if bankReport p u = (rawX, rawZ) then η u else 0, ?_⟩
  funext y
  let u : Banks := (y.1.2, (outputSplit y.2).2)
  let x : W := (outputSplit y.2).1
  have he : outputSplit.symm (x, u.2) = y.2 := outputSplit.symm_apply_apply _
  have hx := selectBoth_dataSlice p (bothSpectators (dataWeyl a 0 v) η)
    y.1.1 u (rawX, rawZ) x
  change selectBoth p rawX rawZ (bothSpectators (dataWeyl a 0 v) η)
    ((y.1.1, u.1), outputSplit.symm (x, u.2)) =
      if bankReport p u = (rawX, rawZ) then
        bothSpectators (dataWeyl a 0 v) η ((y.1.1, u.1), outputSplit.symm (x, u.2))
      else 0 at hx
  rw [he] at hx
  change selectBoth p rawX rawZ (bothSpectators (dataWeyl a 0 v) η) y =
    dataWeyl a 0 v (y.1.1, x) * (if bankReport p u = (rawX, rawZ) then η u else 0)
  rw [hx]
  by_cases hm : bankReport p u = (rawX, rawZ)
  · simp only [hm, ite_true]
    rfl
  · simp only [hm, ite_false, mul_zero]

theorem selectBoth_oneSiteShifted (rawX rawZ : Raw I p) (v : R × W → ℂ)
    (w : SOut → ℂ) (hw : w ∈ oneSiteShifted p v) :
    selectBoth p rawX rawZ w ∈ oneSiteShifted p v := by
  change w ∈ (oneSiteShifted p v).comap (selectBoth p rawX rawZ)
  have hle : oneSiteShifted p v ≤ (oneSiteShifted p v).comap (selectBoth p rawX rawZ) := by
    refine iSup_le ?_
    intro i a ha
    exact Submodule.mem_iSup_of_mem i (selectBoth_shifted p rawX rawZ {i} v a ha)
  exact hle hw

/-- Local matrix on the marked input word; compose the two physical
halves before taking either outcome. -/
noncomputable def run (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (bX bZ : W) (j : I) :
    (((R × W) × W) → ℂ) →ₗ[ℂ] (SOut → ℂ) :=
  (finish p sZ (reedSolomon α (2 * d + 1)) (d / 2)
    (polynomialFourierWeights p α ha h₀) bZ).comp
      (RecoveryMarkedTarget.run sX (reedSolomon α (d + 1)) d bX j)

/-- An actual one-site action on the marked target has a shift-only
output span after both halves. This is the arbitrary-matrix statement,
not a mixture-of-Weyls assumption. -/
theorem run_site (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ e z : W) (j i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (hx : phaseBudget {i} e ≤ d) (hz : phaseBudget {i} z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) :
    let v := polynomialJointKet α h₀ d ψ
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    run p sX sZ α ha h₀ d bX bZ j (fun y => dataWeyl e z v y.1 * (placeAt i K *ᵥ S) y.2) ∈
      shifted p {i} v := by
  intro v S
  let c := polynomialFourierWeights p α ha h₀
  let B := reedSolomon α (d + 1)
  let C := reedSolomon α (2 * d + 1)
  have hB : ∀ y, v y ≠ 0 → y.2 ∈ B := polynomialJointKet_support α h₀ d ψ
  have hC : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C := by
    simpa only [v, c, C, show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α ha h₀ (d := d) (by omega) ψ
  have hX := radius_le_minDist p α ha (k := d + 1) (q := d) (by omega) (by omega)
  have hZ := radius_le_minDist p α ha (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  let w := RecoveryMarkedTarget.run sX B d bX j
    (fun y => dataWeyl e z v y.1 * (placeAt i K *ᵥ S) y.2)
  have hw : w ∈ weylSetSpan {i} (dataWeyl 0 z v) :=
    RecoveryMarkedTarget.run_product_site_support sX B d bX e z j i K hx hX v hB
  exact finish_mem p sZ C (d / 2) c z bZ {i} hz hZ v hC w hw

/-- The physical joint input depends linearly on the target error
operator. In particular, expanding a sum does not replace it by a
sum of Kraus maps. -/
noncomputable def targetInput (v : R × W → ℂ) (S : W → ℂ) :
    Matrix W W ℂ →ₗ[ℂ] (((R × W) × W) → ℂ) where
  toFun E y := v y.1 * (E *ᵥ S) y.2
  map_add' E F := by
    funext y
    change v y.1 * ((E + F) *ᵥ S) y.2 = _
    rw [Matrix.add_mulVec]
    exact mul_add _ _ _
  map_smul' a E := by
    funext y
    change v y.1 * ((a • E) *ᵥ S) y.2 = a * (v y.1 * (E *ᵥ S) y.2)
    rw [Matrix.smul_mulVec]
    exact mul_left_comm _ _ _

private theorem exists_placeAt {i : I} {E : Matrix W W ℂ}
    (hE : ManyBody.IsSupportedOn E {i}) :
    ∃ B : Matrix (ZMod p) (ZMod p) ℂ, E = placeAt i B := by
  obtain ⟨B, hB⟩ := ManyBody.exists_eq_place_of_mem_supportedOperators
    (X := fun _ : I => ZMod p) hE
  let e := ManyBody.siteEquiv (fun _ : I => ZMod p) i
  refine ⟨B.submatrix e.symm e.symm, hB.trans ?_⟩
  rw [← ManyBody.place_siteEquiv_eq_placeAt]
  congr 1
  ext x y
  simp [Matrix.submatrix_apply, e]

/-- Every coherent one-site-error operator on the marked input word
survives the two scheduled halves in the shift-only span. Uniform
one-unit headroom is sufficient even when the fault coordinate
differs between summands. No fixed site is inferred for their sum. -/
theorem run_siteErrors (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ e z : W) (j : I) (E : Matrix W W ℂ)
    (hE : E ∈ ManyBody.weightAtMostOperators (fun _ : I => ZMod p) 1)
    (hx : hammingNorm e + 1 ≤ d) (hz : hammingNorm z + 1 ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let v := polynomialJointKet α h₀ d ψ
    let S := syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup
    selectBoth p rawX rawZ (run p sX sZ α ha h₀ d bX bZ j
      (targetInput p (dataWeyl e z v) S E)) ∈ oneSiteShifted p v := by
  intro v S
  apply selectBoth_oneSiteShifted
  let L := (run p sX sZ α ha h₀ d bX bZ j).comp (targetInput p (dataWeyl e z v) S)
  change E ∈ (oneSiteShifted p v).comap L
  rw [ManyBody.weightAtMostOperators_eq_span] at hE
  refine (Submodule.span_le.mpr ?_) hE
  intro A hA
  have : Nonempty I := ⟨j⟩
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp
    (show A.opSupport.card ≤ 1 from hA)
  obtain ⟨B, rfl⟩ := exists_placeAt p ((isSupportedOn_opSupport A).mono hi)
  have he : phaseBudget {i} e ≤ d :=
    ((phaseBudget_le_sum {i} e).trans (by simpa only [Finset.card_singleton] using hx))
  have hz' : phaseBudget {i} z ≤ d / 2 :=
    ((phaseBudget_le_sum {i} z).trans (by simpa only [Finset.card_singleton] using hz))
  exact Submodule.mem_iSup_of_mem i
    (run_site p sX sZ α ha h₀ hm bX bZ e z j i B he hz' ψ)

/-- Form stated at the actual selected-target support boundary.
Later measurement is applied to the already coherent ket. -/
theorem run_selectedSupport (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (bX bZ e z : W) (j : I) (β : W → ℂ)
    (hβ : SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup) β)
    (hx : hammingNorm e + 1 ≤ d) (hz : hammingNorm z + 1 ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let v := polynomialJointKet α h₀ d ψ
    selectBoth p rawX rawZ (run p sX sZ α ha h₀ d bX bZ j
      (fun y => dataWeyl e z v y.1 * β y.2)) ∈ oneSiteShifted p v := by
  obtain ⟨E, hE, rfl⟩ := hβ
  exact run_siteErrors p sX sZ α ha h₀ hm bX bZ e z j E hE hx hz ψ rawX rawZ

omit [DecidableEq I] in
/-- Two radius-one labels compatible with the same translated raw
record must agree. This is a fixed incoming frame statement. -/
theorem oneSite_coset_unique (C : LinearCode (ZMod p) I) (frame r a a' : W)
    (hd : (3 : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ha : hammingNorm a ≤ 1) (ha' : hammingNorm a' ≤ 1)
    (hr : r - frame - a ∈ C) (hr' : r - frame - a' ∈ C) : a = a' := by
  have decode (x : W) (hx : hammingNorm x ≤ 1) (h : r - frame - x ∈ C) :
      correctionLeader C (r - frame) = x := by
    apply correctionLeader_eq_error C _ _ h
    exact (show ((2 * hammingNorm x + 1 : ℕ) : ℕ∞) ≤ 3 by
      exact_mod_cast (show 2 * hammingNorm x + 1 ≤ 3 by omega)).trans hd
  exact (decode a ha hr).symm.trans (decode a' ha' hr')


/-- The nonzero support of the clean spectator ket gives an actual
raw word in the translated code on every report copy. -/
theorem idealSpectator_coset (C : LinearCode (ZMod p) I) (q : ℕ) (e b : W)
    (u : Env) (hu : idealSpectator C q e b u ≠ 0) (j : I) :
    PrivateReports.readRaw (outputSplit.symm (0, u)) j - e ∈ C := by
  classical
  by_contra hn
  apply hu
  unfold idealSpectator
  apply Finset.sum_eq_zero
  intro t _
  have hn' : u ≠ (outputSplit (PrivateReports.reported C q
      ((0, b), fun i => (t i).val + e))).2 := by
    intro he
    apply hn
    rw [he]
    change (t j).val + e - e ∈ C
    rw [add_sub_cancel_right]
    exact (t j).property
  simp only [intactSpectator, ite_eq_right hn', mul_zero]

/-- For an actual generator of the first-stage Weyl span, a nonzero
outcome of the composed correction has the later raw report in the
translated phase code. The earlier bank remains live. -/
theorem finish_generator_phaseCoset (s : Schedule I) (C : LinearCode (ZMod p) I) (q : ℕ)
    (c : I → (ZMod p)ˣ) (a t z b : W)
    (ht : hammingNorm (t + z) ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : R × W → ℂ) (η : Env → ℂ)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C)
    (rawX rawZ : Raw I p) (r : R) (u : Banks) (x : W)
    (hn : dataSlice p (selectBoth p rawX rawZ (finish p s C q c b
      (dataSpectator (dataWeyl a t (dataWeyl 0 z v)) η))) r u x ≠ 0) (j : I) :
    rawZ j - weightedFourierPhaseShift p c (t + z) ∈ C := by
  let e := weightedFourierPhaseShift p c (t + z)
  let w := finish p s C q c b (dataSpectator (dataWeyl a t (dataWeyl 0 z v)) η)
  have hmask := selectBoth_dataSlice p w r u (rawX, rawZ) x
  have he : bankReport p u = (rawX, rawZ) := by
    by_contra hb
    exact hn (hmask.trans (ite_eq_right hb))
  have hslice : dataSlice p w r u x ≠ 0 := by
    intro hz
    exact hn (hmask.trans ((ite_eq_left he).trans hz))
  have hk : idealSpectator C q e b u.2 ≠ 0 := by
    intro hz
    have hz' : idealSpectator C q (weightedFourierPhaseShift p c (t + z)) b u.2 = 0 := hz
    apply hslice
    refine (congrArg (fun f : SOut → ℂ => dataSlice p f r u x)
      (finish_generator p s C q c a t z b ht hd v η hF)).trans ?_
    simp only [dataSlice, Pi.smul_apply, smul_eq_mul, bothSpectators,
      Equiv.apply_symm_apply, hz', mul_zero]
  have h := idealSpectator_coset p C q e b u.2 hk j
  have hr : PrivateReports.readRaw (outputSplit.symm (0, u.2)) = rawZ :=
    congrArg Prod.snd he
  rw [hr] at h
  exact h


omit [DecidableEq I] in
/-- At fixed incoming shifts, the claimed cosets of the two raw
records can identify at most one radius-one shift/phase pair. No
orthogonality is inferred across distinct incoming frames. -/
theorem twoCosets_identify (C₁ C₂ : LinearCode (ZMod p) I) (c : I → (ZMod p)ˣ)
    (e z r₁ r₂ a a' t t' : W)
    (hd₁ : (3 : ℕ∞) ≤ ClassicalCode.minDist (C₁ : Set W))
    (hd₂ : (3 : ℕ∞) ≤ ClassicalCode.minDist (C₂ : Set W))
    (ha : hammingNorm a ≤ 1) (ha' : hammingNorm a' ≤ 1)
    (ht : hammingNorm t ≤ 1) (ht' : hammingNorm t' ≤ 1)
    (h₁ : r₁ - e - a ∈ C₁) (h₁' : r₁ - e - a' ∈ C₁)
    (h₂ : r₂ - weightedFourierPhaseShift p c z - weightedFourierPhaseShift p c t ∈ C₂)
    (h₂' : r₂ - weightedFourierPhaseShift p c z - weightedFourierPhaseShift p c t' ∈ C₂) :
    (a, t) = (a', t') := by
  have hA := oneSite_coset_unique p C₁ e r₁ a a' hd₁ ha ha' h₁ h₁'
  have hT := oneSite_coset_unique p C₂ (weightedFourierPhaseShift p c z) r₂
    (weightedFourierPhaseShift p c t) (weightedFourierPhaseShift p c t') hd₂
    (by simpa only [hammingNorm_weightedFourierPhaseShift] using ht)
    (by simpa only [hammingNorm_weightedFourierPhaseShift] using ht') h₂ h₂'
  refine Prod.ext hA (funext fun i => ?_)
  have hi := congrFun hT i
  change -t i / (c i : ZMod p) = -t' i / (c i : ZMod p) at hi
  apply neg_injective
  simpa only [div_mul_cancel₀ _ (c i).ne_zero] using
    congrArg (fun a : ZMod p => a * (c i : ZMod p)) hi


end FTQCLean.AharonovBenOr.RecoveryCoherentMarkedTarget
