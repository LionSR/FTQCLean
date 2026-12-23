/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionColumnRecovery

/-!
# Simultaneous extraction and tail faults in both recovery bases

The native weighted Fourier layers surround the same addressed extraction
and recovery tail used for dit correction. The second extraction uses
one set of coordinates for the earlier residual and its own replacements.
The second tail contributes to the final span after that radius test.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations
open RepeatedExtraction (wordBasis)

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Ports" => PrivateReports.Site I p

noncomputable local instance dualCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Ambient input to the same half-round with all supplied target
weights. Keeping the map linear on all words lets it act on a coherent
input assembled from earlier branches. -/
noncomputable def runHalfInput {R : Type} (C : LinearCode (ZMod p) I) (b : W)
    (A : Matrix (Input I p) (Input I p) ℂ) (T : Matrix (Output I p) (Output I p) ℂ) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) where
  toFun ψ y := ∑ x : W, ∑ t : I → C,
    (T.submatrix id (attachTail b) * A) y.2 (wordBasis.symm (x, fun j => (t j).val)) *
      (targetAmplitude C * ψ (y.1, x))
  map_add' _ _ := by
    funext y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a _ := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro t _
    ring

/-- The ambient map agrees exactly with the codeword-indexed physical
evaluation for a translated, code-supported input. -/
theorem runHalfInput_weyl {R : Type} (C : LinearCode (ZMod p) I) (e z b : W)
    (A : Matrix (Input I p) (Input I p) ℂ) (T : Matrix (Output I p) (Output I p) ℂ)
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    runHalfInput C b A T (dataWeyl e z ψ) =
      runHalf C e b (fun y => dataWeyl 0 z ψ (y.1, y.2.val)) A T := by
  classical
  funext ⟨r, y⟩
  let kernel (x : W) := ∑ t : I → C,
    (T.submatrix id (attachTail b) * A) y (wordBasis.symm (x, fun j => (t j).val)) *
      (targetAmplitude C * dataWeyl e z ψ (r, x))
  change (∑ x, kernel x) = _
  rw [← Equiv.sum_comp (Equiv.addRight e) kernel]
  let S : Finset W := Finset.univ.filter (· ∈ C)
  have hS (x : W) : x ∈ S ↔ x ∈ C := by simp [S]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_subtype S hS]
    apply Finset.sum_congr rfl
    intro x _
    simp [kernel, inputBasis, dataWeyl]
  · intro x _ hx
    have h : ψ (r, x) = 0 := by
      by_contra hne
      exact hx ((hS x).mpr (hψ (r, x) hne))
    simp [kernel, dataWeyl, h]

/-- The actual weighted Fourier, noisy extraction and tail, and inverse
weighted Fourier. Raw wires, workspace and reserve are retained. -/
noncomputable def dualHalfRun {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((runHalfInput C b (evalHistory H.steps) (evalHistory T.steps)).comp
      (wordAction (weightedFourierCircuit p c).op))

theorem phaseBudget_weightedFourierPhaseShift (c : I → (ZMod p)ˣ) (D : Finset I) (z : W) :
    phaseBudget D (weightedFourierPhaseShift p c z) = phaseBudget D z := by
  have h : wordSupport (weightedFourierPhaseShift p c z) = wordSupport z := by
    ext i
    simp [weightedFourierPhaseShift, div_eq_zero_iff, (c i).ne_zero]
  simp only [phaseBudget, h]

/-- A phase in the base ket can be included with the residual phase.
This preserves all coefficients and changes only the support bound. -/
theorem weylSetSpan_phase_base {R : Type} (D E F : Finset I) (t : W)
    (hE : E ⊆ F) (ht : wordSupport t ⊆ D) (hD : D ⊆ F) (ψ : R × W → ℂ) :
    weylSetSpan E (dataWeyl 0 t ψ) ≤ weylSetSpan F ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  rw [dataWeyl_phase_dataWeyl]
  exact dataSpectator_weyl_mem F ψ a (z + t) (ha.trans hE)
    ((wordSupport_add z t).trans (Finset.union_subset (hz.trans hE) (ht.trans hD))) η

/-- Transport the coherent dit-half containment through both actual
Fourier layers. An incoming dit disturbance becomes a retained phase
in the rotated basis, and the incoming phase uses the extraction radius. -/
theorem dualHalfRun_weyl {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b a z : W) (D : Finset I) (ha : wordSupport a ⊆ D)
    (hz : phaseBudget H.coordinates z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    dualHalfRun H T c b (dataWeyl a z ψ) ∈
      weylSetSpan ((D ∪ H.coordinates) ∪ T.coordinates) ψ := by
  let v := wordAction (weightedFourierCircuit p c).op ψ
  let e := weightedFourierPhaseShift p c z
  let t := forwardPhase c a
  have he : phaseBudget H.coordinates e ≤ q := by
    simpa only [e, phaseBudget_weightedFourierPhaseShift] using hz
  have ht : wordSupport t ⊆ D := by simpa only [t, wordSupport_forwardPhase] using ha
  have hv : ∀ y, dataWeyl 0 t v y ≠ 0 → y.2 ∈ C := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, v, h]
  have hF : wordAction (weightedFourierCircuit p c).op (dataWeyl a z ψ) =
      QuditPauli.phaseChar p (t ⬝ᵥ e) • dataWeyl e t v := forwardFourier_dataWeyl c a z ψ
  rw [dualHalfRun, LinearMap.comp_apply, LinearMap.comp_apply, hF, map_smul, map_smul]
  apply Submodule.smul_mem
  apply inverseFourier_weylSetSpan
  rw [runHalfInput_weyl C e t b _ _ v hψ]
  have h := extraction_tail_recovered_coherent H T e b he hd
    (fun y => dataWeyl 0 t v (y.1, y.2.val))
  rw [extendCode_restrict C _ hv] at h
  have hE : H.coordinates ∪ T.coordinates ⊆ (D ∪ H.coordinates) ∪ T.coordinates :=
    Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right
  exact weylSetSpan_phase_base D _ _ t hE ht
    (Finset.subset_union_left.trans Finset.subset_union_left) v h

/-- A noisy complementary half consumes a whole earlier span. The
second extraction radius charges the union of the earlier disturbance
and the second extraction columns. Both tails stay at their own sites. -/
theorem dualHalfRun_after_weylSetSpan {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (z b : W) (D : Finset I)
    (hz : phaseBudget (D ∪ H.coordinates) z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z ψ))
    (raw : Raw I p) :
    selectRaw raw (dualHalfRun H T c b (keepEarlierPorts w)) ∈
      stitchedWeylSpan ((D ∪ H.coordinates) ∪ T.coordinates) ψ := by
  let L := (selectRaw (R := R × Env) raw).comp (dualHalfRun H T c b)
  apply branch_after_weylSetSpan c z D _ ψ hψ L _ w hw
  intro a t ha ht v hv
  exact selectRaw_weylSetSpan _ _ raw _
    (dualHalfRun_weyl H T c b a (t + z) D ha ((phaseBudget_add_le_union D _ z t ht).trans hz)
      hd v hv)

/-- Both physical half-rounds may have simultaneous arbitrary local
extraction and tail replacements. Each fixed pair of raw records keeps
the original joint amplitudes with both spectator banks and reference. -/
theorem stitched_extraction_tail_histories {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : W)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hz : phaseBudget ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) z ≤ qZ)
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (rawX rawZ : Raw I p) :
    let ψ' : R × B → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    let w := selectRaw rawX (runHalf B e bX ψ' (evalHistory HX.steps) (evalHistory TX.steps))
    selectRaw rawZ (dualHalfRun HZ TZ c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan (((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) ∪ TZ.coordinates)
        ψ := by
  intro ψ' w
  apply dualHalfRun_after_weylSetSpan HZ TZ c z bZ _ hz hZ ψ hF w _ rawZ
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ B := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  have h := extraction_tail_recovered HX TX e bX he hX ψ' rawX
  rwa [show extendCode B ψ' = _ from extendCode_restrict B _ hψz] at h

omit [DecidableEq I] in
private theorem radius_le_minDist (α : W) (hα : Function.Injective α) {k q : ℕ}
    (hk : 1 ≤ k) (h : 2 * q + k ≤ Fintype.card I) :
    ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W) := by
  have hm := minDist_reedSolomon hα hk (by omega : k ≤ Fintype.card I)
  have hcast : ((2 * q + 1 : ℕ) : ℕ∞) + (k : ℕ∞) ≤ Fintype.card I + 1 := by
    exact_mod_cast (show 2 * q + 1 + k ≤ Fintype.card I + 1 by omega)
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top k)).mp (hm ▸ hcast)

/-- At the published block length, both noisy halves act on the actual
polynomial logical/reference ket with radii `d` and `d / 2`. -/
theorem stitched_polynomial_extraction_tails {R : Type}
    (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    {sX sZ : Schedule I} {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory (reedSolomon α (d + 1)) d sX.order waitsX)
    (HZ : ExtractionHistory sZ p)
    (TZ : TailHistory (reedSolomon α (2 * d + 1)) (d / 2) sZ.order waitsZ)
    (e z bX bZ : W) (he : phaseBudget HX.coordinates e ≤ d)
    (hz : phaseBudget ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let c := polynomialFourierWeights p α hα hα₀
    let v := polynomialJointKet α hα₀ d ψ
    let ψ' : R × reedSolomon α (d + 1) → ℂ := fun y => dataWeyl 0 z v (y.1, y.2.val)
    let w := selectRaw rawX (runHalf (reedSolomon α (d + 1)) e bX ψ'
      (evalHistory HX.steps) (evalHistory TX.steps))
    selectRaw rawZ (dualHalfRun HZ TZ c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan (((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) ∪ TZ.coordinates)
        v := by
  intro c v ψ' w
  exact stitched_extraction_tail_histories HX TX HZ TZ c e z bX bZ he
    (radius_le_minDist α hα (by omega) (by omega)) hz
    (radius_le_minDist α hα (by omega) (by omega)) v
    (polynomialJointKet_support α hα₀ d ψ)
    (by simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α hα hα₀ (d := d) (by omega) ψ) rawX rawZ

end FTQCLean.AharonovBenOr.RecoveryFaultSets
