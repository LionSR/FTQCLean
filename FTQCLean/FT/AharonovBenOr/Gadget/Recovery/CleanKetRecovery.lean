/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CoherentTwoHalfRecords

/-!
# Clean native recovery factors at the ket level

The clean dit and phase schedules remove a correctable joint Weyl
label without inspecting the logical/reference amplitudes. All
physical outputs are retained. A coherent sum of good errors
can therefore be corrected before tracing any environment.
-/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p

/-- Lift a ket by an arbitrary auxiliary amplitude. This is used
with the actual retained ports and also with two earlier banks. -/
def attachAux {R S : Type} (ψ : R × W → ℂ) (η : S → ℂ) : (R × S) × W → ℂ :=
  fun y => ψ (y.1.1, y.2) * η y.1.2

theorem wordAction_attachAux {R S : Type} (M : Matrix W W ℂ)
    (ψ : R × W → ℂ) (η : S → ℂ) :
    wordAction M (attachAux ψ η) = attachAux (wordAction M ψ) η := by
  funext ⟨⟨r, u⟩, y⟩
  change (∑ x, M y x * (ψ (r, x) * η u)) = (∑ x, M y x * ψ (r, x)) * η u
  simp only [Finset.sum_mul, mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem attachAux_support {R S : Type} (C : LinearCode (ZMod p) I)
    (ψ : R × W → ℂ) (η : S → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ C) :
    ∀ y, attachAux ψ η y ≠ 0 → y.2 ∈ C := by
  rintro ⟨⟨r, u⟩, x⟩ h
  apply hψ (r, x)
  intro hzero
  apply h
  exact mul_eq_zero.mpr (Or.inl hzero)

omit [DecidableEq I] in
theorem dataWeyl_zero_zero {R : Type} (ψ : R × W → ℂ) :
    dataWeyl 0 0 ψ = ψ := by
  funext y
  simp [dataWeyl, dotProduct]

/-- Actual clean phase round: weighted Fourier, addressed extraction
and private recovery, then inverse weighted Fourier on data only. -/
noncomputable def cleanPhaseKet {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((runInput C q s.visits s.order b).comp (wordAction (weightedFourierCircuit p c).op))

/-- Remove a pure phase error coherently, while retaining its
physical record amplitudes. The rotated shift is the negative
inverse-weighted phase label, not its positive counterpart. -/
theorem cleanPhaseKet_weyl {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (z b : W) (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    cleanPhaseKet C q s c b (dataWeyl 0 z ψ) =
      dataSpectator ψ (idealSpectator C q (weightedFourierPhaseShift p c z) b) := by
  let V := (weightedFourierCircuit p c).op
  let e := weightedFourierPhaseShift p c z
  have hf : forwardPhase c (0 : W) = 0 := by
    funext i
    simp [forwardPhase]
  have hshift : wordAction V (dataWeyl 0 z ψ) = dataWeyl e 0 (wordAction V ψ) := by
    simpa [V, e, hf, dotProduct] using forwardFourier_dataWeyl c 0 z ψ
  have hnorm : hammingNorm e = hammingNorm z := hammingNorm_weightedFourierPhaseShift c z
  have heZ : hammingNorm e ≤ q := by simpa only [hnorm] using hz
  have heD : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    simpa only [hnorm] using hd
  have he := runInput_dataWeyl C q s.visits s.visits_nodup s.all_visits
    s.order s.order_nodup s.all_lanes e 0 b heZ heD (wordAction V ψ) hψ
  unfold cleanPhaseKet
  simp only [LinearMap.comp_apply]
  change onData (weightedFourierCircuit p c).adjoint.op
    (runInput C q s.visits s.order b (wordAction V (dataWeyl 0 z ψ))) = _
  rw [hshift, he, dataWeyl_zero_zero, onData_dataSpectator, wordFourier_cancel]

/-- The actual consecutive native clean schedules, keeping the first
workspace attached as a quantum reference for the second. -/
noncomputable def cleanWeylKet {R : Type} (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bX bZ : W) :
    (R × W → ℂ) →ₗ[ℂ] ((R × Env) × Output I p → ℂ) :=
  (cleanPhaseKet C qZ sZ c bZ).comp (keepEarlierPorts.comp
    (runInput B qX sX.visits sX.order bX))

/-- With both radii satisfied, the exact clean output is the original
ket times one physical environment vector. Unlike a density identity
for one Weyl label, this can be superposed with other error labels. -/
theorem cleanWeylKet_dataWeyl {R : Type} (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (a z bX bZ : W)
    (ha : hammingNorm a ≤ qX) (hz : hammingNorm z ≤ qZ)
    (hB : ((2 * hammingNorm a + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hψF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    cleanWeylKet B C qX qZ sX sZ c bX bZ (dataWeyl a z ψ) =
      bothSpectators ψ (fun u => idealSpectator B qX a bX u.1 *
        idealSpectator C qZ (weightedFourierPhaseShift p c z) bZ u.2) := by
  let η := idealSpectator B qX a bX
  let U := (weightedFourierCircuit p c).op
  unfold cleanWeylKet
  simp only [LinearMap.comp_apply]
  rw [runInput_dataWeyl B qX sX.visits sX.visits_nodup sX.all_visits
    sX.order sX.order_nodup sX.all_lanes a z bX ha hB ψ hψ, keepEarlierPorts_dataWeyl]
  change cleanPhaseKet C qZ sZ c bZ (dataWeyl 0 z (attachAux ψ η)) = _
  have hψA : ∀ y, wordAction U (attachAux ψ η) y ≠ 0 → y.2 ∈ C := by
    rw [wordAction_attachAux]
    exact attachAux_support C _ η hψF
  rw [cleanPhaseKet_weyl C qZ sZ c z bZ hz hC _ hψA]
  funext ⟨⟨r, u⟩, y⟩
  exact mul_assoc _ _ _

/-- The set of kets that preserve a prescribed data/reference state,
allowing arbitrary coherent amplitudes in the two physical banks. -/
def bothSpectatorLinear {R : Type} (ψ : R × W → ℂ) :
    (Env × Env → ℂ) →ₗ[ℂ] ((R × Env) × Output I p → ℂ) where
  toFun := bothSpectators ψ
  map_add' _ _ := by
    funext y
    exact mul_add _ _ _
  map_smul' _ _ := by
    funext y
    exact mul_left_comm _ _ _

/-- Trace-respecting selection of actual raw records does not touch
the logical factor of an already factored ket. -/
theorem selectBothFinal_bothSpectators {R : Type} (rX rZ : Raw I p)
    (ψ : R × W → ℂ) (η : Env × Env → ℂ) :
    selectBothFinal rX rZ (bothSpectators ψ η) =
      bothSpectators ψ (fun u =>
        if earlierRaw u.1 = rX ∧ earlierRaw u.2 = rZ then η u else 0) := by
  funext ⟨⟨r, u⟩, y⟩
  have hy : earlierRaw (outputSplit y).2 = PrivateReports.readRaw y := by
    exact (earlierRaw_split (outputSplit y).1 (outputSplit y).2).symm.trans
      (congrArg PrivateReports.readRaw (outputSplit.symm_apply_apply y))
  change (if earlierRaw u = rX ∧ PrivateReports.readRaw y = rZ
    then ψ (r, readData y) * η (u, (outputSplit y).2) else 0) =
    ψ (r, readData y) * (if earlierRaw u = rX ∧ earlierRaw (outputSplit y).2 = rZ
      then η (u, (outputSplit y).2) else 0)
  rw [hy]
  split_ifs <;> simp

/-- Move both earlier physical workspaces into the live reference
without altering their joint amplitudes. -/
def keepBothEarlier {R : Type} :
    ((R × Env) × Output I p → ℂ) →ₗ[ℂ] ((R × (Env × Env)) × W → ℂ) where
  toFun w y := w ((y.1.1, y.1.2.1), outputSplit.symm (y.2, y.1.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem keepBothEarlier_dataWeyl {R : Type} (a z : W)
    (ψ : R × W → ℂ) (η : Env × Env → ℂ) :
    keepBothEarlier (bothSpectators (dataWeyl a z ψ) η) =
      dataWeyl a z (attachAux ψ η) := by
  funext ⟨⟨r, u⟩, x⟩
  have h := (outputSplit (I := I) (p := p)).apply_symm_apply (x, u.2)
  change dataWeyl a z ψ (r, (outputSplit (outputSplit.symm (x, u.2))).1) *
    η (u.1, (outputSplit (outputSplit.symm (x, u.2))).2) = _
  rw [h]
  exact mul_assoc _ _ _

/-- The four old and terminal banks need not be separable from one
another. This range specifies independence only from the prescribed
data/reference ket. -/
def terminalSpectatorLinear {R S : Type} (ψ : R × W → ℂ) :
    (S × (Env × Env) → ℂ) →ₗ[ℂ] (((R × S) × Env) × Output I p → ℂ) where
  toFun η y := ψ (y.1.1.1, readData y.2) * η (y.1.1.2, y.1.2, (outputSplit y.2).2)
  map_add' _ _ := by
    funext y
    exact mul_add _ _ _
  map_smul' _ _ := by
    funext y
    exact mul_left_comm _ _ _

/-- A terminal clean pair restores the entire input/reference ket
from any coherent state in the stitched good span. The bound charges
the union of coordinates just once. This is not a correctness claim
for a terminal pair with additional faults or dirty resources. -/
theorem cleanWeylKet_stitchedGoodSpan {R : Type}
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ)
    (sX sZ : Schedule I) (c : I → (ZMod p)ˣ) (bX bZ : W)
    (D : Finset I) (hX : D.card ≤ qX) (hZ : D.card ≤ qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hψF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (w : (R × Env) × Output I p → ℂ) (hw : w ∈ stitchedWeylSpan D ψ) :
    cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w) ∈
      (terminalSpectatorLinear (S := Env × Env) ψ).range := by
  change w ∈ (terminalSpectatorLinear (S := Env × Env) ψ).range.comap
    ((cleanWeylKet B C qX qZ sX sZ c bX bZ).comp keepBothEarlier)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  have hwa := (hammingNorm_eq_support_card a).trans_le (Finset.card_le_card ha)
  have hwz := (hammingNorm_eq_support_card z).trans_le (Finset.card_le_card hz)
  have haX : hammingNorm a ≤ qX := hwa.trans hX
  have hzZ : hammingNorm z ≤ qZ := hwz.trans hZ
  have hda : ((2 * hammingNorm a + 1 : ℕ) : ℕ∞) ≤ ((2 * qX + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast (show 2 * hammingNorm a + 1 ≤ 2 * qX + 1 by omega)
  have hdz : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ((2 * qZ + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast (show 2 * hammingNorm z + 1 ≤ 2 * qZ + 1 by omega)
  let U := (weightedFourierCircuit p c).op
  have hη : ∀ y, wordAction U (attachAux ψ η) y ≠ 0 → y.2 ∈ C := by
    rw [wordAction_attachAux]
    exact attachAux_support C _ η hψF
  change cleanWeylKet B C qX qZ sX sZ c bX bZ
    (keepBothEarlier (bothSpectators (dataWeyl a z ψ) η)) ∈
      (terminalSpectatorLinear (S := Env × Env) ψ).range
  rw [keepBothEarlier_dataWeyl, cleanWeylKet_dataWeyl B C qX qZ sX sZ c a z bX bZ
    haX hzZ (hda.trans hB) (hdz.trans hC) _ (attachAux_support B ψ η hψ) hη]
  refine ⟨fun u => η u.1 * (idealSpectator B qX a bX u.2.1 *
    idealSpectator C qZ (weightedFourierPhaseShift p c z) bZ u.2.2), ?_⟩
  funext y
  exact (mul_assoc _ _ _).symm

/-- Give the composition a single physical entry point. With the
stated margins for the noisy prefixes and a small enough residual
coordinate union, both selected raw reports followed by a clean
terminal pair retain the same data/reference ket. -/
theorem cleanWeylKet_after_noisy_halves {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List (PrivateReports.Site I p)}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ bTX bTZ : W)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hz : phaseBudget ((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) z ≤ qZ)
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hrX : (((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) ∪ TZ.coordinates).card ≤ qX)
    (hrZ : (((HX.coordinates ∪ TX.coordinates) ∪ HZ.coordinates) ∪ TZ.coordinates).card ≤ qZ)
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hψF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (rX rZ : Raw I p) :
    let ψ' : R × B → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    let w := runHalf B e bX ψ' (evalHistory HX.steps) (evalHistory TX.steps)
    let v := selectBothFinal rX rZ (dualHalfRun HZ TZ c bZ (keepEarlierPorts w))
    cleanWeylKet B C qX qZ sX sZ c bTX bTZ (keepBothEarlier v) ∈
      (terminalSpectatorLinear (S := Env × Env) ψ).range := by
  intro ψ' w v
  have hv := stitched_extraction_tail_histories HX TX HZ TZ c e z bX bZ he hX hz hZ
    ψ hψ hψF rX rZ
  change cleanWeylKet B C qX qZ sX sZ c bTX bTZ
    (keepBothEarlier (selectBothFinal rX rZ (dualHalfRun HZ TZ c bZ (keepEarlierPorts w)))) ∈ _
  rw [selectBothFinal_dualHalfRun]
  exact cleanWeylKet_stitchedGoodSpan B C qX qZ sX sZ c bTX bTZ _ hrX hrZ
    hX hZ ψ hψ hψF _ hv

/-- A terminal factored output preserves each data/reference matrix
entry after discarding all workspaces, times the squared norm of its
full environment. The identity also handles cross operators between
two distinct coherent histories, with their environment overlap. -/
theorem terminalSpectator_trace_cross {R S : Type} [Fintype S]
    (ψ φ : R × W → ℂ) (η ξ : S × (Env × Env) → ℂ) (r r' : R) (x x' : W) :
    (∑ u : S, ∑ t : Env, ∑ v : Env,
      terminalSpectatorLinear ψ η (((r, u), t), outputSplit.symm (x, v)) *
        star (terminalSpectatorLinear φ ξ (((r', u), t), outputSplit.symm (x', v)))) =
      (∑ u : S, ∑ t : Env, ∑ v : Env, η (u, t, v) * star (ξ (u, t, v))) *
        (ψ (r, x) * star (φ (r', x'))) := by
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro v _
  have h (d : W) := (outputSplit (I := I) (p := p)).apply_symm_apply (d, v)
  change (ψ (r, (outputSplit (outputSplit.symm (x, v))).1) *
      η (u, t, (outputSplit (outputSplit.symm (x, v))).2)) *
    star (φ (r', (outputSplit (outputSplit.symm (x', v))).1) *
      ξ (u, t, (outputSplit (outputSplit.symm (x', v))).2)) = _
  rw [h, h, star_mul]
  ring

end FTQCLean.AharonovBenOr.RecoveryFaultSets
