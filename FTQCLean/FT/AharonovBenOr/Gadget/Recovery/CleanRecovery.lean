/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CoherentRecords
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Clean recovery on vectors and the trace of a recovery half

The native clean recovery preserves norms, factors on kets into the logical state and a syndrome
state, and each half with faults preserves the trace after its records are summed.
-/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

/-!
## Clean native recovery factors at the ket level

The clean dit and phase schedules remove a correctable joint Weyl
label without inspecting the logical/reference amplitudes. All
physical outputs are retained. A coherent sum of good errors
can therefore be corrected before tracing any environment.
-/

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

namespace FTQCLean.AharonovBenOr

/-!
## Norm preservation of native clean recovery

The clean targets and reserve are supplied. Loading them into the
scheduled unitary imposes no condition on the incoming data word.
The output keeps every physical port, including reports on rejection.
-/

/-- Sum the quantum basis while holding two reference indices fixed. -/
def slicePair {R A : Type*} [Fintype A] (v w : R × A → ℂ) (r s : R) : ℂ :=
  ∑ a, star (v (r, a)) * w (s, a)

/-- Preserve all data inner products at fixed reference indices. -/
def PreservesSlicePair {R A B : Type*} [Fintype A] [Fintype B]
    (F : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)) : Prop :=
  ∀ v w r s, slicePair (F v) (F w) r s = slicePair v w r s

theorem PreservesSlicePair.comp {R A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    {F : (R × B → ℂ) →ₗ[ℂ] (R × D → ℂ)}
    {G : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)}
    (hF : PreservesSlicePair F) (hG : PreservesSlicePair G) : PreservesSlicePair (F.comp G) := by
  intro v w r s
  exact (hF (G v) (G w) r s).trans (hG v w r s)

theorem dotProduct_unitary_mulVec {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℂ) (hM : Mᴴ * M = 1) (v w : A → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]

section Embed

variable {A T B : Type*} [Fintype A] [Fintype T] [Fintype B]

/-- Tensor with a supplied resource and place the result injectively
into a larger computational basis, setting all other entries to zero. -/
noncomputable def embeddedResource (f : (A × T) ↪ B) (η : T → ℂ) (v : A → ℂ) (b : B) : ℂ :=
  open Classical in
  ∑ a, ∑ t, if b = f (a, t) then η t * v a else 0

omit [Fintype B] in
theorem embeddedResource_on (f : (A × T) ↪ B) (η : T → ℂ) (v : A → ℂ) (a : A) (t : T) :
    embeddedResource f η v (f (a, t)) = η t * v a := by
  classical
  unfold embeddedResource
  simp only [f.injective.eq_iff, Prod.mk.injEq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

omit [Fintype B] in
theorem embeddedResource_off (f : (A × T) ↪ B) (η : T → ℂ) (v : A → ℂ) (b : B)
    (hb : b ∉ Set.range f) : embeddedResource f η v b = 0 := by
  classical
  unfold embeddedResource
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro t _
  exact ite_eq_right fun h => hb ⟨(a, t), h.symm⟩

/-- The embedded resource contributes exactly its overlap, also when
the two incoming amplitudes differ. -/
theorem embeddedResource_pair (f : (A × T) ↪ B) (η ξ : T → ℂ) (v w : A → ℂ) :
    (∑ b, star (embeddedResource f η v b) * embeddedResource f ξ w b) =
      (∑ t, star (η t) * ξ t) * ∑ a, star (v a) * w a := by
  classical
  let S : Finset B := Finset.univ.map f
  let F (b : B) := star (embeddedResource f η v b) * embeddedResource f ξ w b
  have hoff : ∀ b ∉ S, F b = 0 := by
    intro b hb
    have hr : b ∉ Set.range f := by simpa [S] using hb
    change star (embeddedResource f η v b) * embeddedResource f ξ w b = 0
    rw [embeddedResource_off f η v b hr, star_zero, zero_mul]
  change (∑ b, F b) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => hoff b hb)]
  change (∑ b ∈ Finset.univ.map f, F b) = _
  rw [Finset.sum_map, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  simp only [F, embeddedResource_on, star_mul]
  ring

end Embed

namespace RecoveryFaultSets

open FeedbackGate
open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p

noncomputable local instance cleanEnvFintype : Fintype Env := inferInstance

noncomputable local instance cleanCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- The actual load map includes the preceding complete SUM circuit
and inserts the fixed reserve and zero scratch. -/
theorem loaded_injective (visits : List (I × I)) (b : W) :
    Function.Injective (loaded visits b) := by
  intro x y h
  apply (schedulePerm (RepeatedExtraction.extractionSchedule visits)).injective
  apply (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).injective
  exact Prod.ext (congrArg readData h) (congrArg PrivateReports.readRaw h)

/-- The complete physical action on a data word and the supplied
target tuple. Off the image the amplitude is exactly zero. -/
noncomputable def cleanBasisEmbedding (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (order : List I) (b : W) :
    (W × (I → C)) ↪ Output I p where
  toFun u := schedulePerm (PrivateReports.reportAndUse C q order)
    (loaded visits b (RepeatedExtraction.wordBasis.symm (u.1, fun j => (u.2 j).val)))
  inj' := by
    rintro ⟨x, t⟩ ⟨y, s⟩ h
    have h' := (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).symm.injective
      (loaded_injective visits b
        ((schedulePerm (PrivateReports.reportAndUse C q order)).injective h))
    have hdata : x = y := congrArg (fun u : W × (I → W) => u.1) h'
    have htarget : t = s := funext fun j =>
      Subtype.ext (congrArg (fun u : W × (I → W) => u.2 j) h')
    exact Prod.ext hdata htarget

theorem targetTuple_normalized (C : LinearCode (ZMod p) I) :
    ∑ _t : I → C, star (targetAmplitude C) * targetAmplitude C = 1 := by
  let n := Nat.card C
  have hn : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from Nat.ne_of_gt (Nat.card_pos (α := C)))
  have hc : (Nat.card C.toAddSubgroup : ℂ) = n := rfl
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ← Nat.card_eq_fintype_card]
  rw [targetAmplitude, star_pow, ← mul_pow, syndromeAmplitude_star_mul, hc]
  rw [nsmul_eq_mul, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ hn, one_pow]

/-- The amplitude of the actual clean recovery is the embedding of
the supplied resource. This identity includes rejected reports. -/
theorem runInput_eq_embeddedResource {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (order : List I) (b : W)
    (w : R × W → ℂ) (r : R) (y : Output I p) :
    runInput C q visits order b w (r, y) =
      embeddedResource (cleanBasisEmbedding C q visits order b)
        (fun _ => targetAmplitude C) (fun x => w (r, x)) y := by
  classical
  simp only [runInput, runInputWithTail, LinearMap.coe_mk, AddHom.coe_mk,
    tailGates, eval_addressed, Qudit.permMatrix_apply, embeddedResource,
    cleanBasisEmbedding, ite_mul, one_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro t _
  let h := y = cleanBasisEmbedding C q visits order b (x, t)
  by_cases hh : h
  · exact (ite_eq_left hh).trans (ite_eq_left hh).symm
  · exact (ite_eq_right hh).trans (ite_eq_right hh).symm

/-- The actual clean dit circuit preserves the full quantum inner
product, not merely total probability on an accepted code coset. -/
theorem runInput_preservesSlicePair {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (visits : List (I × I)) (order : List I) (b : W) :
    PreservesSlicePair (runInput (R := R) C q visits order b) := by
  intro v w r s
  simp only [slicePair, runInput_eq_embeddedResource]
  rw [embeddedResource_pair, targetTuple_normalized, one_mul]

theorem wordAction_preservesSlicePair {R : Type} (M : Matrix W W ℂ) (hM : Mᴴ * M = 1) :
    PreservesSlicePair (wordAction (R := R) M) := by
  intro v w r s
  change star (M *ᵥ fun x => v (r, x)) ⬝ᵥ (M *ᵥ fun x => w (s, x)) =
    star (fun x => v (r, x)) ⬝ᵥ fun x => w (s, x)
  exact dotProduct_unitary_mulVec M hM _ _

/-- The inverse weighted layer acts on data only. Each retained bank
is summed separately in the inner-product check. -/
theorem onData_preservesSlicePair {R : Type} (M : Matrix W W ℂ) (hM : Mᴴ * M = 1) :
    PreservesSlicePair (onData (R := R) M) := by
  classical
  intro v w r s
  unfold slicePair
  rw [← Equiv.sum_comp outputSplit.symm, ← Equiv.sum_comp outputSplit.symm]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x u => star (v (r, outputSplit.symm (x, u))) * w (s, outputSplit.symm (x, u)))]
  apply Finset.sum_congr rfl
  intro u _
  have hset (x y : W) :
      setData (outputSplit.symm (x, u)) y = outputSplit.symm (y, u) := by
    funext a
    by_cases ha : a.2 = .inr 0
    · simp [setData, outputSplit, ha]
    · simp [setData, outputSplit, ha]
  have hread (x : W) : readData (outputSplit.symm (x, u)) = x :=
    congrArg Prod.fst (outputSplit.apply_symm_apply (x, u))
  simpa only [onData, LinearMap.coe_mk, AddHom.coe_mk, hset, hread, dotProduct, Pi.star_apply]
    using dotProduct_unitary_mulVec M hM
      (fun x => v (r, outputSplit.symm (x, u))) (fun x => w (s, outputSplit.symm (x, u)))

/-- No data or reference support condition is needed for clean
normalization in the conjugated phase half. -/
theorem cleanPhaseKet_preservesSlicePair {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    (s : Schedule I) (c : I → (ZMod p)ˣ) (b : W) :
    PreservesSlicePair (cleanPhaseKet (R := R) C q s c b) := by
  let U := weightedFourierCircuit p c
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hV := Matrix.mem_unitaryGroup_iff'.mp U.adjoint.op_mem_unitaryGroup
  exact (onData_preservesSlicePair U.adjoint.op hV).comp
    ((runInput_preservesSlicePair C q s.visits s.order b).comp
      (wordAction_preservesSlicePair U.op hU))

/-- The conjugate-first pairing on the whole reference/data ket. -/
def jointPair {R A : Type*} [Fintype R] [Fintype A] (v w : R × A → ℂ) : ℂ :=
  ∑ r : R, slicePair v w r r

theorem jointPair_of_preservesSlicePair {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    {F : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)} (hF : PreservesSlicePair F)
    (v w : R × A → ℂ) :
    jointPair (F v) (F w) = jointPair v w := by
  exact Finset.sum_congr rfl fun r _ => hF v w r r

/-- Moving the first physical workspace into the reference changes
only summation order. Its coherent amplitudes remain untouched. -/
theorem keepEarlierPorts_jointPair {R : Type} [Fintype R] (v w : R × Output I p → ℂ) :
    jointPair (keepEarlierPorts v) (keepEarlierPorts w) = jointPair v w := by
  classical
  unfold jointPair
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  unfold slicePair
  rw [← Equiv.sum_comp outputSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Both actual clean halves preserve the pair of arbitrary input
amplitudes. Specializing to equal inputs gives probability
preservation without postselecting reports or narrowing the domain. -/
theorem cleanWeylKet_jointPair {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (v w : R × W → ℂ) :
    jointPair (cleanWeylKet B C qX qZ sX sZ c bX bZ v)
      (cleanWeylKet B C qX qZ sX sZ c bX bZ w) = jointPair v w := by
  simp only [cleanWeylKet, LinearMap.comp_apply,
    jointPair_of_preservesSlicePair (cleanPhaseKet_preservesSlicePair C qZ sZ c bZ),
    keepEarlierPorts_jointPair,
    jointPair_of_preservesSlicePair (runInput_preservesSlicePair B qX sX.visits sX.order bX)]

/-- Reindexing both old workspaces in the clean-terminal interface is
also a coherent isometry, not two independent replacements. -/
theorem keepBothEarlier_jointPair {R : Type} [Fintype R]
    (v w : (R × Env) × Output I p → ℂ) :
    jointPair (keepBothEarlier v) (keepBothEarlier w) = jointPair v w := by
  classical
  unfold jointPair
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  unfold slicePair
  rw [← Equiv.sum_comp outputSplit.symm, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- The clean terminal pair preserves the cross weight of two
unnormalized input histories before any trace or acceptance test. -/
theorem cleanWeylKet_stitched_jointPair {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W) (v w : (R × Env) × Output I p → ℂ) :
    jointPair (cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier v))
      (cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w)) = jointPair v w := by
  rw [cleanWeylKet_jointPair, keepBothEarlier_jointPair]

/-- The full pairing of factored terminal kets splits into the
physical environment overlap and the prescribed logical overlap. -/
theorem terminalSpectator_jointPair {R S : Type} [Fintype R] [Fintype S]
    (ψ φ : R × W → ℂ) (η ξ : S × (Env × Env) → ℂ) :
    jointPair (terminalSpectatorLinear ψ η) (terminalSpectatorLinear φ ξ) =
      (∑ u : S, ∑ t : Env, ∑ v : Env, star (η (u, t, v)) * ξ (u, t, v)) *
        jointPair ψ φ := by
  classical
  let K (u : S) (t v : Env) := star (η (u, t, v)) * ξ (u, t, v)
  let L (r : R) (x : W) := star (ψ (r, x)) * φ (r, x)
  have h (r : R) (u : S) (t : Env) :
      slicePair (terminalSpectatorLinear ψ η) (terminalSpectatorLinear φ ξ)
        ((r, u), t) ((r, u), t) = ∑ x : W, ∑ v : Env, K u t v * L r x := by
    unfold slicePair
    rw [← Equiv.sum_comp outputSplit.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro v _
    have hs := (outputSplit (I := I) (p := p)).apply_symm_apply (x, v)
    change star (ψ (r, (outputSplit (outputSplit.symm (x, v))).1) *
        η (u, t, (outputSplit (outputSplit.symm (x, v))).2)) *
      (φ (r, (outputSplit (outputSplit.symm (x, v))).1) *
        ξ (u, t, (outputSplit (outputSplit.symm (x, v))).2)) = _
    rw [hs, star_mul]
    dsimp [K, L]
    ring
  unfold jointPair
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [h]
  change (∑ r : R, ∑ u : S, ∑ t : Env, ∑ x : W, ∑ v : Env, K u t v * L r x) =
    (∑ u : S, ∑ t : Env, ∑ v : Env, K u t v) * ∑ r : R, ∑ x : W, L r x
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have he (u : S) : (∑ t : Env, ∑ x : W, ∑ v : Env, K u t v * L r x) =
      ∑ x : W, ∑ t : Env, ∑ v : Env, K u t v * L r x := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.sum_mul]

/-- For a unit prescribed ket, an admitted good branch has unchanged
mass. The entire coherent sum of its paths, not separate path
probabilities, determines the environment weight. -/
theorem goodHistory_environmentMass {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W)
    (ψ : R × W → ℂ) (hψ : jointPair ψ ψ = 1)
    (w : (R × Env) × Output I p → ℂ) (η : (Env × Env) × (Env × Env) → ℂ)
    (h : cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w) = terminalSpectatorLinear ψ η) :
    (∑ u : Env × Env, ∑ t : Env, ∑ v : Env, star (η (u, t, v)) * η (u, t, v)) =
      jointPair w w := by
  have hs := cleanWeylKet_stitched_jointPair B C qX qZ sX sZ c bX bZ w w
  rw [h, terminalSpectator_jointPair, hψ, mul_one] at hs
  exact hs

/-- The conditional good operator is exactly the original operator
times the unnormalized input history weight, entry by entry. -/
theorem goodHistory_traceEntry {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W)
    (ψ : R × W → ℂ) (hψ : jointPair ψ ψ = 1)
    (w : (R × Env) × Output I p → ℂ) (η : (Env × Env) × (Env × Env) → ℂ)
    (h : cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w) = terminalSpectatorLinear ψ η)
    (r r' : R) (x x' : W) :
    let out := cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w)
    (∑ u : Env × Env, ∑ t : Env, ∑ v : Env,
      out (((r, u), t), outputSplit.symm (x, v)) *
        star (out (((r', u), t), outputSplit.symm (x', v)))) =
      jointPair w w * (ψ (r, x) * star (ψ (r', x'))) := by
  dsimp only
  rw [h, terminalSpectator_trace_cross]
  have hs := goodHistory_environmentMass B C qX qZ sX sZ c bX bZ ψ hψ w η h
  simp_rw [mul_comm (η (_, _, _))] at ⊢
  rw [hs]

/-- The coherent good-span certificate is enough for the exact
subnormalized output formula. No environment witness is an input. -/
theorem stitchedGoodSpan_traceEntry {R : Type} [Fintype R]
    (B C : LinearCode (ZMod p) I) (qX qZ : ℕ) (sX sZ : Schedule I)
    (c : I → (ZMod p)ˣ) (bX bZ : W)
    (D : Finset I) (hX : D.card ≤ qX) (hZ : D.card ≤ qZ)
    (hB : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hC : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hψF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (hunit : jointPair ψ ψ = 1) (w : (R × Env) × Output I p → ℂ) (hw : w ∈ stitchedWeylSpan D ψ)
    (r r' : R) (x x' : W) :
    let out := cleanWeylKet B C qX qZ sX sZ c bX bZ (keepBothEarlier w)
    (∑ u : Env × Env, ∑ t : Env, ∑ v : Env,
      out (((r, u), t), outputSplit.symm (x, v)) *
        star (out (((r', u), t), outputSplit.symm (x', v)))) =
      jointPair w w * (ψ (r, x) * star (ψ (r', x'))) := by
  obtain ⟨η, hη⟩ :=
    cleanWeylKet_stitchedGoodSpan B C qX qZ sX sZ c bX bZ D hX hZ hB hC ψ hψ hψF w hw
  exact goodHistory_traceEntry B C qX qZ sX sZ c bX bZ ψ hunit w η hη.symm r r' x x'

end RecoveryFaultSets

/-!
## Trace normalization of a physical recovery half

The extraction and private tail may each have a Kraus family. The
tail receives the actual live wires, not a fresh syndrome. No input
support, accepted report, or distribution over fault locations is
assumed at this stage.
-/

section Rectangular

variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]

/-- The matrix embedding of computational basis vectors. -/
noncomputable def basisInjection (f : A ↪ B) : Matrix B A ℂ :=
  open Classical in
  fun b a => if b = f a then 1 else 0

omit [Fintype A] in
theorem basisInjection_gram [DecidableEq A] (f : A ↪ B) :
    (basisInjection f)ᴴ * basisInjection f = 1 := by
  classical
  ext a a'
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ b : B, star (basisInjection f b a) * basisInjection f b a') = _
  rw [Finset.sum_eq_single (f a)]
  · simp [basisInjection, f.injective.eq_iff]
  · intro b _ hb
    simp [basisInjection, hb]
  · simp

omit [Fintype A] [Fintype K] in
theorem mul_basisInjection (M : Matrix K B ℂ) (f : A ↪ B) :
    M * basisInjection f = M.submatrix id f := by
  classical
  ext k a
  rw [Matrix.mul_apply]
  change (∑ b, M k b * (if b = f a then 1 else 0)) = M k (f a)
  simp [mul_ite]

omit [Fintype K] in
theorem rectangular_pair (M : Matrix B A ℂ) (v w : A → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- Completeness preserves cross amplitudes as well as diagonal mass. -/
theorem kraus_pair_sum [DecidableEq A] (M : K → Matrix B A ℂ)
    (h : ∑ k, (M k)ᴴ * M k = 1) (v w : A → ℂ) :
    (∑ k, star (M k *ᵥ v) ⬝ᵥ (M k *ᵥ w)) = star v ⬝ᵥ w := by
  simp only [rectangular_pair]
  have hvec : (∑ k, ((M k)ᴴ * M k) *ᵥ w) = w := by
    rw [← Matrix.sum_mulVec, h, one_mulVec]
  calc
    _ = star v ⬝ᵥ (∑ k, ((M k)ᴴ * M k) *ᵥ w) := by
      simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by rw [hvec]

variable {U L : Type*} [Fintype U] [Fintype L]

omit [Fintype A] in
/-- Compose two complete instruments with a rectangular isometry
between them. The second operator acts on the embedded first output. -/
theorem kraus_stitch_gram [DecidableEq A] [DecidableEq B] [DecidableEq U]
    (E : Matrix U B ℂ) (Aop : K → Matrix B A ℂ) (Top : L → Matrix U U ℂ)
    (hE : Eᴴ * E = 1) (hA : ∑ k, (Aop k)ᴴ * Aop k = 1)
    (hT : ∑ l, (Top l)ᴴ * Top l = 1) :
    ∑ kl : K × L, (Top kl.2 * E * Aop kl.1)ᴴ * (Top kl.2 * E * Aop kl.1) =
      (1 : Matrix A A ℂ) := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k, (Aop k)ᴴ * Eᴴ * (∑ l, (Top l)ᴴ * Top l) * E * Aop k := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [hT]
      simp only [Matrix.mul_one]
      simp_rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
      exact hA

end Rectangular

namespace RecoveryFaultSets

open FeedbackGate
open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Record" => Raw I p
local notation "Ports" => PrivateReports.Site I p

noncomputable local instance normCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

noncomputable local instance envFintype : Fintype Env := inferInstance

/-- Loading the resident reserve does not erase the extraction output. -/
def attachTailEmbedding (b : W) : Input I p ↪ Output I p where
  toFun := attachTail b
  inj' := by
    intro v z hvz
    apply (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).injective
    apply Prod.ext
    · exact congrArg readData hvz
    · exact congrArg PrivateReports.readRaw hvz

/-- The data word and every supplied extraction target get distinct
indices in the input of the native extraction circuit. -/
noncomputable def halfTargetEmbedding (C : LinearCode (ZMod p) I) :
    (W × (I → C)) ↪ Input I p where
  toFun u := RepeatedExtraction.wordBasis.symm (u.1, fun j => (u.2 j).val)
  inj' := by
    intro x y h
    have h' := RepeatedExtraction.wordBasis.symm.injective h
    exact Prod.ext (congrArg (fun u : W × (I → W) => u.1) h')
      (funext fun j => Subtype.ext (congrArg (fun u : W × (I → W) => u.2 j) h'))

theorem runHalfInput_mulVec {R : Type} (C : LinearCode (ZMod p) I) (b : W)
    (A : Matrix (Input I p) (Input I p) ℂ) (T : Matrix (Output I p) (Output I p) ℂ)
    (w : R × W → ℂ) (r : R) :
    (fun y => runHalfInput C b A T w (r, y)) =
      (T * basisInjection (attachTailEmbedding b) * A) *ᵥ
        embeddedResource (halfTargetEmbedding C)
          (fun _ => targetAmplitude C) (fun x => w (r, x)) := by
  classical
  funext y
  rw [mul_basisInjection]
  let M := T.submatrix id (attachTail b) * A
  let f := halfTargetEmbedding C
  change (∑ x : W, ∑ t : I → C, M y (f (x,t)) * (targetAmplitude C * w (r,x))) =
    (M *ᵥ embeddedResource f (fun _ => targetAmplitude C) (fun x => w (r,x))) y
  simp only [Matrix.mulVec, dotProduct, embeddedResource, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [mul_ite]

/-- Physical complete extraction and tail families preserve joint
mass for arbitrary incoming data, after adding all fault outcomes. -/
theorem runHalfInput_kraus_slicePair {R K L : Type} [Fintype K] [Fintype L]
    (C : LinearCode (ZMod p) I) (b : W)
    (A : K → Matrix (Input I p) (Input I p) ℂ)
    (T : L → Matrix (Output I p) (Output I p) ℂ)
    (hA : ∑ k, (A k)ᴴ * A k = 1) (hT : ∑ l, (T l)ᴴ * T l = 1)
    (v w : R × W → ℂ) (r s : R) :
    (∑ kl : K × L, slicePair (runHalfInput C b (A kl.1) (T kl.2) v)
      (runHalfInput C b (A kl.1) (T kl.2) w) r s) = slicePair v w r s := by
  classical
  let E := basisInjection (attachTailEmbedding b)
  let M (kl : K × L) := T kl.2 * E * A kl.1
  let f := halfTargetEmbedding C
  let η : (I → C) → ℂ := fun _ => targetAmplitude C
  let v' := embeddedResource f η (fun x => v (r,x))
  let w' := embeddedResource f η (fun x => w (s,x))
  calc
    _ = ∑ kl, star (M kl *ᵥ v') ⬝ᵥ (M kl *ᵥ w') := by
      apply Finset.sum_congr rfl
      intro kl _
      change star (fun y => runHalfInput C b (A kl.1) (T kl.2) v (r,y)) ⬝ᵥ
        (fun y => runHalfInput C b (A kl.1) (T kl.2) w (s,y)) = _
      rw [runHalfInput_mulVec, runHalfInput_mulVec]
    _ = star v' ⬝ᵥ w' :=
      kraus_pair_sum M (kraus_stitch_gram E A T (basisInjection_gram _) hA hT) v' w'
    _ = _ := by
      change (∑ a, star (v' a) * w' a) = slicePair v w r s
      rw [embeddedResource_pair]
      change (∑ _t : I → C, star (targetAmplitude C) * targetAmplitude C) *
        slicePair v w r s = slicePair v w r s
      rw [targetTuple_normalized, one_mul]

/-- True terminal report selectors exhaust the final joint state,
even when earlier candidate raw reports have interfered. -/
theorem selectBothFinal_slicePair_sum {R : Type}
    (v w : (R × Env) × Output I p → ℂ) (r s : R × Env) (hr : earlierRaw r.2 = earlierRaw s.2) :
    (∑ rs : Record × Record, slicePair (selectBothFinal rs.1 rs.2 v)
      (selectBothFinal rs.1 rs.2 w) r s) = slicePair v w r s := by
  classical
  unfold slicePair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (earlierRaw r.2, PrivateReports.readRaw y)]
  · change star (if earlierRaw r.2 = earlierRaw r.2 ∧ _ then v (r,y) else 0) *
      (if earlierRaw s.2 = earlierRaw r.2 ∧ _ then w (s,y) else 0) = _
    simp [hr]
  · rintro ⟨rx, rz⟩ _ h
    change star (if earlierRaw r.2 = rx ∧ PrivateReports.readRaw y = rz then v (r,y) else 0) * _ = 0
    rw [ite_eq_right (fun hh => h (Prod.ext hh.1.symm hh.2.symm)), star_zero, zero_mul]
  · simp

/-- Selecting reports removes exactly the cross pairings between
different first-final labels at fixed retained workspace indices. -/
theorem selectBothFinal_slicePair_dephase {R : Type}
    (v w : (R × Env) × Output I p → ℂ) (r s : R × Env) :
    (∑ rs : Record × Record, slicePair (selectBothFinal rs.1 rs.2 v)
      (selectBothFinal rs.1 rs.2 w) r s) =
      if earlierRaw r.2 = earlierRaw s.2 then slicePair v w r s else 0 := by
  classical
  by_cases h : earlierRaw r.2 = earlierRaw s.2
  · rw [ite_eq_left h, selectBothFinal_slicePair_sum v w r s h]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro rs _
    unfold slicePair
    apply Finset.sum_eq_zero
    intro y _
    change star (if earlierRaw r.2 = rs.1 ∧ PrivateReports.readRaw y = rs.2 then v (r,y) else 0) *
      (if earlierRaw s.2 = rs.1 ∧ PrivateReports.readRaw y = rs.2 then w (s,y) else 0) = 0
    by_cases hr : earlierRaw r.2 = rs.1 ∧ PrivateReports.readRaw y = rs.2
    · have hs : ¬ (earlierRaw s.2 = rs.1 ∧ PrivateReports.readRaw y = rs.2) :=
        fun hh => h (hr.1.trans hh.1.symm)
      rw [ite_eq_right hs, mul_zero]
    · rw [ite_eq_right hr, star_zero, zero_mul]

theorem selectBothFinal_jointPair_sum {R : Type} [Fintype R]
    (v w : (R × Env) × Output I p → ℂ) :
    (∑ rs : Record × Record, jointPair (selectBothFinal rs.1 rs.2 v)
      (selectBothFinal rs.1 rs.2 w)) = jointPair v w := by
  classical
  unfold jointPair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => selectBothFinal_slicePair_sum v w r r rfl

theorem runHalfInput_kraus_jointPair {R K L : Type} [Fintype R] [Fintype K] [Fintype L]
    (C : LinearCode (ZMod p) I) (b : W)
    (A : K → Matrix (Input I p) (Input I p) ℂ)
    (T : L → Matrix (Output I p) (Output I p) ℂ)
    (hA : ∑ k, (A k)ᴴ * A k = 1) (hT : ∑ l, (T l)ᴴ * T l = 1)
    (v w : R × W → ℂ) :
    (∑ kl : K × L, jointPair (runHalfInput C b (A kl.1) (T kl.2) v)
      (runHalfInput C b (A kl.1) (T kl.2) w)) = jointPair v w := by
  classical
  unfold jointPair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => runHalfInput_kraus_slicePair C b A T hA hT v w r r

/-- Ambient phase recovery, with the same weighted Fourier pair and
the same retained ports as the concrete history evaluation. -/
noncomputable def phaseHalfInput {R : Type} (C : LinearCode (ZMod p) I) (c : I → (ZMod p)ˣ)
    (b : W) (A : Matrix (Input I p) (Input I p) ℂ) (T : Matrix (Output I p) (Output I p) ℂ) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((runHalfInput C b A T).comp (wordAction (weightedFourierCircuit p c).op))

theorem dualHalfRun_eq_phaseHalfInput {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    dualHalfRun (R := R) H T c b =
      phaseHalfInput C c b (evalHistory H.steps) (evalHistory T.steps) := rfl

theorem phaseHalfInput_kraus_jointPair {R K L : Type} [Fintype R] [Fintype K] [Fintype L]
    (C : LinearCode (ZMod p) I) (c : I → (ZMod p)ˣ) (b : W)
    (A : K → Matrix (Input I p) (Input I p) ℂ)
    (T : L → Matrix (Output I p) (Output I p) ℂ)
    (hA : ∑ k, (A k)ᴴ * A k = 1) (hT : ∑ l, (T l)ᴴ * T l = 1)
    (v w : R × W → ℂ) :
    (∑ kl : K × L, jointPair (phaseHalfInput C c b (A kl.1) (T kl.2) v)
      (phaseHalfInput C c b (A kl.1) (T kl.2) w)) = jointPair v w := by
  let U := weightedFourierCircuit p c
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hV := Matrix.mem_unitaryGroup_iff'.mp U.adjoint.op_mem_unitaryGroup
  let v' := wordAction U.op v
  let w' := wordAction U.op w
  calc
    _ = ∑ kl : K × L, jointPair (runHalfInput C b (A kl.1) (T kl.2) v')
        (runHalfInput C b (A kl.1) (T kl.2) w') := by
      apply Finset.sum_congr rfl
      intro kl _
      exact jointPair_of_preservesSlicePair (onData_preservesSlicePair U.adjoint.op hV) _ _
    _ = jointPair v' w' := runHalfInput_kraus_jointPair C b A T hA hT v' w'
    _ = _ := jointPair_of_preservesSlicePair (wordAction_preservesSlicePair U.op hU) v w

/-- Sum over both families of physical outcomes and both final
reports. The second instrument can depend on the first Kraus label,
but each conditional family must independently be complete. -/
theorem twoHalf_report_kraus_jointPair {R K L J M : Type}
    [Fintype R] [Fintype K] [Fintype L] [Fintype J] [Fintype M]
    (B C : LinearCode (ZMod p) I) (c : I → (ZMod p)ˣ) (bX bZ : W)
    (A : K → Matrix (Input I p) (Input I p) ℂ)
    (T : L → Matrix (Output I p) (Output I p) ℂ)
    (D : K × L → J → Matrix (Input I p) (Input I p) ℂ)
    (E : K × L → M → Matrix (Output I p) (Output I p) ℂ)
    (hA : ∑ k, (A k)ᴴ * A k = 1) (hT : ∑ l, (T l)ᴴ * T l = 1)
    (hD : ∀ kl, ∑ j, (D kl j)ᴴ * D kl j = 1)
    (hE : ∀ kl, ∑ m, (E kl m)ᴴ * E kl m = 1)
    (v w : R × W → ℂ) :
    let out (kl : K × L) (jm : J × M) (ψ : R × W → ℂ) :=
      phaseHalfInput C c bZ (D kl jm.1) (E kl jm.2)
        (keepEarlierPorts (runHalfInput B bX (A kl.1) (T kl.2) ψ))
    (∑ kl : K × L, ∑ jm : J × M, ∑ rs : Record × Record,
      jointPair (selectBothFinal rs.1 rs.2 (out kl jm v))
        (selectBothFinal rs.1 rs.2 (out kl jm w))) = jointPair v w := by
  classical
  dsimp only
  simp_rw [selectBothFinal_jointPair_sum]
  simp_rw [phaseHalfInput_kraus_jointPair C c bZ _ _ (hD _) (hE _),
    keepEarlierPorts_jointPair]
  exact runHalfInput_kraus_jointPair B bX A T hA hT v w

end RecoveryFaultSets

end FTQCLean.AharonovBenOr
