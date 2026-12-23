/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.SetHeadroom

/-!
# Stitched recovery with both compiled tails faulty

Both extractions and Fourier layers are ideal. In each compiled tail,
arbitrary replacements are charged to the original addressed ports.
The first tail's disturbed phase enters the next extraction. The second
tail acts after that extraction and consumes only output support.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Env" => OtherPorts I p
local notation "Ports" => PrivateReports.Site I p

/-- The actual phase half with ideal weighted layers and extraction,
and all the marked replacements in the compiled tail. -/
noncomputable def TailHistory.phaseRun {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports} (H : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((runInputWithTail C s.visits b (evalHistory H.steps)).comp
      (wordAction (weightedFourierCircuit p c).op))

omit [DecidableEq I] in
theorem wordSupport_forwardPhase (c : I → (ZMod p)ˣ) (a : W) :
    wordSupport (forwardPhase c a) = wordSupport a := by
  ext i
  simp [forwardPhase, mul_eq_zero, (c i).ne_zero]

/-- One term of the first stage's span through the actual second
stage. Its incoming shift becomes a phase during rotated extraction;
only the total incoming phase word uses this stage's radius. The
second tail can add support without changing that earlier margin. -/
theorem TailHistory.phaseRun_weyl {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports} (H : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b a z : W) (D : Finset I) (ha : wordSupport a ⊆ D)
    (hz : hammingNorm z ≤ q)
    (hd : ((2 * hammingNorm z + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (raw : Raw I p) :
    selectRaw raw (H.phaseRun c b (dataWeyl a z ψ)) ∈
      weylSetSpan (D ∪ H.coordinates) ψ := by
  let e := weightedFourierPhaseShift p c z
  let t := forwardPhase c a
  let V := wordAction (R := R) (weightedFourierCircuit p c).op
  have he : hammingNorm e ≤ q := by simpa only [e, hammingNorm_weightedFourierPhaseShift] using hz
  have hdist : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) := by
    simpa only [e, hammingNorm_weightedFourierPhaseShift] using hd
  obtain ⟨E, hE, hEq⟩ := H.factor
  apply selectRaw_weylSetSpan
  rw [TailHistory.phaseRun, LinearMap.comp_apply, LinearMap.comp_apply, hEq, runInputWithTail_mul]
  have hforward : V (dataWeyl a z ψ) = QuditPauli.phaseChar p (t ⬝ᵥ e) • dataWeyl e t (V ψ) :=
    forwardFourier_dataWeyl c a z ψ
  rw [hforward]
  simp only [map_smul]
  apply Submodule.smul_mem
  apply inverseFourier_weylSetSpan
  have hrec := runInput_dataWeyl C q s.visits s.visits_nodup s.all_visits
    s.order s.order_nodup s.all_lanes e t b he hdist (V ψ) hψ
  change outputAction E (runInput C q s.visits s.order b (dataWeyl e t (V ψ))) ∈
    weylSetSpan (D ∪ H.coordinates) (V ψ)
  rw [hrec]
  apply outputAction_union D H.coordinates E hE
  apply dataSpectator_weyl_mem
  · simp [wordSupport]
  · simpa only [t, wordSupport_forwardPhase] using ha

/-- Regroup the first output into its data word and its resident
spectator ports. The latter become part of the live reference for
the second half. -/
def keepEarlierPorts {R : Type} :
    (R × Output I p → ℂ) →ₗ[ℂ] ((R × Env) × W → ℂ) where
  toFun ψ y := ψ (y.1.1, outputSplit.symm (y.2, y.1.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- One earlier spectator component with the same data/reference ket. -/
def attachEarlier {R : Type} (ψ : R × W → ℂ) (η : Env → ℂ) : (R × Env) × W → ℂ :=
  fun y => ψ (y.1.1, y.2) * η y.1.2

theorem keepEarlierPorts_dataWeyl {R : Type} (a z : W)
    (ψ : R × W → ℂ) (η : Env → ℂ) :
    keepEarlierPorts (dataSpectator (dataWeyl a z ψ) η) =
      dataWeyl a z (attachEarlier ψ η) := by
  funext ⟨⟨r, u⟩, x⟩
  let y := outputSplit.symm (x, u)
  have hy := (outputSplit (I := I) (p := p)).apply_symm_apply (x, u)
  change dataWeyl a z ψ (r, (outputSplit y).1) * η (outputSplit y).2 = _
  rw [hy]
  simp only [dataWeyl, attachEarlier, mul_assoc]

private theorem attachEarlier_rotated_support {R : Type} (C : LinearCode (ZMod p) I)
    (c : I → (ZMod p)ˣ) (ψ : R × W → ℂ) (η : Env → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C) :
    ∀ y, wordAction (weightedFourierCircuit p c).op (attachEarlier ψ η) y ≠ 0 → y.2 ∈ C := by
  rintro ⟨⟨r, u⟩, x⟩ h
  apply hψ (r, x)
  let V := (weightedFourierCircuit p c).op
  change V.mulVec (fun y => ψ (r, y)) x ≠ 0
  change V.mulVec (fun y => ψ (r, y) * η u) x ≠ 0 at h
  intro h0
  apply h
  simp only [Matrix.mulVec, dotProduct] at h0 ⊢
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, h0, zero_mul]

/-- Later outputs retain both banks of spectator sites. Their joint
coefficient may depend on both configurations, with arbitrary complex
interference between Weyl generators. -/
def bothSpectators {R : Type} (ψ : R × W → ℂ) (η : Env × Env → ℂ) :
    (R × Env) × Output I p → ℂ :=
  fun y => ψ (y.1.1, readData y.2) * η (y.1.2, (outputSplit y.2).2)

noncomputable def stitchedWeylSpan {R : Type} (D : Finset I) (ψ : R × W → ℂ) :
    Submodule ℂ ((R × Env) × Output I p → ℂ) :=
  Submodule.span ℂ {w | ∃ a z : W, wordSupport a ⊆ D ∧ wordSupport z ⊆ D ∧
    ∃ η : Env × Env → ℂ, w = bothSpectators (dataWeyl a z ψ) η}

theorem stitchedWeylSpan_mono {R : Type} {D E : Finset I} (h : D ⊆ E) (ψ : R × W → ℂ) :
    stitchedWeylSpan D ψ ≤ stitchedWeylSpan E ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  exact Submodule.subset_span ⟨a, z, ha.trans h, hz.trans h, η, rfl⟩

/-- A coherent sum of histories with a common coordinate bound stays
in the same span, using their original complex coefficients. -/
theorem coherent_sum_stitched {R J : Type} (D : Finset I)
    (ψ : R × W → ℂ) (histories : Finset J) (sites : J → Finset I)
    (coeff : J → ℂ) (branches : J → (R × Env) × Output I p → ℂ)
    (hs : ∀ j ∈ histories, sites j ⊆ D)
    (hb : ∀ j ∈ histories, branches j ∈ stitchedWeylSpan (sites j) ψ) :
    (∑ j ∈ histories, coeff j • branches j) ∈ stitchedWeylSpan D ψ := by
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (stitchedWeylSpan_mono (hs j hj) ψ (hb j hj))

private theorem attached_span_le_stitched {R : Type} (D : Finset I) (ψ : R × W → ℂ)
    (η : Env → ℂ) : weylSetSpan D (attachEarlier ψ η) ≤ stitchedWeylSpan D ψ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, z, ha, hz, ξ, rfl⟩
  apply Submodule.subset_span
  refine ⟨a, z, ha, hz, fun y => η y.1 * ξ y.2, ?_⟩
  funext ⟨⟨r, u⟩, y⟩
  simp only [bothSpectators, dataSpectator, dataWeyl, attachEarlier, mul_assoc]

/-- Lift a linear branch map that controls every incoming Weyl generator
to the entire preceding branch span. The old spectator ports stay live,
and their amplitudes multiply the new spectator amplitudes before the
linear extension. -/
theorem branch_after_weylSetSpan {R : Type} {C : LinearCode (ZMod p) I}
    (c : I → (ZMod p)ˣ) (z : W) (D E : Finset I) (ψ : R × W → ℂ)
    (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (L : (((R × Env) × W) → ℂ) →ₗ[ℂ] ((R × Env) × Output I p → ℂ))
    (hL : ∀ a t, wordSupport a ⊆ D → wordSupport t ⊆ D →
      ∀ v : (R × Env) × W → ℂ,
        (∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ C) →
          L (dataWeyl a (t + z) v) ∈ weylSetSpan E v)
    (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z ψ)) :
    L (keepEarlierPorts w) ∈ stitchedWeylSpan E ψ := by
  change w ∈ (stitchedWeylSpan E ψ).comap (L.comp keepEarlierPorts)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, t, ha, ht, η, rfl⟩
  change L (keepEarlierPorts (dataSpectator (dataWeyl a t (dataWeyl 0 z ψ)) η)) ∈
    stitchedWeylSpan E ψ
  rw [keepEarlierPorts_dataWeyl]
  have hp : attachEarlier (dataWeyl 0 z ψ) η = dataWeyl 0 z (attachEarlier ψ η) := by
    funext ⟨⟨r, u⟩, x⟩
    simp only [dataWeyl, attachEarlier, sub_zero, mul_assoc]
  rw [hp, dataWeyl_phase_dataWeyl]
  exact attached_span_le_stitched _ ψ η
    (hL a t ha ht _ (attachEarlier_rotated_support C c ψ η hψ))

/-- Apply the second faulty tail to a whole first-stage Weyl span,
preserving the earlier spectator as part of the reference. The
incoming phase margin charges the first fault set. The residual data
support charges the union of both fault sets. -/
theorem TailHistory.after_weylSetSpan {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports} (H : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (z b : W) (D : Finset I)
    (hz : phaseBudget D z ≤ q)
    (hd : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (w : R × Output I p → ℂ) (hw : w ∈ weylSetSpan D (dataWeyl 0 z ψ))
    (raw : Raw I p) :
    selectRaw raw (H.phaseRun c b (keepEarlierPorts w)) ∈
      stitchedWeylSpan (D ∪ H.coordinates) ψ := by
  let L := (selectRaw (R := R × Env) raw).comp (H.phaseRun c b)
  apply branch_after_weylSetSpan c z D (D ∪ H.coordinates) ψ hψ L _ w hw
  intro a t ha ht v hv
  have h := (hammingNorm_add_le_phaseBudget D z t ht).trans hz
  have hn : 2 * hammingNorm (t + z) + 1 ≤ 2 * q + 1 := by omega
  have hcast : ((2 * hammingNorm (t + z) + 1 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast hn
  exact H.phaseRun_weyl c b a (t + z) D ha h (hcast.trans hd) v hv raw

/-- Simultaneous arbitrary replacements in both actual compiled tails.
The first ordinary dit correction removes the incoming shift. The
second extraction uses the sharp supported-label phase budget of
the first history. Faults in its own later tail increase only the
union of output error coordinates. The statement holds on every pair
of actual raw outcomes, with both spectator banks and a live reference. -/
theorem stitched_tail_histories {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : TailHistory B qX sX.order waitsX) (HZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e z bX bZ : W) (he : hammingNorm e ≤ qX)
    (hX : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (hz : phaseBudget HX.coordinates z ≤ qZ)
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (ψ : R × W → ℂ) (hψ : ∀ y, ψ y ≠ 0 → y.2 ∈ B)
    (hF : ∀ y, wordAction (weightedFourierCircuit p c).op ψ y ≠ 0 → y.2 ∈ C)
    (rawX rawZ : Raw I p) :
    let ψ' : R × B → ℂ := fun y => dataWeyl 0 z ψ (y.1, y.2.val)
    let w := selectRaw rawX (runTail B sX.visits e bX ψ' (evalHistory HX.steps))
    selectRaw rawZ (HZ.phaseRun c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan (HX.coordinates ∪ HZ.coordinates) ψ := by
  intro ψ' w
  apply HZ.after_weylSetSpan c z bZ HX.coordinates hz hZ ψ hF w _ rawZ
  have hψz : ∀ y, dataWeyl 0 z ψ y ≠ 0 → y.2 ∈ B := by
    rintro ⟨r, x⟩ hx
    apply hψ (r, x)
    intro h
    apply hx
    simp [dataWeyl, h]
  have h := HX.recovered e bX he hX ψ' rawX
  rwa [show extendCode B ψ' = _ from extendCode_restrict B _ hψz] at h

/-- At the published length, instantiate both actual noisy tails on
the polynomial logical/reference ket, with radii `d` and `d / 2`
and the published weighted Fourier layers. -/
theorem stitched_polynomial_tails {R : Type}
    (α : W) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    {sX sZ : Schedule I} {waitsX waitsZ : List Ports}
    (HX : TailHistory (reedSolomon α (d + 1)) d sX.order waitsX)
    (HZ : TailHistory (reedSolomon α (2 * d + 1)) (d / 2) sZ.order waitsZ)
    (e z bX bZ : W) (he : hammingNorm e ≤ d) (hz : phaseBudget HX.coordinates z ≤ d / 2)
    (ψ : R × ZMod p → ℂ) (rawX rawZ : Raw I p) :
    let c := polynomialFourierWeights p α hα hα₀
    let v := polynomialJointKet α hα₀ d ψ
    let ψ' : R × reedSolomon α (d + 1) → ℂ := fun y => dataWeyl 0 z v (y.1, y.2.val)
    let w := selectRaw rawX (runTail (reedSolomon α (d + 1)) sX.visits e bX ψ'
      (evalHistory HX.steps))
    selectRaw rawZ (HZ.phaseRun c bZ (keepEarlierPorts w)) ∈
      stitchedWeylSpan (HX.coordinates ∪ HZ.coordinates) v := by
  intro c v ψ' w
  have hX : ((2 * hammingNorm e + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (d + 1) : Set W) :=
    reedSolomon_correctable_radius α hα (by omega) (by omega) (by omega)
  have hZ : ((2 * (d / 2) + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set W) := by
    have hh := minDist_reedSolomon (k := 2 * d + 1) hα (by omega) (by omega)
    have hcast : ((2 * (d / 2) + 1 : ℕ) : ℕ∞) + ((2 * d + 1 : ℕ) : ℕ∞) ≤
        Fintype.card I + 1 := by
      exact_mod_cast (show 2 * (d / 2) + 1 + (2 * d + 1) ≤ Fintype.card I + 1 by omega)
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top (2 * d + 1))).mp (hh ▸ hcast)
  exact stitched_tail_histories HX HZ c e z bX bZ he hX hz hZ v
    (polynomialJointKet_support α hα₀ d ψ)
    (by simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using
      polynomial_rotated_support α hα hα₀ (d := d) (by omega) ψ)
    rawX rawZ

end FTQCLean.AharonovBenOr.RecoveryFaultSets
