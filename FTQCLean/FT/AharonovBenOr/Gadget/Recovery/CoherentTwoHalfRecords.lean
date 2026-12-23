/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CoherentRecordFiber
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.DualExtractionFaultSets

/-!
# Coherent composition of both physical recovery halves

The second half does not act on the first half's retained workspace.
Selection of the first *final* record can therefore move to the end.
This does not authorize selecting or forgetting its predecessor records.
-/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr

/-- A linear map acts independently at each reference index. Its
one-reference restriction determines its action on entangled inputs. -/
def Referencewise {R A B : Type*}
    (F : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ))
    (K : (Unit × A → ℂ) →ₗ[ℂ] (Unit × B → ℂ)) : Prop :=
  ∀ (w : R × A → ℂ) r b, F w (r, b) = K (fun x => w (r, x.2)) ((), b)

theorem Referencewise.comp {R A B C : Type*}
    {F : (R × B → ℂ) →ₗ[ℂ] (R × C → ℂ)}
    {G : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)}
    {K : (Unit × B → ℂ) →ₗ[ℂ] (Unit × C → ℂ)}
    {L : (Unit × A → ℂ) →ₗ[ℂ] (Unit × B → ℂ)}
    (hF : Referencewise F K) (hG : Referencewise G L) :
    Referencewise (F.comp G) (K.comp L) := by
  intro w r z
  simp only [LinearMap.comp_apply]
  rw [hF]
  apply congrArg (fun v => K v ((), z))
  funext x
  exact hG w r x.2

/-- A reference-only mask commutes with every referencewise operation.
No normalization, separability, or dimension assumption is imposed. -/
theorem Referencewise.mask {R A B : Type*}
    {F : (R × A → ℂ) →ₗ[ℂ] (R × B → ℂ)}
    {K : (Unit × A → ℂ) →ₗ[ℂ] (Unit × B → ℂ)}
    (hF : Referencewise F K) (g : R → Prop) [DecidablePred g]
    (w : R × A → ℂ) (r : R) (y : B) :
    F (fun x => if g x.1 then w x else 0) (r, y) =
      if g r then F w (r, y) else 0 := by
  rw [hF]
  by_cases h : g r
  · simpa only [ite_eq_left h] using (hF w r y).symm
  · have hz : (fun x : Unit × A => if g (r, x.2).1 then w (r, x.2) else 0) = 0 := by
      funext x
      exact ite_eq_right h
    rw [ite_eq_right h, hz, map_zero]
    rfl

namespace RecoveryFaultSets

open AddressedFaultSupport RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => Word I p
local notation "Record" => Raw I p
local notation "Env" => OtherPorts I p
local notation "Ports" => PrivateReports.Site I p

theorem dualHalfRun_referencewise {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (HZ : ExtractionHistory s p) (TZ : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    Referencewise (dualHalfRun (R := R) HZ TZ c b) (dualHalfRun (R := Unit) HZ TZ c b) := by
  unfold dualHalfRun
  exact Referencewise.comp (fun _ _ _ => rfl)
    (Referencewise.comp (fun _ _ _ => rfl) (fun _ _ _ => rfl))

/-- Read the first physical raw banks from the spectator coordinates
alone. Their values are independent of the input word of the next half. -/
def earlierRaw (u : Env) : Record :=
  fun j i => u ⟨PrivateReports.rawSite j i, by simp [PrivateReports.rawSite]⟩

theorem earlierRaw_split (x : W) (u : Env) :
    PrivateReports.readRaw (outputSplit.symm (x, u)) = earlierRaw u := rfl

theorem keepEarlierPorts_selectRaw {R : Type} (rX : Record) (w : R × Output I p → ℂ) :
    keepEarlierPorts (selectRaw rX w) =
      fun y => if earlierRaw y.1.2 = rX then keepEarlierPorts w y else 0 := by
  funext y
  change (if PrivateReports.readRaw (outputSplit.symm (y.2, y.1.2)) = rX then _ else 0) = _
  rw [earlierRaw_split]
  by_cases h : earlierRaw y.1.2 = rX <;> simp [h, keepEarlierPorts]

/-- Select both final banks, with the first bank residing in the
retained physical workspace, not in a new classical register. -/
noncomputable def selectBothFinal {R : Type} (rX rZ : Record) :
    ((R × Env) × Output I p → ℂ) →ₗ[ℂ] ((R × Env) × Output I p → ℂ) where
  toFun w y := if earlierRaw y.1.2 = rX ∧ PrivateReports.readRaw y.2 = rZ then w y else 0
  map_add' w v := by
    funext y
    by_cases h : earlierRaw y.1.2 = rX ∧ PrivateReports.readRaw y.2 = rZ <;> simp [h]
  map_smul' c w := by
    funext y
    by_cases h : earlierRaw y.1.2 = rX ∧ PrivateReports.readRaw y.2 = rZ <;> simp [h]

/-- The first final report can be selected after the entire second
physical half, including its extraction and private tail replacements. -/
theorem selectBothFinal_dualHalfRun {R : Type} {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (HZ : ExtractionHistory s p) (TZ : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) (rX rZ : Record) (w : R × Output I p → ℂ) :
    selectBothFinal rX rZ (dualHalfRun HZ TZ c b (keepEarlierPorts w)) =
      selectRaw rZ (dualHalfRun HZ TZ c b (keepEarlierPorts (selectRaw rX w))) := by
  rw [keepEarlierPorts_selectRaw]
  funext ⟨r, y⟩
  change (if earlierRaw r.2 = rX ∧ PrivateReports.readRaw y = rZ then
    dualHalfRun HZ TZ c b (keepEarlierPorts w) (r, y) else 0) =
    if PrivateReports.readRaw y = rZ then
      dualHalfRun HZ TZ c b (fun z => if earlierRaw z.1.2 = rX then keepEarlierPorts w z else 0)
        (r, y) else 0
  rw [(dualHalfRun_referencewise HZ TZ c b).mask (fun r : R × Env => earlierRaw r.2 = rX)]
  by_cases hX : earlierRaw r.2 = rX <;> by_cases hZ : PrivateReports.readRaw y = rZ <;>
    simp [hX, hZ]

omit [DecidableEq I] in
/-- A selected first-final record survives subsequent evolution as
an orthogonal workspace label, even for an arbitrary input operator. -/
theorem selectBothFinal_cross_eq_zero {R : Type} (rX rX' rZ rZ' : Record)
    (hne : rX ≠ rX') (w v : (R × Env) × Output I p → ℂ)
    (r r' : R) (u : Env) (y y' : Output I p) :
    selectBothFinal rX rZ w ((r, u), y) * star (selectBothFinal rX' rZ' v ((r', u), y')) = 0 := by
  change (if earlierRaw u = rX ∧ PrivateReports.readRaw y = rZ then w ((r, u), y) else 0) *
    star (if earlierRaw u = rX' ∧ PrivateReports.readRaw y' = rZ' then v ((r', u), y') else 0) = 0
  by_cases h : earlierRaw u = rX ∧ PrivateReports.readRaw y = rZ
  · have h' : ¬(earlierRaw u = rX' ∧ PrivateReports.readRaw y' = rZ') :=
      fun hh => hne (h.1.symm.trans hh.1)
    rw [ite_eq_right h', star_zero, mul_zero]
  · rw [ite_eq_right h, zero_mul]

/-- If the old workspace is traced out, off-diagonal *final* raw
records vanish. Predecessor labels inside one final record do not
satisfy this identity. The current quantum output remains untraced. -/
theorem selectBothFinal_traceEarlier_distinct {R : Type} (rX rX' rZ rZ' : Record)
    (hne : rX ≠ rX') (w v : (R × Env) × Output I p → ℂ)
    (r r' : R) (y y' : Output I p) :
    (∑ u : Env, selectBothFinal rX rZ w ((r, u), y) *
      star (selectBothFinal rX' rZ' v ((r', u), y'))) = 0 := by
  classical
  exact Finset.sum_eq_zero fun u _ =>
    selectBothFinal_cross_eq_zero rX rX' rZ rZ' hne w v r r' u y y'

/-- Forgetting just the first report is an amplitude sum before the
first workspace is traced out. The second report is still fixed. -/
theorem sum_selectBothFinal {R : Type} (w : (R × Env) × Output I p → ℂ) (rZ : Record) :
    (∑ rX : Record, selectBothFinal rX rZ w) = selectRaw rZ w := by
  classical
  funext y
  simp only [Finset.sum_apply]
  change (∑ rX : Record, if earlierRaw y.1.2 = rX ∧ PrivateReports.readRaw y.2 = rZ
    then w y else 0) = if PrivateReports.readRaw y.2 = rZ then w y else 0
  by_cases hy : PrivateReports.readRaw y.2 = rZ
  · simp only [hy, and_true, ite_true]
    rw [Finset.sum_eq_single (earlierRaw y.1.2)]
    · rw [ite_eq_left rfl]
    · intro t _ ht
      exact ite_eq_right (Ne.symm ht)
    · simp
  · simp [hy]

/-- After tracing the first workspace the first *final* record may be
forgotten as a diagonal operator sum. This is entrywise for arbitrary
reference/data cross operators, not merely equality of probabilities. -/
theorem traceEarlier_selectRaw_cross {R : Type} (rZ rZ' : Record)
    (w v : (R × Env) × Output I p → ℂ) (r r' : R) (y y' : Output I p) :
    (∑ u : Env, (selectRaw rZ w) ((r, u), y) * star ((selectRaw rZ' v) ((r', u), y'))) =
      ∑ rX : Record, ∑ u : Env,
        selectBothFinal rX rZ w ((r, u), y) * star (selectBothFinal rX rZ' v ((r', u), y')) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single (earlierRaw u)]
  · change (if PrivateReports.readRaw y = rZ then w ((r, u), y) else 0) *
      star (if PrivateReports.readRaw y' = rZ' then v ((r', u), y') else 0) =
      (if earlierRaw u = earlierRaw u ∧ PrivateReports.readRaw y = rZ then w ((r, u), y) else 0) *
      star (if earlierRaw u = earlierRaw u ∧ PrivateReports.readRaw y' = rZ'
        then v ((r', u), y') else 0)
    simp only [eq_self, true_and]
  · intro t _ ht
    change (if earlierRaw u = t ∧ PrivateReports.readRaw y = rZ then w ((r, u), y) else 0) * _ = 0
    simp only [Ne.symm ht, false_and, ite_false, zero_mul]
  · simp

noncomputable local instance ambientCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Factor a physical output operator out of the ambient half-round.
The input can be any coherent reference/data ket, not only a word in
one correctable coset. -/
theorem runHalfInput_tail_mul {R : Type} (C : LinearCode (ZMod p) I) (b : W)
    (A : Matrix (Input I p) (Input I p) ℂ) (E T : Matrix (Output I p) (Output I p) ℂ)
    (w : R × W → ℂ) :
    runHalfInput C b A (E * T) w = outputAction E (runHalfInput C b A T w) := by
  classical
  funext ⟨r, y⟩
  let U := T.submatrix id (attachTail b) * A
  let k (x : W) := targetAmplitude C * w (r, x)
  let v (x : W) (t : I → C) :=
    RepeatedExtraction.wordBasis.symm (x, fun j => (t j).val)
  change (∑ x : W, ∑ t : I → C, ((E * T).submatrix id (attachTail b) * A) y (v x t) * k x) =
    ∑ z : Output I p, E y z * ∑ x : W, ∑ t : I → C, U z (v x t) * k x
  rw [show (E * T).submatrix id (attachTail b) = E * T.submatrix id (attachTail b) from rfl,
    Matrix.mul_assoc]
  change (∑ x : W, ∑ t : I → C, (E * U) y (v x t) * k x) = _
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have h (x : W) :
      (∑ t : I → C, ∑ z : Output I p, E y z * (U z (v x t) * k x)) =
        ∑ z : Output I p, ∑ t : I → C, E y z * (U z (v x t) * k x) := Finset.sum_comm
  simp_rw [h]
  exact Finset.sum_comm

/-- Phase-half circuit before its marked private factor and inverse
weighted Fourier. The extraction history itself remains physical. -/
noncomputable def dualPrefix {R : Type} (C : LinearCode (ZMod p) I) (q : ℕ)
    {s : Schedule I} (HZ : ExtractionHistory s p) (c : I → (ZMod p)ˣ) (b : W) :
    (R × W → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (runHalfInput C b (evalHistory HZ.steps) (eval (tailGates C q s.order))).comp
    (wordAction (weightedFourierCircuit p c).op)

/-- One phase-half precursor passes through the noisy tail, its
final raw selection, then the inverse weighted Fourier on data. -/
noncomputable def phaseFiberTerm {R : Type}
    (c : I → (ZMod p)ˣ) (E : Matrix (Output I p) (Output I p) ℂ) (rZ tag : Record) :
    (R × Output I p → ℂ) →ₗ[ℂ] (R × Output I p → ℂ) :=
  (onData (weightedFourierCircuit p c).adjoint.op).comp
    ((selectRaw rZ).comp ((outputAction E).comp (selectRaw tag)))

open Classical in
/-- The second private suffix has its own coherent record fiber.
This works on an arbitrary input, including a still-entangled earlier
workspace. No rotated code support or correctness assumption is used. -/
theorem dualHalfRun_recordFiber {C : LinearCode (ZMod p) I} {q : ℕ}
    {s : Schedule I} {waits : List Ports}
    (HZ : ExtractionHistory s p) (TZ : TailHistory C q s.order waits)
    (c : I → (ZMod p)ˣ) (b : W) :
    ∃ E : Matrix (Output I p) (Output I p) ℂ,
      E ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion TZ.coordinates) ∧
      ∀ {R : Type} (w : R × W → ℂ) (rZ : Record),
        selectRaw rZ (dualHalfRun HZ TZ c b w) =
          ∑ v : TZ.coordinates → W,
            phaseFiberTerm c E rZ (plugRecord TZ.coordinates rZ v) (dualPrefix C q HZ c b w) := by
  obtain ⟨E, hE, hT⟩ := TZ.factor
  refine ⟨E, hE, fun {R} w rZ => ?_⟩
  unfold dualHalfRun
  simp only [LinearMap.comp_apply]
  rw [hT, runHalfInput_tail_mul, selectRaw_onData,
    private_predecessor_decomposition _ E hE, map_sum]
  rfl

open Classical in
/-- Evaluate both actual halves at two final records. The coefficient
of the first extraction is shared across every record pair. The first
precursor sum goes through the entire next circuit, before any tracing. -/
theorem stitched_extractionTail_recordFiber {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e bX bZ : W)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hd : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (ψ : R × B → ℂ) :
    ∃ (E : Matrix (Output I p) (Output I p) ℂ)
      (k : ColumnLabel (p := p) HX.coordinates → ℂ),
      E ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion TX.coordinates) ∧
      ∀ rX rZ : Record,
        selectBothFinal rX rZ
          (dualHalfRun HZ TZ c bZ (keepEarlierPorts
            (runHalf B e bX ψ (evalHistory HX.steps) (evalHistory TX.steps)))) =
        ∑ u : TX.coordinates → W, ∑ i : ColumnLabel (p := p) HX.coordinates, k i •
          selectRaw rZ (dualHalfRun HZ TZ c bZ (keepEarlierPorts
            (selectRaw rX (outputAction E
              (fixedWeylKet B qX i.val e bX ψ (plugRecord TX.coordinates rX u)))))) := by
  obtain ⟨E, k, hE, hk⟩ := extractionTail_recordFiber B qX HX TX e bX he hd ψ
  refine ⟨E, k, hE, fun rX rZ => ?_⟩
  rw [selectBothFinal_dualHalfRun, hk rX]
  simp only [map_sum, map_smul]

open Classical in
/-- Both noisy tails can be expanded on their own predecessor fibers
in one ket identity. Earlier and later precursor indices in a term
are joined by the actual phase extraction, not by multiplying
marginal probabilities. -/
theorem stitched_two_recordFibers {R : Type}
    {B C : LinearCode (ZMod p) I} {qX qZ : ℕ} {sX sZ : Schedule I}
    {waitsX waitsZ : List Ports}
    (HX : ExtractionHistory sX p) (TX : TailHistory B qX sX.order waitsX)
    (HZ : ExtractionHistory sZ p) (TZ : TailHistory C qZ sZ.order waitsZ)
    (c : I → (ZMod p)ˣ) (e bX bZ : W)
    (he : phaseBudget HX.coordinates e ≤ qX)
    (hd : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (B : Set W))
    (ψ : R × B → ℂ) :
    ∃ (EX EZ : Matrix (Output I p) (Output I p) ℂ)
      (k : ColumnLabel (p := p) HX.coordinates → ℂ),
      EX ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion TX.coordinates) ∧
      EZ ∈ ManyBody.supportedOperators (fun _ : Ports => ZMod p) (laneRegion TZ.coordinates) ∧
      ∀ rX rZ : Record,
        selectBothFinal rX rZ
          (dualHalfRun HZ TZ c bZ (keepEarlierPorts
            (runHalf B e bX ψ (evalHistory HX.steps) (evalHistory TX.steps)))) =
        ∑ u : TX.coordinates → W, ∑ i : ColumnLabel (p := p) HX.coordinates,
          ∑ v : TZ.coordinates → W,
          k i • phaseFiberTerm c EZ rZ (plugRecord TZ.coordinates rZ v)
            (dualPrefix C qZ HZ c bZ (keepEarlierPorts (selectRaw rX (outputAction EX
              (fixedWeylKet B qX i.val e bX ψ (plugRecord TX.coordinates rX u)))))) := by
  obtain ⟨EX, k, hEX, hkX⟩ := stitched_extractionTail_recordFiber HX TX HZ TZ c e bX bZ he hd ψ
  obtain ⟨EZ, hEZ, hkZ⟩ := dualHalfRun_recordFiber HZ TZ c bZ
  refine ⟨EX, EZ, k, hEX, hEZ, fun rX rZ => ?_⟩
  rw [hkX rX rZ]
  simp_rw [hkZ, Finset.smul_sum]

end RecoveryFaultSets
end FTQCLean.AharonovBenOr
