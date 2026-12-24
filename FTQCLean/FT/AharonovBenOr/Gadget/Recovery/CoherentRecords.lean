/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.ExtractionFaults

/-!
# Coherent records of both recovery halves

Composition of the two halves with their private reports, and the coefficients at a retained
extraction record.
-/

section

open Matrix
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.RecoveryFaultSets

/-!
## Exact coefficients at a retained extraction record

Resolve the recentered bank sum at a fixed observed word. In this
description each supported Weyl label contributes at most one term,
and compatible labels can interfere at the same record.
-/

section

open AddressedFaultSupport RepeatedExtraction RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Pauli" => QuditPauli p Wire

noncomputable local instance recordCodeFintype (C : LinearCode (ZMod p) I) : Fintype C :=
  Fintype.ofFinite C

/-- Compatibility is with the sum of incoming and propagated bank
displacements, separately for every report. -/
def RawCompatible (C : LinearCode (ZMod p) I) (P : Pauli) (e : W) (raw : Record) : Prop :=
  ∀ j, raw j - e - reportWord P.x j ∈ C

end

/-!
## Coherent predecessor fibers for noisy private reports

Insert the exact resolution of the identity on the earlier raw words.
Locality restricts that sum to words agreeing with the observed record
outside the marked private lanes. It does not dephase these prefixes.
-/

section

open AddressedFaultSupport RecoveryFaultLocations
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Record" => JointExtractionFault.Raw I p
local notation "Pauli" => QuditPauli p (RepeatedExtraction.Site I I)

/-- Earlier and later tuples agree on every untouched raw bank. -/
def RawAgreeOutside (D : Finset I) (raw tag : Record) : Prop :=
  ∀ j, j ∉ D → raw j = tag j

omit [Fintype I] in
/-- Rebuild a full predecessor record using only the free banks in
the marked region. Untouched banks are copied from the observed tuple. -/
def plugRecord (D : Finset I) (raw : Record) (localRaw : D → W) : Record :=
  fun j => if h : j ∈ D then localRaw ⟨j, h⟩ else raw j

omit [Fintype I] [Fact p.Prime] in
theorem plugRecord_agrees (D : Finset I) (raw : Record) (localRaw : D → W) :
    RawAgreeOutside D raw (plugRecord D raw localRaw) := by
  intro j hj
  simp [plugRecord, hj]

omit [Fintype I] in
/-- There are no additional degrees of freedom in the predecessor
fiber beyond the words in the marked banks. -/
def rawFiberEquiv (D : Finset I) (raw : Record) :
    (D → W) ≃ {tag : Record // RawAgreeOutside D raw tag} where
  toFun t := ⟨plugRecord D raw t, plugRecord_agrees D raw t⟩
  invFun t j := t.val j
  left_inv t := by
    funext j
    simp [plugRecord, j.property]
  right_inv t := by
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ D
    · simp [plugRecord, hj]
    · simpa [plugRecord, hj] using t.property j hj

open Classical in
/-- The predecessor fiber has one word per marked bank. Exhausting it
does not cost a factor for the unmarked banks. -/
theorem rawFiber_card (D : Finset I) (raw : Record) :
    Fintype.card {tag : Record // RawAgreeOutside D raw tag} =
      p ^ (Fintype.card I * D.card) := by
  rw [← Fintype.card_congr (rawFiberEquiv D raw), Fintype.card_fun, Fintype.card_fun,
    ZMod.card, Fintype.card_coe, pow_mul]

/-- A raw-record resolution of the identity on the joint ket. This
sum is an amplitude decomposition, not a physical measurement. -/
theorem sum_selectRaw_identity {R : Type} (w : R × Output I p → ℂ) :
    (∑ tag : Record, selectRaw tag w) = w := by
  classical
  funext y
  simp only [Finset.sum_apply]
  change (∑ tag : Record, if PrivateReports.readRaw y.2 = tag then w y else 0) = w y
  rw [Finset.sum_eq_single (PrivateReports.readRaw y.2)]
  · simp
  · intro t _ ht
    exact ite_eq_right (Ne.symm ht)
  · simp

/-- Even for an arbitrary incoming ket, the suffix has a zero block
between records that differ on an untouched raw bank. -/
theorem private_predecessor_zero {R : Type} (D : Finset I)
    (E : Matrix (Output I p) (Output I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion D))
    (w : R × Output I p → ℂ) (raw tag : Record) (h : ¬RawAgreeOutside D raw tag) :
    selectRaw raw (outputAction E (selectRaw tag w)) = 0 := by
  classical
  have hc : ∃ j, j ∉ D ∧ raw j ≠ tag j := by
    by_contra! hno
    exact h (fun j hj => hno j hj)
  obtain ⟨j, hj, hj'⟩ := hc
  have hn : ∃ i, raw j i ≠ tag j i := by
    by_contra! hi
    exact hj' (funext hi)
  obtain ⟨i, hi⟩ := hn
  funext y
  change (if PrivateReports.readRaw y.2 = raw then outputAction E (selectRaw tag w) y else 0) = 0
  by_cases hy : PrivateReports.readRaw y.2 = raw
  · rw [ite_eq_left hy]
    change (∑ x : Output I p, E y.2 x * (selectRaw tag w) (y.1, x)) = 0
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : PrivateReports.readRaw x = tag
    · have hp : PrivateReports.rawSite j i ∉ laneRegion (p := p) D := by
        simpa [PrivateReports.rawSite] using hj
      have hd : y.2 (PrivateReports.rawSite j i) ≠ x (PrivateReports.rawSite j i) := by
        change PrivateReports.readRaw y.2 j i ≠ PrivateReports.readRaw x j i
        rw [hy, hx]
        exact hi
      rw [ManyBody.apply_eq_zero_of_mem_supportedOperators hE hp hd, zero_mul]
    · change E y.2 x * (if PrivateReports.readRaw x = tag then w (y.1, x) else 0) = 0
      rw [ite_eq_right hx, mul_zero]
  · rw [ite_eq_right hy]

open Classical in
/-- Restrict a linear sum to a predecessor fiber using only the
vanishing of its off-fiber summands. -/
theorem sum_over_rawFiber {A : Type*} [AddCommMonoid A]
    (D : Finset I) (raw : Record) (f : Record → A)
    (hf : ∀ t, ¬RawAgreeOutside D raw t → f t = 0) :
    (∑ t : Record, f t) = ∑ u : D → W, f (plugRecord D raw u) := by
  classical
  let S := Finset.univ.filter (RawAgreeOutside D raw)
  have he : (∑ t : Record, f t) = ∑ t ∈ S, f t := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ h
    exact hf t (by simpa [S] using h)
  rw [he]
  have hs : (∑ t ∈ S, f t) = ∑ t : {t : Record // RawAgreeOutside D raw t}, f t.val := by
    simpa only [Finset.subtype_univ, S] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := RawAgreeOutside D raw) f).symm
  rw [hs]
  exact (Equiv.sum_comp (rawFiberEquiv D raw) (fun t => f t.val)).symm

/-- Apply the suffix to the exact predecessor resolution before
reading the observed raw register. No assumption on the initial ket's
relative phases or normalization is used. -/
theorem private_predecessor_decomposition {R : Type} (D : Finset I)
    (E : Matrix (Output I p) (Output I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : PrivateReports.Site I p => ZMod p)
      (laneRegion D)) (w : R × Output I p → ℂ) (raw : Record) :
    selectRaw raw (outputAction E w) =
      ∑ u : D → W, selectRaw raw (outputAction E (selectRaw (plugRecord D raw u) w)) := by
  let L := (selectRaw raw).comp (outputAction E : (R × Output I p → ℂ) →ₗ[ℂ] _)
  let f (tag : Record) := L (selectRaw tag w)
  have he (tag : Record) (h : ¬RawAgreeOutside D raw tag) : f tag = 0 :=
    private_predecessor_zero D E hE w raw tag h
  change L w = ∑ u : D → W, f (plugRecord D raw u)
  calc
    L w = L (∑ tag : Record, selectRaw tag w) := congrArg L (sum_selectRaw_identity w).symm
    _ = ∑ tag : Record, f tag := map_sum L _ _
    _ = _ := sum_over_rawFiber D raw f he

end

end FTQCLean.AharonovBenOr.RecoveryFaultSets

end

/-!
## Coherent composition of both physical recovery halves

The second half does not act on the first half's retained workspace.
Selection of the first *final* record can therefore move to the end.
This does not authorize selecting or forgetting its predecessor records.
-/

section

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

end RecoveryFaultSets

end FTQCLean.AharonovBenOr

end
