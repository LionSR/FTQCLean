/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.CleanRecoveryIsometry

/-!
# Trace normalization of a physical recovery half

The extraction and private tail may each have a Kraus family. The
tail receives the actual live wires, not a fresh syndrome. No input
support, accepted report, or distribution over fault locations is
assumed at this stage.
-/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr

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
