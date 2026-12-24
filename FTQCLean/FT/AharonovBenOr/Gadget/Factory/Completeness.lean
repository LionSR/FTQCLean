/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalFaults

/-!
# Completeness of the fresh and supplied recoveries

Trace preservation for the ideal correction of the tail and for the two supplied targets.
-/

open Matrix Finset
open scoped Matrix Kronecker

/-!
## Completeness of the two supplied recovery targets and addressed wait

The actual two-source prefix preserves its input Gram matrix after
summing the source alternatives. A complete one-site wait preserves
each earlier outcome's effect separately. No independence of the live
reference, target words, data, or reports is assumed.
-/

namespace FTQCLean.AharonovBenOr.FactoryTargetPairCompleteness

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault RecoveryFaultSets
open RecoveryFaultLocations (Schedule)
open CompiledRecoveryAttachment FactorySingleTargetBudget FactoryTerminalPhysicalWait
open FactoryTerminalWeylBudget (bankKet)
open FactoryTargetPair FactoryInitialization FactoryMarkedTarget FactoryInstrumentBoundary
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Env" => OtherPorts I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Physical" => (R × Env) × Out
local notation "Dit" => ZMod p
local notation "Marks" j:arg k:arg => ({j, k} : Finset I)
local notation "Payload" j:arg k:arg => ((R × W) × ({i : I // i ∈ Marks j k} → W))

section Gram

variable [Fintype R]

/-- The second half preserves cross terms even when the first bank
is entangled with the data. No code-space promise is needed. -/
theorem phaseRun_dot (s : Schedule I) (C : LinearCode Dit I) (q : ℕ)
    (c : I → Ditˣ) (b : W) (v w : R × W → ℂ) :
    star (phaseRun p s C q c b v) ⬝ᵥ phaseRun p s C q c b w = star v ⬝ᵥ w := by
  let U := weightedFourierCircuit p c
  have hU : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hV : U.adjoint.opᴴ * U.adjoint.op = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.adjoint.op_mem_unitaryGroup
  let x := wordAction U.op v
  let y := wordAction U.op w
  let D := ditRun (R := R) p s C q b
  change star (onData U.adjoint.op (D x)) ⬝ᵥ onData U.adjoint.op (D y) = _
  rw [onData_dot p _ hV, ditRun_dot p s C q b]
  exact wordAction_dot p _ hU v w

/-- Completing the target complement, running the first half, and
appending the phase half is an isometry on the actual joint payload. -/
theorem runBoth_dot (sX sZ : Schedule I) (C D : LinearCode Dit I) (qX qZ : ℕ)
    (c : I → Ditˣ) (bX bZ : W) (j k : I) (v w : Payload j k → ℂ) :
    star (runBoth sX sZ C D qX qZ c bX bZ j k v) ⬝ᵥ
      runBoth sX sZ C D qX qZ c bX bZ j k w = star v ⬝ᵥ w := by
  let x := RecoveryTargetPartition.run sX C qX bX (Marks j k) v
  let y := RecoveryTargetPartition.run sX C qX bX (Marks j k) w
  change star (phaseRun p sZ D qZ c bZ (keepEarlierPorts x)) ⬝ᵥ
    phaseRun p sZ D qZ c bZ (keepEarlierPorts y) = _
  rw [phaseRun_dot, keepEarlierPorts_dot p]
  exact RecoveryTargetPartition.run_dot sX C qX bX (Marks j k) v w

variable [DecidableEq R]

/-- The matrix on both addressed supplied words has no hidden
projection on either of the first two report banks. -/
noncomputable abbrev runBothMatrix (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (j k : I) :
    Matrix Physical (Payload j k) ℂ :=
  LinearMap.toMatrix' (runBoth (R := R) sX sZ C D qX qZ c bX bZ j k)

theorem runBothMatrix_gram (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (j k : I) :
    (runBothMatrix (R := R) sX sZ C D qX qZ c bX bZ j k)ᴴ *
      runBothMatrix (R := R) sX sZ C D qX qZ c bX bZ j k = 1 := by
  let M := runBothMatrix (R := R) sX sZ C D qX qZ c bX bZ j k
  ext a b
  change (∑ y : Physical, star (M y a) * M y b) = _
  let u : Payload j k → ℂ := Pi.single a 1
  let v : Payload j k → ℂ := Pi.single b 1
  have he : (∑ y : Physical, star (M y a) * M y b) =
      ∑ x : Payload j k, star (u x) * v x :=
    runBoth_dot sX sZ C D qX qZ c bX bZ j k u v
  rw [he]
  have h (x : Payload j k) : star (u x) * v x =
      if x = a then if a = b then (1 : ℂ) else 0 else 0 := by
    by_cases hx : x = a
    · subst x
      simp [u, v, Pi.single_apply, eq_comm (a := a) (b := b)]
    · simp [u, v, Pi.single_apply, hx]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]

end Gram

section Source

variable [Fintype R] [DecidableEq R]

/-- Completing the rotated source changes no Kraus effect. The
initializer is the sole assumption of trace preservation. -/
theorem nativeSource_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I)
    (l : Initializer p e) {K : KrausFamily PUnit Dit} (hK : K.IsTP) :
    (nativeSource (R := R) α ha h₀ e l K).IsTP := by
  let P := FactoryInitializerInstrument.initializerPrefix (R := R) p α ha h₀ e l K
  let T := terminal p P
  have hT : T.IsTP := terminal_isTP p P
    (FactoryInitializerInstrument.prefix_isTP p α ha h₀ e l hK)
  change (rotateSource p α ha h₀ T).IsTP
  refine replaceOps_isTP T _ (fun i => ?_) hT
  rw [gram_mul, FactoryScratchInstrument.fourierWithReference_isometry p α ha h₀,
    Matrix.mul_one]

/-- This is the real supplied-word channel, with the data input
left intact in both diagonal and off-diagonal matrix entries. -/
theorem supply_isTP {V : KrausFamily R (W × R)} (hV : V.IsTP) :
    (supply p V).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  have hv := KrausFamily.isTP_iff_effect_eq_one.mp hV
  ext x y
  calc
    (supply p V).effect x y =
        (V.effect ⊗ₖ (1 : Matrix W W ℂ)) x y := by
      rcases x with ⟨r, x⟩
      rcases y with ⟨s, y⟩
      simp only [KrausFamily.effect, Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => congrArg
        (fun M : Matrix (R × W) (R × W) ℂ => M (r, x) (s, y)) (supply_gram p V i)
    _ = _ := by rw [hv, one_kronecker_one]

/-- Normalization composes the two live-reference channels; this is
not multiplication of probabilities from independently sampled banks. -/
theorem prepare_isTP (j k : I) (hjk : j ≠ k) {V T : KrausFamily R (W × R)}
    (hV : V.IsTP) (hT : T.IsTP) :
    (prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)).IsTP :=
  onOutcome_isTP _ _ _ (supply_isTP hV) (fun _ => extend_isTP j k hjk T hT)

/-- Prefix as a single conditional Kraus family on (reference,data).
The index retains both native source outcomes, even impossible ones. -/
noncomputable abbrev physicalPrefix (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e₁ e₂ : Fin (2 * d) ↪ I)
    (l₁ : Initializer p e₁) (l₂ : Initializer p e₂) (K : KrausFamily PUnit Dit)
    (bX bZ : W) (j k : I) (hjk : j ≠ k) : KrausFamily (R × W) Physical :=
  let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
  let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
  let L := prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)
  let M := runBothMatrix (R := R) sX sZ (reedSolomon α (d + 1))
    (reedSolomon α (2 * d + 1)) d (d / 2) (polynomialFourierWeights p α ha h₀) bX bZ j k
  replaceOps L (fun i => M * L.op i)

theorem physicalPrefix_isTP (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e₁ e₂ : Fin (2 * d) ↪ I)
    (l₁ : Initializer p e₁) (l₂ : Initializer p e₂) {K : KrausFamily PUnit Dit}
    (hK : K.IsTP) (bX bZ : W) (j k : I) (hjk : j ≠ k) :
    (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).IsTP := by
  let V := nativeSource (R := R) α ha h₀ e₁ l₁ K
  let T := nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)
  let L := prepare j k hjk (supply p V) (fun _ => ()) (fun _ => T)
  let M := runBothMatrix (R := R) sX sZ (reedSolomon α (d + 1))
    (reedSolomon α (2 * d + 1)) d (d / 2) (polynomialFourierWeights p α ha h₀) bX bZ j k
  change (replaceOps L (fun i => M * L.op i)).IsTP
  have hm : Mᴴ * M = 1 := runBothMatrix_gram sX sZ _ _ d (d / 2) _ bX bZ j k
  apply replaceOps_isTP
  · intro i
    rw [gram_mul, hm, Matrix.mul_one]
  · exact prepare_isTP j k hjk (nativeSource_isTP α ha h₀ e₁ l₁ hK)
      (nativeSource_isTP α ha h₀ e₂ l₂ (KrausFamily.isTP_prepare 0))

/-- The Kraus prefix acts on the actual polynomial input of the
previous branch theorem, without redefining the previously used amplitude. -/
theorem physicalPrefix_polynomial (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e₁ e₂ : Fin (2 * d) ↪ I)
    (l₁ : Initializer p e₁) (l₂ : Initializer p e₂) (K : KrausFamily PUnit Dit)
    (bX bZ : W) (j k : I) (hjk : j ≠ k) (ψ : R × Dit → ℂ)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index) :
    (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).op ⟨i₁, i₂⟩
        *ᵥ polynomialJointKet α h₀ d ψ =
      polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ ψ (i₁, i₂) := by
  erw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

end Source

section Wait

local instance : DecidableEq Out := inferInstance

/-- An exact ring embedding for one local data-port operation. The
operator is identity on the remaining physical wires. -/
noncomputable def waitPort (l : I) : Matrix Dit Dit ℂ →+* Matrix Out Out ℂ where
  toFun M := ManyBody.placeAt (dataAddress (p := p) l) M
  map_one' := ManyBody.placeAt_one (X := fun _ : PrivateReports.Site I p => Dit)
    (dataAddress (p := p) l)
  map_zero' := by
    ext x y
    rw [ManyBody.placeAt_apply]
    split <;> rfl
  map_add' K L := ManyBody.placeAt_add (X := fun _ : PrivateReports.Site I p => Dit)
    (dataAddress (p := p) l) K L
  map_mul' K L := ManyBody.placeAt_mul (X := fun _ : PrivateReports.Site I p => Dit)
    (dataAddress (p := p) l) K L

/-- The physical local Kraus family is normalized on the actual
output layout, not just on words supported in code space. -/
theorem waitPort_isTP (l : I) {N : KrausFamily Dit Dit} (hN : N.IsTP) :
    (placeFamily (waitPort (p := p) l) N).IsTP :=
  placeFamily_isTP _ (fun M => ManyBody.placeAt_conjTranspose
    (X := fun _ : PrivateReports.Site I p => Dit) (dataAddress (p := p) l) M) hN

variable [Fintype R] [DecidableEq R]

local instance : DecidableEq Env := inferInstance
local instance : DecidableEq (R × Env) := inferInstance
local instance : DecidableEq Physical := inferInstance

/-- Retaining the earlier reference and bank writes an identity
tensor factor, keeping the original wait Kraus index exactly once. -/
noncomputable abbrev waitFamily (l : I) (N : KrausFamily Dit Dit) :
    KrausFamily Physical Physical :=
  ⟨N.Index, fun i => (1 : Matrix (R × Env) (R × Env) ℂ) ⊗ₖ
    waitPort (p := p) l (N.op i)⟩

theorem waitFamily_isTP (l : I) {N : KrausFamily Dit Dit} (hN : N.IsTP) :
    (waitFamily (R := R) l N).IsTP := by
  let V := placeFamily (waitPort (p := p) l) N
  let A := (1 : Matrix (R × Env) (R × Env) ℂ)
  have h : V.effect = 1 := KrausFamily.isTP_iff_effect_eq_one.mp (waitPort_isTP l hN)
  rw [KrausFamily.isTP_iff_effect_eq_one]
  calc
    (waitFamily (R := R) l N).effect = A ⊗ₖ V.effect := by
      ext ⟨r, x⟩ ⟨s, y⟩
      simp only [KrausFamily.effect, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
        Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]
      rfl
    _ = _ := by rw [h, one_kronecker_one]

/-- Each actual Kraus column is exactly the existing physical
wait action used by the endpoint certificate. -/
theorem waitFamily_mulVec (l : I) (N : KrausFamily Dit Dit) (i : N.Index)
    (v : Physical → ℂ) :
    (waitFamily (R := R) l N).op i *ᵥ v =
      outputAction (ManyBody.placeAt (dataAddress (p := p) l) (N.op i)) v := by
  funext ⟨r, x⟩
  let V := waitPort (p := p) l (N.op i)
  change (∑ y : (R × Env) × Out, ((1 : Matrix (R × Env) (R × Env) ℂ) ⊗ₖ V)
    (r, x) y * v y) = ∑ y : Out, V x y * v (r, y)
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Summing the closed wait over all its Kraus alternatives
preserves both diagonal and off-diagonal input Gram products. -/
theorem waitFamily_sum_dot (l : I) {N : KrausFamily Dit Dit} (hN : N.IsTP)
    (v w : Physical → ℂ) :
    (∑ i : N.Index, star ((waitFamily (R := R) l N).op i *ᵥ v) ⬝ᵥ
      ((waitFamily (R := R) l N).op i *ᵥ w)) = star v ⬝ᵥ w := by
  let V := waitFamily (R := R) l N
  have hV : V.effect = 1 := KrausFamily.isTP_iff_effect_eq_one.mp (waitFamily_isTP l hN)
  calc
    _ = ∑ i : N.Index, star v ⬝ᵥ (((V.op i)ᴴ * V.op i) *ᵥ w) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ (V.effect *ᵥ w) := by
      simp only [KrausFamily.effect, Matrix.sum_mulVec, dotProduct_sum]
      rfl
    _ = _ := by rw [hV, Matrix.one_mulVec]

/-- The trace pairing of a fixed actual raw bank pair is unchanged
by summing the wait alternatives. Applying this to different input
columns gives its complete conditional effect, not only one probability. -/
theorem waitBank_sum_dot (l : I) {N : KrausFamily Dit Dit} (hN : N.IsTP)
    (tag : JointExtractionFault.Raw I p × JointExtractionFault.Raw I p)
    (v w : Physical → ℂ) :
    (∑ i : N.Index, star (selectBoth p tag.1 tag.2 ((waitFamily (R := R) l N).op i *ᵥ v)) ⬝ᵥ
      selectBoth p tag.1 tag.2 ((waitFamily (R := R) l N).op i *ᵥ w)) =
      star (selectBoth p tag.1 tag.2 v) ⬝ᵥ selectBoth p tag.1 tag.2 w := by
  have h (i : N.Index) (u : Physical → ℂ) :
      selectBoth p tag.1 tag.2 ((waitFamily (R := R) l N).op i *ᵥ u) =
        (waitFamily (R := R) l N).op i *ᵥ selectBoth p tag.1 tag.2 u :=
    (congrArg (selectBoth p tag.1 tag.2) (waitFamily_mulVec l N i u)).trans
      ((selectBoth_addressedWait u tag l (N.op i)).trans
        (waitFamily_mulVec l N i (selectBoth p tag.1 tag.2 u)).symm)
  calc
    _ = ∑ i : N.Index, star ((waitFamily (R := R) l N).op i *ᵥ
        selectBoth p tag.1 tag.2 v) ⬝ᵥ
      ((waitFamily (R := R) l N).op i *ᵥ selectBoth p tag.1 tag.2 w) :=
      Finset.sum_congr rfl (fun i _ => congrArg₂ (fun a b => star a ⬝ᵥ b) (h i v) (h i w))
    _ = _ := waitFamily_sum_dot l hN _ _

omit [DecidableEq R] in
/-- Reindex the two physical bank coordinates only once; summing
them then gives the original Gram product. Keeping one bank instead
would be a selective result, not trace preservation. -/
theorem bankKet_sum_dot (v w : Physical → ℂ) :
    (∑ u : Env × Env, star (bankKet v u) ⬝ᵥ bankKet w u) = star v ⬝ᵥ w := by
  let e : (Env × Env) × (R × W) ≃ Physical :=
    ⟨fun z => ((z.2.1, z.1.1), outputSplit.symm (z.2.2, z.1.2)),
      fun z => ((z.1.2, (outputSplit z.2).2), (z.1.1, (outputSplit z.2).1)),
      by rintro ⟨⟨u₁, u₂⟩, r, x⟩; simp,
      by rintro ⟨⟨r, u⟩, z⟩; simp⟩
  change (∑ u : Env × Env, ∑ y : R × W, star (bankKet v u y) * bankKet w u y) = _
  calc
    _ = ∑ z : (Env × Env) × (R × W), star (v (e z)) * w (e z) :=
      (Fintype.sum_prod_type (fun z : (Env × Env) × (R × W) =>
        star (v (e z)) * w (e z))).symm
    _ = _ := e.sum_comp (fun z => star (v z) * w z)

/-- With all bank outcomes retained, placing a single wait Kraus
matrix on the data does not hide extra alternative indices. -/
theorem waitBanks_sum_dot (l : I) {N : KrausFamily Dit Dit} (hN : N.IsTP)
    (v w : Physical → ℂ) :
    (∑ i : N.Index, ∑ u : Env × Env,
      star (bankKet ((waitFamily (R := R) l N).op i *ᵥ v) u) ⬝ᵥ
        bankKet ((waitFamily (R := R) l N).op i *ᵥ w) u) = star v ⬝ᵥ w := by
  simp only [bankKet_sum_dot]
  exact waitFamily_sum_dot l hN v w

/-- Even a report-dependent wait leaves the effect of the preceding
source record unchanged when that particular continuation is complete.
No trace-preservation assumption is made on the selected source. -/
theorem earlierReportEffect_wait {A F : Type} [DecidableEq F]
    (T : KrausFamily A Physical) (report : T.Index → F)
    (site : F → I) (noise : F → KrausFamily Dit Dit)
    (f : F) (h : (noise f).IsTP) :
    reportEffect (onOutcome T report (fun g => waitFamily (R := R) (site g) (noise g)))
      (fun i => report i.1) f = reportEffect T report f :=
  onOutcome_reportEffect_of_isTP T report _ f (waitFamily_isTP (site f) h)

/-- The actual unpostselected continuation is trace preserving if
both the initializer disturbance and the local wait are complete. -/
theorem prefix_wait_isTP (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e₁ e₂ : Fin (2 * d) ↪ I)
    (l₁ : Initializer p e₁) (l₂ : Initializer p e₂) {K : KrausFamily PUnit Dit}
    (hK : K.IsTP) (bX bZ : W) (j k l : I) (hjk : j ≠ k)
    {N : KrausFamily Dit Dit} (hN : N.IsTP) :
    (bind (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk)
      (fun _ => waitFamily (R := R) l N)).IsTP :=
  bind_isTP _ _ (physicalPrefix_isTP sX sZ α ha h₀ e₁ e₂ l₁ l₂ hK bX bZ j k hjk)
    (fun _ => waitFamily_isTP l hN)

end Wait

end FTQCLean.AharonovBenOr.FactoryTargetPairCompleteness

/-!
## Completeness of the fresh ideal correction on the physical wait output

The fresh recovery words are genuine measurement alternatives. The label
adjoint is used only after proving that each retained branch is encoded.
-/

namespace FTQCLean.AharonovBenOr.FactoryDecodedTailCompleteness

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault RecoveryFaultSets
open RecoveryFaultLocations (Schedule)
open CompiledRecoveryAttachment FactorySingleTargetBudget FactoryTerminalPhysicalWait
open FactoryTerminalWeylBudget (bankKet referenceAction native_terminal_referenceOnly)
open FactoryTargetPair FactoryInitialization FactoryMarkedTarget FactoryInstrumentBoundary
open FactoryTargetPairCompleteness FactoryOutputRecovery
open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open QuantumCircuit FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => JointExtractionFault.Word I p
local notation "Env" => OtherPorts I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Physical" => (R × Env) × Out
local notation "Dit" => ZMod p

/-- Each raw word is included exactly once. Reversible feedback does
not change the completeness of the normalized syndrome target. -/
theorem idealDit_sum_dot [Fintype R] (C : LinearCode Dit I) (v w : R × W → ℂ) :
    (∑ x : W, star (idealDitBranch C x v) ⬝ᵥ idealDitBranch C x w) =
      star v ⬝ᵥ w := by
  let V := coherentDitCorrection (R := Unit) C
  have hp : (forwardMatrix (correctionFeedback (R := Unit) C))ᴴ *
      forwardMatrix (correctionFeedback (R := Unit) C) = 1 := by
    simp only [forwardMatrix, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
      mul_inv_cancel, Matrix.permMatrix_one]
  have hV : Vᴴ * V = 1 :=
    isometry_mul hp (coherentSyndromeOp_isometry (Prod.snd : Unit × W → W) C.toAddSubgroup)
  let f (z : W × R × W) := star (idealDitBranch C z.1 v z.2) * idealDitBranch C z.1 w z.2
  change (∑ x : W, ∑ y : R × W, f (x, y)) = _
  calc
    _ = ∑ r : R, ∑ x : W, ∑ y : W, f (x, r, y) := by
      simp only [Fintype.sum_prod_type (fun y : R × W => f (_, y))]
      exact Finset.sum_comm
    _ = ∑ r : R, ∑ y : W, star (v (r, y)) * w (r, y) := by
      apply Finset.sum_congr rfl
      intro r _
      let a : Unit × W → ℂ := fun z => v (r, z.2)
      let b : Unit × W → ℂ := fun z => w (r, z.2)
      let g (z : (Unit × W) × W) := star ((V *ᵥ a) z) * (V *ᵥ b) z
      have h := dot_isometry_mulVec hV a b
      change (∑ z, g z) = ∑ z : Unit × W, star (a z) * b z at h
      rw [Fintype.sum_prod_type g, Fintype.sum_prod_type
        (fun z : Unit × W => ∑ x : W, g (z, x)), Fintype.sum_prod_type
        (fun z : Unit × W => star (a z) * b z)] at h
      simp only [Fintype.sum_unique] at h
      rw [Finset.sum_comm]
      exact h
    _ = _ := (Fintype.sum_prod_type (fun z : R × W => star (v z) * w z)).symm

/-- The complementary fresh instrument is complete on the full word
space, because the two weighted Fourier gates are unitary. -/
theorem idealPhase_sum_dot [Fintype R] (c : I → Ditˣ) (C : LinearCode Dit I)
    (v w : R × W → ℂ) :
    (∑ x : W, star (idealPhaseBranch c C x v) ⬝ᵥ idealPhaseBranch c C x w) =
      star v ⬝ᵥ w := by
  let U := weightedFourierCircuit p c
  have hu : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hv : U.adjoint.opᴴ * U.adjoint.op = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.adjoint.op_mem_unitaryGroup
  let x := wordAction U.op v
  let y := wordAction U.op w
  calc
    _ = ∑ r : W, star (idealDitBranch C r x) ⬝ᵥ idealDitBranch C r y := by
      apply Finset.sum_congr rfl
      intro r _
      exact wordAction_dot p U.adjoint.op hv _ _
    _ = _ := (idealDit_sum_dot C x y).trans (wordAction_dot p U.op hu v w)

/-- Summation of the mixed inner product over both fresh records,
without imposing any condition on the data or reference. -/
theorem idealPair_sum_dot [Fintype R] (c : I → Ditˣ) (C D : LinearCode Dit I)
    (v w : R × W → ℂ) :
    (∑ x : W, ∑ z : W,
      star (idealPhaseBranch c D z (idealDitBranch C x v)) ⬝ᵥ
        idealPhaseBranch c D z (idealDitBranch C x w)) = star v ⬝ᵥ w := by
  simp only [idealPhase_sum_dot, idealDit_sum_dot]

/-- Restricting the existing decoder to polynomial labels gives the
Gram matrix of the encoder, including orthogonality of distinct labels. -/
theorem polynomialLabel_gram (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) :
    let E : Matrix W Dit ℂ := Matrix.of (fun x a => polynomialLabelKet α h₀ d a x)
    Eᴴ * E = 1 := by
  intro E
  ext a b
  let ψ : Unit × Dit → ℂ := fun z => if z.2 = b then 1 else 0
  have h := congrFun (decodeLabel_polynomialJointKet α ha h₀ hd ψ ()) a
  have hψ (x : W) : polynomialJointKet α h₀ d ψ ((), x) = E x b := by
    simp [polynomialJointKet, ψ, E, ite_mul]
  change ((decodeLabel p α h₀ d) *ᵥ (fun x => polynomialJointKet α h₀ d ψ ((), x))) a =
    (if a = b then 1 else 0) at h
  simp only [hψ, Matrix.mulVec, dotProduct] at h
  exact h

/-- The reference is untouched by the polynomial-label encoder. -/
theorem polynomialJoint_dot [Fintype R] (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hd : d < Fintype.card I) (v w : R × Dit → ℂ) :
    star (polynomialJointKet α h₀ d v) ⬝ᵥ polynomialJointKet α h₀ d w =
      star v ⬝ᵥ w := by
  classical
  rw [← polynomialJointEncoderMatrix_mulVec, ← polynomialJointEncoderMatrix_mulVec]
  apply dot_isometry_mulVec
  unfold polynomialJointEncoderMatrix
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, polynomialLabel_gram α ha h₀ hd, Matrix.one_kronecker_one]

/-- The label adjoint is an isometry only on the joint encoded image.
This formulation explicitly requires two encoded inputs. -/
theorem decodeOnData_joint_dot [Fintype R] (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hd : d < Fintype.card I) (v w : R × Dit → ℂ) :
    star (decodeOnData α h₀ d (polynomialJointKet α h₀ d v)) ⬝ᵥ
        decodeOnData α h₀ d (polynomialJointKet α h₀ d w) =
      star (polynomialJointKet α h₀ d v) ⬝ᵥ polynomialJointKet α h₀ d w := by
  have h (u : R × Dit → ℂ) : decodeOnData α h₀ d (polynomialJointKet α h₀ d u) = u := by
    funext ⟨r, a⟩
    exact congrFun (decodeLabel_polynomialJointKet α ha h₀ hd u r) a
  rw [h, h, polynomialJoint_dot α ha h₀ hd]

section Native

variable [Fintype R] [DecidableEq R]

local instance : DecidableEq Env := inferInstance
local instance : DecidableEq Out := inferInstance
local instance : DecidableEq ((R × Env) × Out) := inferInstance

/-- Summing all Kraus alternatives of a complete family preserves
the mixed Gram product for any two input amplitudes. -/
theorem kraus_sum_dot {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (T : KrausFamily A B) (hT : T.IsTP) (v w : A → ℂ) :
    (∑ i : T.Index, star (T.op i *ᵥ v) ⬝ᵥ (T.op i *ᵥ w)) = star v ⬝ᵥ w := by
  calc
    _ = ∑ i : T.Index, star v ⬝ᵥ (((T.op i)ᴴ * T.op i) *ᵥ w) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ (T.effect *ᵥ w) := by
      simp only [KrausFamily.effect, Matrix.sum_mulVec, dotProduct_sum]
    _ = _ := by rw [KrausFamily.isTP_iff_effect_eq_one.mp hT, Matrix.one_mulVec]

/-- At fixed earlier bank outcomes and fixed physical alternatives,
summing the two new raw words preserves the physical mixed inner product.
The label adjoint is invoked on branchwise certified encoded amplitudes. -/
theorem decodedWaitBranch_sum_dot (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k l : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ : W) (u : Env × Env) (M : Matrix Dit Dit ℂ)
    (v w : R × Dit → ℂ) :
    let T := decodedWaitBranch sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k l hjk i₁ i₂ bX bZ
    let ψ := fun a => bankKet (outputAction (ManyBody.placeAt (dataAddress (p := p) l) M)
      (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ a (i₁, i₂))) u
    (∑ x : W, ∑ z : W, star (T x z u M v) ⬝ᵥ T x z u M w) =
      star (ψ v) ⬝ᵥ ψ w := by
  intro T ψ
  let c := polynomialFourierWeights p α ha h₀
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  let V := fun x z a => idealPhaseBranch c D z (idealDitBranch C x (ψ a))
  have hs (x z : W) : ∃ A : Matrix R R ℂ, ∀ a,
      V x z a = polynomialJointKet α h₀ d (referenceAction A a) := by
    let N : Matrix W W ℂ := ManyBody.placeAt (X := fun _ : I => Dit) l M
    have hN : N ∈ ManyBody.supportedOperators (fun _ : I => Dit) {l} :=
      ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) l M
    obtain ⟨A, hA⟩ := native_terminal_referenceOnly (R := R) sX sZ α ha h₀ hm hd
      e₁ e₂ l₁ l₂ K j k l hjk i₁ i₂ bX bZ x z u N hN
    refine ⟨A, fun a => ?_⟩
    change idealPhaseBranch c D z (idealDitBranch C x (ψ a)) = _
    rw [show ψ a = wordAction N (bankKet (polynomialPrefix sX sZ α ha h₀ d
      e₁ e₂ l₁ l₂ K j k hjk bX bZ a (i₁, i₂)) u) from
      bankKet_outputAction_placeAt _ u l M]
    exact hA a
  calc
    _ = ∑ x : W, ∑ z : W, star (V x z v) ⬝ᵥ V x z w := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro z _
      obtain ⟨A, hA⟩ := hs x z
      change star (decodeOnData α h₀ d (V x z v)) ⬝ᵥ decodeOnData α h₀ d (V x z w) = _
      rw [hA, hA]
      exact decodeOnData_joint_dot α ha h₀ (by omega) _ _
    _ = _ := idealPair_sum_dot c C D (ψ v) (ψ w)

/-- Trace preservation can be certified by the mixed Gram products
of the matrix-unit input columns. -/
theorem kraus_isTP_of_sum_dot {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (T : KrausFamily A B)
    (h : ∀ v w : A → ℂ, (∑ i : T.Index, star (T.op i *ᵥ v) ⬝ᵥ (T.op i *ᵥ w)) =
      star v ⬝ᵥ w) : T.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  ext a b
  let u : A → ℂ := Pi.single a 1
  let v : A → ℂ := Pi.single b 1
  have hh := h u v
  simp only [u, v, Matrix.mulVec_single_one] at hh
  change (∑ i : T.Index, ∑ y : B, star (T.op i y a) * T.op i y b) =
    ∑ y : A, star (u y) * v y at hh
  have he (y : A) : star (u y) * v y =
      if y = a then if a = b then (1 : ℂ) else 0 else 0 := by
    by_cases hy : y = a
    · subst y
      simp [u, v, Pi.single_apply, eq_comm (a := a) (b := b)]
    · simp [u, v, Pi.single_apply, hy]
  simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hh
  simpa only [KrausFamily.effect, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply] using hh

/-- All indices of the actual decoded instrument. Hidden source
alternatives, the wait Kraus index, the two old banks, and the fresh
readout pair are distinct; none is silently normalized or duplicated. -/
noncomputable abbrev nativeDecodedBranch (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (bX bZ : W) (j k l : I) (hjk : j ≠ k)
    (N : KrausFamily Dit Dit)
    (i : (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      N.Index × (Env × Env) × W × W) (ψ : R × Dit → ℂ) : R × Dit → ℂ :=
  decodedWaitBranch sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k l hjk i.1.1 i.1.2 bX bZ
    i.2.2.2.1 i.2.2.2.2 i.2.2.1 (N.op i.2.1) ψ

/-- Exact normalization of the fully enumerated decoded amplitudes.
This uses complete physical alternatives and fresh *ideal* recovery. -/
theorem nativeDecoded_sum_dot (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ : W) (j k l : I) (hjk : j ≠ k)
    {N : KrausFamily Dit Dit} (hN : N.IsTP) (v w : R × Dit → ℂ) :
    let T := physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk
    let B := nativeDecodedBranch (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k l hjk N
    (∑ i : T.Index × N.Index × (Env × Env) × W × W, star (B i v) ⬝ᵥ B i w) =
      star v ⬝ᵥ w := by
  intro T B
  let enc := polynomialJointKet α h₀ d (R := R)
  calc
    _ = ∑ t : T.Index, star (T.op t *ᵥ enc v) ⬝ᵥ (T.op t *ᵥ enc w) := by
      rw [Fintype.sum_prod_type
        (fun i : T.Index × N.Index × (Env × Env) × W × W => star (B i v) ⬝ᵥ B i w)]
      apply Finset.sum_congr rfl
      intro t _
      have h (n : N.Index) (u : Env × Env) :
          (∑ x : W, ∑ z : W, star (B (t, n, u, x, z) v) ⬝ᵥ B (t, n, u, x, z) w) =
            star (bankKet ((waitFamily (R := R) l N).op n *ᵥ (T.op t *ᵥ enc v)) u) ⬝ᵥ
              bankKet ((waitFamily (R := R) l N).op n *ᵥ (T.op t *ᵥ enc w)) u := by
        have hp (a : R × Dit → ℂ) : T.op t *ᵥ enc a =
            polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ a (t.1, t.2) :=
          physicalPrefix_polynomial sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk a t.1 t.2
        have he (a : R × Dit → ℂ) : (waitFamily (R := R) l N).op n *ᵥ (T.op t *ᵥ enc a) =
            outputAction (ManyBody.placeAt (dataAddress (p := p) l) (N.op n))
              (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ a (t.1, t.2)) :=
          (waitFamily_mulVec l N n (T.op t *ᵥ enc a)).trans (congrArg _ (hp a))
        rw [he v, he w]
        exact decodedWaitBranch_sum_dot sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k l hjk
          t.1 t.2 bX bZ u (N.op n) v w
      let f (i : N.Index × (Env × Env) × W × W) := star (B (t, i) v) ⬝ᵥ B (t, i) w
      change (∑ i, f i) = _
      rw [Fintype.sum_prod_type f]
      calc
        _ = ∑ n : N.Index, ∑ u : Env × Env, ∑ x : W, ∑ z : W, f (n, u, x, z) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Fintype.sum_prod_type (fun i : (Env × Env) × W × W => f (n, i))]
          apply Finset.sum_congr rfl
          intro u _
          exact Fintype.sum_prod_type (fun i : W × W => f (n, u, i))
        _ = _ := by
          simp only [f, h]
          exact waitBanks_sum_dot l hN _ _
    _ = star (enc v) ⬝ᵥ enc w :=
      kraus_sum_dot T (physicalPrefix_isTP sX sZ α ha h₀ e₁ e₂ l₁ l₂ hK bX bZ j k hjk) _ _
    _ = _ := polynomialJoint_dot α ha h₀ (by omega) _ _

omit [DecidableEq R] in
/-- Testing on a single logical basis vector is sufficient to extract
the reference Gram when the logical action is known to be identity. -/
theorem referenceTensor_dot_on_label {L : Type} [Fintype L] [DecidableEq L]
    (a : L) (A : Matrix R R ℂ) (v w : R → ℂ) :
    let lift := fun (x : R → ℂ) (z : R × L) => if z.2 = a then x z.1 else 0
    star (referenceTensor A *ᵥ lift v) ⬝ᵥ (referenceTensor A *ᵥ lift w) =
      star (A *ᵥ v) ⬝ᵥ (A *ᵥ w) := by
  intro lift
  have he (x : R → ℂ) : referenceTensor A *ᵥ lift x = lift (A *ᵥ x) := by
    rw [referenceTensor_mulVec]
    funext ⟨r, l⟩
    change (∑ s : R, A r s * (if l = a then x s else 0)) =
      if l = a then ∑ s : R, A r s * x s else 0
    split_ifs <;> simp
  rw [he, he]
  change (∑ z : R × L, star (lift (A *ᵥ v) z) * lift (A *ᵥ w) z) = _
  rw [Fintype.sum_prod_type]
  simp only [lift, apply_ite star, star_zero, ite_mul, mul_ite, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, Pi.star_apply]

/-- A complete joint instrument with identity logical action has
a complete reference family. Conditional states may still differ. -/
theorem reference_isTP_of_joint_dot {E L : Type} [Fintype E] [Fintype L] [DecidableEq L]
    (a : L) (A : E → Matrix R R ℂ)
    (h : ∀ v w : R × L → ℂ,
      (∑ e : E, star (referenceTensor (A e) *ᵥ v) ⬝ᵥ (referenceTensor (A e) *ᵥ w)) =
        star v ⬝ᵥ w) : (⟨E, A⟩ : KrausFamily R R).IsTP := by
  apply kraus_isTP_of_sum_dot
  intro v w
  let lift (x : R → ℂ) (z : R × L) := if z.2 = a then x z.1 else 0
  have he : star (lift v) ⬝ᵥ lift w = star v ⬝ᵥ w := by
    change (∑ z : R × L, star (lift v z) * lift w z) = _
    rw [Fintype.sum_prod_type]
    simp only [lift, apply_ite star, star_zero, ite_mul, mul_ite, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, Pi.star_apply]
  calc
    _ = ∑ e : E, star (referenceTensor (A e) *ᵥ lift v) ⬝ᵥ
        (referenceTensor (A e) *ᵥ lift w) :=
      (Finset.sum_congr rfl fun e _ => referenceTensor_dot_on_label a (A e) v w).symm
    _ = _ := (h (lift v) (lift w)).trans he

/-- The fault-dependent reported reference operators form a normalized
instrument on the canonical record space. The reported joint map
acts as the same instrument on each logical block. -/
theorem nativeDecoded_referenceTP {F : Type} [DecidableEq F]
    (sX sZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ : W) (j k l : I) (hjk : j ≠ k)
    {N : KrausFamily Dit Dit} (hN : N.IsTP)
    (report : (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      N.Index × (Env × Env) × W × W → F) :
    let E := (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      N.Index × (Env × Env) × W × W
    let B := nativeDecodedBranch (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k l hjk N
    ∃ A : E → Matrix R R ℂ, (⟨E, A⟩ : KrausFamily R R).IsTP ∧ ∀ f : F,
      reportedColumns B report f = reportedReference A report f := by
  intro E B
  have hs (i : E) : ∃ A : Matrix R R ℂ, ∀ ψ, B i ψ = referenceTensor A *ᵥ ψ :=
    decodedWaitBranch_referenceOnly sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k l hjk
      i.1.1 i.1.2 bX bZ i.2.2.2.1 i.2.2.2.2 i.2.2.1 (N.op i.2.1)
  choose A hA using hs
  refine ⟨A, ?_, fun f => reportedColumns_eq_reference B A hA report f⟩
  apply reference_isTP_of_joint_dot (0 : Dit)
  intro v w
  have h := nativeDecoded_sum_dot sX sZ α ha h₀ hm hd e₁ e₂ l₁ l₂ hK bX bZ j k l hjk hN v w
  change (∑ i, star (B i v) ⬝ᵥ B i w) = star v ⬝ᵥ w at h
  simpa only [hA] using h

/-- Discarding all reports leaves every logical matrix entry,
including off-diagonal entries of an entangled input, unchanged. -/
theorem nativeDecoded_logicalEntry (sX sZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ : W) (j k l : I) (hjk : j ≠ k)
    {N : KrausFamily Dit Dit} (hN : N.IsTP) (ρ : Matrix (R × Dit) (R × Dit) ℂ)
    (a b : Dit) :
    let B := nativeDecodedBranch (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k l hjk N
    (∑ r : R, (reportedColumns B (fun _ => ()) ()).map ρ (r, a) (r, b)) =
      ∑ r : R, ρ (r, a) (r, b) := by
  intro B
  obtain ⟨A, hA, hg⟩ := nativeDecoded_referenceTP (R := R) sX sZ α ha h₀ hm hd
    e₁ e₂ l₁ l₂ hK bX bZ j k l hjk hN (fun _ => ())
  rw [show reportedColumns B (fun _ => ()) () = reportedReference A (fun _ => ()) () from hg ()]
  exact unobservedReference_logicalEntry A hA ρ a b

end Native

end FTQCLean.AharonovBenOr.FactoryDecodedTailCompleteness
