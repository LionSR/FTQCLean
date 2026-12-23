/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalPhysicalWait

/-!
# Completeness of the two supplied recovery targets and addressed wait

The actual two-source prefix preserves its input Gram matrix after
summing the source alternatives. A complete one-site wait preserves
each earlier outcome's effect separately. No independence of the live
reference, target words, data, or reports is assumed.
-/

open Matrix Finset
open scoped Matrix Kronecker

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
