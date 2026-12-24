/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.SUMCompleteness

/-!
# The compiled final dit half

The final dit correction as compiled, and its output with located faults.
-/

open Matrix Finset
open scoped Matrix

/-!
## Compiled final dit tail

An additional clean extraction schedule, with an explicit supplied target
label, removes the residual shift at the active dit SUM. The full physical
output bank is retained. The algebra of the fault cut stays independent of
the correction tail. This file does not charge faults in the appended circuit
or verify the preparation of its additional target bank.
-/

namespace FTQCLean.AharonovBenOr.FactoryCompiledDitTail

open JointExtractionFault JointPhaseExtractionFault
open RecoveryLaneFault RecoveryFaultLocations RecoveryFaultSets CompiledRecoveryAttachment
open FactoryActiveExtraction FactoryPhaseSUMCompleteness FactoryTerminalWeylBudget
open FactoryTargetPairCompleteness FactorySingleTargetBudget FactoryInitialization FactoryTargetPair
open FactoryDecodedTailCompleteness FactoryTerminalPhysicalWait RecoveryResourceBoundary
open FTQCLean.RecordedKraus
open QuantumCircuit AddressedFaultSupport FeedbackGate
open FTQCLean.CircuitGram FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ

/-- Select the entire physical bank of a single extraction stage, retaining
the original reference and data labels. -/
noncomputable def ditBank (u : Env) : (R × Out → ℂ) →ₗ[ℂ] Joint where
  toFun v y := v (y.1, outputSplit.symm (y.2, u))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ditBank_dataSpectator (u : Env) (v : Joint) (η : Env → ℂ) :
    ditBank u (dataSpectator v η) = η u • v := by
  funext ⟨r, x⟩
  have hx := outputSplit.apply_symm_apply (x, u)
  change v (r, (outputSplit (outputSplit.symm (x, u))).1) *
      η (outputSplit (outputSplit.symm (x, u))).2 = η u * v (r, x)
  rw [hx, mul_comm]

/-- Fine outcomes reindex the original vector exactly, without summing
amplitudes from distinct bank outcomes. -/
theorem ditBank_sum_dot [Fintype R] (v w : R × Out → ℂ) :
    (∑ u : Env, star (ditBank u v) ⬝ᵥ ditBank u w) = star v ⬝ᵥ w := by
  let e : Env × (R × W) ≃ R × Out :=
    ⟨fun z => (z.2.1, outputSplit.symm (z.2.2, z.1)),
      fun z => ((outputSplit z.2).2, z.1, (outputSplit z.2).1),
      by rintro ⟨u, r, x⟩; simp,
      by rintro ⟨r, z⟩; simp⟩
  change (∑ u : Env, ∑ y : R × W, star (v (e (u, y))) * w (e (u, y))) = _
  calc
    _ = ∑ z : Env × (R × W), star (v (e z)) * w (e z) :=
      (Fintype.sum_prod_type (fun z : Env × (R × W) => star (v (e z)) * w (e z))).symm
    _ = _ := e.sum_comp (fun z => star (v z) * w z)

/-- The extra physical circuit uses its own supplied target label and
returns a separate, complete set of output bank coordinates. -/
noncomputable def compiledDitBranch (s : Schedule I) (C : LinearCode Dit I)
    (q : ℕ) (b : W) (u : Env) : Joint →ₗ[ℂ] Joint :=
  (ditBank u).comp (ditRun p s C q b)

theorem compiledDitBranch_shift (s : Schedule I) (C : LinearCode Dit I)
    (q : ℕ) (a b : W) (u : Env) (ha : hammingNorm a ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    compiledDitBranch s C q b u (dataWeyl a 0 v) = idealSpectator C q a b u • v := by
  change ditBank u (ditRun p s C q b (dataWeyl a 0 v)) = _
  rw [ditRun_weyl p s C q a 0 b ha hC v hv, dataWeyl_zero, ditBank_dataSpectator]

theorem compiledDitBranch_sum_dot [Fintype R] (s : Schedule I)
    (C : LinearCode Dit I) (q : ℕ) (b : W) (v w : Joint) :
    (∑ u : Env, star (compiledDitBranch s C q b u v) ⬝ᵥ compiledDitBranch s C q b u w) =
      star v ⬝ᵥ w :=
  (ditBank_sum_dot (ditRun p s C q b v) (ditRun p s C q b w)).trans
    (ditRun_dot p s C q b v w)

noncomputable def finishCompiled (sZ s : Schedule I) (C D : LinearCode Dit I)
    (qZ q : ℕ) (c : I → Ditˣ) (bZ b : W) (u : Banks) (w : Env) :
    (R × Out → ℂ) →ₗ[ℂ] Joint :=
  (compiledDitBranch s C q b w).comp (phaseBank sZ D qZ c bZ u)

/-- The residual produced by a local Weyl contribution is proportional to
the incoming joint ket after the actual additional scheduled extraction. -/
theorem finishCompiled_rawContribution (sZ s : Schedule I) (C D : LinearCode Dit I)
    (qX qZ q : ℕ) (c : I → Ditˣ) (bX bZ b : W) (f : Cut I)
    (u : Banks) (w : Env) (tag : Raw I p) (a z : Dit)
    (hqZ : 1 ≤ qZ) (hq : 1 ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    let x := Pi.single f.wire a
    let g := weightedFourierPhaseShift p c (Pi.single f.wire z)
    finishCompiled sZ s C D qZ q c bZ b u w
      (rawContribution C qX bX f.wire (fun y => v (y.1, y.2.val)) tag a z) =
      (QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
        (intactSpectator C qX bX tag u.1 * idealSpectator D qZ g bZ u.2) *
        idealSpectator C q x b w) • v := by
  intro x g
  change compiledDitBranch s C q b w
    (phaseBank sZ D qZ c bZ u
      (rawContribution C qX bX f.wire (fun y => v (y.1, y.2.val)) tag a z)) = _
  rw [phaseBank_rawContribution sZ C D qX qZ c bX bZ f u tag a z hqZ hD v hv hvF,
    map_smul, compiledDitBranch_shift s C q x b w
      ((phaseLabel_weight f.wire a).trans hq) hC v hv, smul_smul]

/-- Summing all banks of both clean halves preserves the Gram form on
arbitrary inputs, not merely on the support of the code. -/
theorem finishCompiled_sum_dot [Fintype R] (sZ s : Schedule I)
    (C D : LinearCode Dit I) (qZ q : ℕ) (c : I → Ditˣ)
    (bZ b : W) (v w : R × Out → ℂ) :
    (∑ u : Banks, ∑ a : Env, star (finishCompiled sZ s C D qZ q c bZ b u a v) ⬝ᵥ
      finishCompiled sZ s C D qZ q c bZ b u a w) = star v ⬝ᵥ w := by
  change (∑ u : Banks, ∑ a : Env,
    star (compiledDitBranch s C q b a (phaseBank sZ D qZ c bZ u v)) ⬝ᵥ
      compiledDitBranch s C q b a (phaseBank sZ D qZ c bZ u w)) = _
  simp_rw [compiledDitBranch_sum_dot]
  exact FactoryDitSUMCompleteness.phaseBank_sum_dot sZ D qZ c bZ v w

/-- The fault family and both physical recovery stages form a complete
instrument before any decoder or code-support premise is used. -/
theorem compiledReplacement_sum_dot [Fintype R] (sX sZ s : Schedule I)
    (C D : LinearCode Dit I) (qX qZ q : ℕ) (c : I → Ditˣ) (bX bZ b : W)
    (f : Cut I) (N : KrausFamily (Ports f p) (Ports f p)) (hN : N.IsTP)
    (v w : Joint) :
    let B := fun i : N.Index => replacedDitRun sX C qX bX f (sumPort f (N.op i))
    (∑ i : N.Index, ∑ u : Banks, ∑ a : Env,
      star (finishCompiled sZ s C D qZ q c bZ b u a (B i v)) ⬝ᵥ
        finishCompiled sZ s C D qZ q c bZ b u a (B i w)) = star v ⬝ᵥ w := by
  intro B
  simp_rw [finishCompiled_sum_dot]
  exact replacedDitRun_sum_dot sX C qX bX f N hN v w

/-- For an arbitrary supported two-port replacement, all Weyl terms
with the same fine record contribute to one input-independent scalar. -/
theorem replacedDit_compiled_uniform (sX sZ s : Schedule I) (α : W)
    (ha : Function.Injective α) {k qX qZ q : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ Fintype.card I) (hqX : 2 * qX ≤ Fintype.card I - k)
    (hqZ : 1 ≤ qZ) (hq : 1 ≤ q) (D : LinearCode Dit I) (c : I → Ditˣ)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon α k : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (bX bZ b : W) (f : Cut I) (hf : f.visits = sX.visits)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : RepeatedExtraction.Site I I => Dit) f.ports)
    (u : Banks) (w : Env) :
    ∃ B : W → ℂ, ∀ e : W, hammingNorm e + 1 ≤ qX →
      ∀ v : Joint, (∀ y, v y ≠ 0 → y.2 ∈ reedSolomon α k) →
        (∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) →
        finishCompiled sZ s (reedSolomon α k) D qZ q c bZ b u w
          (replacedDitRun sX (reedSolomon α k) qX bX f F (dataWeyl e 0 v)) = B e • v := by
  let C := reedSolomon α k
  let ρ (tag : Raw I p) (a z : Dit) : ℂ :=
    let x := Pi.single f.wire a
    let g := weightedFourierPhaseShift p c (Pi.single f.wire z)
    QuditPauli.phaseChar p (forwardPhase c x ⬝ᵥ g) *
      (intactSpectator C qX bX tag u.1 * idealSpectator D qZ g bZ u.2) *
      idealSpectator C q x b w
  exact replacedDit_tail_uniform sX α ha hk hkm hqX bX f hf F hF
    (fun v => ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D)
    (finishCompiled sZ s C D qZ q c bZ b u w) ρ
    (fun v hv hvF tag a z =>
      finishCompiled_rawContribution sZ s C D qX qZ q c bX bZ b f u w tag a z
        hqZ hq hC hD v hv hvF)

section Native

variable [Fintype R] [DecidableEq R]

/-- At fixed source outcomes and five physical banks, the composed
circuit acts only on the reference. The appended radius-one circuit
is clean and receives a separately supplied target. -/
theorem native_compiledDit_referenceOnly (sX sZ tX tZ s : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ b : W) (u v : Banks) (w : Env)
    (f : Cut I) (hf : f.visits = tX.visits)
    (F : Matrix (Input I p) (Input I p) ℂ)
    (hF : F ∈ ManyBody.supportedOperators (fun _ : RepeatedExtraction.Site I I => Dit) f.ports) :
    let C := reedSolomon α (d + 1)
    let D := reedSolomon α (2 * d + 1)
    let c := polynomialFourierWeights p α ha h₀
    ∃ A : Matrix R R ℂ, ∀ ψ : R × Dit → ℂ,
      finishCompiled tZ s C D (d / 2) 1 c aZ b v w
        (replacedDitRun tX C d aX f F
          (bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
            j k hjk bX bZ ψ (i₁, i₂)) u)) =
      polynomialJointKet α h₀ d (referenceAction A ψ) := by
  intro C D c
  have hc : ((3 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W) :=
    radius_le_minDist p α ha (k := d + 1) (q := 1) (by omega) (by omega)
  have hD : ((2 * (d / 2) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W) :=
    radius_le_minDist p α ha (k := 2 * d + 1) (q := d / 2) (by omega) (by omega)
  obtain ⟨B, hB⟩ := replacedDit_compiled_uniform (R := R) tX tZ s α ha (k := d + 1)
    (qX := d) (qZ := d / 2) (q := 1) (by omega) (by omega) (by omega) (by omega)
    (by decide) D c hc hD aX aZ b f hf F hF v w
  exact native_replacedDit_tail_referenceOnly sX sZ tX α ha h₀ hm hd
    e₁ e₂ l₁ l₂ K j k hjk i₁ i₂ bX bZ aX u f F
    (finishCompiled tZ s C D (d / 2) 1 c aZ b v w) B hB

/-- Decode the exact physical ket after retaining the old and new
banks and the final compiled dit bank. -/
noncomputable abbrev decodedCompiledDit (sX sZ tX tZ s : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ bFinal : W) (u b : Banks) (x : Env) (f : Cut I) (F : Matrix In In ℂ)
    (v : R × Dit → ℂ) : R × Dit → ℂ :=
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  let c := polynomialFourierWeights p α ha h₀
  let ψ := bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
    j k hjk bX bZ v (i₁, i₂)) u
  decodeOnData α h₀ d (finishCompiled tZ s C D (d / 2) 1 c aZ bFinal b x
    (replacedDitRun tX C d aX f F ψ))

/-- At fixed earlier bank outcomes, decoding does not change the
Gram of any later branch. This is where the polynomial code-range
certificate is used; trace normalization itself does not imply it. -/
theorem decodedCompiledDit_sum_dot (sX sZ tX tZ s : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ bFinal : W) (u : Banks) (f : Cut I) (hf : f.visits = tX.visits)
    (N : KrausFamily (Ports f p) (Ports f p)) (hN : N.IsTP)
    (v w : R × Dit → ℂ) :
    let T := decodedCompiledDit sX sZ tX tZ s α ha h₀ e₁ e₂ l₁ l₂ K
      j k hjk i₁ i₂ bX bZ aX aZ bFinal u
    let ψ := fun a => bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
      j k hjk bX bZ a (i₁, i₂)) u
    (∑ i : N.Index, ∑ b : Banks, ∑ x : Env,
      star (T b x f (sumPort f (N.op i)) v) ⬝ᵥ T b x f (sumPort f (N.op i)) w) =
      star (ψ v) ⬝ᵥ ψ w := by
  intro T ψ
  let c := polynomialFourierWeights p α ha h₀
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  let V := fun (i : N.Index) b x a =>
    finishCompiled tZ s C D (d / 2) 1 c aZ bFinal b x
      (replacedDitRun tX C d aX f (sumPort f (N.op i)) (ψ a))
  calc
    _ = ∑ i : N.Index, ∑ b : Banks, ∑ x : Env, star (V i b x v) ⬝ᵥ V i b x w := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      obtain ⟨A, hA⟩ := native_compiledDit_referenceOnly (R := R) sX sZ tX tZ s α ha h₀ hm hd
        e₁ e₂ l₁ l₂ K j k hjk i₁ i₂ bX bZ aX aZ bFinal u b x f hf
        (sumPort f (N.op i)) (sumPort_supported f (N.op i))
      change ∀ a, V i b x a = polynomialJointKet α h₀ d (referenceAction A a) at hA
      change star (decodeOnData α h₀ d (V i b x v)) ⬝ᵥ
        decodeOnData α h₀ d (V i b x w) = _
      rw [hA, hA]
      exact decodeOnData_joint_dot α ha h₀ (by omega) _ _
    _ = _ := compiledReplacement_sum_dot tX tZ s C D d (d / 2) 1 c aX aZ bFinal f N hN (ψ v) (ψ w)

/-- The fine index keeps the two native sources (inside the prefix),
the old banks, the local fault Kraus outcome, the new banks, and the
final compiled dit bank independently and exactly once. -/
noncomputable abbrev nativeCompiledDitBranch (sX sZ tX tZ s : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (bX bZ aX aZ bFinal : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (N : KrausFamily (Ports f p) (Ports f p))
    (i : (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × Env) (ψ : R × Dit → ℂ) : R × Dit → ℂ :=
  let (t, u, n, b, x) := i
  decodedCompiledDit sX sZ tX tZ s α ha h₀ e₁ e₂ l₁ l₂ K j k hjk t.1 t.2
    bX bZ aX aZ bFinal u b x f (sumPort f (N.op n)) ψ

/-- The fully enumerated native instrument is trace preserving after
decoding. Conditional report effects need not be independent. -/
theorem nativeCompiledDit_sum_dot (sX sZ tX tZ s : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ bFinal : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tX.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP) (v w : R × Dit → ℂ) :
    let T := physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk
    let B := nativeCompiledDitBranch (R := R) sX sZ tX tZ s α ha h₀ e₁ e₂ l₁ l₂
      K bX bZ aX aZ bFinal j k hjk f N
    (∑ i : T.Index × Banks × N.Index × Banks × Env, star (B i v) ⬝ᵥ B i w) =
      star v ⬝ᵥ w := by
  intro T B
  let enc := polynomialJointKet (R := R) α h₀ d
  let g (i : T.Index × Banks × N.Index × Banks × Env) := star (B i v) ⬝ᵥ B i w
  change (∑ i, g i) = _
  calc
    _ = ∑ t : T.Index, ∑ u : Banks, ∑ n : N.Index, ∑ b : Banks, ∑ x : Env,
        g (t, u, n, b, x) := by
      rw [Fintype.sum_prod_type g]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_prod_type (fun i : Banks × N.Index × Banks × Env => g (t, i))]
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.sum_prod_type (fun i : N.Index × Banks × Env => g (t, u, i))]
      apply Finset.sum_congr rfl
      intro n _
      exact Fintype.sum_prod_type (fun i : Banks × Env => g (t, u, n, i))
    _ = ∑ t : T.Index, star (T.op t *ᵥ enc v) ⬝ᵥ (T.op t *ᵥ enc w) := by
      apply Finset.sum_congr rfl
      intro t _
      have hp (a : R × Dit → ℂ) :
          T.op t *ᵥ enc a =
            polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ a (t.1, t.2) :=
        physicalPrefix_polynomial sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk a t.1 t.2
      refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (bankKet_sum_dot _ _)
      rw [hp v, hp w]
      exact decodedCompiledDit_sum_dot sX sZ tX tZ s α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k hjk
        t.1 t.2 bX bZ aX aZ bFinal u f hf N hN v w
    _ = star (enc v) ⬝ᵥ enc w :=
      kraus_sum_dot T (physicalPrefix_isTP sX sZ α ha h₀ e₁ e₂ l₁ l₂ hK bX bZ j k hjk) _ _
    _ = _ := polynomialJoint_dot α ha h₀ (by omega) _ _

/-- Keeping an arbitrary function of the actual fine record gives a
reference instrument that is complete when outcomes are ignored. -/
theorem nativeCompiledDit_referenceTP {G : Type} [DecidableEq G]
    (sX sZ tX tZ s : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ bFinal : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tX.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP)
    (report : (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × Env → G) :
    let E := (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × Env
    let B := nativeCompiledDitBranch (R := R) sX sZ tX tZ s α ha h₀ e₁ e₂ l₁ l₂ K
      bX bZ aX aZ bFinal j k hjk f N
    ∃ A : E → Matrix R R ℂ, (⟨E, A⟩ : KrausFamily R R).IsTP ∧ ∀ g : G,
      reportedColumns B report g = reportedReference A report g := by
  intro E B
  have hs (i : E) : ∃ A : Matrix R R ℂ, ∀ ψ, B i ψ = referenceTensor A *ᵥ ψ := by
    rcases i with ⟨t, u, n, b, x⟩
    obtain ⟨A, hA⟩ := native_compiledDit_referenceOnly (R := R) sX sZ tX tZ s α ha h₀ hm hd
      e₁ e₂ l₁ l₂ K j k hjk t.1 t.2 bX bZ aX aZ bFinal u b x f hf
      (sumPort f (N.op n)) (sumPort_supported f (N.op n))
    refine ⟨A, fun ψ => ?_⟩
    change decodedCompiledDit sX sZ tX tZ s α ha h₀ e₁ e₂ l₁ l₂ K j k hjk t.1 t.2
      bX bZ aX aZ bFinal u b x f (sumPort f (N.op n)) ψ = _
    dsimp only [decodedCompiledDit]
    rw [hA ψ, referenceTensor_mulVec]
    funext ⟨r, l⟩
    exact congrFun (decodeLabel_polynomialJointKet α ha h₀ (by omega) (referenceAction A ψ) r) l
  choose A hA using hs
  refine ⟨A, ?_, fun g => reportedColumns_eq_reference B A hA report g⟩
  apply reference_isTP_of_joint_dot (0 : Dit)
  intro v w
  have h := nativeCompiledDit_sum_dot sX sZ tX tZ s α ha h₀ hm hd e₁ e₂ l₁ l₂ hK
    bX bZ aX aZ bFinal j k hjk f hf hN v w
  change (∑ i, star (B i v) ⬝ᵥ B i w) = star v ⬝ᵥ w at h
  simpa only [hA] using h

/-- After discarding the complete record, all logical entries are
preserved, including those of a joint non-diagonal input. -/
theorem nativeCompiledDit_logicalEntry (sX sZ tX tZ s : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ bFinal : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tX.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP) (ρ : Matrix (R × Dit) (R × Dit) ℂ) (a b : Dit) :
    let B := nativeCompiledDitBranch (R := R) sX sZ tX tZ s α ha h₀ e₁ e₂ l₁ l₂ K
      bX bZ aX aZ bFinal j k hjk f N
    (∑ r : R, (reportedColumns B (fun _ => ()) ()).map ρ (r, a) (r, b)) =
      ∑ r : R, ρ (r, a) (r, b) := by
  intro B
  obtain ⟨A, hA, hg⟩ := nativeCompiledDit_referenceTP (R := R) sX sZ tX tZ s α ha h₀ hm hd
    e₁ e₂ l₁ l₂ hK bX bZ aX aZ bFinal j k hjk f hf hN (fun _ => ())
  rw [show reportedColumns B (fun _ => ()) () = reportedReference A (fun _ => ()) () from hg ()]
  exact unobservedReference_logicalEntry A hA ρ a b

end Native

end FTQCLean.AharonovBenOr.FactoryCompiledDitTail

/-!
## Located output of a noisy appended dit half

Here the preceding dit and phase halves are clean. A fault in the appended
circuit can leave a physical error even when the earlier reports are clean.
The conclusion retains the error sector instead of applying an ideal decoder.
-/

namespace FTQCLean.AharonovBenOr.FactoryNoisyCompiledDitTail

open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault RecoveryFaultSets
open RecoveryFaultLocations CompiledRecoveryAttachment
open FactoryActiveExtraction FactoryCompiledDitTail FactoryTerminalWeylBudget
open FactoryPhaseSUMCompleteness FactoryDecodedTailCompleteness RecoveryResourceBoundary
open FTQCLean.RecordedKraus FTQCLean.CircuitGram
open QuantumCircuit AddressedFaultSupport FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => Word I p
local notation "In" => Input I p
local notation "Out" => Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ

/-- On an output with its physical bank sliced off, the amplitudes of different
data Weyls can still interfere. The reference is not sliced. -/
noncomputable def dataSector (D : Finset I) (v : Joint) : Submodule ℂ Joint :=
  Submodule.span ℂ {w | ∃ a z : W,
    wordSupport a ⊆ D ∧ wordSupport z ⊆ D ∧ w = dataWeyl a z v}

omit [DecidableEq I] in
theorem dataWeyl_mem_dataSector (D : Finset I) (v : Joint) (a z : W)
    (ha : wordSupport a ⊆ D) (hz : wordSupport z ⊆ D) :
    dataWeyl a z v ∈ dataSector D v :=
  Submodule.subset_span ⟨a, z, ha, hz, rfl⟩

theorem ditBank_mem_dataSector (D : Finset I) (v : Joint) (u : Env)
    (w : R × Out → ℂ) (hw : w ∈ weylSetSpan D v) :
    ditBank u w ∈ dataSector D v := by
  change w ∈ (dataSector D v).comap (ditBank u)
  refine (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨a, z, ha, hz, η, rfl⟩
  change ditBank u (dataSpectator (dataWeyl a z v) η) ∈ dataSector D v
  rw [ditBank_dataSpectator]
  exact (dataSector D v).smul_mem _ (dataWeyl_mem_dataSector D v a z ha hz)

/-- The supplied-target block evaluates the actual chronological matrices.
No data-dependent promise is used in defining this linear map. -/
noncomputable def historyDit {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) (b : W) :
    Joint →ₗ[ℂ] (R × Out → ℂ) :=
  runHalfInput C b (evalHistory H.steps) (evalHistory T.steps)

theorem historyDit_mem_weylSetSpan {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits) (b : W)
    (hH : H.coordinates.card ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C) :
    historyDit H T b v ∈ weylSetSpan (H.coordinates ∪ T.coordinates) v := by
  have hBudget : phaseBudget H.coordinates (0 : W) ≤ q := by
    simpa [phaseBudget, wordSupport] using hH
  have he := runHalfInput_weyl C 0 0 b (evalHistory H.steps) (evalHistory T.steps) v hv
  simp only [dataWeyl_zero] at he
  unfold historyDit
  rw [he]
  have h := extraction_tail_recovered_coherent H T 0 b hBudget hC
    (fun y => v (y.1, y.2.val))
  simpa only [extendCode_restrict C v hv] using h

/-- The prior clean two halves with both actual physical banks kept.
The fault in the appended half is not charged to this prefix. -/
noncomputable def cleanPrefixBank (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (u : Banks) :
    Joint →ₗ[ℂ] Joint :=
  (phaseBank sZ D qZ c bZ u).comp (ditRun p sX C qX bX)

theorem cleanPrefixBank_shift_eq (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ e : W) (u : Banks) (he : hammingNorm e ≤ qX)
    (hC : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    cleanPrefixBank sX sZ C D qX qZ c bX bZ u (dataWeyl e 0 v) =
      (idealSpectator C qX e bX u.1 * idealSpectator D qZ 0 bZ u.2) • v := by
  have hX := ditRun_weyl p sX C qX e 0 bX he hC v hv
  let ηX := idealSpectator C qX e bX
  let ηZ := idealSpectator D qZ 0 bZ
  have hX' : ditRun p sX C qX bX (dataWeyl e 0 v) = dataSpectator v ηX := by
    simpa only [dataWeyl_zero] using hX
  have hZ := phaseRun_weyl p sZ D qZ c 0 0 bZ (by simp [hammingNorm]) hD
    (attachEarlier v ηX) (attachEarlier_rotated_support p D c v ηX hvF)
  have hshift : weightedFourierPhaseShift p c 0 = 0 := by
    funext i
    simp [weightedFourierPhaseShift]
  simp only [dataWeyl_zero, hshift, dotProduct_zero, AddChar.map_zero_eq_one, one_smul] at hZ
  change bankSlice u (phaseRun p sZ D qZ c bZ (keepEarlierPorts (ditRun p sX C qX bX
    (dataWeyl e 0 v)))) = _
  have hkeep : keepEarlierPorts (dataSpectator v ηX) = attachEarlier v ηX := by
    simpa only [dataWeyl_zero] using keepEarlierPorts_dataWeyl 0 0 v ηX
  rw [hX', hkeep, hZ, bothSpectators_product]
  change bankKet (bothSpectators v (fun u => ηX u.1 * ηZ u.2)) u = _
  rw [bankKet_both]

theorem cleanPrefixBank_eq (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (u : Banks)
    (hC : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hD : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    cleanPrefixBank sX sZ C D qX qZ c bX bZ u v =
      (idealSpectator C qX 0 bX u.1 * idealSpectator D qZ 0 bZ u.2) • v := by
  simpa only [dataWeyl_zero] using
    cleanPrefixBank_shift_eq sX sZ C D qX qZ c bX bZ 0 u
      (by simp) hC hD v hv hvF

/-- The physical branch of the clean prefix followed by the noisy appended
dit half. The output retains the complete final bank before slicing. -/
noncomputable def appendedHistory {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) : Joint →ₗ[ℂ] (R × Out → ℂ) :=
  (historyDit H T b).comp (cleanPrefixBank sX sZ C D qX qZ c bX bZ u)

/-- A fault in the appended half may alter its bank, but cannot force the
data outside the located Weyl sector. In a single-fault rectangle the
caller charges this branch instead of the earlier active SUM fault. -/
theorem appendedHistory_mem_weylSetSpan {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks)
    (hH : H.coordinates.card ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    appendedHistory H T sX sZ D qX qZ c bX bZ b u v ∈
      weylSetSpan (H.coordinates ∪ T.coordinates) v := by
  simp only [appendedHistory, LinearMap.comp_apply,
    cleanPrefixBank_eq sX sZ C D qX qZ c bX bZ u hX hZ v hv hvF, map_smul]
  exact (weylSetSpan _ v).smul_mem _ (historyDit_mem_weylSetSpan H T b hH hC v hv)

/-- No raw transcript is assumed correct: this projects the actual bank,
not the bank predicted by the fault-free circuit. -/
theorem appendedHistory_bank_mem_dataSector {C : LinearCode Dit I} {s : Schedule I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)}
    (H : ExtractionHistory s p) (T : TailHistory C q s.order waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (w : Env)
    (hH : H.coordinates.card ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    ditBank w (appendedHistory H T sX sZ D qX qZ c bX bZ b u v) ∈
      dataSector (H.coordinates ∪ T.coordinates) v :=
  ditBank_mem_dataSector _ v w _
    (appendedHistory_mem_weylSetSpan H T sX sZ D qX qZ c bX bZ b u
      hH hC hX hZ v hv hvF)

/-- Attaching a prepared reserve is an input isometry. It restricts
columns, not rows, of each actual terminal operator. -/
noncomputable def reserveColumns (b : W) (T : KrausFamily Out Out) : KrausFamily In Out :=
  ⟨T.Index, fun t => (T.op t).submatrix id (attachTail b)⟩

theorem reserveColumns_isTP (b : W) (T : KrausFamily Out Out) (hT : T.IsTP) :
    (reserveColumns b T).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  have h : (reserveColumns b T).effect = T.effect.submatrix (attachTail b) (attachTail b) := by
    have hterm (t : T.Index) :
        ((T.op t).submatrix id (attachTail b))ᴴ * (T.op t).submatrix id (attachTail b) =
          ((T.op t)ᴴ * T.op t).submatrix (attachTail b) (attachTail b) := by
      rw [Matrix.conjTranspose_submatrix]
      exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl Out) _
    ext i j
    simp only [KrausFamily.effect, reserveColumns, Matrix.sum_apply, hterm,
      Matrix.submatrix_apply]
    rfl
  rw [h, KrausFamily.isTP_iff_effect_eq_one.mp hT]
  ext i j
  simp [Matrix.one_apply, (attachTail_injective p b).eq_iff]

section Gram

variable [Fintype R]

/-- Terminal alternatives may depend on the earlier extraction alternative.
No independence between the two families is needed. Each conditional
family must itself be complete. -/
theorem runHalfInput_conditional_sum_dot (C : LinearCode Dit I) (b : W)
    (A : KrausFamily In In) (hA : A.IsTP)
    (T : A.Index → KrausFamily Out Out) (hT : ∀ a, (T a).IsTP) (v w : Joint) :
    let B := fun a (t : (T a).Index) => runHalfInput C b (A.op a) ((T a).op t)
    (∑ a : A.Index, ∑ t : (T a).Index, star (B a t v) ⬝ᵥ B a t w) = star v ⬝ᵥ w := by
  intro B
  let l (u : Joint) (r : R) : In → ℂ := fun z => loadTargets u (uniformBank C) (r, z)
  let k (a : A.Index) (t : (T a).Index) (r : R) (y : Out) :=
    star (B a t v (r, y)) * B a t w (r, y)
  change (∑ a : A.Index, ∑ t : (T a).Index, ∑ z : R × Out, k a t z.1 z.2) = _
  have hproduct (a : A.Index) (t : (T a).Index) :
      (∑ z : R × Out, k a t z.1 z.2) = ∑ r : R, ∑ y : Out, k a t r y :=
    Fintype.sum_prod_type (fun z : R × Out => k a t z.1 z.2)
  have hrow (a : A.Index) (r : R) :
      (∑ t : (T a).Index, ∑ y : Out, k a t r y) =
        star (A.op a *ᵥ l v r) ⬝ᵥ (A.op a *ᵥ l w r) := by
    let S := reserveColumns b (T a)
    have hentry (u : Joint) (t : (T a).Index) (y : Out) :
        B a t u (r, y) = (S.op t *ᵥ (A.op a *ᵥ l u r)) y := by
      change B a t u (r, y) = (((T a).op t).submatrix id (attachTail b) *ᵥ
        (A.op a *ᵥ l u r)) y
      rw [Matrix.mulVec_mulVec]
      exact runHalfInput_matrix C b (A.op a) ((T a).op t) u r y
    simp only [k, hentry]
    change (∑ t : S.Index, star (S.op t *ᵥ (A.op a *ᵥ l v r)) ⬝ᵥ
      (S.op t *ᵥ (A.op a *ᵥ l w r))) = _
    exact kraus_sum_dot S (reserveColumns_isTP b (T a) (hT a)) _ _
  calc
    _ = ∑ a : A.Index, ∑ r : R, ∑ t : (T a).Index, ∑ y : Out, k a t r y := by
      simp only [hproduct]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ r : R, ∑ x : W, star (v (r, x)) * w (r, x) := by
      simp_rw [hrow]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r _ =>
        (kraus_sum_dot A hA (l v r) (l w r)).trans (loadTargets_dot p C v w r))
    _ = _ := (Fintype.sum_prod_type (fun z : R × W => star (v z) * w z)).symm

/-- Independently of the sector bound, keeping every bank alternative gives
a complete mixed Gram instrument for the clean prefix and both sets of
physical Kraus alternatives. An earlier bank can select the actual
channel, but that channel must be complete at that bank. -/
theorem appendedBanks_conditional_sum_dot (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ b : W)
    (A : Banks → KrausFamily In In) (hA : ∀ u, (A u).IsTP)
    (T : ∀ u, (A u).Index → KrausFamily Out Out) (hT : ∀ u a, (T u a).IsTP)
    (v w : Joint) :
    let B := fun (u : Banks) (a : (A u).Index) (t : (T u a).Index) (z : Env) (v₀ : Joint) =>
      ditBank z (runHalfInput C b ((A u).op a) ((T u a).op t)
        (cleanPrefixBank sX sZ C D qX qZ c bX bZ u v₀))
    (∑ u : Banks, ∑ a : (A u).Index, ∑ t : (T u a).Index, ∑ z : Env,
      star (B u a t z v) ⬝ᵥ B u a t z w) = star v ⬝ᵥ w := by
  intro B
  let P := fun u : Banks => cleanPrefixBank (R := R) sX sZ C D qX qZ c bX bZ u
  calc
    _ = ∑ u : Banks, star (P u v) ⬝ᵥ P u w := by
      apply Finset.sum_congr rfl
      intro u _
      change (∑ a : (A u).Index, ∑ t : (T u a).Index, ∑ z : Env,
        star (ditBank z (runHalfInput C b ((A u).op a) ((T u a).op t) (P u v))) ⬝ᵥ
          ditBank z (runHalfInput C b ((A u).op a) ((T u a).op t) (P u w))) = _
      simp_rw [ditBank_sum_dot]
      exact runHalfInput_conditional_sum_dot C b (A u) (hA u) (T u) (hT u) (P u v) (P u w)
    _ = star (ditRun p sX C qX bX v) ⬝ᵥ ditRun p sX C qX bX w :=
      FactoryDitSUMCompleteness.phaseBank_sum_dot sZ D qZ c bZ _ _
    _ = _ := ditRun_dot p sX C qX bX v w

end Gram

/-- Evaluation certificates tie the complete families to the specified
chronological extraction and correction schedules. Indices are unchanged
by this certification, including the conditioning on earlier banks. -/
structure AppendedHistories (s : Schedule I) (C : LinearCode Dit I) (q : ℕ)
    (waits : List (PrivateReports.Site I p)) where
  extraction : Banks → KrausFamily In In
  terminal : ∀ u, (extraction u).Index → KrausFamily Out Out
  extractHistory : ∀ u, (extraction u).Index → ExtractionHistory s p
  terminalHistory : ∀ u (a : (extraction u).Index), (terminal u a).Index →
    TailHistory C q s.order waits
  extract_eval : ∀ u a, (extraction u).op a = evalHistory (extractHistory u a).steps
  terminal_eval : ∀ u a t, (terminal u a).op t = evalHistory (terminalHistory u a t).steps
  extract_tp : ∀ u, (extraction u).IsTP
  terminal_tp : ∀ u a, (terminal u a).IsTP

/-- Full bank slice of a certified instrument; no comparison with an
idealized transcript occurs in the index. -/
noncomputable def AppendedHistories.branch {s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)} (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (a : (L.extraction u).Index)
    (t : (L.terminal u a).Index) (z : Env) : Joint →ₗ[ℂ] Joint :=
  (ditBank z).comp
    ((runHalfInput C b ((L.extraction u).op a) ((L.terminal u a).op t)).comp
      (cleanPrefixBank sX sZ C D qX qZ c bX bZ u))

theorem AppendedHistories.branch_certified {s : Schedule I} {C : LinearCode Dit I} {q : ℕ}
    {waits : List (PrivateReports.Site I p)} (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (a : (L.extraction u).Index)
    (t : (L.terminal u a).Index) (z : Env) (v : Joint) :
    L.branch sX sZ D qX qZ c bX bZ b u a t z v =
      ditBank z (appendedHistory (L.extractHistory u a) (L.terminalHistory u a t)
        sX sZ D qX qZ c bX bZ b u v) := by
  simp only [branch, LinearMap.comp_apply, L.extract_eval, L.terminal_eval,
    appendedHistory, historyDit]

theorem AppendedHistories.sum_dot [Fintype R] {s : Schedule I}
    {C : LinearCode Dit I} {q : ℕ} {waits : List (PrivateReports.Site I p)}
    (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (v w : Joint) :
    let B := L.branch sX sZ D qX qZ c bX bZ b
    (∑ u : Banks, ∑ a : (L.extraction u).Index, ∑ t : (L.terminal u a).Index, ∑ z : Env,
      star (B u a t z v) ⬝ᵥ B u a t z w) = star v ⬝ᵥ w :=
  appendedBanks_conditional_sum_dot sX sZ C D qX qZ c bX bZ b
    L.extraction L.extract_tp L.terminal L.terminal_tp v w

/-- Every branch of the same complete instrument lands in its own
located sector. Extracting a common location budget across stages is a
separate obligation; no two individually charged faults are combined. -/
theorem AppendedHistories.branch_mem_dataSector {s : Schedule I}
    {C : LinearCode Dit I} {q : ℕ} {waits : List (PrivateReports.Site I p)}
    (L : AppendedHistories s C q waits)
    (sX sZ : Schedule I) (D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ)
    (bX bZ b : W) (u : Banks) (a : (L.extraction u).Index)
    (t : (L.terminal u a).Index) (z : Env)
    (hH : (L.extractHistory u a).coordinates.card ≤ q)
    (hC : ((2 * q + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hX : ((2 * qX + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set W))
    (hZ : ((2 * qZ + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (D : Set W))
    (v : Joint) (hv : ∀ y, v y ≠ 0 → y.2 ∈ C)
    (hvF : ∀ y, wordAction (weightedFourierCircuit p c).op v y ≠ 0 → y.2 ∈ D) :
    L.branch sX sZ D qX qZ c bX bZ b u a t z v ∈
      dataSector
        ((L.extractHistory u a).coordinates ∪ (L.terminalHistory u a t).coordinates) v := by
  rw [L.branch_certified]
  exact appendedHistory_bank_mem_dataSector (L.extractHistory u a) (L.terminalHistory u a t)
    sX sZ D qX qZ c bX bZ b u z hH hC hX hZ v hv hvF

end FTQCLean.AharonovBenOr.FactoryNoisyCompiledDitTail
