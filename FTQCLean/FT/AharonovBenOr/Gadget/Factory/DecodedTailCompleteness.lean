/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TargetPairCompleteness

/-!
# Completeness of the fresh ideal correction on the physical wait output

The fresh recovery words are genuine measurement alternatives. The label
adjoint is used only after proving that each retained branch is encoded.
-/

open Matrix Finset
open scoped Matrix Kronecker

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
