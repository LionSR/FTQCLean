/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ExtractionFaults
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.Completeness

/-!
# Completeness at a replaced SUM gate

Trace preservation when one SUM gate of the phase extraction or of the dit extraction is replaced.
-/

open Matrix Finset
open scoped Matrix

/-!
## Completeness at a replaced extraction SUM

The local Kraus alternatives act at the two original extraction ports.
Target and reserve birth are isometric, while separate measured words
are summed at the Gram level, not added as amplitudes.
-/

namespace FTQCLean.AharonovBenOr.FactoryPhaseSUMCompleteness

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations RecoveryFaultSets
open CompiledRecoveryAttachment RecoveryResourceBoundary
open FactoryActiveExtraction FactoryActivePhaseExtraction FactoryDecodedTailCompleteness
open FactoryTargetPairCompleteness FactoryTerminalWeylBudget
open QuantumCircuit AddressedFaultSupport
open FTQCLean.CircuitGram FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Wire" => RepeatedExtraction.Site I I
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Physical" => (R × Env) × Out
local notation "Joint" => R × W → ℂ

/-- The basis of the two ports is indexed by the actual data and
resident report locations of this cut. -/
abbrev Ports (f : Cut I) (p : ℕ) := (↑f.ports : Type) → ZMod p

private def inclusion (f : Cut I) : (↑f.ports : Type) ↪ Wire :=
  ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype I] in
private theorem inclusion_image (f : Cut I) :
    Finset.univ.map (inclusion f) = f.ports := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, h⟩ => h ▸ j.property, fun h => ⟨⟨i, h⟩, rfl⟩⟩

/-- A replacement gate is placed on the named sites with identity on
all remaining extraction wires. -/
noncomputable def sumPort (f : Cut I) : Matrix (Ports f p) (Ports f p) ℂ →+* Matrix In In ℂ :=
  (ManyBody.placeAlongHom (X := fun _ : Wire => Dit) (inclusion f)).toRingHom

/-- The placed matrix sees exactly the two local basis values and
is diagonal on every other physical wire. -/
theorem sumPort_apply (f : Cut I) (A : Matrix (Ports f p) (Ports f p) ℂ) (x y : In) :
    sumPort f A x y =
      if ∀ s, s ∉ f.ports → x s = y s then A (fun s => x s.val) (fun s => y s.val) else 0 := by
  change ManyBody.placeAlong (X := fun _ : Wire => Dit) (inclusion f) A x y = _
  rw [ManyBody.placeAlong_apply]
  apply if_congr _ rfl rfl
  constructor
  · intro h s hs
    exact h s (fun u he => hs (he ▸ u.property))
  · intro h s hs
    exact h s (fun hm => hs ⟨s, hm⟩ rfl)

theorem sumPort_supported (f : Cut I) (A : Matrix (Ports f p) (Ports f p) ℂ) :
    sumPort f A ∈ ManyBody.supportedOperators (fun _ : Wire => Dit) f.ports := by
  have h := ManyBody.placeAlong_mem_supportedOperators (X := fun _ : Wire => Dit) (inclusion f) A
  rw [inclusion_image f] at h
  exact h

/-- Placement preserves trace normalization without introducing any
extra Kraus labels. -/
theorem sumPort_isTP (f : Cut I) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP) : (placeFamily (sumPort f) N).IsTP :=
  placeFamily_isTP _ (fun A =>
    ManyBody.placeAlong_conjTranspose (X := fun _ : Wire => Dit) (inclusion f) A) hN

noncomputable local instance localCodeFintype (C : LinearCode Dit I) : Fintype C :=
  Fintype.ofFinite C

/-- The loaded code-bank amplitude agrees with the codeword-indexed
sum for every extraction matrix, without factoring it through an ideal circuit. -/
theorem runHalfInput_matrix (C : LinearCode Dit I) (b : W) (A : Matrix In In ℂ)
    (T : Matrix Out Out ℂ) (v : Joint) (r : R) (y : Out) :
    runHalfInput C b A T v (r, y) =
      ((T.submatrix id (attachTail b) * A) *ᵥ
        (fun z : In => loadTargets v (uniformBank C) (r, z))) y := by
  classical
  let M := T.submatrix id (attachTail b) * A
  let rawBasis : In ≃ W × JointExtractionFault.Raw I p := RepeatedExtraction.wordBasis
  symm
  change (∑ w : In, M y w * loadTargets v (uniformBank C) (r, w)) = _
  rw [← Equiv.sum_comp rawBasis.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let S := Finset.univ.filter (fun t : JointExtractionFault.Raw I p => ∀ j, t j ∈ C)
  have hS (t : JointExtractionFault.Raw I p) : t ∈ S ↔ ∀ j, t j ∈ C := by simp [S]
  let f (t : JointExtractionFault.Raw I p) :=
    M y (rawBasis.symm (x, t)) * (targetAmplitude C * v (r, x))
  have hterm (t : JointExtractionFault.Raw I p) :
      M y (rawBasis.symm (x, t)) * loadTargets v (uniformBank C) (r, rawBasis.symm (x, t)) =
        if t ∈ S then f t else 0 := by
    change _ * (v (r, (rawBasis (rawBasis.symm (x, t))).1) *
      uniformBank C (rawBasis (rawBasis.symm (x, t))).2) = _
    rw [Equiv.apply_symm_apply, uniformBank_apply]
    by_cases h : ∀ j, t j ∈ C <;> simp [h, hS, f, mul_comm]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hfilter : Finset.univ.filter (· ∈ S) = S := by ext t; simp
  rw [hfilter, Finset.sum_subtype S hS]
  exact Equiv.sum_comp
    ({ toFun := fun t : {t : JointExtractionFault.Raw I p // ∀ j, t j ∈ C} =>
         fun j => ⟨t.val j, t.property j⟩
       invFun := fun t : I → C => ⟨fun j => (t j).val, fun j => (t j).property⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } : {t : JointExtractionFault.Raw I p // ∀ j, t j ∈ C} ≃ (I → C))
    (fun t : I → C => f (fun j => (t j).val))

private theorem tailColumn_gram (s : Schedule I) (C : LinearCode Dit I) (q : ℕ) (b : W) :
    let T := (eval (tailGates C q s.order)).submatrix id (attachTail b)
    Tᴴ * T = 1 := by
  let A : Matrix Out Out ℂ := eval (tailGates C q s.order)
  have hA : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary (tailGates C q s.order))
  change (A.submatrix id (attachTail b))ᴴ * A.submatrix id (attachTail b) = 1
  rw [Matrix.conjTranspose_submatrix]
  change Aᴴ.submatrix (attachTail b) (Equiv.refl Out) *
    A.submatrix (Equiv.refl Out) (attachTail b) = 1
  rw [Matrix.submatrix_mul_equiv, hA]
  ext i j
  simp [Matrix.one_apply, (attachTail_injective p b).eq_iff]

section Gram

variable [Fintype R]

/-- Complete extraction alternatives followed by the actual reserve
birth and private correction preserve every pair of input columns. -/
theorem runHalfInput_sum_dot (s : Schedule I) (C : LinearCode Dit I) (q : ℕ)
    (b : W) (A : KrausFamily In In) (hA : A.IsTP) (v w : Joint) :
    let B := fun i : A.Index => runHalfInput C b (A.op i) (eval (tailGates C q s.order))
    (∑ i : A.Index, star (B i v) ⬝ᵥ B i w) = star v ⬝ᵥ w := by
  intro B
  let T : Matrix Out In ℂ := (eval (tailGates C q s.order)).submatrix id (attachTail b)
  let a (r : R) : In → ℂ := fun z => loadTargets v (uniformBank C) (r, z)
  let a' (r : R) : In → ℂ := fun z => loadTargets w (uniformBank C) (r, z)
  let g (i : A.Index) (r : R) (y : Out) :=
    star (B i v (r, y)) * B i w (r, y)
  change (∑ i : A.Index, ∑ z : R × Out, g i z.1 z.2) = _
  calc
    _ = ∑ r : R, ∑ i : A.Index, ∑ y : Out, g i r y := by
      simp only [Fintype.sum_prod_type (fun z : R × Out => g _ z.1 z.2)]
      exact Finset.sum_comm
    _ = ∑ r : R, ∑ x : W, star (v (r, x)) * w (r, x) := by
      apply Finset.sum_congr rfl
      intro r _
      have hentry (v₀ : Joint) (i : A.Index) (y : Out) :
          B i v₀ (r, y) =
            (T *ᵥ (A.op i *ᵥ (fun z : In => loadTargets v₀ (uniformBank C) (r, z)))) y := by
        rw [Matrix.mulVec_mulVec]
        exact runHalfInput_matrix C b (A.op i) (eval (tailGates C q s.order)) v₀ r y
      have hrow (i : A.Index) :
          (∑ y : Out, g i r y) = star (A.op i *ᵥ a r) ⬝ᵥ (A.op i *ᵥ a' r) := by
        simpa only [g, hentry, dotProduct, Pi.star_apply] using
          dot_isometry_mulVec (tailColumn_gram s C q b) (A.op i *ᵥ a r) (A.op i *ᵥ a' r)
      simp_rw [hrow]
      exact (kraus_sum_dot A hA (a r) (a' r)).trans (loadTargets_dot p C v w r)
    _ = _ := (Fintype.sum_prod_type (fun z : R × W => star (v z) * w z)).symm

/-- Complete replacement at the original gate cut; pre and post
are exactly the addressed ideal subsequences. -/
theorem replacedDitRun_sum_dot (s : Schedule I) (C : LinearCode Dit I) (q : ℕ)
    (b : W) (f : Cut I) (N : KrausFamily (Ports f p) (Ports f p))
    (hN : N.IsTP) (v w : Joint) :
    let B := fun i : N.Index => replacedDitRun s C q b f (sumPort f (N.op i))
    (∑ i : N.Index, star (B i v) ⬝ᵥ B i w) = star v ⬝ᵥ w := by
  intro B
  let U : Matrix In In ℂ := eval (RepeatedExtraction.addressedExtraction f.pre)
  let V : Matrix In In ℂ := eval (RepeatedExtraction.addressedExtraction f.post)
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  have hV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  let A : KrausFamily In In := ⟨N.Index, fun i => V * sumPort f (N.op i)⟩
  have hA : A.IsTP := by
    have h : A.effect = (placeFamily (sumPort f) N).effect := by
      unfold KrausFamily.effect
      apply Finset.sum_congr rfl
      intro i _
      exact (gram_mul V _).trans (by rw [hV, Matrix.mul_one]; rfl)
    rw [KrausFamily.isTP_iff_effect_eq_one, h]
    exact KrausFamily.isTP_iff_effect_eq_one.mp (sumPort_isTP f hN)
  exact runHalfInput_sum_dot s C q b (afterMatrix A U) (afterMatrix_isTP hA hU) v w

/-- Summing all actual compiler bank outcomes and both final ideal
syndrome words counts each branch exactly once. -/
theorem finishRotated_sum_dot (C D : LinearCode Dit I) (c : I → Ditˣ) (v w : Physical → ℂ) :
    (∑ u : Banks, ∑ x : W, ∑ z : W,
      star (finishRotated C D c u x z v) ⬝ᵥ finishRotated C D c u x z w) =
      star v ⬝ᵥ w := by
  let U := (weightedFourierCircuit p c).adjoint
  have hU : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  change (∑ u : Banks, ∑ x : W, ∑ z : W,
    star (idealPhaseBranch c D z (idealDitBranch C x (bankKet (onData U.op v) u))) ⬝ᵥ
      idealPhaseBranch c D z (idealDitBranch C x (bankKet (onData U.op w) u))) = _
  simp_rw [idealPair_sum_dot]
  exact (bankKet_sum_dot (onData U.op v) (onData U.op w)).trans (onData_dot p U.op hU v w)

/-- The original replacement site, both compiler banks, and the final
ideal pair form a complete mixed-column instrument on arbitrary data
and arbitrary live reference, before decoding. -/
theorem phaseReplacementRound_sum_dot (sX sZ : Schedule I) (C D : LinearCode Dit I)
    (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W) (f : Cut I)
    (N : KrausFamily (Ports f p) (Ports f p)) (hN : N.IsTP) (v w : Joint) :
    let B := fun i : N.Index =>
      phaseReplacementRound sX sZ C D qX qZ c bX bZ f (sumPort f (N.op i))
    (∑ i : N.Index, ∑ u : Banks, ∑ x : W, ∑ z : W,
      star (B i u x z v) ⬝ᵥ B i u x z w) = star v ⬝ᵥ w := by
  intro B
  let U := weightedFourierCircuit p c
  have hU : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  let clean (w₀ : Joint) := keepEarlierPorts (ditRun p sX C qX bX w₀)
  let mid (w₀ : Joint) := wordAction U.op (clean w₀)
  let replace (i : N.Index) := replacedDitRun (R := R × Env) sZ D qZ bZ f (sumPort f (N.op i))
  change (∑ i : N.Index, ∑ u : Banks, ∑ x : W, ∑ z : W,
    star (finishRotated C D c u x z (replace i (mid v))) ⬝ᵥ
      finishRotated C D c u x z (replace i (mid w))) = _
  simp_rw [finishRotated_sum_dot]
  exact (replacedDitRun_sum_dot sZ D qZ bZ f N hN (mid v) (mid w)).trans
    ((wordAction_dot p U.op hU (clean v) (clean w)).trans
      ((keepEarlierPorts_dot p (ditRun p sX C qX bX v) (ditRun p sX C qX bX w)).trans
        (ditRun_dot p sX C qX bX v w)))

end Gram

section Native

open FactoryTargetPair FactoryInitialization FactoryTerminalPhysicalWait FactorySingleTargetBudget
open FTQCLean.RecordedKraus

variable [Fintype R] [DecidableEq R]

/-- At fixed earlier bank outcomes, decoding does not change the
Gram of any later branch. This is where the polynomial code-range
certificate is used; trace normalization itself does not imply it. -/
theorem decodedPhaseSUM_sum_dot (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ : W) (u : Banks) (f : Cut I) (hf : f.visits = tZ.visits)
    (N : KrausFamily (Ports f p) (Ports f p)) (hN : N.IsTP)
    (v w : R × Dit → ℂ) :
    let T := decodedPhaseSUM sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K
      j k hjk i₁ i₂ bX bZ aX aZ u
    let ψ := fun a => bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
      j k hjk bX bZ a (i₁, i₂)) u
    (∑ i : N.Index, ∑ b : Banks, ∑ x : W, ∑ z : W,
      star (T b x z f (sumPort f (N.op i)) v) ⬝ᵥ T b x z f (sumPort f (N.op i)) w) =
      star (ψ v) ⬝ᵥ ψ w := by
  intro T ψ
  let c := polynomialFourierWeights p α ha h₀
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  let V := fun (i : N.Index) b x z a =>
    phaseReplacementRound tX tZ C D d (d / 2) c aX aZ f (sumPort f (N.op i)) b x z (ψ a)
  calc
    _ = ∑ i : N.Index, ∑ b : Banks, ∑ x : W, ∑ z : W, star (V i b x z v) ⬝ᵥ V i b x z w := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro z _
      obtain ⟨A, hA⟩ := native_phaseReplacement_referenceOnly (R := R) sX sZ tX tZ α ha h₀ hm hd
        e₁ e₂ l₁ l₂ K j k hjk i₁ i₂ bX bZ aX aZ u b x z f hf
        (sumPort f (N.op i)) (sumPort_supported f (N.op i))
      change ∀ a, V i b x z a = polynomialJointKet α h₀ d (referenceAction A a) at hA
      change star (decodeOnData α h₀ d (V i b x z v)) ⬝ᵥ
        decodeOnData α h₀ d (V i b x z w) = _
      rw [hA, hA]
      exact decodeOnData_joint_dot α ha h₀ (by omega) _ _
    _ = _ := phaseReplacementRound_sum_dot tX tZ C D d (d / 2) c aX aZ f N hN (ψ v) (ψ w)

/-- The fine index keeps the two native sources (inside the prefix),
the old banks, the local fault Kraus outcome, the new banks, and the
last ideal syndrome words independently and exactly once. -/
noncomputable abbrev nativePhaseSUMBranch (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (bX bZ aX aZ : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (N : KrausFamily (Ports f p) (Ports f p))
    (i : (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × W × W) (ψ : R × Dit → ℂ) : R × Dit → ℂ :=
  let (t, u, n, b, x, z) := i
  decodedPhaseSUM sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K j k hjk t.1 t.2
    bX bZ aX aZ u b x z f (sumPort f (N.op n)) ψ

/-- The fully enumerated native instrument is trace preserving after
decoding. Conditional report effects need not be independent. -/
theorem nativePhaseSUM_sum_dot (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tZ.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP) (v w : R × Dit → ℂ) :
    let T := physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk
    let B := nativePhaseSUMBranch (R := R) sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂
      K bX bZ aX aZ j k hjk f N
    (∑ i : T.Index × Banks × N.Index × Banks × W × W, star (B i v) ⬝ᵥ B i w) =
      star v ⬝ᵥ w := by
  intro T B
  let enc := polynomialJointKet (R := R) α h₀ d
  let g (i : T.Index × Banks × N.Index × Banks × W × W) := star (B i v) ⬝ᵥ B i w
  change (∑ i, g i) = _
  calc
    _ = ∑ t : T.Index, ∑ u : Banks, ∑ n : N.Index, ∑ b : Banks, ∑ x : W, ∑ z : W,
        g (t, u, n, b, x, z) := by
      rw [Fintype.sum_prod_type g]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_prod_type (fun i : Banks × N.Index × Banks × W × W => g (t, i))]
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.sum_prod_type (fun i : N.Index × Banks × W × W => g (t, u, i))]
      apply Finset.sum_congr rfl
      intro n _
      rw [Fintype.sum_prod_type (fun i : Banks × W × W => g (t, u, n, i))]
      apply Finset.sum_congr rfl
      intro b _
      exact Fintype.sum_prod_type (fun i : W × W => g (t, u, n, b, i))
    _ = ∑ t : T.Index, star (T.op t *ᵥ enc v) ⬝ᵥ (T.op t *ᵥ enc w) := by
      apply Finset.sum_congr rfl
      intro t _
      have hp (a : R × Dit → ℂ) :
          T.op t *ᵥ enc a =
            polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ a (t.1, t.2) :=
        physicalPrefix_polynomial sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk a t.1 t.2
      refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (bankKet_sum_dot _ _)
      rw [hp v, hp w]
      exact decodedPhaseSUM_sum_dot sX sZ tX tZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k hjk
        t.1 t.2 bX bZ aX aZ u f hf N hN v w
    _ = star (enc v) ⬝ᵥ enc w :=
      kraus_sum_dot T (physicalPrefix_isTP sX sZ α ha h₀ e₁ e₂ l₁ l₂ hK bX bZ j k hjk) _ _
    _ = _ := polynomialJoint_dot α ha h₀ (by omega) _ _

/-- Keeping an arbitrary function of the actual fine record gives a
reference instrument that is complete when outcomes are ignored. -/
theorem nativePhaseSUM_referenceTP {G : Type} [DecidableEq G]
    (sX sZ tX tZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tZ.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP)
    (report : (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × W × W → G) :
    let E := (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × W × W
    let B := nativePhaseSUMBranch (R := R) sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K
      bX bZ aX aZ j k hjk f N
    ∃ A : E → Matrix R R ℂ, (⟨E, A⟩ : KrausFamily R R).IsTP ∧ ∀ g : G,
      reportedColumns B report g = reportedReference A report g := by
  intro E B
  have hs (i : E) : ∃ A : Matrix R R ℂ, ∀ ψ, B i ψ = referenceTensor A *ᵥ ψ := by
    rcases i with ⟨t, u, n, b, x, z⟩
    exact decodedPhaseSUM_referenceOnly sX sZ tX tZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k hjk
      t.1 t.2 bX bZ aX aZ u b x z f hf (sumPort f (N.op n)) (sumPort_supported f (N.op n))
  choose A hA using hs
  refine ⟨A, ?_, fun g => reportedColumns_eq_reference B A hA report g⟩
  apply reference_isTP_of_joint_dot (0 : Dit)
  intro v w
  have h := nativePhaseSUM_sum_dot sX sZ tX tZ α ha h₀ hm hd e₁ e₂ l₁ l₂ hK
    bX bZ aX aZ j k hjk f hf hN v w
  change (∑ i, star (B i v) ⬝ᵥ B i w) = star v ⬝ᵥ w at h
  simpa only [hA] using h

/-- After discarding the complete record, all logical entries are
preserved, including those of a joint non-diagonal input. -/
theorem nativePhaseSUM_logicalEntry (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tZ.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP) (ρ : Matrix (R × Dit) (R × Dit) ℂ) (a b : Dit) :
    let B := nativePhaseSUMBranch (R := R) sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K
      bX bZ aX aZ j k hjk f N
    (∑ r : R, (reportedColumns B (fun _ => ()) ()).map ρ (r, a) (r, b)) =
      ∑ r : R, ρ (r, a) (r, b) := by
  intro B
  obtain ⟨A, hA, hg⟩ := nativePhaseSUM_referenceTP (R := R) sX sZ tX tZ α ha h₀ hm hd
    e₁ e₂ l₁ l₂ hK bX bZ aX aZ j k hjk f hf hN (fun _ => ())
  rw [show reportedColumns B (fun _ => ()) () = reportedReference A (fun _ => ()) () from hg ()]
  exact unobservedReference_logicalEntry A hA ρ a b

end Native

end FTQCLean.AharonovBenOr.FactoryPhaseSUMCompleteness

/-!
## Completeness at the replaced dit extraction SUM

The instrument keeps both rounds of physical banks, the local fault
index, and the extra ideal dit syndrome. The final syndrome, in addition
to the compiled phase half, is needed before decoding.
-/

namespace FTQCLean.AharonovBenOr.FactoryDitSUMCompleteness

open JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations RecoveryFaultSets
open CompiledRecoveryAttachment RecoveryResourceBoundary
open FactoryActiveExtraction FactoryPhaseSUMCompleteness FactoryDecodedTailCompleteness
open FactoryTargetPairCompleteness FactoryTerminalWeylBudget
open QuantumCircuit AddressedFaultSupport
open FTQCLean.CircuitGram FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "Dit" => ZMod p
local notation "W" => JointExtractionFault.Word I p
local notation "In" => JointExtractionFault.Input I p
local notation "Out" => JointExtractionFault.Output I p
local notation "Env" => OtherPorts I p
local notation "Banks" => Env × Env
local notation "Joint" => R × W → ℂ

/-- The selected phase banks retain the entire output basis of the
compiled phase half, after carrying the earlier report bank through. -/
theorem phaseBank_sum_dot [Fintype R] (sZ : Schedule I) (D : LinearCode Dit I)
    (qZ : ℕ) (c : I → Ditˣ) (bZ : W) (v w : R × Out → ℂ) :
    (∑ u : Banks, star (phaseBank sZ D qZ c bZ u v) ⬝ᵥ phaseBank sZ D qZ c bZ u w) =
      star v ⬝ᵥ w := by
  let B (a : R × Out → ℂ) := phaseRun p sZ D qZ c bZ (keepEarlierPorts a)
  change (∑ u : Banks, star (bankKet (B v) u) ⬝ᵥ bankKet (B w) u) = _
  exact (bankKet_sum_dot (B v) (B w)).trans
    ((phaseRun_dot sZ D qZ c bZ (keepEarlierPorts v) (keepEarlierPorts w)).trans
      (keepEarlierPorts_dot p v w))

/-- The clean compiled phase half and the extra ideal dit syndrome
form a complete instrument with the two physical banks retained. -/
theorem finishActive_sum_dot [Fintype R] (sZ : Schedule I) (C D : LinearCode Dit I)
    (qZ : ℕ) (c : I → Ditˣ) (bZ : W) (v w : R × Out → ℂ) :
    (∑ u : Banks, ∑ x : W,
      star (finishActive sZ C D qZ c bZ u x v) ⬝ᵥ finishActive sZ C D qZ c bZ u x w) =
      star v ⬝ᵥ w := by
  change (∑ u : Banks, ∑ x : W,
    star (idealDitBranch C x (phaseBank sZ D qZ c bZ u v)) ⬝ᵥ
      idealDitBranch C x (phaseBank sZ D qZ c bZ u w)) = _
  simp_rw [idealDit_sum_dot]
  exact phaseBank_sum_dot sZ D qZ c bZ v w

/-- The complete family at the physical dit replacement is isometric
in the sum-of-Grams sense even on data outside the code space. -/
theorem ditReplacementRound_sum_dot [Fintype R] (sX sZ : Schedule I)
    (C D : LinearCode Dit I) (qX qZ : ℕ) (c : I → Ditˣ) (bX bZ : W)
    (f : Cut I) (N : KrausFamily (Ports f p) (Ports f p)) (hN : N.IsTP)
    (v w : Joint) :
    let B := fun i : N.Index => replacedDitRun sX C qX bX f (sumPort f (N.op i))
    (∑ i : N.Index, ∑ u : Banks, ∑ x : W,
      star (finishActive sZ C D qZ c bZ u x (B i v)) ⬝ᵥ
        finishActive sZ C D qZ c bZ u x (B i w)) = star v ⬝ᵥ w := by
  intro B
  simp_rw [finishActive_sum_dot]
  exact replacedDitRun_sum_dot sX C qX bX f N hN v w

section Native

open FactoryTargetPair FactoryInitialization FactoryTerminalPhysicalWait FactorySingleTargetBudget
open FTQCLean.RecordedKraus

variable [Fintype R] [DecidableEq R]

/-- Decode the exact physical ket after retaining the old and new
banks and the extra ideal dit syndrome word. -/
noncomputable abbrev decodedDitSUM (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ : W) (u b : Banks) (x : W) (f : Cut I) (F : Matrix In In ℂ)
    (v : R × Dit → ℂ) : R × Dit → ℂ :=
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  let c := polynomialFourierWeights p α ha h₀
  let ψ := bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
    j k hjk bX bZ v (i₁, i₂)) u
  decodeOnData α h₀ d (finishActive tZ C D (d / 2) c aZ b x
    (replacedDitRun tX C d aX f F ψ))

/-- At fixed earlier bank outcomes, decoding does not change the
Gram of any later branch. This is where the polynomial code-range
certificate is used; trace normalization itself does not imply it. -/
theorem decodedDitSUM_sum_dot (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (j k : I) (hjk : j ≠ k)
    (i₁ : (nativeSource (R := R) α ha h₀ e₁ l₁ K).Index)
    (i₂ : (nativeSource (R := R) α ha h₀ e₂ l₂ (KrausFamily.prepare 0)).Index)
    (bX bZ aX aZ : W) (u : Banks) (f : Cut I) (hf : f.visits = tX.visits)
    (N : KrausFamily (Ports f p) (Ports f p)) (hN : N.IsTP)
    (v w : R × Dit → ℂ) :
    let T := decodedDitSUM sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K
      j k hjk i₁ i₂ bX bZ aX aZ u
    let ψ := fun a => bankKet (polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K
      j k hjk bX bZ a (i₁, i₂)) u
    (∑ i : N.Index, ∑ b : Banks, ∑ x : W,
      star (T b x f (sumPort f (N.op i)) v) ⬝ᵥ T b x f (sumPort f (N.op i)) w) =
      star (ψ v) ⬝ᵥ ψ w := by
  intro T ψ
  let c := polynomialFourierWeights p α ha h₀
  let C := reedSolomon α (d + 1)
  let D := reedSolomon α (2 * d + 1)
  let V := fun (i : N.Index) b x a =>
    finishActive tZ C D (d / 2) c aZ b x (replacedDitRun tX C d aX f (sumPort f (N.op i)) (ψ a))
  calc
    _ = ∑ i : N.Index, ∑ b : Banks, ∑ x : W, star (V i b x v) ⬝ᵥ V i b x w := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro x _
      obtain ⟨A, hA⟩ := native_replacedDit_referenceOnly (R := R) sX sZ tX tZ α ha h₀ hm hd
        e₁ e₂ l₁ l₂ K j k hjk i₁ i₂ bX bZ aX aZ u b x f hf
        (sumPort f (N.op i)) (sumPort_supported f (N.op i))
      change ∀ a, V i b x a = polynomialJointKet α h₀ d (referenceAction A a) at hA
      change star (decodeOnData α h₀ d (V i b x v)) ⬝ᵥ
        decodeOnData α h₀ d (V i b x w) = _
      rw [hA, hA]
      exact decodeOnData_joint_dot α ha h₀ (by omega) _ _
    _ = _ := ditReplacementRound_sum_dot tX tZ C D d (d / 2) c aX aZ f N hN (ψ v) (ψ w)

/-- The fine index keeps the two native sources (inside the prefix),
the old banks, the local fault Kraus outcome, the new banks, and the
last ideal dit syndrome word independently and exactly once. -/
noncomputable abbrev nativeDitSUMBranch (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    (K : KrausFamily PUnit Dit) (bX bZ aX aZ : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (N : KrausFamily (Ports f p) (Ports f p))
    (i : (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × W) (ψ : R × Dit → ℂ) : R × Dit → ℂ :=
  let (t, u, n, b, x) := i
  decodedDitSUM sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K j k hjk t.1 t.2
    bX bZ aX aZ u b x f (sumPort f (N.op n)) ψ

/-- The fully enumerated native instrument is trace preserving after
decoding. Conditional report effects need not be independent. -/
theorem nativeDitSUM_sum_dot (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tX.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP) (v w : R × Dit → ℂ) :
    let T := physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk
    let B := nativeDitSUMBranch (R := R) sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂
      K bX bZ aX aZ j k hjk f N
    (∑ i : T.Index × Banks × N.Index × Banks × W, star (B i v) ⬝ᵥ B i w) =
      star v ⬝ᵥ w := by
  intro T B
  let enc := polynomialJointKet (R := R) α h₀ d
  let g (i : T.Index × Banks × N.Index × Banks × W) := star (B i v) ⬝ᵥ B i w
  change (∑ i, g i) = _
  calc
    _ = ∑ t : T.Index, ∑ u : Banks, ∑ n : N.Index, ∑ b : Banks, ∑ x : W,
        g (t, u, n, b, x) := by
      rw [Fintype.sum_prod_type g]
      apply Finset.sum_congr rfl
      intro t _
      rw [Fintype.sum_prod_type (fun i : Banks × N.Index × Banks × W => g (t, i))]
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.sum_prod_type (fun i : N.Index × Banks × W => g (t, u, i))]
      apply Finset.sum_congr rfl
      intro n _
      exact Fintype.sum_prod_type (fun i : Banks × W => g (t, u, n, i))
    _ = ∑ t : T.Index, star (T.op t *ᵥ enc v) ⬝ᵥ (T.op t *ᵥ enc w) := by
      apply Finset.sum_congr rfl
      intro t _
      have hp (a : R × Dit → ℂ) :
          T.op t *ᵥ enc a =
            polynomialPrefix sX sZ α ha h₀ d e₁ e₂ l₁ l₂ K j k hjk bX bZ a (t.1, t.2) :=
        physicalPrefix_polynomial sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk a t.1 t.2
      refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (bankKet_sum_dot _ _)
      rw [hp v, hp w]
      exact decodedDitSUM_sum_dot sX sZ tX tZ α ha h₀ hm hd e₁ e₂ l₁ l₂ K j k hjk
        t.1 t.2 bX bZ aX aZ u f hf N hN v w
    _ = star (enc v) ⬝ᵥ enc w :=
      kraus_sum_dot T (physicalPrefix_isTP sX sZ α ha h₀ e₁ e₂ l₁ l₂ hK bX bZ j k hjk) _ _
    _ = _ := polynomialJoint_dot α ha h₀ (by omega) _ _

/-- Keeping an arbitrary function of the actual fine record gives a
reference instrument that is complete when outcomes are ignored. -/
theorem nativeDitSUM_referenceTP {G : Type} [DecidableEq G]
    (sX sZ tX tZ : Schedule I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tX.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP)
    (report : (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × W → G) :
    let E := (physicalPrefix (R := R) sX sZ α ha h₀ e₁ e₂ l₁ l₂ K bX bZ j k hjk).Index ×
      Banks × N.Index × Banks × W
    let B := nativeDitSUMBranch (R := R) sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K
      bX bZ aX aZ j k hjk f N
    ∃ A : E → Matrix R R ℂ, (⟨E, A⟩ : KrausFamily R R).IsTP ∧ ∀ g : G,
      reportedColumns B report g = reportedReference A report g := by
  intro E B
  have hs (i : E) : ∃ A : Matrix R R ℂ, ∀ ψ, B i ψ = referenceTensor A *ᵥ ψ := by
    rcases i with ⟨t, u, n, b, x⟩
    obtain ⟨A, hA⟩ := native_replacedDit_referenceOnly (R := R) sX sZ tX tZ α ha h₀ hm hd
      e₁ e₂ l₁ l₂ K j k hjk t.1 t.2 bX bZ aX aZ u b x f hf
      (sumPort f (N.op n)) (sumPort_supported f (N.op n))
    refine ⟨A, fun ψ => ?_⟩
    change decodedDitSUM sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K j k hjk t.1 t.2
      bX bZ aX aZ u b x f (sumPort f (N.op n)) ψ = _
    dsimp only [decodedDitSUM]
    rw [hA ψ, referenceTensor_mulVec]
    funext ⟨r, l⟩
    exact congrFun (decodeLabel_polynomialJointKet α ha h₀ (by omega) (referenceAction A ψ) r) l
  choose A hA using hs
  refine ⟨A, ?_, fun g => reportedColumns_eq_reference B A hA report g⟩
  apply reference_isTP_of_joint_dot (0 : Dit)
  intro v w
  have h := nativeDitSUM_sum_dot sX sZ tX tZ α ha h₀ hm hd e₁ e₂ l₁ l₂ hK
    bX bZ aX aZ j k hjk f hf hN v w
  change (∑ i, star (B i v) ⬝ᵥ B i w) = star v ⬝ᵥ w at h
  simpa only [hA] using h

/-- After discarding the complete record, all logical entries are
preserved, including those of a joint non-diagonal input. -/
theorem nativeDitSUM_logicalEntry (sX sZ tX tZ : Schedule I) (α : W)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {d : ℕ}
    (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e₁ e₂ : Fin (2 * d) ↪ I) (l₁ : Initializer p e₁) (l₂ : Initializer p e₂)
    {K : KrausFamily PUnit Dit} (hK : K.IsTP) (bX bZ aX aZ : W) (j k : I) (hjk : j ≠ k)
    (f : Cut I) (hf : f.visits = tX.visits) {N : KrausFamily (Ports f p) (Ports f p)}
    (hN : N.IsTP) (ρ : Matrix (R × Dit) (R × Dit) ℂ) (a b : Dit) :
    let B := nativeDitSUMBranch (R := R) sX sZ tX tZ α ha h₀ e₁ e₂ l₁ l₂ K
      bX bZ aX aZ j k hjk f N
    (∑ r : R, (reportedColumns B (fun _ => ()) ()).map ρ (r, a) (r, b)) =
      ∑ r : R, ρ (r, a) (r, b) := by
  intro B
  obtain ⟨A, hA, hg⟩ := nativeDitSUM_referenceTP (R := R) sX sZ tX tZ α ha h₀ hm hd
    e₁ e₂ l₁ l₂ hK bX bZ aX aZ j k hjk f hf hN (fun _ => ())
  rw [show reportedColumns B (fun _ => ()) () = reportedReference A (fun _ => ()) () from hg ()]
  exact unobservedReference_logicalEntry A hA ρ a b

end Native

end FTQCLean.AharonovBenOr.FactoryDitSUMCompleteness
