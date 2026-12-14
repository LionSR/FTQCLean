/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryLaterFault

/-!
# Located faults in the initial transversal factory layers

The four active dits at the charged coordinate form a common cell for
the two SUMs and the two forward rotations. The actual replacement
is restricted to the declared one or two ports. A single residual
on the common cell accounts for the full coherent head, including the
live reference and the untouched spare.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes (Word lift_mulVec_fiber)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local notation "Dit" => ZMod p
local notation "Pair" => Dit × Dit
local notation "Cell" => Pair × Pair
local notation "W" => Word I p

local instance headFaultDecEqWord : DecidableEq W := inferInstance
local instance headFaultDecEqAttached : DecidableEq (R × W) := inferInstance
local instance headFaultDecEqBank : DecidableEq (PreBank I p) := inferInstance
local instance headFaultDecEqSpectators : DecidableEq (Spectators R I p) := inferInstance
local instance headFaultDecEqLiveData :
    DecidableEq (PrivateRejectionFlags.LiveData (Spectators R I p) I p) := inferInstance
local instance headFaultDecEqHead : DecidableEq (Head R I p) := inferInstance
local instance headFaultDecEqRef : DecidableEq (TailReference R I p) := inferInstance
local instance headFaultDecEqProbe : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance headFaultDecEqTailLive :
    DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance headFaultDecEqPairBank : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance headFaultDecEqTailInput : DecidableEq (TailInput R I p) := inferInstance
local instance headFaultDecEqTail : DecidableEq (TailOutput R I p) := inferInstance
local instance headFaultFiniteRef : Fintype (TailReference R I p) := inferInstance
local instance headFaultFiniteLive : Fintype (PairedReplacement.Live (TailReference R I p) I p) :=
  inferInstance
local instance headFaultFiniteInput : Fintype (TailInput R I p) := inferInstance

/-- The first pair SUM in the four-dit coordinate basis. -/
noncomputable def sum12Cell : Matrix Cell Cell ℂ :=
  ditSUM p ⊗ₖ (1 : Matrix Pair Pair ℂ)

/-- The second pair SUM in the four-dit coordinate basis. -/
noncomputable def sum34Cell : Matrix Cell Cell ℂ :=
  (1 : Matrix Pair Pair ℂ) ⊗ₖ ditSUM p

/-- The two independent first- and third-dit rotations in the coordinate basis. -/
noncomputable def rotateCell (c : Ditˣ) : Matrix Cell Cell ℂ :=
  let U := weightedFourier p c ⊗ₖ (1 : Matrix Dit Dit ℂ)
  U ⊗ₖ U

/-- The ideal product of the four head gates at one coordinate. -/
noncomputable def idealHeadCell (c : Ditˣ) : Matrix Cell Cell ℂ :=
  rotateCell p c * (sum34Cell p * sum12Cell p)

private theorem idealHeadCell_unitary (c : Ditˣ) :
    idealHeadCell p c ∈ Matrix.unitaryGroup Cell ℂ := by
  have h₁ := Matrix.kronecker_mem_unitary (ditSUM_unitary p)
    (one_mem (Matrix.unitaryGroup Pair ℂ))
  have h₂ := Matrix.kronecker_mem_unitary (one_mem (Matrix.unitaryGroup Pair ℂ))
    (ditSUM_unitary p)
  have hU := Matrix.kronecker_mem_unitary (weightedFourier_unitary p c)
    (one_mem (Matrix.unitaryGroup Dit ℂ))
  exact mul_mem (Matrix.kronecker_mem_unitary hU hU) (mul_mem h₂ h₁)

/-- Replace exactly the addressed ports of one physical operation in
the head. The uncharged operation in a parallel layer is still ideal. -/
inductive HeadGateFault where
  | sum12 (F : Matrix Pair Pair ℂ)
  | sum34 (F : Matrix Pair Pair ℂ)
  | firstFourier (F : Matrix Dit Dit ℂ)
  | thirdFourier (F : Matrix Dit Dit ℂ)

/-- The four-gate local product with the stated physical gate replaced. -/
noncomputable def HeadGateFault.cell (fault : HeadGateFault p) (c : Ditˣ) :
    Matrix Cell Cell ℂ :=
  let U := weightedFourier p c ⊗ₖ (1 : Matrix Dit Dit ℂ)
  match fault with
  | .sum12 F => rotateCell p c * (sum34Cell p * (F ⊗ₖ (1 : Matrix Pair Pair ℂ)))
  | .sum34 F => rotateCell p c * (((1 : Matrix Pair Pair ℂ) ⊗ₖ F) * sum12Cell p)
  | .firstFourier F => ((F ⊗ₖ (1 : Matrix Dit Dit ℂ)) ⊗ₖ U) * (sum34Cell p * sum12Cell p)
  | .thirdFourier F => (U ⊗ₖ (F ⊗ₖ (1 : Matrix Dit Dit ℂ))) * (sum34Cell p * sum12Cell p)

private noncomputable def HeadGateFault.firstSUMs (fault : HeadGateFault p) (j : I) :
    I → Matrix Cell Cell ℂ :=
  match fault with
  | .sum12 F => Function.update (fun _ => sum12Cell p) j (F ⊗ₖ (1 : Matrix Pair Pair ℂ))
  | _ => fun _ => sum12Cell p

private noncomputable def HeadGateFault.secondSUMs (fault : HeadGateFault p) (j : I) :
    I → Matrix Cell Cell ℂ :=
  match fault with
  | .sum34 F => Function.update (fun _ => sum34Cell p) j ((1 : Matrix Pair Pair ℂ) ⊗ₖ F)
  | _ => fun _ => sum34Cell p

private noncomputable def HeadGateFault.rotations (fault : HeadGateFault p)
    (weights : I → Ditˣ) (j : I) : I → Matrix Cell Cell ℂ :=
  let U := weightedFourier p (weights j) ⊗ₖ (1 : Matrix Dit Dit ℂ)
  let layer := fun i => rotateCell p (weights i)
  match fault with
  | .firstFourier F => Function.update layer j ((F ⊗ₖ (1 : Matrix Dit Dit ℂ)) ⊗ₖ U)
  | .thirdFourier F => Function.update layer j (U ⊗ₖ (F ⊗ₖ (1 : Matrix Dit Dit ℂ)))
  | _ => layer

/-- The regrouped matrix of the existing physical head. -/
theorem nativeHead_coordinate (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (u : W) :
    nativeHead p R α ha h₀ e u = headCoordinateOp p (Matrix.piKronecker fun i =>
      idealHeadCell p (polynomialFourierWeights p α ha h₀ i)) * attachHead p R α ha h₀ e u := by
  let c := polynomialFourierWeights p α ha h₀
  let A := Matrix.piKronecker (fun _ : I => sum12Cell p)
  let B := Matrix.piKronecker (fun _ : I => sum34Cell p)
  let U := Matrix.piKronecker (fun i => rotateCell p (c i))
  have hproduct : U * (B * A) = Matrix.piKronecker (fun i => idealHeadCell p (c i)) := by
    change Matrix.piKronecker _ * (Matrix.piKronecker _ * Matrix.piKronecker _) = _
    rw [Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    rfl
  rw [nativeHead, sum12_coordinate, sum34_coordinate, rotate13_coordinate]
  change headCoordinateOp p U * (headCoordinateOp p B *
    (headCoordinateOp p A * attachHead p R α ha h₀ e u)) = _
  rw [← hproduct, headCoordinateOp_mul, headCoordinateOp_mul]
  simp only [Matrix.mul_assoc]

/-- The head with one actual SUM or forward Fourier replacement at a
specified coordinate, on the clean resource preparations. -/
noncomputable def nativeHeadWithFault (R : Type) [Fintype R] [DecidableEq R]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (j : I) (fault : HeadGateFault p) : Matrix (Head R I p) R ℂ :=
  let weights := polynomialFourierWeights p α ha h₀
  headCoordinateOp p (Matrix.piKronecker (fault.rotations p weights j)) *
    (headCoordinateOp p (Matrix.piKronecker (fault.secondSUMs p j)) *
      (headCoordinateOp p (Matrix.piKronecker (fault.firstSUMs p j)) * attachHead p R α ha h₀ e 0))

/-- Regrouping one native replacement keeps each other coordinate ideal. -/
theorem nativeHeadWithFault_coordinate (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : I) (fault : HeadGateFault p) :
    let weights := polynomialFourierWeights p α ha h₀
    nativeHeadWithFault p R α ha h₀ e j fault =
      headCoordinateOp p (Matrix.piKronecker
        (Function.update (fun i => idealHeadCell p (weights i)) j (fault.cell p (weights j)))) *
          attachHead p R α ha h₀ e 0 := by
  let w := polynomialFourierWeights p α ha h₀
  let A := Matrix.piKronecker (fault.firstSUMs p j)
  let B := Matrix.piKronecker (fault.secondSUMs p j)
  let U := Matrix.piKronecker (fault.rotations p w j)
  have he : U * (B * A) = Matrix.piKronecker
      (Function.update (fun i => idealHeadCell p (w i)) j (fault.cell p (w j))) := by
    change Matrix.piKronecker _ * (Matrix.piKronecker _ * Matrix.piKronecker _) = _
    rw [Matrix.piKronecker_mul, Matrix.piKronecker_mul]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      cases fault <;> simp only [HeadGateFault.firstSUMs, HeadGateFault.secondSUMs,
        HeadGateFault.rotations, HeadGateFault.cell, Function.update_self]
    · cases fault <;> simp only [HeadGateFault.firstSUMs, HeadGateFault.secondSUMs,
        HeadGateFault.rotations, idealHeadCell, Function.update_of_ne hi]
  change headCoordinateOp p U * (headCoordinateOp p B *
    (headCoordinateOp p A * attachHead p R α ha h₀ e 0)) = _
  rw [← he, headCoordinateOp_mul, headCoordinateOp_mul]
  simp only [Matrix.mul_assoc]

/-- All effects of the actual replaced gate can be transported to one
operator on the four active dits at the same coordinate. -/
theorem nativeHeadWithFault_residual (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (j : I) (fault : HeadGateFault p) :
    ∃ E : Matrix Cell Cell ℂ, nativeHeadWithFault p R α ha h₀ e j fault =
      headCoordinateOp p (ManyBody.placeAt j E) * nativeHead p R α ha h₀ e 0 := by
  let weights := polynomialFourierWeights p α ha h₀
  let M := fun i => idealHeadCell p (weights i)
  let E := fault.cell p (weights j) * (M j)ᴴ
  have hprod : Matrix.piKronecker (Function.update M j (fault.cell p (weights j))) =
      ManyBody.placeAt j E * Matrix.piKronecker M := by
    rw [ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1
    funext i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self, E, Matrix.mul_assoc]
      have h : (M j)ᴴ * M j = 1 := Matrix.mem_unitaryGroup_iff'.mp
        (idealHeadCell_unitary p (weights j))
      rw [h, Matrix.mul_one]
    · simp only [Function.update_of_ne hi, Matrix.one_mul]
  refine ⟨E, ?_⟩
  rw [nativeHeadWithFault_coordinate, hprod, headCoordinateOp_mul, nativeHead_coordinate,
    Matrix.mul_assoc]

/-- One exact coherent update formula, before any probe or workspace
is measured. All components of the reference and spare still appear. -/
theorem nativeHeadWithFault_mulVec_of_lt (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hd : d < Fintype.card I) (j : I) (fault : HeadGateFault p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    ∃ E : Matrix Cell Cell ℂ, ∀ (ψ : R → ℂ) (t : Head R I p),
      (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ) t =
        ∑ z : Cell, E ((headByCoordinate p t).1 j) z *
          headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
            (syndromeTarget C) (syndromeTarget C)
            ((headByCoordinate p).symm
              (Function.update (headByCoordinate p t).1 j z, (headByCoordinate p t).2)) := by
  obtain ⟨E, hE⟩ := nativeHeadWithFault_residual (R := R) p α ha h₀ e j fault
  refine ⟨E, fun ψ t => ?_⟩
  rw [hE, ← Matrix.mulVec_mulVec, nativeHead_mulVec_of_lt p α ha h₀ e hd]
  dsimp only
  rw [FactoryProbes.shifted_zero, headCoordinateOp, lift_mulVec_fiber,
    ManyBody.placeAt_mulVec_apply]

theorem nativeHeadWithFault_mulVec (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (j : I) (fault : HeadGateFault p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    ∃ E : Matrix Cell Cell ℂ, ∀ (ψ : R → ℂ) (t : Head R I p),
      (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ) t =
        ∑ z : Cell, E ((headByCoordinate p t).1 j) z *
          headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
            (syndromeTarget C) (syndromeTarget C)
            ((headByCoordinate p).symm
              (Function.update (headByCoordinate p t).1 j z, (headByCoordinate p t).2)) := by
  have h := nativeHeadWithFault_mulVec_of_lt (R := R) p α ha h₀ e (by omega) j fault
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

/-- Every nonzero head amplitude is a sum of contributions from clean
head tuples that can differ on the charged coordinate only. -/
theorem nativeHeadWithFault_support_of_lt (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hd : d < Fintype.card I) (j : I) (fault : HeadGateFault p)
    (ψ : R → ℂ) (t : Head R I p) (ht : (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ) t ≠ 0) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    ∃ clean : Head R I p, (headByCoordinate p clean).2 = (headByCoordinate p t).2 ∧
      (∀ i ≠ j, (headByCoordinate p clean).1 i = (headByCoordinate p t).1 i) ∧
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (syndromeTarget C) (syndromeTarget C) clean ≠ 0 := by
  obtain ⟨E, hE⟩ := nativeHeadWithFault_mulVec_of_lt (R := R) p α ha h₀ e hd j fault
  rw [hE ψ t] at ht
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  refine ⟨(headByCoordinate p).symm
    (Function.update (headByCoordinate p t).1 j z, (headByCoordinate p t).2),
    ?_, ?_, (mul_ne_zero_iff.mp hz).2⟩
  · rw [Equiv.apply_symm_apply]
  · intro i hi
    rw [Equiv.apply_symm_apply]
    exact Function.update_of_ne hi _ _

theorem nativeHeadWithFault_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (j : I) (fault : HeadGateFault p)
    (ψ : R → ℂ) (t : Head R I p) (ht : (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ) t ≠ 0) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    ∃ clean : Head R I p, (headByCoordinate p clean).2 = (headByCoordinate p t).2 ∧
      (∀ i ≠ j, (headByCoordinate p clean).1 i = (headByCoordinate p t).1 i) ∧
      headTensor p ψ (syndromeTarget D) (syndromeTarget C) (syndromeTarget D)
        (syndromeTarget C) (syndromeTarget C) clean ≠ 0 := by
  have h := nativeHeadWithFault_support_of_lt p α ha h₀ e (by omega) j fault ψ t ht
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

/-- The actual clean fourth probe has a codeword within one dit of
any nonzero fourth output after a charged head gate. -/
theorem nativeHeadWithFault_fourth_passes_of_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (t : Head R I p)
    (ht : (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ) t ≠ 0) :
    PrivateRejectionFlags.reject p (zeroLabelCode α h₀ d : Set W) t.2 = 0 := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  obtain ⟨clean, _, hclean, hne⟩ := nativeHeadWithFault_support_of_lt p α ha h₀ e hd j fault ψ t ht
  have hc : clean.2 ∈ C := by
    by_contra hn
    have hz : syndromeTarget C clean.2 = 0 := ite_eq_right hn
    apply hne
    change _ * syndromeTarget C clean.2 * _ = 0
    rw [hz, mul_zero, zero_mul]
  apply PrivateRejectionFlags.reject_of_near p (C : Set W) t.2 clean.2 hc
  refine (ClassicalCode.hammingDist_le_card_of_forall_notMem (S := {j}) fun i hi => ?_).trans ?_
  · exact congrArg (fun z : Cell => z.2.2) (hclean i (by simpa using hi))
  · simp

theorem nativeHeadWithFault_fourth_passes (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (t : Head R I p)
    (ht : (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ) t ≠ 0) :
    PrivateRejectionFlags.reject p (zeroLabelCode α h₀ d : Set W) t.2 = 0 := by
  exact nativeHeadWithFault_fourth_passes_of_lt p α ha h₀ e (by omega) j fault ψ t ht

private theorem basisInclusion_nonzero_witness {A B : Type} [Fintype A] [DecidableEq B]
    (J : A ↪ B) (ψ : A → ℂ) (o : B) (ho : (Matrix.basisInclusion J *ᵥ ψ) o ≠ 0) :
    ∃ x, o = J x ∧ ψ x ≠ 0 := by
  rw [Matrix.mulVec, dotProduct] at ho
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ho
  obtain ⟨him, hψ⟩ := mul_ne_zero_iff.mp hx
  refine ⟨x, ?_, hψ⟩
  by_contra h
  apply him
  rw [Matrix.basisInclusion, Matrix.submatrix_apply]
  exact Matrix.one_apply_ne h

/-- The real replicated preliminary predicates leave all physical
rejection flags zero after any charged initial SUM or forward rotation. -/
theorem nativeHeadWithFault_preliminary_flags_zero_of_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (o : WithPreBank R I p)
    (ho : (PrivateRejectionFlags.prepare p
          (PrivateRejectionFlags.LiveData (Spectators R I p) I p) (zeroLabelCode α h₀ d) *ᵥ
        (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ)) o ≠ 0) :
    PrivateRejectionFlags.flags p o.2 = 0 := by
  rw [PrivateRejectionFlags.prepare_eq] at ho
  obtain ⟨x, he, hψ⟩ := basisInclusion_nonzero_witness _ _ _ ho
  rw [he, PrivateRejectionFlags.prepared_flags,
    nativeHeadWithFault_fourth_passes_of_lt p α ha h₀ e hd j fault ψ x hψ]
  rfl

theorem nativeHeadWithFault_preliminary_flags_zero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (o : WithPreBank R I p)
    (ho : (PrivateRejectionFlags.prepare p
          (PrivateRejectionFlags.LiveData (Spectators R I p) I p) (zeroLabelCode α h₀ d) *ᵥ
        (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ)) o ≠ 0) :
    PrivateRejectionFlags.flags p o.2 = 0 := by
  exact nativeHeadWithFault_preliminary_flags_zero_of_lt p α ha h₀ e (by omega) j fault ψ o ho

/-- The genuinely controlled third word and the second word pass the
paired test. Their edits from the clean codes share the charged site. -/
theorem nativeHeadWithFault_controlled_probes_pass_of_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (o : WithPreBank R I p)
    (ho : (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
          (zeroLabelCode α h₀ d) 1 *ᵥ (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ)) o ≠ 0) :
    PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
      (tailLayout p o).2 = 0 := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  rw [PrivateRejectionFlags.prepareAndControl_eq] at ho
  obtain ⟨x, he, hψ⟩ := basisInclusion_nonzero_witness _ _ _ ho
  have hflag := nativeHeadWithFault_fourth_passes_of_lt p α ha h₀ e hd j fault ψ x hψ
  obtain ⟨clean, _, hclean, hc⟩ := nativeHeadWithFault_support_of_lt p α ha h₀ e hd j fault ψ x hψ
  let a := clean.1.1.2
  let b := clean.1.1.1.1.2
  let c := clean.1.2
  have haD : a ∈ D := by
    by_contra han
    apply hc
    change _ * syndromeTarget D a * _ * _ * _ * _ = 0
    rw [show syndromeTarget D a = 0 from ite_eq_right han, mul_zero, zero_mul, zero_mul,
      zero_mul, zero_mul]
  have hbC : b ∈ C := by
    by_contra hbn
    apply hc
    change _ * syndromeTarget C b * _ * _ * _ = 0
    rw [show syndromeTarget C b = 0 from ite_eq_right hbn, mul_zero, zero_mul, zero_mul,
      zero_mul]
  have hcD : c ∈ D := by
    by_contra hcn
    apply hc
    change _ * syndromeTarget D c * _ * _ = 0
    rw [show syndromeTarget D c = 0 from ite_eq_right hcn, mul_zero, zero_mul, zero_mul]
  have ho2 : o.1.1.1.1.1.2 = x.1.1.1.1.2 := by rw [he]; rfl
  have ho3 : o.1.1.2 = x.1.2 + x.1.1.2 := by
    rw [he]
    change x.1.2 + FlaggedCoupling.offset p 1
      (fun _ => PrivateRejectionFlags.reject p (C : Set W) x.2) x.1.1.2 = _
    have hg : PrivateRejectionFlags.reject p (C : Set W) x.2 = 0 := hflag
    rw [hg]
    congr 1
    funext i
    simp [FlaggedCoupling.offset, FlaggedCoupling.increment]
  change PairedReplacement.reject p (C : Set W) (D : Set W)
    (PairedReplacement.packProbe p o.1.1.1.1.1.2 o.1.1.2) = 0
  rw [ho2, ho3]
  apply (PairedReplacement.reject_pack p _ _ _ _).mpr
  apply (PairedProbe.near_iff_shared_support _ _ _ _ _).mpr
  refine ⟨b, hbC, c + a, D.add_mem hcD haD, {j}, by simp, fun i hi => ?_⟩
  have hi' : i ≠ j := by simpa using hi
  have h := hclean i hi'
  exact ⟨congrArg (fun z : Cell => z.1.2) h,
    congrArg (fun z : Cell => z.2.1 + z.1.1) h⟩

theorem nativeHeadWithFault_controlled_probes_pass (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (o : WithPreBank R I p)
    (ho : (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
          (zeroLabelCode α h₀ d) 1 *ᵥ (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ)) o ≠ 0) :
    PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
      (tailLayout p o).2 = 0 := by
  have h := nativeHeadWithFault_controlled_probes_pass_of_lt p α ha h₀ e (by omega)
    j fault ψ o ho
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

/-- The actual controlled probe sequence including the inverse rotation
on the first block, after the chosen initial-gate replacement. -/
noncomputable def beforeTailWithHeadFault (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : I) (fault : HeadGateFault p) :
    Matrix (WithPreBank R I p) R ℂ :=
  undoFirst p (polynomialFourierWeights p α ha h₀) *
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (zeroLabelCode α h₀ d) 1 *
      nativeHeadWithFault p R α ha h₀ e j fault)

/-- The inverse acts on the first block alone and leaves the passed
paired probe record unchanged. -/
theorem beforeTailWithHeadFault_probes_pass_of_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (o : WithPreBank R I p)
    (ho : (beforeTailWithHeadFault p α ha h₀ e j fault *ᵥ ψ) o ≠ 0) :
    PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
      (tailLayout p o).2 = 0 := by
  rcases o with ⟨⟨⟨⟨s, x⟩, y⟩, w⟩, bank⟩
  let φ := PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
    (zeroLabelCode α h₀ d) 1 *ᵥ (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ)
  rw [beforeTailWithHeadFault, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at ho
  change firstSlice p (undoFirst p (polynomialFourierWeights p α ha h₀) *ᵥ φ) s y w bank x ≠ 0 at ho
  obtain ⟨u, hu⟩ := undoFirst_exists_input p (polynomialFourierWeights p α ha h₀)
    φ s y w bank x ho
  exact nativeHeadWithFault_controlled_probes_pass_of_lt p α ha h₀ e hd j fault ψ
    ((((s, u), y), w), bank) hu

theorem beforeTailWithHeadFault_probes_pass (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (o : WithPreBank R I p)
    (ho : (beforeTailWithHeadFault p α ha h₀ e j fault *ᵥ ψ) o ≠ 0) :
    PairedReplacement.reject p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
      (tailLayout p o).2 = 0 := by
  have h := beforeTailWithHeadFault_probes_pass_of_lt p α ha h₀ e (by omega) j fault ψ o ho
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

omit [Fintype I] [Fintype R] [DecidableEq R] [Fact p.Prime] in
private theorem headByCoordinate_update (s : Spectators R I p) (x y w : W) (j : I)
    (z : Cell) :
    (headByCoordinate p).symm (Function.update (headByCoordinate p (((s, x), y), w)).1 j z,
      (headByCoordinate p (((s, x), y), w)).2) =
      (((((s.1.1, Function.update s.1.2 j z.1.2), s.2), Function.update x j z.1.1),
        Function.update y j z.2.1), Function.update w j z.2.2) := by
  apply (headByCoordinate p).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  funext i
  by_cases hi : i = j
  · subst i
    simp [headByCoordinate]
  · simp [headByCoordinate, Function.update_of_ne hi]

private noncomputable def headControlContraction
    (E : Matrix Cell Cell ℂ) (C D : AddSubgroup W) (j : I) (b y w : W) : Matrix Dit Dit ℂ :=
  Matrix.of fun x u => ∑ v : Dit × (Dit × Dit),
    E ((x, b j), (y j - x, w j)) ((u, v.1), v.2) *
      syndromeTarget C (Function.update b j v.1) *
      syndromeTarget D (Function.update y j (v.2.1 + u)) *
      syndromeTarget C (Function.update w j v.2.2)

/-- Conditioning on the retained probe/work record leaves a genuine
one-site operation on the rotated first word. The control changes the
third word, and its clean uniform code ket absorbs the clean first
word's addition outside the charged site. -/
theorem nativeHeadWithFault_controlled_firstSlice_of_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p) :
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    ∃ E : Matrix W W ℂ, ManyBody.IsSupportedOn E {j} ∧
      firstSlice p (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
        (zeroLabelCode α h₀ d) 1 *ᵥ (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ))
        s y w bank = E *ᵥ syndromeTarget D := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let b := s.1.2
  let scalar := ψ s.1.1 * S s.2
  obtain ⟨E, hE⟩ := nativeHeadWithFault_mulVec_of_lt (R := R) p α ha h₀ e hd j fault
  let A := headControlContraction p E C D j b y w
  let M := ManyBody.placeAt (X := fun _ : I => Dit) j A
  have hM : ManyBody.IsSupportedOn M {j} := by
    exact (ManyBody.mem_supportedOperators_iff (X := fun _ : I => Dit)).mp
      (ManyBody.placeAt_mem_supportedOperators (X := fun _ : I => Dit) j A)
  let θ := nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ
  have hpass := nativeHeadWithFault_fourth_passes_of_lt p α ha h₀ e hd j fault ψ
  have hcontrol := preparedControl_pass_slice p (zeroLabelCode α h₀ d : Set W)
    θ hpass s y w bank
  rw [hcontrol]
  by_cases hb : bank = (fun _ => PrivateRejectionFlags.finishedLane p
      (zeroLabelCode α h₀ d : Set W) w)
  · refine ⟨scalar • M, hM.smul _, ?_⟩
    funext x
    rw [ite_eq_left hb]
    change (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ) (((s, x), y - x), w) = _
    rw [hE ψ (((s, x), y - x), w), Matrix.smul_mulVec]
    change (∑ z : Cell, E ((x j, b j), (y j - x j, w j)) z *
      headTensor p ψ T S T S S ((headByCoordinate p).symm
        (Function.update (headByCoordinate p (((s, x), y - x), w)).1 j z,
          (headByCoordinate p (((s, x), y - x), w)).2))) =
      scalar * (ManyBody.placeAt j A *ᵥ T) x
    rw [ManyBody.placeAt_mulVec_apply, Finset.mul_sum]
    let cellAssoc : Cell ≃ Dit × (Dit × (Dit × Dit)) := Equiv.prodAssoc Dit Dit Pair
    rw [← cellAssoc.symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro u _
    have hA : A (x j) u = ∑ v : Dit × (Dit × Dit),
        E ((x j, b j), (y j - x j, w j)) ((u, v.1), v.2) *
          S (Function.update b j v.1) * T (Function.update y j (v.2.1 + u)) *
          S (Function.update w j v.2.2) := rfl
    rw [hA, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change E ((x j, b j), (y j - x j, w j)) ((u, v.1), v.2) *
      headTensor p ψ T S T S S ((headByCoordinate p).symm
        (Function.update (headByCoordinate p (((s, x), y - x), w)).1 j ((u, v.1), v.2),
          (headByCoordinate p (((s, x), y - x), w)).2)) = _
    rw [headByCoordinate_update]
    let aOld := Function.update x j u
    let cOld := Function.update (y - x) j v.2.1
    let cNew := Function.update y j (v.2.1 + u)
    let f := E ((x j, b j), (y j - x j, w j)) ((u, v.1), v.2)
    let bamp := S (Function.update b j v.1)
    let wamp := S (Function.update w j v.2.2)
    change f * (ψ s.1.1 * T aOld * bamp * T cOld * wamp * S s.2) =
      scalar * ((f * bamp * T cNew * wamp) * T aOld)
    by_cases haOld : aOld ∈ D
    · have hnew : cOld + aOld = cNew := by
        funext i
        by_cases h : i = j
        · subst i
          simp [cOld, aOld, cNew]
        · simp [cOld, aOld, cNew, Function.update_of_ne h, Pi.sub_apply]
      have hshift := FactoryProbes.shifted_sub p D 0 (cOld + aOld) aOld haOld
      simp only [FactoryProbes.shifted_zero, add_sub_cancel_right] at hshift
      rw [hnew] at hshift
      change T cOld = T cNew at hshift
      rw [hshift]
      dsimp only [scalar]
      ring
    · have hz : T aOld = 0 := ite_eq_right haOld
      simp [hz]
  · refine ⟨0, ManyBody.IsSupportedOn.zero _, ?_⟩
    rw [Matrix.zero_mulVec]
    funext x
    exact ite_eq_right hb

theorem nativeHeadWithFault_controlled_firstSlice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p) :
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    ∃ E : Matrix W W ℂ, ManyBody.IsSupportedOn E {j} ∧
      firstSlice p (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
        (zeroLabelCode α h₀ d) 1 *ᵥ (nativeHeadWithFault p R α ha h₀ e j fault *ᵥ ψ))
        s y w bank = E *ᵥ syndromeTarget D := by
  have h := nativeHeadWithFault_controlled_firstSlice_of_lt p α ha h₀ e (by omega)
    j fault ψ s y w bank
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using h

/-- The physical inverse rotation transports the one-site operator
back to the original code basis without extending its support. -/
theorem beforeTailWithHeadFault_firstSlice_of_lt (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix W W ℂ, ManyBody.IsSupportedOn E {j} ∧
      firstSlice p (beforeTailWithHeadFault p α ha h₀ e j fault *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let weights := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p weights
  have hU : U.op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [FactoryProbes.labelZero_eq p] using
      polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  obtain ⟨E, hE, hslice⟩ := nativeHeadWithFault_controlled_firstSlice_of_lt p α ha h₀ e hd
    j fault ψ s y w bank
  refine ⟨U.adjoint.op * E * U.op, weightedFourier_conjugate_supported p weights E hE, ?_⟩
  rw [beforeTailWithHeadFault, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, undoFirst_slice,
    hslice]
  change U.adjoint.op *ᵥ (E *ᵥ syndromeTarget D) = _
  rw [← hU, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem beforeTailWithHeadFault_firstSlice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ E : Matrix W W ℂ, ManyBody.IsSupportedOn E {j} ∧
      firstSlice p (beforeTailWithHeadFault p α ha h₀ e j fault *ᵥ ψ) s y w bank =
        E *ᵥ syndromeTarget C := by
  exact beforeTailWithHeadFault_firstSlice_of_lt p α ha h₀ e (by omega) j fault ψ s y w bank

/-- The literal factory branch, including the actual final flags and
its elementary replacement schedule. -/
noncomputable def factoryWithHeadFault (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : I) (fault : HeadGateFault p) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (beforeTailWithHeadFault p α ha h₀ e j fault)

/-- The actual all-accept branch keeps the first block, retains every
probe and flag, and gives zero amplitude to every other flag word. -/
theorem factoryWithHeadFault_mulVec (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (f : W) :
    let C : Set W := zeroLabelCode α h₀ d
    let D : Set W := reedSolomon α (2 * d + 1)
    let φ := (beforeTailWithHeadFault p α ha h₀ e j fault *ᵥ ψ) ∘ (tailLayout p).symm
    factoryWithHeadFault p α ha h₀ e j fault f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (keepEmbedding p C D) *ᵥ φ else 0 := by
  let : Nonempty I := ⟨j⟩
  let M := beforeTailWithHeadFault p α ha h₀ e j fault (R := R)
  let φ := (M *ᵥ ψ) ∘ (tailLayout p).symm
  have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by simp [φ, Function.comp_assoc]
  rw [factoryWithHeadFault]
  apply afterTail_supported_accept p α h₀ d M ψ φ hφ _ f
  intro x hx
  have h := beforeTailWithHeadFault_probes_pass p α ha h₀ e hm j fault ψ ((tailLayout p).symm x) hx
  rwa [Equiv.apply_symm_apply] at h
/-- In a fixed actual accepting record, the retained first block is the
clean zero-label ket acted on by a matrix supported at the charged site. -/
theorem factoryWithHeadFault_accepted (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (j : I) (fault : HeadGateFault p) (ψ : R → ℂ) (s : Spectators R I p)
    (y w : W) (bank : PreBank I p)
    (haccept : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) (PairedReplacement.packProbe p s.1.2 y) = 0) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    ∃ E : Matrix W W ℂ, ManyBody.IsSupportedOn E {j} ∧
      (fun x => (factoryWithHeadFault p α ha h₀ e j fault 0 *ᵥ ψ)
        (keepEmbedding p (C : Set W) (D : Set W) (tailLayout p ((((s, x), y), w), bank)))) =
          E *ᵥ syndromeTarget C.toAddSubgroup := by
  let : Nonempty I := ⟨j⟩
  obtain ⟨E, hE, hslice⟩ := beforeTailWithHeadFault_firstSlice p α ha h₀ e hm
    j fault ψ s y w bank
  refine ⟨E, hE, ?_⟩
  unfold factoryWithHeadFault
  rw [afterTail_keptSlice p α h₀ d _ ψ s y w bank haccept, hslice]


end FTQCLean.AharonovBenOr.PreparedFactory
