/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ThirdBackAction

/-!
# Simultaneous changes of the two polynomial probe preparations

The two supplied resources enter as a tensor product. Both private
compiler banks and the reference remain live. The preliminary predicate
acts on the sum entering the fourth block, while the back-action in a
computational component depends on the third input word.
-/

open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance probeReferenceEq : DecidableEq (TailReference R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance probeInputEq : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance probeRefFin : Fintype (TailReference R I p) := inferInstance
local instance probeLiveFin : Fintype (PairedReplacement.Live (TailReference R I p) I p) :=
  inferInstance
local instance probeInputFin : Fintype (TailInput R I p) := inferInstance

/-- An actual oriented Fourier column for one third input word. -/
noncomputable def probeColumn (c : I → (ZMod p)ˣ) (z : Word I p) : Word I p → ℂ :=
  (weightedFourierCircuit p c).op *ᵥ Pi.single z 1

private theorem probeColumn_eigen (c : I → (ZMod p)ˣ) (z y t : Word I p) :
    probeColumn p c z (y - t) = factoryClock p c (-z) t * probeColumn p c z y := by
  rw [probeColumn, Matrix.mulVec_single_one]
  change (weightedFourierCircuit p c).op (y - t) z =
    factoryClock p c (-z) t * (weightedFourierCircuit p c).op y z
  rw [weightedFourierCircuit_op, weightedFourierCircuit_op, factoryClock,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_left_comm (QuditPauli.phaseChar p (((c i : ZMod p) * (-z) i) * t i))
    (((Real.sqrt p : ℝ) : ℂ)⁻¹), ← AddChar.map_add_eq_mul]
  congr 2
  change (y i - t i) * ((c i : ZMod p) * z i) =
    ((c i : ZMod p) * (-z i)) * t i + y i * ((c i : ZMod p) * z i)
  ring

/-- The fourth record decides whether the addition runs. In a basis
component of the third input the induced dit translation is negative
that input word. -/
noncomputable def firstAfterProbes (C : AddSubgroup (Word I p)) (w z : Word I p) :
    Word I p → ℂ :=
  if PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0
  then shifted p C (-z) else syndromeTarget C

/-- Physical input attachment with two supplied probe resources. -/
noncomputable def attachHeadWithProbes (R : Type) [DecidableEq R] (α : Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (β γ : Word I p → ℂ) : Matrix (Head R I p) R ℂ :=
  let a : Word I p → ℂ := fun x => FifthPreparation.preparationOp p α ha h₀ e x 0
  fun t r => headTensor p (fun s => if s = r then 1 else 0) a a β γ a t

private theorem attachHeadWithProbes_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (β γ : Word I p → ℂ) (ψ : R → ℂ) :
    attachHeadWithProbes p R α ha h₀ e β γ *ᵥ ψ =
      let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
      headTensor p ψ S S β γ S := by
  have hket : (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero]
    exact congrFun (labelZero_eq p α h₀ d) x
  rw [attachHeadWithProbes, hket]
  funext t
  simp only [Matrix.mulVec, dotProduct, headTensor, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private theorem sum34_basis_slices (ψ : R → ℂ) (a b β γ e : Word I p → ℂ) :
    sum34 p *ᵥ headTensor p ψ a b β γ e =
      ∑ w : Word I p, ∑ z : Word I p, (β z * γ (w - z)) •
        headTensor p ψ a b (Pi.single z 1) (Pi.single w 1) e := by
  rw [sum34_tensor_slices]
  apply Finset.sum_congr rfl
  intro w _
  funext t
  rw [Finset.sum_apply, Finset.sum_eq_single t.1.2]
  · simp only [Pi.smul_apply, smul_eq_mul, headTensor, Pi.single_eq_same, mul_one]
    ring
  · intro z _ hz
    simp [headTensor, Pi.single_eq_of_ne hz.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Joint first and third amplitude on a fixed fourth word. The sum
over third computational components is coherent. -/
noncomputable def simultaneousProbeSlice (C : AddSubgroup (Word I p))
    (c : I → (ZMod p)ˣ) (β γ : Word I p → ℂ) (w y a : Word I p) : ℂ :=
  ∑ z, β z * γ (w - z) * firstAfterProbes p C w z a * probeColumn p c z y

/-- Amplitude before the final predicate, in the actual layout. -/
noncomputable def simultaneousTailKet (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β γ : Word I p → ℂ)
    (ψ : R → ℂ) (x : TailInput R I p) : ℂ :=
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let S := syndromeTarget C
  let r := x.1.1.1
  ψ r.1.1 * S (fun i => x.2 (false, i)) *
    simultaneousProbeSlice p C (polynomialFourierWeights p α ha h₀) β γ
      r.1.2 (fun i => x.2 (true, i)) x.1.1.2 *
    recordedFourth p (C : Set (Word I p)) (fun _ => 1) r.1.2 r.2 * S x.1.2

/-- The exact simultaneous amplitude through the native SUMs,
Fouriers, compiled preliminary bank, and controlled interaction. -/
theorem beforeTail_simultaneous_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ψ : R → ℂ) :
    beforeTail p α ha h₀ d (attachHeadWithProbes p R α ha h₀ e β γ) *ᵥ ψ =
      simultaneousTailKet p α ha h₀ d β γ ψ ∘ tailLayout p := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let c := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p c
  have hU : U.op *ᵥ S = T := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm
  have hu : U.adjoint.op * U.op = 1 := by
    rw [QuantumCircuit.UnitaryCircuit.op_adjoint]
    exact Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hInv (w z : Word I p) : U.adjoint.op *ᵥ
      (fun x => if PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0 then
        factoryClock p c (-z) x * T x else T x) = firstAfterProbes p C w z := by
    by_cases h : PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0
    · simp only [h, ite_true, firstAfterProbes]
      rw [← hU, ← Fourier_shift_apply, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
      rfl
    · simp only [h, ite_false, firstAfterProbes]
      rw [← hU, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  have hsupport (x : Word I p) (hx : x ∉ C) : S x = 0 := ite_eq_right hx
  rw [beforeTail]
  simp only [← Matrix.mulVec_mulVec, attachHeadWithProbes_mulVec]
  change undoFirst p c *ᵥ (_ *ᵥ (rotate13 p c *ᵥ
    (sum34 p *ᵥ (sum12 p *ᵥ headTensor p ψ S S β γ S)))) = _
  rw [sum12_tensor p C ψ S β γ S hsupport, sum34_basis_slices]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hslice (w z : Word I p) :
      undoFirst p c *ᵥ
        (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
          (rotate13 p c *ᵥ headTensor p ψ S S (Pi.single z 1) (Pi.single w 1) S)) =
      liveTensor p ψ (firstAfterProbes p C w z) S (probeColumn p c z)
        (recordedFourth p (C : Set (Word I p)) (Pi.single w 1)) S := by
    rw [rotate13_tensor, hU]
    change undoFirst p c *ᵥ (_ *ᵥ headTensor p ψ T S
      (probeColumn p c z) (Pi.single w 1) S) = _
    rw [preparedControl_eigen_slice p _ D ψ S _ S w _
      (fun y t _ => probeColumn_eigen p c z y t), undoFirst_tensor, hInv]
  change (∑ w : Word I p, ∑ z : Word I p, (β z * γ (w - z)) •
    (undoFirst p c *ᵥ
      (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
        (rotate13 p c *ᵥ headTensor p ψ S S (Pi.single z 1) (Pi.single w 1) S)))) = _
  simp only [hslice]
  funext ⟨⟨⟨⟨⟨⟨r, b⟩, e'⟩, a⟩, y⟩, w⟩, bank⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ j : Word I p, ∑ z : Word I p, β z * γ (j - z) *
    (ψ r * firstAfterProbes p C j z a * S b * probeColumn p c z y *
      recordedFourth p (C : Set (Word I p)) (Pi.single j 1) w bank * S e')) = _
  rw [Finset.sum_eq_single w]
  · have he : recordedFourth p (C : Set (Word I p)) (Pi.single w 1) w bank =
        recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank := by
      simp [recordedFourth]
    rw [he]
    change _ = ψ r * S b * (∑ z, β z * γ (w - z) * firstAfterProbes p C w z a *
      probeColumn p c z y) * recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank * S e'
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · intro j _ hj
    simp [recordedFourth, Pi.single_eq_of_ne hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The full factory with both independently supplied resources. -/
noncomputable def factoryWithProbes (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (β γ : Word I p → ℂ) (f : Word I p) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (beforeTail p α ha h₀ d (attachHeadWithProbes p R α ha h₀ e β γ))

/-- Apply the actual paired hardware predicate and elementary
replacement to the simultaneous amplitude. -/
theorem factoryWithProbes_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    factoryWithProbes p R α ha h₀ e β γ f *ᵥ ψ =
      Matrix.basisInclusion (coherentImage p C D) *ᵥ fun x =>
        if (fun _ : I => PairedReplacement.reject p C D x.2) = f
        then simultaneousTailKet p α ha h₀ d β γ ψ x else 0 :=
  afterTail_mulVec p α h₀ d _ ψ _ (beforeTail_simultaneous_mulVec p α ha h₀ e hm β γ ψ) f

/-- The factor at a fixed recorded row when the reference amplitude
there is one. -/
noncomputable def simultaneousOutputCoefficient (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β γ : Word I p → ℂ) (f : Word I p)
    (x : TailInput R I p) : ℂ :=
  if (fun _ : I => PairedReplacement.reject p (zeroLabelCode α h₀ d)
    (reedSolomon α (2 * d + 1)) x.2) = f
  then simultaneousTailKet p α ha h₀ d β γ (fun _ => 1) x else 0

theorem factoryWithProbes_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) (x : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    (factoryWithProbes p R α ha h₀ e β γ f *ᵥ ψ) (J x) =
      ψ x.1.1.1.1.1 * simultaneousOutputCoefficient p α ha h₀ d β γ f x := by
  dsimp only
  let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
    (reedSolomon α (2 * d + 1) : Set (Word I p))
  rw [factoryWithProbes_mulVec p α ha h₀ e hm, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single x]
  · change Matrix.basisInclusion J (J x) x * _ = _
    have hj : Matrix.basisInclusion J (J x) x = 1 := by
      change (if J x = J x then (1 : ℂ) else 0) = 1
      exact ite_eq_left rfl
    rw [hj, one_mul, simultaneousOutputCoefficient]
    split_ifs
    · simp only [simultaneousTailKet, one_mul]
      ring
    · rw [mul_zero]
  · intro y _ hy
    change (if J x = J y then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right (fun h => hy (J.injective h).symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The full unnormalized density entry, with reference coherences
and the two independent coherent probe changes. -/
theorem factoryWithProbes_map_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β γ : Word I p → ℂ) (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let A := simultaneousOutputCoefficient p α ha h₀ d β γ f
    (KrausFamily.single (factoryWithProbes p R α ha h₀ e β γ f)).map ρ (J x) (J y) =
      A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) := by
  dsimp only
  let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
    (reedSolomon α (2 * d + 1) : Set (Word I p))
  let A := simultaneousOutputCoefficient (R := R) p α ha h₀ d β γ f
  let B := factoryWithProbes p R α ha h₀ e β γ f
  have hB (z : TailInput R I p) (r : R) : B (J z) r =
      if z.1.1.1.1.1 = r then A z else 0 := by
    have h := factoryWithProbes_on_image p α ha h₀ e hm β γ (Pi.single r 1) f z
    rw [Matrix.mulVec_single_one] at h
    change B (J z) r = _ at h
    rw [h]
    by_cases hr : z.1.1.1.1.1 = r <;> simp [A, hr]
  exact reference_row_map B ρ (J x) (J y) _ _ _ _ (hB x) (hB y)

end FTQCLean.AharonovBenOr.PreparedFactory
