/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryFourthExpansion
import FTQCLean.FT.AharonovBenOr.PolynomialCorrectionRange

/-!
# The five-block branch with a coherent fourth resource

Conditioning a ket amplitude on a fourth word produces a third ket
supported on the zero-label code. In the published Fourier basis it is
translation invariant along the complementary code, without requiring
uniformity on that code. Both prepared output blocks are thus clean
throughout the final paired test and elementary swap.
-/

open Matrix FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (TailReference R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output (TailReference R I p) I p) := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (PairedReplacement.Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance

/-- Block three at a fixed output word of the literal third-to-fourth
SUM, followed by the weighted Fourier on block three. -/
noncomputable def rotatedThirdSlice (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ) (w : Word I p) : Word I p → ℂ :=
  (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
    (fun z => syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup z * β (w - z))

/-- The weighted Fourier of any ket supported on the zero-label code
is invariant under translations from its weighted annihilator. -/
theorem zeroLabelFourier_invariant_of_lt (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hd : d < Fintype.card I)
    (k : Word I p → ℂ) (hk : ∀ x, k x ≠ 0 → x ∈ zeroLabelCode α h₀ d)
    (y t : Word I p) (ht : t ∈ reedSolomon α (Fintype.card I - d)) :
    let F := (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op
    (F *ᵥ k) (y - t) = (F *ᵥ k) y := by
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (Fintype.card I - d)
  let c := polynomialFourierWeights p α ha h₀
  have ho : ∀ t ∈ D, ∀ x ∈ C, x ⬝ᵥ weightedFourierWord c t = 0 := by
    intro u hu
    exact (weightedAnnihilator_iff_reedSolomon α ha h₀ hd u).mpr hu
  have hs (x : Unit × Word I p) (hx : (1 : ℂ) * k x.2 ≠ 0) : x.2 ∈ C :=
    hk x.2 (by simpa only [one_mul] using hx)
  have hi := referenceFourier_invariant_of_support (R := Unit) c D C ho
    (fun x => (1 : ℂ) * k x.2) hs () (y - t) t ht
  rw [sub_add_cancel, referenceWeightedFourier,
    show (fun x : Unit × Word I p => (1 : ℂ) * k x.2) = Matrix.vecKronecker (fun _ => 1) k
      from rfl,
    Matrix.kronecker_mulVec_vecKronecker (1 : Matrix Unit Unit ℂ) _ (fun _ => 1) k,
    Matrix.one_mulVec] at hi
  simpa only [Matrix.vecKronecker_apply, one_mul, c] using hi.symm

/-- The weighted Fourier of any ket supported on the zero-label code
is invariant under translations from its weighted annihilator. -/
theorem zeroLabelFourier_invariant (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1)
    (k : Word I p → ℂ) (hk : ∀ x, k x ≠ 0 → x ∈ zeroLabelCode α h₀ d)
    (y t : Word I p) (ht : t ∈ reedSolomon α (2 * d + 1)) :
    let F := (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op
    (F *ᵥ k) (y - t) = (F *ᵥ k) y := by
  refine zeroLabelFourier_invariant_of_lt p α ha h₀ (by omega) k hk y t ?_
  rwa [show Fintype.card I - d = 2 * d + 1 by omega]

theorem rotatedThirdSlice_invariant_of_lt (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hd : d < Fintype.card I)
    (β : Word I p → ℂ) (w y t : Word I p) (ht : t ∈ reedSolomon α (Fintype.card I - d)) :
    rotatedThirdSlice p α ha h₀ d β w (y - t) = rotatedThirdSlice p α ha h₀ d β w y := by
  apply zeroLabelFourier_invariant_of_lt p α ha h₀ hd _ _ y t ht
  intro x hx
  by_contra hn
  have hz : syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup x = 0 := ite_eq_right hn
  exact hx (by rw [hz, zero_mul])

theorem rotatedThirdSlice_invariant (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (w y t : Word I p) (ht : t ∈ reedSolomon α (2 * d + 1)) :
    rotatedThirdSlice p α ha h₀ d β w (y - t) = rotatedThirdSlice p α ha h₀ d β w y := by
  apply rotatedThirdSlice_invariant_of_lt (d := d) p α ha h₀ (by omega) β w y t
  rwa [show Fintype.card I - d = 2 * d + 1 by omega]

/-- The clean third and fourth resources give the complementary
code ket in each nonzero fourth-word slice. -/
theorem rotatedThirdSlice_clean (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hd : d < Fintype.card I) (w : Word I p) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    rotatedThirdSlice p α ha h₀ d S w =
      S w • syndromeTarget (reedSolomon α (Fintype.card I - d)).toAddSubgroup := by
  intro S
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  have hU : (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ S =
      syndromeTarget (reedSolomon α (Fintype.card I - d)).toAddSubgroup := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  have hket : (fun x => S x * S (w - x)) = S w • S := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ C
    · have he : S (w - x) = S w := by
        simpa only [shifted_zero] using shifted_sub p C 0 w x hx
      rw [he, mul_comm]
    · have hz : S x = 0 := ite_eq_right hx
      rw [hz, zero_mul, mul_zero]
  change (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
    (fun x => S x * S (w - x)) = _
  rw [hket, Matrix.mulVec_smul, hU]

/-- A phase on the fourth resource contributes its character on the
retained fourth word and the opposite phase on block three. After the
weighted Fourier, the third probe is a translated code ket. -/
theorem rotatedThirdSlice_phase (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (z w : Word I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let c := polynomialFourierWeights p α ha h₀
    rotatedThirdSlice p α ha h₀ d (syndromePhaseError p z *ᵥ syndromeTarget C) w =
      (syndromeTarget C w * ∏ i, QuditPauli.phaseChar p (z i * w i)) •
        shifted p D (weightedFourierPhaseShift p c (-z)) := by
  dsimp only
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let c := polynomialFourierWeights p α ha h₀
  let S := syndromeTarget C
  let γ := fun z x : Word I p => ∏ i, QuditPauli.phaseChar p (z i * x i)
  have hU : (weightedFourierCircuit p c).op *ᵥ S = syndromeTarget D := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm
  have hinput : (fun x => S x * (syndromePhaseError p z *ᵥ S) (w - x)) =
      (S w * γ z w) • (syndromePhaseError p (-z) *ᵥ S) := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, syndromePhaseError, syndromePhaseError,
      Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    change S x * (γ z (w - x) * S (w - x)) = S w * γ z w * (γ (-z) x * S x)
    by_cases hx : x ∈ C
    · have hshift : S (w - x) = S w := by
        simpa only [shifted_zero] using shifted_sub p C 0 w x hx
      have hγ : γ z (w - x) = γ z w * γ (-z) x := by
        dsimp only [γ]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        change z i * (w i - x i) = z i * w i + -z i * x i
        ring
      rw [hshift, hγ]
      ring
    · have hz : S x = 0 := ite_eq_right hx
      simp [hz]
  change (weightedFourierCircuit p c).op *ᵥ (fun x => S x *
    (syndromePhaseError p z *ᵥ S) (w - x)) = _
  rw [hinput, Matrix.mulVec_smul, Matrix.mulVec_mulVec, weightedFourierCircuit_phaseError,
    ← Matrix.mulVec_mulVec, hU, forwardMatrix_mulVec]
  funext y
  change (S w * γ z w) * syndromeTarget D
      ((Equiv.addRight (weightedFourierPhaseShift p c (-z))).symm y) =
    (S w * γ z w) * syndromeTarget D (y - weightedFourierPhaseShift p c (-z))
  rw [Equiv.addRight_symm_apply, sub_eq_add_neg]

/-- Amplitudes on the two detector words, the fourth word and the
preliminary bank. These do not depend on first or spare coordinates. -/
noncomputable def coherentProbeAmplitude (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ) (raw : PairedReplacement.Probe I p)
    (w : Word I p) (bank : PreBank I p) : ℂ :=
  let C := zeroLabelCode α h₀ d
  syndromeTarget C.toAddSubgroup (fun i => raw (false, i)) *
    rotatedThirdSlice p α ha h₀ d β w (fun i => raw (true, i)) *
    recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank

/-- First and spare are both prepared zero-label amplitudes. All
dependence on the arbitrary fourth resource is in other wires. -/
noncomputable def coherentTailKet (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ) (ψ : R → ℂ) : TailInput R I p → ℂ :=
  fun x =>
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    let ref := x.1.1.1
    ψ ref.1.1 * S x.1.1.2 *
      coherentProbeAmplitude p α ha h₀ d β x.2 ref.1.2 ref.2 * S x.1.2

/-- Exact clean first and fifth factors before the paired compiler,
on the literal physical circuit with an arbitrary fourth ket. -/
theorem beforeTail_coherentFourth_mulVec_of_lt (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (β : Word I p → ℂ) (ψ : R → ℂ) :
    beforeTail p α ha h₀ d (attachHeadWithFourth p R α ha h₀ e β) *ᵥ ψ =
      coherentTailKet p α ha h₀ d β ψ ∘ tailLayout p := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let c := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p c
  have hU : U.op *ᵥ S = T := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  have hInv : U.adjoint.op *ᵥ T = S := by
    have hu : U.opᴴ * U.op = 1 := Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
    rw [← hU, Matrix.mulVec_mulVec, QuantumCircuit.UnitaryCircuit.op_adjoint, hu, Matrix.one_mulVec]
  have hsupport (x : Word I p) (hx : x ∉ C) : S x = 0 := ite_eq_right hx
  rw [beforeTail]
  simp only [← Matrix.mulVec_mulVec, attachHeadWithFourth_mulVec]
  change undoFirst p c *ᵥ (_ *ᵥ (rotate13 p c *ᵥ
    (sum34 p *ᵥ (sum12 p *ᵥ headTensor p ψ S S S β S)))) = _
  rw [sum12_tensor p C ψ S S β S hsupport, sum34_tensor_slices]
  simp only [Matrix.mulVec_sum]
  have hslice (w : Word I p) :
      undoFirst p c *ᵥ
        (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
          (rotate13 p c *ᵥ headTensor p ψ S S (fun z => S z * β (w - z)) (Pi.single w 1) S)) =
      liveTensor p ψ S S (rotatedThirdSlice p α ha h₀ d β w)
        (recordedFourth p (C : Set (Word I p)) (Pi.single w 1)) S := by
    rw [rotate13_tensor, hU]
    change undoFirst p c *ᵥ (_ *ᵥ headTensor p ψ T S
      (rotatedThirdSlice p α ha h₀ d β w) (Pi.single w 1) S) = _
    rw [preparedControl_invariant p _ D ψ S _ _ S
      (fun y t ht => rotatedThirdSlice_invariant_of_lt p α ha h₀ hd β w y t ht),
      undoFirst_tensor, hInv]
  change (∑ w : Word I p, undoFirst p c *ᵥ
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
      (rotate13 p c *ᵥ headTensor p ψ S S (fun z => S z * β (w - z)) (Pi.single w 1) S))) = _
  simp only [hslice]
  funext ⟨⟨⟨⟨⟨⟨r, b⟩, e'⟩, a⟩, y⟩, w⟩, bank⟩
  rw [Finset.sum_apply]
  change (∑ j : Word I p, ψ r * S a * S b * rotatedThirdSlice p α ha h₀ d β j y *
    recordedFourth p (C : Set (Word I p)) (Pi.single j 1) w bank * S e') = _
  rw [Finset.sum_eq_single w]
  · have he : recordedFourth p (C : Set (Word I p)) (Pi.single w 1) w bank =
        recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank := by
      simp [recordedFourth]
    rw [he]
    change _ = ψ r * S a * (S b * rotatedThirdSlice p α ha h₀ d β w y *
      recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank) * S e'
    ring
  · intro j _ hj
    simp [recordedFourth, Pi.single_eq_of_ne hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Exact clean first and fifth factors before the paired compiler,
on the literal physical circuit with an arbitrary fourth ket. -/
theorem beforeTail_coherentFourth_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ψ : R → ℂ) :
    beforeTail p α ha h₀ d (attachHeadWithFourth p R α ha h₀ e β) *ᵥ ψ =
      coherentTailKet p α ha h₀ d β ψ ∘ tailLayout p :=
  beforeTail_coherentFourth_mulVec_of_lt p α ha h₀ e (by omega) β ψ

/-- The actual elementary output embedding, including both predicate
banks and the clean swap scratch. -/
noncomputable def coherentImage (C D : Set (Word I p)) : TailInput R I p ↪ TailOutput R I p :=
  (PairedReplacement.replaced p C D).trans (ElementaryReplacement.appendScratch p)

/-- The native two-bank compiler, elementary controlled swap, and
report projection on a supplied input to the paired tail. -/
noncomputable def elementaryTail (C D : Set (Word I p)) (f : Word I p)
    (M : Matrix (WithPreBank R I p) R ℂ) : Matrix (TailOutput R I p) R ℂ :=
  ElementaryReplacement.replacementBranch p (TailReference R I p) C D f *
    M.submatrix (tailLayout p).symm id

/-- Apply the actual shared-coordinate predicate and elementary
replacement to a proved input amplitude in the physical layout. -/
theorem elementaryTail_mulVec (C D : Set (Word I p))
    (M : Matrix (WithPreBank R I p) R ℂ) (ψ : R → ℂ) (φ : TailInput R I p → ℂ)
    (hφ : M *ᵥ ψ = φ ∘ tailLayout p) (f : Word I p) :
    elementaryTail p C D f M *ᵥ ψ =
      Matrix.basisInclusion (coherentImage p C D) *ᵥ fun x =>
        if (fun _ : I => PairedReplacement.reject p C D x.2) = f
        then φ x else 0 := by
  have hM : (M.submatrix (tailLayout p).symm id) *ᵥ ψ =
      φ := by
    rw [show (id : R → R) = Equiv.refl R from rfl, Matrix.submatrix_mulVec_equiv]
    change (M *ᵥ ψ) ∘ (tailLayout p).symm = _
    rw [hφ]
    funext x
    change φ (tailLayout p ((tailLayout p).symm x)) = _
    rw [Equiv.apply_symm_apply]
  rw [elementaryTail, ← Matrix.mulVec_mulVec, hM,
    ElementaryReplacement.replacementBranch_eq,
    PairedReplacement.replacementBranch_eq, ← Matrix.mul_assoc,
    Matrix.basisInclusion_mul_basisInclusion, ← Matrix.mulVec_mulVec]
  congr 1
  funext x
  rw [Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- Apply the actual shared-coordinate predicate and elementary
replacement to a proved input amplitude in the physical layout. -/
theorem afterTail_mulVec (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ)
    (M : Matrix (WithPreBank R I p) R ℂ) (ψ : R → ℂ) (φ : TailInput R I p → ℂ)
    (hφ : M *ᵥ ψ = φ ∘ tailLayout p) (f : Word I p) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    afterTail p α h₀ d f M *ᵥ ψ =
      Matrix.basisInclusion (coherentImage p C D) *ᵥ fun x =>
        if (fun _ : I => PairedReplacement.reject p C D x.2) = f
        then φ x else 0 :=
  elementaryTail_mulVec p _ _ M ψ φ hφ f

/-- Exact amplitudes for an arbitrary fourth resource. -/
theorem factoryWithFourth_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    factoryWithFourth p R α ha h₀ e β f *ᵥ ψ =
      Matrix.basisInclusion (coherentImage p C D) *ᵥ fun x =>
        if (fun _ : I => PairedReplacement.reject p C D x.2) = f
        then coherentTailKet p α ha h₀ d β ψ x else 0 :=
  afterTail_mulVec p α h₀ d _ ψ _ (beforeTail_coherentFourth_mulVec p α ha h₀ e hm β ψ) f

/-- The two outgoing blocks have their exact prepared amplitudes in
every surviving final flag sector. In the rejection sector the
elementary layer exchanges the two identical factors. -/
theorem factoryWithFourth_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) (x : TailInput R I p) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    let S := syndromeTarget C.toAddSubgroup
    let o := coherentImage (R := R) p (C : Set (Word I p)) (D : Set (Word I p)) x
    let r := x.1.1.1
    (factoryWithFourth p R α ha h₀ e β f *ᵥ ψ) o =
      if (fun _ : I => PairedReplacement.reject p C D x.2) = f then
        ψ r.1.1 * S o.1.1.1.1.2 *
          coherentProbeAmplitude p α ha h₀ d β x.2 r.1.2 r.2 * S o.1.1.1.2
      else 0 := by
  dsimp only
  rw [factoryWithFourth_mulVec p α ha h₀ e hm, Matrix.mulVec, dotProduct]
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let J := coherentImage (R := R) p (C : Set (Word I p)) (D : Set (Word I p))
  rw [Finset.sum_eq_single x]
  · change Matrix.basisInclusion J (J x) x * _ = _
    have hj : Matrix.basisInclusion J (J x) x = 1 := by
      change (if J x = J x then (1 : ℂ) else 0) = 1
      exact ite_eq_left rfl
    rw [hj, one_mul]
    split_ifs
    · obtain ⟨⟨⟨r, a⟩, spare⟩, raw⟩ := x
      have ho := PairedReplacement.replaced_blocks p (C : Set (Word I p))
        (D : Set (Word I p)) r a spare raw
      have hfirst := congrArg (fun z => z.1.2) ho
      have hspare := congrArg Prod.snd ho
      change (J (((r, a), spare), raw)).1.1.1.1.2 =
        (if PairedReplacement.reject p C D raw = 1 then spare else a) at hfirst
      change (J (((r, a), spare), raw)).1.1.1.2 =
        (if PairedReplacement.reject p C D raw = 1 then a else spare) at hspare
      rw [hfirst, hspare]
      by_cases hr : PairedReplacement.reject p C D raw = 1
      · simp only [ite_eq_left hr, coherentTailKet]
        ring
      · simp only [ite_eq_right hr, coherentTailKet]
    · rfl
  · intro y _ hy
    change (if J x = J y then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right (fun h => hy (J.injective h).symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Rows outside the elementary recorded image have zero amplitude. -/
theorem factoryWithFourth_off_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) (o : TailOutput R I p)
    (ho : o ∉ Set.range (coherentImage p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p)))) :
    (factoryWithFourth p R α ha h₀ e β f *ᵥ ψ) o = 0 := by
  rw [factoryWithFourth_mulVec p α ha h₀ e hm, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  change (if o = coherentImage p (zeroLabelCode α h₀ d : Set (Word I p))
    (reedSolomon α (2 * d + 1) : Set (Word I p)) x then (1 : ℂ) else 0) * _ = 0
  rw [ite_eq_right (fun h => ho ⟨x, h.symm⟩), zero_mul]

/-- Every output amplitude with first block outside the zero-label
code vanishes, for every final record and every fourth resource. -/
theorem factoryWithFourth_zero_of_first_notMem (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) (o : TailOutput R I p)
    (ho : o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d) :
    (factoryWithFourth p R α ha h₀ e β f *ᵥ ψ) o = 0 := by
  by_cases h : o ∈ Set.range (coherentImage p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p)))
  · obtain ⟨x, rfl⟩ := h
    rw [factoryWithFourth_on_image p α ha h₀ e hm]
    have hz : syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
        ((coherentImage p (zeroLabelCode α h₀ d : Set (Word I p))
          (reedSolomon α (2 * d + 1) : Set (Word I p))) x).1.1.1.1.2 = 0 := ite_eq_right ho
    split_ifs <;> simp [hz]
  · exact factoryWithFourth_off_image p α ha h₀ e hm β ψ f o h

/-- A physical fourth preparation replacement cannot put the first
block outside the zero-label code or give it a distorted codeword
amplitude. This coefficient includes both actual flag records. -/
noncomputable def coherentOutputCoefficient (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ) (f : Word I p)
    (x : TailInput R I p) : ℂ :=
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let S := syndromeTarget C.toAddSubgroup
  let o := coherentImage (R := R) p (C : Set (Word I p)) (D : Set (Word I p)) x
  let r := x.1.1.1
  if (fun _ : I => PairedReplacement.reject p C D x.2) = f then
    S o.1.1.1.1.2 * coherentProbeAmplitude p α ha h₀ d β x.2 r.1.2 r.2 * S o.1.1.1.2
  else 0

/-- Exact unnormalized density entries for a fixed record and any
live reference. It applies to arbitrary local replacements through
their physical fourth resource ket. -/
theorem factoryWithFourth_map_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    let J := coherentImage p C D
    let A := coherentOutputCoefficient p α ha h₀ d β f
    (KrausFamily.single (factoryWithFourth p R α ha h₀ e β f)).map ρ (J x) (J y) =
      A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) := by
  dsimp only
  let C : Set (Word I p) := zeroLabelCode α h₀ d
  let D : Set (Word I p) := reedSolomon α (2 * d + 1)
  let J := coherentImage (R := R) p C D
  let A := coherentOutputCoefficient (R := R) p α ha h₀ d β f
  let B := factoryWithFourth p R α ha h₀ e β f
  have hB (z : TailInput R I p) (r : R) : B (J z) r =
      if z.1.1.1.1.1 = r then A z else 0 := by
    have h := factoryWithFourth_on_image p α ha h₀ e hm β (Pi.single r 1) f z
    rw [Matrix.mulVec_single_one] at h
    change B (J z) r = _ at h
    rw [h]
    by_cases hz : (fun _ : I => PairedReplacement.reject p C D z.2) = f <;>
      by_cases hr : z.1.1.1.1.1 = r <;> simp [A, C, D, coherentOutputCoefficient, hz, hr]
  change (KrausFamily.single B).map ρ (J x) (J y) = _
  rw [KrausFamily.map_single, Matrix.mul_apply, Finset.sum_eq_single y.1.1.1.1.1]
  · rw [Matrix.conjTranspose_apply, hB, ite_eq_left rfl, Matrix.mul_apply,
      Finset.sum_eq_single x.1.1.1.1.1]
    · rw [hB, ite_eq_left rfl]
    · intro r _ hr
      rw [hB, ite_eq_right hr.symm, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro r _ hr
    rw [Matrix.conjTranspose_apply, hB, ite_eq_right hr.symm, star_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The full fixed-record density formula for an arbitrary operator
on the ports of a physical fourth-preparation SUM. A valid native
cut is the one used by `fourthReplacement_boundary`. -/
theorem replacementBranch_map_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
    (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    let J := coherentImage p C D
    let β := fourthReplacement p e before after g K
    let A := coherentOutputCoefficient p α ha h₀ d β f
    (KrausFamily.single (replacementBranchLinear p R α ha h₀ e before after g f K)).map ρ
        (J x) (J y) = A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) := by
  dsimp only
  rw [replacementBranchLinear_apply]
  exact factoryWithFourth_map_on_image p α ha h₀ e hm
    (fourthReplacement p e before after g K) ρ f x y

end FTQCLean.AharonovBenOr.PreparedFactory
