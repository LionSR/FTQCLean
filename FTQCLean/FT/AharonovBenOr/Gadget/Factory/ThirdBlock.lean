/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FourthBlock

/-!
# Back-action of faults in the third resource block

Faults in the seed Fourier layer and in the probe resources, and an accepted branch with nonzero
back-action.
-/

/-!
## Located replacements in the polynomial seed Fourier layer

The replacement acts on exactly one occupied seed site. The ideal
onsite factors at all other sites and the chronological fill remain
physical. Even an arbitrary replacement leaves the resource
supported on the zero-label code.
-/

section

open Matrix Finset QuantumCircuit FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

/-- The unaffected onsite factors in the blank-input seed column. -/
noncomputable def otherSeedFactors (e : Fin d ↪ I) (j : Fin d) (x : Word I p) : ℂ :=
  ∏ i ∈ univ.erase (e j),
    (if i ∈ Set.range e then weightedFourier p 1 else 1) (x i) 0

/-- One literal onsite replacement, expressed on the blank input. -/
noncomputable def seedReplacementColumn (e : Fin d ↪ I) (j : Fin d)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (x : Word I p) : ℂ :=
  K (x (e j)) 0 * otherSeedFactors p e j x

theorem seedReplacementColumn_eq (e : Fin d ↪ I) (j : Fin d)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (x : Word I p) :
    seedReplacementColumn p e j K x =
      (Matrix.piKronecker (fun i => if i = e j then K else
        if i ∈ Set.range e then weightedFourier p 1 else 1)) x 0 := by
  rw [Matrix.piKronecker_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (e j))]
  simp only [seedReplacementColumn, otherSeedFactors, Pi.zero_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [ite_eq_right (Finset.mem_erase.mp hi).1]

/-- Putting the ideal local gate back recovers the verified seed
Fourier layer's exact blank-input column. -/
theorem seedReplacementColumn_ideal (e : Fin d ↪ I) (j : Fin d) (x : Word I p) :
    seedReplacementColumn p e j (weightedFourier p 1) x =
      (FifthPreparation.seedFourier p e).op x 0 := by
  rw [seedReplacementColumn_eq, FifthPreparation.seedFourier, UnitaryCircuit.op_onsite]
  congr 1
  funext i
  by_cases hi : i = e j
  · subst i
    simp [show e j ∈ Set.range e from ⟨j, rfl⟩]
  · rw [ite_eq_right hi]

/-- The actual native fill following the replaced onsite location. -/
noncomputable def seedReplacementLinear (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : Fin d) :
    Matrix (ZMod p) (ZMod p) ℂ →ₗ[ℂ] (Word I p → ℂ) where
  toFun K := eval ((ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)).map
    FeedbackGate.addressed) *ᵥ seedReplacementColumn p e j K
  map_add' K L := by
    rw [show seedReplacementColumn p e j (K + L) =
      seedReplacementColumn p e j K + seedReplacementColumn p e j L from
      funext fun x => add_mul (K (x (e j)) 0) (L (x (e j)) 0) _]
    rw [Matrix.mulVec_add]
  map_smul' c K := by
    rw [RingHom.id_apply, show seedReplacementColumn p e j (c • K) =
      c • seedReplacementColumn p e j K from
      funext fun x => mul_assoc c (K (x (e j)) 0) _]
    rw [Matrix.mulVec_smul]

theorem seedReplacement_supported (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (j : Fin d) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (y : Word I p) (hy : seedReplacementLinear p α ha h₀ e j K y ≠ 0) :
    y ∈ zeroLabelCode α h₀ d := by
  let gs := ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)
  let P := FeedbackGate.schedulePerm gs
  change (eval (gs.map FeedbackGate.addressed) *ᵥ seedReplacementColumn p e j K) y ≠ 0 at hy
  rw [FeedbackGate.eval_addressed] at hy
  have hperm : (Qudit.permMatrix P *ᵥ seedReplacementColumn p e j K) y =
      seedReplacementColumn p e j K (P.symm y) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [Qudit.permMatrix_apply, ← P.symm_apply_eq, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hperm] at hy
  have hnon (i : I) (hi : i ∉ Set.range e) : P.symm y i = 0 := by
    by_contra hn
    apply hy
    have hi' : i ∈ (univ : Finset I).erase (e j) :=
      Finset.mem_erase.mpr ⟨fun he => hi ⟨j, he.symm⟩, Finset.mem_univ _⟩
    have hz : otherSeedFactors p e j (P.symm y) = 0 := by
      apply Finset.prod_eq_zero hi'
      rw [ite_eq_right hi, Matrix.one_apply, ite_eq_right hn]
    simp [seedReplacementColumn, hz]
  have he := ZeroLabelEncoder.schedule_on_seeds α ha h₀ e (P.symm y) hnon
  change P (P.symm y) = _ at he
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  exact ZeroLabelEncoder.encode_mem α ha h₀ e _

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Back-action of a third-block preparation fault

At a fixed fourth record, the third output of the SUM is supported on
a coset of the zero-label code. Its Fourier image is an eigenvector
for allowed translations. The accepted preliminary flag transfers
the eigenphase to the first block. In the original basis this is a
dit translation, with distance controlled by the literal predicate.
-/

section

open Matrix FTQCLean.ReversibleArithmetic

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

/-- The onsite phase character arising from a dit translation. -/
noncomputable def factoryClock (c : I → (ZMod p)ˣ) (w y : Word I p) : ℂ :=
  ∏ i, QuditPauli.phaseChar p (((c i : ZMod p) * w i) * y i)

omit [DecidableEq I] in
private theorem factoryClock_sub (c : I → (ZMod p)ˣ) (w y t : Word I p) :
    factoryClock p c w (y - t) = factoryClock p c (-w) t * factoryClock p c w y := by
  rw [factoryClock, factoryClock, factoryClock, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← AddChar.map_add_eq_mul]
  congr 1
  change (c i : ZMod p) * w i * (y i - t i) =
    (c i : ZMod p) * (-w i) * t i + (c i : ZMod p) * w i * y i
  ring

/-- Use the previously verified phase convention on an arbitrary ket. -/
theorem Fourier_shift_apply (c : I → (ZMod p)ˣ) (w : Word I p) (ψ : Word I p → ℂ) :
    (weightedFourierCircuit p c).op *ᵥ (fun x => ψ (x - w)) =
      fun y => factoryClock p c w y * ((weightedFourierCircuit p c).op *ᵥ ψ) y := by
  have h : (fun x => ψ (x - w)) = forwardMatrix (Equiv.addRight w) *ᵥ ψ := by
    rw [forwardMatrix_mulVec]
    funext x
    rw [Equiv.addRight_symm_apply, sub_eq_add_neg]
  rw [h, Matrix.mulVec_mulVec, FlaggedCoupling.weightedFourier_ditShift,
    ← Matrix.mulVec_mulVec]
  funext y
  rw [syndromePhaseError, Matrix.mulVec_diagonal]
  rfl

/-- Third Fourier amplitudes after SUM into an ideal fourth resource. -/
noncomputable def thirdFaultSlice (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ) (w : Word I p) : Word I p → ℂ :=
  (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
    (fun z => β z * syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup (w - z))

/-- The shift of the coset center supplies the eigenphase. -/
theorem thirdFaultSlice_eigen_of_lt (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hd : d < Fintype.card I)
    (β : Word I p → ℂ) (w y t : Word I p) (ht : t ∈ reedSolomon α (Fintype.card I - d)) :
    thirdFaultSlice p α ha h₀ d β w (y - t) =
      factoryClock p (polynomialFourierWeights p α ha h₀) (-w) t *
        thirdFaultSlice p α ha h₀ d β w y := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let c := polynomialFourierWeights p α ha h₀
  let k : Word I p → ℂ := fun z => β (z + w) * syndromeTarget C (-z)
  have hk (x : Word I p) (hx : k x ≠ 0) : x ∈ zeroLabelCode α h₀ d := by
    by_contra hn
    have hneg : -x ∉ C := by
      intro h
      apply hn
      change x ∈ C
      simpa only [neg_neg] using C.neg_mem h
    have hz : syndromeTarget C (-x) = 0 := ite_eq_right hneg
    exact hx (by simp [k, hz])
  have he : (fun z => β z * syndromeTarget C (w - z)) = fun z => k (z - w) := by
    funext z
    simp only [k, sub_add_cancel, neg_sub]
  rw [thirdFaultSlice, he, Fourier_shift_apply]
  dsimp only
  rw [factoryClock_sub, zeroLabelFourier_invariant_of_lt p α ha h₀ hd k hk y t ht]
  ring

/-- The shift of the coset center supplies the eigenphase. -/
theorem thirdFaultSlice_eigen (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (w y t : Word I p) (ht : t ∈ reedSolomon α (2 * d + 1)) :
    thirdFaultSlice p α ha h₀ d β w (y - t) =
      factoryClock p (polynomialFourierWeights p α ha h₀) (-w) t *
        thirdFaultSlice p α ha h₀ d β w y := by
  apply thirdFaultSlice_eigen_of_lt (d := d) p α ha h₀ (by omega) β w y t
  rwa [show Fintype.card I - d = 2 * d + 1 by omega]

/-- The output first ket is shifted by the negative fourth word if
the preliminary bank enables the coupling. -/
noncomputable def firstAfterThird (C : AddSubgroup (Word I p)) (w : Word I p) : Word I p → ℂ :=
  if PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0
  then shifted p C (-w) else syndromeTarget C

/-- Attach four ideal resources and a supplied third ket. -/
noncomputable def attachHeadWithThird (R : Type) [DecidableEq R] (α : Word I p)
    (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (β : Word I p → ℂ) :
    Matrix (Head R I p) R ℂ :=
  let a : Word I p → ℂ := fun x => FifthPreparation.preparationOp p α ha h₀ e x 0
  fun t r => headTensor p (fun s => if s = r then 1 else 0) a a β a a t

private theorem attachHeadWithThird_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (β : Word I p → ℂ) (ψ : R → ℂ) :
    attachHeadWithThird p R α ha h₀ e β *ᵥ ψ =
      let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
      headTensor p ψ S S β S S := by
  have hket : (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero]
    exact congrFun (labelZero_eq p α h₀ d) x
  rw [attachHeadWithThird, hket]
  funext t
  simp only [Matrix.mulVec, dotProduct, headTensor, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Exact pre-predicate amplitudes, with the fourth word and
preliminary bank live. -/
noncomputable def thirdTailKet (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ)
    (ψ : R → ℂ) (x : TailInput R I p) : ℂ :=
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let S := syndromeTarget C
  let r := x.1.1.1
  ψ r.1.1 * firstAfterThird p C r.1.2 x.1.1.2 * S (fun i => x.2 (false, i)) *
    thirdFaultSlice p α ha h₀ d β r.1.2 (fun i => x.2 (true, i)) *
    recordedFourth p (C : Set (Word I p)) (fun _ => 1) r.1.2 r.2 * S x.1.2

theorem beforeTail_third_mulVec_of_lt (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (β : Word I p → ℂ) (ψ : R → ℂ) :
    beforeTail p α ha h₀ d (attachHeadWithThird p R α ha h₀ e β) *ᵥ ψ =
      thirdTailKet p α ha h₀ d β ψ ∘ tailLayout p := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let c := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p c
  have hU : U.op *ᵥ S = T := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  have hu : U.adjoint.op * U.op = 1 := by
    rw [QuantumCircuit.UnitaryCircuit.op_adjoint]
    exact Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  have hInv (w : Word I p) : U.adjoint.op *ᵥ
      (fun x => if PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0 then
        factoryClock p c (-w) x * T x else T x) = firstAfterThird p C w := by
    by_cases h : PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 0
    · simp only [h, ite_true, firstAfterThird]
      rw [← hU, ← Fourier_shift_apply, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
      rfl
    · simp only [h, ite_false, firstAfterThird]
      rw [← hU, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  have hsupport (x : Word I p) (hx : x ∉ C) : S x = 0 := ite_eq_right hx
  rw [beforeTail]
  simp only [← Matrix.mulVec_mulVec, attachHeadWithThird_mulVec]
  change undoFirst p c *ᵥ (_ *ᵥ (rotate13 p c *ᵥ
    (sum34 p *ᵥ (sum12 p *ᵥ headTensor p ψ S S β S S)))) = _
  rw [sum12_tensor p C ψ S β S S hsupport, sum34_tensor_slices]
  simp only [Matrix.mulVec_sum]
  have hslice (w : Word I p) :
      undoFirst p c *ᵥ
        (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
          (rotate13 p c *ᵥ headTensor p ψ S S (fun z => β z * S (w - z)) (Pi.single w 1) S)) =
      liveTensor p ψ (firstAfterThird p C w) S (thirdFaultSlice p α ha h₀ d β w)
        (recordedFourth p (C : Set (Word I p)) (Pi.single w 1)) S := by
    rw [rotate13_tensor, hU]
    change undoFirst p c *ᵥ (_ *ᵥ headTensor p ψ T S
      (thirdFaultSlice p α ha h₀ d β w) (Pi.single w 1) S) = _
    rw [preparedControl_eigen_slice p _ D ψ S _ S w _
      (fun y t ht => thirdFaultSlice_eigen_of_lt p α ha h₀ hd β w y t ht),
      undoFirst_tensor, hInv]
  change (∑ w : Word I p, undoFirst p c *ᵥ
    (PrivateRejectionFlags.prepareAndControl p (Spectators R I p) (C : Set (Word I p)) 1 *ᵥ
      (rotate13 p c *ᵥ headTensor p ψ S S (fun z => β z * S (w - z)) (Pi.single w 1) S))) = _
  simp only [hslice]
  funext ⟨⟨⟨⟨⟨⟨r, b⟩, e'⟩, a⟩, y⟩, w⟩, bank⟩
  rw [Finset.sum_apply]
  change (∑ j : Word I p, ψ r * firstAfterThird p C j a * S b *
    thirdFaultSlice p α ha h₀ d β j y *
    recordedFourth p (C : Set (Word I p)) (Pi.single j 1) w bank * S e') = _
  rw [Finset.sum_eq_single w]
  · have he : recordedFourth p (C : Set (Word I p)) (Pi.single w 1) w bank =
        recordedFourth p (C : Set (Word I p)) (fun _ => 1) w bank := by
      simp [recordedFourth]
    rw [he]
    rfl
  · intro j _ hj
    simp [recordedFourth, Pi.single_eq_of_ne hj.symm]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem beforeTail_third_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ψ : R → ℂ) :
    beforeTail p α ha h₀ d (attachHeadWithThird p R α ha h₀ e β) *ᵥ ψ =
      thirdTailKet p α ha h₀ d β ψ ∘ tailLayout p :=
  beforeTail_third_mulVec_of_lt p α ha h₀ e (by omega) β ψ

/-- The physical factory with a supplied third resource and the
same weighted interaction, private flags and elementary replacement. -/
noncomputable def factoryWithThird (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (β : Word I p → ℂ) (f : Word I p) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (beforeTail p α ha h₀ d (attachHeadWithThird p R α ha h₀ e β))

/-- The branch filter acts on the two actual probe words. -/
theorem factoryWithThird_mulVec (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) :
    let C : Set (Word I p) := zeroLabelCode α h₀ d
    let D : Set (Word I p) := reedSolomon α (2 * d + 1)
    factoryWithThird p R α ha h₀ e β f *ᵥ ψ =
      Matrix.basisInclusion (coherentImage p C D) *ᵥ fun x =>
        if (fun _ : I => PairedReplacement.reject p C D x.2) = f
        then thirdTailKet p α ha h₀ d β ψ x else 0 :=
  afterTail_mulVec p α h₀ d _ ψ _ (beforeTail_third_mulVec p α ha h₀ e hm β ψ) f

/-- Every kept first block is a clean zero-label ket translated by
a word of weight at most one. This uses the physical preliminary
test, including the case where it disables the controlled SUM. -/
theorem firstAfterThird_radius_one (C : AddSubgroup (Word I p)) (w : Word I p) :
    ∃ u : Word I p, hammingNorm u ≤ 1 ∧ firstAfterThird p C w = shifted p C u := by
  classical
  by_cases h : ∃ c ∈ C, hammingDist c w ≤ 1
  · obtain ⟨c, hc, hw⟩ := h
    refine ⟨c - w, ?_, ?_⟩
    · rwa [← hammingDist_eq_hammingNorm_sub]
    · rw [firstAfterThird, ite_eq_left
        (PrivateRejectionFlags.reject_of_near p (C : Set (Word I p)) w c hc hw)]
      funext x
      rw [show shifted p C (c - w) x = shifted p C (-w) (x - c) by
        unfold shifted; congr 1; abel, shifted_sub p C (-w) x c hc]
  · refine ⟨0, by simp, ?_⟩
    have hf : PrivateRejectionFlags.reject p (C : Set (Word I p)) w = 1 :=
      PrivateRejectionFlags.reject_of_far p _ _ (fun c hc => lt_of_not_ge fun hw => h ⟨c, hc, hw⟩)
    simp [firstAfterThird, hf, shifted_zero]

/-- A third ket supported on the zero-label code cannot yield a
fourth word outside that code. This is the seed-replacement case. -/
theorem thirdFaultSlice_zero_of_supported (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ)
    (hβ : ∀ x, β x ≠ 0 → x ∈ zeroLabelCode α h₀ d)
    (w : Word I p) (hw : w ∉ zeroLabelCode α h₀ d) :
    thirdFaultSlice p α ha h₀ d β w = 0 := by
  have hz : (fun z => β z * syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup (w - z)) = 0 := by
    funext z
    by_cases h : β z = 0
    · simp [h]
    · have hnon : w - z ∉ (zeroLabelCode α h₀ d).toAddSubgroup := fun hmem =>
        hw (by simpa only [sub_add_cancel] using (zeroLabelCode α h₀ d).add_mem hmem (hβ z h))
      rw [show syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup (w - z) = 0 from
        ite_eq_right hnon, mul_zero]
      rfl
  rw [thirdFaultSlice, hz, Matrix.mulVec_zero]

/-- An enabled addition gives a clean first block at every fourth
word in the zero-label code. -/
theorem firstAfterThird_clean (C : AddSubgroup (Word I p)) (w : Word I p) (hw : w ∈ C) :
    firstAfterThird p C w = syndromeTarget C := by
  rw [firstAfterThird, ite_eq_left
    (PrivateRejectionFlags.reject_of_near p (C : Set (Word I p)) w w hw (by simp))]
  funext x
  simpa only [shifted, sub_zero, sub_neg_eq_add] using shifted_sub p C 0 x (-w) (C.neg_mem hw)

/-- The full retained-reference density amplitude on each recorded
branch, in the actual elementary replacement layout. -/
noncomputable def thirdOutputCoefficient (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ) (f : Word I p)
    (x : TailInput R I p) : ℂ :=
  if (fun _ : I => PairedReplacement.reject p (zeroLabelCode α h₀ d)
    (reedSolomon α (2 * d + 1)) x.2) = f then
    thirdTailKet p α ha h₀ d β (fun _ => 1) x else 0

theorem factoryWithThird_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ψ : R → ℂ) (f : Word I p) (x : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    (factoryWithThird p R α ha h₀ e β f *ᵥ ψ) (J x) =
      ψ x.1.1.1.1.1 * thirdOutputCoefficient p α ha h₀ d β f x := by
  dsimp only
  let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
    (reedSolomon α (2 * d + 1) : Set (Word I p))
  rw [factoryWithThird_mulVec p α ha h₀ e hm, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single x]
  · change Matrix.basisInclusion J (J x) x * _ = _
    have hj : Matrix.basisInclusion J (J x) x = 1 := by
      change (if J x = J x then (1 : ℂ) else 0) = 1
      exact ite_eq_left rfl
    rw [hj, one_mul, thirdOutputCoefficient]
    split_ifs
    · simp only [thirdTailKet, one_mul]
      ring
    · rw [mul_zero]
  · intro y _ hy
    change (if J x = J y then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right (fun h => hy (J.injective h).symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Exact reference entry if both rows keep only their own
reference coordinates. This avoids summing away the other outputs. -/
theorem reference_row_map {O : Type} (B : Matrix O R ℂ) (ρ : Matrix R R ℂ)
    (x y : O) (r s : R) (u v : ℂ)
    (hx : ∀ i, B x i = if r = i then u else 0)
    (hy : ∀ i, B y i = if s = i then v else 0) :
    (KrausFamily.single B).map ρ x y = u * ρ r s * star v := by
  classical
  rw [KrausFamily.map_single, Matrix.mul_apply, Finset.sum_eq_single s]
  · rw [Matrix.conjTranspose_apply, hy, ite_eq_left rfl, Matrix.mul_apply,
      Finset.sum_eq_single r]
    · rw [hx, ite_eq_left rfl]
    · intro j _ hj
      rw [hx, ite_eq_right hj.symm, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · intro j _ hj
    rw [Matrix.conjTranspose_apply, hy, ite_eq_right hj.symm, star_zero, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem factoryWithThird_map_on_image (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let A := thirdOutputCoefficient p α ha h₀ d β f
    (KrausFamily.single (factoryWithThird p R α ha h₀ e β f)).map ρ (J x) (J y) =
      A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) := by
  dsimp only
  let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
    (reedSolomon α (2 * d + 1) : Set (Word I p))
  let A := thirdOutputCoefficient (R := R) p α ha h₀ d β f
  let B := factoryWithThird p R α ha h₀ e β f
  have hB (z : TailInput R I p) (r : R) : B (J z) r =
      if z.1.1.1.1.1 = r then A z else 0 := by
    have h := factoryWithThird_on_image p α ha h₀ e hm β (Pi.single r 1) f z
    rw [Matrix.mulVec_single_one] at h
    change B (J z) r = _ at h
    rw [h]
    by_cases hr : z.1.1.1.1.1 = r <;> simp [A, hr]
  exact reference_row_map B ρ (J x) (J y) _ _ _ _ (hB x) (hB y)

/-- Everything in the kept branch other than the output first block
and the reference. In particular the physical probes remain live. -/
noncomputable def thirdAcceptedProbeCoefficient (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (β : Word I p → ℂ) (x : TailInput R I p) : ℂ :=
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let S := syndromeTarget C.toAddSubgroup
  let r := x.1.1.1
  if (fun _ : I => PairedReplacement.reject p C D x.2) = 0 then
    S (fun i => x.2 (false, i)) *
      thirdFaultSlice p α ha h₀ d β r.1.2 (fun i => x.2 (true, i)) *
      recordedFourth p (C.toAddSubgroup : Set (Word I p)) (fun _ => 1) r.1.2 r.2 * S x.1.2
  else 0

omit [Fintype R] [DecidableEq R] in
/-- The actual retained first block has a record-dependent radius-one
dit frame. If the resource is supported on the code, the zero frame
works on every record, including the zero-amplitude records. -/
theorem thirdAccepted_factor (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1)
    (β : Word I p → ℂ) (x : TailInput R I p) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    let o := coherentImage (R := R) p (C : Set (Word I p)) (D : Set (Word I p)) x
    ∃ u : Word I p, hammingNorm u ≤ 1 ∧
      ((∀ z, β z ≠ 0 → z ∈ C) → u = 0) ∧
      thirdOutputCoefficient p α ha h₀ d β 0 x =
        shifted p C.toAddSubgroup u o.1.1.1.1.2 *
          thirdAcceptedProbeCoefficient p α ha h₀ d β x := by
  classical
  dsimp only
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let w := x.1.1.1.1.2
  let J := coherentImage (R := R) p (C : Set (Word I p)) (D : Set (Word I p))
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  by_cases hf : (fun _ : I => PairedReplacement.reject p C D x.2) = 0
  · have hj : (J x).1.1.1.1.2 = x.1.1.2 := by
      have h := FifthAcceptance.replaced_accept p (C : Set (Word I p)) (D : Set (Word I p)) x hf
      change (PairedReplacement.replaced p C D x).1.1.1.2 = _
      rw [h]
      rfl
    by_cases hb : ∀ z, β z ≠ 0 → z ∈ C
    · refine ⟨0, by simp, fun _ => rfl, ?_⟩
      rw [hj]
      unfold thirdOutputCoefficient thirdAcceptedProbeCoefficient
      simp only [show (fun _ : I => PairedReplacement.reject p (zeroLabelCode α h₀ d)
        (reedSolomon α (2 * d + 1)) x.2) = 0 from hf, ite_true]
      by_cases hw : w ∈ C
      · simp only [thirdTailKet, shifted_zero, one_mul]
        rw [show firstAfterThird p (zeroLabelCode α h₀ d).toAddSubgroup x.1.1.1.1.2 =
          syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup from
          firstAfterThird_clean p C.toAddSubgroup w hw]
        ring
      · simp only [thirdTailKet]
        rw [show thirdFaultSlice p α ha h₀ d β x.1.1.1.1.2 = 0 from
          thirdFaultSlice_zero_of_supported p α ha h₀ d β hb w hw]
        simp
    · obtain ⟨u, hu, he⟩ := firstAfterThird_radius_one p C.toAddSubgroup w
      refine ⟨u, hu, fun hc => (hb hc).elim, ?_⟩
      rw [hj]
      unfold thirdOutputCoefficient thirdAcceptedProbeCoefficient thirdTailKet
      simp only [show (fun _ : I => PairedReplacement.reject p (zeroLabelCode α h₀ d)
        (reedSolomon α (2 * d + 1)) x.2) = 0 from hf, ite_true, one_mul]
      rw [show firstAfterThird p (zeroLabelCode α h₀ d).toAddSubgroup x.1.1.1.1.2 =
        shifted p (zeroLabelCode α h₀ d).toAddSubgroup u from he]
      ring
  · refine ⟨0, by simp, fun _ => rfl, ?_⟩
    simp [thirdOutputCoefficient, thirdAcceptedProbeCoefficient, C, D, hf]

/-- The exact physical branch depends linearly on the third ket. -/
noncomputable def thirdBranchLinear (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (f : Word I p) : (Word I p → ℂ) →ₗ[ℂ] Matrix (TailOutput R I p) R ℂ where
  toFun β := factoryWithThird p R α ha h₀ e β f
  map_add' u v := by
    have h : attachHeadWithThird p R α ha h₀ e (u + v) =
        attachHeadWithThird p R α ha h₀ e u + attachHeadWithThird p R α ha h₀ e v := by
      ext t r
      change attachHeadWithThird p R α ha h₀ e (u + v) t r =
        attachHeadWithThird p R α ha h₀ e u t r + attachHeadWithThird p R α ha h₀ e v t r
      simp only [attachHeadWithThird, headTensor, Pi.add_apply]
      ring
    simp only [factoryWithThird, beforeTail, afterTail, h, Matrix.mul_add,
      Matrix.submatrix_add, Pi.add_apply]
  map_smul' c u := by
    have h : attachHeadWithThird p R α ha h₀ e (c • u) =
        c • attachHeadWithThird p R α ha h₀ e u := by
      ext t r
      change attachHeadWithThird p R α ha h₀ e (c • u) t r =
        c * attachHeadWithThird p R α ha h₀ e u t r
      simp only [attachHeadWithThird, headTensor, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [factoryWithThird, beforeTail, afterTail, h, Matrix.mul_smul,
      Matrix.submatrix_smul, Pi.smul_apply, RingHom.id_apply]

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Located preparation faults in the two probe resources

A location is either one actual seed Fourier or a certified cut
through the native SUM fill. The same operator interface supplies
the third or fourth resource without changing the factory stages.
-/

section

open Matrix

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

inductive ProbeResource where
  | third
  | fourth

/-- The location includes a seed index or a witness that the nominated
SUM belongs to the actual preparation list at the stated cut. -/
inductive PreparationLocation (p : ℕ) [Fact p.Prime] [DecidableEq I] (d : ℕ)
    (gs : List (FeedbackGate I p)) where
  | seed (j : Fin d)
  | fill (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
      (cut : gs = before ++ g :: after)

/-- Local computational basis for the declared site or ports. -/
def PreparationLocation.Local {gs : List (FeedbackGate I p)}
    (loc : PreparationLocation p d gs) : Type :=
  match loc with
  | .seed _ => ZMod p
  | .fill _ _ g _ => Ports p g.ports

instance {gs : List (FeedbackGate I p)} (loc : PreparationLocation p d gs) :
    Fintype (loc.Local p) := by cases loc <;> unfold PreparationLocation.Local <;> infer_instance

instance {gs : List (FeedbackGate I p)} (loc : PreparationLocation p d gs) :
    DecidableEq (loc.Local p) := by
  cases loc <;> unfold PreparationLocation.Local <;> infer_instance

abbrev NativePreparationLocation (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) :=
  PreparationLocation p d (ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e))

/-- The native block preparation with precisely the given local
operator in place of the gate. -/
noncomputable def locatedPreparation (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (loc : NativePreparationLocation p α ha h₀ e) :
    Matrix (loc.Local p) (loc.Local p) ℂ →ₗ[ℂ] (Word I p → ℂ) :=
  match loc with
  | .seed j => seedReplacementLinear p α ha h₀ e j
  | .fill before after g _ => fillReplacementLinear p e before after g

/-- The fixed-record linear operator from the location's port matrix
to the entire factory output with its reference. -/
noncomputable def preparationFaultBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (loc : NativePreparationLocation p α ha h₀ e) (block : ProbeResource) (f : Word I p) :
    Matrix (loc.Local p) (loc.Local p) ℂ →ₗ[ℂ] Matrix (TailOutput R I p) R ℂ :=
  (match block with
    | .third => thirdBranchLinear p R α ha h₀ e f
    | .fourth => fourthBranchLinear p R α ha h₀ e f).comp (locatedPreparation p α ha h₀ e loc)

/-- All cross terms of a coherent local replacement survive in the
fixed-record instrument; this applies to both resource blocks and
both physical kinds of location. -/
theorem preparationFault_crossTerms (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (loc : NativePreparationLocation p α ha h₀ e)
    (block : ProbeResource) (f : Word I p) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ρ : Matrix R R ℂ) :
    let B := preparationFaultBranch p R α ha h₀ e loc block f
    let A := fun z : loc.Local p × loc.Local p => K z.1 z.2 • B (Matrix.single z.1 z.2 1)
    (KrausFamily.single (B K)).map ρ = ∑ z, ∑ z', A z * ρ * (A z')ᴴ :=
  branch_crossTerms _ K ρ

/-- The actual third-block kept record has a radius-one dit frame.
For a seed Fourier replacement that frame can always be zero. -/
theorem preparationFault_third_accepted (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ψ : R → ℂ) (x : TailInput R I p) :
    let C := zeroLabelCode α h₀ d
    let D := reedSolomon α (2 * d + 1)
    let o := coherentImage (R := R) p (C : Set (Word I p)) (D : Set (Word I p)) x
    let β := locatedPreparation p α ha h₀ e loc K
    ∃ u : Word I p, hammingNorm u ≤ 1 ∧
      (∀ j, loc = .seed j → u = 0) ∧
      (preparationFaultBranch p R α ha h₀ e loc .third 0 K *ᵥ ψ) o =
        ψ x.1.1.1.1.1 * (shifted p C.toAddSubgroup u o.1.1.1.1.2 *
          thirdAcceptedProbeCoefficient p α ha h₀ d β x) := by
  dsimp only
  let β := locatedPreparation p α ha h₀ e loc K
  change ∃ u : Word I p, hammingNorm u ≤ 1 ∧
    (∀ j, loc = .seed j → u = 0) ∧
    (factoryWithThird p R α ha h₀ e β 0 *ᵥ ψ) _ = _
  obtain ⟨u, hu, hzero, he⟩ := thirdAccepted_factor p α ha h₀ hm β x
  refine ⟨u, hu, ?_, ?_⟩
  · intro j hj
    apply hzero
    subst loc
    exact seedReplacement_supported p α ha h₀ e j K
  · rw [factoryWithThird_on_image p α ha h₀ e hm β ψ 0 x, he]

/-- An arbitrary physical fourth preparation replacement has the
exact clean first and spare factors from the fourth-boundary theorem. -/
theorem preparationFault_fourth_map (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let β := locatedPreparation p α ha h₀ e loc K
    let A := coherentOutputCoefficient p α ha h₀ d β f
    (KrausFamily.single (preparationFaultBranch p R α ha h₀ e loc .fourth f K)).map ρ (J x) (J y) =
      A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) :=
  factoryWithFourth_map_on_image p α ha h₀ e hm (locatedPreparation p α ha h₀ e loc K) ρ f x y

/-- Every third preparation cut retains the exact mixed-reference
entries of the branch, with a separately trackable dit frame. -/
theorem preparationFault_third_map (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ρ : Matrix R R ℂ) (f : Word I p) (x y : TailInput R I p) :
    let J := coherentImage (R := R) p (zeroLabelCode α h₀ d : Set (Word I p))
      (reedSolomon α (2 * d + 1) : Set (Word I p))
    let β := locatedPreparation p α ha h₀ e loc K
    let A := thirdOutputCoefficient p α ha h₀ d β f
    (KrausFamily.single (preparationFaultBranch p R α ha h₀ e loc .third f K)).map ρ (J x) (J y) =
      A x * ρ x.1.1.1.1.1 y.1.1.1.1.1 * star (A y) :=
  factoryWithThird_map_on_image p α ha h₀ e hm (locatedPreparation p α ha h₀ e loc K) ρ f x y

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## A nonzero accepted third-preparation back-action branch

An output displacement of weight one in the third preparation can
pass both tests. An exact branch then keeps the first resource
with the negative displacement, so the radius-one conclusion is
genuinely weaker than exact clean preparation.
-/

section

open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

theorem target_zero_ne {A : Type} [AddCommGroup A] [Finite A] (C : AddSubgroup A) :
    syndromeTarget C (0 : A) ≠ 0 := by
  rw [syndromeTarget, ite_eq_left C.zero_mem]
  unfold syndromeAmplitude
  have h : (0 : ℝ) < Nat.card C := by exact_mod_cast Nat.card_pos (α := C)
  exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 h).ne'

private theorem thirdFaultSlice_shift_at_center (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hm : Fintype.card I = 3 * d + 1) (u : Word I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    thirdFaultSlice p α ha h₀ d (shifted p C u) u 0 =
      syndromeTarget C 0 * syndromeTarget D 0 := by
  dsimp only
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let c := polynomialFourierWeights p α ha h₀
  have hU : (weightedFourierCircuit p c).op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm
  have h : (fun x => shifted p C u x * syndromeTarget C (u - x)) =
      syndromeTarget C 0 • shifted p C u := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x - u ∈ C
    · have hux : u - x ∈ C := by
        rw [← neg_sub]
        exact C.neg_mem hx
      rw [syndromeTarget, ite_eq_left hux, show syndromeTarget C 0 = syndromeAmplitude C from
        ite_eq_left C.zero_mem, mul_comm]
    · rw [shifted_eq_zero_of_notMem p C u x hx, zero_mul, mul_zero]
  change ((weightedFourierCircuit p c).op *ᵥ
    (fun x => shifted p C u x * syndromeTarget C (u - x))) 0 = _
  rw [h, Matrix.mulVec_smul]
  change syndromeTarget C 0 * ((weightedFourierCircuit p c).op *ᵥ
    (fun x => syndromeTarget C (x - u))) 0 = _
  rw [Fourier_shift_apply, hU]
  simp [factoryClock, c, C, D]

/-- A translated third resource can give a nonzero all-accept
amplitude whose first word is outside the zero-label code. -/
theorem thirdShift_accepted_noncode (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (u : Word I p) (hu : hammingNorm u ≤ 1) (hC : u ∉ zeroLabelCode α h₀ d) :
    ∃ o : TailOutput Unit I p, o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d ∧
      factoryWithThird p Unit α ha h₀ e (shifted p (zeroLabelCode α h₀ d).toAddSubgroup u) 0
        o () ≠ 0 := by
  let C := zeroLabelCode α h₀ d
  let D := reedSolomon α (2 * d + 1)
  let bank := fun _ : I => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) u
  let x : TailInput Unit I p :=
    ((((((), u), bank), -u), 0), PairedReplacement.packProbe p 0 0)
  let J := coherentImage (R := Unit) p (C : Set (Word I p)) (D : Set (Word I p))
  have hf : PairedReplacement.reject p (C : Set (Word I p)) (D : Set (Word I p))
      (PairedReplacement.packProbe p 0 0) = 0 := by
    apply (PairedReplacement.reject_pack p (C : Set (Word I p)) (D : Set (Word I p)) 0 0).mpr
    refine ⟨PairedProbe.zip (0 : Word I p) 0, ?_, by simp⟩
    exact ⟨C.zero_mem, D.zero_mem⟩
  have hflags : (fun _ : I => PairedReplacement.reject p C D x.2) = 0 := by
    funext i
    exact hf
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hkeep := FifthAcceptance.replaced_accept p (C : Set (Word I p))
    (D : Set (Word I p)) x hflags
  refine ⟨J x, ?_, ?_⟩
  · have hfirst := congrArg
      (fun a : PairedReplacement.Output (TailReference Unit I p) I p => a.1.1.1.2) hkeep
    change (J x).1.1.1.1.2 = -u at hfirst
    rw [hfirst]
    exact fun h => hC (by simpa only [neg_neg] using C.neg_mem h)
  · have h := factoryWithThird_on_image p α ha h₀ e hm (shifted p C.toAddSubgroup u)
        (Pi.single () 1) 0 x
    rw [Matrix.mulVec_single_one] at h
    change factoryWithThird p Unit α ha h₀ e (shifted p C.toAddSubgroup u) 0 (J x) () =
      (Pi.single () 1 : Unit → ℂ) () * thirdOutputCoefficient p α ha h₀ d
        (shifted p C.toAddSubgroup u) 0 x at h
    rw [h, Pi.single_eq_same, one_mul, thirdOutputCoefficient, ite_eq_left hflags, thirdTailKet]
    change (1 : ℂ) * firstAfterThird p C.toAddSubgroup u (-u) * syndromeTarget C.toAddSubgroup 0 *
      thirdFaultSlice p α ha h₀ d (shifted p C.toAddSubgroup u) u 0 *
      recordedFourth p (C : Set (Word I p)) (fun _ => 1) u bank *
      syndromeTarget C.toAddSubgroup 0 ≠ 0
    have hnear := PrivateRejectionFlags.reject_of_near p
      (C.toAddSubgroup : Set (Word I p)) u 0 C.toAddSubgroup.zero_mem
      (by rwa [hammingDist_zero_left])
    rw [firstAfterThird, ite_eq_left hnear, shifted, sub_self,
      thirdFaultSlice_shift_at_center p α ha h₀ hm, recordedFourth, ite_eq_left rfl]
    simp only [one_mul, mul_one, mul_ne_zero_iff]
    exact ⟨⟨⟨target_zero_ne C.toAddSubgroup, target_zero_ne C.toAddSubgroup⟩,
      target_zero_ne C.toAddSubgroup, target_zero_ne D.toAddSubgroup⟩,
      target_zero_ne C.toAddSubgroup⟩

/-- A supported dit displacement gives a physical replacement at
a native fill cut and propagates through its actual suffix. -/
theorem fill_displacement (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ g :: after)
    (u : Word I p) (hport : ∀ i ∉ g.ports, u i = 0) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      forwardMatrix (Equiv.addRight u) * g.addressed.op = Matrix.placeOn g.ports K ∧
      fourthReplacement p e before after g K =
        shifted p (zeroLabelCode α h₀ d).toAddSubgroup (FeedbackGate.schedulePerm after u) := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  obtain ⟨K, hK⟩ := afterLocation_as_replacement p g (forwardMatrix (Equiv.addRight u))
    (displacement_supported p g.ports u hport)
  refine ⟨K, hK, ?_⟩
  have hphys : fourthReplacement p e before after g K = faultedFourth p e before after g u := by
    simp only [fourthReplacement, faultedFourth, ← hK, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hphys, (fourth_sum_fault p α ha h₀ e before after g cut u hport).2]
  change forwardMatrix (Equiv.addRight (FeedbackGate.schedulePerm after u)) *ᵥ
    (fun y => FifthPreparation.preparationOp p α ha h₀ e y 0) = _
  rw [forwardMatrix_mulVec]
  funext x
  rw [FifthPreparation.preparationOp_zero, labelZero_eq, shifted,
    Equiv.addRight_symm_apply, sub_eq_add_neg]

/-- At a last native fill SUM, a displacement supported on its
ports is an allowed local replacement and reaches the block boundary
without further propagation. -/
theorem lastFill_displacement (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (before : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ [g])
    (u : Word I p) (hport : ∀ i ∉ g.ports, u i = 0) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      forwardMatrix (Equiv.addRight u) * g.addressed.op = Matrix.placeOn g.ports K ∧
      fourthReplacement p e before [] g K =
        shifted p (zeroLabelCode α h₀ d).toAddSubgroup u :=
  fill_displacement p α ha h₀ e before [] g cut u hport

/-- Realize the nonclean accepted branch by one local replacement
at a last physical SUM of third-block preparation. -/
theorem thirdLastSUM_accepted_noncode (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (before : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (cut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ [g])
    (u : Word I p) (hu : hammingNorm u ≤ 1) (hC : u ∉ zeroLabelCode α h₀ d)
    (hport : ∀ i ∉ g.ports, u i = 0) :
    let loc : NativePreparationLocation p α ha h₀ e := .fill before [] g cut
    ∃ K : Matrix (loc.Local p) (loc.Local p) ℂ, ∃ o : TailOutput Unit I p,
      o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d ∧
      preparationFaultBranch p Unit α ha h₀ e loc .third 0 K o () ≠ 0 := by
  dsimp only
  obtain ⟨K, _, hβ⟩ := lastFill_displacement p α ha h₀ e before g cut u hport
  refine ⟨K, ?_⟩
  change ∃ o : TailOutput Unit I p, o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d ∧
    factoryWithThird p Unit α ha h₀ e (fourthReplacement p e before [] g K) 0 o () ≠ 0
  rw [hβ]
  exact thirdShift_accepted_noncode p α ha h₀ e hm u hu hC

/-- A positive-degree native preparation has a last actual SUM. -/
theorem nativeFill_lastSUM_of_lt (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 0 < d)
    (hm : d < Fintype.card I) :
    ∃ (before : List (FeedbackGate I p)) (g : FeedbackGate I p) (c t : I) (hct : c ≠ t),
      ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ [g] ∧
        g = .sum c t hct := by
  classical
  let C := zeroLabelCode α h₀ d
  let gs := ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)
  have hαC : α ∈ C := (mem_zeroLabelCode α h₀).mpr
    ⟨Polynomial.X, by simpa using Nat.succ_le_of_lt hd, by simp, by simp⟩
  have hout : ∃ i, i ∉ Set.range e := by
    by_contra hn
    push Not at hn
    have hcard := Fintype.card_congr (Equiv.ofBijective e ⟨e.injective, hn⟩)
    rw [Fintype.card_fin] at hcard
    omega
  have hne : gs ≠ [] := by
    intro hnil
    let x : Word I p := fun i => if i ∈ Set.range e then α i else 0
    have hx (i : I) (hi : i ∉ Set.range e) : x i = 0 := ite_eq_right hi
    have hs : ZeroLabelEncoder.readSeeds e x = ZeroLabelEncoder.readSeeds e α := by
      funext j
      exact ite_eq_left (show e j ∈ Set.range e from ⟨j, rfl⟩)
    have he := ZeroLabelEncoder.schedule_on_seeds α ha h₀ e x hx
    change FeedbackGate.schedulePerm gs x = _ at he
    rw [hnil, hs, ZeroLabelEncoder.encode_readSeeds α ha h₀ e hαC] at he
    obtain ⟨i, hi⟩ := hout
    exact h₀ i ((congrFun he i).symm.trans (hx i hi))
  let g := gs.getLast hne
  let before := gs.dropLast
  have hcut : gs = before ++ [g] := (List.dropLast_concat_getLast hne).symm
  have hg : g ∈ gs := List.getLast_mem hne
  obtain ⟨c, t, hct, hgate⟩ := ZeroLabelEncoder.schedule_mem_sum e _ hg
  exact ⟨before, g, c, t, hct, hcut, hgate⟩

/-- A positive-degree native preparation has a last actual SUM. -/
theorem nativeFill_lastSUM (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 0 < d)
    (hm : Fintype.card I = 3 * d + 1) :
    ∃ (before : List (FeedbackGate I p)) (g : FeedbackGate I p) (c t : I) (hct : c ≠ t),
      ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) = before ++ [g] ∧
        g = .sum c t hct :=
  nativeFill_lastSUM_of_lt p α ha h₀ e hd (by omega)

/-- With at least one seed, there actually is a native preparation
SUM, and a one-site displacement at its last occurrence gives the
nonclean accepted branch. -/
theorem thirdPreparation_accepted_counterexample (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 0 < d)
    (hm : Fintype.card I = 3 * d + 1) :
    ∃ (loc : NativePreparationLocation p α ha h₀ e)
      (K : Matrix (loc.Local p) (loc.Local p) ℂ) (o : TailOutput Unit I p),
      o.1.1.1.1.2 ∉ zeroLabelCode α h₀ d ∧
      preparationFaultBranch p Unit α ha h₀ e loc .third 0 K o () ≠ 0 := by
  let C := zeroLabelCode α h₀ d
  obtain ⟨before, g, c, t, hct, hcut, hgate⟩ := nativeFill_lastSUM p α ha h₀ e hd hm
  let u : Word I p := Pi.single t 1
  have hu : hammingNorm u = 1 := hammingNorm_single t one_ne_zero
  have hC : u ∉ C := by
    intro hmem
    obtain ⟨f, hf, _, he⟩ := (mem_zeroLabelCode α h₀).mp hmem
    have hdeg : f.degree < (d + 1 : ℕ) := lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le hf)
    have hr : u ∈ reedSolomon α (d + 1) := (mem_reedSolomon).mpr ⟨f, hdeg, he⟩
    have hun : u ≠ 0 := by simp [u]
    have hw := card_lt_hammingNorm_add_of_mem_reedSolomon ha hr hun
    omega
  have hport (i : I) (hi : i ∉ g.ports) : u i = 0 := by
    have hit : i ≠ t := by
      intro h
      subst i
      apply hi
      simp [hgate, FeedbackGate.ports]
    exact Pi.single_eq_of_ne hit _
  obtain ⟨K, o, ho, hn⟩ := thirdLastSUM_accepted_noncode p α ha h₀ e hm before g hcut u
    (by omega) hC hport
  exact ⟨.fill before [] g hcut, K, o, ho, hn⟩

end FTQCLean.AharonovBenOr.PreparedFactory

end
