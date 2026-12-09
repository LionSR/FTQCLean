/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryPreparationFault

/-!
# Source faults in the first, second and spare resources

The paired test compares a computational word from the first SUM and
a rotated word from the controlled SUM. The two records restrict the
first ket to cosets in complementary bases. For an accepting record,
a shared edit set bounds both the dit and phase displacements. A
rejecting record selects the independently prepared fifth block.
-/

open Matrix FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local notation "W" => Word I p
local instance sourcePrepDecEqWord : DecidableEq W := inferInstance
local instance sourcePrepDecEqRef : DecidableEq (TailReference R I p) := inferInstance
local instance sourcePrepDecEqInput : DecidableEq (TailInput R I p) := inferInstance
local instance sourcePrepDecEqOutput : DecidableEq (TailOutput R I p) := inferInstance
local instance sourcePrepFiniteRef : Fintype (TailReference R I p) := inferInstance
local instance sourcePrepFiniteLive : Fintype (PairedReplacement.Live (TailReference R I p) I p) :=
  inferInstance
local instance sourcePrepFiniteInput : Fintype (TailInput R I p) := inferInstance

/-- The three resource positions whose output is handled by final selection. -/
inductive SourceResource where
  | first
  | second
  | spare

/-- The three kets in physical block order, with exactly the specified
source supplied by the faulted native preparation. -/
def SourceResource.kets (source : SourceResource) (clean faulty : W → ℂ) :
    (W → ℂ) × (W → ℂ) × (W → ℂ) :=
  match source with
  | .first => (faulty, clean, clean)
  | .second => (clean, faulty, clean)
  | .spare => (clean, clean, faulty)

/-- Attach the sourced words and native ideal third and fourth resources.
The reference input is passed through by the identity. -/
noncomputable def attachSources (R : Type) [DecidableEq R]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (a b spare : W → ℂ) : Matrix (Head R I p) R ℂ :=
  let clean : W → ℂ := fun x => FifthPreparation.preparationOp p α ha h₀ e x 0
  fun t r => headTensor p (fun s => if s = r then 1 else 0) a b clean clean spare t

private theorem attachSources_mulVec (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (a b spare : W → ℂ) (ψ : R → ℂ) :
    attachSources p R α ha h₀ e a b spare *ᵥ ψ =
      let clean := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
      headTensor p ψ a b clean clean spare := by
  have hclean : (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero]
    exact congrFun (labelZero_eq p α h₀ d) x
  rw [attachSources, hclean]
  funext t
  simp only [Matrix.mulVec, dotProduct, headTensor, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The conditional first-block ket after the native controlled SUM and
its adjoint rotation, retaining the observed rotated third word. -/
noncomputable def sourceFirst (weights : I → (ZMod p)ˣ) (D : AddSubgroup W)
    (a b : W → ℂ) (v y : W) : W → ℂ :=
  let U := weightedFourierCircuit p weights
  U.adjoint.op *ᵥ fun z => (U.op *ᵥ fun x => a x * b (v - x)) z * syndromeTarget D (y - z)

/-- The earlier physical operations evaluate to complementary-basis
masks, at every second and third word and with the live reference fixed. -/
theorem beforeTail_sources_firstSlice_of_fourier (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (D : AddSubgroup W)
    (hU : (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup = syndromeTarget D)
    (a b spare : W → ℂ) (ψ : R → ℂ) (s : Spectators R I p) (y w : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let weights := polynomialFourierWeights p α ha h₀
    firstSlice p (beforeTail p α ha h₀ d (attachSources p R α ha h₀ e a b spare) *ᵥ ψ)
      s y w bank = (ψ s.1.1 * probeProfile p C 0 w bank * spare s.2) •
        sourceFirst p weights D a b s.1.2 y := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let weights := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p weights
  have hC (x : W) (hx : x ∉ C) : S x = 0 := ite_eq_right hx
  dsimp only
  rw [beforeTail]
  simp only [← Matrix.mulVec_mulVec, attachSources_mulVec]
  change firstSlice p (undoFirst p weights *ᵥ
    (_ *ᵥ (rotate13 p weights *ᵥ (sum34 p *ᵥ (sum12 p *ᵥ headTensor p ψ a b S S spare)))))
    s y w bank = _
  rw [undoFirst_slice, sum12_tensor_slices]
  simp only [Matrix.mulVec_sum]
  have h34 (j : W) : sum34 p *ᵥ headTensor p ψ (fun z => a z * b (j - z))
      (Pi.single j 1) S S spare = headTensor p ψ (fun z => a z * b (j - z))
        (Pi.single j 1) S S spare := by
    simpa only [shifted_zero] using
      sum34_tensor p C 0 ψ (fun z => a z * b (j - z)) (Pi.single j 1) S spare hC
  simp only [h34, rotate13_tensor]
  rw [sourceFirst, ← Matrix.mulVec_smul]
  apply congrArg (fun ket : W → ℂ => U.adjoint.op *ᵥ ket)
  funext z
  simp only [firstSlice, Finset.sum_apply]
  change (∑ j : W, (PrivateRejectionFlags.prepareAndControl p (Spectators R I p)
    (C : Set W) 1 *ᵥ headTensor p ψ (U.op *ᵥ fun x => a x * b (j - x))
    (Pi.single j 1) (U.op *ᵥ S) S spare) ((((s, z), y), w), bank)) = _
  rw [hU]
  have hs (j : W) := congrFun (preparedControl_cleanFourth_firstSlice p C D ψ
    (U.op *ᵥ fun x => a x * b (j - x)) (Pi.single j 1) spare s y w bank) z
  simp only [firstSlice] at hs
  rw [Finset.sum_eq_single s.1.2]
  · rw [hs s.1.2, Pi.single_eq_same, mul_one]
    let v := (U.op *ᵥ fun x => a x * b (s.1.2 - x)) z
    let t := T (y - z)
    let profile := probeProfile p C 0 w bank
    change ψ s.1.1 * v * t * profile * spare s.2 =
      (ψ s.1.1 * profile * spare s.2) * (v * t)
    ac_rfl
  · intro j _ hj
    rw [hs j, Pi.single_eq_of_ne hj.symm, mul_zero, zero_mul, zero_mul, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The source-degree specialization used by the original factory. -/
theorem beforeTail_sources_firstSlice (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (a b spare : W → ℂ) (ψ : R → ℂ) (s : Spectators R I p) (y w : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let weights := polynomialFourierWeights p α ha h₀
    firstSlice p (beforeTail p α ha h₀ d (attachSources p R α ha h₀ e a b spare) *ᵥ ψ)
      s y w bank = (ψ s.1.1 * probeProfile p C 0 w bank * spare s.2) •
        sourceFirst p weights D a b s.1.2 y :=
  beforeTail_sources_firstSlice_of_fourier p α ha h₀ e _
    (by simpa only [labelZero_eq p] using
      polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm)
    a b spare ψ s y w bank

/-- Pull the Fourier displacement back to a phase and then apply the
computational displacement in the circuit's positive-phase convention. -/
noncomputable def sourceError (weights : I → (ZMod p)ˣ) (u v : W) : Matrix W W ℂ :=
  forwardMatrix (Equiv.addRight u) *
    syndromePhaseError p (fun i => -(weights i : ZMod p) * v i)

private theorem sourceError_entry (weights : I → (ZMod p)ˣ) (u v a b : W) :
    sourceError p weights u v a b = if a = b + u then
      ∏ i, QuditPauli.phaseChar p ((-(weights i : ZMod p) * v i) * b i) else 0 := by
  rw [sourceError, syndromePhaseError, Matrix.mul_diagonal]
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.addRight_symm_apply, ite_mul, one_mul, zero_mul]
  apply ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro h
    calc
      a = (a + -u) + u := by abel
      _ = b + u := congrArg (· + u) h
  · intro h
    calc
      a + -u = (b + u) + -u := congrArg (· + -u) h
      _ = b := by abel

/-- Both corrections use the same sites, including when both components
are nonzero on a single site. -/
theorem sourceError_supported (weights : I → (ZMod p)ˣ) (u v : W) (J : Finset I)
    (hu : ∀ i ∉ J, u i = 0) (hv : ∀ i ∉ J, v i = 0) :
    (sourceError p weights u v).IsSupportedOn J := by
  constructor
  · intro a b ⟨i, hi, hne⟩
    rw [sourceError_entry, ite_eq_right]
    intro e
    exact hne (by simpa only [Pi.add_apply, hu i hi, add_zero] using congrFun e i)
  · intro a b a' b' ha hb hout hout'
    rw [sourceError_entry, sourceError_entry]
    have he : a = b + u ↔ a' = b' + u := by
      constructor
      · intro h
        funext i
        by_cases hi : i ∈ J
        · rw [← ha i hi, Pi.add_apply, ← hb i hi, ← Pi.add_apply, h]
        · simp only [Pi.add_apply, hu i hi, add_zero, hout' i hi]
      · intro h
        funext i
        by_cases hi : i ∈ J
        · rw [ha i hi, Pi.add_apply, hb i hi, ← Pi.add_apply, h]
        · simp only [Pi.add_apply, hu i hi, add_zero, hout i hi]
    apply ite_congr (propext he) ?_ (fun _ => rfl)
    intro _
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ J
    · rw [hb i hi]
    · rw [hv i hi, mul_zero, zero_mul, zero_mul]

/-- The restricted first ket on a known computational coset projects
onto one displaced code ket when the paired Fourier record is fixed. -/
theorem sourceFirst_factor_of_lt (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hd : d < Fintype.card I) (a b : W → ℂ) (q y u v : W)
    (hcoset : ∀ x, a x * b (q - x) ≠ 0 → x - u ∈ zeroLabelCode α h₀ d)
    (hy : y - v ∈ reedSolomon α (Fintype.card I - d)) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    let weights := polynomialFourierWeights p α ha h₀
    ∃ γ : ℂ, sourceFirst p weights D a b q y =
      γ • (sourceError p weights u v *ᵥ syndromeTarget C) := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let weights := polynomialFourierWeights p α ha h₀
  let U := weightedFourierCircuit p weights
  let k : W → ℂ := fun x => a (x + u) * b (q - (x + u))
  have hk (x : W) (h : k x ≠ 0) : x ∈ zeroLabelCode α h₀ d := by
    simpa only [add_sub_cancel_right] using hcoset (x + u) h
  have hin : (fun x => a x * b (q - x)) = fun x => k (x - u) := by
    funext x
    simp only [k, sub_add_cancel]
  have hU : U.op *ᵥ syndromeTarget C = syndromeTarget D := by
    simpa only [labelZero_eq p] using
      polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  have hv : weightedFourierPhaseShift p weights (fun i => -(weights i : ZMod p) * v i) = v := by
    funext i
    change -(-(weights i : ZMod p) * v i) / (weights i : ZMod p) = v i
    rw [neg_mul, neg_neg, mul_comm, mul_div_cancel_right₀ _ (Units.ne_zero (weights i))]
  have hphase : U.op *ᵥ (syndromePhaseError p (fun i => -(weights i : ZMod p) * v i) *ᵥ
      syndromeTarget C) = shifted p D v := by
    rw [Matrix.mulVec_mulVec, weightedFourierCircuit_phaseError, hv, ← Matrix.mulVec_mulVec,
      hU, forwardMatrix_mulVec]
    funext x
    rw [Equiv.addRight_symm_apply, shifted, sub_eq_add_neg]
  have herror : U.op *ᵥ (sourceError p weights u v *ᵥ syndromeTarget C) =
      fun z => factoryClock p weights u z * shifted p D v z := by
    have hshift : sourceError p weights u v *ᵥ syndromeTarget C =
        fun x => (syndromePhaseError p (fun i => -(weights i : ZMod p) * v i) *ᵥ
          syndromeTarget C) (x - u) := by
      rw [sourceError, ← Matrix.mulVec_mulVec, forwardMatrix_mulVec]
      funext x
      rw [Equiv.addRight_symm_apply, sub_eq_add_neg]
    rw [hshift]
    change (weightedFourierCircuit p weights).op *ᵥ
      (fun x => (syndromePhaseError p (fun i => -(weights i : ZMod p) * v i) *ᵥ
        syndromeTarget C) (x - u)) = _
    rw [Fourier_shift_apply, hphase]
  have hmask (z : W) : syndromeTarget D (y - z) = shifted p D v z := by
    classical
    apply ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    change y - z ∈ D ↔ z - v ∈ D
    constructor
    · intro hz
      convert D.sub_mem hy hz using 1
      abel
    · intro hz
      convert D.sub_mem hy hz using 1
      abel
  have hmasked : (fun z => (U.op *ᵥ fun x => a x * b (q - x)) z * syndromeTarget D (y - z)) =
      (U.op *ᵥ k) y • (U.op *ᵥ (sourceError p weights u v *ᵥ syndromeTarget C)) := by
    rw [hin, Fourier_shift_apply, herror]
    funext z
    by_cases hz : y - z ∈ D
    · have hconst := zeroLabelFourier_invariant_of_lt p α ha h₀ hd k hk y (y - z) hz
      rw [sub_sub_cancel] at hconst
      change (U.op *ᵥ k) z = (U.op *ᵥ k) y at hconst
      change factoryClock p weights u z * (U.op *ᵥ k) z * syndromeTarget D (y - z) =
        (U.op *ᵥ k) y * (factoryClock p weights u z * shifted p D v z)
      rw [hconst, ← hmask z]
      ring
    · have hzero : syndromeTarget D (y - z) = 0 := ite_eq_right hz
      simp [← hmask z, hzero]
  have hInv : U.adjoint.op * U.op = 1 := by
    rw [QuantumCircuit.UnitaryCircuit.op_adjoint]
    exact Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  refine ⟨(U.op *ᵥ k) y, ?_⟩
  rw [sourceFirst, hmasked, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]

/-- The restricted first ket on a known computational coset projects
onto one displaced code ket when the paired Fourier record is fixed. -/
theorem sourceFirst_factor (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hm : Fintype.card I = 3 * d + 1) (a b : W → ℂ) (q y u v : W)
    (hcoset : ∀ x, a x * b (q - x) ≠ 0 → x - u ∈ zeroLabelCode α h₀ d)
    (hy : y - v ∈ reedSolomon α (2 * d + 1)) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let weights := polynomialFourierWeights p α ha h₀
    ∃ γ : ℂ, sourceFirst p weights D a b q y =
      γ • (sourceError p weights u v *ᵥ syndromeTarget C) := by
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  have hy' : y - v ∈ reedSolomon α (Fintype.card I - d) := by rwa [hdim]
  simpa only [hdim] using
    sourceFirst_factor_of_lt p α ha h₀ (by omega) a b q y u v hcoset hy'

/-- With both initial blocks clean the actual recorded words lie in
their respective codes, with no conditional error on the first block. -/
theorem sourceFirst_clean_of_lt (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hd : d < Fintype.card I) (q y : W) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    let S := syndromeTarget C
    sourceFirst p (polynomialFourierWeights p α ha h₀) D S S q y =
      (S q * syndromeTarget D y) • S := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let S := syndromeTarget C
  let T := syndromeTarget D
  let U := weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)
  have hin (G : AddSubgroup W) (z : W) :
      (fun x => syndromeTarget G x * syndromeTarget G (z - x)) =
        syndromeTarget G z • syndromeTarget G := by
    funext x
    by_cases hx : x ∈ G
    · have h := shifted_sub p G 0 z x hx
      simp only [shifted_zero] at h
      rw [h, Pi.smul_apply, smul_eq_mul, mul_comm]
    · have hz : syndromeTarget G x = 0 := ite_eq_right hx
      simp [hz]
  have hU : U.op *ᵥ S = T := by
    simpa only [labelZero_eq p] using
      polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  have hInv : U.adjoint.op * U.op = 1 := by
    rw [QuantumCircuit.UnitaryCircuit.op_adjoint]
    exact Matrix.mem_unitaryGroup_iff'.mp U.op_mem_unitaryGroup
  change U.adjoint.op *ᵥ (fun z => (U.op *ᵥ fun x => S x * S (q - x)) z * T (y - z)) = _
  rw [hin C q, Matrix.mulVec_smul, hU]
  have h : (fun z => (S q • T) z * T (y - z)) = S q • (T y • T) := by
    funext z
    have hyt := congrFun (hin D y) z
    simp only [Pi.smul_apply, smul_eq_mul] at hyt ⊢
    rw [mul_assoc, hyt]
  have hI : U.adjoint.op *ᵥ T = S := by
    rw [← hU, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  rw [h, smul_smul, Matrix.mulVec_smul, hI]

/-- With both initial blocks clean the actual recorded words lie in
their respective codes, with no conditional error on the first block. -/
theorem sourceFirst_clean (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hm : Fintype.card I = 3 * d + 1) (q y : W) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let S := syndromeTarget C
    sourceFirst p (polynomialFourierWeights p α ha h₀) D S S q y =
      (S q * syndromeTarget D y) • S := by
  simpa only [show Fintype.card I - d = 2 * d + 1 by omega] using
    sourceFirst_clean_of_lt (d := d) p α ha h₀ (by omega) q y

/-- Run the physical paired predicate bank and elementary swap on the
factory supplied with these first, second and spare kets. -/
noncomputable def sourceBranchWithPredicate (R : Type) [Fintype R] [DecidableEq R]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (probeCode : Set W) (a b spare : W → ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  ElementaryReplacement.replacementBranch p (TailReference R I p) (zeroLabelCode α h₀ d)
    probeCode f *
      (beforeTail p α ha h₀ d (attachSources p R α ha h₀ e a b spare)).submatrix
        (tailLayout p).symm id

private theorem sourceBranchWithPredicate_mulVec (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (D : Set W) (a b spare : W → ℂ) (ψ : R → ℂ) (f : W) :
    let C : Set W := zeroLabelCode α h₀ d
    let M := beforeTail p α ha h₀ d (attachSources p R α ha h₀ e a b spare)
    sourceBranchWithPredicate p R α ha h₀ e D a b spare f *ᵥ ψ =
      Matrix.basisInclusion (coherentImage p C D) *ᵥ fun x =>
        if (fun _ : I => PairedReplacement.reject p C D x.2) = f then
          (M *ᵥ ψ) ((tailLayout p).symm x) else 0 := by
  dsimp only
  let M := beforeTail p α ha h₀ d (attachSources p R α ha h₀ e a b spare)
  let φ := (M *ᵥ ψ) ∘ (tailLayout p).symm
  have hφ : M *ᵥ ψ = φ ∘ tailLayout p := by simp [φ, Function.comp_assoc]
  exact elementaryTail_mulVec p _ D M ψ φ hφ f

/-- Run the physical paired predicate bank and elementary swap on the
factory supplied with these first, second and spare kets. -/
noncomputable def sourceBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (a b spare : W → ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  sourceBranchWithPredicate p R α ha h₀ e (reedSolomon α (2 * d + 1)) a b spare f

/-- Exact unnormalized branch at each actual output record. The
physical image includes the computed swap whether flags accept or reject. -/
theorem sourceBranchWithPredicate_on_image (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (actualDual : AddSubgroup W) (testCode : Set W)
    (hU : (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup = syndromeTarget actualDual)
    (a b spare : W → ℂ) (ψ : R → ℂ) (f : W) (r : R) (q y w x t : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let raw := PairedReplacement.packProbe p q y
    let J := coherentImage (R := R) p (C : Set W) testCode
    (sourceBranchWithPredicate p R α ha h₀ e testCode a b spare f *ᵥ ψ)
      (J (((((r, w), bank), x), t), raw)) =
      if (fun _ : I => PairedReplacement.reject p (C : Set W) testCode raw) = f then
        (ψ r * probeProfile p C 0 w bank * spare t) *
          sourceFirst p (polynomialFourierWeights p α ha h₀) actualDual a b q y x else 0 := by
  dsimp only
  rw [sourceBranchWithPredicate_mulVec]
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let J := coherentImage (R := R) p (C : Set W) testCode
  let z : TailInput R I p := (((((r, w), bank), x), t), PairedReplacement.packProbe p q y)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
  · change (if J z = J z then (1 : ℂ) else 0) * _ = _
    rw [ite_eq_left rfl, one_mul]
    congr 1
    exact congrFun (beforeTail_sources_firstSlice_of_fourier p α ha h₀ e actualDual hU a b spare ψ
      ((r, q), t) y w bank) x
  · intro u _ hu
    change (if J z = J u then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right (fun h => hu (J.injective h).symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Exact unnormalized branch at each actual output record. The
physical image includes the computed swap whether flags accept or reject. -/
theorem sourceBranch_on_image (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (a b spare : W → ℂ) (ψ : R → ℂ) (f : W) (r : R) (q y w x t : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let raw := PairedReplacement.packProbe p q y
    let J := coherentImage (R := R) p (C : Set W) (D : Set W)
    (sourceBranch p R α ha h₀ e a b spare f *ᵥ ψ) (J (((((r, w), bank), x), t), raw)) =
      if (fun _ : I => PairedReplacement.reject p (C : Set W) (D : Set W) raw) = f then
        (ψ r * probeProfile p C 0 w bank * spare t) *
          sourceFirst p (polynomialFourierWeights p α ha h₀) D a b q y x else 0 :=
  sourceBranchWithPredicate_on_image p α ha h₀ e _ (reedSolomon α (2 * d + 1))
    (by simpa only [labelZero_eq p] using
      polynomialFourier_zeroLabel_eq_twiceDegree_target α ha h₀ hm)
    a b spare ψ f r q y w x t bank

/-- One real seed Fourier or fill SUM is replaced in the declared
block. The other resources and all later operations run ideally. -/
noncomputable def nativeSourceBranchWithPredicate (R : Type) [Fintype R] [DecidableEq R]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (D : Set W) (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  let clean : W → ℂ := fun x => FifthPreparation.preparationOp p α ha h₀ e x 0
  let ks := source.kets p clean (locatedPreparation p α ha h₀ e loc K)
  sourceBranchWithPredicate p R α ha h₀ e D ks.1 ks.2.1 ks.2.2 f

/-- One real seed Fourier or fill SUM is replaced in the declared
block. The other resources and all later operations run ideally. -/
noncomputable def nativeSourceBranch (R : Type) [Fintype R] [DecidableEq R]
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  nativeSourceBranchWithPredicate p R α ha h₀ e (reedSolomon α (2 * d + 1)) source loc K f

/-- Every supported output basis row comes from the actual paired
compiler and elementary replacement. -/
theorem nativeSourceWithPredicate_zero_off_image (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (D : Set W) (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (ψ : R → ℂ) (f : W)
    (o : TailOutput R I p) (ho : o ∉ Set.range
      (coherentImage p (zeroLabelCode α h₀ d) D)) :
    (nativeSourceBranchWithPredicate p R α ha h₀ e D source loc K f *ᵥ ψ) o = 0 := by
  rw [nativeSourceBranchWithPredicate, sourceBranchWithPredicate_mulVec,
    Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  have hne : o ≠ coherentImage p (zeroLabelCode α h₀ d) D x :=
    fun h => ho ⟨x, h.symm⟩
  change (if o = coherentImage p (zeroLabelCode α h₀ d) D x
    then (1 : ℂ) else 0) * _ = _
  rw [ite_eq_right hne, zero_mul]

/-- Every supported output basis row comes from the actual paired
compiler and elementary replacement. -/
theorem nativeSource_zero_off_image (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (ψ : R → ℂ) (f : W)
    (o : TailOutput R I p) (ho : o ∉ Set.range
      (coherentImage p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)))) :
    (nativeSourceBranch p R α ha h₀ e source loc K f *ᵥ ψ) o = 0 :=
  nativeSourceWithPredicate_zero_off_image p α ha h₀ e _ source loc K ψ f o ho

/-- An image record with the selected data word last in its arguments.
The other word and all probe, bank and reference coordinates are fixed. -/
noncomputable def selectedSourceRecord (C D : Set W) (r : TailReference R I p)
    (q y other x : W) : TailOutput R I p :=
  let raw := PairedReplacement.packProbe p q y
  let J := coherentImage (R := R) p C D
  if PairedReplacement.reject p C D raw = 1 then J (((r, other), x), raw)
  else J (((r, x), other), raw)

omit [Fintype R] [DecidableEq R] in
/-- The word varied by `selectedSourceRecord` is the actual first
output block, including when it was sourced from the spare. -/
theorem selectedSourceRecord_first (C D : Set W) (r : TailReference R I p) (q y other x : W) :
    (selectedSourceRecord p C D r q y other x).1.1.1.1.2 = x := by
  unfold selectedSourceRecord
  dsimp only
  split_ifs with h
  · have h' := congrArg (fun t : PairedReplacement.Live (TailReference R I p) I p => t.1.2)
      (PairedReplacement.replaced_blocks p C D r other x (PairedReplacement.packProbe p q y))
    change (PairedReplacement.replaced p C D
      (((r, other), x), PairedReplacement.packProbe p q y)).1.1.1.2 = x
    simpa only [h, ite_true] using h'
  · have h' := congrArg (fun t : PairedReplacement.Live (TailReference R I p) I p => t.1.2)
      (PairedReplacement.replaced_blocks p C D r x other (PairedReplacement.packProbe p q y))
    change (PairedReplacement.replaced p C D
      (((r, x), other), PairedReplacement.packProbe p q y)).1.1.1.2 = x
    simpa only [h, ite_false] using h'

omit [Fintype R] [DecidableEq R] in
/-- The records used to slice the selected block cover the entire
physical image, for both settings of the computed paired flag. -/
theorem coherentImage_has_selectedSourceRecord (C D : Set W) (z : TailInput R I p) :
    ∃ q y other x, coherentImage p C D z =
      selectedSourceRecord p C D z.1.1.1 q y other x := by
  rcases z with ⟨⟨⟨r, a⟩, b⟩, raw⟩
  let q : W := fun i => raw (false, i)
  let y : W := fun i => raw (true, i)
  have hraw : PairedReplacement.packProbe p q y = raw := by
    funext ⟨i, j⟩
    cases i <;> rfl
  by_cases h : PairedReplacement.reject p C D raw = 1
  · exact ⟨q, y, a, b, by simp only [selectedSourceRecord, hraw, h, ite_true]⟩
  · exact ⟨q, y, b, a, by simp only [selectedSourceRecord, hraw, h, ite_false]⟩

/-- The exact fixed-record amplitudes with one located preparation
replacement. The branches differ in which input block supplies the
selected output and keep the complete live reference. -/
theorem nativeSource_complement_on_selected (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (ψ : R → ℂ)
    (f : W) (r : R) (q y w other x : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    let S := syndromeTarget C
    let ks := source.kets p S (locatedPreparation p α ha h₀ e loc K)
    let z := PairedReplacement.reject p (C : Set W) (D : Set W) (PairedReplacement.packProbe p q y)
    let first := sourceFirst p (polynomialFourierWeights p α ha h₀) D ks.1 ks.2.1 q y
    (nativeSourceBranchWithPredicate p R α ha h₀ e (D : Set W) source loc K f *ᵥ ψ)
        (selectedSourceRecord p (C : Set W) (D : Set W) ((r, w), bank) q y other x) =
      if (fun _ : I => z) = f then
        if z = 1 then (ψ r * probeProfile p C 0 w bank * ks.2.2 x) * first other
        else (ψ r * probeProfile p C 0 w bank * ks.2.2 other) * first x
      else 0 := by
  have hclean : (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) =
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
    funext x
    rw [FifthPreparation.preparationOp_zero]
    exact congrFun (labelZero_eq p α h₀ d) x
  dsimp only
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  have hU : (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
      syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup = syndromeTarget D := by
    simpa only [labelZero_eq p] using polynomialFourier_zeroLabel_eq_target α ha h₀ hd
  rw [nativeSourceBranchWithPredicate, hclean, selectedSourceRecord]
  split_ifs with h
  · rw [sourceBranchWithPredicate_on_image p α ha h₀ e D (D : Set W) hU, ite_eq_left ‹_›]
  · rw [sourceBranchWithPredicate_on_image p α ha h₀ e D (D : Set W) hU, ite_eq_right ‹_›]
  · rw [sourceBranchWithPredicate_on_image p α ha h₀ e D (D : Set W) hU, ite_eq_left ‹_›]
  · rw [sourceBranchWithPredicate_on_image p α ha h₀ e D (D : Set W) hU, ite_eq_right ‹_›]

/-- The exact fixed-record amplitudes with one located preparation
replacement. The branches differ in which input block supplies the
selected output and keep the complete live reference. -/
theorem nativeSource_on_selected (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ) (ψ : R → ℂ)
    (f : W) (r : R) (q y w other x : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let S := syndromeTarget C
    let ks := source.kets p S (locatedPreparation p α ha h₀ e loc K)
    let z := PairedReplacement.reject p (C : Set W) (D : Set W) (PairedReplacement.packProbe p q y)
    let first := sourceFirst p (polynomialFourierWeights p α ha h₀) D ks.1 ks.2.1 q y
    (nativeSourceBranch p R α ha h₀ e source loc K f *ᵥ ψ)
        (selectedSourceRecord p (C : Set W) (D : Set W) ((r, w), bank) q y other x) =
      if (fun _ : I => z) = f then
        if z = 1 then (ψ r * probeProfile p C 0 w bank * ks.2.2 x) * first other
        else (ψ r * probeProfile p C 0 w bank * ks.2.2 other) * first x
      else 0 := by
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  simpa only [hdim, nativeSourceBranch, Submodule.coe_toAddSubgroup] using
    nativeSource_complement_on_selected p α ha h₀ e (by omega) source loc K ψ f
      r q y w other x bank

/-- At an accepting paired record, the physical first ket is a scalar
multiple of an operator on the common edit set. The clean partner of
block one determines the known computational coset. -/
theorem source_accept_supported_of_lt (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hd : d < Fintype.card I) (source : SourceResource) (β : W → ℂ) (q y : W)
    (haccept : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (Fintype.card I - d)) (PairedReplacement.packProbe p q y) = 0) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    let ks := source.kets p (syndromeTarget C) β
    ∃ (J : Finset I) (E : Matrix W W ℂ), J.card ≤ 1 ∧ E.IsSupportedOn J ∧
      sourceFirst p (polynomialFourierWeights p α ha h₀) D ks.1 ks.2.1 q y =
        E *ᵥ syndromeTarget C := by
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let S := syndromeTarget C
  let ks := source.kets p S β
  let weights := polynomialFourierWeights p α ha h₀
  obtain ⟨a, ha', b, hb, J, hJ, hworks⟩ := (PairedProbe.near_iff_shared_support
    (C : Set W) (D : Set W) 1 q y).mp ((PairedReplacement.reject_pack p _ _ _ _).mp haccept)
  have hex : ∃ u : W, (∀ i ∉ J, u i = 0) ∧
      (∀ x, ks.1 x * ks.2.1 (q - x) ≠ 0 → x - u ∈ C) := by
    cases source with
    | first =>
      refine ⟨q - a, fun i hi => sub_eq_zero.mpr (hworks i hi).1.symm, fun x hx => ?_⟩
      have hq : q - x ∈ C := by
        by_contra hn
        exact hx (by change β x * S (q - x) = 0; rw [show S (q - x) = 0 from ite_eq_right hn,
          mul_zero])
      convert C.sub_mem ha' hq using 1
      abel
    | second =>
      refine ⟨0, fun _ _ => rfl, fun x hx => ?_⟩
      rw [sub_zero]
      by_contra hn
      exact hx (by change S x * β (q - x) = 0; rw [show S x = 0 from ite_eq_right hn, zero_mul])
    | spare =>
      refine ⟨0, fun _ _ => rfl, fun x hx => ?_⟩
      rw [sub_zero]
      by_contra hn
      exact hx (by change S x * S (q - x) = 0; rw [show S x = 0 from ite_eq_right hn, zero_mul])
  obtain ⟨u, hu, hcoset⟩ := hex
  let v := y - b
  have hv : ∀ i ∉ J, v i = 0 := fun i hi => sub_eq_zero.mpr (hworks i hi).2.symm
  have hy : y - v ∈ D := by rwa [sub_sub_cancel]
  obtain ⟨γ, hγ⟩ := sourceFirst_factor_of_lt p α ha h₀ hd ks.1 ks.2.1 q y u v hcoset hy
  have hE := (sourceError_supported p weights u v J hu hv).smul γ
  refine ⟨J, γ • sourceError p weights u v, hJ, hE, ?_⟩
  rw [Matrix.smul_mulVec]
  exact hγ

/-- At an accepting paired record, the physical first ket is a scalar
multiple of an operator on the common edit set. The clean partner of
block one determines the known computational coset. -/
theorem source_accept_supported (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (hm : Fintype.card I = 3 * d + 1) (source : SourceResource) (β : W → ℂ) (q y : W)
    (haccept : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) (PairedReplacement.packProbe p q y) = 0) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let ks := source.kets p (syndromeTarget C) β
    ∃ (J : Finset I) (E : Matrix W W ℂ), J.card ≤ 1 ∧ E.IsSupportedOn J ∧
      sourceFirst p (polynomialFourierWeights p α ha h₀) D ks.1 ks.2.1 q y =
        E *ᵥ syndromeTarget C := by
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  simpa only [hdim] using source_accept_supported_of_lt (d := d) p α ha h₀ (by omega)
    source β q y (by simpa only [hdim] using haccept)

/-- A faulty spare cannot be selected when the first and second
sources and subsequent verification are clean. -/
theorem nativeSource_complement_spare_reject_zero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ψ : R → ℂ) (f : W) (r : R) (q y w other x : W) (bank : PreBank I p)
    (hreject : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (Fintype.card I - d)) (PairedReplacement.packProbe p q y) = 1) :
    (nativeSourceBranchWithPredicate p R α ha h₀ e (reedSolomon α (Fintype.card I - d))
      .spare loc K f *ᵥ ψ)
      (selectedSourceRecord p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
        ((r, w), bank) q y other x) = 0 := by
  classical
  change (nativeSourceBranchWithPredicate p R α ha h₀ e (reedSolomon α (Fintype.card I - d))
      .spare loc K f *ᵥ ψ)
    (selectedSourceRecord p ((zeroLabelCode α h₀ d).toAddSubgroup : Set W)
      ((reedSolomon α (Fintype.card I - d)).toAddSubgroup : Set W) ((r, w), bank) q y other x) = 0
  have h := nativeSource_complement_on_selected p α ha h₀ e hd
    .spare loc K ψ f r q y w other x bank
  simp only [Submodule.coe_toAddSubgroup] at h ⊢
  rw [h]
  dsimp [SourceResource.kets]
  rw [sourceFirst_clean_of_lt p α ha h₀ hd]
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  have hz : syndromeTarget C q * syndromeTarget D y = 0 := by
    by_contra hn
    have hq : q ∈ C := by
      by_contra hq
      exact hn (by rw [show syndromeTarget C q = 0 from ite_eq_right hq, zero_mul])
    have hy : y ∈ D := by
      by_contra hy
      exact hn (by rw [show syndromeTarget D y = 0 from ite_eq_right hy, mul_zero])
    have ha0 : PairedReplacement.reject p (C : Set W) (D : Set W)
        (PairedReplacement.packProbe p q y) = 0 :=
      (PairedReplacement.reject_pack p _ _ _ _).mpr
        ⟨PairedProbe.zip q y, ⟨hq, hy⟩, by simp⟩
    exact zero_ne_one (ha0.symm.trans hreject)
  change (if _ then (if _ then _ * ((syndromeTarget C q * syndromeTarget D y) •
    syndromeTarget C) other else _ * ((syndromeTarget C q * syndromeTarget D y) •
      syndromeTarget C) x) else _) = _
  rw [hz]
  simp

/-- A faulty spare cannot be selected when the first and second
sources and subsequent verification are clean. -/
theorem nativeSource_spare_reject_zero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : NativePreparationLocation p α ha h₀ e) (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (ψ : R → ℂ) (f : W) (r : R) (q y w other x : W) (bank : PreBank I p)
    (hreject : PairedReplacement.reject p (zeroLabelCode α h₀ d)
      (reedSolomon α (2 * d + 1)) (PairedReplacement.packProbe p q y) = 1) :
    (nativeSourceBranch p R α ha h₀ e .spare loc K f *ᵥ ψ)
      (selectedSourceRecord p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
        ((r, w), bank) q y other x) = 0 := by
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  simpa only [hdim, nativeSourceBranch, Submodule.coe_toAddSubgroup] using
    nativeSource_complement_spare_reject_zero p α ha h₀ e (by omega) loc K ψ f
      r q y w other x bank (by simpa only [hdim] using hreject)

/-- For any actual final record, a single native replacement in block
one, two or five leaves the selected block in the one-site error space.
The matrix and its scalar are allowed to depend on the fixed record. -/
theorem nativeSource_complement_selected_supported (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (f : W) (r : R) (q y w other : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
    ∃ (J : Finset I) (E : Matrix W W ℂ), J.card ≤ 1 ∧ E.IsSupportedOn J ∧
      ∀ ψ : R → ℂ, (fun x =>
        (nativeSourceBranchWithPredicate p R α ha h₀ e (D : Set W) source loc K f *ᵥ ψ)
        (selectedSourceRecord p (C : Set W) (D : Set W) ((r, w), bank) q y other x)) =
          ψ r • (E *ᵥ syndromeTarget C) := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - d)).toAddSubgroup
  let S := syndromeTarget C
  let β := locatedPreparation p α ha h₀ e loc K
  let ks := source.kets p S β
  let z := PairedReplacement.reject p (C : Set W) (D : Set W) (PairedReplacement.packProbe p q y)
  let first := sourceFirst p (polynomialFourierWeights p α ha h₀) D ks.1 ks.2.1 q y
  let A := probeProfile p C 0 w bank
  have hrecord (ψ : R → ℂ) (x : W) :
      (nativeSourceBranchWithPredicate p R α ha h₀ e (D : Set W) source loc K f *ᵥ ψ)
        (selectedSourceRecord p (C : Set W) (D : Set W) ((r, w), bank) q y other x) =
      if (fun _ : I => z) = f then
        if z = 1 then (ψ r * A * ks.2.2 x) * first other
        else (ψ r * A * ks.2.2 other) * first x else 0 :=
    nativeSource_complement_on_selected p α ha h₀ e hd source loc K ψ f r q y w other x bank
  by_cases hf : (fun _ : I => z) = f
  · have hz : z = 0 ∨ z = 1 := by
      unfold z PairedReplacement.reject
      split_ifs <;> simp
    rcases hz with ha0 | hr
    · obtain ⟨J, E, hJ, hE, hfirst⟩ :=
        source_accept_supported_of_lt p α ha h₀ hd source β q y ha0
      change first = E *ᵥ S at hfirst
      refine ⟨J, (A * ks.2.2 other) • E, hJ, hE.smul _, ?_⟩
      intro ψ
      funext x
      rw [hrecord, ite_eq_left hf, ite_eq_right (ha0.trans_ne zero_ne_one), hfirst,
        Matrix.smul_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · cases source with
      | first | second =>
        refine ⟨∅, (A * first other) • (1 : Matrix W W ℂ), by simp,
          (Matrix.isSupportedOn_one ∅).smul _, ?_⟩
        intro ψ
        funext x
        rw [hrecord, ite_eq_left hf, ite_eq_left hr, Matrix.smul_mulVec, Matrix.one_mulVec]
        change (ψ r * A * S x) * first other = ψ r * ((A * first other) * S x)
        ring
      | spare =>
        refine ⟨∅, 0, by simp, Matrix.IsSupportedOn.zero _, ?_⟩
        intro ψ
        funext x
        rw [Matrix.zero_mulVec, smul_zero]
        exact nativeSource_complement_spare_reject_zero p α ha h₀ e hd loc K ψ f
          r q y w other x bank hr
  · refine ⟨∅, 0, by simp, Matrix.IsSupportedOn.zero _, ?_⟩
    intro ψ
    funext x
    rw [hrecord, ite_eq_right hf, Matrix.zero_mulVec, smul_zero]
    rfl

/-- For any actual final record, a single native replacement in block
one, two or five leaves the selected block in the one-site error space.
The matrix and its scalar are allowed to depend on the fixed record. -/
theorem nativeSource_selected_supported (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (source : SourceResource) (loc : NativePreparationLocation p α ha h₀ e)
    (K : Matrix (loc.Local p) (loc.Local p) ℂ)
    (f : W) (r : R) (q y w other : W) (bank : PreBank I p) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    ∃ (J : Finset I) (E : Matrix W W ℂ), J.card ≤ 1 ∧ E.IsSupportedOn J ∧
      ∀ ψ : R → ℂ, (fun x => (nativeSourceBranch p R α ha h₀ e source loc K f *ᵥ ψ)
        (selectedSourceRecord p (C : Set W) (D : Set W) ((r, w), bank) q y other x)) =
          ψ r • (E *ᵥ syndromeTarget C) := by
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  simpa only [hdim, nativeSourceBranch, Submodule.coe_toAddSubgroup] using
    nativeSource_complement_selected_supported p α ha h₀ e (by omega) source loc K
      f r q y w other bank

end FTQCLean.AharonovBenOr.PreparedFactory
