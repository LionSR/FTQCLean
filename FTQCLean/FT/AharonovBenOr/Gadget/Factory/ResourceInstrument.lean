/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PreliminaryInstrument

/-!
# Mixed initializers in the five native factory resources

Each Kraus column is attached at the named physical resource before its
seed Fourier and fill gates. Other resources are prepared by the ideal
native schedule. All five locations retain the same environment index
through the subsequent native controls and final report.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryResourceInstrument

open PreparedFactory FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryScratchInstrument (fourierWithReference fourierWithReference_isometry
  fourierWithReference_column)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open FTQCLean.ReversibleArithmetic (forwardMatrix_mulVec)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "H" => Head R I p
local notation "Live" => PrivateRejectionFlags.LiveData (Spectators R I p) I p
local notation "Bank" => PrivateRejectionFlags.Bank I p
local notation "Pre" => WithPreBank R I p
local notation "TRef" => TailReference R I p
local notation "In" => TailInput R I p
local notation "Work" => TailOutput R I p

local instance : Fintype H := inferInstance
local instance : Fintype Pre := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq W := inferInstance
local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq Live := inferInstance
local instance : DecidableEq H := inferInstance
local instance : DecidableEq Pre := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

section Allocation

omit [Fintype I] in
/-- The actual allocation: other coordinates are computational zero,
and the sole initialized coordinate is an independent input dit. -/
def initializeAt (i : I) : D ↪ W where
  toFun u := Function.update 0 i u
  inj' := by
    intro u v h
    simpa using congrFun h i

omit [Fintype I] in
@[simp] theorem initializeAt_apply_self (i : I) (u : D) : initializeAt p i u i = u := by
  change Function.update (0 : W) i u i = u
  exact Function.update_self i u (0 : W)

omit [Fintype I] in
theorem initializeAt_apply_ne (i j : I) (h : j ≠ i) (u : D) : initializeAt p i u j = 0 := by
  change Function.update (0 : W) i u j = 0
  exact Function.update_of_ne h u (0 : W)

/-- The seed initializer ket is exactly a rectangular embedding of the
local column, not a channel on arbitrary already present inputs. -/
theorem initializeAt_mulVec (i : I) (a : D → ℂ) :
    Matrix.basisInclusion (initializeAt p i) *ᵥ a = seedInitializationKet p i a := by
  funext x
  by_cases hx : ∀ j, j ≠ i → x j = 0
  · have he : initializeAt p i (x i) = x := by
      funext j
      by_cases hj : j = i
      · subst j
        exact initializeAt_apply_self p i (x i)
      · rw [initializeAt_apply_ne p i j hj, hx j hj]
    conv_lhs => rw [← he]
    have hE : (Matrix.basisInclusion (initializeAt p i) *ᵥ a)
        (initializeAt p i (x i)) = a (x i) := by
      rw [Matrix.mulVec, dotProduct]
      change (∑ u, (if initializeAt p i (x i) = initializeAt p i u then (1 : ℂ)
        else 0) * a u) = a (x i)
      simp [(initializeAt p i).injective.eq_iff]
    rw [hE]
    unfold seedInitializationKet
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj, hx j hj]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · push Not at hx
    obtain ⟨j, hj, hz⟩ := hx
    rw [Matrix.mulVec, dotProduct, seedInitializationKet,
      Finset.prod_eq_zero (Finset.mem_univ j)]
    · apply Finset.sum_eq_zero
      intro u _
      change (if x = initializeAt p i u then (1 : ℂ) else 0) * a u = 0
      rw [ite_eq_right (fun he => hz ((congrFun he j).trans
        (initializeAt_apply_ne p i j hj u))), zero_mul]
    · simp [hj, hz]

theorem preparation_isometry (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (FifthPreparation.preparationOp p α ha h₀ e)ᴴ *
      FifthPreparation.preparationOp p α ha h₀ e = 1 := by
  unfold FifthPreparation.preparationOp
  exact isometry_mul
    (Matrix.mem_unitaryGroup_iff'.mp (AddressedFaultSupport.eval_unitary _))
    (Matrix.mem_unitaryGroup_iff'.mp (FifthPreparation.seedFourier p e).op_mem_unitaryGroup)

noncomputable abbrev prepared (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) (K : KrausFamily PUnit D) : KrausFamily PUnit W :=
  followMatrix K (FifthPreparation.preparationOp p α ha h₀ e *
    Matrix.basisInclusion (initializeAt p i))

theorem prepared_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (prepared p α ha h₀ e i K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _
    (isometry_mul (preparation_isometry p α ha h₀ e) (Matrix.basisInclusion_isIsometry _))]
  exact KrausFamily.isTP_iff_effect_eq_one.mp hK

/-- Each environment alternative, not merely the sum, keeps its
original preparation weight through the seed and fill circuit. -/
theorem prepared_gram (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) (K : KrausFamily PUnit D) (t : K.Index) :
    ((prepared p α ha h₀ e i K).op t)ᴴ * (prepared p α ha h₀ e i K).op t =
      (K.op t)ᴴ * K.op t := by
  let V : Matrix W D ℂ := FifthPreparation.preparationOp p α ha h₀ e *
    Matrix.basisInclusion (initializeAt p i)
  have hV : Vᴴ * V = 1 :=
    isometry_mul (preparation_isometry p α ha h₀ e) (Matrix.basisInclusion_isIsometry _)
  change (V * K.op t)ᴴ * (V * K.op t) = _
  rw [gram_mul, hV, Matrix.mul_one]

theorem prepared_column (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) (K : KrausFamily PUnit D) (t : K.Index) :
    (fun x => (prepared p α ha h₀ e i K).op t x PUnit.unit) =
      FifthPreparation.preparationOp p α ha h₀ e *ᵥ
        seedInitializationKet p i (fun a => K.op t a PUnit.unit) := by
  let U := FifthPreparation.preparationOp p α ha h₀ e
  let J : Matrix W D ℂ := Matrix.basisInclusion (initializeAt p i)
  let L := K.op t
  change (U * J * L).col PUnit.unit = U *ᵥ seedInitializationKet p i (L.col PUnit.unit)
  rw [← initializeAt_mulVec, Matrix.mulVec_mulVec]
  rfl

theorem prepared_zero_column (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) (t : (KrausFamily.prepare (0 : D)).Index) :
    (fun x => (prepared p α ha h₀ e i (KrausFamily.prepare 0)).op t x PUnit.unit) =
      fun x => FifthPreparation.preparationOp p α ha h₀ e x 0 := by
  funext x
  change (FifthPreparation.preparationOp p α ha h₀ e *
    Matrix.basisInclusion (initializeAt p i) *
      Matrix.single (0 : D) PUnit.unit (1 : ℂ)) x PUnit.unit = _
  rw [Matrix.mul_single_apply_same, mul_one, Matrix.mul_basisInclusion_apply]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    exact initializeAt_apply_self p i 0
  · exact initializeAt_apply_ne p i j h 0

end Allocation

section Attach

/-- The squared length of a possibly unnormalized Kraus column. -/
noncomputable def ketWeight (a : W → ℂ) : ℂ := ∑ x, star (a x) * a x

/-- Tensor attachment in the published physical block order, leaving
the reference coordinate unchanged. -/
noncomputable def attachColumns (a b c d e : W → ℂ) : Matrix H R ℂ :=
  fun t r => headTensor p (fun s => if s = r then 1 else 0) a b c d e t

theorem attachColumns_gram (a b c d e : W → ℂ) :
    (attachColumns (R := R) p a b c d e)ᴴ * attachColumns p a b c d e =
      (ketWeight p b * ketWeight p e * ketWeight p a * ketWeight p c * ketWeight p d) •
        (1 : Matrix R R ℂ) := by
  ext r r'
  let χ : R → ℂ := fun s => if s = r ∧ s = r' then 1 else 0
  let factor (f : W → ℂ) (w : W) := star (f w) * f w
  let extend {X : Type} (f : X → ℂ) (g : W → ℂ) : X × W → ℂ :=
    fun x => f x.1 * factor g x.2
  have hs {X : Type} [Fintype X] (f : X → ℂ) (g : W → ℂ) :
      (∑ x, extend f g x) = (∑ x, f x) * ketWeight p g := by
    unfold extend ketWeight factor
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hp (t : H) :
      (attachColumns p a b c d e)ᴴ r t * attachColumns p a b c d e t r' =
        extend (extend (extend (extend (extend χ b) e) a) c) d t := by
    simp only [Matrix.conjTranspose_apply, attachColumns, headTensor, star_mul, extend, factor, χ]
    by_cases hr : t.1.1.1.1.1 = r <;> by_cases hr' : t.1.1.1.1.1 = r' <;>
      simp [hr, hr'] <;> ring_nf
  have hχ : (∑ s, χ s) = (1 : Matrix R R ℂ) r r' := by
    simp only [χ, Matrix.one_apply]
    by_cases h : r = r'
    · subst r'
      simp
    · simp [h, show ∀ s : R, ¬(s = r ∧ s = r') from
        fun _ hs => h (hs.1.symm.trans hs.2)]
  rw [Matrix.mul_apply]
  simp_rw [hp]
  rw [hs, hs, hs, hs, hs, hχ]
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

noncomputable abbrev cleanWord (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : W → ℂ :=
  fun x => FifthPreparation.preparationOp p α ha h₀ e x 0

theorem cleanWord_weight (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) : ketWeight p (cleanWord p α ha h₀ e) = 1 := by
  have h := congrFun (congrFun (preparation_isometry p α ha h₀ e) 0) 0
  exact h.trans (by simp)

noncomputable def attachResource (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (β : W → ℂ) : Matrix H R ℂ :=
  let c := cleanWord p α ha h₀ e
  match l with
  | .inl .first => attachColumns p β c c c c
  | .inl .second => attachColumns p c β c c c
  | .inl .spare => attachColumns p c c c c β
  | .inr .third => attachColumns p c c β c c
  | .inr .fourth => attachColumns p c c c β c

theorem attachResource_gram (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (β : W → ℂ) :
    (attachResource p α ha h₀ e l β)ᴴ * attachResource p α ha h₀ e l β =
      ketWeight p β • (1 : Matrix R R ℂ) := by
  rcases l with b | b <;> cases b <;>
    simp only [attachResource, attachColumns_gram, cleanWord_weight, one_mul, mul_one]

omit [Fintype R] in
theorem attachResource_clean (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (l : SourceResource ⊕ ProbeResource) :
    attachResource p α ha h₀ e l (cleanWord p α ha h₀ e) = attachHead p R α ha h₀ e 0 := by
  rw [attachHead, forwardMatrix_mulVec]
  have h : (fun x => (cleanWord p α ha h₀ e) ((Equiv.addRight (0 : W)).symm x)) =
      cleanWord p α ha h₀ e := by
    have hE : Equiv.addRight (0 : W) = Equiv.refl W := by
      apply Equiv.ext
      intro x
      exact add_zero x
    rw [hE]
    rfl
  change _ = attachHeadWithFourth p R α ha h₀ e
    (fun x => cleanWord p α ha h₀ e ((Equiv.addRight (0 : W)).symm x))
  rw [h]
  rcases l with b | b <;> cases b <;> rfl

noncomputable abbrev attached (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D) : KrausFamily R H :=
  ⟨K.Index, fun t => attachResource p α ha h₀ e l
    (fun x => (prepared p α ha h₀ e i K).op t x PUnit.unit)⟩

theorem attached_gram (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D) (t : K.Index) :
    ((attached p α ha h₀ e l i K).op t)ᴴ * (attached p α ha h₀ e l i K).op t =
      ((K.op t)ᴴ * K.op t) PUnit.unit PUnit.unit • (1 : Matrix R R ℂ) := by
  let P := prepared p α ha h₀ e i K
  have h : ketWeight p (fun x => P.op t x PUnit.unit) =
      ((K.op t)ᴴ * K.op t) PUnit.unit PUnit.unit :=
    congrFun (congrFun (prepared_gram p α ha h₀ e i K t) PUnit.unit) PUnit.unit
  exact (attachResource_gram p α ha h₀ e l _).trans (congrArg (· • (1 : Matrix R R ℂ)) h)

theorem attached_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) {K : KrausFamily PUnit D}
    (hK : K.IsTP) : (attached (R := R) p α ha h₀ e l i K).IsTP := by
  have hsum : (∑ t : K.Index, ((K.op t)ᴴ * K.op t) PUnit.unit PUnit.unit) = 1 := by
    rw [← Matrix.sum_apply]
    change K.effect PUnit.unit PUnit.unit = 1
    rw [KrausFamily.isTP_iff_effect_eq_one.mp hK, Matrix.one_apply_eq]
  rw [KrausFamily.isTP_iff_effect_eq_one]
  change (∑ t : K.Index, ((attached p α ha h₀ e l i K).op t)ᴴ *
    (attached p α ha h₀ e l i K).op t) = (1 : Matrix R R ℂ)
  calc
    _ = ∑ t : K.Index, ((K.op t)ᴴ * K.op t) PUnit.unit PUnit.unit •
        (1 : Matrix R R ℂ) :=
      Finset.sum_congr rfl fun t _ => attached_gram p α ha h₀ e l i K t
    _ = _ := by rw [← Finset.sum_smul, hsum, one_smul]

end Attach

section PhysicalLocation

open FactoryInitialization (Initializer resourceBlock)

/-- Identify the physical birth in the native chronological schedule,
independently of the supplied environment alternative. -/
noncomputable def resourceLocation {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) : Initializer p e := by
  classical
  exact if hi : i ∈ Set.range e then .seed l (Classical.choose hi) else .nonseed l i hi

open scoped Classical in
theorem resourceLocation_step {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) :
    (resourceLocation p e l i).step p =
      if i ∈ Set.range e then .initializeSeed (resourceBlock l) i
      else .initializeResource (resourceBlock l) i := by
  by_cases hi : i ∈ Set.range e
  · simp [resourceLocation, hi, Initializer.step, Classical.choose_spec hi]
  · simp [resourceLocation, hi, Initializer.step]

theorem resourceLocation_step_mem (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) :
    (resourceLocation p e l i).step p ∈ Schedule.nativeSchedule p α ha h₀ e :=
  Initializer.step_mem p α ha h₀ e (resourceLocation p e l i)

end PhysicalLocation

section NativePrefix

/-- The resource-dependent columns before the native paired compiler
are the original ones, for all five named resource blocks. -/
theorem resourceInput_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (a : W → ℂ) :
    RecoveryComplementaryEarly.resourceInput (R := R) p α ha h₀ e l a =
      beforeTail p α ha h₀ d (attachResource p α ha h₀ e l a) := by
  rcases l with b | b <;> cases b <;> rfl

noncomputable abbrev headProgram (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) :
    Matrix H H ℂ :=
  rotate13 p (polynomialFourierWeights p α ha h₀) * (sum34 p * sum12 p)

theorem headProgram_isometry (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) :
    (headProgram (R := R) p α ha h₀)ᴴ * headProgram (R := R) p α ha h₀ = 1 :=
  isometry_mul (rotate13_isometry p _) (isometry_mul (sum34_isometry p) (sum12_isometry p))

/-- Run the ideal head gates and actual preliminary copy and predicate
program, but do not condition on any flag. -/
noncomputable abbrev beforeControl (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) : Matrix (H × Bank) H ℂ :=
  PrivateRejectionFlags.prepare p Live (zeroLabelCode α h₀ d) * headProgram p α ha h₀

theorem beforeControl_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) :
    (beforeControl (R := R) p α ha h₀ d)ᴴ * beforeControl (R := R) p α ha h₀ d = 1 := by
  apply isometry_mul _ (headProgram_isometry p α ha h₀)
  rw [PrivateRejectionFlags.prepare_eq]
  exact Matrix.basisInclusion_isIsometry _

theorem control_beforeControl (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (A : Matrix H R ℂ) :
    FactoryPreliminaryInstrument.control p α ha h₀ * (beforeControl p α ha h₀ d * A) =
      beforeTail p α ha h₀ d A := by
  simp only [FactoryPreliminaryInstrument.control, beforeControl, headProgram, beforeTail,
    PrivateRejectionFlags.prepareAndControl, Matrix.mul_assoc]

noncomputable abbrev bankFamily (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D) :
    KrausFamily R (H × Bank) :=
  followMatrix (attached p α ha h₀ e l i K) (beforeControl p α ha h₀ d)

noncomputable abbrev resourcePrefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D) : KrausFamily R Work :=
  FactoryPreliminaryInstrument.finish p α ha h₀ d (bankFamily p α ha h₀ e l i K)

theorem resourcePrefix_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (resourcePrefix (R := R) p α ha h₀ e l i K).IsTP := by
  apply FactoryPreliminaryInstrument.finish_isTP
  rw [KrausFamily.isTP_iff_effect_eq_one,
    followMatrix_effect _ (beforeControl_isometry p α ha h₀ d)]
  exact KrausFamily.isTP_iff_effect_eq_one.mp (attached_isTP p α ha h₀ e l i hK)

/-- The equality is at the original unnormalized report, not merely
after taking its trace. The environment alternative remains fixed. -/
theorem resourcePrefix_branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I)
    (K : KrausFamily PUnit D) (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (resourcePrefix p α ha h₀ e l i K).op t =
      RecoveryComplementaryEarly.resourceInitializerBranch p α ha h₀ e l i
        (fun x => K.op t x PUnit.unit) f := by
  rw [FactoryPreliminaryInstrument.finish_branch p α ha h₀ d
    (bankFamily p α ha h₀ e l i K) t f,
    RecoveryComplementaryEarly.resourceInitializerBranch, resourceInput_eq]
  congr 1
  let A : Matrix H R ℂ := attachResource p α ha h₀ e l
    (fun x => (prepared p α ha h₀ e i K).op t x PUnit.unit)
  change FactoryPreliminaryInstrument.control p α ha h₀ * (beforeControl p α ha h₀ d * A) = _
  rw [control_beforeControl]
  exact congrArg (fun β => beforeTail p α ha h₀ d (attachResource p α ha h₀ e l β))
    (prepared_column p α ha h₀ e i K t)

theorem resourcePrefix_clean (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (t : (KrausFamily.prepare (0 : D)).Index) :
    (resourcePrefix p α ha h₀ e l i (KrausFamily.prepare 0)).op t =
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e := by
  let U : Matrix Work In ℂ := ElementaryReplacement.prepareAndReplace p TRef
    (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
  let row : In ≃ Pre := (tailLayout p).symm
  let A : Matrix H R ℂ := attachResource p α ha h₀ e l
    (fun x => (prepared p α ha h₀ e i (KrausFamily.prepare 0)).op t x PUnit.unit)
  change U * ((FactoryPreliminaryInstrument.control p α ha h₀ *
    (beforeControl p α ha h₀ d * A) : Matrix Pre R ℂ).submatrix row id) =
    U * (nativeBeforeTail p R α ha h₀ e 0).submatrix row id
  rw [control_beforeControl]
  have h : A = attachHead p R α ha h₀ e 0 :=
    (congrArg (attachResource (R := R) p α ha h₀ e l)
      (prepared_zero_column p α ha h₀ e i t)).trans (attachResource_clean p α ha h₀ e l)
  rw [h]
  rfl

theorem slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hpos : 1 ≤ d) (hd : d < Fintype.card I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D) :
    let T := terminal p (resourcePrefix (R := R) p α ha h₀ e l i K)
    ∀ j a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro t ψ b
  rw [funext fun f => resourcePrefix_branch p α ha h₀ e l i K t f]
  obtain ⟨g, hg⟩ := RecoveryComplementaryEarly.resourceInitializer_resolve (R := R)
    p α ha h₀ e hpos l i (fun x => K.op t x PUnit.unit)
  rw [funext hg]
  exact RecoveryComplementaryEarly.Fault.support p α ha h₀ e hd g ψ b

end NativePrefix

section Decoding

theorem decoded_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (decode p α ha h₀ d (terminal p (resourcePrefix (R := R) p α ha h₀ e l i K))).IsTP :=
  (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (slice_support p α ha h₀ e (by omega) (by omega) l i K)).mpr
      (resourcePrefix_isTP p α ha h₀ e l i hK)

theorem phase_reportEffect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D) (f : W) :
    let P := resourcePrefix (R := R) p α ha h₀ e l i K
    let T := terminal p P
    reportEffect (decode p α ha h₀ d T) (report p P) f = reportEffect T (report p P) f :=
  decode_reportEffect p α ha h₀ hm hd _ _ f fun j _ =>
    slice_support p α ha h₀ e (by omega) (by omega) l i K j

theorem outcome_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D)
    (ρ : Matrix R R ℂ) (f : W) :
    let P := resourcePrefix p α ha h₀ e l i K
    let Q := decode p α ha h₀ d (terminal p P)
    outcome Q (report p P) ρ f =
      Matrix.single 0 0 (1 : ℂ) ⊗ₖ outcome (restrictLabel Q 0) (report p P) ρ f := by
  apply FactoryDecodedInstrument.outcome_zero p α ha h₀ hm hd
  exact fun j _ => slice_support p α ha h₀ e (by omega) (by omega) l i K j

noncomputable abbrev ditInstrument (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D) :
    KrausFamily R (W × R) :=
  followMatrix (terminal p (resourcePrefix p α ha h₀ e l i K))
    (fourierWithReference p α ha h₀)

theorem ditInstrument_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (ditInstrument (R := R) p α ha h₀ e l i K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ditInstrument,
    followMatrix_effect _ (fourierWithReference_isometry p α ha h₀), terminal_effect]
  exact KrausFamily.isTP_iff_effect_eq_one.mp (resourcePrefix_isTP p α ha h₀ e l i hK)

theorem ditInstrument_reportEffect (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I)
    (l : SourceResource ⊕ ProbeResource) (i : I) (K : KrausFamily PUnit D) (f : W) :
    let P := resourcePrefix (R := R) p α ha h₀ e l i K
    reportEffect (ditInstrument p α ha h₀ e l i K) (report p P) f =
      reportEffect (terminal p P) (report p P) f := by
  dsimp only
  let P := resourcePrefix (R := R) p α ha h₀ e l i K
  apply reportEffect_of_gram (terminal p P) (fun j => fourierWithReference p α ha h₀ *
    (terminal p P).op j)
  intro j _
  rw [gram_mul, fourierWithReference_isometry, Matrix.mul_one]

theorem ditInstrument_slice_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hpos : 1 ≤ d) (hm : Fintype.card I = 3 * d + 1)
    (e : Fin (2 * d) ↪ I) (l : SourceResource ⊕ ProbeResource)
    (i : I) (K : KrausFamily PUnit D) :
    let T := ditInstrument (R := R) p α ha h₀ e l i K
    ∀ j a r, SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  intro j a r
  let P := resourcePrefix (R := R) p α ha h₀ e l i K
  change SelectedSupport p _ (fun x =>
    (fourierWithReference (R := R) p α ha h₀ * (terminal p P).op j :
      Matrix (W × R) R ℂ) (x, r) a)
  rw [fourierWithReference_column]
  apply RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
  exact slice_support p α ha h₀ e (by omega) (by omega) l i K j a r

end Decoding

end FTQCLean.AharonovBenOr.FactoryResourceInstrument
