/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.Preparation

/-!
# Faults in the fourth resource block

The branch of the factory with a coherent fourth resource, and local replacements in the preparation
of that resource.
-/

/-!
## Fourth-resource preparation faults

An after-location dit displacement on either output of an elementary
SUM in the fourth resource encoder propagates through its actual
linear suffix. The displacement at the resource boundary can have
large support. The integrated branch theorem handles that full shift.
-/

section

open Matrix FTQCLean.ReversibleArithmetic
open FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes
open FeedbackGate

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

private theorem perm_eq_forward {A : Type} [DecidableEq A] (e : Equiv.Perm A) :
    Qudit.permMatrix e = forwardMatrix e := by
  ext y x
  simp [forwardMatrix, Qudit.permMatrix_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

omit [Fintype I] [DecidableEq I] in
private theorem translate_symm (u x : Word I p) : (Equiv.addRight u).symm x = x - u := by
  apply (Equiv.addRight u).injective
  rw [Equiv.apply_symm_apply]
  exact (sub_add_cancel x u).symm

omit [Fintype I] in
private theorem sumSchedule_add (gs : List (FeedbackGate I p))
    (hs : ∀ g ∈ gs, ∃ (c t : I) (h : c ≠ t), g = .sum c t h) (x y : Word I p) :
    schedulePerm gs (x + y) = schedulePerm gs x + schedulePerm gs y := by
  induction gs generalizing x y with
  | nil => rfl
  | cons g gs ih =>
    rw [schedulePerm_cons, schedulePerm_cons, schedulePerm_cons]
    have hg : g.perm (x + y) = g.perm x + g.perm y := by
      obtain ⟨c, t, h, rfl⟩ := hs g List.mem_cons_self
      funext i
      by_cases hi : i = t
      · subst i
        simp [FeedbackGate.offset, FeedbackGate.target]
        abel
      · simp [FeedbackGate.offset, FeedbackGate.target, hi]
    rw [hg, ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))]

omit [Fintype I] in
theorem sumSchedule_neg (gs : List (FeedbackGate I p))
    (hs : ∀ g ∈ gs, ∃ (c t : I) (h : c ≠ t), g = .sum c t h) (x : Word I p) :
    schedulePerm gs (-x) = -schedulePerm gs x := by
  have h := sumSchedule_add p gs hs
  have hzero : schedulePerm gs (0 : Word I p) = 0 := by
    have hz := h 0 0
    rw [zero_add] at hz
    exact add_left_cancel (show _ + _ = _ + (0 : Word I p) by simpa only [add_zero] using hz.symm)
  apply eq_neg_of_add_eq_zero_left
  rw [← h, neg_add_cancel, hzero]

/-- Transport an arbitrary dit displacement through a native SUM
suffix. This is an exact ket identity on arbitrary input amplitudes. -/
theorem shift_through_sum_suffix (gs : List (FeedbackGate I p))
    (hs : ∀ g ∈ gs, ∃ (c t : I) (h : c ≠ t), g = .sum c t h)
    (u : Word I p) (ψ : Word I p → ℂ) :
    eval (gs.map FeedbackGate.addressed) *ᵥ (forwardMatrix (Equiv.addRight u) *ᵥ ψ) =
      forwardMatrix (Equiv.addRight (schedulePerm gs u)) *ᵥ
        (eval (gs.map FeedbackGate.addressed) *ᵥ ψ) := by
  rw [FeedbackGate.eval_addressed, perm_eq_forward]
  simp only [forwardMatrix_mulVec, translate_symm]
  funext y
  congr 1
  let E := schedulePerm gs
  change E.symm y - u = E.symm (y - E u)
  apply E.injective
  rw [Equiv.apply_symm_apply]
  have hsub : E (E.symm y - u) = E (E.symm y) - E u := by
    apply eq_sub_of_add_eq
    rw [← sumSchedule_add p gs hs, sub_add_cancel]
  rw [hsub, Equiv.apply_symm_apply]

/-- A dit displacement whose changes lie on the nominated elementary
ports is an operator on exactly that allowed region. -/
theorem displacement_supported (S : Finset I) (u : Word I p)
    (hu : ∀ i ∉ S, u i = 0) :
    forwardMatrix (Equiv.addRight u) ∈ ManyBody.supportedOperators
      (fun _ : I => ZMod p) S := by
  rw [← perm_eq_forward]
  constructor
  · intro y x ⟨i, hi, hne⟩
    apply ite_eq_right
    intro he
    exact hne (by rw [he]; change x i + u i = x i; rw [hu i hi, add_zero])
  · intro y x y' x' hy hx h0 h0'
    simp only [Qudit.permMatrix_apply]
    have he (a b : Word I p) (h : ∀ i ∉ S, a i = b i) :
        a = (Equiv.addRight u) b ↔ ∀ i ∈ S, a i = b i + u i := by
      constructor
      · rintro rfl i _
        rfl
      · intro ht
        funext i
        change a i = b i + u i
        by_cases hi : i ∈ S
        · exact ht i hi
        · rw [hu i hi, add_zero]
          exact h i hi
    rw [show (if y = (Equiv.addRight u) x then (1 : ℂ) else 0) =
      if ∀ i ∈ S, y i = x i + u i then 1 else 0 from
      ite_congr (propext (he y x h0)) (fun _ => rfl) (fun _ => rfl)]
    apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
    apply propext
    rw [he y' x' h0']
    constructor <;> intro h i hi
    · rw [← hy i hi, ← hx i hi]
      exact h i hi
    · rw [hy i hi, hx i hi]
      exact h i hi

/-- The actual fourth preparation with an after-gate dit fault.
The two ideal pieces are the literal native SUM prefix and suffix. -/
noncomputable def faultedFourth (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (u : Word I p) : Word I p → ℂ :=
  eval (after.map FeedbackGate.addressed) *ᵥ
    (forwardMatrix (Equiv.addRight u) *ᵥ
      (g.addressed.op *ᵥ (eval (before.map FeedbackGate.addressed) *ᵥ
        (fun y => (FifthPreparation.seedFourier p e).op y 0))))

/-- A fault in any physical SUM of the fourth encoder is represented
by a late fourth-resource displacement. The affected port set is
the actual address of that location. -/
theorem fourth_sum_fault (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (hcut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) =
      before ++ g :: after)
    (u : Word I p) (hu : ∀ i ∉ g.ports, u i = 0) :
    forwardMatrix (Equiv.addRight u) * g.addressed.op ∈ ManyBody.supportedOperators
      (fun _ : I => ZMod p) g.ports ∧
      faultedFourth p e before after g u =
        forwardMatrix (Equiv.addRight (schedulePerm after u)) *ᵥ
          (fun y => FifthPreparation.preparationOp p α ha h₀ e y 0) := by
  refine ⟨mul_mem (displacement_supported p g.ports u hu) g.addressed.supported, ?_⟩
  have hsum (a : FeedbackGate I p) (ha' : a ∈ after) : ∃ (c t : I) (h : c ≠ t), a = .sum c t h :=
    ZeroLabelEncoder.schedule_mem_sum e _ (by rw [hcut]; simp [ha'])
  rw [faultedFourth, shift_through_sum_suffix p after hsum]
  congr 1
  have he :
      eval (after.map FeedbackGate.addressed) *
          (g.addressed.op * eval (before.map FeedbackGate.addressed)) =
        eval ((ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e)).map
          FeedbackGate.addressed) := by
    rw [hcut, List.map_append, List.map_cons, eval_append, eval, Matrix.mul_assoc]
  simp only [Matrix.mulVec_mulVec, he, FifthPreparation.preparationOp, Matrix.mul_apply]
  rfl

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Run the complete factory on a physically supplied fourth resource. -/
noncomputable def factoryWithFourth (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (β : Word I p → ℂ) (f : Word I p) : Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (beforeTail p α ha h₀ d (attachHeadWithFourth p R α ha h₀ e β))

/-- A dit displacement within any fourth preparation SUM still gives
the exact joint keep branch. It may leave a different fourth word
and preliminary record. The branch identity retains both. -/
theorem factory_fourth_sum_fault (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (hcut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) =
      before ++ g :: after)
    (u : Word I p) (hu : ∀ i ∉ g.ports, u i = 0) (f : Word I p) :
    factoryWithFourth p R α ha h₀ e (faultedFourth p e before after g u) f =
      if f = 0 then keptAmplitude p R α h₀ d (schedulePerm after u) else 0 := by
  rw [(fourth_sum_fault p α ha h₀ e before after g hcut u hu).2]
  change nativeFactoryBranch p R α ha h₀ e (schedulePerm after u) f = _
  exact nativeFactoryBranch_eq p α ha h₀ e hm _ f

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Coherent local replacement in fourth-block preparation

A located operator is supplied on just the addressed ports. The
preparation prefix and suffix and every factory gate and record remain
literal. The two-sided expansion is for a single operator, so different
matrix units contribute off-diagonal terms to the same fixed record.
-/

section

open Matrix FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

abbrev Ports (p : ℕ) {I : Type} (S : Finset I) := {i // i ∈ S} → ZMod p

/-- Replace a single preparation gate by one Kraus operator on its
ports. The native seed Fourier and the other SUMs run ideally. -/
noncomputable def fourthReplacement (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    Word I p → ℂ :=
  eval (after.map FeedbackGate.addressed) *ᵥ
    (Matrix.placeOn g.ports K *ᵥ (eval (before.map FeedbackGate.addressed) *ᵥ
      (fun y => (FifthPreparation.seedFourier p e).op y 0)))

theorem fourthReplacement_supported (g : FeedbackGate I p)
    (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    Matrix.placeOn g.ports K ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) g.ports :=
  Matrix.isSupportedOn_placeOn _ _

/-- A supported after-location phase, Weyl, or general operator is a
special case of replacing the addressed gate by a local Kraus matrix. -/
theorem afterLocation_as_replacement (g : FeedbackGate I p) (E : Matrix (Word I p) (Word I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) g.ports) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      E * g.addressed.op = Matrix.placeOn g.ports K := by
  exact (Matrix.isSupportedOn_iff_exists_placeOn (X := fun _ : I => ZMod p)
    (A := E * g.addressed.op) (S := g.ports)).mp (mul_mem hE g.addressed.supported)

/-- For a cut in the actual native schedule, the replacement is
equivalently an operator at the resource boundary. Its support is
bounded by the existing addressed suffix light cone. -/
theorem fourthReplacement_boundary (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p)
    (hcut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) =
      before ++ g :: after)
    (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : I => ZMod p)
        (forward (after.map FeedbackGate.addressed) g.ports),
      fourthReplacement p e before after g K =
        E *ᵥ (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) := by
  obtain ⟨E, hE, he⟩ := replace_one (before.map FeedbackGate.addressed)
    (after.map FeedbackGate.addressed) g.addressed (Matrix.placeOn g.ports K)
    (fourthReplacement_supported p g K)
  refine ⟨E, hE, ?_⟩
  rw [fourthReplacement, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he]
  have hlist : List.map FeedbackGate.addressed (before ++ g :: after) =
      before.map FeedbackGate.addressed ++ g.addressed :: after.map FeedbackGate.addressed := by
    simp
  rw [← hlist, ← hcut, ← Matrix.mulVec_mulVec]
  rfl

omit [Fintype R] in
private theorem attach_add (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (u v : Word I p → ℂ) :
    attachHeadWithFourth p R α ha h₀ e (u + v) =
      attachHeadWithFourth p R α ha h₀ e u + attachHeadWithFourth p R α ha h₀ e v := by
  ext t r
  change attachHeadWithFourth p R α ha h₀ e (u + v) t r =
    attachHeadWithFourth p R α ha h₀ e u t r + attachHeadWithFourth p R α ha h₀ e v t r
  simp only [attachHeadWithFourth, headTensor, Pi.add_apply]
  ring

omit [Fintype R] in
private theorem attach_smul (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (c : ℂ) (u : Word I p → ℂ) :
    attachHeadWithFourth p R α ha h₀ e (c • u) =
      c • attachHeadWithFourth p R α ha h₀ e u := by
  ext t r
  change attachHeadWithFourth p R α ha h₀ e (c • u) t r =
    c * attachHeadWithFourth p R α ha h₀ e u t r
  simp only [attachHeadWithFourth, headTensor, Pi.smul_apply, smul_eq_mul]
  ring

/-- The complete fixed-record amplitude is linear in the fourth
resource ket, with the reference still in the domain and range. -/
noncomputable def fourthBranchLinear (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (f : Word I p) : (Word I p → ℂ) →ₗ[ℂ] Matrix (TailOutput R I p) R ℂ where
  toFun β := factoryWithFourth p R α ha h₀ e β f
  map_add' u v := by
    simp only [factoryWithFourth, beforeTail, afterTail, attach_add, Matrix.mul_add,
      Matrix.submatrix_add, Pi.add_apply]
  map_smul' c u := by
    simp only [factoryWithFourth, beforeTail, afterTail, attach_smul, Matrix.mul_smul,
      Matrix.submatrix_smul, Pi.smul_apply, RingHom.id_apply]

/-- Linear resource preparation through an actual SUM cut. -/
noncomputable def fillReplacementLinear (e : Fin d ↪ I)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p) :
    Matrix (Ports p g.ports) (Ports p g.ports) ℂ →ₗ[ℂ] (Word I p → ℂ) where
  toFun := fourthReplacement p e before after g
  map_add' K L := by
    rw [fourthReplacement, Matrix.placeOn_add, Matrix.add_mulVec, Matrix.mulVec_add]
    rfl
  map_smul' c K := by
    rw [RingHom.id_apply, fourthReplacement, Matrix.placeOn_smul, Matrix.smul_mulVec,
      Matrix.mulVec_smul]
    rfl

/-- The linear map from a physical replacement on the declared ports
to the complete fixed-record factory amplitude. -/
noncomputable def replacementBranchLinear (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p) (f : Word I p) :
    Matrix (Ports p g.ports) (Ports p g.ports) ℂ →ₗ[ℂ] Matrix (TailOutput R I p) R ℂ :=
  (fourthBranchLinear p R α ha h₀ e f).comp (fillReplacementLinear p e before after g)

theorem replacementBranchLinear_apply (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (f : Word I p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    replacementBranchLinear p R α ha h₀ e before after g f K =
      factoryWithFourth p R α ha h₀ e (fourthReplacement p e before after g K) f := rfl

omit [Fintype R] [DecidableEq R] in
/-- Matrix-unit expansion for a linear fixed-record operator. -/
theorem branch_matrixUnits {P O : Type} [Fintype P] [DecidableEq P]
    (B : Matrix P P ℂ →ₗ[ℂ] Matrix O R ℂ) (K : Matrix P P ℂ) :
    B K = ∑ z : P × P, K z.1 z.2 • B (Matrix.single z.1 z.2 1) := by
  classical
  have hK : K = ∑ z : P × P, K z.1 z.2 • Matrix.single z.1 z.2 1 := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single K]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hK]
  simp only [map_sum, map_smul]

omit [DecidableEq R] in
/-- Coherent matrix-unit expansion of an unnormalized record. -/
theorem branch_crossTerms {P O : Type} [Fintype P] [DecidableEq P]
    (B : Matrix P P ℂ →ₗ[ℂ] Matrix O R ℂ) (K : Matrix P P ℂ) (ρ : Matrix R R ℂ) :
    let A := fun z : P × P => K z.1 z.2 • B (Matrix.single z.1 z.2 1)
    (KrausFamily.single (B K)).map ρ = ∑ z, ∑ z', A z * ρ * (A z')ᴴ := by
  dsimp only
  rw [KrausFamily.map_single, branch_matrixUnits B K]
  simp only [Matrix.sum_mul, Matrix.conjTranspose_sum, Matrix.mul_sum]
  exact Finset.sum_comm

/-- Matrix-unit expansion on just the gate ports, before taking a
norm or applying the branch to a density matrix. -/
theorem replacementBranch_matrixUnits (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (f : Word I p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    replacementBranchLinear p R α ha h₀ e before after g f K =
      ∑ z : Ports p g.ports × Ports p g.ports, K z.1 z.2 •
        replacementBranchLinear p R α ha h₀ e before after g f (Matrix.single z.1 z.2 1) := by
  exact branch_matrixUnits _ K

/-- For a fixed Kraus operator and record, every ordered pair of local
matrix units contributes. In particular the reference coherences and
cross terms between different matrix units remain in the branch. -/
theorem replacementBranch_crossTerms (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (f : Word I p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
    (ρ : Matrix R R ℂ) :
    let B := replacementBranchLinear p R α ha h₀ e before after g f
    let A := fun z : Ports p g.ports × Ports p g.ports => K z.1 z.2 •
      B (Matrix.single z.1 z.2 1)
    (KrausFamily.single (B K)).map ρ = ∑ z, ∑ z', A z * ρ * (A z')ᴴ := by
  exact branch_crossTerms _ K ρ

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## The five-block branch with a coherent fourth resource

Conditioning a ket amplitude on a fourth word produces a third ket
supported on the zero-label code. In the published Fourier basis it is
translation invariant along the complementary code, without requiring
uniformity on that code. Both prepared output blocks are thus clean
throughout the final paired test and elementary swap.
-/

section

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
    Matrix.kronecker_mulVec_prod (1 : Matrix Unit Unit ℂ) _ (fun _ => 1) k,
    Matrix.one_mulVec] at hi
  simpa only [one_mul, c] using hi.symm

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

end
