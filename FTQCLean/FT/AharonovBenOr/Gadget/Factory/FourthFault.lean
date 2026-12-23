/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PreparedFactory

/-!
# Fourth-resource preparation faults

An after-location dit displacement on either output of an elementary
SUM in the fourth resource encoder propagates through its actual
linear suffix. The displacement at the resource boundary can have
large support. The integrated branch theorem handles that full shift.
-/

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
