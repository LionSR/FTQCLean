/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InitializationCut
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BoundaryRecovery

/-!
# Initialization of nonseed resource dits

At positive degree each nonseed is used by a fill SUM. The ideal seed
layer is the identity on that dit. The resulting faulty preparation
is exactly a physical replacement of the first such SUM.
-/

open Matrix ManyBody
open FTQCLean.AddressedFaultSupport (eval)

namespace FTQCLean.AharonovBenOr.FactoryInitialization

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

open ZeroLabelEncoder PreparedFactory

/-- The relevant use of the positive-degree condition. The evaluation
word of X proves that the encoder's target is a nonzero linear form. -/
theorem nonseed_touched (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (s : I) (hs : s ∉ Set.range e) :
    ∃ g ∈ schedule e (encode α ha h₀ e), s ∈ g.addressed.ports := by
  classical
  have hα : α ∈ zeroLabelCode α h₀ d := by
    apply (mem_zeroLabelCode α h₀).mpr
    exact ⟨Polynomial.X, by simpa using hd, by simp, by simp⟩
  let L := encode α ha h₀ e
  have hn : L (readSeeds e α) s ≠ 0 := by
    change encode α ha h₀ e (readSeeds e α) s ≠ 0
    rw [encode_readSeeds α ha h₀ e hα]
    exact h₀ s
  obtain ⟨j, hj⟩ : ∃ j, coeff L j s ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    rw [apply_eq_sum]
    simp [h]
  let g : FeedbackGate I p := .sum (e j) s (fun eq => hs ⟨j, eq⟩)
  refine ⟨g, ?_, g.target_mem_ports⟩
  rw [schedule, fillSchedule]
  apply List.mem_flatMap.mpr
  refine ⟨(j, ⟨s, hs⟩), by simp, ?_⟩
  have hp : (coeff L j s).val ≠ 0 := fun h => hj ((ZMod.val_eq_zero _).mp h)
  exact List.mem_replicate.mpr ⟨hp, rfl⟩

private theorem blankKet (s : I) (a : ZMod p → ℂ) :
    seedInitializationKet p s a = inputOp p s a *ᵥ (Pi.single (0 : Word I p) 1) := by
  classical
  funext x
  rw [seedInitializationKet, Matrix.mulVec_single_one, Matrix.col_apply, inputOp,
    placeAt_eq_piKronecker, piKronecker_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = s
  · subst i
    simp
  · rw [Function.update_of_ne hi, ite_eq_right hi, Matrix.one_apply]
    simp [Pi.single_apply]

private theorem seed_commutes (e : Fin d ↪ I) (s : I) (hs : s ∉ Set.range e)
    (a : ZMod p → ℂ) : Commute (FifthPreparation.seedFourier p e).op (inputOp p s a) := by
  classical
  change _ * _ = _ * _
  rw [FifthPreparation.seedFourier, QuantumCircuit.UnitaryCircuit.op_onsite, inputOp,
    placeAt_eq_piKronecker, piKronecker_mul, piKronecker_mul]
  congr 1
  funext i
  by_cases hi : i = s
  · subst i
    simp [hs]
  · simp [Function.update_of_ne hi]

/-- The faulty native output ket uses the real first fill gate.
The supplied local ket can have arbitrary complex amplitudes. -/
theorem nonseed_preparation_eq (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (s : I) (hs : s ∉ Set.range e)
    (a : ZMod p → ℂ) (f : FirstTouch p FeedbackGate.addressed
      (schedule e (encode α ha h₀ e)) s) :
    ∃ K : Matrix (Ports p f.gate.ports) (Ports p f.gate.ports) ℂ,
      FifthPreparation.preparationOp p α ha h₀ e *ᵥ seedInitializationKet p s a =
        locatedPreparation p α ha h₀ e (.fill f.before f.after f.gate f.cut) K := by
  obtain ⟨K, hK⟩ := (Matrix.isSupportedOn_iff_exists_placeOn
    (X := fun _ : I => ZMod p)).mp
    ((ManyBody.mem_supportedOperators_iff (X := fun _ : I => ZMod p)).mp
      (f.replacement_supported a))
  refine ⟨K, ?_⟩
  rw [FifthPreparation.preparationOp, blankKet, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    (seed_commutes p e s hs a).eq, ← Matrix.mul_assoc, f.eval_replacement]
  change _ = eval (f.after.map FeedbackGate.addressed) *ᵥ
    (Matrix.placeOn f.gate.ports K *ᵥ (eval (f.before.map FeedbackGate.addressed) *ᵥ
      (fun y => (FifthPreparation.seedFourier p e).op y 0)))
  rw [hK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

/-- Obtain the first fill cut and its replacement for every nonseed
site of a positive-degree resource. -/
theorem nonseed_location (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hd : 1 ≤ d)
    (s : I) (hs : s ∉ Set.range e) (a : ZMod p → ℂ) :
    ∃ loc : NativePreparationLocation p α ha h₀ e,
      ∃ K : Matrix (loc.Local p) (loc.Local p) ℂ,
        FifthPreparation.preparationOp p α ha h₀ e *ᵥ seedInitializationKet p s a =
          locatedPreparation p α ha h₀ e loc K := by
  obtain ⟨f⟩ := FirstTouch.exists_of_mem p FeedbackGate.addressed _ _
    (nonseed_touched p α ha h₀ e hd s hs)
  obtain ⟨K, hK⟩ := nonseed_preparation_eq p α ha h₀ e s hs a f
  exact ⟨.fill f.before f.after f.gate f.cut, K, hK⟩

end FTQCLean.AharonovBenOr.FactoryInitialization
