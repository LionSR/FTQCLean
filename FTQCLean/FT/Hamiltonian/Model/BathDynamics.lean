/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.Form

/-!
# Lemma 15.6 for any dynamics of the bath

Definition 15.2 asks nothing of the Hamiltonian `H_B` of the bath, which may be unbounded; the
noise strength bounds the coupling only. Only the evolution of the bath by itself matters: let `U s`
be the unitary operator of this evolution up to the time `s`. In the interaction picture of the
bath the generator is `H_S + U† H_SB U`, without a Hamiltonian of the bath, the coupling terms are
as local as before and have the same norms. The evolution of computer and bath is `1 ⊗ U T` times
the Dyson series of this generator.

## Main definitions

* `HamNoise.HamModel.interactionPicture`: the model in the interaction picture of the bath.
* `HamNoise.HamModel.bathEvolution`: the evolution of computer and bath, for any evolution of the
  bath.
* `HamNoise.HamModel.bathW`: its fault-path operators.

## Main statements

* `HamNoise.HamModel.faultPathExpansion_bathEvolution`: **Lemma 15.6** for any family of unitary
  operators as the evolution of the bath.

Integrability of the coupling terms is asked in the interaction picture, in operator norm. For a
Hamiltonian of the bath that is a bounded operator, integrable in time, no evolution of the bath
has to be given (`HamNoise.HamModel.IsRegular.faultPathExpansion`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6, eqs. (15.39)-(15.42).
-/

open Matrix Finset MeasureTheory

namespace QHam

open CoherentTower

variable {X : Type} [Fintype X] [DecidableEq X] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of an operator on the bath. -/
theorem star_matB_one_left (E : H →L[ℂ] H) :
    star (matB (1 : Matrix X X ℂ) E) = matB 1 (star E) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ Φ
  simp [PiLp.inner_apply, matB_apply, Matrix.one_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-- A unitary operator on the bath is a unitary operator of computer and bath. -/
theorem matB_one_left_mem_unitary {E : H →L[ℂ] H}
    (hE : E ∈ unitary (H →L[ℂ] H)) :
    matB (1 : Matrix X X ℂ) E ∈ unitary (CoherentTower.Op X H) := by
  rw [Unitary.mem_iff] at hE ⊢
  rw [star_matB_one_left, matB_mul, matB_mul, hE.1, hE.2, one_mul, matB_one]
  exact ⟨rfl, rfl⟩

end QHam

namespace HamNoise.HamModel

open QHam CoherentTower NonMarkovianModel NonMarkovianLimit

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel I H r)

/-- **The model in the interaction picture of the bath**, for the evolution `U` of the bath by
itself: the Hamiltonian of the bath is absent, and the coupling terms are `U† H_a U`. The
Hamiltonian `M.HB` is not used. -/
noncomputable def interactionPicture (U : ℝ → H →L[ℂ] H) : HamModel I H r :=
  { M with
    HB := fun _ => 0
    HB_isSelfAdjoint := fun _ => .zero _
    hSB := fun a s => matB 1 (star (U s)) * M.hSB a s * matB 1 (U s)
    hSB_isSelfAdjoint := fun a s => by
      rw [← star_matB_one_left]
      exact (M.hSB_isSelfAdjoint a s).conjugate' _
    cloc_some := fun j hj a l h => ⟨(M.cloc_some j hj a l h).1, fun s hs =>
      mul_mem (mul_mem (matB_mem_tensAlg (one_mem _) _) ((M.cloc_some j hj a l h).2 s hs))
        (matB_mem_tensAlg (one_mem _) _)⟩
    cloc_none := fun j hj a h s hs => by
      rw [M.cloc_none j hj a h s hs, mul_zero, zero_mul] }

/-- **The evolution of computer and bath** when the bath evolves by itself by the operators `U s`:
the Dyson series of the interaction picture, followed by the evolution of the bath. -/
noncomputable def bathEvolution (U : ℝ → H →L[ℂ] H) : CoherentTower.Op I.X H :=
  matB 1 (U M.steps) * (M.interactionPicture U).evolution

/-- **The fault-path operators** when the bath evolves by itself by the operators `U s`: those of
the interaction picture, followed by the evolution of the bath. -/
noncomputable def bathW (U : ℝ → H →L[ℂ] H) (Φ : Finset I.Loc) : CoherentTower.Op I.X H :=
  matB 1 (U M.steps) * (M.interactionPicture U).W Φ

/-- **The fault-path expansion for any dynamics of the bath**: the fault-path operators sum to the
evolution of computer and bath. -/
theorem sum_bathW (U : ℝ → H →L[ℂ] H) : ∑ Φ, M.bathW U Φ = M.bathEvolution U := by
  simp only [bathW, bathEvolution]
  rw [← mul_sum, sum_W]

variable {M}

/-- The coupling terms have the same norms in the interaction picture of the bath. -/
theorem norm_interactionPicture_hSB {U : ℝ → H →L[ℂ] H} (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (a : Fin (r + 1)) (s : ℝ) : ‖(M.interactionPicture U).hSB a s‖ = ‖M.hSB a s‖ := by
  have h1 := matB_one_left_mem_unitary (X := I.X) (hU s)
  have h2 := matB_one_left_mem_unitary (X := I.X) (Unitary.star_mem (hU s))
  exact (CStarRing.norm_mul_mem_unitary (matB 1 (star (U s)) * M.hSB a s) h1).trans
    (CStarRing.norm_mem_unitary_mul (M.hSB a s) h2)

/-- An operator of the bath after the last time step does not change the bound of the fault-path
operators. -/
theorem isLocallyBounded_bathW {U : ℝ → H →L[ℂ] H} (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (hM : (M.interactionPicture U).IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded (M.bathW U) fun l => locCount M.cloc M.steps (some l) * η := by
  have h := hM.isLocallyBounded_W (η := η)
    fun a s hs => (norm_interactionPicture_hSB hU a s).trans_le (hη a s hs)
  have hV := matB_one_left_mem_unitary (X := I.X) (hU M.steps)
  intro S
  simp only [bathW]
  rw [← mul_sum, CStarRing.norm_mem_unitary_mul _ hV]
  exact h S

/-- The ideal locations of an operator are the same in the interaction picture of the bath. -/
theorem interactionPicture_idealOutside (U : ℝ → H →L[ℂ] H) (Φ : Finset I.Loc) :
    (M.interactionPicture U).idealOutside Φ = M.idealOutside Φ := by
  have h (l : List I.Loc) : (M.interactionPicture U).badAlg Φ l = M.badAlg Φ l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [badAlg, badAlg, ih]
      rfl
  unfold idealOutside
  simp only [h]
  rfl

/-- An operator on the bath after the last time step does not change the ideal locations of an
operator. -/
theorem matB_one_mul_mem_idealOutside {Φ : Finset I.Loc} (E : H →L[ℂ] H)
    {T : CoherentTower.Op I.X H} (hT : T ∈ M.idealOutside Φ) :
    matB 1 E * T ∈ M.idealOutside Φ := by
  refine Submodule.span_induction (p := fun T _ => matB 1 E * T ∈ M.idealOutside Φ)
    ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, M.steps = n + 1 := ⟨M.steps - 1, by have := M.one_le_steps; omega⟩
    refine Submodule.subset_span ⟨Function.update Y n (matB 1 E * Y n), fun j hj => ?_, ?_⟩
    · rcases eq_or_ne j n with rfl | h
      · rw [Function.update_self]
        exact mul_mem (matB_mem_tensAlg (one_mem _) _) (hY j hj)
      · rw [Function.update_of_ne h]
        exact hY j hj
    · rw [hn, tprod_succ, tprod_succ, Function.update_self, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        matB_mul, matB_mul, one_mul, mul_one, one_mul, mul_one]
      exact congrArg _ (tprod_congr fun k hk => by rw [Function.update_of_ne hk.ne])
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ h h'
    rw [mul_add]
    exact Submodule.add_mem _ h h'
  · intro c _ _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c h

/-- **Lemma 15.6 for any dynamics of the bath** (Gottesman, eqs. (15.39)-(15.42)). Let a computer
performing a circuit be coupled to a bath, any Hilbert space, that evolves by itself by unitary
operators `U s`, whatever its Hamiltonian. Let the coupling terms have norm at most `η` during the
computation, the noise strength, and let every location have at most `m` of them. If the terms are
integrable in the interaction picture of the bath, the evolution of computer and bath is the sum
of the operators `M.bathW U Φ = 1 ⊗ U T · W_Φ` over the sets `Φ` of locations, and

* the operator of `Φ` performs the ideal operation at the locations outside `Φ`;
* its norm is at most `(m η) ^ |Φ|`, and so is the norm of the sum of the operators of all sets
  containing `Φ`. -/
theorem faultPathExpansion_bathEvolution {U : ℝ → H →L[ℂ] H}
    (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H)) (hM : (M.interactionPicture U).IsRegular)
    (hI : I.IsLocal) {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) {m : ℕ}
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) :
    ∑ Φ, M.bathW U Φ = M.bathEvolution U ∧ (∀ Φ, M.bathW U Φ ∈ M.idealOutside Φ) ∧
      (∀ Φ, ‖M.bathW U Φ‖ ≤ (m * η) ^ #Φ) ∧ ∀ Φ, ‖∑ Ξ with Φ ⊆ Ξ, M.bathW U Ξ‖ ≤ (m * η) ^ #Φ := by
  obtain ⟨-, h2, h3, h4⟩ := hM.faultPathExpansion hI (η := η)
    (fun a s hs => (norm_interactionPicture_hSB hU a s).trans_le (hη a s hs)) (m := m) hm
  have hV := matB_one_left_mem_unitary (X := I.X) (hU M.steps)
  refine ⟨M.sum_bathW U, fun Φ => matB_one_mul_mem_idealOutside _
    (interactionPicture_idealOutside U Φ ▸ h2 Φ), fun Φ => ?_, fun Φ => ?_⟩
  · rw [bathW, CStarRing.norm_mem_unitary_mul _ hV]
    exact h3 Φ
  · simp only [bathW]
    rw [← mul_sum, CStarRing.norm_mem_unitary_mul _ hV]
    exact h4 Φ

end HamNoise.HamModel
