/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.FeedbackFidelity
import FTQCLean.Quantum.Channel.Operations

/-!
# Uniform inverse corrections

For any finite menu, averaging the inverse corrections gives
a feasible trial point in the fidelity dual. If this average
is unchanged by each correction, as for a projective group
action, the trial point is optimal. The same invariance also
characterizes heralded preparation exactly.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder

namespace BellPair

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Fintype Ω]
    {U τ : Ω → Matrix A A ℂ} {ρ σ ω : Matrix A A ℂ}

private noncomputable def inverseMixture (U : Ω → Matrix A A ℂ) : KrausFamily A A :=
  KrausFamily.mixture (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) (fun i => (U i)ᴴ)

/-- The uniform average of the inverse conjugations. -/
noncomputable def averageUndo (U : Ω → Matrix A A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  (inverseMixture U).map

omit [DecidableEq A] in
theorem averageUndo_apply (U : Ω → Matrix A A ℂ) (X : Matrix A A ℂ) :
    averageUndo U X = (Fintype.card Ω : ℝ)⁻¹ • ∑ i, (U i)ᴴ * X * U i := by
  rw [averageUndo, inverseMixture, KrausFamily.map_mixture (by intros; positivity)]
  simp only [conjTranspose_conjTranspose, Complex.coe_smul, Finset.smul_sum]

omit [DecidableEq A] in
theorem averageUndo_mono (U : Ω → Matrix A A ℂ) : Monotone (averageUndo U) := by
  intro X Y h
  rw [← sub_nonneg, ← map_sub]
  exact ((inverseMixture U).map_posSemidef (Matrix.le_iff.mp h)).nonneg

variable [Nonempty Ω]

private theorem tp (hu : ∀ i, U i ∈ unitaryGroup A ℂ) : (inverseMixture U).IsTP := by
  apply KrausFamily.isTP_mixture (fun _ => by positivity)
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  · intro i
    rw [conjTranspose_conjTranspose]
    exact (hu i).2

theorem averageUndo_one (hu : ∀ i, U i ∈ unitaryGroup A ℂ) :
    averageUndo U 1 = 1 := by
  have he (i) : (U i)ᴴ * U i = 1 := (hu i).1
  simp only [averageUndo_apply, Matrix.mul_one, he, sum_const, card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity : (Fintype.card Ω : ℝ) ≠ 0)]

theorem transfer_averageUndo (hu : ∀ i, U i ∈ unitaryGroup A ℂ) (hp : ρ.PosSemidef) :
    Transfer U (averageUndo U ρ) ρ := by
  let ξ := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹ • ρ
  have hs : ∑ i, ξ i = ρ := by
    unfold ξ
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]
  have h := Transfer.of_undo hu (τ := ξ) (fun _ => hp.smul (by positivity))
  rw [hs] at h
  simpa only [ξ, averageUndo_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum] using h

/-- The uniform trial point gives an achievable fidelity even
without any group structure. -/
theorem prepare_of_average [Nonempty A] (hu : ∀ i, U i ∈ unitaryGroup A ℂ)
    (hp : ρ.PosSemidef) :
    ∃ σ, CanPrepare U σ ∧ σ.trace = 1 ∧
      rootFidelity (averageUndo U ρ) ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)) ≤
        rootFidelity ρ σ :=
  (canPrepare_fidelity_iff U hp _).2 ⟨_, transfer_averageUndo hu hp, le_rfl⟩

/-- Invariance of the average under any single applied correction.
This ignores phases and is independent of any group presentation. -/
def Invariant (U : Ω → Matrix A A ℂ) : Prop :=
  ∀ i X, averageUndo U (U i * X * (U i)ᴴ) = averageUndo U X

omit [Nonempty Ω] in
theorem Invariant.transfer (hi : Invariant U) (h : Transfer U ρ σ) :
    averageUndo U ρ = averageUndo U σ := by
  obtain ⟨_, ξ, _, rfl, rfl⟩ := h
  simp only [map_sum, hi _ _]

/-- **Optimal fidelity for a closed menu.** One average on the
target exactly determines the deterministic optimum. -/
theorem Invariant.fidelity_iff [Nonempty A] (hi : Invariant U)
    (hu : ∀ i, U i ∈ unitaryGroup A ℂ) (hp : ρ.PosSemidef) (f : ℝ) :
    (∃ σ, CanPrepare U σ ∧ σ.trace = 1 ∧ f ≤ rootFidelity ρ σ) ↔
      f ≤ rootFidelity (averageUndo U ρ) ((Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)) := by
  rw [canPrepare_fidelity_iff U hp]
  refine ⟨?_, fun hf => ⟨_, transfer_averageUndo hu hp, hf⟩⟩
  rintro ⟨η, h, hf⟩
  let ω := (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)
  have hw : ω.PosSemidef := PosSemidef.one.smul (by positivity)
  have hl : f ≤ rootFidelity (averageUndo U η) (averageUndo U ω) :=
    hf.trans ((tp hu).rootFidelity_le h.posSemidef.1 hw)
  rw [hi.transfer h] at hl
  simpa only [ω, (averageUndo U).map_smul_of_tower, averageUndo_one hu] using hl

/-- A uniform ensemble achieves every feasible inverse average.
In particular each successful message can give exactly the same
normalized state, even for mixed targets. -/
theorem uniform_ensemble (hu : ∀ i, U i ∈ unitaryGroup A ℂ) (hp : ρ.PosSemidef)
    (h : averageUndo U ρ ≤ (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ)) :
    Ensemble U (fun _ => (Fintype.card Ω : ℝ)⁻¹ • ρ) ∧
      (∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ • ρ) = ρ := by
  refine ⟨⟨hu, fun _ => hp.smul (by positivity), ?_⟩, ?_⟩
  · simpa only [averageUndo_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum] using h
  · rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]

/-- **Exact postselection criterion.** The target may be
subnormalized. Its trace is the total success probability. -/
theorem Invariant.canPrepare_iff (hi : Invariant U) (hu : ∀ i, U i ∈ unitaryGroup A ℂ)
    (hp : ρ.PosSemidef) :
    CanPrepare U ρ ↔ averageUndo U ρ ≤ (Fintype.card A : ℝ)⁻¹ • (1 : Matrix A A ℂ) := by
  constructor
  · rintro ⟨τ, h, rfl⟩
    have hs := Transfer.of_undo hu h.positive
    have hh := averageUndo_mono U h.marginal
    rwa [hi.transfer hs, (averageUndo U).map_smul_of_tower, averageUndo_one hu] at hh
  · exact fun h => ⟨_, uniform_ensemble hu hp h⟩

/-- A normalized feasible target of an invariant menu admits a
complete measurement with identical outputs in all branches. -/
theorem CanPrepare.realize_uniform [Nonempty A] (h : CanPrepare U ρ)
    (hi : Invariant U) (ht : ρ.trace = 1) :
    ∃ K : Ω → Matrix A A ℂ, ∑ i, (K i)ᴴ * K i = 1 ∧
      ∀ i, branch (U i) (K i) = (Fintype.card Ω : ℝ)⁻¹ • ρ := by
  have hu : ∀ i, U i ∈ unitaryGroup A ℂ := by
    obtain ⟨_, hτ, _⟩ := h
    exact hτ.unitary
  obtain ⟨he, hs⟩ := uniform_ensemble hu h.posSemidef
    ((hi.canPrepare_iff hu h.posSemidef).mp h)
  exact he.realize (by rwa [hs])

end BellPair
