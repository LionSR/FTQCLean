/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.KickMemoryScale
import FTQCLean.FT.Sweep.SymbolicCircuit
import FTQCLean.FT.WeylClassical

/-!
# The memory for a commuting Gaussian bosonic bath

The qubits couple to a bosonic bath (an abstract Weyl system in a quasi-free state,
`WeylDephasing.lean`) through vectors `f_l`, one for every location `l` of the circuit. The noise
periods of the circuit are given as matrices `Us`, `Ds` whose entries are polynomials in the Weyl
operators of the couplings (the group algebra `ℂ[V]` of `WeylClassical.lean`); the state of the data
qubits is obtained by tracing out the bath (`commutingBathState`).

* `commutingBathState_eq_mean`: **if all couplings have real mutual inner products, the state is
  the mean over a classical Gaussian field of the states of the circuit with the noise evaluated
  at the field.**
* `commuting_bath_memory`: **the memory for such a bath.**
-/

open Finset Matrix MeasureTheory ProbabilityTheory Complex WeylDephasing
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T J : ℕ} [NeZero L]

/-- The weights of the field of `gaussian_memory` on all variables: `0` for the uniform
variables. -/
noncomputable def scaleWeight (K : ScaleWeights L T J) (lam δ : ℝ) (l : Fin T × Slot L) :
    Var L T J → ℝ
  | .inl _ => 0
  | .inr c => lam * ((128 : ℝ) ^ (-δ)) ^ (c.1 : ℕ) * K.w c.1 l c.2

theorem field_scaleWeight (K : ScaleWeights L T J) (lam δ : ℝ) (x : Var L T J → ℝ)
    (l : Fin T × Slot L) : WeylDephasing.field (scaleWeight K lam δ) x l = K.field lam δ l x := by
  simp only [WeylDephasing.field, ScaleWeights.field, ScaleWeights.part, Fintype.sum_sum_type,
    scaleWeight, zero_mul, sum_const_zero, zero_add, Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun c _ => sum_congr rfl fun y _ => by ring

theorem gaussianWhereUsed_scaleWeight (K : ScaleWeights L T J) (lam δ : ℝ) :
    GaussianWhereUsed (scaleWeight K lam δ) varLaw := by
  rintro (v | c) ⟨l, hl⟩
  · exact absurd rfl hl
  · rfl

/-- **The bath gives the field of `gaussian_memory`**: the covariance of the couplings is that of
the field `K.field lam δ`, `Re⟨f_l, T f_m⟩ / 2 = ∑_{i,c} lam² 128^(-2δi) w_{ilc} w_{imc}`. These are
the covariances of `gaussian_memory`, which decay as slowly as `r^(-2δ)` in space and time
(`FieldCorrelation.lean`); a general spectral density of the bath is not of this form. -/
def CouplesAsScaleField {𝒜 H : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : WeylSystem 𝒜 H} (Q : QuasiFree S)
    (f : Fin T × Slot L → H) (K : ScaleWeights L T J) (lam δ : ℝ) : Prop :=
  ∀ l m, ∑ v, scaleWeight K lam δ l v * scaleWeight K lam δ m v = (⟪f l, Q.T (f m)⟫_ℂ).re / 2

/-- **The state of the data qubits with the bath traced out**, for the records summed, with the
noise periods `Us`, `Ds` in the group algebra of the couplings. -/
noncomputable def commutingBathState {𝒜 H : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : WeylSystem 𝒜 H} (Q : QuasiFree S)
    (f : Fin T × Slot L → H) (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) {B : Type}
    (M : InvariantMachine 2 B) (ℓ : ℕ)
    (Us : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit)
      (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)))
    (Ds : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit)
      (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)))
    (ψ : (Toric.Edge L → F2) → ℂ) : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ rs : Fin (T + 1) → Anc L → F2, Matrix.of fun y y' =>
    reducedState Q f hf (symKraus M ℓ Us Ds rs)
      (vecMulVec (withBath ψ fun _ => 1) (star (withBath ψ fun _ => 1))) (y, ()) (y', ())

/-- The entries of `K ρ K^*` for a pure state `ρ`. -/
theorem mul_vecMulVec_mul {n : Type*} [Fintype n] (K : Matrix n n ℂ) (v : n → ℂ) :
    K * vecMulVec v (star v) * Kᴴ = vecMulVec (K *ᵥ v) (star (K *ᵥ v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- The state of the circuit with the noise evaluated by `φ`, as a sum over the records. -/
theorem periodState_map_eq_sum {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (Us : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) R)
    (Ds : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) R)
    (ψ : (Toric.Edge L → F2) → ℂ) (φ : R →ₐ[ℂ] ℂ) :
    periodState M ℓ (fun t k => (Us t k).map φ) (fun t => (Ds t).map φ) ψ (fun _ => 1) =
      ∑ rs : Fin (T + 1) → Anc L → F2, Matrix.of fun y y' =>
        ((symKraus M ℓ Us Ds rs).map φ *
          vecMulVec (withBath ψ fun _ : Unit => (1 : ℂ)) (star (withBath ψ fun _ => (1 : ℂ))) *
          ((symKraus M ℓ Us Ds rs).map φ)ᴴ :
            Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) ℂ)
          (y, ()) (y', ()) := by
  simp only [map_symKraus, mul_vecMulVec_mul]
  rw [periodState, Fintype.sum_prod_type]
  refine sum_congr rfl fun rs _ => ?_
  ext y y'
  simp only [Fintype.univ_unit, sum_singleton, vecMulVec_apply, Pi.star_apply, of_apply]

/-- **Tracing out a commuting Gaussian bath gives the mean over the classical field of the states
of the circuit with the noise evaluated at the field.** -/
theorem commutingBathState_eq_mean {𝒜 H : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜]
    [StarModule ℂ 𝒜] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : WeylSystem 𝒜 H}
    (Q : QuasiFree S) (f : Fin T × Slot L → H) (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0)
    (K : ScaleWeights L T J) {lam δ : ℝ} (hcov : CouplesAsScaleField Q f K lam δ) {B : Type}
    (M : InvariantMachine 2 B) (ℓ : ℕ)
    (Us : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit)
      (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)))
    (Ds : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit)
      (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)))
    (ψ : (Toric.Edge L → F2) → ℂ) :
    commutingBathState Q f hf M ℓ Us Ds ψ = meanMatrix (fieldLaw L T J) fun x =>
      periodState M ℓ (fun t k => (Us t k).map (toField (scaleWeight K lam δ) x))
        (fun t => (Ds t).map (toField (scaleWeight K lam δ) x)) ψ fun _ => 1 := by
  set w := scaleWeight K lam δ
  set ρ := vecMulVec (withBath ψ fun _ : Unit => (1 : ℂ)) (star (withBath ψ fun _ => 1))
  have hred : ∀ rs, reducedState Q f hf (symKraus M ℓ Us Ds rs) ρ =
      meanMatrix (fieldLaw L T J) fun x => (symKraus M ℓ Us Ds rs).map (toField w x) * ρ *
        ((symKraus M ℓ Us Ds rs).map (toField w x))ᴴ := fun rs =>
    reducedState_eq_mean Q f hf w hcov (gaussianWhereUsed_scaleWeight K lam δ) _ ρ
  have hstate := fun x => periodState_map_eq_sum M ℓ Us Ds ψ (toField w x)
  ext y y'
  have h1 : ∀ rs, reducedState Q f hf (symKraus M ℓ Us Ds rs) ρ (y, ()) (y', ()) =
      ∫ x, ((symKraus M ℓ Us Ds rs).map (toField w x) * ρ *
        ((symKraus M ℓ Us Ds rs).map (toField w x))ᴴ) (y, ()) (y', ()) ∂(fieldLaw L T J) :=
    fun rs => by rw [hred rs]; rfl
  have hint : ∀ rs, Integrable (fun x => ((symKraus M ℓ Us Ds rs).map (toField w x) * ρ *
      ((symKraus M ℓ Us Ds rs).map (toField w x))ᴴ) (y, ()) (y', ())) (fieldLaw L T J) :=
    fun rs => integrable_entry (ν := varLaw) w _ ρ _ _
  calc commutingBathState Q f hf M ℓ Us Ds ψ y y'
      = ∑ rs, reducedState Q f hf (symKraus M ℓ Us Ds rs) ρ (y, ()) (y', ()) := by
        rw [commutingBathState, Matrix.sum_apply]; rfl
    _ = ∑ rs, ∫ x, ((symKraus M ℓ Us Ds rs).map (toField w x) * ρ *
        ((symKraus M ℓ Us Ds rs).map (toField w x))ᴴ) (y, ()) (y', ()) ∂(fieldLaw L T J) :=
        sum_congr rfl fun rs _ => h1 rs
    _ = ∫ x, ∑ rs, ((symKraus M ℓ Us Ds rs).map (toField w x) * ρ *
        ((symKraus M ℓ Us Ds rs).map (toField w x))ᴴ) (y, ()) (y', ()) ∂(fieldLaw L T J) :=
        (integral_finsetSum _ fun rs _ => hint rs).symm
    _ = _ := by
        simp only [meanMatrix, of_apply, hstate, Matrix.sum_apply]
        rfl

end LocalDecoder.Sweep.Circuit
