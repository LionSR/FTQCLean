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
    (l : Fin T × Slot L) : WeylDephasing.kickField (scaleWeight K lam δ) x l = K.field lam δ l x :=
      by
  simp only [WeylDephasing.kickField, ScaleWeights.field, ScaleWeights.part, Fintype.sum_sum_type,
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

theorem integrable_periodState_map {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (Us : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit)
      (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)))
    (Ds : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit)
      (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)))
    (ψ : (Toric.Edge L → F2) → ℂ) (w : Fin T × Slot L → Var L T J → ℝ)
    (i j : Toric.Edge L → F2) :
    Integrable (fun x => periodState M ℓ (fun t k => (Us t k).map (toField w x))
      (fun t => (Ds t).map (toField w x)) ψ (fun _ => 1) i j) (fieldLaw L T J) := by
  have e : ∀ x, periodState M ℓ (fun t k => (Us t k).map (toField w x))
      (fun t => (Ds t).map (toField w x)) ψ (fun _ => 1) i j =
      ∑ rs : Fin (T + 1) → Anc L → F2, ((symKraus M ℓ Us Ds rs).map (toField w x) *
        vecMulVec (withBath ψ fun _ : Unit => (1 : ℂ)) (star (withBath ψ fun _ => (1 : ℂ))) *
        ((symKraus M ℓ Us Ds rs).map (toField w x))ᴴ :
          Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit) ℂ) (i, ()) (j, ()) :=
    fun x => by rw [periodState_map_eq_sum, Matrix.sum_apply]; rfl
  simp only [e]
  exact integrable_finsetSum _ fun rs _ => integrable_entry (ν := varLaw) w _ _ _ _

open ScaleWeights in
/-- **The memory for a commuting Gaussian bosonic bath.**

*The bath.* The qubits couple to a bosonic bath, an abstract Weyl system in a quasi-free state
(for example thermal), through vectors `f_l`, one for every location `l` of the whole circuit.
The inner products `⟨f_l, f_m⟩` are real for all pairs of locations (`hf`): the coupling operators
commute at all times, and the bath acts as a classical Gaussian field with an arbitrary
covariance in space and time. Here the covariance is that of the field of `gaussian_memory`
(`CouplesAsScaleField`), which may decay as slowly as `r^(-2δ)` for any `δ > 0`. The case of
couplings that do not commute (retarded commutators across time), the core of the question of
E. Novais, E. Mucciolo and H. Baranger (arXiv:0710.1624), is not treated.

*The noise periods.* The periods are given by matrices `Us`, `Ds` whose entries are polynomials
in the Weyl operators of the couplings. For pure dephasing the period of round `t` and step `k`
is meant to be `e^{-i θ(z)} W(f_z)` on the basis state `z` (`WeylDephasing.lean`), the form of the
exact solution of the pure-dephasing spin–boson model (J. H. Reina, L. Quiroga and N. F. Johnson,
Phys. Rev. A 65, 032326 (2002); E. Novais and H. U. Baranger, Phys. Rev. Lett. 97, 040501
(2006)); this form and the Ising phases `θ` are data, not derived. The theorem holds for any `Us`,
`Ds`.

*The hypothesis on the amplitudes.* For every value `x` of the field, the periods evaluated at
the field (the kicks `exp(-i φ Z)` and the Ising unitary, for pure dephasing) form a
`ForcedPeriodNoise` with the forced slots `|φ| > η` and the rate `q` (`hNU`, `hND`).
`KickPairRound.exists_forcedPeriodNoise` gives such noise for Hamiltonian periods (the large kicks,
then the interactions of pairs with `∑_s |J_{ls}| ≤ q²`, which needs `J` to decay faster than
`r^(-2)`); for pure dephasing this is proved in `commuting_bath_dephasing_memory`.

*The bound.* For every `L ≥ 5000 · 128^19` one machine decodes the state of the data qubits with
the bath traced out (`commutingBathState`) to trace distance at most
`(#locations + 18 (T + 1) L²) exp(-(A / (2 β^19)) (L / (5000 · 128^20))^κ)`, `κ = log₁₂₈ β`, under
the conditions of `field_kick_memory` on the constants. For `J` that decays as `r^(-α)` with
`α ≤ 2`, `power_law_no_memory` shows that no memory exists. What is new is the combination: a
quantum bath with commuting couplings and correlations of any power, with coherent interactions of
pairs. -/
theorem commuting_bath_memory {L : ℕ} [NeZero L] (hL : 5000 * 128 ^ 19 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T J : ℕ) (K : ScaleWeights L T J) {lam lam₀ δ θ R η A β τ q : ℝ},
        θ ^ 2 = (128 : ℝ) ^ (-δ) → 0 < θ → θ < 1 → 0 ≤ lam → lam ≤ lam₀ → 0 ≤ R →
        lam₀ * R / (1 - θ) ≤ η → 0 ≤ A → 1 < β → β ^ 20 ≤ 2 → β * θ ^ 2 ≤ 1 →
        2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2 → 0 < τ → τ ≤ 1 → 0 ≤ q →
        (1 + q) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A) →
        4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2) →
        ∀ {𝒜 H : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
          [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : WeylSystem 𝒜 H} (Q : QuasiFree S)
          (f : Fin T × Slot L → H) (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0),
        CouplesAsScaleField Q f K lam δ →
        ∀ (Us : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit)
            (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)))
          (Ds : Fin T → Matrix ((Toric.Edge L → F2) × Unit) ((Toric.Edge L → F2) × Unit)
            (AddMonoidAlgebra ℂ (Fin T × Slot L → ℝ)))
          (N : (x : Var L T J → ℝ) → (t : Fin T) →
            ForcedPeriodNoise L Unit q (K.forcedSlots lam δ η x t)),
        (∀ x t k, (N x t).U k = (Us t k).map (toField (scaleWeight K lam δ) x)) →
        (∀ x t, (N x t).D = (Ds t).map (toField (scaleWeight K lam δ) x)) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace,
        star ψ ⬝ᵥ ψ = 1 →
        traceDistance (vecMulVec ψ (star ψ)) (commutingBathState Q f hf M ℓ Us Ds ψ) ≤
          (Fintype.card (Fin T × Slot L) + 18 * ((T + 1) * (L : ℝ) ^ 2)) *
            Real.exp (-(A / (2 * β ^ 19)) *
              ((L : ℝ) / (5000 * 128 ^ 20)) ^ Real.logb 128 β) := by
  obtain ⟨B, hB, M, ℓ, hc, hℓ, h⟩ := field_kick_memory_scaled hL
  refine ⟨B, hB, M, ℓ, hc, hℓ, fun T J K lam lam₀ δ θ R η A β τ q hθ hθ0 hθ1 hlam hlam₀ hR0 hη
    hA hβ hβ20 hθβ hR hτ0 hτ1 hq hqA hC 𝒜 H _ _ _ _ _ _ S Q f hf hcov Us Ds N hNU hND ψ hψ
    hψ1 => ?_⟩
  set w := scaleWeight K lam δ
  have key : ∀ x, periodState M ℓ (fun t => (N x t).U) (fun t => (N x t).D) ψ (fun _ => 1) =
      periodState M ℓ (fun t k => (Us t k).map (toField w x))
        (fun t => (Ds t).map (toField w x)) ψ (fun _ => 1) := fun x => by
    have e1 : (fun t => (N x t).U) = fun t k => (Us t k).map (toField w x) :=
      funext fun t => funext fun k => hNU x t k
    have e2 : (fun t => (N x t).D) = fun t => (Ds t).map (toField w x) :=
      funext fun t => hND x t
    rw [e1, e2]
  have he : star (fun _ : Unit => (1 : ℂ)) ⬝ᵥ (fun _ => 1) = 1 := by
    simp [dotProduct]
  have hmeas : ∀ i j, AEStronglyMeasurable (fun x => periodState M ℓ (fun t => (N x t).U)
      (fun t => (N x t).D) ψ (fun _ => 1) i j) (fieldLaw L T J) := fun i j => by
    have e : (fun x => periodState M ℓ (fun t => (N x t).U) (fun t => (N x t).D) ψ
        (fun _ => 1) i j) = fun x => periodState M ℓ (fun t k => (Us t k).map (toField w x))
          (fun t => (Ds t).map (toField w x)) ψ (fun _ => 1) i j :=
      funext fun x => congrFun (congrFun (key x) i) j
    rw [e]
    exact (integrable_periodState_map M ℓ Us Ds ψ w i j).aestronglyMeasurable
  have hmean : commutingBathState Q f hf M ℓ Us Ds ψ = meanMatrix (fieldLaw L T J) fun x =>
      periodState M ℓ (fun t => (N x t).U) (fun t => (N x t).D) ψ (fun _ => 1) := by
    rw [commutingBathState_eq_mean Q f hf K hcov M ℓ Us Ds ψ]
    exact congrArg _ (funext fun x => (key x).symm)
  rw [hmean]
  exact h T J K hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20 hθβ hR hτ0 hτ1 hq hqA hC Unit N ψ hψ hψ1
    (fun _ => 1) he hmeas

end LocalDecoder.Sweep.Circuit
