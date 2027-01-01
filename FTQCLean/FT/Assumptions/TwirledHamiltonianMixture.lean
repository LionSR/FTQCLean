/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.TwirledHamiltonianThreshold
import FTQCLean.FT.Assumptions.TwirledHamiltonianCounterexample
import QICLean.Algebra.PartialTrace

/-!
# Multi-step twirled mixture, adaptivity, noisy twirl gates, and power-law counterexamples

This file completes the finite-dimensional formalization of
`docs/new-results/twirled-hamiltonian.tex`, proving all statements previously left on paper:

1. **Multi-step twirled mixture and Born-rule identity (Proposition `prop:mixture`):**
   * `TwirledHamiltonian.sum_twirledRun_sandwich`, `twirledRun_avg_eq_sum_path`: averaging a
     `D`-step twirled unitary run over independent uniform twirls `u : Fin D → V` gives the
     Pauli-path mixture `∑ σ, (P_σ ⊗ A_σ) ρ (P_σ ⊗ A_σ)ᴴ` for any state `ρ`.
   * `TwirledHamiltonian.partialTraceRight_twirledRun_avg`, `twirledRun_bornProb_eq`: on a product
     initial state `ρS ⊗ |ψ⟩⟨ψ|`, tracing out the bath gives
     `∑ σ, pathWeight F W ψ σ • (P_σ ρS P_σᴴ)`, so the physical Born-rule law equals the
     Pauli-path mixture bounded in `TwirledHamiltonianThreshold`
     (`steane_twirledRun_statDist_le_of_amp`, `agp_twirledRun_statDist_le_of_amp`).
2. **Adaptive circuits with mid-circuit measurements (Theorem `thm:adaptive`):**
   * `TwirledHamiltonian.adaptive_twirled_prob_le` and
     `TwirledHamiltonian.adaptive_twirled_cond_prob_le`: when each step chooses its ideal Clifford,
     local error expansion, and measurement instrument from all earlier outcomes, both
     unconditional and conditional fault bounds satisfy `P(S ⊆ F) ≤ ∏_{κ ∈ S} ε_κ²`.
3. **Pauli-independent noisy twirl gates (Proposition `prop:robust`, R3 positive part):**
   * `TwirledHamiltonian.isLocalExpansion_mulExpansion`,
     `TwirledHamiltonian.isLocallyBounded_mulExpansion`, and
     `TwirledHamiltonian.twirled_noisyGates_sum_pathWeight_le`: Pauli-independent noise `V_j` on
     the merged twirl layer with local amplitudes `δ` is absorbed into `E_{j+1} V_j` with local
     amplitudes `ε + δ + ε δ`, giving squared rates `(ε + δ + ε δ)²`.
4. **Pauli test-set characterization:**
   * `TwirledHamiltonian.nontriv_pauliTests_iff`: for `Pauli.hermBasis ι` and `pauliTests Q`
     (Paulis supported on `Q`), `Nontriv` holds iff the Pauli is non-identity on at least one
     qubit in `Q`.
5. **Counterexamples (Theorem `thm:ce`, Example `ex:shared`, Theorem `thm:star`):**
   * `TwirledHamiltonian.counterexample_linear_rate_ge`: linear lower bound `p ≥ θ / π` on any
     uniform local-stochastic rate for the Pauli-dependent twirl counterexample.
   * `TwirledHamiltonian.sharedBath_twirled_faultProb`: Example `ex:shared` gives exact twirled
     probability `sin² (t ∑_y λ_y)`.
   * `TwirledHamiltonian.commonMode_twirled_prob_eq`, `commonMode_twirled_prob_ge`,
     `commonMode_marginal_le`: Theorem `thm:star` (complete bipartite commuting `ZZ` couplings on
     `k` and `m` qubits with `θ = π / (2 m)`), proving
     `P(X ⊆ F) = 2⁻ᵐ ∑_z sin^{2k}(θ ∑ z_y) ≥ 2^{1-m}` and single-qubit marginals
     `≤ m θ² = π² / (4 m)`.
-/

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

namespace TwirledHamiltonian

/-! ### Part 1: Multi-step twirled mixture and Born-rule identity (Proposition `prop:mixture`) -/

section Mixture

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B] (F : HermitianErrorBasis V n)

/-- One twirled step `(G ⊗ 1) ((σ_u ⊗ 1) E (σ_u ⊗ 1))`. When `G` is unitary, this equals
`((G σ_u Gᴴ) ⊗ 1) (G ⊗ 1) E (σ_u ⊗ 1)` (`twirlStepOp_eq_closing`). -/
def twirlStepOp (G : Matrix n n ℂ) (E : Matrix (n × B) (n × B) ℂ) (u : V) :
    Matrix (n × B) (n × B) ℂ :=
  (G ⊗ₖ (1 : Matrix B B ℂ)) *
    ((F.op u ⊗ₖ (1 : Matrix B B ℂ)) * E * (F.op u ⊗ₖ (1 : Matrix B B ℂ)))

omit [Nonempty n] in
theorem twirlStepOp_eq_closing {G : Matrix n n ℂ} (hG : Gᴴ * G = 1)
    (E : Matrix (n × B) (n × B) ℂ) (u : V) :
    ((G * F.op u * Gᴴ) ⊗ₖ (1 : Matrix B B ℂ)) * (G ⊗ₖ (1 : Matrix B B ℂ)) * E *
        (F.op u ⊗ₖ (1 : Matrix B B ℂ)) =
      twirlStepOp F G E u := by
  have h1 : ((G * F.op u * Gᴴ) ⊗ₖ (1 : Matrix B B ℂ)) * (G ⊗ₖ (1 : Matrix B B ℂ)) =
      (G ⊗ₖ (1 : Matrix B B ℂ)) * (F.op u ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, hG, Matrix.mul_one]
  rw [twirlStepOp, ← Matrix.mul_assoc (G ⊗ₖ (1 : Matrix B B ℂ)),
    ← Matrix.mul_assoc (G ⊗ₖ (1 : Matrix B B ℂ)), ← h1]

/-- The `D`-step twirled evolution operator for twirl draws `u : Fin D → V` (step `0` first). -/
def twirledRunOp : (D : ℕ) → (Fin D → Matrix n n ℂ) →
    (Fin D → Matrix (n × B) (n × B) ℂ) → (Fin D → V) → Matrix (n × B) (n × B) ℂ
  | 0, _, _, _ => 1
  | D + 1, G, E, u =>
      twirledRunOp D (fun i => G i.succ) (fun i => E i.succ) (fun i => u i.succ) *
        twirlStepOp F (G 0) (E 0) (u 0)

/-- The `D`-step system operator `P_σ = G_{D-1} σ_{D-1} ⋯ G_0 σ_0` of Pauli fault path `σ`. -/
def pathSysOp : (D : ℕ) → (Fin D → Matrix n n ℂ) → (Fin D → V) → Matrix n n ℂ
  | 0, _, _ => 1
  | D + 1, G, σ => pathSysOp D (fun i => G i.succ) (fun i => σ i.succ) * (G 0 * F.op (σ 0))

/-- The `D`-step bath operator `A_σ = A_{D-1, σ_{D-1}} ⋯ A_{0, σ_0}` of path `σ`. -/
def pathBathOp : (D : ℕ) → (Fin D → V → Matrix B B ℂ) → (Fin D → V) → Matrix B B ℂ
  | 0, _, _ => 1
  | D + 1, A, σ => pathBathOp D (fun i => A i.succ) (fun i => σ i.succ) * A 0 (σ 0)

omit [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n] in
theorem pathBathOp_mulVec : ∀ (D : ℕ) (A : Fin D → V → Matrix B B ℂ)
    (σ : Fin D → V) (ψ : B → ℂ),
    pathBathOp D A σ *ᵥ ψ = pathVec D A σ ψ
  | 0, _, _, ψ => by simp [pathBathOp, pathVec]
  | D + 1, A, σ, ψ => by
      rw [pathBathOp, pathVec, ← Matrix.mulVec_mulVec]
      exact pathBathOp_mulVec D (fun i => A i.succ) (fun i => σ i.succ) (A 0 (σ 0) *ᵥ ψ)

omit [Nonempty n] in
theorem twirledRunOp_cons (D : ℕ) (G : Fin (D + 1) → Matrix n n ℂ)
    (E : Fin (D + 1) → Matrix (n × B) (n × B) ℂ) (u₀ : V) (u' : Fin D → V) :
    twirledRunOp F (D + 1) G E (Fin.cons u₀ u') =
      twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u' *
        twirlStepOp F (G 0) (E 0) u₀ := by
  simp only [twirledRunOp, Fin.cons_zero, Fin.cons_succ]

omit [Nonempty n] in
theorem pathSysOp_cons (D : ℕ) (G : Fin (D + 1) → Matrix n n ℂ) (v : V) (τ : Fin D → V) :
    pathSysOp F (D + 1) G (Fin.cons v τ) =
      pathSysOp F D (fun i => G i.succ) τ * (G 0 * F.op v) := by
  simp only [pathSysOp, Fin.cons_zero, Fin.cons_succ]

omit [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n] in
theorem pathBathOp_cons (D : ℕ) (A : Fin (D + 1) → V → Matrix B B ℂ)
    (v : V) (τ : Fin D → V) :
    pathBathOp (D + 1) A (Fin.cons v τ) =
      pathBathOp D (fun i => A i.succ) τ * A 0 v := by
  simp only [pathBathOp, Fin.cons_zero, Fin.cons_succ]

private theorem sandwich_mul {α : Type*} [Fintype α] (A B X : Matrix α α ℂ) :
    (A * B) * X * (A * B)ᴴ = A * (B * X * Bᴴ) * Aᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- One twirled step with ideal gate `G` averaged over `u : V`. -/
theorem sum_twirlStep_sandwich (G : Matrix n n ℂ) (E X : Matrix (n × B) (n × B) ℂ) :
    ∑ u, twirlStepOp F G E u * X * (twirlStepOp F G E u)ᴴ =
      (Fintype.card V : ℂ) •
        ∑ v, ((G * F.op v) ⊗ₖ bathCoeff F E v) * X *
          ((G * F.op v) ⊗ₖ bathCoeff F E v)ᴴ := by
  have h1 : ∀ u, twirlStepOp F G E u * X * (twirlStepOp F G E u)ᴴ =
      (G ⊗ₖ (1 : Matrix B B ℂ)) *
        (((F.op u ⊗ₖ (1 : Matrix B B ℂ)) * E * (F.op u ⊗ₖ (1 : Matrix B B ℂ))) * X *
          ((F.op u ⊗ₖ (1 : Matrix B B ℂ)) * E * (F.op u ⊗ₖ (1 : Matrix B B ℂ)))ᴴ) *
      (G ⊗ₖ (1 : Matrix B B ℂ))ᴴ := fun u => by
    rw [twirlStepOp, sandwich_mul]
  simp_rw [h1]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_twirl_sandwich F E X,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun v _ => ?_
  have hk : (G ⊗ₖ (1 : Matrix B B ℂ)) * (F.op v ⊗ₖ bathCoeff F E v) =
      (G * F.op v) ⊗ₖ bathCoeff F E v := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [← sandwich_mul, hk]

/-- **Multi-step twirled mixture (Proposition `prop:mixture`, sum form):** summing the twirled
evolution over all twirl sequences `u : Fin D → V` equals `|V|^D` times the Pauli-path mixture
`∑ σ, (P_σ ⊗ A_σ) ρ (P_σ ⊗ A_σ)ᴴ`, for any initial system–bath state `ρ`. -/
theorem sum_twirledRun_sandwich (D : ℕ) :
    ∀ (G : Fin D → Matrix n n ℂ) (E : Fin D → Matrix (n × B) (n × B) ℂ)
      (ρ : Matrix (n × B) (n × B) ℂ),
    ∑ u : Fin D → V, twirledRunOp F D G E u * ρ * (twirledRunOp F D G E u)ᴴ =
      ((Fintype.card V : ℂ) ^ D) •
        ∑ σ : Fin D → V,
          (pathSysOp F D G σ ⊗ₖ pathBathOp D (fun i v => bathCoeff F (E i) v) σ) * ρ *
          (pathSysOp F D G σ ⊗ₖ pathBathOp D (fun i v => bathCoeff F (E i) v) σ)ᴴ := by
  induction D with
  | zero =>
      intro G E ρ
      simp [twirledRunOp, pathSysOp, pathBathOp]
  | succ D ih =>
      intro G E ρ
      rw [Fin.sum_univ_fun_cons]
      have hsplit : ∀ u₀ u',
          twirledRunOp F (D + 1) G E (Fin.cons u₀ u') * ρ *
            (twirledRunOp F (D + 1) G E (Fin.cons u₀ u'))ᴴ =
          twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u' *
            (twirlStepOp F (G 0) (E 0) u₀ * ρ * (twirlStepOp F (G 0) (E 0) u₀)ᴴ) *
            (twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u')ᴴ := fun u₀ u' => by
        rw [twirledRunOp_cons, sandwich_mul]
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      have hinner : ∀ u',
          ∑ u₀, twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u' *
              (twirlStepOp F (G 0) (E 0) u₀ * ρ * (twirlStepOp F (G 0) (E 0) u₀)ᴴ) *
              (twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u')ᴴ =
          (Fintype.card V : ℂ) •
            ∑ v, twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u' *
              (((G 0 * F.op v) ⊗ₖ bathCoeff F (E 0) v) * ρ *
                ((G 0 * F.op v) ⊗ₖ bathCoeff F (E 0) v)ᴴ) *
              (twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u')ᴴ := fun u' => by
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_twirlStep_sandwich F (G 0) (E 0) ρ,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      simp_rw [hinner, ← Finset.smul_sum]
      rw [Finset.sum_comm]
      have hih : ∀ v,
          ∑ u', twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u' *
              (((G 0 * F.op v) ⊗ₖ bathCoeff F (E 0) v) * ρ *
                ((G 0 * F.op v) ⊗ₖ bathCoeff F (E 0) v)ᴴ) *
              (twirledRunOp F D (fun i => G i.succ) (fun i => E i.succ) u')ᴴ =
          ((Fintype.card V : ℂ) ^ D) • ∑ τ : Fin D → V,
            (pathSysOp F (D + 1) G (Fin.cons v τ) ⊗ₖ
              pathBathOp (D + 1) (fun i w => bathCoeff F (E i) w) (Fin.cons v τ)) * ρ *
            (pathSysOp F (D + 1) G (Fin.cons v τ) ⊗ₖ
              pathBathOp (D + 1) (fun i w => bathCoeff F (E i) w) (Fin.cons v τ))ᴴ := fun v => by
        refine (ih (fun i => G i.succ) (fun i => E i.succ)
          (((G 0 * F.op v) ⊗ₖ bathCoeff F (E 0) v) * ρ *
            ((G 0 * F.op v) ⊗ₖ bathCoeff F (E 0) v)ᴴ)).trans ?_
        refine congrArg (((Fintype.card V : ℂ) ^ D) • ·) (sum_congr rfl fun τ _ => ?_)
        have hstep :
            (pathSysOp F D (fun i => G i.succ) τ ⊗ₖ
                pathBathOp D (fun i w => bathCoeff F (E i.succ) w) τ) *
              ((G 0 * F.op v) ⊗ₖ bathCoeff F (E 0) v) =
            pathSysOp F (D + 1) G (Fin.cons v τ) ⊗ₖ
              pathBathOp (D + 1) (fun i w => bathCoeff F (E i) w) (Fin.cons v τ) := by
          rw [← mul_kronecker_mul, pathSysOp_cons, pathBathOp_cons]
        rw [← sandwich_mul, hstep]
      simp_rw [hih, ← Finset.smul_sum, smul_smul, ← pow_succ']
      exact congrArg (((Fintype.card V : ℂ) ^ (D + 1)) • ·)
        (Fin.sum_univ_fun_cons (fun σ : Fin (D + 1) → V =>
          (pathSysOp F (D + 1) G σ ⊗ₖ
            pathBathOp (D + 1) (fun i w => bathCoeff F (E i) w) σ) * ρ *
          (pathSysOp F (D + 1) G σ ⊗ₖ
            pathBathOp (D + 1) (fun i w => bathCoeff F (E i) w) σ)ᴴ)).symm

/-- **Multi-step twirled mixture (Proposition `prop:mixture`, average form):** the uniform average
over all twirl sequences `u : Fin D → V` equals the Pauli-path mixture. -/
theorem twirledRun_avg_eq_sum_path (D : ℕ) (G : Fin D → Matrix n n ℂ)
    (E : Fin D → Matrix (n × B) (n × B) ℂ) (ρ : Matrix (n × B) (n × B) ℂ) :
    (((Fintype.card V : ℂ) ^ D)⁻¹) •
        ∑ u : Fin D → V, twirledRunOp F D G E u * ρ * (twirledRunOp F D G E u)ᴴ =
      ∑ σ : Fin D → V,
        (pathSysOp F D G σ ⊗ₖ pathBathOp D (fun i v => bathCoeff F (E i) v) σ) * ρ *
        (pathSysOp F D G σ ⊗ₖ pathBathOp D (fun i v => bathCoeff F (E i) v) σ)ᴴ := by
  rw [sum_twirledRun_sandwich, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero D F.cardV_ne_zero), one_smul]

private theorem partialTraceRight_sum {ι α β : Type*} [Fintype β]
    (s : Finset ι) (f : ι → Matrix (α × β) (α × β) ℂ) :
    partialTraceRight (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceRight (f i) := by
  ext a a'
  simp only [partialTraceRight_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq B] in
private theorem trace_mul_vecMulVec_conjTranspose (A : Matrix B B ℂ) (ψ : B → ℂ) :
    (A * Matrix.vecMulVec ψ (star ψ) * Aᴴ).trace = (vecNormSq (A *ᵥ ψ) : ℂ) := by
  have hent : ∀ b b',
      (A * Matrix.vecMulVec ψ (star ψ) * Aᴴ) b b' = (A *ᵥ ψ) b * star ((A *ᵥ ψ) b') := by
    intro b b'
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  simp only [Matrix.trace, Matrix.diag_apply, hent, vecNormSq_eq_sum_norm_sq, Complex.ofReal_sum,
      Complex.ofReal_pow]
  refine sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, Complex.mul_conj']

/-- **Reduced computer state of the twirled run (Proposition `prop:mixture`, product initial
state):** for `ρ = ρS ⊗ |ψ⟩⟨ψ|`, tracing out the bath gives
`∑ σ, pathWeight F W ψ σ • (P_σ ρS P_σᴴ)`. -/
theorem partialTraceRight_twirledRun_avg {K : Type} [Fintype K] (D : ℕ)
    (G : Fin D → Matrix n n ℂ) (W : Fin D → Finset K → Matrix (n × B) (n × B) ℂ)
    (ρS : Matrix n n ℂ) (ψ : B → ℂ) :
    partialTraceRight
        ((((Fintype.card V : ℂ) ^ D)⁻¹) •
          ∑ u : Fin D → V,
            twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
              (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
              (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ) =
      ∑ σ : Fin D → V,
        (pathWeight F W ψ σ : ℂ) • (pathSysOp F D G σ * ρS * (pathSysOp F D G σ)ᴴ) := by
  rw [twirledRun_avg_eq_sum_path, partialTraceRight_sum]
  refine sum_congr rfl fun σ _ => ?_
  set P := pathSysOp F D G σ
  set A := pathBathOp D (fun i v => bathCoeff F (∑ Ω, W i Ω) v) σ
  have hkron :
      (P ⊗ₖ A) * (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) * (P ⊗ₖ A)ᴴ =
      (P * ρS * Pᴴ) ⊗ₖ (A * Matrix.vecMulVec ψ (star ψ) * Aᴴ) := by
    rw [Matrix.conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
  rw [hkron, partialTraceRight_kronecker, trace_mul_vecMulVec_conjTranspose, pathBathOp_mulVec,
    pathWeight]

/-- **Born-rule outcome distribution of the physical twirled run:** for any measurement operator
`M` on the computer and product state `ρS ⊗ |ψ⟩⟨ψ|`, the averaged Born-rule probability
`((M ⊗ 1) ρ_avg).trace` equals `∑ σ, pathWeight F W ψ σ * (M (P_σ ρS P_σᴴ)).trace`. -/
theorem twirledRun_bornProb_eq {K : Type} [Fintype K] (D : ℕ)
    (G : Fin D → Matrix n n ℂ) (W : Fin D → Finset K → Matrix (n × B) (n × B) ℂ)
    (ρS M : Matrix n n ℂ) (ψ : B → ℂ) :
    (((Fintype.card V : ℂ) ^ D)⁻¹) *
        ∑ u : Fin D → V,
          ((M ⊗ₖ (1 : Matrix B B ℂ)) *
            (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
              (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
              (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ)).trace =
      ∑ σ : Fin D → V,
        (pathWeight F W ψ σ : ℂ) *
          (M * (pathSysOp F D G σ * ρS * (pathSysOp F D G σ)ᴴ)).trace := by
  have htr : ∀ X : Matrix (n × B) (n × B) ℂ,
      ((M ⊗ₖ (1 : Matrix B B ℂ)) * X).trace = (M * partialTraceRight X).trace := fun X => by
    calc ((M ⊗ₖ (1 : Matrix B B ℂ)) * X).trace
        = ∑ x : n, ∑ b : B, ∑ y : n, ∑ b' : B,
            (M x y * (1 : Matrix B B ℂ) b b') * X (y, b') (x, b) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply]
      _ = ∑ x : n, ∑ b : B, ∑ y : n, M x y * X (y, b) (x, b) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => sum_congr rfl fun y _ => ?_
          simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, mem_univ, ↓reduceIte]
      _ = ∑ x : n, ∑ y : n, M x y * ∑ b : B, X (y, b) (x, b) := by
          refine sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = (M * partialTraceRight X).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight_apply]
  have hsum :
      (((Fintype.card V : ℂ) ^ D)⁻¹) *
        ∑ u : Fin D → V,
          ((M ⊗ₖ (1 : Matrix B B ℂ)) *
            (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
              (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
              (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ)).trace =
      ((M ⊗ₖ (1 : Matrix B B ℂ)) *
        ((((Fintype.card V : ℂ) ^ D)⁻¹) •
          ∑ u : Fin D → V,
            twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
              (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
              (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ)).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  rw [hsum, htr, partialTraceRight_twirledRun_avg, Matrix.mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Real part of `twirledRun_bornProb_eq`: the physical Born-rule probability equals the real
Pauli-path mixture `∑ σ, pathWeight F W ψ σ * (M (P_σ ρS P_σᴴ)).trace.re`. -/
theorem twirledRun_bornProb_re_eq {K : Type} [Fintype K] (D : ℕ)
    (G : Fin D → Matrix n n ℂ) (W : Fin D → Finset K → Matrix (n × B) (n × B) ℂ)
    (ρS M : Matrix n n ℂ) (ψ : B → ℂ) :
    ((Fintype.card V : ℝ) ^ D)⁻¹ *
        ∑ u : Fin D → V,
          (((M ⊗ₖ (1 : Matrix B B ℂ)) *
            (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
              (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
              (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ)).trace).re =
      ∑ σ : Fin D → V,
        pathWeight F W ψ σ *
          (M * (pathSysOp F D G σ * ρS * (pathSysOp F D G σ)ᴴ)).trace.re := by
  have h := congrArg Complex.re (twirledRun_bornProb_eq F D G W ρS M ψ)
  have hcard : (((Fintype.card V : ℂ) ^ D)⁻¹) = (((Fintype.card V : ℝ) ^ D)⁻¹ : ℝ) := by
    push_cast; rfl
  rw [hcard, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum] at h
  simpa only [Complex.re_ofReal_mul] using h

/-- **End-to-end Steane Clifford tower threshold directly on the physical twirled Born-rule
distribution:** discharging the mixture hypothesis of `steane_statDist_le_of_amp` via
`twirledRun_bornProb_re_eq`. -/
theorem steane_twirledRun_statDist_le_of_amp {Out : Type} [Fintype Out] [DecidableEq Out]
    (C : STower.Circuit Out) (hC : HTower.PrepFirstH C.gates ∅ C.prog) (l : ℕ)
    (T : (STower.towerS C l).L → Finset V) {D : ℕ} (step : (STower.towerS C l).L → Fin D)
    (G : Fin D → Matrix n n ℂ)
    (W : Fin D → Finset (STower.towerS C l).L → Matrix (n × B) (n × B) ℂ)
    (ρS : Matrix n n ℂ) (M : Out → Matrix n n ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (STower.towerS C l).L → CSSTower.Fault)
    (hborn : ∀ σ x, (M x * (pathSysOp F D G σ * ρS * (pathSysOp F D G σ)ᴴ)).trace.re =
      (STower.towerS C l).bornLaw (fault σ) x)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hloc : IsLocalExpansion F T step W) {ε : (STower.towerS C l).L → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε)
    (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1)
    (hψ : vecNormSq ψ = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 573)
    (hεη : ∀ κ, |ε κ| ≤ η) :
    statDist
        (fun x => ((Fintype.card V : ℝ) ^ D)⁻¹ *
          ∑ u : Fin D → V,
            (((M x ⊗ₖ (1 : Matrix B B ℂ)) *
              (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
                (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
                (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ)).trace).re)
        (C.bornLaw 0) ≤
      Fintype.card C.L *
        (CSSTower.towerThreshold * (η ^ 2 / CSSTower.towerThreshold) ^ (2 ^ l)) := by
  have heq : (fun x => ((Fintype.card V : ℝ) ^ D)⁻¹ *
      ∑ u : Fin D → V,
        (((M x ⊗ₖ (1 : Matrix B B ℂ)) *
          (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
            (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
            (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ)).trace).re) =
      fun x => ∑ σ, pathWeight F W ψ σ * (STower.towerS C l).bornLaw (fault σ) x := by
    funext x
    rw [twirledRun_bornProb_re_eq]
    exact sum_congr rfl fun σ _ => by rw [hborn]
  rw [heq]
  exact steane_statDist_le_of_amp F C hC l T step W ψ fault hfault hloc hε hU hψ hη0 hη hεη

/-- **End-to-end AGP tower threshold directly on the physical twirled Born-rule distribution:**
discharging the mixture hypothesis of `agp_statDist_le_of_amp` via
`twirledRun_bornProb_re_eq`. -/
theorem agp_twirledRun_statDist_le_of_amp {Out : Type} [Fintype Out] [DecidableEq Out]
    (C : CSSTower.Circuit Out) (hC : AGP.Reset ∅ C.prog) (k : ℕ)
    (T : (AGP.tower (AGP.ofCircuit C) k).L → Finset V)
    {D : ℕ} (step : (AGP.tower (AGP.ofCircuit C) k).L → Fin D)
    (G : Fin D → Matrix n n ℂ)
    (W : Fin D → Finset (AGP.tower (AGP.ofCircuit C) k).L → Matrix (n × B) (n × B) ℂ)
    (ρS : Matrix n n ℂ) (M : Out → Matrix n n ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (AGP.tower (AGP.ofCircuit C) k).L → CSSTower.Fault)
    (hborn : ∀ σ x, (M x * (pathSysOp F D G σ * ρS * (pathSysOp F D G σ)ᴴ)).trace.re =
      CSSTower.lawOf ((AGP.tower (AGP.ofCircuit C) k).outcome (fault σ)) x)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hloc : IsLocalExpansion F T step W) {ε : (AGP.tower (AGP.ofCircuit C) k).L → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε)
    (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1)
    (hψ : vecNormSq ψ = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 198)
    (hεη : ∀ κ, |ε κ| ≤ η) :
    statDist
        (fun x => ((Fintype.card V : ℝ) ^ D)⁻¹ *
          ∑ u : Fin D → V,
            (((M x ⊗ₖ (1 : Matrix B B ℂ)) *
              (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
                (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
                (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ)).trace).re)
        (CSSTower.noisy C).ideal ≤
      Fintype.card C.L * ((38923 * η ^ 2) ^ (2 ^ k) / 38923) := by
  have heq : (fun x => ((Fintype.card V : ℝ) ^ D)⁻¹ *
      ∑ u : Fin D → V,
        (((M x ⊗ₖ (1 : Matrix B B ℂ)) *
          (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u *
            (ρS ⊗ₖ Matrix.vecMulVec ψ (star ψ)) *
            (twirledRunOp F D G (fun i => ∑ Ω, W i Ω) u)ᴴ)).trace).re) =
      fun x => ∑ σ, pathWeight F W ψ σ *
        CSSTower.lawOf ((AGP.tower (AGP.ofCircuit C) k).outcome (fault σ)) x := by
    funext x
    rw [twirledRun_bornProb_re_eq]
    exact sum_congr rfl fun σ _ => by rw [hborn]
  rw [heq]
  exact agp_statDist_le_of_amp F C hC k T step W ψ fault hfault hloc hε hU hψ hη0 hη hεη

end Mixture

/-! ### Part 2: Adaptive circuits with mid-circuit measurements (Theorem `thm:adaptive`) -/

section Adaptive

variable {V n B Out : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B] [Fintype Out]
  (F : HermitianErrorBasis V n)

omit [Fintype V] [DecidableEq V] [Nonempty n] [Fintype B] [DecidableEq B] in
/-- A complete system measurement instrument `∑ y, (M y)ᴴ * M y = 1` preserves squared norm. -/
theorem sum_vecNormSq_instrument (M : Out → Matrix n n ℂ)
    (hM : ∑ y : Out, (M y)ᴴ * M y = 1) (φ : n → ℂ) :
    ∑ y : Out, vecNormSq (M y *ᵥ φ) = vecNormSq φ := by
  have h : ((∑ y : Out, vecNormSq (M y *ᵥ φ) : ℝ) : ℂ) = (vecNormSq φ : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [vecNormSq_eq_dotProduct]
    have hterm : ∀ y : Out, star (M y *ᵥ φ) ⬝ᵥ (M y *ᵥ φ) =
        star φ ⬝ᵥ (((M y)ᴴ * M y) *ᵥ φ) := fun y => by
      rw [Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec]
    simp_rw [hterm, ← dotProduct_sum, ← Matrix.sum_mulVec, hM, Matrix.one_mulVec]
  exact_mod_cast h

/-- Unnormalized joint system–bath weight of Pauli path `σ : Fin D → V` and measurement record
`m : Fin D → Out` in an adaptive twirled circuit, starting from outcome prefix `hist`, system
state `φS`, and bath state `φB`. At each step `i`, the Clifford `G i hist`, measurement Kraus
operators `M i hist y`, and error bath coefficients `A i hist v` may depend arbitrarily on all
earlier measurement outcomes `hist`. -/
noncomputable def adapJointWeight : (D : ℕ) → List Out →
    (Fin D → List Out → Matrix n n ℂ) →
    (Fin D → List Out → Out → Matrix n n ℂ) →
    (Fin D → List Out → V → Matrix B B ℂ) →
    (Fin D → V) → (Fin D → Out) → (n → ℂ) → (B → ℂ) → ℝ
  | 0, _, _, _, _, _, _, φS, φB => vecNormSq φS * vecNormSq φB
  | D + 1, hist, G, M, A, σ, m, φS, φB =>
      adapJointWeight D (hist ++ [m 0])
        (fun i => G i.succ) (fun i => M i.succ) (fun i => A i.succ)
        (fun i => σ i.succ) (fun i => m i.succ)
        (M 0 hist (m 0) *ᵥ (G 0 hist *ᵥ (F.op (σ 0) *ᵥ φS)))
        (A 0 hist (σ 0) *ᵥ φB)

omit [Nonempty n] [DecidableEq B] [Fintype Out] in
theorem adapJointWeight_nonneg : ∀ (D : ℕ) (hist : List Out)
    (G : Fin D → List Out → Matrix n n ℂ)
    (M : Fin D → List Out → Out → Matrix n n ℂ)
    (A : Fin D → List Out → V → Matrix B B ℂ)
    (σ : Fin D → V) (m : Fin D → Out) (φS : n → ℂ) (φB : B → ℂ),
    0 ≤ adapJointWeight F D hist G M A σ m φS φB
  | 0, _, _, _, _, _, _, φS, φB => mul_nonneg (vecNormSq_nonneg φS) (vecNormSq_nonneg φB)
  | D + 1, hist, _, _, _, _, m, _, _ =>
      adapJointWeight_nonneg D (hist ++ [m 0]) _ _ _ _ _ _ _

omit [Nonempty n] [DecidableEq B] [Fintype Out] in
theorem adapJointWeight_cons (D : ℕ) (hist : List Out)
    (G : Fin (D + 1) → List Out → Matrix n n ℂ)
    (M : Fin (D + 1) → List Out → Out → Matrix n n ℂ)
    (A : Fin (D + 1) → List Out → V → Matrix B B ℂ)
    (v : V) (τ : Fin D → V) (y : Out) (m' : Fin D → Out) (φS : n → ℂ) (φB : B → ℂ) :
    adapJointWeight F (D + 1) hist G M A (Fin.cons v τ) (Fin.cons y m') φS φB =
      adapJointWeight F D (hist ++ [y])
        (fun i => G i.succ) (fun i => M i.succ) (fun i => A i.succ) τ m'
        (M 0 hist y *ᵥ (G 0 hist *ᵥ (F.op v *ᵥ φS)))
        (A 0 hist v *ᵥ φB) := by
  simp only [adapJointWeight, Fin.cons_zero, Fin.cons_succ]

omit [Nonempty n] [DecidableEq B] in
/-- Total probability of an adaptive twirled run with unitary steps and complete measurement
instruments equals `‖φS‖² ‖φB‖²`. -/
theorem sum_adapJointWeight_eq : ∀ (D : ℕ) (hist : List Out)
    (G : Fin D → List Out → Matrix n n ℂ)
    (M : Fin D → List Out → Out → Matrix n n ℂ)
    (A : Fin D → List Out → V → Matrix B B ℂ),
    (∀ i h, (G i h)ᴴ * G i h = 1) →
    (∀ i h, ∑ y, (M i h y)ᴴ * M i h y = 1) →
    (∀ i h φB, ∑ v, vecNormSq (A i h v *ᵥ φB) = vecNormSq φB) →
    ∀ (φS : n → ℂ) (φB : B → ℂ),
    ∑ σ : Fin D → V, ∑ m : Fin D → Out, adapJointWeight F D hist G M A σ m φS φB =
      vecNormSq φS * vecNormSq φB
  | 0, _, _, _, _, _, _, _, φS, φB => by simp [adapJointWeight]
  | D + 1, hist, G, M, A, hG, hM, hA, φS, φB => by
      rw [Fin.sum_univ_fun_cons]
      have hstep : ∀ v : V,
          ∑ τ : Fin D → V, ∑ m : Fin (D + 1) → Out,
            adapJointWeight F (D + 1) hist G M A (Fin.cons v τ) m φS φB =
          vecNormSq φS * vecNormSq (A 0 hist v *ᵥ φB) := fun v => by
        simp_rw [Fin.sum_univ_fun_cons (f := fun m : Fin (D + 1) → Out =>
          adapJointWeight F (D + 1) hist G M A (Fin.cons v _) m φS φB)]
        rw [Finset.sum_comm]
        have hy : ∀ y : Out,
            ∑ τ : Fin D → V, ∑ m' : Fin D → Out,
              adapJointWeight F (D + 1) hist G M A (Fin.cons v τ) (Fin.cons y m') φS φB =
            vecNormSq (M 0 hist y *ᵥ (G 0 hist *ᵥ (F.op v *ᵥ φS))) *
              vecNormSq (A 0 hist v *ᵥ φB) := fun y => by
          simp_rw [adapJointWeight_cons]
          exact sum_adapJointWeight_eq D (hist ++ [y]) (fun i => G i.succ) (fun i => M i.succ)
            (fun i => A i.succ) (fun i => hG i.succ) (fun i => hM i.succ) (fun i => hA i.succ)
            _ _
        simp_rw [hy, ← Finset.sum_mul, sum_vecNormSq_instrument (M 0 hist) (hM 0 hist),
          vecNormSq_mulVec_of_isometry (hG 0 hist)]
        have hFv : (F.op v)ᴴ * F.op v = 1 := by rw [F.conjTranspose_op, F.op_mul_self]
        rw [vecNormSq_mulVec_of_isometry hFv]
      simp_rw [hstep, ← Finset.mul_sum, hA 0 hist φB]

omit [Nonempty n] [DecidableEq B] in
open scoped Classical in
/-- Backward-induction product bound for adaptive twirled runs: if at every step `i` and every
measurement history `h`, the allowed faults `N i` have total bath probability at most `c i`, then
the joint probability over all outcome trajectories `m` and Pauli paths `σ ∈ ∏ N i` is at most
`(∏ c i) ‖φS‖² ‖φB‖²`. -/
theorem sum_adapJointWeight_le : ∀ (D : ℕ) (hist : List Out)
    (G : Fin D → List Out → Matrix n n ℂ)
    (M : Fin D → List Out → Out → Matrix n n ℂ)
    (A : Fin D → List Out → V → Matrix B B ℂ)
    (N : Fin D → Finset V) (c : Fin D → ℝ),
    (∀ i, 0 ≤ c i) →
    (∀ i h, (G i h)ᴴ * G i h = 1) →
    (∀ i h, ∑ y, (M i h y)ᴴ * M i h y = 1) →
    (∀ i h φB, ∑ v ∈ N i, vecNormSq (A i h v *ᵥ φB) ≤ c i * vecNormSq φB) →
    ∀ (φS : n → ℂ) (φB : B → ℂ),
    ∑ σ with ∀ i, σ i ∈ N i,
        ∑ m : Fin D → Out, adapJointWeight F D hist G M A σ m φS φB ≤
      (∏ i, c i) * (vecNormSq φS * vecNormSq φB)
  | 0, _, _, _, _, _, _, _, _, _, _, φS, φB => by simp [adapJointWeight]
  | D + 1, hist, G, M, A, N, c, hc, hG, hM, hA, φS, φB => by
      rw [sum_filter, Fin.sum_univ_fun_cons]
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      have hrest : ∀ v : V,
          ∑ τ : Fin D → V,
            (if v ∈ N 0 ∧ ∀ i, τ i ∈ N i.succ then
              ∑ m : Fin (D + 1) → Out,
                adapJointWeight F (D + 1) hist G M A (Fin.cons v τ) m φS φB
            else 0) =
          if v ∈ N 0 then
            ∑ τ with ∀ i, τ i ∈ N i.succ, ∑ m : Fin (D + 1) → Out,
              adapJointWeight F (D + 1) hist G M A (Fin.cons v τ) m φS φB
          else 0 := fun v => by
        split_ifs with hv
        · rw [sum_filter]; simp only [hv, true_and]
        · simp [hv]
      simp_rw [hrest]
      rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Fin.prod_univ_succ]
      have hv_bound : ∀ v ∈ N 0,
          ∑ τ with ∀ i, τ i ∈ N i.succ, ∑ m : Fin (D + 1) → Out,
            adapJointWeight F (D + 1) hist G M A (Fin.cons v τ) m φS φB ≤
          (∏ i : Fin D, c i.succ) * (vecNormSq φS * vecNormSq (A 0 hist v *ᵥ φB)) := fun v _ => by
        simp_rw [Fin.sum_univ_fun_cons (f := fun m : Fin (D + 1) → Out =>
          adapJointWeight F (D + 1) hist G M A (Fin.cons v _) m φS φB)]
        rw [Finset.sum_comm]
        have hy_le : ∀ y : Out,
            ∑ τ with ∀ i, τ i ∈ N i.succ, ∑ m' : Fin D → Out,
              adapJointWeight F (D + 1) hist G M A (Fin.cons v τ) (Fin.cons y m') φS φB ≤
            (∏ i : Fin D, c i.succ) *
              (vecNormSq (M 0 hist y *ᵥ (G 0 hist *ᵥ (F.op v *ᵥ φS))) *
                vecNormSq (A 0 hist v *ᵥ φB)) := fun y => by
          simp_rw [adapJointWeight_cons]
          exact sum_adapJointWeight_le D (hist ++ [y]) (fun i => G i.succ) (fun i => M i.succ)
            (fun i => A i.succ) (fun i => N i.succ) (fun i => c i.succ)
            (fun i => hc i.succ) (fun i => hG i.succ) (fun i => hM i.succ) (fun i => hA i.succ)
            _ _
        refine (sum_le_sum fun y _ => hy_le y).trans_eq ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, sum_vecNormSq_instrument (M 0 hist) (hM 0 hist),
          vecNormSq_mulVec_of_isometry (hG 0 hist)]
        have hFv : (F.op v)ᴴ * F.op v = 1 := by rw [F.conjTranspose_op, F.op_mul_self]
        rw [vecNormSq_mulVec_of_isometry hFv]
      calc ∑ v ∈ N 0, ∑ τ with ∀ i, τ i ∈ N i.succ, ∑ m : Fin (D + 1) → Out,
              adapJointWeight F (D + 1) hist G M A (Fin.cons v τ) m φS φB
          ≤ ∑ v ∈ N 0,
              (∏ i : Fin D, c i.succ) * (vecNormSq φS * vecNormSq (A 0 hist v *ᵥ φB)) :=
            sum_le_sum hv_bound
        _ = (∏ i : Fin D, c i.succ) * vecNormSq φS * ∑ v ∈ N 0, vecNormSq (A 0 hist v *ᵥ φB) := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]
        _ ≤ (∏ i : Fin D, c i.succ) * vecNormSq φS * (c 0 * vecNormSq φB) := by
            gcongr
            · exact mul_nonneg (prod_nonneg fun i _ => hc _) (vecNormSq_nonneg φS)
            · exact hA 0 hist φB
        _ = c 0 * (∏ i : Fin D, c i.succ) * (vecNormSq φS * vecNormSq φB) := by ring

open scoped Classical in
/-- **Theorem `thm:adaptive` (unconditional adaptive local-stochastic bound):** in an adaptive
`D`-step twirled circuit where each step's local fault-path expansion `W i h` is locally bounded
with amplitudes `ε` uniformly in the outcome history `h`, the joint probability of `S ⊆ F(σ)`
is at most `(∏_{κ ∈ S} ε κ²) ‖φS‖² ‖φB‖²`. -/
theorem adaptive_twirled_prob_le {K : Type} [Fintype K] [DecidableEq K]
    (T : K → Finset V) {D : ℕ} (step : K → Fin D) (hist : List Out)
    (G : Fin D → List Out → Matrix n n ℂ)
    (M : Fin D → List Out → Out → Matrix n n ℂ)
    (W : Fin D → List Out → Finset K → Matrix (n × B) (n × B) ℂ)
    (hG : ∀ i h, (G i h)ᴴ * G i h = 1)
    (hM : ∀ i h, ∑ y, (M i h y)ᴴ * M i h y = 1)
    (hloc : ∀ h, IsLocalExpansion F T step (fun i => W i h))
    {ε : K → ℝ} (hε : ∀ i h, IsLocallyBounded (W i h) ε)
    (φS : n → ℂ) (φB : B → ℂ) (S : Finset K) :
    ∑ σ with S ⊆ faultSet F T step σ, ∑ m : Fin D → Out,
        adapJointWeight F D hist G M
          (fun i h v => bathCoeff F (∑ Ω, W i h Ω) v) σ m φS φB ≤
      (∏ κ ∈ S, ε κ ^ 2) * (vecNormSq φS * vecNormSq φB) := by
  set N : Fin D → Finset V := fun i =>
    univ.filter fun v => ∀ κ ∈ S.filter (fun κ => step κ = i), Nontriv F T κ v with hN
  have hiff : ∀ σ : Fin D → V,
      S ⊆ faultSet F T step σ ↔ ∀ i, σ i ∈ N i := fun σ => by
    simp only [faultSet, hN, subset_iff, mem_filter, mem_univ, true_and]
    exact ⟨fun h i κ ⟨hκ, rfl⟩ => h hκ, fun h κ hκ => h (step κ) κ ⟨hκ, rfl⟩⟩
  rw [Finset.filter_congr fun σ _ => hiff σ]
  have hstep : ∀ i h φ, ∑ v ∈ N i, vecNormSq (bathCoeff F (∑ Ω, W i h Ω) v *ᵥ φ) ≤
      (∏ κ ∈ S.filter (fun κ => step κ = i), ε κ ^ 2) * vecNormSq φ := fun i h φ => by
    refine sum_filter_vecNormSq_le_prod F T (W i h) (hε i h) _ (fun κ hκ Ω hΩ => ?_) φ
    rw [← (mem_filter.mp hκ).2]
    exact hloc h κ Ω hΩ
  refine (sum_adapJointWeight_le F D hist G M _ N _
    (fun i => prod_nonneg fun _ _ => sq_nonneg _) hG hM hstep φS φB).trans_eq ?_
  rw [Finset.prod_fiberwise S step (fun κ => ε κ ^ 2)]

open scoped Classical in
/-- **Theorem `thm:adaptive` (conditional on any initial outcome prefix):** given any fixed
prefix `(σ₀, m₀)` with post-prefix states `(φS', φB')`, the probability of any subset `S` of
future locations in the remaining `D` steps, conditioned on `m₀`, is at most
`∏_{κ ∈ S} ε κ²` uniformly in `m₀`. -/
theorem adaptive_twirled_cond_prob_le {K : Type} [Fintype K] [DecidableEq K]
    (T : K → Finset V) {D : ℕ} (step : K → Fin D) (prefixHist : List Out)
    (G : Fin D → List Out → Matrix n n ℂ)
    (M : Fin D → List Out → Out → Matrix n n ℂ)
    (W : Fin D → List Out → Finset K → Matrix (n × B) (n × B) ℂ)
    (hG : ∀ i h, (G i h)ᴴ * G i h = 1)
    (hM : ∀ i h, ∑ y, (M i h y)ᴴ * M i h y = 1)
    (hU : ∀ i h, (∑ Ω, W i h Ω)ᴴ * (∑ Ω, W i h Ω) = 1)
    (hloc : ∀ h, IsLocalExpansion F T step (fun i => W i h))
    {ε : K → ℝ} (hε : ∀ i h, IsLocallyBounded (W i h) ε)
    {ι : Type} [Fintype ι] (φS' : ι → n → ℂ) (φB' : ι → B → ℂ) (S : Finset K) :
    (∑ α : ι, ∑ σ with S ⊆ faultSet F T step σ, ∑ m : Fin D → Out,
        adapJointWeight F D prefixHist G M
          (fun i h v => bathCoeff F (∑ Ω, W i h Ω) v) σ m (φS' α) (φB' α)) ≤
      (∏ κ ∈ S, ε κ ^ 2) *
        (∑ α : ι, ∑ σ : Fin D → V, ∑ m : Fin D → Out,
          adapJointWeight F D prefixHist G M
            (fun i h v => bathCoeff F (∑ Ω, W i h Ω) v) σ m (φS' α) (φB' α)) := by
  have htot : ∀ α,
      ∑ σ : Fin D → V, ∑ m : Fin D → Out,
        adapJointWeight F D prefixHist G M
          (fun i h v => bathCoeff F (∑ Ω, W i h Ω) v) σ m (φS' α) (φB' α) =
      vecNormSq (φS' α) * vecNormSq (φB' α) := fun α =>
    sum_adapJointWeight_eq F D prefixHist G M _ hG hM
      (fun i h φ => sum_vecNormSq_bathCoeff_of_isometry F (hU i h) φ) (φS' α) (φB' α)
  simp_rw [htot, Finset.mul_sum]
  exact sum_le_sum fun α _ =>
    adaptive_twirled_prob_le F T step prefixHist G M W hG hM hloc hε (φS' α) (φB' α) S

end Adaptive

/-! ### Part 3: Pauli-independent noisy twirl gates (Proposition `prop:robust`, R3) -/

section Robust

variable {V n B K : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- Convolution of two fault-path expansions:
`(W₁ * W₂)_Ω = ∑_{Ω₁ ∪ Ω₂ = Ω} W₁ Ω₁ * W₂ Ω₂`. -/
def mulExpansion (W₁ W₂ : Finset K → Matrix (n × B) (n × B) ℂ) (Ω : Finset K) :
    Matrix (n × B) (n × B) ℂ :=
  ∑ p : Finset K × Finset K with p.1 ∪ p.2 = Ω, W₁ p.1 * W₂ p.2

omit [DecidableEq n] [DecidableEq B] in
/-- Summing `mulExpansion W₁ W₂` over all `Ω` recovers `(∑ W₁) * (∑ W₂)`. -/
theorem sum_mulExpansion (W₁ W₂ : Finset K → Matrix (n × B) (n × B) ℂ) :
    ∑ Ω, mulExpansion W₁ W₂ Ω = (∑ Ω₁, W₁ Ω₁) * (∑ Ω₂, W₂ Ω₂) := by
  unfold mulExpansion
  rw [Finset.sum_fiberwise univ (fun p : Finset K × Finset K => p.1 ∪ p.2)
    (fun p => W₁ p.1 * W₂ p.2), Fintype.sum_prod_type]
  simp_rw [Matrix.sum_mul, Matrix.mul_sum]

/-- If `W₁` and `W₂` act trivially at `κ` for `κ ∉ Ω`, so does `mulExpansion W₁ W₂`. -/
theorem actsTriviallyAt_mulExpansion (F : HermitianErrorBasis V n) (T : K → Finset V)
    {W₁ W₂ : Finset K → Matrix (n × B) (n × B) ℂ} {κ : K}
    (h₁ : ∀ Ω, κ ∉ Ω → ActsTriviallyAt F T (W₁ Ω) κ)
    (h₂ : ∀ Ω, κ ∉ Ω → ActsTriviallyAt F T (W₂ Ω) κ)
    {Ω : Finset K} (hΩ : κ ∉ Ω) :
    ActsTriviallyAt F T (mulExpansion W₁ W₂ Ω) κ := by
  intro u hu
  unfold mulExpansion
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have hunion : p.1 ∪ p.2 = Ω := (mem_filter.mp hp).2
  have h1 : κ ∉ p.1 := fun h => hΩ (hunion ▸ mem_union_left p.2 h)
  have h2 : κ ∉ p.2 := fun h => hΩ (hunion ▸ mem_union_right p.1 h)
  rw [← Matrix.mul_assoc, h₁ p.1 h1 u hu, Matrix.mul_assoc, h₂ p.2 h2 u hu,
    ← Matrix.mul_assoc]

/-- Locality is preserved under `mulExpansion` at every step. -/
theorem isLocalExpansion_mulExpansion (F : HermitianErrorBasis V n) (T : K → Finset V)
    {D : ℕ} (step : K → Fin D)
    {W₁ W₂ : Fin D → Finset K → Matrix (n × B) (n × B) ℂ}
    (h₁ : IsLocalExpansion F T step W₁) (h₂ : IsLocalExpansion F T step W₂) :
    IsLocalExpansion F T step (fun i => mulExpansion (W₁ i) (W₂ i)) :=
  fun κ _ hΩ => actsTriviallyAt_mulExpansion F T
    (fun Ω h => h₁ κ Ω h) (fun Ω h => h₂ κ Ω h) hΩ

omit [Fintype K] in
private theorem sum_Icc_prod_eq {S S₁ : Finset K} (hS₁ : S₁ ⊆ S) (ε : K → ℝ) :
    ∑ Υ ∈ Icc S₁ S, ∏ l ∈ Υ, ε l =
      (∏ l ∈ S₁, ε l) * ∏ l ∈ S \ S₁, (1 + ε l) := by
  have hbij : ∑ Υ ∈ Icc S₁ S, ∏ l ∈ Υ, ε l =
      ∑ R ∈ (S \ S₁).powerset, ∏ l ∈ S₁ ∪ R, ε l := by
    refine Finset.sum_nbij (fun Υ => Υ \ S₁) (fun Υ hΥ => ?_)
      (fun Υ₁ h₁ Υ₂ h₂ h => ?_) (fun R hR => ?_) (fun Υ hΥ => ?_)
    · rw [mem_powerset]; exact sdiff_subset_sdiff (mem_Icc.mp hΥ).2 subset_rfl
    · dsimp only at h
      have h1 := (mem_Icc.mp h₁).1; have h2 := (mem_Icc.mp h₂).1
      rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, h]
    · refine ⟨S₁ ∪ R, mem_Icc.mpr ⟨subset_union_left, union_subset hS₁
        ((mem_powerset.mp hR).trans sdiff_subset)⟩, ?_⟩
      exact union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.mp hR))
    · rw [union_sdiff_of_subset (mem_Icc.mp hΥ).1]
  rw [hbij]
  have hprod : ∀ R ∈ (S \ S₁).powerset,
      ∏ l ∈ S₁ ∪ R, ε l = (∏ l ∈ S₁, ε l) * ∏ l ∈ R, ε l := fun R hR =>
    Finset.prod_union (disjoint_sdiff.mono_right (mem_powerset.mp hR))
  rw [sum_congr rfl hprod, ← Finset.mul_sum]
  congr 1
  have hcomm : ∏ l ∈ S \ S₁, (1 + ε l) = ∏ l ∈ S \ S₁, (ε l + 1) :=
    Finset.prod_congr rfl fun l _ => add_comm _ _
  rw [hcomm, Finset.prod_add ε (fun _ => (1 : ℝ)) (S \ S₁)]
  refine sum_congr rfl fun R _ => ?_
  simp only [Finset.prod_const_one, mul_one]

/-- **Proposition `prop:robust` (locally bounded product expansion):** if `W₁` is locally
bounded with `ε ≥ 0` and `W₂` with `δ`, then `mulExpansion W₁ W₂` is locally bounded with
amplitudes `ε + δ + ε δ`. -/
theorem isLocallyBounded_mulExpansion {W₁ W₂ : Finset K → Matrix (n × B) (n × B) ℂ}
    {ε δ : K → ℝ} (hε0 : ∀ κ, 0 ≤ ε κ)
    (hε : IsLocallyBounded W₁ ε) (hδ : IsLocallyBounded W₂ δ) :
    IsLocallyBounded (mulExpansion W₁ W₂) (fun κ => ε κ + δ κ + ε κ * δ κ) := by
  intro S
  have hdecomp : ∑ Ω with S ⊆ Ω, mulExpansion W₁ W₂ Ω =
      ∑ S₁ ∈ S.powerset,
        (∑ Ω₁ with Ω₁ ∩ S = S₁, W₁ Ω₁) *
          (∑ Ω₂ with S \ S₁ ⊆ Ω₂, W₂ Ω₂) := by
    have h1 : ∑ Ω with S ⊆ Ω, mulExpansion W₁ W₂ Ω =
        ∑ p : Finset K × Finset K with S ⊆ p.1 ∪ p.2, W₁ p.1 * W₂ p.2 := by
      unfold mulExpansion
      rw [← Finset.sum_fiberwise_of_maps_to (t := univ.filter fun Ω => S ⊆ Ω)
        (g := fun p : Finset K × Finset K => p.1 ∪ p.2) (fun p hp => by simpa using hp)]
      refine sum_congr rfl fun Ω hΩ => ?_
      rw [Finset.filter_filter]
      exact sum_congr (Finset.filter_congr fun p _ =>
        ⟨fun h => ⟨h ▸ (mem_filter.mp hΩ).2, h⟩, fun h => h.2⟩) fun _ _ => rfl
    rw [h1]
    have h2 : ∑ p : Finset K × Finset K with S ⊆ p.1 ∪ p.2, W₁ p.1 * W₂ p.2 =
        ∑ S₁ ∈ S.powerset,
          ∑ p : Finset K × Finset K with p.1 ∩ S = S₁ ∧ S \ S₁ ⊆ p.2,
            W₁ p.1 * W₂ p.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := S.powerset)
        (g := fun p : Finset K × Finset K => p.1 ∩ S)
        (fun p _ => mem_powerset.mpr inter_subset_right)]
      refine sum_congr rfl fun S₁ _ => ?_
      rw [Finset.filter_filter]
      refine sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨hS, hI⟩
        refine ⟨hI, fun x hx => ?_⟩
        rcases mem_union.mp (hS (mem_sdiff.mp hx).1) with h1 | h2
        · exact absurd (hI ▸ mem_inter.mpr ⟨h1, (mem_sdiff.mp hx).1⟩) (mem_sdiff.mp hx).2
        · exact h2
      · rintro ⟨hI, h2⟩
        refine ⟨fun x hx => ?_, hI⟩
        by_cases hx1 : x ∈ p.1
        · exact mem_union_left _ hx1
        · exact mem_union_right _
            (h2 (mem_sdiff.mpr ⟨hx, fun h => hx1 (hI ▸ h |> mem_inter.mp).1⟩))
    rw [h2]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [← Finset.sum_product']
    refine sum_congr ?_ fun _ _ => rfl
    ext ⟨Ω₁, Ω₂⟩
    simp [Finset.mem_product]
  rw [hdecomp]
  have hterm : ∀ S₁ ∈ S.powerset,
      ‖(∑ Ω₁ with Ω₁ ∩ S = S₁, W₁ Ω₁) *
          (∑ Ω₂ with S \ S₁ ⊆ Ω₂, W₂ Ω₂)‖ ≤
        (∏ l ∈ S₁, ε l) * ∏ l ∈ S \ S₁, ((1 + ε l) * δ l) := fun S₁ hS₁ => by
    have h1 := (hε.norm_sum_inter_eq_le S S₁).trans_eq
      (sum_Icc_prod_eq (mem_powerset.mp hS₁) ε)
    have h2 := hδ (S \ S₁)
    have hn2 : 0 ≤ (∏ l ∈ S₁, ε l) * ∏ l ∈ S \ S₁, (1 + ε l) :=
      mul_nonneg (prod_nonneg fun l _ => hε0 l)
        (prod_nonneg fun l _ => by linarith [hε0 l])
    calc ‖(∑ Ω₁ with Ω₁ ∩ S = S₁, W₁ Ω₁) *
            (∑ Ω₂ with S \ S₁ ⊆ Ω₂, W₂ Ω₂)‖
        ≤ ‖∑ Ω₁ with Ω₁ ∩ S = S₁, W₁ Ω₁‖ *
            ‖∑ Ω₂ with S \ S₁ ⊆ Ω₂, W₂ Ω₂‖ := norm_mul_le _ _
      _ ≤ ((∏ l ∈ S₁, ε l) * ∏ l ∈ S \ S₁, (1 + ε l)) * ∏ l ∈ S \ S₁, δ l :=
          mul_le_mul h1 h2 (norm_nonneg _) hn2
      _ = (∏ l ∈ S₁, ε l) * ∏ l ∈ S \ S₁, ((1 + ε l) * δ l) := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans_eq ?_)
  rw [← Finset.prod_add ε (fun l => (1 + ε l) * δ l) S]
  exact Finset.prod_congr rfl fun l _ => by ring

open scoped Classical in
/-- **Proposition `prop:robust` (twirled run with Pauli-independent noisy twirl gates):**
if the step noise `E_i = ∑ W₁ i Ω` has amplitudes `ε` and the Pauli-independent twirl-gate
noise `V_i = ∑ W₂ i Ω` has amplitudes `δ`, the combined run satisfies `sum_pathWeight_le` with
squared rates `(ε κ + δ κ + ε κ * δ κ)²`. -/
theorem twirled_noisyGates_sum_pathWeight_le [Nonempty n] (F : HermitianErrorBasis V n)
    (T : K → Finset V) {D : ℕ} (step : K → Fin D)
    (W₁ W₂ : Fin D → Finset K → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)
    (hloc₁ : IsLocalExpansion F T step W₁) (hloc₂ : IsLocalExpansion F T step W₂)
    {ε δ : K → ℝ} (hε0 : ∀ κ, 0 ≤ ε κ)
    (hε : ∀ i, IsLocallyBounded (W₁ i) ε) (hδ : ∀ i, IsLocallyBounded (W₂ i) δ)
    (S : Finset K) :
    ∑ σ with S ⊆ faultSet F T step σ,
        pathWeight F (fun i => mulExpansion (W₁ i) (W₂ i)) ψ σ ≤
      (∏ κ ∈ S, (ε κ + δ κ + ε κ * δ κ) ^ 2) * vecNormSq ψ :=
  sum_pathWeight_le F T step (fun i => mulExpansion (W₁ i) (W₂ i)) ψ
    (isLocalExpansion_mulExpansion F T step hloc₁ hloc₂)
    (fun i => isLocallyBounded_mulExpansion hε0 (hε i) (hδ i)) S

end Robust

/-! ### Part 4: Pauli test-set characterization -/

section PauliTests

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The set of Pauli operators supported on a subset `Q ⊆ ι` of qubits. -/
def pauliTests (Q : Finset ι) : Finset (Symp ι F2) :=
  univ.filter fun u => ∀ i, i ∉ Q → u (Sum.inl i) = 0 ∧ u (Sum.inr i) = 0

/-- **Pauli test-set characterization:** with respect to `Pauli.hermBasis ι` and `pauliTests Q`,
a Pauli `v` is faulty (`Nontriv`) iff `v` acts non-trivially on at least one qubit in `Q`. -/
theorem nontriv_pauliTests_iff (Q : Finset ι) (v : Symp ι F2) :
    Nontriv (Pauli.hermBasis ι) (fun _ : Unit => pauliTests Q) () v ↔
      ∃ i ∈ Q, v (Sum.inl i) ≠ 0 ∨ v (Sum.inr i) ≠ 0 := by
  constructor
  · rintro ⟨u, hu, hsign⟩
    have hu' := (mem_filter.mp hu).2
    by_contra hnone
    push Not at hnone
    apply hsign
    have hform : Symp.form u v = 0 := by
      rw [Symp.form_apply]
      have h1 : Symp.z u ⬝ᵥ Symp.x v = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Symp.x, Symp.z, LinearMap.funLeft_apply]
        by_cases hi : i ∈ Q
        · rw [(hnone i hi).1, mul_zero]
        · rw [(hu' i hi).2, zero_mul]
      have h2 : Symp.x u ⬝ᵥ Symp.z v = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Symp.x, Symp.z, LinearMap.funLeft_apply]
        by_cases hi : i ∈ Q
        · rw [(hnone i hi).2, mul_zero]
        · rw [(hu' i hi).1, zero_mul]
      rw [h1, h2, sub_self]
    change (-1 : ℂ) ^ (Symp.form u v).val = 1
    rw [hform]; simp
  · rintro ⟨i, hiQ, hvx | hvz⟩
    · -- `v_X i ≠ 0`, so test with `Z_i`
      let u : Symp ι F2 := Symp.mk 0 (Pi.single i 1)
      refine ⟨u, mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩, ?_⟩
      · have hji : j ≠ i := fun h => hj (h ▸ hiQ)
        simp [u, Symp.mk, hji]
      · have hform : Symp.form u v = 1 := by
          rw [Symp.form_apply]
          have h1 : Symp.z u ⬝ᵥ Symp.x v = v (Sum.inl i) := by
            simp [u, Symp.x, dotProduct, Pi.single_apply]
          have h2 : Symp.x u ⬝ᵥ Symp.z v = 0 := by
            simp [u, dotProduct]
          rw [h1, h2, sub_zero]
          exact (F2.eq_zero_or_eq_one _).resolve_left hvx
        change (-1 : ℂ) ^ (Symp.form u v).val ≠ 1
        rw [hform, show (1 : F2).val = 1 from rfl]
        norm_num
    · -- `v_Z i ≠ 0`, so test with `X_i`
      let u : Symp ι F2 := Symp.mk (Pi.single i 1) 0
      refine ⟨u, mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩, ?_⟩
      · have hji : j ≠ i := fun h => hj (h ▸ hiQ)
        simp [u, Symp.mk, hji]
      · have hform : Symp.form u v = 1 := by
          rw [Symp.form_apply]
          have h1 : Symp.z u ⬝ᵥ Symp.x v = 0 := by
            simp [u, dotProduct]
          have h2 : Symp.x u ⬝ᵥ Symp.z v = v (Sum.inr i) := by
            simp [u, Symp.z, dotProduct, Pi.single_apply]
          rw [h1, h2, zero_sub, CharTwo.neg_eq]
          exact (F2.eq_zero_or_eq_one _).resolve_left hvz
        change (-1 : ℂ) ^ (Symp.form u v).val ≠ 1
        rw [hform, show (1 : F2).val = 1 from rfl]
        norm_num

end PauliTests

/-! ### Part 5: Counterexample probability bound (R3) and power-law counterexamples (R5) -/

section Counterexamples

/-- **Theorem `thm:ce` (probability half):** if a local stochastic fault process on `2 N`
locations with uniform rate `p` puts probability `1` on nonempty fault sets (as forced when
`N θ = π / 2` flips `|0⟩` to `|1⟩` with probability `sin² (π / 2) = 1` while the fault-free
run keeps `|0⟩`), then `p ≥ θ / π`: linear in `θ`, not quadratic. -/
theorem counterexample_linear_rate_ge {N : ℕ} (hN : 0 < N) {θ p : ℝ}
    (hNθ : (N : ℝ) * θ = Real.pi / 2)
    {w : Finset (Fin (2 * N)) → ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hfail : ∑ Φ with Φ.Nonempty, w Φ = 1) :
    θ / Real.pi ≤ p := by
  have hunion :
      ∑ Φ with Φ.Nonempty, w Φ ≤ ∑ l : Fin (2 * N), ∑ Φ with l ∈ Φ, w Φ := by
    have h1 : ∀ Φ : Finset (Fin (2 * N)),
        (if Φ.Nonempty then w Φ else 0) ≤
          ∑ l : Fin (2 * N), (if l ∈ Φ then w Φ else 0) := fun Φ => by
      by_cases hne : Φ.Nonempty
      · obtain ⟨l₀, hl₀⟩ := hne
        rw [ite_eq_left ⟨l₀, hl₀⟩]
        calc w Φ = (if l₀ ∈ Φ then w Φ else 0) := (ite_eq_left hl₀).symm
          _ ≤ ∑ l : Fin (2 * N), (if l ∈ Φ then w Φ else 0) :=
              Finset.single_le_sum (f := fun l => if l ∈ Φ then w Φ else 0)
                (fun l _ => by split_ifs <;> [exact hw.nonneg Φ; exact le_rfl])
                (mem_univ l₀)
      · rw [ite_eq_right hne]
        exact sum_nonneg fun l _ => by split_ifs <;> [exact hw.nonneg Φ; exact le_rfl]
    calc ∑ Φ with Φ.Nonempty, w Φ
        = ∑ Φ : Finset (Fin (2 * N)), (if Φ.Nonempty then w Φ else 0) := sum_filter _ _
      _ ≤ ∑ Φ, ∑ l : Fin (2 * N), (if l ∈ Φ then w Φ else 0) :=
          sum_le_sum fun Φ _ => h1 Φ
      _ = ∑ l : Fin (2 * N), ∑ Φ, (if l ∈ Φ then w Φ else 0) := Finset.sum_comm
      _ = ∑ l : Fin (2 * N), ∑ Φ with l ∈ Φ, w Φ :=
          sum_congr rfl fun l _ => (sum_filter _ _).symm
  have hle : (1 : ℝ) ≤ (2 * N : ℝ) * p := by
    calc (1 : ℝ) = ∑ Φ with Φ.Nonempty, w Φ := hfail.symm
      _ ≤ ∑ l : Fin (2 * N), ∑ Φ with l ∈ Φ, w Φ := hunion
      _ ≤ ∑ _l : Fin (2 * N), p := sum_le_sum fun l _ => by
            have h := hw.sum_superset_le ({l} : Finset (Fin (2 * N)))
            simpa [singleton_subset_iff] using h
      _ = (2 * N : ℝ) * p := by simp [Nat.cast_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_iff₀ hpi]
  nlinarith

/-- **Example `ex:shared` (shared bath, R5):** a qubit coupled via commuting terms
`X ⊗ λ_y Z_b` to a single bath qubit in `|0⟩` evolves as `R_X(t ∑_y λ_y)`, whose twirled
fault probability is `sin²(t ∑_y λ_y)` (quadratic in row sum, not linear in `∑_y λ_y²`). -/
theorem sharedBath_twirled_faultProb {ι : Type} [Fintype ι] (t : ℝ) (lam : ι → ℝ) :
    Complex.normSq (Counterexample.rotX (t * ∑ y, lam y) 1 0) =
      Real.sin (t * ∑ y, lam y) ^ 2 :=
  Counterexample.normSq_rotX_one_zero (t * ∑ y, lam y)

private theorem neg_one_pow_val_sum {α : Type*} (s : Finset α) (f : α → F2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = (-1 : ℂ) ^ (∑ i ∈ s, (f i).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, F2.neg_one_pow_val_add, pow_add, ih]

/-- Product of `cos` / `sin` Walsh–Hadamard factor on `Fin k` qubits for a diagonal phase
`exp(-i φ ∑_{x : Fin k} sgnF2 (a x))`. -/
private theorem walsh_product_sin (k : ℕ) (φ : ℝ) (v : Fin k → F2) :
    ((2 : ℂ) ^ k)⁻¹ *
        ∑ a : Fin k → F2,
          ((-1 : ℂ) ^ (∑ x, (v x * a x).val)) *
            Complex.exp (-Complex.I * (φ * ∑ x, F2.sign ℝ (a x))) =
      ∏ x : Fin k,
        if v x = 0 then (Real.cos φ : ℂ) else -Complex.I * (Real.sin φ : ℂ) := by
  have hterm : ∀ a : Fin k → F2,
      ((-1 : ℂ) ^ (∑ x, (v x * a x).val)) *
          Complex.exp (-Complex.I * (φ * ∑ x, F2.sign ℝ (a x))) =
        ∏ x : Fin k,
          ((-1 : ℂ) ^ (v x * a x).val) *
            Complex.exp (-Complex.I * ((φ : ℂ) * (F2.sign ℝ (a x) : ℂ))) := fun a => by
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.prod_pow_eq_pow_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
  simp_rw [hterm]
  have h2k : ((2 : ℂ) ^ k)⁻¹ = ∏ _x : Fin k, (2 : ℂ)⁻¹ := by simp
  rw [← Fintype.prod_sum (fun (x : Fin k) (b : F2) =>
      ((-1 : ℂ) ^ (v x * b).val) *
        Complex.exp (-Complex.I * ((φ : ℂ) * (F2.sign ℝ b : ℂ)))),
    h2k, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hf2 : (Finset.univ : Finset F2) = {0, 1} := by decide
  rw [hf2, Finset.sum_pair (by decide : (0 : F2) ≠ 1)]
  rcases F2.eq_zero_or_eq_one (v x) with hv | hv
  · rw [hv, ite_eq_left rfl]
    simp only [zero_mul, ZMod.val_zero, pow_zero, one_mul, F2.sign_eq_ite, ↓reduceIte,
      (by decide : (1 : F2) ≠ 0), Complex.ofReal_one, mul_one, Complex.ofReal_neg, mul_neg]
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp (-Complex.I * ↑φ) = Complex.exp (-↑φ * Complex.I) := by ring_nf
    have h2 : Complex.exp (-(-Complex.I * ↑φ)) = Complex.exp (↑φ * Complex.I) := by ring_nf
    rw [h1, h2]
    ring
  · rw [hv, ite_eq_right (by decide : (1 : F2) ≠ 0)]
    simp only [one_mul, ZMod.val_zero, pow_zero, one_mul, (show (1 : F2).val = 1 from rfl),
      pow_one, F2.sign_eq_ite, ↓reduceIte, (by decide : (1 : F2) ≠ 0), Complex.ofReal_one, mul_one,
      Complex.ofReal_neg, mul_neg]
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : Complex.exp (-Complex.I * ↑φ) = Complex.exp (-↑φ * Complex.I) := by ring_nf
    have h2 : Complex.exp (-(-Complex.I * ↑φ)) = Complex.exp (↑φ * Complex.I) := by ring_nf
    rw [h1, h2]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    rw [hI]
    ring

/-- Parseval's identity for the Walsh–Hadamard transform on `Fin m → F2`. -/
private theorem walsh_parseval (m : ℕ) (g : (Fin m → F2) → ℂ) :
    ∑ w : Fin m → F2,
        ‖((2 : ℂ) ^ m)⁻¹ *
          ∑ b : Fin m → F2, ((-1 : ℂ) ^ (∑ y, (w y * b y).val)) * g b‖ ^ 2 =
      ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → F2, ‖g b‖ ^ 2 := by
  classical
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z => by
    rw [Complex.star_def, Complex.conj_mul']
  have hparseval :
      ((∑ w : Fin m → F2,
          ‖((2 : ℂ) ^ m)⁻¹ *
            ∑ b : Fin m → F2,
              ((-1 : ℂ) ^ (∑ y, (w y * b y).val)) * g b‖ ^ 2 : ℝ) : ℂ) =
      ((2 : ℂ) ^ m)⁻¹ * ∑ b : Fin m → F2, (‖g b‖ : ℂ) ^ 2 := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, hnorm, star_mul', star_inv₀, star_pow, star_ofNat]
    have hexp : ∀ w : Fin m → F2,
        ((2 : ℂ) ^ m)⁻¹ * star (∑ b, ((-1 : ℂ) ^ (∑ y, (w y * b y).val)) * g b) *
          (((2 : ℂ) ^ m)⁻¹ * ∑ b', ((-1 : ℂ) ^ (∑ y, (w y * b' y).val)) * g b') =
        ((2 : ℂ) ^ m)⁻¹ * ((2 : ℂ) ^ m)⁻¹ *
          ∑ b, ∑ b',
            ((-1 : ℂ) ^ (∑ y, (w y * (b y + b' y)).val)) * (star (g b) * g b') := fun w => by
      rw [mul_mul_mul_comm]
      congr 1
      rw [star_sum, Finset.sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun b' _ => ?_
      simp only [star_mul', star_pow, star_neg, star_one]
      have hpow :
          ((-1 : ℂ) ^ (∑ y, (w y * b y).val)) * ((-1 : ℂ) ^ (∑ y, (w y * b' y).val)) =
            (-1 : ℂ) ^ (∑ y, (w y * (b y + b' y)).val) := by
        rw [← pow_add, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum,
          ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun y _ => ?_
        rw [pow_add, ← F2.neg_one_pow_val_add, mul_add]
      calc (-1 : ℂ) ^ (∑ y, (w y * b y).val) * star (g b) *
            ((-1 : ℂ) ^ (∑ y, (w y * b' y).val) * g b')
          = ((-1 : ℂ) ^ (∑ y, (w y * b y).val) * (-1 : ℂ) ^ (∑ y, (w y * b' y).val)) *
              (star (g b) * g b') := by ring
        _ = _ := by rw [hpow]
    simp_rw [hexp, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have horth : ∀ b : Fin m → F2,
        ∑ w : Fin m → F2, ∑ b' : Fin m → F2,
          ((-1 : ℂ) ^ (∑ y, (w y * (b y + b' y)).val)) * (star (g b) * g b') =
        (2 : ℂ) ^ m * (star (g b) * g b) := fun b => by
      rw [Finset.sum_comm]
      have hchar : ∀ b' : Fin m → F2,
          ∑ w : Fin m → F2, (-1 : ℂ) ^ (∑ y, (w y * (b y + b' y)).val) =
            if b' = b then (2 : ℂ) ^ m else 0 := fun b' => by
        let φ : (Fin m → F2) →+ F2 :=
          AddMonoidHom.mk' (fun w => ∑ y, w y * (b y + b' y))
            (fun w₁ w₂ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
        have hs := F2.sum_neg_one_pow_hom (R := ℂ) φ
        have hhom : φ = 0 ↔ b' = b := by
          constructor
          · intro h0
            funext y
            have hy := DFunLike.congr_fun h0 (Pi.single y 1)
            simp only [φ, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, Pi.single_apply,
              ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hy
            exact (CharTwo.add_eq_zero.mp hy).symm
          · rintro rfl
            ext w
            simp [φ, CharTwo.add_self_eq_zero]
        have hval : ∀ w : Fin m → F2,
            (-1 : ℂ) ^ (∑ y, (w y * (b y + b' y)).val) = (-1 : ℂ) ^ (φ w).val := fun w =>
          (neg_one_pow_val_sum univ (fun y => w y * (b y + b' y))).symm
        simp_rw [hval]
        rw [hs, hhom]
        simp [ZMod.card]
      simp_rw [← Finset.sum_mul, hchar, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [horth, ← Finset.mul_sum]
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    have hg : ∀ b, star (g b) * g b = (‖g b‖ : ℂ) ^ 2 := fun b => (hnorm (g b)).symm
    simp_rw [hg]
    field_simp [h2m]
  have hre := congrArg Complex.re hparseval
  have h2r : (((2 : ℂ) ^ m)⁻¹) = (((2 : ℝ) ^ m)⁻¹ : ℝ) := by push_cast; rfl
  have hsumr :
      (∑ b : Fin m → F2, (‖g b‖ : ℂ) ^ 2) =
        ((∑ b : Fin m → F2, ‖g b‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.ofReal_re] at hre
  conv_rhs at hre => rw [h2r, hsumr, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact hre

/-- The diagonal unitary `U = exp(-i θ ∑_{x ∈ Fin k, y ∈ Fin m} Z_x Z_y)` of `thm:star`
on `Fin k ⊕ Fin m` qubits. -/
noncomputable def commonModeUnitary (k m : ℕ) (θ : ℝ) :
    Matrix (Fin k ⊕ Fin m → F2) (Fin k ⊕ Fin m → F2) ℂ :=
  Matrix.diagonal fun z =>
    Complex.exp (-Complex.I *
      (θ * (∑ x : Fin k, F2.sign ℝ (z (Sum.inl x))) * (∑ y : Fin m, F2.sign ℝ (z (Sum.inr y)))))

/-- **Theorem `thm:star` (exact Walsh–Hadamard formula for the common-mode counterexample):**
for `U = exp(-i θ ∑ Z_x Z_y)`, the Pauli-twirled probability that every qubit in `X = Fin k` is
faulty (`Z`-type Pauli with `v_x = 1` for all `x : Fin k`) equals
`2⁻ᵐ ∑_{b : Fin m → F2} sin^{2k}(θ ∑_y sgn(b y))`. -/
theorem commonMode_twirled_prob_eq (k m : ℕ) (θ : ℝ) :
    ∑ w : Fin m → F2,
        ‖(Pauli.hermBasis (Fin k ⊕ Fin m)).coeff (commonModeUnitary k m θ)
          (Symp.mk 0 (Sum.elim (fun _ => 1) w))‖ ^ 2 =
      ((2 : ℝ) ^ m)⁻¹ *
        ∑ b : Fin m → F2, Real.sin (θ * ∑ y : Fin m, F2.sign ℝ (b y)) ^ (2 * k) := by
  let S : (Fin m → F2) → ℝ := fun b => θ * ∑ y : Fin m, F2.sign ℝ (b y)
  let g : (Fin m → F2) → ℂ := fun b => (-Complex.I * (Real.sin (S b) : ℂ)) ^ k
  have hcoeff : ∀ w : Fin m → F2,
      (Pauli.hermBasis (Fin k ⊕ Fin m)).coeff (commonModeUnitary k m θ)
        (Symp.mk 0 (Sum.elim (fun _ => 1) w)) =
      ((2 : ℂ) ^ m)⁻¹ *
        ∑ b : Fin m → F2, ((-1 : ℂ) ^ (∑ y, (w y * b y).val)) * g b := by
    intro w
    rw [HermitianErrorBasis.coeff, Pauli.hermBasis_op]
    have hcard : (Fintype.card (Fin k ⊕ Fin m → F2) : ℂ) = (2 : ℂ) ^ k * (2 : ℂ) ^ m := by
      simp [ZMod.card, pow_add]
    rw [hcard, mul_inv]
    have hnumY :
        Pauli.numY (Symp.mk (0 : Fin k ⊕ Fin m → F2) (Sum.elim (fun _ => 1) w)) = 0 := by
      simp [Pauli.numY, Symp.mk]
    have htr :
        (Pauli.toMatrix (Pauli.herm (Symp.mk 0 (Sum.elim (fun _ => 1) w))) *
          commonModeUnitary k m θ).trace =
        ∑ z : Fin k ⊕ Fin m → F2,
          ((-1 : ℂ) ^
            (∑ x : Fin k, (z (Sum.inl x)).val + ∑ y : Fin m, (w y * z (Sum.inr y)).val)) *
          Complex.exp (-Complex.I *
            (θ * (∑ x : Fin k, F2.sign ℝ (z (Sum.inl x))) *
              (∑ y : Fin m, F2.sign ℝ (z (Sum.inr y))))) := by
      simp only [Matrix.trace, Matrix.diag_apply, commonModeUnitary, Matrix.mul_diagonal]
      refine sum_congr rfl fun z _ => ?_
      congr 1
      rw [Pauli.toMatrix_apply, Pauli.herm_x, Pauli.herm_z, Pauli.herm_phase,
        Symp.x_mk, Symp.z_mk, hnumY, Nat.cast_zero, ZMod.val_zero, pow_zero, one_mul,
        add_zero, ite_eq_left rfl]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul]
      rw [F2.neg_one_pow_val_add, neg_one_pow_val_sum, neg_one_pow_val_sum, pow_add]
    rw [htr]
    let e := (Equiv.sumArrowEquivProdArrow (Fin k) (Fin m) F2)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    rw [mul_comm ((2 : ℂ) ^ k)⁻¹, mul_assoc, Finset.mul_sum]
    refine congrArg (((2 : ℂ) ^ m)⁻¹ * ·) (sum_congr rfl fun b _ => ?_)
    have hinner :
        ((2 : ℂ) ^ k)⁻¹ *
          ∑ a : Fin k → F2,
            ((-1 : ℂ) ^ (∑ x : Fin k, (a x).val + ∑ y : Fin m, (w y * b y).val)) *
            Complex.exp (-Complex.I *
              (θ * (∑ x : Fin k, F2.sign ℝ (a x)) * (∑ y : Fin m, F2.sign ℝ (b y)))) =
        ((-1 : ℂ) ^ (∑ y : Fin m, (w y * b y).val)) * g b := by
      have hfac : ∀ a : Fin k → F2,
          ((-1 : ℂ) ^ (∑ x : Fin k, (a x).val + ∑ y : Fin m, (w y * b y).val)) *
            Complex.exp (-Complex.I *
              (θ * (∑ x : Fin k, F2.sign ℝ (a x)) * (∑ y : Fin m, F2.sign ℝ (b y)))) =
          ((-1 : ℂ) ^ (∑ y : Fin m, (w y * b y).val)) *
            (((-1 : ℂ) ^ (∑ x : Fin k, ((1 : F2) * a x).val)) *
              Complex.exp (-Complex.I * (S b * ∑ x : Fin k, F2.sign ℝ (a x)))) := fun a => by
        rw [pow_add]
        simp only [one_mul, S, Complex.ofReal_mul]
        ring_nf
      simp_rw [hfac, ← Finset.mul_sum]
      rw [mul_left_comm, walsh_product_sin k (S b) (fun _ => 1)]
      simp only [(by decide : (1 : F2) ≠ 0), ↓reduceIte, Finset.prod_const, Finset.card_fin, g]
    simpa [e] using hinner
  simp_rw [hcoeff]
  rw [walsh_parseval m g]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  simp only [g, S, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, ← pow_mul, mul_comm k 2]
  rw [pow_mul, sq_abs, ← pow_mul]

/-- **Theorem `thm:star` (lower bound `2^{1 - m}`):** for `m ≥ 1` and `θ = π / (2 m)`, the
twirled joint probability that all `k` qubits in `X` are faulty is at least `2^{1 - m}`
(independent of `k`), even though every squared row sum `m θ² = π² / (4 m) → 0`. -/
theorem commonMode_twirled_prob_ge {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (2 : ℝ) ^ (1 - (m : ℤ)) ≤
      ∑ w : Fin m → F2,
        ‖(Pauli.hermBasis (Fin k ⊕ Fin m)).coeff (commonModeUnitary k m (Real.pi / (2 * m)))
          (Symp.mk 0 (Sum.elim (fun _ => 1) w))‖ ^ 2 := by
  rw [commonMode_twirled_prob_eq]
  have h01 : (fun _ : Fin m => (0 : F2)) ≠ (fun _ : Fin m => (1 : F2)) := by
    intro h
    have := congrFun h ⟨0, hm⟩
    exact (by decide : (0 : F2) ≠ 1) this
  let Fterm : (Fin m → F2) → ℝ :=
    fun b => Real.sin (Real.pi / (2 * m) * ∑ y : Fin m, F2.sign ℝ (b y)) ^ (2 * k)
  have hpair : Fterm (fun _ => 0) + Fterm (fun _ => 1) ≤ ∑ b : Fin m → F2, Fterm b := by
    rw [← Finset.sum_pair h01]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => by
      simp only [Fterm]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum0 : Real.pi / (2 * m) * ∑ _y : Fin m, F2.sign ℝ 0 = Real.pi / 2 := by
    simp only [F2.sign_eq_ite, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hmne]
  have hsum1 : Real.pi / (2 * m) * ∑ _y : Fin m, F2.sign ℝ 1 = -(Real.pi / 2) := by
    simp only [F2.sign_eq_ite, (by decide : (1 : F2) ≠ 0), ↓reduceIte, Finset.sum_const,
      Finset.card_fin,
      nsmul_eq_mul, mul_neg, mul_one]
    field_simp [hmne]
  have hf0 : Fterm (fun _ => 0) = 1 := by
    simp only [Fterm, hsum0, Real.sin_pi_div_two, one_pow]
  have hf1 : Fterm (fun _ => 1) = 1 := by
    simp only [Fterm, hsum1, Real.sin_neg, Real.sin_pi_div_two,
      Even.neg_pow (even_two_mul k), one_pow]
  rw [hf0, hf1] at hpair
  have hle : ((2 : ℝ) ^ m)⁻¹ * 2 ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → F2, Fterm b := by
    gcongr; linarith
  refine le_trans ?_ hle
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast, div_eq_inv_mul]

/-- **Theorem `thm:star` (small single-qubit marginals):** for `k = 1`, the single-qubit fault
probability in the common-mode unitary is at most `m θ²`. -/
theorem commonMode_marginal_le (m : ℕ) (θ : ℝ) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → F2, Real.sin (θ * ∑ y : Fin m, F2.sign ℝ (b y)) ^ 2 ≤
      (m : ℝ) * θ ^ 2 := by
  have hsin : ∀ b : Fin m → F2,
      Real.sin (θ * ∑ y : Fin m, F2.sign ℝ (b y)) ^ 2 ≤ (θ * ∑ y : Fin m, F2.sign ℝ (b y)) ^ 2 :=
    fun b => sq_le_sq.mpr Real.abs_sin_le_abs
  have hmean : ∑ b : Fin m → F2, (∑ y : Fin m, F2.sign ℝ (b y)) ^ 2 = (2 : ℝ) ^ m * m := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hdiag : ∀ y : Fin m,
        ∑ b : Fin m → F2, ∑ y' : Fin m, F2.sign ℝ (b y) * F2.sign ℝ (b y') =
          (2 : ℝ) ^ m := fun y => by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single y]
      · have hsq : ∀ b : Fin m → F2, F2.sign ℝ (b y) * F2.sign ℝ (b y) = 1 := fun b => by
          rcases F2.eq_zero_or_eq_one (b y) with h | h <;> simp [F2.sign_eq_ite, h]
        simp [hsq, ZMod.card]
      · intro y' _ hy'
        let flip : (Fin m → F2) ≃ (Fin m → F2) :=
          Equiv.piCongrRight fun j => if j = y then Equiv.addRight (1 : F2) else Equiv.refl F2
        have hneg : ∀ b : Fin m → F2,
            F2.sign ℝ (flip b y) * F2.sign ℝ (flip b y') = -(F2.sign ℝ (b y) * F2.sign ℝ (b y')) :=
              fun b => by
          have h1 : flip b y = b y + 1 := by simp [flip]
          have h2 : flip b y' = b y' := by simp [flip, hy']
          rw [h1, h2]
          rcases F2.eq_zero_or_eq_one (b y) with h | h <;>
            rcases F2.eq_zero_or_eq_one (b y') with h' | h' <;>
            simp [F2.sign_eq_ite, h, h', show (1 : F2) + 1 = 0 from by decide]
        have hsum : ∑ b : Fin m → F2, F2.sign ℝ (b y) * F2.sign ℝ (b y') =
            -(∑ b : Fin m → F2, F2.sign ℝ (b y) * F2.sign ℝ (b y')) := by
          conv_lhs => rw [← Equiv.sum_comp flip]
          simp_rw [hneg, Finset.sum_neg_distrib]
        linarith
      · simp
    simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  calc ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → F2, Real.sin (θ * ∑ y : Fin m, F2.sign ℝ (b y)) ^ 2
      ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ b : Fin m → F2, (θ * ∑ y : Fin m, F2.sign ℝ (b y)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => hsin b) (by positivity)
    _ = ((2 : ℝ) ^ m)⁻¹ *
          (θ ^ 2 * ∑ b : Fin m → F2, (∑ y : Fin m, F2.sign ℝ (b y)) ^ 2) := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ = (m : ℝ) * θ ^ 2 := by
        rw [hmean]
        have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        field_simp [h2m]

end Counterexamples

end TwirledHamiltonian
