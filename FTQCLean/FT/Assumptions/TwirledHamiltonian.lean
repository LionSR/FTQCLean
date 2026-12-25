/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Twirling
import FTQCLean.FT.Noise.Amplitude
import FTQCLean.FT.Threshold.NoisyCircuit
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Twirled Hamiltonian noise: fault amplitudes become fault probabilities

Every rigorous threshold theorem for coherent or non-Markovian Hamiltonian noise bounds the norm
of a sum of fault-path *amplitudes*: the fault-path operators `W_Ω` of the evolution of the
computer and its bath are locally bounded, `‖∑_{Ω ⊇ S} W_Ω‖ ≤ ∏_{l ∈ S} ε_l` (Terhal and Burkard,
`arXiv:quant-ph/0402104`; Aliferis, Gottesman and Preskill, `arXiv:quant-ph/0504218`, Section 11,
eq. (59); Aharonov, Kitaev and Preskill, `arXiv:quant-ph/0510231`; Gottesman's 2026 draft,
Lemmas 15.6 and 15.7, `IsLocallyBounded`). The threshold condition is
then `ε < ε₀` on an amplitude, while for stochastic noise it is `p < p₀` on a probability. Ng and
Preskill (`arXiv:0810.4953`, Section 2.C) call putting a "phase-randomization hypothesis on a
rigorous footing" an important open problem.

This file proves that **ideal Pauli twirling at the boundaries of the time steps** turns any
locally bounded fault-path expansion, with any bath and any bath memory, into a classically
correlated Pauli fault process whose fault sets are local stochastic with the **squared** rates:
`P(S ⊆ F) ≤ ∏_{l ∈ S} ε_l ^ 2`. The constant is `1`.

## The model

* The computer is `ℂ^n` with a Hermitian error basis `σ_v`, `v : V` (the Pauli operators,
  `Pauli.hermBasis`), the bath `ℂ^B`; operators on both are matrices indexed by `n × B`.
* A joint operator `E` has *bath coefficients* `A_v = bathCoeff F E v`, the bath operators with
  `E = ∑_v σ_v ⊗ A_v` (`eq_sum_kronecker_bathCoeff`).
* A time step has the error operator `E` (the noisy step is `(G ⊗ 1) E` for an ideal Clifford
  step `G`). Twirling conjugates it by a uniformly random `σ_u ⊗ 1` (before the step `σ_u`, after
  it `G σ_u G†`, which is a Pauli operator up to a phase); averaging over `u` gives
  `∑_v (σ_v ⊗ A_v) X (σ_v ⊗ A_v)†` (`sum_twirl_sandwich`): the Pauli fault `σ_v` happens with the
  bath Kraus operator `A_v`, and different faults do not interfere. Over several steps with
  independent twirls the run is (on paper) the mixture of the Pauli fault paths
  `σ = (σ_0, …, σ_{D-1})` with weights `w σ = ‖A_{σ_{D-1}} ⋯ A_{σ_0} ψ‖²` for a bath state `ψ`
  (`pathVec`, `pathWeight`).
* A *location* `κ` of a step is given by a set `T κ` of test operators (for a location acting on
  the qubits `Q`, the Pauli operators supported on `Q`). It is faulty in the path `σ` if `σ` at its
  step fails to commute with one of them (`Nontriv`); for Pauli operators (`Pauli.hermBasis`) this
  is "`σ` is not the identity on `Q`" (not proved here).

## Main statements

* `sum_sumSq_bathCoeff_mulVec` (**Parseval**): `∑_v ‖A_v φ‖² = |n|⁻¹ ∑_y ‖E (|y⟩ ⊗ φ)‖²`, hence
  `≤ ‖E‖² ‖φ‖²` (`sum_sumSq_bathCoeff_le`), with equality for unitary `E`
  (`sum_sumSq_bathCoeff_of_isometry`).
* `bathCoeff_eq_zero_of_commute`: an operator commuting with `σ_u ⊗ 1` has no coefficient on the
  `σ_v` that anticommute with `σ_u`.
* `sum_filter_sumSq_le` (**the step bound**): if `E = ∑_Ω W_Ω` is a fault-path expansion whose
  operators act trivially on the locations outside their fault path, the probability that every
  location of `S` is faulty at this step, for every bath state, is at most
  `‖∑_{Ω ⊇ S} W_Ω‖²`, which is `≤ ∏_{κ ∈ S} ε_κ ^ 2` if `W` is locally bounded.
* `sum_pathWeight_le` and `isLocalStochastic_faultLaw` (**the main theorem**): over `D` twirled
  steps with locally bounded expansions, the fault sets of the twirled run are local stochastic
  with the rates `ε_κ ^ 2`; `advNoise` packages them as adversarial local stochastic noise
  (`AdvNoise`) for the threshold theorems (`FTQCLean.FT.Assumptions.TwirledHamiltonianThreshold`).

## Not formalized

* That the twirled run *is* the mixture of the Pauli paths with the weights `pathWeight`: one step
  is `sum_twirl_sandwich`; the composition over the steps (independent twirls, Pauli-frame
  tracking through the Clifford steps, adaptive measurements) is proved on paper only
  (`docs/new-results/twirled-hamiltonian.tex`).
* That a Hamiltonian evolution has a local fault-path expansion: `IsLocalExpansion` is a
  hypothesis. `FTQCLean.FT.Assumptions.NonMarkovianLimit.isLocallyBounded_limitW` gives the norm
  bounds for the switched-off evolutions, but not that `W_Ω` acts trivially outside `Ω`.
* That for Pauli operators `Nontriv` is "not the identity on the qubits of the location".

Source: P. Aliferis, D. Gottesman, J. Preskill, `arXiv:quant-ph/0504218`, Section 11 (eqs.
(59)-(61), and Section 11.6 on decoherence of fault paths); H. K. Ng, J. Preskill,
`arXiv:0810.4953`, Section 2.C; D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (2026 draft), Lemmas 15.6 and 15.7. The twirled-path decomposition of a single step is that
of A. Winick et al., `arXiv:2212.07500`, Theorem 3; the tail bound with squared rates is new.
-/

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

namespace TwirledHamiltonian

/-! ### Squared norms of vectors -/

section SumSq

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The squared Euclidean norm `∑_i |f i|²` of a vector. -/
noncomputable def sumSq (f : ι → ℂ) : ℝ := ∑ i, ‖f i‖ ^ 2

theorem sumSq_nonneg (f : ι → ℂ) : 0 ≤ sumSq f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem sumSq_eq_norm_sq (f : ι → ℂ) :
    sumSq f = ‖(EuclideanSpace.equiv ι ℂ).symm f‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- **A matrix moves squared norms by at most the square of its operator norm.** -/
theorem sumSq_mulVec_le [DecidableEq ι] (A : Matrix κ ι ℂ) (f : ι → ℂ) :
    sumSq (A *ᵥ f) ≤ ‖A‖ ^ 2 * sumSq f := by
  have h := Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv ι ℂ).symm f)
  rw [sumSq_eq_norm_sq, sumSq_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end SumSq

/-! ### Bath coefficients of a joint operator -/

section BathCoeff

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype B]
  [DecidableEq B] (F : HermitianErrorBasis V n)

/-- The block `⟨b| E |b'⟩` of a joint operator on computer and bath: an operator on the
computer. -/
def block (E : Matrix (n × B) (n × B) ℂ) (b b' : B) : Matrix n n ℂ :=
  fun x y => E (x, b) (y, b')

/-- **The bath coefficient** `A_v` of a joint operator `E = ∑_v σ_v ⊗ A_v`: the bath operator
with entries `tr(σ_v ⟨b| E |b'⟩) / |n|`. -/
noncomputable def bathCoeff (E : Matrix (n × B) (n × B) ℂ) (v : V) : Matrix B B ℂ :=
  fun b b' => F.coeff (block E b b') v

/-- The bath coefficient as a linear map. -/
noncomputable def bathCoeffL (v : V) : Matrix (n × B) (n × B) ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun E := bathCoeff F E v
  map_add' E E' := by
    ext b b'
    exact F.coeff_add (block E b b') (block E' b b') v
  map_smul' c E := by
    ext b b'
    exact F.coeff_smul c (block E b b') v

omit [Fintype B] [DecidableEq B] in
theorem bathCoeff_sub (E E' : Matrix (n × B) (n × B) ℂ) (v : V) :
    bathCoeff F (E - E') v = bathCoeff F E v - bathCoeff F E' v :=
  map_sub (bathCoeffL F v) E E'

omit [Fintype B] [DecidableEq B] in
theorem bathCoeff_sum {ι : Type*} (s : Finset ι) (E : ι → Matrix (n × B) (n × B) ℂ) (v : V) :
    bathCoeff F (∑ i ∈ s, E i) v = ∑ i ∈ s, bathCoeff F (E i) v :=
  map_sum (bathCoeffL F v) E s

omit [Fintype B] [DecidableEq B] in
/-- **The expansion of a joint operator** in the error basis of the computer:
`E = ∑_v σ_v ⊗ A_v`. -/
theorem eq_sum_kronecker_bathCoeff [Nonempty n] (E : Matrix (n × B) (n × B) ℂ) :
    E = ∑ v, F.op v ⊗ₖ bathCoeff F E v := by
  ext ⟨x, b⟩ ⟨y, b'⟩
  have h := congrFun (congrFun (F.eq_sum_coeff (block E b b')) x) y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sum_apply, kroneckerMap_apply]
  exact h.trans (sum_congr rfl fun v _ => mul_comm _ _)

omit [DecidableEq n] in
/-- The block of `(A ⊗ 1) E (C ⊗ 1)` is `A ⟨b| E |b'⟩ C`. -/
theorem block_kron_mul (A C : Matrix n n ℂ) (E : Matrix (n × B) (n × B) ℂ) (b b' : B) :
    block ((A ⊗ₖ (1 : Matrix B B ℂ)) * E * (C ⊗ₖ (1 : Matrix B B ℂ))) b b' =
      A * block E b b' * C := by
  ext x y
  simp only [block, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]

/-- Conjugating by a basis operator multiplies each coefficient by the sign. -/
theorem coeff_op_mul_mul_op [Nonempty n] (u v : V) (M : Matrix n n ℂ) :
    F.coeff (F.op u * M * F.op u) v = F.sign u v * F.coeff M v := by
  rw [F.op_mul_mul_op_eq_sum u M, F.coeff_sum_smul]

/-- **Conjugating by `σ_u ⊗ 1` multiplies the bath coefficient of `σ_v` by the sign
`s(u, v)`.** -/
theorem bathCoeff_conj [Nonempty n] (u v : V) (E : Matrix (n × B) (n × B) ℂ) :
    bathCoeff F ((F.op u ⊗ₖ (1 : Matrix B B ℂ)) * E * (F.op u ⊗ₖ (1 : Matrix B B ℂ))) v =
      F.sign u v • bathCoeff F E v := by
  ext b b'
  simp only [bathCoeff, Matrix.smul_apply, smul_eq_mul]
  rw [block_kron_mul, coeff_op_mul_mul_op]

theorem kron_one_mul_self (u : V) :
    (F.op u ⊗ₖ (1 : Matrix B B ℂ)) * (F.op u ⊗ₖ (1 : Matrix B B ℂ)) = 1 := by
  rw [← mul_kronecker_mul, F.op_mul_self, Matrix.one_mul, one_kronecker_one]

/-- **An operator acting trivially where `σ_u` acts has no coefficient on the `σ_v` that do not
commute with `σ_u`**: if `σ_u ⊗ 1` commutes with `W` and `s(u, v) ≠ 1`, then `A_v(W) = 0`. -/
theorem bathCoeff_eq_zero_of_commute [Nonempty n] {u v : V} {W : Matrix (n × B) (n × B) ℂ}
    (hc : (F.op u ⊗ₖ (1 : Matrix B B ℂ)) * W = W * (F.op u ⊗ₖ (1 : Matrix B B ℂ)))
    (hs : F.sign u v ≠ 1) : bathCoeff F W v = 0 := by
  have h := bathCoeff_conj F u v W
  rw [hc, Matrix.mul_assoc, kron_one_mul_self, Matrix.mul_one] at h
  have h1 : (1 - F.sign u v) • bathCoeff F W v = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hs.symm)

/-- Conjugating `σ_v ⊗ A` by `σ_u ⊗ 1` gives `s(u, v) σ_v ⊗ A`. -/
theorem kron_conj (u v : V) (A : Matrix B B ℂ) :
    (F.op u ⊗ₖ (1 : Matrix B B ℂ)) * (F.op v ⊗ₖ A) * (F.op u ⊗ₖ (1 : Matrix B B ℂ)) =
      F.sign u v • (F.op v ⊗ₖ A) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, F.op_mul_op_mul_op, Matrix.one_mul,
    Matrix.mul_one, smul_kronecker]

/-- The twirled error operator in the expansion: `(σ_u ⊗ 1) E (σ_u ⊗ 1) = ∑_v s(u, v) σ_v ⊗ A_v`. -/
theorem twirl_eq_sum [Nonempty n] (u : V) (E : Matrix (n × B) (n × B) ℂ) :
    (F.op u ⊗ₖ (1 : Matrix B B ℂ)) * E * (F.op u ⊗ₖ (1 : Matrix B B ℂ)) =
      ∑ v, F.sign u v • (F.op v ⊗ₖ bathCoeff F E v) := by
  conv_lhs => rw [eq_sum_kronecker_bathCoeff F E]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [kron_conj]

/-- **The twirl of a step with a bath** (the joint form of `HermitianErrorBasis.map_twirl`; for
non-Markovian noise, Winick et al., `arXiv:2212.07500`, Theorem 3). Averaging the twirled error
operator `(σ_u ⊗ 1) E (σ_u ⊗ 1)` over `u`, as a Kraus operator acting on any joint operator `X`
of computer and bath, gives the mixture of the Pauli faults `σ_v` with the bath Kraus operators
`A_v`: `|V|⁻¹ ∑_u (…) X (…)† = ∑_v (σ_v ⊗ A_v) X (σ_v ⊗ A_v)†`. Nothing is assumed about `X`:
the bath may be entangled with the computer and carry any memory. -/
theorem sum_twirl_sandwich [Nonempty n] (E X : Matrix (n × B) (n × B) ℂ) :
    ∑ u, ((F.op u ⊗ₖ (1 : Matrix B B ℂ)) * E * (F.op u ⊗ₖ (1 : Matrix B B ℂ))) * X *
        ((F.op u ⊗ₖ (1 : Matrix B B ℂ)) * E * (F.op u ⊗ₖ (1 : Matrix B B ℂ)))ᴴ =
      (Fintype.card V : ℂ) •
        ∑ v, (F.op v ⊗ₖ bathCoeff F E v) * X * (F.op v ⊗ₖ bathCoeff F E v)ᴴ := by
  have hsand : ∀ (a : V → ℂ) (K : V → Matrix (n × B) (n × B) ℂ),
      (∑ v, a v • K v) * X * (∑ w, a w • K w)ᴴ =
        ∑ v, ∑ w, (a v * star (a w)) • (K v * X * (K w)ᴴ) := by
    intro a K
    simp only [conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [mul_comm (star (a w))]
  simp_rw [twirl_eq_sum, hsand]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, F.sum_sign_mul_star, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

end BathCoeff

/-! ### Parseval's identity for the bath coefficients -/

section Parseval

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype B]
  [DecidableEq B] (F : HermitianErrorBasis V n)

/-- The coefficient of a combination of operators. -/
theorem coeff_sum_smul' {ι : Type*} (s : Finset ι) (c : ι → ℂ) (A : ι → Matrix n n ℂ) (v : V) :
    F.coeff (∑ i ∈ s, c i • A i) v = ∑ i ∈ s, c i * F.coeff (A i) v := by
  simp only [HermitianErrorBasis.coeff, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- Parseval's identity with norms: `∑_v |c_v(A)|² = |n|⁻¹ ∑_{x, y} |A x y|²`. -/
theorem sum_sq_norm_coeff [Nonempty n] (A : Matrix n n ℂ) :
    ∑ v, ‖F.coeff A v‖ ^ 2 = (Fintype.card n : ℝ)⁻¹ * ∑ x, ∑ y, ‖A x y‖ ^ 2 := by
  have h := F.sum_normSq_coeff A
  have ht : (Aᴴ * A).trace = ((∑ x, ∑ y, ‖A x y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    push_cast
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  rw [ht] at h
  simp_rw [Complex.normSq_eq_norm_sq] at h
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- The vector `|y⟩ ⊗ φ` of computer and bath. -/
def ket (y : n) (φ : B → ℂ) : n × B → ℂ := fun p => if p.1 = y then φ p.2 else 0

omit [DecidableEq B] in
theorem sumSq_ket (y : n) (φ : B → ℂ) : sumSq (ket y φ) = sumSq φ := by
  simp only [sumSq, ket, Fintype.sum_prod_type, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
  simp

omit [DecidableEq B] in
theorem mulVec_ket_apply (E : Matrix (n × B) (n × B) ℂ) (y : n) (φ : B → ℂ) (x : n) (b : B) :
    (E *ᵥ ket y φ) (x, b) = ∑ c, E (x, b) (y, c) * φ c := by
  simp only [mulVec, dotProduct, ket, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (by simp)]
  simp

omit [DecidableEq B] in
theorem mulVec_bathCoeff_apply (E : Matrix (n × B) (n × B) ℂ) (φ : B → ℂ) (v : V) (b : B) :
    (bathCoeff F E v *ᵥ φ) b = F.coeff (∑ b', φ b' • block E b b') v := by
  rw [coeff_sum_smul']
  simp only [mulVec, dotProduct, bathCoeff]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq B] in
/-- **Parseval's identity for the bath coefficients**: for every bath vector `φ`,
`∑_v ‖A_v φ‖² = |n|⁻¹ ∑_y ‖E (|y⟩ ⊗ φ)‖²`. The right side is the squared norm of `E (ρ ⊗ φ)`
for the maximally mixed state `ρ` of the computer: the twirl makes the computer look
maximally mixed to the noise. -/
theorem sum_sumSq_bathCoeff_mulVec [Nonempty n] (E : Matrix (n × B) (n × B) ℂ) (φ : B → ℂ) :
    ∑ v, sumSq (bathCoeff F E v *ᵥ φ) =
      (Fintype.card n : ℝ)⁻¹ * ∑ y, sumSq (E *ᵥ ket y φ) := by
  simp only [sumSq]
  rw [Finset.sum_comm]
  simp_rw [mulVec_bathCoeff_apply, sum_sq_norm_coeff, ← Finset.mul_sum]
  congr 1
  simp only [Fintype.sum_prod_type, mulVec_ket_apply, Matrix.sum_apply, Matrix.smul_apply, block,
    smul_eq_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun b _ => by
    congr 2
    exact sum_congr rfl fun c _ => mul_comm _ _

/-- **The twirled fault probabilities of a step are bounded by the operator norm**:
`∑_v ‖A_v φ‖² ≤ ‖E‖² ‖φ‖²`. -/
theorem sum_sumSq_bathCoeff_le [Nonempty n] (E : Matrix (n × B) (n × B) ℂ) (φ : B → ℂ) :
    ∑ v, sumSq (bathCoeff F E v *ᵥ φ) ≤ ‖E‖ ^ 2 * sumSq φ := by
  rw [sum_sumSq_bathCoeff_mulVec]
  have hy : ∀ y, sumSq (E *ᵥ ket y φ) ≤ ‖E‖ ^ 2 * sumSq φ := fun y =>
    (sumSq_mulVec_le E _).trans_eq (by rw [sumSq_ket])
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card n : ℝ)⁻¹ * ∑ y, sumSq (E *ᵥ ket y φ)
      ≤ (Fintype.card n : ℝ)⁻¹ * ∑ _y : n, ‖E‖ ^ 2 * sumSq φ := by
        gcongr with y; exact hy y
    _ = ‖E‖ ^ 2 * sumSq φ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn.ne', one_mul]

omit [DecidableEq B] in
/-- `(∑_i |f i|²) = f† f`. -/
theorem sumSq_eq_dotProduct {ι : Type} [Fintype ι] (f : ι → ℂ) :
    (sumSq f : ℂ) = star f ⬝ᵥ f := by
  simp only [sumSq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul']

omit [DecidableEq B] in
/-- An isometry preserves squared norms. -/
theorem sumSq_mulVec_of_isometry {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ}
    (hE : Eᴴ * E = 1) (f : ι → ℂ) : sumSq (E *ᵥ f) = sumSq f := by
  have h : (sumSq (E *ᵥ f) : ℂ) = sumSq f := by
    rw [sumSq_eq_dotProduct, sumSq_eq_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
  exact_mod_cast h

/-- **The twirled fault probabilities of a unitary step sum to one** (for a normalized bath
state): `∑_v ‖A_v φ‖² = ‖φ‖²`. -/
theorem sum_sumSq_bathCoeff_of_isometry [Nonempty n] {E : Matrix (n × B) (n × B) ℂ}
    (hE : Eᴴ * E = 1) (φ : B → ℂ) : ∑ v, sumSq (bathCoeff F E v *ᵥ φ) = sumSq φ := by
  rw [sum_sumSq_bathCoeff_mulVec]
  simp_rw [sumSq_mulVec_of_isometry hE, sumSq_ket]
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

end Parseval

/-! ### The step bound -/

section Step

open scoped Classical in
/-- The location `κ`, tested by the operators `T κ`, is **faulty** in the Pauli fault `σ_v`: some
test operator does not commute with `σ_v`. For a location acting on the qubits `Q`, with `T κ`
the Pauli operators supported on `Q`, this says that `σ_v` is not the identity on `Q`. -/
def Nontriv {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
    (F : HermitianErrorBasis V n) {K : Type} (T : K → Finset V) (κ : K) (v : V) : Prop :=
  ∃ u ∈ T κ, F.sign u v ≠ 1

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype B]
  [DecidableEq B] (F : HermitianErrorBasis V n) {K : Type} [Fintype K] [DecidableEq K]
  (T : K → Finset V)

/-- The fault-path operator `W Ω` **acts trivially at the location `κ`**: it commutes with the
test operators of `κ` (tensored with the identity of the bath). -/
def ActsTriviallyAt (W : Matrix (n × B) (n × B) ℂ) (κ : K) : Prop :=
  ∀ u ∈ T κ, (F.op u ⊗ₖ (1 : Matrix B B ℂ)) * W = W * (F.op u ⊗ₖ (1 : Matrix B B ℂ))

/-- For a fault `σ_v` faulty at every location of `S`, only the fault paths containing `S`
contribute to the bath coefficient: `A_v (∑_Ω W_Ω) = A_v (∑_{Ω ⊇ S} W_Ω)`, if every `W_Ω` acts
trivially at the locations of `S` outside `Ω`. -/
theorem bathCoeff_sum_eq_superset [Nonempty n] (W : Finset K → Matrix (n × B) (n × B) ℂ)
    (S : Finset K) (hW : ∀ κ ∈ S, ∀ Ω, κ ∉ Ω → ActsTriviallyAt F T (W Ω) κ) (v : V)
    (hv : ∀ κ ∈ S, Nontriv F T κ v) :
    bathCoeff F (∑ Ω, W Ω) v = bathCoeff F (∑ Ω with S ⊆ Ω, W Ω) v := by
  rw [bathCoeff_sum, bathCoeff_sum, Finset.sum_filter]
  refine sum_congr rfl fun Ω _ => ?_
  split_ifs with h
  · rfl
  · obtain ⟨κ, hκS, hκΩ⟩ := not_subset.mp h
    obtain ⟨u, hu, hs⟩ := hv κ hκS
    exact bathCoeff_eq_zero_of_commute F (hW κ hκS Ω hκΩ u hu) hs

open scoped Classical in
/-- **The step bound.** Let `E = ∑_Ω W_Ω` be a fault-path expansion of the error operator of a
step whose operators act trivially at the locations outside their fault path. After twirling,
for every (unnormalized) bath state `φ`, the probability that all locations of `S` are faulty is
at most `‖∑_{Ω ⊇ S} W_Ω‖² ‖φ‖²`. -/
theorem sum_filter_sumSq_le [Nonempty n] (W : Finset K → Matrix (n × B) (n × B) ℂ)
    (S : Finset K) (hW : ∀ κ ∈ S, ∀ Ω, κ ∉ Ω → ActsTriviallyAt F T (W Ω) κ) (φ : B → ℂ) :
    ∑ v with ∀ κ ∈ S, Nontriv F T κ v, sumSq (bathCoeff F (∑ Ω, W Ω) v *ᵥ φ) ≤
      ‖∑ Ω with S ⊆ Ω, W Ω‖ ^ 2 * sumSq φ := by
  rw [sum_congr rfl fun v hv => by
    rw [bathCoeff_sum_eq_superset F T W S hW v (mem_filter.mp hv).2]]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sumSq_nonneg _).trans
    (sum_sumSq_bathCoeff_le F _ φ)

open scoped Classical in
/-- **Amplitudes become probabilities** (one step): if the fault-path expansion is locally
bounded with the rates `ε` (Gottesman, eq. (15.42); Aliferis, Gottesman, Preskill, eq. (59)),
the twirled step makes all locations of `S` faulty with probability at most
`∏_{κ ∈ S} ε_κ ^ 2`, for every bath state. -/
theorem sum_filter_sumSq_le_prod [Nonempty n] (W : Finset K → Matrix (n × B) (n × B) ℂ)
    {ε : K → ℝ} (hε : IsLocallyBounded W ε) (S : Finset K)
    (hW : ∀ κ ∈ S, ∀ Ω, κ ∉ Ω → ActsTriviallyAt F T (W Ω) κ) (φ : B → ℂ) :
    ∑ v with ∀ κ ∈ S, Nontriv F T κ v, sumSq (bathCoeff F (∑ Ω, W Ω) v *ᵥ φ) ≤
      (∏ κ ∈ S, ε κ ^ 2) * sumSq φ := by
  refine (sum_filter_sumSq_le F T W S hW φ).trans ?_
  rw [prod_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hε S) 2) (sumSq_nonneg φ)

end Step

/-! ### Several steps -/

section Path

variable {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

/-- The bath vector after the Pauli fault path `σ`: `A_{D-1, σ_{D-1}} ⋯ A_{0, σ_0} ψ`, the step
`0` acting first. -/
noncomputable def pathVec : (D : ℕ) → (Fin D → V → Matrix B B ℂ) → (Fin D → V) → (B → ℂ) →
    B → ℂ
  | 0, _, _, ψ => ψ
  | D + 1, A, σ, ψ => pathVec D (fun i => A i.succ) (fun i => σ i.succ) (A 0 (σ 0) *ᵥ ψ)

omit [Fintype V] [DecidableEq V] [DecidableEq B] in
theorem pathVec_cons (D : ℕ) (A : Fin (D + 1) → V → Matrix B B ℂ) (v : V) (τ : Fin D → V)
    (ψ : B → ℂ) :
    pathVec (D + 1) A (Fin.cons v τ) ψ = pathVec D (fun i => A i.succ) τ (A 0 v *ᵥ ψ) := by
  simp only [pathVec, Fin.cons_zero, Fin.cons_succ]

omit [DecidableEq V] in
/-- Summing over the paths `Fin (D + 1) → V`: the first step and the rest. -/
theorem sum_fin_succ_fun {M : Type*} [AddCommMonoid M] (D : ℕ) (f : (Fin (D + 1) → V) → M) :
    ∑ σ, f σ = ∑ v, ∑ τ : Fin D → V, f (Fin.cons v τ) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => V) _ _ fun _ => rfl).symm

omit [DecidableEq B] in
open scoped Classical in
/-- **The product over the steps.** If at every step `i` the faults allowed by `N i` have total
probability at most `c i` for every bath state, then the paths allowed at every step have total
probability at most `∏_i c i`. The bath may carry any memory from step to step. -/
theorem sum_pathVec_le : ∀ (D : ℕ) (A : Fin D → V → Matrix B B ℂ) (N : Fin D → Finset V)
    (c : Fin D → ℝ), (∀ i, 0 ≤ c i) →
    (∀ i φ, ∑ v ∈ N i, sumSq (A i v *ᵥ φ) ≤ c i * sumSq φ) → ∀ ψ : B → ℂ,
    ∑ σ with ∀ i, σ i ∈ N i, sumSq (pathVec D A σ ψ) ≤ (∏ i, c i) * sumSq ψ
  | 0, A, N, c, _, _, ψ => by
    simp [pathVec]
  | D + 1, A, N, c, hc, hA, ψ => by
    rw [sum_filter, sum_fin_succ_fun]
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, pathVec_cons]
    have hrest : ∀ v, ∑ τ : Fin D → V,
        (if v ∈ N 0 ∧ ∀ i, τ i ∈ N i.succ then
          sumSq (pathVec D (fun i => A i.succ) τ (A 0 v *ᵥ ψ)) else 0) =
        if v ∈ N 0 then ∑ τ with ∀ i, τ i ∈ N i.succ,
          sumSq (pathVec D (fun i => A i.succ) τ (A 0 v *ᵥ ψ)) else 0 := by
      intro v
      split_ifs with hv
      · rw [sum_filter]
        simp only [hv, true_and]
      · simp [hv]
    simp_rw [hrest]
    rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Fin.prod_univ_succ]
    calc ∑ v ∈ N 0, ∑ τ with ∀ i, τ i ∈ N i.succ,
          sumSq (pathVec D (fun i => A i.succ) τ (A 0 v *ᵥ ψ))
        ≤ ∑ v ∈ N 0, (∏ i : Fin D, c i.succ) * sumSq (A 0 v *ᵥ ψ) :=
          sum_le_sum fun v _ => sum_pathVec_le D (fun i => A i.succ) (fun i => N i.succ)
            (fun i => c i.succ) (fun i => hc _) (fun i φ => hA _ φ) _
      _ = (∏ i : Fin D, c i.succ) * ∑ v ∈ N 0, sumSq (A 0 v *ᵥ ψ) := by rw [mul_sum]
      _ ≤ (∏ i : Fin D, c i.succ) * (c 0 * sumSq ψ) := by
          gcongr
          · exact prod_nonneg fun i _ => hc _
          · exact hA 0 ψ
      _ = c 0 * (∏ i : Fin D, c i.succ) * sumSq ψ := by ring

omit [DecidableEq V] [DecidableEq B] in
/-- **The fault paths of a unitary run have total probability `‖ψ‖²`.** -/
theorem sum_pathVec_eq : ∀ (D : ℕ) (A : Fin D → V → Matrix B B ℂ),
    (∀ i φ, ∑ v, sumSq (A i v *ᵥ φ) = sumSq φ) → ∀ ψ : B → ℂ,
    ∑ σ, sumSq (pathVec D A σ ψ) = sumSq ψ
  | 0, A, _, ψ => by simp [pathVec]
  | D + 1, A, hA, ψ => by
    rw [sum_fin_succ_fun]
    simp only [pathVec_cons]
    rw [sum_congr rfl fun v _ => sum_pathVec_eq D (fun i => A i.succ) (fun i φ => hA _ φ) _]
    exact hA 0 ψ

end Path

/-! ### The twirled run -/

section Run

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype B]
  [DecidableEq B] (F : HermitianErrorBasis V n) {K : Type} [Fintype K] [DecidableEq K]
  (T : K → Finset V) {D : ℕ} (step : K → Fin D)
  (W : Fin D → Finset K → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)

/-- **The weight of the Pauli fault path `σ` in the twirled run**:
`‖A_{D-1, σ_{D-1}} ⋯ A_{0, σ_0} ψ‖²`, with `A_{i, v}` the bath coefficients of the error operator
`E_i = ∑_Ω W i Ω` of the step `i` and `ψ` the initial bath state. By `sum_twirl_sandwich`, applied
at every step with independent twirls, the twirled run is the mixture of the circuits with the
Pauli faults `σ_i` inserted, with these weights. -/
noncomputable def pathWeight (σ : Fin D → V) : ℝ :=
  sumSq (pathVec D (fun i v => bathCoeff F (∑ Ω, W i Ω) v) σ ψ)

open scoped Classical in
/-- The fault set of the path `σ`: the locations faulty at their step. -/
noncomputable def faultSet (σ : Fin D → V) : Finset K :=
  univ.filter fun κ => Nontriv F T κ (σ (step κ))

/-- The fault-path expansions are **local** (Gottesman, Lemma 15.6: "`W_Ω` performs the correct
ideal operation at locations `L ∉ Ω`", here in the frame of the ideal step): the operator of a
fault path of the step of `κ` acts trivially at `κ` if `κ` is not in the path. -/
def IsLocalExpansion : Prop :=
  ∀ κ Ω, κ ∉ Ω → ActsTriviallyAt F T (W (step κ) Ω) κ

omit [DecidableEq B] [DecidableEq K] in
theorem pathWeight_nonneg (σ : Fin D → V) : 0 ≤ pathWeight F W ψ σ :=
  sumSq_nonneg _

open scoped Classical in
/-- **The main theorem: twirled amplitudes become probabilities.** Let every step of a circuit
have an error operator `E_i = ∑_Ω W i Ω` whose fault-path expansion is local and locally bounded
with the rates `ε` (Gottesman, eq. (15.42); Aliferis, Gottesman, Preskill, eq. (59); Lemma 15.6
for a Hamiltonian, `NonMarkovianLimit.isLocallyBounded_limitW`). With ideal Pauli twirls between
the steps, the probability that all locations of `S` are faulty is at most
`∏_{κ ∈ S} ε_κ ^ 2 ‖ψ‖²`, for every initial bath state `ψ` and every bath dynamics. -/
theorem sum_pathWeight_le [Nonempty n] (hloc : IsLocalExpansion F T step W) {ε : K → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε) (S : Finset K) :
    ∑ σ with S ⊆ faultSet F T step σ, pathWeight F W ψ σ ≤ (∏ κ ∈ S, ε κ ^ 2) * sumSq ψ := by
  set N : Fin D → Finset V := fun i =>
    univ.filter fun v => ∀ κ ∈ S.filter (fun κ => step κ = i), Nontriv F T κ v with hN
  have hiff : ∀ σ : Fin D → V, S ⊆ faultSet F T step σ ↔ ∀ i, σ i ∈ N i := by
    intro σ
    simp only [faultSet, hN, subset_iff, mem_filter, mem_univ, true_and]
    constructor
    · rintro h i κ ⟨hκ, rfl⟩
      exact h hκ
    · intro h κ hκ
      exact h (step κ) κ ⟨hκ, rfl⟩
  rw [Finset.filter_congr fun σ _ => hiff σ]
  have hstep : ∀ i φ, ∑ v ∈ N i, sumSq (bathCoeff F (∑ Ω, W i Ω) v *ᵥ φ) ≤
      (∏ κ ∈ S.filter (fun κ => step κ = i), ε κ ^ 2) * sumSq φ := by
    intro i φ
    refine sum_filter_sumSq_le_prod F T (W i) (hε i) _ (fun κ hκ Ω hΩ => ?_) φ
    rw [← (mem_filter.mp hκ).2]
    exact hloc κ Ω hΩ
  refine (sum_pathVec_le D _ N _ (fun i => prod_nonneg fun _ _ => sq_nonneg _) hstep ψ).trans_eq ?_
  rw [Finset.prod_fiberwise S step (fun κ => ε κ ^ 2)]

omit [DecidableEq K] in
/-- The fault paths of a run with unitary steps have total weight `‖ψ‖²`. -/
theorem sum_pathWeight [Nonempty n] (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1) :
    ∑ σ, pathWeight F W ψ σ = sumSq ψ :=
  sum_pathVec_eq D _ (fun i φ => sum_sumSq_bathCoeff_of_isometry F (hU i) φ) ψ

/-- The law of the fault set of the twirled run. -/
noncomputable def faultLaw (Φ : Finset K) : ℝ :=
  ∑ σ with faultSet F T step σ = Φ, pathWeight F W ψ σ

open scoped Classical in
/-- **The fault sets of the twirled run are local stochastic with the squared rates**
(Gottesman, Definition 14.1): for unitary steps with local, locally bounded fault-path
expansions of rates `ε` and a normalized bath state, `P(S ⊆ F) ≤ ∏_{κ ∈ S} ε_κ ^ 2`. -/
theorem isLocalStochastic_faultLaw [Nonempty n] (hloc : IsLocalExpansion F T step W)
    {ε : K → ℝ} (hε : ∀ i, IsLocallyBounded (W i) ε)
    (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1) (hψ : sumSq ψ = 1) :
    IsLocalStochastic (faultLaw F T step W ψ) fun κ => ε κ ^ 2 where
  nonneg Φ := sum_nonneg fun σ _ => pathWeight_nonneg F W ψ σ
  sum_eq_one := by
    unfold faultLaw
    rw [Finset.sum_fiberwise univ (faultSet F T step) (pathWeight F W ψ), sum_pathWeight F W ψ hU,
      hψ]
  sum_superset_le S := by
    have h : ∑ Φ with S ⊆ Φ, faultLaw F T step W ψ Φ =
        ∑ σ with S ⊆ faultSet F T step σ, pathWeight F W ψ σ := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := univ.filter fun Φ => S ⊆ Φ)
        (g := faultSet F T step) (fun σ hσ => by simpa using hσ)]
      refine sum_congr rfl fun Φ hΦ => ?_
      unfold faultLaw
      rw [Finset.filter_filter]
      refine sum_congr (Finset.filter_congr fun σ _ => ?_) fun _ _ => rfl
      constructor
      · intro h
        exact ⟨h ▸ (mem_filter.mp hΦ).2, h⟩
      · exact fun h => h.2
    rw [h]
    simpa [hψ] using sum_pathWeight_le F T step W ψ hloc hε S

/-- **The twirled run as adversarial local stochastic noise** (`AdvNoise`), for the threshold
theorems of the library: the hidden variable is the Pauli fault path `σ`, with its weight, its
fault set and a realization of the circuit `N` with these faults, and the rates are `ε_κ ^ 2`. -/
noncomputable def advNoise [Nonempty n] {Out : Type*} [Fintype Out] (N : NoisyCircuit K Out)
    (real : ∀ σ, N.Real (faultSet F T step σ)) (hloc : IsLocalExpansion F T step W)
    {ε : K → ℝ} (hε : ∀ i, IsLocallyBounded (W i) ε)
    (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1) (hψ : sumSq ψ = 1) :
    AdvNoise N (Fin D → V) where
  w := pathWeight F W ψ
  w_nonneg := pathWeight_nonneg F W ψ
  w_sum := (sum_pathWeight F W ψ hU).trans hψ
  path := faultSet F T step
  real := real
  rate κ := ε κ ^ 2
  sum_superset_le S := by
    classical
    simpa [hψ] using sum_pathWeight_le F T step W ψ hloc hε S

end Run

end TwirledHamiltonian
