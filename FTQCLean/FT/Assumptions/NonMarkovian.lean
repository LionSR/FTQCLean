/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NoiseModels
import FTQCLean.FT.Noise.Amplitude
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Correlated, coherent and non-Markovian noise

The threshold theorem for noise that is not independent and stochastic (Gottesman, Section
15.8). Four steps are formalized.

*Correlations in space.* If a qubit has `N r` partners at distance `r` and a pair at distance
`r` fails with probability `p / r ^ α`, the rate of failures involving the qubit stays bounded as
the computer grows when the dimension `D` is less than `α` and diverges otherwise (eq. (15.30)).
With a bounded rate `P`, correlated pairs form a local stochastic model with rate `√P`
(`IsLocalStochastic.pathWeight_pairs` in `FTQCLean.FT.Assumptions.NoiseModels`).

*Coherent errors.* A rotation `exp (i θ P)` about a Pauli operator is a coherent error.
Averaging over the sign of `θ`, or twirling by an anticommuting Pauli, turns it into the
stochastic error that applies `P` with probability `sin² θ` (Sections 15.8.2 and 15.8.4).

*Lemma 15.6: the fault-path expansion.* The evolution of system and bath is an ordered product
of steps, the bath evolution and the ideal gates (contractions) interleaved with the system-bath
interaction factors `X j` of the fine-grained locations (a qubit at a small time step). Writing
`X j = 1 + (X j - 1)` and expanding gives `U = ∑ Ω, W_Ω` over the fault paths `Ω` of the circuit;
`W_Ω` performs the fault-free evolution outside `Ω`. Splitting the detailed fault paths
according to the first fault in each location bounds the sums `E_S = ∑_{Ω ⊇ S} W_Ω` by
`∏ l ∈ S, ∑ j ∈ l, ‖X j - 1‖`: the weight is locally bounded in the sense of
`FTQCLean.FT.Noise.Amplitude`. For Hamiltonian steps `exp (-i δ H j)` with `‖H j‖ ≤ η` the rate
is `N δ η exp (δ η)`, which tends to `m η` for a location on `m` qubits. The bath is arbitrary and
may have memory: only the contractivity of its evolution is used. The proof is exact at every
step size; only the passage to the limit `δ → 0` and the Trotter formula (15.43) are not
formalized.

*Lemma 15.7 and Theorem 15.5.* Inclusion-exclusion (Claim 15.8) bounds the sum over the fault
paths that are malignant on a union of extended rectangles by a positive sum, and the counting of
eqs. (15.85)-(15.90) gives the level map `p ↦ C(A, t + 1) (2 e p) ^ (t + 1)`. With the threshold
`p_T` of eq. (15.93) the level rates are `p_l = p_T (p₀ / p_T) ^ ((t + 1) ^ l)`, which tend to `0`
below threshold; the bad part `∑_{Ω ≠ ∅} W_Ω` of the evolution is at most `(1 + p_l) ^ T - 1`,
and the output state is then within trace distance `2 ‖ψ_B‖` of the ideal one.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2024),
Section 15.8: eqs. (15.30)-(15.32), Definition 15.2, Theorem 15.5, Lemma 15.6, Lemma 15.7,
Claim 15.8, eqs. (15.93)-(15.108).

## Main definitions

* `PowerLaw.pairRate`: the rate of power-law correlated pair errors involving one qubit.
* `Coherent.rotation`: the coherent error `exp (i θ P)`.
* `FaultPathExpansion.fineWeight`: the operators `W_Ω` of Lemma 15.6.
* `FaultPathExpansion.interleavedProduct`: the time-ordered evolution of system and bath.
* `NonMarkovianThreshold.nmThreshold`, `NonMarkovianThreshold.levelRate`: the threshold `p_T`
  and the rates of the concatenation levels.

## Main statements

* `PowerLaw.pairRate_le`, `PowerLaw.tendsto_pairRate`: bounded for `D < α`, divergent for
  `α ≤ D`.
* `Coherent.rotation_eq_exp`, `Coherent.average_rotation`, `Coherent.twirl_rotation`.
* `FaultPathExpansion.sum_fineWeight`: `U = ∑ Ω, W_Ω` (eq. (15.39)).
* `FaultPathExpansion.sum_superset_eq_sum_pi`: the first-fault decomposition (eq. (15.50)).
* `FaultPathExpansion.norm_fineWeight_le`, `FaultPathExpansion.isLocallyBounded_fineWeight`,
  `FaultPathExpansion.isLocallyBounded_fineWeight_exp`: Lemma 15.6, eqs. (15.40) and (15.42).
* `NonMarkovianThreshold.norm_sum_malignant_le`: the analytic part of Lemma 15.7.
* `NonMarkovianThreshold.levelRate_succ`, `NonMarkovianThreshold.tendsto_levelRate`,
  `NonMarkovianThreshold.nmThreshold_one`: the recursion (15.92)-(15.96) and eq. (15.105).
* `NonMarkovianThreshold.norm_sum_nonempty_le`, `NonMarkovianThreshold.exists_level_norm_bad_lt`:
  the bad part of the evolution, eqs. (15.97)-(15.102).
* `two_mul_sqrt_one_sub_le`: eqs. (15.103)-(15.104).
* `NonMarkovianThreshold.two_sin_sq_lt_of_abs_lt`: the comparison (15.106)-(15.108).

## Not formalized

The Trotter limit and the Duhamel estimate behind eq. (15.44) (the interaction factors are
taken to be exact unitaries per fine step), the combinatorics of truncated and overlapping
extended rectangles in Lemma 15.7 (the rectangles are taken disjoint, as in eq. (15.85)), the
diamond-norm bound (15.32), and the polylogarithmic overhead of Theorem 15.5.
-/

open Finset

/-! ## Part 1: correlations decaying with distance (Section 15.8.1) -/

namespace PowerLaw

/-- The total rate of correlated pair errors involving one qubit, when `N r` qubits lie at
distance `r` from it and a pair at distance `r` fails with probability `p / r ^ α`, summed over
the distances `1, …, R` (Gottesman, eq. (15.30), p. 305). -/
noncomputable def pairRate (N : ℕ → ℝ) (p α : ℝ) (R : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 R, N r * (p * (r : ℝ) ^ (-α))

/-- **Correlations decaying faster than the dimension: bounded rate** (Gottesman, eq. (15.30)
and p. 305: "If `D < α`, however, the error rate per qubit converges"). If at most
`c r ^ (D - 1)` qubits lie at distance `r` and `D < α`, the rate of pair errors involving a
qubit is bounded independently of the size of the computer. -/
theorem pairRate_le {N : ℕ → ℝ} {c p α D : ℝ} (hD : D < α) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hN : ∀ r : ℕ, 1 ≤ r → N r ≤ c * (r : ℝ) ^ (D - 1)) (R : ℕ) :
    pairRate N p α R ≤ c * p * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α) := by
  have hsum : Summable fun r : ℕ => (r : ℝ) ^ (D - 1 - α) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hterm : ∀ r ∈ Icc 1 R, N r * (p * (r : ℝ) ^ (-α)) ≤ c * p * (r : ℝ) ^ (D - 1 - α) := by
    intro r hr
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hpow : (r : ℝ) ^ (D - 1) * (r : ℝ) ^ (-α) = (r : ℝ) ^ (D - 1 - α) := by
      rw [← Real.rpow_add hrpos]
      ring_nf
    calc N r * (p * (r : ℝ) ^ (-α)) ≤ c * (r : ℝ) ^ (D - 1) * (p * (r : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_right (hN r hr1) (mul_nonneg hp (Real.rpow_nonneg hrpos.le _))
      _ = c * p * ((r : ℝ) ^ (D - 1) * (r : ℝ) ^ (-α)) := by ring
      _ = c * p * (r : ℝ) ^ (D - 1 - α) := by rw [hpow]
  calc pairRate N p α R ≤ ∑ r ∈ Icc 1 R, c * p * (r : ℝ) ^ (D - 1 - α) := sum_le_sum hterm
    _ = c * p * ∑ r ∈ Icc 1 R, (r : ℝ) ^ (D - 1 - α) := by rw [mul_sum]
    _ ≤ c * p * ∑' r : ℕ, (r : ℝ) ^ (D - 1 - α) :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ fun r _ => Real.rpow_nonneg (Nat.cast_nonneg r) _)
          (mul_nonneg hc hp)

/-- **Correlations decaying too slowly: unbounded rate** (Gottesman, eq. (15.30) and p. 305:
"If `D ≥ α`, there is a problem still ... the probability of having an error that affects any
single qubit diverges as the computer gets large"). If at least `c r ^ (D - 1)` qubits lie at
distance `r`, with `c > 0`, and `α ≤ D`, the rate of pair errors involving a qubit tends to
infinity with the size `R` of the computer. -/
theorem tendsto_pairRate {N : ℕ → ℝ} {c p α D : ℝ} (hD : α ≤ D) (hc : 0 < c) (hp : 0 < p)
    (hN : ∀ r : ℕ, 1 ≤ r → c * (r : ℝ) ^ (D - 1) ≤ N r) :
    Filter.Tendsto (pairRate N p α) Filter.atTop Filter.atTop := by
  set f : ℕ → ℝ := fun r => (r : ℝ) ^ (D - 1 - α)
  have hnot : ¬ Summable f := fun h => by
    have := Real.summable_nat_rpow.mp h
    linarith
  have hf0 : ∀ r, 0 ≤ f r := fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  have hrange := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).mp hnot
  -- the partial sums over `1, …, R` differ from those over `0, …, R` by `f 0`
  have hIcc : ∀ R, ∑ r ∈ Icc 1 R, f r = ∑ r ∈ range (R + 1), f r - f 0 := by
    intro R
    have he : Icc 1 R = (range (R + 1)).erase 0 := by
      ext r
      simp only [mem_Icc, mem_erase, mem_range]
      omega
    rw [he, sum_erase_eq_sub (by simp)]
  have hIccT : Filter.Tendsto (fun R => ∑ r ∈ Icc 1 R, f r) Filter.atTop Filter.atTop := by
    simp_rw [hIcc]
    exact Filter.tendsto_atTop_add_const_right _ _
      (hrange.comp (Filter.tendsto_add_atTop_nat 1))
  refine Filter.tendsto_atTop_mono (fun R => ?_)
    (Filter.Tendsto.const_mul_atTop (mul_pos hc hp) hIccT)
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hpow : (r : ℝ) ^ (D - 1) * (r : ℝ) ^ (-α) = (r : ℝ) ^ (D - 1 - α) := by
    rw [← Real.rpow_add hrpos]
    ring_nf
  calc c * p * f r = c * (r : ℝ) ^ (D - 1) * (p * (r : ℝ) ^ (-α)) := by
        simp only [f, ← hpow]
        ring
    _ ≤ N r * (p * (r : ℝ) ^ (-α)) :=
        mul_le_mul_of_nonneg_right (hN r hr1) (mul_nonneg hp.le (Real.rpow_nonneg hrpos.le _))

end PowerLaw

/-! ## Part 2: coherent errors (Section 15.8.2 and Section 15.8.4) -/

namespace Coherent

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The rotation `exp (i θ P) = cos θ + i sin θ P` about an involution `P`, for instance a Pauli
operator: a coherent error, or a systematic over-rotation by `θ` (Gottesman, Section 15.8.2,
eq. (15.32), p. 307). -/
noncomputable def rotation (P : Matrix n n ℂ) (θ : ℝ) : Matrix n n ℂ :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • P

theorem rotation_eq_exp {P : Matrix n n ℂ} (hP : P * P = 1) (θ : ℝ) :
    rotation P θ = NormedSpace.exp (((θ : ℂ) * Complex.I) • P) := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  rw [show NormedSpace.exp (((θ : ℂ) * Complex.I) • P) =
      Complex.cosh ((θ : ℂ) * Complex.I) • 1 + Complex.sinh ((θ : ℂ) * Complex.I) • P from
      BiasedNoise.exp_smul_of_mul_self_eq_one hP _, Complex.cosh_mul_I, Complex.sinh_mul_I,
    rotation, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm Complex.I]

omit [Fintype n] in
theorem rotation_zero (P : Matrix n n ℂ) : rotation P 0 = 1 := by
  simp [rotation]

theorem rotation_mul_rotation {P : Matrix n n ℂ} (hP : P * P = 1) (θ φ : ℝ) :
    rotation P θ * rotation P φ = rotation P (θ + φ) := by
  simp only [rotation, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hP, Real.cos_add, Real.sin_add]
  push_cast
  match_scalars
  · linear_combination (Complex.sin θ * Complex.sin φ) * Complex.I_sq
  · ring

omit [Fintype n] in
theorem conjTranspose_rotation {P : Matrix n n ℂ} (hPh : Pᴴ = P) (θ : ℝ) :
    (rotation P θ)ᴴ = rotation P (-θ) := by
  simp only [rotation, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hPh,
    Real.cos_neg, Real.sin_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  match_scalars <;> ring

/-- A rotation about a self-adjoint involution is unitary. -/
theorem conjTranspose_rotation_mul_self {P : Matrix n n ℂ} (hP : P * P = 1) (hPh : Pᴴ = P)
    (θ : ℝ) : (rotation P θ)ᴴ * rotation P θ = 1 := by
  rw [conjTranspose_rotation hPh, rotation_mul_rotation hP, neg_add_cancel, rotation_zero]

/-- **Random over-rotations are stochastic errors** (Gottesman, Section 15.8.2, p. 307: "if `δ`
is a random variable equally likely to be positive and negative, then the average over `δ`
turns this quantum channel back into a stochastic error", and Section 15.8.4, p. 317:
"Averaging over the `+` and `-` yields ... performing `P` with probability `sin² θ`"). -/
theorem average_rotation {P : Matrix n n ℂ} (hPh : Pᴴ = P) (θ : ℝ) (ρ : Matrix n n ℂ) :
    (2⁻¹ : ℂ) • (rotation P θ * ρ * (rotation P θ)ᴴ + rotation P (-θ) * ρ * (rotation P (-θ))ᴴ)
      = ((Real.cos θ : ℂ) ^ 2) • ρ + ((Real.sin θ : ℂ) ^ 2) • (P * ρ * P) := by
  rw [conjTranspose_rotation hPh, conjTranspose_rotation hPh, neg_neg]
  simp only [rotation, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Real.cos_neg, Real.sin_neg, Matrix.mul_assoc]
  push_cast
  match_scalars
  · ring
  · ring
  · ring
  · linear_combination (-Complex.sin θ ^ 2) * Complex.I_sq

/-- An operator `Q` anticommuting with `P` reverses the rotations about `P`. -/
theorem mul_rotation_mul_of_anticommute {P Q : Matrix n n ℂ} (hQ : Q * Q = 1)
    (hPQ : Q * P = -(P * Q)) (θ : ℝ) : Q * rotation P θ * Q = rotation P (-θ) := by
  have h : Q * P * Q = -P := by rw [hPQ, Matrix.neg_mul, Matrix.mul_assoc, hQ, Matrix.mul_one]
  simp only [rotation, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hQ, h, Real.cos_neg, Real.sin_neg]
  push_cast
  match_scalars <;> ring

/-- **Pauli twirling turns a coherent error into a Pauli channel** (Gottesman, Section 15.8.4,
p. 318: "physically performing a random Pauli operator on the state at each time step, and
absorbing the operation into the Pauli frame ... the effect is to decohere the errors in the
Pauli basis, modifying the channel to become a Pauli channel"). Conjugating the coherent error
`exp (i θ P)` by a uniformly random element of `{1, Q}`, with `Q` an involution
anticommuting with `P` (in the application a Pauli operator), gives the stochastic channel
that applies `P` with probability `sin² θ`. -/
theorem twirl_rotation {P Q : Matrix n n ℂ} (hPh : Pᴴ = P) (hQ : Q * Q = 1)
    (hPQ : Q * P = -(P * Q)) (θ : ℝ) (ρ : Matrix n n ℂ) :
    (2⁻¹ : ℂ) • (rotation P θ * ρ * (rotation P θ)ᴴ +
        Q * rotation P θ * Q * ρ * (Q * rotation P θ * Q)ᴴ)
      = ((Real.cos θ : ℂ) ^ 2) • ρ + ((Real.sin θ : ℂ) ^ 2) • (P * ρ * P) := by
  rw [mul_rotation_mul_of_anticommute hQ hPQ]
  exact average_rotation hPh θ ρ

end Coherent

/-! ## Part 3: the fault-path expansion of non-Markovian noise (Lemma 15.6) -/

namespace FaultPathExpansion

section Multilinear

variable {R : Type*} [CommSemiring R] {J : Type*} [Fintype J] [DecidableEq J] {A : Type*}
  [AddCommMonoid A] [Module R A] {B : Type*} [AddCommMonoid B] [Module R B]

/-- Summing a multilinear map over the fault paths `F` that contain `P` and avoid `Q`, with `D`
on `F` and `G` off `F`, gives its value at `D` on `P`, `G` on `Q` and `D + G` elsewhere. -/
theorem sum_piecewise_subset_disjoint (M : MultilinearMap (RingHom.id R) (fun _ : J => A) B)
    (D G : J → A)
    {P Q : Finset J} (hPQ : Disjoint P Q) :
    ∑ F with P ⊆ F ∧ Disjoint F Q, M (F.piecewise D G) =
      M (fun j => if j ∈ P then D j else if j ∈ Q then G j else D j + G j) := by
  have hsplit : (fun j => if j ∈ P then D j else if j ∈ Q then G j else D j + G j) =
      (fun j => if j ∈ Q then 0 else D j) + (fun j => if j ∈ P then 0 else G j) := by
    funext j
    by_cases hP : j ∈ P
    · have hQ : j ∉ Q := disjoint_left.mp hPQ hP
      simp [hP, hQ]
    · by_cases hQ : j ∈ Q <;> simp [hP, hQ]
  rw [hsplit, M.map_add_univ, sum_filter]
  refine sum_congr rfl fun F _ => ?_
  split_ifs with hF
  · congr 1
    funext j
    by_cases hj : j ∈ F
    · have hQ : j ∉ Q := disjoint_left.mp hF.2 hj
      simp [Finset.piecewise, hj, hQ]
    · have hP : j ∉ P := fun h => hj (hF.1 h)
      simp [Finset.piecewise, hj, hP]
  · symm
    rw [not_and_or] at hF
    rcases hF with hF | hF
    · obtain ⟨j, hjP, hjF⟩ := not_subset.mp hF
      exact M.map_coord_zero j (by simp [Finset.piecewise, hjF, hjP])
    · obtain ⟨j, hjF, hjQ⟩ := not_disjoint_iff.mp hF
      exact M.map_coord_zero j (by simp [Finset.piecewise, hjF, hjQ])

end Multilinear

section Fine

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {J Loc : Type*} [Fintype J] [LinearOrder J] [DecidableEq Loc]

/-- The fine-grained locations (a qubit at one small time step of the Trotterized evolution)
that belong to the location `l` of the circuit (Gottesman, proof of Lemma 15.6, p. 310). -/
def block (loc : J → Loc) (l : Loc) : Finset J :=
  univ.filter fun j => loc j = l

omit [LinearOrder J] in
theorem mem_block {loc : J → Loc} {l : Loc} {j : J} : j ∈ block loc l ↔ loc j = l := by
  simp [block]

/-- The sum `W_Ω` of Lemma 15.6 over the detailed fault paths `F` that produce the fault path
`Ω`: the evolution `M` with the insertion `X j - 1` of the system-bath interaction at the
fine-grained locations of `F`, and the identity at all other fine-grained locations
(Gottesman, eqs. (15.46)-(15.49), pp. 310-311). Outside `Ω` it performs the fault-free
evolution. -/
def fineWeight (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (loc : J → Loc) (X : J → A)
    (Ω : Finset Loc) : A :=
  ∑ F : Finset J with F.image loc = Ω, M (F.piecewise (fun j => X j - 1) 1)

/-- The `W_Ω` sum to the actual evolution: `U = ∑ Ω, W_Ω` (Gottesman, eq. (15.39)). -/
theorem sum_fineWeight [Fintype Loc] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (loc : J → Loc)
    (X : J → A) :
    ∑ Ω, fineWeight M loc X Ω = M X := by
  unfold fineWeight
  rw [sum_fiberwise_of_maps_to (g := fun F : Finset J => F.image loc) (fun _ _ => mem_univ _)]
  conv_rhs => rw [show X = (fun j => X j - 1) + 1 by funext j; simp]
  rw [M.map_add_univ]

omit [NormedAlgebra ℂ A] [Fintype J] in
/-- The insertions of `W_Ω` sit at fine-grained locations of `Ω` only: `W_Ω` performs the
fault-free evolution at every location not in `Ω`. -/
theorem piecewise_eq_one_of_loc_notMem {loc : J → Loc} {X : J → A} {F : Finset J}
    {Ω : Finset Loc} (hF : F.image loc = Ω) {j : J} (hj : loc j ∉ Ω) :
    F.piecewise (fun j => X j - 1) 1 j = 1 := by
  have hjF : j ∉ F := fun h => hj (hF ▸ mem_image_of_mem loc h)
  simp [Finset.piecewise, hjF]

/-- The sum of the `W_Ξ` over the fault paths containing `S`. -/
theorem sum_superset_fineWeight [Fintype Loc] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (loc : J → Loc) (X : J → A) (S : Finset Loc) :
    ∑ Ω with S ⊆ Ω, fineWeight M loc X Ω =
      ∑ F : Finset J with S ⊆ F.image loc, M (F.piecewise (fun j => X j - 1) 1) := by
  unfold fineWeight
  symm
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun F : Finset J => S ⊆ F.image loc)
    (t := univ.filter fun Ω : Finset Loc => S ⊆ Ω) (g := fun F => F.image loc)
    (fun F hF => by simpa using hF)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro h
  rw [h]
  simpa using hΩ

/-- The first fine-grained fault chosen in each location of `S`. -/
def firstSet (S : Finset Loc) (f : ∀ l ∈ S, J) : Finset J :=
  S.attach.image fun l => f l.val l.property

/-- The fine-grained locations of `S` before the chosen first fault of their location. -/
def beforeSet (loc : J → Loc) (S : Finset Loc) (f : ∀ l ∈ S, J) : Finset J :=
  univ.filter fun j => ∃ h : loc j ∈ S, j < f (loc j) h

omit [Fintype J] [LinearOrder J] [DecidableEq Loc] in
private theorem pi_congr {S : Finset Loc} (f : ∀ l ∈ S, J) {l₁ l₂ : Loc} (e : l₁ = l₂)
    (h₁ : l₁ ∈ S) (h₂ : l₂ ∈ S) : f l₁ h₁ = f l₂ h₂ := by
  subst e
  rfl

omit [LinearOrder J] in
private theorem loc_of_mem_pi {loc : J → Loc} {S : Finset Loc} {f : ∀ l ∈ S, J}
    (hf : f ∈ S.pi (block loc)) (l : Loc) (hl : l ∈ S) : loc (f l hl) = l :=
  mem_block.mp (mem_pi.mp hf l hl)

/-- **The first-fault decomposition** (Gottesman, eqs. (15.50) and (15.56)-(15.58),
pp. 310-311). The sum over the detailed fault paths `F` with faults in every location of `S`
splits according to the first fault `f l` in each location `l ∈ S`: before it the interaction
is absent, at it the insertion `D` occurs, and after it, as in the locations outside `S`, the
full interaction `D + 1` acts. -/
theorem sum_superset_eq_sum_pi (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (loc : J → Loc)
    (D : J → A) (S : Finset Loc) :
    ∑ F : Finset J with S ⊆ F.image loc, M (F.piecewise D 1) =
      ∑ f ∈ S.pi (block loc), M (fun j => if j ∈ firstSet S f then D j
        else if j ∈ beforeSet loc S f then 1 else D j + 1) := by
  have hPQ : ∀ f ∈ S.pi (block loc), Disjoint (firstSet S f) (beforeSet loc S f) := by
    intro f hf
    rw [disjoint_left]
    intro j hj hjb
    obtain ⟨⟨l, hl⟩, _, rfl⟩ := mem_image.mp hj
    obtain ⟨h', hlt⟩ := (mem_filter.mp hjb).2
    rw [pi_congr f (loc_of_mem_pi hf l hl) h' hl] at hlt
    exact lt_irrefl _ hlt
  have hpair : ((S.pi (block loc) : Finset (∀ l ∈ S, J)) : Set (∀ l ∈ S, J)).PairwiseDisjoint
      fun f => univ.filter fun F : Finset J =>
        firstSet S f ⊆ F ∧ Disjoint F (beforeSet loc S f) := by
    intro f hf g hg hfg
    rw [Function.onFun, disjoint_left]
    intro F hFf hFg
    simp only [mem_filter, mem_univ, true_and] at hFf hFg
    obtain ⟨l, hl, hne⟩ : ∃ l, ∃ h : l ∈ S, f l h ≠ g l h := by
      by_contra hall
      apply hfg
      funext l h
      by_contra hne
      exact hall ⟨l, h, hne⟩
    have key : ∀ f g : ∀ l ∈ S, J, f ∈ S.pi (block loc) → g ∈ S.pi (block loc) →
        f l hl < g l hl → firstSet S f ⊆ F → Disjoint F (beforeSet loc S g) → False := by
      intro f g hf _ hlt hP hQ
      have hmem : f l hl ∈ F := hP (mem_image.mpr ⟨⟨l, hl⟩, mem_attach _ _, rfl⟩)
      have hloc := loc_of_mem_pi hf l hl
      have hb : f l hl ∈ beforeSet loc S g := by
        simp only [beforeSet, mem_filter, mem_univ, true_and]
        exact ⟨by rw [hloc]; exact hl, by rw [pi_congr g hloc _ hl]; exact hlt⟩
      exact disjoint_left.mp hQ hmem hb
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact key f g hf hg hlt hFf.1 hFg.2
    · exact key g f hg hf hlt hFg.1 hFf.2
  have hset : (S.pi (block loc)).biUnion (fun f => univ.filter fun F : Finset J =>
      firstSet S f ⊆ F ∧ Disjoint F (beforeSet loc S f)) =
      univ.filter fun F : Finset J => S ⊆ F.image loc := by
    ext F
    simp only [mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, hP, _⟩ l hl
      exact mem_image.mpr ⟨f l hl, hP (mem_image.mpr ⟨⟨l, hl⟩, mem_attach _ _, rfl⟩),
        loc_of_mem_pi hf l hl⟩
    · intro hS
      have hne : ∀ l ∈ S, (F.filter fun j => loc j = l).Nonempty := by
        intro l hl
        obtain ⟨j, hj, hjl⟩ := mem_image.mp (hS hl)
        exact ⟨j, mem_filter.mpr ⟨hj, hjl⟩⟩
      let f : ∀ l ∈ S, J := fun l hl => (F.filter fun j => loc j = l).min' (hne l hl)
      have hfmem : ∀ l (hl : l ∈ S), f l hl ∈ F.filter fun j => loc j = l :=
        fun l hl => min'_mem _ _
      refine ⟨f, mem_pi.mpr fun l hl => mem_block.mpr (mem_filter.mp (hfmem l hl)).2, ?_, ?_⟩
      · intro j hj
        obtain ⟨⟨l, hl⟩, _, rfl⟩ := mem_image.mp hj
        exact (mem_filter.mp (hfmem l hl)).1
      · rw [disjoint_left]
        intro j hjF hjb
        obtain ⟨h, hlt⟩ := (mem_filter.mp hjb).2
        have hle : f (loc j) h ≤ j :=
          min'_le (F.filter fun j' => loc j' = loc j) j (mem_filter.mpr ⟨hjF, rfl⟩)
        exact absurd hle (not_le.mpr hlt)
  symm
  calc ∑ f ∈ S.pi (block loc), M (fun j => if j ∈ firstSet S f then D j
          else if j ∈ beforeSet loc S f then 1 else D j + 1)
      = ∑ f ∈ S.pi (block loc), ∑ F with firstSet S f ⊆ F ∧ Disjoint F (beforeSet loc S f),
          M (F.piecewise D 1) := by
        refine sum_congr rfl fun f hf => ?_
        rw [sum_piecewise_subset_disjoint M D 1 (hPQ f hf)]
        rfl
    _ = ∑ F ∈ (S.pi (block loc)).biUnion (fun f => univ.filter fun F : Finset J =>
          firstSet S f ⊆ F ∧ Disjoint F (beforeSet loc S f)), M (F.piecewise D 1) :=
        (sum_biUnion hpair).symm
    _ = ∑ F : Finset J with S ⊆ F.image loc, M (F.piecewise D 1) := by rw [hset]

/-- **The superset sums are small** (Gottesman, eqs. (15.52)-(15.54) and (15.58), pp. 311).
If the evolution `M` is contractive in each fine-grained factor, for instance a product of
unitaries, and every interaction factor `X j` is a contraction, then the sum over the detailed
fault paths with faults in every location of `S` has norm at most
`∏ l ∈ S, ∑ j ∈ block l, ‖X j - 1‖`. -/
theorem norm_sum_superset_le [NormOneClass A] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (loc : J → Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1)
    (S : Finset Loc) :
    ‖∑ F : Finset J with S ⊆ F.image loc, M (F.piecewise (fun j => X j - 1) 1)‖ ≤
      ∏ l ∈ S, ∑ j ∈ block loc l, ‖X j - 1‖ := by
  rw [sum_superset_eq_sum_pi, prod_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun f hf => (hM _).trans ?_)
  set y : J → A := fun j => if j ∈ firstSet S f then X j - 1
    else if j ∈ beforeSet loc S f then 1 else X j - 1 + 1
  have hinj : ∀ a ∈ S.attach, ∀ b ∈ S.attach, f a.val a.property = f b.val b.property → a = b := by
    intro a _ b _ hab
    have ha := loc_of_mem_pi hf a.val a.property
    have hb := loc_of_mem_pi hf b.val b.property
    exact Subtype.ext (by rw [← ha, ← hb, hab])
  calc ∏ j, ‖y j‖ ≤ ∏ j, (if j ∈ firstSet S f then ‖X j - 1‖ else 1) := by
        refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
        simp only [y]
        split_ifs
        · exact le_rfl
        · rw [norm_one]
        · rw [sub_add_cancel]
          exact hX j
    _ = ∏ j ∈ firstSet S f, ‖X j - 1‖ := by rw [prod_ite_mem, univ_inter]
    _ = ∏ l ∈ S.attach, ‖X (f l.val l.property) - 1‖ := prod_image hinj

/-- `W_Ω` is the superset sum over `Ω` of the evolution with the interaction switched off
outside `Ω`. -/
theorem fineWeight_eq (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (loc : J → Loc)
    (X : J → A)
    (Ω : Finset Loc) :
    fineWeight M loc X Ω = ∑ F : Finset J with Ω ⊆ F.image loc,
      M (F.piecewise (fun j => (if loc j ∈ Ω then X j else 1) - 1) 1) := by
  unfold fineWeight
  have hsub : (univ.filter fun F : Finset J => F.image loc = Ω) ⊆
      univ.filter fun F : Finset J => Ω ⊆ F.image loc := by
    intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF ⊢
    rw [hF]
  rw [← sum_subset hsub ?_]
  · refine sum_congr rfl fun F hF => ?_
    congr 1
    funext j
    by_cases hj : j ∈ F
    · have hjΩ : loc j ∈ Ω := by
        rw [← (mem_filter.mp hF).2]
        exact mem_image_of_mem loc hj
      simp [Finset.piecewise, hj, hjΩ]
    · simp [Finset.piecewise, hj]
  · intro F hF2 hF1
    simp only [mem_filter, mem_univ, true_and] at hF1 hF2
    have hns : ¬ F.image loc ⊆ Ω := fun h => hF1 (Subset.antisymm h hF2)
    obtain ⟨l, hl, hlΩ⟩ := not_subset.mp hns
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hl
    exact M.map_coord_zero j (by simp [Finset.piecewise, hj, hlΩ])

/-- **The fault-path operators are small** (Gottesman, Lemma 15.6, eq. (15.40), with the
bound (15.54) before the limit `δ → 0`). -/
theorem norm_fineWeight_le [NormOneClass A] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (loc : J → Loc) (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1)
    (Ω : Finset Loc) :
    ‖fineWeight M loc X Ω‖ ≤ ∏ l ∈ Ω, ∑ j ∈ block loc l, ‖X j - 1‖ := by
  rw [fineWeight_eq]
  refine (norm_sum_superset_le M hM loc (fun j => if loc j ∈ Ω then X j else 1)
    (fun j => by split_ifs; exacts [hX j, norm_one.le]) Ω).trans (le_of_eq ?_)
  refine prod_congr rfl fun l hl => sum_congr rfl fun j hj => ?_
  simp [mem_block.mp hj, hl]

/-- **Lemma 15.6 of Gottesman** (eqs. (15.39)-(15.42), pp. 309-311), at a fixed step size of the
Trotterization. The evolution `M X` of system and bath is the sum of the operators
`fineWeight M loc X Ω` over the fault paths `Ω` (`sum_fineWeight`), each performing the
fault-free evolution outside `Ω` (`piecewise_eq_one_of_loc_notMem`), and the sums over the fault
paths containing a given one are bounded: the weight is locally bounded with the rate
`∑ j ∈ block l, ‖X j - 1‖` at the location `l`. The bath may have memory: nothing is assumed of
it beyond the contractivity of the evolution. -/
theorem isLocallyBounded_fineWeight [Fintype Loc] [NormOneClass A]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (loc : J → Loc)
    (X : J → A) (hX : ∀ j, ‖X j‖ ≤ 1) :
    IsLocallyBounded (fineWeight M loc X) fun l => ∑ j ∈ block loc l, ‖X j - 1‖ := by
  intro S
  rw [sum_superset_fineWeight]
  exact norm_sum_superset_le M hM loc X hX S

end Fine

/-! ### Products of evolutions and the size of a small interaction step -/

section Product

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The ordered product `(G 0 * y 0) * (G 1 * y 1) * ⋯` of the fine-grained steps: `G k` is the
ideal evolution of system and bath during the step `k` (for instance
`exp (-i H_S δ) exp (-i H_B δ)`), and `y k` the interaction of the system with the bath
(Gottesman, eqs. (15.43)-(15.47), p. 310). -/
noncomputable def interleavedProduct (K : ℕ) (G : Fin K → A) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin K => A) A :=
  (MultilinearMap.mkPiAlgebraFin ℂ K A).compLinearMap fun k => LinearMap.mulLeft ℂ (G k)

theorem interleavedProduct_apply (K : ℕ) (G : Fin K → A) (y : Fin K → A) :
    interleavedProduct K G y = (List.ofFn fun k => G k * y k).prod := by
  simp [interleavedProduct, MultilinearMap.mkPiAlgebraFin_apply]

/-- A product of contractions interleaved with the factors is contractive in each factor. -/
theorem norm_interleavedProduct_le [NormOneClass A] {K : ℕ} {G : Fin K → A}
    (hG : ∀ k, ‖G k‖ ≤ 1) (y : Fin K → A) :
    ‖interleavedProduct K G y‖ ≤ ∏ k, ‖y k‖ := by
  rw [interleavedProduct_apply]
  refine (List.norm_prod_le _).trans ?_
  rw [List.map_ofFn, List.prod_ofFn]
  refine prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  calc ‖G k * y k‖ ≤ ‖G k‖ * ‖y k‖ := norm_mul_le _ _
    _ ≤ 1 * ‖y k‖ := mul_le_mul_of_nonneg_right (hG k) (norm_nonneg _)
    _ = ‖y k‖ := one_mul _

/-- The exponential is close to the identity: `‖exp x - 1‖ ≤ exp ‖x‖ - 1`. -/
theorem norm_exp_sub_one_le [NormOneClass A] [CompleteSpace A] (x : A) :
    ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have hx := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  rw [← Real.exp_eq_exp_ℝ] at hr
  have hx1 := (hasSum_nat_add_iff' 1).mpr hx
  have hr1 := (hasSum_nat_add_iff' 1).mpr hr
  simp only [range_one, sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul] at hx1 hr1
  refine hx1.norm_le_of_bounded hr1 fun k => ?_
  rw [norm_smul, smul_eq_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

/-- `exp y - 1 ≤ y exp y` for `y ≥ 0`. -/
theorem exp_sub_one_le_mul_exp {y : ℝ} : Real.exp y - 1 ≤ y * Real.exp y := by
  have h := Real.add_one_le_exp (-y)
  have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos y]

/-- **Lemma 15.6 with Hamiltonian interaction steps.** If each fine-grained step lasts `δ` and
its interaction factor is `exp (-i δ H j)` with `‖H j‖ ≤ η` (the noise strength, Definition
15.2), and every location consists of at most `N` fine-grained steps (`N δ = m` for a location
on `m` qubits lasting one time unit), then the fault-path weights are locally bounded with the
rate `N δ η exp (δ η)`, which tends to `m η` as `δ → 0` (Gottesman, eqs. (15.40) and (15.54)). -/
theorem isLocallyBounded_fineWeight_exp {J Loc : Type*} [Fintype J] [LinearOrder J]
    [Fintype Loc] [DecidableEq Loc] [NormOneClass A] [CompleteSpace A]
    (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A) (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (loc : J → Loc)
    (H : J → A) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η) (hH : ∀ j, ‖H j‖ ≤ η)
    (hX : ∀ j, ‖NormedSpace.exp ((-(δ : ℂ) * Complex.I) • H j)‖ ≤ 1) {N : ℕ}
    (hN : ∀ l, #(block loc l) ≤ N) :
    IsLocallyBounded (fineWeight M loc fun j => NormedSpace.exp ((-(δ : ℂ) * Complex.I) • H j))
      fun _ => N * (δ * η * Real.exp (δ * η)) := by
  have hη : ∀ j, 0 ≤ ‖H j‖ := fun j => norm_nonneg _
  have hstep : ∀ j, ‖NormedSpace.exp ((-(δ : ℂ) * Complex.I) • H j) - 1‖ ≤
      δ * η * Real.exp (δ * η) := by
    intro j
    have hn : ‖(-(δ : ℂ) * Complex.I) • H j‖ = δ * ‖H j‖ := by
      rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hδ]
    calc _ ≤ Real.exp ‖(-(δ : ℂ) * Complex.I) • H j‖ - 1 := norm_exp_sub_one_le _
      _ ≤ ‖(-(δ : ℂ) * Complex.I) • H j‖ * Real.exp ‖(-(δ : ℂ) * Complex.I) • H j‖ :=
          exp_sub_one_le_mul_exp
      _ = δ * ‖H j‖ * Real.exp (δ * ‖H j‖) := by rw [hn]
      _ ≤ δ * η * Real.exp (δ * η) := by
          have h1 : δ * ‖H j‖ ≤ δ * η := mul_le_mul_of_nonneg_left (hH j) hδ
          exact mul_le_mul h1 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
            (mul_nonneg hδ hη0)
  have hbase := FaultPathExpansion.isLocallyBounded_fineWeight M hM loc _ hX
  intro S
  refine (hbase S).trans (prod_le_prod₀ (fun l _ => sum_nonneg fun j _ => norm_nonneg _)
    fun l _ => ?_)
  calc ∑ j ∈ block loc l, ‖NormedSpace.exp ((-(δ : ℂ) * Complex.I) • H j) - 1‖
      ≤ ∑ _j ∈ block loc l, δ * η * Real.exp (δ * η) := sum_le_sum fun j _ => hstep j
    _ = #(block loc l) * (δ * η * Real.exp (δ * η)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * (δ * η * Real.exp (δ * η)) := by
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hN l) ?_
        exact mul_nonneg (mul_nonneg hδ hη0) (Real.exp_pos _).le

end Product

end FaultPathExpansion

/-! ## Part 4: level reduction and the threshold for non-Markovian noise -/

namespace NonMarkovianThreshold

section LevelReduction

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {E : Type*} [SeminormedAddCommGroup E]

/-- **The inclusion-exclusion step of Lemma 15.7** (Gottesman, eqs. (15.79)-(15.84),
pp. 314-315). For a locally bounded weight, the sum over the fault paths whose trace `Ξ` on a
subcircuit `C` is malignant is bounded by a positive sum over the sets `Υ ⊆ C` satisfying any
upward-closed condition implied by malignancy, each counted `2 ^ #Υ` times. It is thus safe to
overestimate the malignant fault paths, as for stochastic noise. -/
theorem norm_sum_malignant_le_sum_good {W : Finset Loc → E} {p : Loc → ℝ}
    (hW : IsLocallyBounded W p) (hp : ∀ l, 0 ≤ p l) (C : Finset Loc)
    (Mal Good : Finset Loc → Prop) [DecidablePred Mal] [DecidablePred Good]
    (hMal : ∀ Ξ, Mal Ξ → Good Ξ) (hGood : ∀ Ξ Υ, Ξ ⊆ Υ → Good Ξ → Good Υ) :
    ‖∑ Ξ ∈ C.powerset with Mal Ξ, ∑ Ω with Ω ∩ C = Ξ, W Ω‖ ≤
      ∑ Υ ∈ C.powerset with Good Υ, 2 ^ #Υ * ∏ l ∈ Υ, p l := by
  have hprod : ∀ Υ : Finset Loc, 0 ≤ ∏ l ∈ Υ, p l := fun Υ => prod_nonneg fun l _ => hp l
  calc ‖∑ Ξ ∈ C.powerset with Mal Ξ, ∑ Ω with Ω ∩ C = Ξ, W Ω‖
      ≤ ∑ Ξ ∈ C.powerset with Mal Ξ, ‖∑ Ω with Ω ∩ C = Ξ, W Ω‖ := norm_sum_le _ _
    _ ≤ ∑ Ξ ∈ C.powerset with Mal Ξ, ∑ Υ ∈ Icc Ξ C, ∏ l ∈ Υ, p l :=
        sum_le_sum fun Ξ _ => hW.norm_sum_inter_eq_le C Ξ
    _ = ∑ Υ ∈ C.powerset, ∑ Ξ ∈ (C.powerset.filter Mal).filter (· ⊆ Υ), ∏ l ∈ Υ, p l := by
        refine sum_comm' fun Ξ Υ => ?_
        simp only [mem_filter, mem_powerset, mem_Icc]
        constructor
        · rintro ⟨⟨hΞC, hM⟩, hΞΥ, hΥC⟩
          exact ⟨⟨⟨hΞC, hM⟩, hΞΥ⟩, hΥC⟩
        · rintro ⟨⟨⟨hΞC, hM⟩, hΞΥ⟩, hΥC⟩
          exact ⟨⟨hΞC, hM⟩, hΞΥ, hΥC⟩
    _ ≤ ∑ Υ ∈ C.powerset, if Good Υ then 2 ^ #Υ * ∏ l ∈ Υ, p l else 0 := by
        refine sum_le_sum fun Υ _ => ?_
        rw [sum_const, nsmul_eq_mul]
        split_ifs with hG
        · refine mul_le_mul_of_nonneg_right ?_ (hprod Υ)
          have hc : #((C.powerset.filter Mal).filter (· ⊆ Υ)) ≤ #Υ.powerset :=
            card_le_card fun Ξ hΞ => mem_powerset.mpr (mem_filter.mp hΞ).2
          rw [card_powerset] at hc
          exact_mod_cast hc
        · have he : (C.powerset.filter Mal).filter (· ⊆ Υ) = ∅ := by
            refine filter_false_of_mem fun Ξ hΞ hΞΥ => hG ?_
            exact hGood Ξ Υ hΞΥ (hMal Ξ (mem_filter.mp hΞ).2)
          rw [he, card_empty, Nat.cast_zero, zero_mul]
    _ = ∑ Υ ∈ C.powerset with Good Υ, 2 ^ #Υ * ∏ l ∈ Υ, p l := (sum_filter _ _).symm

omit [Fintype Loc] in
/-- Splitting a subset of a disjoint union of blocks into its pieces, with a threshold `θ i` on
the block `i`: a positive weight multiplicative over the blocks sums to at most the product over
the blocks (the counting of eqs. (15.85)-(15.89)). -/
theorem sum_pow_le_prod_blocks {ι : Type*} (T : Finset ι) (R : ι → Finset Loc)
    (hR : (T : Set ι).PairwiseDisjoint R) (θ : ι → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ Υ ∈ (T.biUnion R).powerset with ∀ i ∈ T, θ i ≤ #(Υ ∩ R i), x ^ #Υ ≤
      ∏ i ∈ T, ∑ Y ∈ (R i).powerset with θ i ≤ #Y, x ^ #Y := by
  classical
  rw [prod_sum]
  let φ : Finset Loc → ∀ i ∈ T, Finset Loc := fun Υ i _ => Υ ∩ R i
  have hpieces : ∀ Υ ∈ (T.biUnion R).powerset, Υ = T.biUnion fun i => Υ ∩ R i := by
    intro Υ hΥ
    rw [← inter_biUnion, inter_eq_left.mpr (mem_powerset.mp hΥ)]
  have hcard : ∀ Υ ∈ (T.biUnion R).powerset, #Υ = ∑ i ∈ T, #(Υ ∩ R i) := by
    intro Υ hΥ
    conv_lhs => rw [hpieces Υ hΥ]
    refine card_biUnion fun i hi j hj hij => ?_
    exact Disjoint.mono inter_subset_right inter_subset_right (hR hi hj hij)
  have hinj : Set.InjOn φ ↑((T.biUnion R).powerset.filter
      fun Υ => ∀ i ∈ T, θ i ≤ #(Υ ∩ R i)) := by
    intro Υ hΥ Υ' hΥ' h
    rw [hpieces Υ (mem_filter.mp hΥ).1, hpieces Υ' (mem_filter.mp hΥ').1]
    refine biUnion_congr rfl fun i hi => ?_
    exact congrFun (congrFun h i) hi
  calc ∑ Υ ∈ (T.biUnion R).powerset with ∀ i ∈ T, θ i ≤ #(Υ ∩ R i), x ^ #Υ
      = ∑ Υ ∈ (T.biUnion R).powerset with ∀ i ∈ T, θ i ≤ #(Υ ∩ R i),
          ∏ i ∈ T.attach, x ^ #(φ Υ i.val i.property) := by
        refine sum_congr rfl fun Υ hΥ => ?_
        rw [hcard Υ (mem_filter.mp hΥ).1, ← prod_pow_eq_pow_sum]
        exact (prod_attach T fun i => x ^ #(Υ ∩ R i)).symm
    _ = ∑ g ∈ ((T.biUnion R).powerset.filter fun Υ => ∀ i ∈ T, θ i ≤ #(Υ ∩ R i)).image φ,
          ∏ i ∈ T.attach, x ^ #(g i.val i.property) :=
        (sum_image (f := fun g : ∀ i ∈ T, Finset Loc => ∏ i ∈ T.attach, x ^ #(g i.val i.property))
          hinj).symm
    _ ≤ ∑ g ∈ T.pi fun i => (R i).powerset.filter fun Y => θ i ≤ #Y,
          ∏ i ∈ T.attach, x ^ #(g i.val i.property) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => prod_nonneg fun i _ =>
          pow_nonneg hx _
        intro g hg
        obtain ⟨Υ, hΥ, rfl⟩ := mem_image.mp hg
        refine mem_pi.mpr fun i hi => mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩
        exact (mem_filter.mp hΥ).2 i hi

omit [Fintype Loc] [DecidableEq Loc] in
/-- The weight of the sets with more than `t` elements in a block of size at most `A`
(Gottesman, eqs. (15.89)-(15.90), with Lemma 1.2 (b)). -/
theorem sum_powerset_card_gt_le {R : Finset Loc} {A t : ℕ} (hR : #R ≤ A) {x : ℝ} (hx : 0 ≤ x)
    (hsmall : x * ((A : ℝ) - t - 1) ≤ t + 1) :
    ∑ Y ∈ R.powerset with t + 1 ≤ #Y, x ^ #Y ≤
      (A.choose (t + 1) : ℝ) * (Real.exp 1 * x) ^ (t + 1) := by
  rw [sum_filter, sum_powerset_apply_card (f := fun j => if t + 1 ≤ j then x ^ j else 0)]
  simp only [smul_ite, smul_zero, nsmul_eq_mul]
  rw [← sum_filter]
  have hI : (range (#R + 1)).filter (fun j => t + 1 ≤ j) = Icc (t + 1) #R := by
    ext j
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [hI]
  have hR' : x * ((#R : ℝ) - t - 1) ≤ t + 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hx) hsmall
    have : (#R : ℝ) ≤ A := by exact_mod_cast hR
    linarith
  refine (binomial_tail_le_exp #R t hx hR').trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mul_nonneg (Real.exp_pos 1).le hx) _)
  exact_mod_cast Nat.choose_le_choose (t + 1) hR

/-- **Lemma 15.7 of Gottesman**, its analytic part (eqs. (15.79)-(15.90), pp. 314-315). Let the
level-`k` fault-path weight `W` be locally bounded with rate `q` at every location. Let the
union `C_Ω` of the extended rectangles `R i`, `i ∈ T`, of a level-`(k+1)` fault path `Ω`
consist of pairwise disjoint blocks of at most `A` locations, and let a fault path be malignant
for all of them only if it has more than `t` faults in each. Then the sum over the fault paths
whose trace on `C_Ω` is malignant has norm at most `q' ^ #T` with
`q' = C(A, t + 1) (2 e q) ^ (t + 1)`, eq. (15.66): the level-`(k+1)` weight, obtained by
applying the ideal decoder (a contraction) to these sums, is locally bounded with rate `q'`. -/
theorem norm_sum_malignant_le {W : Finset Loc → E} {q : ℝ} (hW : IsLocallyBounded W fun _ => q)
    (hq : 0 ≤ q) {ι : Type*} (T : Finset ι) (R : ι → Finset Loc)
    (hR : (T : Set ι).PairwiseDisjoint R) {A t : ℕ} (hA : ∀ i ∈ T, #(R i) ≤ A)
    (hsmall : 2 * q * ((A : ℝ) - t - 1) ≤ t + 1) (Mal : Finset Loc → Prop) [DecidablePred Mal]
    (hMal : ∀ Ξ, Mal Ξ → ∀ i ∈ T, t + 1 ≤ #(Ξ ∩ R i)) :
    ‖∑ Ξ ∈ (T.biUnion R).powerset with Mal Ξ, ∑ Ω with Ω ∩ T.biUnion R = Ξ, W Ω‖ ≤
      ((A.choose (t + 1) : ℝ) * (Real.exp 1 * (2 * q)) ^ (t + 1)) ^ #T := by
  refine (norm_sum_malignant_le_sum_good hW (fun _ => hq) _ Mal
    (fun Υ => ∀ i ∈ T, t + 1 ≤ #(Υ ∩ R i)) hMal fun Ξ Υ h hΞ i hi =>
      (hΞ i hi).trans (card_le_card (inter_subset_inter_right h))).trans ?_
  have h2q : 0 ≤ 2 * q := by linarith
  calc ∑ Υ ∈ (T.biUnion R).powerset with ∀ i ∈ T, t + 1 ≤ #(Υ ∩ R i),
        2 ^ #Υ * ∏ _l ∈ Υ, q
      = ∑ Υ ∈ (T.biUnion R).powerset with ∀ i ∈ T, t + 1 ≤ #(Υ ∩ R i), (2 * q) ^ #Υ := by
        refine sum_congr rfl fun Υ _ => ?_
        rw [prod_const, mul_pow]
    _ ≤ ∏ i ∈ T, ∑ Y ∈ (R i).powerset with t + 1 ≤ #Y, (2 * q) ^ #Y :=
        sum_pow_le_prod_blocks T R hR (fun _ => t + 1) h2q
    _ ≤ ∏ _i ∈ T, (A.choose (t + 1) : ℝ) * (Real.exp 1 * (2 * q)) ^ (t + 1) :=
        prod_le_prod₀ (fun i _ => sum_nonneg fun Y _ => pow_nonneg h2q _) fun i hi =>
          sum_powerset_card_gt_le (hA i hi) h2q hsmall
    _ = _ := prod_const _

/-- **The bad part of the evolution is small** (Gottesman, eqs. (15.97)-(15.102), p. 316). For a
locally bounded weight, the sum over all non-empty fault paths has norm at most
`∏ l, (1 + p l) - 1`. -/
theorem norm_sum_nonempty_le {W : Finset Loc → E} {p : Loc → ℝ} (hW : IsLocallyBounded W p) :
    ‖∑ Ω with Ω.Nonempty, W Ω‖ ≤ ∏ l, (1 + p l) - 1 := by
  have hM := Finset.eq_sum_superset_neg_one_pow_smul W ∅
  simp only [empty_subset, filter_true, card_empty, Nat.sub_zero] at hM
  have hsplit := sum_filter_add_sum_filter_not univ (fun Ω : Finset Loc => Ω.Nonempty) W
  have hempty : (univ.filter fun Ω : Finset Loc => ¬ Ω.Nonempty) = {∅} := by
    ext Ω
    simp [not_nonempty_iff_eq_empty]
  rw [hempty, sum_singleton] at hsplit
  have hsplit2 := sum_filter_add_sum_filter_not univ (fun Ω : Finset Loc => Ω.Nonempty)
    fun Υ => (-1 : ℤ) ^ #Υ • ∑ Z with Υ ⊆ Z, W Z
  rw [hempty, sum_singleton] at hsplit2
  simp only [card_empty, pow_zero, one_smul, empty_subset, filter_true] at hsplit2
  have hkey : ∑ Ω with Ω.Nonempty, W Ω =
      -∑ Υ with Υ.Nonempty, (-1 : ℤ) ^ #Υ • ∑ Z with Υ ⊆ Z, W Z := by
    have h1 : W ∅ = ∑ Υ with Υ.Nonempty, (-1 : ℤ) ^ #Υ • ∑ Z with Υ ⊆ Z, W Z + ∑ Z, W Z := by
      rw [hM, ← hsplit2]
    have h2 : ∑ Ω with Ω.Nonempty, W Ω = ∑ Z, W Z - W ∅ := by
      rw [← hsplit]
      abel
    rw [h2, h1]
    abel
  have hprod : ∑ Υ : Finset Loc, ∏ l ∈ Υ, p l = ∏ l, (1 + p l) := by
    rw [show (fun l => 1 + p l) = fun l => p l + 1 from funext fun l => add_comm _ _,
      prod_add, powerset_univ]
    simp
  have hsplit3 := sum_filter_add_sum_filter_not univ (fun Ω : Finset Loc => Ω.Nonempty)
    fun Υ => ∏ l ∈ Υ, p l
  rw [hempty, sum_singleton, prod_empty, hprod] at hsplit3
  rw [hkey, norm_neg]
  calc ‖∑ Υ with Υ.Nonempty, (-1 : ℤ) ^ #Υ • ∑ Z with Υ ⊆ Z, W Z‖
      ≤ ∑ Υ with Υ.Nonempty, ‖(-1 : ℤ) ^ #Υ • ∑ Z with Υ ⊆ Z, W Z‖ := norm_sum_le _ _
    _ ≤ ∑ Υ with Υ.Nonempty, ∏ l ∈ Υ, p l := by
        refine sum_le_sum fun Υ _ => ?_
        rcases neg_one_pow_eq_or ℤ #Υ with h1 | h1 <;> simpa [h1] using hW Υ
    _ = ∏ l, (1 + p l) - 1 := by linarith

/-- **The bad part of a pushed-forward evolution**: if the sums of `W` over the fibres of
`f : κ → Finset Loc` are locally bounded, the sum over the `Φ` with `f Φ ≠ ∅` has norm at most
`∏ l, (1 + p l) - 1`. -/
theorem norm_sum_fiber_ne_le {κ : Type*} [Fintype κ] {f : κ → Finset Loc} {W : κ → E}
    {p : Loc → ℝ} (hW : IsLocallyBounded (fun Ω => ∑ Φ with f Φ = Ω, W Φ) p) :
    ‖∑ Φ with f Φ ≠ ∅, W Φ‖ ≤ ∏ l, (1 + p l) - 1 := by
  refine le_trans (le_of_eq ?_) (norm_sum_nonempty_le hW)
  congr 1
  rw [sum_filter, sum_filter, ← sum_fiberwise univ f (fun Φ => if f Φ ≠ ∅ then W Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.mp h')]

end LevelReduction

/-! ### The threshold recursion -/

/-- The threshold value `p_T` of Theorem 15.5, eq. (15.93):
`p_T = 1 / (2 e [C(A, t + 1) 2 e] ^ (1 / t))`, written as
`(C(A, t + 1) (2 e) ^ (t + 1)) ^ (-1 / t)`. -/
noncomputable def nmThreshold (A t : ℕ) : ℝ :=
  ((A.choose (t + 1) : ℝ) * (2 * Real.exp 1) ^ (t + 1)) ^ (-(t : ℝ)⁻¹)

private theorem nmK_pos {A t : ℕ} (hA : t + 1 ≤ A) :
    0 < (A.choose (t + 1) : ℝ) * (2 * Real.exp 1) ^ (t + 1) := by
  have : (0 : ℝ) < A.choose (t + 1) := by exact_mod_cast Nat.choose_pos hA
  positivity

theorem nmThreshold_pos {A t : ℕ} (hA : t + 1 ≤ A) : 0 < nmThreshold A t :=
  Real.rpow_pos_of_pos (nmK_pos hA) _

theorem nmThreshold_pow {A t : ℕ} (ht : t ≠ 0) (hA : t + 1 ≤ A) :
    nmThreshold A t ^ t = ((A.choose (t + 1) : ℝ) * (2 * Real.exp 1) ^ (t + 1))⁻¹ := by
  rw [nmThreshold, ← Real.rpow_mul_natCast (nmK_pos hA).le, neg_mul,
    inv_mul_cancel₀ (by exact_mod_cast ht : (t : ℝ) ≠ 0), Real.rpow_neg_one]

/-- **The threshold recursion** (Gottesman, eqs. (15.66) and (15.92)): with `p_T` the threshold
of eq. (15.93), the level map `p ↦ C(A, t + 1) (2 e p) ^ (t + 1)` of Lemma 15.7 reads
`p' / p_T = (p / p_T) ^ (t + 1)`. -/
theorem levelMap_eq {A t : ℕ} (ht : t ≠ 0) (hA : t + 1 ≤ A) (p : ℝ) :
    (A.choose (t + 1) : ℝ) * (Real.exp 1 * (2 * p)) ^ (t + 1) =
      nmThreshold A t * (p / nmThreshold A t) ^ (t + 1) := by
  have hT := nmThreshold_pos hA
  have hpow := nmThreshold_pow ht hA
  have hK := nmK_pos hA
  rw [div_pow, pow_succ (nmThreshold A t) t, hpow]
  field_simp
  ring

/-- The threshold of eq. (15.105) for distance-3 codes (`t = 1`):
`p_T = 1 / (4 e² C(A, 2))`. -/
theorem nmThreshold_one {A : ℕ} (hA : 2 ≤ A) :
    nmThreshold A 1 = (4 * Real.exp 1 ^ 2 * A.choose 2)⁻¹ := by
  have h := nmThreshold_pow one_ne_zero hA
  rw [pow_one] at h
  rw [h]
  ring

/-- The rate at level `l` of concatenation, eq. (15.96): `p_l = p_T (p₀ / p_T) ^ ((t + 1) ^ l)`,
where `p₀ = m p` is the rate of the physical fault paths given by Lemma 15.6. -/
noncomputable def levelRate (A t : ℕ) (p₀ : ℝ) (l : ℕ) : ℝ :=
  nmThreshold A t * (p₀ / nmThreshold A t) ^ ((t + 1) ^ l)

theorem levelRate_zero (A t : ℕ) {p₀ : ℝ} (hA : t + 1 ≤ A) : levelRate A t p₀ 0 = p₀ := by
  have hT := (nmThreshold_pos hA).ne'
  simp only [levelRate, pow_zero, pow_one]
  field_simp

/-- Each level of concatenation applies the level map of Lemma 15.7 (eqs. (15.94)-(15.95)). -/
theorem levelRate_succ {A t : ℕ} (ht : t ≠ 0) (hA : t + 1 ≤ A) (p₀ : ℝ) (l : ℕ) :
    levelRate A t p₀ (l + 1) =
      (A.choose (t + 1) : ℝ) * (Real.exp 1 * (2 * levelRate A t p₀ l)) ^ (t + 1) := by
  have hT := (nmThreshold_pos hA).ne'
  rw [levelMap_eq ht hA, levelRate, levelRate, mul_div_cancel_left₀ _ hT, ← pow_mul, pow_succ]

/-- The level rates tend to `0` below the threshold: doubly exponentially in the level. -/
theorem tendsto_levelRate {A t : ℕ} (ht : t ≠ 0) (hA : t + 1 ≤ A) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hlt : p₀ < nmThreshold A t) :
    Filter.Tendsto (levelRate A t p₀) Filter.atTop (nhds 0) := by
  have hT := nmThreshold_pos hA
  have hθ0 : 0 ≤ p₀ / nmThreshold A t := div_nonneg hp₀ hT.le
  have hθ1 : p₀ / nmThreshold A t < 1 := (div_lt_one hT).mpr hlt
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < t + 1))
  change Filter.Tendsto (fun l => nmThreshold A t * (p₀ / nmThreshold A t) ^ ((t + 1) ^ l)) _ _
  simpa using h1.const_mul (nmThreshold A t)

/-- **The numerical core of Theorem 15.5** (Gottesman, p. 316). Suppose that for every level
`l` the fault-path weight of the simulated circuit of `T` locations is locally bounded with
rate `p_l` (as Lemma 15.6 provides at level `0` and Lemma 15.7 propagates). If the physical rate
`p₀ = m p` is below the threshold `p_T`, then for every `ε > 0` some level makes the bad part
`B = ∑_{Ω ≠ ∅} W_Ω` of the evolution smaller than `ε`. -/
theorem exists_level_norm_bad_lt {E : Type*} [SeminormedAddCommGroup E] (T : ℕ) {A t : ℕ}
    (ht : t ≠ 0) (hA : t + 1 ≤ A) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hlt : p₀ < nmThreshold A t)
    (W : ℕ → Finset (Fin T) → E) (hW : ∀ l, IsLocallyBounded (W l) fun _ => levelRate A t p₀ l)
    {ε : ℝ} (hε : 0 < ε) : ∃ l, ‖∑ Ω with Ω.Nonempty, W l Ω‖ < ε := by
  have hcont : Filter.Tendsto (fun l => (1 + levelRate A t p₀ l) ^ T - 1) Filter.atTop
      (nhds 0) := by
    have h := ((tendsto_levelRate ht hA hp₀ hlt).const_add 1).pow T
    simpa using h.sub_const 1
  obtain ⟨l, hl⟩ := (hcont.eventually (gt_mem_nhds hε)).exists
  refine ⟨l, lt_of_le_of_lt ?_ hl⟩
  refine (norm_sum_nonempty_le (hW l)).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin]

/-- The comparison of the bounds, Gottesman, Section 15.8.4, eqs. (15.106)-(15.108): a
coherent rotation by `θ` whose amplitude satisfies the non-Markovian threshold condition
`|θ| < p_T = 1 / (4 e² C(A, 2))` also satisfies, after averaging over its sign, the stochastic
threshold condition `2 sin² θ < 1 / C(A, 2)` of a two-qubit location. -/
theorem two_sin_sq_lt_of_abs_lt {A : ℕ} (hA : 2 ≤ A) {θ : ℝ} (hθ : |θ| < nmThreshold A 1) :
    2 * Real.sin θ ^ 2 < (A.choose 2 : ℝ)⁻¹ := by
  have hC : (1 : ℝ) ≤ A.choose 2 := by exact_mod_cast Nat.choose_pos hA
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rw [nmThreshold_one hA] at hθ
  set K := 4 * Real.exp 1 ^ 2 * (A.choose 2 : ℝ) with hK
  have hK4 : 4 * (A.choose 2 : ℝ) ≤ K := by
    have he2 : 1 ≤ Real.exp 1 ^ 2 := one_le_pow₀ he
    rw [hK]
    nlinarith [mul_le_mul_of_nonneg_right he2 (by linarith : (0 : ℝ) ≤ 4 * A.choose 2)]
  have hKpos : 0 < K := by linarith
  have hθ2 : θ ^ 2 < K⁻¹ ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hθ (abs_nonneg θ) two_ne_zero
  have hs := Real.sin_sq_le_sq (x := θ)
  have hinv : 2 * K⁻¹ ^ 2 ≤ (A.choose 2 : ℝ)⁻¹ := by
    rw [inv_pow, ← div_eq_mul_inv]
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by linarith)]
    nlinarith
  linarith

end NonMarkovianThreshold

/-! ## Part 5: from the bad part to the output state (eqs. (15.103)-(15.104)) -/

section PureState

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open scoped InnerProductSpace

/-- The fidelity of a unit vector `ψ` with a unit vector `u` is at least `1 - ‖ψ - a u‖²` for
every scalar `a`: projecting on `u` is the best approximation. -/
theorem one_sub_norm_inner_sq_le {ψ u : V} (hψ : ‖ψ‖ = 1) (hu : ‖u‖ = 1) (a : ℂ) :
    1 - ‖⟪u, ψ⟫_ℂ‖ ^ 2 ≤ ‖ψ - a • u‖ ^ 2 := by
  rw [@norm_sub_sq ℂ, hψ, norm_smul, hu, mul_one, inner_smul_right, ← inner_conj_symm ψ u,
    RCLike.re_to_complex, Complex.sq_norm, Complex.sq_norm]
  have h := Complex.normSq_nonneg (a - ⟪u, ψ⟫_ℂ)
  rw [Complex.normSq_sub] at h
  linarith

/-- **The output is close to the ideal output** (Gottesman, eqs. (15.103)-(15.104), p. 316). If
the final state `ψ = ψ_G + ψ_B` is a unit vector and the good part `ψ_G = g` is non-zero, the
trace distance `2 √(1 - |⟨ĝ, ψ⟩|²)` between `ψ` and the normalized good part `ĝ` is at most
`2 ‖ψ_B‖`; with `‖B‖ ≤ ε / 2` it is at most `ε`. -/
theorem two_mul_sqrt_one_sub_le {ψ g : V} (hψ : ‖ψ‖ = 1) (hg : g ≠ 0) :
    2 * √(1 - ‖⟪(‖g‖⁻¹ : ℂ) • g, ψ⟫_ℂ‖ ^ 2) ≤ 2 * ‖ψ - g‖ := by
  have hg0 : (‖g‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hg
  have hu : ‖(‖g‖⁻¹ : ℂ) • g‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  have hg' : g = (‖g‖ : ℂ) • ((‖g‖⁻¹ : ℂ) • g) := by
    rw [smul_smul, mul_inv_cancel₀ hg0, one_smul]
  have h := one_sub_norm_inner_sq_le hψ hu (‖g‖ : ℂ)
  rw [← hg'] at h
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc √(1 - ‖⟪(‖g‖⁻¹ : ℂ) • g, ψ⟫_ℂ‖ ^ 2) ≤ √(‖ψ - g‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖ψ - g‖ := Real.sqrt_sq (norm_nonneg _)

end PureState
