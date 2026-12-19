/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UniversalityToffoli
import FTQCLean.FT.UniversalityInfinite
import FTQCSkel.Clifford.DenseQuadratic

/-!
# Diagonal gates on two and three qubits in groups that are finite modulo phases

Two facts on small registers, used for Theorem 6.9 with a diagonal extra gate
(`FTQCSkel.Clifford.DenseDiagonal`).

* In a group of unitaries that is finite modulo phases every element `V` has a power that is a
  phase, so `|tr V|² = ∑ λ_i / λ_j` is a sum of roots of unity, an algebraic integer.
* Two qubits. Let `H ≥ C_2` be finite modulo phases and `diag(d) ∈ H` with edge ratios that are
  fourth roots of unity. Multiplying by phase gates brings `diag(d)` to a phase times
  `W = diag(1, 1, 1, t)` with `t⁴ = 1`, and the trace of `W (H ⊗ H) W (H ⊗ H)` is `(3 + t)² / 4`.
  For `t = ±i` its squared modulus is `25/4`, not an algebraic integer; hence `t = ±1`. (This is
  the statement that the Clifford group and the controlled-phase gate `diag(1, 1, 1, i)`
  generate a group that is infinite modulo phases.)
* Three qubits. Let `H ≥ C_3` be finite modulo phases and `diag(d) ∈ H` satisfy the edge and
  square conditions of a quadratic phase. If the cube condition failed, `diag(d) · CCZ` would be
  a quadratic phase, hence Clifford, so `CCZ ∈ H` and `H` would be dense
  (`UniversalityToffoli.dense_of_clifford_le_of_ccz`), which a group that is finite modulo
  phases is not.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9, p. 107 (stated without proof; these are steps of the case of a
diagonal extra gate).

## Main statements

* `CliffordDense.isIntegral_trace_mul_star_of_finiteModPhases`: integrality of `|tr V|²`.
* `CliffordDense.sq_eq_of_finiteModPhases_two`: the square condition on two qubits.
* `CliffordDense.prod_eq_of_finiteModPhases_three`: the cube condition on three qubits.
-/

open Matrix ClosedSubgroupTangent UniversalityInfinite

namespace CliffordDense

section Trace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If a power of a unitary matrix is a scalar matrix, the squared modulus of its trace is an
algebraic integer: it is a sum of roots of unity, the ratios of the eigenvalues. -/
theorem isIntegral_trace_mul_star_of_pow_eq_smul {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) {m : ℕ} (hm : 0 < m) {c : ℂ} (h : U ^ m = c • 1) :
    IsIntegral ℤ (U.trace * star U.trace) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simpa [Matrix.trace] using isIntegral_zero
  obtain ⟨i⟩ := id hn
  have hc : c * star c = 1 := by
    have h1 := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff).mp (pow_mem hU m)) i) i
    rw [h, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at h1
    simpa using h1
  have hroot : ∀ μ ∈ U.charpoly.roots, μ ^ m = c := by
    intro μ hμ
    have hsp : μ ∈ spectrum ℂ U :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
    have := spectrum.pow_mem_pow U m hsp
    rwa [h, ← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq] at this
  set s := U.charpoly.roots
  have hsum : s.sum * star s.sum = (s.map fun μ ↦ (s.map fun ν ↦ μ * star ν).sum).sum := by
    rw [← starRingEnd_apply, map_multiset_sum]
    simp_rw [Multiset.sum_map_mul_left, starRingEnd_apply]
    rw [Multiset.sum_map_mul_right, Multiset.map_id']
  rw [Matrix.trace_eq_sum_roots_charpoly, hsum]
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun x hx ↦ ?_
  obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
  refine (integralClosure ℤ ℂ).multiset_sum_mem fun y hy ↦ ?_
  obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.mp hy
  refine IsIntegral.of_pow hm ?_
  rw [mul_pow, ← star_pow, hroot μ hμ, hroot ν hν, hc]
  exact isIntegral_one

/-- In a group of unitaries that is finite modulo phases the squared modulus of the trace of
every element is an algebraic integer. -/
theorem isIntegral_trace_mul_star_of_finiteModPhases {H : Subgroup (Matrix.unitaryGroup n ℂ)}
    (hH : FiniteModPhases (H : Set (Matrix.unitaryGroup n ℂ))) {V : Matrix.unitaryGroup n ℂ}
    (hV : V ∈ H) :
    IsIntegral ℤ ((V : Matrix n n ℂ).trace * star (V : Matrix n n ℂ).trace) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simpa [Matrix.trace] using isIntegral_zero
  obtain ⟨m, hm, c, hc⟩ : ∃ m, 0 < m ∧ ∃ c : ℂ,
      ((V ^ m : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = c • 1 := by
    by_contra hcon
    exact not_finiteModPhases_of_pow (fun k ↦ pow_mem hV k)
      (fun m hm c hc ↦ hcon ⟨m, hm, c, hc⟩) hH
  exact isIntegral_trace_mul_star_of_pow_eq_smul V.property hm
    (by rw [← hc, SubmonoidClass.coe_pow])

end Trace

-- SKEL unit=g6.cd_local size=L route=reduce to `x = 0` by conjugating `V` with the Pauli matrix
--   `X^x` (in `Clifford (Fin 2) ≤ H`), which replaces `d` by `d (· + x)`. Put `t = d 0 * d (e₀ +
--   e₁) / (d e₀ * d e₁)`; `t^4 = 1` by `h1`, and `|d| = 1`. With `a`, `b` such that `d e₀ = i^a d
--   0`, `d e₁ = i^b d 0`, the product of `V` with the inverse powers `a`, `b` of the phase gates
--   on qubits `0`, `1` (`Clifford.phaseGate`, entries `e^{∓iπ/4}`, in the Clifford group by
--   `Clifford.phaseGate_mem_clifford`) is a phase times `W = diag(1, 1, 1, t)`, in `H` up to that
--   phase. For `K = Clifford.hadamard 0 * Clifford.hadamard 1` (entries `(-1)^{x · y} / 2`), `tr
--   (W K W K) = (3 + t)^2 / 4`, so by `isIntegral_trace_mul_star_of_finiteModPhases` (the trace
--   condition is insensitive to the phase) `|3 + t|^4 / 16` is an algebraic integer. If `t^2 = -1`
--   this number is `25/4`, which is not integral over `ℤ` (`IsIntegrallyClosed.isIntegral_iff` for
--   `ℤ` in `ℚ` after `isIntegral_algebraMap_iff`); hence `t^2 = 1`
/-- **Two qubits.** In a group that contains the two-qubit Clifford group and is finite modulo
phases, a diagonal element whose edge ratios are fourth roots of unity satisfies the square
condition of a quadratic phase. -/
theorem sq_eq_of_finiteModPhases_two {H : Subgroup (Matrix.unitaryGroup (Fin 2 → F2) ℂ)}
    (hCH : Clifford (Fin 2) ≤ H)
    (hH : FiniteModPhases (H : Set (Matrix.unitaryGroup (Fin 2 → F2) ℂ)))
    {V : Matrix.unitaryGroup (Fin 2 → F2) ℂ} (hV : V ∈ H) {d : (Fin 2 → F2) → ℂ}
    (hd : (V : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) = Matrix.diagonal d)
    (h1 : ∀ x j, d (x + Pi.single j 1) ^ 4 = d x ^ 4) (x : Fin 2 → F2) :
    (d x * d (x + Pi.single 0 1 + Pi.single 1 1)) ^ 2 =
      (d (x + Pi.single 0 1) * d (x + Pi.single 1 1)) ^ 2 := by
  sorry

-- SKEL unit=g6.cd_local size=L route=the eight points `x + (subset of e₀, e₁, e₂)` are all basis
--   states, and the equation at `x` is the equation at `0` or its mirror image, so take `x = 0`.
--   Let `u` be the ratio of the two sides; `h2` at `x = 0` and `x = e₂` for the pair `(0, 1)`
--   gives `u^2 = 1`. If `u = -1`, put `d' x = d x * (-1)^(x 0 * x 1 * x 2)`: it satisfies the
--   three conditions of `IsQuadraticPhase` (`h1`, `h2` up to signs, and the cube condition because
--   the sign changes exactly one of the eight entries; all triples of distinct indices of `Fin 3`
--   are permutations of `(0, 1, 2)`), so `V * CCZ` is Clifford by
--   `mem_clifford_of_isQuadraticPhase` (`Clifford.ccz 0 1 2` is the diagonal matrix of these
--   signs) and `CCZ ∈ H`. Then `H` is dense by `UniversalityToffoli.dense_of_clifford_le_of_ccz`,
--   so `closure H = univ` is finite modulo phases by `FiniteModPhases.closure`, against
--   `ClosedSubgroupTangent.not_finiteModPhases_univ`
/-- **Three qubits.** In a group that contains the three-qubit Clifford group and is finite
modulo phases, a diagonal element that satisfies the edge and square conditions of a quadratic
phase satisfies the cube condition. -/
theorem prod_eq_of_finiteModPhases_three {H : Subgroup (Matrix.unitaryGroup (Fin 3 → F2) ℂ)}
    (hCH : Clifford (Fin 3) ≤ H)
    (hH : FiniteModPhases (H : Set (Matrix.unitaryGroup (Fin 3 → F2) ℂ)))
    {V : Matrix.unitaryGroup (Fin 3 → F2) ℂ} (hV : V ∈ H) {d : (Fin 3 → F2) → ℂ}
    (hd : (V : Matrix (Fin 3 → F2) (Fin 3 → F2) ℂ) = Matrix.diagonal d)
    (h1 : ∀ x j, d (x + Pi.single j 1) ^ 4 = d x ^ 4)
    (h2 : ∀ x j k, j ≠ k → (d x * d (x + Pi.single j 1 + Pi.single k 1)) ^ 2 =
      (d (x + Pi.single j 1) * d (x + Pi.single k 1)) ^ 2) (x : Fin 3 → F2) :
    d x * d (x + Pi.single 0 1 + Pi.single 1 1) * d (x + Pi.single 0 1 + Pi.single 2 1) *
        d (x + Pi.single 1 1 + Pi.single 2 1) =
      d (x + Pi.single 0 1) * d (x + Pi.single 1 1) * d (x + Pi.single 2 1) *
        d (x + Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1) := by
  sorry

end CliffordDense
