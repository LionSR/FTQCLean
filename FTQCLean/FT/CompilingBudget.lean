/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SolovayKitaev
import FTQCLean.FT.Assumptions.NonMarkovian
import FTQCLean.ForMathlib.Probability.StatDist
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The error budget of compiling a circuit into a fault-tolerant gate set

Gottesman's Section 15.1.1 explains what happens when the gates of a circuit are not exactly the
gates with fault-tolerant gadgets.

1. **Approximate physical gates as coherent errors.** When a gate `V` is replaced by `V'` with
   `‖V' - V‖ ≤ δ`, the replacement is not a stochastic error but a coherent one. Writing
   `V' = V X` with `X = V† V'`, the circuit of the `V'` is the interleaved product of the ideal
   gates and the factors `X`, with `‖X - 1‖ = ‖V' - V‖ ≤ δ`; by the fault-path expansion of
   Lemma 15.6 (`FaultPathExpansion.isLocallyBounded_fineWeight`) its fault-path weight is locally
   bounded with rate `δ` at each location (`approxGates_isLocallyBounded`): the approximation
   error is a coherent error of strength `δ`, to be handled like the noise of Section 15.8.

2. **The logical error budget.** If each of the `T` gates of the logical circuit is approximated
   to accuracy `δ` by `m_δ` fault-tolerant gadgets, each failing with probability at most `p_l`,
   the output distribution is a mixture `q D' + (1 - q) D''` with `q ≤ p_l m_δ T`, where `D''`
   is the output distribution of the approximate circuit. Since the final state of the
   approximate circuit is within `δ T` of the ideal one (`norm_prod_ofFn_sub_le`), the
   distribution `D''` is within `δ T` of the ideal distribution `D` in statistical distance
   (`statDist_born_le`, `statDist_born_circuit_le`), and the total distance is at most
   `p_l m_δ T + δ T` (`statDist_compiled_le`). Choosing `δ < ε / (2T)` and
   `p_l < ε / (2 m_δ T)` makes it less than `ε` (`statDist_compiled_lt`).

3. **Polylogarithmic overhead.** With the Solovay–Kitaev theorem for Clifford + `T`
   (`SolovayKitaev.solovayKitaev_cliffordT_circuit`), `m_δ = O(log^κ (T / ε))`, so a circuit of
   `T` single-qubit gates is simulated within `ε` using at most `T · K log^κ (2T/ε)` logical
   gates and a logical error rate `p_l < ε / (2 T K log^κ (2T/ε))`
   (`cliffordT_compiled_statDist_lt`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.1.1 (the paragraphs on approximate gates and the bound `p_l m_δ T + δ T`) and
Section 15.1.2 (Theorems 15.1 and 15.2 and the polylogarithmic overhead).

## Main definitions

* `CompilingBudget.born`: the Born-rule distribution `x ↦ |ψ x|²` of a state.
* `CompilingBudget.circuitOut`: the output state of a circuit of matrices.

## Main statements

* `CompilingBudget.statDist_born_le`: `statDist (born ψ) (born φ) ≤ ‖ψ - φ‖`.
* `CompilingBudget.statDist_born_circuit_le`: approximate gates move the output distribution
  by at most `T δ`.
* `CompilingBudget.statDist_mixture_two_le`, `CompilingBudget.statDist_compiled_le`,
  `CompilingBudget.statDist_compiled_lt`: the budget `p_l m_δ T + δ T`.
* `CompilingBudget.approxGates_isLocallyBounded`: approximate gates are a coherent error with a
  locally bounded fault-path weight of rate `δ`.
* `CompilingBudget.cliffordT_compiled_statDist_lt`: the polylogarithmic compiling overhead for
  single-qubit circuits.

The book's remark that two- and three-qubit gates can be compiled with `O(log 1/δ)` gates via an
exact `CNOT` + single-qubit decomposition is not formalized here: the exact decomposition is
`Universality.twoQubit_mem_cnotSingleSubgroup`, but a uniform bound on its length, the transfer of
operator-norm bounds through `Qubit.onSite`, and Theorem 15.2 itself are missing.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace CompilingBudget

/-- A unitary element of a C*-ring has norm at most one. -/
theorem norm_le_one_of_mem_unitary {E : Type*} [NormedRing E] [StarRing E] [CStarRing E] {U : E}
    (hU : U ∈ unitary E) : ‖U‖ ≤ 1 := by
  have h1 : ‖(1 : E)‖ * ‖(1 : E)‖ = ‖(1 : E)‖ := by
    have := CStarRing.norm_star_mul_self (x := (1 : E))
    rwa [star_one, one_mul, eq_comm] at this
  have h2 : ‖U‖ * ‖U‖ = ‖(1 : E)‖ := by
    rw [← CStarRing.norm_star_mul_self, Unitary.star_mul_self_of_mem hU]
  have h3 : ‖(1 : E)‖ ≤ 1 := by
    by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_right h (lt_trans one_pos h)
    linarith
  by_contra h
  push Not at h
  have := mul_lt_mul'' h h zero_le_one zero_le_one
  linarith

/-! ### The Born-rule distribution and its continuity -/

section Born

variable {n : Type*} [Fintype n]

/-- The measurement distribution `x ↦ |ψ x|²` of a state in the computational basis. -/
noncomputable def born (ψ : EuclideanSpace ℂ n) : n → ℝ := fun x => ‖ψ x‖ ^ 2

theorem isProbDist_born {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) : IsProbDist (born ψ) where
  nonneg _ := sq_nonneg _
  sum_eq_one := by
    change ∑ x, ‖ψ x‖ ^ 2 = 1
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]

/-- **Close states have close measurement distributions**: for unit vectors `ψ`, `φ`, the
statistical distance of the Born distributions is at most `‖ψ - φ‖`. -/
theorem statDist_born_le {ψ φ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    statDist (born ψ) (born φ) ≤ ‖ψ - φ‖ := by
  have hterm : ∀ x, |born ψ x - born φ x| ≤ ‖ψ x - φ x‖ * (‖ψ x‖ + ‖φ x‖) := by
    intro x
    change |‖ψ x‖ ^ 2 - ‖φ x‖ ^ 2| ≤ _
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ψ x‖ + ‖φ x‖), mul_comm]
    gcongr
    exact abs_norm_sub_norm_le _ _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => ‖ψ x - φ x‖)
    (fun x => ‖ψ x‖ + ‖φ x‖)
  have hdiff : √(∑ x, ‖ψ x - φ x‖ ^ 2) = ‖ψ - φ‖ := by
    rw [EuclideanSpace.norm_eq]; rfl
  have hsum : ∑ x, (‖ψ x‖ + ‖φ x‖) ^ 2 ≤ 4 := by
    have h1 : ∑ x, ‖ψ x‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    have h2 : ∑ x, ‖φ x‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
    calc ∑ x, (‖ψ x‖ + ‖φ x‖) ^ 2 ≤ ∑ x, (2 * ‖ψ x‖ ^ 2 + 2 * ‖φ x‖ ^ 2) :=
          sum_le_sum fun x _ => by nlinarith [sq_nonneg (‖ψ x‖ - ‖φ x‖)]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, h2]; norm_num
  have hsq : √(∑ x, (‖ψ x‖ + ‖φ x‖) ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  unfold statDist
  calc 1 / 2 * ∑ x, |born ψ x - born φ x|
      ≤ 1 / 2 * ∑ x, ‖ψ x - φ x‖ * (‖ψ x‖ + ‖φ x‖) := by
        gcongr with x; exact hterm x
    _ ≤ 1 / 2 * (‖ψ - φ‖ * 2) := by
        gcongr
        rw [← hdiff]
        exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
    _ = ‖ψ - φ‖ := by ring

/-- The output state `M ψ` of a matrix applied to a state. -/
noncomputable def circuitOut (M : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  (EuclideanSpace.equiv n ℂ).symm (M *ᵥ ψ)

theorem circuitOut_sub (M N : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    circuitOut M ψ - circuitOut N ψ = circuitOut (M - N) ψ := by
  ext x
  simp [circuitOut, Matrix.sub_mulVec]

variable [DecidableEq n]

theorem norm_circuitOut_le (M : Matrix n n ℂ) (ψ : EuclideanSpace ℂ n) :
    ‖circuitOut M ψ‖ ≤ ‖M‖ * ‖ψ‖ :=
  Matrix.l2_opNorm_mulVec M ψ

theorem norm_circuitOut_of_unitary {M : Matrix n n ℂ} (hM : M ∈ unitary (Matrix n n ℂ))
    (ψ : EuclideanSpace ℂ n) : ‖circuitOut M ψ‖ = ‖ψ‖ := by
  apply le_antisymm
  · calc ‖circuitOut M ψ‖ ≤ ‖M‖ * ‖ψ‖ := norm_circuitOut_le M ψ
      _ ≤ 1 * ‖ψ‖ := by gcongr; exact norm_le_one_of_mem_unitary hM
      _ = ‖ψ‖ := one_mul _
  · have hψ : ψ = circuitOut (star M) (circuitOut M ψ) := by
      ext x
      simp [circuitOut, Matrix.mulVec_mulVec, Unitary.star_mul_self_of_mem hM]
    calc ‖ψ‖ = ‖circuitOut (star M) (circuitOut M ψ)‖ := by rw [← hψ]
      _ ≤ ‖star M‖ * ‖circuitOut M ψ‖ := norm_circuitOut_le _ _
      _ ≤ 1 * ‖circuitOut M ψ‖ := by
          gcongr; exact norm_le_one_of_mem_unitary (Unitary.star_mem hM)
      _ = ‖circuitOut M ψ‖ := one_mul _

/-- **Approximate gates move the output distribution by at most `T δ`** (Gottesman,
Section 15.1.1): if each of the `T` unitary gates `U i` of a circuit is replaced by a unitary
`U' i` with `‖U' i - U i‖ ≤ δ`, the measurement distribution of the output state changes by at
most `T δ` in statistical distance. -/
theorem statDist_born_circuit_le {T : ℕ} {U U' : Fin T → Matrix n n ℂ}
    (hU : ∀ i, U i ∈ unitary (Matrix n n ℂ)) (hU' : ∀ i, U' i ∈ unitary (Matrix n n ℂ))
    {δ : ℝ} (hδ : ∀ i, ‖U' i - U i‖ ≤ δ) {ψ : EuclideanSpace ℂ n} (hψ : ‖ψ‖ = 1) :
    statDist (born (circuitOut (List.ofFn U').prod ψ)) (born (circuitOut (List.ofFn U).prod ψ))
      ≤ T * δ := by
  have hmem := SolovayKitaev.list_prod_ofFn_mem_unitary hU
  have hmem' := SolovayKitaev.list_prod_ofFn_mem_unitary hU'
  refine (statDist_born_le (by rw [norm_circuitOut_of_unitary hmem', hψ])
    (by rw [norm_circuitOut_of_unitary hmem, hψ])).trans ?_
  rw [circuitOut_sub]
  calc ‖circuitOut ((List.ofFn U').prod - (List.ofFn U).prod) ψ‖
      ≤ ‖(List.ofFn U').prod - (List.ofFn U).prod‖ * ‖ψ‖ := norm_circuitOut_le _ _
    _ ≤ (∑ i, ‖U' i - U i‖) * 1 := by
        rw [hψ]; gcongr; exact SolovayKitaev.norm_prod_ofFn_sub_le U U' hU hU'
    _ ≤ (∑ _i : Fin T, δ) * 1 := by gcongr with i; exact hδ i
    _ = T * δ := by simp

end Born

/-! ### The budget `p_l m_δ T + δ T` -/

section Budget

variable {Ω : Type*} [Fintype Ω]

/-- A two-component mixture `q D' + (1 - q) D''` is within `q + statDist D'' D` of `D`. -/
theorem statDist_mixture_two_le {D D' D'' : Ω → ℝ} (hD : IsProbDist D) (hD' : IsProbDist D')
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    statDist (fun x => q * D' x + (1 - q) * D'' x) D ≤ q + statDist D'' D := by
  have hD'D := statDist_le_one hD' hD
  have key : ∀ x, |q * D' x + (1 - q) * D'' x - D x| ≤
      q * |D' x - D x| + (1 - q) * |D'' x - D x| := by
    intro x
    calc |q * D' x + (1 - q) * D'' x - D x| = |q * (D' x - D x) + (1 - q) * (D'' x - D x)| := by
          ring_nf
      _ ≤ |q * (D' x - D x)| + |(1 - q) * (D'' x - D x)| := abs_add_le _ _
      _ = q * |D' x - D x| + (1 - q) * |D'' x - D x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg (show (0 : ℝ) ≤ 1 - q by linarith)]
  have hsum : statDist (fun x => q * D' x + (1 - q) * D'' x) D ≤
      q * statDist D' D + (1 - q) * statDist D'' D := by
    unfold statDist
    calc 1 / 2 * ∑ x, |q * D' x + (1 - q) * D'' x - D x|
        ≤ 1 / 2 * ∑ x, (q * |D' x - D x| + (1 - q) * |D'' x - D x|) := by
          gcongr with x; exact key x
      _ = q * (1 / 2 * ∑ x, |D' x - D x|) + (1 - q) * (1 / 2 * ∑ x, |D'' x - D x|) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
  have h0 := statDist_nonneg D'' D
  nlinarith

/-- A simulation that fails with probability `q ≤ p_l N`, `N ≤ B` gates and `p_l B < ε / 2`, of a
circuit within `ε / 2` of the ideal one, is within `ε` of it. -/
theorem statDist_mixture_lt {D D' D'' : Ω → ℝ} (hD : IsProbDist D) (hD' : IsProbDist D')
    {q pl N B ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hN : 0 ≤ N) (hNB : N ≤ B) (hq : q ≤ pl * N)
    (hpl : pl * B < ε / 2) (hε : 0 < ε) (hD'' : statDist D'' D < ε / 2) :
    statDist (fun x => q * D' x + (1 - q) * D'' x) D < ε := by
  have hqlt : q < ε / 2 := by
    rcases le_or_gt 0 pl with h | h
    · exact (hq.trans (mul_le_mul_of_nonneg_left hNB h)).trans_lt hpl
    · linarith [mul_nonpos_of_nonpos_of_nonneg h.le hN]
  linarith [statDist_mixture_two_le hD hD' (D'' := D'') hq0 hq1]

/-- **The compiling budget** (Gottesman, Section 15.1.1): suppose a fault-tolerant simulation
outputs, with probability `q ≤ p_l m_δ T`, some distribution `D'` (a logical error in one of the
`m_δ T` gadgets), and otherwise the distribution `D''` of the approximate circuit, which is within
`δ T` of the ideal distribution `D`. Then the output is within `p_l m_δ T + δ T` of `D`. -/
theorem statDist_compiled_le {D D' D'' : Ω → ℝ} (hD : IsProbDist D) (hD' : IsProbDist D')
    {q pl m T δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq : q ≤ pl * m * T)
    (hD'' : statDist D'' D ≤ δ * T) :
    statDist (fun x => q * D' x + (1 - q) * D'' x) D ≤ pl * m * T + δ * T :=
  (statDist_mixture_two_le hD hD' hq0 hq1).trans (add_le_add hq hD'')

/-- **Choosing the accuracy and the level** (Gottesman, Section 15.1.1): with `δ < ε / (2T)` and
`p_l < ε / (2 m_δ T)` the output is within `ε` of the ideal distribution. -/
theorem statDist_compiled_lt {D D' D'' : Ω → ℝ} (hD : IsProbDist D) (hD' : IsProbDist D')
    {q pl m T δ ε : ℝ} (hT : 0 < T) (hm : 0 < m) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : q ≤ pl * m * T) (hD'' : statDist D'' D ≤ δ * T) (hδ : δ < ε / (2 * T))
    (hpl : pl < ε / (2 * m * T)) :
    statDist (fun x => q * D' x + (1 - q) * D'' x) D < ε := by
  refine (statDist_compiled_le hD hD' hq0 hq1 hq hD'').trans_lt ?_
  have h1 : pl * m * T < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hpl
    linarith
  have h2 : δ * T < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hδ
    linarith
  linarith

end Budget

/-! ### Approximate gates as a coherent error with a locally bounded fault-path weight -/

section Coherent

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- The factor `X = V† V'` by which an approximate gate `V'` differs from the ideal gate `V`. -/
def errFactor (V V' : A) : A := star V * V'

omit [CStarRing A] in
theorem mul_errFactor {V : A} (hV : V ∈ unitary A) (V' : A) : V * errFactor V V' = V' := by
  rw [errFactor, ← mul_assoc, Unitary.mul_star_self_of_mem hV, one_mul]

theorem norm_errFactor_sub_one {V : A} (hV : V ∈ unitary A) (V' : A) :
    ‖errFactor V V' - 1‖ = ‖V' - V‖ := by
  have h : errFactor V V' - 1 = star V * (V' - V) := by
    rw [errFactor, mul_sub, Unitary.star_mul_self_of_mem hV]
  rw [h]
  exact CStarRing.norm_coe_unitary_mul ⟨star V, Unitary.star_mem hV⟩ _

theorem norm_errFactor_le {V V' : A} (hV : V ∈ unitary A) (hV' : V' ∈ unitary A) :
    ‖errFactor V V'‖ ≤ 1 :=
  norm_le_one_of_mem_unitary (Submonoid.mul_mem _ (Unitary.star_mem hV) hV')

/-- **Approximate gates are a coherent error with a locally bounded weight** (Gottesman,
Section 15.1.1, with Lemma 15.6 of Section 15.8): replace the gates `V i` of a circuit by
unitaries `V' i` with `‖V' i - V i‖ ≤ δ`. With the error factors `X i = V i† V' i`, the
approximate circuit is the interleaved product of the ideal gates and the `X i`; its fault-path
expansion `∑ Ω, W_Ω` (one location per gate) sums to the approximate circuit, and the weight
`W` is locally bounded with rate `δ` at every location. -/
theorem approxGates_isLocallyBounded [NormedAlgebra ℂ A] [NormOneClass A] {T : ℕ}
    {V V' : Fin T → A}
    (hV : ∀ i, V i ∈ unitary A) (hV' : ∀ i, V' i ∈ unitary A) {δ : ℝ}
    (hδ : ∀ i, ‖V' i - V i‖ ≤ δ) :
    FaultPathExpansion.interleavedProduct T V (fun i => errFactor (V i) (V' i)) =
        (List.ofFn V').prod ∧
      ∑ Ω, FaultPathExpansion.fineWeight (FaultPathExpansion.interleavedProduct T V) id
          (fun i => errFactor (V i) (V' i)) Ω = (List.ofFn V').prod ∧
      IsLocallyBounded (FaultPathExpansion.fineWeight (FaultPathExpansion.interleavedProduct T V)
        id (fun i => errFactor (V i) (V' i))) fun _ => δ := by
  have hprod : FaultPathExpansion.interleavedProduct T V (fun i => errFactor (V i) (V' i)) =
      (List.ofFn V').prod := by
    rw [FaultPathExpansion.interleavedProduct_apply]
    congr 1
    exact List.ofFn_inj.mpr (funext fun i => mul_errFactor (hV i) (V' i))
  have hG : ∀ k, ‖V k‖ ≤ 1 := fun k => norm_le_one_of_mem_unitary (hV k)
  refine ⟨hprod, by rw [FaultPathExpansion.sum_fineWeight, hprod], ?_⟩
  have hloc := FaultPathExpansion.isLocallyBounded_fineWeight
    (FaultPathExpansion.interleavedProduct T V)
    (FaultPathExpansion.norm_interleavedProduct_le hG) id (fun i => errFactor (V i) (V' i))
    (fun i => norm_errFactor_le (hV i) (hV' i))
  intro S
  refine (hloc S).trans (prod_le_prod₀ (fun l _ => sum_nonneg fun _ _ => norm_nonneg _)
    fun l _ => ?_)
  have hblock : FaultPathExpansion.block (id : Fin T → Fin T) l = {l} := by
    ext j; simp [FaultPathExpansion.mem_block]
  rw [hblock, sum_singleton, norm_errFactor_sub_one (hV l)]
  exact hδ l

end Coherent

/-! ### Polylogarithmic overhead with Solovay–Kitaev -/

section Polylog

open SolovayKitaev

local notation "SU[" n "]" => Matrix.specialUnitaryGroup n ℂ

/-- **Polylogarithmic compiling overhead** (Gottesman, Sections 15.1.1–15.1.2): there is a
constant `K` such that every circuit of `T ≥ 1` single-qubit gates `U i ∈ SU(2)` is compiled into
Clifford + `T` words `w i` of length at most `K log^κ (2T/ε)` whose output distribution on any
input is within `ε / 2` of the ideal one; and if a fault-tolerant simulation of these
`∑ |w i| ≤ T K log^κ(2T/ε)` logical gates fails with probability `q ≤ p_l ∑ |w i|`, with
`p_l < ε / (2 T K log^κ (2T/ε))`, then its output distribution is within `ε` of the ideal one. -/
theorem cliffordT_compiled_statDist_lt :
    ∃ K : ℝ, ∀ (T : ℕ) (U : Fin T → SU[F2]) (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List SU[F2], (∀ i, IsWord cliffordTGateSet (w i)) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∀ (ψ : EuclideanSpace ℂ F2), ‖ψ‖ = 1 →
          statDist (born (circuitOut
              (List.ofFn fun i => (((w i).prod : SU[F2]) : Matrix F2 F2 ℂ)).prod ψ))
            (born (circuitOut (List.ofFn fun i => (U i : Matrix F2 F2 ℂ)).prod ψ)) < ε / 2 ∧
          ∀ (D' D'' : F2 → ℝ) (q pl : ℝ), IsProbDist D' → 0 ≤ q → q ≤ 1 →
            q ≤ pl * ∑ i, ((w i).length : ℝ) →
            D'' = born (circuitOut
              (List.ofFn fun i => (((w i).prod : SU[F2]) : Matrix F2 F2 ℂ)).prod ψ) →
            pl * (T * (K * Real.log (2 * T / ε) ^ skExponent)) < ε / 2 →
            statDist (fun x => q * D' x + (1 - q) * D'' x)
              (born (circuitOut (List.ofFn fun i => (U i : Matrix F2 F2 ℂ)).prod ψ)) < ε := by
  obtain ⟨K, hK⟩ := solovayKitaev_cliffordT_circuit
  refine ⟨K, fun T U ε hT hε hε1 => ?_⟩
  obtain ⟨w, hw, hlen, hnorm⟩ := hK T U (ε / 2) (by positivity) (by linarith)
  have hlen' : ∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent := by
    intro i
    have := hlen i
    rwa [show (T : ℝ) / (ε / 2) = 2 * T / ε by field_simp] at this
  refine ⟨w, hw, hlen', fun ψ hψ => ?_⟩
  have hU : (List.ofFn fun i => (U i : Matrix F2 F2 ℂ)).prod ∈ unitary (Matrix F2 F2 ℂ) :=
    list_prod_ofFn_mem_unitary fun i => coe_mem_unitary (U i)
  have hW : (List.ofFn fun i => (((w i).prod : SU[F2]) : Matrix F2 F2 ℂ)).prod ∈
      unitary (Matrix F2 F2 ℂ) :=
    list_prod_ofFn_mem_unitary fun i => coe_mem_unitary _
  have hdist : statDist (born (circuitOut
        (List.ofFn fun i => (((w i).prod : SU[F2]) : Matrix F2 F2 ℂ)).prod ψ))
      (born (circuitOut (List.ofFn fun i => (U i : Matrix F2 F2 ℂ)).prod ψ)) < ε / 2 := by
    refine (statDist_born_le (by rw [norm_circuitOut_of_unitary hW, hψ])
      (by rw [norm_circuitOut_of_unitary hU, hψ])).trans_lt ?_
    rw [circuitOut_sub]
    calc _ ≤ ‖(List.ofFn fun i => (((w i).prod : SU[F2]) : Matrix F2 F2 ℂ)).prod -
          (List.ofFn fun i => (U i : Matrix F2 F2 ℂ)).prod‖ * ‖ψ‖ := norm_circuitOut_le _ _
      _ < ε / 2 := by rw [hψ, mul_one]; exact hnorm
  refine ⟨hdist, fun D' D'' q pl hD' hq0 hq1 hq hD'' hpl => ?_⟩
  subst hD''
  refine statDist_mixture_lt (isProbDist_born (by rw [norm_circuitOut_of_unitary hU, hψ])) hD' hq0
    hq1 (sum_nonneg fun _ _ => Nat.cast_nonneg _) ?_ hq hpl hε hdist
  simpa using sum_le_sum fun i (_ : i ∈ univ) => hlen' i

end Polylog

theorem div_two_mul_le_half {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < ε / (2 * T) ∧ ε / (2 * T) ≤ 1 / 2 ∧
      Real.log (1 / (ε / (2 * T))) = Real.log (2 * T / ε) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  refine ⟨by positivity, ?_, by rw [one_div_div]⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end CompilingBudget
