/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovian
import FTQCLean.ForMathlib.Probability.RateRecursion
import QICLean.Analysis.TraceNorm.Variational
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.Norm.KroneckerNormExact
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

/-!
# Coherent and non-Markovian noise: estimates behind Theorem 15.5

This file supplies four quantitative steps of Gottesman's Section 15.8 that
`FTQCLean.FT.Assumptions.NonMarkovian` leaves out.

1. **Hamiltonian evolutions are continuous in time (eq. (15.32)).** For a self-adjoint `h` in any
   C⋆-algebra, `‖e^{i h} - 1‖ ≤ ‖h‖` (`norm_exp_I_smul_sub_one_le`, from
   `‖e^{i h} - 1‖² = 2 (1 - cos ‖h‖)`). Hence `‖e^{-i t H} - e^{-i (t+δ) H}‖ ≤ |δ| ‖H‖`
   (`norm_evol_sub_evol_le`). In trace norm, conjugations by nearby operators act nearby:
   `‖U ρ U† - V ρ V†‖₁ ≤ (‖U‖ + ‖V‖) ‖U - V‖ ‖ρ‖₁` (`rectangularTraceNorm_conj_sub_le`, by
   trace-norm duality), and with a reference system this is the diamond-norm bound
   `‖(e^{-itH} ⊗ I) ρ (·)† - (e^{-i(t+δ)H} ⊗ I) ρ (·)†‖₁ ≤ 2 |δ| ‖H‖ ‖ρ‖₁`
   (`diamond_evol_sub_le`). The book's `O(δ ‖H‖)` has the explicit constant `2`.

2. **Purifying a coherent error (eqs. (15.33)-(15.38)).** Every operator on a qubit and its
   environment is `M = ∑_P P ⊗ A_P` with `A_P = ½ tr_qubit ((P† ⊗ I) M)`
   (`sum_pauli4_kronecker_pauliCoeff`, from the completeness of the Pauli basis). Since
   `‖tr_A X‖ ≤ dim A ‖X‖` (`norm_partialTraceLeft_le`) and the non-identity Paulis are
   traceless, `‖A_P‖ ≤ ‖M - I‖` for `P ≠ I` (`norm_pauliCoeff_le_of_ne`): if `M = V_L U_L†`
   is within `ε` of the identity, `ε_X + ε_Y + ε_Z ≤ 3 ε` (eq. (15.36) with `c = 3`,
   `sum_norm_pauliCoeff_le`), and for a contraction `ε_I ≤ 1`, so the weight of a fault path
   `Ω` is at most `(3 ε) ^ |Ω|` (eq. (15.38), `faultPathWeight_le`).

3. **The first-order step (eqs. (15.44), (15.45)).** In any complete normed algebra
   `‖e^x - 1 - x‖ ≤ (‖x‖² / 2) e^{‖x‖}` (`norm_exp_sub_one_sub_le`), so one fine step of the
   interaction is `e^{-i Δ H} = I - i Δ H + O(Δ²)` with an explicit remainder
   (`norm_exp_sub_firstOrder_le`). Telescoping (`norm_prod_ofFn_sub_le`), replacing all `N`
   interaction steps of the evolution by their first-order parts changes it by at most
   `N ((Δ η)² / 2) e^{N Δ η}` (`norm_prod_exp_sub_prod_firstOrder_le`), which for `Δ = T / N`
   is `(T² η² / 2N) e^{T η} → 0` (`tendsto_prod_exp_sub_prod_firstOrder`): the limits in
   eqs. (15.43) and (15.45) agree.

4. **Polylogarithmic overhead (Theorem 15.5).** With the level rates
   `p_l = p_T (p₀ / p_T) ^ ((t + 1) ^ l)` of `NonMarkovianThreshold.levelRate`, a circuit of
   `T` locations is simulated to accuracy `ε` (the bad part `(1 + p_l) ^ T - 1 ≤ ε`,
   eqs. (15.97)-(15.102)) at a level `l` whose size factor is
   `A ^ l ≤ A (log (e p_T T / ε) / log (p_T / p₀)) ^ {log_{t+1} A}` (`exists_level_polylog`,
   `exists_level_norm_bad_le_polylog`): polylogarithmic in `T / ε`.

Not formalized: the time-ordered exponential of a time-dependent Hamiltonian and the Lie-Trotter
limit (15.43) itself (here the factors of the fine-grained product are given), and the passage
from the trace-norm bound to the supremum defining the diamond norm (the bound is stated for
every input).

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2 (eqs. (15.31)-(15.38)), Section 15.8.3 (Theorem 15.5, eqs. (15.43)-(15.45),
(15.97)-(15.102)).

## Main definitions

* `NonMarkovianOverhead.evol H t`: the evolution `e^{-i t H}`.
* `NonMarkovianOverhead.pauli4`, `NonMarkovianOverhead.pauliCoeff`: the Pauli basis and the
  environment operators `A_P` of eq. (15.35).

## Main statements

* `NonMarkovianOverhead.norm_exp_I_smul_sub_one_le`, `NonMarkovianOverhead.norm_evol_sub_evol_le`,
  `NonMarkovianOverhead.rectangularTraceNorm_conj_sub_le`,
  `NonMarkovianOverhead.diamond_evol_sub_le`: eq. (15.32).
* `NonMarkovianOverhead.sum_pauli4_kronecker_pauliCoeff`,
  `NonMarkovianOverhead.norm_pauliCoeff_le_of_ne`, `NonMarkovianOverhead.sum_norm_pauliCoeff_le`,
  `NonMarkovianOverhead.faultPathWeight_le`: eqs. (15.34)-(15.38).
* `NonMarkovianOverhead.norm_exp_sub_one_sub_le`,
  `NonMarkovianOverhead.norm_exp_sub_firstOrder_le`,
  `NonMarkovianOverhead.norm_prod_exp_sub_prod_firstOrder_le`,
  `NonMarkovianOverhead.tendsto_prod_exp_sub_prod_firstOrder`: eqs. (15.44), (15.45).
* `NonMarkovianOverhead.exists_level_polylog`,
  `NonMarkovianOverhead.exists_level_norm_bad_le_polylog`: the overhead of Theorem 15.5.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker

namespace NonMarkovianOverhead

/-! ## Part 1: Hamiltonian evolution changes little in a short time (eq. (15.32)) -/

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- **`‖e^{i h} - 1‖ ≤ ‖h‖`** for a self-adjoint element `h` of a C⋆-algebra. For `‖h‖ ≤ π` this
is `‖e^{i h} - 1‖² = 2 (1 - cos ‖h‖) ≤ ‖h‖²`; for `‖h‖ > π` it is `‖e^{i h} - 1‖ ≤ 2 < ‖h‖`. -/
theorem norm_exp_I_smul_sub_one_le {h : A} (hh : IsSelfAdjoint h) :
    ‖NormedSpace.exp (Complex.I • h) - 1‖ ≤ ‖h‖ := by
  nontriviality A
  set x : selfAdjoint A := ⟨h, hh⟩
  have hx : ((selfAdjoint.expUnitary x : unitary A) : A) = NormedSpace.exp (Complex.I • h) :=
    rfl
  have hxn : ‖x‖ = ‖h‖ := rfl
  rcases le_or_gt ‖h‖ Real.pi with hpi | hpi
  · have hsq := selfAdjoint.norm_sq_expUnitary_sub_one (x := x) (by rwa [hxn])
    rw [hx, hxn] at hsq
    have hcos := Real.one_sub_sq_div_two_le_cos (x := ‖h‖)
    have h2 : ‖NormedSpace.exp (Complex.I • h) - 1‖ ^ 2 ≤ ‖h‖ ^ 2 := by rw [hsq]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2
  · have hU : ‖NormedSpace.exp (Complex.I • h)‖ = 1 := by
      rw [← hx]
      exact CStarRing.norm_of_mem_unitary (selfAdjoint.expUnitary x).property
    calc ‖NormedSpace.exp (Complex.I • h) - 1‖
        ≤ ‖NormedSpace.exp (Complex.I • h)‖ + ‖(1 : A)‖ := norm_sub_le _ _
      _ = 2 := by rw [hU, norm_one]; norm_num
      _ ≤ ‖h‖ := by linarith [Real.two_le_pi]

theorem exp_I_smul_mem_unitary {h : A} (hh : IsSelfAdjoint h) :
    NormedSpace.exp (Complex.I • h) ∈ unitary A :=
  (selfAdjoint.expUnitary ⟨h, hh⟩).property

end CStar

section Hamiltonian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The evolution `e^{-i t H}` generated by a Hamiltonian `H` for the time `t`. -/
noncomputable def evol (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp (Complex.I • ((-t) • H))

omit [Fintype n] [DecidableEq n] in
theorem isSelfAdjoint_real_smul {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    IsSelfAdjoint (t • H) :=
  (IsSelfAdjoint.all t).smul hH.isSelfAdjoint

theorem evol_mem_unitary {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    evol H t ∈ unitary (Matrix n n ℂ) :=
  exp_I_smul_mem_unitary (isSelfAdjoint_real_smul hH (-t))

theorem norm_evol_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) : ‖evol H t‖ ≤ 1 :=
  l2_opNorm_unitary_le_one (evol_mem_unitary hH t)

theorem evol_add {H : Matrix n n ℂ} (t s : ℝ) : evol H (t + s) = evol H t * evol H s := by
  rw [evol, evol, evol, ← Matrix.exp_add_of_commute]
  · congr 1
    rw [neg_add, add_smul, smul_add]
  · exact ((Commute.refl H).smul_left _ |>.smul_right _).smul_left _ |>.smul_right _

/-- **`‖I - e^{-i δ H}‖ ≤ |δ| ‖H‖`** (Gottesman, eq. (15.32), operator form). -/
theorem norm_one_sub_evol_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (δ : ℝ) :
    ‖1 - evol H δ‖ ≤ |δ| * ‖H‖ := by
  rw [norm_sub_rev, evol]
  refine (norm_exp_I_smul_sub_one_le (isSelfAdjoint_real_smul hH (-δ))).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_neg]

/-- **Eq. (15.32)**: `‖e^{-i t H} - e^{-i (t + δ) H}‖ = ‖I - e^{-i δ H}‖ ≤ |δ| ‖H‖`: an error in
the duration of a Hamiltonian evolution by `δ` is a small coherent error. -/
theorem norm_evol_sub_evol_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (t δ : ℝ) :
    ‖evol H t - evol H (t + δ)‖ ≤ |δ| * ‖H‖ := by
  rw [evol_add, ← mul_one (evol H t), mul_assoc, one_mul, ← mul_sub]
  calc ‖evol H t * (1 - evol H δ)‖ ≤ ‖evol H t‖ * ‖1 - evol H δ‖ := norm_mul_le _ _
    _ ≤ 1 * (|δ| * ‖H‖) := mul_le_mul (norm_evol_le_one hH t) (norm_one_sub_evol_le hH δ)
        (norm_nonneg _) zero_le_one
    _ = |δ| * ‖H‖ := one_mul _

end Hamiltonian

/-! ### The trace-norm (diamond-norm) form of eq. (15.32) -/

section TraceNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Conjugations by nearby operators act nearby in trace norm**: for every `ρ`,
`‖U ρ U† - V ρ V†‖₁ ≤ (‖U‖ + ‖V‖) ‖U - V‖ ‖ρ‖₁`. The proof is by trace-norm duality:
`|tr (O (U ρ U† - V ρ V†))| ≤ (‖U‖ + ‖V‖) ‖U - V‖ ‖ρ‖₁` for every `‖O‖ ≤ 1`. -/
theorem rectangularTraceNorm_conj_sub_le (U V ρ : Matrix n n ℂ) :
    rectangularTraceNorm (U * ρ * Uᴴ - V * ρ * Vᴴ) ≤
      (‖U‖ + ‖V‖) * ‖U - V‖ * rectangularTraceNorm ρ := by
  rw [rectangularTraceNorm_eq_re_trace_sqrt_gram]
  apply re_trace_sqrt_conjTranspose_mul_self_le_of_forall_norm_trace_mul_le
  intro O hO
  have hmat : O * (U * ρ * Uᴴ - V * ρ * Vᴴ) = (O * (U - V)) * (ρ * Uᴴ) +
      (O * V) * (ρ * (U - V)ᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_sub, Matrix.mul_assoc]
    abel
  have hsplit : (O * (U * ρ * Uᴴ - V * ρ * Vᴴ)).trace =
      (ρ * (Uᴴ * O * (U - V))).trace + (ρ * ((U - V)ᴴ * O * V)).trace := by
    rw [hmat, trace_add, trace_mul_comm (O * (U - V)), trace_mul_comm (O * V)]
    simp only [Matrix.mul_assoc]
  have hρ := rectangularTraceNorm_nonneg ρ
  have h1 := norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm ρ (Uᴴ * O * (U - V))
  have h2 := norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm ρ ((U - V)ᴴ * O * V)
  have hk1 : ‖Uᴴ * O * (U - V)‖ ≤ ‖U‖ * ‖U - V‖ := by
    calc ‖Uᴴ * O * (U - V)‖ ≤ ‖Uᴴ‖ * ‖O‖ * ‖U - V‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖U‖ * 1 * ‖U - V‖ := by
          rw [l2_opNorm_conjTranspose]
          gcongr
      _ = ‖U‖ * ‖U - V‖ := by ring
  have hk2 : ‖(U - V)ᴴ * O * V‖ ≤ ‖V‖ * ‖U - V‖ := by
    calc ‖(U - V)ᴴ * O * V‖ ≤ ‖(U - V)ᴴ‖ * ‖O‖ * ‖V‖ := by
          refine (norm_mul_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ‖U - V‖ * 1 * ‖V‖ := by
          rw [l2_opNorm_conjTranspose]
          gcongr
      _ = ‖V‖ * ‖U - V‖ := by ring
  rw [hsplit]
  calc ‖(ρ * (Uᴴ * O * (U - V))).trace + (ρ * ((U - V)ᴴ * O * V)).trace‖
      ≤ ‖(ρ * (Uᴴ * O * (U - V))).trace‖ + ‖(ρ * ((U - V)ᴴ * O * V)).trace‖ := norm_add_le _ _
    _ ≤ ‖Uᴴ * O * (U - V)‖ * rectangularTraceNorm ρ +
        ‖(U - V)ᴴ * O * V‖ * rectangularTraceNorm ρ := add_le_add h1 h2
    _ ≤ ‖U‖ * ‖U - V‖ * rectangularTraceNorm ρ + ‖V‖ * ‖U - V‖ * rectangularTraceNorm ρ :=
        add_le_add (mul_le_mul_of_nonneg_right hk1 hρ) (mul_le_mul_of_nonneg_right hk2 hρ)
    _ = (‖U‖ + ‖V‖) * ‖U - V‖ * rectangularTraceNorm ρ := by ring

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- **Eq. (15.32) in the diamond norm**: for a Hamiltonian `H` on the system and any state (indeed
any operator) `ρ` of the system together with a reference system `r`,
`‖(e^{-i t H} ⊗ I) ρ (e^{-i t H} ⊗ I)† - (e^{-i (t+δ) H} ⊗ I) ρ (e^{-i (t+δ) H} ⊗ I)†‖₁
  ≤ 2 |δ| ‖H‖ ‖ρ‖₁`. Taking the supremum over `‖ρ‖₁ ≤ 1` gives
`‖e^{-i t H} · e^{i t H} - e^{-i (t+δ) H} · e^{i (t+δ) H}‖_♦ ≤ 2 |δ| ‖H‖`. -/
theorem diamond_evol_sub_le {H : Matrix n n ℂ} (hH : H.IsHermitian) (t δ : ℝ)
    (ρ : Matrix (n × r) (n × r) ℂ) :
    rectangularTraceNorm ((evol H t ⊗ₖ (1 : Matrix r r ℂ)) * ρ * (evol H t ⊗ₖ 1)ᴴ -
      (evol H (t + δ) ⊗ₖ (1 : Matrix r r ℂ)) * ρ * (evol H (t + δ) ⊗ₖ 1)ᴴ) ≤
      2 * (|δ| * ‖H‖) * rectangularTraceNorm ρ := by
  have h1 : ‖(1 : Matrix r r ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (one_mem _)
  have hU : ∀ s, ‖evol H s ⊗ₖ (1 : Matrix r r ℂ)‖ ≤ 1 := fun s => by
    rw [l2_opNorm_kronecker]
    calc ‖evol H s‖ * ‖(1 : Matrix r r ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul (norm_evol_le_one hH s) h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hd : ‖evol H t ⊗ₖ (1 : Matrix r r ℂ) - evol H (t + δ) ⊗ₖ 1‖ ≤ |δ| * ‖H‖ := by
    have hsub : evol H t ⊗ₖ (1 : Matrix r r ℂ) - evol H (t + δ) ⊗ₖ 1 =
        (evol H t - evol H (t + δ)) ⊗ₖ (1 : Matrix r r ℂ) := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp [sub_mul]
    rw [hsub, l2_opNorm_kronecker]
    calc ‖evol H t - evol H (t + δ)‖ * ‖(1 : Matrix r r ℂ)‖ ≤ (|δ| * ‖H‖) * 1 :=
          mul_le_mul (norm_evol_sub_evol_le hH t δ) h1 (norm_nonneg _) (by positivity)
      _ = |δ| * ‖H‖ := mul_one _
  refine (rectangularTraceNorm_conj_sub_le _ _ ρ).trans ?_
  have hρ := rectangularTraceNorm_nonneg ρ
  have : (‖evol H t ⊗ₖ (1 : Matrix r r ℂ)‖ + ‖evol H (t + δ) ⊗ₖ (1 : Matrix r r ℂ)‖) *
      ‖evol H t ⊗ₖ (1 : Matrix r r ℂ) - evol H (t + δ) ⊗ₖ 1‖ ≤ 2 * (|δ| * ‖H‖) :=
    mul_le_mul (by linarith [hU t, hU (t + δ)]) hd (norm_nonneg _) zero_le_two
  exact mul_le_mul_of_nonneg_right this hρ

end TraceNorm

/-! ## Part 2: purifying a coherent error (eqs. (15.33)-(15.38)) -/

section PartialTrace

variable {α E : Type*} [Fintype α] [DecidableEq α] [Fintype E] [DecidableEq E]

/-- The partial trace over the first factor as a sum of compressions by the isometries
`|e⟩ ↦ |a, e⟩`. -/
theorem partialTraceLeft_eq_sum_compress (X : Matrix (α × E) (α × E) ℂ) :
    partialTraceLeft X =
      ∑ a, (basisRegisterInjection (a := E) a)ᴴ * X * basisRegisterInjection a := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    basisRegisterInjection, Fintype.sum_prod_type, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [apply_ite (starRingEnd ℂ), ite_mul]

theorem norm_basisRegisterInjection_le (a : α) :
    ‖basisRegisterInjection (a := E) a‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (basisRegisterInjection (a := E) a)
  rw [basisRegisterInjection_conjTranspose_mul_self] at h
  have h1 : ‖(1 : Matrix E E ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (one_mem _)
  nlinarith [norm_nonneg (basisRegisterInjection (a := E) a)]

/-- **The partial trace is bounded in operator norm**: `‖tr_A X‖ ≤ dim A ‖X‖`. -/
theorem norm_partialTraceLeft_le (X : Matrix (α × E) (α × E) ℂ) :
    ‖partialTraceLeft X‖ ≤ Fintype.card α * ‖X‖ := by
  rw [partialTraceLeft_eq_sum_compress]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ a : α, ‖(basisRegisterInjection (a := E) a)ᴴ * X *
      basisRegisterInjection a‖ ≤ ‖X‖ := fun a => by
    have hW := norm_basisRegisterInjection_le (E := E) a
    calc _ ≤ ‖(basisRegisterInjection (a := E) a)ᴴ * X‖ * ‖basisRegisterInjection (a := E) a‖ :=
          l2_opNorm_mul _ _
      _ ≤ (‖(basisRegisterInjection (a := E) a)ᴴ‖ * ‖X‖) * 1 :=
          mul_le_mul (l2_opNorm_mul _ _) hW (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖X‖) * 1 := by
          rw [l2_opNorm_conjTranspose]
          gcongr
      _ = ‖X‖ := by ring
  calc ∑ a, ‖(basisRegisterInjection (a := E) a)ᴴ * X * basisRegisterInjection a‖
      ≤ ∑ _a : α, ‖X‖ := Finset.sum_le_sum fun a _ => hterm a
    _ = Fintype.card α * ‖X‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end PartialTrace

section Pauli

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A sum over the two values of a bit. -/
theorem sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ c, f c = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The four Pauli matrices `I, X, Y, Z` of one qubit. -/
noncomputable def pauli4 : Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ := ![1, pauliX, pauliY, pauliZ]

/-- **Completeness of the Pauli basis**:
`∑_P P_{ab} conj P_{cd} = 2 [a = c] [b = d]`. -/
theorem sum_pauli4_mul_star (a b c d : ZMod 2) :
    ∑ k, pauli4 k a b * star (pauli4 k c d) = if a = c ∧ b = d then 2 else 0 := by
  have h01 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> rcases h01 c with rfl | rfl <;>
    rcases h01 d with rfl | rfl <;>
    simp [pauli4, Fin.sum_univ_four, pauliX, pauliY, pauliZ, Matrix.mul_apply, sum_zmod2,
      hne, hne.symm, h11, Complex.conj_I] <;> ring_nf

/-- The Pauli traces: `tr P = 0` for `P ≠ I`. -/
theorem trace_pauli4 {k : Fin 4} (hk : k ≠ 0) : (pauli4 k)ᴴ.trace = 0 := by
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  fin_cases k
  · exact absurd rfl hk
  all_goals simp [pauli4, trace, pauliX, pauliY, pauliZ, Matrix.mul_apply, sum_zmod2, hne,
    hne.symm, h11]

/-- The environment operator multiplying the Pauli `P` in the expansion of an operator `M` on a
qubit and its environment: `A_P = ½ tr_qubit ((P† ⊗ I) M)` (eq. (15.35)). -/
noncomputable def pauliCoeff (M : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) (k : Fin 4) :
    Matrix E E ℂ :=
  (1 / 2 : ℂ) • partialTraceLeft (((pauli4 k)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) * M)

theorem pauliCoeff_apply (M : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) (k : Fin 4) (e e' : E) :
    pauliCoeff M k e e' =
      1 / 2 * ∑ c, ∑ c', star (pauli4 k c' c) * M (c', e) (c, e') := by
  simp only [pauliCoeff, Matrix.smul_apply, partialTraceLeft_apply, Matrix.mul_apply,
    conjTranspose_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  simp [mul_ite, ite_mul]

/-- **The Pauli expansion** (eqs. (15.34), (15.35)): every operator on a qubit and its
environment is `M = I ⊗ A_I + X ⊗ A_X + Y ⊗ A_Y + Z ⊗ A_Z`. -/
theorem sum_pauli4_kronecker_pauliCoeff (M : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) :
    ∑ k, pauli4 k ⊗ₖ pauliCoeff M k = M := by
  ext ⟨a, e⟩ ⟨b, e'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, pauliCoeff_apply]
  calc ∑ k, pauli4 k a b * (1 / 2 * ∑ c, ∑ c', star (pauli4 k c' c) * M (c', e) (c, e'))
      = ∑ c, ∑ c', 1 / 2 * (∑ k, pauli4 k a b * star (pauli4 k c' c)) * M (c', e) (c, e') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ c, ∑ c', 1 / 2 * (if a = c' ∧ b = c then 2 else 0) * M (c', e) (c, e') := by
        simp_rw [sum_pauli4_mul_star]
    _ = M (a, e) (b, e') := by
        simp only [ite_and, mul_ite, ite_mul, mul_zero, zero_mul]
        rw [Finset.sum_eq_single b (fun c _ hc => by
          refine Finset.sum_eq_zero fun c' _ => ?_
          split_ifs with h1 h2 <;> first | rfl | exact absurd h2.symm hc) (by simp)]
        rw [Finset.sum_eq_single a (fun c' _ hc => by
          split_ifs with h1 <;> first | rfl | exact absurd h1.symm hc) (by simp)]
        simp only [ite_true]
        ring

omit [Fintype E] [DecidableEq E] in
theorem partialTraceLeft_sub' (X Y : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) :
    partialTraceLeft (X - Y) = partialTraceLeft X - partialTraceLeft Y := by
  ext i j
  simp [Finset.sum_sub_distrib]

/-- For `P ≠ I` the coefficient does not see the identity: `A_P(M) = A_P(M - I)`. -/
theorem pauliCoeff_sub_one {k : Fin 4} (hk : k ≠ 0) (M : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) :
    pauliCoeff M k = pauliCoeff (M - 1) k := by
  rw [pauliCoeff, pauliCoeff, Matrix.mul_sub, Matrix.mul_one, partialTraceLeft_sub',
    partialTraceLeft_kronecker, trace_pauli4 hk, zero_smul, sub_zero]

theorem pauli4_unitary (k : Fin 4) : (pauli4 k)ᴴ * pauli4 k = 1 := by
  have h01 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  have hne : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  ext a b
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> fin_cases k <;>
    simp [pauli4, pauliX, pauliY, pauliZ, Matrix.mul_apply, sum_zmod2, hne, hne.symm, h11,
      Matrix.one_apply, Complex.conj_I]

theorem norm_pauli4_kronecker_one_le (k : Fin 4) :
    ‖(pauli4 k)ᴴ ⊗ₖ (1 : Matrix E E ℂ)‖ ≤ 1 := by
  rw [l2_opNorm_kronecker, l2_opNorm_conjTranspose]
  have h1 : ‖pauli4 k‖ ≤ 1 :=
    l2_opNorm_unitary_le_one (mem_unitaryGroup_iff'.mpr (pauli4_unitary k))
  have h2 : ‖(1 : Matrix E E ℂ)‖ ≤ 1 := l2_opNorm_unitary_le_one (one_mem _)
  calc ‖pauli4 k‖ * ‖(1 : Matrix E E ℂ)‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Every Pauli coefficient is bounded by the operator: `‖A_P‖ ≤ ‖M‖`. -/
theorem norm_pauliCoeff_le (M : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) (k : Fin 4) :
    ‖pauliCoeff M k‖ ≤ ‖M‖ := by
  rw [pauliCoeff, norm_smul]
  have hpt := norm_partialTraceLeft_le (((pauli4 k)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) * M)
  rw [ZMod.card] at hpt
  have hm : ‖((pauli4 k)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) * M‖ ≤ ‖M‖ := by
    calc _ ≤ ‖(pauli4 k)ᴴ ⊗ₖ (1 : Matrix E E ℂ)‖ * ‖M‖ := norm_mul_le _ _
      _ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right (norm_pauli4_kronecker_one_le k) (norm_nonneg _)
      _ = ‖M‖ := one_mul _
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  push_cast at hpt
  linarith

/-- **Coherent errors give small nontrivial Pauli coefficients** (eq. (15.36)): if
`‖M - I‖ ≤ ε` then `‖A_P‖ ≤ ε` for `P = X, Y, Z`, so `ε_X + ε_Y + ε_Z ≤ 3 ε`; and
`‖A_I‖ ≤ 1` when `M` is a contraction (e.g. unitary). -/
theorem norm_pauliCoeff_le_of_ne {k : Fin 4} (hk : k ≠ 0)
    (M : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) : ‖pauliCoeff M k‖ ≤ ‖M - 1‖ := by
  rw [pauliCoeff_sub_one hk]
  exact norm_pauliCoeff_le _ k

theorem sum_norm_pauliCoeff_le (M : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) :
    ‖pauliCoeff M 1‖ + ‖pauliCoeff M 2‖ + ‖pauliCoeff M 3‖ ≤ 3 * ‖M - 1‖ := by
  have h1 := norm_pauliCoeff_le_of_ne (by decide : (1 : Fin 4) ≠ 0) M
  have h2 := norm_pauliCoeff_le_of_ne (by decide : (2 : Fin 4) ≠ 0) M
  have h3 := norm_pauliCoeff_le_of_ne (by decide : (3 : Fin 4) ≠ 0) M
  linarith

/-- **Eq. (15.38)**: for coherent errors `M l` at the locations `l` of a circuit, each a
contraction with `‖M l - I‖ ≤ ε`, the weight of the fault path `Ω`,
`ε_Ω = ∏_{l ∉ Ω} ε_I(l) ∏_{l ∈ Ω} (ε_X(l) + ε_Y(l) + ε_Z(l))`, is at most `(3 ε) ^ |Ω|`. -/
theorem faultPathWeight_le {L : Type*} [Fintype L] [DecidableEq L]
    (M : L → Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) (hM : ∀ l, ‖M l‖ ≤ 1) {ε : ℝ}
    (hε : ∀ l, ‖M l - 1‖ ≤ ε) (Ω : Finset L) :
    (∏ l ∈ Ωᶜ, ‖pauliCoeff (M l) 0‖) *
        ∏ l ∈ Ω, (‖pauliCoeff (M l) 1‖ + ‖pauliCoeff (M l) 2‖ + ‖pauliCoeff (M l) 3‖) ≤
      (3 * ε) ^ Ω.card := by
  have hI : ∏ l ∈ Ωᶜ, ‖pauliCoeff (M l) 0‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun l _ => norm_nonneg _)
      fun l _ => (norm_pauliCoeff_le _ 0).trans (hM l)
  have hP : ∏ l ∈ Ω, (‖pauliCoeff (M l) 1‖ + ‖pauliCoeff (M l) 2‖ + ‖pauliCoeff (M l) 3‖) ≤
      ∏ _l ∈ Ω, 3 * ε :=
    Finset.prod_le_prod₀ (fun l _ => by positivity)
      fun l _ => (sum_norm_pauliCoeff_le (M l)).trans (by linarith [hε l])
  rw [Finset.prod_const] at hP
  have h0 : 0 ≤ ∏ l ∈ Ω, (‖pauliCoeff (M l) 1‖ + ‖pauliCoeff (M l) 2‖ + ‖pauliCoeff (M l) 3‖) :=
    Finset.prod_nonneg fun l _ => by positivity
  calc _ ≤ 1 * ∏ l ∈ Ω, (‖pauliCoeff (M l) 1‖ + ‖pauliCoeff (M l) 2‖ + ‖pauliCoeff (M l) 3‖) :=
        mul_le_mul_of_nonneg_right hI h0
    _ ≤ (3 * ε) ^ Ω.card := by rw [one_mul]; exact hP

end Pauli

/-! ## Part 3: the first-order step of the interaction (eqs. (15.44), (15.45)) -/

section FirstOrder

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [NormOneClass A] in
/-- **Second-order remainder of the exponential**: `‖e^x - 1 - x‖ ≤ (‖x‖² / 2) e^{‖x‖}`, in any
complete normed algebra. -/
theorem norm_exp_sub_one_sub_le (x : A) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 / 2 * Real.exp ‖x‖ := by
  have hx := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖
  rw [← Real.exp_eq_exp_ℝ] at hr
  have hx2 := (hasSum_nat_add_iff' 2).mpr hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_smul] at hx2
  have hr2 := hr.mul_left (‖x‖ ^ 2 / 2)
  rw [show NormedSpace.exp x - 1 - x = NormedSpace.exp x - (1 + x) by abel]
  refine hx2.norm_le_of_bounded hr2 fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, smul_eq_mul]
  have hfac : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    have : 2 * k.factorial ≤ (k + 2).factorial := by
      have h2 : 2 ≤ (k + 2) * (k + 1) := by nlinarith
      calc 2 * k.factorial ≤ ((k + 2) * (k + 1)) * k.factorial := Nat.mul_le_mul_right _ h2
        _ = (k + 2).factorial := by rw [Nat.factorial_succ, Nat.factorial_succ]; ring
    exact_mod_cast this
  have hkpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := norm_pow_le' x (by omega)
  have hxn := norm_nonneg x
  calc ((k + 2).factorial : ℝ)⁻¹ * ‖x ^ (k + 2)‖
      ≤ ((k + 2).factorial : ℝ)⁻¹ * ‖x‖ ^ (k + 2) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (2 * (k.factorial : ℝ))⁻¹ * ‖x‖ ^ (k + 2) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hfac) (by positivity)
    _ = ‖x‖ ^ 2 / 2 * ((k.factorial : ℝ)⁻¹ * ‖x‖ ^ k) := by
        rw [mul_inv, pow_add]; ring

/-- The norm of an exponential: `‖e^x‖ ≤ e^{‖x‖}`. -/
theorem norm_exp_le' (x : A) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have h := FaultPathExpansion.norm_exp_sub_one_le x
  calc ‖NormedSpace.exp x‖ = ‖(NormedSpace.exp x - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖NormedSpace.exp x - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
    _ ≤ Real.exp ‖x‖ := by rw [norm_one]; linarith

omit [NormOneClass A] in
/-- **Eq. (15.44)**: one fine time step `Δ` of an interaction Hamiltonian `H` with `‖H‖ ≤ η` is
`e^{-i Δ H} = I - i Δ H + R` with `‖R‖ ≤ ((Δ η)² / 2) e^{Δ η} = O(Δ²)`. -/
theorem norm_exp_sub_firstOrder_le (H : A) {Δ η : ℝ} (hΔ : 0 ≤ Δ) (hH : ‖H‖ ≤ η) :
    ‖NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • H) - (1 - ((Δ : ℂ) * Complex.I) • H)‖ ≤
      (Δ * η) ^ 2 / 2 * Real.exp (Δ * η) := by
  have hn : ‖(-(Δ : ℂ) * Complex.I) • H‖ = Δ * ‖H‖ := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hΔ]
  have hrw : NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • H) - (1 - ((Δ : ℂ) * Complex.I) • H) =
      NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • H) - 1 - (-(Δ : ℂ) * Complex.I) • H := by
    rw [neg_mul, neg_smul]; abel
  rw [hrw]
  refine (norm_exp_sub_one_sub_le _).trans ?_
  rw [hn]
  have h1 : Δ * ‖H‖ ≤ Δ * η := mul_le_mul_of_nonneg_left hH hΔ
  have h0 : 0 ≤ Δ * ‖H‖ := mul_nonneg hΔ (norm_nonneg _)
  gcongr

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- **Telescoping products**: if all factors have norm at most `M`, then
`‖∏ f - ∏ g‖ ≤ (∑ ‖f j - g j‖) M ^ (N - 1)`. -/
theorem norm_prod_ofFn_sub_le : ∀ {N : ℕ} (f g : Fin N → A) {M : ℝ}, 0 ≤ M →
    (∀ j, ‖f j‖ ≤ M) → (∀ j, ‖g j‖ ≤ M) →
    ‖(List.ofFn f).prod - (List.ofFn g).prod‖ ≤ (∑ j, ‖f j - g j‖) * M ^ (N - 1)
  | 0, f, g, M, _, _, _ => by simp
  | N + 1, f, g, M, hM, hf, hg => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ]
    have ih := norm_prod_ofFn_sub_le (fun i => f i.succ) (fun i => g i.succ) hM
      (fun i => hf _) (fun i => hg _)
    have hQ : ‖(List.ofFn fun i => g i.succ).prod‖ ≤ M ^ N := by
      refine (List.norm_prod_le _).trans ?_
      rw [List.map_ofFn, List.prod_ofFn]
      calc ∏ i : Fin N, ‖g i.succ‖ ≤ ∏ _i : Fin N, M :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hg _
        _ = M ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsplit : f 0 * (List.ofFn fun i => f i.succ).prod -
        g 0 * (List.ofFn fun i => g i.succ).prod =
        f 0 * ((List.ofFn fun i => f i.succ).prod - (List.ofFn fun i => g i.succ).prod) +
          (f 0 - g 0) * (List.ofFn fun i => g i.succ).prod := by
      noncomm_ring
    rw [hsplit]
    have hS : 0 ≤ ∑ i : Fin N, ‖f i.succ - g i.succ‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have h1 : ‖f 0 * ((List.ofFn fun i => f i.succ).prod - (List.ofFn fun i => g i.succ).prod)‖
        ≤ (∑ i : Fin N, ‖f i.succ - g i.succ‖) * M ^ N := by
      refine (norm_mul_le _ _).trans ?_
      rcases N with _ | N
      · simp
      · calc ‖f 0‖ * ‖(List.ofFn fun i => f i.succ).prod - (List.ofFn fun i => g i.succ).prod‖
            ≤ M * ((∑ i : Fin (N + 1), ‖f i.succ - g i.succ‖) * M ^ N) :=
              mul_le_mul (hf 0) ih (norm_nonneg _) hM
          _ = (∑ i : Fin (N + 1), ‖f i.succ - g i.succ‖) * M ^ (N + 1) := by ring
    have h2 : ‖(f 0 - g 0) * (List.ofFn fun i => g i.succ).prod‖ ≤ ‖f 0 - g 0‖ * M ^ N :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (∑ i : Fin N, ‖f i.succ - g i.succ‖) * M ^ N + ‖f 0 - g 0‖ * M ^ N := add_le_add h1 h2
      _ = (‖f 0 - g 0‖ + ∑ i : Fin N, ‖f i.succ - g i.succ‖) * M ^ (N + 1 - 1) := by
          rw [Nat.add_sub_cancel]; ring

/-- **Eq. (15.45): replacing each interaction step by its first-order part.** Let the evolution
over `N` fine steps of length `Δ` interleave contractions `G j` (the system and bath evolutions
`e^{-i H_S Δ} e^{-i H_B Δ}`) with interaction steps `e^{-i Δ H j}`, `‖H j‖ ≤ η`. Replacing every
interaction step by `I - i Δ H j` changes the product by at most
`N ((Δ η)² / 2) e^{N Δ η}`. -/
theorem norm_prod_exp_sub_prod_firstOrder_le {N : ℕ} (G H : Fin N → A) (hG : ∀ j, ‖G j‖ ≤ 1)
    {Δ η : ℝ} (hΔ : 0 ≤ Δ) (hH : ∀ j, ‖H j‖ ≤ η) :
    ‖(List.ofFn fun j => G j * NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • H j)).prod -
        (List.ofFn fun j => G j * (1 - ((Δ : ℂ) * Complex.I) • H j)).prod‖ ≤
      N * ((Δ * η) ^ 2 / 2) * Real.exp (N * (Δ * η)) := by
  have hnorm : ∀ (c : ℂ) j, ‖c‖ = Δ → ‖c • H j‖ ≤ Δ * η := fun c j hc => by
    rw [norm_smul, hc]; exact mul_le_mul_of_nonneg_left (hH j) hΔ
  have hc1 : ‖(-(Δ : ℂ) * Complex.I)‖ = Δ := by
    rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hΔ]
  have hc2 : ‖((Δ : ℂ) * Complex.I)‖ = Δ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hΔ]
  have hM : 0 ≤ Real.exp (Δ * η) := (Real.exp_pos _).le
  have hf : ∀ j, ‖G j * NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • H j)‖ ≤ Real.exp (Δ * η) :=
    fun j => by
      refine (norm_mul_le _ _).trans ?_
      calc ‖G j‖ * ‖NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • H j)‖
          ≤ 1 * Real.exp (Δ * η) := mul_le_mul (hG j) ((norm_exp_le' _).trans
            (Real.exp_le_exp.mpr (hnorm _ j hc1))) (norm_nonneg _) zero_le_one
        _ = Real.exp (Δ * η) := one_mul _
  have hg : ∀ j, ‖G j * (1 - ((Δ : ℂ) * Complex.I) • H j)‖ ≤ Real.exp (Δ * η) := fun j => by
    refine (norm_mul_le _ _).trans ?_
    have h1 : ‖1 - ((Δ : ℂ) * Complex.I) • H j‖ ≤ 1 + Δ * η :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hnorm _ j hc2])
    calc ‖G j‖ * ‖1 - ((Δ : ℂ) * Complex.I) • H j‖ ≤ 1 * (1 + Δ * η) :=
          mul_le_mul (hG j) h1 (norm_nonneg _) zero_le_one
      _ ≤ Real.exp (Δ * η) := by rw [one_mul, add_comm]; exact Real.add_one_le_exp _
  refine (norm_prod_ofFn_sub_le _ _ hM hf hg).trans ?_
  have hterm : ∀ j : Fin N, ‖G j * NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • H j) -
      G j * (1 - ((Δ : ℂ) * Complex.I) • H j)‖ ≤ (Δ * η) ^ 2 / 2 * Real.exp (Δ * η) := fun j => by
    rw [← mul_sub]
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ 1 * ((Δ * η) ^ 2 / 2 * Real.exp (Δ * η)) :=
          mul_le_mul (hG j) (norm_exp_sub_firstOrder_le _ hΔ (hH j)) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hsum : ∑ j : Fin N, ‖G j * NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • H j) -
      G j * (1 - ((Δ : ℂ) * Complex.I) • H j)‖ ≤ N * ((Δ * η) ^ 2 / 2 * Real.exp (Δ * η)) := by
    calc _ ≤ ∑ _j : Fin N, (Δ * η) ^ 2 / 2 * Real.exp (Δ * η) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hpow : Real.exp (Δ * η) * Real.exp (Δ * η) ^ (N - 1) = Real.exp (N * (Δ * η)) := by
    rw [← pow_succ', ← Real.exp_natCast_mul, Nat.sub_add_cancel hN]
  calc (∑ j : Fin N, _) * Real.exp (Δ * η) ^ (N - 1)
      ≤ N * ((Δ * η) ^ 2 / 2 * Real.exp (Δ * η)) * Real.exp (Δ * η) ^ (N - 1) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = N * ((Δ * η) ^ 2 / 2) * (Real.exp (Δ * η) * Real.exp (Δ * η) ^ (N - 1)) := by ring
    _ = N * ((Δ * η) ^ 2 / 2) * Real.exp (N * (Δ * η)) := by rw [hpow]

/-- **The continuum limit of eq. (15.45)**: with `N` fine steps of length `Δ = T / N` over a fixed
total time `T`, the product with exact interaction steps and the product with first-order steps
have the same limit as `N → ∞`: their difference is at most `(T² η² / (2 N)) e^{T η}`. -/
theorem tendsto_prod_exp_sub_prod_firstOrder (G H : ∀ N : ℕ, Fin N → A)
    (hG : ∀ N j, ‖G N j‖ ≤ 1) {T η : ℝ} (hT : 0 ≤ T) (hH : ∀ N j, ‖H N j‖ ≤ η) :
    Filter.Tendsto (fun N : ℕ =>
      ‖(List.ofFn fun j =>
          G N j * NormedSpace.exp ((-((T / N : ℝ) : ℂ) * Complex.I) • H N j)).prod -
        (List.ofFn fun j => G N j * (1 - (((T / N : ℝ) : ℂ) * Complex.I) • H N j)).prod‖)
      Filter.atTop (nhds 0) := by
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ‖(List.ofFn fun j =>
          G N j * NormedSpace.exp ((-((T / N : ℝ) : ℂ) * Complex.I) • H N j)).prod -
        (List.ofFn fun j => G N j * (1 - (((T / N : ℝ) : ℂ) * Complex.I) • H N j)).prod‖ ≤
        T ^ 2 * η ^ 2 / 2 * Real.exp (T * η) * (1 / N) := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    refine (norm_prod_exp_sub_prod_firstOrder_le (G N) (H N) (hG N) (by positivity)
      (hH N)).trans (le_of_eq ?_)
    field_simp
  have hlim : Filter.Tendsto (fun N : ℕ => T ^ 2 * η ^ 2 / 2 * Real.exp (T * η) * (1 / (N : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat.const_mul
      (T ^ 2 * η ^ 2 / 2 * Real.exp (T * η))
    rwa [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun N => norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN using hbound N hN

end FirstOrder

/-! ## Part 4: the polylogarithmic overhead of Theorem 15.5 -/

section Overhead

open NonMarkovianThreshold

/-- `(1 + y) ^ T - 1 ≤ e T y` when `0 ≤ T y ≤ 1`: the step from eq. (15.101) to eq. (15.102). -/
theorem one_add_pow_sub_one_le {y : ℝ} (hy : 0 ≤ y) {T : ℕ} (hTy : T * y ≤ 1) :
    (1 + y) ^ T - 1 ≤ Real.exp 1 * (T * y) := by
  have h1 : (1 + y) ^ T ≤ Real.exp (T * y) := by
    calc (1 + y) ^ T ≤ Real.exp y ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) T
      _ = Real.exp (T * y) := (Real.exp_natCast_mul T y).symm
  have h2 := FaultPathExpansion.exp_sub_one_le_mul_exp (y := T * y)
  have h3 : Real.exp (T * y) ≤ Real.exp 1 := Real.exp_le_exp.mpr hTy
  have hTy0 : 0 ≤ T * y := mul_nonneg (Nat.cast_nonneg T) hy
  nlinarith

/-- **The polylogarithmic overhead of Theorem 15.5.** Below the threshold, `0 < p₀ < p_T`, for a
circuit of `T` locations and a target accuracy `0 < ε ≤ 1`, there is a level `l` of
concatenation at which the bound `(1 + p_l) ^ T - 1` on the bad part of the evolution
(eqs. (15.97)-(15.102)) is at most `ε`, while the size of the simulation grows by a factor
`A ^ l ≤ A · (log (e p_T T / ε) / log (p_T / p₀)) ^ {log_{t+1} A}`: polylogarithmic in `T / ε`. -/
theorem exists_level_polylog {A t : ℕ} (ht : t ≠ 0) (hA : t + 1 ≤ A) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hlt : p₀ < nmThreshold A t) {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ l : ℕ, (1 + levelRate A t p₀ l) ^ T - 1 ≤ ε ∧
      (A : ℝ) ^ l ≤ A * max 1 (Real.log (Real.exp 1 * nmThreshold A t * T / ε) /
        Real.log (nmThreshold A t / p₀)) ^ Real.logb (t + 1) A := by
  set pT := nmThreshold A t with hpT
  have hpT0 : 0 < pT := nmThreshold_pos hA
  set θ := p₀ / pT with hθ
  have hθ0 : 0 < θ := div_pos hp₀ hpT0
  have hθ1 : θ < 1 := (div_lt_one hpT0).mpr hlt
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set δ := ε / (Real.exp 1 * T) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  set x := max 1 (Real.log (Real.exp 1 * pT * T / ε) / Real.log (pT / p₀)) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hb : (1 : ℝ) < t + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    linarith
  set l := ⌈Real.logb (t + 1) x⌉₊ with hl
  refine ⟨l, ?_, ?_⟩
  · -- the level rate is at most `δ`
    have hratio : Real.log (δ / pT) / Real.log θ =
        Real.log (Real.exp 1 * pT * T / ε) / Real.log (pT / p₀) := by
      have e1 : Real.log (δ / pT) = -Real.log (Real.exp 1 * pT * T / ε) := by
        rw [← Real.log_inv]
        congr 1
        rw [hδ]
        field_simp
      have e2 : Real.log θ = -Real.log (pT / p₀) := by
        rw [← Real.log_inv, hθ, inv_div]
      rw [e1, e2, neg_div_neg_eq]
    have hpow : x ≤ ((t + 1 : ℕ) : ℝ) ^ l := by
      have h1 : x = (t + 1 : ℝ) ^ Real.logb (t + 1) x := (Real.rpow_logb (by linarith)
        hb.ne' (by linarith)).symm
      calc x = (t + 1 : ℝ) ^ Real.logb (t + 1) x := h1
        _ ≤ (t + 1 : ℝ) ^ (l : ℝ) := Real.rpow_le_rpow_of_exponent_le hb.le (Nat.le_ceil _)
        _ = ((t + 1 : ℕ) : ℝ) ^ l := by rw [Real.rpow_natCast]; push_cast; rfl
    have hexp : Real.log (δ / pT) / Real.log θ ≤ (((t + 1) ^ l : ℕ) : ℝ) := by
      rw [hratio]
      push_cast at hpow ⊢
      exact (le_max_right _ _).trans hpow
    have hθpow := pow_le_of_log_div_log_le hθ0 hθ1 (div_pos hδ0 hpT0) hexp
    have hrate : levelRate A t p₀ l ≤ δ := by
      change pT * θ ^ ((t + 1) ^ l) ≤ δ
      calc pT * θ ^ ((t + 1) ^ l) ≤ pT * (δ / pT) := mul_le_mul_of_nonneg_left hθpow hpT0.le
        _ = δ := mul_div_cancel₀ _ hpT0.ne'
    have hrate0 : 0 ≤ levelRate A t p₀ l := by
      change 0 ≤ pT * θ ^ ((t + 1) ^ l)
      positivity
    have hTδ : (T : ℝ) * δ = ε / Real.exp 1 := by
      rw [hδ]; field_simp
    have hTy : (T : ℝ) * levelRate A t p₀ l ≤ 1 := by
      calc (T : ℝ) * levelRate A t p₀ l ≤ T * δ := mul_le_mul_of_nonneg_left hrate (by positivity)
        _ = ε / Real.exp 1 := hTδ
        _ ≤ 1 := by
          rw [div_le_one (Real.exp_pos 1)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (1 + levelRate A t p₀ l) ^ T - 1 ≤ Real.exp 1 * (T * levelRate A t p₀ l) :=
          one_add_pow_sub_one_le hrate0 hTy
      _ ≤ Real.exp 1 * (T * δ) := by gcongr
      _ = ε := by rw [hTδ]; field_simp
  · -- the overhead
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast (by omega : 1 ≤ A)
    have h := pow_natCeil_logb_le hb hA1 hx1
    rw [hl]
    exact_mod_cast h

/-- **Theorem 15.5 with its overhead.** If at every level `l` of concatenation the fault-path
weights `W l` of the simulation of a circuit of `T` locations are locally bounded with the level
rate `p_l` (Lemma 15.7), and the physical rate is below the threshold, then for every
`0 < ε ≤ 1` some level achieves `‖∑_{Ω ≠ ∅} W_Ω‖ ≤ ε` at a polylogarithmic overhead. -/
theorem exists_level_norm_bad_le_polylog {E : Type*} [SeminormedAddCommGroup E] {T : ℕ}
    (hT : 1 ≤ T) {A t : ℕ} (ht : t ≠ 0) (hA : t + 1 ≤ A) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (hlt : p₀ < nmThreshold A t) (W : ℕ → Finset (Fin T) → E)
    (hW : ∀ l, IsLocallyBounded (W l) fun _ => levelRate A t p₀ l) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ l, ‖∑ Ω with Ω.Nonempty, W l Ω‖ ≤ ε ∧
      (A : ℝ) ^ l ≤ A * max 1 (Real.log (Real.exp 1 * nmThreshold A t * T / ε) /
        Real.log (nmThreshold A t / p₀)) ^ Real.logb (t + 1) A := by
  obtain ⟨l, hl, hov⟩ := exists_level_polylog ht hA hp₀ hlt hT hε hε1
  refine ⟨l, (norm_sum_nonempty_le (hW l)).trans ?_, hov⟩
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact hl

end Overhead

end NonMarkovianOverhead
