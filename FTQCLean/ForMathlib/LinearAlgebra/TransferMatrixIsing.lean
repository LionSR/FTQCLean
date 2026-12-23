/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Transfer matrices and the one-dimensional Ising chain

* `TransferMatrix.pow_apply_eq_sum` : `(T^n)_{ab}` is the sum of path weights
  `∏ₖ T_{x_k x_{k+1}}` over paths `x : Fin (n+1) → α` from `a` to `b`.
* `TransferMatrix.trace_pow_eq_sum` : `tr (T^{n+1}) = ∑_{σ : Fin (n+1) → α} ∏ₖ T_{σₖ σ_{k+1}}`
  (periodic boundary conditions).
* `TransferMatrix.trace_pow_two_by_two` : for a matrix indexed by `Bool`, if `λ₁ + λ₂ = tr T`
  and `λ₁ λ₂ = det T` then `tr (T^n) = λ₁^n + λ₂^n`.
* `Ising1D.partition_eq` : the periodic chain of `N = n+1` spins with coupling `J` and field `h`
  has `Z_N = λ₊^N + λ₋^N`, `λ± = e^J cosh h ± √(e^{2J} sinh² h + e^{-2J})` (Kramers–Wannier).
* `Ising1D.tendsto_free_energy` : `(1/N) log Z_N → log λ₊`.
-/

open Finset Matrix Real Filter Topology

namespace TransferMatrix

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

/-- The weight `∏ₖ T_{x_k x_{k+1}}` of a path `x_0, …, x_n`. -/
def pathWeight (T : Matrix α α R) {n : ℕ} (x : Fin (n + 1) → α) : R :=
  ∏ k : Fin n, T (x k.castSucc) (x k.succ)

omit [Fintype α] [DecidableEq α] in
lemma pathWeight_cons (T : Matrix α α R) {n : ℕ} (a : α) (y : Fin (n + 1) → α) :
    pathWeight T (Fin.cons a y : Fin (n + 2) → α) = T a (y 0) * pathWeight T y := by
  simp only [pathWeight, Fin.prod_univ_succ]
  congr 1

/-- Matrix powers are sums over paths. -/
theorem pow_apply_eq_sum (T : Matrix α α R) (n : ℕ) (a b : α) :
    (T ^ n) a b = ∑ x : Fin (n + 1) → α,
      if x 0 = a ∧ x (Fin.last n) = b then pathWeight T x else 0 := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    by_cases hab : a = b
    · subst hab; simp [pathWeight, Fin.last]
    · simp only [hab, ite_false]
      symm
      simp only [pathWeight, Fin.last, Equiv.funUnique_symm_apply]
      simp only [Fin.isValue, univ_eq_empty, prod_empty, sum_boole]
      rw [Finset.filter_eq_empty_iff.mpr fun x _ h => hab (h.1.symm.trans h.2), card_empty,
        Nat.cast_zero]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [ih, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [← (Fin.consEquiv fun _ : Fin (n + 2) => α).sum_comp,
      Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have hl : ∀ a₀, (Fin.cons a₀ y : Fin (n + 2) → α) (Fin.last (n + 1)) = y (Fin.last n) :=
      fun a₀ => by rw [← Fin.succ_last, Fin.cons_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, pathWeight_cons, hl, ite_and,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, mem_univ, ite_true]

omit [Fintype α] [DecidableEq α] in
lemma snoc_succ {n : ℕ} (σ : Fin (n + 1) → α) (k : Fin (n + 1)) :
    (Fin.snoc σ (σ 0) : Fin (n + 2) → α) k.succ = σ (k + 1) := by
  induction k using Fin.lastCases with
  | last => rw [Fin.succ_last, Fin.snoc_last, Fin.last_add_one]
  | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ]

/-- **Transfer-matrix identity** (periodic boundary conditions). -/
theorem trace_pow_eq_sum (T : Matrix α α R) (n : ℕ) :
    trace (T ^ (n + 1)) = ∑ σ : Fin (n + 1) → α, ∏ k, T (σ k) (σ (k + 1)) := by
  simp only [trace, Matrix.diag, pow_apply_eq_sum]
  rw [sum_comm]
  rw [← (Fin.snocEquiv fun _ : Fin (n + 2) => α).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last]
  have h0 : ∀ l : α, (Fin.snoc σ l : Fin (n + 2) → α) 0 = σ 0 := fun l => by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [h0]
  rw [Finset.sum_eq_single (σ 0)]
  · rw [Finset.sum_eq_single (σ 0)]
    · simp only [and_self, ite_true, pathWeight, Fin.snoc_castSucc, snoc_succ]
    · intro c _ hc; simp [Ne.symm hc]
    · simp
  · intro l _ hl
    refine sum_eq_zero fun c _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (h2.trans h1.symm) hl
  · simp

end TransferMatrix

namespace TransferMatrix

variable {R : Type*} [CommRing R]

/-- Cayley–Hamilton for a `2 × 2` matrix indexed by `Bool`. -/
lemma sq_eq (T : Matrix Bool Bool R) :
    T ^ 2 = trace T • T - (T false false * T true true - T false true * T true false) • 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [sq, Matrix.mul_apply, trace] <;> ring

lemma trace_pow_add_two (T : Matrix Bool Bool R) (n : ℕ) :
    trace (T ^ (n + 2)) = trace T * trace (T ^ (n + 1)) -
      (T false false * T true true - T false true * T true false) * trace (T ^ n) := by
  rw [pow_add, sq_eq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, trace_sub, trace_smul,
    trace_smul, ← pow_succ, smul_eq_mul, smul_eq_mul]

/-- `tr (T^n) = λ₁^n + λ₂^n` for a `2 × 2` matrix with eigenvalues `λ₁, λ₂`. -/
theorem trace_pow_two_by_two (T : Matrix Bool Bool R) {l₁ l₂ : R}
    (hs : l₁ + l₂ = trace T)
    (hp : l₁ * l₂ = T false false * T true true - T false true * T true false) (n : ℕ) :
    trace (T ^ n) = l₁ ^ n + l₂ ^ n := by
  have key : ∀ n, trace (T ^ n) = l₁ ^ n + l₂ ^ n ∧
      trace (T ^ (n + 1)) = l₁ ^ (n + 1) + l₂ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [trace]; norm_num
      · simpa using hs.symm
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [trace_pow_add_two, ih.1, ih.2, ← hs, ← hp]
      ring
  exact (key n).1

end TransferMatrix

namespace Ising1D

/-- The `±1` value of a Boolean spin. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The transfer matrix `T_{ss'} = exp (J s s' + h (s + s') / 2)`. -/
noncomputable def T (J h : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun s s' => exp (J * sgn s * sgn s' + h * (sgn s + sgn s') / 2)

/-- Partition function of the periodic chain of `n + 1` spins. -/
noncomputable def Z (J h : ℝ) (n : ℕ) : ℝ :=
  ∑ σ : Fin (n + 1) → Bool, exp (∑ k, (J * sgn (σ k) * sgn (σ (k + 1)) + h * sgn (σ k)))

theorem Z_eq_trace (J h : ℝ) (n : ℕ) : Z J h n = trace (T J h ^ (n + 1)) := by
  rw [TransferMatrix.trace_pow_eq_sum, Z]
  refine sum_congr rfl fun σ _ => ?_
  simp only [T, of_apply, ← exp_sum]
  congr 1
  have hshift : ∑ k : Fin (n + 1), sgn (σ (k + 1)) = ∑ k, sgn (σ k) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun k => rfl
  have e1 : ∑ k : Fin (n + 1), (J * sgn (σ k) * sgn (σ (k + 1)) + h * sgn (σ k)) =
      ∑ k, J * sgn (σ k) * sgn (σ (k + 1)) + h * ∑ k, sgn (σ k) := by
    rw [sum_add_distrib, mul_sum]
  have e2 : ∑ k : Fin (n + 1), (J * sgn (σ k) * sgn (σ (k + 1)) +
      h * (sgn (σ k) + sgn (σ (k + 1))) / 2) =
      ∑ k, J * sgn (σ k) * sgn (σ (k + 1)) +
        h / 2 * (∑ k, sgn (σ k) + ∑ k, sgn (σ (k + 1))) := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e1, e2, hshift]
  ring

/-- `t = e^J cosh h`. -/
noncomputable def t (J h : ℝ) : ℝ := exp J * cosh h

/-- `r = √(e^{2J} sinh² h + e^{-2J})`. -/
noncomputable def r (J h : ℝ) : ℝ := √(exp (2 * J) * sinh h ^ 2 + exp (-(2 * J)))

/-- Largest eigenvalue. -/
noncomputable def lplus (J h : ℝ) : ℝ := t J h + r J h

/-- Smallest eigenvalue. -/
noncomputable def lminus (J h : ℝ) : ℝ := t J h - r J h

lemma r_sq (J h : ℝ) : r J h ^ 2 = exp (2 * J) * sinh h ^ 2 + exp (-(2 * J)) :=
  sq_sqrt (by positivity)

lemma r_pos (J h : ℝ) : 0 < r J h := sqrt_pos.mpr (by positivity)

lemma t_pos (J h : ℝ) : 0 < t J h := mul_pos (exp_pos J) (cosh_pos h)

lemma entries (J h : ℝ) :
    T J h false false = exp (J + h) ∧ T J h true true = exp (J - h) ∧
      T J h false true = exp (-J) ∧ T J h true false = exp (-J) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [T, of_apply, sgn]; norm_num
  · simp only [T, of_apply, sgn]; norm_num; ring_nf
  · simp only [T, of_apply, sgn]; norm_num
  · simp only [T, of_apply, sgn]; norm_num

/-- **Exact solution of the periodic Ising chain.** -/
theorem partition_eq (J h : ℝ) (n : ℕ) :
    Z J h n = lplus J h ^ (n + 1) + lminus J h ^ (n + 1) := by
  rw [Z_eq_trace]
  obtain ⟨h1, h2, h3, h4⟩ := entries J h
  refine TransferMatrix.trace_pow_two_by_two _ ?_ ?_ _
  · simp only [trace, Matrix.diag, Fintype.sum_bool, h1, h2, lplus, lminus, t, cosh_eq]
    rw [exp_add, exp_sub, exp_neg]
    field_simp
    ring
  · rw [h1, h2, h3, h4, lplus, lminus]
    have : (t J h + r J h) * (t J h - r J h) = t J h ^ 2 - r J h ^ 2 := by ring
    rw [this, r_sq, t, mul_pow, ← exp_add, ← exp_add]
    have hc := cosh_sq_sub_sinh_sq h
    have : exp J ^ 2 = exp (2 * J) := by rw [← exp_natCast_mul]; norm_num
    rw [this]
    have e : J + h + (J - h) = 2 * J := by ring
    rw [e, show -J + -J = -(2 * J) by ring]
    linear_combination exp (2 * J) * hc

lemma lplus_pos (J h : ℝ) : 0 < lplus J h := add_pos (t_pos J h) (r_pos J h)

lemma abs_lminus_lt (J h : ℝ) : |lminus J h| < lplus J h := by
  rw [abs_lt, lminus, lplus]
  constructor <;> linarith [t_pos J h, r_pos J h]

/-- **Free energy**: `(1/N) log Z_N → log λ₊`. -/
theorem tendsto_free_energy (J h : ℝ) :
    Tendsto (fun n : ℕ => log (Z J h n) / (n + 1)) atTop (𝓝 (log (lplus J h))) := by
  set q := lminus J h / lplus J h
  have hlp := lplus_pos J h
  have hq : |q| < 1 := by
    rw [abs_div, abs_of_pos hlp, div_lt_one hlp]; exact abs_lminus_lt J h
  have hZ : ∀ n : ℕ, log (Z J h n) / (n + 1) =
      log (lplus J h) + log (1 + q ^ (n + 1)) / (n + 1) := by
    intro n
    have h1 : 0 < 1 + q ^ (n + 1) := by
      have := neg_abs_le (q ^ (n + 1))
      have : |q ^ (n + 1)| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by omega)
      linarith
    have : Z J h n = lplus J h ^ (n + 1) * (1 + q ^ (n + 1)) := by
      rw [partition_eq, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_pos hlp _).ne']
    rw [this, log_mul (pow_pos hlp _).ne' h1.ne', log_pow, add_div]
    congr 1
    field_simp
    push_cast; ring
  simp only [hZ]
  conv => rhs; rw [← add_zero (log (lplus J h))]
  refine tendsto_const_nhds.add ?_
  have hq0 : Tendsto (fun n : ℕ => q ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun n : ℕ => log (1 + q ^ (n + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 + q ^ (n + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hq0
    simpa [Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp h1
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [div_eq_mul_inv] using hlog.mul hinv

end Ising1D
