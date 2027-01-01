/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.Dilation.KrausFamilyTraceNorm
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Algebra.Kronecker.PiKronecker
import FTQCLean.Quantum.Register.Basic

/-!
# Error accumulation when ideal ancillas are replaced by noisy ones

Bravyi and Kitaev (quant-ph/0403025v2, Section "Error analysis", `final.tex` lines 639–735)
replace the ideal magic states consumed by the simulation circuits with nearly ideal ones and
use that "in the worst case the error probability accumulates linearly in the number of
gates" (footnote to eq. `e(L)`): if each of `N` ancillas is replaced by a state within trace
distance `ε`, the output of the circuit moves by at most `N ε`. They also estimate the abort
probability `p_a ~ 1 - (1 - e^{-αK})^L ~ L e^{-αK}`.

This file proves both statements for an arbitrary circuit. The circuit is any trace-preserving
finite Kraus family `K` acting on a data register `D` and `N` ancilla registers `ι k`,
`k : ν`; its input is `ρ ⊗ σ_1 ⊗ ⋯ ⊗ σ_N`. Measurements with classical feed-forward and
Clifford gates, as in the source, are such a family (Stinespring), so the bound applies to the
circuits of the source by instantiating `K`.

## Main statements

* `rectangularTraceNorm_piKronecker_sub_le`: the hybrid argument
  `‖⊗σ_k − ⊗τ_k‖₁ ≤ ∑_k ‖σ_k − τ_k‖₁` for factors of trace norm at most one.
* `rectangularTraceNorm_map_kronecker_piKronecker_sub_le`: the output of a trace-preserving
  circuit moves by at most `‖ρ‖₁ ∑_k ‖σ_k − τ_k‖₁`.
* `rectangularTraceNorm_map_kronecker_piKronecker_sub_le_card_mul`: with every ancilla within
  `ε` and `‖ρ‖₁ ≤ 1`, the output moves by at most `N ε`.
* `one_sub_one_sub_pow_le`: the abort estimate `1 − (1 − q)^L ≤ L q` for `q ≤ 1`.
-/

open Matrix
open scoped Kronecker

namespace NoisyAncilla

variable {ν : Type} [Fintype ν] [DecidableEq ν] {ι : ν → Type} [∀ k, Fintype (ι k)]
  [∀ k, DecidableEq (ι k)]

/-- The hybrid of two families of ancilla matrices: `σ k` on `S`, `τ k` elsewhere
(Bravyi–Kitaev, quant-ph/0403025v2, Section "Error analysis"). -/
def hybrid (S : Finset ν) (σ τ : (k : ν) → Matrix (ι k) (ι k) ℂ) :
    (k : ν) → Matrix (ι k) (ι k) ℂ :=
  fun k => if k ∈ S then σ k else τ k

/-- A Kronecker product with one factor `D` and the others of trace norm at most one has trace
norm at most `‖D‖₁`. -/
theorem rectangularTraceNorm_piKronecker_update_le (K : (k : ν) → Matrix (ι k) (ι k) ℂ)
    (hK : ∀ k, rectangularTraceNorm (K k) ≤ 1) (a : ν) (D : Matrix (ι a) (ι a) ℂ) :
    rectangularTraceNorm (piKronecker (Function.update K a D)) ≤ rectangularTraceNorm D := by
  rw [rectangularTraceNorm_piKronecker]
  have h := Finset.prod_update_of_mem (Finset.mem_univ a)
    (fun k => rectangularTraceNorm (K k)) (rectangularTraceNorm D)
  have hfun : (fun k => rectangularTraceNorm (Function.update K a D k)) =
      Function.update (fun k => rectangularTraceNorm (K k)) a (rectangularTraceNorm D) := by
    funext k
    by_cases hk : k = a
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [hfun, h]
  calc rectangularTraceNorm D * ∏ x ∈ Finset.univ \ {a}, rectangularTraceNorm (K x)
      ≤ rectangularTraceNorm D * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (rectangularTraceNorm_nonneg D)
        exact Finset.prod_le_one₀ (fun k _ => rectangularTraceNorm_nonneg _) (fun k _ => hK k)
    _ = rectangularTraceNorm D := mul_one _

/-- **The hybrid argument** (Bravyi–Kitaev, quant-ph/0403025v2, footnote to eq. `e(L)`):
for matrices of trace norm at most one, `‖⊗_k σ_k − ⊗_k τ_k‖₁ ≤ ∑_k ‖σ_k − τ_k‖₁`. -/
theorem rectangularTraceNorm_piKronecker_sub_le (σ τ : (k : ν) → Matrix (ι k) (ι k) ℂ)
    (hσ : ∀ k, rectangularTraceNorm (σ k) ≤ 1) (hτ : ∀ k, rectangularTraceNorm (τ k) ≤ 1) :
    rectangularTraceNorm (piKronecker σ - piKronecker τ) ≤
      ∑ k, rectangularTraceNorm (σ k - τ k) := by
  have hH : ∀ S : Finset ν, rectangularTraceNorm (piKronecker (hybrid S σ τ) - piKronecker τ) ≤
      ∑ k ∈ S, rectangularTraceNorm (σ k - τ k) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : hybrid ∅ σ τ = τ := by funext k; simp [hybrid]
      simp [h0, rectangularTraceNorm_zero]
    | insert a S ha ih =>
      have hb : ∀ k, rectangularTraceNorm (hybrid S σ τ k) ≤ 1 := by
        intro k
        unfold hybrid
        split_ifs
        · exact hσ k
        · exact hτ k
      have hins : hybrid (insert a S) σ τ = Function.update (hybrid S σ τ) a (σ a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp [hybrid]
        · simp [hybrid, hk]
      have hself : hybrid S σ τ = Function.update (hybrid S σ τ) a (τ a) := by
        funext k
        by_cases hk : k = a
        · subst hk; simp [hybrid, ha]
        · simp [Function.update_of_ne hk]
      have hsplit : piKronecker (hybrid (insert a S) σ τ) - piKronecker τ =
          piKronecker (Function.update (hybrid S σ τ) a (σ a - τ a)) +
            (piKronecker (hybrid S σ τ) - piKronecker τ) := by
        have hadd : piKronecker (Function.update (hybrid S σ τ) a ((σ a - τ a) + τ a)) =
            piKronecker (Function.update (hybrid S σ τ) a (σ a - τ a)) +
            piKronecker (Function.update (hybrid S σ τ) a (τ a)) := by
          ext x y
          simp only [piKronecker, Matrix.of_apply, Matrix.add_apply]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            Function.update_self, Function.update_self, Function.update_self,
            Matrix.add_apply, add_mul]
          have hrest : ∀ M : Matrix (ι a) (ι a) ℂ,
              ∏ k ∈ Finset.univ.erase a,
                Function.update (hybrid S σ τ) a M k (x k) (y k) =
              ∏ k ∈ Finset.univ.erase a, hybrid S σ τ k (x k) (y k) := fun M =>
            Finset.prod_congr rfl fun k hk => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [hrest, hrest, hrest]
        rw [sub_add_cancel, ← hself] at hadd
        rw [hins, hadd]
        abel
      rw [hsplit, Finset.sum_insert ha]
      exact (rectangularTraceNorm_add_le _ _).trans
        (add_le_add (rectangularTraceNorm_piKronecker_update_le _ hb a _) ih)
  have hu : hybrid Finset.univ σ τ = σ := by funext k; simp [hybrid]
  simpa [hu] using hH Finset.univ

/-- `ρ ⊗ A − ρ ⊗ B = ρ ⊗ (A − B)`. -/
theorem kronecker_sub_right {m n : Type} (ρ : Matrix m m ℂ) (A B : Matrix n n ℂ) :
    ρ ⊗ₖ A - ρ ⊗ₖ B = ρ ⊗ₖ (A - B) := by
  ext x y
  simp [kroneckerMap_apply, mul_sub]

variable {Dat β : Type} [Fintype Dat] [DecidableEq Dat] [Fintype β] [DecidableEq β]

/-- **Noisy ancillas move the output of a circuit by at most the sum of their errors**
(Bravyi–Kitaev, quant-ph/0403025v2, Section "Error analysis" and the footnote to eq. `e(L)`):
for a trace-preserving Kraus family `K` on the data register `Dat` and the ancillas `ι k`,
and ancilla matrices of trace norm at most one,
`‖K(ρ ⊗ ⊗σ) − K(ρ ⊗ ⊗τ)‖₁ ≤ ‖ρ‖₁ ∑_k ‖σ_k − τ_k‖₁`. -/
theorem rectangularTraceNorm_map_kronecker_piKronecker_sub_le
    {K : KrausFamily (Dat × ((k : ν) → ι k)) β} (hK : K.IsTP) (ρ : Matrix Dat Dat ℂ)
    (σ τ : (k : ν) → Matrix (ι k) (ι k) ℂ)
    (hσ : ∀ k, rectangularTraceNorm (σ k) ≤ 1) (hτ : ∀ k, rectangularTraceNorm (τ k) ≤ 1) :
    rectangularTraceNorm (K.map (ρ ⊗ₖ piKronecker σ) - K.map (ρ ⊗ₖ piKronecker τ)) ≤
      rectangularTraceNorm ρ * ∑ k, rectangularTraceNorm (σ k - τ k) := by
  rw [← map_sub, kronecker_sub_right]
  refine (hK.rectangularTraceNorm_map_le _).trans ?_
  rw [rectangularTraceNorm_kronecker]
  exact mul_le_mul_of_nonneg_left (rectangularTraceNorm_piKronecker_sub_le σ τ hσ hτ)
    (rectangularTraceNorm_nonneg ρ)

/-- **Linear accumulation, `N ε`** (Bravyi–Kitaev, quant-ph/0403025v2, footnote to eq. `e(L)`):
if every one of the `N = |ν|` ancillas is within trace distance `ε` of its ideal value, all
have trace norm at most one, and `‖ρ‖₁ ≤ 1`, the output of a trace-preserving circuit moves by
at most `N ε`. -/
theorem rectangularTraceNorm_map_kronecker_piKronecker_sub_le_card_mul
    {K : KrausFamily (Dat × ((k : ν) → ι k)) β} (hK : K.IsTP) {ρ : Matrix Dat Dat ℂ}
    (hρ : rectangularTraceNorm ρ ≤ 1) {σ τ : (k : ν) → Matrix (ι k) (ι k) ℂ}
    (hσ : ∀ k, rectangularTraceNorm (σ k) ≤ 1) (hτ : ∀ k, rectangularTraceNorm (τ k) ≤ 1)
    {ε : ℝ} (hε : ∀ k, rectangularTraceNorm (σ k - τ k) ≤ ε) :
    rectangularTraceNorm (K.map (ρ ⊗ₖ piKronecker σ) - K.map (ρ ⊗ₖ piKronecker τ)) ≤
      Fintype.card ν * ε := by
  have hsum : ∑ k, rectangularTraceNorm (σ k - τ k) ≤ Fintype.card ν * ε := by
    calc ∑ k, rectangularTraceNorm (σ k - τ k) ≤ ∑ _k : ν, ε := Finset.sum_le_sum fun k _ => hε k
      _ = Fintype.card ν * ε := by simp
  have hs0 : 0 ≤ ∑ k, rectangularTraceNorm (σ k - τ k) :=
    Finset.sum_nonneg fun k _ => rectangularTraceNorm_nonneg _
  refine (rectangularTraceNorm_map_kronecker_piKronecker_sub_le hK ρ σ τ hσ hτ).trans ?_
  calc rectangularTraceNorm ρ * ∑ k, rectangularTraceNorm (σ k - τ k)
      ≤ 1 * ∑ k, rectangularTraceNorm (σ k - τ k) := mul_le_mul_of_nonneg_right hρ hs0
    _ ≤ Fintype.card ν * ε := by rw [one_mul]; exact hsum

end NoisyAncilla

/-- **The abort estimate** (Bravyi–Kitaev, quant-ph/0403025v2, Section "Error analysis",
`p_a ~ 1 − (1 − e^{−αK})^L ~ L e^{−αK}`): if each of `L` independent rounds fails with
probability `q ≤ 1`, the probability `1 − (1 − q)^L` that some round fails is at most `L q`
(Bernoulli's inequality; nonnegativity of `q` is not needed). -/
theorem NoisyAncilla.one_sub_one_sub_pow_le {q : ℝ} (hq1 : q ≤ 1) (L : ℕ) :
    1 - (1 - q) ^ L ≤ L * q := by
  have h := one_add_mul_le_pow (a := -q) (by linarith) L
  rw [← sub_eq_add_neg] at h
  nlinarith
