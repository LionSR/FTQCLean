/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.CongestionGames
import Mathlib.Algebra.BigOperators.Field

/-!
# No-regret dynamics, correlated equilibria, and robust price of anarchy

For a finite game with costs `c i p`, a weighting `μ` of profiles is an **`ε`-coarse
correlated equilibrium** (`NoRegret.IsCCE`) if no player gains more than `ε` in expectation by
committing to a fixed deviation `s`, and an **`ε`-correlated equilibrium** (`NoRegret.IsCE`)
if no player gains more than `ε` by any swap `φ : σ i → σ i` of its recommended action.

* `NoRegret.IsCE.isCCE`, `NoRegret.isCE_pure`: pure Nash ⊆ CE ⊆ CCE.
* `NoRegret.sum_empirical`: expectations under the empirical distribution of a play sequence
  are time averages.
* `NoRegret.isCE_of_swapRegret` (Foster–Vohra 1997, Hart–Mas-Colell 2000): if every player has
  swap regret at most `R` over `T` rounds, the empirical distribution of play is an
  `R/T`-correlated equilibrium. `NoRegret.isCCE_of_regret`: external regret gives CCE.
* `NoRegret.robust_poa` (Roughgarden 2009): in affine congestion games every `ε`-CCE has
  expected social cost at most `5/2 · OPT + 3/2 · n ε`; so no-regret learning dynamics
  achieve the same price of anarchy `5/2` as pure Nash equilibria, up to the average regret.

## References

* D. P. Foster, R. V. Vohra, *Calibrated learning and correlated equilibrium*, Games Econ.
  Behav. 21 (1997).
* S. Hart, A. Mas-Colell, *A simple adaptive procedure leading to correlated equilibrium*,
  Econometrica 68 (2000).
* T. Roughgarden, *Intrinsic robustness of the price of anarchy*, STOC 2009.
-/

open Finset Function

namespace NoRegret

variable {N : Type*} [Fintype N] [DecidableEq N] {σ : N → Type*} [∀ i, Fintype (σ i)]
  [∀ i, DecidableEq (σ i)]

/-- `ε`-coarse correlated equilibrium. -/
def IsCCE (c : N → (∀ i, σ i) → ℝ) (μ : (∀ i, σ i) → ℝ) (ε : ℝ) : Prop :=
  ∀ i (s : σ i), ∑ p, μ p * c i p ≤ ∑ p, μ p * c i (update p i s) + ε

/-- `ε`-correlated equilibrium. -/
def IsCE (c : N → (∀ i, σ i) → ℝ) (μ : (∀ i, σ i) → ℝ) (ε : ℝ) : Prop :=
  ∀ i (φ : σ i → σ i), ∑ p, μ p * c i p ≤ ∑ p, μ p * c i (update p i (φ (p i))) + ε

omit [∀ i, DecidableEq (σ i)] in
theorem IsCE.isCCE {c : N → (∀ i, σ i) → ℝ} {μ : (∀ i, σ i) → ℝ} {ε : ℝ} (h : IsCE c μ ε) :
    IsCCE c μ ε :=
  fun i s => h i fun _ => s

/-- The point mass at `p`. -/
def dirac (p : ∀ i, σ i) (q : ∀ i, σ i) : ℝ := if q = p then 1 else 0

theorem sum_dirac (p : ∀ i, σ i) (f : (∀ i, σ i) → ℝ) : ∑ q, dirac p q * f q = f p := by
  simp [dirac]

/-- A pure Nash equilibrium is a correlated equilibrium. -/
theorem isCE_pure {c : N → (∀ i, σ i) → ℝ} {p : ∀ i, σ i} (hp : Congestion.IsNash c p) :
    IsCE c (dirac p) 0 := by
  intro i φ
  rw [sum_dirac, sum_dirac p (fun q => c i (update q i (φ (q i)))), add_zero]
  exact hp i _

/-- The empirical distribution of a play sequence. -/
noncomputable def empirical {T : ℕ} (play : Fin T → ∀ i, σ i) (p : ∀ i, σ i) : ℝ :=
  (#{t | play t = p} : ℝ) / T

/-- Expectations under the empirical distribution are time averages. -/
theorem sum_empirical {T : ℕ} (play : Fin T → ∀ i, σ i) (f : (∀ i, σ i) → ℝ) :
    ∑ p, empirical play p * f p = (∑ t, f (play t)) / T := by
  have h : ∀ p, (#{t | play t = p} : ℝ) * f p = ∑ t ∈ {t | play t = p}, f (play t) := by
    intro p
    rw [sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2], sum_const, nsmul_eq_mul]
  simp only [empirical, div_mul_eq_mul_div, ← sum_div, h]
  rw [sum_fiberwise univ play (fun t => f (play t))]

/-- **Swap regret ⟹ correlated equilibrium.** -/
theorem isCE_of_swapRegret {c : N → (∀ i, σ i) → ℝ} {T : ℕ} (hT : 0 < T)
    (play : Fin T → ∀ i, σ i) {R : ℝ}
    (hR : ∀ i (φ : σ i → σ i),
      ∑ t, c i (play t) - ∑ t, c i (update (play t) i (φ (play t i))) ≤ R) :
    IsCE c (empirical play) (R / T) := by
  intro i φ
  rw [sum_empirical, sum_empirical play (fun p => c i (update p i (φ (p i)))), ← add_div]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  exact div_le_div_of_nonneg_right (by linarith [hR i φ]) hT'.le

/-- **External regret ⟹ coarse correlated equilibrium.** -/
theorem isCCE_of_regret {c : N → (∀ i, σ i) → ℝ} {T : ℕ} (hT : 0 < T)
    (play : Fin T → ∀ i, σ i) {R : ℝ}
    (hR : ∀ i (s : σ i), ∑ t, c i (play t) - ∑ t, c i (update (play t) i s) ≤ R) :
    IsCCE c (empirical play) (R / T) := by
  intro i s
  rw [sum_empirical, sum_empirical play (fun p => c i (update p i s)), ← add_div]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  exact div_le_div_of_nonneg_right (by linarith [hR i s]) hT'.le

section Robust

variable {E : Type*} [Finite E] [DecidableEq E] {res : ∀ i, σ i → Finset E}
  {d : E → ℕ → ℝ}

omit [∀ i, DecidableEq (σ i)] in
/-- **Robust price of anarchy**: in an affine congestion game, every `ε`-CCE `μ` (a probability
distribution on profiles) has expected social cost at most `5/2 C(q) + 3/2 · n ε` for every
profile `q`. -/
theorem robust_poa (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hd : ∀ e n, d e n = a e * n + b e) {μ : (∀ i, σ i) → ℝ} (hμ0 : ∀ p, 0 ≤ μ p)
    (hμ1 : ∑ p, μ p = 1) {ε : ℝ} (hμ : IsCCE (Congestion.cost res d) μ ε) (q : ∀ i, σ i) :
    ∑ p, μ p * Congestion.socialCost res d p ≤
      5 / 2 * Congestion.socialCost res d q + 3 / 2 * (Fintype.card N * ε) := by
  have := Fintype.ofFinite E
  -- `E C(p) ≤ ∑ᵢ E cᵢ(qᵢ, p₋ᵢ) + n ε`
  have h1 : ∑ p, μ p * Congestion.socialCost res d p ≤
      ∑ p, μ p * ∑ i, Congestion.cost res d i (update p i (q i)) + Fintype.card N * ε := by
    simp only [Congestion.socialCost, mul_sum]
    rw [sum_comm, sum_comm (s := univ) (t := univ)
      (f := fun p i => μ p * Congestion.cost res d i (update p i (q i)))]
    calc ∑ i, ∑ p, μ p * Congestion.cost res d i p
        ≤ ∑ i, (∑ p, μ p * Congestion.cost res d i (update p i (q i)) + ε) :=
          sum_le_sum fun i _ => hμ i (q i)
      _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  -- smoothness, integrated against `μ ≥ 0`
  have h2 : ∑ p, μ p * ∑ i, Congestion.cost res d i (update p i (q i)) ≤
      5 / 3 * Congestion.socialCost res d q +
        1 / 3 * ∑ p, μ p * Congestion.socialCost res d p := by
    calc ∑ p, μ p * ∑ i, Congestion.cost res d i (update p i (q i))
        ≤ ∑ p, μ p * (5 / 3 * Congestion.socialCost res d q +
            1 / 3 * Congestion.socialCost res d p) :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
            (Congestion.smooth a b ha hb hd p q) (hμ0 p)
      _ = 5 / 3 * Congestion.socialCost res d q * ∑ p, μ p +
            1 / 3 * ∑ p, μ p * Congestion.socialCost res d p := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun p _ => by ring
      _ = _ := by rw [hμ1, mul_one]
  linarith

end Robust

end NoRegret
