/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Puncturing
import Mathlib.Analysis.Real.Sqrt

/-!
# The Leverrier–Zémor weight-reduction argument on an abstract square complex

This file isolates the combinatorial heart of the distance proof for quantum Tanner codes
(Leverrier–Zémor, Theorem 1). Two families of local views are given:

* `Y v : A × B → K` at the *check vertices* `v : V₁`, each a word of the dual tensor code
  `C_A ⊞ C_B`;
* `X t : A × B → K` at the *generator vertices* `t : V₀`.

They are glued by a `Link`: the row `a` of `X t` is the row `a` of `Y (rN t a)`, and the column
`b` of `X t` is the column `b` of `Y (cN t b)`. Two expander-mixing hypotheses stand in for the
graphs `G^∪` (generator vertices against check vertices) and `G₁^□` (check vertices against
check vertices). If the dual tensor code is robust, with resistance to puncturing, and the views
are supported on few check vertices, some generator view `X t` is strictly closer to a word of
`C_A ⊗ C_B` than to zero: adding that word at `t` lowers the weight.

## Main results

* `RobustComplex.local_structure`: a light word of a robust dual tensor code has all rows near
  `C_B`, all columns near `C_A`, and, if nonzero, a heavy row or column.
* `RobustComplex.exists_reduce`: the weight-reduction theorem.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §4.2
  (Claims 10–14 and the final step).
-/

open Finset LinearCode

namespace RobustComplex

variable {K A B : Type*} [Field K] [DecidableEq K] [Fintype A] [Fintype B] [DecidableEq A]
  [DecidableEq B]

/-! ### Light words of a robust dual tensor code -/

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem hammingNorm_col_le_of_vanish {r : A × B → K} {R : Finset A}
    (hr : ∀ i j, i ∉ R → r (i, j) = 0) (j : B) : hammingNorm (col r j) ≤ R.card := by
  refine Finset.card_le_card fun i hi => ?_
  by_contra h
  exact (Finset.mem_filter.1 hi).2 (hr i j h)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem hammingNorm_row_le_of_vanish {c : A × B → K} {S : Finset B}
    (hc : ∀ i j, j ∉ S → c (i, j) = 0) (i : A) : hammingNorm (row c i) ≤ S.card := by
  refine Finset.card_le_card fun j hj => ?_
  by_contra h
  exact (Finset.mem_filter.1 hj).2 (hc i j h)

omit [DecidableEq A] [DecidableEq B] in
/-- **Local structure of light words.** Let `C_A ⊞ C_B` be `w`-robust, with distances at least
`d`, and let `κ` bound every `m` with `m d ≤ w`, `κ < d`. A word `y` of `C_A ⊞ C_B` of weight at
most `w` has every row within `κ` of `C_B` and every column within `κ` of `C_A`; if `y ≠ 0`,
some row or column has weight at least `d - κ`. -/
theorem local_structure {CA : LinearCode K A} {CB : LinearCode K B} {d w κ : ℕ}
    (hA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d w) (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    {y : A × B → K} (hy : y ∈ dualTensor CA CB) (hyw : hammingNorm y ≤ w) :
    (∀ i, ∃ b ∈ CB, hammingNorm (row y i - b) ≤ κ) ∧
      (∀ j, ∃ a ∈ CA, hammingNorm (col y j - a) ≤ κ) ∧
        (y ≠ 0 → (∃ i, d - κ ≤ hammingNorm (row y i)) ∨ ∃ j, d - κ ≤ hammingNorm (col y j)) := by
  obtain ⟨R, S, hR, hS, hvan⟩ := hrob y hy hyw
  have hRκ : R.card ≤ κ := hκ _ (hR.trans hyw)
  have hSκ : S.card ≤ κ := hκ _ (hS.trans hyw)
  obtain ⟨c, hc, r, hr, hcr, hcS, hrR⟩ := exists_split_of_vanish
    (inf_supp_eq_bot hA (by omega)) (inf_supp_eq_bot hB (by omega)) hy hvan
  subst hcr
  refine ⟨fun i => ⟨row r i, hr.1 i, ?_⟩, fun j => ⟨col c j, hc.2 j, ?_⟩, fun hy0 => ?_⟩
  · have : row (c + r) i - row r i = row c i := by funext j; simp [row]
    rw [this]
    exact (hammingNorm_row_le_of_vanish hcS i).trans hSκ
  · have : col (c + r) j - col c j = col r j := by funext i; simp [col]
    rw [this]
    exact (hammingNorm_col_le_of_vanish hrR j).trans hRκ
  · by_cases hc0 : c = 0
    · subst hc0
      have hr0 : r ≠ 0 := by simpa using hy0
      obtain ⟨i, hi⟩ : ∃ i, row r i ≠ 0 := by
        by_contra h
        push Not at h
        exact hr0 (funext fun ⟨i, j⟩ => congrFun (h i) j)
      left
      refine ⟨i, ?_⟩
      have := hB _ (hr.1 i) hi
      have e : row (0 + r) i = row r i := by funext j; simp [row]
      rw [e]
      omega
    · obtain ⟨j, hj⟩ : ∃ j, col c j ≠ 0 := by
        by_contra h
        push Not at h
        exact hc0 (funext fun ⟨i, j⟩ => congrFun (h j) i)
      right
      refine ⟨j, ?_⟩
      have h1 := hA _ (hc.2 j) hj
      have e : col c j = col (c + r) j - col r j := by funext i; simp [col]
      have h2 := hammingNorm_sub_le (col (c + r) j) (col r j)
      rw [← e] at h2
      have h3 := hammingNorm_col_le_of_vanish hrR j
      omega

/-! ### Real-number inequalities -/

/-- From `w e ≤ μ e s + λ √(e s)` and `2 μ s ≤ w`: `w² e ≤ 4 λ² s`. -/
theorem sq_mul_le_of_mixing {e s E w μ lam : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hE1 : w * e ≤ E) (hE2 : E ≤ μ * e * s + lam * √(e * s)) (hμ : 2 * μ * s ≤ w) :
    w ^ 2 * e ≤ 4 * lam ^ 2 * s := by
  have h1 : w * e ≤ 2 * (lam * √(e * s)) := by nlinarith
  rcases he.eq_or_lt with h0 | h0
  · rw [← h0]; nlinarith [sq_nonneg lam]
  · have hsq : (w * e) ^ 2 ≤ (2 * (lam * √(e * s))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hw he) h1 2
    have hes : √(e * s) ^ 2 = e * s := Real.sq_sqrt (mul_nonneg he hs)
    have : e * (w ^ 2 * e) ≤ e * (4 * lam ^ 2 * s) := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-- The exceptional-neighbour estimate: with `w² e ≤ 4 λ_Q² s`, `τ² t ≤ 4 λ² s`, `2 μ s ≤ τ`,
a quantity `F ≤ μ e t + λ √(e t)` satisfies `F w² τ ≤ (8 λ_Q² λ² + 4 λ_Q λ² w) s`. -/
theorem exc_bound {e t s F w τ μ lam lamQ : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hw : 0 < w) (hτ : 0 < τ) (hμ0 : 0 ≤ μ) (hlam : 0 ≤ lam) (hlamQ : 0 ≤ lamQ)
    (h1 : w ^ 2 * e ≤ 4 * lamQ ^ 2 * s) (h2 : τ ^ 2 * t ≤ 4 * lam ^ 2 * s)
    (hμ : 2 * μ * s ≤ τ) (hF : F ≤ μ * e * t + lam * √(e * t)) :
    F * w ^ 2 * τ ≤ (8 * lamQ ^ 2 * lam ^ 2 + 4 * lamQ * lam ^ 2 * w) * s := by
  -- the mean term
  have hA : μ * e * t * w ^ 2 * τ ≤ 8 * lamQ ^ 2 * lam ^ 2 * s := by
    have hp : (w ^ 2 * e) * (τ ^ 2 * t) ≤ (4 * lamQ ^ 2 * s) * (4 * lam ^ 2 * s) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hq : μ * ((w ^ 2 * e) * (τ ^ 2 * t)) ≤ μ * ((4 * lamQ ^ 2 * s) * (4 * lam ^ 2 * s)) :=
      mul_le_mul_of_nonneg_left hp hμ0
    have hr : 16 * lamQ ^ 2 * lam ^ 2 * s * (μ * s) ≤ 16 * lamQ ^ 2 * lam ^ 2 * s * (τ / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : τ * (μ * e * t * w ^ 2 * τ) ≤ τ * (8 * lamQ ^ 2 * lam ^ 2 * s) := by nlinarith
    exact le_of_mul_le_mul_left this hτ
  -- the fluctuation term
  have hB : √(e * t) * (w * τ) ≤ 4 * lamQ * lam * s := by
    have hprod : (e * t) * (w * τ) ^ 2 ≤ (4 * lamQ * lam * s) ^ 2 := by
      have hp : (w ^ 2 * e) * (τ ^ 2 * t) ≤ (4 * lamQ ^ 2 * s) * (4 * lam ^ 2 * s) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      nlinarith
    have h3 : √((e * t) * (w * τ) ^ 2) ≤ √((4 * lamQ * lam * s) ^ 2) := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_mul (mul_nonneg he ht), Real.sqrt_sq (by positivity),
      Real.sqrt_sq (by positivity)] at h3
  have hB' : lam * √(e * t) * w ^ 2 * τ ≤ 4 * lamQ * lam ^ 2 * w * s := by
    have := mul_le_mul_of_nonneg_left hB (mul_nonneg hlam hw.le)
    nlinarith
  have hw2τ : 0 ≤ w ^ 2 * τ := by positivity
  calc F * w ^ 2 * τ = F * (w ^ 2 * τ) := by ring
    _ ≤ (μ * e * t + lam * √(e * t)) * (w ^ 2 * τ) := mul_le_mul_of_nonneg_right hF hw2τ
    _ = μ * e * t * w ^ 2 * τ + lam * √(e * t) * w ^ 2 * τ := by ring
    _ ≤ _ := by nlinarith

/-- The final count of Claims 13 and 14: the good vertices outnumber the bad ones. -/
theorem good_lt {s se tt g bb D m₀ d₁ H F lam lamQ w τ : ℝ} (hs1 : 1 ≤ s) (hw : 0 < w)
    (hτ : 0 < τ) (hm : 0 ≤ m₀) (hD : 0 ≤ D) (hd₁ : 0 ≤ d₁)
    (hF1 : w ^ 2 * se ≤ 4 * lamQ ^ 2 * s) (hF2 : τ ^ 2 * tt ≤ 4 * lam ^ 2 * s)
    (hC3 : 16 * lamQ ^ 2 ≤ w ^ 2) (hC4 : 16 * m₀ * lam ^ 2 ≤ τ ^ 2) (hH : s - se ≤ H)
    (hH2 : H ≤ D * g + m₀ * tt) (hF5a : (d₁ + 1) * bb ≤ F)
    (hF5 : F * w ^ 2 * τ ≤ (8 * lamQ ^ 2 * lam ^ 2 + 4 * lamQ * lam ^ 2 * w) * s)
    (hC5 : 2 * D * (8 * lamQ ^ 2 * lam ^ 2 + 4 * lamQ * lam ^ 2 * w) < (d₁ + 1) * w ^ 2 * τ) :
    bb < g := by
  set Xc := 8 * lamQ ^ 2 * lam ^ 2 + 4 * lamQ * lam ^ 2 * w
  have hw2 : 0 < w ^ 2 := by positivity
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hse4 : 4 * se ≤ s := by
    have h1 : 16 * lamQ ^ 2 * s ≤ w ^ 2 * s := mul_le_mul_of_nonneg_right hC3 (by linarith)
    have h2 : w ^ 2 * (4 * se) ≤ w ^ 2 * s := by linarith
    exact le_of_mul_le_mul_left h2 hw2
  have htt4 : 4 * (m₀ * tt) ≤ s := by
    have h1 : 16 * m₀ * lam ^ 2 * s ≤ τ ^ 2 * s := mul_le_mul_of_nonneg_right hC4 (by linarith)
    have h0 : m₀ * (τ ^ 2 * tt) ≤ m₀ * (4 * lam ^ 2 * s) := mul_le_mul_of_nonneg_left hF2 hm
    have h2 : τ ^ 2 * (4 * (m₀ * tt)) ≤ τ ^ 2 * s := by linarith
    exact le_of_mul_le_mul_left h2 hτ2
  have hg : s ≤ 2 * (D * g) := by linarith
  have hDg : 0 < D * g := by linarith
  set K0 := (d₁ + 1) * w ^ 2 * τ
  have hK0 : 0 < K0 := by positivity
  have h2 : bb * K0 ≤ Xc * s := by
    have : (d₁ + 1) * bb * (w ^ 2 * τ) ≤ F * (w ^ 2 * τ) :=
      mul_le_mul_of_nonneg_right hF5a (by positivity)
    calc bb * K0 = (d₁ + 1) * bb * (w ^ 2 * τ) := by ring
      _ ≤ F * (w ^ 2 * τ) := this
      _ = F * w ^ 2 * τ := by ring
      _ ≤ Xc * s := hF5
  have h3 : bb * (K0 * (2 * D)) < g * (K0 * (2 * D)) := by
    have hs0 : 0 < s := by linarith
    have hXs : 2 * D * Xc * s < K0 * s := mul_lt_mul_of_pos_right hC5 hs0
    calc bb * (K0 * (2 * D)) = (bb * K0) * (2 * D) := by ring
      _ ≤ Xc * s * (2 * D) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * D * Xc * s := by ring
      _ < K0 * s := hXs
      _ ≤ K0 * (2 * (D * g)) := mul_le_mul_of_nonneg_left hg hK0.le
      _ = g * (K0 * (2 * D)) := by ring
  exact lt_of_mul_lt_mul_right h3 (by positivity)

/-! ### Gluing generator views to check views -/

/-- Gluing data between generator vertices `V₀` and check vertices `V₁`: the row `a` of the view
at `t` is shared with the check vertex `rN t a` and the column `b` with `cN t b`; every row and
column of a check view arises this way (through `rB` and `cB`). -/
structure Link (A B V₀ V₁ : Type*) where
  /-- The check vertex sharing the row `a` of the generator vertex `t`. -/
  rN : V₀ → A → V₁
  /-- The check vertex sharing the column `b` of the generator vertex `t`. -/
  cN : V₀ → B → V₁
  /-- The generator vertex sharing the row `a` of the check vertex `v`. -/
  rB : V₁ → A → V₀
  /-- The generator vertex sharing the column `b` of the check vertex `v`. -/
  cB : V₁ → B → V₀
  rN_rB : ∀ v a, rN (rB v a) a = v
  cN_cB : ∀ v b, cN (cB v b) b = v

namespace Link

variable {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
  (L : Link A B V₀ V₁)

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype V₀] [Fintype V₁]
  [DecidableEq V₀] [DecidableEq V₁] [DecidableEq K] in
/-- The views agree along shared rows and columns. -/
def Compatible (X : V₀ → A × B → K) (Y : V₁ → A × B → K) : Prop :=
  (∀ t a b, X t (a, b) = Y (L.rN t a) (a, b)) ∧ ∀ t a b, X t (a, b) = Y (L.cN t b) (a, b)

omit [DecidableEq A] [DecidableEq B] [Fintype V₀] [Fintype V₁] [DecidableEq V₀] in
/-- The number of edges from the generator vertex `t` into the set `S` of check vertices. -/
def deg (S : Finset V₁) (t : V₀) : ℕ := #{a | L.rN t a ∈ S} + #{b | L.cN t b ∈ S}

omit [DecidableEq A] [DecidableEq B] [Fintype V₀] [Fintype V₁] [DecidableEq V₀] in
/-- The number of heavy lines at `t`: rows and columns of weight at least `τ` shared with a check
vertex of `N`. -/
def hv (X : V₀ → A × B → K) (N : Finset V₁) (τ : ℕ) (t : V₀) : ℕ :=
  #{a | L.rN t a ∈ N ∧ τ ≤ hammingNorm (row (X t) a)} +
    #{b | L.cN t b ∈ N ∧ τ ≤ hammingNorm (col (X t) b)}

variable {L} {X : V₀ → A × B → K} {Y : V₁ → A × B → K}

omit [DecidableEq A] [DecidableEq B] [Fintype V₀] [Fintype V₁] [DecidableEq V₀] in
/-- **Claim 11**: a heavy line at `t` meets `τ` check vertices of the support. -/
theorem le_deg_of_hv (hXY : L.Compatible X Y) {S : Finset V₁} (hS : ∀ v, Y v ≠ 0 → v ∈ S)
    {N : Finset V₁} {τ : ℕ} {t : V₀} (ht : L.hv X N τ t ≠ 0) : τ ≤ L.deg S t := by
  unfold hv at ht
  unfold deg
  rcases Nat.eq_zero_or_pos #{a | L.rN t a ∈ N ∧ τ ≤ hammingNorm (row (X t) a)} with h | h
  · rw [h, zero_add] at ht
    obtain ⟨b, hb⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero ht)
    have hb' := (Finset.mem_filter.1 hb).2.2
    refine le_trans hb' (le_trans (Finset.card_le_card fun a ha => ?_) (Nat.le_add_right _ _))
    have ha' := (Finset.mem_filter.1 ha).2
    simp only [col] at ha'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hS _ fun h0 => ha' ?_⟩
    rw [hXY.1 t a b, h0, Pi.zero_apply]
  · obtain ⟨a, ha⟩ := Finset.card_pos.1 h
    have ha' := (Finset.mem_filter.1 ha).2.2
    refine le_trans ha' (le_trans (Finset.card_le_card fun b hb => ?_) (Nat.le_add_left _ _))
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [row] at hb'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hS _ fun h0 => hb' ?_⟩
    rw [hXY.2 t a b, h0, Pi.zero_apply]

omit [DecidableEq A] [DecidableEq B] [Fintype V₀] [Fintype V₁] [DecidableEq V₀] in
/-- A view with `h` heavy lines of weight `τ` has weight at least `h τ / 2`. -/
theorem hv_mul_le (N : Finset V₁) (τ : ℕ) (t : V₀) :
    L.hv X N τ t * τ ≤ 2 * hammingNorm (X t) := by
  unfold hv
  have hr : #{a | L.rN t a ∈ N ∧ τ ≤ hammingNorm (row (X t) a)} * τ ≤ hammingNorm (X t) := by
    rw [hammingNorm_eq_sum_rows, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ _ _ fun a ha => (Finset.mem_filter.1 ha).2.2) ?_
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hc : #{b | L.cN t b ∈ N ∧ τ ≤ hammingNorm (col (X t) b)} * τ ≤ hammingNorm (X t) := by
    rw [hammingNorm_eq_sum_cols, ← smul_eq_mul]
    refine le_trans (Finset.card_nsmul_le_sum _ _ _ fun b hb => (Finset.mem_filter.1 hb).2.2) ?_
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [add_mul]
  omega

theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop)
    [∀ x y, Decidable (P x y)] :
    #{p : α × β | P p.1 p.2} = ∑ x, #{y | P x y} := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

omit [DecidableEq A] [DecidableEq B] [Fintype V₁] [DecidableEq V₀] in
/-- **Every light nonzero check view has a heavy line at some generator vertex**: the heavy lines
outnumber the check vertices that carry one. -/
theorem card_le_sum_hv (hXY : L.Compatible X Y) {N : Finset V₁} {τ : ℕ}
    (hN : ∀ v ∈ N, (∃ a, τ ≤ hammingNorm (row (Y v) a)) ∨ ∃ b, τ ≤ hammingNorm (col (Y v) b)) :
    N.card ≤ ∑ t, L.hv X N τ t := by
  classical
  set Nr := N.filter fun v => ∃ a, τ ≤ hammingNorm (row (Y v) a)
  set Nc := N.filter fun v => ∃ b, τ ≤ hammingNorm (col (Y v) b)
  have hsub : N ⊆ Nr ∪ Nc := fun v hv => by
    rcases hN v hv with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, h⟩)
  have hr : Nr.card ≤ #{p : V₀ × A | L.rN p.1 p.2 ∈ N ∧ τ ≤ hammingNorm (row (X p.1) p.2)} := by
    have : ∀ v ∈ Nr, ∃ a, τ ≤ hammingNorm (row (Y v) a) := fun v hv => (Finset.mem_filter.1 hv).2
    rcases isEmpty_or_nonempty A with hA | hA
    · have : Nr = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
        obtain ⟨a, _⟩ := this v hv
        exact IsEmpty.false a
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
    choose! fa hfa using this
    refine Finset.card_le_card_of_injOn (fun v => (L.rB v (fa v), fa v)) (fun v hv => ?_)
      (fun v hv v' hv' h => ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [L.rN_rB]
      refine ⟨(Finset.mem_filter.1 hv).1, ?_⟩
      have : row (X (L.rB v (fa v))) (fa v) = row (Y v) (fa v) := by
        funext b; simp only [row]; rw [hXY.1, L.rN_rB]
      rw [this]
      exact hfa v hv
    · simp only [Prod.mk.injEq] at h
      rw [← L.rN_rB v (fa v), ← L.rN_rB v' (fa v'), h.1, h.2]
  have hc : Nc.card ≤ #{p : V₀ × B | L.cN p.1 p.2 ∈ N ∧ τ ≤ hammingNorm (col (X p.1) p.2)} := by
    have : ∀ v ∈ Nc, ∃ b, τ ≤ hammingNorm (col (Y v) b) := fun v hv => (Finset.mem_filter.1 hv).2
    rcases isEmpty_or_nonempty B with hB | hB
    · have : Nc = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => by
        obtain ⟨b, _⟩ := this v hv
        exact IsEmpty.false b
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
    choose! fb hfb using this
    refine Finset.card_le_card_of_injOn (fun v => (L.cB v (fb v), fb v)) (fun v hv => ?_)
      (fun v hv v' hv' h => ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      simp only [L.cN_cB]
      refine ⟨(Finset.mem_filter.1 hv).1, ?_⟩
      have : col (X (L.cB v (fb v))) (fb v) = col (Y v) (fb v) := by
        funext a; simp only [col]; rw [hXY.2, L.cN_cB]
      rw [this]
      exact hfb v hv
    · simp only [Prod.mk.injEq] at h
      rw [← L.cN_cB v (fb v), ← L.cN_cB v' (fb v'), h.1, h.2]
  rw [card_filter_prod (fun t a => L.rN t a ∈ N ∧ τ ≤ hammingNorm (row (X t) a))] at hr
  rw [card_filter_prod (fun t b => L.cN t b ∈ N ∧ τ ≤ hammingNorm (col (X t) b))] at hc
  unfold hv
  rw [Finset.sum_add_distrib]
  calc N.card ≤ (Nr ∪ Nc).card := Finset.card_le_card hsub
    _ ≤ Nr.card + Nc.card := Finset.card_union_le _ _
    _ ≤ _ := add_le_add hr hc

omit [Fintype V₀] [DecidableEq V₀] in
/-- **Weight reduction** (Leverrier–Zémor, Theorem 1, on an abstract square complex). Let the
check views `Y v` lie in the `w`-robust dual tensor code `C_A ⊞ C_B` (distances `≥ d`), with
`p`-resistance to puncturing in the form `hpunct`, glued compatibly to the generator views
`X t`. Assume the expander-mixing bounds `hU` (generator against check vertices) and `hQ`
(check against check vertices), and the parameter inequalities `hC1`–`hC5`, `hdec`, which hold
for large degree when the support `S = {v | Y v ≠ 0}` is a small fraction of the vertices. If
some check view is nonzero, there are a generator vertex `t` and a word `c ∈ C_A ⊗ C_B` with
`|X t - c| < |X t|`. -/
theorem exists_reduce [Finite V₀] (hXY : L.Compatible X Y) {CA : LinearCode K A}
    {CB : LinearCode K B}
    {d w κ d₁ d' w' m₀ : ℕ} {μ lam μQ lamQ : ℝ}
    (hA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d w) (hκ : ∀ m, m * d ≤ w → m ≤ κ) (hκd : κ < d)
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ d₁ →
      IsRobust (CA.puncture A') (CB.puncture B') d' d' w')
    (hd' : 0 < d') (hd'd : d' + d₁ ≤ d) (hw' : 2 * w' ≤ d' * d')
    (hκw' : (Fintype.card A + Fintype.card B) * κ ≤ w')
    (hdec : 3 * ((Fintype.card A + Fintype.card B) * κ) +
      2 * (d₁ * (Fintype.card A + Fintype.card B)) < m₀ * (d - κ))
    (hw0 : 0 < w) (hμ : 0 ≤ μ) (hlam : 0 ≤ lam) (hlamQ : 0 ≤ lamQ)
    (hU : ∀ (S : Finset V₁) (T : Finset V₀),
      (∑ t ∈ T, L.deg S t : ℝ) ≤ μ * S.card * T.card + lam * √(S.card * T.card))
    (hQ : ∀ P Q : Finset V₁, (∀ v ∉ Q, Y v = 0) →
      (∑ v ∈ P, hammingNorm (Y v) : ℝ) ≤ μQ * P.card * Q.card + lamQ * √(P.card * Q.card))
    (hY : ∀ v, Y v ∈ dualTensor CA CB)
    (hC1 : 2 * μ * (#{v | Y v ≠ 0} : ℕ) ≤ ((d - κ : ℕ) : ℝ))
    (hC2 : 2 * μQ * (#{v | Y v ≠ 0} : ℕ) ≤ w)
    (hC3 : 16 * lamQ ^ 2 ≤ (w : ℝ) ^ 2)
    (hC4 : 16 * m₀ * lam ^ 2 ≤ ((d - κ : ℕ) : ℝ) ^ 2)
    (hC5 : 2 * ((Fintype.card A + Fintype.card B : ℕ) : ℝ) *
        (8 * lamQ ^ 2 * lam ^ 2 + 4 * lamQ * lam ^ 2 * w) <
      (d₁ + 1) * (w : ℝ) ^ 2 * ((d - κ : ℕ) : ℝ))
    (hne : ∃ v, Y v ≠ 0) :
    ∃ t, ∃ c ∈ productCode CA CB, hammingNorm (X t - c) < hammingNorm (X t) := by
  classical
  cases nonempty_fintype V₀
  set τ := d - κ with hτ
  have hτ0 : 0 < τ := by omega
  set D := Fintype.card A + Fintype.card B with hD
  set S : Finset V₁ := {v | Y v ≠ 0} with hSdef
  set Se : Finset V₁ := {v | w < hammingNorm (Y v)} with hSedef
  set N : Finset V₁ := S \ Se with hN
  have hsupp : ∀ v, Y v ≠ 0 → v ∈ S := fun v hv => by simp [S, hv]
  have hSeS : Se ⊆ S := fun v hv => hsupp v fun h0 => by
    simp only [Se, Finset.mem_filter, Finset.mem_univ, true_and, h0, hammingNorm_zero] at hv
    omega
  have hloc : ∀ v, v ∉ Se → _ := fun v hv =>
    local_structure hA hB hrob hκ hκd (hY v) (by simpa [Se] using hv)
  -- heavy lines and the vertex set `T`
  set hvf : V₀ → ℕ := L.hv X N τ with hhvf
  set T : Finset V₀ := {t | hvf t ≠ 0} with hT
  have hdegT : ∀ t ∈ T, τ ≤ L.deg S t := fun t ht =>
    le_deg_of_hv hXY hsupp (Finset.mem_filter.1 ht).2
  have hNle : N.card ≤ ∑ t, hvf t := by
    refine card_le_sum_hv hXY fun v hv => ?_
    obtain ⟨hvS, hvSe⟩ := Finset.mem_sdiff.1 hv
    exact (hloc v hvSe).2.2 (by simpa [S] using hvS)
  have hsumT : ∑ t ∈ T, hvf t = ∑ t, hvf t := Finset.sum_filter_ne_zero _
  have hNcard : N.card + Se.card = S.card := Finset.card_sdiff_add_card_eq_card hSeS
  -- good and bad vertices of `T`
  set Tg : Finset V₀ := T.filter fun t => m₀ ≤ hvf t with hTg
  set Tb : Finset V₀ := T.filter fun t => d₁ < L.deg Se t with hTb
  have hF4 : ∑ t, hvf t ≤ D * Tg.card + m₀ * T.card := by
    rw [← hsumT, ← Finset.sum_filter_add_sum_filter_not T fun t => m₀ ≤ hvf t, ← hTg]
    have h1 : ∑ t ∈ Tg, hvf t ≤ Tg.card * D := by
      rw [← smul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun t _ => ?_
      simp only [hhvf, hv, hD]
      exact add_le_add (Finset.card_le_univ _) (Finset.card_le_univ _)
    have h2 : ∑ t ∈ T.filter (fun t => ¬m₀ ≤ hvf t), hvf t ≤
        (T.filter fun t => ¬m₀ ≤ hvf t).card * m₀ := by
      rw [← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun t ht => (not_le.1 (Finset.mem_filter.1 ht).2).le
    have h3 := Finset.card_filter_le T fun t => ¬m₀ ≤ hvf t
    have h4 : (T.filter fun t => ¬m₀ ≤ hvf t).card * m₀ ≤ T.card * m₀ := Nat.mul_le_mul_right _ h3
    linarith
  have hF5a : (d₁ + 1) * Tb.card ≤ ∑ t ∈ T, L.deg Se t := by
    calc (d₁ + 1) * Tb.card = Tb.card • (d₁ + 1) := by rw [smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ Tb, L.deg Se t :=
          Finset.card_nsmul_le_sum _ _ _ fun t ht => (Finset.mem_filter.1 ht).2
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- real-number estimates
  have hs1 : (1 : ℝ) ≤ S.card := by
    obtain ⟨v, hv⟩ := hne
    have : 0 < S.card := Finset.card_pos.2 ⟨v, hsupp v hv⟩
    exact_mod_cast this
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw0
  have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ0
  -- Claim 10: few exceptional vertices
  have hF1 : (w : ℝ) ^ 2 * Se.card ≤ 4 * lamQ ^ 2 * S.card := by
    refine sq_mul_le_of_mixing (E := ∑ v ∈ Se, (hammingNorm (Y v) : ℝ)) (μ := μQ)
      (by positivity) (by positivity) hwR.le ?_ ?_ hC2
    · have : Se.card • w ≤ ∑ v ∈ Se, hammingNorm (Y v) :=
        Finset.card_nsmul_le_sum _ _ _ fun v hv => by
          simp only [Se, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact hv.le
      rw [smul_eq_mul] at this
      have : ((Se.card * w : ℕ) : ℝ) ≤ ((∑ v ∈ Se, hammingNorm (Y v) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this
      linarith
    · exact hQ Se S fun v hv => by
        by_contra h
        exact hv (hsupp v h)
  -- Claim 12: few vertices in `T`
  have hF2 : (τ : ℝ) ^ 2 * T.card ≤ 4 * lam ^ 2 * S.card := by
    refine sq_mul_le_of_mixing (E := ∑ t ∈ T, (L.deg S t : ℝ)) (μ := μ)
      (by positivity) (by positivity) hτR.le ?_ (le_of_le_of_eq (hU S T)
        (by rw [mul_comm (S.card : ℝ) (T.card : ℝ)]; ring)) hC1
    have : T.card • τ ≤ ∑ t ∈ T, L.deg S t := Finset.card_nsmul_le_sum _ _ _ hdegT
    rw [smul_eq_mul] at this
    have : ((T.card * τ : ℕ) : ℝ) ≤ ((∑ t ∈ T, L.deg S t : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  -- exceptional neighbours of `T`
  have hF5 : ((∑ t ∈ T, L.deg Se t : ℕ) : ℝ) * w ^ 2 * τ ≤
      (8 * lamQ ^ 2 * lam ^ 2 + 4 * lamQ * lam ^ 2 * w) * S.card := by
    refine exc_bound (e := (Se.card : ℝ)) (t := (T.card : ℝ)) (by positivity) (by positivity)
      (by positivity) hwR hτR hμ hlam hlamQ hF1 hF2 hC1 ?_
    push_cast
    exact hU Se T
  have hH : (S.card : ℝ) - Se.card ≤ ((∑ t, hvf t : ℕ) : ℝ) := by
    have h1 : ((N.card + Se.card : ℕ) : ℝ) = S.card := by rw [hNcard]
    have h2 : ((N.card : ℕ) : ℝ) ≤ ((∑ t, hvf t : ℕ) : ℝ) := by exact_mod_cast hNle
    push_cast at h1
    linarith
  have hH2 : ((∑ t, hvf t : ℕ) : ℝ) ≤ (D : ℝ) * Tg.card + m₀ * T.card := by
    exact_mod_cast hF4
  have hF5a' : ((d₁ : ℝ) + 1) * Tb.card ≤ ((∑ t ∈ T, L.deg Se t : ℕ) : ℝ) := by
    exact_mod_cast hF5a
  have hb : (Tb.card : ℝ) < Tg.card :=
    good_lt hs1 hwR hτR (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hF1 hF2 hC3
      hC4 hH hH2 hF5a' hF5 (by simpa [hD] using hC5)
  obtain ⟨t, htg, htb⟩ : ∃ t ∈ Tg, t ∉ Tb := by
    by_contra h
    push Not at h
    have : Tg.card ≤ Tb.card := Finset.card_le_card h
    have : (Tg.card : ℝ) ≤ Tb.card := by exact_mod_cast this
    linarith
  -- the final step at `t`
  have htT : t ∈ T := (Finset.mem_filter.1 htg).1
  have hm₀ : m₀ ≤ hvf t := (Finset.mem_filter.1 htg).2
  have hdeg : L.deg Se t ≤ d₁ := by
    by_contra h
    exact htb (Finset.mem_filter.2 ⟨htT, not_le.1 h⟩)
  set A' : Finset A := {a | L.rN t a ∉ Se} with hA'
  set B' : Finset B := {b | L.cN t b ∉ Se} with hB'
  have hA'c : A'ᶜ = Finset.univ.filter (fun a => L.rN t a ∈ Se) := by ext; simp [A']
  have hB'c : B'ᶜ = Finset.univ.filter (fun b => L.cN t b ∈ Se) := by ext; simp [B']
  have hcard : A'ᶜ.card + B'ᶜ.card ≤ d₁ := by
    rw [hA'c, hB'c]
    exact hdeg
  have h₁ : ∀ a ∈ CA.puncture A', a ≠ 0 → d' ≤ hammingNorm a := fun a ha ha0 => by
    have := le_hammingNorm_puncture hA A' a ha ha0
    omega
  have h₂ : ∀ b ∈ CB.puncture B', b ≠ 0 → d' ≤ hammingNorm b := fun b hb hb0 => by
    have := le_hammingNorm_puncture hB B' b hb hb0
    omega
  have hcol : ∀ j ∈ B', ∃ a ∈ CA, hammingNorm (col (X t) j - a) ≤ κ := by
    intro j hj
    have hj' : L.cN t j ∉ Se := by simpa [B'] using hj
    have : col (X t) j = col (Y (L.cN t j)) j := funext fun i => hXY.2 t i j
    rw [this]
    exact (hloc _ hj').2.1 j
  have hrow : ∀ i ∈ A', ∃ b ∈ CB, hammingNorm (row (X t) i - b) ≤ κ := by
    intro i hi
    have hi' : L.rN t i ∉ Se := by simpa [A'] using hi
    have : row (X t) i = row (Y (L.rN t i)) i := funext fun j => hXY.1 t i j
    rw [this]
    exact (hloc _ hi').1 i
  have hκ' : (A'.card + B'.card) * κ ≤ w' :=
    le_trans (Nat.mul_le_mul_right _ (add_le_add (Finset.card_le_univ _)
      (Finset.card_le_univ _))) hκw'
  obtain ⟨c, hc, hdc⟩ := exists_close_of_puncture h₁ h₂ hd' (hpunct A' B' hcard) hw' hcol hrow hκ'
  refine ⟨t, c, hc, ?_⟩
  have hwt := hv_mul_le (L := L) (X := X) N τ t
  have e1 : (A'.card + B'.card) * κ ≤ D * κ :=
    Nat.mul_le_mul_right _ (add_le_add (Finset.card_le_univ _) (Finset.card_le_univ _))
  have e2 : A'ᶜ.card * Fintype.card B + Fintype.card A * B'ᶜ.card ≤ d₁ * D := by
    have h1 : A'ᶜ.card * Fintype.card B ≤ A'ᶜ.card * D :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have h2 : Fintype.card A * B'ᶜ.card ≤ D * B'ᶜ.card :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have h3 : (A'ᶜ.card + B'ᶜ.card) * D ≤ d₁ * D := Nat.mul_le_mul_right _ hcard
    have h4 : (A'ᶜ.card + B'ᶜ.card) * D = A'ᶜ.card * D + D * B'ᶜ.card := by ring
    omega
  have e3 : m₀ * τ ≤ hvf t * τ := Nat.mul_le_mul_right _ hm₀
  simp only [hhvf] at e3
  linarith

end Link

end RobustComplex
