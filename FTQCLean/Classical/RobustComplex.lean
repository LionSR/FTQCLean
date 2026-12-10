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

end Link

end RobustComplex
