/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Infinitely repeated games and grim-trigger strategies

A stage game has players `ι`, action sets `A j` and payoffs `u j : (∀ j, A j) → ℝ`. In the
infinitely repeated game a strategy maps the history of past action profiles (latest first) to
an action, and payoffs are discounted with factor `δ ∈ [0, 1)`.

The **grim-trigger** strategy for a target profile `a` and a punishment profile `a⋆` plays `a`
as long as everybody has always played `a`, and `a⋆` forever after any deviation.

* `RepeatedGame.value_grim`: on path, grim trigger yields `u i a / (1 - δ)`.
* `RepeatedGame.discounted_le`: the payoff comparison behind the one-deviation bound.
* `RepeatedGame.grim_nash`: if `a⋆` is a Nash equilibrium of the stage game and
  `(1 - δ) dᵢ + δ u i a⋆ ≤ u i a` where `dᵢ` bounds `i`'s one-shot deviation payoff, then no
  strategy of player `i` beats grim trigger: the profile is a Nash equilibrium of the repeated
  game.
* `RepeatedGame.grim_not_nash`: conversely, if the inequality fails for some deviation `b`
  (and `a` is at least as good as `a⋆` for `i`) then deviating once and then playing `a⋆ i`
  is strictly profitable.
* `RepeatedGame.folk`: Nash-reversion folk theorem — if `u i a > u i a⋆` then grim trigger is
  an equilibrium for every discount factor above some `δ₀ < 1`.
* `RepeatedGame.pd_iff`: in the prisoner's dilemma with `T > R > P`, mutual cooperation is
  sustained iff `δ ≥ (T - R) / (T - P)`.
-/

namespace RepeatedGame

/-- The payoff comparison underlying grim trigger: a bounded payoff stream that equals at most
`x` before time `k`, at most `y` at time `k` and at most `z` afterwards, with
`(1 - δ) y + δ z ≤ x`, is worth at most the constant stream `x`. -/
theorem discounted_le {δ x y z B : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hc : (1 - δ) * y + δ * z ≤ x)
    (k : ℕ) (w : ℕ → ℝ) (hB : ∀ n, |w n| ≤ B) (hbef : ∀ n < k, w n ≤ x) (hat : w k ≤ y)
    (haft : ∀ n, k < n → w n ≤ z) : ∑' n, δ ^ n * w n ≤ x / (1 - δ) := by
  have h1 : 0 < 1 - δ := by linarith
  have hsum : ∀ w : ℕ → ℝ, (∀ n, |w n| ≤ B) → Summable fun n => δ ^ n * w n := fun w hw =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hδ0 hδ1).mul_right B) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ0 n)]
      exact mul_le_mul_of_nonneg_left (hw n) (pow_nonneg hδ0 n)
  have hconst : ∀ c : ℝ, ∑' n : ℕ, δ ^ n * c = c / (1 - δ) := fun c => by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_inv_mul]
  induction k generalizing w with
  | zero =>
    rw [(hsum w hB).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, pow_succ, mul_comm _ δ, mul_assoc]
    have hz : ∑' n, δ * (δ ^ n * w (n + 1)) ≤ δ * (z / (1 - δ)) := by
      rw [tsum_mul_left, ← hconst]
      refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun n => ?_)
        (hsum _ fun n => hB _) ?_) hδ0
      · exact mul_le_mul_of_nonneg_left (haft _ (Nat.succ_pos n)) (pow_nonneg hδ0 n)
      · simpa using (summable_geometric_of_lt_one hδ0 hδ1).mul_right z
    have : y + δ * (z / (1 - δ)) ≤ x / (1 - δ) := by
      have e : y + δ * (z / (1 - δ)) = ((1 - δ) * y + δ * z) / (1 - δ) := by field_simp
      rw [e]; exact div_le_div_of_nonneg_right hc h1.le
    linarith
  | succ k ih =>
    rw [(hsum w hB).tsum_eq_zero_add]
    simp only [pow_zero, one_mul, pow_succ, mul_comm _ δ, mul_assoc]
    have hrest := ih (fun n => w (n + 1)) (fun n => hB _) (fun n hn => hbef _ (by omega)) hat
      (fun n hn => haft _ (by omega))
    rw [tsum_mul_left]
    have : w 0 + δ * (x / (1 - δ)) ≤ x / (1 - δ) := by
      have := hbef 0 (Nat.succ_pos k)
      have e : w 0 + δ * (x / (1 - δ)) = ((1 - δ) * w 0 + δ * x) / (1 - δ) := by field_simp
      rw [e]; exact div_le_div_of_nonneg_right (by nlinarith) h1.le
    nlinarith [mul_le_mul_of_nonneg_left hrest hδ0]

variable {ι : Type*} {A : ι → Type*}

/-- Strategies of the repeated game: a history (latest profile first) determines an action. -/
abbrev Strat (A : ι → Type*) := ∀ j, List (∀ j, A j) → A j

/-- The profile played after history `h`. -/
def play (σ : Strat A) (h : List (∀ j, A j)) : ∀ j, A j := fun j => σ j h

/-- The history after `n` rounds. -/
def hist (σ : Strat A) : ℕ → List (∀ j, A j)
  | 0 => []
  | n + 1 => play σ (hist σ n) :: hist σ n

/-- The profile played in round `n`. -/
def path (σ : Strat A) (n : ℕ) : ∀ j, A j := play σ (hist σ n)

theorem mem_hist {σ : Strat A} {n : ℕ} {x : ∀ j, A j} :
    x ∈ hist σ n ↔ ∃ m < n, path σ m = x := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    simp only [hist, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨m, hm, rfl⟩)
      · exact ⟨n, n.lt_succ_self, rfl⟩
      · exact ⟨m, by omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
      · exact Or.inr ⟨m, hm, rfl⟩
      · exact Or.inl rfl

/-- Discounted payoff of player `i`. -/
noncomputable def value (u : ι → (∀ j, A j) → ℝ) (δ : ℝ) (σ : Strat A) (i : ι) : ℝ :=
  ∑' n, δ ^ n * u i (path σ n)

open Classical in
/-- Grim trigger: play `a` while everybody always played `a`, else `a⋆` forever. -/
noncomputable def grim (a astar : ∀ j, A j) : Strat A :=
  fun j h => if ∀ x ∈ h, x = a then a j else astar j

theorem path_grim (a astar : ∀ j, A j) (n : ℕ) : path (grim a astar) n = a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have : ∀ x ∈ hist (grim a astar) n, x = a := fun x hx => by
      obtain ⟨m, hm, rfl⟩ := mem_hist.mp hx
      exact ih m hm
    funext j
    simp only [path, play, grim, eq_true this, ↓reduceIte]

theorem value_grim (u : ι → (∀ j, A j) → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (a astar : ∀ j, A j) (i : ι) : value u δ (grim a astar) i = u i a / (1 - δ) := by
  simp only [value, path_grim, tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_inv_mul]

variable [DecidableEq ι]

/-- `a⋆` is a Nash equilibrium of the stage game. -/
def IsNash (u : ι → (∀ j, A j) → ℝ) (astar : ∀ j, A j) : Prop :=
  ∀ i b, u i (Function.update astar i b) ≤ u i astar

/-- The deviation of player `i` to strategy `τ` against grim trigger. -/
noncomputable def dev (a astar : ∀ j, A j) (i : ι) (τ : List (∀ j, A j) → A i) : Strat A :=
  Function.update (grim a astar) i τ

open Classical in
theorem path_dev_eq_update (a astar : ∀ j, A j) (i : ι) (τ : List (∀ j, A j) → A i) (n : ℕ) :
    path (dev a astar i τ) n = Function.update
      (if ∀ x ∈ hist (dev a astar i τ) n, x = a then a else astar) i
      (path (dev a astar i τ) n i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp only [path, play, dev, Function.update_of_ne hj, grim]
    exact (apply_ite (fun f : ∀ j, A j => f j) _ _ _).symm

/-- **Grim trigger is an equilibrium** of the repeated game when the discount factor is large
enough: no strategy of player `i` beats it. -/
theorem grim_nash (u : ι → (∀ j, A j) → ℝ) {δ B d : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (a astar : ∀ j, A j) (hN : IsNash u astar) (i : ι) (hB : ∀ p, |u i p| ≤ B)
    (hd : ∀ b, u i (Function.update a i b) ≤ d)
    (hc : (1 - δ) * d + δ * u i astar ≤ u i a) (τ : List (∀ j, A j) → A i) :
    value u δ (dev a astar i τ) i ≤ value u δ (grim a astar) i := by
  classical
  rw [value_grim u hδ0 hδ1]
  set σ := dev a astar i τ
  by_cases hall : ∀ n, path σ n = a
  · rw [value]
    simp only [hall, tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, div_eq_inv_mul, le_refl]
  push Not at hall
  let k := Nat.find hall
  have hk : path σ k ≠ a := Nat.find_spec hall
  have hbef : ∀ n < k, path σ n = a := fun n hn => by
    by_contra h; exact Nat.find_min hall hn h
  refine discounted_le hδ0 hδ1 hc k _ (fun n => hB _) (fun n hn => by rw [hbef n hn]) ?_ ?_
  · have : ∀ x ∈ hist σ k, x = a := fun x hx => by
      obtain ⟨m, hm, rfl⟩ := mem_hist.mp hx; exact hbef m hm
    rw [path_dev_eq_update, ite_eq_left this]
    exact hd _
  · intro n hn
    have : ¬ ∀ x ∈ hist σ n, x = a := fun h => hk (h _ (mem_hist.mpr ⟨k, hn, rfl⟩))
    rw [path_dev_eq_update, ite_eq_right this]
    exact hN i _

/-- **Converse**: if the one-shot gain from `b` outweighs the discounted punishment, deviating
to `b` once and then playing `a⋆ i` is strictly profitable. -/
theorem grim_not_nash (u : ι → (∀ j, A j) → ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (a astar : ∀ j, A j) (i : ι) (b : A i) (hv : u i astar ≤ u i a)
    (hfail : u i a < (1 - δ) * u i (Function.update a i b) + δ * u i astar) :
    value u δ (grim a astar) i <
      value u δ (dev a astar i fun h => if h = [] then b else astar i) i := by
  set σ := dev a astar i fun h => if h = [] then b else astar i
  have h1 : 0 < 1 - δ := by linarith
  have hne : Function.update a i b ≠ a := fun h => by
    rw [h] at hfail; nlinarith
  have p0 : path σ 0 = Function.update a i b := by
    rw [path_dev_eq_update]
    simp [dev, path, play, hist]
  have ps : ∀ n, path σ (n + 1) = astar := fun n => by
    have : ¬ ∀ x ∈ hist σ (n + 1), x = a := fun h =>
      hne (p0 ▸ h _ (mem_hist.mpr ⟨0, Nat.succ_pos n, rfl⟩))
    rw [path_dev_eq_update, ite_eq_right this]
    simp [dev, path, play, hist]
  have hs : Summable fun n => δ ^ n * u i (path σ n) := by
    refine (summable_nat_add_iff 1).mp ?_
    simp only [ps]
    exact (summable_geometric_of_lt_one hδ0 hδ1).mul_right _ |>.comp_injective
      (add_left_injective 1)
  rw [value_grim u hδ0 hδ1, value, hs.tsum_eq_zero_add]
  simp only [ps, p0, pow_zero, one_mul, pow_succ, mul_comm _ δ, mul_assoc, tsum_mul_left,
    tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1]
  rw [div_lt_iff₀ h1]
  have : δ * ((1 - δ)⁻¹ * u i astar) * (1 - δ) = δ * u i astar := by field_simp
  nlinarith

/-- **Nash-reversion folk theorem**: if the target profile `a` gives `i` strictly more than the
stage equilibrium `a⋆`, grim trigger is an equilibrium for all `δ` close enough to `1`. -/
theorem folk (u : ι → (∀ j, A j) → ℝ) (a astar : ∀ j, A j) (hN : IsNash u astar) (i : ι)
    {B d : ℝ} (hB : ∀ p, |u i p| ≤ B) (hd : ∀ b, u i (Function.update a i b) ≤ d)
    (hgain : u i astar < u i a) :
    ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 → 0 ≤ δ → ∀ τ,
      value u δ (dev a astar i τ) i ≤ value u δ (grim a astar) i := by
  have hda : u i a ≤ d := by simpa using hd (a i)
  refine ⟨(d - u i a) / (d - u i astar), ?_, fun δ hδ hδ1 hδ0 τ => ?_⟩
  · rw [div_lt_one (by linarith)]; linarith
  · refine grim_nash u hδ0 hδ1 a astar hN i hB hd ?_ τ
    rw [div_le_iff₀ (by linarith)] at hδ
    nlinarith

/-- **Prisoner's dilemma**: with temptation `T`, reward `R` and punishment `P`, `T > R > P`,
grim-trigger cooperation is sustainable iff `δ ≥ (T - R) / (T - P)`. -/
theorem pd_iff {T R P δ : ℝ} (hTR : R < T) (hRP : P < R) :
    (1 - δ) * T + δ * P ≤ R ↔ (T - R) / (T - P) ≤ δ := by
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

end RepeatedGame
