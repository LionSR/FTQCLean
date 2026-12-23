/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Potential games, congestion games and the price of anarchy

A finite game has players `N`, strategy sets `σ i`, and costs `c i p` of profiles
`p : ∀ i, σ i`. A profile is a **pure Nash equilibrium** (`Congestion.IsNash`) if no player can
lower its cost by a unilateral deviation. A function `Φ` on profiles is an **exact potential**
(`Congestion.IsPotential`) if every unilateral deviation changes the deviator's cost by exactly
the change of `Φ`.

* `Congestion.exists_nash` (Monderer–Shapley 1996): a game with an exact potential has a pure
  Nash equilibrium (any minimiser of `Φ`).
* `Congestion.improvement_path_length`: every improvement path is shorter than the number of
  profiles, so best-response dynamics terminate.

In a **congestion game** (`Congestion.cost`) each strategy is a set of resources, and a
player pays `∑_{e ∈ strategy} d_e(load e)`.

* `Congestion.isPotential_rosenthal` (**Rosenthal 1973**): `Φ p = ∑_e ∑_{k=1}^{load e} d_e(k)`
  is an exact potential; hence congestion games always have pure Nash equilibria.
* `Congestion.price_of_anarchy` (Awerbuch–Azar–Epstein 2005, Christodoulou–Koutsoupias 2005):
  with affine costs `d_e(n) = a_e n + b_e`, `a_e, b_e ≥ 0`, every pure Nash equilibrium has
  social cost at most `5/2` times that of any profile. The proof is Roughgarden's smoothness
  argument (`Congestion.smooth`), based on `y (z + 1) ≤ 5/3 y² + 1/3 z²` for naturals
  (`Congestion.key_ineq`).

## References

* R. W. Rosenthal, *A class of games possessing pure-strategy Nash equilibria*, Int. J. Game
  Theory 2 (1973).
* D. Monderer, L. S. Shapley, *Potential games*, Games Econ. Behav. 14 (1996).
* G. Christodoulou, E. Koutsoupias, *The price of anarchy of finite congestion games*,
  STOC 2005.
* T. Roughgarden, *Intrinsic robustness of the price of anarchy*, J. ACM 62 (2015).
-/

open Finset Function

namespace Congestion

variable {N : Type*} [Fintype N] [DecidableEq N] {σ : N → Type*}

section Games

/-- Pure Nash equilibrium. -/
def IsNash (c : N → (∀ i, σ i) → ℝ) (p : ∀ i, σ i) : Prop :=
  ∀ i (s : σ i), c i p ≤ c i (update p i s)

/-- Exact potential. -/
def IsPotential (c : N → (∀ i, σ i) → ℝ) (Φ : (∀ i, σ i) → ℝ) : Prop :=
  ∀ p i (s : σ i), c i (update p i s) - c i p = Φ (update p i s) - Φ p

variable [∀ i, Fintype (σ i)]

omit [Fintype N] [∀ i, Fintype (σ i)] in
/-- **Potential games have pure Nash equilibria.** -/
theorem exists_nash [Finite N] [∀ i, Finite (σ i)] [∀ i, Nonempty (σ i)]
    {c : N → (∀ i, σ i) → ℝ} {Φ : (∀ i, σ i) → ℝ}
    (hΦ : IsPotential c Φ) : ∃ p, IsNash c p := by
  have := Fintype.ofFinite N
  have : ∀ i, Fintype (σ i) := fun i => Fintype.ofFinite _
  obtain ⟨p, -, hp⟩ := exists_min_image univ Φ univ_nonempty
  refine ⟨p, fun i s => ?_⟩
  have h1 := hp (update p i s) (mem_univ _)
  have h2 := hΦ p i s
  linarith

/-- A strictly improving unilateral deviation. -/
def IsImprovingStep (c : N → (∀ i, σ i) → ℝ) (p q : ∀ i, σ i) : Prop :=
  ∃ i, ∃ s : σ i, q = update p i s ∧ c i q < c i p

/-- **Improvement paths are finite**: a path of `L` strictly improving moves visits `L + 1`
distinct profiles. -/
theorem improvement_path_length {c : N → (∀ i, σ i) → ℝ} {Φ : (∀ i, σ i) → ℝ}
    (hΦ : IsPotential c Φ) (L : ℕ) (path : Fin (L + 1) → ∀ i, σ i)
    (h : ∀ k : Fin L, IsImprovingStep c (path k.castSucc) (path k.succ)) :
    L + 1 ≤ Fintype.card (∀ i, σ i) := by
  have hanti : StrictAnti (Φ ∘ path) := by
    refine Fin.strictAnti_iff_succ_lt.mpr fun k => ?_
    obtain ⟨i, s, hq, hlt⟩ := h k
    have := hΦ (path k.castSucc) i s
    rw [← hq] at this
    simp only [comp_apply]
    linarith
  have := Fintype.card_le_of_injective path hanti.injective.of_comp
  simpa using this

end Games

section CongestionGame

variable {E : Type*} [Fintype E] [DecidableEq E] (res : ∀ i, σ i → Finset E) (d : E → ℕ → ℝ)

/-- Number of players using resource `e`. -/
def load (p : ∀ i, σ i) (e : E) : ℕ := ∑ j, if e ∈ res j (p j) then 1 else 0

/-- Number of players other than `i` using `e`. -/
def loadOther (p : ∀ i, σ i) (i : N) (e : E) : ℕ :=
  ∑ j ∈ univ.erase i, if e ∈ res j (p j) then 1 else 0

/-- The cost of player `i`. -/
def cost (i : N) (p : ∀ i, σ i) : ℝ := ∑ e ∈ res i (p i), d e (load res p e)

/-- `F_e(n) = d_e(1) + ⋯ + d_e(n)`. -/
def F (e : E) (n : ℕ) : ℝ := ∑ k ∈ range n, d e (k + 1)

/-- Rosenthal's potential. -/
def rosenthal (p : ∀ i, σ i) : ℝ := ∑ e, F d e (load res p e)

omit [Fintype E] in
theorem load_eq (p : ∀ i, σ i) (i : N) (e : E) :
    load res p e = loadOther res p i e + if e ∈ res i (p i) then 1 else 0 := by
  rw [load, ← add_sum_erase univ (fun j => if e ∈ res j (p j) then 1 else 0) (mem_univ i),
    add_comm]
  rfl

omit [Fintype E] in
theorem loadOther_update (p : ∀ i, σ i) (i : N) (s : σ i) (e : E) :
    loadOther res (update p i s) i e = loadOther res p i e :=
  sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]

/-- The potential splits as (a term independent of player `i`) + (cost of `i`). -/
theorem rosenthal_split (p : ∀ i, σ i) (i : N) :
    rosenthal res d p = ∑ e, F d e (loadOther res p i e) + cost res d i p := by
  have h : ∀ e, F d e (load res p e) = F d e (loadOther res p i e) +
      if e ∈ res i (p i) then d e (load res p e) else 0 := by
    intro e
    rw [load_eq res p i e]
    split_ifs with he
    · simp only [F, sum_range_succ]
    · simp only [add_zero]
  simp only [rosenthal, h, sum_add_distrib, sum_ite_mem, univ_inter, cost]

/-- **Rosenthal's theorem**: congestion games are exact potential games. -/
theorem isPotential_rosenthal : IsPotential (cost res d) (rosenthal res d) := by
  intro p i s
  rw [rosenthal_split res d p i, rosenthal_split res d (update p i s) i]
  simp only [loadOther_update]
  ring

omit [Fintype E] in
/-- Congestion games have pure Nash equilibria. -/
theorem exists_nash_congestion [Finite E] [∀ i, Finite (σ i)] [∀ i, Nonempty (σ i)] :
    ∃ p, IsNash (cost res d) p := by
  have := Fintype.ofFinite E
  exact exists_nash (isPotential_rosenthal res d)

omit [DecidableEq N] in
/-- Double counting: `∑ᵢ ∑_{e ∈ pᵢ} g e = ∑_e load(e) g e`. -/
theorem sum_res (p : ∀ i, σ i) (g : E → ℝ) :
    ∑ i, ∑ e ∈ res i (p i), g e = ∑ e, (load res p e : ℝ) * g e := by
  calc ∑ i, ∑ e ∈ res i (p i), g e = ∑ i, ∑ e, if e ∈ res i (p i) then g e else 0 := by
        simp only [sum_ite_mem, univ_inter]
    _ = ∑ e, ∑ i, if e ∈ res i (p i) then g e else 0 := sum_comm
    _ = ∑ e, (load res p e : ℝ) * g e := by
        simp only [load, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul,
          ite_mul, one_mul, zero_mul]

/-- Social cost. -/
def socialCost (p : ∀ i, σ i) : ℝ := ∑ i, cost res d i p

omit [DecidableEq N] in
theorem socialCost_eq (p : ∀ i, σ i) :
    socialCost res d p = ∑ e, (load res p e : ℝ) * d e (load res p e) := by
  rw [socialCost]
  exact sum_res res p fun e => d e (load res p e)

/-- **Key inequality**: `y (z + 1) ≤ 5/3 y² + 1/3 z²` for naturals `y, z`. -/
theorem key_ineq (y z : ℕ) : (y : ℝ) * (z + 1) ≤ 5 / 3 * (y : ℝ) ^ 2 + 1 / 3 * (z : ℝ) ^ 2 := by
  have hz : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  rcases Nat.lt_or_ge y 2 with h | h
  · interval_cases y
    · simp only [Nat.cast_zero, zero_mul]
      positivity
    · simp only [Nat.cast_one]
      rcases Nat.lt_or_ge z 2 with h' | h'
      · interval_cases z <;> norm_num
      · have h2 : (2 : ℝ) ≤ z := by exact_mod_cast h'
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z - 1) (by linarith : (0 : ℝ) ≤ z - 2)]
  · have h2 : (2 : ℝ) ≤ y := by exact_mod_cast h
    nlinarith [sq_nonneg (2 * (z : ℝ) - 3 * y),
      mul_nonneg hy (by linarith : (0 : ℝ) ≤ 11 * y - 12)]

variable {res} {d}

omit [Fintype E] in
theorem load_update_le (p : ∀ i, σ i) (i : N) (s : σ i) (e : E) (he : e ∈ res i s) :
    load res (update p i s) e ≤ load res p e + 1 := by
  have h1 := load_eq res (update p i s) i e
  rw [loadOther_update, update_self] at h1
  simp only [he, ↓reduceIte] at h1
  have h2 := load_eq res p i e
  have h3 : loadOther res p i e ≤ load res p e := by rw [h2]; omega
  omega

omit [Fintype E] in
/-- **Smoothness** of affine congestion games: for all profiles `p, q`,
`∑ᵢ cᵢ(qᵢ, p₋ᵢ) ≤ 5/3 C(q) + 1/3 C(p)`. -/
theorem smooth [Finite E] (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hd : ∀ e n, d e n = a e * n + b e) (p q : ∀ i, σ i) :
    ∑ i, cost res d i (update p i (q i)) ≤
      5 / 3 * socialCost res d q + 1 / 3 * socialCost res d p := by
  have := Fintype.ofFinite E
  have hdev : ∀ i, cost res d i (update p i (q i)) ≤
      ∑ e ∈ res i (q i), d e (load res p e + 1) := by
    intro i
    rw [cost, update_self]
    refine sum_le_sum fun e he => ?_
    rw [hd, hd]
    have := load_update_le p i (q i) e he
    have : (load res (update p i (q i)) e : ℝ) ≤ (load res p e + 1 : ℕ) := by exact_mod_cast this
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (ha e)]
  calc ∑ i, cost res d i (update p i (q i))
      ≤ ∑ i, ∑ e ∈ res i (q i), d e (load res p e + 1) := sum_le_sum fun i _ => hdev i
    _ = ∑ e, (load res q e : ℝ) * d e (load res p e + 1) := sum_res res q _
    _ ≤ ∑ e, (5 / 3 * ((load res q e : ℝ) * d e (load res q e)) +
          1 / 3 * ((load res p e : ℝ) * d e (load res p e))) := by
        refine sum_le_sum fun e _ => ?_
        rw [hd, hd, hd]
        have hk := key_ineq (load res q e) (load res p e)
        have hy : (0 : ℝ) ≤ load res q e := Nat.cast_nonneg _
        have hz : (0 : ℝ) ≤ load res p e := Nat.cast_nonneg _
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hk (ha e), mul_nonneg hy (hb e),
          mul_nonneg hz (hb e)]
    _ = 5 / 3 * socialCost res d q + 1 / 3 * socialCost res d p := by
        rw [socialCost_eq, socialCost_eq, sum_add_distrib, mul_sum, mul_sum]

omit [Fintype E] in
/-- **Price of anarchy `5/2`** for affine congestion games: every pure Nash equilibrium `p`
costs at most `5/2` times any profile `q` (in particular the optimum). -/
theorem price_of_anarchy [Finite E] (a b : E → ℝ) (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hd : ∀ e n, d e n = a e * n + b e) {p : ∀ i, σ i} (hp : IsNash (cost res d) p)
    (q : ∀ i, σ i) : socialCost res d p ≤ 5 / 2 * socialCost res d q := by
  have h1 : socialCost res d p ≤ ∑ i, cost res d i (update p i (q i)) :=
    sum_le_sum fun i _ => hp i (q i)
  have h2 := smooth (res := res) a b ha hb hd p q
  linarith

end CongestionGame

end Congestion
