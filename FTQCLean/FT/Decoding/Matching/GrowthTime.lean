/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.ClusterAutomaton
import FTQCLean.FT.Decoding.Matching.PricedMatching
import FTQCLean.FT.Noise.TailBounds.EventProb
import FTQCLean.ForMathlib.Combinatorics.Walks.NonBacktrackingWords
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The growth time of minimum-weight perfect matching is logarithmic

A primal-dual matching algorithm with uniform growth (sparse blossom, parity blossom) lets the
region of every unmatched defect grow at unit speed. At time `τ` its state is an optimum of
the matching problem in which an unmatched defect costs `τ` (`MatchingGrowth.IsPricedOpt`; the
dual certificate is in `FTQCLean/FT/Decoding/Matching/GrowthState.lean`). Hence a defect that is
unmatched at time `τ` is a free vertex of such an optimum. `freeTime` is the supremum of
these `τ` for a given vertex, over all errors inside the fault set and all optima, and
`growthTime` is the supremum over all vertices. They bound the growth of every such algorithm,
whatever its rule for ties.

## Main results

Let the faults be local stochastic, let the rate of the edge `e` be at most `exp (-θ ℓ e)`, where
`ℓ e ≥ 0` is its length, and write `x e = 2 exp (-θ ℓ e / 2)`. Suppose that for some `ρ < 1`
the sum of `x e / (ρ + x e)` over the edges at each vertex that is not open is at most `1`. For
equal lengths and rate `p = exp (-θ ℓ)` in a graph with degrees at most `Δ` this says
`2 (Δ - 1) √p ≤ ρ`: it is the condition of the usual path-counting proof of a threshold for
minimum-weight matching, with the same constant. The edges at an open vertex may have rates larger
by a constant factor `κ ≥ 1` (`openFactor`), because a path contains at most one of them.

* `sum_exp_freeTime_le`: `E exp (θ T_v / 2) ≤ 1 + 3 κ / (1 - ρ)` for the time `T_v` during which a
  given vertex can stay unmatched. The bound does not depend on the size of the graph.
* `sum_exp_growthTime_le`: `E exp (θ T / 2) ≤ 1 + 3 κ n / (1 - ρ)` for the whole growth, where `n`
  is the number of vertices.
* `prob_growthTime_ge_le`, `mean_growthTime_le`: so `T` exceeds `t` with probability at most
  `(1 + 3 κ n / (1 - ρ)) exp (-θ t / 2)`, and its mean is at most
  `(2 / θ) log (1 + 3 κ n / (1 - ρ)) = O(log n)`.

## Comparison with the sources

arXiv:2609.12262, Theorem 2, proves a mean parallel running time
`exp O(log log d · log log log d)` for sparse blossom on the rotated surface code below some
threshold, from a hierarchy of error clusters. Fowler, arXiv:1307.1740, argues that the
mean largest radius explored is `O(log L)` for rates so low that alternating trees form a
subcritical branching process (his estimate is a stick rate near `10⁻⁵`), and states that locality
up to the threshold is "highly likely, although not yet proven". The theorems here concern the
growth time in units of length, not the depth of a circuit that runs the algorithm. In exchange they
hold with explicit constants, for every detector graph, all edge lengths and local stochastic noise,
in the full range of rates of the path-counting threshold proof.
-/

open Finset Peeling UnionFind

namespace MatchingGrowth

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-! ### Counting walks -/

section Count

variable (ends O)

/-- The start of a dart, with every open vertex split into one copy for each dart that starts
there. -/
def start (j : E × Bool) : V ⊕ (E × Bool) :=
  if O (endOf ends j) then .inr j else .inl (endOf ends j)

/-- The dart `j` moves a walker from its start to its end; elsewhere it has weight `0`. -/
def move [DecidableEq E] (u : V ⊕ (E × Bool)) (j : E × Bool) : V ⊕ (E × Bool) :=
  if start ends O j = u then start ends O (ClusterAutomaton.mirror j) else start ends O j

/-- The weight of a dart for a walker at `u`. -/
noncomputable def dartWeight [DecidableEq E] (x : E → ℝ) (u : V ⊕ (E × Bool)) (j : E × Bool) : ℝ :=
  if start ends O j = u ∧ endOf ends j ≠ tgt ends j then x j.1 else 0

variable {ends O}

omit [DecidableEq V] [Fintype E] in
theorem endOf_rev (j : E × Bool) : endOf ends (ClusterAutomaton.mirror j) = tgt ends j := rfl

omit [DecidableEq V] [Fintype E] in
theorem tgt_rev (j : E × Bool) : tgt ends (ClusterAutomaton.mirror j) = endOf ends j := by
  rw [← endOf_rev, ClusterAutomaton.mirror_mirror]

omit [DecidableEq V] [Fintype E] in
theorem start_rev_ne {j : E × Bool} (h : endOf ends j ≠ tgt ends j) :
    start ends O (ClusterAutomaton.mirror j) ≠ start ends O j := by
  have hr : ClusterAutomaton.mirror j ≠ j := fun h' => by
      simpa [ClusterAutomaton.mirror] using congrArg Prod.snd h'
  unfold start
  rw [endOf_rev]
  split_ifs <;> simp [hr, h.symm]

omit [Fintype E] in
theorem dartWeight_symm [DecidableEq E] (x : E → ℝ) (u : V ⊕ (E × Bool)) (j : E × Bool) :
    dartWeight ends O x (move ends O u j) (ClusterAutomaton.mirror j) =
        dartWeight ends O x u j := by
  unfold dartWeight move
  rw [endOf_rev, tgt_rev]
  by_cases hl : endOf ends j ≠ tgt ends j
  · by_cases hu : start ends O j = u
    · simp [hu, hl, hl.symm, ClusterAutomaton.mirror]
    · simp [hu, start_rev_ne hl]
  · have hl' : ¬ tgt ends j ≠ endOf ends j := fun h => hl h.symm
    simp only [hl, hl', and_false, ite_false]

theorem sum_dartWeight_le [DecidableEq E] {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) {ρ : ℝ} (hρ : 0 < ρ)
    (hsum : ∀ v, ¬ O v → ∑ e with (ends e).1 = v ∨ (ends e).2 = v, x e / (ρ + x e) ≤ 1)
    (u : V ⊕ (E × Bool)) :
    ∑ j, dartWeight ends O x u j / (ρ + dartWeight ends O x u j) ≤ 1 := by
  have hterm : ∀ e, 0 ≤ x e / (ρ + x e) := fun e => by have := hx e; positivity
  have h0 : ∀ j, dartWeight ends O x u j / (ρ + dartWeight ends O x u j) =
      if start ends O j = u ∧ endOf ends j ≠ tgt ends j then x j.1 / (ρ + x j.1) else 0 := by
    intro j
    unfold dartWeight
    split_ifs <;> simp
  rw [sum_congr rfl fun j _ => h0 j, ← sum_filter]
  rcases u with v | i
  · by_cases hv : O v
    · rw [filter_false_of_mem, sum_empty]
      · exact zero_le_one
      · rintro j - ⟨hj, -⟩
        unfold start at hj
        split_ifs at hj with h
        exact h (Sum.inl.inj hj ▸ hv)
    · refine le_trans ?_ (hsum v hv)
      have hmem : ∀ j ∈ univ.filter fun j => start ends O j = .inl v ∧ endOf ends j ≠ tgt ends j,
          endOf ends j = v ∧ endOf ends j ≠ tgt ends j := by
        intro j hj
        obtain ⟨-, hj, hl⟩ := mem_filter.1 hj
        refine ⟨?_, hl⟩
        unfold start at hj
        split_ifs at hj
        exact Sum.inl.inj hj
      have hinj : Set.InjOn (Prod.fst : E × Bool → E) ((univ.filter fun j =>
          start ends O j = .inl v ∧ endOf ends j ≠ tgt ends j : Finset (E × Bool)) :
            Set (E × Bool)) := by
        rintro ⟨e, b⟩ hb ⟨e', b'⟩ hb' (rfl : e = e')
        obtain ⟨h1, h2⟩ := hmem _ hb
        obtain ⟨h3, h4⟩ := hmem _ hb'
        by_contra hne
        have : b' = !b := by
          cases b <;> cases b' <;> simp_all
        subst this
        exact h2 (h1.trans h3.symm)
      rw [← sum_image (f := fun e => x e / (ρ + x e)) hinj]
      refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => hterm e
      obtain ⟨⟨e, b⟩, hj, rfl⟩ := mem_image.1 he
      have h := (hmem _ hj).1
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      cases b
      · exact Or.inl h
      · exact Or.inr h
  · have hsub : (univ.filter fun j => start ends O j = .inr i ∧ endOf ends j ≠ tgt ends j) ⊆
        {i} := by
      intro j hj
      obtain ⟨-, hj, -⟩ := mem_filter.1 hj
      unfold start at hj
      split_ifs at hj
      exact mem_singleton.2 (Sum.inr.inj hj)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hterm j.1).trans ?_
    rw [sum_singleton]
    have := hx i.1
    exact div_le_one_of_le₀ (by linarith) (by linarith)

omit [Fintype E] in
/-- The weight of a walk is the product of the weights of its edges. -/
theorem weight_eq_of_isWalk [DecidableEq E] (x : E → ℝ) {l : List (E × Bool)} {v w : V}
    (hl : IsWalk ends O v l w) (hv : ¬ O v) :
    NBWord.weight (move ends O) (dartWeight ends O x) (.inl v) l = (l.map fun j => x j.1).prod := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨h1, -, h3, h4⟩ := hl
    have hs : start ends O j = .inl v := by simp [start, h1, hv]
    have hw : dartWeight ends O x (.inl v) j = x j.1 := by simp [dartWeight, hs, h3]
    have hm : move ends O (.inl v) j = start ends O (ClusterAutomaton.mirror j) := by
        simp [move, hs]
    rw [NBWord.weight, hw, hm, List.map_cons, List.prod_cons]
    congr 1
    by_cases ht : O (tgt ends j)
    · cases l with
      | nil => rfl
      | cons i l => exact absurd ht h4.2.1
    · have : start ends O (ClusterAutomaton.mirror j) = .inl (tgt ends j) := by
          simp [start, endOf_rev, ht]
      rw [this]
      exact ih h4 ht

omit [DecidableEq V] in
theorem mem_words_of_nodup [DecidableEq E] {l : List (E × Bool)} (h : (l.map Prod.fst).Nodup) :
    l ∈ NBWord.words ClusterAutomaton.mirror l.length := by
  refine NBWord.mem_words.2 ⟨rfl, ?_⟩
  have h1 : (l.map Prod.fst).IsChain (· ≠ ·) := h.isChain
  rw [List.isChain_map] at h1
  exact h1.imp fun i j hij h => hij (by rw [h]; rfl)

open Classical in
/-- The nonempty walks from `v` without repeated edges. -/
noncomputable def walksFrom (ends : E → V × V) (O : V → Prop) (v : V) :
    Finset (List (E × Bool)) :=
  ((range (Fintype.card E)).biUnion fun n => NBWord.words ClusterAutomaton.mirror (n + 1)).filter
      fun l =>
    (l.map Prod.fst).Nodup ∧ ∃ w, IsWalk ends O v l w

omit [DecidableEq V] [DecidablePred O] in
theorem mem_walksFrom {v : V} {l : List (E × Bool)} :
    l ∈ walksFrom ends O v ↔ l ≠ [] ∧ (l.map Prod.fst).Nodup ∧ ∃ w, IsWalk ends O v l w := by
  classical
  unfold walksFrom
  rw [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨⟨n, -, hn⟩, h⟩
    refine ⟨?_, h⟩
    rintro rfl
    simpa using (NBWord.mem_words.1 hn).1
  · rintro ⟨hne, hnd, h⟩
    have hpos : 0 < l.length := List.length_pos_iff.2 hne
    have hle : l.length ≤ Fintype.card E := by
      have := hnd.length_le_card
      rwa [List.length_map] at this
    refine ⟨⟨l.length - 1, mem_range.2 (by omega), ?_⟩, hnd, h⟩
    convert mem_words_of_nodup hnd using 2
    omega

omit [DecidablePred O] in
/-- **The weighted number of walks from a vertex** is at most `(ρ + X) / (1 - ρ)`. -/
theorem sum_walksFrom_le {x : E → ℝ} {X : ℝ} (hx : ∀ e, 0 ≤ x e) (hX : ∀ e, x e ≤ X)
    (hX0 : 0 ≤ X) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ v, ¬ O v → ∑ e with (ends e).1 = v ∨ (ends e).2 = v, x e / (ρ + x e) ≤ 1)
    {v : V} (hv : ¬ O v) :
    ∑ l ∈ walksFrom ends O v, (l.map fun j => x j.1).prod ≤ (ρ + X) / (1 - ρ) := by
  classical
  have hw0 : ∀ u j, 0 ≤ dartWeight ends O x u j := fun u j => by
    unfold dartWeight; split_ifs <;> [exact hx _; exact le_rfl]
  have hwX : ∀ u j, ρ + dartWeight ends O x u j ≤ ρ + X := fun u j => by
    unfold dartWeight; split_ifs <;> [exact add_le_add_right (hX _) _; linarith]
  have hnn : ∀ (l : List (E × Bool)) (u : V ⊕ (E × Bool)),
      0 ≤ NBWord.weight (move ends O) (dartWeight ends O x) u l := by
    intro l
    induction l with
    | nil => intro; exact zero_le_one
    | cons j l ih => intro u; exact mul_nonneg (hw0 u j) (ih _)
  calc ∑ l ∈ walksFrom ends O v, (l.map fun j => x j.1).prod
      = ∑ l ∈ walksFrom ends O v,
          NBWord.weight (move ends O) (dartWeight ends O x) (.inl v) l := by
        refine sum_congr rfl fun l hl => ?_
        obtain ⟨-, -, w, hw⟩ := mem_walksFrom.1 hl
        exact (weight_eq_of_isWalk x hw hv).symm
    _ ≤ ∑ l ∈ (range (Fintype.card E)).biUnion fun n => NBWord.words ClusterAutomaton.mirror
        (n + 1),
          NBWord.weight (move ends O) (dartWeight ends O x) (.inl v) l :=
        sum_le_sum_of_subset_of_nonneg (by unfold walksFrom; convert filter_subset _ _)
          fun l _ _ => hnn l _
    _ ≤ ∑ n ∈ range (Fintype.card E), ∑ l ∈ NBWord.words ClusterAutomaton.mirror (n + 1),
          NBWord.weight (move ends O) (dartWeight ends O x) (.inl v) l :=
        (sum_biUnion fun a _ b _ hab => disjoint_left.2 fun l ha hb => hab (by
          have h1 := (NBWord.mem_words.1 ha).1
          have h2 := (NBWord.mem_words.1 hb).1
          omega)).le
    _ ≤ ∑ n ∈ range (Fintype.card E), (ρ + X) * ρ ^ n :=
        sum_le_sum fun n _ => NBWord.sum_words_le hw0 (dartWeight_symm x) hρ
          (sum_dartWeight_le hx hρ hsum) (by positivity) hwX n _
    _ = (ρ + X) * ∑ n ∈ range (Fintype.card E), ρ ^ n := by rw [mul_sum]
    _ ≤ (ρ + X) * (1 - ρ)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← tsum_geometric_of_lt_one hρ.le hρ1]
        exact (summable_geometric_of_lt_one hρ.le hρ1).sum_le_tsum _ fun n _ => by positivity
    _ = (ρ + X) / (1 - ρ) := (div_eq_mul_inv _ _).symm

end Count

/-! ### The exponential moment of one walk -/

section Moment

variable [DecidableEq E]

/-- The gain of the edge set `K`: its length on faults minus its length off faults. -/
def gain (ℓ : E → ℝ) (Φ K : Finset E) : ℝ :=
  ∑ e ∈ K with e ∈ Φ, ℓ e - ∑ e ∈ K with e ∉ Φ, ℓ e

/-- If the rate of `e` is at most `b e exp (-θ ℓ e)` with `b e ≥ 1`, then
`E exp (θ gain(K) / 2) ≤ ∏ b e · 2 exp (-θ ℓ e / 2)`. -/
theorem sum_exp_gain_le {w : Finset E → ℝ} {p : E → ℝ} (hw : IsLocalStochastic w p)
    (hp0 : ∀ e, 0 ≤ p e) {ℓ b : E → ℝ} {θ : ℝ} (hb : ∀ e, 1 ≤ b e)
    (hp : ∀ e, p e ≤ b e * Real.exp (-(θ * ℓ e))) (K : Finset E) :
    ∑ Φ, w Φ * Real.exp (θ / 2 * gain ℓ Φ K) ≤
      (∏ e ∈ K, b e) * ∏ e ∈ K, 2 * Real.exp (-(θ * ℓ e / 2)) := by
  set a : Finset E → ℝ := fun A =>
    (∏ e ∈ A, Real.exp (θ * ℓ e / 2)) * ∏ e ∈ K \ A, Real.exp (-(θ * ℓ e / 2)) with ha
  have ha0 : ∀ A, 0 ≤ a A := fun A =>
    mul_nonneg (prod_nonneg fun _ _ => (Real.exp_pos _).le)
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have h1 : ∀ Φ, Real.exp (θ / 2 * gain ℓ Φ K) = a (K.filter (· ∈ Φ)) := by
    intro Φ
    rw [ha]
    simp only
    rw [← filter_not, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    unfold gain
    rw [mul_sub, mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> exact sum_congr rfl fun e _ => by ring
  calc ∑ Φ, w Φ * Real.exp (θ / 2 * gain ℓ Φ K)
      ≤ ∑ Φ, ∑ A ∈ K.powerset, if A ⊆ Φ then w Φ * a A else 0 := by
        refine sum_le_sum fun Φ _ => ?_
        rw [h1]
        have hmem : K.filter (· ∈ Φ) ∈ K.powerset := mem_powerset.2 (filter_subset _ _)
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun A =>
          if A ⊆ Φ then w Φ * a A else 0) (fun A _ => ?_) hmem)
        · exact (ite_eq_left (fun e he => (mem_filter.1 he).2 : K.filter (· ∈ Φ) ⊆ Φ)).symm
        · split_ifs
          · exact mul_nonneg (hw.nonneg Φ) (ha0 A)
          · exact le_rfl
    _ = ∑ A ∈ K.powerset, (∑ Φ with A ⊆ Φ, w Φ) * a A := by
        rw [sum_comm]
        refine sum_congr rfl fun A _ => ?_
        rw [← sum_filter, sum_mul]
    _ ≤ ∑ A ∈ K.powerset, (∏ e ∈ K, b e) * ∏ e ∈ K, Real.exp (-(θ * ℓ e / 2)) := by
        refine sum_le_sum fun A hA => ?_
        have hAK := mem_powerset.1 hA
        have hbA : ∏ e ∈ A, b e ≤ ∏ e ∈ K, b e :=
          prod_le_prod_of_subset_of_one_le₀ hAK (fun e _ => zero_le_one.trans (hb e))
            fun e _ _ => hb e
        have hE : (∏ e ∈ A, Real.exp (-(θ * ℓ e))) * a A = ∏ e ∈ K, Real.exp (-(θ * ℓ e / 2)) := by
          rw [ha]
          simp only
          rw [← mul_assoc, ← prod_mul_distrib, ← prod_sdiff hAK, mul_comm]
          congr 1
          refine prod_congr rfl fun e _ => ?_
          rw [← Real.exp_add]
          congr 1
          ring
        calc (∑ Φ with A ⊆ Φ, w Φ) * a A
            ≤ ((∏ e ∈ A, b e) * ∏ e ∈ A, Real.exp (-(θ * ℓ e))) * a A := by
              refine mul_le_mul_of_nonneg_right ((hw.sum_superset_le A).trans ?_) (ha0 A)
              rw [← prod_mul_distrib]
              exact prod_le_prod₀ (fun e _ => hp0 e) fun e _ => hp e
          _ = (∏ e ∈ A, b e) * ∏ e ∈ K, Real.exp (-(θ * ℓ e / 2)) := by rw [mul_assoc, hE]
          _ ≤ _ := mul_le_mul_of_nonneg_right hbA (prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = (∏ e ∈ K, b e) * ∏ e ∈ K, 2 * Real.exp (-(θ * ℓ e / 2)) := by
        rw [sum_const, card_powerset, nsmul_eq_mul, prod_mul_distrib, prod_const]
        push_cast
        ring

variable (ends O) in
/-- The factor `κ` for the edges at an open vertex and `1` for all others. -/
def openFactor (κ : ℝ) (e : E) : ℝ := if O (ends e).1 ∨ O (ends e).2 then κ else 1

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Only the last edge of a walk can end at an open vertex. -/
theorem prod_openFactor_le {κ : ℝ} (hκ : 1 ≤ κ) {l : List (E × Bool)} {v w : V}
    (hl : IsWalk ends O v l w) : (l.map fun j => openFactor ends O κ j.1).prod ≤ κ := by
  induction l generalizing v with
  | nil => exact hκ
  | cons j l ih =>
    obtain ⟨h1, h2, -, h4⟩ := hl
    rw [List.map_cons, List.prod_cons]
    have hj : openFactor ends O κ j.1 = if O (tgt ends j) then κ else 1 := by
      obtain ⟨e, b⟩ := j
      unfold openFactor
      subst h1
      cases b
      · exact if_congr (or_iff_right h2) rfl rfl
      · exact if_congr (or_iff_left h2) rfl rfl
    rw [hj]
    split_ifs with ht
    · cases l with
      | nil => simp
      | cons i l => exact absurd ht h4.2.1
    · rw [one_mul]
      exact ih h4

end Moment

/-! ### The time a vertex stays free, and the growth time -/

section Time

variable [Fintype V]

variable (ends O) in
/-- The time during which `v` can stay unmatched if the faults are `Φ`: the supremum of the prices
`τ ≥ 0` for which `v` is a free vertex of a priced optimum for some error inside `Φ`. -/
noncomputable def freeTime (ℓ : E → ℝ) (Φ : Finset E) (v : V) : ℝ :=
  sSup {τ | 0 ≤ τ ∧ ∃ z c : E → F2, (∀ e, z e ≠ 0 → e ∈ Φ) ∧
    IsPricedOpt ends O ℓ τ (relBd ends O z) c ∧ v ∈ free ends O (relBd ends O z) c}

variable (ends O) in
/-- The growth time if the faults are `Φ`: the supremum of the prices `τ ≥ 0` for which some
priced optimum has a free vertex, for some error inside `Φ`. -/
noncomputable def growthTime (ℓ : E → ℝ) (Φ : Finset E) : ℝ :=
  sSup {τ | 0 ≤ τ ∧ ∃ z c : E → F2, (∀ e, z e ≠ 0 → e ∈ Φ) ∧
    IsPricedOpt ends O ℓ τ (relBd ends O z) c ∧ (free ends O (relBd ends O z) c).Nonempty}

/-- A vertex that is free at the price `τ` starts a walk of gain at least `τ`. -/
theorem exists_gain_of_free [DecidableEq E] {ℓ : E → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {Φ : Finset E} {τ : ℝ}
    (hτ : 0 ≤ τ) {z c : E → F2} (hz : ∀ e, z e ≠ 0 → e ∈ Φ)
    (hc : IsPricedOpt ends O ℓ τ (relBd ends O z) c) {v : V}
    (hv : v ∈ free ends O (relBd ends O z) c) :
    ∃ l ∈ walksFrom ends O v, τ ≤ gain ℓ Φ (edgesOf l) := by
  obtain ⟨w, l, hl, hnd, hne, h⟩ := hc.exists_path hτ hv
  refine ⟨l, mem_walksFrom.2 ⟨hne, hnd, w, hl⟩, ?_⟩
  have h1 : ∑ e ∈ edgesOf l with z e ≠ 0, ℓ e ≤ ∑ e ∈ edgesOf l with e ∈ Φ, ℓ e :=
    sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun e _ he => hz e he) fun e _ _ => hℓ e
  have h2 : ∑ e ∈ edgesOf l with e ∉ Φ, ℓ e ≤ ∑ e ∈ edgesOf l with z e = 0, ℓ e :=
    sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun e _ he => by
      by_contra h'; exact he (hz e h')) fun e _ _ => hℓ e
  unfold gain
  linarith

omit [DecidableEq V] [Fintype E] [Fintype V] [DecidablePred O] in
private theorem exp_sSup_le {S : Set ℝ} {ι : Type*} {I : Finset ι} {g : ι → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (h : ∀ τ ∈ S, ∃ i ∈ I, τ ≤ g i) :
    Real.exp (θ / 2 * sSup S) ≤ 1 + ∑ i ∈ I, Real.exp (θ / 2 * g i) := by
  have hnn : 0 ≤ ∑ i ∈ I, Real.exp (θ / 2 * g i) := sum_nonneg fun _ _ => (Real.exp_pos _).le
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hnn
  have hI : I.Nonempty := by
    obtain ⟨τ, hτ⟩ := hS
    obtain ⟨i, hi, -⟩ := h τ hτ
    exact ⟨i, hi⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image I g hI
  have h1 : sSup S ≤ g i := csSup_le hS fun τ hτ => by
    obtain ⟨j, hj, hτj⟩ := h τ hτ
    exact hτj.trans (hmax j hj)
  calc Real.exp (θ / 2 * sSup S) ≤ Real.exp (θ / 2 * g i) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ ≤ ∑ i ∈ I, Real.exp (θ / 2 * g i) :=
        single_le_sum (f := fun i => Real.exp (θ / 2 * g i)) (fun _ _ => (Real.exp_pos _).le) hi
    _ ≤ _ := by linarith

theorem exp_freeTime_le [DecidableEq E] {ℓ : E → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {θ : ℝ} (hθ : 0 < θ)
    (Φ : Finset E) (v : V) :
    Real.exp (θ / 2 * freeTime ends O ℓ Φ v) ≤
      1 + ∑ l ∈ walksFrom ends O v, Real.exp (θ / 2 * gain ℓ Φ (edgesOf l)) :=
  exp_sSup_le hθ fun _ ⟨hτ, _, _, hz, hc, hv⟩ => exists_gain_of_free hℓ hτ hz hc hv

theorem exp_growthTime_le [DecidableEq E] {ℓ : E → ℝ} (hℓ : ∀ e, 0 ≤ ℓ e) {θ : ℝ} (hθ : 0 < θ)
    (Φ : Finset E) :
    Real.exp (θ / 2 * growthTime ends O ℓ Φ) ≤
      1 + ∑ v with ¬ O v, ∑ l ∈ walksFrom ends O v, Real.exp (θ / 2 * gain ℓ Φ (edgesOf l)) := by
  rw [sum_sigma' (univ.filter fun v => ¬ O v) (walksFrom ends O)
    fun _ l => Real.exp (θ / 2 * gain ℓ Φ (edgesOf l))]
  unfold growthTime
  refine exp_sSup_le (ι := Σ _ : V, List (E × Bool))
    (I := (univ.filter fun v => ¬ O v).sigma (walksFrom ends O))
    (g := fun i => gain ℓ Φ (edgesOf i.2)) hθ fun τ h => ?_
  obtain ⟨hτ, z, c, hz, hc, v, hv⟩ := h
  obtain ⟨l, hl, h⟩ := exists_gain_of_free hℓ hτ hz hc hv
  exact ⟨⟨v, l⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, not_open_of_mem_free hv⟩, hl⟩, h⟩

variable [DecidableEq E] {w : Finset E → ℝ} {p ℓ : E → ℝ} {θ ρ κ : ℝ}

omit [Fintype V] in
/-- The walks from a vertex have exponential moments of total at most `3 * κ / (1 - ρ)`. -/
theorem sum_walks_exp_gain_le (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e)
    (hℓ : ∀ e, 0 ≤ ℓ e) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hp : ∀ e, p e ≤ openFactor ends O κ e * Real.exp (-(θ * ℓ e))) (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    (hsum : ∀ v, ¬ O v → ∑ e with (ends e).1 = v ∨ (ends e).2 = v,
      2 * Real.exp (-(θ * ℓ e / 2)) / (ρ + 2 * Real.exp (-(θ * ℓ e / 2))) ≤ 1)
    {v : V} (hv : ¬ O v) :
    ∑ Φ, w Φ * ∑ l ∈ walksFrom ends O v, Real.exp (θ / 2 * gain ℓ Φ (edgesOf l)) ≤
      3 * κ / (1 - ρ) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  calc ∑ l ∈ walksFrom ends O v, ∑ Φ, w Φ * Real.exp (θ / 2 * gain ℓ Φ (edgesOf l))
      ≤ ∑ l ∈ walksFrom ends O v,
          κ * (l.map fun j => 2 * Real.exp (-(θ * ℓ j.1 / 2))).prod := by
        refine sum_le_sum fun l hl => ?_
        obtain ⟨-, hnd, u, hu⟩ := mem_walksFrom.1 hl
        refine (sum_exp_gain_le hw hp0 (fun e => ?_) hp _).trans ?_
        · unfold openFactor; split_ifs <;> [exact hκ; exact le_rfl]
        · rw [edgesOf, List.prod_toFinset _ hnd, List.prod_toFinset _ hnd, List.map_map,
            List.map_map]
          refine mul_le_mul_of_nonneg_right (prod_openFactor_le hκ hu)
            (List.prod_nonneg fun y hy => ?_)
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
          simp only [Function.comp_apply]
          positivity
    _ ≤ κ * ((ρ + 2) / (1 - ρ)) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine sum_walksFrom_le (x := fun e => 2 * Real.exp (-(θ * ℓ e / 2)))
          (fun e => by positivity) (fun e => ?_) zero_le_two hρ hρ1 hsum hv
        have : Real.exp (-(θ * ℓ e / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have := mul_nonneg hθ.le (hℓ e); linarith)
        linarith
    _ ≤ 3 * κ / (1 - ρ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)

/-- **A vertex stays unmatched for a time of order one**, with an exponential moment that does not
depend on the size of the graph. -/
theorem sum_exp_freeTime_le (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e)
    (hℓ : ∀ e, 0 ≤ ℓ e) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hp : ∀ e, p e ≤ openFactor ends O κ e * Real.exp (-(θ * ℓ e))) (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    (hsum : ∀ v, ¬ O v → ∑ e with (ends e).1 = v ∨ (ends e).2 = v,
      2 * Real.exp (-(θ * ℓ e / 2)) / (ρ + 2 * Real.exp (-(θ * ℓ e / 2))) ≤ 1) (v : V) :
    ∑ Φ, w Φ * Real.exp (θ / 2 * freeTime ends O ℓ Φ v) ≤ 1 + 3 * κ / (1 - ρ) := by
  classical
  by_cases hv : O v
  · have h0 : ∀ Φ, freeTime ends O ℓ Φ v = 0 := fun Φ => by
      unfold freeTime
      convert Real.sSup_empty using 2
      exact Set.eq_empty_of_forall_notMem fun τ ⟨_, _, _, _, _, h⟩ => not_open_of_mem_free h hv
    have : 0 ≤ 3 * κ / (1 - ρ) := div_nonneg (by linarith) (by linarith)
    simp_rw [h0, mul_zero, Real.exp_zero, mul_one]
    rw [hw.sum_eq_one]
    linarith
  · calc ∑ Φ, w Φ * Real.exp (θ / 2 * freeTime ends O ℓ Φ v)
        ≤ ∑ Φ, w Φ * (1 + ∑ l ∈ walksFrom ends O v,
            Real.exp (θ / 2 * gain ℓ Φ (edgesOf l))) :=
          sum_le_sum fun Φ _ => mul_le_mul_of_nonneg_left (exp_freeTime_le hℓ hθ Φ v) (hw.nonneg Φ)
      _ ≤ 1 + 3 * κ / (1 - ρ) := by
          simp_rw [mul_add, mul_one]
          rw [sum_add_distrib, hw.sum_eq_one]
          exact add_le_add_right (sum_walks_exp_gain_le hw hp0 hℓ hθ hκ hp hρ hρ1 hsum hv) _

/-- **Exponential moment of the growth time**: `E exp (θ T / 2) ≤ 1 + 3 κ n / (1 - ρ)`. -/
theorem sum_exp_growthTime_le (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e)
    (hℓ : ∀ e, 0 ≤ ℓ e) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hp : ∀ e, p e ≤ openFactor ends O κ e * Real.exp (-(θ * ℓ e))) (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    (hsum : ∀ v, ¬ O v → ∑ e with (ends e).1 = v ∨ (ends e).2 = v,
      2 * Real.exp (-(θ * ℓ e / 2)) / (ρ + 2 * Real.exp (-(θ * ℓ e / 2))) ≤ 1) :
    ∑ Φ, w Φ * Real.exp (θ / 2 * growthTime ends O ℓ Φ) ≤
      1 + 3 * κ * Fintype.card V / (1 - ρ) := by
  classical
  have h3 : 0 ≤ 3 * κ / (1 - ρ) := div_nonneg (by linarith) (by linarith)
  calc ∑ Φ, w Φ * Real.exp (θ / 2 * growthTime ends O ℓ Φ)
      ≤ ∑ Φ, w Φ * (1 + ∑ v with ¬ O v, ∑ l ∈ walksFrom ends O v,
          Real.exp (θ / 2 * gain ℓ Φ (edgesOf l))) :=
        sum_le_sum fun Φ _ => mul_le_mul_of_nonneg_left (exp_growthTime_le hℓ hθ Φ) (hw.nonneg Φ)
    _ = 1 + ∑ v with ¬ O v, ∑ Φ, w Φ * ∑ l ∈ walksFrom ends O v,
          Real.exp (θ / 2 * gain ℓ Φ (edgesOf l)) := by
        simp_rw [mul_add, mul_one]
        rw [sum_add_distrib, hw.sum_eq_one, sum_comm]
        simp_rw [mul_sum]
    _ ≤ 1 + ∑ v : V with ¬ O v, 3 * κ / (1 - ρ) :=
        add_le_add_right (sum_le_sum fun v hv =>
          sum_walks_exp_gain_le hw hp0 hℓ hθ hκ hp hρ hρ1 hsum (mem_filter.1 hv).2) _
    _ ≤ 1 + ∑ _v : V, 3 * κ / (1 - ρ) :=
        add_le_add_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => h3) _
    _ = 1 + 3 * κ * Fintype.card V / (1 - ρ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **The growth stops after a time `O(log n)` with high probability.** -/
theorem prob_growthTime_ge_le (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e)
    (hℓ : ∀ e, 0 ≤ ℓ e) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hp : ∀ e, p e ≤ openFactor ends O κ e * Real.exp (-(θ * ℓ e))) (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    (hsum : ∀ v, ¬ O v → ∑ e with (ends e).1 = v ∨ (ends e).2 = v,
      2 * Real.exp (-(θ * ℓ e / 2)) / (ρ + 2 * Real.exp (-(θ * ℓ e / 2))) ≤ 1) (t : ℝ) :
    eventProb w (fun Φ => t ≤ growthTime ends O ℓ Φ) ≤
      (1 + 3 * κ * Fintype.card V / (1 - ρ)) * Real.exp (-(θ * t / 2)) := by
  classical
  have h := sum_exp_growthTime_le (ends := ends) (O := O) hw hp0 hℓ hθ hκ hp hρ hρ1 hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [sum_mul, ← sum_filter_eq_eventProb]
  refine le_trans (sum_le_sum fun Φ hΦ => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun Φ _ _ => mul_nonneg (mul_nonneg (hw.nonneg Φ) (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_right (hw.nonneg Φ) (Real.one_le_exp ?_)
  have := mul_le_mul_of_nonneg_left (mem_filter.1 hΦ).2 hθ.le
  linarith

/-- **The mean growth time is `O(log n)`.** -/
theorem mean_growthTime_le (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e)
    (hℓ : ∀ e, 0 ≤ ℓ e) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hp : ∀ e, p e ≤ openFactor ends O κ e * Real.exp (-(θ * ℓ e))) (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    (hsum : ∀ v, ¬ O v → ∑ e with (ends e).1 = v ∨ (ends e).2 = v,
      2 * Real.exp (-(θ * ℓ e / 2)) / (ρ + 2 * Real.exp (-(θ * ℓ e / 2))) ≤ 1) :
    ∑ Φ, w Φ * growthTime ends O ℓ Φ ≤
      2 / θ * Real.log (1 + 3 * κ * Fintype.card V / (1 - ρ)) := by
  have h := sum_exp_growthTime_le (ends := ends) (O := O) hw hp0 hℓ hθ hκ hp hρ hρ1 hsum
  set M := 1 + 3 * κ * (Fintype.card V : ℝ) / (1 - ρ)
  have hM : 0 < M := by
    have : 0 ≤ 3 * κ * (Fintype.card V : ℝ) / (1 - ρ) := div_nonneg (mul_nonneg (by linarith)
      (Nat.cast_nonneg _)) (by linarith)
    positivity
  -- `y - log M + 1 ≤ exp y / M`
  have h1 : ∀ Φ, w Φ * (θ / 2 * growthTime ends O ℓ Φ - Real.log M + 1) ≤
      w Φ * Real.exp (θ / 2 * growthTime ends O ℓ Φ) / M := fun Φ => by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg Φ)
    have := Real.add_one_le_exp (θ / 2 * growthTime ends O ℓ Φ - Real.log M)
    rwa [Real.exp_sub, Real.exp_log hM] at this
  have h2 := sum_le_sum fun Φ (_ : Φ ∈ univ) => h1 Φ
  rw [← sum_div] at h2
  have h3 : ∑ Φ, w Φ * (θ / 2 * growthTime ends O ℓ Φ - Real.log M + 1) =
      θ / 2 * ∑ Φ, w Φ * growthTime ends O ℓ Φ - Real.log M + 1 := by
    have : ∀ Φ, w Φ * (θ / 2 * growthTime ends O ℓ Φ - Real.log M + 1) =
        θ / 2 * (w Φ * growthTime ends O ℓ Φ) + (1 - Real.log M) * w Φ := fun Φ => by ring
    rw [sum_congr rfl fun Φ _ => this Φ, sum_add_distrib, ← mul_sum, ← mul_sum, hw.sum_eq_one]
    ring
  have h4 := h2.trans ((div_le_one hM).2 h)
  rw [h3] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
  linarith

end Time

end MatchingGrowth
