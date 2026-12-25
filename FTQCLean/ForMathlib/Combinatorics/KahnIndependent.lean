/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Shearer

/-!
# Kahn's theorem on independent sets in regular bipartite graphs

Let `G` be a bipartite graph with sides `A` and `B`, where every `b ∈ B` has exactly `d`
neighbours and every `a ∈ A` has at least `d`. Then the number `i(G)` of independent sets
satisfies `i(G)^d ≤ (2^(d+1) - 1)^|B|`. For a `d`-regular bipartite graph on `n` vertices this
is Kahn's bound `i(G) ≤ (2^(d+1) - 1)^(n / 2d)`, attained by disjoint copies of `K_{d,d}`.

The proof is Kahn's entropy argument. Let `X = (X_A, X_B)` be the indicator vector of a uniform
random independent set. Then

* `H(X) ≤ H(X_A) + ∑_b H(X_b | X_A) ≤ H(X_A) + ∑_b H(X_b | X_{N(b)})`;
* by Shearer's lemma, `d · H(X_A) ≤ ∑_b H(X_{N(b)})`;
* for each `b`, `H(X_{N(b)}) + d · H(X_b | X_{N(b)}) ≤ log(2^(d+1) - 1)`, because `X_b` is forced
  to be `0` unless `X_{N(b)} = 0`.

## Main results

* `DiscreteEntropy.ent_pair_le_of_mem`: `H(Z, Y) ≤ H(Z) + E log |T(Z)|` if `Y ∈ T(Z)` a.s.
* `DiscreteEntropy.ent_add_mul_le_log`: a weighted Gibbs bound, for weights that are positive
  almost surely.
* `DiscreteEntropy.ent_pair_pi_le`: `H(K, Y) ≤ H(K) + ∑_b H(Y_b | K)`.
* `Kahn.card_indep_pow_le`: **Kahn's theorem**.
-/

open Finset Real

namespace DiscreteEntropy

variable {Ω U V : Type*} [Fintype Ω] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {r : Ω → ℝ}

/-- If `Y ∈ T(Z)` almost surely, then `H(Z, Y) ≤ H(Z) + E[log |T(Z)|]`. -/
theorem ent_pair_le_of_mem (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (Z : Ω → U) (Y : Ω → V)
    (T : U → Finset V) (hT : ∀ ω, 0 < r ω → Y ω ∈ T (Z ω)) :
    ent r (fun ω => (Z ω, Y ω)) ≤ ent r Z + ∑ ω, r ω * log #(T (Z ω)) := by
  set W : Ω → U × V := fun ω => (Z ω, Y ω) with hW
  let q : U × V → ℝ := fun t =>
    law r Z t.1 * (if t.2 ∈ T t.1 then 1 / (#(T t.1) : ℝ) else 0)
  have hq0 : ∀ t, 0 ≤ q t := fun t =>
    mul_nonneg (law_nonneg hr _ _) (by split_ifs <;> positivity)
  have hq1 : ∑ t, q t ≤ 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ u, ∑ v, q (u, v) ≤ ∑ u, law r Z u := sum_le_sum fun u _ => ?_
      _ = 1 := by rw [sum_law, hr1]
    simp only [q]
    rw [← mul_sum]
    refine mul_le_of_le_one_right (law_nonneg hr _ _) ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rcases (T u).eq_empty_or_nonempty with h | h
    · simp [h]
    · rw [mul_one_div_cancel (by exact_mod_cast h.card_pos.ne')]
  have hpos : ∀ ω, 0 < r ω → 0 < law r Z (Z ω) ∧ (0 : ℝ) < #(T (Z ω)) := fun ω h =>
    ⟨h.trans_le (le_law hr Z ω), by exact_mod_cast card_pos.2 ⟨_, hT ω h⟩⟩
  have hpq : ∀ t, 0 < law r W t → 0 < q t := by
    intro t ht
    obtain ⟨ω, rfl, hω⟩ := exists_of_law_pos ht
    obtain ⟨h1, h2⟩ := hpos ω hω
    simp only [q, W, hT ω hω, ↓reduceIte]
    positivity
  have key := gibbs (law_nonneg hr W) (by rw [sum_law, hr1]) hq0 hq1 hpq
  rw [sum_law_mul r W (fun t => log (q t))] at key
  have hsplit : ∑ ω, r ω * log (q (W ω)) =
      ∑ ω, r ω * log (law r Z (Z ω)) - ∑ ω, r ω * log #(T (Z ω)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hr ω).eq_or_lt with h | h
    · rw [← h]
      simp
    · obtain ⟨h1, h2⟩ := hpos ω h
      simp only [q, W, hT ω h, ↓reduceIte]
      rw [log_mul h1.ne' (by positivity), one_div, log_inv]
      ring
  rw [hsplit] at key
  have hZ := ent_eq r Z
  change H (law r W) ≤ _
  rw [hZ]
  simp only [mul_neg, sum_neg_distrib] at key ⊢
  linarith

/-- Weighted Gibbs bound with `c ≥ 0` and `c(Z) > 0` almost surely:
`H(Z) + d · E[log c(Z)] ≤ log ∑_u c(u)^d`. -/
theorem ent_add_mul_le_log (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (Z : Ω → U)
    (c : U → ℝ) (hc0 : ∀ u, 0 ≤ c u) (hc : ∀ ω, 0 < r ω → 0 < c (Z ω)) (d : ℕ) :
    ent r Z + d * ∑ ω, r ω * log (c (Z ω)) ≤ log (∑ u, c u ^ d) := by
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < r ω := by
    by_contra h
    push Not at h
    have : ∑ ω, r ω ≤ 0 := sum_nonpos fun ω _ => h ω
    linarith
  set M := ∑ u, c u ^ d with hMdef
  have hM : 0 < M := lt_of_lt_of_le (pow_pos (hc ω₀ hω₀) d)
    (single_le_sum (fun u _ => pow_nonneg (hc0 u) d) (mem_univ (Z ω₀)))
  have key := gibbs (law_nonneg hr Z) (by rw [sum_law, hr1]) (q := fun u => c u ^ d / M)
    (fun u => div_nonneg (pow_nonneg (hc0 u) d) hM.le)
    (le_of_eq (by rw [← sum_div, div_self hM.ne']))
    (fun u hu => by
      obtain ⟨ω, rfl, hω⟩ := exists_of_law_pos hu
      exact div_pos (pow_pos (hc ω hω) d) hM)
  rw [sum_law_mul r Z (fun u => log (c u ^ d / M))] at key
  have : ∀ ω, r ω * log (c (Z ω) ^ d / M) = d * (r ω * log (c (Z ω))) - r ω * log M := by
    intro ω
    rcases (hr ω).eq_or_lt with h | h
    · rw [← h]
      ring
    · rw [log_div (pow_pos (hc ω h) d).ne' hM.ne', log_pow]
      ring
  simp_rw [this] at key
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hr1] at key
  change H (law r Z) + _ ≤ _
  linarith

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Subadditivity of conditional entropy: `H(K, Y) ≤ H(K) + ∑_b H(Y_b | K)`. -/
theorem ent_pair_pi_le (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (K : Ω → U)
    (Y : Ω → B → V) :
    ent r (fun ω => (K ω, Y ω)) ≤
      ent r K + ∑ b, (ent r (fun ω => (K ω, Y ω b)) - ent r K) := by
  have gen : ∀ s : Finset B, ent r (fun ω => (K ω, res s (Y ω))) ≤
      ent r K + ∑ b ∈ s, (ent r (fun ω => (K ω, Y ω b)) - ent r K) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty, add_zero]
      refine le_of_eq (ent_eq_of_factor hr
        (fun u => (u, fun i => (notMem_empty _ i.property).elim)) Prod.fst
        (fun ω => Prod.ext rfl (funext fun i => (notMem_empty _ i.property).elim)) fun _ => rfl)
    | insert b s hb ih =>
      have hfac : ent r (fun ω => (K ω, res (insert b s) (Y ω))) =
          ent r (fun ω => (K ω, res s (Y ω), Y ω b)) := by
        refine ent_eq_of_factor hr
          (fun t => (t.1, fun i => if h : i.val = b then t.2.2
            else t.2.1 ⟨i, (mem_insert.1 i.property).resolve_left h⟩))
          (fun t => (t.1, fun i => t.2 ⟨i, mem_insert_of_mem i.property⟩,
            t.2 ⟨b, mem_insert_self b s⟩))
          (fun ω => Prod.ext rfl (funext fun i => ?_)) fun _ => rfl
        simp only
        split
        · rename_i h
          exact congrArg (Y ω) h
        · rfl
      have hsub := ent_submod hr hr1 K (fun ω => res s (Y ω)) (fun ω => Y ω b)
      rw [hfac, sum_insert hb]
      linarith
  have huniv : ent r (fun ω => (K ω, Y ω)) = ent r (fun ω => (K ω, res univ (Y ω))) :=
    ent_eq_of_factor hr (fun t => (t.1, fun b => t.2 ⟨b, mem_univ b⟩))
      (fun t => (t.1, fun i => t.2 i)) (fun _ => rfl) fun _ => rfl
  rw [huniv]
  exact gen univ

end DiscreteEntropy

namespace Kahn

open DiscreteEntropy

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- **Local entropy bounds give a global one.** Let `(X_A, X_B)` have the law `r` and let every
`a ∈ A` lie in at least `d` of the sets `N(b)`. If
`H(X_{N(b)}) + d H(X_b | X_{N(b)}) ≤ L` for every `b`, then `d H(X_A, X_B) ≤ |B| L`. -/
theorem mul_ent_le_card_mul {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {r : (A → V) × (B → W) → ℝ} (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (N : B → Finset A)
    (d : ℕ) (hdeg : ∀ a, d ≤ #(univ.filter fun b => a ∈ N b)) {L : ℝ}
    (h5 : ∀ b, ent r (fun ω => res (N b) ω.1) + d * (ent r (fun ω => (res (N b) ω.1, ω.2 b)) -
      ent r (fun ω => res (N b) ω.1)) ≤ L) :
    d * ent r (fun ω => (ω.1, ω.2)) ≤ Fintype.card B * L := by
  -- `H(X) ≤ H(X_A) + ∑_b H(X_b | X_A)`
  have h2 := ent_pair_pi_le hr hr1 (fun ω => ω.1) (fun ω => ω.2)
  -- `H(X_b | X_A) ≤ H(X_b | X_{N(b)})`
  have h3 : ∀ b, ent r (fun ω => (ω.1, ω.2 b)) - ent r (fun ω => ω.1) ≤
      ent r (fun ω => (res (N b) ω.1, ω.2 b)) - ent r (fun ω => res (N b) ω.1) := by
    intro b
    have hs := ent_submod hr hr1 (fun ω => res (N b) ω.1) (fun ω => ω.1) (fun ω => ω.2 b)
    have e1 : ent r (fun ω => (res (N b) ω.1, ω.1, ω.2 b)) = ent r (fun ω => (ω.1, ω.2 b)) :=
      ent_eq_of_factor hr (fun t => (res (N b) t.1, t.1, t.2)) (fun t => (t.2.1, t.2.2))
        (fun _ => rfl) fun _ => rfl
    have e2 : ent r (fun ω => (res (N b) ω.1, ω.1)) = ent r (fun ω => ω.1) :=
      ent_eq_of_factor hr (fun x => (res (N b) x, x)) (fun t => t.2) (fun _ => rfl) fun _ => rfl
    linarith
  -- Shearer: `d · H(X_A) ≤ ∑_b H(X_{N(b)})`
  have h4 := shearer hr hr1 (fun ω => ω.1) N univ d hdeg
  have h3' := mul_le_mul_of_nonneg_left (sum_le_sum fun b (_ : b ∈ univ) => h3 b)
    (Nat.cast_nonneg (α := ℝ) d)
  have h2' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) d)
  have h5' := sum_le_sum fun b (_ : b ∈ univ) => h5 b
  rw [sum_add_distrib, ← mul_sum] at h5'
  rw [sum_const, card_univ, nsmul_eq_mul] at h5'
  linarith

/-- `(x, y)` is an independent set of the bipartite graph with neighbourhoods `N b ⊆ A`. -/
def IsIndep (N : B → Finset A) (ω : (A → Bool) × (B → Bool)) : Prop :=
  ∀ b, ∀ a ∈ N b, ω.1 a = true → ω.2 b = false

instance (N : B → Finset A) : DecidablePred (IsIndep N) := fun _ => by
  unfold IsIndep
  infer_instance

/-- The independent sets. -/
def indep (N : B → Finset A) : Finset ((A → Bool) × (B → Bool)) := univ.filter (IsIndep N)

/-- **Kahn's theorem.** If every `b ∈ B` has exactly `d` neighbours and every `a ∈ A` has at
least `d`, then `i(G)^d ≤ (2^(d+1) - 1)^|B|`. -/
theorem card_indep_pow_le (N : B → Finset A) (d : ℕ) (hN : ∀ b, #(N b) = d)
    (hdeg : ∀ a, d ≤ #(univ.filter fun b => a ∈ N b)) :
    #(indep N) ^ d ≤ (2 ^ (d + 1) - 1) ^ Fintype.card B := by
  have hne : (indep N).Nonempty :=
    ⟨(fun _ => false, fun _ => false), by simp [indep, IsIndep]⟩
  set r := unif (indep N) with hrdef
  have hr : ∀ ω, 0 ≤ r ω := unif_nonneg _
  have hr1 : ∑ ω, r ω = 1 := sum_unif hne
  -- the local bound at each `b`
  have h5 : ∀ b, ent r (fun ω => res (N b) ω.1) + d * (ent r (fun ω => (res (N b) ω.1, ω.2 b)) -
      ent r (fun ω => res (N b) ω.1)) ≤ log (2 ^ (d + 1) - 1) := by
    intro b
    let z0 : N b → Bool := fun _ => false
    let T : (N b → Bool) → Finset Bool := fun z => if z = z0 then univ else {false}
    have hT : ∀ ω, 0 < r ω → ω.2 b ∈ T (res (N b) ω.1) := by
      intro ω hω
      have hmem : ω ∈ indep N := by
        by_contra h
        rw [hrdef, unif_eq_zero h] at hω
        exact lt_irrefl _ hω
      have hind := (mem_filter.1 hmem).2
      by_cases hz : res (N b) ω.1 = z0
      · simp [T, hz]
      · simp only [T, hz, ↓reduceIte, mem_singleton]
        obtain ⟨a, ha⟩ : ∃ a : N b, ω.1 a = true := by
          by_contra hall
          push Not at hall
          apply hz
          funext a
          simpa [z0, res] using hall a
        exact hind b a a.property ha
    have hTpos : ∀ z, (0 : ℝ) < #(T z) := fun z => by
      exact_mod_cast card_pos.2 (by unfold T; split_ifs <;> simp)
    have hL1 := ent_pair_le_of_mem hr hr1 (fun ω => res (N b) ω.1) (fun ω => ω.2 b) T hT
    have hL2 := ent_add_mul_le_log hr hr1 (fun ω => res (N b) ω.1) (fun z => (#(T z) : ℝ))
      (fun z => (hTpos z).le) (fun _ _ => hTpos _) d
    have hsum : ∑ z, ((#(T z) : ℕ) : ℝ) ^ d = 2 ^ (d + 1) - 1 := by
      have hT' : ∀ z, ((#(T z) : ℕ) : ℝ) ^ d = 1 + if z = z0 then (2 : ℝ) ^ d - 1 else 0 := by
        intro z
        by_cases hz : z = z0
        · simp only [T, hz, ↓reduceIte, card_univ, Fintype.card_bool]
          push_cast
          ring
        · simp [T, hz]
      rw [sum_congr rfl fun z _ => hT' z, sum_add_distrib, sum_ite_eq']
      simp only [mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, hN b, nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [hsum] at hL2
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hL1) (Nat.cast_nonneg d)
    linarith
  -- combine
  have hM : (0 : ℝ) < 2 ^ (d + 1) - 1 := by
    have : (2 : ℝ) ≤ 2 ^ (d + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hent : (d : ℝ) * log #(indep N) ≤ Fintype.card B * log (2 ^ (d + 1) - 1) := by
    rw [← ent_unif hne]
    exact mul_ent_le_card_mul hr hr1 N d hdeg h5
  have hI : (0 : ℝ) < #(indep N) := by exact_mod_cast hne.card_pos
  rw [← log_pow, ← log_pow] at hent
  have := (log_le_log_iff (by positivity) (by positivity)).1 hent
  have hcast : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) = 2 ^ (d + 1) - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  rw [← hcast] at this
  exact_mod_cast this

end Kahn
