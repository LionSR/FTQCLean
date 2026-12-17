/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-!
# The reflection principle for simple random walk

A path of length `n` is `f : Fin n → Bool` (`true` = up-step, `false` = down-step), with
partial sums `S f k`. Fix a level `m ≥ 0`, and let `τ f` be the first time the path is at `m`.
Reflecting the path after `τ f` (`ReflectionPrinciple.refl`) is an involution of the paths
that reach `m`, sending the endpoint `b` to `2m - b`.

* `ReflectionPrinciple.reflection` (André 1887): for `b ≤ m` the number of paths that reach `m`
  and end at `b` equals the number of paths ending at `2m - b`.
* `ReflectionPrinciple.card_hit`: the number of paths whose maximum is at least `m` is
  `#{S_n ≥ m} + #{S_n > m}`, i.e. `P(max_{k ≤ n} S_k ≥ m) = P(S_n ≥ m) + P(S_n > m)`.
* `ReflectionPrinciple.hit_of_le`: a path ending at or above `m` reaches `m` (discrete
  intermediate value theorem).
-/

namespace ReflectionPrinciple

open Finset

variable {n : ℕ}

/-- The step value. -/
def st (b : Bool) : ℤ := if b then 1 else -1

theorem st_not (b : Bool) : st (!b) = -st b := by cases b <;> rfl

/-- Partial sum after `k` steps. -/
def S (f : Fin n → Bool) (k : ℕ) : ℤ := ∑ i ∈ univ.filter fun i : Fin n => i.val < k, st (f i)

theorem S_zero (f : Fin n → Bool) : S f 0 = 0 := by simp [S]

theorem S_succ (f : Fin n → Bool) {k : ℕ} (hk : k < n) :
    S f (k + 1) = S f k + st (f ⟨k, hk⟩) := by
  unfold S
  have : (univ.filter fun i : Fin n => i.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [this, sum_insert (by simp), add_comm]

theorem S_succ_sub (f : Fin n → Bool) {k : ℕ} (hk : k < n) :
    S f (k + 1) = S f k + 1 ∨ S f (k + 1) = S f k - 1 := by
  rw [S_succ f hk]
  unfold st
  split_ifs <;> simp [sub_eq_add_neg]

/-- **Discrete intermediate value theorem.** -/
theorem hit_of_le (f : Fin n → Bool) {m : ℤ} (hm : 0 ≤ m) (h : m ≤ S f n) :
    ∃ k ≤ n, S f k = m := by
  have hex : ∃ k, k ≤ n ∧ m ≤ S f k := ⟨n, le_rfl, h⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · have := (Nat.find_spec hex).2
    rw [h0, S_zero] at this
    rw [h0, S_zero]; omega
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hjn : j < n := by have := (Nat.find_spec hex).1; omega
    have hlt : S f j < m := by
      by_contra hc
      exact Nat.find_min hex (by omega : j < Nat.find hex) ⟨by omega, by omega⟩
    have hge := (Nat.find_spec hex).2
    rw [hj] at hge ⊢
    rcases S_succ_sub f hjn with e | e <;> omega

variable (m : ℤ)

/-- The path reaches level `m` within `n` steps. -/
def Hit (f : Fin n → Bool) : Prop := ∃ k ≤ n, S f k = m

instance (f : Fin n → Bool) : Decidable (Hit m f) := by unfold Hit; infer_instance

/-- The first time the path is at `m` (`n + 1` if never). -/
noncomputable def τ (f : Fin n → Bool) : ℕ := by
  classical exact if h : Hit m f then Nat.find h else n + 1

theorem τ_spec {f : Fin n → Bool} (h : Hit m f) :
    τ m f ≤ n ∧ S f (τ m f) = m ∧ ∀ k < τ m f, S f k ≠ m := by
  classical
  have e : τ m f = Nat.find h := by unfold τ; simp only [h, ↓reduceDIte]
  rw [e]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun k hk hS =>
    Nat.find_min h hk ⟨by have := (Nat.find_spec h).1; omega, hS⟩⟩

/-- Reflect the path after the first visit to `m`. -/
noncomputable def refl (f : Fin n → Bool) : Fin n → Bool := fun i =>
  if i.val < τ m f then f i else !f i

theorem S_refl_le (f : Fin n → Bool) {k : ℕ} (hk : k ≤ τ m f) : S (refl m f) k = S f k := by
  unfold S
  refine sum_congr rfl fun i hi => ?_
  rw [mem_filter] at hi
  simp only [refl, show i.val < τ m f by omega, ↓reduceIte]

theorem S_refl_ge (f : Fin n → Bool) {k : ℕ} (hk : τ m f ≤ k) :
    S (refl m f) k = 2 * S f (τ m f) - S f k := by
  unfold S
  rw [← sum_filter_add_sum_filter_not _ (fun i : Fin n => i.val < τ m f),
    ← sum_filter_add_sum_filter_not (univ.filter fun i : Fin n => i.val < k)
      (fun i : Fin n => i.val < τ m f)]
  have e1 : ((univ.filter fun i : Fin n => i.val < k).filter fun i => i.val < τ m f) =
      univ.filter fun i : Fin n => i.val < τ m f := by
    ext i; simp only [mem_filter, mem_univ, true_and]; omega
  have e2 : ∑ i ∈ (univ.filter fun i : Fin n => i.val < k).filter (fun i => ¬ i.val < τ m f),
      st (refl m f i) =
      -∑ i ∈ (univ.filter fun i : Fin n => i.val < k).filter (fun i => ¬ i.val < τ m f),
      st (f i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_filter] at hi
    simp only [refl, hi.2, ↓reduceIte, st_not]
  have e3 : ∑ i ∈ (univ.filter fun i : Fin n => i.val < k).filter (fun i => i.val < τ m f),
      st (refl m f i) = ∑ i ∈ univ.filter fun i : Fin n => i.val < τ m f, st (f i) := by
    rw [e1]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_filter] at hi
    simp only [refl, hi.2, ↓reduceIte]
  rw [e2, e3, e1]
  ring

theorem hit_refl {f : Fin n → Bool} (h : Hit m f) : Hit m (refl m f) := by
  obtain ⟨h1, h2, -⟩ := τ_spec m h
  exact ⟨τ m f, h1, by rw [S_refl_le m f le_rfl, h2]⟩

theorem τ_refl {f : Fin n → Bool} (h : Hit m f) : τ m (refl m f) = τ m f := by
  obtain ⟨h1, h2, h3⟩ := τ_spec m h
  obtain ⟨g1, g2, g3⟩ := τ_spec m (hit_refl m h)
  apply le_antisymm
  · by_contra hc
    exact g3 (τ m f) (by omega) (by rw [S_refl_le m f le_rfl, h2])
  · by_contra hc
    have hle : τ m (refl m f) ≤ τ m f := by omega
    exact h3 (τ m (refl m f)) (by omega) (by rw [← S_refl_le m f hle, g2])

theorem refl_refl {f : Fin n → Bool} (h : Hit m f) : refl m (refl m f) = f := by
  funext i
  have e := τ_refl m h
  unfold refl at *
  rw [e]
  split_ifs <;> simp

theorem S_refl_n {f : Fin n → Bool} (h : Hit m f) : S (refl m f) n = 2 * m - S f n := by
  obtain ⟨h1, h2, -⟩ := τ_spec m h
  rw [S_refl_ge m f h1, h2]

/-- Reflection maps paths reaching `m` with endpoint in `P` to those with endpoint in the
reflected set. -/
theorem card_hit_filter (P : ℤ → Prop) [DecidablePred P] :
    (univ.filter fun f : Fin n → Bool => Hit m f ∧ P (S f n)).card =
      (univ.filter fun f : Fin n → Bool => Hit m f ∧ P (2 * m - S f n)).card := by
  refine card_nbij' (refl m) (refl m) (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_)
    (fun f hf => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    refine ⟨hit_refl m hf.1, ?_⟩
    rw [S_refl_n m hf.1]; simpa using hf.2
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    refine ⟨hit_refl m hf.1, ?_⟩
    rw [S_refl_n m hf.1]; exact hf.2
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    exact refl_refl m hf.1
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    exact refl_refl m hf.1

variable {m}

/-- **The reflection principle.** -/
theorem reflection (hm : 0 ≤ m) {b : ℤ} (hb : b ≤ m) :
    (univ.filter fun f : Fin n → Bool => Hit m f ∧ S f n = b).card =
      (univ.filter fun f : Fin n → Bool => S f n = 2 * m - b).card := by
  rw [card_hit_filter m (· = b)]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h⟩; omega
  · intro h
    exact ⟨hit_of_le f hm (by omega), by omega⟩

/-- **Distribution of the maximum.** `#{max ≥ m} = #{S_n ≥ m} + #{S_n > m}`. -/
theorem card_hit (hm : 0 ≤ m) :
    (univ.filter fun f : Fin n → Bool => Hit m f).card =
      (univ.filter fun f : Fin n → Bool => m ≤ S f n).card +
        (univ.filter fun f : Fin n → Bool => m < S f n).card := by
  rw [← card_filter_add_card_filter_not (s := univ.filter fun f : Fin n → Bool => Hit m f)
    (fun f : Fin n → Bool => m ≤ S f n),
    filter_filter, filter_filter, card_hit_filter m (fun s => ¬ m ≤ s)]
  congr 2 <;> ext f <;> simp only [mem_filter, mem_univ, true_and]
  · exact ⟨fun h => h.2, fun h => ⟨hit_of_le f hm h, h⟩⟩
  · constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨hit_of_le f hm h.le, by omega⟩

end ReflectionPrinciple
