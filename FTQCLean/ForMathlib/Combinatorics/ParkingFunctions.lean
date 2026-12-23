/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.CycleLemma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Parking functions

`n` cars with preferred spots `h i ∈ {0, …, n}` form a **parking function** if every car can
park on a one-way street with spots `0, …, n - 1` (each car takes the first free spot at or
after its preference). Equivalently, for every `1 ≤ k ≤ n` at least `k` cars prefer one of the
first `k` spots (`ParkingFunctions.IsPF`).

* `ParkingFunctions.card_shift_pf` (Pollak's circular argument): for every `g : Fin n → ℤ/(n+1)`
  exactly one of the `n + 1` rotations `g + t` is a parking function. This is the cycle lemma
  applied to the counts of preferences, read backwards.
* `ParkingFunctions.card_pf` (Konheim–Weiss 1966): there are `(n + 1)^(n - 1)` parking
  functions.
* `ParkingFunctions.lt_of_pf`: a parking function never prefers spot `n`.

## References

* A. G. Konheim, B. Weiss, *An occupancy discipline and applications*, SIAM J. Appl. Math. 14
  (1966).
* D. Foata, J. Riordan, *Mappings of acyclic and parking functions*, Aequationes Math. 10
  (1974) (Pollak's argument).
-/

namespace ParkingFunctions

open Finset

variable {n : ℕ}

/-- The parking-function condition. -/
def IsPF (h : Fin n → Fin (n + 1)) : Prop :=
  ∀ k, 1 ≤ k → k ≤ n → k ≤ (univ.filter fun i => (h i : ℕ) < k).card

/-- A parking function never prefers the last spot. -/
theorem lt_of_pf {h : Fin n → Fin (n + 1)} (hh : IsPF h) (i : Fin n) : (h i : ℕ) < n := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  have := hh n hn le_rfl
  have hall : (univ.filter fun i => (h i : ℕ) < n) = univ := by
    apply eq_univ_of_card
    exact le_antisymm (card_le_univ _) (by simpa using this)
  have := mem_univ i
  rw [← hall, mem_filter] at this
  exact this.2

/-- The number of cars preferring spot `v`. -/
def cnt (g : Fin n → Fin (n + 1)) (v : ℕ) : ℕ := (univ.filter fun i => (g i : ℕ) = v).card

/-- The periodic sequence fed to the cycle lemma: `1 - cnt (n - j)`, indices mod `n + 1`. -/
def xs (g : Fin n → Fin (n + 1)) (j : ℕ) : ℤ := 1 - cnt g (n - j % (n + 1))

theorem ind_sum (v l : ℕ) (hv : v ≤ n) (hl : l ≤ n + 1) :
    ∑ r ∈ range l, (if v = n - r then 1 else 0) = if n + 1 - l ≤ v then 1 else 0 := by
  induction l with
  | zero => simp; omega
  | succ l ih =>
    rw [sum_range_succ, ih (by omega)]
    split_ifs <;> omega

/-- The cars preferring one of the last `l` spots. -/
theorem card_top (h : Fin n → Fin (n + 1)) {l : ℕ} (hl : l ≤ n + 1) :
    (univ.filter fun i => n + 1 - l ≤ (h i : ℕ)).card =
      ∑ r ∈ range l, (univ.filter fun i => (h i : ℕ) = n - r).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (ind_sum _ l (Nat.lt_succ_iff.1 (h i).isLt) hl).symm

theorem pf_iff (h : Fin n → Fin (n + 1)) :
    IsPF h ↔ ∀ l, 1 ≤ l → l ≤ n → (univ.filter fun i => n + 1 - l ≤ (h i : ℕ)).card < l := by
  have hsplit : ∀ k, (univ.filter fun i => (h i : ℕ) < k).card +
      (univ.filter fun i => k ≤ (h i : ℕ)).card = n := fun k => by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => (h i : ℕ) < k)
    simp only [not_lt, card_univ, Fintype.card_fin] at this
    exact this
  constructor
  · intro hh l hl1 hln
    have := hh (n + 1 - l) (by omega) (by omega)
    have := hsplit (n + 1 - l)
    omega
  · intro hh k hk1 hkn
    have := hh (n + 1 - k) (by omega) (by omega)
    have := hsplit k
    rw [show n + 1 - (n + 1 - k) = k by omega] at *
    omega

theorem add_mod_of_le {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    (a + b) % (n + 1) = if a + b ≤ n then a + b else a + b - (n + 1) := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Shifting the preferences by `t` rotates the counts. -/
theorem cnt_shift (g : Fin n → Fin (n + 1)) (T : Fin (n + 1)) {r : ℕ} (hr : r ≤ n) :
    (univ.filter fun i => ((g i + T : Fin (n + 1)) : ℕ) = n - r).card =
      cnt g (n - (T.val + r) % (n + 1)) := by
  unfold cnt
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, Fin.val_add]
  have hg := Nat.lt_succ_iff.1 (g i).isLt
  have hT := Nat.lt_succ_iff.1 T.isLt
  rw [add_mod_of_le hg hT, add_mod_of_le hT hr]
  split_ifs <;> omega

theorem sum_xs (g : Fin n → Fin (n + 1)) (T : Fin (n + 1)) {l : ℕ} (hl : l ≤ n + 1) :
    ∑ r ∈ range l, xs g (T.val + r) =
      l - ((univ.filter fun i => n + 1 - l ≤ ((g i + T : Fin (n + 1)) : ℕ)).card : ℤ) := by
  rw [card_top _ hl]
  simp only [xs, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_sum]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  rw [cnt_shift g T (by have := mem_range.1 hr; omega)]

theorem S_xs (g : Fin n → Fin (n + 1)) : CycleLemma.S (xs g) (n + 1) = 1 := by
  unfold CycleLemma.S
  have h1 : ∑ j ∈ range (n + 1), (cnt g (n - j % (n + 1)) : ℤ) = n := by
    rw [sum_congr rfl fun j hj => by rw [Nat.mod_eq_of_lt (mem_range.1 hj)]]
    have hr := sum_range_reflect (fun v => (cnt g v : ℤ)) (n + 1)
    simp only [Nat.add_sub_cancel] at hr
    rw [hr]
    simp only [cnt, card_filter, Nat.cast_sum]
    rw [sum_comm]
    have : ∀ i : Fin n, ∑ v ∈ range (n + 1), ((if (g i : ℕ) = v then 1 else 0 : ℕ) : ℤ) = 1 :=
      fun i => by
        push_cast
        rw [sum_ite_eq]
        simp [(g i).isLt]
    rw [sum_congr rfl fun i _ => this i]
    simp
  simp only [xs, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, h1]
  push_cast; ring

/-- Good rotations are exactly the shifts producing parking functions. -/
theorem good_iff (g : Fin n → Fin (n + 1)) (T : Fin (n + 1)) :
    CycleLemma.Good (xs g) (n + 1) T.val ↔ IsPF (fun i => g i + T) := by
  rw [pf_iff, CycleLemma.Good]
  constructor
  · intro h l hl1 hln
    have := h l hl1 (by omega)
    rw [sum_xs g T (by omega)] at this
    omega
  · intro h l hl1 hln
    rw [sum_xs g T hln]
    by_cases hl : l = n + 1
    · subst hl
      have := card_le_univ (univ.filter fun i : Fin n =>
        n + 1 - (n + 1) ≤ ((g i + T : Fin (n + 1)) : ℕ))
      rw [Fintype.card_fin] at this
      omega
    · have := h l hl1 (by omega)
      omega

open Classical in
/-- **Pollak's circular argument.** Exactly one rotation of `g` is a parking function. -/
theorem card_shift_pf (g : Fin n → Fin (n + 1)) :
    (univ.filter fun T : Fin (n + 1) => IsPF (fun i => g i + T)).card = 1 := by
  classical
  have hc := CycleLemma.card_good (x := xs g) (n := n + 1) (k := 1)
    (fun j => by simp [xs, Nat.add_mod_right]) (by rw [S_xs]; rfl) (by omega)
    (fun j => by simp only [xs]; have := Nat.zero_le (cnt g (n - j % (n + 1))); omega)
  refine Eq.trans ?_ hc
  refine card_nbij' (fun T => T.val) (fun j => ⟨j % (n + 1), Nat.mod_lt _ (by omega)⟩)
    (fun T hT => ?_) (fun j hj => ?_) (fun T _ => ?_) (fun j hj => ?_)
  · rw [mem_coe, mem_filter] at hT ⊢
    exact ⟨mem_range.2 T.isLt, (good_iff g T).2 hT.2⟩
  · rw [mem_coe, mem_filter] at hj ⊢
    refine ⟨mem_univ _, (good_iff g _).1 ?_⟩
    change CycleLemma.Good (xs g) (n + 1) (j % (n + 1))
    rw [Nat.mod_eq_of_lt (mem_range.1 hj.1)]
    exact hj.2
  · ext; simp [Nat.mod_eq_of_lt T.isLt]
  · rw [mem_coe, mem_filter] at hj
    simp [Nat.mod_eq_of_lt (mem_range.1 hj.1)]

open Classical in
/-- **Konheim–Weiss.** There are `(n + 1)^(n - 1)` parking functions. -/
theorem card_pf (hn : 1 ≤ n) :
    (univ.filter fun h : Fin n → Fin (n + 1) => IsPF h).card = (n + 1) ^ (n - 1) := by
  classical
  have hshift : ∀ T : Fin (n + 1),
      (univ.filter fun g : Fin n → Fin (n + 1) => IsPF (fun i => g i + T)).card =
        (univ.filter fun h : Fin n → Fin (n + 1) => IsPF h).card := fun T => by
    refine card_nbij' (fun g i => g i + T) (fun h i => h i - T) (fun g hg => ?_)
      (fun h hh => ?_) (fun g _ => ?_) (fun h _ => ?_)
    · rw [mem_coe, mem_filter] at hg ⊢; exact ⟨mem_univ _, hg.2⟩
    · rw [mem_coe, mem_filter] at hh ⊢
      exact ⟨mem_univ _, by simpa using hh.2⟩
    · funext i; simp
    · funext i; simp
  have hdouble : ∑ g : Fin n → Fin (n + 1),
      (univ.filter fun T : Fin (n + 1) => IsPF (fun i => g i + T)).card =
      ∑ T : Fin (n + 1),
        (univ.filter fun g : Fin n → Fin (n + 1) => IsPF (fun i => g i + T)).card := by
    simp only [card_filter]
    exact sum_comm
  simp only [card_shift_pf, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, mul_one, hshift] at hdouble
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ', Nat.add_sub_cancel] at *
  exact (Nat.eq_of_mul_eq_mul_left (by omega) hdouble).symm

end ParkingFunctions
