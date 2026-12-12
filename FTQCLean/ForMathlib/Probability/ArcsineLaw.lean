/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.ReflectionPrinciple
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The arcsine law for simple random walk

Paths of length `n` are `f : Fin n → Bool` with partial sums `S f k`
(`ReflectionPrinciple.S`).

* `Arcsine.card_stay` : the number of paths with `S_k ≤ 0` for all `k ≤ n` equals the number
  with `S_n ∈ {0, -1}` (from the reflection principle).
* `Arcsine.card_S_eq` : `#{S_n = 2t - n} = C(n, t)`.
* `Arcsine.card_noZero` (Feller's lemma) : the number of paths of length `2m` that do not return
  to `0` equals the number with `S_{2m} = 0`, namely `C(2m, m)`.
* `Arcsine.card_lastZero` (**discrete arcsine law**) : the number of paths of length
  `2a + 2b` whose last visit to `0` is at time `2a` is `C(2a, a) C(2b, b)`. So
  `P(last zero at 2a) = u_{2a} u_{2b}` with `u_{2m} = C(2m, m)/4ᵐ ≈ 1/√(πm)`, which gives the
  arcsine density `1/(π √(x(1-x)))` for the fraction `x = a/(a+b)`.
* `Arcsine.sum_choose_mul_choose` : summing over the (even) time of the last zero gives
  `∑_{a ≤ m} C(2a, a) C(2(m-a), m-a) = 4^m`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
  Wiley (1968), Chapter III.
-/

open Finset ReflectionPrinciple

namespace Arcsine

variable {n : ℕ}

/-- The discrete intermediate value theorem for a prefix. -/
theorem hit_of_le' (f : Fin n → Bool) {m : ℤ} (hm : 0 ≤ m) {k : ℕ} (hk : k ≤ n)
    (h : m ≤ S f k) : ∃ j ≤ k, S f j = m := by
  have hex : ∃ j, j ≤ k ∧ m ≤ S f j := ⟨k, le_rfl, h⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · have := (Nat.find_spec hex).2
    rw [h0, S_zero] at this
    rw [h0, S_zero]; omega
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hfk := (Nat.find_spec hex).1
    have hjn : j < n := by omega
    have hjk : j ≤ k := by omega
    have hlt : S f j < m := by
      by_contra hc
      exact Nat.find_min hex (by omega : j < Nat.find hex) ⟨hjk, by omega⟩
    have hge := (Nat.find_spec hex).2
    rw [hj] at hge ⊢
    rcases S_succ_sub f hjn with e | e <;> omega

/-- Staying at or below `0` is not reaching `1`. -/
theorem stay_iff (f : Fin n → Bool) : (∀ k ≤ n, S f k ≤ 0) ↔ ¬ Hit 1 f := by
  constructor
  · rintro h ⟨k, hk, hS⟩
    have := h k hk; omega
  · intro h k hk
    by_contra hc
    obtain ⟨j, hj, hS⟩ := hit_of_le' f (by norm_num) hk (by omega : (1 : ℤ) ≤ S f k)
    exact h ⟨j, hj.trans hk, hS⟩

/-- Flipping all steps. -/
def neg (f : Fin n → Bool) : Fin n → Bool := fun i => !f i

theorem neg_neg' (f : Fin n → Bool) : neg (neg f) = f := by funext i; simp [neg]

theorem S_neg (f : Fin n → Bool) (k : ℕ) : S (neg f) k = -S f k := by
  simp only [S, neg, st_not, sum_neg_distrib]

/-- Symmetry: `#{P(S_n)} = #{P(-S_n)}`. -/
theorem card_neg (P : ℤ → Prop) [DecidablePred P] :
    #(univ.filter fun f : Fin n → Bool => P (S f n)) =
      #(univ.filter fun f : Fin n → Bool => P (-S f n)) := by
  refine card_nbij' neg neg (fun f hf => ?_) (fun f hf => ?_) (fun f _ => neg_neg' f)
    (fun f _ => neg_neg' f)
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hf ⊢
    rw [S_neg, neg_neg]; exact hf
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hf ⊢
    rw [S_neg]; exact hf

/-- **Paths staying at or below `0`.** -/
theorem card_stay :
    #(univ.filter fun f : Fin n → Bool => ∀ k ≤ n, S f k ≤ 0) =
      #(univ.filter fun f : Fin n → Bool => S f n = 0 ∨ S f n = -1) := by
  have h1 := card_hit (n := n) (m := 1) (by norm_num)
  have h3 := card_neg (n := n) (fun s => 1 < s)
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
    (fun f => Hit 1 f)
  have hs : ∀ P Q : (Fin n → Bool) → Prop, ∀ [DecidablePred P] [DecidablePred Q],
      (∀ f, P f ↔ Q f) → #(univ.filter P) = #(univ.filter Q) := fun P Q _ _ h =>
    congrArg card (filter_congr fun f _ => h f)
  have hstay := hs _ _ (fun f => stay_iff f)
  -- partition by the value of `S_n`
  have hA := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
    (fun f => 1 ≤ S f n)
  have hB := card_filter_add_card_filter_not
    (s := univ.filter fun f : Fin n → Bool => ¬ 1 ≤ S f n) (fun f => S f n = 0 ∨ S f n = -1)
  rw [filter_filter, filter_filter] at hB
  have e1 := hs (fun f => ¬ 1 ≤ S f n ∧ (S f n = 0 ∨ S f n = -1))
    (fun f => S f n = 0 ∨ S f n = -1) (fun f => by omega)
  have e2 := hs (fun f => ¬ 1 ≤ S f n ∧ ¬ (S f n = 0 ∨ S f n = -1))
    (fun f => 1 < -S f n) (fun f => by omega)
  omega

/-! ### Counting by number of up-steps -/

theorem S_eq_sum (f : Fin n → Bool) (k : ℕ) :
    S f k = ∑ i, if i.val < k then st (f i) else 0 := by
  rw [S, sum_filter]

theorem S_n (f : Fin n → Bool) :
    S f n = 2 * (#(univ.filter fun i => f i = true) : ℤ) - n := by
  have h : ∀ b : Bool, st b = 2 * (if b = true then 1 else 0) - 1 := by decide
  rw [S_eq_sum]
  simp only [Fin.is_lt, ↓reduceIte, h, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- `#{S_n = 2t - n} = C(n, t)`. -/
theorem card_S_eq (t : ℕ) :
    #(univ.filter fun f : Fin n → Bool => S f n = 2 * t - n) = n.choose t := by
  classical
  have : #(univ.filter fun f : Fin n → Bool => S f n = 2 * t - n) =
      #(powersetCard t (univ : Finset (Fin n))) := by
    refine card_nbij' (fun f => univ.filter fun i => f i = true) (fun s i => decide (i ∈ s))
      (fun f hf => ?_) (fun s hs => ?_) (fun f _ => ?_) (fun s _ => ?_)
    · simp only [mem_coe, mem_filter, mem_univ, true_and, S_n] at hf
      simp only [mem_coe, mem_powersetCard, subset_univ, true_and]
      omega
    · simp only [mem_coe, mem_powersetCard, subset_univ, true_and] at hs
      simp only [mem_coe, mem_filter, mem_univ, true_and, S_n, decide_eq_true_eq,
        filter_mem_eq_inter, univ_inter, hs]
    · funext i; simp
    · ext i; simp
  rw [this, card_powersetCard, card_univ, Fintype.card_fin]

/-! ### Prepending and appending -/

theorem S_cons (b : Bool) (g : Fin n → Bool) (k : ℕ) :
    S (Fin.cons b g : Fin (n + 1) → Bool) (k + 1) = st b + S g k := by
  rw [S_eq_sum, S_eq_sum, Fin.sum_univ_succ]
  simp [Fin.val_succ]

theorem S_append {p q : ℕ} (g : Fin p → Bool) (h : Fin q → Bool) (j : ℕ) :
    S (Fin.append g h) (p + j) = S g p + S h j := by
  rw [S_eq_sum, S_eq_sum, S_eq_sum, Fin.sum_univ_add]
  have : ∀ i : Fin p, i.val < p + j := fun i => by omega
  simp [Fin.append_left, Fin.append_right, this]

theorem S_append_le {p q : ℕ} (g : Fin p → Bool) (h : Fin q → Bool) {k : ℕ} (hk : k ≤ p) :
    S (Fin.append g h) k = S g k := by
  rw [S_eq_sum, S_eq_sum, Fin.sum_univ_add]
  have : ∀ i : Fin q, ¬ p + i.val < k := fun i => by omega
  simp [Fin.append_left, this]

/-- Splitting by the first step. -/
theorem card_cons (P : (Fin (n + 1) → Bool) → Prop) [DecidablePred P] :
    #(univ.filter P) = #(univ.filter fun g : Fin n → Bool => P (Fin.cons true g)) +
      #(univ.filter fun g : Fin n → Bool => P (Fin.cons false g)) := by
  rw [← card_filter_add_card_filter_not (s := univ.filter P) (fun f => f 0 = true),
    filter_filter, filter_filter]
  congr 1
  · refine card_nbij' Fin.tail (fun g => (Fin.cons true g : Fin (n + 1) → Bool))
      (fun f hf => ?_) (fun g hg => ?_)
      (fun f hf => ?_) (fun g _ => Fin.tail_cons _ _)
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hf ⊢
      rw [← hf.2, Fin.cons_self_tail]; exact hf.1
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hg ⊢
      exact ⟨hg, Fin.cons_zero _ _⟩
    · simp only [mem_coe, mem_filter, mem_univ, true_and] at hf
      rw [← hf.2]; exact Fin.cons_self_tail f
  · refine card_nbij' Fin.tail (fun g => (Fin.cons false g : Fin (n + 1) → Bool))
      (fun f hf => ?_) (fun g hg => ?_)
      (fun f hf => ?_) (fun g _ => Fin.tail_cons _ _)
    · simp only [mem_coe, mem_filter, mem_univ, true_and, Bool.not_eq_true]
        at hf ⊢
      rw [← hf.2, Fin.cons_self_tail]; exact hf.1
    · simp only [mem_coe, mem_filter, mem_univ, true_and, Bool.not_eq_true]
        at hg ⊢
      exact ⟨hg, Fin.cons_zero _ _⟩
    · simp only [mem_coe, mem_filter, mem_univ, true_and, Bool.not_eq_true] at hf
      rw [← hf.2]; exact Fin.cons_self_tail f

/-! ### Feller's lemma -/

/-- The path does not return to `0` at times `1, …, n`. -/
def NoRet (f : Fin n → Bool) : Prop := ∀ k < n, S f (k + 1) ≠ 0

instance (f : Fin n → Bool) : Decidable (NoRet f) := by unfold NoRet; infer_instance

theorem noRet_cons_false (g : Fin n → Bool) :
    NoRet (Fin.cons false g : Fin (n + 1) → Bool) ↔ ∀ k ≤ n, S g k ≤ 0 := by
  constructor
  · intro h k hk
    by_contra hc
    obtain ⟨j, hj, hS⟩ := hit_of_le' g (by norm_num) hk (by omega : (1 : ℤ) ≤ S g k)
    refine h j (by omega) ?_
    rw [S_cons, hS]; rfl
  · intro h j hj
    rw [S_cons]
    have := h j (by omega)
    change -1 + S g j ≠ 0
    omega

theorem noRet_cons_true (g : Fin n → Bool) :
    NoRet (Fin.cons true g : Fin (n + 1) → Bool) ↔ ∀ k ≤ n, S (neg g) k ≤ 0 := by
  constructor
  · intro h k hk
    by_contra hc
    obtain ⟨j, hj, hS⟩ := hit_of_le' (neg g) (by norm_num) hk (by omega : (1 : ℤ) ≤ S (neg g) k)
    rw [S_neg] at hS
    refine h j (by omega) ?_
    rw [S_cons]
    change 1 + S g j = 0
    omega
  · intro h j hj
    rw [S_cons]
    have := h j (by omega)
    rw [S_neg] at this
    change 1 + S g j ≠ 0
    omega

theorem card_stay_neg :
    #(univ.filter fun g : Fin n → Bool => ∀ k ≤ n, S (neg g) k ≤ 0) =
      #(univ.filter fun g : Fin n → Bool => ∀ k ≤ n, S g k ≤ 0) := by
  refine card_nbij' neg neg (fun f hf => ?_) (fun f hf => ?_) (fun f _ => neg_neg' f)
    (fun f _ => neg_neg' f)
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hf ⊢; exact hf
  · simp only [mem_coe, mem_filter, mem_univ, true_and, neg_neg'] at hf ⊢; exact hf

theorem card_noRet_succ :
    #(univ.filter fun f : Fin (n + 1) → Bool => NoRet f) =
      2 * #(univ.filter fun f : Fin n → Bool => S f n = 0 ∨ S f n = -1) := by
  rw [card_cons, ← card_stay]
  simp only [noRet_cons_true, noRet_cons_false, card_stay_neg]
  ring

/-- **Feller's lemma**: `#{S_k ≠ 0 for 0 < k ≤ 2m} = #{S_{2m} = 0} = C(2m, m)`. -/
theorem card_noRet (m : ℕ) :
    #(univ.filter fun f : Fin (2 * m) → Bool => NoRet f) = (2 * m).choose m := by
  rcases m with _ | j
  · simp only [mul_zero, Nat.choose_zero_right, card_eq_one]
    refine ⟨fun i => i.elim0, ?_⟩
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · rintro - k hk; omega
  have e : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
  rw [show (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1).choose j by
    rw [e, Nat.choose_succ_succ, Nat.choose_symm_half]; ring]
  rw [← card_S_eq (n := 2 * j + 1) j]
  have key : #(univ.filter fun f : Fin (2 * (j + 1)) → Bool => NoRet f) =
      #(univ.filter fun f : Fin (2 * j + 1 + 1) → Bool => NoRet f) := by
    rw [e]
  rw [key, card_noRet_succ]
  congr 2
  refine filter_congr fun f _ => ?_
  have := S_n f
  push_cast
  constructor
  · rintro (h | h) <;> omega
  · intro h; right; omega

/-! ### The arcsine law -/

/-- The last visit of a path of length `p + q` to `0` is at time `p`. -/
def LastZero (p q : ℕ) (f : Fin (p + q) → Bool) : Prop :=
  S f p = 0 ∧ ∀ j < q, S f (p + (j + 1)) ≠ 0

instance (p q : ℕ) (f : Fin (p + q) → Bool) : Decidable (LastZero p q f) := by
  unfold LastZero; infer_instance

theorem lastZero_append {p q : ℕ} (g : Fin p → Bool) (h : Fin q → Bool) :
    LastZero p q (Fin.append g h) ↔ S g p = 0 ∧ NoRet h := by
  unfold LastZero NoRet
  simp only [S_append_le g h le_rfl, S_append]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun j hj => ?_⟩
    have := h1 j hj
    rw [h0, zero_add] at this
    exact this
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun j hj => ?_⟩
    rw [h0, zero_add]
    exact h1 j hj

/-- Counting paths by the time of the last zero. -/
theorem card_lastZero_eq (p q : ℕ) :
    #(univ.filter fun f : Fin (p + q) → Bool => LastZero p q f) =
      #(univ.filter fun g : Fin p → Bool => S g p = 0) *
        #(univ.filter fun h : Fin q → Bool => NoRet h) := by
  rw [← card_product]
  refine card_nbij' (Fin.appendEquiv p q).symm (Fin.appendEquiv p q) (fun f hf => ?_)
    (fun gh hgh => ?_) (fun f _ => (Fin.appendEquiv p q).apply_symm_apply f)
    (fun gh _ => (Fin.appendEquiv p q).symm_apply_apply gh)
  · simp only [mem_coe, mem_filter, mem_univ, true_and, mem_product] at hf ⊢
    rw [← (Fin.appendEquiv p q).apply_symm_apply f] at hf
    exact (lastZero_append _ _).1 hf
  · simp only [mem_coe, mem_filter, mem_univ, true_and, mem_product] at hgh ⊢
    exact (lastZero_append gh.1 gh.2).2 hgh

/-- **The discrete arcsine law** (Feller): among the `4^(a+b)` paths of length `2a + 2b`, exactly
`C(2a, a) C(2b, b)` have their last visit to `0` at time `2a`. -/
theorem card_lastZero (a b : ℕ) :
    #(univ.filter fun f : Fin (2 * a + 2 * b) → Bool => LastZero (2 * a) (2 * b) f) =
      (2 * a).choose a * (2 * b).choose b := by
  rw [card_lastZero_eq, card_noRet, ← card_S_eq (n := 2 * a) a]
  congr 2
  refine filter_congr fun f _ => ?_
  push_cast
  rw [sub_self]

theorem parity (f : Fin n → Bool) : ∀ k ≤ n, Even (S f k + k) := by
  intro k
  induction k with
  | zero => intro; simp [S_zero]
  | succ k ih =>
    intro hk
    obtain ⟨r, hr⟩ := ih (by omega)
    have hn : k < n := by omega
    rcases S_succ_sub f hn with e | e
    · refine ⟨r + 1, ?_⟩
      rw [e]; push_cast; omega
    · refine ⟨r, ?_⟩
      rw [e]; push_cast; omega

/-- The time of the last visit to `0`. -/
def last (f : Fin n → Bool) : ℕ := Nat.findGreatest (fun k => S f k = 0) n

theorem last_le (f : Fin n → Bool) : last f ≤ n := Nat.findGreatest_le n

theorem even_last (f : Fin n → Bool) : Even (last f) := by
  have hS : S f (last f) = 0 := by
    by_cases h0 : last f = 0
    · rw [h0, S_zero]
    · exact Nat.findGreatest_spec (P := fun k => S f k = 0) (m := 0) (Nat.zero_le _)
        (S_zero f)
  obtain ⟨r, hr⟩ := parity f _ (last_le f)
  rw [hS, zero_add] at hr
  exact ⟨r.toNat, by omega⟩

theorem last_eq_iff {m a : ℕ} (ha : a ≤ m) (f : Fin (2 * m) → Bool) :
    last f = 2 * a ↔ S f (2 * a) = 0 ∧ ∀ j < 2 * (m - a), S f (2 * a + (j + 1)) ≠ 0 := by
  unfold last
  rw [Nat.findGreatest_eq_iff]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨?_, fun j hj => h2 (by omega) (by omega)⟩
    by_cases h0 : 2 * a = 0
    · rw [h0, S_zero]
    · exact h1 h0
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, fun _ => h1, fun k hk hk' => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = 2 * a + (j + 1) := ⟨k - 2 * a - 1, by omega⟩
    exact h2 j (by omega)

theorem card_lastZero' {a b N : ℕ} (hN : 2 * a + 2 * b = N) :
    #(univ.filter fun f : Fin N → Bool =>
        S f (2 * a) = 0 ∧ ∀ j < 2 * b, S f (2 * a + (j + 1)) ≠ 0) =
      (2 * a).choose a * (2 * b).choose b := by
  subst hN
  exact card_lastZero a b

/-- Summing the arcsine law over the time of the last zero:
`∑_{a+b=m} C(2a, a) C(2b, b) = 4^m`. -/
theorem sum_choose_mul_choose (m : ℕ) :
    ∑ a ∈ range (m + 1), (2 * a).choose a * (2 * (m - a)).choose (m - a) = 4 ^ m := by
  have htot : #(univ : Finset (Fin (2 * m) → Bool)) = 4 ^ m := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]; norm_num
  rw [← htot, card_eq_sum_card_fiberwise (f := fun f => last f / 2) (t := range (m + 1))
    (fun f _ => by have := last_le f; simp only [coe_range, Set.mem_Iio]; omega)]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≤ m := by simp only [mem_range] at ha; omega
  rw [← card_lastZero' (N := 2 * m) (by omega : 2 * a + 2 * (m - a) = 2 * m)]
  congr 1
  refine filter_congr fun f _ => ?_
  rw [← last_eq_iff ha' f]
  obtain ⟨r, hr⟩ := even_last f
  omega

end Arcsine
