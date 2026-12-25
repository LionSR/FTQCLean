/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Probability.UnionBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums of local functions cannot read the logical bit of a ring

A ring is divided into `3m` consecutive blocks. The logical bit `s` is encoded as `s, s, …, s`,
and every bit is flipped independently with probability `p ≤ 1/2`. Let `F` be a sum modulo `2` of
functions each of which depends on two adjacent blocks only (`IsLocalSum`). Then `F` differs from
the logical bit with probability at least `η/2`, and also agrees with it with probability at least
`η/2`, where `η = (p / (2 (1-p)))^(2B) / 4` and `B` bounds the length of a block (`mass_ge`, with
the logical bit summed over and not averaged). The bound does not depend on the number of blocks.

The reason: if `F` is right for `y` with both logical bits, then `F (y + 1) ≠ F y`. As `F` is a sum
of local functions, already the flip of one block, or of two adjacent blocks, changes `F`
(`exists_flip`). So with a constant probability a change of a few bits makes `F` wrong.
-/

open Finset

namespace RingParity

variable {P : Type*} [Fintype P] [DecidableEq P] {m : ℕ} [NeZero m]

/-- The weight of a bit that is `1` with probability `p`. -/
def bitWeight (p : ℝ) (a : F2) : ℝ := if a = 0 then 1 - p else p

/-- The weight of independent bits. -/
def weight (p : ℝ) (y : P → F2) : ℝ := ∏ x, bitWeight p (y x)

omit [DecidableEq P] in
theorem weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : P → F2) : 0 ≤ weight p y :=
  prod_nonneg fun x _ => by unfold bitWeight; split_ifs <;> linarith

theorem sum_weight (p : ℝ) : ∑ y : P → F2, weight p y = 1 := by
  unfold weight
  rw [← Fintype.prod_sum fun (_ : P) a => bitWeight p a]
  refine prod_eq_one fun x _ => ?_
  rw [show (univ : Finset F2) = {0, 1} by decide, sum_pair (by decide)]
  simp [bitWeight]

omit [DecidableEq P] in
/-- Changing `y` on a set of at most `n` places changes the weight at most by `(p/(1-p))^n`. -/
theorem weight_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {y y' : P → F2} {A : Finset P} {n : ℕ}
    (hA : #A ≤ n) (h : ∀ x ∉ A, y x = y' x) :
    (p / (1 - p)) ^ n * weight p y ≤ weight p y' := by
  classical
  have hq : 0 < 1 - p := by linarith
  have hl0 : 0 ≤ p / (1 - p) := by positivity
  have hl1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  have hb : ∀ a, 0 ≤ bitWeight p a := fun a => by unfold bitWeight; split_ifs <;> linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl0 hl1 hA)
    (weight_nonneg hp0.le (by linarith) y)).trans ?_
  have hC : (p / (1 - p)) ^ #A = ∏ x, if x ∈ A then p / (1 - p) else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 2; ext; simp
  unfold weight
  rw [hC, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun x _ => mul_nonneg (by split_ifs <;> positivity) (hb _)) fun x _ => ?_
  split_ifs with hx
  · have h1 : p / (1 - p) * (1 - p) = p := div_mul_cancel₀ _ hq.ne'
    have h2 : p / (1 - p) * p ≤ p := mul_le_of_le_one_left hp0.le hl1
    unfold bitWeight
    split_ifs <;> linarith
  · rw [one_mul, h x hx]

variable (blk : P → ZMod (3 * m))

/-- `G` depends only on the bits in the blocks `j` and `j + 1`. -/
def DependsOnPair {M : Type*} (j : ZMod (3 * m)) (G : (P → F2) → M) : Prop :=
  ∀ y y', (∀ x, blk x = j ∨ blk x = j + 1 → y x = y' x) → G y = G y'

/-- `F` is a sum of functions of two adjacent blocks. -/
def IsLocalSum (F : (P → F2) → F2) : Prop :=
  ∃ G : ZMod (3 * m) → (P → F2) → F2, (∀ j, DependsOnPair blk j (G j)) ∧ ∀ y, F y = ∑ j, G j y

variable {blk}

/-- Flip all bits in the blocks of `S`. -/
def flipOn (blk : P → ZMod (3 * m)) (S : Finset (ZMod (3 * m))) (y : P → F2) : P → F2 :=
  fun x => if blk x ∈ S then y x + 1 else y x

omit [Fintype P] [DecidableEq P] in
theorem zmod_ne (m : ℕ) [NeZero m] : (1 : ZMod (3 * m)) ≠ 0 ∧ (2 : ZMod (3 * m)) ≠ 0 := by
  have hm : 1 ≤ m := NeZero.pos m
  constructor
  · intro h
    have := (ZMod.natCast_eq_zero_iff 1 (3 * m)).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  · intro h
    have := (ZMod.natCast_eq_zero_iff 2 (3 * m)).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)

omit [Fintype P] [DecidableEq P] in
/-- If flipping all bits changes `F`, flipping one block or two adjacent blocks does. -/
theorem exists_flip {F : (P → F2) → F2} (hF : IsLocalSum blk F) {y : P → F2}
    (h : F (fun x => y x + 1) ≠ F y) :
    ∃ j, F (flipOn blk {j, j + 1} y) ≠ F y ∨ F (flipOn blk {j} y) ≠ F y := by
  obtain ⟨G, hG, hFG⟩ := hF
  by_contra hno
  push Not at hno
  refine h ?_
  obtain ⟨h1, h2⟩ := zmod_ne m
  -- the summand `i` for a flip of the blocks `S` depends on `S ∩ {i, i + 1}`
  have hcongr : ∀ (S S' : Finset (ZMod (3 * m))) i, (i ∈ S ↔ i ∈ S') → (i + 1 ∈ S ↔ i + 1 ∈ S') →
      G i (flipOn blk S y) = G i (flipOn blk S' y) := by
    intro S S' i h3 h4
    refine hG i _ _ fun x hx => ?_
    unfold flipOn
    rcases hx with hx | hx <;> rw [hx]
    · simp only [h3]
    · simp only [h4]
  set a : ZMod (3 * m) → F2 := fun i => G i (flipOn blk {i} y) + G i y
  set b : ZMod (3 * m) → F2 := fun i => G i (flipOn blk {i + 1} y) + G i y
  set c : ZMod (3 * m) → F2 := fun i => G i (flipOn blk {i, i + 1} y) + G i y
  have hempty : ∀ i, G i (flipOn blk ∅ y) = G i y := fun i =>
    congrArg (G i) (funext fun x => ite_eq_right (notMem_empty _))
  have hsingle : ∀ j, a j + b (j - 1) = 0 := by
    intro j
    have h3 : ∑ i, (G i (flipOn blk {j} y) + G i y) = 0 := by
      rw [sum_add_distrib, ← hFG, ← hFG, (hno j).2, F2.add_self]
    rw [← h3, ← sum_subset (subset_univ {j, j - 1}) fun i _ hi => ?_,
      sum_pair (fun h => h1 (sub_eq_self.1 h.symm))]
    · simp [a, b]
    · simp only [mem_insert, mem_singleton, not_or] at hi
      rw [hcongr {j} ∅ i (by simp [hi.1]) (by simp [← eq_sub_iff_add_eq, hi.2]), hempty,
        F2.add_self]
  have hpair : ∀ j, c j + b (j - 1) + a (j + 1) = 0 := by
    intro j
    have h3 : ∑ i, (G i (flipOn blk {j, j + 1} y) + G i y) = 0 := by
      rw [sum_add_distrib, ← hFG, ← hFG, (hno j).1, F2.add_self]
    have h4 : j ≠ j - 1 := fun h => h1 (sub_eq_self.1 h.symm)
    have h5 : j ≠ j + 1 := fun h => h1 (left_eq_add.1 h)
    have h6 : j - 1 ≠ j + 1 := fun h => h2 (by
      have := congrArg (· - (j - 1)) h
      simp only [sub_self] at this
      rw [this]; ring)
    have h7 : j + 1 + 1 ≠ j := fun h => h2 (by
      have := congrArg (· - j) h
      simp only [sub_self] at this
      rw [← this]; ring)
    rw [← h3, ← sum_subset (subset_univ {j, j - 1, j + 1}) fun i _ hi => ?_,
      sum_insert (by simp [h4, h5]), sum_pair h6, add_assoc]
    · refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
      · change G _ _ + _ = _
        rw [sub_add_cancel]
        rw [hcongr {j} {j, j + 1} (j - 1) (by simp [h4.symm, h6]) (by simp)]
      · change G _ _ + _ = _
        rw [hcongr {j + 1} {j, j + 1} (j + 1) (by simp) (by simp [h7])]
    · simp only [mem_insert, mem_singleton, not_or] at hi
      rw [hcongr {j, j + 1} ∅ i (by simp [hi.1, hi.2.2])
        (by simp [← eq_sub_iff_add_eq, hi.2.1, hi.1]), hempty, F2.add_self]
  have hshift : ∀ (g : ZMod (3 * m) → F2) d, ∑ j, g (j + d) = ∑ j, g j := fun g d =>
    Fintype.sum_equiv (Equiv.addRight d) _ _ fun _ => rfl
  have hS1 : ∑ j, a j + ∑ j, b j = 0 := by
    rw [← hshift b (-1), ← sum_add_distrib]
    exact sum_eq_zero fun j _ => by rw [← sub_eq_add_neg]; exact hsingle j
  have hS2 : ∑ j, c j + ∑ j, b j + ∑ j, a j = 0 := by
    rw [← hshift b (-1), ← hshift a 1, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun j _ => by rw [← sub_eq_add_neg]; exact hpair j
  have hS3 : ∑ j, c j = 0 := by
    rw [add_assoc, add_comm (∑ j, b j), hS1, add_zero] at hS2; exact hS2
  have h8 : F (fun x => y x + 1) + F y = 0 := by
    rw [hFG, hFG, ← sum_add_distrib, ← hS3]
    refine sum_congr rfl fun j _ => ?_
    simp only [c]
    congr 1
    refine hG j _ _ fun x hx => ?_
    unfold flipOn
    rw [ite_eq_left (by simpa using hx)]
  have := congrArg (· + F y) h8
  simpa [add_assoc, F2.add_self] using this

/-! ### The probability of being wrong -/

/-- The class of a block modulo `3`. -/
def cls (m : ℕ) : ZMod (3 * m) →+* ZMod 3 := ZMod.castHom (dvd_mul_right 3 m) (ZMod 3)

/-- `F` is not constant under changes of `y` in the blocks `j`, `j + 1`. -/
def Pivotal (blk : P → ZMod (3 * m)) (F : (P → F2) → F2) (j : ZMod (3 * m)) (y : P → F2) : Prop :=
  ∃ u u', (∀ x, ¬ (blk x = j ∨ blk x = j + 1) → u x = y x ∧ u' x = y x) ∧ F u ≠ F u'

omit [Fintype P] [DecidableEq P] in
/-- Whether the pair `j` is pivotal does not depend on the bits in the pairs of the same class. -/
theorem Pivotal.congr {F : (P → F2) → F2} (hF : IsLocalSum blk F) {j : ZMod (3 * m)}
    {y y' : P → F2} (h : ∀ x, ¬ (∃ i, cls m i = cls m j ∧ (blk x = i ∨ blk x = i + 1)) → y x = y' x)
    (hj : Pivotal blk F j y) : Pivotal blk F j y' := by
  classical
  obtain ⟨G, hG, hFG⟩ := hF
  obtain ⟨u, u', hu, hne⟩ := hj
  set v : P → F2 := fun x => if blk x = j ∨ blk x = j + 1 then u x else y' x
  set v' : P → F2 := fun x => if blk x = j ∨ blk x = j + 1 then u' x else y' x
  refine ⟨v, v', fun x hx => ⟨ite_eq_right hx, ite_eq_right hx⟩, fun heq => hne ?_⟩
  have key : ∀ i, G i u + G i u' = G i v + G i v' := by
    intro i
    by_cases hi : i = j - 1 ∨ i = j ∨ i = j + 1
    · -- the bits of the neighbouring blocks agree
      have hout : ∀ x, (blk x = i ∨ blk x = i + 1) → ¬ (blk x = j ∨ blk x = j + 1) →
          y x = y' x := by
        intro x hx hxj
        have hx' : blk x = j - 1 ∨ blk x = j + 2 := by
          have h11 : j + 1 + 1 = j + 2 := by ring
          rcases hi with rfl | rfl | rfl <;> rcases hx with hx | hx <;>
            simp_all
        refine h x ?_
        rintro ⟨i', hi', hx''⟩
        have aux : ∀ c : ZMod 3, c - 1 ≠ c ∧ c - 1 ≠ c + 1 ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 := by
          decide
        obtain ⟨a1, a2, a3, a4⟩ := aux (cls m j)
        rcases hx' with hx' | hx' <;> rcases hx'' with hx'' | hx'' <;> rw [hx'] at hx'' <;>
          have h3 := congrArg (cls m) hx'' <;>
          simp only [map_sub, map_add, map_one, map_ofNat, hi'] at h3
        · exact a1 h3
        · exact a2 h3
        · exact a3 h3
        · exact a4 h3
      congr 1 <;> refine hG i _ _ fun x hx => ?_
      · by_cases hxj : blk x = j ∨ blk x = j + 1
        · simp only [v, ite_eq_left hxj]
        · simp only [v, ite_eq_right hxj, (hu x hxj).1, hout x hx hxj]
      · by_cases hxj : blk x = j ∨ blk x = j + 1
        · simp only [v', ite_eq_left hxj]
        · simp only [v', ite_eq_right hxj, (hu x hxj).2, hout x hx hxj]
    · have hno : ∀ x, (blk x = i ∨ blk x = i + 1) → ¬ (blk x = j ∨ blk x = j + 1) := by
        push Not at hi
        rintro x (hx | hx) (h | h) <;> rw [hx] at h
        · exact hi.2.1 h
        · exact hi.2.2 h
        · exact hi.1 (eq_sub_of_add_eq h)
        · exact hi.2.1 (add_right_cancel h)
      rw [hG i u u' fun x hx => (hu x (hno x hx)).1.trans (hu x (hno x hx)).2.symm,
        hG i v v' fun x hx => by simp only [v, v', ite_eq_right (hno x hx)], F2.add_self,
        F2.add_self]
  have h1 : F u + F u' = 0 := by
    rw [hFG, hFG, ← sum_add_distrib, sum_congr rfl fun i _ => key i, sum_add_distrib, ← hFG,
      ← hFG, heq, F2.add_self]
  have := congrArg (· + F u') h1
  simpa [add_assoc, F2.add_self] using this

open Classical in
/-- **A sum of local functions is wrong with a constant probability**, and right with a constant
probability. For independent bits of rate `0 < p ≤ 1/2`, blocks of at most `B` places, and each
`a`, the weight of the pairs `(s, y)` with `F (y + s) + s = a` is at least
`(p / (1-p) / 2)^(2B) / 4`. -/
theorem mass_ge {F : (P → F2) → F2} (hF : IsLocalSum blk F) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) {B : ℕ} (hB : ∀ j, #(univ.filter fun x => blk x = j) ≤ B) (a : F2) :
    (p / (1 - p) / 2) ^ (2 * B) / 4 ≤
      ∑ s : F2, ∑ y : P → F2 with F (fun x => y x + s) + s = a, weight p y := by
  have hq : 0 < 1 - p := by linarith
  have hl0 : 0 < p / (1 - p) := by positivity
  have hl1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  set lam := p / (1 - p)
  have hw0 : ∀ y : P → F2, 0 ≤ weight p y := weight_nonneg hp0.le (by linarith)
  set θ := (lam / 2) ^ (2 * B)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  set M := ∑ s : F2, ∑ y : P → F2 with F (fun x => y x + s) + s = a, weight p y with hM
  -- the two summands
  have hMs : M = ∑ y with F y = a, weight p y +
      ∑ y with F (fun x => y x + 1) + 1 = a, weight p y := by
    rw [hM, show (univ : Finset F2) = {0, 1} by decide, sum_pair (by decide)]
    simp only [add_zero]
  set W₀ := ∑ y with F y = a, weight p y
  set W₁ := ∑ y with F (fun x => y x + 1) + 1 = a, weight p y
  have hW1 : 0 ≤ W₁ := sum_nonneg fun y _ => hw0 y
  -- the pivotal pairs of one class
  set piv : ZMod 3 → (P → F2) → Finset (ZMod (3 * m)) := fun c y =>
    univ.filter fun j => cls m j = c ∧ Pivotal blk F j y
  set Q : ZMod 3 → Finset (P → F2) := fun c => univ.filter fun y => F y ≠ a ∧ (piv c y).Nonempty
  have hcover : (1 : ℝ) ≤ W₀ + W₁ + ∑ c, ∑ y ∈ Q c, weight p y := by
    rw [← sum_weight (P := P) p]
    have hsub : (univ : Finset (P → F2)) ⊆ (univ.filter (fun y => F y = a) ∪
        univ.filter (fun y => F (fun x => y x + 1) + 1 = a)) ∪ univ.biUnion Q := by
      intro y _
      by_cases h1 : F y = a
      · simp [h1]
      by_cases h2 : F (fun x => y x + 1) + 1 = a
      · simp [h2]
      refine mem_union_right _ ?_
      have h3 : F (fun x => y x + 1) ≠ F y := by
        revert h1 h2
        generalize F (fun x => y x + 1) = b
        generalize F y = c
        clear_value W₁
        clear * -
        revert a b c; decide
      obtain ⟨j, hj⟩ := exists_flip hF h3
      refine mem_biUnion.2 ⟨cls m j, mem_univ _, mem_filter.2 ⟨mem_univ _, h1, j,
        mem_filter.2 ⟨mem_univ _, rfl, ?_⟩⟩⟩
      rcases hj with hj | hj
      · exact ⟨_, y, fun x hx => ⟨ite_eq_right (by simpa using hx), rfl⟩, hj⟩
      · exact ⟨_, y, fun x hx => ⟨ite_eq_right (by
          rw [mem_singleton]; exact fun h => hx (Or.inl h)), rfl⟩, hj⟩
    have hun : ∀ X Y : Finset (P → F2), ∑ y ∈ X ∪ Y, weight p y ≤
        ∑ y ∈ X, weight p y + ∑ y ∈ Y, weight p y := fun X Y => by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun y _ => hw0 y)
    refine (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw0 y).trans
      ((hun _ _).trans (add_le_add (hun _ _) ?_))
    exact sum_biUnion_le_sum_of_nonneg _ _ _ hw0
  -- each class is controlled by the error of `F`
  have hclass : ∀ c, θ * ∑ y ∈ Q c, weight p y ≤ W₀ := by
    intro c
    -- change `y` in the first pivotal pair so that `F` takes the value `a`
    have hchoice : ∀ y ∈ Q c, ∃ y', F y' = a ∧ piv c y' = piv c y ∧ ∃ j,
        (piv c y).toList.head? = some j ∧ ∀ x, ¬ (blk x = j ∨ blk x = j + 1) → y' x = y x := by
      intro y hy
      obtain ⟨-, -, hne⟩ := mem_filter.1 hy
      obtain ⟨j, hj⟩ : ∃ j, (piv c y).toList.head? = some j := by
        cases hl : (piv c y).toList with
        | nil => exact absurd (toList_eq_nil.1 hl) hne.ne_empty
        | cons j l => exact ⟨j, rfl⟩
      have hjm : j ∈ piv c y := mem_toList.1 (List.mem_of_head? hj)
      obtain ⟨-, hjc, u, u', hu, huu⟩ := mem_filter.1 hjm
      obtain ⟨y', hy', hy''⟩ : ∃ y', F y' = a ∧
          ∀ x, ¬ (blk x = j ∨ blk x = j + 1) → y' x = y x := by
        by_cases h1 : F u = a
        · exact ⟨u, h1, fun x hx => (hu x hx).1⟩
        · refine ⟨u', ?_, fun x hx => (hu x hx).2⟩
          have aux : ∀ a b c : F2, b ≠ a → b ≠ c → c = a := by decide
          exact aux a _ _ h1 huu
      refine ⟨y', hy', ?_, j, hj, hy''⟩
      ext i
      have hagree : ∀ i, cls m i = c →
          ∀ x, ¬ (∃ i', cls m i' = cls m i ∧ (blk x = i' ∨ blk x = i' + 1)) → y' x = y x :=
        fun i hi x hx => hy'' x fun h => hx ⟨j, hjc.trans hi.symm, h⟩
      simp only [piv, mem_filter, mem_univ, true_and]
      exact and_congr_right fun hi => ⟨Pivotal.congr hF (hagree i hi),
        Pivotal.congr hF fun x hx => (hagree i hi x hx).symm⟩
    choose! Ψ hΨF hΨp J hJ hΨy using hchoice
    have hpair : ∀ j : ZMod (3 * m),
        #(univ.filter fun x => blk x = j ∨ blk x = j + 1) ≤ 2 * B := fun j => by
      rw [filter_or, two_mul]
      exact (card_union_le _ _).trans (add_le_add (hB _) (hB _))
    have h1 : lam ^ (2 * B) * ∑ y ∈ Q c, weight p y ≤ ∑ y ∈ Q c, weight p (Ψ y) := by
      rw [mul_sum]
      refine sum_le_sum fun y hy => weight_le hp0 hp (hpair (J y)) fun x hx => ?_
      exact (hΨy y hy x (by simpa using hx)).symm
    have h2 : ∑ y ∈ Q c, weight p (Ψ y) ≤ 2 ^ (2 * B) * W₀ := by
      rw [← sum_fiberwise_of_maps_to (t := univ.filter fun y => F y = a) (g := Ψ)
        fun y hy => mem_filter.2 ⟨mem_univ _, hΨF y hy⟩, mul_sum]
      refine sum_le_sum fun y' _ => ?_
      rw [sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2], sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hw0 y')
      -- the fibre is determined by the bits in one pair
      rcases ((Q c).filter fun y => Ψ y = y').eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
      · rw [h0]; simp
      obtain ⟨hy₀Q, hy₀'⟩ := mem_filter.1 hy₀
      set A := univ.filter fun x => blk x = J y₀ ∨ blk x = J y₀ + 1 with hA
      have hJeq : ∀ y ∈ (Q c).filter (fun y => Ψ y = y'), J y = J y₀ := fun y hy => by
        obtain ⟨hyQ, hy'⟩ := mem_filter.1 hy
        have h3 := hJ y hyQ
        rw [← hΨp y hyQ, hy', ← hy₀', hΨp y₀ hy₀Q, hJ y₀ hy₀Q] at h3
        exact (Option.some.inj h3).symm
      have hcard : #((Q c).filter fun y => Ψ y = y') ≤ 2 ^ #A := by
        have h4 : #((Q c).filter fun y => Ψ y = y') ≤ #(univ : Finset (A → F2)) := by
          refine card_le_card_of_injOn (fun y x => y x) (fun _ _ => mem_univ _) ?_
          intro y hy y₁ hy₁ heq
          funext x
          by_cases hx : x ∈ A
          · exact congrFun heq ⟨x, hx⟩
          · have hx' : ¬ (blk x = J y₀ ∨ blk x = J y₀ + 1) := by simpa [hA] using hx
            obtain ⟨hyQ, hy'⟩ := mem_filter.1 (mem_coe.1 hy)
            obtain ⟨hy₁Q, hy₁'⟩ := mem_filter.1 (mem_coe.1 hy₁)
            rw [← hΨy y hyQ x (by rwa [hJeq y (mem_coe.1 hy)]),
              ← hΨy y₁ hy₁Q x (by rwa [hJeq y₁ (mem_coe.1 hy₁)]), hy', hy₁']
        refine h4.trans (le_of_eq ?_)
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
      calc ((#((Q c).filter fun y => Ψ y = y') : ℕ) : ℝ) ≤ ((2 ^ #A : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = 2 ^ #A := by push_cast; rfl
        _ ≤ 2 ^ (2 * B) := pow_le_pow_right₀ (by norm_num) (hpair _)
    have h5 : θ * 2 ^ (2 * B) = lam ^ (2 * B) := by
      rw [← mul_pow]; congr 1; ring
    have h6 := h1.trans h2
    rw [← h5] at h6
    have h7 : (0 : ℝ) < 2 ^ (2 * B) := by positivity
    refine le_of_mul_le_mul_left ?_ h7
    linarith
  have h3 : θ * ∑ c, ∑ y ∈ Q c, weight p y ≤ 3 * W₀ := by
    rw [mul_sum]
    calc ∑ c, θ * ∑ y ∈ Q c, weight p y ≤ ∑ _c : ZMod 3, W₀ := sum_le_sum fun c _ => hclass c
      _ = 3 * W₀ := by simp
  rw [hMs]
  nlinarith

end RingParity
