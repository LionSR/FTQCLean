/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/


import FTQCLean.ForMathlib.Combinatorics.SkolemPairs
import FTQCLean.Machine.Transport.RailSmooth

/-!
# Compact rows for canceling a linear gradient

With primary at zero, seats `a`, `b` and `a + b` give a rectangular
second difference along the row. Prescribed-difference pairs pack
all the triples and give a closed error bound for curved profiles.
-/

open Finset ConstantOverheadCSS PermutationCat Polynomial

namespace AtomArray.Transport.Rail

noncomputable section

namespace LinearRow

variable {n : ℕ}

/-- Two short steps and their sum. -/
structure Tiles (n : ℕ) where
  width : ℕ
  a : Fin n → ℕ
  b : Fin n → ℕ
  positive : ∀ i, 0 < a i
  ordered : ∀ i j, a i < b j
  inside : ∀ i, a i + b i < width
  injA : Function.Injective a
  injB : Function.Injective b
  injC : Function.Injective (fun i => a i + b i)
  disjoint : ∀ i j, b i ≠ a j + b j

variable (T : Tiles n)

def seat (i : Fin n) : Option Bool → ℕ
  | none => T.a i + T.b i
  | some false => T.a i
  | some true => T.b i

def word : Option Bool → F2
  | none => 0
  | some _ => 1

private theorem unique (i j : Fin n) (b c : Option Bool) (he : seat T i b = seat T j c) :
    i = j ∧ b = c := by
  have h₀ := T.ordered i j
  have h₁ := T.ordered j i
  have h₂ := T.disjoint i j
  have h₃ := T.disjoint j i
  have h₄ := @T.injA i j
  have h₅ := @T.injB i j
  have h₆ : T.a i + T.b i = T.a j + T.b j → i = j := @T.injC i j
  rcases b with _ | (_|_) <;> rcases c with _ | (_|_) <;> simp [seat] at he ⊢ <;> grind

private def steps (δ : ℝ) (i : Fin n) (b : Bool) := δ * (if b then T.a i else T.b i : ℕ)

theorem difference (f : ℝ → ℝ) (x δ : ℝ) (i : Fin n) :
    f x + ∑ b, Collective.spin (word b) * f (x + δ * seat T i b) =
      Moment.difference (steps T δ i) univ f x := by
  rw [show (univ : Finset Bool) = insert true {false} by decide, Moment.difference_step _ _
    (by simp), show ({false} : Finset Bool) = insert false ∅ by rfl,
    Moment.difference_step _ _ (by simp), Moment.difference_step _ _ (by simp)]
  simp [Fintype.sum_option, Collective.spin, word, seat,
    Moment.difference, steps, mul_add, add_assoc]
  ring

def stencil : Stencil (Option Bool) n 2 where
  word := word
  width := T.width
  seat := seat T
  positive i b := by
    have := T.positive i
    have := T.ordered i i
    rcases b with _ | (_|_) <;> simp only [seat] <;> omega
  inside i b := by
    have := T.inside i
    rcases b with _ | (_|_) <;> simp only [seat] <;> omega
  unique := unique T
  balanced p hp x δ i := by
    rw [difference T (fun z => p.eval z)]
    exact Moment.cancel _ _ p (by simpa using hp) _

theorem sensitivity {M : ℕ} (h : ∀ i, T.a i * T.b i ≤ M) :
    (stencil T).Sensitivity (9 * M) := by
  constructor
  · positivity
  intro f C hf hm i
  have hc : 0 ≤ C := (norm_nonneg _).trans (hm 0)
  have ha := Moment.remainder (steps T 3 i) univ (f := f)
    (by simpa using hf) (M := C) (by simpa using hm) 0
  have he := difference T f 0 3 i
  simp only [zero_add] at he
  refine (congrArg norm he).trans_le (ha.trans ?_)
  simp only [Fintype.prod_bool, steps, Bool.false_eq_true, ↓reduceIte, norm_mul, Real.norm_natCast,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  have hl : (T.a i : ℝ) * T.b i ≤ M := by exact_mod_cast h i
  nlinarith [mul_le_mul_of_nonneg_right hl hc]

open SkolemPairs

/-- All orders, with no hole in residues zero and one modulo four
and just one unused seat in the other two residues. -/
def pack (n : ℕ) : Tiles n where
  width := 3 * n + slack n + 1
  a i := i.val + 1
  b i := n + left i
  positive _ := Nat.succ_pos _
  ordered i j := by have := positive j; omega
  inside i := by
    have h := bounded i
    unfold right at h
    omega
  injA := fun _ _ h => Fin.ext (Nat.succ.inj h)
  injB := fun _ _ h => left_injective (Nat.add_left_cancel h)
  injC := by
    intro i j he
    dsimp only at he
    apply right_injective
    unfold right
    omega
  disjoint i j he := by
    apply separate i j
    unfold right
    omega

theorem pack_sensitivity (n : ℕ) :
    (stencil (pack n)).Sensitivity (9 * (n * (2 * n + slack n) : ℕ)) := by
  refine sensitivity _ fun i => ?_
  have hi : i.val + 1 ≤ n := i.isLt
  have h₁ : n + left i + (i.val + 1) ≤ 3 * n + slack n := by
    have h := bounded i
    unfold right at h
    omega
  change (i.val + 1) * (n + left i) ≤ _
  nlinarith [Nat.mul_le_mul_left (i.val + 1) h₁, Nat.mul_le_mul_right n hi,
    Nat.mul_le_mul_left (i.val + 1) hi, Nat.mul_le_mul_right (slack n) hi]

section Optimal

variable {M : Type} [Fintype M] {k : ℕ} (S : Stencil M n k)

private def keep (w : M → ℕ) := ∑ b, if S.word b = 0 then w b else 0

private theorem count (w : M → ℕ) :
    (∑ b, Collective.spin (S.word b) * (w b : ℝ)) =
      2 * (keep S w : ℝ) - ↑(∑ b, w b) := by
  unfold keep
  rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  unfold Collective.spin
  split <;> simp
  ring

private theorem even_sum (hk : 2 ≤ k) (i : Fin n) :
    ∑ b, S.seat i b = 2 * keep S (S.seat i) := by
  have h := S.balanced X (by simpa using (show 1 < k by omega)) 0 1 i
  simp only [eval_X, zero_add, one_mul, count] at h
  exact_mod_cast (sub_eq_zero.mp h).symm

include S in
theorem tracks (hn : 0 < n) (hk : 2 ≤ k) : 3 ≤ Fintype.card M := by
  let i : Fin n := ⟨0,hn⟩
  have h := S.balanced 1 (by simpa using (show 0 < k by omega)) 0 1 i
  have ht := count S (fun _ => 1)
  simp only [Nat.cast_one, mul_one, sum_const, card_univ, smul_eq_mul] at ht
  simp only [eval_one, mul_one, ht] at h
  have he : 2 * keep S (fun _ => 1) + 1 = Fintype.card M := by
    exact_mod_cast (show 2 * (keep S (fun _ => 1) : ℝ) + 1 = Fintype.card M by linarith)
  have hp : 0 < keep S (fun _ => 1) := by
    have hu : 0 < Fintype.card M := by omega
    let b := Classical.choice (Fintype.card_pos_iff.mp hu)
    have hx : 0 < ∑ b, S.seat i b :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨b, mem_univ _, S.positive _ _⟩
    by_contra! hz
    have hz' (b : M) : S.word b ≠ 0 := by
      intro hb
      have he' : 0 < keep S (fun _ => 1) :=
        sum_pos' (fun _ _ => Nat.zero_le _) ⟨b, mem_univ _, by simp [hb]⟩
      omega
    rw [even_sum S hk, keep] at hx
    simp [hz'] at hx
  omega

private def position : Option (Fin n × M) → ℕ
  | none => 0
  | some (i,b) => S.seat i b

private theorem injective : Function.Injective (position S) := by
  rintro (_ | ⟨i,b⟩) (_ | ⟨j,c⟩) h
  · rfl
  · exact (S.positive j c).ne h |>.elim
  · exact (S.positive i b).ne' h |>.elim
  · exact congrArg some (Prod.ext (S.unique _ _ _ _ h).1 (S.unique _ _ _ _ h).2)

private theorem parity (n y : ℕ) (h : (3 * n + 1) * (3 * n) = (2 * y) * 2) :
    slack n = 0 := by
  let m := n / 4
  suffices n % 4 < 2 by unfold slack; omega
  by_contra! hx
  have hr : n = 4 * m + 2 ∨ n = 4 * m + 3 := by unfold m; omega
  rcases hr with h' | h' <;> rw [h'] at h <;> ring_nf at h <;> omega

/-- Minimum width for *any* signed stencil canceling constants
and slopes, including designs with additional partners. -/
theorem optimal (hn : 0 < n) (hk : 2 ≤ k) : (pack n).width ≤ S.width := by
  classical
  let Y := univ.image (position S)
  have hcard : Y.card = n * Fintype.card M + 1 := by
    rw [show Y = univ.image (position S) from rfl, card_image_of_injective _ (injective S)]
    simp
  have h₀ : 0 < S.width := by
    let b := Classical.choice (Fintype.card_pos_iff.mp
      (lt_of_lt_of_le (by decide : 0 < 3) (tracks S hn hk)))
    exact (Nat.zero_le _).trans_lt (S.inside ⟨0,hn⟩ b)
  have hsub : Y ⊆ range S.width := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    rw [mem_range]
    rcases a with _ | ⟨i,b⟩
    · exact h₀
    · exact S.inside i b
  have h₁ : 3 * n + 1 ≤ Y.card := by
    rw [hcard, mul_comm 3]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (tracks S hn hk)) _
  have h₂ : Y.card ≤ S.width := (card_le_card hsub).trans_eq (card_range _)
  change 3 * n + slack n + 1 ≤ _
  by_cases he : S.width = 3 * n + 1
  · have hy : Y = range S.width := eq_of_subset_of_card_le hsub (by rw [card_range]; omega)
    have hs : (∑ x ∈ range S.width, x) = 2 * ∑ i, keep S (S.seat i) := by
      rw [← hy, show Y = univ.image (position S) from rfl,
        sum_image (injective S).injOn, Fintype.sum_option, Fintype.sum_prod_type]
      simp [position, even_sum S hk, Finset.mul_sum]
    have hm := sum_range_id_mul_two S.width
    rw [hs, he, Nat.add_sub_cancel] at hm
    rw [parity _ _ hm.symm]
    omega
  · unfold slack
    omega

end Optimal

/-- A curvature-conscious table for the seven-comparison factory
with one additional allocation for preparation and one for contact. -/
def nine : Tiles 9 where
  width := 28
  a i := i.val + 1
  b := ![15,23,24,22,13,11,14,12,10]
  positive := by decide
  ordered := by decide
  inside := by decide
  injA := by unfold Function.Injective; decide
  injB := by unfold Function.Injective; decide
  injC := by unfold Function.Injective; decide
  disjoint := by decide

theorem nine_sensitivity : (stencil nine).Sensitivity 882 := by
  have he : (882 : ℝ) = 9 * (↑(98 : ℕ) : ℝ) := by norm_num
  rw [he]
  exact sensitivity nine (by decide)

theorem two_sensitivity : (stencil (pack 2)).Sensitivity 54 := by
  have he : (54 : ℝ) = 9 * (↑(6 : ℕ) : ℝ) := by norm_num
  rw [he]
  exact sensitivity (pack 2) (by decide)

end LinearRow

end

end AtomArray.Transport.Rail
