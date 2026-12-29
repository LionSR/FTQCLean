/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.RenewalPair
import FTQCLean.ForMathlib.Combinatorics.RenewalTail

/-!
# Comparing marked words read in opposite directions

On a fixed line of sites, place intervals of width w at the marks.
Compare a word read left to right with a word read right to left.
Each short cycle can be covered completely by the two runs. A long
cycle costs at most its length. This comparison only uses additive
payoffs, so it does not require an explicit joint sampling algorithm.
-/

open Finset

namespace Renewal

variable {ι : Type*} [Fintype ι]
  {w a b n r k l : ℕ} {p t D L : ℝ} {x y : ι → ℕ}

/-- Sites with coordinates in the half-open interval [a,a+w). -/
def block (x : ι → ℕ) (w a : ℕ) : Finset ι :=
  univ.filter fun i => a ≤ x i ∧ x i < a + w

@[simp] theorem mem_block {i : ι} : i ∈ block x w a ↔ a ≤ x i ∧ x i < a + w := by
  simp [block]

theorem card_block (hx : Function.Injective x) (w a : ℕ) : #(block x w a) ≤ w := by
  have h : #(block x w a) ≤ #(Ico a (a + w)) := card_le_card_of_injOn x
    (fun _ hi => mem_Ico.2 (mem_block.1 hi)) hx.injOn
  simpa [Nat.card_Ico] using h

variable [DecidableEq ι]

theorem contiguous_block (x : ι → ℕ) (w : ℕ) : Contiguous (block x w) w := by
  intro a d i hi hd j hj
  simp only [mem_union, mem_block] at hj ⊢
  omega

theorem span_block (x : ι → ℕ) (hw : 0 < w) (a k : ℕ) :
    span (block x w) a k = block x (w + k) a := by
  ext i
  simp only [mem_span, mem_block]
  constructor
  · rintro ⟨d, hd, hd'⟩
    omega
  intro h
  exact ⟨min k (x i - a), by omega, by omega, by omega⟩

/-- After matching two runs at opposite ends of the same cycle,
any uncovered sites belong to the suffix or to a charged cycle. -/
private theorem leftover (hx : Function.Injective x)
    (hxy : ∀ i, x i + y i + 1 = a + b + n) (hw : 0 < w) (hr : r ≤ n)
    (hc : (r : ℝ) ≤ D * w → r ≤ w + k + (w + l)) (E F : Finset ι) :
    (#(block x n a \ ((span (block x w) a k ∪ E) ∪
      (span (block y w) (b + (n - r)) l ∪ F))) : ℝ) ≤
      charge w D r + #(block x (n - r) (a + r) \ (E ∪ F)) := by
  let S := if D * w < r then block x r a else ∅
  have hs : (S.card : ℝ) ≤ charge w D r := by
    unfold S charge
    split
    · exact_mod_cast card_block hx r a
    simp
  refine le_trans ?_ (add_le_add_left hs _)
  rw [span_block x hw, span_block y hw]
  norm_cast
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  have := hxy i
  simp only [mem_sdiff, mem_union, mem_block] at hi ⊢
  by_cases he : a + r ≤ x i
  · right
    refine ⟨⟨he, by omega⟩, ?_⟩
    exact fun h => hi.2 (h.imp (fun h => Or.inr h) (fun h => Or.inr h))
  left
  unfold S
  split
  · rw [mem_block]
    omega
  rename_i h'
  have := hc (le_of_not_gt h')
  omega

private theorem compare (hw : 2 ≤ w) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hs : 24 * (1 - w * t) * D ^ 2 ≤ 1) (f g : ℕ → ℝ)
    (hfg : ∀ i < r - w, ∀ j < r - w, ((r : ℝ) ≤ D * w → r ≤ w + i + (w + j)) →
      f i + g j ≤ L) :
    ∑ i ∈ range (r - w), t * count w t i * (f i + g i) ≤ t * mass w t (r - w) * L := by
  simp only [mul_assoc, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ ht
  rcases le_or_gt (r : ℝ) (D * w) with hr | hr
  · refine pair hw ht hu ?_ f g fun i hi j hj h => hfg i hi j hj fun _ => h
    calc
      _ ≤ 24 * (1 - w * t) * (D * w) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _)
          (mul_nonneg (by norm_num) (sub_nonneg.2 hu))
      _ ≤ _ := by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_of_le_one_left (sq_nonneg _) hs
  rw [mass, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (hfg i (mem_range.1 hi) i (mem_range.1 hi) fun h => False.elim (not_le.2 hr h))
    (count_nonneg ht _ _)

/-- **Two opposite words.** Assume that the sites have coordinates x
and y related by reflection of the segment. For a charge of two per
site left uncovered, the expected excess is bounded uniformly by an
exponentially small multiple of the free length. -/
theorem cover (hx : Function.Injective x) (hxy : ∀ i, x i + y i + 1 = a + b + n)
    (hw : 2 ≤ w) (hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hl : 1 ≤ 2 * w * p) (hD : 2 ≤ D) (hs : 24 * (1 - w * t) * D ^ 2 ≤ 1)
    (f g : Finset ι → ℝ)
    (hfg : ∀ E F, f E + g F ≤ L + 2 * #(block x n a \ (E ∪ F))) :
    word (block x w) t f w a n + word (block y w) t g w b n ≤
      total w t n * (L + 2 * tail D * (↑(n - w) : ℝ)) := by
  induction n using Nat.strong_induction_on generalizing a b L f g with
  | ind n ih =>
    rcases n.eq_zero_or_pos with hn | hn
    · subst n
      have h₀ : block x 0 a = ∅ := by ext; simp
      simpa [total, h₀] using hfg ∅ ∅
    rcases le_or_gt n w with hn' | hn'
    · rw [word_short _ _ _ hn hn', word_short _ _ _ hn hn']
      simp only [total, ite_eq_right hn.ne', ite_eq_right (not_lt.2 hn'), zero_mul, zero_add,
        le_refl]
    rw [first_cycle (contiguous_block _ _), last_cycle (contiguous_block y _),
      ite_eq_right hn.ne', ite_eq_right hn.ne', zero_add, zero_add, ← cycles_add]
    refine le_trans ?_ (budget (by omega) hp hq h ht hu hl hD L hn')
    refine sum_le_sum fun r hr => ?_
    have hr' := Nat.le_of_lt_succ (mem_range.1 hr)
    rw [mul_assoc (t * mass _ _ _)]
    refine compare hw ht hu hs _ _ fun i hi j _ hc => ?_
    refine ih (n - r) (by omega) (a := a + r) (b := b) (L := L + 2 * charge w D r)
      (fun u => by have := hxy u; omega) _ _ ?_
    intro E F
    have hh := leftover hx hxy (by omega : 0 < w) hr' hc E F
    apply le_trans (hfg _ _)
    linarith only [hh]

end Renewal
