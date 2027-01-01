/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Compensation
import FTQCLean.ForMathlib.Combinatorics.Renewal.Cover

/-!
# Covering by exchanges of renewal cycles

For a long gap, match the opposite word with two nearly full cycles.
Put the larger of the two at the end where the gap occurs. Reversing
the order in both words compensates the unused marginals. This extends
the admissible cycle length from order w/√(1-wt) to order w/(1-wt).
-/

open Finset

namespace Renewal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {x y : ι → ℕ} {n w r k i j : ℕ} {t p D : ℝ}

/-- A comparison on a residual segment of length n with two offsets. -/
private structure Test (ι : Type*) where
  a : ℕ
  b : ℕ
  n : ℕ
  f : Finset ι → ℝ
  g : Finset ι → ℝ
  L : ℝ

namespace Test

variable (T : Test ι) (x y : ι → ℕ)

private def Valid : Prop :=
  (∀ u, x u + y u + 1 = T.a + T.b + T.n) ∧
  ∀ E F, T.f E + T.g F ≤ T.L + 2 * #(block x T.n T.a \ (E ∪ F))

/-- Consume the specified left and right runs, allowing cost c. -/
private noncomputable def take (r : ℕ) (U V : Finset ι) (c : ℝ) : Test ι :=
  ⟨T.a + r, T.b, T.n - r, fun E => T.f (U ∪ E), fun F => T.g (V ∪ F), T.L + 2 * c⟩

private noncomputable def step (w : ℕ) (D : ℝ) (r i : ℕ) : Test ι :=
  T.take r (span (block x w) T.a i) (span (block y w) (T.b + (T.n - r)) i) (charge w D r)

/-- Score after subtracting the proposed bound. -/
private noncomputable def score (w : ℕ) (t D : ℝ) : ℝ :=
  word (block x w) t T.f w T.a T.n + word (block y w) t T.g w T.b T.n -
    total w t T.n * (T.L + 2 * tail D * (↑(T.n - w) : ℝ))

private noncomputable def one (w : ℕ) (t D : ℝ) (r i : ℕ) : ℝ :=
  (T.step x y w D r i).score x y w t D

private noncomputable def two (w : ℕ) (t D : ℝ) (r i s j : ℕ) : ℝ :=
  (T.step x y w D r i).one x y w t D s j

variable {T x y}

private theorem Valid.take (h : T.Valid x y) (hr : r ≤ T.n) {U V : Finset ι}
    (hc : block x r T.a ⊆ U ∪ V) : (T.take r U V 0).Valid x y := by
  refine ⟨fun u => by have := h.1 u; simp only [Test.take]; omega, ?_⟩
  intro E F
  simp only [Test.take, mul_zero, add_zero]
  refine le_trans (h.2 _ _) (add_le_add_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (card_le_card ?_)) (by norm_num)) _)
  intro u hu
  simp only [mem_sdiff, mem_union, mem_block] at hu ⊢
  have hh : T.a + r ≤ x u := by
    by_contra! h'
    have := mem_union.1 (hc (mem_block.2 ⟨hu.1.1, h'⟩))
    tauto
  exact ⟨⟨hh, by omega⟩, by tauto⟩

private theorem Valid.runs (h : T.Valid x y) (hx : Function.Injective x)
    (hw : 0 < w) (hr : r ≤ T.n)
    (hc : (r : ℝ) ≤ D * w → r ≤ w + i + (w + j)) :
    (T.take r (span (block x w) T.a i) (span (block y w) (T.b + (T.n - r)) j)
      (charge w D r)).Valid x y := by
  refine ⟨fun u => by have := h.1 u; simp only [Test.take]; omega, ?_⟩
  intro E F
  simp only [Test.take]
  exact (h.2 _ _).trans (by linarith only [leftover hx h.1 hw hr hc E F])

private theorem Valid.reserved (h : T.Valid x y) (hx : Function.Injective x)
    (hw : 0 < w) (hr : r ≤ T.n) (hs : reserve w t D r i ≠ 0) :
    (T.step x y w D r i).Valid x y := by
  have := reserve_support hs
  exact h.runs hx hw hr (fun _ => by omega)

private theorem score_le (T : Test ι) (x y : ι → ℕ)
    (hw : 0 < w) (hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hl : 1 ≤ 2 * w * p) (hD : 2 ≤ D) (hn : w < T.n) :
    T.score x y w t D ≤ cycles w t T.n (T.one x y w t D) := by
  unfold score
  rw [first_cycle (contiguous_block _ _), last_cycle (contiguous_block y _),
    ite_eq_right (by omega : T.n ≠ 0), ite_eq_right (by omega : T.n ≠ 0),
    zero_add, zero_add, ← cycles_add]
  simp only [one, step, take, score, cycles, mul_sub, sum_sub_distrib]
  refine sub_le_sub le_rfl ?_
  simpa only [mass, ← sum_mul, ← mul_sum, mul_assoc] using budget hw hp hq h ht hu hl hD T.L hn

private theorem rest_le (hT : T.Valid x y) (hx : Function.Injective x)
    (hw : 2 ≤ w) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hD : 2 ≤ D) (hd : 2048 * (1 - w * t) * D ≤ 1)
    (ih : ∀ S : Test ι, S.n < T.n → S.Valid x y → S.score x y w t D ≤ 0)
    (hr : r ≤ T.n) :
    ∑ i ∈ range (r - w), rest w t D r i * T.one x y w t D r i ≤ 0 := by
  have hp : 0 < w := by omega
  have ha : ∀ i < r - w, 0 ≤ rest w t D r i := fun _ hi => rest_nonneg hw ht hu hD hd hi
  rcases le_or_gt (r : ℝ) (D * w) with hh | hh
  swap
  · refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (ha i (mem_range.1 hi)) ?_
    have := mem_range.1 hi
    exact ih (T.step x y w D r i) (by simp only [step, take]; omega)
      (hT.runs hx hp hr fun h => False.elim (not_le.2 hh h))
  let F (i) := word (block x w) t (fun E => T.f (span (block x w) T.a i ∪ E))
    w (T.a + r) (T.n - r)
  let G (j) := word (block y w) t
    (fun E => T.g (span (block y w) (T.b + (T.n - r)) j ∪ E)) w T.b (T.n - r)
  let C := total w t (T.n - r) *
    (T.L + 2 * charge w D r + 2 * tail D * (↑(T.n - r - w) : ℝ))
  have hf (i) (hi : i < r - w) (j) (_hj : j < r - w) (he : r ≤ w + i + (w + j)) :
      F i + G j ≤ C := by
    have hx' := hT.runs hx hp hr (i := i) (j := j) (D := D) fun _ => he
    have hy := ih _ (by simp only [take]; omega) hx'
    simp only [score, take, sub_nonpos] at hy
    exact hy
  simp only [one, step, score, take, mul_sub, sum_sub_distrib, ← sum_mul, sub_nonpos]
  exact pair_of_dominates hp ha (rest_dominates hw ht hu hD hd hh) F G hf

/-- A cyclic permutation on the right preserves the sum of scores. -/
private theorem permute (T : Test ι) (x y : ι → ℕ) (w : ℕ) (t D : ℝ)
    (r : ℕ) (A B C P Q R : Finset ι) :
    (T.take r A P 0).score x y w t D + (T.take r B Q 0).score x y w t D +
      (T.take r C R 0).score x y w t D =
    (T.take r A Q 0).score x y w t D + (T.take r B R 0).score x y w t D +
      (T.take r C P 0).score x y w t D := by
  simp only [score, take]
  ring

private theorem two_eq (T : Test ι) (x y : ι → ℕ) (t : ℝ) {s : ℕ} (i j : ℕ)
    (hk : charge w D k = 0) (hs : charge w D s = 0) :
    T.two x y w t D k i s j =
      (T.take (k + s)
        (span (block x w) T.a i ∪ span (block x w) (T.a + k) j)
        (span (block y w) (T.b + (T.n - k)) i ∪
          span (block y w) (T.b + (T.n - (k + s))) j) 0).score x y w t D := by
  simp only [two, one, step, take, hk, hs, mul_zero, add_zero, add_assoc, union_assoc, Nat.sub_sub]

private theorem three (hT : T.Valid x y) (hw : 0 < w)
    (ih : ∀ S : Test ι, S.n < T.n → S.Valid x y → S.score x y w t D ≤ 0)
    (hr : r ≤ T.n) (hk : k ≤ r) (he : exchange w t D r k ≠ 0)
    (hi : reserve w t D k i ≠ 0) (hj : reserve w t D (r - k) j ≠ 0) :
    T.one x y w t D r k + T.two x y w t D k i (r - k) j +
      T.two x y w t D (r - k) j k i ≤ 0 := by
  have ha := exchange_support he
  have hb := reserve_support hi
  have hc := reserve_support hj
  have h₁ : charge w D r = 0 := ite_eq_right (not_lt.2 ha.1)
  have h₂ : charge w D k = 0 := ite_eq_right (not_lt.2 hb.2.1)
  have h₃ : charge w D (r - k) = 0 := ite_eq_right (not_lt.2 hc.2.1)
  rw [two_eq T x y t i j h₂ h₃, two_eq T x y t j i h₃ h₂,
    Nat.add_sub_of_le hk, Nat.sub_add_cancel hk, one, step, h₁, permute]
  have h (A B : Finset ι) (hh : block x r T.a ⊆ A ∪ B) :
      (T.take r A B 0).score x y w t D ≤ 0 :=
    ih _ (by simp only [take]; omega) (hT.take hr hh)
  refine add_nonpos (add_nonpos (h _ _ ?_) (h _ _ ?_)) (h _ _ ?_)
  all_goals
    intro u hu
    have := hT.1 u
    simp only [span_block _ hw, mem_block, mem_union] at hu ⊢
    omega

private theorem bound (hx : Function.Injective x) (hw : 2 ≤ w) (hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hl : 1 ≤ 2 * w * p) (hD : 2 ≤ D) (hd : 2048 * (1 - w * t) * D ≤ 1)
    (T : Test ι) (hT : T.Valid x y) :
    T.score x y w t D ≤ 0 ∧
      T.score x y w t D - reserved w t D T.n (T.one x y w t D) ≤ 0 := by
  have hw₀ : 0 < w := by omega
  induction hn : T.n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    subst n
    rcases le_or_gt T.n w with hn' | hn'
    · have hs : reserved w t D T.n (T.one x y w t D) = 0 := by
        refine sum_eq_zero fun k hk => ?_
        have := mem_range.1 hk
        simp [show k - w = 0 by omega]
      rw [hs, sub_zero, and_self]
      unfold score
      rcases T.n.eq_zero_or_pos with hz | hz
      · have h₀ : block x 0 T.a = ∅ := by ext; simp
        simpa [hz, h₀, total, sub_nonpos] using hT.2 ∅ ∅
      rw [word_short _ _ _ hz hn', word_short _ _ _ hz hn']
      simp [total, hz.ne', not_lt.2 hn']
    have hi (U : Test ι) (hn' : U.n < T.n) (hU : U.Valid x y) :
        U.score x y w t D ≤ 0 := (ih U.n (by omega) U hU rfl).1
    refine compensate hw₀ ht (T.one x y w t D) (T.two x y w t D)
      (score_le T x y hw₀ hp hq h ht hu hl hD hn')
      (fun _ hr => rest_le hT hx hw ht hu hD hd hi hr) ?_ ?_ ?_
    · intro k hk i hki hs
      have hu' := hT.reserved hx hw₀ hk hs
      exact ih (T.n - k) (by omega) _ hu' rfl
    · intro r hr k hk i hki j _ hs hs'
      have hv := hT.reserved hx hw₀ (hk.trans hr) hs
      have hv' := hv.reserved hx hw₀
        (by simp only [step, take]; omega : r - k ≤ (T.step x y w D k i).n) hs'
      exact hi _ (by simp only [step, take]; omega) hv'
    intro r hr k hk he i _ j _ hs hs'
    exact three hT hw₀ hi hr hk he hs hs'

end Test

/-- **Inverse-margin length scale.** A cutoff of D widths costs only
1008 exp(-D/4) per site when 2048 D (1-wt) ≤ 1. The comparison holds
for every finite segment and both arbitrary additive payoffs. -/
theorem cover_linear {a b : ℕ} {L : ℝ}
    (hx : Function.Injective x) (hxy : ∀ i, x i + y i + 1 = a + b + n)
    (hw : 2 ≤ w) (hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hl : 1 ≤ 2 * w * p) (hD : 2 ≤ D) (hd : 2048 * (1 - w * t) * D ≤ 1)
    (f g : Finset ι → ℝ)
    (hfg : ∀ E F, f E + g F ≤ L + 2 * #(block x n a \ (E ∪ F))) :
    word (block x w) t f w a n + word (block y w) t g w b n ≤
      total w t n * (L + 2 * tail D * (↑(n - w) : ℝ)) := by
  have hh := (Test.bound (y := y) hx hw hp hq h ht hu hl hD hd
    ⟨a, b, n, f, g, L⟩ ⟨hxy, hfg⟩).1
  simpa only [Test.score, sub_nonpos] using hh

end Renewal
