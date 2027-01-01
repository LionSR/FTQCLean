/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.FiniteV
import FTQCLean.FT.LocalDecoder.Lake.InfDecouple
import FTQCLean.FT.LocalDecoder.Lake.InfGerry

/-!
# A kinematic lower bound on the decoding time, at any speed

For any decoder that flips only edges next to an anyon (`LakeFin.LocalRule`, which holds for Lake's
automaton at every speed `v`, `LakeFin.localRule_run`): an error edge at distance more than `d`
from every anyon is still an error `d` steps later, so the decoder has not finished by then.

* `LakeFin.LocalRule.mem_of_far`: the edge persists.
* `LakeFin.LocalRule.anyons_ne_empty_of_far`: anyons remain at time `t₀ + d`.
* `LakeFin.mem_iff_odd_leftCount`: on a line, an edge is an error iff an odd number of anyons lie
  at or left of it.
* `LakeFin.mem_iff_of_perturb`: if the anyons are moved by at most `w`, the errors at distance more
  than `w` from them do not change.
* `LakeFin.LocalRule.anyons_ne_empty_of_perturb`: suppose that at some time the anyons are within
  `w` of those of a reference configuration, and the reference has an error edge at distance more
  than `w + d` from its anyons. Then anyons remain for `d` more steps.
* `LakeFin.far_edge_pattern`: at `v = ∞`, at time `a_l` the pattern is the single run
  `[a_l, n^l - c_l)`. It has edges at distance about `(n^l - a_l - c_l)/2 ≥ n^l/4` from both
  ends.
* `LakeFin.pattern_slow_of_perturb`: so suppose that at some time `t₀` the anyons at speed `v` are
  within `w` of the two ends of that run. Then anyons remain up to `t₀ + d` whenever
  `2(w + d) + 2 ≤ n^l - a_l - c_l`.

Not proved here: that such a time `t₀` exists at finite `v`, with `w = o(n^l)`.

This reduces a lower bound on the decoding time of the Gerrymandered pattern at finite `v` to two
facts: at one time the anyons are within `w` of a configuration of the run at `v = ∞`, and that
configuration has a long run of errors with no anyon inside.
-/

open Finset LakeInf

namespace LakeFin

variable {Es : ℕ → Finset ℤ}

/-- Every anyon is at distance more than `d` from the edge `⟨e, e+1⟩`: it lies at or left of
`e - d`, or at or right of `e + 1 + d`. -/
def FarFrom (A : Finset ℤ) (e : ℤ) (d : ℕ) : Prop := ∀ x ∈ A, x + d ≤ e ∨ e + 1 + d ≤ x

theorem LocalRule.far_succ (h : LocalRule Es) {t : ℕ} {e : ℤ} {d : ℕ}
    (hf : FarFrom (anyons (Es t)) e (d + 1)) :
    (e ∈ Es (t + 1) ↔ e ∈ Es t) ∧ FarFrom (anyons (Es (t + 1))) e d := by
  constructor
  · rcases h t e with h1 | h1 | h1
    · exact h1
    · have := hf e h1; push_cast at this; omega
    · have := hf (e + 1) h1; push_cast at this; omega
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := h.near hy
    have := hf x hx
    rw [abs_le] at hxy
    push_cast at this
    omega

/-- **An error edge far from every anyon persists.** -/
theorem LocalRule.mem_of_far (h : LocalRule Es) {t : ℕ} {e : ℤ} :
    ∀ {d : ℕ}, FarFrom (anyons (Es t)) e d → e ∈ Es t → ∀ j ≤ d, e ∈ Es (t + j)
  | d, hf, he, j, hj => by
    induction j generalizing d with
    | zero => simpa using he
    | succ j ih =>
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      -- shift the start by one step
      have hfar : ∀ i ≤ j, FarFrom (anyons (Es (t + i))) e (d' + 1 - i) ∧ e ∈ Es (t + i) := by
        intro i hi
        induction i with
        | zero => simpa using ⟨hf, he⟩
        | succ i ihi =>
          obtain ⟨hfi, hei⟩ := ihi (by omega)
          have hfi' : FarFrom (anyons (Es (t + i))) e ((d' - i) + 1) := by
            rwa [show d' + 1 - i = d' - i + 1 by omega] at hfi
          obtain ⟨h1, h2⟩ := h.far_succ hfi'
          rw [show t + (i + 1) = t + i + 1 by ring]
          exact ⟨by rwa [show d' + 1 - (i + 1) = d' - i by omega], h1.2 hei⟩
      obtain ⟨hfj, hej⟩ := hfar j le_rfl
      have hfj' : FarFrom (anyons (Es (t + j))) e ((d' - j) + 1) := by
        rwa [show d' + 1 - j = d' - j + 1 by omega] at hfj
      rw [show t + (j + 1) = t + j + 1 by ring]
      exact (h.far_succ hfj').1.2 hej

/-- **Anyons remain while a far error edge persists**: if some error edge is at distance more
than `d` from every anyon at time `t`, anyons remain at every time up to `t + d`. -/
theorem LocalRule.anyons_ne_empty_of_far (h : LocalRule Es) {t : ℕ} {e : ℤ} {d : ℕ}
    (hf : FarFrom (anyons (Es t)) e d) (he : e ∈ Es t) {j : ℕ} (hj : j ≤ d) :
    anyons (Es (t + j)) ≠ ∅ := fun h0 => by
  have := eq_empty_of_anyons_eq_empty h0
  have hm := h.mem_of_far hf he j hj
  rw [this] at hm
  simp at hm


/-! ### The error set is determined by the anyons -/

/-- The number of anyons at or left of `e`. -/
def leftCount (E : Finset ℤ) (e : ℤ) : ℕ := ((anyons E).filter (· ≤ e)).card

theorem leftCount_succ (E : Finset ℤ) (e : ℤ) :
    leftCount E (e + 1) = leftCount E e + if e + 1 ∈ anyons E then 1 else 0 := by
  classical
  unfold leftCount
  have hsplit : (anyons E).filter (· ≤ e + 1) =
      (anyons E).filter (· ≤ e) ∪ (anyons E).filter (· = e + 1) := by
    ext x; simp only [mem_filter, mem_union]; constructor
    · rintro ⟨hx, h⟩; by_cases h' : x ≤ e
      · exact Or.inl ⟨hx, h'⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, by omega⟩
  have hdisj : Disjoint ((anyons E).filter (· ≤ e)) ((anyons E).filter (· = e + 1)) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [mem_filter] at h1 h2; omega
  rw [hsplit, card_union_of_disjoint hdisj]
  congr 1
  split_ifs with h
  · rw [card_eq_one]; refine ⟨e + 1, ?_⟩
    ext x; simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩; rfl
    · rintro rfl; exact ⟨h, rfl⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx hxe; exact h (hxe ▸ hx)

/-- **On a line, an edge is an error iff an odd number of anyons lie at or left of it.** -/
theorem mem_iff_odd_leftCount {E : Finset ℤ} {m : ℤ} (hm : ∀ x ∈ E, m < x) :
    ∀ e, m ≤ e → (e ∈ E ↔ Odd (leftCount E e)) := by
  suffices H : ∀ k : ℕ, (m + k ∈ E ↔ Odd (leftCount E (m + k))) by
    intro e he
    have := H (e - m).toNat
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  intro k
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    have h0 : leftCount E m = 0 := by
      unfold leftCount
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxm
      rw [mem_anyons] at hx
      by_cases h1 : x ∈ E
      · have := hm x h1; omega
      · by_cases h2 : x - 1 ∈ E
        · have := hm _ h2; omega
        · simp [h1, h2] at hx
    rw [h0]
    exact ⟨fun h => absurd (hm m h) (lt_irrefl m), fun h => absurd h (by decide)⟩
  | succ k ih =>
    set e := m + (k : ℤ) with he
    rw [show m + ((k + 1 : ℕ) : ℤ) = e + 1 by push_cast; ring, leftCount_succ]
    have ha : e + 1 ∈ anyons E ↔ (decide (e ∈ E) ≠ decide (e + 1 ∈ E)) := by
      rw [mem_anyons]; simp only [add_sub_cancel_right]
    by_cases h1 : e + 1 ∈ anyons E
    · rw [ite_eq_left h1, Nat.odd_add_one, ← ih]
      rw [ha] at h1
      by_cases h2 : e ∈ E <;> by_cases h3 : e + 1 ∈ E <;> simp_all
    · rw [ite_eq_right h1, add_zero, ← ih]
      rw [ha] at h1
      by_cases h2 : e ∈ E <;> by_cases h3 : e + 1 ∈ E <;> simp_all


theorem exists_lt_all (E : Finset ℤ) : ∃ m : ℤ, ∀ x ∈ E, m < x := by
  refine ⟨-(∑ x ∈ E, |x|) - 1, fun x hx => ?_⟩
  have h1 : |x| ≤ ∑ y ∈ E, |y| := single_le_sum (f := fun y => |y|) (fun y _ => abs_nonneg y) hx
  have h2 := neg_abs_le x
  linarith

/-! ### Perturbed anyons -/

/-- Moving each anyon by at most `w` does not change the number of anyons left of an edge at
distance more than `w` from all of them. -/
theorem card_filter_image {A : Finset ℤ} {f : ℤ → ℤ} (hinj : Set.InjOn f A) {e : ℤ} {w : ℕ}
    (hw : ∀ x ∈ A, |f x - x| ≤ w) (hfar : FarFrom A e w) :
    ((A.image f).filter (· ≤ e)).card = (A.filter (· ≤ e)).card := by
  classical
  rw [Finset.filter_image, card_image_of_injOn (hinj.mono (by
    intro x hx; exact (mem_filter.1 hx).1))]
  congr 1
  refine filter_congr fun x hx => ?_
  have h1 := hw x hx
  have h2 := hfar x hx
  rw [abs_le] at h1
  constructor <;> intro h <;> omega

/-- **Errors far from the anyons are determined by the anyons, up to perturbation.** Two error sets
whose anyons correspond by a bijection moving each anyon by at most `w` agree on every edge at
distance more than `w` from the anyons. -/
theorem mem_iff_of_perturb {E E' : Finset ℤ} {f : ℤ → ℤ} (hinj : Set.InjOn f (anyons E'))
    (himg : anyons E = (anyons E').image f) {w : ℕ} (hw : ∀ x ∈ anyons E', |f x - x| ≤ w)
    {e : ℤ} (hfar : FarFrom (anyons E') e w) : e ∈ E ↔ e ∈ E' := by
  obtain ⟨m, hm⟩ := exists_lt_all (E ∪ E' ∪ {e})
  have hmE : ∀ x ∈ E, m < x := fun x hx => hm x (by simp [hx])
  have hmE' : ∀ x ∈ E', m < x := fun x hx => hm x (by simp [hx])
  have hme : m ≤ e := (hm e (by simp)).le
  rw [mem_iff_odd_leftCount hmE e hme, mem_iff_odd_leftCount hmE' e hme, leftCount, leftCount,
    himg, card_filter_image hinj hw hfar]

/-- The perturbed anyons are still far from the edge. -/
theorem farFrom_image {A : Finset ℤ} {f : ℤ → ℤ} {e : ℤ} {w d : ℕ}
    (hw : ∀ x ∈ A, |f x - x| ≤ w) (hfar : FarFrom A e (w + d)) : FarFrom (A.image f) e d := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  have h1 := hw x hx
  have h2 := hfar x hx
  rw [abs_le] at h1
  push_cast at h2
  omega

/-- **Slow decoding from a perturbed reference configuration.** Suppose that at time `t` the
anyons of a decoder obeying `LocalRule` are those of a reference error set `E'`, each moved by at
most `w`, and that `E'` has an error edge at distance more than `w + d` from all its anyons. Then
anyons remain up to time `t + d`. -/
theorem LocalRule.anyons_ne_empty_of_perturb (h : LocalRule Es) {t : ℕ} {E' : Finset ℤ}
    {f : ℤ → ℤ} (hinj : Set.InjOn f (anyons E')) (himg : anyons (Es t) = (anyons E').image f)
    {w d : ℕ} (hw : ∀ x ∈ anyons E', |f x - x| ≤ w) {e : ℤ} (he : e ∈ E')
    (hfar : FarFrom (anyons E') e (w + d)) {j : ℕ} (hj : j ≤ d) :
    anyons (Es (t + j)) ≠ ∅ := by
  have hfar' : FarFrom (anyons E') e w := fun x hx => by
    have := hfar x hx; push_cast at this; omega
  have heE : e ∈ Es t := (mem_iff_of_perturb hinj himg hw hfar').2 he
  have hF : FarFrom (anyons (Es t)) e d := himg ▸ farFrom_image hw hfar
  exact h.anyons_ne_empty_of_far hF heE hj


/-! ### The reference configuration at `v = ∞` -/

variable {n : ℕ}

theorem iter_A_single (hn : 5 ≤ n) {l : ℕ} (hl : 1 ≤ l) :
    step^[A n l] (pat n l) = runsSet 1 (fun _ => (A n l : ℤ)) (fun _ => (n : ℤ) ^ l - C n l) := by
  rw [iter_A hn l hl le_rfl, Nat.sub_self, pow_zero]
  apply runsSet_congr
  intro m hm
  obtain rfl : m = 0 := by omega
  unfold slo shi
  simp [spread_zero]

/-- **At `v = ∞`, the pattern has a long empty run at time `a_l`**: the single run
`[a_l, n^l - c_l)` has an error edge at distance more than `d` from both ends whenever
`2 d + 2 ≤ n^l - a_l - c_l`. -/
theorem far_edge_pattern (hn : 5 ≤ n) {l : ℕ} (hl : 1 ≤ l) {d : ℕ}
    (hd : 2 * (d : ℤ) + 2 ≤ (n : ℤ) ^ l - A n l - C n l) :
    (A n l + d : ℤ) ∈ step^[A n l] (pat n l) ∧
      FarFrom (anyons (step^[A n l] (pat n l))) (A n l + d) d := by
  rw [iter_A_single hn hl]
  have hR : Runs 1 (fun _ => (A n l : ℤ)) (fun _ => (n : ℤ) ^ l - C n l) :=
    ⟨fun _ _ => by linarith, fun m hm => by omega⟩
  refine ⟨mem_runsSet.2 ⟨0, one_pos, by linarith, by linarith⟩, fun x hx => ?_⟩
  obtain ⟨m, -, hx⟩ := hR.anyons_eq.1 hx
  rcases hx with rfl | rfl
  · left; linarith
  · right; linarith

/-- **Slow decoding at finite speed, given a perturbed reference.** Suppose that at some time `t₀`
the anyons of Lake's automaton at speed `v`, run on the pattern from trivial messages, are those of
the `v = ∞` run at time `a_l`, each moved by at most `w`. Then anyons remain up to time `t₀ + d`
whenever `2 (w + d) + 2 ≤ n^l - a_l - c_l`. -/
theorem pattern_slow_of_perturb (hn : 5 ≤ n) {l : ℕ} (hl : 1 ≤ l) (v : ℕ) {t₀ : ℕ}
    {f : ℤ → ℤ} (hinj : Set.InjOn f (anyons (step^[A n l] (pat n l))))
    (himg : anyons (run v (pat n l) t₀).E = (anyons (step^[A n l] (pat n l))).image f)
    {w d : ℕ} (hw : ∀ x ∈ anyons (step^[A n l] (pat n l)), |f x - x| ≤ w)
    (hd : 2 * ((w + d : ℕ) : ℤ) + 2 ≤ (n : ℤ) ^ l - A n l - C n l) {j : ℕ} (hj : j ≤ d) :
    anyons (run v (pat n l) (t₀ + j)).E ≠ ∅ := by
  obtain ⟨he, hfar⟩ := far_edge_pattern hn hl hd
  have hfar' : FarFrom (anyons (step^[A n l] (pat n l))) (A n l + (w + d : ℕ)) (w + d) := hfar
  exact (localRule_run v (pat n l)).anyons_ne_empty_of_perturb (t := t₀) hinj himg hw he hfar' hj

end LakeFin
