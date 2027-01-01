/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Risk.SharpAlternatives

/-!
# Risk budgets on disjoint sets of fault locations

For a target strictly below one, an event bound against *every*
local-stochastic law also applies to unnormalized nonnegative
measures satisfying the constraints on nonempty sets. Mass off the
event is disposable. In particular one may superpose different
experiments on different copies, even if the joint event depends
on the entire history. This gives an exact direct sum for disjoint
worst-case risks.
-/

open Finset

namespace IsLocalStochastic

variable {X J : Type*} [Fintype X] [DecidableEq X] {ε p : ℝ}

open Classical in
/-- An event budget valid uniformly over the local-stochastic class. -/
def EventBudget (P : Finset X → Prop) (p ε : ℝ) : Prop :=
  ∀ w, IsLocalStochastic w (fun _ => p) → ∑ S with P S, w S ≤ ε

/-- **Omit the mass constraint.** Only the nonempty-set constraints
are needed when testing a universal budget strictly below one. -/
theorem EventBudget.unnormalized {P : Finset X → Prop} [DecidablePred P]
    (hP : EventBudget P p ε) (he : ε < 1) {w : Finset X → ℝ} (hw : ∀ S, 0 ≤ w S)
    (h : ∀ R : Finset X, R.Nonempty → ∑ S with R ⊆ S, w S ≤ p ^ R.card) :
    ∑ S with P S, w S ≤ ε := by
  classical
  let v (S : Finset X) := if P S then w S else 0
  let u := ∑ S, v S
  let a := max 1 u
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hv (S : Finset X) : 0 ≤ v S := by unfold v; split <;> simp [hw]
  have hu : u ≤ a := le_max_right _ _
  have hs : 0 ≤ 1 - u / a := sub_nonneg.mpr ((div_le_one ha').mpr hu)
  let μ (S : Finset X) := v S / a + if S = ∅ then 1 - u / a else 0
  have hsum : ∑ S, μ S = 1 := by
    unfold μ
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    simp only [div_eq_mul_inv, ← sum_mul]
    unfold u
    ring
  have hμ : IsLocalStochastic μ (fun _ => p) := by
    refine ⟨fun S => add_nonneg (div_nonneg (hv _) ha'.le) (by split <;> linarith), hsum, ?_⟩
    intro R
    rcases R.eq_empty_or_nonempty with rfl | hr
    · simpa using hsum.le
    rw [prod_const]
    refine le_trans (sum_le_sum ?_) (h R hr)
    intro S hS
    have hn : S ≠ ∅ := (hr.mono (mem_filter.mp hS).2).ne_empty
    rw [show μ S = v S / a by simp [μ, hn]]
    refine (div_le_self (hv S) ha).trans ?_
    unfold v
    split <;> simp [hw]
  have hb : u / a ≤ ε := by
    refine le_trans ?_ (hP μ hμ)
    rw [show u / a = ∑ S, v S / a by simp only [u, div_eq_mul_inv, ← sum_mul], sum_filter]
    refine sum_le_sum (fun S _ => ?_)
    by_cases hp : P S
    · rw [ite_eq_left hp]
      exact le_add_of_nonneg_right (by split <;> linarith)
    simp [v, hp]
  have hu' : u < 1 := by
    by_contra! hh
    rw [show a = u from max_eq_right hh, div_self (zero_lt_one.trans_le hh).ne'] at hb
    exact he.not_ge hb
  rw [show a = 1 from max_eq_left hu'.le, div_one] at hb
  rw [sum_filter]
  exact hb

/-- Each individual bad support must be affordable in full. -/
theorem EventBudget.point {P : Finset X → Prop}
    (hP : EventBudget P p ε) (he : ε < 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {U : Finset X} (hu : P U) : p ^ U.card ≤ ε := by
  classical
  let w (S : Finset X) := if S = U then p ^ U.card else 0
  have hw (S : Finset X) : 0 ≤ w S := by unfold w; split <;> positivity
  have h (R : Finset X) (_ : R.Nonempty) : ∑ S with R ⊆ S, w S ≤ p ^ R.card := by
    simp only [w, sum_ite_eq', mem_filter, mem_univ, true_and]
    split_ifs with hr
    · exact pow_le_pow_of_le_one hp hp' (card_le_card hr)
    positivity
  simpa [w, hu] using hP.unnormalized he hw h

variable [Fintype J] [DecidableEq J]

private theorem row_bound (w : J → Finset X → ℝ) (hw : ∀ j, IsLocalStochastic (w j) (fun _ => p))
    (R : Finset (J × X)) (hr : R.Nonempty) :
    ∑ S with R ⊆ S, ∑ j, fiberWeight (fun U => U.image (Prod.mk j)) (w j) S ≤ p ^ R.card := by
  classical
  obtain ⟨⟨j, i⟩, hi⟩ := hr
  rw [sum_comm, sum_eq_single j]
  · rw [sum_fiberWeight_filter]
    by_cases h : ∀ z ∈ R, z.1 = j
    · have hc : #(R.image Prod.snd) = #R := card_image_of_injOn
        fun x hx y hy he => Prod.ext ((h x hx).trans (h y hy).symm) he
      have hu := (hw j).sum_superset_le (R.image Prod.snd)
      rw [prod_const, hc] at hu
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => (hw j).nonneg _)) hu
      intro S hS
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro k hk
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hk
      obtain ⟨v, hv, he⟩ := mem_image.mp ((mem_filter.mp hS).2 hu)
      exact (congrArg Prod.snd he : v = u.2) ▸ hv
    · have hz : ∀ S : Finset X, ¬ R ⊆ S.image (Prod.mk j) := by
        intro S hS
        apply h
        intro z hz
        obtain ⟨k, _, rfl⟩ := mem_image.mp (hS hz)
        rfl
      simp only [hz, filter_false, sum_empty]
      exact pow_nonneg ((hw j).rate_nonneg i) _
  · intro k _ hk
    rw [sum_fiberWeight_filter]
    have hz : ∀ S : Finset X, ¬ R ⊆ S.image (Prod.mk k) := by
      intro S hS
      obtain ⟨u, _, he⟩ := mem_image.mp (hS hi)
      exact hk (congrArg Prod.fst he)
    simp [hz]
  simp

/-- **Direct sum of disjoint tests.** Each row may use its own
distribution. The sum of the row risks cannot exceed the joint
budget if each bad row, by itself, implies the joint event. -/
theorem EventBudget.sum_rows {P : Finset (J × X) → Prop}
    (hP : EventBudget P p ε) (he : ε < 1)
    (F : J → Finset X → Prop) [∀ j, DecidablePred (F j)]
    (hF : ∀ j S, F j S → P (S.image (Prod.mk j)))
    (w : J → Finset X → ℝ) (hw : ∀ j, IsLocalStochastic (w j) (fun _ => p)) :
    ∑ j, ∑ S with F j S, w j S ≤ ε := by
  classical
  have hu := hP.unnormalized he
    (by exact fun _ => sum_nonneg fun j _ => fiberWeight_nonneg (hw j).nonneg _) (row_bound w hw)
  rw [sum_comm] at hu
  refine le_trans (sum_le_sum ?_) hu
  intro j _
  rw [sum_fiberWeight_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (fun S hS => mem_filter.mpr ⟨mem_univ _, hF _ _ (mem_filter.mp hS).2⟩)
    (fun _ _ _ => (hw j).nonneg _)

/-- Some row has uniformly bounded risk against *all* row laws.
One cannot improve a worst-case budget through joint processing
of disjoint copies alone. -/
theorem EventBudget.exists_row [Nonempty J] {P : Finset (J × X) → Prop}
    (hP : EventBudget P p ε) (he : ε < 1)
    (F : J → Finset X → Prop) (hF : ∀ j S, F j S → P (S.image (Prod.mk j))) :
    ∃ j, EventBudget (F j) p (ε / Fintype.card J) := by
  classical
  by_contra! h
  unfold EventBudget at h
  push Not at h
  choose w hw hb using h
  have hh := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => hb j)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at hh
  exact hh.not_ge (hP.sum_rows he F hF w hw)

open Count

/-- **The matching upper bound.** A per-row certified decoder can
be repeated, with no need for independence across rows. -/
theorem EventBudget.of_rows {P : Finset (J × X) → Prop} {δ : ℝ}
    (F : J → Finset X → Prop) (hF : ∀ j, EventBudget (F j) p δ)
    (h : ∀ S, P S → ∃ j, F j (Fintype.preimage (Prod.mk j) S)) :
    EventBudget P p (Fintype.card J * δ) := by
  classical
  intro w hw
  let A (j : J) := univ.filter fun S => F j (Fintype.preimage (Prod.mk j) S)
  have hsub : univ.filter P ⊆ univ.biUnion A := by
    intro S hS
    obtain ⟨j, hj⟩ := h S (mem_filter.mp hS).2
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hw.nonneg S).trans ?_
  refine (sum_biUnion_le_sum_of_nonneg univ A w hw.nonneg).trans ?_
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  have hu := hF j _ (slice_local hw (Prod.mk j) (fun _ _ he => congrArg Prod.snd he))
  rw [sum_fiberWeight_filter] at hu
  exact hu

end IsLocalStochastic
