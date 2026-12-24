/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ArrowTheorem

/-!
# The Gibbard–Satterthwaite theorem

A **social choice function** `f` maps each profile `π : N → Pref A` of strict preferences
(`ArrowTheorem.Pref`) to a winning alternative. It is **strategy-proof** if no voter can obtain
an outcome she strictly prefers by misreporting her preference, and **onto** if every
alternative wins at some profile.

`GibbardSatterthwaite.gibbard_satterthwaite`: **with at least three alternatives, every onto,
strategy-proof social choice function is dictatorial**: some voter `d` always gets her top
choice.

**Proof** (reduction to Arrow's theorem, `ArrowTheorem.arrow`).
* `GibbardSatterthwaite.monotone`: strategy-proofness implies **Maskin monotonicity**: if `a`
  wins at `π` and `a` does not fall relative to any alternative in anybody's ranking when passing
  to `π'`, then `a` wins at `π'`.
* `GibbardSatterthwaite.ne_of_unanimous`: with ontoness, an alternative that everybody ranks
  below some other alternative never wins (weak Pareto).
* Lifting a set `S` of alternatives to the top of every ranking (`liftP`), the winner lies in
  `S` and is stable under shrinking `S` (`winner_mem`, `winner_restrict`).
* Society ranks `a` above `b` iff `a` wins once `{a, b}` is lifted (`R`). This is a strict linear
  order (`R_trans`) defining a social welfare function satisfying Pareto and IIA, so it has a
  dictator `d`, who is then a dictator for `f`.

## References

* A. Gibbard, *Manipulation of voting schemes: a general result*, Econometrica 41 (1973).
* M. A. Satterthwaite, *Strategy-proofness and Arrow's conditions*, J. Econ. Theory 10 (1975).
* P. J. Reny, *Arrow's theorem and the Gibbard–Satterthwaite theorem: a unified approach*,
  Econ. Lett. 70 (2001).
-/

open Finset ArrowTheorem

namespace GibbardSatterthwaite

variable {A N : Type*} [Fintype A] [DecidableEq A]

/-- Lift the alternatives of `S` above all others, keeping all other relative orders. -/
def liftSet (P : Pref A) (S : Finset A) : Pref A :=
  ⟨fun x => if x ∈ S then P.val x + 2 * T P else P.val x, by
    intro x y h
    have hx := lt_T P x
    have hx' := neg_T_lt P x
    have hy := lt_T P y
    have hy' := neg_T_lt P y
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
      simp only [hxS, hyS, ite_true, ite_false] at h
    · exact P.property (by linarith)
    · linarith
    · linarith
    · exact P.property h⟩

variable {P : Pref A} {S : Finset A} {x y : A}

lemma prefers_lift_in_out (hx : x ∈ S) (hy : y ∉ S) : Prefers (liftSet P S) x y := by
  change (if y ∈ S then _ else _) < (if x ∈ S then _ else _)
  simp only [hy, hx, ↓reduceIte]
  linarith [lt_T P y, neg_T_lt P x]

lemma prefers_lift_same (h : x ∈ S ↔ y ∈ S) : Prefers (liftSet P S) x y ↔ Prefers P x y := by
  change (if y ∈ S then _ else _) < (if x ∈ S then _ else _) ↔ P.val y < P.val x
  by_cases hx : x ∈ S
  · simp only [hx, h.mp hx, ↓reduceIte]
    constructor <;> intro <;> linarith
  · have hy : y ∉ S := fun hy => hx (h.mpr hy)
    simp only [hx, hy, ↓reduceIte]

/-- Lift `S` to the top of every voter's ranking. -/
def liftP (π : N → Pref A) (S : Finset A) : N → Pref A := fun i => liftSet (π i) S

variable [DecidableEq N] {f : (N → Pref A) → A}

/-- Strategy-proofness. -/
def StrategyProof (f : (N → Pref A) → A) : Prop :=
  ∀ π i P', ¬ Prefers (π i) (f (Function.update π i P')) (f π)

omit [Fintype A] [DecidableEq A] in
/-- **Maskin monotonicity** from strategy-proofness. -/
theorem monotone [Finite N] (hsp : StrategyProof f) {π π' : N → Pref A} {a : A} (ha : f π = a)
    (h : ∀ i x, Prefers (π i) a x → Prefers (π' i) a x) : f π' = a := by
  have := Fintype.ofFinite N
  have key : ∀ Tset : Finset N, f (fun i => if i ∈ Tset then π' i else π i) = a := by
    intro Tset
    induction Tset using Finset.induction_on with
    | empty => simpa using ha
    | insert j Tset hj ih =>
      set ρ : N → Pref A := fun i => if i ∈ Tset then π' i else π i with hρ
      have hρ' : (fun i => if i ∈ insert j Tset then π' i else π i) =
          Function.update ρ j (π' j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [ρ, hij]
      rw [hρ']
      by_contra hne
      have hρj : ρ j = π j := by simp [ρ, hj]
      have h1 := hsp ρ j (π' j)
      rw [ih, hρj] at h1
      have h2 := hsp (Function.update ρ j (π' j)) j (π j)
      have hu : Function.update ρ j (π j) = ρ := by
        rw [Function.update_eq_self_iff]; exact hρj.symm
      rw [Function.update_idem, hu, ih, Function.update_self] at h2
      have hab : Prefers (π j) a (f (Function.update ρ j (π' j))) :=
        (prefers_total _ (Ne.symm hne)).resolve_right h1
      exact h2 (h j _ hab)
  have := key univ
  simpa using this

omit [Fintype A] [DecidableEq A] in
/-- **Weak Pareto**: an alternative everybody ranks below `a` does not win. -/
theorem ne_of_unanimous [Finite A] [Finite N] (hsp : StrategyProof f) (hon : Function.Surjective f)
    {π : N → Pref A} {a b : A} (hne : a ≠ b) (hab : ∀ i, Prefers (π i) a b) : f π ≠ b := by
  classical
  have := Fintype.ofFinite A
  intro hfb
  have hmem : ∀ z, z ∈ ({a, b} : Finset A) ↔ z = a ∨ z = b := fun z => by simp
  have h1 : f (liftP π {a, b}) = b := monotone hsp hfb fun i z hz => by
    by_cases hz' : z ∈ ({a, b} : Finset A)
    · rcases (hmem z).mp hz' with rfl | rfl
      · exact absurd (hab i) (prefers_asymm hz)
      · exact absurd hz (lt_irrefl _)
    · exact prefers_lift_in_out (by simp) hz'
  obtain ⟨π0, h0⟩ := hon a
  have h2 : f (liftP π {a, b}) = a := monotone hsp h0 fun i z hz => by
    by_cases hz' : z ∈ ({a, b} : Finset A)
    · rcases (hmem z).mp hz' with rfl | rfl
      · exact absurd hz (lt_irrefl _)
      · exact (prefers_lift_same (by simp)).mpr (hab i)
    · exact prefers_lift_in_out (by simp) hz'
  exact hne (h2.symm.trans h1)

/-- After lifting a nonempty `S`, the winner lies in `S`. -/
theorem winner_mem [Finite N] (hsp : StrategyProof f) (hon : Function.Surjective f)
    (π : N → Pref A) {S : Finset A} (hS : S.Nonempty) : f (liftP π S) ∈ S := by
  by_contra hw
  obtain ⟨a, ha⟩ := hS
  exact ne_of_unanimous hsp hon (fun h => hw (by rw [← h]; exact ha))
    (fun i => prefers_lift_in_out ha hw) rfl

/-- Shrinking the lifted set keeps the winner. -/
theorem winner_restrict [Finite N] (hsp : StrategyProof f) (π : N → Pref A)
    {S S' : Finset A} (hSS : S' ⊆ S) (hw : f (liftP π S) ∈ S') :
    f (liftP π S') = f (liftP π S) := by
  refine monotone hsp rfl fun i z hz => ?_
  by_cases hz' : z ∈ S'
  · have h1 := (prefers_lift_same (P := π i) (iff_of_true (hSS hw) (hSS hz'))).mp hz
    exact (prefers_lift_same (iff_of_true hw hz')).mpr h1
  · exact prefers_lift_in_out hw hz'

/-- Lifting a set containing the winner keeps the winner. -/
theorem winner_lift [Finite N] (hsp : StrategyProof f) (π : N → Pref A) {S : Finset A}
    (hw : f π ∈ S) : f (liftP π S) = f π := by
  refine monotone hsp rfl fun i z hz => ?_
  by_cases hz' : z ∈ S
  · exact (prefers_lift_same (iff_of_true hw hz')).mpr hz
  · exact prefers_lift_in_out hw hz'

/-- Society's pairwise ranking: `a` beats `b` if `a` wins once `{a, b}` is lifted. -/
def R (f : (N → Pref A) → A) (π : N → Pref A) (a b : A) : Prop := f (liftP π {a, b}) = a

lemma R_total [Finite N] (hsp : StrategyProof f) (hon : Function.Surjective f)
    (π : N → Pref A) {a b : A} : R f π a b ∨ R f π b a := by
  have := winner_mem hsp hon π (S := {a, b}) (by simp)
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h
  · exact Or.inl h
  · right
    unfold R
    rw [pair_comm]
    exact h

omit [DecidableEq N] in
lemma R_asymm {π : N → Pref A} {a b : A} (hab : a ≠ b) (h : R f π a b) : ¬ R f π b a := by
  intro h'
  unfold R at h h'
  rw [pair_comm] at h'
  exact hab (h.symm.trans h')

lemma R_trans [Finite N] (hsp : StrategyProof f) (hon : Function.Surjective f)
    {π : N → Pref A} {a b c : A} (hab : a ≠ b) (hbc : b ≠ c)
    (h1 : R f π a b) (h2 : R f π b c) : R f π a c := by
  have hw := winner_mem hsp hon π (S := {a, b, c}) (by simp)
  have hmem : f (liftP π {a, b, c}) = a ∨ f (liftP π {a, b, c}) = b ∨
      f (liftP π {a, b, c}) = c := by simpa using hw
  rcases hmem with h | h | h
  · have := winner_restrict hsp π (S := {a, b, c}) (S' := {a, c})
      (by intro z; simp; tauto) (by simp [h])
    unfold R
    rw [this, h]
  · have := winner_restrict hsp π (S := {a, b, c}) (S' := {a, b})
      (by intro z; simp; tauto) (by simp [h])
    unfold R at h1
    rw [this, h] at h1
    exact absurd h1 (Ne.symm hab)
  · have := winner_restrict hsp π (S := {a, b, c}) (S' := {b, c})
      (by intro z; simp; tauto) (by simp [h])
    unfold R at h2
    rw [this, h] at h2
    exact absurd h2 (Ne.symm hbc)

/-- The number of alternatives `a` beats. -/
def score (f : (N → Pref A) → A) (π : N → Pref A) (a : A) : ℕ :=
  (univ.filter fun b => b ≠ a ∧ f (liftP π {a, b}) = a).card

lemma score_lt [Finite N] (hsp : StrategyProof f) (hon : Function.Surjective f)
    {π : N → Pref A} {a b : A} (hab : a ≠ b) (h : R f π a b) : score f π b < score f π a := by
  classical
  refine card_lt_card ((ssubset_iff_of_subset fun c hc => ?_).mpr ⟨b, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hc ⊢
    have hca : c ≠ a := fun hca => R_asymm hab h (hca ▸ hc.2)
    exact ⟨hca, R_trans hsp hon hab (Ne.symm hc.1) h hc.2⟩
  · simp only [mem_filter, mem_univ, true_and]
    exact ⟨Ne.symm hab, h⟩
  · simp

/-- The social welfare function induced by `f`. -/
def swf [Finite N] (hsp : StrategyProof f) (hon : Function.Surjective f) (π : N → Pref A) :
    Pref A :=
  ⟨fun a => (score f π a : ℚ), fun a b h => by
    by_contra hab
    rcases R_total hsp hon π (a := a) (b := b) with h' | h'
    · have := score_lt hsp hon hab h'
      have : (score f π b : ℚ) < score f π a := by exact_mod_cast this
      exact absurd h (ne_of_gt this)
    · have := score_lt hsp hon (Ne.symm hab) h'
      have : (score f π a : ℚ) < score f π b := by exact_mod_cast this
      exact absurd h (ne_of_lt this)⟩

lemma prefers_swf [Finite N] (hsp : StrategyProof f) (hon : Function.Surjective f)
    {π : N → Pref A} {a b : A} (hab : a ≠ b) : Prefers (swf hsp hon π) a b ↔ R f π a b := by
  constructor
  · intro h
    rcases R_total hsp hon π (a := a) (b := b) with h' | h'
    · exact h'
    · have := score_lt hsp hon (Ne.symm hab) h'
      have : (score f π a : ℚ) < score f π b := by exact_mod_cast this
      exact absurd h (not_lt.mpr this.le)
  · intro h
    have := score_lt hsp hon hab h
    change (score f π b : ℚ) < score f π a
    exact_mod_cast this

omit [DecidableEq A] in
/-- **The Gibbard–Satterthwaite theorem.** With at least three alternatives, every onto,
strategy-proof social choice function is dictatorial. -/
theorem gibbard_satterthwaite [Finite N] (h3 : 3 ≤ Fintype.card A) (hsp : StrategyProof f)
    (hon : Function.Surjective f) : ∃ d, ∀ π x, x ≠ f π → Prefers (π d) (f π) x := by
  classical
  -- there is at least one voter
  have hN : Nonempty N := by
    by_contra hN
    rw [not_nonempty_iff] at hN
    have hconst : ∀ π π' : N → Pref A, π = π' := fun π π' => funext fun i => isEmptyElim i
    obtain ⟨π0⟩ : Nonempty (N → Pref A) := ⟨fun i => isEmptyElim i⟩
    have : ∀ a : A, a = f π0 := fun a => by
      obtain ⟨π, hπ⟩ := hon a
      rw [← hπ, hconst π π0]
    have : Fintype.card A ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by rw [this a, this b]
    omega
  obtain ⟨i0⟩ := hN
  have hpareto : Pareto (swf hsp hon) := by
    intro π a b hall
    have hab : a ≠ b := fun h => by subst h; exact lt_irrefl _ (hall i0)
    rw [prefers_swf hsp hon hab]
    have hw := winner_mem hsp hon π (S := {a, b}) (by simp)
    simp only [mem_insert, mem_singleton] at hw
    refine hw.resolve_right (ne_of_unanimous hsp hon hab fun i => ?_)
    exact (prefers_lift_same (by simp)).mpr (hall i)
  have hiia : IIA (swf hsp hon) := by
    intro π π' a b hagree
    by_cases hab : a = b
    · subst hab
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    rw [prefers_swf hsp hon hab, prefers_swf hsp hon hab]
    have hagree' : ∀ i, Prefers (π i) b a ↔ Prefers (π' i) b a := fun i => by
      constructor
      · intro h
        exact (prefers_total _ (Ne.symm hab)).resolve_right
          fun h' => prefers_asymm h ((hagree i).mpr h')
      · intro h
        exact (prefers_total _ (Ne.symm hab)).resolve_right
          fun h' => prefers_asymm h ((hagree i).mp h')
    have hw := winner_mem hsp hon π (S := {a, b}) (by simp)
    have key : f (liftP π' {a, b}) = f (liftP π {a, b}) := monotone hsp rfl fun i z hz => by
      by_cases hz' : z ∈ ({a, b} : Finset A)
      · have h1 := (prefers_lift_same (iff_of_true hw hz')).mp hz
        refine (prefers_lift_same (iff_of_true hw hz')).mpr ?_
        simp only [mem_insert, mem_singleton] at hw hz'
        rcases hw with hw | hw <;> rcases hz' with rfl | rfl <;> rw [hw] at h1 ⊢
        · exact absurd h1 (lt_irrefl _)
        · exact (hagree i).mp h1
        · exact (hagree' i).mp h1
        · exact absurd h1 (lt_irrefl _)
      · exact prefers_lift_in_out hw hz'
    unfold R
    rw [key]
  obtain ⟨d, hd⟩ := arrow h3 hpareto hiia
  refine ⟨d, fun π x hx => ?_⟩
  by_contra hcon
  have h1 : Prefers (π d) x (f π) := (prefers_total _ hx).resolve_right hcon
  have h2 := (prefers_swf hsp hon hx).mp (hd π x (f π) h1)
  have h3 := winner_lift hsp π (S := {x, f π}) (by simp)
  unfold R at h2
  exact hx (h2.symm.trans h3)

end GibbardSatterthwaite
