/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Arrow's impossibility theorem

A (strict) **preference** on a finite set `A` of alternatives is a strict linear order, encoded
here by an injective utility `u : A → ℚ` (`x` is preferred to `y` iff `u y < u x`). A **social
welfare function** `F` maps every profile `π : N → Pref A` of individual preferences of the
voters `N` to a social preference. It satisfies

* **Pareto** (unanimity) if whenever every voter prefers `a` to `b`, so does society;
* **IIA** (independence of irrelevant alternatives) if society's ranking of `a` versus `b`
  depends only on the voters' rankings of `a` versus `b`.

`ArrowTheorem.arrow`: **with at least three alternatives, every Pareto, IIA social welfare
function is a dictatorship**: some voter `d` has `F π` agree with `π d` on every pair.

The proof is Geanakoplos's pivotal-voter argument:
1. (`ArrowTheorem.extremal`) if every voter puts `b` at the top or the bottom, so does society;
2. (`ArrowTheorem.pivot`) moving `b` from bottom to top voter by voter, society's `b` jumps from
   bottom to top at some pivotal voter `d`; this `d` dictates every pair not involving `b`;
3. the pivotal voters for different alternatives coincide, so `d` dictates all pairs.

## References

* K. J. Arrow, *A difficulty in the concept of social welfare*, J. Polit. Econ. 58 (1950).
* J. Geanakoplos, *Three brief proofs of Arrow's impossibility theorem*, Econ. Theory 26 (2005).
-/

open Finset

namespace ArrowTheorem

/-- A strict linear preference on `A`, as an injective utility. -/
def Pref (A : Type*) := {u : A → ℚ // Function.Injective u}

variable {A N : Type*}

/-- `x` is strictly preferred to `y`. -/
def Prefers (P : Pref A) (x y : A) : Prop := P.val y < P.val x

lemma prefers_asymm {P : Pref A} {x y : A} (h : Prefers P x y) : ¬ Prefers P y x :=
  lt_asymm h

lemma prefers_trans {P : Pref A} {x y z : A} (h1 : Prefers P x y) (h2 : Prefers P y z) :
    Prefers P x z := lt_trans h2 h1

lemma prefers_total (P : Pref A) {x y : A} (h : x ≠ y) : Prefers P x y ∨ Prefers P y x := by
  rcases lt_or_gt_of_ne (P.property.ne h) with h' | h'
  · exact Or.inr h'
  · exact Or.inl h'

/-- `b` is at the top of `P`. -/
def IsTop (P : Pref A) (b : A) : Prop := ∀ x, x ≠ b → Prefers P b x

/-- `b` is at the bottom of `P`. -/
def IsBot (P : Pref A) (b : A) : Prop := ∀ x, x ≠ b → Prefers P x b

/-- Pareto efficiency. -/
def Pareto (F : (N → Pref A) → Pref A) : Prop :=
  ∀ π a b, (∀ i, Prefers (π i) a b) → Prefers (F π) a b

/-- Independence of irrelevant alternatives. -/
def IIA (F : (N → Pref A) → Pref A) : Prop :=
  ∀ π π' a b, (∀ i, Prefers (π i) a b ↔ Prefers (π' i) a b) →
    (Prefers (F π) a b ↔ Prefers (F π') a b)

/-- `d` is a dictator. -/
def Dictator (F : (N → Pref A) → Pref A) (d : N) : Prop :=
  ∀ π a b, Prefers (π d) a b → Prefers (F π) a b

variable [DecidableEq A]

/-- Change the utility of `c` to a fresh value `q`. -/
def setVal (P : Pref A) (c : A) (q : ℚ) (hq : ∀ x, P.val x ≠ q) : Pref A :=
  ⟨Function.update P.val c q, by
    intro x y h
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · subst hx
      rw [Function.update_self, Function.update_of_ne hy] at h
      exact absurd h.symm (hq y)
    · subst hy
      rw [Function.update_self, Function.update_of_ne hx] at h
      exact absurd h (hq x)
    · rw [Function.update_of_ne hx, Function.update_of_ne hy] at h
      exact P.property h⟩

section setVal

variable {P : Pref A} {c : A} {q : ℚ} {hq : ∀ x, P.val x ≠ q}

lemma setVal_self : (setVal P c q hq).val c = q := Function.update_self _ _ _

lemma setVal_ne {x : A} (hx : x ≠ c) : (setVal P c q hq).val x = P.val x :=
  Function.update_of_ne hx _ _

lemma prefers_setVal {x y : A} (hx : x ≠ c) (hy : y ≠ c) :
    Prefers (setVal P c q hq) x y ↔ Prefers P x y := by
  simp only [Prefers, setVal_ne hx, setVal_ne hy]

end setVal

omit [DecidableEq A] in
lemma exists_fresh [Finite A] (P : Pref A) {lo hi : ℚ} (h : lo < hi) :
    ∃ q, lo < q ∧ q < hi ∧ ∀ x, P.val x ≠ q := by
  have := Fintype.ofFinite A
  obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ :=
    ((Set.Ioo_infinite h).sdiff (univ.image P.val).finite_toSet).nonempty
  exact ⟨q, hq1, hq2, fun x hx => hq3 (by simp [← hx])⟩

omit [DecidableEq A] in
lemma exists_fresh_gt [Finite A] (P : Pref A) (lo : ℚ) : ∃ q, lo < q ∧ ∀ x, P.val x ≠ q := by
  obtain ⟨q, h1, -, h3⟩ := exists_fresh P (lt_add_one lo)
  exact ⟨q, h1, h3⟩

omit [DecidableEq A] in
lemma exists_fresh_lt [Finite A] (P : Pref A) (hi : ℚ) : ∃ q, q < hi ∧ ∀ x, P.val x ≠ q := by
  obtain ⟨q, -, h2, h3⟩ := exists_fresh P (sub_one_lt hi)
  exact ⟨q, h2, h3⟩

variable [Fintype A] {F : (N → Pref A) → Pref A}

omit [DecidableEq A] [Fintype A] in
/-- **Extremal lemma.** If every voter ranks `b` at the top or the bottom, so does society. -/
theorem extremal [Finite A] (hP : Pareto F) (hI : IIA F) (π : N → Pref A) (b : A)
    (hext : ∀ i, IsTop (π i) b ∨ IsBot (π i) b) : IsTop (F π) b ∨ IsBot (F π) b := by
  classical
  by_contra hcon
  simp only [not_or, IsTop, IsBot, not_forall] at hcon
  obtain ⟨⟨a, hab, ha⟩, ⟨c, hcb, hc⟩⟩ := hcon
  have hFab : Prefers (F π) a b := (prefers_total _ hab).resolve_right ha
  have hFbc : Prefers (F π) b c := (prefers_total _ hcb.symm).resolve_right hc
  have hac : a ≠ c := by
    rintro rfl
    exact prefers_asymm hFab hFbc
  -- move `c` just above `a` for every voter, keeping `b` extreme
  have hq : ∀ i, ∃ q, (π i).val a < q ∧ (IsTop (π i) b → q < (π i).val b) ∧
      ∀ x, (π i).val x ≠ q := by
    intro i
    by_cases ht : IsTop (π i) b
    · obtain ⟨q, h1, h2, h3⟩ := exists_fresh (π i) (ht a hab)
      exact ⟨q, h1, fun _ => h2, h3⟩
    · obtain ⟨q, h1, h3⟩ := exists_fresh_gt (π i) ((π i).val a)
      exact ⟨q, h1, fun h => absurd h ht, h3⟩
  choose q hq using hq
  let π' : N → Pref A := fun i => setVal (π i) c (q i) (hq i).2.2
  have h1 : ∀ i, Prefers (π' i) c a := fun i => by
    change (setVal _ _ _ _).val a < (setVal _ _ _ _).val c
    rw [setVal_self, setVal_ne hac]
    exact (hq i).1
  have h2 : ∀ i, Prefers (π i) a b ↔ Prefers (π' i) a b := fun i =>
    (prefers_setVal hac hcb.symm).symm
  have h3 : ∀ i, Prefers (π i) b c ↔ Prefers (π' i) b c := fun i => by
    change _ ↔ (setVal _ _ _ _).val c < (setVal _ _ _ _).val b
    rw [setVal_self, setVal_ne hcb.symm]
    rcases hext i with ht | hb
    · exact ⟨fun _ => (hq i).2.1 ht, fun _ => ht c hcb⟩
    · have hba : (π i).val b < (π i).val a := hb a hab
      have := (hq i).1
      exact ⟨fun h => absurd h (prefers_asymm (hb c hcb)), fun h => by linarith⟩
  have hF1 := (hI π π' a b h2).mp hFab
  have hF2 := (hI π π' b c h3).mp hFbc
  exact prefers_asymm (prefers_trans hF1 hF2) (hP π' c a h1)

/-- A reference preference. -/
noncomputable def base : Pref A := ⟨fun x => ((Fintype.equivFin A x : ℕ) : ℚ), fun x y h => by
  have : ((Fintype.equivFin A x : ℕ) : ℚ) = ((Fintype.equivFin A y : ℕ) : ℚ) := h
  exact (Fintype.equivFin A).injective (Fin.ext (by exact_mod_cast this))⟩

/-- A utility value above all of `P`'s. -/
def T (P : Pref A) : ℚ := ∑ x, |P.val x| + 1

omit [DecidableEq A] in
lemma lt_T (P : Pref A) (x : A) : P.val x < T P := by
  have := single_le_sum (f := fun y => |P.val y|) (fun y _ => abs_nonneg _) (mem_univ x)
  have := le_abs_self (P.val x)
  unfold T
  linarith

omit [DecidableEq A] in
lemma neg_T_lt (P : Pref A) (x : A) : -T P < P.val x := by
  have := single_le_sum (f := fun y => |P.val y|) (fun y _ => abs_nonneg _) (mem_univ x)
  have := neg_abs_le (P.val x)
  unfold T
  linarith

/-- Move `b` to the top. -/
def moveTop (P : Pref A) (b : A) : Pref A := setVal P b (T P) fun x => (lt_T P x).ne

/-- Move `b` to the bottom. -/
def moveBot (P : Pref A) (b : A) : Pref A := setVal P b (-T P) fun x => (neg_T_lt P x).ne'

lemma isTop_moveTop (P : Pref A) (b : A) : IsTop (moveTop P b) b := fun x hx => by
  change (setVal _ _ _ _).val x < (setVal _ _ _ _).val b
  rw [setVal_self, setVal_ne hx]
  exact lt_T P x

lemma isBot_moveBot (P : Pref A) (b : A) : IsBot (moveBot P b) b := fun x hx => by
  change (setVal _ _ _ _).val b < (setVal _ _ _ _).val x
  rw [setVal_self, setVal_ne hx]
  exact neg_T_lt P x

omit [DecidableEq A] [Fintype A] in
/-- **The pivotal voter.** For each alternative `b` there is a voter `d` and two profiles,
differing only in `d`'s ranking, in which society puts `b` at the bottom and at the top
respectively; and `d` dictates every pair of alternatives other than `b`. -/
theorem pivot [Finite A] [Finite N] (hP : Pareto F) (hI : IIA F) (b : A) (hb : ∃ x, x ≠ b) :
    ∃ d π₁ π₂, (∀ i, i ≠ d → π₁ i = π₂ i) ∧ IsBot (F π₁) b ∧ IsTop (F π₂) b ∧
      ∀ π a c, a ≠ b → c ≠ b → Prefers (π d) a c → Prefers (F π) a c := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite N
  obtain ⟨x0, hx0⟩ := hb
  set e := Fintype.equivFin N
  let prof : ℕ → N → Pref A := fun k i =>
    if (e i : ℕ) < k then moveTop base b else moveBot base b
  have hext : ∀ k, IsTop (F (prof k)) b ∨ IsBot (F (prof k)) b := fun k =>
    extremal hP hI _ b fun i => by
      by_cases h : (e i : ℕ) < k
      · left; simp only [prof, h, ite_true]; exact isTop_moveTop _ _
      · right; simp only [prof, h, ite_false]; exact isBot_moveBot _ _
  have hn : IsTop (F (prof (Fintype.card N))) b := fun x hx => hP _ _ _ fun i => by
    have : (e i : ℕ) < Fintype.card N := (e i).isLt
    simp only [prof, this, ite_true]
    exact isTop_moveTop _ _ x hx
  have h0 : IsBot (F (prof 0)) b := fun x hx => hP _ _ _ fun i => by
    simp only [prof, Nat.not_lt_zero, ite_false]
    exact isBot_moveBot _ _ x hx
  have hex : ∃ k, IsTop (F (prof k)) b := ⟨_, hn⟩
  obtain ⟨m, hm1⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine ⟨Nat.find hex - 1, ?_⟩
    have : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h] at this
      exact prefers_asymm (this x0 hx0) (h0 x0 hx0)
    omega
  have hm : m < Fintype.card N := by
    have := Nat.find_min' hex hn
    omega
  have htop : IsTop (F (prof (m + 1))) b := hm1 ▸ Nat.find_spec hex
  have hbot : IsBot (F (prof m)) b :=
    (hext m).resolve_left (Nat.find_min hex (by omega))
  set d := e.symm ⟨m, hm⟩ with hd
  have hed : (e d : ℕ) = m := by simp [hd]
  have hne : ∀ i, i ≠ d → (e i : ℕ) ≠ m := fun i hi h =>
    hi (by rw [hd, Equiv.eq_symm_apply]; exact Fin.ext h)
  refine ⟨d, prof m, prof (m + 1), fun i hi => ?_, hbot, htop, ?_⟩
  · have : (e i : ℕ) < m ↔ (e i : ℕ) < m + 1 := by have := hne i hi; omega
    simp only [prof, this]
  intro π a c hab hcb hac
  have hq : ∀ i, ∃ q, (∀ x, (π i).val x ≠ q) ∧ (i = d → (π i).val c < q ∧ q < (π i).val a) ∧
      ((e i : ℕ) < m → ∀ x, x ≠ b → (π i).val x < q) ∧
      (m < (e i : ℕ) → ∀ x, x ≠ b → q < (π i).val x) := by
    intro i
    by_cases hi : i = d
    · subst hi
      obtain ⟨q, h1, h2, h3⟩ := exists_fresh (π d) hac
      exact ⟨q, h3, fun _ => ⟨h1, h2⟩, fun h => by omega, fun h => by omega⟩
    · rcases lt_or_gt_of_ne (hne i hi) with hlt | hgt
      · exact ⟨T (π i), fun x => (lt_T _ x).ne, fun h => absurd h hi, fun _ x _ => lt_T _ x,
          fun h => by omega⟩
      · exact ⟨-T (π i), fun x => (neg_T_lt _ x).ne', fun h => absurd h hi, fun h => by omega,
          fun _ x _ => neg_T_lt _ x⟩
  choose q hq using hq
  let π' : N → Pref A := fun i => setVal (π i) b (q i) (hq i).1
  have hab' : ∀ i, Prefers (π' i) a b ↔ Prefers (prof m i) a b := by
    intro i
    change (setVal _ _ _ _).val b < (setVal _ _ _ _).val a ↔ _
    rw [setVal_self, setVal_ne hab]
    by_cases hi : i = d
    · have h1 := ((hq i).2.1 hi).2
      have hpm : ¬ (e i : ℕ) < m := by rw [hi, hed]; omega
      simp only [prof, hpm, ite_false]
      exact ⟨fun _ => isBot_moveBot _ _ a hab, fun _ => h1⟩
    · rcases lt_or_gt_of_ne (hne i hi) with hlt | hgt
      · simp only [prof, hlt, ite_true]
        have := (hq i).2.2.1 hlt a hab
        exact ⟨fun h => absurd h (not_lt.mpr this.le),
          fun h => absurd h (prefers_asymm (isTop_moveTop _ _ a hab))⟩
      · have hpm : ¬ (e i : ℕ) < m := by omega
        simp only [prof, hpm, ite_false]
        exact ⟨fun _ => isBot_moveBot _ _ a hab, fun _ => (hq i).2.2.2 hgt a hab⟩
  have hbc' : ∀ i, Prefers (π' i) b c ↔ Prefers (prof (m + 1) i) b c := by
    intro i
    change (setVal _ _ _ _).val c < (setVal _ _ _ _).val b ↔ _
    rw [setVal_self, setVal_ne hcb]
    by_cases hi : i = d
    · have h1 := ((hq i).2.1 hi).1
      have hpm : (e i : ℕ) < m + 1 := by rw [hi, hed]; omega
      simp only [prof, hpm, ite_true]
      exact ⟨fun _ => isTop_moveTop _ _ c hcb, fun _ => h1⟩
    · rcases lt_or_gt_of_ne (hne i hi) with hlt | hgt
      · have hpm : (e i : ℕ) < m + 1 := by omega
        simp only [prof, hpm, ite_true]
        exact ⟨fun _ => isTop_moveTop _ _ c hcb, fun _ => (hq i).2.2.1 hlt c hcb⟩
      · have hpm : ¬ (e i : ℕ) < m + 1 := by omega
        simp only [prof, hpm, ite_false]
        have := (hq i).2.2.2 hgt c hcb
        exact ⟨fun h => absurd h (not_lt.mpr this.le),
          fun h => absurd h (prefers_asymm (isBot_moveBot _ _ c hcb))⟩
  have hac' : ∀ i, Prefers (π' i) a c ↔ Prefers (π i) a c := fun i => prefers_setVal hab hcb
  have hF1 : Prefers (F π') a b := (hI _ _ a b hab').mpr (hbot a hab)
  have hF2 : Prefers (F π') b c := (hI _ _ b c hbc').mpr (htop c hcb)
  exact (hI π' π a c hac').mp (prefers_trans hF1 hF2)

omit [DecidableEq A] in
/-- **Arrow's impossibility theorem.** With at least three alternatives, every social welfare
function satisfying Pareto and IIA is a dictatorship. -/
theorem arrow [Finite N] (h3 : 3 ≤ Fintype.card A) (hP : Pareto F) (hI : IIA F) :
    ∃ d, Dictator F d := by
  classical
  have third : ∀ a c : A, ∃ e, e ≠ a ∧ e ≠ c := by
    intro a c
    have h1 := pred_card_le_card_erase (s := univ) (a := a)
    have h2 := pred_card_le_card_erase (s := univ.erase a) (a := c)
    rw [card_univ] at h1
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < ((univ.erase a).erase c).card by omega)
    simp only [mem_erase, mem_univ, and_true] at he
    exact ⟨e, he.2, he.1⟩
  have hne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b0⟩ := hne
  have hb : ∀ b : A, ∃ x, x ≠ b := fun b =>
    let ⟨e, he, _⟩ := third b b
    ⟨e, he⟩
  obtain ⟨d, π₁, π₂, hsame, hbot, htop, hdict⟩ := pivot hP hI b0 (hb b0)
  refine ⟨d, fun π a c hac => ?_⟩
  by_cases h : a ≠ b0 ∧ c ≠ b0
  · exact hdict π a c h.1 h.2 hac
  have h' : a = b0 ∨ c = b0 := by tauto
  obtain ⟨e, hea, hec⟩ := third a c
  have heb : e ≠ b0 := by
    rcases h' with rfl | rfl
    exacts [hea, hec]
  obtain ⟨x, hxb, hxe⟩ := third b0 e
  obtain ⟨d', -, -, -, -, -, hdict'⟩ := pivot hP hI e (hb e)
  have hdd : d' = d := by
    by_contra hne'
    have hs := hsame d' hne'
    rcases prefers_total (π₁ d') hxb with h1 | h1
    · have h2 : Prefers (π₂ d') x b0 := by rw [← hs]; exact h1
      exact prefers_asymm (hdict' π₂ x b0 hxe heb.symm h2) (htop x hxb)
    · exact prefers_asymm (hdict' π₁ b0 x heb.symm hxe h1) (hbot x hxb)
  subst hdd
  exact hdict' π a c hea.symm hec.symm hac

end ArrowTheorem
