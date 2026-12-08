/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Cast

/-!
# Post-selected ancillas and the location counts of the 7-qubit exRecs

This file formalizes Gottesman's Sections 14.5.2 and 14.5.3.

1. **Post-selected ancilla preparation (Section 14.5.2, eq. (14.33)).** An exRec uses `k`
   ancillas, each prepared by up to `N` attempts; the first accepted attempt is used (the last one
   if none is accepted), and a fault-free attempt is always accepted. If every fault path that
   makes the exRec with the attempts `j` incorrect, while those attempts are accepted, contains a
   member of a family `M j` of witness sets (malignant sets for the simplified exRec using `j`),
   then under any local stochastic noise
   `Prob(bad) ≤ P · ∏_a ∑_{i < N} Q_a^i + ∑_a Q_a^N ≤ P / ∏_a (1 - Q_a) + ∑_a Q_a^N`
   (`PostSelect.Layout.sum_bad_le`, `PostSelect.Layout.sum_bad_le_div`), where `P` bounds the
   malignant sets of one attempt per ancilla and `Q_a` the probability that one attempt of
   ancilla `a` has a fault. With the simplified count "every set of `t + 1` locations is
   malignant" this gives
   `Prob(bad) ≤ C(A, t + 1) q^{t + 1} / ∏_a (1 - Q_a) + ∑_a Q_a^N`
   (`PostSelect.Layout.sum_bad_le_choose`). More than one fault among the locations of a set
   `R` has probability at most `e₂` of the rates (`PostSelect.sum_two_le`).
2. **The 7-qubit-code location inventories (Section 14.5.3).** The location counts of the
   non-fault-tolerant `|0̄⟩` encoder, the post-selected ancilla preparation (`Q = 63 p`, eq.
   (14.34)), the EC gadget (`182` locations) and the six exRecs (`371`, `371`, `189`, `245`,
   `735`, `672` locations), all derived from their components by `decide`; the pair counts
   `C(371, 2) = 68635`, `C(189, 2) = 17766`, `C(245, 2) = 29890`, `C(735, 2) = 269745`,
   `C(672, 2) = 225456` of eqs. (14.35)–(14.41); the coefficients of eq. (14.36), which are the
   elementary symmetric polynomial `e₂` of the rates of the `371` locations
   (`PostSelect.sum_powersetCard_two`, `Steane7Counts.eq_14_36`).
3. **Bounds for the 7-qubit exRecs** (`Steane7Counts.clifford_exRec_bad_le`,
   `Steane7Counts.piEight_exRec_bad_le`, ...): eqs. (14.35)–(14.41) as theorems about any exRec
   with the book's location layout, including the term `∑_a Q_a^N` for the case where every
   attempt fails, which the book does not write.

## Errata found

* p. 265, the `R_{π/8}|+⟩` preparation and checking (including its EC step): the listed counts
  `47 + 15 + 49 + 43 + 36 + 90` sum to `280`, not to the stated "total of 282 locations"
  (`Steane7Counts.magicPrepCheck_total`). The total `672` of the `π/8` exRec is consistent with
  `280`, so the factor `(1 - 282 p)` of eq. (14.41) should read `(1 - 280 p)`.
* eq. (14.33) bounds the probability of a malignant fault path among those that use an accepted
  ancilla; when all `N` attempts are rejected the last attempt is used anyway, which needs at
  least one fault in every attempt and adds `Q^N` (`∑_a Q_a^N` for several ancillas).

## The model

Fault paths are finite sets of locations with a local stochastic weight
(`FTQCLean.FT.Noise.LocalStochastic`). Acceptance of an attempt and correctness of the exRec are
arbitrary predicates on fault paths: the adversary's choice of errors is quantified inside them.
The only properties used are that a fault-free attempt is accepted and the witness property of
malignant sets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 14.5.1 (eqs. (14.29)–(14.32)), Section 14.5.2 (eq. (14.33), pp. 259–260),
Section 14.5.3 (eqs. (14.34)–(14.41), Figures 14.8 and 14.9, pp. 260–265).
-/

open Finset

namespace PostSelect

/-! ### Section 14.5.2: post-selected ancillas -/

section PostSelect

variable {Loc : Type*} {α : Type*}

open Classical in
/-- The attempt used for an ancilla: the first accepted one among `0, …, N - 1`, or the last one
if none is accepted. -/
noncomputable def used (N : ℕ) (acc : ℕ → Prop) : ℕ :=
  if h : ∃ i, i < N ∧ acc i then Nat.find h else N - 1

/-- **The structure of a post-selected exRec** (Gottesman, Section 14.5.2): `N` attempts for
each ancilla `a : α`, with location sets `att a i`; the acceptance of each attempt; the
correctness of the exRec when it uses the attempts `j : α → ℕ`. -/
structure Layout (Loc α : Type*) where
  /-- The number of attempts per ancilla. -/
  N : ℕ
  /-- The locations of attempt `i` of ancilla `a`. -/
  att : α → ℕ → Finset Loc
  /-- Attempt `i` of ancilla `a` is accepted on the fault path. -/
  acc : α → ℕ → Finset Loc → Prop
  /-- The exRec using the attempts `j` is correct on the fault path. -/
  good : (α → ℕ) → Finset Loc → Prop

variable (L : Layout Loc α)

/-- The attempts used on the fault path `Φ`. -/
noncomputable def Layout.usedAtt (Φ : Finset Loc) : α → ℕ :=
  fun a => used L.N fun i => L.acc a i Φ

/-- The exRec is incorrect on the fault path `Φ`. -/
def Layout.Bad (Φ : Finset Loc) : Prop :=
  ¬ L.good (L.usedAtt Φ) Φ

variable {L}

/-- **Decomposition of a bad exRec** (Gottesman, p. 260): either every ancilla has an accepted
attempt, the exRec with the first accepted attempts `j` is incorrect while they are accepted
(malignant for `j`), and every earlier attempt was rejected and so has a fault; or some ancilla
has all its `N` attempts rejected, each with a fault. -/
theorem Layout.bad_cases (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    {Φ : Finset Loc} (hΦ : L.Bad Φ) :
    (∃ j : α → ℕ, (∀ a, j a < L.N) ∧ (∀ a, L.acc a (j a) Φ) ∧ ¬ L.good j Φ ∧
      ∀ a, ∀ i < j a, ¬ Disjoint Φ (L.att a i)) ∨
      ∃ a, ∀ i < L.N, ¬ Disjoint Φ (L.att a i) := by
  classical
  by_cases hall : ∀ a, ∃ i, i < L.N ∧ L.acc a i Φ
  · left
    refine ⟨L.usedAtt Φ, fun a => ?_, fun a => ?_, hΦ, fun a i hi => ?_⟩
    · simp only [Layout.usedAtt, used, dite_eq_left (hall a)]
      exact (Nat.find_spec (hall a)).1
    · simp only [Layout.usedAtt, used, dite_eq_left (hall a)]
      exact (Nat.find_spec (hall a)).2
    · simp only [Layout.usedAtt, used, dite_eq_left (hall a)] at hi
      have hmin := Nat.find_min (hall a) hi
      have hiN : i < L.N := lt_trans hi (Nat.find_spec (hall a)).1 |>.trans_le le_rfl
      exact fun hd => hmin ⟨hiN, hacc a i Φ hiN hd⟩
  · right
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    exact ⟨a, fun i hi hd => ha i hi (hacc a i Φ hi hd)⟩

variable [Fintype Loc] [DecidableEq Loc] [Fintype α] {w : Finset Loc → ℝ}
  {p : Loc → ℝ}

theorem ite_nonneg' {c : Prop} [Decidable c] {a : ℝ} (ha : 0 ≤ a) : 0 ≤ if c then a else 0 := by
  split_ifs
  exacts [ha, le_rfl]

omit [Fintype Loc] in
/-- A sum over singletons. -/
theorem sum_image_singleton (s : Finset Loc) :
    ∑ S ∈ s.image (fun l => ({l} : Finset Loc)), ∏ l ∈ S, p l = ∑ l ∈ s, p l := by
  rw [Finset.sum_image fun _ _ _ _ h => Finset.singleton_injective h]
  simp

/-- **Fault in every earlier attempt and a malignant set** (the term `Q^j P` of eq. (14.33)). -/
theorem sum_malignant_le (hw : IsLocalStochastic w p) {N : ℕ} {att : α → ℕ → Finset Loc}
    (hdisj : ∀ a i a' i', i < N → i' < N → (a, i) ≠ (a', i') →
      Disjoint (att a i) (att a' i'))
    {j : α → ℕ} (hj : ∀ a, j a < N) {M : Finset (Finset Loc)}
    (hMdisj : ∀ S ∈ M, ∀ a, ∀ i < j a, Disjoint S (att a i)) {P : ℝ}
    (hP : ∑ S ∈ M, ∏ l ∈ S, p l ≤ P) {Q : α → ℝ} (hQ : ∀ a, ∀ i < N, ∑ l ∈ att a i, p l ≤ Q a) :
    ∑ Φ with ((∃ S ∈ M, S ⊆ Φ) ∧ ∀ a, ∀ i < j a, ¬ Disjoint Φ (att a i)), w Φ ≤
      P * ∏ a, Q a ^ j a := by
  classical
  have hp0 := hw.rate_nonneg
  let T : Finset (Option (α × ℕ)) :=
    insert none (univ.biUnion fun a => (range (j a)).image fun i => some (a, i))
  let Mal : Option (α × ℕ) → Finset (Finset Loc) :=
    fun o => o.elim M fun ai => (att ai.1 ai.2).image fun l => {l}
  have key := hw.sum_le_prod_of_disjoint_witness T Mal
    (fun Φ => (∃ S ∈ M, S ⊆ Φ) ∧ ∀ a, ∀ i < j a, ¬ Disjoint Φ (att a i)) (by
      rintro Φ ⟨⟨S, hSM, hSΦ⟩, hpre⟩
      have hl : ∀ a i, i < j a → ∃ l, l ∈ Φ ∧ l ∈ att a i := fun a i hi => by
        obtain ⟨l, hlΦ, hla⟩ := Finset.not_disjoint_iff.1 (hpre a i hi)
        exact ⟨l, hlΦ, hla⟩
      let g : α → ℕ → Finset Loc := fun a i =>
        if h : i < j a then {Classical.choose (hl a i h)} else ∅
      have hg : ∀ a i (h : i < j a), g a i = {Classical.choose (hl a i h)} := fun a i h => by
        simp only [g, dite_eq_left h]
      have hlΦ : ∀ a i (h : i < j a), Classical.choose (hl a i h) ∈ Φ := fun a i h =>
        (Classical.choose_spec (hl a i h)).1
      have hlatt : ∀ a i (h : i < j a), Classical.choose (hl a i h) ∈ att a i := fun a i h =>
        (Classical.choose_spec (hl a i h)).2
      refine ⟨fun o => o.elim S fun ai => g ai.1 ai.2, ?_, ?_⟩
      · intro o ho
        rcases o with _ | ⟨a, i⟩
        · exact ⟨hSM, hSΦ⟩
        · have hi : i < j a := by
            simp only [T, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
              Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, Option.some.injEq,
              Prod.mk.injEq] at ho
            obtain ⟨a', i', hi', rfl, rfl⟩ := ho
            exact hi'
          simp only [Option.elim, hg a i hi]
          exact ⟨Finset.mem_image_of_mem _ (hlatt a i hi),
            Finset.singleton_subset_iff.2 (hlΦ a i hi)⟩
      · have hmem : ∀ a i, some (a, i) ∈ T → i < j a := fun a i ho => by
          simp only [T, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, Option.some.injEq,
            Prod.mk.injEq] at ho
          obtain ⟨a', i', hi', rfl, rfl⟩ := ho
          exact hi'
        intro o ho o' ho' hne
        rcases o with _ | ⟨a, i⟩ <;> rcases o' with _ | ⟨a', i'⟩
        · exact absurd rfl hne
        · have hi := hmem a' i' ho'
          simp only [Option.elim, hg a' i' hi]
          exact Finset.disjoint_singleton_right.2 fun h =>
            Finset.disjoint_left.1 (hMdisj S hSM a' i' hi) h (hlatt a' i' hi)
        · have hi := hmem a i ho
          simp only [Option.elim, hg a i hi]
          exact Finset.disjoint_singleton_left.2 fun h =>
            Finset.disjoint_left.1 (hMdisj S hSM a i hi) h (hlatt a i hi)
        · have hi := hmem a i ho
          have hi' := hmem a' i' ho'
          simp only [Option.elim, hg a i hi, hg a' i' hi']
          refine Finset.disjoint_singleton.2 fun h => ?_
          have hne' : (a, i) ≠ (a', i') := fun h' => hne (by rw [h'])
          exact Finset.disjoint_left.1 (hdisj a i a' i' (by have := hj a; omega)
            (by have := hj a'; omega) hne') (hlatt a i hi) (h ▸ hlatt a' i' hi'))
  refine key.trans ?_
  have hnone : none ∉ univ.biUnion fun a => (range (j a)).image fun i => some (a, i) := by
    simp
  rw [Finset.prod_insert hnone]
  have hpd : (↑(univ : Finset α) : Set α).PairwiseDisjoint
      fun a => (range (j a)).image fun i => some (a, i) := by
    intro a _ a' _ hne
    refine Finset.disjoint_left.2 fun o h h' => ?_
    simp only [Finset.mem_image, Finset.mem_range] at h h'
    obtain ⟨i, -, rfl⟩ := h
    obtain ⟨i', -, h''⟩ := h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h''
    exact hne h''.1.symm
  rw [Finset.prod_biUnion hpd]
  have hinner : ∀ a, ∏ o ∈ (range (j a)).image (fun i => some (a, i)),
      ∑ S ∈ Mal o, ∏ l ∈ S, p l = ∏ i ∈ range (j a), ∑ l ∈ att a i, p l := fun a => by
    rw [Finset.prod_image fun i _ i' _ h => by simpa using h]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact sum_image_singleton (att a i)
  simp_rw [hinner]
  refine mul_le_mul (by simpa [Mal] using hP) ?_ (Finset.prod_nonneg fun a _ =>
    Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun l _ => hp0 l)
    (le_trans (Finset.sum_nonneg fun S _ => Finset.prod_nonneg fun l _ => hp0 l) hP)
  refine Finset.prod_le_prod₀ (fun a _ => Finset.prod_nonneg fun i _ =>
    Finset.sum_nonneg fun l _ => hp0 l) fun a _ => ?_
  calc ∏ i ∈ range (j a), ∑ l ∈ att a i, p l ≤ ∏ _i ∈ range (j a), Q a :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun l _ => hp0 l)
          fun i hi => hQ a i (by have := hj a; rw [Finset.mem_range] at hi; omega)
    _ = Q a ^ j a := by rw [Finset.prod_const, Finset.card_range]

/-- **Every attempt has a fault** (the case where all attempts of an ancilla are rejected). -/
theorem sum_all_faulty_le (hw : IsLocalStochastic w p) {N : ℕ} {att : ℕ → Finset Loc}
    (hdisj : ∀ i i', i < N → i' < N → i ≠ i' → Disjoint (att i) (att i')) {Q : ℝ}
    (hQ : ∀ i < N, ∑ l ∈ att i, p l ≤ Q) :
    ∑ Φ with (∀ i < N, ¬ Disjoint Φ (att i)), w Φ ≤ Q ^ N := by
  classical
  have hp0 := hw.rate_nonneg
  have key := hw.sum_le_prod_of_disjoint_witness (range N)
    (fun i => (att i).image fun l => {l}) (fun Φ => ∀ i < N, ¬ Disjoint Φ (att i)) (by
      intro Φ hpre
      have hl : ∀ i, i < N → ∃ l, l ∈ Φ ∧ l ∈ att i := fun i hi => by
        obtain ⟨l, hlΦ, hla⟩ := Finset.not_disjoint_iff.1 (hpre i hi)
        exact ⟨l, hlΦ, hla⟩
      let g : ℕ → Finset Loc := fun i =>
        if h : i < N then {Classical.choose (hl i h)} else ∅
      have hg : ∀ i (h : i < N), g i = {Classical.choose (hl i h)} := fun i h => by
        simp only [g, dite_eq_left h]
      have hlΦ : ∀ i (h : i < N), Classical.choose (hl i h) ∈ Φ := fun i h =>
        (Classical.choose_spec (hl i h)).1
      have hlatt : ∀ i (h : i < N), Classical.choose (hl i h) ∈ att i := fun i h =>
        (Classical.choose_spec (hl i h)).2
      refine ⟨g, fun i hi => ?_, fun i hi i' hi' hne => ?_⟩
      · rw [Finset.mem_range] at hi
        rw [hg i hi]
        exact ⟨Finset.mem_image_of_mem _ (hlatt i hi), Finset.singleton_subset_iff.2 (hlΦ i hi)⟩
      · rw [Finset.mem_range] at hi hi'
        rw [hg i hi, hg i' hi']
        refine Finset.disjoint_singleton.2 fun h => ?_
        exact Finset.disjoint_left.1 (hdisj i i' hi hi' hne) (hlatt i hi) (h ▸ hlatt i' hi'))
  refine key.trans ?_
  simp_rw [sum_image_singleton]
  calc ∏ i ∈ range N, ∑ l ∈ att i, p l ≤ ∏ _i ∈ range N, Q :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun l _ => hp0 l)
          fun i hi => hQ i (Finset.mem_range.1 hi)
    _ = Q ^ N := by rw [Finset.prod_const, Finset.card_range]

open Classical in
/-- **Section 14.5.2, eq. (14.33), for several post-selected ancillas.** Suppose that a
fault-free attempt is always accepted, that the attempts occupy disjoint locations, and that
every fault path on which the exRec with the accepted attempts `j` is incorrect contains a set of
`M j` (a malignant set for the simplified exRec using `j`) disjoint from the earlier attempts.
If the malignant sets of each `j` have total weight at most `P`, and the locations of an attempt
of ancilla `a` have total rate at most `Q a`, then the probability that the exRec is incorrect is
at most `P ∏_a ∑_{i < N} Q_a^i + ∑_a Q_a^N`. -/
theorem Layout.sum_bad_le (L : Layout Loc α) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (M : (α → ℕ) → Finset (Finset Loc))
    (hwit : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → ¬ L.good j Φ →
      ∃ S ∈ M j, S ⊆ Φ)
    (hMdisj : ∀ j, (∀ a, j a < L.N) → ∀ S ∈ M j, ∀ a, ∀ i < j a, Disjoint S (L.att a i))
    {P : ℝ} (hP : ∀ j, (∀ a, j a < L.N) → ∑ S ∈ M j, ∏ l ∈ S, p l ≤ P) {Q : α → ℝ}
    (hQ : ∀ a, ∀ i < L.N, ∑ l ∈ L.att a i, p l ≤ Q a) :
    ∑ Φ with L.Bad Φ, w Φ ≤ P * ∏ a, ∑ i ∈ range L.N, Q a ^ i + ∑ a, Q a ^ L.N := by
  classical
  set J := Fintype.piFinset fun _ : α => range L.N
  let E1 : (α → ℕ) → Finset Loc → Prop := fun j Φ =>
    (∃ S ∈ M j, S ⊆ Φ) ∧ ∀ a, ∀ i < j a, ¬ Disjoint Φ (L.att a i)
  let E2 : α → Finset Loc → Prop := fun a Φ => ∀ i < L.N, ¬ Disjoint Φ (L.att a i)
  have hunion : ∑ Φ with L.Bad Φ, w Φ ≤
      ∑ j ∈ J, ∑ Φ with E1 j Φ, w Φ + ∑ a, ∑ Φ with E2 a Φ, w Φ := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm (s := J), Finset.sum_comm (s := (univ : Finset α)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Φ _ => ?_
    have hnn : 0 ≤ ∑ j ∈ J, (if E1 j Φ then w Φ else 0) :=
      Finset.sum_nonneg fun _ _ => ite_nonneg' (hw.nonneg Φ)
    have hnn' : 0 ≤ ∑ a, (if E2 a Φ then w Φ else 0) :=
      Finset.sum_nonneg fun _ _ => ite_nonneg' (hw.nonneg Φ)
    split_ifs with hb
    · rcases L.bad_cases hacc hb with ⟨j, hjN, hjacc, hjg, hjpre⟩ | ⟨a, ha⟩
      · have hjJ : j ∈ J := Fintype.mem_piFinset.2 fun a => Finset.mem_range.2 (hjN a)
        have hE : E1 j Φ := ⟨hwit j Φ hjN hjacc hjg, hjpre⟩
        calc w Φ = (if E1 j Φ then w Φ else 0) := (ite_eq_left hE).symm
          _ ≤ ∑ j ∈ J, (if E1 j Φ then w Φ else 0) :=
            Finset.single_le_sum (f := fun j => if E1 j Φ then w Φ else 0)
              (fun _ _ => ite_nonneg' (hw.nonneg Φ)) hjJ
          _ ≤ _ := le_add_of_nonneg_right hnn'
      · calc w Φ = (if E2 a Φ then w Φ else 0) := (ite_eq_left ha).symm
          _ ≤ ∑ a, (if E2 a Φ then w Φ else 0) :=
            Finset.single_le_sum (f := fun a => if E2 a Φ then w Φ else 0)
              (fun _ _ => ite_nonneg' (hw.nonneg Φ)) (Finset.mem_univ a)
          _ ≤ _ := le_add_of_nonneg_left hnn
    · exact add_nonneg hnn hnn'
  have h1 : ∀ j ∈ J, ∑ Φ with E1 j Φ, w Φ ≤ P * ∏ a, Q a ^ j a := fun j hj => by
    have hjN : ∀ a, j a < L.N := fun a =>
      Finset.mem_range.1 (Fintype.mem_piFinset.1 hj a)
    exact sum_malignant_le hw hdisj hjN (hMdisj j hjN) (hP j hjN) hQ
  have h2 : ∀ a, ∑ Φ with E2 a Φ, w Φ ≤ Q a ^ L.N := fun a =>
    sum_all_faulty_le hw (fun i i' hi hi' hne => hdisj a i a i' hi hi'
      (fun h => hne (Prod.mk.inj h).2)) (hQ a)
  calc ∑ Φ with L.Bad Φ, w Φ ≤ ∑ j ∈ J, ∑ Φ with E1 j Φ, w Φ + ∑ a, ∑ Φ with E2 a Φ, w Φ :=
        hunion
    _ ≤ ∑ j ∈ J, P * ∏ a, Q a ^ j a + ∑ a, Q a ^ L.N :=
        add_le_add (Finset.sum_le_sum h1) (Finset.sum_le_sum fun a _ => h2 a)
    _ = P * ∏ a, ∑ i ∈ range L.N, Q a ^ i + ∑ a, Q a ^ L.N := by
        rw [← Finset.mul_sum, Finset.sum_prod_piFinset]

/-- `∑_{i < N} Q^i ≤ 1 / (1 - Q)` for `0 ≤ Q < 1`. -/
theorem geom_sum_le_inv {Q : ℝ} (h0 : 0 ≤ Q) (h1 : Q < 1) (N : ℕ) :
    ∑ i ∈ range N, Q ^ i ≤ 1 / (1 - Q) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 h1
  rwa [← Finset.range_eq_Ico, pow_zero] at this

open Classical in
/-- **Eq. (14.33)**: dividing by `1 - Q_a` for each post-selected ancilla. The probability that
the exRec is incorrect is at most `P / ∏_a (1 - Q_a) + ∑_a Q_a^N`. -/
theorem Layout.sum_bad_le_div (L : Layout Loc α) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (M : (α → ℕ) → Finset (Finset Loc))
    (hwit : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → ¬ L.good j Φ →
      ∃ S ∈ M j, S ⊆ Φ)
    (hMdisj : ∀ j, (∀ a, j a < L.N) → ∀ S ∈ M j, ∀ a, ∀ i < j a, Disjoint S (L.att a i))
    {P : ℝ} (hP0 : 0 ≤ P) (hP : ∀ j, (∀ a, j a < L.N) → ∑ S ∈ M j, ∏ l ∈ S, p l ≤ P)
    {Q : α → ℝ} (hQ : ∀ a, ∀ i < L.N, ∑ l ∈ L.att a i, p l ≤ Q a) (hQ0 : ∀ a, 0 ≤ Q a)
    (hQ1 : ∀ a, Q a < 1) :
    ∑ Φ with L.Bad Φ, w Φ ≤ P / ∏ a, (1 - Q a) + ∑ a, Q a ^ L.N := by
  refine (L.sum_bad_le hw hdisj hacc M hwit hMdisj hP hQ).trans (add_le_add ?_ le_rfl)
  rw [div_eq_mul_one_div, one_div, ← Finset.prod_inv_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun a _ => Finset.sum_nonneg
    fun i _ => pow_nonneg (hQ0 a) i) fun a _ => ?_) hP0
  rw [← one_div]
  exact geom_sum_le_inv (hQ0 a) (hQ1 a) L.N

omit [Fintype Loc] [DecidableEq Loc] in
/-- Summed over the `k`-subsets of `R`, the products of rates at most `q` are at most
`C(|R|, k) q^k`. -/
theorem sum_powersetCard_prod_le {R : Finset Loc} {q : ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hq : ∀ l, p l ≤ q) (k : ℕ) :
    ∑ S ∈ R.powersetCard k, ∏ l ∈ S, p l ≤ (R.card.choose k) * q ^ k := by
  calc ∑ S ∈ R.powersetCard k, ∏ l ∈ S, p l ≤ ∑ _S ∈ R.powersetCard k, q ^ k :=
        Finset.sum_le_sum fun S hS => by
          rw [← (Finset.mem_powersetCard.1 hS).2, ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun l _ => hp0 l) fun l _ => hq l
    _ = (R.card.choose k) * q ^ k := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

open Classical in
/-- **Eqs. (14.32)–(14.33) with the simplified count.** If the exRec using the accepted attempts
`j` is correct whenever at most `t` of its locations `R j` (one attempt per ancilla and the
rest of the exRec, `|R j| ≤ A`) are faulty, and every location has rate at most `q`, then
`Prob(bad) ≤ C(A, t + 1) q^{t + 1} / ∏_a (1 - Q_a) + ∑_a Q_a^N`. -/
theorem Layout.sum_bad_le_choose (L : Layout Loc α) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (α → ℕ) → Finset Loc) (t : ℕ)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → (Φ ∩ R j).card ≤ t →
      L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    {A : ℕ} (hA : ∀ j, (∀ a, j a < L.N) → (R j).card ≤ A) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ l, p l ≤ q) {Q : α → ℝ} (hQ : ∀ a, ∀ i < L.N, ∑ l ∈ L.att a i, p l ≤ Q a)
    (hQ0 : ∀ a, 0 ≤ Q a) (hQ1 : ∀ a, Q a < 1) :
    ∑ Φ with L.Bad Φ, w Φ ≤
      (A.choose (t + 1)) * q ^ (t + 1) / ∏ a, (1 - Q a) + ∑ a, Q a ^ L.N := by
  refine L.sum_bad_le_div hw hdisj hacc (fun j => (R j).powersetCard (t + 1)) ?_ ?_
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) ?_ hQ hQ0 hQ1
  · intro j Φ hj hacc' hbad
    have hlt : t + 1 ≤ (Φ ∩ R j).card := by
      by_contra hc
      exact hbad (hgood j Φ hj hacc' (by omega))
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hlt
    exact ⟨S, Finset.mem_powersetCard.2 ⟨hS.trans Finset.inter_subset_right, hcard⟩,
      hS.trans Finset.inter_subset_left⟩
  · intro j hj S hS a i hi
    exact (hR j hj a i hi).mono_left (Finset.mem_powersetCard.1 hS).1
  · intro j hj
    refine (sum_powersetCard_prod_le hw.rate_nonneg hq (t + 1)).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose _ (hA j hj))
      (pow_nonneg hq0 _)

/-- **Uniform rates.** With every rate at most `q` and at most `B_a` locations in an attempt of
ancilla `a`, `Q_a = B_a q`. -/
theorem Layout.sum_bad_le_uniform (L : Layout Loc α) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (α → ℕ) → Finset Loc) (t : ℕ)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → (Φ ∩ R j).card ≤ t →
      L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    {A : ℕ} (hA : ∀ j, (∀ a, j a < L.N) → (R j).card ≤ A) {B : α → ℕ}
    (hB : ∀ a, ∀ i < L.N, (L.att a i).card ≤ B a) {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ l, p l ≤ q)
    (hBq : ∀ a, (B a : ℝ) * q < 1) :
    (open Classical in ∑ Φ with L.Bad Φ, w Φ) ≤
      (A.choose (t + 1)) * q ^ (t + 1) / ∏ a, (1 - B a * q) + ∑ a, (B a * q) ^ L.N := by
  classical
  refine L.sum_bad_le_choose hw hdisj hacc R t hgood hR hA hq0 hq (fun a i hi => ?_)
    (fun a => mul_nonneg (Nat.cast_nonneg _) hq0) hBq
  calc ∑ l ∈ L.att a i, p l ≤ ∑ _l ∈ L.att a i, q := Finset.sum_le_sum fun l _ => hq l
    _ = (L.att a i).card * q := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B a * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hB a i hi) hq0

/-- **Uniform rates and identical ancillas**: `Q = B q` for each of the `|α|` ancillas. -/
theorem Layout.sum_bad_le_const (L : Layout Loc α) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (α → ℕ) → Finset Loc) (t : ℕ)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → (Φ ∩ R j).card ≤ t →
      L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    {A : ℕ} (hA : ∀ j, (∀ a, j a < L.N) → (R j).card ≤ A) {B : ℕ}
    (hB : ∀ a, ∀ i < L.N, (L.att a i).card ≤ B) {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ l, p l ≤ q)
    (hBq : (B : ℝ) * q < 1) :
    (open Classical in ∑ Φ with L.Bad Φ, w Φ) ≤
      (A.choose (t + 1)) * q ^ (t + 1) / (1 - B * q) ^ Fintype.card α +
        Fintype.card α * (B * q) ^ L.N := by
  have h := L.sum_bad_le_uniform hw hdisj hacc R t hgood hR hA (B := fun _ => B) hB hq0 hq
    fun _ => hBq
  rwa [Finset.prod_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h

end PostSelect

/-! ### Pairs of faulty locations -/

section Pairs

variable {Loc : Type*}

/-- **The pair count is the second elementary symmetric polynomial of the rates**: summed over
the two-element subsets of `R`, the products of the rates are `((∑ p)² - ∑ p²) / 2`. -/
theorem sum_powersetCard_two (R : Finset Loc) (p : Loc → ℝ) :
    ∑ S ∈ R.powersetCard 2, ∏ l ∈ S, p l = ((∑ l ∈ R, p l) ^ 2 - ∑ l ∈ R, p l ^ 2) / 2 := by
  classical
  induction R using Finset.induction_on with
  | empty => rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
  | insert x R hx ih =>
    rw [Finset.powersetCard_succ_insert hx, Finset.sum_union, ih, Finset.sum_image,
      Finset.powersetCard_one, Finset.sum_map, Finset.sum_insert hx, Finset.sum_insert hx]
    · simp only [Function.Embedding.coeFn_mk]
      have h1 : ∀ y ∈ R, ∏ l ∈ insert x {y}, p l = p x * p y := fun y hy => by
        have hxy : x ∉ ({y} : Finset Loc) := fun h => by
          rw [Finset.mem_singleton] at h
          exact hx (h ▸ hy)
        rw [Finset.prod_insert hxy, Finset.prod_singleton]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      ring
    · intro T hT T' hT' h
      have hxT : x ∉ T := fun h' => hx ((Finset.mem_powersetCard.1 hT).1 h')
      have hxT' : x ∉ T' := fun h' => hx ((Finset.mem_powersetCard.1 hT').1 h')
      rw [← Finset.erase_insert hxT, h, Finset.erase_insert hxT']
    · refine Finset.disjoint_left.2 fun T hT hT' => ?_
      obtain ⟨T', -, rfl⟩ := Finset.mem_image.1 hT'
      exact hx ((Finset.mem_powersetCard.1 hT).1 (Finset.mem_insert_self x T'))

/-- **More than one fault among the locations of `R`** (eqs. (14.29) and (14.36)): under local
stochastic noise this has probability at most the pair polynomial `e₂` of the rates. -/
theorem sum_two_le [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ}
    (hw : IsLocalStochastic w p) (R : Finset Loc) :
    ∑ Φ with 1 < (Φ ∩ R).card, w Φ ≤ ((∑ l ∈ R, p l) ^ 2 - ∑ l ∈ R, p l ^ 2) / 2 := by
  rw [← sum_powersetCard_two]
  refine hw.sum_le_sum_of_exists_subset _ _ fun Φ hΦ => ?_
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ (Φ ∩ R).card by omega)
  exact ⟨S, Finset.mem_powersetCard.2 ⟨hS.trans Finset.inter_subset_right, hcard⟩,
    hS.trans Finset.inter_subset_left⟩

end Pairs

end PostSelect

/-! ### Section 14.5.3: the location inventories of the 7-qubit exRecs -/

namespace Steane7Counts

/-- A location inventory: the numbers of single-qubit Clifford gates (`0`), wait locations
(`1`), `|0⟩` preparations (`2`), measurements (`3`), `CNOT`s (`4`) and `π/8` gates (`5`) of a
gadget (Gottesman, Section 14.5.3). -/
abbrev Inv := Fin 6 → ℕ

/-- The inventory with the given numbers of locations of each kind. -/
def inv (g s p m c n : ℕ) : Inv := ![g, s, p, m, c, n]

/-- The total number of locations. -/
def total (I : Inv) : ℕ := I 0 + I 1 + I 2 + I 3 + I 4 + I 5

theorem inv_zero (g s p m c n : ℕ) : inv g s p m c n 0 = g := rfl
theorem inv_one (g s p m c n : ℕ) : inv g s p m c n 1 = s := rfl
theorem inv_two (g s p m c n : ℕ) : inv g s p m c n 2 = p := rfl
theorem inv_three (g s p m c n : ℕ) : inv g s p m c n 3 = m := rfl
theorem inv_four (g s p m c n : ℕ) : inv g s p m c n 4 = c := rfl
theorem inv_five (g s p m c n : ℕ) : inv g s p m c n 5 = n := rfl

/-- A transversal layer of seven locations of kind `k`. -/
def transv (k : Fin 6) : Inv := Pi.single k 7

/-- The non-fault-tolerant `|0̄⟩` encoder of Figure 14.8a: `9` `CNOT`s, `3` Hadamards, `2` waits
and `7` preparations. -/
def nonFTZero : Inv := inv 3 2 7 0 9 0

/-- The Pauli correction: seven locations, at worst two single-qubit Pauli gates and five
waits. -/
def pauliCorr : Inv := inv 2 5 0 0 0 0

/-- **The post-selected `|0̄⟩` ancilla** (Figure 13.3): two non-fault-tolerant encodings, a
transversal `CNOT`, a transversal measurement and a transversal wait. -/
def ancillaPrep : Inv := 2 • nonFTZero + transv 4 + transv 3 + transv 1

/-- **The EC gadget** of Section 14.5.3, as the book lists it: `4` non-fault-tolerant `|0̄⟩`
encoders, `2` transversal Hadamards, `3` transversal waits, `1` Pauli correction, `4` transversal
measurements and `4` transversal `CNOT`s. -/
def ecGadget : Inv :=
  4 • nonFTZero + 2 • transv 0 + 3 • transv 1 + pauliCorr + 4 • transv 3 + 4 • transv 4

/-- The part of the EC gadget outside its two ancilla preparations. -/
def ecMain : Inv := 2 • transv 4 + 2 • transv 3 + 2 • transv 0 + transv 1 + pauliCorr

/-- The single-qubit Clifford gate exRec: two EC gadgets and a transversal gate. -/
def cliffordExRec : Inv := 2 • ecGadget + transv 0

/-- The wait exRec. -/
def waitExRec : Inv := 2 • ecGadget + transv 1

/-- The measurement exRec: one EC gadget and a transversal measurement. -/
def measExRec : Inv := ecGadget + transv 3

/-- The preparation exRec: a post-selected `|0̄⟩` (Figure 13.3) and one EC gadget. -/
def prepExRec : Inv := ecGadget + ancillaPrep

/-- The `CNOT` exRec: four EC gadgets and a transversal `CNOT`. -/
def cnotExRec : Inv := 4 • ecGadget + transv 4

/-- The non-fault-tolerant `R_{π/8}|+⟩` encoder of Figure 14.8b: `11` `CNOT`s, `4` Hadamards,
one `R_{π/8}`, `3` waits and `7` preparations. -/
def magicNonFT : Inv := inv 4 3 7 0 11 1

/-- The cat-state measurement of `U = R_{π/8} X R_{π/8}†` of Figure 14.9: `15` `CNOT`s, `15`
single-qubit Clifford gates, `14` `R_{π/8}` gates, `12` waits, `8` preparations and `8`
measurements. -/
def catMeasU : Inv := inv 15 12 8 8 15 14

/-- The `R_{π/8}|+⟩` preparation and checking, including its EC step. -/
def magicPrepCheck : Inv := magicNonFT + catMeasU + ecGadget

/-- The injection of the magic state: a transversal `CNOT`, measurement, wait and Clifford
correction. -/
def injection : Inv := transv 4 + transv 3 + transv 1 + transv 0

/-- The `π/8` gate exRec: the checked magic state, its injection and two EC gadgets. -/
def piEightExRec : Inv := magicPrepCheck + injection + 2 • ecGadget

theorem ancillaPrep_eq : ancillaPrep = inv 6 11 14 7 25 0 := by decide

/-- **Eq. (14.34)**: one attempt at the post-selected ancilla has `63` locations. -/
theorem ancillaPrep_total : total ancillaPrep = 63 := by decide

theorem ecGadget_eq : ecGadget = inv 28 34 28 28 64 0 := by decide

/-- The EC gadget has `182` locations (p. 261). -/
theorem ecGadget_total : total ecGadget = 182 := by decide

/-- The book's list of components of the EC gadget is two post-selected ancillas and `56` other
locations. -/
theorem ecGadget_eq_ancillas : ecGadget = 2 • ancillaPrep + ecMain ∧ total ecMain = 56 := by
  decide

theorem cliffordExRec_eq : cliffordExRec = inv 63 68 56 56 128 0 := by decide

theorem cliffordExRec_total : total cliffordExRec = 371 := by decide

theorem waitExRec_eq : waitExRec = inv 56 75 56 56 128 0 := by decide

theorem waitExRec_total : total waitExRec = 371 := by decide

theorem measExRec_eq : measExRec = inv 28 34 28 35 64 0 := by decide

theorem measExRec_total : total measExRec = 189 := by decide

theorem prepExRec_eq : prepExRec = inv 34 45 42 35 89 0 := by decide

theorem prepExRec_total : total prepExRec = 245 := by decide

theorem cnotExRec_eq : cnotExRec = inv 112 136 112 112 263 0 := by decide

theorem cnotExRec_total : total cnotExRec = 735 := by decide

theorem magicPrepCheck_eq : magicPrepCheck = inv 47 49 43 36 90 15 := by decide

/-- **Erratum (p. 265).** The `R_{π/8}|+⟩` preparation and checking has `280` locations; the book
states "a total of 282 locations". -/
theorem magicPrepCheck_total : total magicPrepCheck = 280 := by decide

theorem piEightExRec_eq : piEightExRec = inv 110 124 99 99 225 15 := by decide

/-- The `π/8` exRec has `672` locations, consistent with `280` (not `282`) for the checked magic
state. -/
theorem piEightExRec_total : total piEightExRec = 672 ∧
    total piEightExRec = total magicPrepCheck + total injection + 2 * total ecGadget := by
  decide

/-- **The pair counts of eqs. (14.35)–(14.41)**: the number of pairs of locations of each exRec. -/
theorem pair_counts :
    (total cliffordExRec).choose 2 = 68635 ∧ (total waitExRec).choose 2 = 68635 ∧
      (total measExRec).choose 2 = 17766 ∧ (total prepExRec).choose 2 = 29890 ∧
      (total cnotExRec).choose 2 = 269745 ∧ (total piEightExRec).choose 2 = 225456 := by
  simp only [cliffordExRec_total, waitExRec_total, measExRec_total, prepExRec_total,
    cnotExRec_total, piEightExRec_total.1, Nat.choose_two_right]
  decide

/-- The pair polynomial of an inventory with the rates `pG, pS, pP, pM, pC, pN` of the six
kinds: the elementary symmetric polynomial `e₂` of the rates of its locations,
`((∑ p)² - ∑ p²) / 2` (`PostSelect.sum_powersetCard_two`). -/
noncomputable def pairPoly (I : Inv) (pG pS pP pM pC pN : ℝ) : ℝ :=
  (((I 0 : ℝ) * pG + I 1 * pS + I 2 * pP + I 3 * pM + I 4 * pC + I 5 * pN) ^ 2 -
    ((I 0 : ℝ) * pG ^ 2 + I 1 * pS ^ 2 + I 2 * pP ^ 2 + I 3 * pM ^ 2 + I 4 * pC ^ 2 +
      I 5 * pN ^ 2)) / 2

/-- **Eq. (14.36)**: the pair polynomial of the single-qubit Clifford exRec with separate rates
`p_G, p_S, p_P, p_M, p_CNOT` has exactly the book's coefficients. -/
theorem eq_14_36 (pG pS pP pM pC pN : ℝ) :
    pairPoly cliffordExRec pG pS pP pM pC pN =
      1953 * pG ^ 2 + 4284 * pG * pS + 3528 * pG * pP + 3528 * pG * pM + 8064 * pG * pC +
        2278 * pS ^ 2 + 3808 * pS * pP + 3808 * pS * pM + 8704 * pS * pC + 1540 * pP ^ 2 +
        3136 * pP * pM + 7168 * pP * pC + 1540 * pM ^ 2 + 7168 * pM * pC + 8128 * pC ^ 2 := by
  rw [cliffordExRec_eq, pairPoly]
  simp only [inv_zero, inv_one, inv_two, inv_three, inv_four, inv_five]
  push_cast
  ring

/-- With equal rates the pair polynomial is `C(A, 2) p²` (eq. (14.35): `68635 p²`). -/
theorem pairPoly_const (I : Inv) (p : ℝ) :
    pairPoly I p p p p p p = ((total I).choose 2 : ℝ) * p ^ 2 := by
  rw [pairPoly, Nat.cast_choose_two, total]
  push_cast
  ring

/-! ### Eqs. (14.35)–(14.41) for exRecs with the book's layout -/

section Bounds

open PostSelect

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ}

/-- **Eq. (14.35) (and (14.37) for the wait exRec).** Consider an exRec with four post-selected
`|0̄⟩` ancillas (two per EC gadget), each attempt with at most `63` locations
(`ancillaPrep_total`), whose exRec with one attempt per ancilla has at most `371` locations
(`cliffordExRec_total`, `waitExRec_total`), and which is correct when the used attempts are
accepted and at most one of its locations is faulty. Under local stochastic noise of rate at
most `p` the probability that it is incorrect is at most
`68635 p² / (1 - 63 p)^4 + 4 (63 p)^N`. -/
theorem clifford_exRec_bad_le (L : Layout Loc (Fin 4)) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (Fin 4 → ℕ) → Finset Loc)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → (Φ ∩ R j).card ≤ 1 →
      L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    (hA : ∀ j, (∀ a, j a < L.N) → (R j).card ≤ total cliffordExRec)
    (hB : ∀ a, ∀ i < L.N, (L.att a i).card ≤ total ancillaPrep) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ l, p l ≤ q) (hBq : 63 * q < 1) :
    (open Classical in ∑ Φ with L.Bad Φ, w Φ) ≤
      68635 * q ^ 2 / (1 - 63 * q) ^ 4 + 4 * (63 * q) ^ L.N := by
  have h := L.sum_bad_le_const hw hdisj hacc R 1 hgood hR hA hB hq0 hq
    (by rw [ancillaPrep_total]; exact_mod_cast hBq)
  rw [cliffordExRec_total, ancillaPrep_total, Fintype.card_fin] at h
  convert h using 3
  norm_num [Nat.choose_two_right]

/-- **Eq. (14.38).** The measurement exRec: two post-selected ancillas, `189` locations. -/
theorem meas_exRec_bad_le (L : Layout Loc (Fin 2)) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (Fin 2 → ℕ) → Finset Loc)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → (Φ ∩ R j).card ≤ 1 →
      L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    (hA : ∀ j, (∀ a, j a < L.N) → (R j).card ≤ total measExRec)
    (hB : ∀ a, ∀ i < L.N, (L.att a i).card ≤ total ancillaPrep) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ l, p l ≤ q) (hBq : 63 * q < 1) :
    (open Classical in ∑ Φ with L.Bad Φ, w Φ) ≤
      17766 * q ^ 2 / (1 - 63 * q) ^ 2 + 2 * (63 * q) ^ L.N := by
  have h := L.sum_bad_le_const hw hdisj hacc R 1 hgood hR hA hB hq0 hq
    (by rw [ancillaPrep_total]; exact_mod_cast hBq)
  rw [measExRec_total, ancillaPrep_total, Fintype.card_fin] at h
  convert h using 3
  norm_num [Nat.choose_two_right]

/-- **Eq. (14.39).** The preparation exRec: three post-selected ancillas, `245` locations. -/
theorem prep_exRec_bad_le (L : Layout Loc (Fin 3)) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (Fin 3 → ℕ) → Finset Loc)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → (Φ ∩ R j).card ≤ 1 →
      L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    (hA : ∀ j, (∀ a, j a < L.N) → (R j).card ≤ total prepExRec)
    (hB : ∀ a, ∀ i < L.N, (L.att a i).card ≤ total ancillaPrep) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ l, p l ≤ q) (hBq : 63 * q < 1) :
    (open Classical in ∑ Φ with L.Bad Φ, w Φ) ≤
      29890 * q ^ 2 / (1 - 63 * q) ^ 3 + 3 * (63 * q) ^ L.N := by
  have h := L.sum_bad_le_const hw hdisj hacc R 1 hgood hR hA hB hq0 hq
    (by rw [ancillaPrep_total]; exact_mod_cast hBq)
  rw [prepExRec_total, ancillaPrep_total, Fintype.card_fin] at h
  convert h using 3
  norm_num [Nat.choose_two_right]

/-- **Eq. (14.40).** The `CNOT` exRec: eight post-selected ancillas, `735` locations. -/
theorem cnot_exRec_bad_le (L : Layout Loc (Fin 8)) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (Fin 8 → ℕ) → Finset Loc)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → (Φ ∩ R j).card ≤ 1 →
      L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    (hA : ∀ j, (∀ a, j a < L.N) → (R j).card ≤ total cnotExRec)
    (hB : ∀ a, ∀ i < L.N, (L.att a i).card ≤ total ancillaPrep) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ l, p l ≤ q) (hBq : 63 * q < 1) :
    (open Classical in ∑ Φ with L.Bad Φ, w Φ) ≤
      269745 * q ^ 2 / (1 - 63 * q) ^ 8 + 8 * (63 * q) ^ L.N := by
  have h := L.sum_bad_le_const hw hdisj hacc R 1 hgood hR hA hB hq0 hq
    (by rw [ancillaPrep_total]; exact_mod_cast hBq)
  rw [cnotExRec_total, ancillaPrep_total, Fintype.card_fin] at h
  convert h using 3
  norm_num [Nat.choose_two_right]

/-- **Eq. (14.41), corrected.** The `π/8` exRec: four post-selected `|0̄⟩` ancillas (`63`
locations per attempt) and the post-selected checked magic state (`none`, `280` locations per
attempt, not `282`), `672` locations. -/
theorem piEight_exRec_bad_le (L : Layout Loc (Option (Fin 4))) (hw : IsLocalStochastic w p)
    (hdisj : ∀ a i a' i', i < L.N → i' < L.N → (a, i) ≠ (a', i') →
      Disjoint (L.att a i) (L.att a' i'))
    (hacc : ∀ a i Φ, i < L.N → Disjoint Φ (L.att a i) → L.acc a i Φ)
    (R : (Option (Fin 4) → ℕ) → Finset Loc)
    (hgood : ∀ j Φ, (∀ a, j a < L.N) → (∀ a, L.acc a (j a) Φ) → (Φ ∩ R j).card ≤ 1 →
      L.good j Φ)
    (hR : ∀ j, (∀ a, j a < L.N) → ∀ a, ∀ i < j a, Disjoint (R j) (L.att a i))
    (hA : ∀ j, (∀ a, j a < L.N) → (R j).card ≤ total piEightExRec)
    (hBmagic : ∀ i < L.N, (L.att none i).card ≤ total magicPrepCheck)
    (hB : ∀ a, ∀ i < L.N, (L.att (some a) i).card ≤ total ancillaPrep) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ l, p l ≤ q) (hBq : 280 * q < 1) :
    (open Classical in ∑ Φ with L.Bad Φ, w Φ) ≤
      225456 * q ^ 2 / ((1 - 280 * q) * (1 - 63 * q) ^ 4) +
        ((280 * q) ^ L.N + 4 * (63 * q) ^ L.N) := by
  let B : Option (Fin 4) → ℕ := fun a => a.elim 280 fun _ => 63
  have hB' : ∀ a, ∀ i < L.N, (L.att a i).card ≤ B a := by
    rintro (_ | a) i hi
    · simpa [B, magicPrepCheck_total] using hBmagic i hi
    · simpa [B, ancillaPrep_total] using hB a i hi
  have hBq' : ∀ a, (B a : ℝ) * q < 1 := by
    rintro (_ | a)
    · simpa [B] using hBq
    · simp only [B, Option.elim]
      push_cast
      have h63 : (63 : ℝ) ≤ 280 := by exact_mod_cast (show (63 : ℕ) ≤ 280 by decide)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h63 hq0) hBq
  have h := L.sum_bad_le_uniform hw hdisj hacc R 1 hgood hR hA hB' hq0 hq hBq'
  rw [piEightExRec_total.1, Fintype.prod_option, Fintype.sum_option] at h
  simp only [B, Option.elim, Finset.prod_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  convert h using 3
  norm_num [Nat.choose_two_right]

end Bounds

end Steane7Counts
