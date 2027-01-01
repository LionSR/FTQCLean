/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.LevelReduction

/-!
# Lemma 10 of Aliferis–Gottesman–Preskill: malignant pairs under local noise

Aliferis, Gottesman and Preskill (quant-ph/0504218, §11.5, eqs. (78)–(79)) improve the threshold
for local (non-Markovian) noise of strength `η` by counting malignant pairs: a 1-Rec is *bad* if it
contains faults at a malignant pair of locations or at three or more locations. With at most `B`
malignant pairs and at most `A` locations in every 1-Rec, and nonoverlapping Recs, the sum
`E(I_r)` of the fault paths for which the `r` Recs of `I_r` are all bad has norm at most
`(η^(1))^r`, with `η^(1) = B η² + (C + 1) C(A, 3) η³`, `C ≥ e^{(A − 3) η}`.

Their argument writes the indicator of a bad Rec as a signed sum over sets of locations (expanding
`G = (G + B) − B`) and bounds the coefficient of a set of `r` locations by
`max(r − 1, C(r − 1, 2))`. We prove exactly this, in the library's language of amplitude
representations (`AmplitudeRep.HasRep`):

* the coefficient of a set `Υ` of `r = s + 1 ≥ 3` locations is `(−1)^r (m − C(s, 2))`, `m` the
  number of malignant pairs inside `Υ` (`AGPLemma10.coeff_eq`), so its absolute value is at most
  `max(s, C(s, 2))`; a pair has coefficient `1` if malignant and `0` otherwise
  (`AGPLemma10.abs_coeff_le`). The exact value only reproduces AGP's bound: the rate below uses
  `max(r − 1, C(r − 1, 2))`, as they do;
* the indicator of a bad Rec has an amplitude representation of cost
  `B q² + ∑_{r ≥ 3} C(A, r) max(r − 1, C(r − 1, 2)) q^r` (`AGPLemma10.hasRep_malBad`), which is at
  most `B q² + (K + 1) C(A, 3) q³` for every `K ≥ (1 + q)^(A − 3)` (`AGPLemma10.rate_le`, eq. (79);
  AGP's `C ≥ e^{(A − 3) η}` implies this);
* eq. (78) for nonoverlapping Recs (`AGPLemma10.norm_sum_allBad_le`): for every fault-path weight
  that is locally bounded with the rate `q` (`IsLocallyBounded`), the sum over the fault paths for
  which every Rec of a family of pairwise disjoint Recs is bad has norm at most the product of the
  rates.

The malignant pairs are given as data (any family of two-element sets of locations of the Rec):
which pairs are malignant is a property of the circuit, not part of this lemma. Not proved here:
the use of the rate at higher levels and in a threshold theorem (the library's coherent towers
count all pairs, `CoherentTruncated.truncConst`), overlapping exRecs (AGP state that "the argument
also works for overlapping rectangles" without proof).
-/

open Finset

namespace AGPLemma10

open AmplitudeRep

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-! ### The Möbius coefficients as the cost -/

/-- The Möbius coefficient of `G` at `Υ`. -/
def coeff (G : Finset Loc → ℝ) (Υ : Finset Loc) : ℝ :=
  ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ

/-- **The indicator of a local event, with its exact Möbius cost.** If `E` depends only on the
faults in `C`, its indicator has an amplitude representation supported in `C` whose cost is the
sum of the absolute values of its Möbius coefficients. -/
theorem hasRep_coeff {q : ℝ} {E : Finset Loc → Prop} [DecidablePred E] (C : Finset Loc)
    (hloc : ∀ Φ, E Φ ↔ E (Φ ∩ C)) :
    HasRep q C (fun Φ => if E Φ then 1 else 0)
      (∑ Υ ∈ C.powerset, |coeff (fun Φ => if E Φ then 1 else 0) Υ| * q ^ #Υ) := by
  set G : Finset Loc → ℝ := fun Φ => if E Φ then 1 else 0 with hGdef
  refine ⟨fun Υ => if Υ ⊆ C then coeff G Υ else 0, fun Υ h => ?_, fun Φ => ?_, ?_⟩
  · by_contra hc
    exact h (ite_eq_right_iff.mpr fun h' => absurd h' hc)
  · simp only [coeff]
    rw [← sum_filter, show Φ.powerset.filter (· ⊆ C) = (Φ ∩ C).powerset by
      ext Υ; simp [subset_inter_iff], sum_powerset_moebius]
    simp only [hGdef, ← hloc Φ]
  · have hzero : ∀ Υ ∈ (univ : Finset (Finset Loc)), Υ ∉ C.powerset →
        |(if Υ ⊆ C then coeff G Υ else 0)| * q ^ #Υ = 0 :=
      fun Υ _ hΥ => by rw [ite_eq_right_iff.mpr fun h => absurd (mem_powerset.mpr h) hΥ]; simp
    rw [← sum_subset (subset_univ C.powerset) hzero]
    exact le_of_eq (sum_congr rfl fun Υ hΥ => by rw [ite_eq_left (mem_powerset.mp hΥ)])

/-! ### Bad Recs -/

/-- A Rec with locations `C` and malignant pairs `M` is *bad* for the faults `Φ` if `Φ` contains
a malignant pair or at least three locations of the Rec. -/
def MalBad (C : Finset Loc) (M : Finset (Finset Loc)) (Φ : Finset Loc) : Prop :=
  (∃ P ∈ M, P ⊆ Φ) ∨ 3 ≤ #(Φ ∩ C)

instance (C : Finset Loc) (M : Finset (Finset Loc)) : DecidablePred (MalBad C M) := fun Φ => by
  unfold MalBad; infer_instance

variable {C : Finset Loc} {M : Finset (Finset Loc)}

omit [Fintype Loc] in
theorem malBad_local (hM : ∀ P ∈ M, P ⊆ C) (Φ : Finset Loc) :
    MalBad C M Φ ↔ MalBad C M (Φ ∩ C) := by
  unfold MalBad
  rw [inter_assoc, inter_self]
  constructor
  · rintro (⟨P, hP, hPΦ⟩ | h)
    · exact Or.inl ⟨P, hP, subset_inter hPΦ (hM P hP)⟩
    · exact Or.inr h
  · rintro (⟨P, hP, hPΦ⟩ | h)
    · exact Or.inl ⟨P, hP, hPΦ.trans inter_subset_left⟩
    · exact Or.inr h

omit [Fintype Loc] in
/-- On subsets of the Rec, badness is "three or more locations, or a malignant pair". -/
theorem ind_malBad (hM : ∀ P ∈ M, P ⊆ C ∧ #P = 2) {Ξ : Finset Loc} (hΞ : Ξ ⊆ C) :
    (if MalBad C M Ξ then (1 : ℝ) else 0) =
      (if 3 ≤ #Ξ then 1 else 0) + (if Ξ ∈ M then 1 else 0) := by
  have hΞC : Ξ ∩ C = Ξ := inter_eq_left.mpr hΞ
  by_cases h3 : 3 ≤ #Ξ
  · have hnM : Ξ ∉ M := fun h => by have := (hM Ξ h).2; omega
    simp [MalBad, hΞC, h3, hnM]
  · have hiff : (∃ P ∈ M, P ⊆ Ξ) ↔ Ξ ∈ M := by
      constructor
      · rintro ⟨P, hP, hPΞ⟩
        have h2 := (hM P hP).2
        have : P = Ξ := eq_of_subset_of_card_le hPΞ (by omega)
        exact this ▸ hP
      · exact fun h => ⟨Ξ, h, subset_rfl⟩
    simp only [MalBad, hΞC, h3, or_false, hiff]
    by_cases hm : Ξ ∈ M <;> simp [hm]

/-! ### The coefficients -/

/-- `(-1)^(r - k) = (-1)^r (-1)^k` for `k ≤ r`. -/
theorem neg_one_pow_sub {r k : ℕ} (h : k ≤ r) :
    (-1 : ℝ) ^ (r - k) = (-1) ^ r * (-1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, r = k + j := ⟨r - k, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : ℝ) ^ k), mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  simp

omit [Fintype Loc] [DecidableEq Loc] in
/-- `∑_{Ξ ⊆ Υ} (-1)^|Ξ| [|Ξ| ≥ 3] = -C(s, 2)` for `|Υ| = s + 1 ≥ 3`. -/
theorem sum_three (Υ : Finset Loc) {s : ℕ} (hs : #Υ = s + 1) (hs2 : 2 ≤ s) :
    ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ #Ξ * (if 3 ≤ #Ξ then 1 else 0) = -(s.choose 2 : ℝ) := by
  rw [sum_powerset_apply_card (fun k => (-1 : ℝ) ^ k * (if 3 ≤ k then 1 else 0)), hs]
  simp only [nsmul_eq_mul]
  have h1 : ∑ k ∈ range (s + 1 + 1), ((-1 : ℝ) ^ k * ((s + 1).choose k : ℝ)) = 0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (n := s + 1) (by omega)
  have h2 : ∑ k ∈ range 3, ((-1 : ℝ) ^ k * ((s + 1).choose k : ℝ)) = s.choose 2 := by
    have := Int.alternating_sum_range_choose_eq_choose (n := s) (m := 2)
    norm_num at this
    exact_mod_cast this
  have h3 : 3 ≤ s + 1 + 1 := by omega
  rw [← sum_range_add_sum_Ico _ h3] at h1 ⊢
  have hz : ∑ k ∈ range 3, ((s + 1).choose k : ℝ) * ((-1 : ℝ) ^ k * (if 3 ≤ k then 1 else 0)) =
      0 := sum_eq_zero fun k hk => by
    have : ¬ 3 ≤ k := by simp at hk; omega
    simp [this]
  have hI : ∑ k ∈ Ico 3 (s + 1 + 1), ((s + 1).choose k : ℝ) * ((-1 : ℝ) ^ k *
      (if 3 ≤ k then 1 else 0)) = ∑ k ∈ Ico 3 (s + 1 + 1), ((-1 : ℝ) ^ k *
        ((s + 1).choose k : ℝ)) := sum_congr rfl fun k hk => by
    have : 3 ≤ k := (mem_Ico.mp hk).1
    simp [this, mul_comm]
  rw [hz, hI]
  linarith

/-- The pairs of `M` inside `Υ`. -/
def mal (M : Finset (Finset Loc)) (Υ : Finset Loc) : ℕ := #(Υ.powerset.filter (· ∈ M))

omit [Fintype Loc] in
theorem mal_le (hM : ∀ P ∈ M, P ⊆ C ∧ #P = 2) (Υ : Finset Loc) :
    mal M Υ ≤ (#Υ).choose 2 := by
  rw [← card_powersetCard]
  refine card_le_card fun Ξ hΞ => ?_
  rw [mem_filter, mem_powerset] at hΞ
  exact mem_powersetCard.mpr ⟨hΞ.1, (hM Ξ hΞ.2).2⟩

omit [Fintype Loc] in
/-- **The coefficient of a large set** (AGP, before Lemma 10): for `Υ ⊆ C` with `|Υ| = s + 1 ≥ 3`,
the Möbius coefficient of the indicator of a bad Rec is `(−1)^(s + 1) (m − C(s, 2))`, `m` the
number of malignant pairs inside `Υ`. -/
theorem coeff_eq (hM : ∀ P ∈ M, P ⊆ C ∧ #P = 2) {Υ : Finset Loc} (hΥ : Υ ⊆ C) {s : ℕ}
    (hs : #Υ = s + 1) (hs2 : 2 ≤ s) :
    coeff (fun Φ => if MalBad C M Φ then (1 : ℝ) else 0) Υ =
      (-1) ^ (s + 1) * ((mal M Υ : ℝ) - s.choose 2) := by
  unfold coeff
  have hsum : ∀ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * (if MalBad C M Ξ then (1 : ℝ) else 0) =
      (-1) ^ (s + 1) * ((-1) ^ #Ξ * (if 3 ≤ #Ξ then 1 else 0) +
        (if Ξ ∈ M then 1 else 0)) := by
    intro Ξ hΞ
    have hΞΥ := mem_powerset.mp hΞ
    rw [ind_malBad hM (hΞΥ.trans hΥ), neg_one_pow_sub (card_le_card hΞΥ), hs]
    by_cases hm : Ξ ∈ M
    · have h2 : #Ξ = 2 := (hM Ξ hm).2
      simp [hm, h2]
    · simp only [hm, ↓reduceIte, add_zero]; ring
  rw [sum_congr rfl hsum, ← mul_sum, sum_add_distrib, sum_three Υ hs hs2]
  congr 1
  rw [sum_boole, mal]
  ring

/-- `max(s, C(s, 2))`, the bound of AGP on the coefficient of `s + 1` locations. -/
def cmax (s : ℕ) : ℕ := max s (s.choose 2)

/-- The bound on the coefficient of `Υ`: `1` on a malignant pair, `max(r − 1, C(r − 1, 2))` on
`r ≥ 3` locations, `0` otherwise. -/
def bnd (M : Finset (Finset Loc)) (Υ : Finset Loc) : ℝ :=
  if Υ ∈ M then 1 else if 3 ≤ #Υ then (cmax (#Υ - 1) : ℝ) else 0

omit [Fintype Loc] in
theorem abs_coeff_le (hM : ∀ P ∈ M, P ⊆ C ∧ #P = 2) {Υ : Finset Loc} (hΥ : Υ ⊆ C) :
    |coeff (fun Φ => if MalBad C M Φ then (1 : ℝ) else 0) Υ| ≤ bnd M Υ := by
  by_cases h3 : 3 ≤ #Υ
  · obtain ⟨s, hs⟩ : ∃ s, #Υ = s + 1 := ⟨#Υ - 1, by omega⟩
    have hs2 : 2 ≤ s := by omega
    have hnM : Υ ∉ M := fun h => by have := (hM Υ h).2; omega
    rw [coeff_eq hM hΥ hs hs2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    unfold bnd
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnM), ite_eq_left_iff.mpr (fun h => absurd h3 h),
      hs, Nat.add_sub_cancel]
    simp only [cmax]
    have hm := mal_le hM Υ
    rw [hs, Nat.choose_succ_succ, Nat.choose_one_right] at hm
    have hm' : (mal M Υ : ℝ) ≤ s + s.choose 2 := by exact_mod_cast hm
    push_cast
    rw [abs_le]
    constructor
    · have : (s.choose 2 : ℝ) ≤ max (s : ℝ) (s.choose 2) := le_max_right _ _
      have : (0 : ℝ) ≤ mal M Υ := Nat.cast_nonneg _
      linarith
    · have : (s : ℝ) ≤ max (s : ℝ) (s.choose 2) := le_max_left _ _
      linarith
  · -- at most two locations: only a malignant pair contributes
    unfold coeff
    have hsum : ∀ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) *
        (if MalBad C M Ξ then (1 : ℝ) else 0) =
        if Ξ ∈ M then (-1) ^ (#Υ - #Ξ) else 0 := by
      intro Ξ hΞ
      have hΞΥ := mem_powerset.mp hΞ
      have h3' : ¬ 3 ≤ #Ξ := fun h => h3 (h.trans (card_le_card hΞΥ))
      rw [ind_malBad hM (hΞΥ.trans hΥ)]
      simp [h3']
    rw [sum_congr rfl hsum, ← sum_filter]
    by_cases hm : Υ ∈ M
    · have h2 : #Υ = 2 := (hM Υ hm).2
      have hf : Υ.powerset.filter (· ∈ M) = {Υ} := by
        ext Ξ
        simp only [mem_filter, mem_powerset, mem_singleton]
        constructor
        · rintro ⟨hΞΥ, hΞ⟩
          exact eq_of_subset_of_card_le hΞΥ (by rw [(hM Ξ hΞ).2, h2])
        · rintro rfl; exact ⟨subset_rfl, hm⟩
      simp [hf, bnd, hm]
    · have hf : Υ.powerset.filter (· ∈ M) = ∅ := by
        refine filter_false_of_mem fun Ξ hΞ hΞM => ?_
        have hΞΥ := mem_powerset.mp hΞ
        have h2 := (hM Ξ hΞM).2
        have hle := card_le_card hΞΥ
        have : Ξ = Υ := eq_of_subset_of_card_le hΞΥ (by omega)
        exact hm (this ▸ hΞM)
      simp [hf, bnd, hm, h3]

/-! ### The rate of a bad Rec -/

/-- **The rate of AGP's Lemma 10** before the last estimate:
`B q² + ∑_{3 ≤ r ≤ A} C(A, r) max(r − 1, C(r − 1, 2)) q^r`. -/
noncomputable def rate (A B : ℕ) (q : ℝ) : ℝ :=
  B * q ^ 2 + ∑ k ∈ range (A + 1), (A.choose k : ℝ) * ((if 3 ≤ k then (cmax (k - 1) : ℝ) else 0) *
    q ^ k)

/-- **The indicator of a bad Rec** has an amplitude representation supported in the Rec of cost
`rate A B q` (AGP, the expansion before Lemma 10). -/
theorem hasRep_malBad {q : ℝ} (hq : 0 ≤ q) (hM : ∀ P ∈ M, P ⊆ C ∧ #P = 2) {A B : ℕ}
    (hB : #M ≤ B) (hA : #C ≤ A) :
    HasRep q C (fun Φ => if MalBad C M Φ then 1 else 0) (rate A B q) := by
  refine (hasRep_coeff C (malBad_local fun P hP => (hM P hP).1)).mono subset_rfl ?_
  have hb : ∀ Υ ∈ C.powerset, |coeff (fun Φ => if MalBad C M Φ then (1 : ℝ) else 0) Υ| *
      q ^ #Υ ≤ (if Υ ∈ M then q ^ 2 else 0) +
        (if 3 ≤ #Υ then (cmax (#Υ - 1) : ℝ) else 0) * q ^ #Υ := by
    intro Υ hΥ
    refine (mul_le_mul_of_nonneg_right (abs_coeff_le hM (mem_powerset.mp hΥ))
      (pow_nonneg hq _)).trans ?_
    unfold bnd
    by_cases hm : Υ ∈ M
    · have h2 := (hM Υ hm).2
      simp [hm, h2]
    · simp only [hm, ↓reduceIte, zero_add]
      split_ifs <;> simp
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib]
  unfold rate
  refine add_le_add ?_ ?_
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) 2)
    have : #(C.powerset.filter (· ∈ M)) ≤ #M :=
      card_le_card fun Υ hΥ => (mem_filter.mp hΥ).2
    exact_mod_cast this.trans hB
  · rw [sum_powerset_apply_card (fun k => (if 3 ≤ k then (cmax (k - 1) : ℝ) else 0) * q ^ k)]
    simp only [nsmul_eq_mul]
    have hnn : ∀ k, 0 ≤ (if 3 ≤ k then (cmax (k - 1) : ℝ) else 0) * q ^ k := fun k => by
      split_ifs <;> positivity
    calc ∑ k ∈ range (#C + 1), ((#C).choose k : ℝ) *
          ((if 3 ≤ k then (cmax (k - 1) : ℝ) else 0) * q ^ k)
        ≤ ∑ k ∈ range (#C + 1), (A.choose k : ℝ) *
          ((if 3 ≤ k then (cmax (k - 1) : ℝ) else 0) * q ^ k) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_choose k hA) (hnn k)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
          fun k _ _ => mul_nonneg (by positivity) (hnn k)

/-! ### Eq. (78) for nonoverlapping Recs -/

/-- **Eq. (78) of AGP for nonoverlapping Recs.** Let the Recs `C i`, `i ∈ I`, be pairwise
disjoint, each with at most `A` locations and with a family `M i` of at most `B` malignant pairs of
its locations. For every weight on fault paths that is locally bounded with the rate `q`, the sum
over the fault paths for which every Rec of `I` is bad has norm at most `rate A B q ^ |I|`. -/
theorem norm_sum_allBad_le {ι : Type*} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ} (hq : 0 ≤ q) {W : Finset Loc → E}
    (hW : IsLocallyBounded W fun _ => q) (I : Finset ι) (C : ι → Finset Loc)
    (M : ι → Finset (Finset Loc)) (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (C i) (C j))
    (hM : ∀ i ∈ I, ∀ P ∈ M i, P ⊆ C i ∧ #P = 2) {A B : ℕ} (hB : ∀ i ∈ I, #(M i) ≤ B)
    (hA : ∀ i ∈ I, #(C i) ≤ A) :
    ‖∑ Φ, (if ∀ i ∈ I, MalBad (C i) (M i) Φ then (1 : ℝ) else 0) • W Φ‖ ≤ rate A B q ^ #I := by
  classical
  have key : HasRep q (I.biUnion C)
      (fun Φ => if ∀ i ∈ I, MalBad (C i) (M i) Φ then (1 : ℝ) else 0) (rate A B q ^ #I) := by
    induction I using Finset.induction_on with
    | empty => simpa using (hasRep_one (Loc := Loc) (q := q))
    | insert a I haI ih =>
      have hI := ih (fun i hi j hj => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
        (fun i hi => hM i (mem_insert_of_mem hi)) (fun i hi => hB i (mem_insert_of_mem hi))
        (fun i hi => hA i (mem_insert_of_mem hi))
      have ha := hasRep_malBad hq (hM a (mem_insert_self a I)) (hB a (mem_insert_self a I))
        (hA a (mem_insert_self a I))
      have hD : Disjoint (C a) (I.biUnion C) := by
        rw [disjoint_biUnion_right]
        intro i hi
        exact hdisj a (mem_insert_self a I) i (mem_insert_of_mem hi) (fun h => haI (h ▸ hi))
      have hmul := ha.mul hI hD hq
      rw [biUnion_insert, card_insert_of_notMem haI, pow_succ, mul_comm (rate A B q ^ #I)]
      refine hmul.congr fun Φ => ?_
      simp only [forall_mem_insert]
      split_ifs <;> simp_all
  exact norm_sum_smul_le hW key

/-! ### The last estimate of eq. (79) -/

/-- `max(k − 1, C(k − 1, 2)) ≤ C(k, 3) + [k = 3]` for `k ≥ 3`. -/
theorem cmax_le {k : ℕ} (hk : 3 ≤ k) : cmax (k - 1) ≤ k.choose 3 + if k = 3 then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hc3 : (m + 3).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 := Nat.choose_succ_succ _ _
  have hc2 : (m + 2).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 := Nat.choose_succ_succ _ _
  rw [Nat.choose_one_right] at hc2
  rw [cmax, show m + 3 - 1 = m + 2 by omega]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · decide
  · have h : 0 < (m + 1).choose 2 := Nat.choose_pos (by omega)
    have : m + 3 ≠ 3 := by omega
    simp only [this, ↓reduceIte, add_zero]
    refine max_le (by rw [hc3, hc2]; omega) (by rw [hc3]; omega)

/-- **AGP's eq. (79)**: `rate A B q ≤ B q² + (K + 1) C(A, 3) q³` for every `K ≥ (1 + q)^(A − 3)`
(AGP take `K ≥ e^{(A − 3) q}`, which implies it). -/
theorem rate_le {A B : ℕ} {q K : ℝ} (hq : 0 ≤ q) (hK : (1 + q) ^ (A - 3) ≤ K) :
    rate A B q ≤ B * q ^ 2 + (K + 1) * A.choose 3 * q ^ 3 := by
  suffices hs : ∑ k ∈ range (A + 1), (A.choose k : ℝ) *
      ((if 3 ≤ k then (cmax (k - 1) : ℝ) else 0) * q ^ k) ≤ (K + 1) * A.choose 3 * q ^ 3 by
    unfold rate; linarith
  -- each term is at most `C(A, 3) C(A - 3, k - 3) q^k + [k = 3] C(A, 3) q³`
  have hterm : ∀ k ∈ range (A + 1), (A.choose k : ℝ) *
      ((if 3 ≤ k then (cmax (k - 1) : ℝ) else 0) * q ^ k) ≤
      (if 3 ≤ k then (A.choose 3 : ℝ) * ((A - 3).choose (k - 3) * q ^ (k - 3)) * q ^ 3 else 0) +
        (if k = 3 then (A.choose 3 : ℝ) * q ^ 3 else 0) := by
    intro k _
    by_cases hk : 3 ≤ k
    · have hc := cmax_le hk
      have hmul : A.choose k * k.choose 3 = A.choose 3 * (A - 3).choose (k - 3) :=
        Nat.choose_mul hk
      have hq3 : q ^ k = q ^ (k - 3) * q ^ 3 := by rw [← pow_add, Nat.sub_add_cancel hk]
      simp only [hk, ↓reduceIte]
      rw [hq3]
      have hc' : (cmax (k - 1) : ℝ) ≤ k.choose 3 + if k = 3 then 1 else 0 := by
        exact_mod_cast (show cmax (k - 1) ≤ k.choose 3 + (if k = 3 then 1 else 0) from hc)
      have hmul' : (A.choose k : ℝ) * k.choose 3 = A.choose 3 * (A - 3).choose (k - 3) := by
        exact_mod_cast hmul
      by_cases h3 : k = 3
      · subst h3
        have e2 : cmax (3 - 1) = 2 := by decide
        simp only [↓reduceIte, Nat.sub_self, Nat.choose_zero_right, pow_zero, e2] at hc' hmul' ⊢
        push_cast
        nlinarith [pow_nonneg hq 3, (Nat.cast_nonneg (A.choose 3) : (0 : ℝ) ≤ _)]
      · simp only [h3, ↓reduceIte, add_zero] at hc' ⊢
        have h0 : 0 ≤ q ^ (k - 3) * q ^ 3 := by positivity
        calc (A.choose k : ℝ) * ((cmax (k - 1) : ℝ) * (q ^ (k - 3) * q ^ 3))
            ≤ (A.choose k : ℝ) * ((k.choose 3 : ℝ) * (q ^ (k - 3) * q ^ 3)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' h0) (by positivity)
          _ = _ := by rw [← mul_assoc, hmul']; ring
    · simp [hk, show k ≠ 3 by omega]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_ite_eq' (range (A + 1)) 3]
  -- the binomial sum
  have hbin : ∑ k ∈ range (A + 1), (if 3 ≤ k then (A.choose 3 : ℝ) *
      ((A - 3).choose (k - 3) * q ^ (k - 3)) * q ^ 3 else 0) ≤ A.choose 3 * K * q ^ 3 := by
    rcases lt_or_ge A 3 with hA | hA
    · rw [sum_eq_zero fun k hk => by
        have : ¬ 3 ≤ k := by simp at hk; omega
        simp [this]]
      have : A.choose 3 = 0 := Nat.choose_eq_zero_of_lt hA
      simp [this]
    · rw [← sum_range_add_sum_Ico _ (show 3 ≤ A + 1 by omega),
        sum_eq_zero fun k hk => by
          have : ¬ 3 ≤ k := by simp at hk; omega
          simp [this], zero_add, sum_Ico_eq_sum_range]
      simp only [show ∀ j, 3 ≤ 3 + j from fun j => by omega, ↓reduceIte,
        show ∀ j, 3 + j - 3 = j from fun j => by omega]
      rw [← sum_mul, ← mul_sum, show A + 1 - 3 = A - 3 + 1 by omega]
      have hadd : ∑ j ∈ range (A - 3 + 1), ((A - 3).choose j : ℝ) * q ^ j = (1 + q) ^ (A - 3) := by
        rw [show (1 : ℝ) + q = q + 1 by ring, add_pow]
        exact sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
      rw [hadd]
      have : (0 : ℝ) ≤ A.choose 3 := Nat.cast_nonneg _
      nlinarith [pow_nonneg hq 3, mul_le_mul_of_nonneg_left hK this]
  have h3 : (if 3 ∈ range (A + 1) then (A.choose 3 : ℝ) * q ^ 3 else 0) ≤ A.choose 3 * q ^ 3 := by
    split_ifs
    · exact le_rfl
    · positivity
  nlinarith [hbin, h3]

end AGPLemma10
