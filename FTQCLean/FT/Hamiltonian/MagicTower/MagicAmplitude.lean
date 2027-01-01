/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.LevelReduction

/-!
# Amplitude representations with a rate at every location

`AmplitudeRep.HasRep` bounds `‖∑_Φ G Φ W_Φ‖` for fault-path operators `W` that are locally
bounded with one rate. In a tower with magic states the locations carry two rates: the first
rectangle on a qubit of the register inherits the faults of the encoder of this qubit and of the
raw magic state, which do not decrease with the level. This file states the same calculus for
rates `ρ : Loc → ℝ` that depend on the location: a function `G` of the fault paths has a
representation of cost `κ` when `G Φ = ∑_{Υ ⊆ Φ} a Υ` with `∑_Υ |a Υ| ∏_{l ∈ Υ} ρ l ≤ κ`.

## Main definitions

* `AmplitudeRep.HasRepW ρ C G κ`: a representation of `G` supported in `C` of cost at most `κ`
  at the rates `ρ`.

## Main statements

* `AmplitudeRep.norm_sum_smul_le_of_hasRepW`: `‖∑_Φ G Φ W_Φ‖ ≤ κ` for `W` locally bounded with
  the rates `ρ` (Lemma 15.6, eqs. (15.41)-(15.42), with a weight).
* `AmplitudeRep.HasRepW.add`, `sub`, `mul`, `prod`, `comap`, `HasRep.toW`: the calculus.
* `AmplitudeRep.hasRepW_one_sub_prod`: "at least one of several events on disjoint supports".
* `AmplitudeRep.hasRepW_two_le`: "at least two of several events on disjoint supports", of cost
  `C(N, 2) ε ^ 2 (1 + ε) ^ (N - 2)`; for `N = 15` this is the count of the malignant pairs of a
  round of distillation.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, Lemma 15.6 (p. 309) and the sums over fault paths in the proof of Lemma 15.7
(eqs. (15.59)-(15.104)).
-/

open Finset

namespace AmplitudeRep

variable {Loc : Type*} [Fintype Loc]

/-- A real function `G` of the fault paths has an *amplitude representation at the rates `ρ`*
supported in `C` of cost at most `κ`: `G Φ = ∑_{Υ ⊆ Φ} a Υ` for coefficients `a` vanishing
outside the subsets of `C`, with `∑_Υ |a Υ| ∏_{l ∈ Υ} ρ l ≤ κ`. -/
def HasRepW (ρ : Loc → ℝ) (C : Finset Loc) (G : Finset Loc → ℝ) (κ : ℝ) : Prop :=
  ∃ a : Finset Loc → ℝ, (∀ Υ, a Υ ≠ 0 → Υ ⊆ C) ∧ (∀ Φ, G Φ = ∑ Υ ∈ Φ.powerset, a Υ) ∧
    ∑ Υ, |a Υ| * ∏ l ∈ Υ, ρ l ≤ κ

section Basic

variable {ρ : Loc → ℝ} {C : Finset Loc} {G : Finset Loc → ℝ} {κ : ℝ}

/-- A representation stays one with a larger support and a larger cost. -/
theorem HasRepW.mono (h : HasRepW ρ C G κ) {C' : Finset Loc} (hC : C ⊆ C') {κ' : ℝ}
    (hκ : κ ≤ κ') : HasRepW ρ C' G κ' := by
  obtain ⟨a, ha, hG, hc⟩ := h
  exact ⟨a, fun Υ h => (ha Υ h).trans hC, hG, hc.trans hκ⟩

/-- A representation of a function is one of every function equal to it. -/
theorem HasRepW.congr (h : HasRepW ρ C G κ) {G' : Finset Loc → ℝ} (hG : ∀ Φ, G Φ = G' Φ) :
    HasRepW ρ C G' κ := by
  obtain ⟨a, ha, hG', hc⟩ := h
  exact ⟨a, ha, fun Φ => (hG Φ).symm.trans (hG' Φ), hc⟩

/-- The constant `1` has a representation of cost `1` with empty support. -/
theorem hasRepW_one : HasRepW (Loc := Loc) ρ ∅ (fun _ => 1) 1 := by
  classical
  refine ⟨fun Υ => if Υ = ∅ then 1 else 0, fun Υ h => ?_, fun Φ => ?_, ?_⟩
  · by_cases hΥ : Υ = ∅
    · rw [hΥ]
    · exact absurd (ite_eq_right_iff.mpr fun h' => absurd h' hΥ) h
  · simp
  · rw [sum_eq_single (∅ : Finset Loc) (fun Υ _ hΥ => by simp [hΥ]) (by simp)]
    simp

/-- The constant `0` has a representation of cost `0` with empty support. -/
theorem hasRepW_zero : HasRepW (Loc := Loc) ρ ∅ (fun _ => 0) 0 :=
  ⟨fun _ => 0, fun _ h => absurd rfl h, fun _ => by simp, by simp⟩

/-- The cost of a representation at nonnegative rates is nonnegative. -/
theorem HasRepW.cost_nonneg (hρ : ∀ l, 0 ≤ ρ l) (h : HasRepW ρ C G κ) : 0 ≤ κ := by
  obtain ⟨a, -, -, hc⟩ := h
  exact le_trans (sum_nonneg fun Υ _ => mul_nonneg (abs_nonneg _)
    (prod_nonneg fun l _ => hρ l)) hc

/-- The negative of a function has a representation of the same cost. -/
theorem HasRepW.neg (h : HasRepW ρ C G κ) : HasRepW ρ C (fun Φ => -G Φ) κ := by
  obtain ⟨a, ha, hG, hc⟩ := h
  refine ⟨fun Υ => -a Υ, fun Υ h => ha Υ (neg_ne_zero.mp h), fun Φ => by
    simp only; rw [hG, sum_neg_distrib], by simpa using hc⟩

/-- A representation at a uniform rate `q` is one at any rates between `0` and `q` on its
support. -/
theorem HasRep.toW {q : ℝ} (h : HasRep q C G κ) (hρ0 : ∀ l ∈ C, 0 ≤ ρ l)
    (hρ : ∀ l ∈ C, ρ l ≤ q) : HasRepW ρ C G κ := by
  obtain ⟨a, ha, hG, hc⟩ := h
  refine ⟨a, ha, hG, le_trans (sum_le_sum fun Υ _ => ?_) hc⟩
  by_cases h0 : a Υ = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hΥ := ha Υ h0
  calc ∏ l ∈ Υ, ρ l ≤ ∏ _l ∈ Υ, q :=
        prod_le_prod₀ (fun l hl => hρ0 l (hΥ hl)) fun l hl => hρ l (hΥ hl)
    _ = q ^ #Υ := prod_const q

end Basic

variable [DecidableEq Loc] {ρ : Loc → ℝ} {C D : Finset Loc} {G H : Finset Loc → ℝ} {κ κ' : ℝ}

/-- **The norm bound of a representation** (Lemma 15.6 with a weight): for fault-path operators
locally bounded with the rates `ρ`, the sum weighted by `G` has norm at most the cost. -/
theorem norm_sum_smul_le_of_hasRepW {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Finset Loc → E} (hW : IsLocallyBounded W ρ) (h : HasRepW ρ C G κ) :
    ‖∑ Φ, G Φ • W Φ‖ ≤ κ := by
  obtain ⟨a, -, hG, hκ⟩ := h
  have hsum : ∑ Φ, G Φ • W Φ = ∑ Υ, a Υ • ∑ Φ with Υ ⊆ Φ, W Φ := by
    simp_rw [hG, sum_smul, smul_sum]
    refine sum_comm' fun Φ Υ => ?_
    simp [mem_powerset]
  rw [hsum]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun Υ _ => ?_) hκ)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hW Υ) (abs_nonneg _)

/-- The indicator of a fault at the location `l` has a representation of cost `ρ l`. -/
theorem hasRepW_mem (ρ : Loc → ℝ) (l : Loc) :
    HasRepW ρ {l} (fun Φ => if l ∈ Φ then 1 else 0) (ρ l) := by
  refine ⟨fun Υ => if Υ = {l} then 1 else 0, fun Υ h => ?_, fun Φ => ?_, ?_⟩
  · by_cases hΥ : Υ = {l}
    · rw [hΥ]
    · exact absurd (ite_eq_right_iff.mpr fun h' => absurd h' hΥ) h
  · rw [sum_ite_eq']
    simp
  · rw [sum_eq_single ({l} : Finset Loc) (fun Υ _ hΥ => by simp [hΥ]) (by simp)]
    simp

/-- Representations add. -/
theorem HasRepW.add (h₁ : HasRepW ρ C G κ) (h₂ : HasRepW ρ D H κ') (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (C ∪ D) (fun Φ => G Φ + H Φ) (κ + κ') := by
  obtain ⟨a, ha, hG, hc⟩ := h₁
  obtain ⟨b, hb, hH, hc'⟩ := h₂
  refine ⟨fun Υ => a Υ + b Υ, fun Υ h => ?_, fun Φ => by
    simp only; rw [hG, hH, sum_add_distrib], ?_⟩
  · simp only at h
    by_cases haΥ : a Υ = 0
    · rw [haΥ, zero_add] at h
      exact (hb Υ h).trans subset_union_right
    · exact (ha Υ haΥ).trans subset_union_left
  · calc ∑ Υ, |a Υ + b Υ| * ∏ l ∈ Υ, ρ l
          ≤ ∑ Υ, (|a Υ| * ∏ l ∈ Υ, ρ l + |b Υ| * ∏ l ∈ Υ, ρ l) :=
          sum_le_sum fun Υ _ => by
            rw [← add_mul]
            exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (prod_nonneg fun l _ => hρ l)
      _ ≤ κ + κ' := by rw [sum_add_distrib]; exact add_le_add hc hc'

/-- Representations subtract, with the sum of the costs. -/
theorem HasRepW.sub (h₁ : HasRepW ρ C G κ) (h₂ : HasRepW ρ D H κ') (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (C ∪ D) (fun Φ => G Φ - H Φ) (κ + κ') :=
  (h₁.add h₂.neg hρ).congr fun _ => (sub_eq_add_neg _ _).symm

/-- **Representations on disjoint supports multiply**, with the product of the costs. -/
theorem HasRepW.mul (h₁ : HasRepW ρ C G κ) (h₂ : HasRepW ρ D H κ') (hCD : Disjoint C D)
    (hρ : ∀ l, 0 ≤ ρ l) : HasRepW ρ (C ∪ D) (fun Φ => G Φ * H Φ) (κ * κ') := by
  obtain ⟨a, ha, hG, hc⟩ := h₁
  obtain ⟨b, hb, hH, hc'⟩ := h₂
  have hsa : ∀ Φ : Finset Loc, ∑ Υ ∈ (Φ ∩ C).powerset, a Υ = ∑ Υ ∈ Φ.powerset, a Υ := by
    intro Φ
    refine sum_subset (powerset_mono.mpr inter_subset_left) fun Υ hΥ hΥ' => ?_
    by_contra hne
    exact hΥ' (mem_powerset.mpr (subset_inter (mem_powerset.mp hΥ) (ha Υ hne)))
  have hsb : ∀ Φ : Finset Loc, ∑ Υ ∈ (Φ \ C).powerset, b Υ = ∑ Υ ∈ Φ.powerset, b Υ := by
    intro Φ
    refine sum_subset (powerset_mono.mpr sdiff_subset) fun Υ hΥ hΥ' => ?_
    by_contra hne
    refine hΥ' (mem_powerset.mpr fun x hx => mem_sdiff.mpr ⟨mem_powerset.mp hΥ hx, fun hxC => ?_⟩)
    exact disjoint_left.mp hCD hxC (hb Υ hne hx)
  have hsplit : ∀ Υ₁ Υ₂ : Finset Loc, Υ₁ ⊆ C → Disjoint Υ₂ C →
      (Υ₁ ∪ Υ₂) ∩ C = Υ₁ ∧ (Υ₁ ∪ Υ₂) \ C = Υ₂ := fun Υ₁ Υ₂ h1 h2 =>
    ⟨by rw [union_inter_distrib_right, inter_eq_left.mpr h1, disjoint_iff_inter_eq_empty.mp h2,
        union_empty],
      by rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h1, empty_union,
        sdiff_eq_self_of_disjoint h2]⟩
  have hw : ∀ Υ : Finset Loc, 0 ≤ ∏ l ∈ Υ, ρ l := fun Υ => prod_nonneg fun l _ => hρ l
  refine ⟨fun Υ => a (Υ ∩ C) * b (Υ \ C), fun Υ h => ?_, fun Φ => ?_, ?_⟩
  · have hb' := hb _ (right_ne_zero_of_mul h)
    intro x hx
    by_cases hxC : x ∈ C
    · exact mem_union_left _ hxC
    · exact mem_union_right _ (hb' (mem_sdiff.mpr ⟨hx, hxC⟩))
  · simp only
    rw [hG, hH, ← hsa, ← hsb, sum_mul_sum, sum_powerset_eq_sum_inter_sdiff Φ C]
    refine sum_congr rfl fun Υ₁ hΥ₁ => sum_congr rfl fun Υ₂ hΥ₂ => ?_
    have h1 : Υ₁ ⊆ C := (mem_powerset.mp hΥ₁).trans inter_subset_right
    have h2 : Disjoint Υ₂ C := disjoint_of_subset_left (mem_powerset.mp hΥ₂) sdiff_disjoint
    rw [(hsplit Υ₁ Υ₂ h1 h2).1, (hsplit Υ₁ Υ₂ h1 h2).2]
  · have hA : 0 ≤ ∑ Υ, |a Υ| * ∏ l ∈ Υ, ρ l :=
      sum_nonneg fun Υ _ => mul_nonneg (abs_nonneg _) (hw Υ)
    have hB : 0 ≤ ∑ Υ, |b Υ| * ∏ l ∈ Υ, ρ l :=
      sum_nonneg fun Υ _ => mul_nonneg (abs_nonneg _) (hw Υ)
    calc ∑ Υ, |a (Υ ∩ C) * b (Υ \ C)| * ∏ l ∈ Υ, ρ l
        = ∑ Υ ∈ (univ : Finset Loc).powerset, |a (Υ ∩ C) * b (Υ \ C)| * ∏ l ∈ Υ, ρ l := by
          rw [powerset_univ]
      _ = ∑ Υ₁ ∈ (univ ∩ C).powerset, ∑ Υ₂ ∈ (univ \ C).powerset,
            (|a Υ₁| * ∏ l ∈ Υ₁, ρ l) * (|b Υ₂| * ∏ l ∈ Υ₂, ρ l) := by
          rw [sum_powerset_eq_sum_inter_sdiff univ C]
          refine sum_congr rfl fun Υ₁ hΥ₁ => sum_congr rfl fun Υ₂ hΥ₂ => ?_
          have h1 : Υ₁ ⊆ C := (mem_powerset.mp hΥ₁).trans inter_subset_right
          have h2 : Disjoint Υ₂ C := disjoint_of_subset_left (mem_powerset.mp hΥ₂) sdiff_disjoint
          rw [(hsplit Υ₁ Υ₂ h1 h2).1, (hsplit Υ₁ Υ₂ h1 h2).2, abs_mul,
            prod_union (disjoint_of_subset_left h1 h2.symm)]
          ring
      _ = (∑ Υ₁ ∈ (univ ∩ C).powerset, |a Υ₁| * ∏ l ∈ Υ₁, ρ l) *
            ∑ Υ₂ ∈ (univ \ C).powerset, |b Υ₂| * ∏ l ∈ Υ₂, ρ l := by rw [sum_mul_sum]
      _ ≤ (∑ Υ, |a Υ| * ∏ l ∈ Υ, ρ l) * ∑ Υ, |b Υ| * ∏ l ∈ Υ, ρ l := by
          refine mul_le_mul (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Υ _ _ =>
            mul_nonneg (abs_nonneg _) (hw Υ))
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Υ _ _ =>
            mul_nonneg (abs_nonneg _) (hw Υ))
            (sum_nonneg fun Υ _ => mul_nonneg (abs_nonneg _) (hw Υ)) hA
      _ ≤ κ * κ' := mul_le_mul hc hc' hB (hA.trans hc)

omit [Fintype Loc] in
/-- For supports pairwise disjoint on `insert i s` with `i ∉ s`, the support of `i` is disjoint
from the union of the supports of `s`. -/
theorem disjoint_biUnion_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    {Cs : ι → Finset Loc} (hd : ((insert i s : Finset ι) : Set ι).PairwiseDisjoint Cs)
    (hi : i ∉ s) : Disjoint (Cs i) (s.biUnion Cs) := by
  rw [disjoint_biUnion_right]
  intro j hj
  refine hd (by simp) (by simp [hj]) ?_
  rintro rfl
  exact hi hj

/-- **A finite product of representations on pairwise disjoint supports.** -/
theorem HasRepW.prod {ι : Type*} (s : Finset ι) {Cs : ι → Finset Loc}
    {Gs : ι → Finset Loc → ℝ} {κs : ι → ℝ} (h : ∀ i ∈ s, HasRepW ρ (Cs i) (Gs i) (κs i))
    (hd : (s : Set ι).PairwiseDisjoint Cs) (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (s.biUnion Cs) (fun Φ => ∏ i ∈ s, Gs i Φ) (∏ i ∈ s, κs i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasRepW_one (ρ := ρ))
  | insert i s hi ih =>
    have ih' := ih (fun j hj => h j (mem_insert_of_mem hj))
      (hd.subset (by simp [Set.subset_insert]))
    have hdis := disjoint_biUnion_insert hd hi
    refine ((h i (mem_insert_self i s)).mul ih' hdis hρ).congr (fun Φ => ?_) |>.mono
      (by rw [biUnion_insert]) (by rw [prod_insert hi])
    rw [prod_insert hi]

omit [DecidableEq Loc] in
/-- **Transport of a representation along an injection of the locations**: a function of the
fault paths of `Loc'` read on the preimage of a fault path of `Loc`. -/
theorem HasRepW.comap {Loc' : Type*} [Fintype Loc'] (f : Loc' ↪ Loc)
    {C' : Finset Loc'} {G' : Finset Loc' → ℝ} (h : HasRepW (fun l' => ρ (f l')) C' G' κ) :
    HasRepW ρ (C'.map f) (fun Φ => G' (Φ.preimage f f.injective.injOn)) κ := by
  classical
  obtain ⟨a, ha, hG, hc⟩ := h
  refine ⟨fun Υ => ∑ Υ' with Υ'.map f = Υ, a Υ', fun Υ hne => ?_, fun Φ => ?_, ?_⟩
  · obtain ⟨Υ', hΥ', hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
    rw [← (mem_filter.mp hΥ').2]
    exact map_subset_map.mpr (ha _ hne')
  · have hfil : ({Υ' | Υ'.map f ∈ Φ.powerset} : Finset (Finset Loc')) =
        (Φ.preimage f f.injective.injOn).powerset := by
      ext Υ'
      simp [map_subset_iff_subset_preimage]
    simp only
    rw [hG, sum_fiberwise_eq_sum_filter, hfil]
  · calc ∑ Υ, |∑ Υ' with Υ'.map f = Υ, a Υ'| * ∏ l ∈ Υ, ρ l
        = ∑ Υ, ∑ Υ' with Υ'.map f = Υ, |a Υ'| * ∏ l ∈ Υ'.map f, ρ l := by
          refine sum_congr rfl fun Υ _ => ?_
          by_cases hex : ∃ Υ' : Finset Loc', Υ'.map f = Υ
          · obtain ⟨Υ', rfl⟩ := hex
            have hone : ({Ξ | Ξ.map f = Υ'.map f} : Finset (Finset Loc')) = {Υ'} := by
              ext Ξ
              simp
            rw [hone, sum_singleton, sum_singleton]
          · have hzero : ({Ξ | Ξ.map f = Υ} : Finset (Finset Loc')) = ∅ :=
              filter_false_of_mem fun Ξ _ hΞ => hex ⟨Ξ, hΞ⟩
            rw [hzero, sum_empty, sum_empty, abs_zero, zero_mul]
      _ = ∑ Υ', |a Υ'| * ∏ l' ∈ Υ', ρ (f l') := by
          rw [sum_fiberwise]
          simp_rw [prod_map]
      _ ≤ κ := hc

/-- **At least one of several events on disjoint supports**: for functions `Gs i` with
representations of costs `κs i` on pairwise disjoint supports, `1 - ∏ (1 - Gs i)` has a
representation of cost `∏ (1 + κs i) - 1`. -/
theorem hasRepW_one_sub_prod {ι : Type*} (s : Finset ι) {Cs : ι → Finset Loc}
    {Gs : ι → Finset Loc → ℝ} {κs : ι → ℝ} (h : ∀ i ∈ s, HasRepW ρ (Cs i) (Gs i) (κs i))
    (hd : (s : Set ι).PairwiseDisjoint Cs) (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (s.biUnion Cs) (fun Φ => 1 - ∏ i ∈ s, (1 - Gs i Φ)) (∏ i ∈ s, (1 + κs i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (hasRepW_zero.congr fun Φ => by simp).mono (by simp) (by simp)
  | insert i s hi ih =>
    have ih' := ih (fun j hj => h j (mem_insert_of_mem hj))
      (hd.subset (by simp [Set.subset_insert]))
    have hP := (hasRepW_one.sub ih' hρ).mono (empty_union _).subset le_rfl
    have hM := (h i (mem_insert_self i s)).mul hP (disjoint_biUnion_insert hd hi) hρ
    refine ((ih'.add hM hρ).congr fun Φ => ?_).mono ?_ (le_of_eq ?_)
    · rw [prod_insert hi]
      ring
    · rw [biUnion_insert]
      exact union_subset subset_union_right subset_rfl
    · rw [prod_insert hi]
      ring

omit [Fintype Loc] [DecidableEq Loc] in
/-- Adding an index outside `s` raises the number of indices with value `1` by the indicator of
the value `1` at the new index. -/
theorem card_filter_insert_eq_one {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (Gs : ι → Finset Loc → ℝ) (Φ : Finset Loc) :
    #{j ∈ insert i s | Gs j Φ = 1} = #{j ∈ s | Gs j Φ = 1} + if Gs i Φ = 1 then 1 else 0 := by
  rw [filter_insert]
  split_ifs with hg
  · rw [card_insert_of_notMem fun h => hi (mem_filter.mp h).1]
  · rw [add_zero]

omit [Fintype Loc] [DecidableEq Loc] in
/-- For functions with values in `{0, 1}`, `∏ (1 - Gs i)` is the indicator that none of them
is `1`. -/
theorem prod_one_sub_eq_ite {ι : Type*} (s : Finset ι) {Gs : ι → Finset Loc → ℝ}
    (hval : ∀ i ∈ s, ∀ Φ, Gs i Φ = 0 ∨ Gs i Φ = 1) (Φ : Finset Loc) :
    ∏ i ∈ s, (1 - Gs i Φ) = if #{i ∈ s | Gs i Φ = 1} = 0 then 1 else 0 := by
  split_ifs with h0
  · refine prod_eq_one fun i hi => ?_
    have hne : ¬Gs i Φ = 1 := filter_eq_empty_iff.mp (card_eq_zero.mp h0) hi
    rcases hval i hi Φ with h | h
    · rw [h, sub_zero]
    · exact absurd h hne
  · obtain ⟨i, hi⟩ := card_ne_zero.mp h0
    rw [mem_filter] at hi
    exact prod_eq_zero hi.1 (by rw [hi.2, sub_self])

/-- The indicators that at least two, and that exactly one, of several `{0, 1}`-valued
functions on disjoint supports are `1` have representations of costs
`C(N, 2) ε ^ 2 (1 + ε) ^ (N - 2)` and `N ε (1 + ε) ^ (N - 1)`. -/
theorem hasRepW_two_le_and_eq_one {ι : Type*} (s : Finset ι) {Cs : ι → Finset Loc}
    {Gs : ι → Finset Loc → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i ∈ s, HasRepW ρ (Cs i) (Gs i) ε)
    (hval : ∀ i ∈ s, ∀ Φ, Gs i Φ = 0 ∨ Gs i Φ = 1) (hd : (s : Set ι).PairwiseDisjoint Cs)
    (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (s.biUnion Cs) (fun Φ => if 2 ≤ #{i ∈ s | Gs i Φ = 1} then 1 else 0)
      ((#s).choose 2 * ε ^ 2 * (1 + ε) ^ (#s - 2)) ∧
    HasRepW ρ (s.biUnion Cs) (fun Φ => if #{i ∈ s | Gs i Φ = 1} = 1 then 1 else 0)
      (#s * ε * (1 + ε) ^ (#s - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨(hasRepW_zero.congr fun Φ => by simp).mono (by simp) (by simp),
      (hasRepW_zero.congr fun Φ => by simp).mono (by simp) (by simp)⟩
  | insert i s hi ih =>
    obtain ⟨hB, hO⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
      (fun j hj => hval j (mem_insert_of_mem hj)) (hd.subset (by simp [Set.subset_insert]))
    have hhi := h i (mem_insert_self i s)
    have hdis := disjoint_biUnion_insert hd hi
    have hZ : HasRepW ρ (s.biUnion Cs) (fun Φ => ∏ j ∈ s, (1 - Gs j Φ)) (∏ _j ∈ s, (1 + ε)) :=
      HasRepW.prod s (fun j hj => ((hasRepW_one.sub (h j (mem_insert_of_mem hj)) hρ).mono
        (empty_union _).subset le_rfl)) (hd.subset (by simp [Set.subset_insert])) hρ
    have hsupp : ∀ A B : Finset Loc, A ⊆ Cs i ∪ s.biUnion Cs → B ⊆ Cs i ∪ s.biUnion Cs →
        A ∪ B ⊆ (insert i s).biUnion Cs := fun A B hA hB => by
      rw [biUnion_insert]
      exact union_subset hA hB
    have hval' := hval i (mem_insert_self i s)
    rw [card_insert_of_notMem hi]
    constructor
    · refine ((hB.add (hhi.mul hO hdis hρ) hρ).congr fun Φ => ?_).mono
        (hsupp _ _ subset_union_right subset_rfl) ?_
      · rw [card_filter_insert_eq_one hi]
        generalize #{j ∈ s | Gs j Φ = 1} = c
        rcases hval' Φ with hg | hg
        · simp [hg]
        · simp only [hg]
          norm_num
          split_ifs <;> first | (exfalso; omega) | norm_num
      · have hpow : (1 + ε) ^ (#s - 2) ≤ (1 + ε) ^ (#s - 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        rw [Nat.choose_succ_succ', Nat.choose_one_right, show #s + 1 - 2 = #s - 1 by omega]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hpow
          (mul_nonneg (Nat.cast_nonneg ((#s).choose 2) : (0 : ℝ) ≤ _) (sq_nonneg ε))]
    · refine ((((hO.sub (hhi.mul hO hdis hρ) hρ)).add (hhi.mul hZ hdis hρ) hρ).congr
        fun Φ => ?_).mono (hsupp _ _ (hsupp _ _ subset_union_right subset_rfl |>.trans ?_)
        subset_rfl) (le_of_eq ?_)
      · rw [card_filter_insert_eq_one hi, prod_one_sub_eq_ite s
          (fun j hj => hval j (mem_insert_of_mem hj))]
        generalize #{j ∈ s | Gs j Φ = 1} = c
        rcases hval' Φ with hg | hg <;> simp [hg]
      · rw [biUnion_insert]
      · rw [prod_const, Nat.add_sub_cancel]
        rcases Nat.eq_zero_or_pos #s with h0 | h0
        · simp [h0]
        · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
          rw [hn]
          simp only [Nat.zero_add, Nat.add_sub_cancel]
          push_cast
          ring

/-- **At least two of several events on disjoint supports**: for functions `Gs i` with values
in `{0, 1}` and representations of cost `ε` on pairwise disjoint supports, the indicator that
at least two of them are `1` has a representation of cost `C(N, 2) ε ^ 2 (1 + ε) ^ (N - 2)`,
`N` the number of functions. -/
theorem hasRepW_two_le {ι : Type*} (s : Finset ι) {Cs : ι → Finset Loc}
    {Gs : ι → Finset Loc → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i ∈ s, HasRepW ρ (Cs i) (Gs i) ε)
    (hval : ∀ i ∈ s, ∀ Φ, Gs i Φ = 0 ∨ Gs i Φ = 1) (hd : (s : Set ι).PairwiseDisjoint Cs)
    (hρ : ∀ l, 0 ≤ ρ l) :
    HasRepW ρ (s.biUnion Cs) (fun Φ => if 2 ≤ #{i ∈ s | Gs i Φ = 1} then 1 else 0)
      ((#s).choose 2 * ε ^ 2 * (1 + ε) ^ (#s - 2)) :=
  (hasRepW_two_le_and_eq_one s hε h hval hd hρ).1

end AmplitudeRep
