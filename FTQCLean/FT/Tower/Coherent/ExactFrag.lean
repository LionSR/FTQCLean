/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.TruncatedFrag

/-!
# Exact leading coefficients in Lemma 15.7 with fragile locations

`FTQCLean.FT.Tower.Coherent.TruncatedFrag` proves the location-dependent fragile-site
representation `DagExRec.Wiring.hasRepW_subset_badFrag` with the factor `4` per fault in every
exRec pair (from bounding `|a Υ| ≤ 2 ^ |Υ|` and fixing `K = 2` in the exploration `W.explW_le`),
which inflates the quadratic coefficient on an exRec of size `A` by a factor of `32` (`4² · 2`).

Using exact Möbius cardinality counts (`AmplitudeRep.hasRepW_of_pivot_card`) and reusing the
general `K ≥ 1` weighted exploration `DagExRec.Wiring.explW_le` directly yields the exact
leading-coefficient bound `DagExRec.Wiring.hasRepW_subset_badFrag_exact`: every fault inside a
bad exRec of `T` pays `K ρ` (with `K` arbitrarily close to `1` near threshold), every singleton
fragile gadget fault pays `ρ` with no factor of `K` (since gadget sites have no active output
links), and every exRec outside `T` requires only `∏_{x ∈ exRec} (1 + 2 K ρ x) ≤ K`.

## Main definitions

* `DagExRec.Wiring.FragOrTwo`: the local witness condition at `j` (either a fragile gadget site or
  at least two sites).
* `DagExRec.Wiring.fragExactWt`: the exact Möbius weight at a root of `T`.
* `DagExRec.Wiring.fragRateExact`: the exact-coefficient rate of a location with fragile sites.

## Main statements

* `AmplitudeRep.hasRepW_of_pivot_card`: weighted Möbius representation from exact subset counts.
* `DagExRec.Wiring.hasRepW_subset_badFrag_exact`: exact-coefficient representation of
  "every location of `T` is bad or has a faulty fragile location".

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, Claim 15.8, eqs. (15.59)-(15.96)), with Procedure 14.1 and Sections
13.2, 13.5.
-/

open Finset

/-! ### Weighted Möbius representation from exact subset counts -/

namespace AmplitudeRep

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Weighted `hasRep_of_pivot_card`**: the Möbius coefficient at `Υ` is bounded by the number of
subsets of `Υ` where `G` does not vanish, weighted by `∏ x ∈ Υ, ρ x`. -/
theorem hasRepW_of_pivot_card {ρ : α → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (G : Finset α → ℝ)
    (hG : ∀ Φ, |G Φ| ≤ 1) (U : Finset α → Prop) [DecidablePred U]
    (hU : ∀ Υ, ¬U Υ → (∀ Ξ ⊆ Υ, G Ξ = 0) ∨ ∃ x ∈ Υ, ∀ Ξ ⊆ Υ.erase x, G (insert x Ξ) = G Ξ)
    (w : Finset α → ℝ)
    (hw : ∀ Υ, U Υ → (#(Υ.powerset.filter fun Ξ => G Ξ ≠ 0) : ℝ) * ∏ x ∈ Υ, ρ x ≤ w Υ) :
    HasRepW ρ univ G (∑ Υ with U Υ, w Υ) := by
  set a : Finset α → ℝ := fun Υ => ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ with ha
  refine ⟨a, fun Υ _ => subset_univ _, fun Φ => (sum_powerset_moebius G Φ).symm, ?_⟩
  have hzero : ∀ Υ, ¬U Υ → a Υ = 0 := by
    intro Υ hΥ
    rcases hU Υ hΥ with h | ⟨x, hx, h⟩
    · exact sum_eq_zero fun Ξ hΞ => by rw [h Ξ (mem_powerset.mp hΞ), mul_zero]
    · obtain ⟨s, hxs, rfl⟩ : ∃ s, x ∉ s ∧ Υ = insert x s :=
        ⟨Υ.erase x, notMem_erase x Υ, (insert_erase hx).symm⟩
      rw [erase_insert hxs] at h
      simp only [ha]
      rw [sum_powerset_insert hxs, ← sum_add_distrib]
      refine sum_eq_zero fun Ξ hΞ => ?_
      have hΞ' := mem_powerset.mp hΞ
      have hxΞ : x ∉ Ξ := fun h' => hxs (hΞ' h')
      have hle : #Ξ ≤ #s := card_le_card hΞ'
      rw [h Ξ hΞ', card_insert_of_notMem hxΞ, card_insert_of_notMem hxs,
        show #s + 1 - #Ξ = (#s + 1 - (#Ξ + 1)) + 1 by omega, pow_succ]
      ring
  have habs : ∀ Υ, |a Υ| ≤ #(Υ.powerset.filter fun Ξ => G Ξ ≠ 0) := by
    intro Υ
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun Ξ _ => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    split_ifs with h
    · simpa using hG Ξ
    · push Not at h; simp [h]
  calc ∑ Υ, |a Υ| * ∏ x ∈ Υ, ρ x = ∑ Υ with U Υ, |a Υ| * ∏ x ∈ Υ, ρ x := by
        rw [sum_filter]
        refine sum_congr rfl fun Υ _ => ?_
        split_ifs with h
        · rfl
        · rw [hzero Υ h, abs_zero, zero_mul]
    _ ≤ ∑ Υ with U Υ, w Υ := sum_le_sum fun Υ hΥ =>
        (mul_le_mul_of_nonneg_right (habs Υ) (prod_nonneg fun x _ => hρ x)).trans
          (hw Υ (mem_filter.mp hΥ).2)

end AmplitudeRep

/-! ### Exact-coefficient fragile-site rate and representation -/

namespace DagExRec.Wiring

section ExactFrag

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} (frag : ∀ j, Finset (Lg j))

/-- Local witness predicate at location `j`: `Z` contains a fragile gadget site of `j` or has at
least two sites. -/
def FragOrTwo (j : Loc) (Z : Finset (Site Lk Le Lg)) : Prop :=
  (∃ b ∈ frag j, (Site.gad j b : Site Lk Le Lg) ∈ Z) ∨ 2 ≤ #Z

open Classical in
/-- Exact Möbius cardinality weight at a root `j ∈ T`. -/
noncomputable def fragExactWt (ρ : Site Lk Le Lg → ℝ) (j : Loc)
    (Y : Finset (Site Lk Le Lg)) : ℝ :=
  (#(Y.powerset.filter (FragOrTwo frag j)) : ℝ) * ∏ x ∈ Y, ρ x

theorem fragExactWt_nonneg {ρ : Site Lk Le Lg → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (j : Loc)
    (Y : Finset (Site Lk Le Lg)) : 0 ≤ fragExactWt frag ρ j Y :=
  mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun x _ => hρ x)

variable {W : Wiring Loc Lk} [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le]
  [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]

variable (W) in
/-- **The exact-coefficient rate of a location with fragile gadget locations**:
singleton fragile sites pay `ρ` (zero active output links), fragile singletons extended by at least
one other fault pay `K ρ (∏_{E \ {gad j b}} (1 + K ρ) - 1)`, and pairs/higher subsets pay
`(∑_{Z ⊆ E, |Z| ≥ 2} ∏_{x ∈ Z} K ρ x) · ∏_{x ∈ E} (1 + K ρ x)`. -/
noncomputable def fragRateExact (ρ : Site Lk Le Lg → ℝ) (K : ℝ) (j : Loc) : ℝ :=
  ∑ b ∈ frag j, ρ (Site.gad j b) +
    ((∑ b ∈ frag j, K * ρ (Site.gad j b) *
        (∏ x ∈ (W.exRec (Le := Le) (Lg := Lg) j fun _ => false).erase (Site.gad j b),
          (1 + K * ρ x) - 1)) +
      (∑ Z ∈ (W.exRec (Le := Le) (Lg := Lg) j fun _ => false).powerset with 2 ≤ #Z,
        ∏ x ∈ Z, (K * ρ x)) *
        ∏ x ∈ W.exRec (Le := Le) (Lg := Lg) j fun _ => false, (1 + K * ρ x))

theorem fragRateExact_nonneg {ρ : Site Lk Le Lg → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {K : ℝ} (hK : 0 ≤ K)
    (j : Loc) : 0 ≤ W.fragRateExact frag ρ K j := by
  have hKρ : ∀ x, 0 ≤ K * ρ x := fun x => mul_nonneg hK (hρ x)
  refine add_nonneg (sum_nonneg fun _ _ => hρ _) (add_nonneg ?_ ?_)
  · refine sum_nonneg fun b _ => mul_nonneg (hKρ _) (sub_nonneg.2 ?_)
    exact one_le_prod₀ fun x _ => le_add_of_nonneg_right (hKρ x)
  · exact mul_nonneg (sum_nonneg fun _ _ => prod_nonneg fun x _ => hKρ x)
      (prod_nonneg fun x _ => by linarith [hKρ x])

/-- Weighted sum over all supersets `Y ⊆ E` containing `Z`: equals
`(∏ x ∈ Z, a x) * ∏ x ∈ E \ Z, (1 + a x)`. -/
private theorem sum_powerset_supset_prod {α : Type*} [DecidableEq α] (E Z : Finset α)
    (hZ : Z ⊆ E) (a : α → ℝ) :
    ∑ Y ∈ E.powerset with Z ⊆ Y, ∏ x ∈ Y, a x =
      (∏ x ∈ Z, a x) * ∏ x ∈ E \ Z, (1 + a x) := by
  have hbij : ∑ Y ∈ E.powerset with Z ⊆ Y, ∏ x ∈ Y, a x =
      ∑ W ∈ (E \ Z).powerset, ∏ x ∈ Z ∪ W, a x := by
    refine sum_bij (fun Y _ => Y \ Z) (fun Y hY => ?_) (fun Y₁ hY₁ Y₂ hY₂ h => ?_)
      (fun W hW => ?_) (fun Y hY => ?_)
    · rw [mem_powerset]
      exact sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hY).1) subset_rfl
    · have h1 := (mem_filter.1 hY₁).2
      have h2 := (mem_filter.1 hY₂).2
      rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, h]
    · refine ⟨Z ∪ W, mem_filter.2 ⟨mem_powerset.2 (union_subset hZ
        ((mem_powerset.1 hW).trans sdiff_subset)), subset_union_left⟩, ?_⟩
      exact union_sdiff_cancel_left (disjoint_of_subset_right (mem_powerset.1 hW)
        sdiff_disjoint.symm)
    · rw [union_sdiff_of_subset (mem_filter.1 hY).2]
  rw [hbij, prod_one_add, mul_sum]
  refine sum_congr rfl fun W hW => ?_
  exact prod_union (disjoint_of_subset_right (mem_powerset.1 hW) sdiff_disjoint.symm)

/-- Weighted sum over strict supersets `Y ⊆ E` with `Z ⊆ Y` and `2 ≤ #Y` when `Z = {z}`. -/
private theorem sum_powerset_supset_singleton_card_ge_two {α : Type*} [DecidableEq α]
    (E : Finset α) {z : α} (hz : z ∈ E) (a : α → ℝ) :
    ∑ Y ∈ E.powerset with {z} ⊆ Y ∧ 2 ≤ #Y, ∏ x ∈ Y, a x =
      a z * (∏ x ∈ E.erase z, (1 + a x) - 1) := by
  have hsplit : ∑ Y ∈ E.powerset with {z} ⊆ Y, ∏ x ∈ Y, a x =
      (∑ Y ∈ E.powerset with {z} ⊆ Y ∧ 2 ≤ #Y, ∏ x ∈ Y, a x) + a z := by
    have hmem : ({z} : Finset α) ∈ E.powerset.filter ({z} ⊆ ·) :=
      mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hz), subset_rfl⟩
    rw [← add_sum_erase _ _ hmem, add_comm, prod_singleton]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext Y
    simp only [mem_erase, mem_filter, mem_powerset]
    constructor
    · rintro ⟨hne, hYE, hzY⟩
      refine ⟨hYE, hzY, ?_⟩
      by_contra hlt
      have hcard : #Y ≤ 1 := by omega
      have h1 : 1 ≤ #Y := by simpa using card_le_card hzY
      have heq : Y = {z} := (Finset.eq_of_subset_of_card_le hzY (by simp; omega)).symm
      exact hne heq
    · rintro ⟨hYE, hzY, h2⟩
      refine ⟨fun h => by rw [h] at h2; simp at h2, hYE, hzY⟩
  have hfull := sum_powerset_supset_prod E {z} (singleton_subset_iff.2 hz) a
  rw [prod_singleton, sdiff_singleton_eq_erase] at hfull
  linarith

/-- Root-sum bound for `fragExactWt` at a location `v ∈ T`. -/
private theorem sum_fragExactWt_le {T : Finset Loc} {ρ : Site Lk Le Lg → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    {K : ℝ} (hK : 1 ≤ K) (v : Loc) :
    ∑ Y ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset,
        K ^ #(W.outAct T v Y) * fragExactWt frag ρ v Y ≤
      W.fragRateExact frag ρ K v := by
  classical
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKρ : ∀ x, 0 ≤ K * ρ x := fun x => mul_nonneg hK0 (hρ x)
  set C := W.trR (Le := Le) (Lg := Lg) T v
  set E := W.exRec (Le := Le) (Lg := Lg) v fun _ => false
  have hCE : C ⊆ E := trR_subset_full T v
  rw [← sum_filter_add_sum_filter_not C.powerset (2 ≤ #·), add_comm]
  refine add_le_add ?_ ?_
  · -- Part 1: `#Y ≤ 1` (only singleton fragile gadget sites contribute, with `outAct = ∅`)
    have h1 : ∀ Y ∈ C.powerset.filter (fun Y => ¬2 ≤ #Y),
        K ^ #(W.outAct T v Y) * fragExactWt frag ρ v Y ≤
          ∑ b ∈ frag v, if Y = {Site.gad v b} then ρ (Site.gad v b) else 0 := by
      intro Y hY
      have hcard : #Y ≤ 1 := by
        have := (mem_filter.1 hY).2
        omega
      rcases Y.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · have h0 : (∅ : Finset (Site Lk Le Lg)).powerset.filter (FragOrTwo frag v) = ∅ := by
          ext Z
          simp only [mem_filter, mem_powerset, subset_empty, notMem_empty, iff_false, not_and]
          rintro rfl
          simp [FragOrTwo]
        rw [fragExactWt, h0, card_empty, Nat.cast_zero, zero_mul, mul_zero]
        exact sum_nonneg fun b _ => by split_ifs <;> [exact hρ _; exact le_rfl]
      · have hYx : Y = {x} := Finset.eq_singleton_iff_unique_mem.2
          ⟨hx, fun y hy => card_le_one.1 hcard y hy x hx⟩
        subst hYx
        by_cases hfr : ∃ b ∈ frag v, x = Site.gad v b
        · obtain ⟨b, hb, rfl⟩ := hfr
          have hout :
              W.outAct T v ({(Site.gad v b : Site Lk Le Lg)} : Finset (Site Lk Le Lg)) = ∅ := by
            refine eq_empty_of_forall_notMem fun c hc => ?_
            obtain ⟨k, -, ⟨-, a, ha⟩, -⟩ := mem_outAct.1 hc
            rw [mem_singleton] at ha
            exact Sum.inl_ne_inr ha
          have hsub : ({Site.gad v b} : Finset (Site Lk Le Lg)).powerset.filter
              (FragOrTwo frag v) = {{Site.gad v b}} := by
            ext Z
            simp only [mem_filter, mem_powerset, mem_singleton]
            constructor
            · rintro ⟨hZ, hF⟩
              rcases subset_singleton_iff.1 hZ with rfl | rfl
              · simp [FragOrTwo] at hF
              · rfl
            · rintro rfl
              exact ⟨subset_rfl, Or.inl ⟨b, hb, mem_singleton_self _⟩⟩
          rw [hout, card_empty, pow_zero, one_mul, fragExactWt, hsub, card_singleton,
            Nat.cast_one, one_mul, prod_singleton]
          refine le_trans ?_ (single_le_sum (f := fun b' =>
            if ({Site.gad v b} : Finset (Site Lk Le Lg)) = {Site.gad v b'} then
              ρ (Site.gad v b') else 0)
            (fun b' _ => by split_ifs <;> [exact hρ _; exact le_rfl]) hb)
          rw [ite_eq_left rfl]
        · have h0 : ({x} : Finset (Site Lk Le Lg)).powerset.filter (FragOrTwo frag v) = ∅ := by
            ext Z
            simp only [mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
            intro hZ hF
            rcases subset_singleton_iff.1 hZ with rfl | rfl
            · simp [FragOrTwo] at hF
            · rcases hF with ⟨b, hb, hbx⟩ | h2
              · exact hfr ⟨b, hb, (mem_singleton.1 hbx).symm⟩
              · simp at h2
          rw [fragExactWt, h0, card_empty, Nat.cast_zero, zero_mul, mul_zero]
          exact sum_nonneg fun b _ => by split_ifs <;> [exact hρ _; exact le_rfl]
    calc _ ≤ ∑ Y ∈ C.powerset with ¬2 ≤ #Y,
            ∑ b ∈ frag v, if Y = {Site.gad v b} then ρ (Site.gad v b) else 0 :=
          sum_le_sum h1
      _ = ∑ b ∈ frag v, ∑ Y ∈ C.powerset with ¬2 ≤ #Y,
            if Y = {Site.gad v b} then ρ (Site.gad v b) else 0 := sum_comm
      _ ≤ ∑ b ∈ frag v, ρ (Site.gad v b) := sum_le_sum fun b _ => by
          rw [sum_ite_eq']
          split_ifs <;> [exact le_rfl; exact hρ _]
  · -- Part 2: `2 ≤ #Y`
    have hstep1 : ∑ Y ∈ C.powerset with 2 ≤ #Y, K ^ #(W.outAct T v Y) * fragExactWt frag ρ v Y ≤
        ∑ Y ∈ E.powerset with 2 ≤ #Y,
          (#(Y.powerset.filter (FragOrTwo frag v)) : ℝ) * ∏ x ∈ Y, (K * ρ x) := by
      refine (sum_le_sum fun Y _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (powerset_mono.2 hCE)) fun Y _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun x _ => hKρ x))
      have hpow : K ^ #(W.outAct T v Y) * ∏ x ∈ Y, ρ x ≤ ∏ x ∈ Y, (K * ρ x) := by
        rw [prod_mul_distrib, prod_const]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK
          ((card_outAct_le T v Y).trans (card_le_card inter_subset_left)))
          (prod_nonneg fun x _ => hρ x)
      rw [fragExactWt, ← mul_assoc, mul_comm (K ^ _), mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    refine hstep1.trans ?_
    have hswap : ∑ Y ∈ E.powerset with 2 ≤ #Y,
          (#(Y.powerset.filter (FragOrTwo frag v)) : ℝ) * ∏ x ∈ Y, (K * ρ x) =
        ∑ Z ∈ E.powerset with FragOrTwo frag v Z,
          ∑ Y ∈ E.powerset with Z ⊆ Y ∧ 2 ≤ #Y, ∏ x ∈ Y, (K * ρ x) := by
      have hc : ∀ Y ∈ E.powerset.filter (2 ≤ #·),
          (#(Y.powerset.filter (FragOrTwo frag v)) : ℝ) * ∏ x ∈ Y, (K * ρ x) =
            ∑ _Z ∈ Y.powerset.filter (FragOrTwo frag v), ∏ x ∈ Y, (K * ρ x) := fun Y _ => by
        rw [sum_const, nsmul_eq_mul]
      rw [sum_congr rfl hc]
      exact sum_comm' fun Y Z => by
        simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨⟨hYE, h2⟩, hZY, hF⟩
          exact ⟨⟨hYE, hZY, h2⟩, hZY.trans hYE, hF⟩
        · rintro ⟨⟨hYE, hZY, h2⟩, _, hF⟩
          exact ⟨⟨hYE, h2⟩, hZY, hF⟩
    rw [hswap, ← sum_filter_add_sum_filter_not (E.powerset.filter (FragOrTwo frag v)) (2 ≤ #·),
      add_comm]
    refine add_le_add ?_ ?_
    · -- Case 2a: `#Z ≤ 1` and `FragOrTwo v Z`, so `Z = {Site.gad v b}` for some `b ∈ frag v`
      have hsub : (E.powerset.filter (FragOrTwo frag v)).filter (fun Z => ¬2 ≤ #Z) ⊆
          (frag v).image (fun b => ({Site.gad v b} : Finset (Site Lk Le Lg))) := by
        intro Z hZ
        obtain ⟨hZF, hlt⟩ := mem_filter.1 hZ
        have hF := (mem_filter.1 hZF).2
        have hcard : #Z ≤ 1 := by omega
        rcases hF with ⟨b, hb, hbm⟩ | h2
        · refine mem_image.2 ⟨b, hb, ?_⟩
          exact Finset.eq_of_subset_of_card_le (singleton_subset_iff.2 hbm) (by simp; omega)
        · omega
      refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        sum_nonneg fun _ _ => prod_nonneg fun x _ => hKρ x).trans ?_
      refine (sum_image_le_of_nonneg fun b _ =>
        sum_nonneg fun _ _ => prod_nonneg fun x _ => hKρ x).trans ?_
      refine sum_le_sum fun b _ => ?_
      have hmem : (Site.gad v b : Site Lk Le Lg) ∈ E :=
        W.mem_exRec.2 ((W.inExRec_gad _ _ _ _).2 rfl)
      rw [sum_powerset_supset_singleton_card_ge_two E hmem (fun x => K * ρ x)]
    · -- Case 2b: `2 ≤ #Z`
      have hfilt : (E.powerset.filter (FragOrTwo frag v)).filter (2 ≤ #·) =
          E.powerset.filter (2 ≤ #·) := by
        ext Z
        simp only [mem_filter, mem_powerset]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Or.inr h.2⟩, h.2⟩⟩
      rw [hfilt, sum_mul]
      refine sum_le_sum fun Z hZ => ?_
      have hZE : Z ⊆ E := mem_powerset.1 (mem_filter.1 hZ).1
      calc ∑ Y ∈ E.powerset with Z ⊆ Y ∧ 2 ≤ #Y, ∏ x ∈ Y, (K * ρ x)
          ≤ ∑ Y ∈ E.powerset with Z ⊆ Y, ∏ x ∈ Y, (K * ρ x) :=
            sum_le_sum_of_subset_of_nonneg (fun Y hY => mem_filter.2
              ⟨(mem_filter.1 hY).1, (mem_filter.1 hY).2.1⟩)
              fun _ _ _ => prod_nonneg fun x _ => hKρ x
        _ = (∏ x ∈ Z, (K * ρ x)) * ∏ x ∈ E \ Z, (1 + K * ρ x) :=
            sum_powerset_supset_prod E Z hZE (fun x => K * ρ x)
        _ ≤ (∏ x ∈ Z, (K * ρ x)) * ∏ x ∈ E, (1 + K * ρ x) :=
            mul_le_mul_of_nonneg_left (prod_le_prod_of_subset_of_one_le₀ sdiff_subset
              (fun x _ => by linarith [hKρ x]) fun x _ _ => by linarith [hKρ x])
              (prod_nonneg fun x _ => hKρ x)

/-- **Exact-coefficient Lemma 15.7 with fragile locations**: for any `K ≥ 1` such that
`∏_{x ∈ exRec j} (1 + 2 K ρ x) ≤ K` for every `j`, "all of `T` is bad (with fragile fills)" has
a weighted amplitude representation of cost `∏_{j ∈ T} fragRateExact frag ρ K j`. -/
theorem hasRepW_subset_badFrag_exact {ρ : Site Lk Le Lg → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {K : ℝ}
    (hK : 1 ≤ K)
    (hs : ∀ j, ∏ x ∈ W.exRec (Le := Le) (Lg := Lg) j fun _ => false, (1 + 2 * K * ρ x) ≤ K)
    (T : Finset Loc) :
    AmplitudeRep.HasRepW ρ univ
      (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.bad 1 (fillFrag frag Φ) then 1 else 0)
      (∏ j ∈ T, W.fragRateExact frag ρ K j) := by
  classical
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have h2 : ∀ x, 0 ≤ 2 * ρ x := fun x => mul_nonneg zero_le_two (hρ x)
  have h2K : ∀ x, 0 ≤ 2 * K * ρ x := fun x => mul_nonneg (mul_nonneg zero_le_two hK0) (hρ x)
  have hg := fragExactWt_nonneg frag hρ
  have hle_out : ∀ v (Y : Finset (Site Lk Le Lg)),
      K ^ #(W.outAct T v Y) * ∏ x ∈ Y, 2 * ρ x ≤ ∏ x ∈ Y, (2 * K * ρ x) := by
    intro v Y
    have h1 : ∏ x ∈ Y, (2 * K * ρ x) = K ^ #Y * ∏ x ∈ Y, 2 * ρ x := by
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun x _ => by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK
      ((card_outAct_le T v Y).trans (card_le_card inter_subset_left)))
      (prod_nonneg fun x _ => h2 x)
  have hsum_out : ∀ v, ∑ Y ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset,
      ∏ x ∈ Y, (2 * K * ρ x) ≤ K := by
    intro v
    rw [← prod_one_add]
    exact (prod_le_prod_of_subset_of_one_le₀ (trR_subset_full T v)
      (fun x _ => by linarith [h2K x]) fun x _ _ => by linarith [h2K x]).trans (hs v)
  have hexp := W.explW_le (T := T) (g := fragExactWt frag ρ) (y := fun x => 2 * ρ x)
    (P := W.fragRateExact frag ρ K) hK (W.fragRateExact_nonneg frag hρ hK0) hg h2
    (fun v _ => (sum_le_sum fun Y _ => hle_out v Y).trans (hsum_out v))
    (fun v _ => sum_fragExactWt_le frag hρ hK v) T
  rw [filter_false_of_mem fun j hj h => h hj, filter_true_of_mem fun j hj => hj, card_empty,
    pow_zero, one_mul] at hexp
  refine (AmplitudeRep.hasRepW_of_pivot_card hρ _ (fun Φ => by split_ifs <;> simp)
    (fun Υ => Υ ⊆ W.tReg T (W.tClo T T Υ))
    (fun Υ hsub => by
      right
      obtain ⟨x, hxΥ, hx⟩ := not_subset.mp hsub
      refine ⟨x, hxΥ, fun Ξ hΞ => ?_⟩
      have hxR : x ∉ W.tReg T (W.tClo T T Ξ) := fun h =>
        hx (tReg_mono (tClo_mono (hΞ.trans (erase_subset x Υ))) h)
      simp only [subset_bad_insert_iff hxR])
    (fun Υ => W.explWt T (fragExactWt frag ρ) (fun x => 2 * ρ x) T Υ)
    fun Υ _ => ?_).mono subset_rfl hexp
  -- Count subsets `Ξ ⊆ Υ` where `T ⊆ W.bad 1 (fillFrag frag Ξ)`
  have hd : (T : Set Loc).PairwiseDisjoint fun j => Υ ∩ W.trR (Le := Le) (Lg := Lg) T j := by
    intro i hi j hj hij
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    rcases le_total (W.rk i) (W.rk j) with h | h
    · exact disjoint_trR hj hij h
    · exact (disjoint_trR hi hij.symm h).symm
  set U := T.biUnion (W.trR (Le := Le) (Lg := Lg) T)
  have hcard_le : #(Υ.powerset.filter fun Ξ =>
      (if T ⊆ W.bad 1 (fillFrag frag Ξ) then (1 : ℝ) else 0) ≠ 0) ≤
      (∏ j ∈ T, #((Υ ∩ W.trR (Le := Le) (Lg := Lg) T j).powerset.filter (FragOrTwo frag j))) *
        2 ^ #(Υ \ U) := by
    let F : Finset (Site Lk Le Lg) →
        (∀ j : T, Finset (Site Lk Le Lg)) × Finset (Site Lk Le Lg) :=
      fun Ξ => (fun j => Ξ ∩ W.trR (Le := Le) (Lg := Lg) T j.val, Ξ \ U)
    have hF_inj : Set.InjOn F (Υ.powerset.filter fun Ξ =>
        (if T ⊆ W.bad 1 (fillFrag frag Ξ) then (1 : ℝ) else 0) ≠ 0) := by
      intro Ξ₁ h₁ Ξ₂ h₂ heq
      have h1 : Ξ₁ \ U = Ξ₂ \ U := congrArg Prod.snd heq
      have h2 : ∀ j ∈ T, Ξ₁ ∩ W.trR T j = Ξ₂ ∩ W.trR T j := fun j hj =>
        congrFun (congrArg Prod.fst heq) ⟨j, hj⟩
      have hU1 : Ξ₁ ∩ U = Ξ₂ ∩ U := by
        rw [inter_biUnion, inter_biUnion]
        exact biUnion_congr rfl h2
      rw [← sdiff_union_inter Ξ₁ U, ← sdiff_union_inter Ξ₂ U, h1, hU1]
    have hF_mem : ∀ Ξ ∈ Υ.powerset.filter (fun Ξ =>
        (if T ⊆ W.bad 1 (fillFrag frag Ξ) then (1 : ℝ) else 0) ≠ 0),
        F Ξ ∈ (Fintype.piFinset fun j : T =>
          (Υ ∩ W.trR (Le := Le) (Lg := Lg) T j.val).powerset.filter (FragOrTwo frag j.val)) ×ˢ
          (Υ \ U).powerset := by
      intro Ξ hΞ
      obtain ⟨hΞΥ, hne⟩ := mem_filter.1 hΞ
      have hsub : Ξ ⊆ Υ := mem_powerset.1 hΞΥ
      have hT : T ⊆ W.bad 1 (fillFrag frag Ξ) := by
        by_contra h
        simp [h] at hne
      refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => mem_filter.2
        ⟨mem_powerset.2 (inter_subset_inter_right hsub), ?_⟩,
        mem_powerset.2 (sdiff_subset_sdiff hsub subset_rfl)⟩
      rcases fragile_or_card_of_subset_bad hT j.property with ⟨b, hb, hbm⟩ | hc
      · exact Or.inl ⟨b, hb, mem_inter.2 ⟨hbm, gad_mem_trR.2 rfl⟩⟩
      · exact Or.inr hc
    have hc := card_le_card_of_injOn F hF_mem hF_inj
    rw [card_product, Fintype.card_piFinset, card_powerset,
      Finset.prod_coe_sort T (fun j => #((Υ ∩ W.trR (Le := Le) (Lg := Lg) T j).powerset.filter
        (FragOrTwo frag j)))] at hc
    exact hc
  have hTT : T.filter (· ∈ T) = T := filter_true_of_mem fun _ h => h
  have hprod_eq : (∏ j ∈ T, fragExactWt frag ρ j (Υ ∩ W.trR T j)) *
      ∏ x ∈ Υ \ U, (2 * ρ x) =
      ((∏ j ∈ T, #((Υ ∩ W.trR T j).powerset.filter (FragOrTwo frag j))) * 2 ^ #(Υ \ U) : ℕ) *
        ∏ x ∈ Υ, ρ x := by
    have hΥ : ∏ x ∈ Υ, ρ x =
        (∏ j ∈ T, ∏ x ∈ Υ ∩ W.trR T j, ρ x) * ∏ x ∈ Υ \ U, ρ x := by
      rw [← prod_inter_mul_prod_sdiff Υ U, inter_biUnion, prod_biUnion hd]
    rw [hΥ, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
    simp only [fragExactWt, prod_mul_distrib, prod_const]
    ring
  rw [explWt, hTT, hprod_eq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
    (prod_nonneg fun x _ => hρ x)

end ExactFrag

end DagExRec.Wiring
