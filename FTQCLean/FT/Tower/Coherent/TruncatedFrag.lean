/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.MagicAmplitude
import FTQCLean.FT.Tower.Coherent.Truncated

/-!
# Lemma 15.7 with rates that depend on the location, and fragile locations

Gottesman, Section 15.8.3: `FTQCLean.FT.Tower.Coherent.Truncated` bounds the sums of locally bounded
fault-path operators over the fault paths for which every location of a set `T` is bad in Procedure
14.1, at one uniform rate. In a tower with injected magic states (Section 13.2) the rates of the
physical locations depend on the location, and a single fault in the encoder of an injection makes
the injection bad. This file has the same bound with a rate for every location of `FT(C)`, for the
bad locations of Procedure 14.1 together with the locations one of whose *fragile* gadget locations
is faulty.

The exploration of `CoherentTruncated` is repeated with a weight for every location of `FT(C)` and a
weight for the faults in the exRec of every location of `T`. A single fault of a location of `T` at
a fragile gadget location `x` costs its rate `ρ x` and no more: the Möbius coefficient of a set of
faults containing such a single fault has no contribution from the subsets without it, and the
fault is on no link, so the exploration does not continue from it. Hence the rate of an injection
grows by terms with the rates of the ordinary locations only, not by a constant factor per level.

## Main statements

* `AmplitudeRep.hasRepW_of_moebius`: a representation from bounds on the Möbius coefficients.
* `DagExRec.Wiring.explW_le`: the weighted count of the explored fault sets.
* `DagExRec.Wiring.hasRepW_subset_badFrag`: **the representation of "every location of `T` is bad or
  has a faulty fragile location"**, at the cost of a product over `T`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, Claim 15.8, eqs. (15.59)-(15.96)), with Procedure 14.1 and Sections
13.2, 13.5.
-/

open Finset

/-! ### Representations from the Möbius coefficients -/

namespace AmplitudeRep

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **A representation from bounds on the Möbius coefficients** (Claim 15.8, eqs.
(15.79)-(15.84)). Let `G` take values in `[-1, 1]`. For every set `Υ` of locations let `G` vanish on
its subsets, or let `Υ` have a location whose addition never changes `G` below `Υ`, or let `G`
vanish on the subsets of `Υ` that do not contain `F ⊆ Υ` and `2 ^ |Υ \ F| ∏_Υ ρ ≤ w Υ`. Then `G` has
a representation of cost `∑ w`. -/
theorem hasRepW_of_moebius {ρ : α → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (G : Finset α → ℝ)
    (hG : ∀ Φ, |G Φ| ≤ 1) (w : Finset α → ℝ) (hw : ∀ Υ, 0 ≤ w Υ)
    (h : ∀ Υ, (∀ Ξ ⊆ Υ, G Ξ = 0) ∨ (∃ x ∈ Υ, ∀ Ξ ⊆ Υ.erase x, G (insert x Ξ) = G Ξ) ∨
      ∃ F ⊆ Υ, (∀ Ξ ⊆ Υ, ¬F ⊆ Ξ → G Ξ = 0) ∧ 2 ^ (#Υ - #F) * ∏ x ∈ Υ, ρ x ≤ w Υ) :
    HasRepW ρ univ G (∑ Υ, w Υ) := by
  set a : Finset α → ℝ := fun Υ => ∑ Ξ ∈ Υ.powerset, (-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ with ha
  refine ⟨a, fun Υ _ => subset_univ _, fun Φ => (sum_powerset_moebius G Φ).symm,
    sum_le_sum fun Υ _ => ?_⟩
  have hzero : a Υ = 0 → |a Υ| * ∏ l ∈ Υ, ρ l ≤ w Υ := fun h0 => by
    rw [h0, abs_zero, zero_mul]
    exact hw Υ
  rcases h Υ with h | ⟨x, hx, h⟩ | ⟨F, hF, h, hle⟩
  · exact hzero (sum_eq_zero fun Ξ hΞ => by rw [h Ξ (mem_powerset.mp hΞ), mul_zero])
  · refine hzero ?_
    obtain ⟨s, hxs, rfl⟩ : ∃ s, x ∉ s ∧ Υ = insert x s :=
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
  · refine (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun l _ => hρ l)).trans hle
    calc |a Υ| ≤ ∑ Ξ ∈ Υ.powerset, |(-1 : ℝ) ^ (#Υ - #Ξ) * G Ξ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ Ξ ∈ Υ.powerset, if F ⊆ Ξ then (1 : ℝ) else 0 := sum_le_sum fun Ξ hΞ => by
          split_ifs with hFΞ
          · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact hG Ξ
          · rw [h Ξ (mem_powerset.mp hΞ) hFΞ, mul_zero, abs_zero]
      _ = 2 ^ (#Υ - #F) := by
          have e : (Υ.powerset.filter fun Ξ => F ⊆ Ξ) = Icc F Υ := by
            ext Ξ
            simp [mem_Icc, and_comm]
          rw [← sum_filter, sum_const, e, card_Icc_finset hF, nsmul_eq_mul, mul_one]
          push_cast
          rfl

/-- **Reading a representation along an injection of the locations**: a function of the images of
the fault paths. -/
theorem HasRepW.map {Loc Loc' : Type*} [Fintype Loc] [Fintype Loc'] (f : Loc' ↪ Loc) {ρ : Loc → ℝ}
    (hρ : ∀ l, 0 ≤ ρ l) {C : Finset Loc} {G : Finset Loc → ℝ} {κ : ℝ} (h : HasRepW ρ C G κ) :
    HasRepW (fun l => ρ (f l)) univ (fun Φ => G (Φ.map f)) κ := by
  classical
  obtain ⟨a, -, hG, hc⟩ := h
  refine ⟨fun Υ => a (Υ.map f), fun _ _ => subset_univ _, fun Φ => ?_, le_trans ?_ hc⟩
  · have e : (Φ.map f).powerset = Φ.powerset.map (Finset.mapEmbedding f).toEmbedding := by
      ext Υ
      simp only [mem_powerset, mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
      constructor
      · intro h
        obtain ⟨u, hu, rfl⟩ := subset_map_iff.1 h
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact map_subset_map.2 hu
    simp only
    rw [hG, e, sum_map]
    rfl
  · calc ∑ Υ : Finset Loc', |a (Υ.map f)| * ∏ l ∈ Υ, ρ (f l)
        = ∑ Υ ∈ univ.map (Finset.mapEmbedding f).toEmbedding, |a Υ| * ∏ l ∈ Υ, ρ l := by
          rw [sum_map]
          exact sum_congr rfl fun Υ _ => by
            simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, prod_map]
      _ ≤ ∑ Υ, |a Υ| * ∏ l ∈ Υ, ρ l := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun Υ _ _ => mul_nonneg (abs_nonneg _) (prod_nonneg fun l _ => hρ l)

end AmplitudeRep

/-! ### The weighted exploration -/

namespace DagExRec.Wiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} {W : Wiring Loc Lk} [DecidableEq Loc]
  [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
  [∀ j, DecidableEq (Lg j)]

variable (W) in
/-- **The weight of a set of faults explored from `R`**: the weight `g j` of the faults in the exRec
of every `j ∈ R ∩ T`, truncated at `T`, and the weight `y` of every other fault. -/
noncomputable def explWt (T : Finset Loc) (g : Loc → Finset (Site Lk Le Lg) → ℝ)
    (y : Site Lk Le Lg → ℝ) (R : Finset Loc) (Y : Finset (Site Lk Le Lg)) : ℝ :=
  (∏ j ∈ R with j ∈ T, g j (Y ∩ W.trR T j)) *
    ∏ x ∈ Y \ (R.filter (· ∈ T)).biUnion (W.trR T), y x

variable (W) in
/-- **The total weight of the fault sets contained in the region of their own exploration from
`R`** (eqs. (15.85)-(15.90) with weights). -/
noncomputable def explW (T : Finset Loc) (g : Loc → Finset (Site Lk Le Lg) → ℝ)
    (y : Site Lk Le Lg → ℝ) (R : Finset Loc) : ℝ :=
  ∑ Y with Y ⊆ W.tReg T (W.tClo T R Y), W.explWt T g y R Y

variable {T : Finset Loc} {g : Loc → Finset (Site Lk Le Lg) → ℝ} {y : Site Lk Le Lg → ℝ}

theorem explWt_nonneg (hg : ∀ j Y, 0 ≤ g j Y) (hy : ∀ x, 0 ≤ y x) (R : Finset Loc)
    (Y : Finset (Site Lk Le Lg)) : 0 ≤ W.explWt T g y R Y :=
  mul_nonneg (prod_nonneg fun _ _ => hg _ _) (prod_nonneg fun _ _ => hy _)

theorem explW_nonneg (hg : ∀ j Y, 0 ≤ g j Y) (hy : ∀ x, 0 ≤ y x) (R : Finset Loc) :
    0 ≤ W.explW T g y R :=
  sum_nonneg fun _ _ => explWt_nonneg hg hy _ _

theorem explW_empty_le (hy : ∀ x, 0 ≤ y x) (hg : ∀ j Y, 0 ≤ g j Y) : W.explW T g y ∅ ≤ 1 := by
  have hsub : (univ.filter fun Y : Finset (Site Lk Le Lg) => Y ⊆ W.tReg T (W.tClo T ∅ Y)) ⊆
      {∅} := by
    intro Y hY
    have h := (mem_filter.mp hY).2
    have hcl : W.tClo T ∅ Y = ∅ := eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨r, hr, -⟩ := mem_tClo.mp hw
      exact notMem_empty r hr
    rw [hcl, tReg, biUnion_empty, subset_empty] at h
    simp [h]
  refine (sum_le_sum_of_subset_of_nonneg hsub fun Y _ _ => explWt_nonneg hg hy _ _).trans ?_
  simp [explWt]

/-- **One step of the exploration with weights**: the faults in the truncated exRec of a root `v` of
least rank, and the faults explored from the other roots and the consumers of the active output
links of `v`. -/
theorem explW_le_step {R : Finset Loc} {v : Loc} (hv : v ∈ R)
    (hmin : ∀ w ∈ R, W.rk v ≤ W.rk w) (hg : ∀ j Y, 0 ≤ g j Y) (hy : ∀ x, 0 ≤ y x) :
    W.explW T g y R ≤ ∑ Y₁ ∈ (W.trR T v).powerset,
      (if v ∈ T then g v Y₁ else ∏ x ∈ Y₁, y x) *
        W.explW T g y (R.erase v ∪ W.outAct T v Y₁) := by
  classical
  set B := W.trR (Le := Le) (Lg := Lg) T v with hBdef
  have hclaim : ∀ Y₁ ⊆ B, ∀ Y₂ : Finset (Site Lk Le Lg), Disjoint Y₂ B →
      (Y₁ ∪ Y₂ ⊆ W.tReg T (W.tClo T R (Y₁ ∪ Y₂)) →
        Y₂ ⊆ W.tReg T (W.tClo T (R.erase v ∪ W.outAct T v Y₁) Y₂)) ∧
      W.explWt T g y R (Y₁ ∪ Y₂) = (if v ∈ T then g v Y₁ else ∏ x ∈ Y₁, y x) *
        W.explWt T g y (R.erase v ∪ W.outAct T v Y₁) Y₂ := by
    intro Y₁ h1 Y₂ h2
    set Y := Y₁ ∪ Y₂ with hYdef
    have hYB : Y ∩ B = Y₁ := by
      rw [hYdef, union_inter_distrib_right, inter_eq_left.mpr h1,
        disjoint_iff_inter_eq_empty.mp h2, union_empty]
    have hYB' : Y \ B = Y₂ := by
      rw [hYdef, union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h1, empty_union,
        sdiff_eq_self_of_disjoint h2]
    refine ⟨fun hY1 => ?_, ?_⟩
    · have hact : W.outAct T v Y₁ = W.outAct T v Y := by rw [← hYB, outAct_inter]
      have hR' : ∀ w ∈ R.erase v ∪ W.outAct T v Y₁, w ≠ v ∧ W.rk v ≤ W.rk w := by
        intro w hw
        rcases mem_union.mp hw with hw | hw
        · exact ⟨ne_of_mem_erase hw, hmin w (mem_of_mem_erase hw)⟩
        · have := rk_lt_of_mem_outAct hw
          exact ⟨fun h => by rw [h] at this; omega, this.le⟩
      intro z hz
      have hzY : z ∈ Y := mem_union_right _ hz
      have hzB : z ∉ B := disjoint_left.mp h2 hz
      have h3 := tReg_mono (tClo_subset_insert hv Y) (hY1 hzY)
      rw [tReg_insert, ← hact] at h3
      have h4 := (mem_union.mp h3).resolve_left hzB
      have h5 := tReg_mono (tClo_subset_sdiff hR' Y) h4
      rwa [← hBdef, hYB'] at h5
    · -- the locations of `T` among the remaining roots
      have hRT : (R.erase v ∪ W.outAct T v Y₁).filter (· ∈ T) = (R.filter (· ∈ T)).erase v := by
        rw [filter_union, filter_false_of_mem (s := W.outAct T v Y₁)
          fun c hc => notMem_of_mem_outAct hc, union_empty, filter_erase]
      have hdj : ∀ j ∈ (R.filter (· ∈ T)).erase v, Disjoint B (W.trR T j) := fun j hj => by
        obtain ⟨hjv, hj⟩ := mem_erase.1 hj
        obtain ⟨hjR, hjT⟩ := mem_filter.1 hj
        exact disjoint_trR hjT (Ne.symm hjv) (hmin j hjR)
      have hg2 : ∏ j ∈ (R.filter (· ∈ T)).erase v, g j (Y ∩ W.trR T j) =
          ∏ j ∈ (R.filter (· ∈ T)).erase v, g j (Y₂ ∩ W.trR T j) :=
        prod_congr rfl fun j hj => by
          rw [hYdef, union_inter_distrib_right,
            disjoint_iff_inter_eq_empty.mp ((hdj j hj).mono_left h1), empty_union]
      have hdU : Disjoint B (((R.filter (· ∈ T)).erase v).biUnion (W.trR T)) :=
        (disjoint_biUnion_right _ _ _).2 hdj
      unfold explWt
      rw [hRT, ← hg2]
      by_cases hvT : v ∈ T
      · have hvR : v ∈ R.filter (· ∈ T) := mem_filter.2 ⟨hv, hvT⟩
        have e1 : Y \ (R.filter (· ∈ T)).biUnion (W.trR T) =
            Y₂ \ ((R.filter (· ∈ T)).erase v).biUnion (W.trR T) := by
          conv_lhs => rw [← insert_erase hvR, biUnion_insert]
          rw [← hYB', hBdef]
          ext x
          simp only [mem_sdiff, mem_union, not_or, and_assoc]
        rw [e1, ite_eq_left hvT, ← mul_prod_erase _ _ hvR, hYB, mul_assoc]
      · have hvR : v ∉ R.filter (· ∈ T) := fun h => hvT (mem_filter.1 h).2
        rw [erase_eq_of_notMem hvR] at hdU ⊢
        have e1 : Y \ (R.filter (· ∈ T)).biUnion (W.trR T) =
            Y₁ ∪ Y₂ \ (R.filter (· ∈ T)).biUnion (W.trR T) := by
          rw [hYdef, union_sdiff_distrib, sdiff_eq_self_of_disjoint (hdU.mono_left h1)]
        rw [e1, prod_union (disjoint_of_subset_left h1 (h2.symm.mono_right sdiff_subset)),
          ite_eq_right hvT]
        ring
  rw [show W.explW T g y R = ∑ Y ∈ (univ : Finset (Site Lk Le Lg)).powerset,
      if Y ⊆ W.tReg T (W.tClo T R Y) then W.explWt T g y R Y else 0 by
    rw [explW, powerset_univ, sum_filter],
    AmplitudeRep.sum_powerset_eq_sum_inter_sdiff univ B, univ_inter]
  refine sum_le_sum fun Y₁ hY₁ => ?_
  have h1 : Y₁ ⊆ B := mem_powerset.mp hY₁
  have hd : ∀ Y₂ ∈ (univ \ B).powerset, Disjoint Y₂ B := fun Y₂ hY₂ =>
    disjoint_of_subset_left (mem_powerset.mp hY₂) sdiff_disjoint
  have hu : 0 ≤ (if v ∈ T then g v Y₁ else ∏ x ∈ Y₁, y x) := by
    split_ifs
    · exact hg _ _
    · exact prod_nonneg fun _ _ => hy _
  calc ∑ Y₂ ∈ (univ \ B).powerset,
        (if Y₁ ∪ Y₂ ⊆ W.tReg T (W.tClo T R (Y₁ ∪ Y₂)) then W.explWt T g y R (Y₁ ∪ Y₂) else 0)
      ≤ ∑ Y₂ ∈ (univ \ B).powerset, (if v ∈ T then g v Y₁ else ∏ x ∈ Y₁, y x) *
          (if Y₂ ⊆ W.tReg T (W.tClo T (R.erase v ∪ W.outAct T v Y₁) Y₂) then
            W.explWt T g y (R.erase v ∪ W.outAct T v Y₁) Y₂ else 0) := by
        refine sum_le_sum fun Y₂ hY₂ => ?_
        obtain ⟨hc1, hc2⟩ := hclaim Y₁ h1 Y₂ (hd Y₂ hY₂)
        by_cases hY : Y₁ ∪ Y₂ ⊆ W.tReg T (W.tClo T R (Y₁ ∪ Y₂))
        · rw [ite_eq_left hY, ite_eq_left (hc1 hY)]
          exact hc2.le
        · rw [ite_eq_right hY]
          refine mul_nonneg hu ?_
          split_ifs
          · exact explWt_nonneg hg hy _ _
          · exact le_rfl
    _ ≤ _ := by
        rw [← mul_sum, explW, sum_filter]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun Y₂ _ _ => by split_ifs <;> [exact explWt_nonneg hg hy _ _; exact le_rfl]) hu

/-- **The weighted count of the explored fault sets** (eqs. (15.85)-(15.90)): if the faults in the
truncated exRec of every location outside `T` weigh at most `K`, and those of `j ∈ T` at most `P j`,
every active output link counting `K`, then the fault sets explored from `R` weigh at most
`K ^ |R \ T| ∏_{R ∩ T} P`. -/
theorem explW_le {K : ℝ} (hK : 1 ≤ K) {P : Loc → ℝ} (hP : ∀ j, 0 ≤ P j) (hg : ∀ j Y, 0 ≤ g j Y)
    (hy : ∀ x, 0 ≤ y x)
    (h1 : ∀ v ∉ T, ∑ Y₁ ∈ (W.trR T v).powerset, K ^ #(W.outAct T v Y₁) * ∏ x ∈ Y₁, y x ≤ K)
    (h2 : ∀ v ∈ T, ∑ Y₁ ∈ (W.trR T v).powerset, K ^ #(W.outAct T v Y₁) * g v Y₁ ≤ P v)
    (R : Finset Loc) :
    W.explW T g y R ≤ K ^ #(R.filter (· ∉ T)) * ∏ j ∈ R with j ∈ T, P j := by
  classical
  have hK0 : 0 ≤ K := by linarith
  set M := Fintype.card Lk + 1 with hM
  obtain ⟨μ, hμ⟩ : ∃ μ : Finset Loc → ℕ, ∀ R, μ R = ∑ w ∈ R, M ^ (W.depth - W.rk w) :=
    ⟨_, fun _ => rfl⟩
  suffices H : ∀ n R, μ R = n → W.explW T g y R ≤
      K ^ #(R.filter (· ∉ T)) * ∏ j ∈ R with j ∈ T, P j from H _ R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hRn
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simpa using W.explW_empty_le (T := T) hy hg
  obtain ⟨v, hv, hmin⟩ := exists_min_image R W.rk hne
  have hdec : ∀ Y₁ : Finset (Site Lk Le Lg), μ (R.erase v ∪ W.outAct T v Y₁) < n := by
    intro Y₁
    have hvd := W.rk_lt_depth v
    set e := W.depth - W.rk v - 1 with he
    have h1 : μ (R.erase v ∪ W.outAct T v Y₁) ≤ μ (R.erase v) + μ (W.outAct T v Y₁) := by
      rw [hμ, hμ, hμ, ← sum_union_inter]
      exact Nat.le_add_right _ _
    have h2 : μ (W.outAct T v Y₁) ≤ Fintype.card Lk * M ^ e := by
      rw [hμ]
      calc ∑ w ∈ W.outAct T v Y₁, M ^ (W.depth - W.rk w) ≤ #(W.outAct T v Y₁) • M ^ e :=
            sum_le_card_nsmul _ _ _ fun c hc => by
              have := rk_lt_of_mem_outAct hc
              exact Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ Fintype.card Lk * M ^ e := by
            rw [smul_eq_mul]
            exact Nat.mul_le_mul_right _ (card_outAct_le_card T v Y₁)
    have h3 : μ R = μ (R.erase v) + M ^ (e + 1) := by
      rw [hμ, hμ, show e + 1 = W.depth - W.rk v by omega]
      exact (sum_erase_add R _ hv).symm
    have h4 : Fintype.card Lk * M ^ e < M ^ (e + 1) := by
      rw [pow_succ, mul_comm (M ^ e)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    omega
  set a := #((R.erase v).filter (· ∉ T)) with ha
  set b := ∏ j ∈ (R.erase v).filter (· ∈ T), P j with hb
  have hb0 : 0 ≤ b := prod_nonneg fun _ _ => hP _
  have hbound : ∀ Y₁ : Finset (Site Lk Le Lg),
      W.explW T g y (R.erase v ∪ W.outAct T v Y₁) ≤ K ^ #(W.outAct T v Y₁) * (K ^ a * b) := by
    intro Y₁
    refine (ih _ (hRn ▸ hdec Y₁) _ rfl).trans ?_
    have hfT : (R.erase v ∪ W.outAct T v Y₁).filter (· ∈ T) = (R.erase v).filter (· ∈ T) := by
      rw [filter_union, filter_false_of_mem (s := W.outAct T v Y₁)
        fun c hc => notMem_of_mem_outAct hc, union_empty]
    have hfn : #((R.erase v ∪ W.outAct T v Y₁).filter (· ∉ T)) ≤ #(W.outAct T v Y₁) + a := by
      rw [filter_union, add_comm]
      exact (card_union_le _ _).trans (Nat.add_le_add_left (card_le_card (filter_subset _ _)) _)
    rw [hfT, ← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hfn) hb0
  refine (W.explW_le_step hv hmin hg hy).trans ?_
  have hab : 0 ≤ K ^ a * b := by positivity
  by_cases hvT : v ∈ T
  · have hvR : v ∈ R.filter (· ∈ T) := mem_filter.mpr ⟨hv, hvT⟩
    have ha' : a = #(R.filter (· ∉ T)) := by
      rw [ha, filter_erase, erase_eq_of_notMem (by simp [hvT])]
    have hb' : ∏ j ∈ R with j ∈ T, P j = P v * b := by
      rw [hb, filter_erase, mul_prod_erase _ _ hvR]
    calc ∑ Y₁ ∈ (W.trR T v).powerset, (if v ∈ T then g v Y₁ else ∏ x ∈ Y₁, y x) *
          W.explW T g y (R.erase v ∪ W.outAct T v Y₁)
        ≤ ∑ Y₁ ∈ (W.trR T v).powerset, K ^ #(W.outAct T v Y₁) * g v Y₁ * (K ^ a * b) :=
          sum_le_sum fun Y₁ _ => by
            rw [ite_eq_left hvT, mul_comm (K ^ _), mul_assoc]
            exact mul_le_mul_of_nonneg_left (hbound Y₁) (hg _ _)
      _ ≤ P v * (K ^ a * b) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (h2 v hvT) hab
      _ = _ := by rw [hb', ← ha']; ring
  · have ha' : a + 1 = #(R.filter (· ∉ T)) := by
      rw [ha, filter_erase, card_erase_add_one (mem_filter.mpr ⟨hv, hvT⟩)]
    have hb' : ∏ j ∈ R with j ∈ T, P j = b := by
      rw [hb, filter_erase, erase_eq_of_notMem (by simp [hvT])]
    calc ∑ Y₁ ∈ (W.trR T v).powerset, (if v ∈ T then g v Y₁ else ∏ x ∈ Y₁, y x) *
          W.explW T g y (R.erase v ∪ W.outAct T v Y₁)
        ≤ ∑ Y₁ ∈ (W.trR T v).powerset,
            K ^ #(W.outAct T v Y₁) * (∏ x ∈ Y₁, y x) * (K ^ a * b) :=
          sum_le_sum fun Y₁ _ => by
            rw [ite_eq_right hvT, mul_comm (K ^ _), mul_assoc]
            exact mul_le_mul_of_nonneg_left (hbound Y₁) (prod_nonneg fun _ _ => hy _)
      _ ≤ K * (K ^ a * b) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (h1 v hvT) hab
      _ = _ := by rw [hb', ← ha', pow_succ]; ring

/-! ### Fragile locations -/

section Frag

variable (frag : ∀ j, Finset (Lg j)) {ρ : Site Lk Le Lg → ℝ}

open Classical in
/-- **The faults with the fragile locations filled in**: a location with a faulty fragile gadget
location has faults at all its fragile gadget locations. -/
noncomputable def fillFrag (Φ : Finset (Site Lk Le Lg)) : Finset (Site Lk Le Lg) :=
  Φ ∪ univ.filter fun s => ∃ j, (∃ b ∈ frag j, Site.gad j b ∈ Φ) ∧ ∃ a ∈ frag j, s = Site.gad j a

variable {frag}

theorem ec_mem_fillFrag {Φ : Finset (Site Lk Le Lg)} {k : Lk} {a : Le} :
    (Site.ec k a : Site Lk Le Lg) ∈ fillFrag frag Φ ↔ Site.ec k a ∈ Φ := by
  classical
  simp only [fillFrag, mem_union, mem_filter, mem_univ, true_and]
  exact or_iff_left fun ⟨_, _, _, _, h⟩ => Sum.inl_ne_inr h

theorem gad_mem_fillFrag {Φ : Finset (Site Lk Le Lg)} {j : Loc} {a : Lg j} :
    (Site.gad j a : Site Lk Le Lg) ∈ fillFrag frag Φ ↔
      Site.gad j a ∈ Φ ∨ a ∈ frag j ∧ ∃ b ∈ frag j, (Site.gad j b : Site Lk Le Lg) ∈ Φ := by
  classical
  simp only [fillFrag, mem_union, mem_filter, mem_univ, true_and]
  refine or_congr_right ⟨fun ⟨j', hb, a', ha, h⟩ => ?_, fun ⟨ha, hb⟩ => ⟨j, hb, a, ha, rfl⟩⟩
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Sum.inr_injective h)
  obtain rfl := eq_of_heq h
  exact ⟨ha, hb⟩

/-- The exploration does not depend on the gadget faults. -/
theorem tClo_fillFrag (T R : Finset Loc) (Φ : Finset (Site Lk Le Lg)) :
    W.tClo T R (fillFrag frag Φ) = W.tClo T R Φ := by
  have h : W.TStep T (fillFrag frag Φ) = W.TStep T Φ := by
    funext u v
    simp only [TStep, TActive, ec_mem_fillFrag]
  ext w
  rw [mem_tClo, mem_tClo, h]

/-- **Witnesses with fragile locations**: if all of `T` is bad for the filled faults, every location
of `T` has a faulty fragile location or at least `t + 1` faults in its exRec truncated at `T`. -/
theorem fragile_or_card_of_subset_bad {t : ℕ} {T : Finset Loc} {Ξ : Finset (Site Lk Le Lg)}
    (hT : T ⊆ W.bad t (fillFrag frag Ξ)) {j : Loc} (hj : j ∈ T) :
    (∃ b ∈ frag j, (Site.gad j b : Site Lk Le Lg) ∈ Ξ) ∨ t + 1 ≤ #(Ξ ∩ W.trR T j) := by
  by_cases h : ∃ b ∈ frag j, (Site.gad j b : Site Lk Le Lg) ∈ Ξ
  · exact Or.inl h
  refine Or.inr ((card_inter_trR_of_subset_bad hT hj).trans (card_le_card fun x hx' => ?_))
  obtain ⟨hx, hr⟩ := mem_inter.1 hx'
  refine mem_inter.2 ⟨?_, hr⟩
  rcases x with ⟨k, a⟩ | ⟨j', a⟩
  · exact ec_mem_fillFrag.1 hx
  · obtain rfl : j' = j := gad_mem_trR.1 hr
    exact (gad_mem_fillFrag.1 hx).resolve_right fun h' => h h'.2

/-- **A location outside the explored region is a pivot**, also for the filled faults. -/
theorem subset_bad_insert_iff {t : ℕ} {T : Finset Loc} {Ξ : Finset (Site Lk Le Lg)}
    {x : Site Lk Le Lg} (hx : x ∉ W.tReg T (W.tClo T T Ξ)) :
    T ⊆ W.bad t (fillFrag frag (insert x Ξ)) ↔ T ⊆ W.bad t (fillFrag frag Ξ) := by
  refine subset_bad_congr ?_
  rw [tClo_fillFrag]
  ext s
  rw [mem_inter, mem_inter]
  refine and_congr_left fun hs => ?_
  have hsx : s ≠ x := fun h => hx (h ▸ hs)
  rcases s with ⟨k, a⟩ | ⟨j, a⟩
  · exact ec_mem_fillFrag.trans ((mem_insert.trans (or_iff_right hsx)).trans ec_mem_fillFrag.symm)
  · refine gad_mem_fillFrag.trans (Iff.trans ?_ gad_mem_fillFrag.symm)
    refine or_congr (mem_insert.trans (or_iff_right hsx)) (and_congr_right fun _ =>
      exists_congr fun b => and_congr_right fun _ => mem_insert.trans (or_iff_right fun h => hx ?_))
    obtain ⟨w, hw, hm⟩ := mem_biUnion.1 hs
    exact mem_biUnion.2 ⟨w, hw, h ▸ gad_mem_trR.2 (gad_mem_trR.1 hm)⟩

variable (κ : Loc → ℕ)

variable (ρ frag) in
open Classical in
/-- The weight of the faults in the truncated exRec of a location of `T`: one fragile fault at its
rate, or at least `κ j` faults at twice their rates. -/
noncomputable def fragWt (j : Loc) (Y : Finset (Site Lk Le Lg)) : ℝ :=
  if κ j ≤ #Y then ∏ x ∈ Y, 2 * ρ x else
    ∑ b ∈ frag j, if Y = {Site.gad j b} then ρ (Site.gad j b) else 0

omit [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] in
theorem fragWt_nonneg (hρ : ∀ x, 0 ≤ ρ x) (j : Loc) (Y : Finset (Site Lk Le Lg)) :
    0 ≤ fragWt frag ρ κ j Y := by
  unfold fragWt
  split_ifs
  · exact prod_nonneg fun x _ => mul_nonneg zero_le_two (hρ x)
  · exact sum_nonneg fun b _ => by split_ifs <;> [exact hρ _; exact le_rfl]

variable (W frag ρ) in
/-- **The rate of a location with fragile gadget locations**: the rates of its fragile locations,
and the sets of at least `κ j` faults of its exRec at four times their rates. -/
noncomputable def fragRateC (j : Loc) : ℝ :=
  ∑ b ∈ frag j, ρ (Site.gad j b) +
    ∑ Y ∈ (W.exRec j fun _ => false).powerset with κ j ≤ #Y, ∏ x ∈ Y, 4 * ρ x

omit [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)] in
theorem fragRateC_nonneg (hρ : ∀ x, 0 ≤ ρ x) (j : Loc) : 0 ≤ W.fragRateC frag ρ κ j :=
  add_nonneg (sum_nonneg fun _ _ => hρ _)
    (sum_nonneg fun _ _ => prod_nonneg fun x _ => mul_nonneg (by norm_num) (hρ x))

variable (W frag ρ) in
/-- **The rate of a location with fragile gadget locations**: the rates of its fragile locations,
and the pairs of faults of its exRec at four times their rates. -/
noncomputable def fragRate (j : Loc) : ℝ :=
  ∑ b ∈ frag j, ρ (Site.gad j b) +
    ∑ Y ∈ (W.exRec j fun _ => false).powerset with 2 ≤ #Y, ∏ x ∈ Y, 4 * ρ x

omit [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)] in
theorem fragRate_nonneg (hρ : ∀ x, 0 ≤ ρ x) (j : Loc) : 0 ≤ W.fragRate frag ρ j :=
  add_nonneg (sum_nonneg fun _ _ => hρ _)
    (sum_nonneg fun _ _ => prod_nonneg fun x _ => mul_nonneg (by norm_num) (hρ x))

/-- **The representation of "all of `T` is bad" with fragile locations** (Gottesman, Lemma 15.7,
eqs. (15.79)-(15.90), Procedure 14.1), for a code correcting `t` errors: let `κ j` be at most
`t + 1`, and at most `2` at the locations with fragile gadget locations. At rates `ρ` for which the
product of `1 + 4 ρ` over every exRec is at most `2`, it has the cost `∏_T fragRateC`. -/
theorem hasRepW_subset_badFragC {t : ℕ} (hκ : ∀ j, κ j ≤ t + 1)
    (hκ2 : ∀ j, (frag j).Nonempty → κ j ≤ 2) (hρ : ∀ x, 0 ≤ ρ x)
    (hs : ∀ j, ∏ x ∈ W.exRec (Le := Le) (Lg := Lg) j fun _ => false, (1 + 4 * ρ x) ≤ 2)
    (T : Finset Loc) :
    AmplitudeRep.HasRepW ρ univ
      (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.bad t (fillFrag frag Φ) then 1 else 0)
      (∏ j ∈ T, W.fragRateC frag ρ κ j) := by
  classical
  have h4 : ∀ x, 0 ≤ 4 * ρ x := fun x => mul_nonneg (by norm_num) (hρ x)
  have h2 : ∀ x, 0 ≤ 2 * ρ x := fun x => mul_nonneg (by norm_num) (hρ x)
  have hg := fragWt_nonneg (frag := frag) κ hρ
  -- the count of the explored fault sets
  have hle : ∀ v (Y : Finset (Site Lk Le Lg)), (2 : ℝ) ^ #(W.outAct T v Y) * ∏ x ∈ Y, 2 * ρ x ≤
      ∏ x ∈ Y, 4 * ρ x := by
    intro v Y
    have h1 : ∏ x ∈ Y, 4 * ρ x = 2 ^ #Y * ∏ x ∈ Y, 2 * ρ x := by
      rw [← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun x _ => by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
      ((card_outAct_le T v Y).trans (card_le_card inter_subset_left))) (prod_nonneg fun x _ => h2 x)
  have hsum : ∀ v, ∑ Y ∈ (W.trR T v).powerset, ∏ x ∈ Y, 4 * ρ x ≤ 2 := by
    intro v
    rw [← prod_one_add]
    refine le_trans ?_ (hs v)
    exact prod_le_prod_of_subset_of_one_le₀ (trR_subset_full T v)
      (fun x _ => by linarith [h4 x]) fun x _ _ => by linarith [h4 x]
  have hexp := W.explW_le (T := T) (g := fragWt frag ρ κ) (y := fun x => 2 * ρ x)
    (P := W.fragRateC frag ρ κ) one_le_two (fragRateC_nonneg κ hρ) hg h2
    (fun v _ => (sum_le_sum fun Y _ => hle v Y).trans (hsum v)) (fun v _ => ?_) T
  swap
  · rw [← sum_filter_add_sum_filter_not (W.trR T v).powerset (κ v ≤ #·), add_comm]
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ Y ∈ (W.trR T v).powerset with ¬κ v ≤ #Y,
              ∑ b ∈ frag v, if Y = {Site.gad v b} then ρ (Site.gad v b) else 0 := by
            refine sum_le_sum fun Y hY => ?_
            rw [fragWt, ite_eq_right (mem_filter.1 hY).2, mul_sum]
            refine sum_le_sum fun b _ => ?_
            split_ifs with h
            · have h0 : W.outAct T v Y = ∅ := by
                refine eq_empty_of_forall_notMem fun c hc => ?_
                obtain ⟨k, -, ⟨-, a, ha⟩, -⟩ := mem_outAct.1 hc
                rw [h, mem_singleton] at ha
                exact Sum.inl_ne_inr ha
              rw [h0, card_empty, pow_zero, one_mul]
            · rw [mul_zero]
        _ = ∑ b ∈ frag v, ∑ Y ∈ (W.trR T v).powerset with ¬κ v ≤ #Y,
              if Y = {Site.gad v b} then ρ (Site.gad v b) else 0 := sum_comm
        _ ≤ _ := sum_le_sum fun b _ => by
            rw [sum_ite_eq']
            split_ifs <;> [exact le_rfl; exact hρ _]
    · refine (sum_le_sum fun Y hY => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (filter_subset_filter _ (powerset_mono.2 (trR_subset_full T v)))
        fun Y _ _ => prod_nonneg fun x _ => h4 x)
      rw [fragWt, ite_eq_left (mem_filter.1 hY).2]
      exact hle v Y
  rw [filter_false_of_mem fun j hj h => h hj, filter_true_of_mem fun j hj => hj, card_empty,
    pow_zero, one_mul] at hexp
  -- the Möbius coefficients
  refine (AmplitudeRep.hasRepW_of_moebius hρ _ (fun Φ => by split_ifs <;> simp)
    (fun Υ => if Υ ⊆ W.tReg T (W.tClo T T Υ) then
      W.explWt T (fragWt frag ρ κ) (fun x => 2 * ρ x) T Υ else 0)
    (fun Υ => by split_ifs <;> [exact explWt_nonneg hg h2 _ _; exact le_rfl]) fun Υ => ?_).mono
    subset_rfl (le_of_eq_of_le (sum_filter _ _).symm hexp)
  by_cases hsub : Υ ⊆ W.tReg T (W.tClo T T Υ)
  swap
  · right; left
    obtain ⟨x, hxΥ, hx⟩ := not_subset.mp hsub
    refine ⟨x, hxΥ, fun Ξ hΞ => ?_⟩
    have hxR : x ∉ W.tReg T (W.tClo T T Ξ) := fun h =>
      hx (tReg_mono (tClo_mono (hΞ.trans (erase_subset x Υ))) h)
    simp only [subset_bad_insert_iff hxR]
  by_cases hw : ∀ j ∈ T, (∃ b ∈ frag j, (Site.gad j b : Site Lk Le Lg) ∈ Υ) ∨
      κ j ≤ #(Υ ∩ W.trR T j)
  swap
  · left
    push Not at hw
    obtain ⟨j, hj, h1, h3⟩ := hw
    intro Ξ hΞ
    refine ite_eq_right_iff.mpr fun hT => ?_
    rcases fragile_or_card_of_subset_bad hT hj with ⟨b, hb, h⟩ | h
    · exact absurd (hΞ h) (h1 b hb)
    · exact absurd ((hκ j).trans (h.trans (card_le_card (inter_subset_inter_right hΞ))))
        (not_le.mpr h3)
  right; right
  rw [ite_eq_left hsub]
  set F := Υ.filter fun x => ∃ j ∈ T, Υ ∩ W.trR T j = {x} with hF
  refine ⟨F, filter_subset _ _, fun Ξ hΞ hFΞ => ?_, ?_⟩
  · refine ite_eq_right_iff.mpr fun hT => ?_
    obtain ⟨x, hx, hxΞ⟩ := not_subset.1 hFΞ
    obtain ⟨-, j, hj, hjx⟩ := mem_filter.1 hx
    have h0 : Ξ ∩ W.trR T j = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have hz' := inter_subset_inter_right hΞ hz
      rw [hjx, mem_singleton] at hz'
      exact hxΞ (hz' ▸ (mem_inter.1 hz).1)
    rcases fragile_or_card_of_subset_bad hT hj with ⟨b, -, h⟩ | h
    · exact absurd (mem_inter.2 ⟨h, gad_mem_trR.2 rfl⟩) (h0 ▸ notMem_empty _)
    · rw [h0, card_empty] at h
      omega
  -- the weight of the explored set
  set c : Site Lk Le Lg → ℝ := fun x => (if x ∈ F then 1 else 2) * ρ x with hc
  have hc0 : ∀ x, 0 ≤ c x := fun x => mul_nonneg (by split_ifs <;> norm_num) (hρ x)
  have hc2 : ∀ x, c x ≤ 2 * ρ x := fun x =>
    mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (hρ x)
  have hcΥ : 2 ^ (#Υ - #F) * ∏ x ∈ Υ, ρ x = ∏ x ∈ Υ, c x := by
    have hF' : Υ.filter (· ∉ F) = Υ \ F := by
      ext x
      rw [mem_filter, mem_sdiff]
    rw [hc, prod_mul_distrib, prod_ite, prod_const_one, one_mul, prod_const, hF',
      card_sdiff_of_subset (filter_subset _ _)]
  have hd : (T : Set Loc).PairwiseDisjoint fun j => Υ ∩ W.trR T j := by
    intro i hi j hj hij
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    rcases le_total (W.rk i) (W.rk j) with h | h
    · exact disjoint_trR hj hij h
    · exact (disjoint_trR hi hij.symm h).symm
  have hTT : T.filter (· ∈ T) = T := filter_true_of_mem fun _ h => h
  rw [hcΥ, explWt, hTT, ← prod_inter_mul_prod_sdiff Υ (T.biUnion (W.trR T)), inter_biUnion,
    prod_biUnion hd]
  refine mul_le_mul (prod_le_prod₀ (fun j _ => prod_nonneg fun x _ => hc0 x) fun j hj => ?_)
    (prod_le_prod₀ (fun x _ => hc0 x) fun x _ => hc2 x) (prod_nonneg fun x _ => hc0 x)
    (prod_nonneg fun j _ => hg _ _)
  unfold fragWt
  split_ifs with h
  · exact prod_le_prod₀ (fun x _ => hc0 x) fun x _ => hc2 x
  · obtain ⟨b, hb, hbΥ⟩ := (hw j hj).resolve_right h
    have hκj := hκ2 j ⟨b, hb⟩
    have h1 : Υ ∩ W.trR T j = {Site.gad j b} :=
      eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨hbΥ, gad_mem_trR.2 rfl⟩, fun x hx =>
        card_le_one.1 (by omega) x hx _ (mem_inter.2 ⟨hbΥ, gad_mem_trR.2 rfl⟩)⟩
    have h2 : (Site.gad j b : Site Lk Le Lg) ∈ F := mem_filter.2 ⟨hbΥ, j, hj, h1⟩
    rw [h1, prod_singleton, hc]
    simp only [h2, ite_true, one_mul]
    refine le_trans ?_ (single_le_sum (f := fun b' => if ({Site.gad j b} : Finset (Site Lk Le Lg)) =
      {Site.gad j b'} then ρ (Site.gad j b') else 0)
      (fun b' _ => by split_ifs <;> [exact hρ _; exact le_rfl]) hb)
    rw [ite_eq_left rfl]

omit κ in
/-- **The representation of "all of `T` is bad" with fragile locations** for a code correcting one
error (`hasRepW_subset_badFragC`), with the cost `∏_T fragRate`. -/
theorem hasRepW_subset_badFrag (hρ : ∀ x, 0 ≤ ρ x)
    (hs : ∀ j, ∏ x ∈ W.exRec (Le := Le) (Lg := Lg) j fun _ => false, (1 + 4 * ρ x) ≤ 2)
    (T : Finset Loc) :
    AmplitudeRep.HasRepW ρ univ
      (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.bad 1 (fillFrag frag Φ) then 1 else 0)
      (∏ j ∈ T, W.fragRate frag ρ j) :=
  hasRepW_subset_badFragC (fun _ => 2) (fun _ => le_rfl) (fun _ _ => le_rfl) hρ hs T

end Frag

end DagExRec.Wiring
