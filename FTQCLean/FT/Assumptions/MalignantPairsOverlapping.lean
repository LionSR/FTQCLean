/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.MalignantPairsAmplitude
import FTQCLean.FT.Tower.CoherentExactCoeff

/-!
# AGP Lemma 10 for overlapping truncated exRecs and exact-coefficient coherent rates

This file extends `FTQCLean.FT.Assumptions.MalignantPairsAmplitude` and
`FTQCLean.FT.Tower.CoherentExactCoeff` in two tightly linked directions:

1. **AGP Lemma 10 for overlapping truncated multi-block exRecs and multi-level towers, with exact
   leading coefficients** (Aliferis–Gottesman–Preskill, arXiv:quant-ph/0504218v3, §11.5,
   eqs. (78)–(79); completing steps 2–3 of `docs/research/coherent_exact_coefficients.md`).
   `MalignantPairsAmplitude.lean` proved eqs. (78)–(79) only for pairwise disjoint Recs and at a
   single level, leaving overlapping exRecs ("the argument also works for overlapping rectangles",
   stated without proof by AGP) and multi-level recursion open.
   We generalize the exploration-and-exact-pivot-count argument of `CoherentExactCoeff.lean`
   (`AmplitudeRep.hasRep_of_pivot_card`) to any monotone local badness criterion
   `Crit : Loc → Finset Site → Prop` under Procedure 14.1 (`DagExRec.Wiring.badCrit`,
   `exactSumCrit_le`, `norm_sum_superset_badCrit_le`, `isLocallyBounded_badCrit`), and instantiate
   it with malignant `(t + 1)`-sets plus `(t + 2)`-sets (`AGPLemma10.MalSetCrit`; `t = 1` is AGP's
   malignant pairs plus triples).
   For overlapping truncated multi-block exRecs of size at most `A`, at most `B` malignant
   `(t + 1)`-sets per exRec, and any `K ≥ 1` with `(1 + 2 K q) ^ A ≤ K`, we obtain:
   * `AGPLemma10.norm_sum_superset_badMalSet_le` and `AGPLemma10.norm_sum_superset_badMal_le`:
     `‖∑_{T ⊆ badMal Φ} W_Φ‖ ≤ overlapRate A B t K q ^ |T|`, where
     `overlapRate A B t K q =`
     `(B (K q)^{t + 1} + C(A, t + 2) (K q)^{t + 2} (1 + K q)^{A-(t+2)}) (1 + K q)^A`;
   * `AGPLemma10.isLocallyBounded_push_malSet`, `AGPLemma10.norm_sum_fiber_ne_le_of_malSet`,
     `AGPLemma10.exists_level_norm_le_of_malSet`: multi-level recursive threshold theorem for any
     tower whose levels satisfy the malignant-set bound;
   * `AGPLemma10.exists_level_norm_le_agp35235`: for AGP's 7-qubit exRec parameters `A = 490`,
     `B = 35235` (`t = 1`), choosing `K = 1028 / 1000` and `M = 1014 / 1000` gives an overlapping
     multi-level non-Markovian threshold exceeding `1 / 38400` (`≈ 2.604 × 10⁻⁵`, within 9% of
     AGP's nonoverlapping `1 / 35235`, exceeding the proved Pauli-stochastic `1 / 38923` in
     `AGP.statDist_le`, and > 92× above counting all pairs at Gottesman's eq. (15.66) rate).

2. **Exact-coefficient `K`-optimized thresholds for the repetition-code coherent tower**
   (Gottesman, *Surviving as a Quantum Computer in a Classical World*, §15.8.3, Lemma 15.7 and
   Theorem 15.5). Wiring `CoherentExactCoeff.norm_sum_superset_bad_le_exactRate` directly into
   `BitTower` / `CoherentTower`:
   * `CoherentTower.exists_level_wrongProb_three_exact`: the 3-bit repetition code (`t = 1`,
     `A = 27`) tolerates every coherent non-Markovian amplitude `< 1 / 521` (21.5× above
     `1 / 11232` in `CoherentTruncated.exists_level_wrongProb_three`);
   * `CoherentTower.exists_level_wrongProb_seven_exact`: the 7-bit repetition code (`t = 3`,
     `A = 63`) tolerates every amplitude `≤ 1 / 350` (2.0× above `1 / 700` in
     `CoherentTruncated.exists_level_wrongProb_seven_trunc`).

## Restrictions

* For `AGPLemma10.badMalSet` / `badMal`, the malignant `(t + 1)`-sets `M j` are given as data
  (subsets of the untruncated exRec of `j`); verifying which pairs are malignant in a concrete
  Hilbert-space quantum circuit decoder is not part of this module.
* The criterion `Crit j S` depends only on the truncated fault set `S`, not directly on the cut
  function `cut`.
-/

open Finset

/-! ## Part 1: exact-coefficient exploration for general monotone local criteria -/

section RootSumCrit

/-- **Exact-count root sum for any predicate `P`**:
`∑_{Y₁ ⊆ B} #{Ξ ⊆ Y₁ : P Ξ} y ^ |Y₁| ≤ (∑_{Ξ ⊆ B, P Ξ} y ^ |Ξ|) (1 + y) ^ |B|`. -/
theorem sum_rootSubCrit_le {S : Type*} (B : Finset S) (P : Finset S → Prop) [DecidablePred P]
    {y : ℝ} (hy : 0 ≤ y) :
    ∑ Y₁ ∈ B.powerset, (#(Y₁.powerset.filter P) : ℝ) * y ^ #Y₁ ≤
      (∑ Ξ ∈ B.powerset.filter P, y ^ #Ξ) * (1 + y) ^ #B := by
  classical
  have hswap : ∑ Y₁ ∈ B.powerset, (#(Y₁.powerset.filter P) : ℝ) * y ^ #Y₁ =
      ∑ Ξ ∈ B.powerset.filter P, ∑ Y₁ ∈ B.powerset.filter (Ξ ⊆ ·), y ^ #Y₁ := by
    have hc : ∀ Y₁ ∈ B.powerset, (#(Y₁.powerset.filter P) : ℝ) * y ^ #Y₁ =
        ∑ _Ξ ∈ Y₁.powerset.filter P, y ^ #Y₁ := fun Y₁ _ => by
      rw [sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hc]
    exact sum_comm' fun Y₁ Ξ => by
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hY, hΞ, hP⟩; exact ⟨⟨hY, hΞ⟩, hΞ.trans hY, hP⟩
      · rintro ⟨⟨hY, hΞ⟩, -, hP⟩; exact ⟨hY, hΞ, hP⟩
  rw [hswap]
  have hin : ∀ Ξ ∈ B.powerset.filter P,
      ∑ Y₁ ∈ B.powerset.filter (Ξ ⊆ ·), y ^ #Y₁ ≤ y ^ #Ξ * (1 + y) ^ #B := by
    intro Ξ _
    have hsplit : ∀ Y₁ ∈ B.powerset.filter (Ξ ⊆ ·), y ^ #Y₁ = y ^ #Ξ * y ^ #(Y₁ \ Ξ) := by
      intro Y₁ hY₁
      have hΞ := (mem_filter.mp hY₁).2
      rw [← pow_add, card_sdiff_of_subset hΞ, Nat.add_sub_cancel' (card_le_card hΞ)]
    rw [sum_congr rfl hsplit, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hy _)
    rw [← sum_powerset_pow B y, ← sum_image (g := fun Y₁ => Y₁ \ Ξ) (f := fun Z => y ^ #Z)
      fun Y₁ hY₁ Y₂ hY₂ h => ?_]
    · refine sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => pow_nonneg hy _
      obtain ⟨Y₁, hY₁, rfl⟩ := mem_image.mp hZ
      exact mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hY₁).1))
    · have h1 := (mem_filter.mp hY₁).2
      have h2 := (mem_filter.mp hY₂).2
      simp only at h
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, h]
  refine (sum_le_sum hin).trans ?_
  rw [← sum_mul]

end RootSumCrit

namespace DagExRec.Wiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : Wiring Loc Lk)

section BadCritDef

variable [DecidableEq Loc]
  (Crit : Loc → Finset (Site Lk Le Lg) → Prop) [∀ j S, Decidable (Crit j S)]

/-- **Procedure 14.1 with a local fault-set criterion `Crit`**: location `j` is bad when the
faults in its truncated exRec satisfy `Crit j`. -/
def badCrit [Fintype Loc] (Φ : Finset (Site Lk Le Lg)) : Finset Loc :=
  W.badBy (fun j _ S => Crit j S) Φ

/-- The truncation decided by Procedure 14.1 under the criterion `Crit`. -/
def cutCrit (Φ : Finset (Site Lk Le Lg)) (j : Loc) : Lk → Bool :=
  W.cutBy (fun j _ S => Crit j S) Φ j

variable {W Crit}

theorem mem_badCrit_iff [Fintype Loc] {Φ : Finset (Site Lk Le Lg)} {j : Loc} :
    j ∈ W.badCrit Crit Φ ↔ Crit j (W.faultsIn Φ j (W.cutCrit Crit Φ j)) :=
  W.mem_badBy_iff

theorem cutCrit_eq_of_iff [Fintype Loc] {Ξ Ξ' : Finset (Site Lk Le Lg)} {w : Loc} {k : Lk}
    (hp : W.prod k = w) (h : W.cons k ∈ W.badCrit Crit Ξ' ↔ W.cons k ∈ W.badCrit Crit Ξ) :
    W.cutCrit Crit Ξ' w k = W.cutCrit Crit Ξ w k := by
  rw [cutCrit, cutCrit, W.cutBy_of_prod_eq hp, W.cutBy_of_prod_eq hp]
  rw [badCrit, badCrit, W.mem_badBy_iff_flagBy, W.mem_badBy_iff_flagBy] at h
  exact Bool.eq_iff_iff.mpr h

end BadCritDef

section BadCritTheory

variable {W} [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]
  [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]
  (Crit : Loc → Finset (Site Lk Le Lg) → Prop) [∀ j S, Decidable (Crit j S)]

/-- **Badness under any local fault-set criterion depends only on the explored region.** -/
theorem mem_badCrit_congr {T : Finset Loc} {Ξ Ξ' : Finset (Site Lk Le Lg)}
    (h : Ξ' ∩ W.tReg T (W.tClo T T Ξ) = Ξ ∩ W.tReg T (W.tClo T T Ξ)) {w : Loc}
    (hw : w ∈ W.tClo T T Ξ) : w ∈ W.badCrit Crit Ξ' ↔ w ∈ W.badCrit Crit Ξ := by
  set D := W.tClo T T Ξ with hD
  have hTD : T ⊆ D := subset_tClo T T Ξ
  have hmem : ∀ {u}, u ∈ D → ∀ x ∈ W.exRec (Le := Le) (Lg := Lg) u (fun _ => false),
      (x ∈ Ξ' ↔ x ∈ Ξ) := by
    intro u hu x hx
    have hx' := full_subset_tReg hTD hu hx
    constructor
    · intro h'
      exact (mem_inter.mp (h ▸ mem_inter.mpr ⟨h', hx'⟩)).1
    · intro h'
      exact (mem_inter.mp (h.symm ▸ mem_inter.mpr ⟨h', hx'⟩)).1
  suffices key : ∀ n, ∀ w ∈ D, W.depth - W.rk w = n →
      (w ∈ W.badCrit Crit Ξ' ↔ w ∈ W.badCrit Crit Ξ) from key _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  have hcut : ∀ (k : Lk) (a : Le), W.prod k = w → (Site.ec k a : Site Lk Le Lg) ∈ Ξ →
      W.cutCrit Crit Ξ' w k = W.cutCrit Crit Ξ w k := by
    intro k a hp ha
    refine cutCrit_eq_of_iff hp ?_
    have hrk := W.rk_lt k
    rw [hp] at hrk
    have hd := W.rk_lt_depth (W.cons k)
    have hc : W.cons k ∈ D := by
      by_cases hcT : W.cons k ∈ T
      · exact hTD hcT
      · exact tClo_step hw hp ⟨hcT, a, ha⟩
    exact ih _ (by omega) _ hc rfl
  rw [mem_badCrit_iff, mem_badCrit_iff]
  suffices hfe :
      W.faultsIn Ξ' w (W.cutCrit Crit Ξ' w) = W.faultsIn Ξ w (W.cutCrit Crit Ξ w) by rw [hfe]
  ext x
  simp only [faultsIn, mem_filter]
  by_cases hfull : W.inExRec w (fun _ => false) x = true
  · have hx := hmem hw x (W.mem_exRec.mpr hfull)
    by_cases hxΞ : x ∈ Ξ
    · have hxΞ' := hx.mpr hxΞ
      simp only [hxΞ, hxΞ', true_and]
      rcases x with ⟨k, a⟩ | ⟨j', a⟩
      · rw [show (Sum.inl (k, a) : Site Lk Le Lg) = Site.ec k a from rfl,
          inExRec_ec, inExRec_ec]
        by_cases hp : W.prod k = w
        · rw [hcut k a hp hxΞ]
        · simp [hp]
      · rw [show (Sum.inr ⟨j', a⟩ : Site Lk Le Lg) = Site.gad j' a from rfl,
          inExRec_gad, inExRec_gad]
    · have : x ∉ Ξ' := fun h' => hxΞ (hx.mp h')
      simp [hxΞ, this]
  · have h1 : ∀ cut, W.inExRec w cut x ≠ true := fun cut h' => hfull (W.inExRec_mono h')
    simp [h1]

/-- **"All of `T` is bad" under `Crit` depends only on the explored region.** -/
theorem subset_badCrit_congr {T : Finset Loc} {Ξ Ξ' : Finset (Site Lk Le Lg)}
    (h : Ξ' ∩ W.tReg T (W.tClo T T Ξ) = Ξ ∩ W.tReg T (W.tClo T T Ξ)) :
    T ⊆ W.badCrit Crit Ξ' ↔ T ⊆ W.badCrit Crit Ξ :=
  forall₂_congr fun _ hj => mem_badCrit_congr Crit h (subset_tClo T T Ξ hj)

/-- **Witnesses**: for a monotone criterion `Crit`, if all of `T` is bad then every `j ∈ T`
satisfies `Crit j` on its exRec truncated at `T`. -/
theorem crit_inter_trR_of_subset_badCrit
    (hmono : ∀ j S S', S ⊆ S' → Crit j S → Crit j S')
    {T : Finset Loc} {Ξ : Finset (Site Lk Le Lg)}
    (hT : T ⊆ W.badCrit Crit Ξ) {j : Loc} (hj : j ∈ T) :
    Crit j (Ξ ∩ W.trR T j) := by
  refine hmono j _ _ (fun x hx => ?_) (mem_badCrit_iff.mp (hT hj))
  obtain ⟨hxΞ, hin⟩ := mem_filter.mp hx
  refine mem_inter.mpr ⟨hxΞ, W.mem_exRec.mpr (W.inExRec_anti (fun k hk => ?_) hin)⟩
  obtain ⟨hp, hc⟩ := of_decide_eq_true hk
  exact W.cutBy_eq_true_iff.mpr ⟨hp, hT hc⟩

omit [(j : Loc) → (S : Finset (Site Lk Le Lg)) → Decidable (Crit j S)] in
/-- The explored fault sets from roots `R` whose roots in `T` satisfy `Crit` on their
`T`-truncated exRecs. -/
noncomputable def explFamCrit (T R : Finset Loc) : Finset (Finset (Site Lk Le Lg)) :=
  haveI := Classical.decPred fun Y : Finset (Site Lk Le Lg) =>
    Y ⊆ W.tReg T (W.tClo T R Y) ∧ ∀ j ∈ R, j ∈ T → Crit j (Y ∩ W.trR T j)
  univ.filter fun Y => Y ⊆ W.tReg T (W.tClo T R Y) ∧ ∀ j ∈ R, j ∈ T → Crit j (Y ∩ W.trR T j)

omit [(j : Loc) → (S : Finset (Site Lk Le Lg)) → Decidable (Crit j S)] in
theorem mem_explFamCrit {T R : Finset Loc} {Y : Finset (Site Lk Le Lg)} :
    Y ∈ W.explFamCrit Crit T R ↔
      Y ⊆ W.tReg T (W.tClo T R Y) ∧ ∀ j ∈ R, j ∈ T → Crit j (Y ∩ W.trR T j) := by
  unfold explFamCrit
  simp

omit [(j : Loc) → (S : Finset (Site Lk Le Lg)) → Decidable (Crit j S)] in
/-- The subsets of `Y` satisfying `Crit` in the truncated exRec of every root of `R` in `T`. -/
noncomputable def goodSubCrit (T R : Finset Loc) (Y : Finset (Site Lk Le Lg)) : ℕ :=
  haveI := Classical.decPred fun Ξ : Finset (Site Lk Le Lg) =>
    ∀ j ∈ R, j ∈ T → Crit j (Ξ ∩ W.trR T j)
  #(Y.powerset.filter fun Ξ => ∀ j ∈ R, j ∈ T → Crit j (Ξ ∩ W.trR T j))

omit [(j : Loc) → (S : Finset (Site Lk Le Lg)) → Decidable (Crit j S)] in
/-- The two-weight exact-coefficient count `∑_{Y explored from R} goodSubCrit(Y) q ^ |Y|`. -/
noncomputable def exactSumCrit (T R : Finset Loc) (q : ℝ) : ℝ :=
  ∑ Y ∈ W.explFamCrit Crit T R, (W.goodSubCrit Crit T R Y : ℝ) * q ^ #Y

/-- The local subset count at a root: subsets of `Y₁` satisfying `Q` if `P`, else all `2 ^ |Y₁|`.
-/
noncomputable def rootSubCrit (P : Prop) (Q : Finset (Site Lk Le Lg) → Prop)
    (Y₁ : Finset (Site Lk Le Lg)) : ℕ :=
  haveI := Classical.decPred fun Ξ : Finset (Site Lk Le Lg) => P → Q Ξ
  #(Y₁.powerset.filter fun Ξ => P → Q Ξ)

omit [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]
  [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)] in
theorem rootSubCrit_of_pos {P : Prop} {Q : Finset (Site Lk Le Lg) → Prop} [DecidablePred Q]
    (hP : P) (Y₁ : Finset (Site Lk Le Lg)) :
    rootSubCrit P Q Y₁ = #(Y₁.powerset.filter Q) := by
  classical
  unfold rootSubCrit
  congr 1
  ext Ξ
  simp [hP]

omit [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]
  [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)] in
theorem rootSubCrit_of_neg {P : Prop} {Q : Finset (Site Lk Le Lg) → Prop} (hP : ¬P)
    (Y₁ : Finset (Site Lk Le Lg)) :
    rootSubCrit P Q Y₁ = 2 ^ #Y₁ := by
  classical
  simp [rootSubCrit, hP]

omit [(j : Loc) → (S : Finset (Site Lk Le Lg)) → Decidable (Crit j S)] in
theorem exactSumCrit_empty_le (T : Finset Loc) (x : ℝ) :
    W.exactSumCrit Crit T ∅ x ≤ 1 := by
  classical
  have hsub : W.explFamCrit Crit T ∅ ⊆ {∅} := by
    intro Y hY
    have h := (mem_explFamCrit Crit).mp hY |>.1
    have hcl : W.tClo T ∅ Y = ∅ := eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨r, hr, -⟩ := mem_tClo.mp hw
      exact notMem_empty r hr
    rw [hcl, tReg, biUnion_empty, subset_empty] at h
    simp [h]
  unfold exactSumCrit
  refine (sum_le_sum_of_subset_of_nonneg hsub fun Y hY _ => by
    rw [mem_singleton.mp hY, card_empty, pow_zero]; positivity).trans ?_
  simp [goodSubCrit]

/-- One step of the two-weight exact-coefficient exploration count for an arbitrary criterion
`Crit`. -/
theorem exactSumCrit_le_step {T R : Finset Loc} {v : Loc} (hv : v ∈ R)
    (hmin : ∀ w ∈ R, W.rk v ≤ W.rk w) {x : ℝ} (hx : 0 ≤ x) :
    W.exactSumCrit Crit T R x ≤
      ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset with (v ∈ T → Crit v Y₁),
        (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * x ^ #Y₁ *
          W.exactSumCrit Crit T (R.erase v ∪ W.outAct T v Y₁) x := by
  classical
  set B := W.trR (Le := Le) (Lg := Lg) T v with hBdef
  have hclaim : ∀ Y₁ ⊆ B, ∀ Y₂ : Finset (Site Lk Le Lg), Disjoint Y₂ B →
      Y₁ ∪ Y₂ ∈ W.explFamCrit Crit T R →
        (v ∈ T → Crit v Y₁) ∧
          Y₂ ∈ W.explFamCrit Crit T (R.erase v ∪ W.outAct T v Y₁) := by
    intro Y₁ h1 Y₂ h2 hY
    set Y := Y₁ ∪ Y₂ with hYdef
    have hYB : Y ∩ B = Y₁ := by
      rw [hYdef, union_inter_distrib_right, inter_eq_left.mpr h1,
        disjoint_iff_inter_eq_empty.mp h2, union_empty]
    have hYB' : Y \ B = Y₂ := by
      rw [hYdef, union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h1, empty_union,
        sdiff_eq_self_of_disjoint h2]
    obtain ⟨hY1, hY2⟩ := (mem_explFamCrit Crit).mp hY
    have hact : W.outAct T v Y₁ = W.outAct T v Y := by rw [← hYB, outAct_inter]
    have hR' : ∀ w ∈ R.erase v ∪ W.outAct T v Y₁, w ≠ v ∧ W.rk v ≤ W.rk w := by
      intro w hw
      rcases mem_union.mp hw with hw | hw
      · exact ⟨ne_of_mem_erase hw, hmin w (mem_of_mem_erase hw)⟩
      · have := rk_lt_of_mem_outAct hw
        exact ⟨fun h => by rw [h] at this; omega, this.le⟩
    refine ⟨fun hvT => by rw [← hYB]; exact hY2 v hv hvT, (mem_explFamCrit Crit).mpr ⟨?_, ?_⟩⟩
    · intro y hy
      have hyY : y ∈ Y := mem_union_right _ hy
      have hyB : y ∉ B := disjoint_left.mp h2 hy
      have h3 := tReg_mono (tClo_subset_insert hv Y) (hY1 hyY)
      rw [tReg_insert, ← hact] at h3
      have h4 := (mem_union.mp h3).resolve_left hyB
      have h5 := tReg_mono (tClo_subset_sdiff hR' Y) h4
      rwa [← hBdef, hYB'] at h5
    · intro j hj hjT
      have hjR : j ∈ R.erase v := (mem_union.mp hj).resolve_right fun h =>
        notMem_of_mem_outAct h hjT
      have hjv : v ≠ j := fun h => ne_of_mem_erase hjR h.symm
      have hdisj := disjoint_trR (Le := Le) (Lg := Lg) hjT hjv (hmin j (mem_of_mem_erase hjR))
      have hc := hY2 j (mem_of_mem_erase hjR) hjT
      have heq : Y ∩ W.trR T j = Y₂ ∩ W.trR T j := by
        rw [hYdef, union_inter_distrib_right,
          disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h1), empty_union]
      rwa [heq] at hc
  have hcount : ∀ Y₁ ⊆ B, ∀ Y₂ : Finset (Site Lk Le Lg), Disjoint Y₂ B →
      W.goodSubCrit Crit T R (Y₁ ∪ Y₂) ≤
        rootSubCrit (v ∈ T) (Crit v) Y₁ *
          W.goodSubCrit Crit T (R.erase v ∪ W.outAct T v Y₁) Y₂ := by
    intro Y₁ h1 Y₂ h2
    unfold goodSubCrit rootSubCrit
    rw [← card_product]
    refine card_le_card_of_injOn (fun Ξ => (Ξ ∩ B, Ξ \ B)) ?_ ?_
    · intro Ξ hΞ
      rw [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hΞ
      obtain ⟨hΞY, hc⟩ := hΞ
      simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_powerset]
      refine ⟨⟨fun y hy => ?_, fun hvT => ?_⟩, ⟨fun y hy => ?_, fun j hj hjT => ?_⟩⟩
      · obtain ⟨hyΞ, hyB⟩ := mem_inter.mp hy
        rcases mem_union.mp (hΞY hyΞ) with h | h
        · exact h
        · exact absurd hyB (disjoint_left.mp h2 h)
      · exact hc v hv hvT
      · obtain ⟨hyΞ, hyB⟩ := mem_sdiff.mp hy
        rcases mem_union.mp (hΞY hyΞ) with h | h
        · exact absurd (h1 h) hyB
        · exact h
      · have hjR : j ∈ R.erase v := (mem_union.mp hj).resolve_right fun h =>
          notMem_of_mem_outAct h hjT
        have hjv : v ≠ j := fun h => ne_of_mem_erase hjR h.symm
        have hdisj := disjoint_trR (Le := Le) (Lg := Lg) hjT hjv (hmin j (mem_of_mem_erase hjR))
        have heq : Ξ \ B ∩ W.trR T j = Ξ ∩ W.trR T j := by
          ext y
          simp only [mem_inter, mem_sdiff]
          constructor
          · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨⟨h, fun hB => disjoint_left.mp hdisj hB h'⟩, h'⟩
        rw [heq]
        exact hc j (mem_of_mem_erase hjR) hjT
    · intro Ξ _ Ξ' _ h
      simp only [Prod.mk.injEq] at h
      rw [← sdiff_union_inter Ξ B, ← sdiff_union_inter Ξ' B, h.1, h.2]
  rw [show W.exactSumCrit Crit T R x = ∑ Y ∈ (univ : Finset (Site Lk Le Lg)).powerset,
      if Y ∈ W.explFamCrit Crit T R then (W.goodSubCrit Crit T R Y : ℝ) * x ^ #Y else 0 by
    rw [exactSumCrit, powerset_univ, sum_ite_mem, univ_inter],
    AmplitudeRep.sum_powerset_eq_sum_inter_sdiff univ B, univ_inter, sum_filter]
  refine sum_le_sum fun Y₁ hY₁ => ?_
  have h1 : Y₁ ⊆ B := mem_powerset.mp hY₁
  have hd : ∀ Y₂ ∈ (univ \ B).powerset, Disjoint Y₂ B := fun Y₂ hY₂ =>
    disjoint_of_subset_left (mem_powerset.mp hY₂) sdiff_disjoint
  have hr0 : (0 : ℝ) ≤ rootSubCrit (v ∈ T) (Crit v) Y₁ * x ^ #Y₁ := by positivity
  split_ifs with hc
  · calc ∑ Y₂ ∈ (univ \ B).powerset,
          (if Y₁ ∪ Y₂ ∈ W.explFamCrit Crit T R then
            (W.goodSubCrit Crit T R (Y₁ ∪ Y₂) : ℝ) * x ^ #(Y₁ ∪ Y₂) else 0)
        ≤ ∑ Y₂ ∈ (univ \ B).powerset,
            (if Y₂ ∈ W.explFamCrit Crit T (R.erase v ∪ W.outAct T v Y₁) then
              rootSubCrit (v ∈ T) (Crit v) Y₁ * x ^ #Y₁ *
                ((W.goodSubCrit Crit T (R.erase v ∪ W.outAct T v Y₁) Y₂ : ℝ) * x ^ #Y₂)
              else 0) := by
          refine sum_le_sum fun Y₂ hY₂ => ?_
          split_ifs with hY hY'
          · rw [card_union_of_disjoint (disjoint_of_subset_left h1 (hd Y₂ hY₂).symm), pow_add]
            have hcn : (W.goodSubCrit Crit T R (Y₁ ∪ Y₂) : ℝ) ≤
                rootSubCrit (v ∈ T) (Crit v) Y₁ *
                  W.goodSubCrit Crit T (R.erase v ∪ W.outAct T v Y₁) Y₂ := by
              exact_mod_cast hcount Y₁ h1 Y₂ (hd Y₂ hY₂)
            have hx1 : 0 ≤ x ^ #Y₁ * x ^ #Y₂ := by positivity
            calc (W.goodSubCrit Crit T R (Y₁ ∪ Y₂) : ℝ) * (x ^ #Y₁ * x ^ #Y₂)
                ≤ rootSubCrit (v ∈ T) (Crit v) Y₁ *
                    W.goodSubCrit Crit T (R.erase v ∪ W.outAct T v Y₁) Y₂ *
                    (x ^ #Y₁ * x ^ #Y₂) := mul_le_mul_of_nonneg_right hcn hx1
              _ = _ := by ring
          · exact absurd (hclaim Y₁ h1 Y₂ (hd Y₂ hY₂) hY).2 hY'
          · positivity
          · exact le_rfl
      _ = rootSubCrit (v ∈ T) (Crit v) Y₁ * x ^ #Y₁ * ∑ Y₂ ∈ (univ \ B).powerset ∩
            W.explFamCrit Crit T (R.erase v ∪ W.outAct T v Y₁),
              (W.goodSubCrit Crit T (R.erase v ∪ W.outAct T v Y₁) Y₂ : ℝ) * x ^ #Y₂ := by
          rw [mul_sum, ← sum_ite_mem]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inter_subset_right
            fun _ _ _ => by positivity) hr0
  · refine le_of_eq (sum_eq_zero fun Y₂ hY₂ => ?_)
    rw [ite_eq_right_iff]
    intro hY
    exact absurd (hclaim Y₁ h1 Y₂ (hd Y₂ hY₂) hY).1 hc

/-- **General exact-coefficient exploration count for an arbitrary criterion `Crit`**:
with `K ≥ 1`, `(1 + 2 K x) ^ A ≤ K`, and per-exRec weighted `Crit`-count at most `P₀` (at weight
`K x`), we obtain `exactSumCrit Crit T R x ≤ K ^ |R \ T| (P₀ (1 + K x) ^ A) ^ |R ∩ T|`. -/
theorem exactSumCrit_le (T : Finset Loc) {A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A) {x K P₀ : ℝ} (hx : 0 ≤ x)
    (hK : 1 ≤ K) (hKA : (1 + 2 * K * x) ^ A ≤ K) (hP0 : 0 ≤ P₀)
    (hP : ∀ v ∈ T, ∑ Ξ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset with Crit v Ξ,
      (K * x) ^ #Ξ ≤ P₀)
    (R : Finset Loc) :
    W.exactSumCrit Crit T R x ≤
      K ^ #(R.filter (· ∉ T)) * (P₀ * (1 + K * x) ^ A) ^ #(R.filter (· ∈ T)) := by
  classical
  set P : ℝ := P₀ * (1 + K * x) ^ A with hPdef
  have hK0 : 0 ≤ K := by linarith
  have hKx : 0 ≤ K * x := mul_nonneg hK0 hx
  have hPnn : 0 ≤ P := by positivity
  have hB : ∀ v, #(W.trR (Le := Le) (Lg := Lg) T v) ≤ A := fun v =>
    (card_le_card (trR_subset_full T v)).trans (hA v)
  set M := Fintype.card Lk + 1 with hM
  obtain ⟨μ, hμ⟩ : ∃ μ : Finset Loc → ℕ, ∀ R, μ R = ∑ w ∈ R, M ^ (W.depth - W.rk w) :=
    ⟨_, fun _ => rfl⟩
  suffices H : ∀ n R, μ R = n → W.exactSumCrit Crit T R x ≤
      K ^ #(R.filter (· ∉ T)) * P ^ #(R.filter (· ∈ T)) from H _ R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hRn
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simpa using W.exactSumCrit_empty_le Crit T x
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
  have hbound : ∀ Y₁ : Finset (Site Lk Le Lg),
      W.exactSumCrit Crit T (R.erase v ∪ W.outAct T v Y₁) x ≤
        K ^ (#((R.erase v).filter (· ∉ T)) + #Y₁) * P ^ #((R.erase v).filter (· ∈ T)) := by
    intro Y₁
    refine (ih _ (hRn ▸ hdec Y₁) _ rfl).trans ?_
    have hfT : (R.erase v ∪ W.outAct T v Y₁).filter (· ∈ T) = (R.erase v).filter (· ∈ T) := by
      rw [filter_union]
      have : (W.outAct T v Y₁).filter (· ∈ T) = ∅ :=
        filter_false_of_mem fun c hc => notMem_of_mem_outAct hc
      rw [this, union_empty]
    have hfn : #((R.erase v ∪ W.outAct T v Y₁).filter (· ∉ T)) ≤
        #((R.erase v).filter (· ∉ T)) + #Y₁ := by
      rw [filter_union]
      exact (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card (filter_subset _ _)).trans
        ((card_outAct_le T v Y₁).trans (card_le_card inter_subset_left))) _)
    rw [hfT]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hfn) (pow_nonneg hPnn _)
  set a' := #((R.erase v).filter (· ∉ T)) with ha'
  set b' := #((R.erase v).filter (· ∈ T)) with hb'
  refine (W.exactSumCrit_le_step Crit hv hmin hx).trans ?_
  have hterm : ∀ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → Crit v ·),
      (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * x ^ #Y₁ *
        W.exactSumCrit Crit T (R.erase v ∪ W.outAct T v Y₁) x ≤
        K ^ a' * P ^ b' * ((rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * (K * x) ^ #Y₁) := by
    intro Y₁ _
    have h0 : (0 : ℝ) ≤ rootSubCrit (v ∈ T) (Crit v) Y₁ * x ^ #Y₁ := by positivity
    calc (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * x ^ #Y₁ *
          W.exactSumCrit Crit T (R.erase v ∪ W.outAct T v Y₁) x
        ≤ (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * x ^ #Y₁ * (K ^ (a' + #Y₁) * P ^ b') :=
          mul_le_mul_of_nonneg_left (hbound Y₁) h0
      _ = K ^ a' * P ^ b' * ((rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * (K * x) ^ #Y₁) := by
          rw [pow_add, mul_pow]; ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  by_cases hvT : v ∈ T
  · have ha : a' = #(R.filter (· ∉ T)) := by
      rw [ha', filter_erase, erase_eq_of_notMem (by simp [hvT])]
    have hb : b' + 1 = #(R.filter (· ∈ T)) := by
      rw [hb', filter_erase, card_erase_add_one (mem_filter.mpr ⟨hv, hvT⟩)]
    have hs : ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → Crit v ·),
        (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * (K * x) ^ #Y₁ ≤ P := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => by positivity).trans ?_
      simp only [rootSubCrit_of_pos hvT]
      refine (sum_rootSubCrit_le _ (Crit v) hKx).trans ?_
      have h2 : (1 + K * x) ^ #(W.trR (Le := Le) (Lg := Lg) T v) ≤ (1 + K * x) ^ A :=
        pow_le_pow_right₀ (by linarith) (hB v)
      rw [hPdef]
      exact mul_le_mul (hP v hvT) h2 (by positivity) hP0
    rw [← ha, ← hb, pow_succ]
    calc K ^ a' * P ^ b' * ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter
          (v ∈ T → Crit v ·), (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * (K * x) ^ #Y₁ ≤
            K ^ a' * P ^ b' * P :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = K ^ a' * (P ^ b' * P) := by ring
  · have ha : a' + 1 = #(R.filter (· ∉ T)) := by
      rw [ha', filter_erase, card_erase_add_one (mem_filter.mpr ⟨hv, hvT⟩)]
    have hb : b' = #(R.filter (· ∈ T)) := by
      rw [hb', filter_erase, erase_eq_of_notMem (by simp [hvT])]
    have hs : ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → Crit v ·),
        (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * (K * x) ^ #Y₁ ≤ K := by
      have hr : ∀ Y₁ : Finset (Site Lk Le Lg),
          (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * (K * x) ^ #Y₁ = (2 * K * x) ^ #Y₁ := fun Y₁ => by
        rw [rootSubCrit_of_neg hvT]
        push_cast; ring
      rw [filter_true_of_mem fun Y₁ _ h => absurd h hvT, sum_congr rfl fun Y₁ _ => hr Y₁,
        sum_powerset_pow]
      exact (pow_le_pow_right₀ (by nlinarith) (hB v)).trans hKA
    rw [← ha, ← hb, pow_succ]
    calc K ^ a' * P ^ b' * ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter
          (v ∈ T → Crit v ·), (rootSubCrit (v ∈ T) (Crit v) Y₁ : ℝ) * (K * x) ^ #Y₁ ≤
            K ^ a' * P ^ b' * K :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = K ^ a' * K * P ^ b' := by ring

omit [(j : Loc) → (S : Finset (Site Lk Le Lg)) → Decidable (Crit j S)] in
theorem card_filter_le_goodSubCrit {T R : Finset Loc} {Y : Finset (Site Lk Le Lg)}
    (P : Finset (Site Lk Le Lg) → Prop) [DecidablePred P]
    (hP : ∀ Ξ ⊆ Y, P Ξ → ∀ j ∈ R, j ∈ T → Crit j (Ξ ∩ W.trR T j)) :
    #(Y.powerset.filter P) ≤ W.goodSubCrit Crit T R Y := by
  unfold goodSubCrit
  refine card_le_card fun Ξ hΞ => ?_
  simp only [mem_filter, mem_powerset] at hΞ ⊢
  exact ⟨hΞ.1, hP Ξ hΞ.1 hΞ.2⟩

/-- Amplitude representation of "all of `T` is bad" under a local criterion `Crit`, using any
monotone witness predicate `Wit` satisfied on every `T`-truncated exRec whenever `T ⊆ badCrit`. -/
theorem hasRep_subset_badCrit_of_witness
    (Wit : Loc → Finset (Site Lk Le Lg) → Prop)
    (hmono : ∀ j S S', S ⊆ S' → Wit j S → Wit j S')
    (hwit : ∀ T Φ, T ⊆ W.badCrit Crit Φ → ∀ j ∈ T, Wit j (Φ ∩ W.trR T j))
    {q : ℝ} (hq : 0 ≤ q) (T : Finset Loc) :
    AmplitudeRep.HasRep q univ
      (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.badCrit Crit Φ then 1 else 0)
      (W.exactSumCrit Wit T T q) := by
  classical
  have h := AmplitudeRep.hasRep_of_pivot_card hq
    (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.badCrit Crit Φ then (1 : ℝ) else 0)
    (fun Φ => by split_ifs <;> simp) (fun Υ => Υ ∈ W.explFamCrit Wit T T)
    (fun Υ hΥ => ?_) (fun Υ => (W.goodSubCrit Wit T T Υ : ℝ)) (fun Υ _ => ?_)
  · refine h.mono subset_rfl (le_of_eq ?_)
    rw [exactSumCrit, filter_mem_eq_inter, univ_inter]
  · rw [mem_explFamCrit] at hΥ
    by_cases hsub : Υ ⊆ W.tReg T (W.tClo T T Υ)
    · left
      have hw : ¬∀ j ∈ T, j ∈ T → Wit j (Υ ∩ W.trR T j) := fun h => hΥ ⟨hsub, h⟩
      push Not at hw
      obtain ⟨j, hj, -, hnc⟩ := hw
      intro Ξ hΞ
      refine ite_eq_right_iff.mpr fun hT => absurd ?_ hnc
      exact hmono j _ _ (inter_subset_inter_right hΞ) (hwit T Ξ hT j hj)
    · right
      obtain ⟨x, hxΥ, hx⟩ := not_subset.mp hsub
      refine ⟨x, hxΥ, fun Ξ hΞ => ?_⟩
      have hΞΥ : Ξ ⊆ Υ := hΞ.trans (erase_subset x Υ)
      have hxR : x ∉ W.tReg T (W.tClo T T Ξ) := fun h => hx (tReg_mono (tClo_mono hΞΥ) h)
      have heq : insert x Ξ ∩ W.tReg T (W.tClo T T Ξ) = Ξ ∩ W.tReg T (W.tClo T T Ξ) :=
        insert_inter_of_notMem hxR
      simp only [subset_badCrit_congr Crit heq]
  · exact_mod_cast card_filter_le_goodSubCrit Wit _ fun Ξ _ hG => by
      have hT : T ⊆ W.badCrit Crit Ξ := by by_contra h; exact hG (by simp [h])
      exact fun j hj _ => hwit T Ξ hT j hj

/-- **General overlapping truncated-exRec bound with exact leading coefficients**, separating the
local badness criterion `Crit` from its monotone witness predicate `Wit`. -/
theorem norm_sum_superset_badCrit_of_witness_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E]
    (Wit : Loc → Finset (Site Lk Le Lg) → Prop) [∀ j S, Decidable (Wit j S)]
    (hmono : ∀ j S S', S ⊆ S' → Wit j S → Wit j S')
    (hwit : ∀ T Φ, T ⊆ W.badCrit Crit Φ → ∀ j ∈ T, Wit j (Φ ∩ W.trR T j))
    {Wt : Finset (Site Lk Le Lg) → E} {q K P₀ : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hW : IsLocallyBounded Wt fun _ => q) {A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hKA : (1 + 2 * K * q) ^ A ≤ K) (hP0 : 0 ≤ P₀) (T : Finset Loc)
    (hP : ∀ v ∈ T, ∑ Ξ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset with Wit v Ξ,
      (K * q) ^ #Ξ ≤ P₀) :
    ‖∑ Φ with T ⊆ W.badCrit Crit Φ, Wt Φ‖ ≤ (P₀ * (1 + K * q) ^ A) ^ #T := by
  classical
  have h1 := AmplitudeRep.norm_sum_smul_le hW
    (hasRep_subset_badCrit_of_witness (W := W) Crit Wit hmono hwit hq T)
  have hsum : ∑ Φ, (if T ⊆ W.badCrit Crit Φ then (1 : ℝ) else 0) • Wt Φ =
      ∑ Φ with T ⊆ W.badCrit Crit Φ, Wt Φ := by
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    split_ifs <;> simp
  rw [hsum] at h1
  refine h1.trans ?_
  have hb := W.exactSumCrit_le Wit T hA hq hK hKA hP0 hP T
  rw [filter_false_of_mem fun j hj h => h hj, filter_true_of_mem fun j hj => hj, card_empty,
    pow_zero, one_mul] at hb
  exact hb

/-- **One-level local boundedness with exact leading coefficients**, separating `Crit` from its
monotone witness predicate `Wit`. -/
theorem isLocallyBounded_badCrit_of_witness {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E]
    (Wit : Loc → Finset (Site Lk Le Lg) → Prop) [∀ j S, Decidable (Wit j S)]
    (hmono : ∀ j S S', S ⊆ S' → Wit j S → Wit j S')
    (hwit : ∀ T Φ, T ⊆ W.badCrit Crit Φ → ∀ j ∈ T, Wit j (Φ ∩ W.trR T j))
    {Wt : Finset (Site Lk Le Lg) → E} {q K P₀ : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hW : IsLocallyBounded Wt fun _ => q) {A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hKA : (1 + 2 * K * q) ^ A ≤ K) (hP0 : 0 ≤ P₀)
    (hP : ∀ v, ∑ Ξ ∈ (W.exRec (Le := Le) (Lg := Lg) v fun _ => false).powerset with Wit v Ξ,
      (K * q) ^ #Ξ ≤ P₀) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (W.badCrit Crit) (AddMonoidHom.id E) Wt)
      fun _ => P₀ * (1 + K * q) ^ A :=
  NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
    rw [prod_const]
    refine norm_sum_superset_badCrit_of_witness_le Crit Wit hmono hwit hq hK hW hA hKA hP0 S
      fun v _ => ?_
    refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity).trans (hP v)
    exact filter_subset_filter _ (powerset_mono.mpr (trR_subset_full S v))

/-- Amplitude representation of "all of `T` is bad" under `Crit` with exact subset counts. -/
theorem hasRep_subset_badCrit (hmono : ∀ j S S', S ⊆ S' → Crit j S → Crit j S')
    {q : ℝ} (hq : 0 ≤ q) (T : Finset Loc) :
    AmplitudeRep.HasRep q univ
      (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.badCrit Crit Φ then 1 else 0)
      (W.exactSumCrit Crit T T q) :=
  hasRep_subset_badCrit_of_witness Crit Crit hmono
    (fun _ _ hT _ hj => crit_inter_trR_of_subset_badCrit Crit hmono hT hj) hq T

/-- **General overlapping truncated-exRec bound with exact leading coefficients** for any
monotone local criterion `Crit`. -/
theorem norm_sum_superset_badCrit_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hmono : ∀ j S S', S ⊆ S' → Crit j S → Crit j S')
    {Wt : Finset (Site Lk Le Lg) → E} {q K P₀ : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hW : IsLocallyBounded Wt fun _ => q) {A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hKA : (1 + 2 * K * q) ^ A ≤ K) (hP0 : 0 ≤ P₀) (T : Finset Loc)
    (hP : ∀ v ∈ T, ∑ Ξ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset with Crit v Ξ,
      (K * q) ^ #Ξ ≤ P₀) :
    ‖∑ Φ with T ⊆ W.badCrit Crit Φ, Wt Φ‖ ≤ (P₀ * (1 + K * q) ^ A) ^ #T :=
  norm_sum_superset_badCrit_of_witness_le Crit Crit hmono
    (fun _ _ hT _ hj => crit_inter_trR_of_subset_badCrit Crit hmono hT hj)
    hq hK hW hA hKA hP0 T hP

/-- **One-level local boundedness with exact leading coefficients** for any monotone local
criterion `Crit` on overlapping truncated multi-block exRecs. -/
theorem isLocallyBounded_badCrit {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (hmono : ∀ j S S', S ⊆ S' → Crit j S → Crit j S')
    {Wt : Finset (Site Lk Le Lg) → E} {q K P₀ : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hW : IsLocallyBounded Wt fun _ => q) {A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hKA : (1 + 2 * K * q) ^ A ≤ K) (hP0 : 0 ≤ P₀)
    (hP : ∀ v, ∑ Ξ ∈ (W.exRec (Le := Le) (Lg := Lg) v fun _ => false).powerset with Crit v Ξ,
      (K * q) ^ #Ξ ≤ P₀) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (W.badCrit Crit) (AddMonoidHom.id E) Wt)
      fun _ => P₀ * (1 + K * q) ^ A :=
  isLocallyBounded_badCrit_of_witness Crit Crit hmono
    (fun _ _ hT _ hj => crit_inter_trR_of_subset_badCrit Crit hmono hT hj)
    hq hK hW hA hKA hP0 hP

end BadCritTheory

end DagExRec.Wiring

/-! ## Part 2: sharp subset sum and universal exponential smallness bounds -/

namespace AGPLemma10

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

/-- Sharp subset bound: `∑_{Y ⊆ C, |Y| ≥ m} y ^ |Y| ≤ C(|C|, m) y ^ m (1 + y) ^ (|C| - m)`. -/
theorem sum_powerset_card_ge_le_sub {α : Type*} (C : Finset α) (m : ℕ) {y : ℝ}
    (hy : 0 ≤ y) :
    ∑ Y ∈ C.powerset with m ≤ #Y, y ^ #Y ≤
      ((#C).choose m : ℝ) * y ^ m * (1 + y) ^ (#C - m) := by
  classical
  have hsub : C.powerset.filter (fun Y => m ≤ #Y) ⊆
      (C.powersetCard m).biUnion fun S => (C \ S).powerset.image (S ∪ ·) := by
    intro Y hY
    obtain ⟨hYC, hmY⟩ := mem_filter.mp hY
    have hYC' := mem_powerset.mp hYC
    obtain ⟨S, hSY, hSm⟩ := exists_subset_card_eq hmY
    refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨hSY.trans hYC', hSm⟩, ?_⟩
    exact mem_image.mpr ⟨Y \ S, mem_powerset.mpr (sdiff_subset_sdiff hYC' subset_rfl),
      union_sdiff_of_subset hSY⟩
  have hterm : ∀ S ∈ C.powersetCard m,
      ∑ Y ∈ (C \ S).powerset.image (S ∪ ·), y ^ #Y = y ^ m * (1 + y) ^ (#C - m) := by
    intro S hS
    obtain ⟨hSC, hSm⟩ := mem_powersetCard.mp hS
    have hinj : Set.InjOn (S ∪ ·) ((C \ S).powerset : Set (Finset α)) := by
      intro R₁ hR₁ R₂ hR₂ heq
      have hd₁ : Disjoint S R₁ := disjoint_of_subset_right (mem_powerset.mp hR₁) sdiff_disjoint.symm
      have hd₂ : Disjoint S R₂ := disjoint_of_subset_right (mem_powerset.mp hR₂) sdiff_disjoint.symm
      dsimp only at heq
      calc R₁ = (S ∪ R₁) \ S := (union_sdiff_cancel_left hd₁).symm
        _ = (S ∪ R₂) \ S := by rw [heq]
        _ = R₂ := union_sdiff_cancel_left hd₂
    rw [sum_image hinj]
    have hcard : ∀ R ∈ (C \ S).powerset, y ^ #(S ∪ R) = y ^ m * y ^ #R := by
      intro R hR
      have hd : Disjoint S R := disjoint_of_subset_right (mem_powerset.mp hR) sdiff_disjoint.symm
      rw [card_union_of_disjoint hd, hSm, pow_add]
    rw [sum_congr rfl hcard, ← mul_sum]
    have hpow : ∑ R ∈ (C \ S).powerset, y ^ #R = (1 + y) ^ #(C \ S) := by
      simpa [add_comm] using sum_pow_mul_eq_add_pow y 1 (C \ S)
    rw [hpow, card_sdiff_of_subset hSC, hSm]
  calc ∑ Y ∈ C.powerset with m ≤ #Y, y ^ #Y
      ≤ ∑ Y ∈ (C.powersetCard m).biUnion (fun S => (C \ S).powerset.image (S ∪ ·)), y ^ #Y :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hy _
    _ ≤ ∑ S ∈ C.powersetCard m, ∑ Y ∈ (C \ S).powerset.image (S ∪ ·), y ^ #Y :=
        sum_biUnion_le_of_nonneg _ _ (fun _ => pow_nonneg hy _)
    _ = ∑ _S ∈ C.powersetCard m, y ^ m * (1 + y) ^ (#C - m) := sum_congr rfl hterm
    _ = ((#C).choose m : ℝ) * y ^ m * (1 + y) ^ (#C - m) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_assoc]

/-- Universal closed-form smallness criterion: for every `M > 1`, `A : ℕ`, and `0 ≤ u`,
`M A u ≤ M - 1` implies `(1 + u) ^ A ≤ M`. -/
theorem one_add_mul_pow_le (A : ℕ) {M u : ℝ} (hM : 1 < M) (hu : 0 ≤ u)
    (hsmall : M * (A : ℝ) * u ≤ M - 1) :
    (1 + u) ^ A ≤ M := by
  have hM0 : 0 < M := by linarith
  set w : ℝ := (A : ℝ) * u with hw
  have h1M : 1 / M ≤ 1 - w := by
    have hMw : M * w ≤ M - 1 := by
      rw [hw]
      nlinarith
    rw [div_le_iff₀ hM0]
    nlinarith
  have hexp : Real.exp w ≤ M := by
    have hneg : 1 - w ≤ Real.exp (-w) := by linarith [Real.add_one_le_exp (-w)]
    have hle : 1 / M ≤ (Real.exp w)⁻¹ := by
      rw [← Real.exp_neg]
      exact h1M.trans hneg
    have hpos : 0 < Real.exp w := Real.exp_pos w
    rw [one_div, inv_le_inv₀ hM0 hpos] at hle
    exact hle
  have hpow : (1 + u) ^ A ≤ Real.exp u ^ A :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp u]) A
  rw [← Real.exp_natCast_mul] at hpow
  exact hpow.trans hexp

/-- For every `K > 1`, `A : ℕ`, and `0 ≤ q`, `2 K² A q ≤ K - 1` implies `(1 + 2 K q) ^ A ≤ K`. -/
theorem one_add_two_mul_pow_le (A : ℕ) {K q : ℝ} (hK : 1 < K) (hq : 0 ≤ q)
    (hsmall : 2 * K ^ 2 * (A : ℝ) * q ≤ K - 1) :
    (1 + 2 * K * q) ^ A ≤ K :=
  one_add_mul_pow_le A hK (by positivity) (by linarith)

/-- Under the exact same smallness condition `2 K² A q ≤ K - 1`, we simultaneously have
`(1 + K q) ^ A * (1 + K q) ^ A ≤ K`. -/
theorem one_add_mul_pow_sq_le (A : ℕ) {K q : ℝ} (hK : 1 < K) (hq : 0 ≤ q)
    (hsmall : 2 * K ^ 2 * (A : ℝ) * q ≤ K - 1) :
    (1 + K * q) ^ A * (1 + K * q) ^ A ≤ K := by
  rw [← pow_add, ← two_mul]
  refine one_add_mul_pow_le (2 * A) hK (by positivity) ?_
  push_cast
  linarith

/-! ## Part 3: AGP Lemma 10 for overlapping truncated exRecs and multi-level towers -/

/-- Malignant `(t + 1)`-set criterion: a truncated fault set `S` at location `j` is bad when it
contains a malignant `(t + 1)`-set from `M j`, or at least `t + 2` faults. For `t = 1`, this is
AGP's malignant-pair-or-triple criterion (`MalBad`). -/
def MalSetCrit {Loc α : Type*} (t : ℕ) (M : Loc → Finset (Finset α)) (j : Loc)
    (S : Finset α) : Prop :=
  (∃ P ∈ M j, P ⊆ S) ∨ t + 2 ≤ #S

instance {Loc α : Type*} [DecidableEq α] (t : ℕ) (M : Loc → Finset (Finset α)) (j : Loc)
    (S : Finset α) : Decidable (MalSetCrit t M j S) := by
  unfold MalSetCrit
  infer_instance

theorem malSetCrit_mono {Loc α : Type*} (t : ℕ) (M : Loc → Finset (Finset α)) (j : Loc)
    (S S' : Finset α) (h : S ⊆ S') : MalSetCrit t M j S → MalSetCrit t M j S' := by
  rintro (⟨P, hP, hPS⟩ | hcard)
  · exact Or.inl ⟨P, hP, hPS.trans h⟩
  · exact Or.inr (hcard.trans (card_le_card h))

/-- Procedure 14.1 bad locations under malignant `(t + 1)`-sets `M` (overlapping truncated
multi-block exRecs). -/
def badMalSet {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : DagExRec.Wiring Loc Lk)
    [DecidableEq Loc] [Fintype Loc] [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]
    (t : ℕ) (M : Loc → Finset (Finset (DagExRec.Site Lk Le Lg)))
    (Φ : Finset (DagExRec.Site Lk Le Lg)) : Finset Loc :=
  W.badCrit (MalSetCrit t M) Φ

/-- Procedure 14.1 bad locations under AGP's malignant pairs and triples (`t = 1`). -/
abbrev badMal {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : DagExRec.Wiring Loc Lk)
    [DecidableEq Loc] [Fintype Loc] [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]
    (M : Loc → Finset (Finset (DagExRec.Site Lk Le Lg)))
    (Φ : Finset (DagExRec.Site Lk Le Lg)) : Finset Loc :=
  badMalSet W 1 M Φ

/-- **One-level exact-coefficient rate for overlapping truncated exRecs with malignant
`(t + 1)`-sets**:
`(B (K q)^{t + 1} + C(A, t + 2) (K q)^{t + 2} (1 + K q)^{A - (t + 2)}) (1 + K q)^A`. -/
noncomputable def overlapRate (A B t : ℕ) (K q : ℝ) : ℝ :=
  (B * (K * q) ^ (t + 1) +
    (A.choose (t + 2) : ℝ) * (K * q) ^ (t + 2) * (1 + K * q) ^ (A - (t + 2))) *
      (1 + K * q) ^ A

/-- Effective power-law constant `c` so that `overlapRate A B t K q ≤ c q ^ (t + 1)` for all
`0 ≤ q ≤ q₀` with `(1 + K q₀) ^ A ≤ M`. -/
noncomputable def overlapConst (A B t : ℕ) (K M q₀ : ℝ) : ℝ :=
  B * K ^ (t + 1) * M + (A.choose (t + 2) : ℝ) * K ^ (t + 2) * M ^ 2 * q₀

theorem overlapRate_nonneg (A B t : ℕ) {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) :
    0 ≤ overlapRate A B t K q := by
  unfold overlapRate
  positivity

theorem overlapConst_pos {A B t : ℕ} (hB : 0 < B) {K M q₀ : ℝ} (hK : 0 < K) (hM : 0 < M)
    (hq₀ : 0 ≤ q₀) : 0 < overlapConst A B t K M q₀ := by
  unfold overlapConst
  have h1 : 0 < (B : ℝ) * K ^ (t + 1) * M := by positivity
  have h2 : 0 ≤ (A.choose (t + 2) : ℝ) * K ^ (t + 2) * M ^ 2 * q₀ := by positivity
  linarith

theorem overlapRate_le_mul_pow {A B t : ℕ} {K M q q₀ : ℝ} (hq : 0 ≤ q) (hle : q ≤ q₀)
    (hK : 0 ≤ K) (hMA : (1 + K * q₀) ^ A ≤ M) :
    overlapRate A B t K q ≤ overlapConst A B t K M q₀ * q ^ (t + 1) := by
  have hq₀ : 0 ≤ q₀ := hq.trans hle
  have hM0 : 0 ≤ M := le_trans (by positivity) hMA
  have hA1 : (1 + K * q) ^ A ≤ M :=
    (pow_le_pow_left₀ (by positivity) (by nlinarith) A).trans hMA
  have hA2 : (1 + K * q) ^ (A - (t + 2)) ≤ M :=
    (pow_le_pow_right₀ (by nlinarith) (Nat.sub_le A _)).trans hA1
  have h1 : (B : ℝ) * (K * q) ^ (t + 1) * (1 + K * q) ^ A ≤
      B * K ^ (t + 1) * M * q ^ (t + 1) := by
    calc (B : ℝ) * (K * q) ^ (t + 1) * (1 + K * q) ^ A
        ≤ B * (K * q) ^ (t + 1) * M := mul_le_mul_of_nonneg_left hA1 (by positivity)
      _ = B * K ^ (t + 1) * M * q ^ (t + 1) := by rw [mul_pow]; ring
  have h2 : (A.choose (t + 2) : ℝ) * (K * q) ^ (t + 2) * (1 + K * q) ^ (A - (t + 2)) *
        (1 + K * q) ^ A ≤
      (A.choose (t + 2) : ℝ) * K ^ (t + 2) * M ^ 2 * q₀ * q ^ (t + 1) := by
    have hpow : (K * q) ^ (t + 2) = K ^ (t + 2) * q * q ^ (t + 1) := by
      rw [mul_pow, show t + 2 = (t + 1) + 1 from rfl, pow_succ]
      ring
    rw [hpow]
    have hqpow : 0 ≤ q ^ (t + 1) := pow_nonneg hq _
    have hc0 : 0 ≤ (A.choose (t + 2) : ℝ) * K ^ (t + 2) := by positivity
    calc (A.choose (t + 2) : ℝ) * (K ^ (t + 2) * q * q ^ (t + 1)) *
          (1 + K * q) ^ (A - (t + 2)) * (1 + K * q) ^ A
        ≤ (A.choose (t + 2) : ℝ) * (K ^ (t + 2) * q * q ^ (t + 1)) * M * M := by
          gcongr
      _ = (A.choose (t + 2) : ℝ) * K ^ (t + 2) * M ^ 2 * q * q ^ (t + 1) := by ring
      _ ≤ (A.choose (t + 2) : ℝ) * K ^ (t + 2) * M ^ 2 * q₀ * q ^ (t + 1) := by gcongr
  unfold overlapRate overlapConst
  rw [add_mul, add_mul]
  linarith

/-- Per-exRec weighted count for the malignant `(t + 1)`-set criterion. -/
theorem sum_powerset_malSetCrit_le {α : Type*} [DecidableEq α] {C : Finset α}
    {M : Finset (Finset α)} {t A B : ℕ} (hM : ∀ P ∈ M, P ⊆ C ∧ #P = t + 1)
    (hB : #M ≤ B) (hA : #C ≤ A) {y : ℝ} (hy : 0 ≤ y) :
    ∑ Y ∈ C.powerset with ((∃ P ∈ M, P ⊆ Y) ∨ t + 2 ≤ #Y), y ^ #Y ≤
      B * y ^ (t + 1) + (A.choose (t + 2) : ℝ) * y ^ (t + 2) * (1 + y) ^ (A - (t + 2)) := by
  have hsub : C.powerset.filter (fun Y => (∃ P ∈ M, P ⊆ Y) ∨ t + 2 ≤ #Y) ⊆
      M ∪ C.powerset.filter (fun Y => t + 2 ≤ #Y) := by
    intro Y hY
    obtain ⟨hYC, hcrit⟩ := mem_filter.mp hY
    by_cases hbig : t + 2 ≤ #Y
    · exact mem_union_right _ (mem_filter.mpr ⟨hYC, hbig⟩)
    · rcases hcrit with ⟨P, hPM, hPY⟩ | hbig'
      · have hPcard := (hM P hPM).2
        have hEq : P = Y := eq_of_subset_of_card_le hPY (by omega)
        exact mem_union_left _ (hEq ▸ hPM)
      · exact absurd hbig' hbig
  have hMsum : ∑ Y ∈ M, y ^ #Y ≤ B * y ^ (t + 1) := by
    calc ∑ Y ∈ M, y ^ #Y = ∑ _Y ∈ M, y ^ (t + 1) :=
          sum_congr rfl fun Y hY => by rw [(hM Y hY).2]
      _ = (#M : ℝ) * y ^ (t + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ B * y ^ (t + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (pow_nonneg hy _)
  have hbigsum : ∑ Y ∈ C.powerset with t + 2 ≤ #Y, y ^ #Y ≤
      (A.choose (t + 2) : ℝ) * y ^ (t + 2) * (1 + y) ^ (A - (t + 2)) := by
    refine (sum_powerset_card_ge_le_sub C (t + 2) hy).trans ?_
    have hch : ((#C).choose (t + 2) : ℝ) ≤ A.choose (t + 2) := by
      exact_mod_cast Nat.choose_le_choose _ hA
    have hpow : (1 + y) ^ (#C - (t + 2)) ≤ (1 + y) ^ (A - (t + 2)) :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right hA _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hch (pow_nonneg hy _)) hpow
      (by positivity) (by positivity)
  calc ∑ Y ∈ C.powerset with ((∃ P ∈ M, P ⊆ Y) ∨ t + 2 ≤ #Y), y ^ #Y
      ≤ ∑ Y ∈ M ∪ C.powerset.filter (fun Y => t + 2 ≤ #Y), y ^ #Y :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hy _
    _ ≤ ∑ Y ∈ M, y ^ #Y + ∑ Y ∈ C.powerset with t + 2 ≤ #Y, y ^ #Y :=
        sum_union_le_of_nonneg (fun _ => pow_nonneg hy _)
    _ ≤ B * y ^ (t + 1) + (A.choose (t + 2) : ℝ) * y ^ (t + 2) * (1 + y) ^ (A - (t + 2)) :=
        add_le_add hMsum hbigsum

section OverlappingWiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} {W : DagExRec.Wiring Loc Lk}
  [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]
  [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]

/-- **AGP Lemma 10 for overlapping truncated multi-block exRecs (general `t`, exact leading
coefficients)**: for any locally bounded weight of rate `q` on a multi-block wiring whose
untruncated exRecs have at most `A` locations and at most `B` malignant `(t + 1)`-sets each, and
any `K ≥ 1` with `(1 + 2 K q) ^ A ≤ K`, the sum over fault paths making every location of `T` bad
(Procedure 14.1) has norm at most `overlapRate A B t K q ^ |T|`. -/
theorem norm_sum_superset_badMalSet_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (DagExRec.Site Lk Le Lg) → E} {q K : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hW : IsLocallyBounded Wt fun _ => q) {t A B : ℕ}
    (M : Loc → Finset (Finset (DagExRec.Site Lk Le Lg)))
    (hM : ∀ j, ∀ P ∈ M j, P ⊆ W.exRec j (fun _ => false) ∧ #P = t + 1)
    (hB : ∀ j, #(M j) ≤ B)
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hKA : (1 + 2 * K * q) ^ A ≤ K) (T : Finset Loc) :
    ‖∑ Φ with T ⊆ badMalSet W t M Φ, Wt Φ‖ ≤ overlapRate A B t K q ^ #T := by
  have hK0 : 0 ≤ K := by linarith
  refine W.norm_sum_superset_badCrit_le (MalSetCrit t M) (malSetCrit_mono t M) hq hK hW hA hKA
    (by positivity) T fun v _ => ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (powerset_mono.mpr
    (W.trR_subset_full T v))) fun _ _ _ => by positivity).trans ?_
  exact sum_powerset_malSetCrit_le (hM v) (hB v) (hA v) (by positivity)

/-- **AGP Lemma 10 (eq. (78)) for overlapping truncated multi-block exRecs (`t = 1`, exact leading
coefficients)**: malignant pairs plus triples under Procedure 14.1. -/
theorem norm_sum_superset_badMal_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (DagExRec.Site Lk Le Lg) → E} {q K : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hW : IsLocallyBounded Wt fun _ => q) {A B : ℕ}
    (M : Loc → Finset (Finset (DagExRec.Site Lk Le Lg)))
    (hM : ∀ j, ∀ P ∈ M j, P ⊆ W.exRec j (fun _ => false) ∧ #P = 2)
    (hB : ∀ j, #(M j) ≤ B)
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hKA : (1 + 2 * K * q) ^ A ≤ K) (T : Finset Loc) :
    ‖∑ Φ with T ⊆ badMal W M Φ, Wt Φ‖ ≤ overlapRate A B 1 K q ^ #T :=
  norm_sum_superset_badMalSet_le hq hK hW M hM hB hA hKA T

/-- **One-level local boundedness under AGP malignant `(t + 1)`-sets** on overlapping truncated
multi-block exRecs (exact leading coefficients). -/
theorem isLocallyBounded_badMalSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (DagExRec.Site Lk Le Lg) → E} {q K : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hW : IsLocallyBounded Wt fun _ => q) {t A B : ℕ}
    (M : Loc → Finset (Finset (DagExRec.Site Lk Le Lg)))
    (hM : ∀ j, ∀ P ∈ M j, P ⊆ W.exRec j (fun _ => false) ∧ #P = t + 1)
    (hB : ∀ j, #(M j) ≤ B)
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hKA : (1 + 2 * K * q) ^ A ≤ K) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (badMalSet W t M) (AddMonoidHom.id E) Wt)
      fun _ => overlapRate A B t K q :=
  W.isLocallyBounded_badCrit (MalSetCrit t M) (malSetCrit_mono t M) hq hK hW hA hKA
    (by positivity) fun v => sum_powerset_malSetCrit_le (hM v) (hB v) (hA v) (by positivity)

/-- **One-level local boundedness under AGP malignant pairs and triples (`t = 1`)** on
overlapping truncated multi-block exRecs (exact leading coefficients). -/
theorem isLocallyBounded_badMal {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {Wt : Finset (DagExRec.Site Lk Le Lg) → E} {q K : ℝ} (hq : 0 ≤ q) (hK : 1 ≤ K)
    (hW : IsLocallyBounded Wt fun _ => q) {A B : ℕ}
    (M : Loc → Finset (Finset (DagExRec.Site Lk Le Lg)))
    (hM : ∀ j, ∀ P ∈ M j, P ⊆ W.exRec j (fun _ => false) ∧ #P = 2)
    (hB : ∀ j, #(M j) ≤ B)
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A)
    (hKA : (1 + 2 * K * q) ^ A ≤ K) :
    IsLocallyBounded (NonMarkovianLevel.levelWeight (badMal W M) (AddMonoidHom.id E) Wt)
      fun _ => overlapRate A B 1 K q :=
  isLocallyBounded_badMalSet hq hK hW M hM hB hA hKA

end OverlappingWiring

/-! ### Multi-level recursive threshold theorem with malignant `(t + 1)`-sets -/

/-- **Multi-level local boundedness for a malignant-set tower**: if every level sends locally
bounded weights of rate `q` (with `(1 + 2 K q) ^ A ≤ K`) to rate `overlapRate A B t K q`, then
below `q₀` (with `(1 + 2 K q₀) ^ A ≤ K`, `(1 + K q₀) ^ A ≤ M`, and
`q₀ ≤ thresholdRate (overlapConst A B t K M q₀) t`) the level-`0` operators are locally bounded at
the doubly exponential tower rate `p_th (q / p_th) ^ ((t + 1) ^ m)`. -/
theorem isLocallyBounded_push_malSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ → Type*} [∀ m, Fintype (L m)] [∀ m, DecidableEq (L m)]
    (bad : ∀ m, Finset (L (m + 1)) → Finset (L m)) (cb : ∀ m, Finset (L m) → Finset (L 0))
    (h0 : ∀ Φ, cb 0 Φ = Φ) (hs : ∀ m Φ, cb (m + 1) Φ = cb m (bad m Φ))
    {A B t : ℕ} (ht : 1 ≤ t) (hB : 0 < B) {K M q₀ : ℝ} (hK : 1 ≤ K) (hM : 0 < M) (hq₀ : 0 ≤ q₀)
    (hbad : ∀ (m : ℕ) (Wt : Finset (L (m + 1)) → E) (q : ℝ), 0 ≤ q → (1 + 2 * K * q) ^ A ≤ K →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt)
          fun _ => overlapRate A B t K q)
    (hsmallK : (1 + 2 * K * q₀) ^ A ≤ K)
    (hsmallM : (1 + K * q₀) ^ A ≤ M)
    (hth : q₀ ≤ thresholdRate (overlapConst A B t K M q₀) t) :
    ∀ (m : ℕ) (Wt : Finset (L m) → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cb m Φ = Ω, Wt Φ)
          fun _ => NonMarkovianLevel.towerRate (overlapConst A B t K M q₀) t q m := by
  set c := overlapConst A B t K M q₀ with hcdef
  have hKpos : 0 < K := by linarith
  have hc : 0 < c := overlapConst_pos hB hKpos hM hq₀
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    simp only [h0, filter_eq', mem_univ, ↓reduceIte, sum_singleton]
    rw [NonMarkovianLevel.towerRate_zero hc]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hsq : (1 + 2 * K * q) ^ A ≤ K :=
      (pow_le_pow_left₀ (by nlinarith) (by nlinarith) A).trans hsmallK
    have hstep := NonMarkovianLevel.IsLocallyBounded.mono_const (hbad m Wt q hq hsq hW)
      (overlapRate_nonneg A B t (by linarith) hq) (overlapRate_le_mul_pow hq hle hKpos.le hsmallM)
    have hle' : c * q ^ (t + 1) ≤ q₀ := by
      refine (CoherentTower.mul_pow_le_self hc (r := t + 1) (by omega) hq ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hle.trans hth
    have h := ih _ (c * q ^ (t + 1)) (by positivity) hle' hstep
    have e : (fun Ω => ∑ Φ with cb (m + 1) Φ = Ω, Wt Φ) = fun Ω => ∑ Ψ with cb m Ψ = Ω,
        NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt Ψ := by
      funext Ω
      simp only [hs, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
      exact BitTower.sum_filter_comp_eq (bad m) (cb m) Wt Ω
    rw [e]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [BitTower.towerRate_eq_iterate' t hc ht, BitTower.towerRate_eq_iterate' t hc ht,
      Function.iterate_succ_apply]

/-- Bad-path operator norm bound at level `m` of a malignant-set tower. -/
theorem norm_sum_fiber_ne_le_of_malSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ → Type*} [∀ m, Fintype (L m)] [∀ m, DecidableEq (L m)]
    (bad : ∀ m, Finset (L (m + 1)) → Finset (L m)) (cb : ∀ m, Finset (L m) → Finset (L 0))
    (h0 : ∀ Φ, cb 0 Φ = Φ) (hs : ∀ m Φ, cb (m + 1) Φ = cb m (bad m Φ))
    {A B t : ℕ} (ht : 1 ≤ t) (hB : 0 < B) {K M q₀ q : ℝ} (hK : 1 ≤ K) (hM : 0 < M)
    (hq₀ : 0 ≤ q₀)
    (hbad : ∀ (m : ℕ) (Wt : Finset (L (m + 1)) → E) (q : ℝ), 0 ≤ q → (1 + 2 * K * q) ^ A ≤ K →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt)
          fun _ => overlapRate A B t K q)
    (hsmallK : (1 + 2 * K * q₀) ^ A ≤ K)
    (hsmallM : (1 + K * q₀) ^ A ≤ M)
    (hth : q₀ ≤ thresholdRate (overlapConst A B t K M q₀) t)
    (hq : 0 ≤ q) (hle : q ≤ q₀) (m : ℕ) (Wt : Finset (L m) → E)
    (hW : IsLocallyBounded Wt fun _ => q) :
    ‖∑ Φ with cb m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate (overlapConst A B t K M q₀) t q m) ^
        Fintype.card (L 0) - 1 := by
  have h := NonMarkovianThreshold.norm_sum_fiber_ne_le
    (isLocallyBounded_push_malSet bad cb h0 hs ht hB hK hM hq₀ hbad hsmallK hsmallM hth
      m Wt q hq hle hW)
  rwa [prod_const, card_univ] at h

/-- **Asymptotic threshold theorem for a malignant-set tower**: below threshold, the bad-path
sum norm vanishes doubly exponentially with the concatenation level `m`. -/
theorem exists_level_norm_le_of_malSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ → Type*} [∀ m, Fintype (L m)] [∀ m, DecidableEq (L m)]
    (bad : ∀ m, Finset (L (m + 1)) → Finset (L m)) (cb : ∀ m, Finset (L m) → Finset (L 0))
    (h0 : ∀ Φ, cb 0 Φ = Φ) (hs : ∀ m Φ, cb (m + 1) Φ = cb m (bad m Φ))
    {A B t : ℕ} (ht : 1 ≤ t) (hB : 0 < B) {K M q₀ q : ℝ} (hK : 1 ≤ K) (hM : 0 < M)
    (hq₀ : 0 ≤ q₀)
    (hbad : ∀ (m : ℕ) (Wt : Finset (L (m + 1)) → E) (q : ℝ), 0 ≤ q → (1 + 2 * K * q) ^ A ≤ K →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt)
          fun _ => overlapRate A B t K q)
    (hsmallK : (1 + 2 * K * q₀) ^ A ≤ K)
    (hsmallM : (1 + K * q₀) ^ A ≤ M)
    (hth : q₀ ≤ thresholdRate (overlapConst A B t K M q₀) t)
    (hq : 0 ≤ q) (hle : q ≤ q₀)
    (hlt : q < thresholdRate (overlapConst A B t K M q₀) t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ m ≥ L₀, ∀ (Wt : Finset (L m) → E), IsLocallyBounded Wt (fun _ => q) →
      ‖∑ Φ with cb m Φ ≠ ∅, Wt Φ‖ ≤ ε := by
  have hc : 0 < overlapConst A B t K M q₀ := overlapConst_pos hB (by linarith) hM hq₀
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt hc (by omega : t ≠ 0) hq hlt
    (Fintype.card (L 0)) hε
  exact ⟨L₀, fun m hm Wt hW =>
    (norm_sum_fiber_ne_le_of_malSet bad cb h0 hs ht hB hK hM hq₀ hbad hsmallK hsmallM hth
      hq hle m Wt hW).trans (hL₀ m hm).le⟩

/-! ### Concrete AGP 7-qubit exRec parameters (`A = 490`, `B = 35235`) -/

theorem steane_agp_small_K :
    (1 + 2 * ((1028 : ℝ) / 1000) * ((1 : ℝ) / 38400)) ^ 490 ≤ (1028 : ℝ) / 1000 :=
  one_add_two_mul_pow_le 490 (by norm_num) (by norm_num) (by norm_num)

theorem steane_agp_small_M :
    (1 + ((1028 : ℝ) / 1000) * ((1 : ℝ) / 38400)) ^ 490 ≤ (1014 : ℝ) / 1000 :=
  one_add_mul_pow_le 490 (by norm_num) (by norm_num) (by norm_num)

/-- With AGP's 7-qubit parameters `A = 490`, `B = 35235` (`t = 1`), `K = 1028 / 1000`, and
`M = 1014 / 1000`, the overlapping malignant-pair constant at `q₀ = 1 / 38400` is strictly below
`38400` (within 9% of AGP's nonoverlapping `35235` and below the Pauli-stochastic `38923`). -/
theorem steane_agp_overlapConst_lt :
    overlapConst 490 35235 1 (1028 / 1000) (1014 / 1000) (1 / 38400) < 38400 := by
  have h2 : Nat.choose 490 2 = 119805 := by rw [Nat.choose_two_right]
  have h3 : Nat.choose 490 3 = 19488280 := by
    have hrec := Nat.choose_succ_right_eq 490 2
    rw [h2] at hrec
    norm_num at hrec
    omega
  have hch : (Nat.choose 490 3 : ℝ) = 19488280 := by exact_mod_cast h3
  unfold overlapConst
  rw [show (1 : ℕ) + 1 = 2 from rfl, show (1 : ℕ) + 2 = 3 from rfl, hch]
  norm_num

theorem steane_agp_lt_threshold :
    (1 : ℝ) / 38400 <
      thresholdRate (overlapConst 490 35235 1 (1028 / 1000) (1014 / 1000) (1 / 38400)) 1 := by
  have hc : 0 < overlapConst 490 35235 1 (1028 / 1000) (1014 / 1000) (1 / 38400) :=
    overlapConst_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
  have hinv := inv_strictAnti₀ hc steane_agp_overlapConst_lt
  simpa only [one_div] using hinv

/-- **Overlapping multi-level malignant-pair threshold for AGP's `A = 490, B = 35235` parameters**:
every local noise amplitude `q ≤ 1 / 38400` (`≈ 2.604 × 10⁻⁵`) drives the bad-path operator sum
norm below any `ε > 0`. -/
theorem exists_level_norm_le_agp35235 {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ → Type*} [∀ m, Fintype (L m)] [∀ m, DecidableEq (L m)]
    (bad : ∀ m, Finset (L (m + 1)) → Finset (L m)) (cb : ∀ m, Finset (L m) → Finset (L 0))
    (h0 : ∀ Φ, cb 0 Φ = Φ) (hs : ∀ m Φ, cb (m + 1) Φ = cb m (bad m Φ))
    (hbad : ∀ (m : ℕ) (Wt : Finset (L (m + 1)) → E) (q : ℝ), 0 ≤ q →
      (1 + 2 * ((1028 : ℝ) / 1000) * q) ^ 490 ≤ (1028 : ℝ) / 1000 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt)
          fun _ => overlapRate 490 35235 1 (1028 / 1000) q)
    {q : ℝ} (hq : 0 ≤ q) (hle : q ≤ 1 / 38400) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ m ≥ L₀, ∀ (Wt : Finset (L m) → E), IsLocallyBounded Wt (fun _ => q) →
      ‖∑ Φ with cb m Φ ≠ ∅, Wt Φ‖ ≤ ε :=
  exists_level_norm_le_of_malSet bad cb h0 hs le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hbad steane_agp_small_K steane_agp_small_M steane_agp_lt_threshold.le hq hle
    (hle.trans_lt steane_agp_lt_threshold) hε

end AGPLemma10

/-! ## Part 4: exact-coefficient `K`-optimized repetition-code coherent tower -/

namespace CoherentTower

/-- The power-law constant `K * C(A, t + 1) * K ^ (t + 1)` bounding `exactRate A t K q` whenever
`(1 + K q) ^ A * (1 + K q) ^ A ≤ K`. -/
noncomputable def exactConst (A t : ℕ) (K : ℝ) : ℝ :=
  K * A.choose (t + 1) * K ^ (t + 1)

theorem exactConst_pos {A t : ℕ} (hA : t + 1 ≤ A) {K : ℝ} (hK : 0 < K) :
    0 < exactConst A t K := by
  have : 0 < A.choose (t + 1) := Nat.choose_pos hA
  unfold exactConst
  positivity

theorem exactRate_le_exactConst {A t : ℕ} {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hsmall : (1 + K * q) ^ A * (1 + K * q) ^ A ≤ K) :
    exactRate A t K q ≤ exactConst A t K * q ^ (t + 1) := by
  have h0 : 0 ≤ (A.choose (t + 1) : ℝ) * (K * q) ^ (t + 1) := by positivity
  calc exactRate A t K q
      = A.choose (t + 1) * (K * q) ^ (t + 1) * ((1 + K * q) ^ A * (1 + K * q) ^ A) := by
        unfold exactRate; ring
    _ ≤ A.choose (t + 1) * (K * q) ^ (t + 1) * K := mul_le_mul_of_nonneg_left hsmall h0
    _ = exactConst A t K * q ^ (t + 1) := by unfold exactConst; rw [mul_pow]; ring

end CoherentTower

namespace BitTower

open CoherentTower

/-- Exact-coefficient tower pushforward for truncated exRecs. -/
theorem isLocallyBounded_push_exact {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ → Type*} [∀ m, Fintype (L m)] [∀ m, DecidableEq (L m)]
    (bad : ∀ m, Finset (L (m + 1)) → Finset (L m)) (cb : ∀ m, Finset (L m) → Finset (L 0))
    (h0 : ∀ Φ, cb 0 Φ = Φ) (hs : ∀ m Φ, cb (m + 1) Φ = cb m (bad m Φ)) {A t : ℕ} (ht : 1 ≤ t)
    (hA : t + 1 ≤ A) {K q₀ : ℝ} (hK : 1 ≤ K)
    (hbad : ∀ (m : ℕ) (Wt : Finset (L (m + 1)) → E) (q : ℝ), 0 ≤ q → (1 + 2 * K * q) ^ A ≤ K →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt)
          fun _ => exactRate A t K q)
    (hsmallK : (1 + 2 * K * q₀) ^ A ≤ K)
    (hsmall2 : (1 + K * q₀) ^ A * (1 + K * q₀) ^ A ≤ K)
    (hth : q₀ ≤ thresholdRate (exactConst A t K) t) :
    ∀ (m : ℕ) (Wt : Finset (L m) → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cb m Φ = Ω, Wt Φ)
          fun _ => NonMarkovianLevel.towerRate (exactConst A t K) t q m := by
  set c := exactConst A t K with hcdef
  have hc : 0 < c := exactConst_pos hA (by linarith)
  intro m
  induction m with
  | zero =>
    intro Wt q _ _ hW S
    simp only [h0, filter_eq', mem_univ, ↓reduceIte, sum_singleton]
    rw [NonMarkovianLevel.towerRate_zero hc]
    exact hW S
  | succ m ih =>
    intro Wt q hq hle hW
    have hsq : (1 + 2 * K * q) ^ A ≤ K :=
      (pow_le_pow_left₀ (by nlinarith) (by nlinarith) A).trans hsmallK
    have hK0 : 0 ≤ K := by linarith
    have hq₀ : 0 ≤ q₀ := hq.trans hle
    have hsq2 : (1 + K * q) ^ A * (1 + K * q) ^ A ≤ K := by
      have h1 : (1 + K * q) ^ A ≤ (1 + K * q₀) ^ A :=
        pow_le_pow_left₀ (by nlinarith) (by nlinarith) A
      exact (mul_le_mul h1 h1 (by positivity) (by positivity)).trans hsmall2
    have hstep := NonMarkovianLevel.IsLocallyBounded.mono_const (hbad m Wt q hq hsq hW)
      (exactRate_nonneg _ _ (by linarith) hq) (exactRate_le_exactConst (by linarith) hq hsq2)
    have hle' : c * q ^ (t + 1) ≤ q₀ := by
      refine (mul_pow_le_self hc (r := t + 1) (by omega) hq ?_).trans hle
      rw [Nat.add_sub_cancel]
      exact hle.trans hth
    have h := ih _ (c * q ^ (t + 1)) (by positivity) hle' hstep
    have e : (fun Ω => ∑ Φ with cb (m + 1) Φ = Ω, Wt Φ) = fun Ω => ∑ Ψ with cb m Ψ = Ω,
        NonMarkovianLevel.levelWeight (bad m) (AddMonoidHom.id E) Wt Ψ := by
      funext Ω
      simp only [hs, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
      exact sum_filter_comp_eq (bad m) (cb m) Wt Ω
    rw [e]
    refine fun S => (h S).trans (le_of_eq ?_)
    congr 1
    rw [towerRate_eq_iterate' t hc ht, towerRate_eq_iterate' t hc ht, Function.iterate_succ_apply]

variable (t : ℕ) {Out : Type} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

theorem isLocallyBounded_tpushW_exact (C : BitCircuit Out) (ht : 1 ≤ t) {K q₀ : ℝ} (hK : 1 ≤ K)
    (hsmallK : (1 + 2 * K * q₀) ^ exRecBound t ≤ K)
    (hsmall2 : (1 + K * q₀) ^ exRecBound t * (1 + K * q₀) ^ exRecBound t ≤ K)
    (hth : q₀ ≤ thresholdRate (exactConst (exRecBound t) t K) t) :
    ∀ (m : ℕ) (Wt : Finset (tower t C m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (tpushW t C m Wt)
          fun _ => NonMarkovianLevel.towerRate (exactConst (exRecBound t) t K) t q m :=
  isLocallyBounded_push_exact (L := fun m => (tower t C m).L) (fun m => tbadSet t (tower t C m))
    (tcbad t C) (fun _ => rfl) (fun _ _ => rfl) ht (by simp only [exRecBound]; omega) hK
    (fun m _ _ hq hsq hW => NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl)
      fun S => by
        rw [prod_const]
        exact DagExRec.Wiring.norm_sum_superset_bad_le_exactRate (W := (tower t C m).wiring)
          (Le := ECLoc t) (Lg := fun _ => Fin (2 * t + 1)) (t := t) hq hW
          (card_exRec_full_le t (tower t C m)) hK hsq S)
    hsmallK hsmall2 hth

theorem norm_sum_tcbad_ne_le_exact (C : BitCircuit Out) (ht : 1 ≤ t) {K q₀ : ℝ} (hK : 1 ≤ K)
    (hq₀ : 0 ≤ q₀) (hsmallK : (1 + 2 * K * q₀) ^ exRecBound t ≤ K)
    (hsmall2 : (1 + K * q₀) ^ exRecBound t * (1 + K * q₀) ^ exRecBound t ≤ K)
    (hth : q₀ ≤ thresholdRate (exactConst (exRecBound t) t K) t) (m : ℕ)
    (Wt : Finset (tower t C m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with tcbad t C m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate (exactConst (exRecBound t) t K) t q₀ m) ^
        Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_fiber_ne_le
    (isLocallyBounded_tpushW_exact t C ht hK hsmallK hsmall2 hth m Wt q₀ hq₀ le_rfl hW)
  rwa [prod_const, card_univ] at h

end BitTower

namespace CoherentTower

open BitTower

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [Nontrivial H] (t : ℕ)

/-- Exact-coefficient wrong-output probability bound for the repetition-code coherent tower. -/
theorem wrongProb_tower_exact_le (C : BitCircuit Out) (L : ℕ) [Fintype (tower t C L).K]
    (ht : 1 ≤ t) {K q₀ : ℝ} (hK : 1 ≤ K) (hq₀ : 0 ≤ q₀)
    (hsmallK : (1 + 2 * K * q₀) ^ exRecBound t ≤ K)
    (hsmall2 : (1 + K * q₀) ^ exRecBound t * (1 + K * q₀) ^ exRecBound t ≤ K)
    (hth : q₀ ≤ thresholdRate (exactConst (exRecBound t) t K) t)
    (N : CoherentNoise (tower t C L) H q₀) (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H)
    (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) :
    wrongProb (tower t C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
      (((1 + NonMarkovianLevel.towerRate (exactConst (exRecBound t) t K) t q₀ L) ^
        Fintype.card C.L - 1) * ‖ψ₀‖) ^ 2 := by
  obtain ⟨hsum, hW⟩ := N.sum_pathOp_and_isLocallyBounded
  set good := ∑ Φ with tcbad t C L Φ = ∅, N.pathOp Φ
  set bad := ∑ Φ with ¬ tcbad t C L Φ = ∅, N.pathOp Φ
  have hev : N.evolution = good + bad := by
    rw [← hsum]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hbad : ‖bad‖ ≤ (1 + NonMarkovianLevel.towerRate (exactConst (exRecBound t) t K) t q₀ L) ^
      Fintype.card C.L - 1 :=
    norm_sum_tcbad_ne_le_exact t C ht hK hq₀ hsmallK hsmall2 hth L N.pathOp hW
  have hsupp : SuppBy (fun s s' => ∃ Φ, tcbad t C L Φ = ∅ ∧
      ∃ F : (tower t C L).L → Option Fault, (tower t C L).Confined Φ F ∧
        run (tower t C L).prog F s = s') good :=
    suppBy_sum _ fun Φ hΦ => (N.suppBy_pathOp Φ).mono fun _ _ h => ⟨Φ, (mem_filter.mp hΦ).2, h⟩
  have hgood : ∀ s, (tower t C L).readout s.r ≠ C.outcome (fun _ => none) → good ψ₀ s = 0 := by
    intro s' hs'
    by_contra h
    obtain ⟨s, hs, Φ, hΦ, F, hF, hrun⟩ := hsupp ψ₀ s' h
    obtain rfl := hψ₀ s hs
    refine hs' ?_
    rw [← outcome_eq_of_tcbad_eq_empty t C L Φ F hF hΦ, ← hrun]
    rfl
  rw [hev]
  refine (wrongProb_add_le _ _ good bad ψ₀ hgood).trans ?_
  gcongr

/-- Exact-coefficient Theorem 15.5 for the repetition-code coherent tower. -/
theorem exists_level_wrongProb_exact_le (C : BitCircuit Out) (ht : 1 ≤ t) {K q₀ : ℝ} (hK : 1 ≤ K)
    (hq₀ : 0 ≤ q₀) (hsmallK : (1 + 2 * K * q₀) ^ exRecBound t ≤ K)
    (hsmall2 : (1 + K * q₀) ^ exRecBound t * (1 + K * q₀) ^ exRecBound t ≤ K)
    (hlt : q₀ < thresholdRate (exactConst (exRecBound t) t K) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower t C L).K] (N : CoherentNoise (tower t C L) H q₀)
      (ψ₀ : StateSp (St (tower t C L).Q (tower t C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower t C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  have hc : 0 < exactConst (exRecBound t) t K :=
    exactConst_pos (by simp only [exRecBound]; omega) (by linarith)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt hc (show t ≠ 0 by omega) hq₀
    hlt (Fintype.card C.L) hε
  refine ⟨L₀, fun L hL _ N ψ₀ hψ₀ => ?_⟩
  refine (wrongProb_tower_exact_le t C L ht hK hq₀ hsmallK hsmall2 hlt.le N ψ₀ hψ₀).trans ?_
  have h0 : 0 ≤ (1 + NonMarkovianLevel.towerRate (exactConst (exRecBound t) t K) t q₀ L) ^
      Fintype.card C.L - 1 := by
    have := NonMarkovianLevel.towerRate_nonneg (t := t) hc hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate (exactConst (exRecBound t) t K) t q₀
        L) ^ Fintype.card C.L := one_le_pow₀ (by linarith)
    linarith
  rw [← mul_pow]
  gcongr
  exact (hL₀ L hL).le

/-- **21.5× improved threshold for the 3-bit repetition code (`t = 1`, `A = 27`)**:
using exact leading coefficients with `K = 57 / 50`, every coherent non-Markovian amplitude
`q₀ < 1 / 521` is below threshold (improving `1 / 11232` in `exists_level_wrongProb_three`). -/
theorem exists_level_wrongProb_three_exact (C : BitCircuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < 1 / 521) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 1 C L).K] (N : CoherentNoise (tower 1 C L) H q₀)
      (ψ₀ : StateSp (St (tower 1 C L).Q (tower 1 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 1 C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  have hcond : 2 * ((57 : ℝ) / 50) ^ 2 * (27 : ℝ) * q₀ ≤ 57 / 50 - 1 := by
    norm_num
    linarith
  have hsmallK : (1 + 2 * ((57 : ℝ) / 50) * q₀) ^ exRecBound 1 ≤ 57 / 50 :=
    AGPLemma10.one_add_two_mul_pow_le 27 (by norm_num) hq₀ hcond
  have hsmall2 : (1 + ((57 : ℝ) / 50) * q₀) ^ exRecBound 1 *
      (1 + ((57 : ℝ) / 50) * q₀) ^ exRecBound 1 ≤ 57 / 50 :=
    AGPLemma10.one_add_mul_pow_sq_le 27 (by norm_num) hq₀ hcond
  have hlt' : q₀ < thresholdRate (exactConst (exRecBound 1) 1 (57 / 50)) 1 := by
    have hc_eq : exactConst (exRecBound 1) 1 (57 / 50) = 57 / 50 * 351 * (57 / 50) ^ 2 := by
      norm_num [exactConst, exRecBound, Nat.choose]
    have hc : (0 : ℝ) < exactConst (exRecBound 1) 1 (57 / 50) := by rw [hc_eq]; norm_num
    rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
    refine hlt.trans ?_
    rw [one_div]
    exact inv_strictAnti₀ hc (by rw [hc_eq]; norm_num)
  exact exists_level_wrongProb_exact_le 1 C le_rfl (by norm_num) hq₀ hsmallK hsmall2 hlt' hε

/-- **2.0× improved threshold for the 7-bit repetition code (`t = 3`, `A = 63`)**:
using exact leading coefficients with `K = 23 / 10`, every coherent non-Markovian amplitude
`q₀ ≤ 1 / 350` is below threshold (improving `1 / 700` in `exists_level_wrongProb_seven_trunc`). -/
theorem exists_level_wrongProb_seven_exact (C : BitCircuit Out) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hle : q₀ ≤ 1 / 350) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ [Fintype (tower 3 C L).K] (N : CoherentNoise (tower 3 C L) H q₀)
      (ψ₀ : StateSp (St (tower 3 C L).Q (tower 3 C L).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower 3 C L) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
          ε ^ 2 * ‖ψ₀‖ ^ 2 := by
  have hsmallK : (1 + 2 * ((23 : ℝ) / 10) * q₀) ^ exRecBound 3 ≤ 23 / 10 := by
    calc (1 + 2 * ((23 : ℝ) / 10) * q₀) ^ exRecBound 3
        ≤ (1 + 2 * ((23 : ℝ) / 10) * (1 / 350 : ℝ)) ^ 63 :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ 23 / 10 := by norm_num
  have hsmall2 : (1 + ((23 : ℝ) / 10) * q₀) ^ exRecBound 3 *
      (1 + ((23 : ℝ) / 10) * q₀) ^ exRecBound 3 ≤ 23 / 10 := by
    have h1 : (1 + ((23 : ℝ) / 10) * q₀) ^ exRecBound 3 ≤
        (1 + ((23 : ℝ) / 10) * (1 / 350 : ℝ)) ^ 63 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    calc (1 + ((23 : ℝ) / 10) * q₀) ^ exRecBound 3 *
          (1 + ((23 : ℝ) / 10) * q₀) ^ exRecBound 3
        ≤ (1 + ((23 : ℝ) / 10) * (1 / 350 : ℝ)) ^ 63 *
          (1 + ((23 : ℝ) / 10) * (1 / 350 : ℝ)) ^ 63 :=
          mul_le_mul h1 h1 (by positivity) (by positivity)
      _ ≤ 23 / 10 := by norm_num
  have hlt' : q₀ < thresholdRate (exactConst (exRecBound 3) 3 (23 / 10)) 3 := by
    have hc_eq : exactConst (exRecBound 3) 3 (23 / 10) = 23 / 10 * 595665 * (23 / 10) ^ 4 := by
      norm_num [exactConst, exRecBound, Nat.choose]
    have hc : (0 : ℝ) < exactConst (exRecBound 3) 3 (23 / 10) := by rw [hc_eq]; norm_num
    rw [lt_thresholdRate_iff hc (by norm_num) hq₀, hc_eq]
    calc (23 / 10 * 595665 * (23 / 10) ^ 4 : ℝ) * q₀ ^ 3
        ≤ (23 / 10 * 595665 * (23 / 10) ^ 4) * (1 / 350) ^ 3 := by gcongr
      _ < 1 := by norm_num
  exact exists_level_wrongProb_exact_le 3 C (by norm_num) (by norm_num) hq₀ hsmallK hsmall2 hlt' hε

end CoherentTower
