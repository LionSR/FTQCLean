/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Truncated

/-!
# Lemma 15.7 with truncated exRecs and exact leading coefficients

`DagExRec.Wiring.norm_sum_superset_bad_le_truncRate` (`FTQCLean.FT.Tower.Coherent.Truncated`)
bounds the sum of the fault-path operators over the fault paths making a set `T` of locations bad
by `p' ^ |T|` with `p' = C(A, t + 1) (4 q) ^ (t + 1) (1 + 4 q) ^ A`. Two factors `2` per fault
enter `4 q`: the Möbius coefficients are bounded by `2 ^ |Υ|`, and the exploration of the
truncation dependencies gives a weight `K = 2` to every fault of a root's exRec.

Here both are sharpened.

* The Möbius coefficient at `Υ` is bounded by the number of `Ξ ⊆ Υ` that make all of `T` bad, and
  such a `Ξ` has at least `t + 1` faults in every truncated exRec of `T` (`hasRep_of_pivot_card`,
  `hasRep_subset_bad_exact`). On a set with exactly `t + 1` faults in each exRec of `T` the
  coefficient is at most `1`.
* The exploration weight is any `K ≥ 1` with `(1 + 2 K q) ^ A ≤ K`, not only `K = 2`.

The faults of the exRecs of `T` then weigh `K q`, the others `2 K q`
(`DagExRec.Wiring.exactSum_le`), and the level map becomes
`p'' = C(A, t + 1) (K q) ^ (t + 1) (1 + K q) ^ (2 A)` (`norm_sum_superset_bad_le_exactRate`).
For the Clifford tower (`t = 1`, `A = 810`) this is about `C(810, 2) q²` near the threshold, against
`32 C(810, 2) q²` (plan and numbers: `docs/research/coherent-noise/coherent_exact_coefficients.md`).

## Main statements

* `AmplitudeRep.hasRep_of_pivot_card`: `hasRep_of_pivot` with the coefficient bound
  `#{Ξ ⊆ Υ : G Ξ ≠ 0}` in place of `2 ^ |Υ|`.
* `DagExRec.Wiring.exactSum_le`: the two-weight count of the explored fault sets.
* `DagExRec.Wiring.norm_sum_superset_bad_le_exactRate`: Lemma 15.7 with truncated exRecs and the
  rate `exactRate A t K q`.
-/

open Finset

namespace AmplitudeRep

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **`hasRep_of_pivot` with exact counts**: the Möbius coefficient at `Υ` is bounded by the
number of subsets of `Υ` where `G` does not vanish. -/
theorem hasRep_of_pivot_card {q : ℝ} (hq : 0 ≤ q) (G : Finset α → ℝ) (hG : ∀ Φ, |G Φ| ≤ 1)
    (U : Finset α → Prop) [DecidablePred U]
    (hU : ∀ Υ, ¬U Υ → (∀ Ξ ⊆ Υ, G Ξ = 0) ∨ ∃ x ∈ Υ, ∀ Ξ ⊆ Υ.erase x, G (insert x Ξ) = G Ξ)
    (N : Finset α → ℝ) (hN : ∀ Υ, U Υ → (#(Υ.powerset.filter fun Ξ => G Ξ ≠ 0) : ℝ) ≤ N Υ) :
    HasRep q univ G (∑ Υ with U Υ, N Υ * q ^ #Υ) := by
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
  calc ∑ Υ, |a Υ| * q ^ #Υ = ∑ Υ with U Υ, |a Υ| * q ^ #Υ := by
        rw [sum_filter]
        refine sum_congr rfl fun Υ _ => ?_
        split_ifs with h
        · rfl
        · rw [hzero Υ h, abs_zero, zero_mul]
    _ ≤ ∑ Υ with U Υ, N Υ * q ^ #Υ := sum_le_sum fun Υ hΥ =>
        mul_le_mul_of_nonneg_right ((habs Υ).trans (hN Υ (mem_filter.mp hΥ).2)) (pow_nonneg hq _)

end AmplitudeRep

/-! ### Summing a root -/

section RootSum

variable {S : Type*}

theorem sum_powerset_pow (B : Finset S) (y : ℝ) : ∑ Z ∈ B.powerset, y ^ #Z = (1 + y) ^ #B := by
  classical
  have h := sum_pow_mul_eq_add_pow y 1 B
  simpa [add_comm] using h

/-- **The weight of a root of `T`**: `∑_{Y₁ ⊆ B} #{Ξ ⊆ Y₁ : |Ξ| ≥ m} y ^ |Y₁| ≤
C(|B|, m) y ^ m (1 + y) ^ (2 |B|)`. -/
theorem sum_rootSub_le (B : Finset S) (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ Y₁ ∈ B.powerset, (#(Y₁.powerset.filter fun Ξ => m ≤ #Ξ) : ℝ) * y ^ #Y₁ ≤
      (#B).choose m * y ^ m * (1 + y) ^ #B * (1 + y) ^ #B := by
  classical
  -- exchange the sums
  have hswap : ∑ Y₁ ∈ B.powerset, (#(Y₁.powerset.filter fun Ξ => m ≤ #Ξ) : ℝ) * y ^ #Y₁ =
      ∑ Ξ ∈ B.powerset.filter (fun Ξ => m ≤ #Ξ), ∑ Y₁ ∈ B.powerset.filter (Ξ ⊆ ·), y ^ #Y₁ := by
    have hc : ∀ Y₁ ∈ B.powerset, (#(Y₁.powerset.filter fun Ξ => m ≤ #Ξ) : ℝ) * y ^ #Y₁ =
        ∑ _Ξ ∈ Y₁.powerset.filter (fun Ξ => m ≤ #Ξ), y ^ #Y₁ := fun Y₁ _ => by
      rw [sum_const, nsmul_eq_mul]
    rw [sum_congr rfl hc]
    exact sum_comm' fun Y₁ Ξ => by
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨hY, hΞ, hm⟩; exact ⟨⟨hY, hΞ⟩, hΞ.trans hY, hm⟩
      · rintro ⟨⟨hY, hΞ⟩, -, hm⟩; exact ⟨hY, hΞ, hm⟩
  rw [hswap]
  -- the supersets of `Ξ` weigh at most `y ^ |Ξ| (1 + y) ^ |B|`
  have hin : ∀ Ξ ∈ B.powerset.filter (fun Ξ => m ≤ #Ξ),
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
  exact mul_le_mul_of_nonneg_right (CoherentTower.sum_powerset_card_ge_le B m hy)
    (by positivity)

end RootSum

/-! ### The two-weight count of the explored fault sets -/

namespace DagExRec.Wiring

open CoherentTower

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} {W : Wiring Loc Lk}
variable [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]
  [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]

variable (W) in
/-- The subsets of `Y` with at least `t + 1` faults in the truncated exRec of every root of `R`
in `T`: the subsets that can make all of `T` bad. -/
noncomputable def goodSub (t : ℕ) (T R : Finset Loc) (Y : Finset (Site Lk Le Lg)) : ℕ :=
  haveI := Classical.decPred fun Ξ : Finset (Site Lk Le Lg) =>
    ∀ j ∈ R, j ∈ T → t + 1 ≤ #(Ξ ∩ W.trR T j)
  #(Y.powerset.filter fun Ξ => ∀ j ∈ R, j ∈ T → t + 1 ≤ #(Ξ ∩ W.trR T j))

variable (W) in
/-- **The two-weight count**: `∑_{Y explored from R} goodSub(Y) q ^ |Y|`. -/
noncomputable def exactSum (t : ℕ) (T R : Finset Loc) (q : ℝ) : ℝ :=
  ∑ Y ∈ W.explFam (Le := Le) (Lg := Lg) t T R, (W.goodSub t T R Y : ℝ) * q ^ #Y

/-- The local count at a root: the subsets of `Y₁` with at least `t + 1` elements if `v ∈ T`. -/
noncomputable def rootSub (t : ℕ) (P : Prop) (Y₁ : Finset (Site Lk Le Lg)) : ℕ :=
  haveI := Classical.decPred fun Ξ : Finset (Site Lk Le Lg) => P → t + 1 ≤ #Ξ
  #(Y₁.powerset.filter fun Ξ => P → t + 1 ≤ #Ξ)

omit [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]
  [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)] in
theorem rootSub_of_pos {t : ℕ} {P : Prop} (hP : P) (Y₁ : Finset (Site Lk Le Lg)) :
    rootSub t P Y₁ = #(Y₁.powerset.filter fun Ξ => t + 1 ≤ #Ξ) := by
  classical
  simp [rootSub, hP]

omit [DecidableEq Loc] [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)]
  [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)] in
theorem rootSub_of_neg {t : ℕ} {P : Prop} (hP : ¬P) (Y₁ : Finset (Site Lk Le Lg)) :
    rootSub t P Y₁ = 2 ^ #Y₁ := by
  classical
  simp [rootSub, hP]

/-- **One step of the two-weight count** (`explSum_le_step` with the counts): split along the
truncated exRec `B` of a root `v` of least rank; the subsets of `Y₁ ∪ Y₂` that can make `T` bad
split into a subset of `Y₁` and one of `Y₂`. -/
theorem exactSum_le_step {t : ℕ} {T R : Finset Loc} {v : Loc} (hv : v ∈ R)
    (hmin : ∀ w ∈ R, W.rk v ≤ W.rk w) {x : ℝ} (hx : 0 ≤ x) :
    W.exactSum (Le := Le) (Lg := Lg) t T R x ≤
      ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset with (v ∈ T → t + 1 ≤ #Y₁),
        (rootSub t (v ∈ T) Y₁ : ℝ) * x ^ #Y₁ *
          W.exactSum (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) x := by
  classical
  set B := W.trR (Le := Le) (Lg := Lg) T v with hBdef
  have hclaim : ∀ Y₁ ⊆ B, ∀ Y₂ : Finset (Site Lk Le Lg), Disjoint Y₂ B →
      Y₁ ∪ Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T R →
        (v ∈ T → t + 1 ≤ #Y₁) ∧
          Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) := by
    intro Y₁ h1 Y₂ h2 hY
    set Y := Y₁ ∪ Y₂ with hYdef
    have hYB : Y ∩ B = Y₁ := by
      rw [hYdef, union_inter_distrib_right, inter_eq_left.mpr h1,
        disjoint_iff_inter_eq_empty.mp h2, union_empty]
    have hYB' : Y \ B = Y₂ := by
      rw [hYdef, union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr h1, empty_union,
        sdiff_eq_self_of_disjoint h2]
    obtain ⟨hY1, hY2⟩ := mem_explFam.mp hY
    have hact : W.outAct T v Y₁ = W.outAct T v Y := by rw [← hYB, outAct_inter]
    have hR' : ∀ w ∈ R.erase v ∪ W.outAct T v Y₁, w ≠ v ∧ W.rk v ≤ W.rk w := by
      intro w hw
      rcases mem_union.mp hw with hw | hw
      · exact ⟨ne_of_mem_erase hw, hmin w (mem_of_mem_erase hw)⟩
      · have := rk_lt_of_mem_outAct hw
        exact ⟨fun h => by rw [h] at this; omega, this.le⟩
    refine ⟨fun hvT => by rw [← hYB]; exact hY2 v hv hvT, mem_explFam.mpr ⟨?_, ?_⟩⟩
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
  -- the counts split
  have hcount : ∀ Y₁ ⊆ B, ∀ Y₂ : Finset (Site Lk Le Lg), Disjoint Y₂ B →
      W.goodSub t T R (Y₁ ∪ Y₂) ≤
        rootSub t (v ∈ T) Y₁ * W.goodSub t T (R.erase v ∪ W.outAct T v Y₁) Y₂ := by
    intro Y₁ h1 Y₂ h2
    unfold goodSub rootSub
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
  rw [show W.exactSum (Le := Le) (Lg := Lg) t T R x = ∑ Y ∈ (univ : Finset
      (Site Lk Le Lg)).powerset, if Y ∈ W.explFam (Le := Le) (Lg := Lg) t T R then
        (W.goodSub t T R Y : ℝ) * x ^ #Y else 0 by
    rw [exactSum, powerset_univ, sum_ite_mem, univ_inter],
    AmplitudeRep.sum_powerset_eq_sum_inter_sdiff univ B, univ_inter, sum_filter]
  refine sum_le_sum fun Y₁ hY₁ => ?_
  have h1 : Y₁ ⊆ B := mem_powerset.mp hY₁
  have hd : ∀ Y₂ ∈ (univ \ B).powerset, Disjoint Y₂ B := fun Y₂ hY₂ =>
    disjoint_of_subset_left (mem_powerset.mp hY₂) sdiff_disjoint
  have hr0 : (0 : ℝ) ≤ rootSub t (v ∈ T) Y₁ * x ^ #Y₁ := by positivity
  split_ifs with hc
  · calc ∑ Y₂ ∈ (univ \ B).powerset,
          (if Y₁ ∪ Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T R then
            (W.goodSub t T R (Y₁ ∪ Y₂) : ℝ) * x ^ #(Y₁ ∪ Y₂) else 0)
        ≤ ∑ Y₂ ∈ (univ \ B).powerset,
            (if Y₂ ∈ W.explFam (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) then
              rootSub t (v ∈ T) Y₁ * x ^ #Y₁ *
                ((W.goodSub t T (R.erase v ∪ W.outAct T v Y₁) Y₂ : ℝ) * x ^ #Y₂)
              else 0) := by
          refine sum_le_sum fun Y₂ hY₂ => ?_
          split_ifs with hY hY'
          · rw [card_union_of_disjoint (disjoint_of_subset_left h1 (hd Y₂ hY₂).symm), pow_add]
            have hcn : (W.goodSub t T R (Y₁ ∪ Y₂) : ℝ) ≤
                rootSub t (v ∈ T) Y₁ * W.goodSub t T (R.erase v ∪ W.outAct T v Y₁) Y₂ := by
              exact_mod_cast hcount Y₁ h1 Y₂ (hd Y₂ hY₂)
            have hx1 : 0 ≤ x ^ #Y₁ * x ^ #Y₂ := by positivity
            calc (W.goodSub t T R (Y₁ ∪ Y₂) : ℝ) * (x ^ #Y₁ * x ^ #Y₂)
                ≤ rootSub t (v ∈ T) Y₁ * W.goodSub t T (R.erase v ∪ W.outAct T v Y₁) Y₂ *
                    (x ^ #Y₁ * x ^ #Y₂) := mul_le_mul_of_nonneg_right hcn hx1
              _ = _ := by ring
          · exact absurd (hclaim Y₁ h1 Y₂ (hd Y₂ hY₂) hY).2 hY'
          · positivity
          · exact le_rfl
      _ = rootSub t (v ∈ T) Y₁ * x ^ #Y₁ * ∑ Y₂ ∈ (univ \ B).powerset ∩
            W.explFam (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁),
              (W.goodSub t T (R.erase v ∪ W.outAct T v Y₁) Y₂ : ℝ) * x ^ #Y₂ := by
          rw [mul_sum, ← sum_ite_mem]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg inter_subset_right
            fun _ _ _ => by positivity) hr0
  · refine le_of_eq (sum_eq_zero fun Y₂ hY₂ => ?_)
    rw [ite_eq_right_iff]
    intro hY
    exact absurd (hclaim Y₁ h1 Y₂ (hd Y₂ hY₂) hY).1 hc

theorem exactSum_empty_le (t : ℕ) (T : Finset Loc) (x : ℝ) :
    W.exactSum (Le := Le) (Lg := Lg) t T ∅ x ≤ 1 := by
  classical
  have hsub : W.explFam (Le := Le) (Lg := Lg) t T ∅ ⊆ {∅} := by
    intro Y hY
    have h := (mem_explFam.mp hY).1
    have hcl : W.tClo T ∅ Y = ∅ := eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨r, hr, -⟩ := mem_tClo.mp hw
      exact notMem_empty r hr
    rw [hcl, tReg, biUnion_empty, subset_empty] at h
    simp [h]
  unfold exactSum
  refine (sum_le_sum_of_subset_of_nonneg hsub fun Y hY _ => by
    rw [mem_singleton.mp hY, card_empty, pow_zero]; positivity).trans ?_
  simp [goodSub]

/-- **The two-weight count of eqs. (15.85)-(15.90)**, as `explSum_le` with the exact counts of
`goodSub`: with `K ≥ 1` and `(1 + 2 K x) ^ A ≤ K`, the explored fault sets from `R` weigh at most
`K ^ |R \ T| P ^ |R ∩ T|`, `P = C(A, t + 1) (K x) ^ (t + 1) (1 + K x) ^ (2 A)`: a fault of a
root of `T` weighs `K x`, any other `2 K x`. -/
theorem exactSum_le {t : ℕ} (T : Finset Loc) {A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A) {x K : ℝ} (hx : 0 ≤ x)
    (hK : 1 ≤ K) (hKA : (1 + 2 * K * x) ^ A ≤ K) (R : Finset Loc) :
    W.exactSum (Le := Le) (Lg := Lg) t T R x ≤ K ^ #(R.filter (· ∉ T)) *
      ((A.choose (t + 1) : ℝ) * (K * x) ^ (t + 1) * (1 + K * x) ^ A * (1 + K * x) ^ A) ^
        #(R.filter (· ∈ T)) := by
  classical
  set P : ℝ := (A.choose (t + 1) : ℝ) * (K * x) ^ (t + 1) * (1 + K * x) ^ A * (1 + K * x) ^ A
    with hP
  have hK0 : 0 ≤ K := by linarith
  have hKx : 0 ≤ K * x := mul_nonneg hK0 hx
  have hP0 : 0 ≤ P := by positivity
  have hB : ∀ v, #(W.trR (Le := Le) (Lg := Lg) T v) ≤ A := fun v =>
    (card_le_card (trR_subset_full T v)).trans (hA v)
  set M := Fintype.card Lk + 1 with hM
  obtain ⟨μ, hμ⟩ : ∃ μ : Finset Loc → ℕ, ∀ R, μ R = ∑ w ∈ R, M ^ (W.depth - W.rk w) :=
    ⟨_, fun _ => rfl⟩
  suffices H : ∀ n R, μ R = n → W.exactSum (Le := Le) (Lg := Lg) t T R x ≤
      K ^ #(R.filter (· ∉ T)) * P ^ #(R.filter (· ∈ T)) from H _ R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hRn
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simpa using W.exactSum_empty_le (Le := Le) (Lg := Lg) t T x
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
      W.exactSum (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) x ≤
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
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hfn) (pow_nonneg hP0 _)
  set a' := #((R.erase v).filter (· ∉ T)) with ha'
  set b' := #((R.erase v).filter (· ∈ T)) with hb'
  refine (W.exactSum_le_step hv hmin hx).trans ?_
  have hterm : ∀ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → t + 1 ≤ #·),
      (rootSub t (v ∈ T) Y₁ : ℝ) * x ^ #Y₁ *
        W.exactSum (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) x ≤
        K ^ a' * P ^ b' * ((rootSub t (v ∈ T) Y₁ : ℝ) * (K * x) ^ #Y₁) := by
    intro Y₁ _
    have h0 : (0 : ℝ) ≤ rootSub t (v ∈ T) Y₁ * x ^ #Y₁ := by positivity
    calc (rootSub t (v ∈ T) Y₁ : ℝ) * x ^ #Y₁ *
          W.exactSum (Le := Le) (Lg := Lg) t T (R.erase v ∪ W.outAct T v Y₁) x
        ≤ (rootSub t (v ∈ T) Y₁ : ℝ) * x ^ #Y₁ * (K ^ (a' + #Y₁) * P ^ b') :=
          mul_le_mul_of_nonneg_left (hbound Y₁) h0
      _ = K ^ a' * P ^ b' * ((rootSub t (v ∈ T) Y₁ : ℝ) * (K * x) ^ #Y₁) := by
          rw [pow_add, mul_pow]; ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  by_cases hvT : v ∈ T
  · have ha : a' = #(R.filter (· ∉ T)) := by
      rw [ha', filter_erase, erase_eq_of_notMem (by simp [hvT])]
    have hb : b' + 1 = #(R.filter (· ∈ T)) := by
      rw [hb', filter_erase, card_erase_add_one (mem_filter.mpr ⟨hv, hvT⟩)]
    have hs : ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → t + 1 ≤ #·),
        (rootSub t (v ∈ T) Y₁ : ℝ) * (K * x) ^ #Y₁ ≤ P := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => by positivity).trans ?_
      simp only [rootSub_of_pos hvT]
      refine (sum_rootSub_le _ (t + 1) hKx).trans ?_
      have h1 : ((#(W.trR (Le := Le) (Lg := Lg) T v)).choose (t + 1) : ℝ) ≤ A.choose (t + 1) := by
        exact_mod_cast Nat.choose_le_choose _ (hB v)
      have h2 : (1 + K * x) ^ #(W.trR (Le := Le) (Lg := Lg) T v) ≤ (1 + K * x) ^ A :=
        pow_le_pow_right₀ (by linarith) (hB v)
      rw [hP]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
        (by positivity) (by positivity)) h2 (by positivity) (by positivity)
    rw [← ha, ← hb, pow_succ]
    calc K ^ a' * P ^ b' * ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter
          (v ∈ T → t + 1 ≤ #·), (rootSub t (v ∈ T) Y₁ : ℝ) * (K * x) ^ #Y₁ ≤
            K ^ a' * P ^ b' * P :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = K ^ a' * (P ^ b' * P) := by ring
  · have ha : a' + 1 = #(R.filter (· ∉ T)) := by
      rw [ha', filter_erase, card_erase_add_one (mem_filter.mpr ⟨hv, hvT⟩)]
    have hb : b' = #(R.filter (· ∈ T)) := by
      rw [hb', filter_erase, erase_eq_of_notMem (by simp [hvT])]
    have hs : ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter (v ∈ T → t + 1 ≤ #·),
        (rootSub t (v ∈ T) Y₁ : ℝ) * (K * x) ^ #Y₁ ≤ K := by
      have hr : ∀ Y₁ : Finset (Site Lk Le Lg), (rootSub t (v ∈ T) Y₁ : ℝ) * (K * x) ^ #Y₁ =
          (2 * K * x) ^ #Y₁ := fun Y₁ => by
        rw [rootSub_of_neg hvT]
        push_cast; ring
      rw [filter_true_of_mem fun Y₁ _ h => absurd h hvT, sum_congr rfl fun Y₁ _ => hr Y₁,
        sum_powerset_pow]
      exact (pow_le_pow_right₀ (by nlinarith) (hB v)).trans hKA
    rw [← ha, ← hb, pow_succ]
    calc K ^ a' * P ^ b' * ∑ Y₁ ∈ (W.trR (Le := Le) (Lg := Lg) T v).powerset.filter
          (v ∈ T → t + 1 ≤ #·), (rootSub t (v ∈ T) Y₁ : ℝ) * (K * x) ^ #Y₁ ≤
            K ^ a' * P ^ b' * K :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = K ^ a' * K * P ^ b' := by ring

end DagExRec.Wiring

/-! ### Lemma 15.7 with exact leading coefficients -/

namespace DagExRec.Wiring

open CoherentTower

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} {W : Wiring Loc Lk} [DecidableEq Loc]
  [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
  [∀ j, DecidableEq (Lg j)]

theorem card_filter_le_goodSub {t : ℕ} {T R : Finset Loc} {Y : Finset (Site Lk Le Lg)}
    (P : Finset (Site Lk Le Lg) → Prop) [DecidablePred P]
    (hP : ∀ Ξ ⊆ Y, P Ξ → ∀ j ∈ R, j ∈ T → t + 1 ≤ #(Ξ ∩ W.trR T j)) :
    #(Y.powerset.filter P) ≤ W.goodSub t T R Y := by
  unfold goodSub
  refine card_le_card fun Ξ hΞ => ?_
  simp only [mem_filter, mem_powerset] at hΞ ⊢
  exact ⟨hΞ.1, hP Ξ hΞ.1 hΞ.2⟩

/-- **The amplitude representation of "all of `T` is bad" with exact counts**: its Möbius
coefficients vanish outside the explored fault sets (`hasRep_subset_bad`), and at `Υ` they are
bounded by the number of `Ξ ⊆ Υ` with `t + 1` faults in every truncated exRec of `T`. -/
theorem hasRep_subset_bad_exact {q : ℝ} (hq : 0 ≤ q) (t : ℕ) (T : Finset Loc) :
    AmplitudeRep.HasRep q univ (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.bad t Φ then 1 else 0)
      (W.exactSum (Le := Le) (Lg := Lg) t T T q) := by
  classical
  have h := AmplitudeRep.hasRep_of_pivot_card hq
    (fun Φ : Finset (Site Lk Le Lg) => if T ⊆ W.bad t Φ then (1 : ℝ) else 0)
    (fun Φ => by split_ifs <;> simp) (fun Υ => Υ ∈ W.explFam (Le := Le) (Lg := Lg) t T T)
    (fun Υ hΥ => ?_) (fun Υ => (W.goodSub t T T Υ : ℝ)) (fun Υ _ => ?_)
  · refine h.mono subset_rfl (le_of_eq ?_)
    rw [exactSum, filter_mem_eq_inter, univ_inter]
  · rw [mem_explFam] at hΥ
    by_cases hsub : Υ ⊆ W.tReg T (W.tClo T T Υ)
    · left
      have hw : ¬∀ j ∈ T, j ∈ T → t + 1 ≤ #(Υ ∩ W.trR T j) := fun h => hΥ ⟨hsub, h⟩
      push Not at hw
      obtain ⟨j, hj, -, hlt⟩ := hw
      intro Ξ hΞ
      refine ite_eq_right_iff.mpr fun hT => absurd ?_ (not_le.mpr hlt)
      exact (card_inter_trR_of_subset_bad hT hj).trans
        (card_le_card (inter_subset_inter_right hΞ : Ξ ∩ W.trR T j ⊆ Υ ∩ W.trR T j))
    · right
      obtain ⟨x, hxΥ, hx⟩ := not_subset.mp hsub
      refine ⟨x, hxΥ, fun Ξ hΞ => ?_⟩
      have hΞΥ : Ξ ⊆ Υ := hΞ.trans (erase_subset x Υ)
      have hxR : x ∉ W.tReg T (W.tClo T T Ξ) := fun h => hx (tReg_mono (tClo_mono hΞΥ) h)
      have heq : insert x Ξ ∩ W.tReg T (W.tClo T T Ξ) = Ξ ∩ W.tReg T (W.tClo T T Ξ) :=
        insert_inter_of_notMem hxR
      simp only [subset_bad_congr heq]
  · exact_mod_cast card_filter_le_goodSub _ fun Ξ _ hG => by
      have hT : T ⊆ W.bad t Ξ := by by_contra h; exact hG (by simp [h])
      exact fun j hj _ => card_inter_trR_of_subset_bad hT hj

end DagExRec.Wiring

namespace CoherentTower

/-- **The level map with exact leading coefficients**:
`C(A, t + 1) (K q) ^ (t + 1) (1 + K q) ^ (2 A)`. -/
noncomputable def exactRate (A t : ℕ) (K q : ℝ) : ℝ :=
  A.choose (t + 1) * (K * q) ^ (t + 1) * (1 + K * q) ^ A * (1 + K * q) ^ A

theorem exactRate_nonneg (A t : ℕ) {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) :
    0 ≤ exactRate A t K q := by
  unfold exactRate; positivity

end CoherentTower

namespace DagExRec.Wiring

open CoherentTower

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} {W : Wiring Loc Lk} [DecidableEq Loc]
  [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [DecidableEq Lk] [DecidableEq Le]
  [∀ j, DecidableEq (Lg j)]

/-- **Lemma 15.7 for truncated multi-block exRecs, with exact leading coefficients.** As
`norm_sum_superset_bad_le_truncRate`, with any `K ≥ 1` such that `(1 + 2 K q) ^ A ≤ K` in place of
`K = 2`, and the rate `exactRate A t K q = C(A, t + 1) (K q) ^ (t + 1) (1 + K q) ^ (2 A)` in place
of `C(A, t + 1) (4 q) ^ (t + 1) (1 + 4 q) ^ A`. -/
theorem norm_sum_superset_bad_le_exactRate {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Wt : Finset (Site Lk Le Lg) → E} {q : ℝ} (hq : 0 ≤ q)
    (hW : IsLocallyBounded Wt fun _ => q) {t A : ℕ}
    (hA : ∀ j, #(W.exRec (Le := Le) (Lg := Lg) j fun _ => false) ≤ A) {K : ℝ} (hK : 1 ≤ K)
    (hsmall : (1 + 2 * K * q) ^ A ≤ K) (T : Finset Loc) :
    ‖∑ Φ with T ⊆ W.bad t Φ, Wt Φ‖ ≤ exactRate A t K q ^ #T := by
  classical
  have h1 := AmplitudeRep.norm_sum_smul_le hW (hasRep_subset_bad_exact (W := W) hq t T)
  have hsum : ∑ Φ, (if T ⊆ W.bad t Φ then (1 : ℝ) else 0) • Wt Φ =
      ∑ Φ with T ⊆ W.bad t Φ, Wt Φ := by
    rw [sum_filter]
    refine sum_congr rfl fun Φ _ => ?_
    split_ifs <;> simp
  rw [hsum] at h1
  refine h1.trans ?_
  have hb := W.exactSum_le (t := t) T hA hq hK hsmall T
  rw [filter_false_of_mem fun j hj h => h hj, filter_true_of_mem fun j hj => hj, card_empty,
    pow_zero, one_mul] at hb
  exact hb

end DagExRec.Wiring
