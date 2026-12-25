/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.RepetitionSectors

/-!
# The repetition-code round as `α (S ⊗ 1 + B)`: good and bad parts

A configuration's block from weight `w` to weight `w'` is **good** if it has fewer than
`d - w - w'` faults (`d = N + 1`). The good blocks are `qmap ⊗ 1`
(`RepetitionSectors.pmap_eq_liftT`); they make `tblock`, the bad ones make `bblock`. With `α` the
no-syndrome amplitude of the good part, `S = α⁻¹ tblock` is a good round
(`GradedContraction.IsGood`) and `B = α⁻¹ bblock` a bad part
(`MemorylessPostselection.BadBound`) with

* `η = ρ = 4 x`, `x = 2 (2N + 1) q`, `ν = 1`;
* `E w w' = max (d - w - w') (max |w - w'| 1)`.

This holds when `x ≤ 1/128`.
-/

open Finset GradedCone GradedContraction GradedLeakage MemorylessPostselection

namespace RepetitionBlocks

open RepetitionMemory RepetitionRound RepetitionSectors

variable {N : ℕ}

/-- A configuration is good for the block `w → w'`. -/
def Good (σ : Cfg N) (w' w : Fin (N + 2)) : Prop := nf σ + w.val + w'.val < N + 1

instance (σ : Cfg N) (w' w : Fin (N + 2)) : Decidable (Good σ w' w) := by unfold Good; infer_instance

/-- The good part, a junk block. -/
noncomputable def tblock (P : Params N) (w' w : Fin (N + 2)) : V N w →L[ℂ] V N w' :=
  ∑ σ ∈ univ.filter (fun σ => Good σ w' w), amp P σ • qmap (chi P σ) (flip σ) w' w

/-- The bad part, a full block. -/
noncomputable def bblock (P : Params N) (w' w : Fin (N + 2)) : F N w →L[ℂ] F N w' :=
  ∑ σ ∈ univ.filter (fun σ => ¬ Good σ w' w), amp P σ • pmap (chi P σ) (flip σ) w' w

theorem liftT_sum {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B]
    [NormedSpace ℂ B] {ι : Type*} (t : Finset ι) (c : ι → ℂ) (T : ι → A →L[ℂ] B) :
    liftT (κ := ZMod 2) (∑ i ∈ t, c i • T i) = ∑ i ∈ t, c i • liftT (T i) := by
  classical
  induction t using Finset.induction_on with
  | empty => ext X b; simp [liftT_apply]
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    ext X b; simp [liftT_apply]

theorem liftT_smul {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B]
    [NormedSpace ℂ B] (c : ℂ) (T : A →L[ℂ] B) :
    liftT (κ := ZMod 2) (c • T) = c • liftT T := by
  ext X b; simp [liftT_apply]

/-- **The split**: the round's block is `tblock ⊗ 1 + bblock`. -/
theorem sum_pmap_eq (P : Params N) (w' w : Fin (N + 2)) :
    ∑ σ : Cfg N, amp P σ • pmap (chi P σ) (flip σ) w' w = liftT (tblock P w' w) + bblock P w' w := by
  rw [← sum_filter_add_sum_filter_not univ (fun σ => Good σ w' w), tblock, liftT_sum, bblock]
  congr 1
  refine sum_congr rfl fun σ hσ => ?_
  rw [pmap_eq_liftT]
  intro s' hs
  have hg := (mem_filter.1 hσ).2
  refine cflip_eq_zero _ _ ?_
  have := wt_flip_le σ
  rw [s'.property, hs]; unfold Good at hg; omega

theorem act_sum_blocks {E : Fin (N + 2) → Type*} [∀ w, NormedAddCommGroup (E w)]
    [∀ w, NormedSpace ℂ (E w)] {ι : Type*} (t : Finset ι) (c : ι → ℂ)
    (T : ι → ∀ w' w : Fin (N + 2), E w →L[ℂ] E w') (X : ∀ w, E w) :
    act (fun w' w => ∑ i ∈ t, c i • T i w' w) X = ∑ i ∈ t, c i • act (T i) X := by
  funext w'
  simp only [act, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply]
  rw [sum_comm]

/-- **The round in sector form** is `tblock ⊗ 1 + bblock`. -/
theorem sect_round_eq (P : Params N) (f : (Fin (N + 1) → ZMod 2) → ℂ) :
    sect (round P f) = act (fun w' w => liftT (tblock P w' w) + bblock P w' w) (sect f) := by
  rw [sect_round, ← act_sum_blocks]
  congr 1
  funext w' w
  exact sum_pmap_eq P w' w

/-! ### Which blocks vanish -/

/-- A configuration with fewer flips than the weight change has a zero block (FD1). -/
theorem qmap_eq_zero (χ : (Fin N → ZMod 2) → ℂ) (e : Fin (N + 1) → ZMod 2) {w' w : Fin (N + 2)}
    (h : wt e < Nat.dist w'.val w.val) : qmap χ e w' w = 0 := by
  ext f s'
  simp only [qmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply]
  split_ifs with hs
  · exfalso; have := jw_dist_le s'.val e; rw [s'.property, hs] at this; omega
  · rfl

theorem pmap_eq_zero (χ : (Fin N → ZMod 2) → ℂ) (e : Fin (N + 1) → ZMod 2) {w' w : Fin (N + 2)}
    (h : wt e < Nat.dist w'.val w.val) : pmap χ e w' w = 0 := by
  ext X b' s'
  simp only [pmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply]
  split_ifs with hs
  · exfalso; have := jw_dist_le s'.val e; rw [s'.property, hs] at this; omega
  · rfl

/-- The fault-free configuration. -/
def ideal : Cfg N := (0, 0)

theorem eq_ideal_of_nf {σ : Cfg N} (h : nf σ = 0) : σ = ideal := by
  unfold nf at h
  have h1 := card_eq_zero.1 (Nat.eq_zero_of_add_eq_zero_right h)
  have h2 := card_eq_zero.1 (Nat.eq_zero_of_add_eq_zero_left h)
  ext i
  · by_contra hi; exact (filter_eq_empty_iff.1 h1) (mem_univ i) (by simpa [ideal] using hi)
  · by_contra hi; exact (filter_eq_empty_iff.1 h2) (mem_univ i) (by simpa [ideal] using hi)

theorem flip_ideal : flip (ideal : Cfg N) = 0 := by funext i; simp [flip, ideal]

theorem chi_ideal (P : Params N) (s : Fin N → ZMod 2) :
    chi P ideal s = if s = 0 then 1 else 0 := by
  unfold chi ideal
  by_cases hs : s = 0
  · subst hs; simp
  · rw [if_neg hs]
    obtain ⟨j, hj⟩ : ∃ j, s j ≠ 0 := by by_contra h; push_neg at h; exact hs (funext h)
    exact prod_eq_zero (mem_univ j) (by simp [hj])

theorem amp_ideal (P : Params N) : amp P ideal = 1 := by simp [amp, ideal]

/-- The fault-free configuration only acts on the no-syndrome sector. -/
theorem qmap_ideal_eq_zero (P : Params N) {w' w : Fin (N + 2)} (hw : ¬ (w'.val = 0 ∧ w.val = 0)) :
    qmap (chi P ideal) (flip ideal) w' w = 0 := by
  ext f s'
  simp only [qmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply, chi_ideal, flip_ideal]
  split_ifs with h1 h2
  · exfalso; apply hw
    have hz : syn (0 : Fin (N + 1) → ZMod 2) = 0 := by funext j; simp [syn]
    rw [hz, add_zero, h2] at h1
    exact ⟨by rw [← s'.property, h2, jw_zero], by rw [← h1, jw_zero]⟩
  · simp
  · rfl

/-! ### Norms of the blocks -/

/-- The tail weight `Σ_σ [m ≤ nf σ] q ^ nf σ`. -/
noncomputable def tail (N : ℕ) (q : ℝ) (m : ℕ) : ℝ :=
  ∑ σ : Cfg N, if m ≤ nf σ then q ^ nf σ else 0

theorem norm_smul_qmap_le (P : Params N) {q : ℝ} (hP : P.Bounded q) (σ : Cfg N)
    (w' w : Fin (N + 2)) : ‖amp P σ • qmap (chi P σ) (flip σ) w' w‖ ≤ q ^ nf σ := by
  have : amp P σ • qmap (chi P σ) (flip σ) w' w =
      qmap (fun s => amp P σ * chi P σ s) (flip σ) w' w := by
    ext f s'; simp only [qmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.toLp_apply, ContinuousLinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul]; split_ifs <;> ring
  rw [this]
  exact norm_qmap_le _ _ _ _ (pow_nonneg ((norm_nonneg _).trans (hP.1 0)) _)
    fun s => norm_amp_chi_le P hP (by linarith [(norm_nonneg _).trans (hP.1 0)]) σ s

theorem norm_smul_pmap_le (P : Params N) {q : ℝ} (hP : P.Bounded q) (σ : Cfg N)
    (w' w : Fin (N + 2)) : ‖amp P σ • pmap (chi P σ) (flip σ) w' w‖ ≤ q ^ nf σ := by
  have : amp P σ • pmap (chi P σ) (flip σ) w' w =
      pmap (fun s => amp P σ * chi P σ s) (flip σ) w' w := by
    ext X b s'; simp only [pmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.toLp_apply, ContinuousLinearMap.smul_apply, PiLp.smul_apply,
      smul_eq_mul]; split_ifs <;> ring
  rw [this]
  exact norm_pmap_le _ _ _ _ (pow_nonneg ((norm_nonneg _).trans (hP.1 0)) _)
    fun s => norm_amp_chi_le P hP (by linarith [(norm_nonneg _).trans (hP.1 0)]) σ s

/-- The good part of a block is at most the tail beyond its least nonzero fault count. -/
theorem norm_tblock_le (P : Params N) {q : ℝ} (hP : P.Bounded q) (w' w : Fin (N + 2)) {m : ℕ}
    (hm : ∀ σ : Cfg N, nf σ < m → qmap (chi P σ) (flip σ) w' w = 0) :
    ‖tblock P w' w‖ ≤ tail N q m := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (hP.1 0)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => norm_nonneg _).trans ?_
  refine sum_le_sum fun σ _ => ?_
  split_ifs with h
  · exact norm_smul_qmap_le P hP σ w' w
  · rw [hm σ (not_le.1 h), smul_zero, norm_zero]

/-- The bad part of a block is at most the tail beyond `m`, if every bad configuration below `m`
has a zero block. -/
theorem norm_bblock_le (P : Params N) {q : ℝ} (hP : P.Bounded q) (w' w : Fin (N + 2)) {m : ℕ}
    (hm : ∀ σ : Cfg N, ¬ Good σ w' w → nf σ < m → pmap (chi P σ) (flip σ) w' w = 0) :
    ‖bblock P w' w‖ ≤ tail N q m := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun σ => ¬ Good σ w' w) _)
    fun σ _ _ => by split_ifs <;> positivity [(norm_nonneg _).trans (hP.1 0)])
  refine sum_le_sum fun σ hσ => ?_
  split_ifs with h
  · exact norm_smul_pmap_le P hP σ w' w
  · rw [hm σ (mem_filter.1 hσ).2 (not_le.1 h), smul_zero, norm_zero]

theorem pmap_ideal_eq_zero (P : Params N) {w' w : Fin (N + 2)} (hw : ¬ (w'.val = 0 ∧ w.val = 0)) :
    pmap (chi P ideal) (flip ideal) w' w = 0 := by
  ext X b' s'
  simp only [pmap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, ContinuousLinearMap.zero_apply, PiLp.zero_apply, chi_ideal, flip_ideal]
  split_ifs with h1 h2
  · exfalso; apply hw
    have hz : syn (0 : Fin (N + 1) → ZMod 2) = 0 := by funext j; simp [syn]
    rw [hz, add_zero, h2] at h1
    exact ⟨by rw [← s'.property, h2, jw_zero], by rw [← h1, jw_zero]⟩
  · simp
  · rfl

/-! ### The normalization -/

/-- The no-syndrome element of the sector of weight `0`. -/
def z0 : Sec N 0 := ⟨0, jw_zero⟩

theorem sec_zero_eq (s : Sec N 0) : s = z0 := Subtype.ext (eq_zero_of_jw s.property)

/-- **The no-syndrome amplitude** of the good part of a round. -/
noncomputable def alpha (P : Params N) : ℂ :=
  ∑ σ ∈ univ.filter (fun σ => Good σ 0 0),
    amp P σ * (if syn (flip σ) = 0 then chi P σ 0 else 0)

theorem tblock_zero (P : Params N) :
    tblock P 0 0 = alpha P • ContinuousLinearMap.id ℂ (V N 0) := by
  ext f s'
  obtain rfl := sec_zero_eq s'
  simp only [tblock, alpha, ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul',
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]
  rw [← PiLp.proj_apply (𝕜 := ℂ) (β := fun _ : Sec N 0 => ℂ), map_sum, sum_smul]
  refine sum_congr rfl fun σ _ => ?_
  simp only [PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, qmap,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  have hz : (z0 : Sec N 0).val = 0 := rfl
  simp only [hz, zero_add]
  by_cases hs : syn (flip σ) = 0
  · have hj : jw (syn (flip σ)) = (0 : Fin (N + 2)).val := by rw [hs]; exact jw_zero
    rw [dif_pos hj, if_pos hs]
    have : (⟨syn (flip σ), hj⟩ : Sec N 0) = z0 := sec_zero_eq _
    rw [this]; ring
  · have hj : ¬ jw (syn (flip σ)) = (0 : Fin (N + 2)).val := fun h => hs (eq_zero_of_jw h)
    rw [dif_neg hj, if_neg hs]; ring

theorem norm_alpha_sub_le (P : Params N) {q : ℝ} (hP : P.Bounded q) :
    ‖alpha P - 1‖ ≤ tail N q 1 := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans (hP.1 0)
  have hmem : (ideal : Cfg N) ∈ univ.filter (fun σ => Good σ 0 0) := by
    simp [Good, nf, ideal]
  have hid : amp P ideal * (if syn (flip (ideal : Cfg N)) = 0 then chi P ideal 0 else 0) = 1 := by
    have hz : syn (flip (ideal : Cfg N)) = 0 := by rw [flip_ideal]; funext j; simp [syn]
    rw [if_pos hz, amp_ideal, chi_ideal, if_pos rfl, one_mul]
  rw [alpha, ← add_sum_erase _ _ hmem, hid, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ((erase_subset _ _).trans (filter_subset _ _))
    fun σ _ _ => by split_ifs <;> positivity)
  refine sum_le_sum fun σ hσ => ?_
  have hne : σ ≠ ideal := (mem_erase.1 hσ).1
  have h1 : 1 ≤ nf σ := Nat.one_le_iff_ne_zero.2 fun h => hne (eq_ideal_of_nf h)
  rw [if_pos h1]
  split_ifs
  · exact norm_amp_chi_le P hP (by linarith) σ 0
  · simp [pow_nonneg hq0]

end RepetitionBlocks
