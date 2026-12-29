/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.LabelBound
import FTQCLean.Stabilizer.LDPC.Rate

/-!
# Superlogarithmic distance with local Pauli label counts

For general binary stabilizer codes the coupled upper bound is
(w−3)(2w−3)/(2w²+w+4). Counting the sites using all three nonzero labels gives
a second upper bound. At density zero it equals the CSS expression announced
in G. Mergen, *The Rate Cost of Low-Weight Checks in CSS Quantum LDPC Codes*,
Theorem 5. A generating list need not be CSS to obey this expression.
-/

open Filter

namespace CheckWeight

variable {w b q : ℕ}

/-- Rate ceiling with no hypotheses on the pattern of local check labels. -/
noncomputable def generalCeiling (w : ℕ) : ℝ :=
  ((w : ℝ) - 3) * (2 * w - 3 : ℝ) / (2 * (w : ℝ) ^ 2 + w + 4)

/-- Refined ceiling for a given fraction of sites using three Pauli labels. -/
noncomputable def labelCeiling (w : ℕ) (δ : ℝ) : ℝ :=
  (((w : ℝ) - 4) * (w - 2 : ℝ) + (w - 1 : ℝ) * δ) / ((w : ℝ) ^ 2 + 2)

theorem generalCeiling_lt (hw : 4 ≤ w) : generalCeiling w < ceiling w := by
  have h : 4 ≤ (w : ℝ) := by exact_mod_cast hw
  unfold generalCeiling ceiling
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (show 0 < (w : ℝ) - 3 by linarith)
    (show 0 < (w : ℝ) + 1 by positivity)]

/-- The coupled result strictly improves the general stabilizer expression
of Mergen, Theorem 6, at every weight above three. -/
theorem generalCeiling_lt_mergen (hw : 4 ≤ w) :
    generalCeiling w < ((w : ℝ) - 3) / (w + 2 : ℝ) :=
  (generalCeiling_lt hw).trans (ceiling_lt (by omega))

private theorem zero_formula (hw : 4 ≤ w) :
    ((logicalCoeff w 0 : ℝ) + ((margin w 0 + 2 : ℕ) : ℝ) * 0) / rowCoeff w 0 =
      generalCeiling w := by
  have he : (margin w 0 : ℝ) + (5 + 0) = 2 * ((w : ℝ) + 1) := by
    exact_mod_cast margin_add hw (by decide : 0 ≤ 1)
  have h₁ : (margin w 0 : ℝ) = 2 * (w : ℝ) - 3 := by linarith
  have h₂ : ((w - 3 : ℕ) : ℝ) = (w : ℝ) - 3 := by simp [Nat.cast_sub (show 3 ≤ w by omega)]
  simp only [logicalCoeff, rowCoeff, generalCeiling, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, mul_zero, add_zero, h₁, h₂]
  congr 1 <;> ring

private theorem one_formula (hw : 4 ≤ w) (δ : ℝ) :
    ((logicalCoeff w 1 : ℝ) + ((margin w 1 + 2 : ℕ) : ℝ) * δ) / rowCoeff w 1 =
      labelCeiling w δ := by
  have he : (margin w 1 : ℝ) + (5 + 1) = 2 * ((w : ℝ) + 1) := by
    exact_mod_cast margin_add hw (by decide : 1 ≤ 1)
  have h₁ : (margin w 1 : ℝ) = 2 * (w : ℝ) - 4 := by linarith
  have h₂ : ((w - (3 + 1) : ℕ) : ℝ) = (w : ℝ) - 4 := by simp [Nat.cast_sub hw]
  have h₃ : 0 < (rowCoeff w 1 : ℝ) := by unfold rowCoeff; positivity
  unfold labelCeiling
  rw [div_eq_div_iff h₃.ne' (by positivity)]
  simp only [logicalCoeff, rowCoeff, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, h₁, h₂]
  ring

private theorem ratio_bound {r k n u p x z : ℕ} {δ : ℝ} (hr : 0 < r)
    (hq : 0 < q) (hδ : 0 ≤ δ) (hu : (u : ℝ) ≤ δ * n)
    (h : q * (r * k) ≤ (q * p + x) * n + q * z * u) :
    (k : ℝ) / n ≤ ((p : ℝ) + z * δ) / r + (x : ℝ) / (q * (r : ℝ)) := by
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, div_zero]
    positivity
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have he : (q : ℝ) * ((r : ℝ) * k) ≤ (q * (p : ℝ) + x) * n + q * (z : ℝ) * u := by
    exact_mod_cast h
  field_simp
  linarith only [he, mul_le_mul_of_nonneg_left hu (show 0 ≤ (q : ℝ) * z by positivity)]

/-- **Finite coupled rate bound.** The label correction uses only the number
of physical sites carrying all three nonzero Pauli labels. -/
theorem rate_le_of_labels {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι} {d : ℕ}
    {δ : ℝ} (hw : 4 ≤ w) (hb : b ≤ 1) (hq : 0 < q)
    (hM : S.IsGeneratedBy M) (hg : ∀ j, (M j).weight ≤ w) (hd : S.DistGE d)
    (hl : cutoff w b q * (Nat.log 2 (Fintype.card ι + 1) + 1) < d)
    (hδ : 0 ≤ δ) (hu : ((b * (threeSites M).card : ℕ) : ℝ) ≤ δ * Fintype.card ι) :
    (S.numLogical : ℝ) / Fintype.card ι ≤
      ((logicalCoeff w b : ℝ) + ((margin w b + 2 : ℕ) : ℝ) * δ) / rowCoeff w b +
        (errorCoeff w b : ℝ) / (q * (rowCoeff w b : ℝ)) := by
  refine ratio_bound (by unfold rowCoeff; positivity) hq hδ hu ?_
  linarith only [logical_label_bound hw hb hq hM hg hd hl]

/-- Pass from eventual density upper bounds to the actual upper limiting
density. Zero denominators are allowed if the numerator then vanishes. -/
theorem limsup_density {n u : ℕ → ℕ} (hc : ∀ i, u i ≤ n i)
    {L : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ δ : ℝ, 0 ≤ δ → (∀ᶠ i in atTop, (u i : ℝ) ≤ δ * n i) → L ≤ F δ) :
    L ≤ F (limsup (fun i => (u i : ℝ) / n i) atTop) := by
  let f := fun i => (u i : ℝ) / n i
  have hb : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨1, eventually_map.2 (Eventually.of_forall fun i => ?_)⟩
    dsimp [f]
    by_cases hn : n i = 0
    · simp [hn]
    exact (div_le_one₀ (by positivity)).2 (by exact_mod_cast hc i)
  have h₀ : 0 ≤ limsup f atTop :=
    le_limsup_of_frequently_le (Eventually.frequently
      (Eventually.of_forall fun _ => by unfold f; positivity)) hb
  refine ge_of_tendsto ((hF.tendsto (limsup f atTop)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (limsup f atTop)))) ?_
  filter_upwards [eventually_mem_nhdsWithin] with δ hδ
  have hδ' : limsup f atTop < δ := hδ
  apply h δ (h₀.trans hδ'.le)
  filter_upwards [eventually_lt_of_limsup_lt hδ' hb] with i hi
  by_cases hn : n i = 0
  · simpa [hn] using (show (u i : ℝ) ≤ (n i : ℝ) by exact_mod_cast hc i)
  exact (div_le_iff₀ (by positivity)).1 hi.le

/-- Convert a family of finite inequalities to a limiting ceiling by making
the error coefficient arbitrarily small. -/
theorem limsup_slack {k n u : ℕ → ℕ} {r p z x : ℕ} {δ : ℝ} (hr : 0 < r)
    (hδ : 0 ≤ δ) (hu : ∀ᶠ i in atTop, (u i : ℝ) ≤ δ * n i)
    (h : ∀ q : ℕ, 0 < q → ∀ᶠ i in atTop,
      q * (r * k i) ≤ (q * p + x) * n i + q * z * u i) :
    limsup (fun i => (k i : ℝ) / n i) atTop ≤ ((p : ℝ) + z * δ) / r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt ((x : ℝ) / (ε * r))
  have hq' : 0 < q := by
    exact_mod_cast (show (0 : ℝ) < q from lt_of_le_of_lt (by positivity) hq)
  have he : (x : ℝ) / (q * (r : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity)).1 hq]
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x := 0) (fun _ => by positivity))
  filter_upwards [h q hq', hu] with i hi hu'
  exact (ratio_bound hr hq' hδ hu' hi).trans (add_le_add_right he _)

section Family

variable {ι κ : ℕ → Type*} [∀ i, Fintype (ι i)]
  {S : ∀ i, StabCode (ι i)} {M : ∀ i, κ i → Pauli (ι i)} {d : ℕ → ℕ}

private theorem limsup_label_aux {δ : ℝ} (hw : 4 ≤ w) (hb : b ≤ 1)
    (hM : ∀ i, (S i).IsGeneratedBy (M i)) (hg : ∀ i j, (M i j).weight ≤ w)
    (hd : ∀ i, (S i).DistGE (d i))
    (h : Tendsto (fun i => (d i : ℝ) / Real.log ((Fintype.card (ι i) : ℝ) + 2)) atTop atTop)
    (hδ : 0 ≤ δ) (hu : ∀ᶠ i in atTop,
      ((b * (threeSites (M i)).card : ℕ) : ℝ) ≤ δ * Fintype.card (ι i)) :
    limsup (fun i => ((S i).numLogical : ℝ) / Fintype.card (ι i)) atTop ≤
      ((logicalCoeff w b : ℝ) + ((margin w b + 2 : ℕ) : ℝ) * δ) / rowCoeff w b := by
  apply limsup_slack (x := errorCoeff w b) (by unfold rowCoeff; positivity) hδ hu
  intro q hq
  filter_upwards [eventually_log_cutoff_lt (n := fun i => Fintype.card (ι i)) h
    (cutoff w b q)] with i hi
  linarith only [logical_label_bound hw hb hq (hM i) (hg i) (hd i) hi]

/-- **General binary stabilizer rate theorem.** Superlogarithmic distance
forces limsup k/n ≤ (w−3)(2w−3)/(2w²+w+4) for check weight at most w.
There is no bound on the number of checks touching a site. -/
theorem limsup_general (hw : 4 ≤ w) (hM : ∀ i, (S i).IsGeneratedBy (M i))
    (hg : ∀ i j, (M i j).weight ≤ w) (hd : ∀ i, (S i).DistGE (d i))
    (h : Tendsto (fun i => (d i : ℝ) / Real.log ((Fintype.card (ι i) : ℝ) + 2)) atTop atTop) :
    limsup (fun i => ((S i).numLogical : ℝ) / Fintype.card (ι i)) atTop ≤ generalCeiling w := by
  rw [← zero_formula hw]
  exact limsup_label_aux hw (by decide) hM hg hd h le_rfl (by simp)

/-- **Label-sensitive rate theorem.** A fraction δ of sites using all three
labels contributes at most (w−1)δ/(w²+2) to the ceiling for two labels. -/
theorem limsup_labels_of_eventually {δ : ℝ} (hw : 4 ≤ w) (hM : ∀ i, (S i).IsGeneratedBy (M i))
    (hg : ∀ i j, (M i j).weight ≤ w) (hd : ∀ i, (S i).DistGE (d i))
    (h : Tendsto (fun i => (d i : ℝ) / Real.log ((Fintype.card (ι i) : ℝ) + 2)) atTop atTop)
    (hδ : 0 ≤ δ) (hu : ∀ᶠ i in atTop,
      ((threeSites (M i)).card : ℝ) ≤ δ * Fintype.card (ι i)) :
    limsup (fun i => ((S i).numLogical : ℝ) / Fintype.card (ι i)) atTop ≤ labelCeiling w δ := by
  rw [← one_formula hw]
  exact limsup_label_aux hw (by decide) hM hg hd h hδ (by simpa using hu)

/-- **Rate versus three-label density.** Neither density needs to converge,
and a vanishing fraction of exceptional sites has no asymptotic cost. -/
theorem limsup_labels (hw : 4 ≤ w) (hM : ∀ i, (S i).IsGeneratedBy (M i))
    (hg : ∀ i j, (M i j).weight ≤ w) (hd : ∀ i, (S i).DistGE (d i))
    (h : Tendsto (fun i => (d i : ℝ) / Real.log ((Fintype.card (ι i) : ℝ) + 2)) atTop atTop) :
    limsup (fun i => ((S i).numLogical : ℝ) / Fintype.card (ι i)) atTop ≤
      labelCeiling w (limsup
        (fun i => ((threeSites (M i)).card : ℝ) / Fintype.card (ι i)) atTop) := by
  refine limsup_density (fun i => (threeSites (M i)).card_le_univ) ?_ ?_
  · unfold labelCeiling
    fun_prop
  exact fun _ hδ hu => limsup_labels_of_eventually hw hM hg hd h hδ hu

end Family

end CheckWeight
