/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Upper
import FTQCLean.FT.Erasure.Pattern.GroupedGap
import FTQCLean.FT.Noise.TailBounds.TriggerClusters
import FTQCLean.ForMathlib.Combinatorics.Renewal.Critical

/-!
# Quantum rate near the covering threshold

Pad the line by one slot on each side. All free marks are precisely
the physical triggers. The forced mark of each oriented renewal word
can only affect w-1 physical sites at its end. Comparing the two
orientations gives an exponentially small bulk term in the inverse
margin to the covering threshold.
-/

open Finset PatternLoss Renewal
open scoped Topology

namespace HazardLoss.Line

variable {n w : ℕ} {p t D : ℝ}

private theorem of_unit {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {X : Ω → Finset ι} {u : Ω → ℝ} {c : ℝ} (hu : ∀ a, 0 ≤ u a)
    (h : ∀ g : Finset ι → ℝ, Antitone g → (∀ E F, g E + g F ≤ 2 * #(E ∪ F)ᶜ) →
      ∑ a, u a * g (X a) ≤ c) :
    CommonBound X u c := by
  intro f L hL hf
  obtain ⟨g, hg, ha, _, he⟩ := CommonBound.envelope id hL hf
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hg (X a)) (hu a)).trans ?_
  rcases hL.eq_or_lt with h₀ | h₀
  · subst L
    rw [mul_zero]
    exact sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hu a) (by
      simp only [id_eq]; linarith only [he (X a) (X a)])
  rw [← div_le_iff₀ h₀, sum_div]
  simp only [id_eq, mul_div_assoc]
  refine h (fun E => g E / L) (fun _ _ h => div_le_div_of_nonneg_right (ha h) hL) ?_
  exact fun E F => by rw [← add_div, div_le_iff₀ h₀]; exact he _ _

private def forward (m : ℕ) : Fin m ↪ ℕ where
  toFun i := i.val + 1
  inj' _ _ he := Fin.ext (Nat.add_right_cancel he)

private def backward (m : ℕ) : Fin m ↪ ℕ where
  toFun i := m - i.val
  inj' i j he := by
    change m - i.val = m - j.val at he
    apply Fin.ext
    omega

private theorem forward_apply {m : ℕ} (i : Fin m) : forward m i = i.val + 1 := rfl

private theorem backward_apply {m : ℕ} (i : Fin m) : backward m i = m - i.val := rfl

private theorem forward_slots (n w : ℕ) :
    univ.map (forward (n + 1 - w)) = Ico 1 (n + 2 - w) := by
  ext i
  rw [mem_map, mem_Ico]
  constructor
  · rintro ⟨j, _, rfl⟩
    change 1 ≤ j.val + 1 ∧ j.val + 1 < _
    omega
  intro hi
  exact ⟨⟨i - 1, by omega⟩, mem_univ _, by rw [forward_apply]; dsimp; omega⟩

private theorem backward_slots (n w : ℕ) :
    univ.map (backward (n + 1 - w)) = Ico 1 (n + 2 - w) := by
  ext i
  rw [mem_map, mem_Ico]
  constructor
  · rintro ⟨j, _, rfl⟩
    change 1 ≤ n + 1 - w - j.val ∧ n + 1 - w - j.val < _
    omega
  intro hi
  exact ⟨⟨n + 1 - w - i, by omega⟩, mem_univ _, by rw [backward_apply]; dsimp; omega⟩

private theorem forward_windows (n w : ℕ) :
    block (forward n) w ∘ forward (n + 1 - w) = window n w := by
  ext j i
  simp only [Function.comp_apply, mem_block, mem_window, forward_apply]
  omega

private theorem backward_windows (n w : ℕ) :
    block (backward n) w ∘ backward (n + 1 - w) = window n w := by
  ext j i
  simp only [Function.comp_apply, mem_block, mem_window, backward_apply]
  omega

private theorem padded (hn : w < n + 2) (hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 ≤ t)
    (H : ℕ → Finset (Fin n)) (e : Fin (n + 1 - w) ↪ ℕ)
    (he : univ.map e = Ico 1 (n + 2 - w)) (he' : H ∘ e = window n w)
    {g : Finset (Fin n) → ℝ} (ha : Antitone g) :
    total w t (n + 2) * (∑ T, faultWeight (fun _ => p) T * g (lost (window n w) T)) ≤
      word H t (fun E => g (E \ H 0)) w 0 (n + 2) := by
  rw [word_independent h hn H _ e he, he']
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
    (ha ?_) (faultWeight_nonneg (fun _ => hp) (fun _ => hq.le) T)) (total_nonneg t ht _ _)
  exact fun i hi => (mem_union.1 (mem_sdiff.1 hi).1).resolve_left (mem_sdiff.1 hi).2

private theorem first_card (z : Fin n ↪ ℕ) (hz : ∀ i, 0 < z i) :
    #(block z w 0) ≤ w - 1 := by
  have h : #(block z w 0) ≤ #(Ico 1 w) := by
    refine card_le_card_of_injOn z (fun i hi => ?_) z.injective.injOn
    exact mem_Ico.2 ⟨hz i, by simpa using (mem_block.1 hi).2⟩
  simpa [Nat.card_Ico] using h

private theorem edge_cost (z : Fin n ↪ ℕ) (hz : ∀ i, 0 < z i) (E : Finset (Fin n)) :
    (#(E \ (E \ block z w 0)) : ℝ) ≤ ↑(w - 1 : ℕ) := by
  norm_cast
  refine le_trans (card_le_card ?_) (first_card z hz)
  intro i hi
  simp only [mem_sdiff] at hi
  tauto

private theorem paired_test {g : Finset (Fin n) → ℝ}
    (hg : ∀ E F, g E + g F ≤ 2 * #(E ∪ F)ᶜ) (w : ℕ) (E F : Finset (Fin n)) :
    g (E \ block (forward n) w 0) + g (F \ block (backward n) w 0) ≤
      4 * ((w - 1 : ℕ) : ℝ) + 2 * #(block (forward n) (n + 2) 0 \ (E ∪ F)) := by
  have he : block (forward n) (n + 2) 0 = univ := by
    ext i
    simp only [mem_univ, mem_block, forward_apply, iff_true]
    omega
  rw [he, ← compl_eq_univ_sdiff]
  refine (hg _ _).trans ?_
  have h₁ := edge_cost (w := w) (forward n) (fun i => by rw [forward_apply]; omega) E
  have h₂ := edge_cost (w := w) (backward n) (fun i => by rw [backward_apply]; omega) F
  linarith only [h₁, h₂, CommonBound.covered E F
    (E \ block (forward n) w 0) (F \ block (backward n) w 0)]

private theorem common_renewal (hn : w < n + 2) (hw : 2 ≤ w) (hp : 0 ≤ p) (hq : p < 1)
    (h : (1 - p) * (1 + t) = 1) (ht : 0 < t) (hu : w * t ≤ 1)
    (hl : 1 ≤ 2 * w * p) (hD : 2 ≤ D)
    (hs : 24 * (1 - w * t) * D ^ 2 ≤ 1 ∨ 2048 * (1 - w * t) * D ≤ 1) :
    CommonBound (lost (window n w)) (faultWeight (fun _ => p))
      (2 * ((w - 1 : ℕ) : ℝ) + tail D * n) := by
  refine of_unit (faultWeight_nonneg (fun _ => hp) (fun _ => hq.le)) fun g ha hg => ?_
  have h₁ := padded hn hp hq h ht.le _ _ (forward_slots n w) (forward_windows n w) ha
  have h₂ := padded hn hp hq h ht.le _ _ (backward_slots n w) (backward_windows n w) ha
  have href (i : Fin n) : forward n i + backward n i + 1 = 0 + 0 + (n + 2) := by
    rw [forward_apply, backward_apply]
    omega
  have hf := hs.elim
    (fun hs' => cover (a := 0) (b := 0) (n := n + 2) (forward n).injective href
      hw hp hq h ht.le hu hl hD hs' _ _ (paired_test hg w))
    (fun hs' => cover_linear (a := 0) (b := 0) (n := n + 2) (forward n).injective href
      hw hp hq h ht.le hu hl hD hs' _ _ (paired_test hg w))
  have hz : 0 < total w t (n + 2) := by
    rw [total, ite_eq_right (by omega : n + 2 ≠ 0), ite_eq_left hn]
    positivity
  have hb := (add_le_add h₁ h₂).trans hf
  rw [← mul_add] at hb
  have he : (↑(n + 2 - w) : ℝ) ≤ n := by exact_mod_cast (show n + 2 - w ≤ n by omega)
  linarith only [le_of_mul_le_mul_left hb hz, mul_le_mul_of_nonneg_left he (tail_pos D).le]

/-- **Finite near-covering converse.** A margin of at most
max(1/(36 D²),1/(3072 D)) leaves at most 1008 exp(-D/4) per bulk site in the dual
common-survivor bound. Valid for every length and all widths at least two. -/
theorem commonBound_near (n : ℕ) (hw : 2 ≤ w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hD : 2 ≤ D)
    (hm : 36 * (1 - (w + 1 : ℝ) * p) * D ^ 2 ≤ 1 ∨
      3072 * (1 - (w + 1 : ℝ) * p) * D ≤ 1) :
    CommonBound (lost (window n w)) (faultWeight (fun _ => p))
      (2 * ((w - 1 : ℕ) : ℝ) + tail D * n) := by
  have h₀ := mul_nonneg (tail_pos D).le (Nat.cast_nonneg n)
  rcases le_or_gt 1 ((w + 1 : ℝ) * p) with h | h
  · exact (commonBound n (by omega) hp' h).mono (le_add_of_nonneg_right h₀)
  rcases le_or_gt (n + 2) w with hn | hn
  · have hb := (commonBound_survival n (by omega : 0 < w) hp hp').cap
      (faultWeight_nonneg (fun _ => hp) (fun _ => hp')) (sum_faultWeight _)
    refine hb.mono (le_trans (min_le_right _ _) (le_trans ?_ (le_add_of_nonneg_right h₀)))
    rw [Fintype.card_fin]
    exact_mod_cast (show n ≤ 2 * (w - 1) by omega)
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hw₁ := mul_le_mul_of_nonneg_right hw' hp
  have hq : 2 / 3 ≤ 1 - p := by linarith
  have hq' : 0 < 1 - p := by linarith
  have hx : 36 * (1 - (w + 1 : ℝ) * p) ≤ 1 := by
    rcases hm with hm | hm
    · exact le_trans (le_mul_of_one_le_right (by linarith) (by nlinarith : 1 ≤ D ^ 2)) hm
    linarith only [h, hm, mul_le_mul_of_nonneg_left hD (sub_nonneg.2 h.le)]
  have hl : 1 ≤ 2 * w * p := by linarith
  have hp₀ : 0 < p := lt_of_le_of_ne hp (by intro he; rw [← he] at hl; linarith)
  refine common_renewal (t := p / (1 - p)) hn hw hp (by linarith) ?_
    (div_pos hp₀ hq') ?_ hl hD ?_
  · rw [mul_add, mul_one, mul_div_cancel₀ _ hq'.ne']
    ring
  · rw [← mul_div_assoc, div_le_iff₀ hq']
    linarith
  have he : (1 - p) * (1 - w * (p / (1 - p))) = 1 - (w + 1 : ℝ) * p := by
    field_simp
    ring
  rcases hm with hm | hm
  · left
    apply le_of_mul_le_mul_left _ hq'
    rw [← mul_assoc, mul_left_comm (1 - p), he]
    linarith only [hm, hq]
  right
  apply le_of_mul_le_mul_left _ hq'
  rw [← mul_assoc, mul_left_comm (1 - p), he]
  linarith only [hm, hq]

/-- For positive margin m = 1-(w+1)p, take the smaller of
1008 exp(-1/(24 √m)) and 1008 exp(-1/(12288 m)).
The bound is zero at or above the threshold. -/
noncomputable def criticalBound (w : ℕ) (p : ℝ) : ℝ :=
  if (w + 1 : ℝ) * p < 1 then
    let m := 1 - (w + 1 : ℝ) * p
    tail (max (1 / (6 * Real.sqrt m)) (1 / (3072 * m)))
  else 0

theorem criticalBound_nonneg (w : ℕ) (p : ℝ) : 0 ≤ criticalBound w p := by
  unfold criticalBound
  split
  · exact (tail_pos _).le
  exact le_rfl

theorem commonBound_critical (n : ℕ) (hw : 2 ≤ w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    CommonBound (lost (window n w)) (faultWeight (fun _ => p))
      (2 * ((w - 1 : ℕ) : ℝ) + criticalBound w p * n) := by
  unfold criticalBound
  split_ifs with hm
  swap
  · rw [zero_mul, add_zero]
    exact commonBound n (by omega) hp' (le_of_not_gt hm)
  let m := 1 - (w + 1 : ℝ) * p
  have hm₀ : 0 < m := sub_pos.2 hm
  let d := max (1 / (6 * Real.sqrt m)) (1 / (3072 * m))
  rcases le_or_gt 2 d with hd | hd
  · refine commonBound_near n hw hp hp' hd ?_
    change 36 * m * d ^ 2 ≤ 1 ∨ 3072 * m * d ≤ 1
    unfold d
    rw [max_def]
    split
    · right
      rw [mul_one_div, div_self (by positivity)]
    left
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hm₀.le]
    rw [show (6 : ℝ) ^ 2 = 36 by norm_num, mul_one_div, div_self (by positivity)]
  refine (commonBound_survival n (by omega : 0 < w) hp hp').mono
    (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)) _)
  apply le_trans (survivalBound_le w hp hp')
  rw [max_eq_left hm₀.le]
  change 2 * m ≤ 1008 * Real.exp (-d / 4)
  have h₁ : m ≤ 1 := sub_le_self _ (by positivity)
  linarith only [h₁, hd, Real.add_one_le_exp (-d / 4)]

open Filter

/-- **Inverse-margin exponential ceiling for the quantum rate.**
This holds for arbitrary coding and decoding channels. -/
theorem le_criticalBound (hw : 2 ≤ w) (hp : 0 ≤ p) (hp' : p ≤ 1) {R : ℝ}
    (ha : Achievable (fun n => lost (window n w)) (fun _ => faultWeight (fun _ => p)) R) :
    R ≤ criticalBound w p := by
  refine ha.le_of_commonBound (fun _ => faultWeight_nonneg (fun _ => hp) (fun _ => hp'))
    (fun _ => sum_faultWeight _) (b := fun n => 2 * ((w - 1 : ℕ) : ℝ) + criticalBound w p * n)
    (Eventually.of_forall fun n => commonBound_critical n hw hp hp') ?_
  have hb := (tendsto_const_div_atTop_nhds_zero_nat (2 * ((w - 1 : ℕ) : ℝ))).add_const
    (criticalBound w p)
  rw [zero_add] at hb
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [add_div, mul_div_cancel_right₀ _ (by positivity)]

end HazardLoss.Line
