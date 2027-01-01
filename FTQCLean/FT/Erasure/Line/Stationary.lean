/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Poisson

/-!
# Finite sections of a stationary loss process

Include all starts which can hit the section, even those outside it.
A finite net rate is now directly achievable without any subtraction
for the boundary. Adjacent sections share triggers. Only their marginal
laws enter the comparison.
-/

open Filter Finset PatternLoss Real
open scoped Topology

namespace HazardLoss.Line

variable {m w : ℕ} {p : ℝ}

/-- Windows clipped to the section. The start with index j is displaced
by w − 1 so the triggers seen at i have indices i through i + w − 1. -/
def clipped (m w : ℕ) (j : Fin (m + (w - 1))) : Finset (Fin m) :=
  univ.filter fun i => i.val ≤ j.val ∧ j.val < i.val + w

@[simp] theorem mem_clipped {j : Fin (m + (w - 1))} {i : Fin m} :
    i ∈ clipped m w j ↔ i.val ≤ j.val ∧ j.val < i.val + w := by simp [clipped]

theorem card_incident_clipped (i : Fin m) :
    (incident (clipped m w) i).card = w := by
  have he : incident (clipped m w) i =
      (Ico i.val (i.val + w)).attachFin (fun j hj => by rw [mem_Ico] at hj; omega) := by
    ext
    simp only [mem_incident, mem_clipped, mem_attachFin, mem_Ico]
  rw [he, card_attachFin, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem expected_clipped (m w : ℕ) (p : ℝ) :
    ∑ A, faultWeight (fun _ => p) A * ((lost (clipped m w) A).card : ℝ) =
      m * (1 - (1 - p) ^ w) := by
  rw [expected_card]
  simp_rw [fun i => rate_uniform _ p (card_incident_clipped (w := w) (m := m) i)]
  simp [mul_sub]

/-- Maximum finite net logical rate under the stationary marginal law. -/
noncomputable def stationaryScore (m w : ℕ) (p : ℝ) : ℝ :=
  stabilizerOptimum (lost (clipped m w)) (faultWeight fun _ => p) / m

/-- The internal-trigger loss law is smaller in stochastic order. -/
theorem open_le_clipped (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : Finset (Fin m) → ℝ) (hf : Monotone f) :
    ∑ A, faultWeight (fun _ => p) A * f (lost (window m w) A) ≤
    ∑ A, faultWeight (fun _ => p) A * f (lost (clipped m w) A) := by
  let e : Fin (m + 1 - w) ↪ Fin (m + (w - 1)) :=
    ⟨fun j => ⟨j.val + (w - 1), by omega⟩, fun _ _ h => Fin.ext (Nat.add_right_cancel
      (congrArg Fin.val h))⟩
  have he := sum_faultWeight_comp e (fun _ => p) (fun A => f (lost (window m w) A))
  simp only [Function.comp_def] at he
  rw [← he]
  refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hf ?_)
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp') A)
  intro i hi
  obtain ⟨j, hj, hji⟩ := (mem_lost _).mp hi
  rw [mem_window] at hji
  exact (mem_lost _).mpr ⟨e j, (mem_filter.mp hj).2, mem_clipped.mpr (by
    rw [show (e j).val = j.val + (w - 1) from rfl]; omega)⟩

/-- Restoring the exterior triggers only increases the advantage over
the bare rate. It can only decrease the absolute finite score. -/
theorem stationaryScore_bounds (hm : 0 < m) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    advantage m w p + (2 * (1 - p) ^ w - 1) ≤ stationaryScore m w p ∧
    stationaryScore m w p ≤ score m w p := by
  have hb := stabilizerOptimum_order (X := lost (window m w)) (Y := lost (clipped m w))
    (u := faultWeight fun _ => p) (v := faultWeight fun _ => p) (open_le_clipped hw hp hp')
  rw [expected_clipped, expected_card] at hb
  refine ⟨?_, div_le_div_of_nonneg_right hb.1 (Nat.cast_nonneg m)⟩
  unfold advantage score stationaryScore
  field_simp
  linarith only [hb.2]

theorem stationaryScore_mul (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) {t : ℕ} (ht : 0 < t) :
    stationaryScore m w p ≤ stationaryScore (t * m) w p := by
  let h : Fintype.card (Fin t) * m ≤ t * m := by simp
  let e : Fin m × Fin t ↪ Fin (t * m) :=
    (Equiv.prodComm _ _).toEmbedding.trans (rowStarts h (by decide : 0 < 1))
  let z (k : Fin t) := (Fintype.equivFin _ k).val * m
  have hz (k : Fin t) : z k + m ≤ t * m := by
    have hf := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (Fintype.equivFin _ k).isLt)
    rw [Nat.succ_mul] at hf
    exact hf.trans h
  let a (k : Fin t) : Fin (m + (w - 1)) ↪ Fin (t * m + (w - 1)) :=
    ⟨fun r => ⟨z k + r.val, by have := hz k; omega⟩,
      fun _ _ hr => Fin.ext (Nat.add_left_cancel (congrArg Fin.val hr))⟩
  let B (k : Fin t) (A : Finset (Fin (t * m + (w - 1)))) :=
    lost (clipped m w) (univ.filter fun r => a k r ∈ A)
  have hsub (k A i) (hi : e (i, k) ∈ lost (clipped (t * m) w) A) : i ∈ B k A := by
    obtain ⟨j, hj, hji⟩ := (mem_lost _).mp hi
    rw [mem_clipped, show (e (i, k)).val = z k + i.val from rfl] at hji
    let r : Fin (m + (w - 1)) := ⟨j.val - z k, by omega⟩
    have hr : a k r = j := Fin.ext (Nat.add_sub_of_le (by omega : z k ≤ j.val))
    exact (mem_lost _).mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr.symm ▸ hj⟩,
      mem_clipped.mpr (by dsimp [r]; omega)⟩
  have hpack := stabilizerOptimum_cover (X := lost (clipped m w))
    (u := faultWeight fun _ => p) (v := faultWeight fun _ => p) e B
    (faultWeight_nonneg (fun _ => hp) (fun _ => hp')) hsub
    (fun k f => sum_faultWeight_comp (a k) (fun _ => p) (fun A => f (lost (clipped m w) A)))
  rw [Fintype.card_fin] at hpack
  unfold stationaryScore
  rw [Nat.cast_mul, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' (by positivity)).mpr hpack) (Nat.cast_nonneg m)

theorem stationaryScore_limit (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Tendsto (fun m => stationaryScore m w p) atTop (𝓝 (stabilizerRate w p)) := by
  have h := (advantage_limit hw hp hp').add_const (2 * (1 - p) ^ w - 1)
  rw [sub_add_cancel] at h
  have hb := (eventually_gt_atTop 0).mono fun _ hm => stationaryScore_bounds hm hw hp hp'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h (stabilizer_limit hw hp hp').1
    (hb.mono fun _ h' => h'.1) (hb.mono fun _ h' => h'.2)

/-- There is no boundary cost on a stationary section of any length,
even when the section is shorter than the pulse. -/
theorem stationaryScore_le (hm : 0 < m) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    stationaryScore m w p ≤ stabilizerRate w p := by
  have ht : Tendsto (fun t => t * m) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_right t hm) tendsto_id
  exact ge_of_tendsto ((stationaryScore_limit hw hp hp').comp ht)
    ((eventually_gt_atTop 0).mono fun _ h => stationaryScore_mul m hp hp' h)


/-- The discrepancy in expected stabilizer ranks of any code on one
stationary section gives a rate increment at full density. -/
theorem stationary_gain_le (hm : 0 < m) (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : StabCode (Fin m)) :
    2 * (1 - p) ^ w - 1 + (∑ A, faultWeight (fun _ => p) A *
      ((S.stabilizerCount (lost (clipped m w) A) : ℝ) -
        S.stabilizerCount (lost (clipped m w) A)ᶜ)) / m ≤ stabilizerRate w p := by
  refine le_trans ?_ (stationaryScore_le hm hw hp hp')
  have h := meanLogical_eq (lost (clipped m w)) S (sum_faultWeight (fun _ => p))
  rw [Fintype.card_fin, expected_clipped] at h
  unfold meanSurviving at h
  have he := le_stabilizerOptimum (lost (clipped m w)) (faultWeight fun _ => p) S
  unfold netLogical at he
  unfold stationaryScore
  simp_rw [mul_sub (faultWeight _ _), sum_sub_distrib]
  field_simp
  linarith only [h, he]

/-- The continuum rate is the supremum of actual finite stationary
net rates at Poisson intensity θ. -/
theorem stationary_variational {θ : ℝ} (hθ : 0 ≤ θ) :
    IsLUB {r | ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ stationaryScore m d (poisson θ d) = r}
      (continuumRate θ) := by
  constructor
  · rintro _ ⟨d, m, hd, hm, rfl⟩
    obtain ⟨hp, hp', _⟩ := poisson_bounds hθ d
    exact (stationaryScore_le hm hd hp hp').trans (poisson_le_continuum hθ hd)
  intro b hb
  apply (continuum_variational hθ).2
  rintro _ ⟨d, m, hd, hm, rfl⟩
  obtain ⟨hp, hp', _⟩ := poisson_bounds hθ d
  rw [finiteRate, ← poisson_survival hd]
  exact (stationaryScore_bounds hm hd hp hp').1.trans (hb ⟨d, m, hd, hm, rfl⟩)

end HazardLoss.Line
