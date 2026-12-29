/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.BoundedLinks

/-!
# Total work and local work per pulse

Charge each gate endpoint half a contact and one outgoing wire.
One endpoint can occur at each spatial site per nonempty pulse.
Thus the number of gates controls total expected work and the
number of pulses controls expected work at any site.
-/

open Finset Real

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)} {o : Op A}

private theorem charge_contacts (hv : (Machine params A).valid c o = true) (χ : Point → ℝ) :
    ((contacts c.pos o).map fun e => χ e.1 + χ e.2).sum = ∑ i ∈ coupled o, χ (c.pos i) := by
  by_cases ho : ∃ ps, o = .rydberg ps
  · obtain ⟨ps, rfl⟩ := ho
    simp only [Machine, validRydbergB, Bool.and_eq_true] at hv
    have he := nodupB_sound hv.1.1
    rw [contacts, sum_pulseLinks, coupled, interactions_rydberg he, List.sum_toFinset _ he]
  have h : contacts c.pos o = [] ∧ czCount o = 0 := by
    cases o <;> simp_all [contacts, czCount]
  have he := card_coupled hv
  rw [h.2, mul_zero, card_eq_zero] at he
  simp [h.1, he]

theorem coupled_free (hv : (Machine params A).valid c o = true) (ho : pulsing o = 0) :
    coupled o = ∅ := by
  have hc : czCount o = 0 := by
    cases o with
    | rydberg ps => cases ps with
      | nil => rfl
      | cons => exact False.elim (one_ne_zero ho)
    | _ => rfl
  rw [← card_eq_zero, card_coupled hv, hc, mul_zero]

theorem gate_count_le_pulses (hr : Schedule.run (Machine params A) c σ = some tr) :
    2 * (σ.map czCount).sum ≤ Fintype.card A * (σ.map pulsing).sum := by
  induction σ generalizing c tr with
  | nil => simp
  | cons o r ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    simp only [List.map_cons, List.sum_cons, mul_add]
    refine Nat.add_le_add ?_ (ih hr')
    rw [← card_coupled hv]
    by_cases ho : pulsing o = 0
    · simp [coupled_free hv ho]
    exact (card_le_univ _).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ho))

namespace PhaseNoise.SiteLaw

variable {κ : SiteLaw A} {D s : ℝ}

/-- Price of one endpoint and its outgoing interval. -/
noncomputable def perAtom (params : Params) (s D : ℝ) : ℝ :=
  s * contactLength params / 2 + slope s * D

theorem perAtom_nonneg (params : Params) (hs : 0 ≤ s) (hD : 0 ≤ D) :
    0 ≤ perAtom params s D :=
  add_nonneg (by positivity) (mul_nonneg (slope_nonneg hs) hD)

private theorem BoundedLinks.step (hl : κ.BoundedLinks params c D (o :: σ))
    (hv : (Machine params A).valid c o = true) (hs : 0 ≤ s)
    (χ : Point → ℝ) (hχ : ∀ p, 0 ≤ χ p)
    (z : Link → ℝ) (hz : ∀ e, z e ≤ χ e.1 * length e) :
    κ.traffic params c s (o :: σ) z ≤
      perAtom params s D * (∑ i ∈ coupled o, χ (c.pos i)) +
      κ.traffic params ((Machine params A).next c o) s σ z := by
  rw [traffic_cons, perAtom, add_mul]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · rw [← charge_contacts hv χ, mul_div_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun e he => ?_
    have hh := contacts_length hv he
    have h₁ := (hz e).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (hχ _))
    have hh' : length e.swap ≤ contactLength params := by
      simp only [length, Prod.fst_swap, Prod.snd_swap] at *
      omega
    have h₂ := (hz e.swap).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh') (hχ _))
    simp only [Prod.fst_swap] at h₂
    linarith only [h₁, h₂]
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_left (hz _) (mul_nonneg (slope_nonneg hs)
    (κ.survival_nonneg ..))).trans ?_
  change _ * (χ (c.pos i) * _) ≤ _
  have h := mul_le_mul_of_nonneg_left (hl.1 i hi) (mul_nonneg (slope_nonneg hs) (hχ (c.pos i)))
  linarith only [h]

/-- The total charge depends on the number of gates alone. -/
theorem BoundedLinks.total (hl : κ.BoundedLinks params c D σ)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hs : 0 ≤ s) :
    (κ.traffic params c s σ).cost length ≤
      2 * ((σ.map czCount).sum : ℝ) * perAtom params s D := by
  unfold LinkMeasure.cost
  induction σ generalizing c tr with
  | nil => simp [traffic]
  | cons o r ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    refine (hl.step hv hs (fun _ => 1) (fun _ => zero_le_one) _ (by simp)).trans ?_
    refine (add_le_add le_rfl (ih hl.2 hr')).trans_eq ?_
    rw [sum_const, card_coupled hv, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      List.map_cons, List.sum_cons, Nat.cast_add]
    ring

/-- Uniform local charge. An atom may move or be read out any number
of times between contacts. It can supply at most one endpoint per pulse. -/
theorem BoundedLinks.local_work (hl : κ.BoundedLinks params c D σ)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hs : 0 ≤ s) (hD : 0 ≤ D)
    (U : Finset Point) :
    (κ.traffic params c s σ).outgoing U ≤
      (σ.map pulsing).sum * perAtom params s D * U.card := by
  let χ := fun p => if p ∈ U then (1 : ℝ) else 0
  have hχ : ∀ p, 0 ≤ χ p := by intro p; unfold χ; split <;> norm_num
  unfold LinkMeasure.outgoing LinkMeasure.cost
  induction σ generalizing c tr with
  | nil => simp [traffic]
  | cons o r ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    have he : (∑ i ∈ coupled o, χ (c.pos i)) ≤ pulsing o * (U.card : ℝ) := by
      by_cases ho : pulsing o = 0
      · simp [coupled_free hv ho, ho]
      refine (sum_le_univ_sum_of_nonneg (fun _ => hχ _)).trans ?_
      have hx : (∑ i, χ (c.pos i)) = (sites c.pos U).card := by simp [χ, sites]
      rw [hx]
      exact_mod_cast (card_sites_le hp U).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ho))
    refine (hl.step hv hs χ hχ _ (fun e => by simp [fromRegion, χ])).trans ?_
    have ht := ih hl.2 hr' (next_injective hp hsep hv)
    refine (add_le_add (mul_le_mul_of_nonneg_left he (perAtom_nonneg params hs hD)) ht).trans_eq ?_
    rw [List.map_cons, List.sum_cons, Nat.cast_add]
    ring

end PhaseNoise.SiteLaw

end AtomArray.Transport
