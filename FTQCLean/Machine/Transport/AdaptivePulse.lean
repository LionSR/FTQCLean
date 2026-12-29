/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.LayoutCost
import FTQCLean.Machine.Transport.CenterCost

/-!
# Adaptive pulses with arbitrary final locations

One coarse density and one density localized around a final data site
suffice. The controller can choose that site based on every observation.
The price of this choice is logarithmic in the number of gates and
the length scale, with no dependence on the size of the workspace.
-/

open Real Finset Module AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {G : I → Pauli δ}
  {u B t w d : ℕ} {H : ℕ → ℕ} {q y D T₂ : ℝ}

theorem deficit_of_moment {b : ℝ} (hb : 0 < b)
    (h : ∀ x, mean K c prog x (bitTest ok C f q) ≤ b) :
    Deficit K c prog ok C f (q - log b / log 2) := by
  classical
  have hl : 0 < log 2 := log_pos (by norm_num)
  have he : bitTest ok C f (q - log b / log 2) = b⁻¹ • bitTest ok C f q := by
    funext ω σ R r
    simp only [bitTest, Pi.smul_apply, smul_eq_mul]
    split
    · rw [sub_right_comm, sub_mul, div_mul_cancel₀ _ hl.ne', sub_eq_add_neg, exp_add,
        exp_neg, exp_log hb, mul_comm]
    rw [mul_zero]
  apply deficit_of_bits
  intro x
  rw [he, map_smul, smul_eq_mul, inv_mul_le_iff₀ hb, mul_one]
  exact h x

/-- A factor for the selection of a center, before taking the log. -/
noncomputable def centerFactor (params : Params) (D : ℝ) (B t : ℕ) : ℝ :=
  1 + log 2 * transportRange params D * (16 * B * ((2 : ℝ) ^ t - 1))

theorem centerFactor_ge (params : Params) (hD : 0 ≤ D) (B t : ℕ) :
    1 ≤ centerFactor params D B t := by
  have := range_nonneg params hD
  have := dyadic_nonneg t
  have := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  exact le_add_of_nonneg_right (by positivity)

/-- Demand divided by the combined weights of the two densities. -/
noncomputable def placementDeficit (params : Params) (D : ℝ) (n k d w B t : ℕ) (y : ℝ) : ℝ :=
  ((survivingDemand n k d w 0 : ℝ) - y) / (4 * (1 + n / (d : ℝ))) -
    log (centerFactor params D B t) / log 2

theorem coarse_width {n : ℕ} (hd : 0 < d) :
    ((max 1 (2 * n / d) : ℕ) : ℝ) ≤ 4 * (1 + n / (d : ℝ)) := by
  have h : ((2 * n / d : ℕ) : ℝ) ≤ 2 * (n / (d : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (2 * n) d
  rw [Nat.cast_max, Nat.cast_one]
  have := div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg (α := ℝ) d)
  exact max_le (by linarith) (by linarith)

private theorem balance_exp {r a b z : ℝ} (hr : 0 ≤ r)
    (h : z ≤ 4 * (a + r * b)) :
    exp (z / (4 * (1 + r)) * log 2) ≤
      (1 + r)⁻¹ * exp (log 2 * a) + (r / (1 + r)) * exp (log 2 * b) := by
  have hr' : 0 < 1 + r := by positivity
  have hm : (1 + r)⁻¹ + r / (1 + r) = 1 := by field_simp
  have hc := convexOn_exp.2 (Set.mem_univ (log 2 * a)) (Set.mem_univ (log 2 * b))
    (by positivity : 0 ≤ (1 + r)⁻¹) (by positivity : 0 ≤ r / (1 + r)) hm
  refine (exp_le_exp.mpr ?_).trans hc
  simp only [smul_eq_mul]
  field_simp
  linarith only [h]

private theorem mix_moments (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hB : ∀ ω σ R r, Path K c prog ω σ R r → (σ.map czCount).sum ≤ B)
    (x : A → F2) (U : Finset Point) (t : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    let a := fun _ : Point => ((2 : ℝ) ^ t)⁻¹
    let X : Statistic A Ω := fun _ σ R _ => exp (log 2 * surplus params D a c σ R)
    mean K c prog x ((1 + r)⁻¹ • X + (r / (1 + r)) • envelope params D c U t) ≤
      centerFactor params D B t := by
  intro a X
  have h₀ : mean K c prog x X ≤ centerFactor params D B t :=
    (show mean K c prog x X ≤ 1 from spatial_moment hl hk hu hH hD hD'
      (show ∀ p, 0 ≤ a p by intro; unfold a; positivity)
      (log_nonneg (by norm_num)) le_rfl x).trans (centerFactor_ge params hD' B t)
  have h₁ := envelope_mean hl hk hu hH hD hD' hB x U t
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (by positivity))
    (mul_le_mul_of_nonneg_left h₁ (by positivity))).trans_eq ?_
  change _ + _ * centerFactor params D B t = _
  rw [← add_mul, show (1 + r)⁻¹ + r / (1 + r) = 1 by field_simp, one_mul]

private theorem one_surplus [Nonempty δ] [DecidableEq δ]
    {σ : List (Op A)} {R : List (MaskedLayer A)} {tr : Trace (Machine params A)}
    {pos : δ → Point} {k : ℕ}
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hloc : Function.Injective pos) (hD : 0 ≤ D) (hd : 2 ≤ d)
    (hc : CutDemand pos (wireNetwork params c σ R) d k)
    (hbudget : 4 * transportRange params D * weightedLaunches (Fintype.card δ) d t σ ≤ y) :
    let r := Fintype.card δ / (d : ℝ)
    let a := fun _ : Point => ((2 : ℝ) ^ t)⁻¹
    ∃ i, (k : ℝ) - y ≤
      4 * (surplus params D a c σ R + r * surplus params D (radial t (pos i)) c σ R) := by
  intro r a
  obtain ⟨i, hi⟩ := hc.one_center hloc hd t
  have h₀ := dyadic_nonneg t
  have h₁ : launches params (radial t (pos i)) c σ ≤
      (σ.map pulsing).sum * (8 * ((2 : ℝ) ^ t - 1)) :=
    launches_local hr hp hsep (by positivity) (fun U => sum_radial U (pos i) t)
  have h₂ : launches params a c σ + r * launches params (radial t (pos i)) c σ ≤
      weightedLaunches (Fintype.card δ) d t σ := by
    rw [show a = (fun _ => ((2 : ℝ) ^ t)⁻¹) from rfl, launches_const hr, weightedLaunches]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h₁
      (by unfold r; positivity)).trans_eq ?_)
    unfold r
    ring
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (range_nonneg params hD))).trans hbudget
  refine ⟨i, ?_⟩
  unfold surplus r a at *
  linarith only [hi, h₃]

/-- The spatial moment used for both syndrome-transport and pure-state
tests. Only paths with positive score require a demand certificate. -/
theorem placement_mean [DecidableEq δ] [Nonempty δ] {Z : Statistic A Ω}
    (hl : Legal K u H c prog) (hk : κ.OnMovers T₂) (hu : 0 < u)
    (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hd : 2 ≤ d)
    (hB : ∀ ω σ R r, Path K c prog ω σ R r → (σ.map czCount).sum ≤ B)
    (x : A → F2)
    (hZ : ∀ ω σ R s, Path K c prog ω σ R s → 0 < Z ω σ R s →
      4 * transportRange params D * weightedLaunches (Fintype.card δ) d t σ ≤ y ∧
      ∀ tr, Schedule.run (Machine params A) c σ = some tr →
        ∃ k, CutDemand (Conf.pos tr.finalConf ∘ f ω) (wireNetwork params c σ R) d k ∧
        Z ω σ R s ≤ exp (((k : ℝ) - y) / (4 * (1 + Fintype.card δ / (d : ℝ))) * log 2)) :
    mean K c prog x Z ≤ centerFactor params D B t := by
  let r := Fintype.card δ / (d : ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨U, hU⟩ := finite_outputs K c prog
  refine le_trans (mean_le ?_) (mix_moments hl hk hu hH hD hD' hB x U t hr)
  intro ω σ R s hpath
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hz : 0 < Z ω σ R s
  · obtain ⟨tr, hrun⟩ := hpath.run hl
    have hj := (run_spec hp hsep hrun).1.comp (f ω).injective
    obtain ⟨hb, hc⟩ := hZ ω σ R s hpath hz
    obtain ⟨k, hcut, he⟩ := hc tr hrun
    obtain ⟨i, hi⟩ := one_surplus hrun hp hsep hj hD' hd hcut hb
    refine he.trans ((balance_exp hr hi).trans (add_le_add le_rfl ?_))
    exact mul_le_mul_of_nonneg_left
      (envelope_ge params hD' c (hU ω σ R s hpath tr hrun (f ω i)) t ω σ R s) (by positivity)
  have h₀ := zero_le_one.trans (envelope_ge_one params D c U t ω σ R s)
  exact (not_lt.mp hz).trans (add_nonneg (by positivity) (mul_nonneg (by positivity) h₀))

/-- **Adaptive output sites.** The controller may change the final
locations in response to the full observed history. A cap on the
total gate count pays only a log correction for that freedom. -/
theorem bounded_placement (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk' : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hB : ∀ ω σ R r, Path K c prog ω σ R r → (σ.map czCount).sum ≤ B)
    (hbudget : ∀ ω σ R r, Path K c prog ω σ R r → ok ω →
      4 * transportRange params D * weightedLaunches (Fintype.card δ) d t σ ≤ y) :
    Deficit K c prog ok C f
      (placementDeficit params D (Fintype.card δ) C.numLogical d w B t y) := by
  classical
  have hn : Nonempty δ :=
    Fintype.card_pos_iff.mp (by have := C.rank_add_numLogical; omega)
  apply deficit_of_moment (zero_lt_one.trans_le (centerFactor_ge params hD' B t))
  intro x
  apply placement_mean (f := f) (y := y) hl hk hu hH hD hD' hp hsep hd' hB x
  intro ω σ R s hpath hz
  have hok : ok ω := by
    by_contra hn
    simp [bitTest, hn] at hz
  refine ⟨hbudget ω σ R s hpath hok, fun tr hrun => ⟨_, hpath.demand hrun hd
    (by omega) hG hw (f ω), ?_⟩⟩
  simp only [bitTest, hok, ↓reduceIte]
  refine exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (log_nonneg (by norm_num)))
  let j := C.rank - finrank F2 (checks R (f ω) C)
  let n := Fintype.card δ
  have hw' : (blockWidth n d w : ℝ) ≤ 4 * (1 + n / (d : ℝ)) :=
    (Nat.cast_le.mpr (min_le_right ..)).trans (coarse_width (by omega))
  rw [div_sub' (by positivity), div_le_div_iff_of_pos_right (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg (α := ℝ) j),
    demand_loss n C.numLogical d w j]

end AtomArray.Transport.PhaseNoise.Feedback
