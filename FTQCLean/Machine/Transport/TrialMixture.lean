/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CenterPrefix
import FTQCLean.Machine.Transport.TrialJoint

/-!
# Adaptive gate and pulse prices with no deadline

A protocol may run for widely different numbers of pulses depending
on its measurement results. Average the exponential transport tests
over a single distribution of predictable profiles. Even if the best
profile depends on the full output, its price is charged to the actual
path. The maximum length of a path drops out of the comparison.
-/

open Real Finset

namespace AtomArray.Transport.PhaseNoise

open Feedback

variable {A Ω δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {u d : ℕ} {H : ℕ → ℕ} {V W : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω} {v X D T₂ m b y : ℝ} {f : Ω → δ ↪ A}

private theorem horizon (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω) :
    ∃ p : ℕ, ∀ ω σ R z, Path K c prog ω σ R z → 2 * (σ.map czCount).sum ≤ p := by
  induction prog generalizing c with
  | stop ω =>
    refine ⟨0, ?_⟩
    intro _ _ _ _ h
    cases h
    simp
  | act o next ih =>
    let c' := (Machine params A).next c o
    choose p hp using fun j (a : Fin (K.layer c o j).gates.numMeas → F2) =>
      ih j (List.ofFn a) c'
    refine ⟨2 * czCount o + ∑ j, ∑ a, p j a, ?_⟩
    intro ω σ R z ht
    cases ht with
    | act j a hl =>
      rw [List.map_cons, List.sum_cons, mul_add]
      apply Nat.add_le_add_left
      exact (hp j a _ _ _ _ hl).trans ((single_le_sum (f := p j) (fun _ _ => Nat.zero_le _)
        (mem_univ a)).trans (single_le_sum (f := fun j => ∑ a, p j a)
          (fun _ _ => Nat.zero_le _) (mem_univ j)))

namespace Trial

/-- **Simultaneous exponential prices at any grid scale.** Compared
with counting profiles, this removes all dependence on a horizon,
retaining the same spatial charge. Each path pays its own bill. -/
theorem priced_scale (h : Trial K u H (fun ω => W ω * V ω) c P v) (hW : ∀ ω, 0 ≤ W ω)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hd : 2 ≤ d)
    (hm : 4 ≤ m) (hb : 0 < b) (hc : Demands params c P V f d X b m)
    (t : ℕ)
    (hcost : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
        W ω ≤ exp ((y - spatialCharge params D m *
          centerWork t (2 * (σ.map czCount).sum) (σ.map pulsing).sum
            (Fintype.card δ / d)) / m * log 2)) :
    exp ((X - y) / m * log 2) * v ≤ b := by
  let s := Fintype.card δ / d
  have hm' : 0 < m := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let a := 4 / m * log 2
  have ha : a ≤ log 2 := mul_le_of_le_one_left hlog.le ((div_le_one hm').mpr hm)
  rw [← mul_one b]
  refine h.from_moment hW hb hc fun prog hprog => ?_
  obtain ⟨p, hp'⟩ := horizon K c prog
  obtain ⟨pV, hn, ht, hprice⟩ := CenterLetter.prior t p
  let F (V : Finset (CenterLetter t p)) : Statistic A Ω := fun _ σ R _ =>
    exp (a * surplus params D
      (centerDensity t (CenterLetter.decode V (launchLog params c σ))) c σ R)
  refine ⟨∑ V, pV V • F V, ?_, ?_⟩
  · simp only [map_sum, map_smul, smul_eq_mul]
    refine le_trans (sum_le_sum ?_) ht.le
    intro V _
    apply mul_le_of_le_one_right (hn V)
    exact predictable_moment (a := fun X => centerDensity t (CenterLetter.decode V X))
      hprog hk hu hH hD hD' (fun _ => centerDensity_nonneg _ _)
      (CenterLetter.stable V) (by unfold a; positivity) ha 0
  intro ω σ R z hpath
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨sum_nonneg fun V _ => mul_nonneg (hn V) (exp_pos _).le, ?_⟩
  intro hω hv tr hr k hcut
  have hj := (run_spec hp hsep hr).1.comp (f ω).injective
  obtain ⟨V, he, hx⟩ := sparse_surplus hr hp hsep le_rfl le_rfl (hp' _ _ _ _ hpath)
    hd hj hD' hcut t
  have hnil (hL : (σ.map pulsing).sum = 0) : (launchLog params c σ).length = 0 := by
    have hg := gate_count_le_pulses hr
    rw [hL, mul_zero] at hg
    exact (length_launchLog hr).trans (Nat.eq_zero_of_le_zero hg)
  have hpV := hprice (launchLog params c σ) (σ.map pulsing).sum s hnil V
    (CenterLetter.mem_catalog.mp he)
    (fun Z => exp (a * surplus params D (centerDensity t Z) c σ R))
    (fun _ => (exp_pos _).le)
  rw [length_launchLog hr] at hpV
  let C := centerWork t (2 * (σ.map czCount).sum) (σ.map pulsing).sum s
  apply le_of_mul_le_mul_left _ (exp_pos (C / 4))
  refine le_trans ?_ hpV
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hcost _ _ _ hω hv ⟨tr, hr⟩) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hx hm'.le) hlog.le).trans_eq ?_)
  · unfold C s spatialCharge
    field_simp
    ring
  unfold a
  ring

end Trial

end AtomArray.Transport.PhaseNoise
