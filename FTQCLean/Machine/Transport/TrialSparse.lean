/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.TrialGate
import FTQCLean.Machine.Transport.CenterEntropy

/-!
# An adaptive gate and pulse converse with arbitrary score penalty

Sum exponential moments over the predictable profiles that one
might need. On every history one profile covers the actual output,
regardless of the history's probability or choice of carriers. The
description alphabet scales with the number of paired endpoints.
-/

open Real Finset AtomArray.Transport.PhaseNoise.Feedback

namespace AtomArray.Transport.PhaseNoise.Trial

variable {A Ω δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {u d L M : ℕ} {H : ℕ → ℕ} {V : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω} {v X D T₂ m b y : ℝ} {f : Ω → δ ↪ A}

/-- **Finite description bound.** This exposes the exact Hamming
volume and allows an arbitrary outer scale `2^t`. -/
theorem sparse (h : Trial K u H V c P v)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hd : 2 ≤ d)
    (hcost : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
      2 * (σ.map czCount).sum ≤ M ∧ (σ.map pulsing).sum ≤ L)
    (hm : 4 ≤ m) (hb : 0 < b) (hc : Demands params c P V f d X b m)
    (t : ℕ) :
    let s := Fintype.card δ / d
    exp ((X - 4 * transportRange params D * centerWork t M L s) / m * log 2) * v ≤
      b * hammingBallCard 2 (M * (4 * 2 ^ t) ^ 2) s := by
  intro s
  have hm' : 0 < m := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  let a := 4 / m * log 2
  have ha : a ≤ log 2 := mul_le_of_le_one_left hlog.le ((div_le_one hm').mpr hm)
  let W (V : Finset (CenterLetter t M)) (X : List Point) :=
    centerDensity t (CenterLetter.decode V X)
  let F (V : Finset (CenterLetter t M)) : Statistic A Ω := fun _ σ R _ =>
    exp (a * surplus params D (W V (launchLog params c σ)) c σ R)
  have ht : Trial K u H (fun ω => 1 * V ω) c P v := by simpa
  refine ht.from_moment (W := fun _ => 1) (fun _ => zero_le_one) hb hc fun prog hprog => ?_
  refine ⟨∑ V ∈ CenterLetter.catalog t M s, F V, ?_, ?_⟩
  · rw [map_sum]
    have he (V : Finset (CenterLetter t M)) : mean K c prog 0 (F V) ≤ 1 :=
      predictable_moment (a := W V) hprog hk hu hH hD hD' (fun _ => centerDensity_nonneg _ _)
        (CenterLetter.stable V) (by unfold a; positivity) ha 0
    refine (sum_le_sum fun V _ => he V).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_one, CenterLetter.card_catalog]
  intro ω σ R z _
  simp only [Finset.sum_apply]
  have hn (V : Finset (CenterLetter t M)) : 0 ≤ F V ω σ R z := (exp_pos _).le
  refine ⟨sum_nonneg fun V _ => hn V, ?_⟩
  intro hω hv tr hr k hcut
  rw [mul_one]
  obtain ⟨hM, hL⟩ := hcost ω σ R hω hv ⟨tr, hr⟩
  have hj := (run_spec hp hsep hr).1.comp (f ω).injective
  obtain ⟨V, he, hx⟩ := sparse_surplus hr hp hsep hM hL hM hd hj hD' hcut t
  refine le_trans ?_ (single_le_sum (f := fun V => F V ω σ R z) (fun V _ => hn V) he)
  apply exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx hm'.le)
    hlog.le).trans_eq ?_
  unfold a W
  ring

end AtomArray.Transport.PhaseNoise.Trial
