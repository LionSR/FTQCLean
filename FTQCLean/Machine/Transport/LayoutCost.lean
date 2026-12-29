/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.HistoryLaw

/-!
# Gate and pulse costs with adaptive stopping

The controller may choose the output atoms on the fly. If the data
locations in the plane are specified, one deterministic density
bounds all successful histories and there is no selection penalty.
-/

open Finset Module Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {G : B → Pauli δ}
  {u t w d : ℕ} {H : ℕ → ℕ} {y D T₂ : ℝ}

/-- Coarse grid price plus the cost of resolving the occupied output regions. -/
noncomputable def weightedLaunches (n d t : ℕ) (σ : List (Op A)) : ℝ :=
  2 * (σ.map czCount).sum * ((2 : ℝ) ^ t)⁻¹ +
    (σ.map pulsing).sum * (8 * ((2 : ℝ) ^ t - 1) * n / d)

theorem dyadic_nonneg (t : ℕ) : 0 ≤ (2 : ℝ) ^ t - 1 :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

/-- The final atom names may vary, as may all intermediate locations. -/
def Layout (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω) (ok : Ω → Prop)
    (f : Ω → δ ↪ A) (pos : δ → Point) : Prop :=
  ∀ ω σ R r, Path K c prog ω σ R r → ok ω →
    ∀ tr : Trace (Machine params A), Schedule.run (Machine params A) c σ = some tr →
      Conf.pos tr.finalConf ∘ f ω = pos

theorem demand_loss (n k d w t : ℕ) :
    (survivingDemand n k d w 0 : ℝ) ≤ survivingDemand n k d w t +
      (blockWidth n d w : ℝ) * t := by
  exact_mod_cast (show survivingDemand n k d w 0 ≤ survivingDemand n k d w t +
    blockWidth n d w * t by simp only [survivingDemand, mul_zero]; omega)

/-- **Heralded gate-pulse bound for a specified layout.** Only the
successful histories are constrained. Every choice of scale `2^t` gives
a certificate for the same output tests. -/
theorem layout_deficit {pos : δ → Point} (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hpos : Layout K c prog ok f pos)
    (hbudget : ∀ ω σ R r, Path K c prog ω σ R r → ok ω →
      4 * transportRange params D * weightedLaunches (Fintype.card δ) d t σ ≤ y) :
    Deficit K c prog ok C f
      ((survivingDemand (Fintype.card δ) C.numLogical d w 0 - y) /
        max 4 (blockWidth (Fintype.card δ) d w : ℝ)) := by
  classical
  let n := Fintype.card δ
  let m := blockWidth n d w
  let M := max 4 (m : ℝ)
  let a := fun p => ((2 : ℝ) ^ t)⁻¹ + radialDensity pos d t p
  let s := log 2 / M
  have ha (p) : 0 ≤ a p := add_nonneg (by positivity) (density_nonneg ..)
  have hM : 4 ≤ M := le_max_left ..
  have hM' : 0 < M := by linarith
  have hs : 0 ≤ s := div_nonneg (log_nonneg (by norm_num)) hM'.le
  have he : M * s = log 2 := mul_div_cancel₀ _ hM'.ne'
  have hs' : 4 * s ≤ log 2 := (mul_le_mul_of_nonneg_right hM hs).trans_eq he
  apply deficit_of_bits
  intro x
  let X : Statistic A Ω := fun _ σ R _ => exp (4 * s * surplus params D a c σ R)
  have hx : mean K c prog x X ≤ 1 :=
    spatial_moment hl hk hu hH hD hD' ha (by positivity) hs' x
  refine le_trans (mean_le ?_) hx
  intro ω σ R r hpath
  by_cases hok : ok ω
  · obtain ⟨tr, hr⟩ := hpath.run hl
    have hloc := hpos ω σ R r hpath hok tr hr
    have hj : Function.Injective pos := hloc ▸ ((run_spec hp hsep hr).1.comp (f ω).injective)
    let j := C.rank - finrank F2 (checks R (f ω) C)
    have hc := hpath.demand hr hd (by omega) hG hw (f ω)
    dsimp only at hc
    rw [hloc] at hc
    let W := ((wireNetwork params c σ R).map (clipped a)).sum
    have hb : (survivingDemand n C.numLogical d w j : ℝ) ≤ 4 * W := hc.radial_bound hj hd' t
    have hwt : launches params a c σ ≤ weightedLaunches n d t σ := by
      have h0 := dyadic_nonneg t
      rw [launches_add, launches_const hr]
      exact add_le_add le_rfl
        (launches_local hr hp hsep (by positivity) (total_density pos d t))
    have hpay := (mul_le_mul_of_nonneg_left hwt
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (range_nonneg params hD'))).trans
        (hbudget ω σ R r hpath hok)
    have hj' : (m : ℝ) * j ≤ M * j :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
    have hlow : (survivingDemand n C.numLogical d w 0 : ℝ) - y ≤
        4 * surplus params D a c σ R + M * j := by
      unfold surplus
      unfold W at hb
      linarith only [hb, hpay, hj', demand_loss n C.numLogical d w j]
    rw [bitTest, ite_eq_left hok]
    apply exp_le_exp.mpr
    change ((survivingDemand n C.numLogical d w 0 - y) / M - j) * log 2 ≤ _
    rw [sub_mul, div_mul_eq_mul_div, mul_div_assoc]
    change _ * s - _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right hlow hs, congrArg (fun a => (j : ℝ) * a) he]
  rw [bitTest, ite_eq_right hok]
  exact (exp_pos _).le

end AtomArray.Transport.PhaseNoise.Feedback
