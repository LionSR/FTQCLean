/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.FeedbackFilter
import FTQCLean.Machine.Transport.SpatialCost

/-!
# Physical thresholds for adaptive programs

The threshold counts gates in successful attempts, including all work
before success. Restarting, changing carriers and using the dephasing
flags are allowed. Only moving atoms need to lose phase information.
-/

open Real Finset

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {G : B → Pauli δ}
  {y T₂ : ℝ} {u v e d w r : ℕ}

theorem Deficit.mono {a b : ℝ} (h : Deficit K c prog ok C f a) (hle : b ≤ a) :
    Deficit K c prog ok C f b := by
  intro η z hη hη' x T ht
  exact (h hη hη' x T ht).trans
    (exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right hle hη.le) z))

/-- **Adaptive gate bound.** If all accepting histories can support
at most `y` units of spatial demand, the unsupplied demand divided by
the block width is a deficit for every test. -/
theorem power_deficit (hT : 0 < T₂) (hκ : κ.OnMovers T₂)
    (hl : Legal K u (fun t => v * t ^ e) c prog) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hy : 0 ≤ y) (hbudget : ∀ ω σ R s, Path K c prog ω σ R s → ok ω →
      4 * ((σ.map czCount).sum : ℝ) *
        (contactLength params + 3 * coherentLength u v e T₂) ≤ y * √d) :
    Deficit K c prog ok C f
      ((survivingDemand (Fintype.card δ) C.numLogical d w 0 - y) /
        blockWidth (Fintype.card δ) d w) := by
  obtain ⟨l, hl₁, hl₂, hscale⟩ := SiteLaw.scale_of_gates hd' hy
  have hD : 0 ≤ coherentLength u v e T₂ := by unfold coherentLength; positivity
  have hH : ∀ i j, v * i ^ e + v * j ^ e ≤ v * (i + j) ^ e := by
    intro i j
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) he.ne')
  refine few_cz hl hκ hu hH (power_envelope hu he hT) hD hp hsep hd hk
    hG hw hl₁ hl₂ f ok ?_
  intro ω σ R s hpath hok
  have hs := pow_le_pow_left₀ (by positivity) (hbudget ω σ R s hpath hok) 2
  rw [mul_pow y, sq_sqrt (Nat.cast_nonneg _), mul_pow, mul_pow] at hs
  rw [show (4 : ℝ) ^ 2 = 16 by norm_num] at hs
  have hc := hscale hs
  have hm : 0 < (blockWidth (Fintype.card δ) d w : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (width_pos hd hd' hk hG hw)
  rw [mul_div_cancel₀ _ hm.ne']
  linarith only [hc]

/-- A generating-set independent form. It gives a linear deficit for good
codes below a constant fraction of the gate threshold. -/
theorem distance_deficit (hT : 0 < T₂) (hκ : κ.OnMovers T₂)
    (hl : Legal K u (fun t => v * t ^ e) c prog) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hy : 0 ≤ y) (hy' : y ≤ C.numLogical)
    (hbudget : ∀ ω σ R s, Path K c prog ω σ R s → ok ω →
      4 * ((σ.map czCount).sum : ℝ) *
        (contactLength params + 3 * coherentLength u v e T₂) ≤ y * √d) :
    Deficit K c prog ok C f (((C.numLogical : ℝ) - y) * d / (2 * Fintype.card δ)) := by
  obtain ⟨M, hM⟩ := C.exists_isBasis
  have hw : ∀ i, (M i).support.card ≤ Fintype.card δ := fun _ => card_le_univ _
  exact (power_deficit hT hκ hl hu he hp hsep hd hd' hk hM.isGeneratedBy hw hy hbudget).mono
    (SiteLaw.distance_le_deficit hd hd' hk hy')

variable [DecidableEq δ]

/-- **Heralding with perfect idle memory.** With at most
`k √d / (8 (R + 3 D))` CZ gates on accepted histories, the probability
of acceptance and passing the coherent radius-`r` test is exponentially
small in `k d / n` for the explicit range below. -/
theorem moving_only_repair (hT : 0 < T₂)
    (hl : Legal ((SiteLaw.movingOnly A hT).independentSplit params) u
      (fun t => v * t ^ e) c prog) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hbudget : ∀ ω σ R s,
      Path ((SiteLaw.movingOnly A hT).independentSplit params) c prog ω σ R s → ok ω →
      8 * ((σ.map czCount).sum : ℝ) *
        (contactLength params + 3 * coherentLength u v e T₂) ≤ C.numLogical * √d)
    (hr : r * log (48 * (Fintype.card δ : ℝ) ^ 2 / (C.numLogical * (d : ℝ))) ≤
      C.numLogical * (d : ℝ) / (24 * Fintype.card δ))
    (g : δ ↪ A) (f : Ω → δ ↪ A) (a : A → F2)
    (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ) (x : δ → F2) :
    accepted ((SiteLaw.movingOnly A hT).independentSplit params) c prog ok
      (observe g f a F fun J => J.errorProbability C r x) ≤
      exp (-(C.numLogical * (d : ℝ) / (16 * Fintype.card δ))) := by
  have H := distance_deficit (f := f) (ok := ok) hT (SiteLaw.movingOnly_exposes hT)
    hl hu he hp hsep hd hd' hk (y := C.numLogical / 2) (by positivity)
    (half_le_self (Nat.cast_nonneg _))
    (fun ω σ R s hpath hok => by linarith only [hbudget ω σ R s hpath hok])
  obtain ⟨M, hM⟩ := C.exists_isBasis
  have hw : ∀ i, (M i).support.card ≤ Fintype.card δ := fun _ => card_le_univ _
  exact (H.ball hM.isGeneratedBy hw r g a F x).half_cost hd hd' hk hr

end AtomArray.Transport.PhaseNoise.Feedback
