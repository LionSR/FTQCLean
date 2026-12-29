/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.TrialPulse

/-!
# Exponential moments for spatial demands with arbitrary penalty

A test bounded on each history by the spatial crossing demand may
be compared with any nonnegative statistic majorizing its exponential
on the accepted event. The statistic can depend on the whole history.
This makes the same comparison available for one charge profile and
for a finite collection chosen after observing the output.
-/

open Real Finset AtomArray.Transport.PhaseNoise.Feedback

namespace AtomArray.Transport.PhaseNoise.Trial

variable {A Ω δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {u d : ℕ} {H : ℕ → ℕ} {V : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω} {v X m b y z : ℝ} {f : Ω → δ ↪ A}

/-- Only positive-score paths enter the pointwise comparison. -/
theorem from_moment {W : Ω → ℝ} (h : Trial K u H (fun ω => W ω * V ω) c P v)
    (hW : ∀ ω, 0 ≤ W ω) (hb : 0 < b)
    (hc : Demands params c P V f d X b m)
    (hZ : ∀ prog : Feedback A Ω, Legal K u H c prog →
      ∃ Z : Statistic A Ω, mean K c prog 0 Z ≤ z ∧
        ∀ ω σ R s, Path K c prog ω σ R s → 0 ≤ Z ω σ R s ∧
          (P ω σ R → 0 < V ω → ∀ tr, Schedule.run (Machine params A) c σ = some tr →
            ∀ k, CutDemand (Conf.pos tr.finalConf ∘ f ω) (wireNetwork params c σ R) d k →
              exp (((k : ℝ) - y) / m * log 2) * W ω ≤ Z ω σ R s)) :
    exp ((X - y) / m * log 2) * v ≤ b * z := by
  obtain ⟨prog, hl, hp, he⟩ := h.control
  obtain ⟨Z, hz, ht⟩ := hZ prog hl
  let p := exp ((X - y) / m * log 2) / b
  have hh : mean K c prog 0 (p • (fun ω _ _ _ => W ω * V ω : Statistic A Ω)) ≤ z := by
    refine le_trans (mean_le ?_) hz
    intro ω σ R s hw
    obtain ⟨hn, ht'⟩ := ht ω σ R s hw
    change p * (W ω * V ω) ≤ Z ω σ R s
    rw [mul_left_comm]
    by_cases hv : 0 < V ω
    · have ha := hp ω σ R s hw
      obtain ⟨tr, hr⟩ := hw.run hl
      obtain ⟨k, hk, hv'⟩ := hc ω σ R ha hv hw.aligned tr hr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (shift_score hb hv' y) (hW ω)).trans (ht' ha hv tr hr k hk)
    exact (mul_nonpos_of_nonneg_of_nonpos (hW ω) (mul_nonpos_of_nonneg_of_nonpos
      (by unfold p; positivity) (not_lt.mp hv))).trans hn
  rw [map_smul, smul_eq_mul] at hh
  have h' := (mul_le_mul_of_nonneg_left (he 0) (by unfold p; positivity : 0 ≤ p)).trans hh
  unfold p at h'
  rwa [div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm _ b] at h'

end AtomArray.Transport.PhaseNoise.Trial
