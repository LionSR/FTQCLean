/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Trial.CausalExperiment
import FTQCLean.Machine.Transport.CodeTests.RankDemand
import FTQCLean.Machine.Transport.Adaptive.FeedbackCap

/-!
# Adaptive spatial bound for a causal experiment

The score can include a herald. Histories on which it vanishes need
no pulse or gate cap. The admitted leaf relation is otherwise arbitrary,
provided that every positive score has a spatial demand.
-/

open Real Finset AtomArray.Transport.PhaseNoise.Feedback AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.Trial

variable {A Ω δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {κ : JointLaw A}
  {K : κ.Records params} {u B d t : ℕ} {H : ℕ → ℕ} {V : Ω → ℝ}
  {c : Conf A} {P : LeafRule A Ω} {v X D T₂ y b : ℝ} {f : Ω → δ ↪ A}

private theorem capped (h : Trial K u H V c P v) (hV : ∀ ω, 0 ≤ V ω)
    (hB : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) → (σ.map czCount).sum ≤ B) :
    ∃ prog : Feedback A Ω, Legal K u H c prog ∧
      (∀ ω σ R s, Path K c prog ω σ R s → (σ.map czCount).sum ≤ B) ∧
      (∀ ω σ R s, Path K c prog ω σ R s → 0 < V ω → P ω σ R) ∧
      v ≤ mean K c prog 0 (fun ω _ _ _ => V ω) := by
  obtain ⟨prog, hl, hp, he⟩ := h.control
  by_cases hh : ∃ z, V z = 0
  · obtain ⟨z, hz⟩ := hh
    refine ⟨cap z B prog, hl.cap z B, fun _ _ _ _ hp' => (cap_path hp').1,
      fun ω σ R s hp' hpos => hp ω σ R s ((cap_path hp').2 ?_), ?_⟩
    · rintro rfl
      exact hpos.ne' hz
    change v ≤ collect K c (cap z B prog) (fun ω _ R s => V ω * recordMass R 0 s)
    rw [collect_cap]
    · exact he 0
    · simp [hz]
    intro ω σ R s hp' hgt
    have hn : ¬0 < V ω := fun hpos => (not_lt.mpr (hB ω σ R (hp _ _ _ _ hp')
      hpos (hp'.run hl))) hgt
    rw [le_antisymm (not_lt.mp hn) (hV ω), zero_mul]
  push Not at hh
  exact ⟨prog, hl, fun ω σ R s hp' => hB ω σ R (hp ω σ R s hp')
    ((hV ω).lt_of_ne (hh ω).symm) (hp'.run hl),
    fun _ _ _ _ hp' _ => hp _ _ _ _ hp', he 0⟩

theorem shift_score {x k m z : ℝ} (hb : 0 < b)
    (h : exp ((x - k) / m * log 2) * z ≤ b) (y : ℝ) :
    exp ((x - y) / m * log 2) / b * z ≤ exp ((k - y) / m * log 2) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  have he : (x - y) / m * log 2 = (k - y) / m * log 2 + (x - k) / m * log 2 := by ring
  rw [he, exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

/-- **One adaptive placement bound.** Both the demand and the two
launch budgets can be proved separately at each positive-score leaf. -/
theorem placement [Nonempty δ] (h : Trial K u H V c P v) (hV : ∀ ω, 0 ≤ V ω)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hd : 2 ≤ d)
    (hB : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) → (σ.map czCount).sum ≤ B)
    (hbudget : ∀ ω σ R, P ω σ R → 0 < V ω →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
      4 * transportRange params D * weightedLaunches (Fintype.card δ) d t σ ≤ y)
    (hb : 0 < b)
    (hc : ∀ ω σ R, P ω σ R → 0 < V ω → Aligned params c σ R →
      ∀ tr, Schedule.run (Machine params A) c σ = some tr →
      ScoreDemand (Conf.pos tr.finalConf ∘ f ω) (wireNetwork params c σ R) d X
        (4 * (1 + Fintype.card δ / (d : ℝ))) b (V ω)) :
    exp ((X - y) / (4 * (1 + Fintype.card δ / (d : ℝ))) * log 2) * v ≤
      b * centerFactor params D B t := by
  obtain ⟨prog, hl, hg, hleaf, he⟩ := h.capped hV hB
  let m := 4 * (1 + Fintype.card δ / (d : ℝ))
  let p := exp ((X - y) / m * log 2) / b
  have hpos : 0 < p := by unfold p; positivity
  let Z : Statistic A Ω := fun ω _ _ _ => V ω
  have ht : mean K c prog 0 (p • Z) ≤ centerFactor params D B t := by
    apply placement_mean (f := f) (y := y) hl hk hu hH hD hD' hp hsep hd hg
    intro ω σ R s hpath hz
    change 0 < p * V ω at hz
    have hω : 0 < V ω := pos_of_mul_pos_right hz hpos.le
    have hw := hleaf _ _ _ _ hpath hω
    refine ⟨hbudget ω σ R hw hω (hpath.run hl), fun tr hr => ?_⟩
    obtain ⟨k, hu, hv⟩ := hc ω σ R hw hω hpath.aligned tr hr
    exact ⟨k, hu, shift_score hb hv y⟩
  rw [map_smul, smul_eq_mul] at ht
  have hh := (mul_le_mul_of_nonneg_left he hpos.le).trans ht
  unfold p at hh
  rwa [div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm _ b] at hh

end AtomArray.Transport.PhaseNoise.Trial
