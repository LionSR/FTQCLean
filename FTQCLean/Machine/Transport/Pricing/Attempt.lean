/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.MeanReadout
import FTQCLean.Machine.Transport.Adaptive.ProtocolCost

/-!
# Ordinary cost per extraction attempt

A failed history still consumes resources. The same pair of bounds
holds for unconditional costs once the retained logical demand is
multiplied by the passing probability. This gives a throughput law
which does not ask for a successful-history cost measurement.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

/-- Logical demand after allowing a loss in the test score, multiplied
by the probability of success. At zero score it is zero. -/
noncomputable def attemptDemand (k w : ℕ) (p : ℝ) : ℝ :=
  p * (k + 8 * w * log p / log 2)

private theorem attempt_le {k w : ℕ} {p z : ℝ} (hw : 0 < w) (hp : 0 ≤ p)
    (h : exp ((k - z) / (8 * w) * log 2) * p ≤ 1) :
    attemptDemand k w p ≤ p * z := by
  rcases hp.eq_or_lt with h₀ | hp'
  · simp [← h₀, attemptDemand]
  rw [← exp_log hp', ← exp_add, exp_le_one_iff] at h
  apply mul_le_mul_of_nonneg_left _ hp
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  field_simp at h ⊢
  linarith

/-- The joint transport bound is positively homogeneous and increasing
in the two resource costs. -/
private theorem attempts {params : Params} {D p B L M P : ℝ} {r w n d : ℕ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : p * B ≤ M) (hl : p * L ≤ P) :
    p * meanDemand params D r w n d B L ≤ meanDemand params D r w n d M P := by
  have hJ := Feedback.range_nonneg params hD
  rw [meanDemand, meanDemand]
  apply le_min
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hp).trans ?_
    rw [← mul_div_assoc, mul_left_comm]
    gcongr
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hp).trans ?_
  rw [← sqrt_sq hp, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) hl
      (mul_nonneg hp hL) (mul_nonneg (by positivity) ((mul_nonneg hp hB).trans hb)))
        (by positivity))
  ring

namespace Protocol

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : JointLaw A} {r d u v e R w : ℕ}
  {C : StabCode δ} {G : J → Pauli δ} {M : I → Pauli δ} {τ T₂ : ℝ}

/-- **Unconditional pair and pulse costs.** Both means use the Born
law of the entire experiment, without conditioning on the report or
any test outcome. -/
theorem extraction_counts (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → I → F2) (F : ∀ ω, Outside (f ω) → Pauli δ) :
    let X := initAncilla g a
    let G₀ := p.expected κ X fun σ => ((σ.map czCount).sum : ℝ)
    let L := p.expected κ X fun σ => ((σ.map pulsing).sum : ℝ)
    attemptDemand C.numLogical (max r w) (p.score κ f (extraction M f s F) X) ≤
      meanDemand params (coherentLength u v e T₂) r w (Fintype.card δ) d (2 * G₀) L := by
  intro X G₀ L
  let T := extraction M f s F
  have ht (y) : 0 ≤ T y ∧ T y ≤ ‖y.amplitude‖ ^ 2 :=
    ⟨lineWeight_nonneg _ _, lineWeight_le _ _⟩
  have hscore := p.score_nonneg κ (fun y => (ht y).1) X
  have hc := p.extraction_mean hτ hκ hu he hp hsep hr hd hd' hG hw hw' hM g a f s F
    (Resources.active params c)
  obtain ⟨hn, hb⟩ := p.cost_le κ X ht
    (g := fun σ => 2 * ((σ.map czCount).sum : ℝ)) (fun _ => by positivity)
  obtain ⟨hn', hl⟩ := p.cost_le κ X ht
    (g := fun σ => ((σ.map pulsing).sum : ℝ)) (fun _ => by positivity)
  rw [p.expected_mul] at hb
  exact (attempt_le (lt_of_lt_of_le hw' (le_max_right _ _)) hscore hc).trans
    (attempts (by unfold coherentLength; positivity) hscore hn hn' hb hl)

/-- **Unconditional elapsed time.** Even if all memory is perfect,
the full run must pay for the accepted demand at the power-law
transport rate. -/
theorem extraction_time (p : Protocol params Ω r u (fun t => v * t ^ e) c) (κ : JointLaw A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hu : 0 < u) (he : 0 < e) (hR : params.rGate2 ≤ (R : ℤ) ^ 2)
    (hg : u * R ≤ v * params.tRydberg ^ e)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → I → F2) (F : ∀ ω, Outside (f ω) → Pauli δ) (hτ : 0 < τ)
    (hcap : (432 : ℝ) * r ^ 2 * Fintype.card δ * Fintype.card A * v ^ 2 * τ ^ (2 * e) ≤
      u ^ 2 * C.numLogical ^ 2 * d) :
    let X := initAncilla g a
    let t := p.expected κ X fun σ => ((σ.map ((Machine params A).dur c)).sum : ℝ)
    τ * attemptDemand C.numLogical w (p.score κ f (extraction M f s F) X) ≤
      C.numLogical * t := by
  intro X t
  let T := extraction M f s F
  have ht (y) : 0 ≤ T y ∧ T y ≤ ‖y.amplitude‖ ^ 2 :=
    ⟨lineWeight_nonneg _ _, lineWeight_le _ _⟩
  have hscore := p.score_nonneg κ (fun y => (ht y).1) X
  have hc := p.extraction_latency κ hp hsep hu he hR hg hr hd hd' hG hw hw'
    hM g a f s F hτ hcap
  have hl := p.cost_le κ X ht
    (g := fun σ => ((σ.map ((Machine params A).dur c)).sum : ℝ)) (fun _ => by positivity)
  refine (mul_le_mul_of_nonneg_left (attempt_le hw' hscore hc) hτ.le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl.2 (by positivity)))
  field_simp
  rfl

end Protocol

end AtomArray.Transport.PhaseNoise
