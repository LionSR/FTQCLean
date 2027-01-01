/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.SiteCZ
import FTQCLean.Machine.Transport.Timing.PulseLimit

/-!
# Entangling gates with perfect stationary memory

The spatial converse holds for a model in which only the individual
atoms that change positions dephase. The homogeneous dephasing results
also follow by the same specialization of the site-dependent law.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise

variable {A δ B J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {ν : PhaseNoise A} {τ : Op A → ℕ} {T₂ D s : ℝ} {H : ℕ → ℕ}
  {C : StabCode δ} {M : B → Pauli δ} {G : J → Pauli δ} {w d l u v e : ℕ}

/-- **Mover-only strong converse.** A stationary atom has no noise.
A displaced atom undergoes a phase flip with probability
`(1 - exp (-t / T₂)) / 2` for its move of duration `t`. -/
theorem moving_only_failure (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    (hcost : 4 * ((σ.map czCount).sum : ℝ) *
      (contactLength params + 3 * coherentLength u v e T₂) ≤ C.numLogical * (l : ℝ)) :
    evolve (SiteLaw.movingOnly A hT).independent params c σ (wordScore M g f a r F) ≤
      exp (-(C.numLogical / (2 * (blockWidth (Fintype.card δ) d w : ℝ)) * log 2)) := by
  exact ((SiteLaw.movingOnly A hT).independentSplit params).below_cz_threshold
    ((SiteLaw.movingOnly_exposes hT).power_bounded hT hm hu he)
    (by unfold coherentLength; positivity) hr
    hd hk hG hw hl hl' hp hcost (CheckBound.word hM g f a r F)

/-- Uniform clocks at least as large as the duration of the moves. -/
theorem DephasesFor.cz_limit (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u H) (hu : 0 < u)
    (hH : ∀ a b, H a + H b ≤ H (a + b)) (hτ : ∀ o, moving o ≤ τ o)
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (hs : 0 ≤ s) (hs' : blockWidth (Fintype.card δ) d w * s ≤ log 2)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    ν.average params c σ (wordScore M g f a r F) ≤
      exp ((σ.map czCount).sum * ((2 * s * contactLength params + 2 * (exp (2 * s) - 1) * D) /
        l) - survivingDemand (Fintype.card δ) C.numLogical d w 0 * s) := by
  simpa only [evolve_const] using (hν.split hT params).cz_limit
    ((SiteLaw.uniform_exposes hT hτ).bounded hm hu hH hD) hr
    (CheckBound.word hM g f a r F) hd hG hw hl hl' hs hs' hp

/-- The homogeneous dephasing model with a power-law motion cap. -/
theorem MovesDephase.cz_limit (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (hs : 0 ≤ s) (hs' : blockWidth (Fintype.card δ) d w * s ≤ log 2)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    ν.average params c σ (wordScore M g f a r F) ≤
      exp ((σ.map czCount).sum *
        ((2 * s * contactLength params + 2 * (exp (2 * s) - 1) * coherentLength u v e T₂) / l)
        - survivingDemand (Fintype.card δ) C.numLogical d w 0 * s) := by
  simpa only [evolve_const] using (hν.dephasesFor.split hT params).cz_limit
    ((SiteLaw.uniform_exposes hT (fun _ => le_rfl)).power_bounded hT hm hu he) hr
    (CheckBound.word hM g f a r F) hd hG hw hl hl' hs hs' hp

/-- Exponential penalty for a given budget deficit. -/
theorem MovesDephase.few_cz_failure (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hmoves : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    {t : ℝ} (hcost : 2 * ((σ.map czCount).sum : ℝ) *
        (contactLength params + 3 * coherentLength u v e T₂) +
      blockWidth (Fintype.card δ) d w * t * l ≤
      survivingDemand (Fintype.card δ) C.numLogical d w 0 * (l : ℝ)) :
    ν.average params c σ (wordScore M g f a r F) ≤ exp (-(t * log 2)) := by
  simpa only [evolve_const] using (hν.dephasesFor.split hT params).few_cz_failure
    ((SiteLaw.uniform_exposes hT (fun _ => le_rfl)).power_bounded hT hmoves hu he)
    (by unfold coherentLength; positivity) hr
    hd hk hG hw hl hl' hp hcost (CheckBound.word hM g f a r F)

/-- Exponential failure at less than half the required coherent length. -/
theorem MovesDephase.below_cz_threshold (hν : ν.MovesDephase T₂) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    (hcost : 4 * ((σ.map czCount).sum : ℝ) *
      (contactLength params + 3 * coherentLength u v e T₂) ≤ C.numLogical * (l : ℝ)) :
    ν.average params c σ (wordScore M g f a r F) ≤
      exp (-(C.numLogical / (2 * (blockWidth (Fintype.card δ) d w : ℝ)) * log 2)) := by
  simpa only [evolve_const] using (hν.dephasesFor.split hT params).below_cz_threshold
    ((SiteLaw.uniform_exposes hT (fun _ => le_rfl)).power_bounded hT hm hu he)
    (by unfold coherentLength; positivity) hr
    hd hk hG hw hl hl' hp hcost (CheckBound.word hM g f a r F)

end AtomArray.Transport.PhaseNoise
