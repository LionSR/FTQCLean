/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Trial.CostLaw
import FTQCLean.Machine.Transport.Trial.Work

/-!
# From terminal work to mean physical cost

Transfer a pointwise linear witness on intact traffic to an ordinary
protocol with hidden masks and actual Born outcomes. The two sides
may be measured in different experiments by `Protocol.expected_basis`.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}
  {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ} {T₂ D α ε : ℝ}
  {g : List (Op A) → ℝ}

/-- **Unconditional work price.** Every valid execution is charged,
including histories of zero test score. The only condition on the
joint mask distribution concerns single-site survival. -/
theorem work_price (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hk : κ.marginal.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hx : X ≠ 0) (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (hg : ∀ σ tr, Schedule.run (Machine params A) c σ = some tr →
      ((σ.map czCount).sum : ℝ) ≤ g σ)
    (hbound :
      let f' := fun z : List (Op A) × Ω => f z.2
      let P := Branch (κ.reference params) f' (record p.refineFlags []) c X
      let V := conditional (logged (fun _ => T))
      ∀ y σ R, P y σ R → Aligned params c σ R →
        ∀ tr, Schedule.run (Machine params A) c σ = some tr →
          α * (V y - ε) ≤ work (wireNetwork params c σ R)) :
    α * (p.score κ f T X - ε) ≤ (contactLength params + 2 * D) * p.expected κ X g := by
  let Γ := (contactLength params : ℝ) + 2 * D
  have h := p.trial_cost κ hx ht α (fun σ => Γ * g σ)
  rw [p.expected_mul] at h
  have hs : α * p.score κ f T X - Γ * p.expected κ X g ≤ α * ε := by
    refine h.mean_work hk hu hH hD ?_
    rintro y σ R hy ha ⟨tr, hr⟩
    have he := hbound y σ R hy ha tr hr
    have hz := mul_le_mul_of_nonneg_left (hg σ tr hr) (by unfold Γ; positivity : 0 ≤ Γ)
    rw [hy.recorded, List.nil_append]
    unfold Γ at *
    linarith only [he, hz]
  unfold Γ at hs
  linarith only [hs]

end AtomArray.Transport.PhaseNoise.Protocol
