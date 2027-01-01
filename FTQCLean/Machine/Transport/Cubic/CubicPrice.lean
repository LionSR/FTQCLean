/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.CubicMoment
import FTQCLean.Machine.Transport.Cubic.CubicBudget
import FTQCLean.Machine.Transport.Network.LinearDemand
import FTQCLean.Machine.Transport.Pricing.MeanJoint
import FTQCLean.Machine.Transport.Trial.CostLaw

/-!
# Mean price of each dyadic scale

Fix only the outer scale. A successful history can place its dense
regions wherever it likes. Charge the price of the resulting grid
in units of the cubic length bound and subtract the recorded costs
inside the trial. There is no bound on either count before averaging.
-/

open Matrix Real

namespace AtomArray.Transport.PhaseNoise.Protocol

open Cubic InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u v e d : ℕ} {T₂ G z ε : ℝ}
  {f : Ω → δ ↪ A} {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}
  {κ : JointLaw A} {p : Protocol params Ω r u (fun t => v * t ^ e) c}
  {B L : List (Op A) → ℝ}

theorem expected_linear {H : ℕ → ℕ} (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (X : Matrix (A → F2) I ℂ) (a b : ℝ) (B L : List (Op A) → ℝ) :
    p.expected κ X (fun σ => a * B σ + b * L σ) =
      a * p.expected κ X B + b * p.expected κ X L := by
  let f := fun _ : Ω => Function.Embedding.refl A
  rw [p.expected_eq κ f, p.expected_eq κ f, p.expected_eq κ f, p.givenPass_linear]

/-- **Per-scale mean price.** Any upper estimate `b` on the fee per
matching can be used. In particular the unit grid has zero fee. -/
theorem LinearDemand.cubic_price (h : p.LinearDemand κ f T X d z ε)
    (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hr : 1 ≤ r)
    (hd : 2 ≤ d) (hG : 0 < G) (hrc : (contactLength params : ℝ) ≤ G)
    (hD : coherentLength u v e (3 * T₂) ≤ G)
    (hx : X ≠ 0) (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (hres : Resources params c B L) (t : ℕ) {b : ℝ}
    (hb : localFee (Fintype.card δ) d t ≤ b) :
    (3 / (4 * r * G) * (z * (p.score κ f T X - ε))) * 2 ^ t ≤
      9 / 2 * p.expected κ X B + 4 * b * p.expected κ X L := by
  let a := 3 * 2 ^ t / (4 * r * G)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have htrial := p.trial_cost κ hx ht (a * z) (fun σ => 9 / 2 * B σ + 4 * b * L σ)
  rw [p.expected_linear] at htrial
  have hs : a * z * p.score κ f T X -
      (9 / 2 * p.expected κ X B + 4 * b * p.expected κ X L) ≤ a * z * ε := by
    refine htrial.mean_cube hk hτ hu he hG hrc hD ?_
    rintro y σ R hy ha ⟨tr, htr⟩
    obtain ⟨j, hj, hy'⟩ := h y σ R hy ha tr htr
    let f' := fun t : List (Op A) × Ω => f t.2
    have hi := cut_budget htr hp hsep hd
      ((run_spec hp hsep htr).1.comp (f' y.out).injective) hG hj t
    have hj' : a * (j * (r : ℝ)) ≤
        ((wireNetwork params c σ R).map (moment G)).sum +
          6 * (σ.map czCount).sum + 4 * localFee (Fintype.card δ) d t * (σ.map pulsing).sum := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hi hr'.le)
        (by unfold a; positivity : 0 ≤ a)).trans_eq ?_
      unfold a
      field_simp
    obtain ⟨hc, hl⟩ := hres σ tr htr
    have hfee := mul_le_mul hb hl (by positivity) ((fee_nonneg ..).trans hb)
    have hy₂ := (mul_le_mul_of_nonneg_left hy' (by unfold a; positivity : 0 ≤ a)).trans hj'
    rw [hy.recorded, List.nil_append]
    linarith only [hy₂, hc, hfee]
  refine le_trans (le_of_eq ?_) (sub_le_comm.mp hs)
  unfold a
  ring

end AtomArray.Transport.PhaseNoise.Protocol
