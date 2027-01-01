/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.CostDemand
import FTQCLean.Machine.Transport.Dephasing.MarginalLimit

/-!
# Trading mean residual cost against mean physical resources

The input charge is per reference column. No assumption is made on
the number of attempts until acceptance or the ordering of the costs.
All three expectations use the same physical experiment.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u v e β w d : ℕ} {T₂ z m q η : ℝ}
  {f : Ω → δ ↪ A} {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}
  {κ : JointLaw A} {p : Protocol params Ω r u (fun t => v * t ^ e) c}
  {C : StabCode δ} {G : J → Pauli δ} {B L : List (Op A) → ℝ}

private theorem net_score (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hx : X ≠ 0) (z m : ℝ) (T : Result f I → ℝ) :
    z - m * p.score κ f T X ≤ p.score κ f (netTest z m T) X := by
  have hh := p.affine κ (P := fun _ y => ‖y.amplitude‖ ^ 2) (Q := fun _ => T)
    (S := fun _ => netTest z m T) (a := z) (b := -m)
    (fun _ y => by rw [netTest, neg_mul, sub_eq_add_neg]) [] X
  rw [p.total, neg_mul, ← sub_eq_add_neg] at hh
  rw [score, score, le_div_iff₀ (by positivity), sub_mul, mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  exact hh

/-- An exponential test on each column yields an additive expected
cost with the chosen coefficient. The test itself may be signed. -/
theorem LinearDemand.defect
    (h : p.LinearDemand κ f (netTest q m T) X d (1 / log 2) 0)
    (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : 2 ≤ d) (hx : X ≠ 0)
    (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩)) (hres : Resources params c B L) :
    q ≤ log 2 * marginalLimit params u v e r (Fintype.card δ) d T₂
      (p.expected κ X B) (p.expected κ X L) + m * p.score κ f T X := by
  have hh := h.counts hτ hk hu he hp hsep hr hd hx
    (fun ω i => (BornTest.frobenius.scale q).sub ((ht ω i).scale m)) hres
  rw [sub_zero, div_mul_eq_mul_div, one_mul, div_le_iff₀ (log_pos (by norm_num))] at hh
  linarith only [hh, p.net_score κ hx q m T]

/-- Price any number of groups, retaining the mean fault cost and
the initial entanglement allowance as separate contributions. -/
theorem mean_defect (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hX : Seed β X) (hx : X ≠ 0)
    (hη : 0 ≤ η) (hT : ∀ ω i, MatrixScore C η 1 (fun Y => retention T ⟨ω, i, Y⟩))
    (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩)) (hres : Resources params c B L)
    {a : ℕ} (ha : 0 < a) :
    ((a : ℝ) - 2 * w) * C.numLogical * η / a ≤
      log 2 * marginalLimit params u v e r (Fintype.card δ) d T₂
        (p.expected κ X B) (p.expected κ X L) + a * (β * log 2 + p.score κ f T X) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [mul_add, add_comm (a * (β * log 2)), ← add_assoc, ← sub_le_iff_le_add]
  refine LinearDemand.defect ?_ hτ hk hu he hp hsep hr hd' hx ht hres
  refine p.net_demand κ hr (by positivity) hX hT fun _ _ _ =>
    ScoreDemand.of_groups hη hr hd hG hw ha ?_ (by positivity) ?_
  · rw [div_mul_cancel₀ _ (by positivity)]
  rw [div_mul_cancel₀ _ hr'.ne']

end AtomArray.Transport.PhaseNoise.Protocol
