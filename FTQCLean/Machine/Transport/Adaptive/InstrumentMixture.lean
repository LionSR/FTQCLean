/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Trial.Mixture
import FTQCLean.Machine.Transport.Adaptive.Latency

/-!
# Success-weighted mean prices under dephasing on movers

Two families of prices suffice. A uniform grid charges pair gates
only. A predictable set of centers charges partly per gate and partly
per pulse. The relative coefficients can be chosen after averaging,
even when the total number of gates has no specified cap.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

open Feedback InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {κ : JointLaw A} {r β d u v e w : ℕ}
  {f : Ω → δ ↪ A} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {η Z x m T₂ : ℝ} {g : List (Op A) → ℝ}

/-- A price on the command log which dominates one of the spatial
resource charges on every legal execution. -/
def CoherentPrice (params : Params) (c : Conf A) (D : ℝ) (n d : ℕ) (m : ℝ)
    (g : List (Op A) → ℝ) : Prop :=
  (∃ l : ℕ, 0 < l ∧ l ^ 2 < d ∧ ∀ σ tr, Schedule.run (Machine params A) c σ = some tr →
    4 * transportRange params D * (σ.map czCount).sum / l ≤ g σ) ∨
  (4 ≤ m ∧ ∃ t : ℕ, ∀ σ tr, Schedule.run (Machine params A) c σ = some tr →
    spatialCharge params D m *
      centerWork t (2 * (σ.map czCount).sum) (σ.map pulsing).sum (n / d) ≤ g σ)

private theorem price_le {a b m : ℝ} (hm : 2 ≤ m) (h : a ≤ b) :
    exp (-(1 / m * log 2) * b) ≤ exp ((0 - a) / m * log 2) := by
  rw [exp_le_exp, show -(1 / m * log 2) * b = (0 - b) / m * log 2 by ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (sub_le_sub_left h _) (by linarith)) (log_nonneg (by norm_num))

/-- **Exponential price for public dephasing flags.** Even with access
to every survival indicator, discounting the score by the cost of the
realized history suffices. -/
theorem InstrumentTree.Valid.coherent_price {p : InstrumentTree A Ω}
    (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η / 2)
    (hd' : 2 ≤ d) (hm : 2 ≤ m) (hm' : 4 * w ≤ m * r)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hg : CoherentPrice params c (coherentLength u v e T₂) (Fintype.card δ) d m g) :
    exp (Z / m * log 2) * weighted (fun σ => exp (-(1 / m * log 2) * g σ))
      κ params f T p c X ≤ 2 ^ β / x := by
  let W := fun σ => exp (-(1 / m * log 2) * g σ)
  obtain ⟨ht, hc⟩ := hv.weighted_trial κ W hX hx hr hT (fun _ _ _ =>
    ScoreDemand.of_weight hη hr hd hG hw hw' hZ (by linarith : 0 < m) hm')
  rw [← sub_zero Z]
  rcases hg with ⟨l, hl, hs, hg⟩ | ⟨hm₀, t, hg⟩
  · refine ht.priced_gates (fun _ => (exp_pos _).le) hκ hu (travel_power_add v he)
      (power_envelope hu he hτ) (by unfold coherentLength; positivity)
      hp hsep hl hs ?_ hm (by positivity) hc
    rintro z σ R hz _ ⟨tr, hr⟩
    rw [hz.recorded, List.nil_append]
    exact price_le hm (hg σ tr hr)
  refine ht.priced_scale (fun _ => (exp_pos _).le) hκ hu (travel_power_add v he)
    (power_envelope hu he hτ) (by unfold coherentLength; positivity)
    hp hsep hd' hm₀ (by positivity) hc t ?_
  rintro z σ R hz _ ⟨tr, hr⟩
  rw [hz.recorded, List.nil_append]
  exact price_le hm (hg σ tr hr)

/-- For the ordinary dephasing channel the conditional mean of any
such price can be used in place of an imposed deadline. -/
theorem Protocol.mean_coherent (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η / 2)
    (hd' : 2 ≤ d) (hm : 2 ≤ m) (hm' : 4 * w ≤ m * r)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (hg : CoherentPrice params c (coherentLength u v e T₂) (Fintype.card δ) d m g) :
    exp ((Z - p.givenPass κ f T X g) / m * log 2) * p.score κ f T X ≤ 2 ^ β / x := by
  have h := p.valid.coherent_price hτ hκ hu he hp hsep hX hx hr hd hG hw hw'
    hη hZ hd' hm hm' hdisc hT hg
  simpa only [one_mul] using p.from_discount κ (fun t => (hT t.out t.bits).nonneg _)
    ht g h

end AtomArray.Transport.PhaseNoise
