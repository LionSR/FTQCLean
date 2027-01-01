/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Trial.Work
import FTQCLean.Machine.Transport.Cubic.CubicScale
import FTQCLean.Machine.Transport.Array.CoherentLength

/-!
# Mean cubed displacement from the single-atom coherence law

One third of the exposure exponent suffices for each of the three
length factors. This only invokes the original displacement envelope
at three times the coherence time. No independence among wires is used.
-/

open Real

namespace AtomArray.Transport.PhaseNoise

open Cubic

variable {A Ω : Type} [Fintype A] [DecidableEq A] {κ : JointLaw A}
  {params : Params} {K : κ.Records params} {u v e : ℕ} {T₂ G z : ℝ}
  {c : Conf A} {V : Ω → ℝ} {P : LeafRule A Ω} {q : ℝ}

private theorem wire_cube (hT : 0 < T₂) (hu : 0 < u) (he : 0 < e) (hG : 0 < G)
    (hd : coherentLength u v e (3 * T₂) ≤ G)
    (x : Link) (t : ℕ) (hx : u * length x ≤ v * t ^ e) :
    moment G x * exp (-(t / T₂)) ≤ 1 := by
  have hl : (length x : ℝ) / G * exp (-(t / (3 * T₂))) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hG, one_mul]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (u : ℝ))
    rw [← mul_assoc, ← Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (exp_pos _).le).trans ?_
    exact (power_envelope hu he (by positivity) t).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  have h := pow_le_pow_left₀ (by positivity) hl 3
  rw [one_pow, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
    show 3 * -((t : ℝ) / (3 * T₂)) = -(t / T₂) by ring] at h
  exact h

/-- Across all attempts, one gate pays one normalized contact moment
and at most two outgoing wire moments. -/
theorem Trial.mean_cube (h : Trial K u (fun t => v * t ^ e) V c P q)
    (hk : κ.marginal.OnMovers T₂) (hT : 0 < T₂) (hu : 0 < u) (he : 0 < e)
    (hG : 0 < G) (hr : (contactLength params : ℝ) ≤ G)
    (hd : coherentLength u v e (3 * T₂) ≤ G)
    (hle : ∀ ω σ R, P ω σ R → Aligned params c σ R →
      (∃ tr, Schedule.run (Machine params A) c σ = some tr) →
      V ω ≤ z + ((wireNetwork params c σ R).map (moment G)).sum -
        3 * (σ.map czCount).sum) :
    q ≤ z := by
  refine h.mean_cost (a := 1) (D := 1) hk (travel_power_add _ he)
    (by simp [moment, length]) (fun x => by unfold moment; positivity) ?_
    (wire_cube hT hu he hG hd) (by simpa only [show (1 : ℝ) + 2 * 1 = 3 by norm_num] using hle)
  intro x hx
  exact pow_le_one₀ (by positivity) ((div_le_one hG).mpr ((Nat.cast_le.mpr hx).trans hr))

end AtomArray.Transport.PhaseNoise
