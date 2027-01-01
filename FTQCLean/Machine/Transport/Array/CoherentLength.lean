/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.SiteBudget
import FTQCLean.Machine.Transport.Pricing.SitePrice

/-!
# Maximum coherent travel per interaction

The relevant motion parameter is the largest product of allowed
displacement and survival probability. For a power law of exponent
`e` this product peaks at `e T₂`. The optimization is over continuous
time, so the result also covers the machine's integer clock.
-/

open Finset Real

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A]
  {params : Params} {c : Conf A} {σ : List (Op A)}
  {u v e l : ℕ} {s T₂ D : ℝ} {H : ℕ → ℕ}

/-- The coherence length for the travel model `2 u span ≤ v t^e`.
Manhattan distance is at most twice the span. -/
noncomputable def coherentLength (u v e : ℕ) (T₂ : ℝ) : ℝ :=
  (v / (u : ℝ)) * (e * T₂ * exp (-1)) ^ e

theorem power_envelope (hu : 0 < u) (he : 0 < e) (hT : 0 < T₂) (t : ℕ) :
    ((v * t ^ e : ℕ) : ℝ) * exp (-(t / T₂)) ≤ u * coherentLength u v e T₂ := by
  let x := (t : ℝ) / (e * T₂)
  have h₁ : (t : ℝ) * exp (-x) ≤ e * T₂ * exp (-1) := by
    have h := mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one x)
      (by positivity : 0 ≤ (e : ℝ) * T₂)
    rwa [← mul_assoc, show (e : ℝ) * T₂ * x = t from mul_div_cancel₀ _ (by positivity)] at h
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (t : ℝ) * exp (-x)) h₁ e
  have hx : (e : ℝ) * -x = -(t / T₂) := by
    unfold x
    field_simp
  rw [mul_pow, ← exp_natCast_mul, hx] at h₂
  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, coherentLength, ← mul_assoc (u : ℝ),
    mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- Power-law travel envelopes are superadditive for positive integer exponents. -/
theorem travel_power_add (v : ℕ) (he : 0 < e) (i j : ℕ) :
    v * i ^ e + v * j ^ e ≤ v * (i + j) ^ e := by
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) he.ne')

namespace PhaseNoise

variable {κ : SiteLaw A}

/-- Power-law motion, with stationary sites allowed to be noiseless. -/
theorem SiteLaw.OnMovers.power_bounded (hκ : κ.OnMovers T₂) (hT : 0 < T₂)
    (hm : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e) :
    κ.BoundedLinks params c (coherentLength u v e T₂) σ := by
  exact hκ.bounded hm hu (travel_power_add v he) (power_envelope hu he hT)

theorem separation {p : Link} (hl : 0 < l) :
    (separated l p : ℝ) / (l : ℝ) ^ 2 ≤ 1 ∧
    (separated l p : ℝ) / (l : ℝ) ^ 2 ≤ length p / (l : ℝ) := by
  have hh := separated_le l p
  constructor
  · rw [div_le_one (by positivity)]
    exact_mod_cast hh.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (min_le_left _ _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : separated l p ≤ l * length p := hh.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have hc : separated l p * l ≤ length p * l ^ 2 :=
    (Nat.mul_le_mul_right l hb).trans_eq (by ring)
  exact_mod_cast hc

/-- **Price per gate from coherent length alone.** The tilt prices a
CZ deterministically. Each of its two outgoing intervals is charged
at the slope of the chord on twice the tilt. -/
theorem SiteLaw.BoundedLinks.network_bound {tr : Trace (Machine params A)}
    (hκ : κ.BoundedLinks params c D σ)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hs : 0 ≤ s) (hl : 0 < l) :
    κ.networkProduct params c (tileWeight l s) σ ≤
      exp ((σ.map czCount).sum * ((2 * s * contactLength params + 2 * (exp (2 * s) - 1) * D) /
        l)) := by
  let z := fun e => (2 : ℝ) * ((separated l e : ℝ) / (l : ℝ) ^ 2)
  have hz (e : Link) : z e.swap = z e := by
    have hx : (e.2.1 - e.1.1).natAbs = (e.1.1 - e.2.1).natAbs := by omega
    have hy : (e.2.2 - e.1.2).natAbs = (e.1.2 - e.2.2).natAbs := by omega
    simp only [z, separated, Prod.fst_swap, Prod.snd_swap, hx, hy]
  have hz' (e : Link) : z e ≤ 2 :=
    mul_le_of_le_one_right (by norm_num) (separation (p := e) hl).1
  have he : tileWeight l s = fun e => exp (z e * s) := by
    funext e
    unfold tileWeight z
    congr 1
    ring
  rw [he]
  refine (κ.price params c σ hs z hz (fun e => by unfold z; positivity) hz').trans
    (exp_le_exp.mpr ?_)
  have hw : z ≤ (2 / (l : ℝ)) • fun e => (length e : ℝ) := by
    intro e
    refine (mul_le_mul_of_nonneg_left (separation (p := e) hl).2
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  refine (κ.traffic_mono params c hs σ hw).trans ?_
  rw [map_smul, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (hκ.total hr hs) (by positivity : (0 : ℝ) ≤ 2 / l)).trans_eq ?_
  unfold perAtom slope
  ring

/-- The speed or acceleration model gives a uniform coherent length. -/
theorem network_bound {tr : Trace (Machine params A)}
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u H) (hu : 0 < u)
    (hH : ∀ a b, H a + H b ≤ H (a + b)) (hκ : κ.OnMovers T₂)
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D)
    (hs : 0 ≤ s) (hl : 0 < l) :
    κ.networkProduct params c (tileWeight l s) σ ≤
      exp ((σ.map czCount).sum * ((2 * s * contactLength params + 2 * (exp (2 * s) - 1) * D) /
        l)) :=
  (hκ.bounded hm hu hH hD).network_bound hr hs hl

end PhaseNoise

end AtomArray.Transport
