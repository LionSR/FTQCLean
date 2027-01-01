/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.WeightedEnergy

/-!
# A finite lower bound on the mean number of wrong checks

Take a price of three bits for a wrong report. The check factor is
then `(9/8)^2`, leaving more than 0.66 bits per cut ebit. Use the incidence
estimate on the correctable regions to retain the factor W / (W - 2).
-/

open Matrix Real Pauli
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

open InstrumentTree

private theorem check_discount :
    exp (33 / 50 * log 2) * (1 + exp (-(3 * log 2))) ^ 2 ≤ 2 := by
  rw [exp_neg, show exp (3 * log 2) = 2 ^ (3 : ℕ) by
    simpa only [Nat.cast_ofNat, exp_log (by norm_num : (0 : ℝ) < 2)] using
      exp_natCast_mul 3 (log 2)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 50 ≠ (0 : ℕ))).mp
  rw [mul_pow, ← exp_natCast_mul,
    show (50 : ℕ) * (33 / 50 * log 2) = (33 : ℕ) * log 2 by norm_num; ring,
    exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  [Fintype I] [Fintype J] [DecidableEq J]
  {params : Params} {c : Conf A} {r u v e β w d : ℕ} {T₂ : ℝ}
  {X : Matrix (A → F2) I ℂ} {C : StabCode δ} {G : J → Pauli δ}
  {B L : List (Op A) → ℝ}

/-- **Mean check deficit.** The expected number of checks disagreeing
with an arbitrary report is constrained by the same resource limit as
exact extraction. Each test in `wrongChecks_eq_sum` uses only one check. -/
theorem Protocol.check_energy (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hX : Seed β X) (hX' : X ≠ 0)
    (f : Ω → δ ↪ A) (s : ∀ ω, Outside (f ω) → J → F2)
    (hw' : 2 < w) (hres : Resources params c B L) :
    let m := max 1 (2 * Fintype.card δ / d)
    33 * ((w : ℝ) * C.numLogical / (w - (2 : ℝ))) ≤
      50 * (marginalLimit params u v e r (Fintype.card δ) d T₂
        (p.expected κ X B) (p.expected κ X L) + m * (β : ℝ)) +
      150 * (min w m : ℕ) * p.score κ f (wrongChecks G f s) X := by
  intro m
  have hl : 0 < log 2 := log_pos (by norm_num)
  let P (j : J) (z : Result f I) := ‖measProj (G j) (s z.out z.bits j + 1) * z.amplitude‖ ^ 2
  have ht : (∑ j, (min (G j).support.card m : ℕ) * p.score κ f (P j) X) ≤
      (min w m : ℕ) * p.score κ f (wrongChecks G f s) X := by
    rw [p.wrongChecks_eq_sum κ hG, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (min_le_min_right m (hw j))) (p.score_nonneg κ
        (T := P j) (fun z => sq_nonneg _) X)
  have H := p.weighted_energy κ hτ hk hu he hp hsep hr hd hd' hG hX hX' f s
    (hG.blockBound hw' hw) (by positivity) (by positivity) check_discount hres
  have H' := H.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3 * log 2)))
  apply le_of_mul_le_mul_right _ hl
  linarith only [H']

end AtomArray.Transport.PhaseNoise
