/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.InstrumentExtraction
import FTQCLean.Machine.Transport.Adaptive.InstrumentSparse

/-!
# Logical rate versus parallel matching depth

For bounded-weight codes the early framed extraction score has a
linear logical exponent. Distance sets the threshold for the number
of pulses. The low-weight generators used to prove the bound need
not be the generators whose outcomes are reported.
-/

open Matrix Real Pauli
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise

/-- Effective range including rank growth `r` and a check-weight
bound of `w + 1`. In particular only one factor of `r` multiplies
the physical range. -/
noncomputable def checkRange (params : Params) (D : ℝ) (r w : ℕ) : ℝ :=
  4 * r * Feedback.transportRange params D + (max r w : ℕ) / log 2

/-- One choice of bit penalty works for both fixed and mean pulse
budgets. Keep the physical range in units of logical demand. -/
theorem check_calibration (params : Params) (D : ℝ) {r k : ℕ} (w : ℕ)
    {q η : ℝ} (hr : 1 ≤ r) (hebit : q * log 2 ≤ k * η) :
    let m := (4 : ℝ) * (max r w : ℕ) / r
    4 ≤ m ∧ 4 * w ≤ m * r ∧ spatialCharge params D m * r = checkRange params D r w ∧
      q / (2 * r) * (r * log 2) ≤ k * η / 2 := by
  let m := (4 : ℝ) * (max r w : ℕ) / r
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hw₀ : (r : ℝ) ≤ (max r w : ℕ) := by exact_mod_cast le_max_left r w
  have hw₁ : (w : ℝ) ≤ (max r w : ℕ) := by exact_mod_cast le_max_right r w
  have hm : 4 ≤ m := (le_div_iff₀ hr').mpr (by gcongr)
  have hm' : 4 * w ≤ m * r := by
    unfold m
    rw [div_mul_cancel₀ _ hr'.ne']
    gcongr
  have hj : spatialCharge params D m * r = checkRange params D r w := by
    unfold spatialCharge checkRange m
    have : 0 < log 2 := log_pos (by norm_num)
    field_simp
  have hs : q / (2 * r) * (r * log 2) ≤ k * η / 2 := by
    rw [show q / (2 * r) * (r * log 2) = q * log 2 / 2 by field_simp]
    exact div_le_div_of_nonneg_right hebit (by norm_num)
  exact ⟨hm, hm', hj, hs⟩

namespace InstrumentTree

variable {A Ω δ I J B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : JointLaw A} {r β d u v e L w : ℕ}
  {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ} {f : Ω → δ ↪ A} {T : Result f I → ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {M : B → Pauli δ} {η q x T₂ : ℝ}

/-- Put `q = k` when the test charges one bit per cut ebit, or
`q = k/2` for the coherent error tests with a half-bit charge. -/
theorem Valid.rate [Fintype I] (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed β X) (hx : X ≠ 0) (hη : 0 ≤ η) (hq : 0 < q)
    (hebit : q * log 2 ≤ C.numLogical * η) (hdisc : 0 < x)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hcap : 2304 * checkRange params (coherentLength u v e T₂) r w ^ 2 *
      Fintype.card A * L ^ 2 * ((Fintype.card δ / d : ℕ) : ℝ) ≤ q ^ 2) :
    exp (q / (16 * (max r w : ℕ)) * log 2) * byPulse κ params f T L p c X ≤
      2 ^ β / x := by
  let m := (4 : ℝ) * (max r w : ℕ) / r
  let D := coherentLength u v e T₂
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hw₂ : 0 < ((max r w : ℕ) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hr (le_max_left _ _))
  obtain ⟨hm, hm', hj, hs⟩ := check_calibration params D w hr hebit
  rw [show q / (16 * (max r w : ℕ)) = (q / (2 * r) - q / (4 * r)) / m by
    unfold m; field_simp; ring]
  refine hv.byPulse_sparse hτ hκ hu he hp hsep hX hx hr hd hG hw hw' hη hs hd'
    hm hm' hdisc hT (by positivity) ?_
  change 2304 * checkRange params D r w ^ 2 * _ * _ * _ ≤ _ at hcap
  rw [← hj] at hcap
  rw [div_pow, le_div_iff₀ (by positivity)]
  unfold D at *
  linarith only [hcap]

/-- **Early framed extraction for bounded-weight stabilizer codes.**
For linear rate the success exponent is linear in block length, even
with sublinear distance, arbitrary space and adaptive output carriers.
The pulse threshold depends on the actual space. -/
theorem Valid.sparse_extraction (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hk : 0 < C.numLogical) (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2)
    (f : Ω → δ ↪ A) (s : ∀ ω, Outside (f ω) → B → F2) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (hcap : 2304 * checkRange params (coherentLength u v e T₂) r w ^ 2 *
      Fintype.card A * L ^ 2 * ((Fintype.card δ / d : ℕ) : ℝ) ≤ (C.numLogical : ℝ) ^ 2) :
    exp (C.numLogical / (16 * (max r w : ℕ) : ℝ) * log 2) *
      byPulse κ params f (extraction M f s F) L p c (initAncilla g a) ≤ 1 := by
  simpa only [pow_zero, div_one] using hv.rate hτ hκ hu he hp hsep hr hd hd' hG hw hw'
    (Seed.bell g a) (bell_ne_zero g a) (log_nonneg (by norm_num)) (Nat.cast_pos.mpr hk)
    le_rfl zero_lt_one (T := extraction M f s F)
    (fun ω b => MatrixScore.frame hM (s ω b) (F ω b)) hcap

end InstrumentTree

end AtomArray.Transport.PhaseNoise
