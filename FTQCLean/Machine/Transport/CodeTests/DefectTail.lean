/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.DefectCharge
import FTQCLean.Quantum.Channel.Phase.Info
import Mathlib.Analysis.Convex.Jensen

/-!
# The cost of allowing residual stabilizer defects

For a deficit of `q`, the expected number of failed checks is at least
`q / 2`. Accepting up to any fixed fraction less than half of `q` still
gives exponential suppression. These are statements about measured output
energy, with no reference system, correctness criterion for a decoder, or
requirement to guess the entire syndrome.
-/

open Finset Real KrausFamily

namespace AtomArray.Transport

open PhaseNoise

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  [Fintype B] [DecidableEq B] {C : StabCode δ} {G : B → Pauli δ}
  {params : Params} {c : Conf A} {σ : List (Op A)} {ν : Conf A → PhaseNoise A}
  {q z : ℝ} {f : δ ↪ A}

private theorem binary_tilt (hz : 0 < z) (hz' : z < 1 / 2) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ log (2 / (1 + p)) + z * log p = phaseInfo z := by
  have hy : 0 < 1 - z := by linarith
  have hp := div_pos hz hy
  refine ⟨z / (1 - z), hp, (div_lt_one hy).mpr (by linarith), ?_⟩
  have he : 2 / (1 + z / (1 - z)) = 2 * (1 - z) := by field_simp; ring
  rw [he, phaseInfo, log_div hz.ne' hy.ne', log_mul (by norm_num) hy.ne',
    log_mul (by norm_num) hz.ne']
  ring

/-- **Lower tail at the binary relative-entropy rate.** The threshold can
be nonintegral. At zero this tests membership of the code space. -/
theorem CheckDeficit.low_energy (h : CheckDeficit C f (evolve ν params c σ) q)
    (hG : C.IsGeneratedBy G) (g : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ)
    (x : δ → F2) (hz : 0 ≤ z) (hz' : z < 1 / 2) :
    ∑ s with (hammingNorm s : ℝ) ≤ q * z, outputLaw ν params c σ G g f a F x s ≤
      exp (-(q * phaseInfo z)) := by
  rw [sum_filter]
  rcases hz.eq_or_lt with rfl | hz
  · simpa [phaseInfo, zero_pow_eq] using h.moment hG g a F x (p := 0) le_rfl zero_lt_one
  obtain ⟨p, hp, hp', e⟩ := binary_tilt hz hz'
  rw [← e, mul_add, neg_add, exp_add, exp_neg (q * (z * log p)), ← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _), mul_comm, mul_sum]
  refine le_trans ?_ (h.moment hG g a F x hp.le hp')
  refine sum_le_sum fun s _ => ?_
  have hs := outputLaw_nonneg (ν := ν) (params := params) (c := c) (σ := σ) G g f a F x s
  split
  · next hle =>
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [← exp_log hp, ← exp_natCast_mul, log_exp, ← mul_assoc]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right hle (log_nonpos hp.le hp'.le))
  · rw [mul_zero]
    exact mul_nonneg (pow_nonneg hp.le _) hs

/-- **Mean energy.** The factor of two is the fair-bit mean. No limit,
union bound over sectors, or assumption of independent physical defects
is needed. -/
theorem CheckDeficit.mean (h : CheckDeficit C f (evolve ν params c σ) q)
    (hG : C.IsGeneratedBy G) (g : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ)
    (x : δ → F2) :
    q ≤ 2 * ∑ s, (hammingNorm s : ℝ) * outputLaw ν params c σ G g f a F x s := by
  let P := outputLaw ν params c σ G g f a F x
  let μ := ∑ s, (hammingNorm s : ℝ) * P s
  have hP (s) : 0 ≤ P s := outputLaw_nonneg ..
  have hμ : 0 ≤ μ := sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hP s)
  change q ≤ 2 * μ
  by_contra! hc
  have hq : 0 < q := by linarith
  obtain ⟨z, hz, hz'⟩ := exists_between (show μ / q < 1 / 2 from (div_lt_iff₀ hq).mpr
    (by linarith))
  have hz₀ := (div_nonneg hμ hq.le).trans_lt hz
  obtain ⟨p, hp, hp', e⟩ := binary_tilt hz₀ hz'
  have hj := convexOn_exp.map_sum_le (w := P)
    (p := fun s => (hammingNorm s : ℝ) * log p) (fun s _ => hP s)
    (sum_outputLaw hG g f a F x) (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, exp_natCast_mul, exp_log hp] at hj
  have hb : exp (μ * log p) ≤ exp (-(q * log (2 / (1 + p)))) := by
    refine le_trans ?_ (h.moment hG g a F x hp.le hp')
    rw [show μ * log p = ∑ s, P s * (hammingNorm s * log p) by
      unfold μ
      rw [Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring]
    exact hj.trans_eq (sum_congr rfl fun s _ => mul_comm ..)
  have hl := mul_lt_mul_of_neg_right ((div_lt_iff₀ hq).mp hz) (log_neg hp hp')
  have hn : 0 ≤ phaseInfo z := by
    linarith only [visibility_le_info hz₀.le (by linarith), sq_nonneg (1 - 2 * z)]
  rw [← e] at hn
  linarith only [hl, exp_le_exp.mp hb, mul_nonneg hq.le hn]

end AtomArray.Transport
