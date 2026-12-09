/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The threshold conditions of Gottesman's constant-overhead protocol

Gottesman (arXiv:1310.2984v3, §5, lines 530–584 of `main.tex`) analyses Shor syndrome extraction
with cat states of at most `r` qubits, `A` locations per ancilla preparation, at most `c`
stabilizer generators per qubit, `l` time steps per syndrome measurement and one measurement of
a block out of every `s`. A physical error rate `p` gives the data-qubit rate and the direct
syndrome-bit rate

* `p_P = (c A / (1 - p A) + c + s l) p`,
* `p_B = (A / (1 - p A) + 3 r) p`,

and the rates of the simplified model are chosen as `p_D = √p_P / (1 - p_B)` and
`q = max (2 p_P^{1/(c+1)}) (2 p_B / (1 - p_B))`. Teleported logical gates add `(B + 4) p` per
qubit to the residual rate `p₀ / 3` of the previous cycle, which gives the conditions

* `2 p₀ / 3 + (B + 4) p < p₀` (CNOT, eq. `p0thresholdCNOT`),
* `p₀ / 3 + 2 (B + 4) p < p₀` (the `π/8` gate, eq. `p0thresholdmagic`),

together with `p_D < p₁` and `q < p₂`; the threshold `p_T` is chosen so that all four hold for
`p < p_T` (line 584).

## Main statements

* `GottesmanConditions.cnot_condition_iff`, `GottesmanConditions.magic_condition_iff`: both gate
  conditions are equivalent to `3 (B + 4) p < p₀`.
* `GottesmanConditions.exists_threshold`: for all positive `p₀, p₁, p₂` there is `p_T > 0` below
  which the four conditions hold.
* `GottesmanConditions.pow_le_pD_mul_q_pow`, `GottesmanConditions.le_q`: the choice of `p_D` and
  `q` meets the sufficient conditions `p_D q^{⌈c/2⌉} ≥ 2^{⌈c/2⌉} p_P / (1 - p_B)` and
  `q ≥ 2 p_B / (1 - p_B)` (lines 556–566).

**Local fix (Gottesman §5, choice of `p_D` and `q`):** the printed "it suffices" needs
`p_P ≤ 1` and `p_B < 1`; for `p_P > 1` and even `c` the first inequality fails. Both hold below
the threshold. Documented in `docs/paper-gaps/gottesman_threshold_conditions.tex`.
-/

open Filter Topology

namespace GottesmanConditions

/-- The data-qubit error rate `p_P = (c A / (1 - p A) + c + s l) p` of Shor syndrome extraction
(Gottesman, arXiv:1310.2984v3, §5). -/
noncomputable def pP (A : ℝ) (c s l : ℕ) (p : ℝ) : ℝ :=
  ((c : ℝ) * A / (1 - p * A) + c + (s : ℝ) * l) * p

/-- The direct syndrome-bit error rate `p_B = (A / (1 - p A) + 3 r) p` (Gottesman,
arXiv:1310.2984v3, §5). -/
noncomputable def pB (A : ℝ) (r : ℕ) (p : ℝ) : ℝ :=
  (A / (1 - p * A) + 3 * r) * p

/-- The data rate of the simplified model, `p_D = √p_P / (1 - p_B)` (Gottesman,
arXiv:1310.2984v3, §5). -/
noncomputable def pD (A : ℝ) (c r s l : ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (pP A c s l p) / (1 - pB A r p)

/-- The syndrome rate of the simplified model,
`q = max (2 p_P^{1/(c+1)}) (2 p_B / (1 - p_B))` (Gottesman, arXiv:1310.2984v3, §5). -/
noncomputable def q (A : ℝ) (c r s l : ℕ) (p : ℝ) : ℝ :=
  max (2 * pP A c s l p ^ (1 / ((c : ℝ) + 1))) (2 * pB A r p / (1 - pB A r p))

/-- The CNOT condition `2 p₀ / 3 + (B + 4) p < p₀` (Gottesman, arXiv:1310.2984v3, eq.
`p0thresholdCNOT`) is `3 (B + 4) p < p₀`. -/
theorem cnot_condition_iff {p₀ B p : ℝ} :
    2 * p₀ / 3 + (B + 4) * p < p₀ ↔ 3 * ((B + 4) * p) < p₀ := by
  constructor <;> intro h <;> linarith

/-- The `π/8` condition `p₀ / 3 + 2 (B + 4) p < p₀` (Gottesman, arXiv:1310.2984v3, eq.
`p0thresholdmagic`) is also `3 (B + 4) p < p₀`: the two gate conditions coincide. -/
theorem magic_condition_iff {p₀ B p : ℝ} :
    p₀ / 3 + 2 * ((B + 4) * p) < p₀ ↔ 3 * ((B + 4) * p) < p₀ := by
  constructor <;> intro h <;> linarith

theorem continuousAt_pP (A : ℝ) (c s l : ℕ) : ContinuousAt (pP A c s l) 0 := by
  unfold pP
  fun_prop (disch := norm_num)

theorem continuousAt_pB (A : ℝ) (r : ℕ) : ContinuousAt (pB A r) 0 := by
  unfold pB
  fun_prop (disch := norm_num)

@[simp] theorem pP_zero (A : ℝ) (c s l : ℕ) : pP A c s l 0 = 0 := by simp [pP]

@[simp] theorem pB_zero (A : ℝ) (r : ℕ) : pB A r 0 = 0 := by simp [pB]

theorem continuousAt_pD (A : ℝ) (c r s l : ℕ) : ContinuousAt (pD A c r s l) 0 := by
  unfold pD
  refine ((continuousAt_pP A c s l).sqrt).div (continuousAt_const.sub (continuousAt_pB A r)) ?_
  simp

theorem continuousAt_q (A : ℝ) (c r s l : ℕ) : ContinuousAt (q A c r s l) 0 := by
  unfold q
  have h1 : ContinuousAt (fun p => 2 * pP A c s l p ^ (1 / ((c : ℝ) + 1))) 0 :=
    continuousAt_const.mul ((continuousAt_pP A c s l).rpow_const (Or.inr (by positivity)))
  have h2 : ContinuousAt (fun p => 2 * pB A r p / (1 - pB A r p)) 0 :=
    (continuousAt_const.mul (continuousAt_pB A r)).div
      (continuousAt_const.sub (continuousAt_pB A r)) (by simp)
  exact Filter.Tendsto.max h1 h2

@[simp] theorem pD_zero (A : ℝ) (c r s l : ℕ) : pD A c r s l 0 = 0 := by simp [pD]

@[simp] theorem q_zero (A : ℝ) (c r s l : ℕ) : q A c r s l 0 = 0 := by
  simp [q, Real.zero_rpow (inv_ne_zero (by positivity : (c : ℝ) + 1 ≠ 0))]

/-- **Gottesman's threshold `p_T`** (arXiv:1310.2984v3, §5, line 584: "We choose `p_T` so that
whenever `p < p_T`, all these inequalities are satisfied"). For all positive `p₀, p₁, p₂` and
all constants `A, B, c, r, s, l` there is `p_T > 0` such that every `0 ≤ p < p_T` satisfies
`p_D < p₁`, `q < p₂` and the two gate conditions. -/
theorem exists_threshold (A B : ℝ) (c r s l : ℕ) {p₀ p₁ p₂ : ℝ} (h₀ : 0 < p₀) (h₁ : 0 < p₁)
    (h₂ : 0 < p₂) :
    ∃ pT > 0, ∀ p, 0 ≤ p → p < pT →
      pD A c r s l p < p₁ ∧ q A c r s l p < p₂ ∧
        2 * p₀ / 3 + (B + 4) * p < p₀ ∧ p₀ / 3 + 2 * ((B + 4) * p) < p₀ := by
  have hD : ∀ᶠ p in 𝓝 (0 : ℝ), pD A c r s l p < p₁ := by
    have := (continuousAt_pD A c r s l).tendsto
    rw [pD_zero] at this
    exact this.eventually (gt_mem_nhds h₁)
  have hq : ∀ᶠ p in 𝓝 (0 : ℝ), q A c r s l p < p₂ := by
    have := (continuousAt_q A c r s l).tendsto
    rw [q_zero] at this
    exact this.eventually (gt_mem_nhds h₂)
  have hlin : ∀ᶠ p in 𝓝 (0 : ℝ), 3 * ((B + 4) * p) < p₀ := by
    have : Tendsto (fun p : ℝ => 3 * ((B + 4) * p)) (𝓝 0) (𝓝 (3 * ((B + 4) * 0))) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, mul_zero] at this
    exact this.eventually (gt_mem_nhds h₀)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (hD.and (hq.and hlin))
  refine ⟨ε, hε, fun p hp hpε => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]; exact hpε)
  exact ⟨h1, h2, cnot_condition_iff.2 h3, magic_condition_iff.2 h3⟩

/-- The choice of `q` meets the syndrome condition `q ≥ 2 p_B / (1 - p_B)` (Gottesman,
arXiv:1310.2984v3, §5, lines 556–566). -/
theorem le_q (A : ℝ) (c r s l : ℕ) (p : ℝ) :
    2 * pB A r p / (1 - pB A r p) ≤ q A c r s l p :=
  le_max_right _ _

/-- The choice of `p_D` and `q` meets the data condition
`p_D q^{⌈c/2⌉} ≥ 2^{⌈c/2⌉} p_P / (1 - p_B)` (Gottesman, arXiv:1310.2984v3, §5, lines 556–566),
with `⌈c/2⌉ = (c + 1) / 2`.

**Local fix (Gottesman §5, choice of `p_D` and `q`):** the hypotheses `p_P ≤ 1` and `p_B < 1`
are not printed; documented in `docs/paper-gaps/gottesman_threshold_conditions.tex`. -/
theorem pow_le_pD_mul_q_pow (A : ℝ) (c r s l : ℕ) (p : ℝ) (hP0 : 0 ≤ pP A c s l p)
    (hP1 : pP A c s l p ≤ 1) (hB : pB A r p < 1) :
    2 ^ ((c + 1) / 2) * pP A c s l p / (1 - pB A r p) ≤
      pD A c r s l p * q A c r s l p ^ ((c + 1) / 2) := by
  set x := pP A c s l p with hx
  set m := (c + 1) / 2 with hm
  have hden : 0 < 1 - pB A r p := by linarith
  have hq : 2 * x ^ (1 / ((c : ℝ) + 1)) ≤ q A c r s l p := le_max_left _ _
  have hq0 : 0 ≤ 2 * x ^ (1 / ((c : ℝ) + 1)) := by positivity
  have hpow : (2 * x ^ (1 / ((c : ℝ) + 1))) ^ m ≤ q A c r s l p ^ m := pow_le_pow_left₀ hq0 hq m
  have hkey : x ≤ Real.sqrt x * (x ^ (1 / ((c : ℝ) + 1))) ^ m := by
    rcases hP0.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    conv_lhs => rw [← Real.rpow_one x]
    refine Real.rpow_le_rpow_of_exponent_ge h0 hP1 ?_
    have hc : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    have hm2 : (2 * m : ℝ) ≤ (c : ℝ) + 1 := by
      have : 2 * m ≤ c + 1 := by omega
      exact_mod_cast this
    rw [div_mul_eq_mul_div, one_mul, div_add_div _ _ (by norm_num) hc.ne',
      div_le_one (by positivity)]
    linarith
  unfold pD
  rw [← hx]
  calc 2 ^ m * x / (1 - pB A r p) ≤ 2 ^ m * (Real.sqrt x * (x ^ (1 / ((c : ℝ) + 1))) ^ m) /
        (1 - pB A r p) := by gcongr
    _ = Real.sqrt x / (1 - pB A r p) * (2 * x ^ (1 / ((c : ℝ) + 1))) ^ m := by
        rw [mul_pow]; ring
    _ ≤ Real.sqrt x / (1 - pB A r p) * q A c r s l p ^ m := by gcongr

end GottesmanConditions
