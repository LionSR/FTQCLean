/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ConcatenationRate
import FTQCLean.Stabilizer.Hilbert.Detection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Space and time overhead of a concatenation of growing codes

Yamasaki and Koashi compile a circuit on `W` qubits into `11 ⌈W / K^{(L)}⌉` level `L`
registers, and replace every level `l` register by `N_{r_l} + 10` level `l - 1` registers (a
level `1` register by `N_{r_1}` physical qubits). The number of physical qubits is

`W_FT = 11 ⌈W / K^{(L)}⌉ N_{r_1} ∏_{l=2}^{L} (N_{r_l} + 10)`,

and this file shows the arithmetic behind the constant space overhead: `W_FT ≤ C W` with one
constant `C` for all `L`, as soon as `K^{(L)} ≤ W` and `∑ (N_l + 10 - K_l) / K_l < ∞`. The last
condition follows from `∑ (n_l - k_l) / n_l < ∞` for codes of distance at least `3`, through the
quantum Singleton bound. The file then gives the choice of the number of levels
`L = log₂ log (M/ε) + O(1)` and the depth factor `exp(O(L²))` of the time overhead, with
explicit constants.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Section "Overhead", eqs. `level_L_space`, `L`,
`space_overhead_result`, `infinite_sum_plus_ten`, `space_formula`, `space_overhead_conclusion`,
`D_FT`, `r_l_log`, and Theorem `general_overhead`.

**Local fix (Yamasaki–Koashi, Theorem `general_overhead`):** the theorem assumes
`∑ (n_l - k_l) / n_l < ∞` and `n_l + O(1)` registers per level, but its proof uses
`∑ (n_l + c - k_l) / k_l < ∞`, which the stated assumption does not give for codes with few
logical qubits. It follows for distance at least `3` (the case `t ≥ 1` of Theorem
`general_logical_error_rate`), since the quantum Singleton bound gives `n_l - k_l ≥ 4`; this is
`summable_add_sub_div_of_add_four_le` and `summable_add_sub_div_of_distGE`. Documented in
`docs/paper-gaps/yamasaki_koashi_general_overhead.tex`.

**Scope restriction:** the statements are about the numbers of qubits and the depth factors of
the source; the compilation of circuits into registers, and its width, are not formalized.

## Main definitions

* `ConcatOverhead.logicalCount K L`: `K^{(L)} = ∏_{l=1}^{L} K_l`.
* `ConcatOverhead.registerQubits N L`: `N_1 ∏_{l=2}^{L} (N_l + 10)`.
* `ConcatOverhead.spaceFT N K W L`: `11 ⌈W / K^{(L)}⌉ N_1 ∏_{l=2}^{L} (N_l + 10)`.

## Main statements

* `ConcatOverhead.summable_add_sub_div_of_add_four_le`,
  `ConcatOverhead.summable_add_sub_div_of_distGE`: the summability used by Theorem
  `general_overhead`.
* `ConcatOverhead.spaceFT_le`: eq. `space_overhead_result`.
* `ConcatOverhead.exists_spaceFT_le`: constant space overhead, eq. `space_overhead_conclusion`.
* `ConcatOverhead.rate_le_of_two_pow_mul_log_ge`, `ConcatOverhead.log_add_le_two_pow_mul`:
  the choice of the number of levels, eq. `L`.
* `ConcatOverhead.hamming_depthFactor_le`, `ConcatOverhead.prod_hammingN_le_of_le_logb`: the
  depth factors `exp(O(L²))` and, for `r_l ≤ β log₂ l + 1`, `exp(O(L log L))` (eqs. `D_FT`
  and `r_l_log`).
-/

open Finset

namespace ConcatOverhead

/-! ### Summability from the Singleton bound -/

/-- **The summability used by Theorem `general_overhead`** (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `infinite_sum_plus_ten`). If every code encodes at least one qubit, has
`k_l + 4 ≤ n_l`, and `∑ (n_l - k_l) / n_l < ∞`, then `∑ (n_l + c - k_l) / k_l < ∞` for every
`c ≥ 0`. -/
theorem summable_add_sub_div_of_add_four_le {n k : ℕ → ℕ} (hk : ∀ l, 1 ≤ k (l + 1))
    (h4 : ∀ l, k (l + 1) + 4 ≤ n (l + 1))
    (hsum : Summable fun l => ((n (l + 1) : ℝ) - k (l + 1)) / n (l + 1)) {c : ℝ} (hc : 0 ≤ c) :
    Summable fun l => ((n (l + 1) : ℝ) + c - k (l + 1)) / k (l + 1) := by
  refine (hsum.mul_left (2 + c / 2)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hsum.tendsto_atTop_zero.eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with l hl
  have hK : (1 : ℝ) ≤ k (l + 1) := by exact_mod_cast hk l
  have hNK : (k (l + 1) : ℝ) + 4 ≤ n (l + 1) := by exact_mod_cast h4 l
  set K : ℝ := (k (l + 1) : ℝ)
  set N : ℝ := (n (l + 1) : ℝ)
  have hN : 0 < N := by linarith
  have h2 : N ≤ 2 * K := by
    rw [div_le_iff₀ hN] at hl
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by linarith)),
    div_le_iff₀ (by linarith : (0 : ℝ) < K),
    show (2 + c / 2) * ((N - K) / N) * K = (2 + c / 2) * (N - K) * K / N by ring,
    le_div_iff₀ hN]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ N - K),
    mul_le_mul_of_nonneg_left h2 hc, mul_le_mul_of_nonneg_left hNK (mul_nonneg hc
      (by linarith : (0 : ℝ) ≤ K))]

/-- **The summability used by Theorem `general_overhead`, for stabilizer codes of distance at
least `3`** (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_overhead`, with the quantum
Singleton bound): if the codes `S l` encode at least one qubit, have distance at least `3`, and
`∑ (n_l - k_l) / n_l < ∞`, then `∑ (n_l + c - k_l) / k_l < ∞` for every `c ≥ 0`. -/
theorem summable_add_sub_div_of_distGE {ι : ℕ → Type*} [∀ l, Fintype (ι l)]
    (S : ∀ l, StabCode (ι l)) (hk : ∀ l, 1 ≤ (S (l + 1)).numLogical)
    (hd : ∀ l, (S (l + 1)).DistGE 3)
    (hsum : Summable fun l => ((Fintype.card (ι (l + 1)) : ℝ) - (S (l + 1)).numLogical)
      / Fintype.card (ι (l + 1))) {c : ℝ} (hc : 0 ≤ c) :
    Summable fun l => ((Fintype.card (ι (l + 1)) : ℝ) + c - (S (l + 1)).numLogical)
      / (S (l + 1)).numLogical :=
  summable_add_sub_div_of_add_four_le (n := fun l => Fintype.card (ι l))
    (k := fun l => (S l).numLogical) hk
    (fun l => (S (l + 1)).singleton_bound (δ := 2) (hk l) (hd l)) hsum hc

/-! ### Space -/

/-- The number `K^{(L)} = ∏_{l=1}^{L} K_l` of qubits of a level `L` register (Yamasaki–Koashi,
arXiv:2207.08826v3, eq. `K_(l)`). -/
def logicalCount (K : ℕ → ℕ) (L : ℕ) : ℕ := ∏ l ∈ Ico 1 (L + 1), K l

/-- The number `N_1 ∏_{l=2}^{L} (N_l + 10)` of physical qubits that replace one level `L`
register together with its auxiliary registers at the lower levels (Yamasaki–Koashi,
arXiv:2207.08826v3, Section "Overhead", the formula for `W_FT(M)`). -/
def registerQubits (N : ℕ → ℕ) (L : ℕ) : ℕ := N 1 * ∏ l ∈ Ico 2 (L + 1), (N l + 10)

/-- The number of physical qubits `W_FT = 11 ⌈W / K^{(L)}⌉ N_1 ∏_{l=2}^{L} (N_l + 10)` used to
simulate a circuit on `W` qubits (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `level_L_space` and
the formula for `W_FT(M)`). -/
def spaceFT (N K : ℕ → ℕ) (W L : ℕ) : ℕ :=
  11 * ((W + logicalCount K L - 1) / logicalCount K L) * registerQubits N L

theorem logicalCount_pos {K : ℕ → ℕ} (hK : ∀ l, 0 < K (l + 1)) (L : ℕ) : 0 < logicalCount K L :=
  prod_pos fun l hl => by
    obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by have := (mem_Ico.mp hl).1; omega⟩
    exact hK j

/-- **The space overhead** (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `space_overhead_result`,
without its last step `W ≥ M`): for `L ≥ 1` and `W ≥ 1`,
`W_FT ≤ 11 (N_1 / K_1) ∏_{l=2}^{L} ((N_l + 10) / K_l) (1 + K^{(L)} / W) W`. -/
theorem spaceFT_le {N K : ℕ → ℕ} (hK : ∀ l, 0 < K (l + 1)) {W L : ℕ} (hW : 0 < W)
    (hL : 1 ≤ L) :
    (spaceFT N K W L : ℝ) ≤ 11 * ((N 1 : ℝ) / K 1 * ∏ l ∈ Ico 2 (L + 1), ((N l : ℝ) + 10) / K l)
      * (1 + logicalCount K L / W) * W := by
  have hKL := logicalCount_pos hK L
  have hKL' : (0 : ℝ) < logicalCount K L := by exact_mod_cast hKL
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hceil : (((W + logicalCount K L - 1) / logicalCount K L : ℕ) : ℝ)
      ≤ W / logicalCount K L + 1 := by
    refine (Nat.cast_div_le).trans ?_
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, add_sub_assoc, add_div]
    gcongr
    exact div_le_one_of_le₀ (by linarith) hKL'.le
  have hsplit : (logicalCount K L : ℝ) = K 1 * ∏ l ∈ Ico 2 (L + 1), (K l : ℝ) := by
    rw [logicalCount, prod_eq_prod_Ico_succ_bot (by omega : 1 < L + 1)]
    push_cast
    rfl
  have hreg : (registerQubits N L : ℝ) = N 1 * ∏ l ∈ Ico 2 (L + 1), ((N l : ℝ) + 10) := by
    simp [registerQubits]
  have hdom : (N 1 : ℝ) / K 1 * ∏ l ∈ Ico 2 (L + 1), ((N l : ℝ) + 10) / K l
      = registerQubits N L / logicalCount K L := by
    rw [hreg, hsplit, prod_div_distrib, mul_div_mul_comm]
  rw [hdom]
  calc (spaceFT N K W L : ℝ)
      = 11 * (((W + logicalCount K L - 1) / logicalCount K L : ℕ) : ℝ) * registerQubits N L := by
        simp [spaceFT]
    _ ≤ 11 * (W / logicalCount K L + 1) * registerQubits N L := by gcongr
    _ = 11 * (registerQubits N L / logicalCount K L) * (1 + logicalCount K L / W) * W := by
        field_simp

/-- **Constant space overhead** (Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `space_formula` and
`space_overhead_conclusion`, Theorem `general_overhead`): if `0 < K_l ≤ N_l + 10` and
`∑ (N_l + 10 - K_l) / K_l < ∞`, there is one constant `C` such that for every number `L ≥ 1`
of levels and every circuit width `W ≥ K^{(L)}`, the number of physical qubits is at most
`C W`. One may take `C = 22 (N_1 / K_1) exp(∑_{l ≥ 1} (N_l + 10 - K_l) / K_l)`. -/
theorem exists_spaceFT_le {N K : ℕ → ℕ} (hK : ∀ l, 0 < K (l + 1))
    (hKN : ∀ l, K (l + 1) ≤ N (l + 1) + 10)
    (hsum : Summable fun l => ((N (l + 1) : ℝ) + 10 - K (l + 1)) / K (l + 1)) :
    ∃ C : ℝ, ∀ L, 1 ≤ L → ∀ W, logicalCount K L ≤ W → (spaceFT N K W L : ℝ) ≤ C * W := by
  set a : ℕ → ℝ := fun l => ((N (l + 1) : ℝ) + 10 - K (l + 1)) / K (l + 1) with ha
  have ha0 : ∀ l, 0 ≤ a l := fun l => div_nonneg (by
    have : (K (l + 1) : ℝ) ≤ N (l + 1) + 10 := by exact_mod_cast hKN l
    linarith) (Nat.cast_nonneg _)
  have hsum1 : Summable fun i => a (i + 1) := (summable_nat_add_iff 1).mpr hsum
  refine ⟨22 * ((N 1 : ℝ) / K 1) * Real.exp (∑' l, a l), fun L hL W hW => ?_⟩
  have hW0 : 0 < W := (logicalCount_pos hK L).trans_le hW
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW0
  have hK1 : (0 : ℝ) < K 1 := by exact_mod_cast hK 0
  have hprod : ∏ l ∈ Ico 2 (L + 1), ((N l : ℝ) + 10) / K l ≤ Real.exp (∑' l, a l) := by
    rw [prod_Ico_eq_prod_range]
    have heq : ∀ i, ((N (2 + i) : ℝ) + 10) / K (2 + i) = 1 + a (i + 1) := fun i => by
      have hKi : (0 : ℝ) < K (2 + i) := by
        have := hK (i + 1)
        rw [show i + 1 + 1 = 2 + i by omega] at this
        exact_mod_cast this
      simp only [ha, show i + 1 + 1 = 2 + i by omega]
      field_simp
      ring
    simp_rw [heq]
    refine (Real.prod_one_add_le_exp_sum _ fun i => ha0 (i + 1)).trans ?_
    refine Real.exp_le_exp.mpr ((hsum1.sum_le_tsum _ fun i _ => ha0 (i + 1)).trans ?_)
    rw [hsum.tsum_eq_zero_add]
    linarith [ha0 0]
  have hdom0 : 0 ≤ (N 1 : ℝ) / K 1 := by positivity
  have hfac : 1 + (logicalCount K L : ℝ) / W ≤ 2 := by
    have : (logicalCount K L : ℝ) ≤ W := by exact_mod_cast hW
    have := (div_le_one hW').mpr this
    linarith
  refine (spaceFT_le hK hW0 hL).trans ?_
  have hp0 : 0 ≤ ∏ l ∈ Ico 2 (L + 1), ((N l : ℝ) + 10) / K l :=
    prod_nonneg fun l _ => by positivity
  calc 11 * ((N 1 : ℝ) / K 1 * ∏ l ∈ Ico 2 (L + 1), ((N l : ℝ) + 10) / K l)
        * (1 + logicalCount K L / W) * W
      ≤ 11 * ((N 1 : ℝ) / K 1 * Real.exp (∑' l, a l)) * 2 * W := by gcongr
    _ = 22 * ((N 1 : ℝ) / K 1) * Real.exp (∑' l, a l) * W := by ring

/-! ### Time -/

/-- **The number of levels that reaches the target error** (Yamasaki–Koashi,
arXiv:2207.08826v3, eqs. `required_p_L` and the display before eq. `L`): if
`log (C W D p_th / ε) + 2 log L ≤ 2^L log (p_th / p)`, then the logical error rate
`(p / p_th)^{2^L} p_th` of eq. `p_L` is at most `ε / (C W D L²)`. -/
theorem rate_le_of_two_pow_mul_log_ge {p pth B ε : ℝ} {L : ℕ} (hp : 0 < p) (hpth : 0 < pth)
    (hε : 0 < ε) (hB : 0 < B) (hL : 1 ≤ L)
    (h : Real.log (B * pth / ε) + 2 * Real.log L ≤ 2 ^ L * Real.log (pth / p)) :
    (p / pth) ^ 2 ^ L * pth ≤ ε / (B * L ^ 2) := by
  have hx : 0 < p / pth := div_pos hp hpth
  have hY : 0 < B * pth / ε := by positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog : Real.log ((p / pth) ^ 2 ^ L * (B * pth / ε * (L : ℝ) ^ 2)) ≤ 0 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hY.ne' (by positivity), Real.log_pow, Real.log_div hp.ne' hpth.ne',
      Real.log_div hpth.ne' hp.ne'] at *
    push_cast
    linarith
  have hle : (p / pth) ^ 2 ^ L * (B * pth / ε * (L : ℝ) ^ 2) ≤ 1 := by
    have hpos : 0 < (p / pth) ^ 2 ^ L * (B * pth / ε * (L : ℝ) ^ 2) := by positivity
    calc _ = Real.exp (Real.log ((p / pth) ^ 2 ^ L * (B * pth / ε * (L : ℝ) ^ 2))) :=
          (Real.exp_log hpos).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hlog
      _ = 1 := Real.exp_zero
  rw [le_div_iff₀ (by positivity)]
  calc (p / pth) ^ 2 ^ L * pth * (B * L ^ 2)
      = (p / pth) ^ 2 ^ L * (B * pth / ε * (L : ℝ) ^ 2) * ε := by field_simp
    _ ≤ 1 * ε := by gcongr
    _ = ε := one_mul ε

/-- `L² ≤ 2^L` for `L ≥ 4`. -/
theorem sq_le_two_pow {L : ℕ} (hL : 4 ≤ L) : L ^ 2 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ 2]
    nlinarith

/-- There is a level `L₁ ≥ 1`, depending only on `λ = log (p_th / p) > 0`, with
`8 L₁ ≤ 2^{L₁} λ`; one may take `L₁ = max 4 ⌈8 / λ⌉`. -/
theorem exists_eight_mul_le_two_pow_mul {lam : ℝ} (hlam : 0 < lam) :
    ∃ L₁ : ℕ, 1 ≤ L₁ ∧ (8 * L₁ : ℝ) ≤ 2 ^ L₁ * lam := by
  refine ⟨max 4 ⌈8 / lam⌉₊, by omega, ?_⟩
  set L₁ := max 4 ⌈8 / lam⌉₊
  have h4 : 4 ≤ L₁ := le_max_left _ _
  have h8 : 8 / lam ≤ L₁ := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hsq : ((L₁ : ℝ)) ^ 2 ≤ 2 ^ L₁ := by exact_mod_cast sq_le_two_pow h4
  have hL₁ : (0 : ℝ) ≤ L₁ := Nat.cast_nonneg _
  have h8' : 8 ≤ L₁ * lam := by rwa [div_le_iff₀ hlam] at h8
  nlinarith

/-- **The explicit number of levels** (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `L`:
`L_M = Θ(log log (M/ε))`). Let `λ = log (p_th / p) > 0`, `Y ≥ 1` (in the application
`Y = C W D p_th / ε`), and `L₁ ≥ 1` with `8 L₁ ≤ 2^{L₁} λ`. With
`A = ⌈log₂ (max 1 (2 log Y / λ))⌉`, the level `L = A + L₁` satisfies the condition
`log Y + 2 log L ≤ 2^L λ` of `rate_le_of_two_pow_mul_log_ge`, and
`L ≤ log₂ (max 1 (2 log Y / λ)) + 1 + L₁`. -/
theorem log_add_le_two_pow_mul {lam Y : ℝ} (hlam : 0 < lam) (hY : 1 ≤ Y) {L₁ : ℕ}
    (hL₁ : 1 ≤ L₁) (h8 : (8 * L₁ : ℝ) ≤ 2 ^ L₁ * lam) :
    Real.log Y + 2 * Real.log ((⌈Real.logb 2 (max 1 (2 * Real.log Y / lam))⌉₊ + L₁ : ℕ) : ℝ)
        ≤ 2 ^ (⌈Real.logb 2 (max 1 (2 * Real.log Y / lam))⌉₊ + L₁) * lam ∧
      ((⌈Real.logb 2 (max 1 (2 * Real.log Y / lam))⌉₊ + L₁ : ℕ) : ℝ)
        ≤ Real.logb 2 (max 1 (2 * Real.log Y / lam)) + 1 + L₁ := by
  set x := max 1 (2 * Real.log Y / lam) with hx
  set A := ⌈Real.logb 2 x⌉₊ with hA
  have hx1 : 1 ≤ x := le_max_left _ _
  have hlogx : 0 ≤ Real.logb 2 x := Real.logb_nonneg one_lt_two hx1
  have hA2 : x ≤ 2 ^ A := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
      _ ≤ (2 : ℝ) ^ (A : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ = 2 ^ A := Real.rpow_natCast 2 A
  refine ⟨?_, ?_⟩
  · have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
    have hY2 : 2 * Real.log Y ≤ 2 ^ A * lam := by
      have : 2 * Real.log Y / lam ≤ 2 ^ A := (le_max_right _ _).trans hA2
      rwa [div_le_iff₀ hlam] at this
    have hAL : (A : ℝ) + 1 ≤ 2 ^ A := by exact_mod_cast Nat.lt_two_pow_self
    have h2L : (2 : ℝ) ≤ 2 ^ L₁ := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ L₁ := pow_le_pow_right₀ one_le_two hL₁
    have hL₁' : (1 : ℝ) ≤ L₁ := by exact_mod_cast hL₁
    have hpos : (0 : ℝ) < ((A + L₁ : ℕ) : ℝ) := by
      have : 0 < A + L₁ := by omega
      exact_mod_cast this
    have hlogL : Real.log ((A + L₁ : ℕ) : ℝ) ≤ A + L₁ := by
      have := Real.log_le_sub_one_of_pos hpos
      push_cast at this ⊢
      linarith
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have h2A : (0 : ℝ) < 2 ^ A := by positivity
    rw [pow_add]
    -- `2^A 2^{L₁} λ ≥ 2^A λ + 2^A 4 L₁`, and the two halves bound the two terms.
    have hhalf1 : 2 ^ A * lam ≤ 2 ^ A * (2 ^ L₁ * lam) / 2 := by
      have : 2 * lam ≤ 2 ^ L₁ * lam := by nlinarith
      nlinarith
    have hhalf2 : 2 ^ A * (4 * L₁) ≤ 2 ^ A * (2 ^ L₁ * lam) / 2 := by nlinarith
    have h4 : 2 * ((A : ℝ) + L₁) ≤ 2 ^ A * (4 * L₁) := by nlinarith
    nlinarith
  · have := Nat.ceil_lt_add_one hlogx
    push_cast
    linarith

/-- **The depth factor for `r_l = l + 2`** (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `D_FT`):
if the level `l` gadgets have depth `G_l ≤ a N_{r_l}^b` with `a ≥ 1`, then
`K^{(L)} · log₂ N^{(L)} · ∏_{l=1}^{L} G_l ≤ s · a^L · 2^{(1 + b) s}` with
`s = ∑_{l=1}^{L} (l + 2) = L (L + 5) / 2`; this is `exp(O(L²))`. -/
theorem hamming_depthFactor_le {G : ℕ → ℝ} {a : ℝ} {b : ℕ} (ha : 1 ≤ a)
    (hG0 : ∀ l, 0 ≤ G l) (hG : ∀ l, G l ≤ a * (ConcatRate.hammingN (l + 2) : ℝ) ^ b) (L : ℕ) :
    (logicalCount (fun l => ConcatRate.hammingK (l + 2)) L : ℝ)
        * Real.logb 2 (logicalCount (fun l => ConcatRate.hammingN (l + 2)) L)
        * ∏ l ∈ Ico 1 (L + 1), G l
      ≤ (∑ l ∈ Ico 1 (L + 1), (l + 2) : ℕ) * a ^ L
        * 2 ^ ((1 + b) * ∑ l ∈ Ico 1 (L + 1), (l + 2)) := by
  set s := ∑ l ∈ Ico 1 (L + 1), (l + 2) with hs
  have hN : ∀ r, ConcatRate.hammingN r ≤ 2 ^ r := fun r => Nat.sub_le _ _
  have hK : ∀ r, ConcatRate.hammingK r ≤ 2 ^ r := fun r => (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hKL : logicalCount (fun l => ConcatRate.hammingK (l + 2)) L ≤ 2 ^ s := by
    rw [hs, ← prod_pow_eq_pow_sum]
    exact prod_le_prod fun l _ => hK _
  have hNL : logicalCount (fun l => ConcatRate.hammingN (l + 2)) L ≤ 2 ^ s := by
    rw [hs, ← prod_pow_eq_pow_sum]
    exact prod_le_prod fun l _ => hN _
  have hlog : Real.logb 2 (logicalCount (fun l => ConcatRate.hammingN (l + 2)) L) ≤ s := by
    rcases Nat.eq_zero_or_pos (logicalCount (fun l => ConcatRate.hammingN (l + 2)) L) with h | h
    · rw [h, Nat.cast_zero, Real.logb_zero]
      exact Nat.cast_nonneg _
    · rw [Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast h), Real.rpow_natCast]
      exact_mod_cast hNL
  have hlog0 : 0 ≤ Real.logb 2 (logicalCount (fun l => ConcatRate.hammingN (l + 2)) L) := by
    rcases Nat.eq_zero_or_pos (logicalCount (fun l => ConcatRate.hammingN (l + 2)) L) with h | h
    · rw [h, Nat.cast_zero, Real.logb_zero]
    · exact Real.logb_nonneg one_lt_two (by exact_mod_cast h)
  have hGL : ∏ l ∈ Ico 1 (L + 1), G l ≤ a ^ L * 2 ^ (b * s) := by
    calc ∏ l ∈ Ico 1 (L + 1), G l
        ≤ ∏ l ∈ Ico 1 (L + 1), (a * (2 : ℝ) ^ ((l + 2) * b)) :=
          prod_le_prod₀ (fun l _ => hG0 l) fun l _ => (hG l).trans (by
            rw [pow_mul]
            gcongr
            exact_mod_cast hN _)
      _ = a ^ L * 2 ^ (b * s) := by
          rw [prod_mul_distrib, prod_const, Nat.card_Ico, Nat.add_sub_cancel, prod_pow_eq_pow_sum,
            Finset.mul_sum]
          exact congrArg _ (congrArg _ (sum_congr rfl fun i _ => mul_comm _ _))
  have hKL' : (logicalCount (fun l => ConcatRate.hammingK (l + 2)) L : ℝ) ≤ 2 ^ s := by
    exact_mod_cast hKL
  have hGL0 : 0 ≤ ∏ l ∈ Ico 1 (L + 1), G l := prod_nonneg fun l _ => hG0 l
  calc (logicalCount (fun l => ConcatRate.hammingK (l + 2)) L : ℝ)
        * Real.logb 2 (logicalCount (fun l => ConcatRate.hammingN (l + 2)) L)
        * ∏ l ∈ Ico 1 (L + 1), G l
      ≤ 2 ^ s * s * (a ^ L * 2 ^ (b * s)) := by gcongr
    _ = s * a ^ L * 2 ^ ((1 + b) * s) := by rw [add_mul, one_mul, pow_add]; ring

/-- `∑_{l=1}^{L} (l + 2) = L (L + 5) / 2`, in the form `2 s = L (L + 5)`. -/
theorem two_mul_sum_Ico_add_two (L : ℕ) : 2 * ∑ l ∈ Ico 1 (L + 1), (l + 2) = L * (L + 5) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
    ring

/-- **The code size for `r_l ≤ β log₂ l + 1`** (Yamasaki–Koashi, arXiv:2207.08826v3, eq.
`r_l_log`, with `r_l = ⌈β log₂ l⌉ ≤ β log₂ l + 1`): `N^{(L)} = ∏_{l=1}^{L} N_{r_l}` is at most
`(2 L^β)^L = exp(O(L log L))`; the same bound holds for `K^{(L)} ≤ N^{(L)}` and, for gadget
depths polynomial in `N_{r_l}`, for the depth factor of eq. `D_FT`. -/
theorem prod_hammingN_le_of_le_logb {r : ℕ → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (hr : ∀ l, 1 ≤ l → (r l : ℝ) ≤ β * Real.logb 2 l + 1) (L : ℕ) :
    (logicalCount (fun l => ConcatRate.hammingN (r l)) L : ℝ) ≤ (2 * (L : ℝ) ^ β) ^ L := by
  unfold logicalCount
  push_cast
  calc ∏ l ∈ Ico 1 (L + 1), (ConcatRate.hammingN (r l) : ℝ)
      ≤ ∏ _l ∈ Ico 1 (L + 1), 2 * (L : ℝ) ^ β := by
        refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun l hl => ?_
        have hl1 : 1 ≤ l := (mem_Ico.mp hl).1
        have hlL : l ≤ L := Nat.lt_succ_iff.mp (mem_Ico.mp hl).2
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
        calc (ConcatRate.hammingN (r l) : ℝ) ≤ 2 ^ (r l) := by
              exact_mod_cast Nat.sub_le (2 ^ r l) 1
          _ = (2 : ℝ) ^ ((r l : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
          _ ≤ (2 : ℝ) ^ (β * Real.logb 2 l + 1) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (hr l hl1)
          _ = 2 * (l : ℝ) ^ β := by
              rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm β, Real.rpow_mul zero_le_two,
                Real.rpow_logb two_pos (by norm_num) hl0, mul_comm]
          _ ≤ 2 * (L : ℝ) ^ β := by
              gcongr
    _ = (2 * (L : ℝ) ^ β) ^ L := by rw [prod_const, Nat.card_Ico, Nat.add_sub_cancel]

end ConcatOverhead
