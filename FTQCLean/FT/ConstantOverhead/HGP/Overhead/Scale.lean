/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# The scale and the count of the constant-overhead statements

The number `W` of logical qubits plays two roles in Gottesman's constant-overhead argument
(`arXiv:1310.2984v3`, Section 7, lines 597–602 and eq. (choosei)). It is a *count*: the blocks
hold `W` logical qubits and the space is measured against `W`. It is also a *scale*: the block
size, the level of the ancilla towers and the number of rounds are logarithmic or polynomial in
it. The source picks the block size independent of the target failure probability `ε`; `ε`
enters only through the level of the towers and the threshold computation size `k₀`.

The statements of `FTQCLean.FT.ConstantOverhead.HGP.Overhead.PolylogBlocks` and of the files built
on it separate the two roles: a scale `V` (everything logarithmic or polynomial: `⌊log₂ V⌋`, tower
levels, budgets `V ^ β`, the block index) and a count `W ≤ V`, related by `Scale c e ε V W`:

* `W ≤ V`;
* `c (⌊log₂ V⌋ + 1) ^ e ≤ W`: the count beats a polylogarithm of the scale;
* `c (⌊log₂ V⌋ + 1) ^ e ≤ ε V`: the scale is large against `1 / ε`.

There is then no limit in `ε` hidden in the statements: the constants `c, e` are chosen before
`ε`, and every pair `V, W` in the relation works. The usual form "for every `ε > 0`, every large
`W ≥ W₀(ε)`" is the case `V = W` (`SingleShotCSS.exists_threshold_of_scale`), and the source's
form, block size polylogarithmic in `W / ε` with an explicit threshold size, is the case
`V = W ⌈1 / ε⌉` (`SingleShotCSS.Scale.of_ceil`).

## Main definitions

* `SingleShotCSS.Scale`.

## Main statements

* `SingleShotCSS.eventually_mul_log_pow_le`: `C (⌊log₂ W⌋ + 1) ^ e ≤ δ W` eventually.
* `SingleShotCSS.Scale.mono`, `SingleShotCSS.Scale.half`: changing the constants and `ε`.
* `SingleShotCSS.Scale.le_count`, `SingleShotCSS.Scale.le_scale`: the two bounds in use.
* `SingleShotCSS.Scale.eventually_self`, `SingleShotCSS.exists_threshold_of_scale`: the case
  `V = W`.
* `SingleShotCSS.Scale.self_of_le`: the case `V = W` above an explicit threshold.
* `SingleShotCSS.Scale.of_ceil`: the case `V = W ⌈1 / ε⌉`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 7, lines 597–602 and
eqs. (nirange), (choosei).
-/

open Filter

namespace SingleShotCSS

/-- For every constant `C`, exponent `e` and `δ > 0`, eventually `C (⌊log₂ W⌋ + 1) ^ e ≤ δ W`
(the polylogarithmic factor of Gottesman, arXiv:1310.2984, Section 7, eq. (34), is `o(W)`). -/
theorem eventually_mul_log_pow_le (C e : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, (C : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ e ≤ δ * W := by
  have hC : (0 : ℝ) < C + 1 := by positivity
  set a := δ / (C + 1) with ha
  have ha0 : 0 < a := div_pos hδ hC
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)).eventually
      (Iio_mem_nhds (half_pos ha0)))
  filter_upwards [eventually_ge_atTop (2 ^ L₀)] with W hW
  have hW0 : W ≠ 0 := by have := Nat.one_le_two_pow (n := L₀); omega
  have hLL₀ : L₀ ≤ Nat.log 2 W := Nat.le_log_of_pow_le (by norm_num) hW
  have h2L : (2 : ℝ) ^ Nat.log 2 W ≤ W := by exact_mod_cast Nat.pow_log_le_self 2 hW0
  have h : ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e / 2 ^ (Nat.log 2 W + 1) < a / 2 :=
    hL₀ (Nat.log 2 W + 1) (by omega)
  push_cast at h
  rw [div_lt_iff₀ (by positivity), pow_succ] at h
  have hlog : ((Nat.log 2 W : ℝ) + 1) ^ e ≤ a * W := by
    calc ((Nat.log 2 W : ℝ) + 1) ^ e ≤ a / 2 * (2 ^ Nat.log 2 W * 2) := h.le
      _ = a * 2 ^ Nat.log 2 W := by ring
      _ ≤ a * W := by gcongr
  have hCa : (C : ℝ) * a ≤ δ := by
    rw [ha, mul_div_assoc', div_le_iff₀ hC]
    nlinarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hW' : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  calc (C : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ e ≤ C * (a * W) := by gcongr
    _ = (C * a) * W := by ring
    _ ≤ δ * W := by gcongr

/-- **A scale `V` and a count `W` of the constant-overhead statements** (Gottesman,
arXiv:1310.2984, Section 7, lines 597–602 and eq. (choosei)): the count is at most the scale and
at least `c (⌊log₂ V⌋ + 1) ^ e`, and the scale is at least `c (⌊log₂ V⌋ + 1) ^ e / ε`. The
logarithmic and polynomial quantities of a statement (block index, tower level, number of rounds)
are taken in `V`, the logical qubits and the space in `W`. -/
structure Scale (c e : ℕ) (ε : ℝ) (V W : ℕ) : Prop where
  /-- The count is at most the scale. -/
  le : W ≤ V
  /-- The count beats the polylogarithm of the scale. -/
  count : c * (Nat.log 2 V + 1) ^ e ≤ W
  /-- The scale beats the polylogarithm divided by `ε`. -/
  scale : ((c * (Nat.log 2 V + 1) ^ e : ℕ) : ℝ) ≤ ε * V

namespace Scale

variable {c e c' e' V W : ℕ} {ε ε' : ℝ}

/-- `Scale` is monotone: smaller constants and a larger `ε`. -/
theorem mono (h : Scale c e ε V W) (hc : c' ≤ c) (he : e' ≤ e) (hε : ε ≤ ε') :
    Scale c' e' ε' V W := by
  have hX : c' * (Nat.log 2 V + 1) ^ e' ≤ c * (Nat.log 2 V + 1) ^ e :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  refine ⟨h.le, hX.trans h.count, (Nat.cast_le.2 hX).trans (h.scale.trans ?_)⟩
  exact mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg V)

/-- Halving `ε` costs a factor `2` in the constant. -/
theorem half (h : Scale (2 * c) e ε V W) : Scale c e (ε / 2) V W := by
  have hX : c * (Nat.log 2 V + 1) ^ e ≤ 2 * c * (Nat.log 2 V + 1) ^ e :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ two_pos)
  refine ⟨h.le, hX.trans h.count, ?_⟩
  have h1 := h.scale
  rw [mul_assoc, Nat.cast_mul] at h1
  push_cast at h1 ⊢
  linarith

/-- The core comparison: `C x ^ a ≤ δ c' x ^ e ≤ δ c x ^ e` for `x = ⌊log₂ V⌋ + 1 ≥ 1`. -/
theorem mul_pow_le {C δ : ℝ} {a : ℕ} (ha : a ≤ e) (hδ : 0 ≤ δ) (hc : c' ≤ c)
    (hC : C ≤ δ * c') :
    C * ((Nat.log 2 V : ℝ) + 1) ^ a ≤ δ * ((c * (Nat.log 2 V + 1) ^ e : ℕ) : ℝ) := by
  have hx : (1 : ℝ) ≤ (Nat.log 2 V : ℝ) + 1 := by
    linarith [(Nat.cast_nonneg (Nat.log 2 V) : (0 : ℝ) ≤ Nat.log 2 V)]
  have hxa : ((Nat.log 2 V : ℝ) + 1) ^ a ≤ ((Nat.log 2 V : ℝ) + 1) ^ e := pow_le_pow_right₀ hx ha
  have hxa0 : (0 : ℝ) ≤ ((Nat.log 2 V : ℝ) + 1) ^ a := by positivity
  have hcc : δ * (c' : ℝ) ≤ δ * c := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hc) hδ
  calc C * ((Nat.log 2 V : ℝ) + 1) ^ a ≤ δ * c * ((Nat.log 2 V : ℝ) + 1) ^ a :=
        mul_le_mul_of_nonneg_right (hC.trans hcc) hxa0
    _ ≤ δ * c * ((Nat.log 2 V : ℝ) + 1) ^ e :=
        mul_le_mul_of_nonneg_left hxa (mul_nonneg hδ (Nat.cast_nonneg c))
    _ = δ * ((c * (Nat.log 2 V + 1) ^ e : ℕ) : ℝ) := by push_cast; ring

/-- **The count bound in use**: `C (⌊log₂ V⌋ + 1) ^ a ≤ δ W` whenever `a ≤ e`, `δ ≥ 0` and
`C ≤ δ c'` with `c' ≤ c`. -/
theorem le_count (h : Scale c e ε V W) {C δ : ℝ} {a : ℕ} (ha : a ≤ e) (hδ : 0 ≤ δ)
    (hc : c' ≤ c) (hC : C ≤ δ * c') : C * ((Nat.log 2 V : ℝ) + 1) ^ a ≤ δ * W :=
  (mul_pow_le ha hδ hc hC).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h.count) hδ)

/-- **The scale bound in use**: `C (⌊log₂ V⌋ + 1) ^ a ≤ δ ε V` whenever `a ≤ e`, `δ ≥ 0` and
`C ≤ δ c'` with `c' ≤ c`. -/
theorem le_scale (h : Scale c e ε V W) {C δ : ℝ} {a : ℕ} (ha : a ≤ e) (hδ : 0 ≤ δ)
    (hc : c' ≤ c) (hC : C ≤ δ * c') : C * ((Nat.log 2 V : ℝ) + 1) ^ a ≤ δ * (ε * V) :=
  (mul_pow_le ha hδ hc hC).trans (mul_le_mul_of_nonneg_left h.scale hδ)

/-- A positive constant makes the count positive. -/
theorem one_le (h : Scale c e ε V W) (hc : 0 < c) : 1 ≤ W :=
  le_trans (Nat.mul_le_mul hc (Nat.one_le_pow _ _ (Nat.succ_pos _))) h.count

/-- **The case `V = W`**: for `ε > 0`, every large `W` is its own scale. -/
theorem eventually_self (c e : ℕ) (hε : 0 < ε) : ∀ᶠ W : ℕ in atTop, Scale c e ε W W := by
  filter_upwards [eventually_mul_log_pow_le c e one_pos, eventually_mul_log_pow_le c e hε]
    with W h1 h2
  refine ⟨le_rfl, ?_, by push_cast; exact h2⟩
  have : ((c * (Nat.log 2 W + 1) ^ e : ℕ) : ℝ) ≤ W := by push_cast; linarith
  exact_mod_cast this

/-- **The case `V = W` with an explicit threshold** (Gottesman, arXiv:1310.2984, §7, eq.
(zerothk0), lines 597–602): a count `W` with `c (⌊log₂ W⌋ + 1) ^ e ≤ W` and
`c (⌊log₂ W⌋ + 1) ^ e ≤ ε W` is its own scale. -/
theorem self_of_le (h₁ : c * (Nat.log 2 W + 1) ^ e ≤ W)
    (h₂ : ((c * (Nat.log 2 W + 1) ^ e : ℕ) : ℝ) ≤ ε * W) : Scale c e ε W W :=
  ⟨le_rfl, h₁, h₂⟩

/-- **The source's case `V = W ⌈1 / ε⌉`** (Gottesman, arXiv:1310.2984, Section 7, eqs. (nirange)
and (choosei)): for `ε > 0`, a count `W` with `c (⌊log₂ (W ⌈1 / ε⌉)⌋ + 1) ^ e ≤ W` has the scale
`W ⌈1 / ε⌉`. The threshold size is explicit and polylogarithmic in `1 / ε`. -/
theorem of_ceil (hε : 0 < ε) (h : c * (Nat.log 2 (W * ⌈1 / ε⌉₊) + 1) ^ e ≤ W) :
    Scale c e ε (W * ⌈1 / ε⌉₊) W := by
  have hn : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.2 (one_div_pos.2 hε)
  have hεn : 1 ≤ ε * ⌈1 / ε⌉₊ := by
    have h1 : 1 / ε ≤ ⌈1 / ε⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1
    linarith
  refine ⟨Nat.le_mul_of_pos_right _ hn, h, ?_⟩
  have h2 : ((c * (Nat.log 2 (W * ⌈1 / ε⌉₊) + 1) ^ e : ℕ) : ℝ) ≤ W := by exact_mod_cast h
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  calc ((c * (Nat.log 2 (W * ⌈1 / ε⌉₊) + 1) ^ e : ℕ) : ℝ) ≤ W * 1 := by rw [mul_one]; exact h2
    _ ≤ W * (ε * ⌈1 / ε⌉₊) := mul_le_mul_of_nonneg_left hεn hW
    _ = ε * ((W * ⌈1 / ε⌉₊ : ℕ) : ℝ) := by push_cast; ring

end Scale

/-- **From the scale form to a threshold**: a statement that holds for every `ε > 0` and every
scale `V` of a count `W` (`Scale c e ε V W`) holds, for every `ε > 0`, at `V = W` for every
large `W` (`Scale.eventually_self`). -/
theorem exists_threshold_of_scale {c e : ℕ} {P : ℝ → ℕ → ℕ → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c e ε V W → P ε V W) :
    ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, P ε W W := fun ε hε => by
  obtain ⟨W₀, hW₀⟩ := eventually_atTop.1 (Scale.eventually_self c e hε)
  exact ⟨W₀, fun W hW => h ε hε W W (hW₀ W hW)⟩

/-- `C ≤ δ ⌈C / δ⌉` for `δ > 0`: the natural constant that pays for a real one. -/
theorem le_mul_ceil_div (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : C ≤ δ * ⌈C / δ⌉₊ := by
  have h := Nat.le_ceil (C / δ)
  rw [div_le_iff₀ hδ] at h
  linarith

end SingleShotCSS
