/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Computation
import FTQCLean.FT.Surface.Universal.GateSet
import FTQCLean.Codes.Quantum.Distillation

/-!
# The recursion of a magic-state factory

A factory of level `0` delivers an injected magic state, which is bad with weight `ε₀`. A factory
of level `k + 1` has `K` candidate rounds of distillation, each on `n` states of level `k`, and
delivers the output of the first accepted round (Gottesman, §17.3.4, Protocol 17.7, and §13.5,
Protocols 13.2 to 13.4). A round is bad if one of its own gadgets fails, with weight `δ`, or if
`t` of its inputs are bad, in disjoint sets of locations (`Witnessed.atLeast`); no round is
accepted only if all `K` rounds see a failure or a bad input (`Witnessed.biInter`). The witnesses
of the levels therefore obey the recursion `factoryBound`,

`u₀ = ε₀`, `u_{k+1} = K (δ + n.choose t · u_k^t) + (δ + n u_k)^K`.

`FTQCLean.FT.Surface.Universal.Distillation.Factory` builds the factory from noisy gadgets on
patches and proves its witnesses; `FTQCLean.FT.Surface.Universal.HadThreshold` proves the threshold
theorem.

* `factoryBound`, `factoryBound_nonneg`: the recursion.
* `exists_pow_le_of_log`, `exists_three_pow`: the number of levels is logarithmic in the
  logarithm of the target error.
* `uniformBound_eq`: the uniform weight of a gadget at distance `d` is `c' d³ (2 e Δ √p)^d`.
* `factory_overhead`: `45^r ≤ (3^r)^{log₃ 45}`, so the number of states consumed by a factory
  is polylogarithmic in the inverse target error.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.5 ("Threshold with Surface Codes"), §17.3.4 (Protocol 17.7), §13.5 (Protocols 13.2 to 13.4)
and Theorem 10.4.
-/

open Finset Distillation

namespace SurfaceComputation

/-! ### Slot bounds and factories -/

/-- A magic-state slot with output `out` has *slot bound* `b` in the region `R` if both its
bad-output event and its not-good (bad or rejected) event are witnessed in `R` with weight `b`. -/
def SlotBound {Loc : Type*} [DecidableEq Loc] {Ω : Type*} (path : Ω → Finset Loc) (ρ : Loc → ℝ)
    (R : Finset Loc) (out : Ω → Outcome) (b : ℝ) : Prop :=
  Witnessed path ρ R (fun ω => out ω = .bad) b ∧ Witnessed path ρ R (fun ω => out ω ≠ .good) b

/-- The factory recursion `u₀ = ε₀`, `u_{k+1} = K (δ + n.choose t · u_k^t) + (δ + n u_k)^K`. -/
noncomputable def factoryBound (n t K : ℕ) (ε₀ δ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | k + 1 => K * (δ + n.choose t * factoryBound n t K ε₀ δ k ^ t) +
      (δ + n * factoryBound n t K ε₀ δ k) ^ K

theorem factoryBound_nonneg {n t K : ℕ} {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ) :
    ∀ k, 0 ≤ factoryBound n t K ε₀ δ k
  | 0 => hε
  | k + 1 => by
    have := factoryBound_nonneg (n := n) (t := t) (K := K) hε hδ k
    simp only [factoryBound]
    positivity

/-- `(a + b)³ ≤ 4 (a³ + b³)` for `a, b ≥ 0`. -/
theorem add_pow_three_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem three_pow_half_succ (k : ℕ) : (3 ^ (k + 1) - 1) / 2 = 3 * ((3 ^ k - 1) / 2) + 1 := by
  obtain ⟨j, hj⟩ : Odd (3 ^ k) := Odd.pow (by decide)
  rw [pow_succ, hj]
  omega

/-- **Closed form of the factory bound** for `QRM15` (`n = 15`, `t = 3`) with `K = 3` candidates:
with `A = 14865` and `D = 3 δ + 4 δ³`, if `32 A D² ≤ 1` then
`u_k ≤ ε₀ (4 A ε₀²)^((3^k - 1) / 2) + 2 D`. -/
theorem factoryBound_le {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ)
    (hD : 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1) :
    ∀ k, factoryBound 15 3 3 ε₀ δ k ≤
      ε₀ * (4 * 14865 * ε₀ ^ 2) ^ ((3 ^ k - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3)
  | 0 => by
    simp only [factoryBound, pow_zero, Nat.sub_self, Nat.zero_div, mul_one]
    have : 0 ≤ 3 * δ + 4 * δ ^ 3 := by positivity
    linarith
  | k + 1 => by
    set D := 3 * δ + 4 * δ ^ 3 with hDdef
    set u := factoryBound 15 3 3 ε₀ δ k with hu
    set x := ε₀ * (4 * 14865 * ε₀ ^ 2) ^ ((3 ^ k - 1) / 2) with hx
    have hD0 : 0 ≤ D := by positivity
    have hu0 : 0 ≤ u := factoryBound_nonneg hε hδ k
    have hx0 : 0 ≤ x := by positivity
    have ih : u ≤ x + 2 * D := factoryBound_le hε hδ hD k
    have hstep : factoryBound 15 3 3 ε₀ δ (k + 1) ≤ D + 14865 * u ^ 3 := by
      simp only [factoryBound]
      rw [← hu]
      have h1 := add_pow_three_le hδ (by positivity : (0 : ℝ) ≤ 15 * u)
      have hc : ((15 : ℕ).choose 3 : ℝ) = 455 := by norm_num [Nat.choose]
      push_cast at h1 ⊢
      rw [hc]
      nlinarith
    have hcube : u ^ 3 ≤ 4 * (x ^ 3 + (2 * D) ^ 3) :=
      (pow_le_pow_left₀ hu0 ih 3).trans (add_pow_three_le hx0 (by positivity))
    have hsmall : 32 * 14865 * D ^ 3 ≤ D := by
      have := mul_le_mul_of_nonneg_right hD hD0
      nlinarith
    have hx3 : 4 * 14865 * x ^ 3 =
        ε₀ * (4 * 14865 * ε₀ ^ 2) ^ ((3 ^ (k + 1) - 1) / 2) := by
      rw [three_pow_half_succ, pow_succ (4 * 14865 * ε₀ ^ 2) (3 * ((3 ^ k - 1) / 2)), pow_mul',
        hx]
      ring
    rw [← hx3]
    nlinarith

/-! ### Choosing `d` and `r` -/

/-- For `0 < q < 1` and `x > 0` there is `j ≤ max 0 (log x / log q) + 1` with `q^j ≤ x`. -/
theorem exists_pow_le_of_log {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    ∃ j : ℕ, q ^ j ≤ x ∧ (j : ℝ) ≤ max 0 (Real.log x / Real.log q) + 1 := by
  set y := Real.log x / Real.log q with hy
  have hlq : Real.log q < 0 := Real.log_neg hq0 hq1
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · have hyc : y ≤ ⌈y⌉₊ := Nat.le_ceil y
    have hyq : y * Real.log q = Real.log x := by rw [hy, div_mul_cancel₀ _ hlq.ne]
    have hle : (⌈y⌉₊ : ℝ) * Real.log q ≤ Real.log x := by
      have := mul_le_mul_of_nonpos_right hyc hlq.le
      linarith
    calc q ^ ⌈y⌉₊ = Real.exp (⌈y⌉₊ * Real.log q) := by
          rw [Real.exp_natCast_mul, Real.exp_log hq0]
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hle
      _ = x := Real.exp_log hx
  · rcases le_or_gt y 0 with h0 | h0
    · rw [Nat.ceil_eq_zero.mpr h0]
      have := le_max_left 0 y
      push_cast
      linarith
    · exact (Nat.ceil_lt_add_one h0.le).le.trans (by gcongr; exact le_max_right _ _)

/-- Every `j` lies in a window `2 j + 1 ≤ 3^r ≤ 3 (2 j + 1)`. -/
theorem exists_three_pow (j : ℕ) : ∃ r : ℕ, 2 * j + 1 ≤ 3 ^ r ∧ 3 ^ r ≤ 3 * (2 * j + 1) := by
  refine ⟨Nat.log 3 (2 * j + 1) + 1, (Nat.lt_pow_succ_log_self (by norm_num) _).le, ?_⟩
  rw [pow_succ]
  have := Nat.pow_log_le_self 3 (show 2 * j + 1 ≠ 0 by omega)
  omega

/-- The uniform gadget bound is `c' d³ ρ^d` with `ρ = 2 e Δ √p`. -/
theorem uniformBound_eq (c : ℝ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {p : ℝ} (d : ℕ)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    uniformBound c Δ p d = c / (Real.exp 1 * Δ * (1 - 2 * Real.exp 1 * Δ * Real.sqrt p)) *
      (d : ℝ) ^ 3 * (2 * Real.exp 1 * Δ * Real.sqrt p) ^ d := by
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have h1 : 0 < 1 - 2 * Real.exp 1 * Δ * Real.sqrt p := by linarith
  unfold uniformBound
  field_simp

/-- **Polylogarithmic overhead.** A level-`r` slot with three candidates per slot consumes
`(3 · 15)^r = 45^r` injected states and fewer than `45^r` rounds; if `3^r ≤ Y` then
`45^r ≤ Y^{log₃ 45}`. With `3^r ≤ a log (N / ε) + b` and gadgets of `c d³` locations,
`d ≤ a log (N / ε) + b`, the total number of locations is `N` times a polynomial in
`log (N / ε)`. -/
theorem factory_overhead (r : ℕ) {Y : ℝ} (hY : (3 : ℝ) ^ r ≤ Y) :
    (45 : ℝ) ^ r ≤ Y ^ (Real.log 45 / Real.log 3) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h45 : (45 : ℝ) ^ r = ((3 : ℝ) ^ r) ^ (Real.log 45 / Real.log 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  rw [h45]
  exact Real.rpow_le_rpow (by positivity) hY (div_nonneg (Real.log_nonneg (by norm_num)) hl3.le)

end SurfaceComputation
