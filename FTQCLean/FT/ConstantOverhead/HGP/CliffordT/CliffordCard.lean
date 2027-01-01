/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordCompile

/-!
# From the tower parameter `W` to the number `k` of logical qubits

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that for every `η > 1` a
sequential circuit on `k` logical qubits has a fault-tolerant simulation on at most `η k / R`
physical qubits whose output law is within `ε` of the output law of the circuit. The end theorems
for logical Clifford circuits are indexed by a parameter `W` with `W ≤ B k_m` logical qubits in
the `B` blocks. This file holds the two steps that restate them in terms of the number `k` of
logical qubits of the register on which the logical circuit acts: the choice of `W` for a given
`k`, and the move of the guarantees from `W` to `k`.

For every large enough `k`, the parameter `W = ⌊2 η / (1 + η) · k⌋`, with the blocks of the end
theorem at `(1 + η) / 2`, gives `B` blocks holding at most `η k / R` physical qubits whose `2 Np`
data blocks, `Np = ⌊(B - 2) / 2⌋`, hold at least `k` logical qubits: the margin `W - k`, a fixed
fraction of `k`, absorbs the three blocks not used as data blocks, whose size is at most
`K₀ (⌊log₂ W⌋ + 1) ^ 2`. The restated end theorems are in
`FTQCLean/FT/ConstantOverhead/HGP/AdaptiveCard.lean`.

## Main statements

* `SingleShotCSS.CSSProtocol.Guarantee.mono`, `SingleShotCSS.CSSProtocol.Guarantee.mono_log`:
  the guarantees of a protocol are monotone in their bounds, and bounds polylogarithmic in `W`
  give bounds polylogarithmic in `k` when `W ≤ 2 k`.
* `SingleShotCSS.exists_register_of_blocks`: the choice of `W` for a given `k`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1, lines 139–154.
-/

open Finset Matrix Filter

namespace SingleShotCSS

namespace CSSProtocol

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2} {B Nt Ni : ℕ} {Pr : CSSProtocol H B Nt Ni}

/-- The guarantees are monotone in the space bound `space` and in the constants `C`, `C'` of the
horizon and of the number of counted locations. -/
theorem Guarantee.mono {space space' : ℝ} {C C₁ : ℕ} {C' C₁' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (h : Pr.Guarantee space C C' sc K' pT ε) (hs : space ≤ space') (hC : C ≤ C₁)
    (hC' : C' ≤ C₁') : Pr.Guarantee space' C₁ C₁' sc K' pT ε where
  width_le D' := (h.width_le D').trans hs
  serves := h.serves
  death_le := h.death_le
  horizon_le := h.horizon_le.trans (Nat.mul_le_mul_left _ hC)
  card_loc_le := h.card_loc_le.trans (mul_le_mul_of_nonneg_left hC' (by positivity))
  failBound := h.failBound
  towerBound := h.towerBound
  space_le := h.space_le.trans hs
  tower_end := h.tower_end

/-- Guarantees with bounds `C (⌊log₂ W⌋ + 1) ^ e` on the horizon constant and
`C' W (⌊log₂ W⌋ + 1) ^ e` on the location constant give the same guarantees in `k` with the
constants `2 ^ e C` and `2 ^ (e + 1) C'`, when `0 < W ≤ 2 k` and `⌊log₂ W⌋ ≤ ⌊log₂ k⌋ + 1`. -/
theorem Guarantee.mono_log {space space' : ℝ} {C W k e : ℕ} {C' : ℝ} {sc K' : ℕ} {pT ε : ℝ}
    (h : Pr.Guarantee space (C * (Nat.log 2 W + 1) ^ e)
      (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e) sc K' pT ε)
    (hs : space ≤ space') (hW0 : 0 < W) (hW : W ≤ 2 * k)
    (hlog : Nat.log 2 W ≤ Nat.log 2 k + 1) :
    Pr.Guarantee space' (C * 2 ^ e * (Nat.log 2 k + 1) ^ e)
      (C' * 2 ^ (e + 1) * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ e) sc K' pT ε := by
  have hL : Nat.log 2 W + 1 ≤ 2 * (Nat.log 2 k + 1) := by omega
  refine h.mono hs ?_ ?_
  · calc C * (Nat.log 2 W + 1) ^ e ≤ C * (2 * (Nat.log 2 k + 1)) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL e)
      _ = C * 2 ^ e * (Nat.log 2 k + 1) ^ e := by rw [mul_pow]; ring
  · have hpos : (0 : ℝ) < W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e := by
      have : (0 : ℝ) < W := by exact_mod_cast hW0
      positivity
    have h0 : (0 : ℝ) ≤ (Ni + Nt + 1) * (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e) :=
      (Nat.cast_nonneg _).trans h.card_loc_le
    have hC' : 0 ≤ C' := by
      refine nonneg_of_mul_nonneg_left ?_ hpos
      rw [← mul_assoc]
      exact nonneg_of_mul_nonneg_right h0 (by positivity)
    have hW' : (W : ℝ) ≤ 2 * k := by exact_mod_cast hW
    have hL' : ((Nat.log 2 W + 1 : ℕ) : ℝ) ≤ 2 * ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
      exact_mod_cast hL
    calc C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e
        ≤ C' * (2 * k) * (2 * ((Nat.log 2 k + 1 : ℕ) : ℝ)) ^ e :=
          mul_le_mul (mul_le_mul_of_nonneg_left hW' hC')
            (pow_le_pow_left₀ (by positivity) hL' e) (by positivity)
            (mul_nonneg hC' (by positivity))
      _ = C' * 2 ^ (e + 1) * k * ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ e := by ring

end CSSProtocol

/-- **The choice of `W` for a register of `k` logical qubits.** Let `η > 1` and `R > 0`, and let
every `W ≥ W₀` be served by an index `m` and a number `B ≥ 4` of blocks with `W ≤ B n_m`,
`B N_m ≤ (1 + η) / 2 · W / R`, `n_m ≤ N_m ≤ K₀ (⌊log₂ W⌋ + 1) ^ 2` and a property `Φ W m B`.
Then for every large enough `k` the parameter `W = ⌊2 η / (1 + η) · k⌋` and its `m`, `B` satisfy
`0 < k ≤ W ≤ 2 k`, `⌊log₂ W⌋ ≤ ⌊log₂ k⌋ + 1`, `(1 + η) / 2 · W / R ≤ η k / R`,
`B N_m ≤ η k / R` and `k ≤ 2 ⌊(B - 2) / 2⌋ n_m`: the `2 ⌊(B - 2) / 2⌋ ≥ B - 3` data blocks, with
`n_m` each, hold at least `k`. -/
theorem exists_register_of_blocks {η R : ℝ} (hη : 1 < η) (hR : 0 < R) {n N : ℕ → ℕ}
    (hnN : ∀ m, n m ≤ N m) {K₀ W₀ : ℕ} {Φ : ℕ → ℕ → ℕ → Prop}
    (h : ∀ W ≥ W₀, ∃ m B : ℕ, W ≤ B * n m ∧ ((B * N m : ℕ) : ℝ) ≤ (1 + η) / 2 / R * W ∧
      N m ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧ Φ W m B) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ W m B : ℕ, 0 < k ∧ k ≤ W ∧ W ≤ 2 * k ∧
      Nat.log 2 W ≤ Nat.log 2 k + 1 ∧ (1 + η) / 2 / R * W ≤ η / R * k ∧
      k ≤ 2 * ((B - 2) / 2) * n m ∧ ((B * N m : ℕ) : ℝ) ≤ η / R * k ∧ 4 ≤ B ∧ Φ W m B := by
  set c : ℝ := η / ((1 + η) / 2) with hc
  have hη₁ : 0 < (1 + η) / 2 := by linarith
  have hc1 : 1 < c := by rw [hc, lt_div_iff₀ hη₁]; linarith
  have hc2 : c < 2 := by rw [hc, div_lt_iff₀ hη₁]; linarith
  have hcη : (1 + η) / 2 * c = η := by rw [hc]; field_simp
  obtain ⟨W₁, hW₁⟩ := eventually_atTop.1
    (eventually_mul_log_sq_le (3 * K₀) (δ := (c - 1) / 4) (by linarith))
  refine ⟨max (max W₀ W₁) (⌈2 / (c - 1)⌉₊ + 1), fun k hk => ?_⟩
  have hkW₀ : W₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkW₁ : W₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hkc : ⌈2 / (c - 1)⌉₊ + 1 ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hck : 2 ≤ (c - 1) * k := by
    have h1 : 2 / (c - 1) ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hkc)
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  set W := ⌊c * k⌋₊ with hWdef
  have hkW : k ≤ W := Nat.le_floor (by nlinarith)
  have hWle : (W : ℝ) ≤ c * k := Nat.floor_le (by positivity)
  have hWgt : c * k < W + 1 := Nat.lt_floor_add_one _
  have hW2r : (W : ℝ) ≤ 2 * k := hWle.trans (by nlinarith)
  have hW2 : W ≤ 2 * k := by exact_mod_cast hW2r
  have hlog : Nat.log 2 W ≤ Nat.log 2 k + 1 := by
    rw [← Nat.log_mul_base (by norm_num) hk0.ne', mul_comm]
    exact Nat.log_mono_right hW2
  have hsp : (1 + η) / 2 / R * W ≤ η / R * k := by
    rw [show (1 + η) / 2 / R * W = (1 + η) / 2 * W / R by ring,
      show η / R * k = η * k / R by ring]
    refine div_le_div_of_nonneg_right ?_ hR.le
    calc (1 + η) / 2 * W ≤ (1 + η) / 2 * (c * k) := mul_le_mul_of_nonneg_left hWle hη₁.le
      _ = η * k := by rw [← mul_assoc, hcη]
  obtain ⟨m, B, hBn, hBN, hN, hB4, hΦ⟩ := h W (hkW₀.trans hkW)
  refine ⟨W, m, B, hk0, hkW, hW2, hlog, hsp, ?_, hBN.trans hsp, hB4, hΦ⟩
  have hk3 : k + 3 * N m ≤ W := by
    have e1 := hW₁ W (hkW₁.trans hkW)
    have hNr : (N m : ℝ) ≤ K₀ * ((Nat.log 2 W : ℝ) + 1) ^ 2 := by exact_mod_cast hN
    have e2 : (c - 1) / 4 * W ≤ (c - 1) / 4 * (2 * k) :=
      mul_le_mul_of_nonneg_left hW2r (by linarith)
    push_cast at e1
    have : (k : ℝ) + 3 * N m ≤ W := by nlinarith
    exact_mod_cast this
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 4 := ⟨B - 4, by omega⟩
  have h1 : (b + 1) * n m ≤ 2 * ((b + 4 - 2) / 2) * n m := Nat.mul_le_mul_right _ (by omega)
  have h2 : (b + 4) * n m = (b + 1) * n m + 3 * n m := by ring
  have h3 := hnN m
  omega

end SingleShotCSS
