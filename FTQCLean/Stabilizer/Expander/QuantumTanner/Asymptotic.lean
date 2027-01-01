/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.LTC

/-!
# Quantum Tanner codes: an explicit parameter regime with linear distance

The distance theorem `QuantumTanner.distGE_code` is stated under numeric inequalities on the
local parameters. This file shows that those inequalities hold together, in the regime of
Leverrier–Zémor. The generator sets have size `Δ` with `s⁸ ≤ Δ ≤ 2 s⁸`, the expansion constant
is Ramanujan-like (`λ² ≤ 4 Δ`), and the local codes have relative distance `1/D` (`Δ ≤ D d`).
The window for `Δ` contains the degrees `q + 1` of the Ramanujan graphs of Lubotzky–Phillips–
Sarnak and Morgenstern; `Δ = s⁸` itself is never such a degree
(`Nat.pow_eight_ne_succ_of_isPrimePow`). The dual tensor
codes are `w`-robust with `w = s¹⁰ = Δ^{5/4}`. They stay `w'`-robust with `w' = s¹¹` after
puncturing `d₁ = s⁷ = Δ^{7/8}` coordinates.

For `s ≥ 2¹⁵ D³` every inequality holds with `W = s¹⁰ |G| / (4 D Δ)`. This gives distance `Θ(|G|)`,
which is linear in the block length `n = Δ² |G|` for fixed `s` and `D`.

## Main results

* `QuantumTanner.distGE_of_regime`: the explicit regime implies `DistGE (W + 1)` whenever
  `4 D Δ W ≤ s¹⁰ |G|`.
* `QuantumTanner.distGE_linear`: the same with `W = s¹⁰ |G| / (4 D Δ)`.
* `QuantumTanner.ltc_soundness_of_regime`: in the same regime, the tester of the classical
  Tanner code is sound.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Theorem 1.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

/-! ### The numeric inequalities -/

section Numeric

variable {s D d Δ : ℕ}

/-- The arithmetic consequences of `s ≥ 2¹⁵ D³`, `s⁸ ≤ Δ` and `Δ ≤ D d` used below. -/
theorem regime_facts (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s) (hΔ : s ^ 8 ≤ Δ) (hd : Δ ≤ D * d) :
    32768 * D ≤ s ∧ 2 * s ^ 7 ≤ d ∧ D * s ^ 2 < d ∧ Δ ≤ 2 * D * (d - D * s ^ 2) := by
  have hD3 : D ≤ D ^ 3 := Nat.le_self_pow (by norm_num) D
  have h1 : 32768 * D ≤ s := le_trans (by omega) hs
  have hs1 : 1 ≤ s := by omega
  -- `2 D s⁷ ≤ s⁸`
  have h2 : 2 * D * s ^ 7 ≤ s ^ 8 := by
    calc 2 * D * s ^ 7 ≤ s * s ^ 7 := Nat.mul_le_mul_right _ (by omega)
      _ = s ^ 8 := by ring
  have hd7 : 2 * s ^ 7 ≤ d := by
    have : D * (2 * s ^ 7) ≤ D * d := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- `2 D² s² ≤ s⁸`
  have h3 : 2 * (D * (D * s ^ 2)) ≤ s ^ 8 := by
    have hDs : 2 * D * D ≤ s * s := by nlinarith
    calc 2 * (D * (D * s ^ 2)) = (2 * D * D) * s ^ 2 := by ring
      _ ≤ (s * s) * s ^ 2 := Nat.mul_le_mul_right _ hDs
      _ = s ^ 4 := by ring
      _ ≤ s ^ 8 := Nat.pow_le_pow_right hs1 (by norm_num)
  have hs8 : 0 < s ^ 8 := by positivity
  have hκ : D * s ^ 2 < d := by
    have : D * (D * s ^ 2) < D * d := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  refine ⟨h1, hd7, hκ, ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = D * s ^ 2 + e := ⟨d - D * s ^ 2, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have : D * (D * s ^ 2 + e) = D * (D * s ^ 2) + D * e := by ring
  rw [this] at hd
  have : 2 * D * e = 2 * (D * e) := by ring
  omega

end Numeric

/-! ### The regime -/

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

omit [Group G] [DecidableEq G] in
/-- The numeric hypotheses `hκ`–`hC5` of `QuantumTanner.distGE_code` hold in the explicit
regime `s⁸ ≤ Δ ≤ 2 s⁸`, `|A|, |B| ≤ Δ`, `λ² ≤ 4 Δ`, `Δ ≤ D d`, `w = s¹⁰`, `κ = D s²`,
`d₁ = s⁷`, `d' = d - s⁷`, `w' = s¹¹`, `m₀ = 11 D s⁷`, `4 D Δ W ≤ s¹⁰ |G|`, once
`s ≥ 2¹⁵ D³`. -/
theorem regime_hyps {s D d Δ W : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hΔ : s ^ 8 ≤ Δ) (hΔ' : Δ ≤ 2 * s ^ 8) (hd : Δ ≤ D * d) (hΔA : A.card ≤ Δ)
    (hΔB : B.card ≤ Δ) (hlamS : lam ^ 2 ≤ 4 * Δ)
    (hW : 4 * D * Δ * W ≤ s ^ 10 * Fintype.card G) :
    (∀ m, m * d ≤ s ^ 10 → m ≤ D * s ^ 2) ∧ D * s ^ 2 < d ∧ 0 < d - s ^ 7 ∧
      d - s ^ 7 + s ^ 7 ≤ d ∧ 2 * s ^ 11 ≤ (d - s ^ 7) * (d - s ^ 7) ∧
      (A.card + B.card) * (D * s ^ 2) ≤ s ^ 11 ∧
      3 * ((A.card + B.card) * (D * s ^ 2)) + 2 * (s ^ 7 * (A.card + B.card)) <
        11 * D * s ^ 7 * (d - D * s ^ 2) ∧
      0 < s ^ 10 ∧
      4 * Δ * W ≤ (d - D * s ^ 2) * d * Fintype.card G ∧
      4 * Δ ^ 2 * W ≤ s ^ 10 * d * Fintype.card G ∧
      16 * lam ^ 4 ≤ ((s ^ 10 : ℕ) : ℝ) ^ 2 ∧
      64 * ((11 * D * s ^ 7 : ℕ) : ℝ) * lam ^ 2 ≤ ((d - D * s ^ 2 : ℕ) : ℝ) ^ 2 ∧
      2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * ((s ^ 10 : ℕ) : ℝ)) <
        ((s ^ 7 : ℕ) + 1) * ((s ^ 10 : ℕ) : ℝ) ^ 2 * ((d - D * s ^ 2 : ℕ) : ℝ) := by
  obtain ⟨h1, hd7, hκd, he⟩ := regime_facts hD hs hΔ hd
  have hs1 : 1 ≤ s := by omega
  have hD0 : 0 < D := hD
  set e := d - D * s ^ 2 with he_def
  have hAB : A.card + B.card ≤ 2 * Δ := by omega
  have hsd : s ^ 8 ≤ D * d := hΔ.trans hd
  -- `λ² ≤ 8 s⁸`
  have hl2 : lam ^ 2 ≤ 8 * (s : ℝ) ^ 8 := by
    have : (Δ : ℝ) ≤ 2 * (s : ℝ) ^ 8 := by exact_mod_cast hΔ'
    linarith
  have hl4 : lam ^ 4 ≤ 64 * (s : ℝ) ^ 16 := by
    have : lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    rw [this]
    calc (lam ^ 2) ^ 2 ≤ (8 * (s : ℝ) ^ 8) ^ 2 := pow_le_pow_left₀ (by positivity) hl2 2
      _ = 64 * (s : ℝ) ^ 16 := by ring
  have hl6 : lam ^ 6 ≤ 512 * (s : ℝ) ^ 24 := by
    have : lam ^ 6 = (lam ^ 2) ^ 3 := by ring
    rw [this]
    calc (lam ^ 2) ^ 3 ≤ (8 * (s : ℝ) ^ 8) ^ 3 := pow_le_pow_left₀ (by positivity) hl2 3
      _ = 512 * (s : ℝ) ^ 24 := by ring
  refine ⟨fun m hm => ?_, hκd, by omega, by omega, ?_, ?_, ?_, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have : m * s ^ 8 ≤ D * s ^ 2 * s ^ 8 := by
      calc m * s ^ 8 ≤ m * (D * d) := Nat.mul_le_mul_left _ hsd
        _ = D * (m * d) := by ring
        _ ≤ D * s ^ 10 := Nat.mul_le_mul_left _ hm
        _ = D * s ^ 2 * s ^ 8 := by ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  · -- `2 w' ≤ d'²`
    have h7 : s ^ 7 ≤ d - s ^ 7 := by omega
    calc 2 * s ^ 11 ≤ s ^ 3 * s ^ 11 := Nat.mul_le_mul_right _ (by
          calc 2 ≤ s := by omega
            _ = s ^ 1 := (pow_one s).symm
            _ ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by norm_num))
      _ = s ^ 7 * s ^ 7 := by ring
      _ ≤ (d - s ^ 7) * (d - s ^ 7) := Nat.mul_le_mul h7 h7
  · -- `(|A| + |B|) κ ≤ w'`
    calc (A.card + B.card) * (D * s ^ 2) ≤ 4 * s ^ 8 * (D * s ^ 2) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 4 * D * s ^ 10 := by ring
      _ ≤ s * s ^ 10 := Nat.mul_le_mul_right _ (by omega)
      _ = s ^ 11 := by ring
  · -- `hdec`
    have hL : 3 * ((A.card + B.card) * (D * s ^ 2)) + 2 * (s ^ 7 * (A.card + B.card)) ≤
        5 * (s ^ 7 * Δ) := by
      have h6 : 6 * D * s ^ 2 ≤ s ^ 7 := by
        calc 6 * D * s ^ 2 ≤ s ^ 5 * s ^ 2 := Nat.mul_le_mul_right _ (by
              calc 6 * D ≤ s := by omega
                _ = s ^ 1 := (pow_one s).symm
                _ ≤ s ^ 5 := Nat.pow_le_pow_right hs1 (by norm_num))
          _ = s ^ 7 := by ring
      have h6' : 6 * D * s ^ 2 * Δ ≤ s ^ 7 * Δ := Nat.mul_le_mul_right _ h6
      calc 3 * ((A.card + B.card) * (D * s ^ 2)) + 2 * (s ^ 7 * (A.card + B.card)) ≤
            3 * (2 * Δ * (D * s ^ 2)) + 2 * (s ^ 7 * (2 * Δ)) := by
            have := Nat.mul_le_mul_right (D * s ^ 2) hAB
            have := Nat.mul_le_mul_left (s ^ 7) hAB
            omega
        _ = 6 * D * s ^ 2 * Δ + 4 * (s ^ 7 * Δ) := by ring
        _ ≤ 5 * (s ^ 7 * Δ) := by omega
    have hR : 11 * (s ^ 7 * Δ) ≤ 2 * (11 * D * s ^ 7 * e) := by
      calc 11 * (s ^ 7 * Δ) ≤ 11 * (s ^ 7 * (2 * D * e)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
        _ = 2 * (11 * D * s ^ 7 * e) := by ring
    have : 0 < s ^ 7 * Δ := Nat.mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hΔ)
    omega
  · -- `hC1`
    have key : 2 * D * D * (4 * Δ * W) ≤ 2 * D * D * (e * d * Fintype.card G) := by
      calc 2 * D * D * (4 * Δ * W) = 2 * D * (4 * D * Δ * W) := by ring
        _ ≤ 2 * D * (s ^ 10 * Fintype.card G) := Nat.mul_le_mul_left _ hW
        _ = (2 * D) * s ^ 10 * Fintype.card G := by ring
        _ ≤ s ^ 6 * s ^ 10 * Fintype.card G := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
            calc 2 * D ≤ s := by omega
              _ = s ^ 1 := (pow_one s).symm
              _ ≤ s ^ 6 := Nat.pow_le_pow_right hs1 (by norm_num)
        _ = s ^ 8 * s ^ 8 * Fintype.card G := by ring
        _ ≤ (2 * D * e) * (D * d) * Fintype.card G :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (hΔ.trans he) hsd)
        _ = 2 * D * D * (e * d * Fintype.card G) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)
  · -- `hC2`
    have key : D * (4 * Δ ^ 2 * W) ≤ D * (s ^ 10 * d * Fintype.card G) := by
      calc D * (4 * Δ ^ 2 * W) = Δ * (4 * D * Δ * W) := by ring
        _ ≤ Δ * (s ^ 10 * Fintype.card G) := Nat.mul_le_mul_left _ hW
        _ ≤ (D * d) * (s ^ 10 * Fintype.card G) := Nat.mul_le_mul_right _ hd
        _ = D * (s ^ 10 * d * Fintype.card G) := by ring
    exact Nat.le_of_mul_le_mul_left key hD0
  -- the real inequalities
  · have hn : 1024 * s ^ 16 ≤ s ^ 20 := by
      calc 1024 * s ^ 16 ≤ s ^ 4 * s ^ 16 := Nat.mul_le_mul_right _ (by
            calc 1024 ≤ 6 ^ 4 := by norm_num
              _ ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4)
        _ = s ^ 20 := by ring
    have hn' : (1024 : ℝ) * (s : ℝ) ^ 16 ≤ (s : ℝ) ^ 20 := by exact_mod_cast hn
    push_cast
    nlinarith
  · have hn : 4 * D ^ 2 * (2816 * D * s ^ 7 * Δ) ≤ 4 * D ^ 2 * (e * e) := by
      calc 4 * D ^ 2 * (2816 * D * s ^ 7 * Δ) = (11264 * D ^ 3) * s ^ 7 * Δ := by ring
        _ ≤ s * s ^ 7 * Δ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = s ^ 8 * Δ := by ring
        _ ≤ Δ * Δ := Nat.mul_le_mul_right _ hΔ
        _ ≤ (2 * D * e) * (2 * D * e) := Nat.mul_le_mul he he
        _ = 4 * D ^ 2 * (e * e) := by ring
    have hn2 : 2816 * D * s ^ 7 * Δ ≤ e * e := Nat.le_of_mul_le_mul_left hn (by positivity)
    have hn2' : (2816 : ℝ) * D * (s : ℝ) ^ 7 * Δ ≤ (e : ℝ) * e := by exact_mod_cast hn2
    have hs0 : (0 : ℝ) ≤ (D : ℝ) * (s : ℝ) ^ 7 := by positivity
    push_cast
    calc 64 * (11 * (D : ℝ) * (s : ℝ) ^ 7) * lam ^ 2 =
          704 * ((D : ℝ) * (s : ℝ) ^ 7) * lam ^ 2 := by ring
      _ ≤ 704 * ((D : ℝ) * (s : ℝ) ^ 7) * (4 * Δ) :=
          mul_le_mul_of_nonneg_left hlamS (by positivity)
      _ = 2816 * D * (s : ℝ) ^ 7 * Δ := by ring
      _ ≤ (e : ℝ) * e := hn2'
      _ = (e : ℝ) ^ 2 := by ring
  · have hn : 2 * D * (4 * Δ * (1040 * s ^ 26)) < 2 * D * ((s ^ 7 + 1) * (s ^ 10) ^ 2 * e) := by
      calc 2 * D * (4 * Δ * (1040 * s ^ 26)) = (8320 * D) * s ^ 26 * Δ := by ring
        _ ≤ s * s ^ 26 * Δ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ < (s ^ 7 + 1) * s ^ 20 * Δ := by
            have : 0 < s ^ 20 * Δ :=
              Nat.mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hΔ)
            calc s * s ^ 26 * Δ = s ^ 7 * (s ^ 20 * Δ) := by ring
              _ < s ^ 7 * (s ^ 20 * Δ) + s ^ 20 * Δ := by omega
              _ = (s ^ 7 + 1) * s ^ 20 * Δ := by ring
        _ ≤ (s ^ 7 + 1) * s ^ 20 * (2 * D * e) := Nat.mul_le_mul_left _ he
        _ = 2 * D * ((s ^ 7 + 1) * (s ^ 10) ^ 2 * e) := by ring
    have hn2 := Nat.lt_of_mul_lt_mul_left hn
    have hn2' : (4 : ℝ) * Δ * (1040 * (s : ℝ) ^ 26) <
        ((s : ℝ) ^ 7 + 1) * ((s : ℝ) ^ 10) ^ 2 * e := by exact_mod_cast hn2
    have hAB' : (A.card : ℝ) + (B.card : ℝ) ≤ 2 * (Δ : ℝ) := by exact_mod_cast hAB
    have hss : (16384 : ℝ) * (s : ℝ) ^ 24 ≤ 16 * (s : ℝ) ^ 26 := by
      have : (1024 : ℝ) ≤ (s : ℝ) ^ 2 := by
        have : (32 : ℝ) ≤ s := by exact_mod_cast (show 32 ≤ s by omega)
        nlinarith
      have h24 : (0 : ℝ) ≤ (s : ℝ) ^ 24 := by positivity
      calc (16384 : ℝ) * (s : ℝ) ^ 24 = 16 * (1024 * (s : ℝ) ^ 24) := by ring
        _ ≤ 16 * ((s : ℝ) ^ 2 * (s : ℝ) ^ 24) := by gcongr
        _ = 16 * (s : ℝ) ^ 26 := by ring
    have hin : 32 * lam ^ 6 + 16 * lam ^ 4 * ((s : ℝ) ^ 10) ≤ 1040 * (s : ℝ) ^ 26 := by
      have h1 : 16 * lam ^ 4 * ((s : ℝ) ^ 10) ≤ 16 * (64 * (s : ℝ) ^ 16) * ((s : ℝ) ^ 10) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e1 : 16 * (64 * (s : ℝ) ^ 16) * ((s : ℝ) ^ 10) = 1024 * (s : ℝ) ^ 26 := by ring
      linarith
    have hpos : (0 : ℝ) ≤ 32 * lam ^ 6 + 16 * lam ^ 4 * ((s : ℝ) ^ 10) := by positivity
    calc 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * ((s ^ 10 : ℕ) : ℝ))
        ≤ 2 * (2 * (Δ : ℝ)) * (1040 * (s : ℝ) ^ 26) := by
          push_cast
          exact mul_le_mul (by linarith) hin hpos (by positivity)
      _ = 4 * Δ * (1040 * (s : ℝ) ^ 26) := by ring
      _ < ((s : ℝ) ^ 7 + 1) * ((s : ℝ) ^ 10) ^ 2 * e := hn2'
      _ = _ := by push_cast; ring

/-- **Quantum Tanner codes have linear distance in an explicit regime.** With `Δ` generators
per side, `s⁸ ≤ Δ ≤ 2 s⁸`, `λ² ≤ 4 Δ`, local codes and their duals of distance at least
`d ≥ Δ / D`, `s¹⁰`-robust dual tensor codes that stay `s¹¹`-robust after puncturing `s⁷`
coordinates, and `s ≥ 2¹⁵ D³`, every `W` with `4 D Δ W ≤ s¹⁰ |G|` is below the distance. -/
theorem distGE_of_regime {s D d Δ W : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hΔ : s ^ 8 ≤ Δ) (hΔ' : Δ ≤ 2 * s ^ 8) (hd : Δ ≤ D * d) (hΔA : A.card ≤ Δ)
    (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam) (hlamS : lam ^ 2 ≤ 4 * Δ)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hdA' : ∀ a ∈ CA.dual, a ≠ 0 → d ≤ hammingNorm a)
    (hdB' : ∀ b ∈ CB.dual, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d (s ^ 10)) (hrob' : IsRobust CA.dual CB.dual d d (s ^ 10))
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
      IsRobust (CA.puncture A') (CB.puncture B') (d - s ^ 7) (d - s ^ 7) (s ^ 11))
    (hpunct' : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
      IsRobust (CA.dual.puncture A') (CB.dual.puncture B') (d - s ^ 7) (d - s ^ 7) (s ^ 11))
    (hW : 4 * D * Δ * W ≤ s ^ 10 * Fintype.card G) :
    (code CA CB).toStabCode.DistGE (W + 1) := by
  obtain ⟨hκ, hκd, hd', hd'd, hw', hκw', hdec, hw0, hC1, hC2, hC3, hC4, hC5⟩ :=
    regime_hyps hD hs hΔ hΔ' hd hΔA hΔB hlamS hW
  exact distGE_code hΔA hΔB hlam hA hB hdA hdB hdA' hdB' hrob hrob' hκ hκd hpunct hpunct' hd'
    hd'd hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5

/-- **Linear distance**: in the regime of `distGE_of_regime`, the distance of the quantum Tanner
code exceeds `s¹⁰ |G| / (4 D Δ)`, a constant fraction of the block length `n = |G| |A| |B|`. -/
theorem distGE_linear {s D d Δ : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hΔ : s ^ 8 ≤ Δ) (hΔ' : Δ ≤ 2 * s ^ 8) (hd : Δ ≤ D * d) (hΔA : A.card ≤ Δ)
    (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam) (hlamS : lam ^ 2 ≤ 4 * Δ)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hdA' : ∀ a ∈ CA.dual, a ≠ 0 → d ≤ hammingNorm a)
    (hdB' : ∀ b ∈ CB.dual, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d (s ^ 10)) (hrob' : IsRobust CA.dual CB.dual d d (s ^ 10))
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
      IsRobust (CA.puncture A') (CB.puncture B') (d - s ^ 7) (d - s ^ 7) (s ^ 11))
    (hpunct' : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
      IsRobust (CA.dual.puncture A') (CB.dual.puncture B') (d - s ^ 7) (d - s ^ 7) (s ^ 11)) :
    (code CA CB).toStabCode.DistGE (s ^ 10 * Fintype.card G / (4 * D * Δ) + 1) :=
  distGE_of_regime hD hs hΔ hΔ' hd hΔA hΔB hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob' hpunct
    hpunct' (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)

/-- The numerical consequences of the regime of `distGE_linear` used by the decoders: the parameters
are positive and the local codes have relative distance `1 / D`. -/
theorem regime_bounds {s D d Δ : ℕ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s) (hΔ : s ^ 8 ≤ Δ)
    (hd : Δ ≤ D * d) : (0 : ℝ) < D ∧ 0 < s ∧ 0 < Δ ∧ 1 / (D : ℝ) * Δ ≤ d := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  refine ⟨hDr, hs0, lt_of_lt_of_le (pow_pos hs0 8) hΔ, ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀' hDr]
  exact_mod_cast hd

/-- The distance of a quantum Tanner code in the form used by the decoders: a logical operator of
either type and weight less than `n` is trivial. -/
theorem mem_of_hammingNorm_lt {n : ℕ} (h : (code CA CB).toStabCode.DistGE n) :
    (∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < n → x ∈ (code CA CB).C_X) ∧
      ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < n → z ∈ (code CA CB).C_Z :=
  (CSSCode.distGE_toStabCode_iff.1 h).imp (fun h x hx hlt => h x hx (by exact_mod_cast hlt))
    fun h z hz hlt => h z hz (by exact_mod_cast hlt)

/-- **Local testability in the explicit regime**: the tester of the classical Tanner code
`T(G₀^□, C_A ⊗ C_B)` satisfies the soundness inequality of `ltc_soundness` with
`W = s¹⁰ |G| / (4 D Δ)`. -/
theorem ltc_soundness_of_regime {s D d Δ W : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hΔ : s ^ 8 ≤ Δ) (hΔ' : Δ ≤ 2 * s ^ 8) (hd : Δ ≤ D * d) (hΔA : A.card ≤ Δ)
    (hΔB : B.card ≤ Δ) (hlam : 0 ≤ lam) (hlamS : lam ^ 2 ≤ 4 * Δ)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d (s ^ 10))
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
      IsRobust (CA.puncture A') (CB.puncture B') (d - s ^ 7) (d - s ^ 7) (s ^ 11))
    (hW : 4 * D * Δ * W ≤ s ^ 10 * Fintype.card G)
    (x : Sq A B → F2) (T : Finset (Bool × G)) (hT : ∀ t ∉ T, genView x t ∈ productCode CA CB) :
    ∃ g ∈ ltcCode CA CB, W * hammingNorm (x - g) ≤
      (W * (A.card * B.card * (1 + A.card * B.card)) +
        Fintype.card G * (A.card * B.card) * (A.card * B.card)) * T.card := by
  obtain ⟨hκ, hκd, hd', hd'd, hw', hκw', hdec, hw0, hC1, hC2, hC3, hC4, hC5⟩ :=
    regime_hyps hD hs hΔ hΔ' hd hΔA hΔB hlamS hW
  exact ltc_soundness hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd hpunct hd' hd'd hw' hκw' hdec hw0
    hC1 hC2 hC3 hC4 hC5 x T hT

end QuantumTanner
