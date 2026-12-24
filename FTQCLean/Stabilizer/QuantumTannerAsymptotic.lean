/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerLTC

/-!
# Quantum Tanner codes: an explicit parameter regime with linear distance

The distance theorem `QuantumTanner.distGE_code` is stated under numeric inequalities on the
local parameters. This file shows that those inequalities hold together, in the regime of
Leverrier–Zémor. The generator sets have size `Δ = s⁸`, the expansion constant is Ramanujan-like
(`λ ≤ 2√Δ = 2 s⁴`), and the local codes have relative distance `1/D` (`s⁸ ≤ D d`). The dual tensor
codes are `w`-robust with `w = s¹⁰ = Δ^{5/4}`. They stay `w'`-robust with `w' = s¹¹` after
puncturing `d₁ = s⁷ = Δ^{7/8}` coordinates.

For `s ≥ 2¹⁵ D³` every inequality holds with `W = s² |G| / (4D)`. This gives distance `Θ(|G|)`,
which is linear in the block length `n = s¹⁶ |G|` for fixed `s` and `D`.

## Main results

* `QuantumTanner.distGE_of_regime`: the explicit regime implies `DistGE (W + 1)` whenever
  `4 D W ≤ s² |G|`.
* `QuantumTanner.distGE_linear`: the same with `W = s² |G| / (4 D)`.
* `QuantumTanner.ltc_soundness_of_regime`: in the same regime, the tester of the classical
  Tanner code is sound.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, Theorem 1.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

/-! ### The numeric inequalities -/

section Numeric

variable {s D d : ℕ}

/-- The arithmetic consequences of `s ≥ 2¹⁵ D³` and `s⁸ ≤ D d` used below. -/
theorem regime_facts (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s) (hd : s ^ 8 ≤ D * d) :
    32768 * D ≤ s ∧ 2 * s ^ 7 ≤ d ∧ D * s ^ 2 < d ∧ s ^ 8 ≤ 2 * D * (d - D * s ^ 2) := by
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
regime `Δ = s⁸`, `λ ≤ 2 s⁴`, `s⁸ ≤ D d`, `w = s¹⁰`, `κ = D s²`, `d₁ = s⁷`, `d' = d - s⁷`,
`w' = s¹¹`, `m₀ = 11 D s⁷`, `4 D W ≤ s² |G|`, once `s ≥ 2¹⁵ D³`. -/
theorem regime_hyps {s D d W : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hd : s ^ 8 ≤ D * d) (hΔA : A.card ≤ s ^ 8) (hΔB : B.card ≤ s ^ 8)
    (hlam : 0 ≤ lam) (hlamS : lam ≤ 2 * s ^ 4) (hW : 4 * D * W ≤ s ^ 2 * Fintype.card G) :
    (∀ m, m * d ≤ s ^ 10 → m ≤ D * s ^ 2) ∧ D * s ^ 2 < d ∧ 0 < d - s ^ 7 ∧
      d - s ^ 7 + s ^ 7 ≤ d ∧ 2 * s ^ 11 ≤ (d - s ^ 7) * (d - s ^ 7) ∧
      (A.card + B.card) * (D * s ^ 2) ≤ s ^ 11 ∧
      3 * ((A.card + B.card) * (D * s ^ 2)) + 2 * (s ^ 7 * (A.card + B.card)) <
        11 * D * s ^ 7 * (d - D * s ^ 2) ∧
      0 < s ^ 10 ∧
      4 * s ^ 8 * W ≤ (d - D * s ^ 2) * d * Fintype.card G ∧
      4 * (s ^ 8) ^ 2 * W ≤ s ^ 10 * d * Fintype.card G ∧
      16 * lam ^ 4 ≤ ((s ^ 10 : ℕ) : ℝ) ^ 2 ∧
      64 * ((11 * D * s ^ 7 : ℕ) : ℝ) * lam ^ 2 ≤ ((d - D * s ^ 2 : ℕ) : ℝ) ^ 2 ∧
      2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * ((s ^ 10 : ℕ) : ℝ)) <
        ((s ^ 7 : ℕ) + 1) * ((s ^ 10 : ℕ) : ℝ) ^ 2 * ((d - D * s ^ 2 : ℕ) : ℝ) := by
  obtain ⟨h1, hd7, hκd, he⟩ := regime_facts hD hs hd
  have hs1 : 1 ≤ s := by omega
  have hD0 : 0 < D := hD
  set e := d - D * s ^ 2 with he_def
  have hAB : A.card + B.card ≤ 2 * s ^ 8 := by omega
  -- `κ`
  refine ⟨fun m hm => ?_, hκd, by omega, by omega, ?_, ?_, ?_, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · have : m * s ^ 8 ≤ D * s ^ 2 * s ^ 8 := by
      calc m * s ^ 8 ≤ m * (D * d) := Nat.mul_le_mul_left _ hd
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
    calc (A.card + B.card) * (D * s ^ 2) ≤ 2 * s ^ 8 * (D * s ^ 2) := Nat.mul_le_mul_right _ hAB
      _ = 2 * D * s ^ 10 := by ring
      _ ≤ s * s ^ 10 := Nat.mul_le_mul_right _ (by omega)
      _ = s ^ 11 := by ring
  · -- `hdec`
    have hL : 3 * ((A.card + B.card) * (D * s ^ 2)) + 2 * (s ^ 7 * (A.card + B.card)) ≤
        5 * s ^ 15 := by
      have h6 : 6 * D * s ^ 10 ≤ s ^ 15 := by
        calc 6 * D * s ^ 10 ≤ s ^ 5 * s ^ 10 := Nat.mul_le_mul_right _ (by
              calc 6 * D ≤ s := by omega
                _ = s ^ 1 := (pow_one s).symm
                _ ≤ s ^ 5 := Nat.pow_le_pow_right hs1 (by norm_num))
          _ = s ^ 15 := by ring
      calc 3 * ((A.card + B.card) * (D * s ^ 2)) + 2 * (s ^ 7 * (A.card + B.card)) ≤
            3 * (2 * s ^ 8 * (D * s ^ 2)) + 2 * (s ^ 7 * (2 * s ^ 8)) := by
            have := Nat.mul_le_mul_right (D * s ^ 2) hAB
            have := Nat.mul_le_mul_left (s ^ 7) hAB
            omega
        _ = 6 * D * s ^ 10 + 4 * s ^ 15 := by ring
        _ ≤ 5 * s ^ 15 := by omega
    have hR : 11 * s ^ 15 ≤ 2 * (11 * D * s ^ 7 * e) := by
      calc 11 * s ^ 15 = 11 * s ^ 7 * s ^ 8 := by ring
        _ ≤ 11 * s ^ 7 * (2 * D * e) := Nat.mul_le_mul_left _ he
        _ = 2 * (11 * D * s ^ 7 * e) := by ring
    have : 0 < s ^ 15 := by positivity
    omega
  · -- `hC1`
    have hd' : s ^ 8 ≤ D * d := hd
    have key : 2 * D * D * (4 * s ^ 8 * W) ≤ 2 * D * D * (e * d * Fintype.card G) := by
      calc 2 * D * D * (4 * s ^ 8 * W) = 2 * D * s ^ 8 * (4 * D * W) := by ring
        _ ≤ 2 * D * s ^ 8 * (s ^ 2 * Fintype.card G) := Nat.mul_le_mul_left _ hW
        _ = (2 * D) * s ^ 10 * Fintype.card G := by ring
        _ ≤ s ^ 6 * s ^ 10 * Fintype.card G := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
            calc 2 * D ≤ s := by omega
              _ = s ^ 1 := (pow_one s).symm
              _ ≤ s ^ 6 := Nat.pow_le_pow_right hs1 (by norm_num)
        _ = s ^ 8 * s ^ 8 * Fintype.card G := by ring
        _ ≤ (2 * D * e) * (D * d) * Fintype.card G :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul he hd')
        _ = 2 * D * D * (e * d * Fintype.card G) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)
  · -- `hC2`
    have key : D * (4 * (s ^ 8) ^ 2 * W) ≤ D * (s ^ 10 * d * Fintype.card G) := by
      calc D * (4 * (s ^ 8) ^ 2 * W) = s ^ 16 * (4 * D * W) := by ring
        _ ≤ s ^ 16 * (s ^ 2 * Fintype.card G) := Nat.mul_le_mul_left _ hW
        _ = s ^ 10 * s ^ 8 * Fintype.card G := by ring
        _ ≤ s ^ 10 * (D * d) * Fintype.card G :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
        _ = D * (s ^ 10 * d * Fintype.card G) := by ring
    exact Nat.le_of_mul_le_mul_left key hD0
  -- the real inequalities
  · have hl4 : lam ^ 4 ≤ (2 * (s : ℝ) ^ 4) ^ 4 := pow_le_pow_left₀ hlam hlamS 4
    have hn : 256 * s ^ 16 ≤ s ^ 20 := by
      calc 256 * s ^ 16 ≤ s ^ 4 * s ^ 16 := Nat.mul_le_mul_right _ (by
            calc 256 = 4 ^ 4 := by norm_num
              _ ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4)
        _ = s ^ 20 := by ring
    have hn' : (256 : ℝ) * (s : ℝ) ^ 16 ≤ (s : ℝ) ^ 20 := by exact_mod_cast hn
    push_cast
    nlinarith
  · have hl2 : lam ^ 2 ≤ (2 * (s : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hlam hlamS 2
    have hn : 4 * D ^ 2 * (2816 * D * s ^ 15) ≤ 4 * D ^ 2 * (e * e) := by
      calc 4 * D ^ 2 * (2816 * D * s ^ 15) = (11264 * D ^ 3) * s ^ 15 := by ring
        _ ≤ s * s ^ 15 := Nat.mul_le_mul_right _ (by omega)
        _ = s ^ 8 * s ^ 8 := by ring
        _ ≤ (2 * D * e) * (2 * D * e) := Nat.mul_le_mul he he
        _ = 4 * D ^ 2 * (e * e) := by ring
    have hn2 : 2816 * D * s ^ 15 ≤ e * e := Nat.le_of_mul_le_mul_left hn (by positivity)
    have hn2' : (2816 : ℝ) * D * (s : ℝ) ^ 15 ≤ (e : ℝ) * e := by exact_mod_cast hn2
    have hs0 : (0 : ℝ) ≤ (D : ℝ) * (s : ℝ) ^ 7 := by positivity
    push_cast
    calc 64 * (11 * (D : ℝ) * (s : ℝ) ^ 7) * lam ^ 2 =
          704 * ((D : ℝ) * (s : ℝ) ^ 7) * lam ^ 2 := by ring
      _ ≤ 704 * ((D : ℝ) * (s : ℝ) ^ 7) * (2 * (s : ℝ) ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = 2816 * D * (s : ℝ) ^ 15 := by ring
      _ ≤ (e : ℝ) * e := hn2'
      _ = (e : ℝ) ^ 2 := by ring
  · have hl4 : lam ^ 4 ≤ (2 * (s : ℝ) ^ 4) ^ 4 := pow_le_pow_left₀ hlam hlamS 4
    have hl6 : lam ^ 6 ≤ (2 * (s : ℝ) ^ 4) ^ 6 := pow_le_pow_left₀ hlam hlamS 6
    have hn : 2 * D * (4 * s ^ 8 * (2048 * s ^ 24 + 256 * s ^ 26)) <
        2 * D * ((s ^ 7 + 1) * (s ^ 10) ^ 2 * e) := by
      have h24 : s ^ 24 ≤ s ^ 26 := Nat.pow_le_pow_right hs1 (by norm_num)
      calc 2 * D * (4 * s ^ 8 * (2048 * s ^ 24 + 256 * s ^ 26)) ≤
            2 * D * (4 * s ^ 8 * (2304 * s ^ 26)) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_); omega
        _ = (18432 * D) * s ^ 34 := by ring
        _ ≤ s * s ^ 34 := Nat.mul_le_mul_right _ (by omega)
        _ < (s ^ 7 + 1) * s ^ 28 := by
            have : 0 < s ^ 28 := by positivity
            calc s * s ^ 34 = s ^ 7 * s ^ 28 := by ring
              _ < s ^ 7 * s ^ 28 + s ^ 28 := by omega
              _ = (s ^ 7 + 1) * s ^ 28 := by ring
        _ = (s ^ 7 + 1) * s ^ 20 * s ^ 8 := by ring
        _ ≤ (s ^ 7 + 1) * s ^ 20 * (2 * D * e) := Nat.mul_le_mul_left _ he
        _ = 2 * D * ((s ^ 7 + 1) * (s ^ 10) ^ 2 * e) := by ring
    have hn2 := Nat.lt_of_mul_lt_mul_left hn
    have hn2' : (4 : ℝ) * (s : ℝ) ^ 8 * (2048 * (s : ℝ) ^ 24 + 256 * (s : ℝ) ^ 26) <
        ((s : ℝ) ^ 7 + 1) * ((s : ℝ) ^ 10) ^ 2 * e := by exact_mod_cast hn2
    have hAB' : (A.card : ℝ) + (B.card : ℝ) ≤ 2 * (s : ℝ) ^ 8 := by exact_mod_cast hAB
    have hin : 32 * lam ^ 6 + 16 * lam ^ 4 * ((s : ℝ) ^ 10) ≤
        2048 * (s : ℝ) ^ 24 + 256 * (s : ℝ) ^ 26 := by
      have h1 : 16 * lam ^ 4 * ((s : ℝ) ^ 10) ≤ 16 * (2 * (s : ℝ) ^ 4) ^ 4 * ((s : ℝ) ^ 10) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e1 : 16 * (2 * (s : ℝ) ^ 4) ^ 4 * ((s : ℝ) ^ 10) = 256 * (s : ℝ) ^ 26 := by ring
      have e2 : 32 * (2 * (s : ℝ) ^ 4) ^ 6 = 2048 * (s : ℝ) ^ 24 := by ring
      linarith
    have hpos : (0 : ℝ) ≤ 32 * lam ^ 6 + 16 * lam ^ 4 * ((s : ℝ) ^ 10) := by positivity
    calc 2 * ((A.card + B.card : ℕ) : ℝ) * (32 * lam ^ 6 + 16 * lam ^ 4 * ((s ^ 10 : ℕ) : ℝ))
        ≤ 2 * (2 * (s : ℝ) ^ 8) * (2048 * (s : ℝ) ^ 24 + 256 * (s : ℝ) ^ 26) := by
          push_cast
          exact mul_le_mul (by linarith) hin hpos (by positivity)
      _ = 4 * (s : ℝ) ^ 8 * (2048 * (s : ℝ) ^ 24 + 256 * (s : ℝ) ^ 26) := by ring
      _ < ((s : ℝ) ^ 7 + 1) * ((s : ℝ) ^ 10) ^ 2 * e := hn2'
      _ = _ := by push_cast; ring

/-- **Quantum Tanner codes have linear distance in an explicit regime.** With `Δ = s⁸`
generators per side, `λ ≤ 2 s⁴`, local codes and their duals of distance at least `d ≥ s⁸ / D`,
`s¹⁰`-robust dual tensor codes that stay `s¹¹`-robust after puncturing `s⁷` coordinates, and
`s ≥ 2¹⁵ D³`, every `W` with `4 D W ≤ s² |G|` is below the distance. -/
theorem distGE_of_regime {s D d W : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hd : s ^ 8 ≤ D * d) (hΔA : A.card ≤ s ^ 8) (hΔB : B.card ≤ s ^ 8)
    (hlam : 0 ≤ lam) (hlamS : lam ≤ 2 * s ^ 4)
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
    (hW : 4 * D * W ≤ s ^ 2 * Fintype.card G) :
    (code CA CB).toStabCode.DistGE (W + 1) := by
  obtain ⟨hκ, hκd, hd', hd'd, hw', hκw', hdec, hw0, hC1, hC2, hC3, hC4, hC5⟩ :=
    regime_hyps hD hs hd hΔA hΔB hlam hlamS hW
  exact distGE_code hΔA hΔB hlam hA hB hdA hdB hdA' hdB' hrob hrob' hκ hκd hpunct hpunct' hd'
    hd'd hw' hκw' hdec hw0 hC1 hC2 hC3 hC4 hC5

/-- **Linear distance**: in the regime of `distGE_of_regime`, the distance of the quantum Tanner
code exceeds `s² |G| / (4 D)`, a constant fraction of the block length `n = |G| |A| |B|`. -/
theorem distGE_linear {s D d : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hd : s ^ 8 ≤ D * d) (hΔA : A.card ≤ s ^ 8) (hΔB : B.card ≤ s ^ 8)
    (hlam : 0 ≤ lam) (hlamS : lam ≤ 2 * s ^ 4)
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
    (code CA CB).toStabCode.DistGE (s ^ 2 * Fintype.card G / (4 * D) + 1) :=
  distGE_of_regime hD hs hd hΔA hΔB hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob' hpunct hpunct'
    (Nat.mul_div_le _ _)

/-- The numerical consequences of the regime of `distGE_linear` used by the decoders: the mixing
parameter satisfies `λ² ≤ 4 Δ` and the local codes have relative distance `1 / D`, for
`Δ = s⁸`. -/
theorem regime_bounds {s D d : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hd : s ^ 8 ≤ D * d) (hlam : 0 ≤ lam) (hlamS : lam ≤ 2 * s ^ 4) :
    (0 : ℝ) < D ∧ 0 < s ∧ lam ^ 2 ≤ 4 * ((s ^ 8 : ℕ) : ℝ) ∧
      1 / (D : ℝ) * ((s ^ 8 : ℕ) : ℝ) ≤ d := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < 32768 * D ^ 3 := by positivity
  refine ⟨hDr, by omega, ?_, ?_⟩
  · push_cast
    have : lam ^ 2 ≤ (2 * (s : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hlam hlamS 2
    linarith [show (2 * (s : ℝ) ^ 4) ^ 2 = 4 * (s : ℝ) ^ 8 by ring]
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDr]
    have : ((s ^ 8 : ℕ) : ℝ) ≤ (D * d : ℕ) := by exact_mod_cast hd
    push_cast at this ⊢
    linarith

/-- The distance of a quantum Tanner code in the form used by the decoders: a logical operator of
either type and weight less than `n` is trivial. -/
theorem mem_of_hammingNorm_lt {n : ℕ} (h : (code CA CB).toStabCode.DistGE n) :
    (∀ x ∈ (code CA CB).C_Z.dual, (hammingNorm x : ℝ) < n → x ∈ (code CA CB).C_X) ∧
      ∀ z ∈ (code CA CB).C_X.dual, (hammingNorm z : ℝ) < n → z ∈ (code CA CB).C_Z :=
  (CSSCode.distGE_toStabCode_iff.1 h).imp (fun h x hx hlt => h x hx (by exact_mod_cast hlt))
    fun h z hz hlt => h z hz (by exact_mod_cast hlt)

/-- **Local testability in the explicit regime**: the tester of the classical Tanner code
`T(G₀^□, C_A ⊗ C_B)` satisfies the soundness inequality of `ltc_soundness` with
`W = s² |G| / (4 D)`. -/
theorem ltc_soundness_of_regime {s D d W : ℕ} {lam : ℝ} (hD : 1 ≤ D) (hs : 32768 * D ^ 3 ≤ s)
    (hd : s ^ 8 ≤ D * d) (hΔA : A.card ≤ s ^ 8) (hΔB : B.card ≤ s ^ 8)
    (hlam : 0 ≤ lam) (hlamS : lam ≤ 2 * s ^ 4)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d (s ^ 10))
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
      IsRobust (CA.puncture A') (CB.puncture B') (d - s ^ 7) (d - s ^ 7) (s ^ 11))
    (hW : 4 * D * W ≤ s ^ 2 * Fintype.card G)
    (x : Sq A B → F2) (T : Finset (Bool × G)) (hT : ∀ t ∉ T, genView x t ∈ productCode CA CB) :
    ∃ g ∈ ltcCode CA CB, W * hammingNorm (x - g) ≤
      (W * (A.card * B.card * (1 + A.card * B.card)) +
        Fintype.card G * (A.card * B.card) * (A.card * B.card)) * T.card := by
  obtain ⟨hκ, hκd, hd', hd'd, hw', hκw', hdec, hw0, hC1, hC2, hC3, hC4, hC5⟩ :=
    regime_hyps hD hs hd hΔA hΔB hlam hlamS hW
  exact ltc_soundness hΔA hΔB hlam hA hB hdA hdB hrob hκ hκd hpunct hd' hd'd hw' hκw' hdec hw0
    hC1 hC2 hC3 hC4 hC5 x T hT

end QuantumTanner
