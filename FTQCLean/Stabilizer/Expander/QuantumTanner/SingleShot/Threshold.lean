/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.SingleShot.MemoryRegime

/-!
# A threshold for the single-shot quantum memory from quantum Tanner codes

`QuantumTanner.singleShot_pauli_memory_regime` assumes smallness conditions on the per-round
fault budget `k` and the error bound `b`. This file chooses them. The overhead factor is
`K₀ = 1 + Δ (96 / (ε ρ α) + 128 D / ε)` (`QuantumTanner.ssK`). There is an explicit rate
`c > 0` (`QuantumTanner.ssRate`), depending only on `s, D, ε, ρ, α`, such that
`k = ⌊c |G|⌋` and `b = K₀ k` satisfy all the conditions. The threshold is
`p₀ = c / (6 e Δ²)` (`QuantumTanner.ssThreshold`).

For local stochastic noise of rate `p ≤ p₀`, the memory then fails with probability at most
`T · 2^{-(⌊c |G|⌋ + 1)}`. This is exponentially small in the number of qubits `|G| Δ²`, for
fixed `s`. Neither `c` nor `p₀` depends on the group `G`, so this is a threshold for the whole
family of quantum Tanner codes in the regime.

## Main results

* `QuantumTanner.ssRate_pos`, `QuantumTanner.ssThreshold_pos`.
* `QuantumTanner.ssRate_spec`: the smallness conditions for `k ≤ c n` and `b = K₀ k`.
* `QuantumTanner.singleShot_pauli_memory_threshold`: the threshold theorem.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

/-- The overhead factor `K₀ = 1 + Δ (96 / (ε ρ α) + 128 D / ε)`: one round of single-shot
decoding leaves a residual of weight at most `K₀` times the syndrome noise. -/
noncomputable def ssK (Δ D : ℕ) (ε ρ α : ℝ) : ℝ :=
  1 + (Δ : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)

/-- The coefficient of `k` in the decomposition-norm bound, for `b = K₀ k`. -/
noncomputable def ssN (Δ D : ℕ) (ε ρ α : ℝ) : ℝ :=
  (4 * ssK Δ D ε ρ α + 2) / (ρ * (Δ : ℕ)) +
    (2 * ssK Δ D ε ρ α + 1) / ((1 - ε) * ρ * (Δ : ℕ))

/-- The coefficient of `k` in the round's distance condition, for `b = K₀ k`. -/
noncomputable def ssX (Δ D : ℕ) (ε ρ α : ℝ) : ℝ :=
  2 * ssK Δ D ε ρ α + 1 + 2 * (2 * ssK Δ D ε ρ α + 1) / ((1 - ε) * ρ) + ssK Δ D ε ρ α

/-- The coefficient of `k` in the final round's distance condition, for `b = K₀ k`. -/
noncomputable def ssF (Δ D : ℕ) (ε ρ α : ℝ) : ℝ :=
  2 * ssK Δ D ε ρ α + 8 * ssK Δ D ε ρ α / ((1 - ε) * ρ)

/-- **The rate.** A per-round fault budget `k ≤ c |G|` meets every smallness condition. -/
noncomputable def ssRate (s D Δ : ℕ) (ε ρ α : ℝ) : ℝ :=
  min (ε * ρ * α / (8 * ssN Δ D ε ρ α)) <|
  min (ε / (8 * D * ssN Δ D ε ρ α)) <|
  min ((s : ℝ) ^ 10 / (4 * D * Δ) / ssX Δ D ε ρ α) <|
  min (ε * (1 - ε) * ρ ^ 2 * α * (Δ : ℕ) / (32 * ssK Δ D ε ρ α)) <|
  min (ε * (1 - ε) * ρ * (Δ : ℕ) / (64 * D * ssK Δ D ε ρ α))
    ((s : ℝ) ^ 10 / (4 * D * Δ) / ssF Δ D ε ρ α)

/-- **The threshold** `p₀ = c / (6 e Δ²)`. -/
noncomputable def ssThreshold (s D Δ : ℕ) (ε ρ α : ℝ) : ℝ :=
  ssRate s D Δ ε ρ α / (6 * Real.exp 1 * (Δ : ℝ) ^ 2)

section Positivity

variable {s D Δ : ℕ} {ε ρ α : ℝ}

theorem ssK_pos (hε : 0 < ε) (hρ : 0 < ρ) (hα : 0 < α) : 0 < ssK Δ D ε ρ α := by
  unfold ssK
  positivity

theorem ssN_pos (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hΔ : 0 < Δ) :
    0 < ssN Δ D ε ρ α := by
  have := ssK_pos (Δ := Δ) (D := D) hε hρ hα
  have h1ε : 0 < 1 - ε := by linarith
  unfold ssN
  positivity

theorem ssX_pos (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) :
    0 < ssX Δ D ε ρ α := by
  have := ssK_pos (Δ := Δ) (D := D) hε hρ hα
  have h1ε : 0 < 1 - ε := by linarith
  unfold ssX
  positivity

theorem ssF_pos (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) :
    0 < ssF Δ D ε ρ α := by
  have := ssK_pos (Δ := Δ) (D := D) hε hρ hα
  have h1ε : 0 < 1 - ε := by linarith
  unfold ssF
  positivity

theorem ssRate_pos (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hD : 1 ≤ D)
    (hs : 0 < s) (hΔ : 0 < Δ) : 0 < ssRate s D Δ ε ρ α := by
  have hK := ssK_pos (Δ := Δ) (D := D) hε hρ hα
  have hN := ssN_pos (D := D) hε hε1 hρ hα hΔ
  have hX := ssX_pos (Δ := Δ) (D := D) hε hε1 hρ hα
  have hF := ssF_pos (Δ := Δ) (D := D) hε hε1 hρ hα
  have h1ε : 0 < 1 - ε := by linarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  unfold ssRate
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))

theorem ssThreshold_pos (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hD : 1 ≤ D)
    (hs : 0 < s) (hΔ : 0 < Δ) : 0 < ssThreshold s D Δ ε ρ α := by
  have := ssRate_pos hε hε1 hρ hα hD hs hΔ
  unfold ssThreshold
  positivity

end Positivity

/-- `a k ≤ m n` from `k ≤ (m / a) n`. -/
private theorem mul_le_of_le_div_mul {a m k n : ℝ} (ha : 0 < a) (h : k ≤ m / a * n) :
    a * k ≤ m * n := by
  rw [div_mul_eq_mul_div, le_div_iff₀ ha] at h
  linarith

/-- **The smallness conditions from the rate.** For `k ≤ c n` with `0 ≤ n` and `b = K₀ k`, the
conditions of `singleShot_pauli_memory_regime` hold with `n` in place of `|G|` and the distance
`s¹⁰ n / (4 D Δ)` in place of its integer form (with `≤` in place of `<`). -/
theorem ssRate_spec {s D Δ : ℕ} {ε ρ α : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hα : 0 < α) (hD : 1 ≤ D) (hΔ : 0 < Δ) {k n : ℝ} (hn : 0 ≤ n)
    (hk : k ≤ ssRate s D Δ ε ρ α * n) :
    8 * ((4 * (ssK Δ D ε ρ α * k) + 2 * k) / (ρ * (Δ : ℕ)) +
        (2 * (ssK Δ D ε ρ α * k) + k) / ((1 - ε) * ρ * (Δ : ℕ))) ≤ ε * ρ * α * n ∧
    8 * D * ((4 * (ssK Δ D ε ρ α * k) + 2 * k) / (ρ * (Δ : ℕ)) +
        (2 * (ssK Δ D ε ρ α * k) + k) / ((1 - ε) * ρ * (Δ : ℕ))) ≤ ε * n ∧
    2 * (ssK Δ D ε ρ α * k) + k + 2 * (2 * (ssK Δ D ε ρ α * k) + k) / ((1 - ε) * ρ) +
        ssK Δ D ε ρ α * k ≤ (s : ℝ) ^ 10 * n / (4 * D * Δ) ∧
    32 * (ssK Δ D ε ρ α * k) ≤ ε * (1 - ε) * ρ ^ 2 * α * (Δ : ℕ) * n ∧
    64 * D * (ssK Δ D ε ρ α * k) ≤ ε * (1 - ε) * ρ * (Δ : ℕ) * n ∧
    2 * (ssK Δ D ε ρ α * k) + 8 * (ssK Δ D ε ρ α * k) / ((1 - ε) * ρ) ≤
      (s : ℝ) ^ 10 * n / (4 * D * Δ) := by
  have hK := ssK_pos (Δ := Δ) (D := D) hε hρ hα
  have hN := ssN_pos (D := D) hε hε1 hρ hα hΔ
  have hX := ssX_pos (Δ := Δ) (D := D) hε hε1 hρ hα
  have hF := ssF_pos (Δ := Δ) (D := D) hε hε1 hρ hα
  have h1ε : 0 < 1 - ε := by linarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsr : (0 : ℝ) < (Δ : ℕ) := by exact_mod_cast hΔ
  have hc := hk
  unfold ssRate at hc
  have m := fun {a b : ℝ} (h : a ≤ b) => mul_le_mul_of_nonneg_right h hn
  have r1 := hc.trans (m (min_le_left _ _))
  have r2 := hc.trans (m ((min_le_right _ _).trans (min_le_left _ _)))
  have r3 := hc.trans (m ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have r4 := hc.trans (m ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))))
  have r5 := hc.trans (m ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have r6 := hc.trans (m ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have e1 : 8 * ((4 * (ssK Δ D ε ρ α * k) + 2 * k) / (ρ * (Δ : ℕ)) +
      (2 * (ssK Δ D ε ρ α * k) + k) / ((1 - ε) * ρ * (Δ : ℕ))) =
      8 * ssN Δ D ε ρ α * k := by
    unfold ssN; ring
  have e2 : 8 * (D : ℝ) * ((4 * (ssK Δ D ε ρ α * k) + 2 * k) / (ρ * (Δ : ℕ)) +
      (2 * (ssK Δ D ε ρ α * k) + k) / ((1 - ε) * ρ * (Δ : ℕ))) =
      8 * D * ssN Δ D ε ρ α * k := by
    unfold ssN; ring
  have e3 : 2 * (ssK Δ D ε ρ α * k) + k +
      2 * (2 * (ssK Δ D ε ρ α * k) + k) / ((1 - ε) * ρ) + ssK Δ D ε ρ α * k =
      ssX Δ D ε ρ α * k := by
    unfold ssX; ring
  have e6 : 2 * (ssK Δ D ε ρ α * k) + 8 * (ssK Δ D ε ρ α * k) / ((1 - ε) * ρ) =
      ssF Δ D ε ρ α * k := by
    unfold ssF; ring
  have ed : (s : ℝ) ^ 10 * n / (4 * D * Δ) = (s : ℝ) ^ 10 / (4 * D * Δ) * n := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact mul_le_of_le_div_mul (by positivity) r1
  · rw [e2]; exact mul_le_of_le_div_mul (by positivity) r2
  · rw [e3, ed]; exact mul_le_of_le_div_mul hX r3
  · rw [← mul_assoc]; exact mul_le_of_le_div_mul (by positivity) r4
  · rw [← mul_assoc]; exact mul_le_of_le_div_mul (by positivity) r5
  · rw [e6, ed]; exact mul_le_of_le_div_mul hF r6

/-- The integer distance bound `⌊a / m⌋ + 1` exceeds `a / m`. -/
theorem div_lt_natDiv_add_one (a m : ℕ) (hm : 0 < m) : (a : ℝ) / m < ((a / m + 1 : ℕ) : ℝ) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_lt_iff₀ hmr]
  have h : a < (a / m + 1) * m := by
    have := Nat.lt_div_mul_add (a := a) hm
    linarith
  exact_mod_cast h

/-- The distance `s¹⁰ N / (4 D Δ)` is less than its integer form. -/
theorem dist_lt_natDiv_add_one {s D Δ : ℕ} (N : ℕ) (hD : 1 ≤ D) (hΔ : 0 < Δ) :
    (s : ℝ) ^ 10 * N / (4 * D * Δ) < ((s ^ 10 * N / (4 * D * Δ) + 1 : ℕ) : ℝ) := by
  have := div_lt_natDiv_add_one (s ^ 10 * N) (4 * D * Δ) (by positivity)
  rw [Nat.cast_add, Nat.cast_one]
  push_cast at this ⊢
  exact this

/-- **The fault budget of measured bits.** A round with `k = ⌊c N / Δ²⌋` faulty bits has errors of
weight at most `Δ² k`. With `b = K₀ Δ² k`, the smallness conditions of the memories read from
measured bits hold for `δ = 1 / D` and the distance `⌊s¹⁰ N / (4 D Δ)⌋ + 1`. -/
theorem ssRate_floor_spec {s D Δ : ℕ} {ε ρ α : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hα : 0 < α) (hD : 1 ≤ D) (hs : 0 < s) (hΔ : 0 < Δ) (N : ℕ) {k : ℕ}
    (hkdef : k = ⌊ssRate s D Δ ε ρ α * N / (Δ : ℝ) ^ 2⌋₊) {b : ℝ}
    (hb : b = ssK Δ D ε ρ α * ((Δ : ℝ) ^ 2 * k)) :
    (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * (1 / (D : ℝ))))) * ((Δ : ℝ) ^ 2 * k) ≤ b ∧
    8 * ((4 * b + 2 * ((Δ : ℝ) ^ 2 * k)) / (ρ * Δ) +
      (2 * b + (Δ : ℝ) ^ 2 * k) / ((1 - ε) * ρ * Δ)) ≤ ε * ρ * α * N ∧
    8 * ((4 * b + 2 * ((Δ : ℝ) ^ 2 * k)) / (ρ * Δ) +
      (2 * b + (Δ : ℝ) ^ 2 * k) / ((1 - ε) * ρ * Δ)) ≤ ε * (1 / D) * N ∧
    2 * b + (Δ : ℝ) ^ 2 * k + 2 * (2 * b + (Δ : ℝ) ^ 2 * k) / ((1 - ε) * ρ) +
      (1 + Δ * (96 / (ε * ρ * α) + 128 / (ε * (1 / (D : ℝ))))) * ((Δ : ℝ) ^ 2 * k) <
      ((s ^ 10 * N / (4 * D * Δ) + 1 : ℕ) : ℝ) ∧
    32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * N ∧
    64 * b ≤ ε * (1 - ε) * ρ * (1 / D) * Δ * N ∧
    2 * b + 8 * b / ((1 - ε) * ρ) < ((s ^ 10 * N / (4 * D * Δ) + 1 : ℕ) : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hc := ssRate_pos hε hε1 hρ hα hD hs hΔ
  have hk : (Δ : ℝ) ^ 2 * k ≤ ssRate s D Δ ε ρ α * N := by
    have := Nat.floor_le (by positivity : 0 ≤ ssRate s D Δ ε ρ α * N / (Δ : ℝ) ^ 2)
    rw [← hkdef, le_div_iff₀ (by positivity)] at this
    linarith
  have hdist := dist_lt_natDiv_add_one (s := s) N hD hΔ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ssRate_spec hε hε1 hρ hα hD hΔ hn hk
  have hK : 128 / (ε * (1 / (D : ℝ))) = 128 * D / ε := by field_simp
  rw [hK, hb]
  refine ⟨le_rfl, h1, ?_, lt_of_le_of_lt h3 hdist, h4, ?_, lt_of_le_of_lt h6 hdist⟩
  · rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith
  · rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith

/-- **The rate condition for measured bits.** If a round has at most `m N Δ²` locations of rate
`q ≤ c / (2 m e Δ⁴)`, then `2 e` times their expected number of faults is at most `k + 1` for the
budget `k = ⌊c N / Δ²⌋`. -/
theorem two_exp_mul_le_floor_add_one {s D Δ : ℕ} {ε ρ α : ℝ} (hΔ : 0 < Δ) (N : ℕ) {m : ℕ}
    (hm : 0 < m) {q : ℝ} (hq : q ≤ ssRate s D Δ ε ρ α / (2 * m * Real.exp 1 * (Δ : ℝ) ^ 4)) :
    2 * Real.exp 1 * (m * N * Δ ^ 2 : ℕ) * q ≤
      (⌊ssRate s D Δ ε ρ α * N / (Δ : ℝ) ^ 2⌋₊ : ℝ) + 1 := by
  refine le_trans ?_ (Nat.lt_floor_add_one _).le
  rw [le_div_iff₀ (by positivity)] at hq ⊢
  calc 2 * Real.exp 1 * ((m * N * Δ ^ 2 : ℕ) : ℝ) * q * (Δ : ℝ) ^ 2
      = q * (2 * m * Real.exp 1 * (Δ : ℝ) ^ 4) * N := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hq N.cast_nonneg

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-- **A threshold for the single-shot quantum memory from quantum Tanner codes.** In the
linear-distance regime, let the faults of `T` rounds be drawn from a local stochastic
distribution of rate `p ≤ p₀ = ssThreshold s D Δ ε ρ α`, and let `k = ⌊c |G|⌋` with
`c = ssRate s D Δ ε ρ α`. The fault paths with more than `k` faults in some round have probability
at most `T · 2^{-(k+1)}`. On every other fault path, for all errors and syndrome noise supported
on the faults, initial errors of weight at most `K₀ k`, and all runs of the two decoders, the
residual bit-flip error after the final noiseless round lies in `C_X` and the residual phase-flip
error lies in `C_Z`. The constants `c` and `p₀` depend only on `s, D, ε, ρ, α`. -/
theorem singleShot_pauli_memory_threshold {s D d Δ : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
    (hs : 32768 * D ^ 3 ≤ s) (hΔ : s ^ 8 ≤ Δ) (hΔ' : Δ ≤ 2 * s ^ 8) (hd : Δ ≤ D * d)
    (hΔA : A.card = Δ) (hΔB : B.card = Δ) (hlam : 0 ≤ lam) (hlamS : lam ^ 2 ≤ 4 * Δ)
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
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α)
    (hpe : IsProductExpanding CA CB ρ) (hpe' : IsProductExpanding CA.dual CB.dual ρ)
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 8 * α ≤ ε / D)
    (hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (Δ : ℕ))
    {T : ℕ} [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p)
    (hpth : p ≤ ssThreshold s D Δ ε ρ α) :
    ∑ Φ with (∃ t : Fin T,
      ⌊ssRate s D Δ ε ρ α * Fintype.card G⌋₊ < #(Φ.filter (·.1 = t))), w Φ ≤
      T * (1 / 2) ^ (⌊ssRate s D Δ ε ρ α * Fintype.card G⌋₊ + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLoc A B),
      (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ ⌊ssRate s D Δ ε ρ α * Fintype.card G⌋₊) →
      ∀ (xX xZ : ℕ → Sq A B → F2) (ηX ηZ : ℕ → Bool × G → A × B → F2)
        (fX fZ : ℕ → Sq A B → F2) (LX : ℕ → Lines CA CB) (LZ : ℕ → Lines CA.dual CB.dual)
        (LFX : Lines CA CB) (LFZ : Lines CA.dual CB.dual),
      (∀ (t : Fin T) q, fX t q ≠ 0 ∨ fZ t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) v p, ηX t v p ≠ 0 ∨ ηZ t v p ≠ 0 → (t, Sum.inr (v, p)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen
        (Step CA CB (mismatch CA CB (noisySyn CA CB (xX t) (ηX t))) ε ρ) (Lines.zero CA CB)
          (LX t)) →
      (∀ t < T, ∀ L',
        ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (xX t) (ηX t))) ε ρ (LX t) L') →
      (∀ t < T, xX (t + 1) = xX t + output CA CB (noisySyn CA CB (xX t) (ηX t)) (LX t) + fX t) →
      (∀ t < T, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
        (false, false) (noisySynU CA.dual CB.dual (false, false) (xZ t) (ηZ t))) ε ρ)
        (Lines.zero CA.dual CB.dual) (LZ t)) →
      (∀ t < T, ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (noisySynU CA.dual CB.dual (false, false) (xZ t) (ηZ t))) ε ρ (LZ t) L') →
      (∀ t < T, xZ (t + 1) = xZ t + outputU CA.dual CB.dual (false, false)
        (noisySynU CA.dual CB.dual (false, false) (xZ t) (ηZ t)) (LZ t) + fZ t) →
      (hammingNorm (xX 0) : ℝ) ≤ ssK Δ D ε ρ α * ⌊ssRate s D Δ ε ρ α * Fintype.card G⌋₊ →
      (hammingNorm (xZ 0) : ℝ) ≤ ssK Δ D ε ρ α * ⌊ssRate s D Δ ε ρ α * Fintype.card G⌋₊ →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB (xX T))) ε ρ)
        (Lines.zero CA CB) LFX →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB (xX T))) ε ρ LFX L') →
      Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (xZ T)))
        ε ρ) (Lines.zero CA.dual CB.dual) LFZ →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (xZ T)))
        ε ρ LFZ L') →
      xX T + output CA CB (locSyn CA CB (xX T)) LFX ∈ (code CA CB).C_X ∧
      xZ T + outputU CA.dual CB.dual (false, false)
        (locSynU CA.dual CB.dual (false, false) (xZ T)) LFZ ∈ (code CA CB).C_Z := by
  obtain ⟨hDr, hs0, hΔ0, -⟩ := regime_bounds hD hs hΔ hd
  have hn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have hc := ssRate_pos hε hε1 hρ hα hD hs0 hΔ0
  have hk : (⌊ssRate s D Δ ε ρ α * Fintype.card G⌋₊ : ℝ) ≤ ssRate s D Δ ε ρ α * Fintype.card G :=
    Nat.floor_le (by positivity)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ssRate_spec hε hε1 hρ hα hD hΔ0 hn hk
  -- the integer distance
  have hdist := dist_lt_natDiv_add_one (s := s) (Fintype.card G) hD hΔ0
  -- the rate condition
  have hp : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) * p ≤
      (⌊ssRate s D Δ ε ρ α * Fintype.card G⌋₊ : ℝ) + 1 := by
    have hfl := Nat.lt_floor_add_one (ssRate s D Δ ε ρ α * Fintype.card G)
    have hpth' := hpth
    rw [ssThreshold, le_div_iff₀ (by positivity)] at hpth'
    have e : 2 * Real.exp 1 * ((3 * Fintype.card G * Δ ^ 2 : ℕ) : ℝ) * p =
        Fintype.card G * (p * (6 * Real.exp 1 * (Δ : ℝ) ^ 2)) := by
      push_cast; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hpth' hn
    linarith
  exact singleShot_pauli_memory_regime hD hs hΔ hΔ' hd hΔA hΔB hlam hlamS hA hB hdA hdB hdA' hdB'
    hrob hrob' hpunct hpunct' hε hε1 hρ hα hpe hpe' hαL hαδ hbig hw hp0 _ hp le_rfl h1 h2
    (lt_of_le_of_lt h3 hdist) h4 h5 (lt_of_le_of_lt h6 hdist)

end QuantumTanner
