/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerSingleShotMemoryZ
import FTQCLean.Stabilizer.QuantumTannerSingleShotPauli

/-!
# A single-shot quantum memory from quantum Tanner codes in the linear-distance regime

This file combines the single-shot memories (`QuantumTanner.singleShot_memory_stochastic` and
`QuantumTanner.singleShot_memory_Z_stochastic`) with the linear-distance regime of
`QuantumTanner.distGE_linear`. The regime has `Δ = s⁸` generators per side, `λ ≤ 2 s⁴`, local
distance `d ≥ s⁸ / D`, robust and puncture-robust dual tensor codes, and `s ≥ 2¹⁵ D³`. The local
codes and their duals are product-expanding.

Faults are drawn once, from a local stochastic distribution of rate `p` on the locations
`Fin T × RoundLoc A B`. A fault at a qubit may cause a bit flip, a phase flip or both. A fault at
an entry of a syndrome array may corrupt that entry in the bit-flip syndromes, in the phase-flip
syndromes or in both. This only gives the adversary more freedom than independent bit-flip and
phase-flip faults would.

If `2 e (3 |G| s¹⁶) p ≤ k + 1`, the fault paths with more than `k` faults in some round have
probability at most `T · 2^{-(k+1)}`. On every other fault path, `T` rounds of single-shot
decoding of both sectors, followed by a noiseless round, leave no logical error: the residual
bit-flip error lies in `C_X` and the residual phase-flip error in `C_Z`.

## Main results

* `QuantumTanner.singleShot_memory_stochastic_regime`: bit flips.
* `QuantumTanner.singleShot_memory_Z_stochastic_regime`: phase flips.
* `QuantumTanner.singleShot_pauli_memory_regime`: both sectors on one fault path.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-- **The bit-flip single-shot memory in the linear-distance regime.** -/
theorem singleShot_memory_stochastic_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
    (hs : 32768 * D ^ 3 ≤ s) (hd : s ^ 8 ≤ D * d) (hΔA : A.card = s ^ 8) (hΔB : B.card = s ^ 8)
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
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ)
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 8 * α ≤ ε / D)
    (hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    {T : ℕ} [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {b : ℝ}
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * (s ^ 8) ^ 2 : ℕ) * p ≤ k + 1)
    (hbk : (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * (s ^ 8 : ℕ)) + (2 * b + k) / ((1 - ε) * ρ * (s ^ 8 : ℕ)))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * D * ((4 * b + 2 * k) / (ρ * (s ^ 8 : ℕ)) +
      (2 * b + k) / ((1 - ε) * ρ * (s ^ 8 : ℕ))) ≤ ε * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * k <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ))
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * (s ^ 8 : ℕ) * Fintype.card G)
    (hb2 : 64 * D * b ≤ ε * (1 - ε) * ρ * (s ^ 8 : ℕ) * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ)) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLoc A B), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
      ∀ (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
        (Lf : ℕ → Lines CA CB) (LF : Lines CA CB),
      (∀ (t : Fin T) q, f t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) v p, η t v p ≠ 0 → (t, Sum.inr (v, p)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen
        (Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ) (Lines.zero CA CB)
          (Lf t)) →
      (∀ t < T, ∀ L',
        ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ (Lf t) L') →
      (∀ t < T, x (t + 1) = x t + output CA CB (noisySyn CA CB (x t) (η t)) (Lf t) + f t) →
      (hammingNorm (x 0) : ℝ) ≤ b →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ)
        (Lines.zero CA CB) LF →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB (x T))) ε ρ LF L') →
      x T + output CA CB (locSyn CA CB (x T)) LF ∈ (code CA CB).C_X := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < s := by
    have : 0 < 32768 * D ^ 3 := by positivity
    omega
  have hdist := (CSSCode.distGE_toStabCode_iff.1
    (distGE_linear hD hs hd hΔA.le hΔB.le hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob' hpunct
      hpunct')).1
  have hdist' : ∀ x ∈ (code CA CB).C_Z.dual,
      (hammingNorm x : ℝ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ) →
      x ∈ (code CA CB).C_X := fun x hx hlt => hdist x hx (by exact_mod_cast hlt)
  have hl2 : lam ^ 2 ≤ 4 * ((s ^ 8 : ℕ) : ℝ) := by
    push_cast
    have : lam ^ 2 ≤ (2 * (s : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hlam hlamS 2
    linarith [show (2 * (s : ℝ) ^ 4) ^ 2 = 4 * (s : ℝ) ^ 8 by ring]
  have hδd : 1 / (D : ℝ) * ((s ^ 8 : ℕ) : ℝ) ≤ d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDr]
    have : ((s ^ 8 : ℕ) : ℝ) ≤ (D * d : ℕ) := by exact_mod_cast hd
    push_cast at this ⊢
    linarith
  have hK : 128 / (ε * (1 / (D : ℝ))) = 128 * D / ε := by field_simp
  refine singleShot_memory_stochastic (δ := 1 / (D : ℝ)) (L := 4) hε hε1 hρ hα (by positivity)
    hpe hΔA hΔB (pow_pos hs0 8) hδd hdA hdB (by norm_num) hlam hlam hl2 hl2 hA hB ?_ ?_ ?_
    hdist' hw hp0 k hp (by rw [hK]; exact hbk) hn1 ?_ (by rw [hK]; exact hX) hb1 ?_ hbX
  · rw [mul_one_div]; linarith
  · rw [mul_one_div]; exact hαδ
  · linarith
  · rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith
  · rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith

/-- **The phase-flip single-shot memory in the linear-distance regime.** -/
theorem singleShot_memory_Z_stochastic_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
    (hs : 32768 * D ^ 3 ≤ s) (hd : s ^ 8 ≤ D * d) (hΔA : A.card = s ^ 8) (hΔB : B.card = s ^ 8)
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
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α)
    (hpe' : IsProductExpanding CA.dual CB.dual ρ)
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 8 * α ≤ ε / D)
    (hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    {T : ℕ} [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {b : ℝ}
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * (s ^ 8) ^ 2 : ℕ) * p ≤ k + 1)
    (hbk : (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * (s ^ 8 : ℕ)) + (2 * b + k) / ((1 - ε) * ρ * (s ^ 8 : ℕ)))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * D * ((4 * b + 2 * k) / (ρ * (s ^ 8 : ℕ)) +
      (2 * b + k) / ((1 - ε) * ρ * (s ^ 8 : ℕ))) ≤ ε * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * k <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ))
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * (s ^ 8 : ℕ) * Fintype.card G)
    (hb2 : 64 * D * b ≤ ε * (1 - ε) * ρ * (s ^ 8 : ℕ) * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ)) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLoc A B), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
      ∀ (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
        (Lf : ℕ → Lines CA.dual CB.dual) (LF : Lines CA.dual CB.dual),
      (∀ (t : Fin T) q, f t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) v p, η t v p ≠ 0 → (t, Sum.inr (v, p)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
        (false, false) (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ)
        (Lines.zero CA.dual CB.dual) (Lf t)) →
      (∀ t < T, ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ (Lf t) L') →
      (∀ t < T, x (t + 1) = x t + outputU CA.dual CB.dual (false, false)
        (noisySynU CA.dual CB.dual (false, false) (x t) (η t)) (Lf t) + f t) →
      (hammingNorm (x 0) : ℝ) ≤ b →
      Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (x T)))
        ε ρ) (Lines.zero CA.dual CB.dual) LF →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) (x T)))
        ε ρ LF L') →
      x T + outputU CA.dual CB.dual (false, false)
        (locSynU CA.dual CB.dual (false, false) (x T)) LF ∈ (code CA CB).C_Z := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < s := by
    have : 0 < 32768 * D ^ 3 := by positivity
    omega
  have hdist := (CSSCode.distGE_toStabCode_iff.1
    (distGE_linear hD hs hd hΔA.le hΔB.le hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob' hpunct
      hpunct')).2
  have hdist' : ∀ z ∈ (code CA CB).C_X.dual,
      (hammingNorm z : ℝ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ) →
      z ∈ (code CA CB).C_Z := fun z hz hlt => hdist z hz (by exact_mod_cast hlt)
  have hl2 : lam ^ 2 ≤ 4 * ((s ^ 8 : ℕ) : ℝ) := by
    push_cast
    have : lam ^ 2 ≤ (2 * (s : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hlam hlamS 2
    linarith [show (2 * (s : ℝ) ^ 4) ^ 2 = 4 * (s : ℝ) ^ 8 by ring]
  have hδd : 1 / (D : ℝ) * ((s ^ 8 : ℕ) : ℝ) ≤ d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDr]
    have : ((s ^ 8 : ℕ) : ℝ) ≤ (D * d : ℕ) := by exact_mod_cast hd
    push_cast at this ⊢
    linarith
  have hK : 128 / (ε * (1 / (D : ℝ))) = 128 * D / ε := by field_simp
  refine singleShot_memory_Z_stochastic (δ := 1 / (D : ℝ)) (L := 4) hε hε1 hρ hα
    (by positivity) hpe' hΔA hΔB (pow_pos hs0 8) hδd hdA' hdB' (by norm_num) hlam hlam hl2 hl2
    hA hB ?_ ?_ ?_ hdist' hw hp0 k hp (by rw [hK]; exact hbk) hn1 ?_ (by rw [hK]; exact hX) hb1
    ?_ hbX
  · rw [mul_one_div]; linarith
  · rw [mul_one_div]; exact hαδ
  · linarith
  · rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith
  · rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith

/-- **A single-shot quantum memory from quantum Tanner codes.** In the linear-distance regime,
draw the faults of `T` rounds from a local stochastic distribution of rate `p` with
`2 e (3 |G| s¹⁶) p ≤ k + 1`. The fault paths with more than `k` faults in some round have
probability at most `T · 2^{-(k+1)}`. On every other fault path the memory succeeds in both
sectors. This holds for all bit-flip and phase-flip data errors and syndrome noise supported on
the faults, and for all runs of the two decoders: after `T` noisy rounds and a final noiseless
round, the residual bit-flip error lies in `C_X` and the residual phase-flip error in `C_Z`. -/
theorem singleShot_pauli_memory_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
    (hs : 32768 * D ^ 3 ≤ s) (hd : s ^ 8 ≤ D * d) (hΔA : A.card = s ^ 8) (hΔB : B.card = s ^ 8)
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
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α)
    (hpe : IsProductExpanding CA CB ρ) (hpe' : IsProductExpanding CA.dual CB.dual ρ)
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 8 * α ≤ ε / D)
    (hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    {T : ℕ} [DecidableEq (RoundLoc A B)] {w : Finset (Fin T × RoundLoc A B) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p) (k : ℕ) {b : ℝ}
    (hp : 2 * Real.exp 1 * (3 * Fintype.card G * (s ^ 8) ^ 2 : ℕ) * p ≤ k + 1)
    (hbk : (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * k ≤ b)
    (hn1 : 8 * ((4 * b + 2 * k) / (ρ * (s ^ 8 : ℕ)) + (2 * b + k) / ((1 - ε) * ρ * (s ^ 8 : ℕ)))
      ≤ ε * ρ * α * Fintype.card G)
    (hn2 : 8 * D * ((4 * b + 2 * k) / (ρ * (s ^ 8 : ℕ)) +
      (2 * b + k) / ((1 - ε) * ρ * (s ^ 8 : ℕ))) ≤ ε * Fintype.card G)
    (hX : 2 * b + k + 2 * (2 * b + k) / ((1 - ε) * ρ) +
      (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * k <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ))
    (hb1 : 32 * b ≤ ε * (1 - ε) * ρ ^ 2 * α * (s ^ 8 : ℕ) * Fintype.card G)
    (hb2 : 64 * D * b ≤ ε * (1 - ε) * ρ * (s ^ 8 : ℕ) * Fintype.card G)
    (hbX : 2 * b + 8 * b / ((1 - ε) * ρ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ)) :
    ∑ Φ with (∃ t : Fin T, k < #(Φ.filter (·.1 = t))), w Φ ≤ T * (1 / 2) ^ (k + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLoc A B), (∀ t : Fin T, #(Φ.filter (·.1 = t)) ≤ k) →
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
      (hammingNorm (xX 0) : ℝ) ≤ b → (hammingNorm (xZ 0) : ℝ) ≤ b →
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
  obtain ⟨h1, hXm⟩ := singleShot_memory_stochastic_regime hD hs hd hΔA hΔB hlam hlamS hA hB hdA
    hdB hdA' hdB' hrob hrob' hpunct hpunct' hε hε1 hρ hα hpe hαL hαδ hbig hw hp0 k hp hbk hn1
    hn2 hX hb1 hb2 hbX
  obtain ⟨-, hZm⟩ := singleShot_memory_Z_stochastic_regime hD hs hd hΔA hΔB hlam hlamS hA hB hdA
    hdB hdA' hdB' hrob hrob' hpunct hpunct' hε hε1 hρ hα hpe' hαL hαδ hbig hw hp0 k hp hbk hn1
    hn2 hX hb1 hb2 hbX
  refine ⟨h1, fun Φ hΦ xX xZ ηX ηZ fX fZ LX LZ LFX LFZ hf hη hrX hfX hxX hrZ hfZ hxZ hX0 hZ0
    hrFX hfFX hrFZ hfFZ => ⟨?_, ?_⟩⟩
  · exact hXm Φ hΦ xX ηX fX LX LFX (fun t q hq => hf t q (Or.inl hq))
      (fun t v p hp => hη t v p (Or.inl hp)) hrX hfX hxX hX0 hrFX hfFX
  · exact hZm Φ hΦ xZ ηZ fZ LZ LFZ (fun t q hq => hf t q (Or.inr hq))
      (fun t v p hp => hη t v p (Or.inr hp)) hrZ hfZ hxZ hZ0 hrFZ hfFZ

end QuantumTanner
