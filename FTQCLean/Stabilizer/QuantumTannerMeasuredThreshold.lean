/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerMeasuredSyndromeZ
import FTQCLean.Stabilizer.QuantumTannerSingleShotThreshold

/-!
# A threshold for the single-shot quantum memory with measurement errors

This file puts the Pauli memory read from measured bits
(`QuantumTanner.singleShot_pauli_memory_measured_stochastic`) in the linear-distance regime of
`QuantumTanner.distGE_linear` (`Δ = s⁸`) and chooses the fault budget. A fault flips a qubit
(bit flip, phase flip or both) or a measured check bit, of either type. A round with `k` faults
has data errors and syndrome noise of weight at most `s¹⁶ k`. So the per-round fault budget is
`k = ⌊c |G| / s¹⁶⌋` with the rate `c = ssRate s D ε ρ α` of
`FTQCLean.Stabilizer.QuantumTannerSingleShotThreshold`. The threshold is
`p₀ = c / (10 e s³²)` (`QuantumTanner.ssThresholdM`).

For local stochastic noise of rate `p ≤ p₀` on the qubits and measured bits of `T` rounds, the
memory fails with probability at most `T · 2^{-(k+1)}`. This is exponentially small in `|G|` for
fixed `s`. The constants depend only on `s, D, ε, ρ, α`, not on the group.

## Main results

* `QuantumTanner.ssThresholdM`, `QuantumTanner.ssThresholdM_pos`.
* `QuantumTanner.singleShot_pauli_memory_measured_threshold`.
-/

open Finset LinearCode RobustComplex Matrix

namespace QuantumTanner

/-- **The threshold with measurement errors**: `p₀ = c / (10 e s³²)`. -/
noncomputable def ssThresholdM (s D : ℕ) (ε ρ α : ℝ) : ℝ :=
  ssRate s D ε ρ α / (10 * Real.exp 1 * (s : ℝ) ^ 32)

theorem ssThresholdM_pos {s D : ℕ} {ε ρ α : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hα : 0 < α) (hD : 1 ≤ D) (hs : 0 < s) : 0 < ssThresholdM s D ε ρ α := by
  have := ssRate_pos hε hε1 hρ hα hD hs
  unfold ssThresholdM
  positivity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-- **A threshold for the single-shot quantum memory with measurement errors.** In the
linear-distance regime, let the faults on the qubits and the measured bits of both types of
checks, over `T` rounds, be drawn from a local stochastic distribution of rate
`p ≤ ssThresholdM s D ε ρ α`, and let `k = ⌊c |G| / s¹⁶⌋` with `c = ssRate s D ε ρ α`. The fault
paths with more than `k` faults in some round have probability at most `T · 2^{-(k+1)}`. On
every other fault path, for all errors on the faulty qubits, all flips of the faulty measured bits,
initial errors of weight at most `K₀ s¹⁶ k`, and all decoder runs, the final noiseless round leaves
no logical error in either sector. -/
theorem singleShot_pauli_memory_measured_threshold {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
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
    {T : ℕ} [DecidableEq (RoundLocP CA CB)] {w : Finset (Fin T × RoundLocP CA CB) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p) (hp0 : 0 ≤ p)
    (hpth : p ≤ ssThresholdM s D ε ρ α) :
    ∑ Φ with (∃ t : Fin T,
      ⌊ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16⌋₊ < #(Φ.filter (·.1 = t))), w Φ ≤
      T * (1 / 2) ^ (⌊ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16⌋₊ + 1) ∧
    ∀ Φ : Finset (Fin T × RoundLocP CA CB),
      (∀ t : Fin T,
        #(Φ.filter (·.1 = t)) ≤ ⌊ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16⌋₊) →
      ∀ (xX xZ : ℕ → Sq A B → F2) (ζZ : ℕ → ZRow CA CB → F2) (ζX : ℕ → XRow CA CB → F2)
        (fX fZ : ℕ → Sq A B → F2) (LX : ℕ → Lines CA CB) (LZ : ℕ → Lines CA.dual CB.dual)
        (LFX : Lines CA CB) (LFZ : Lines CA.dual CB.dual),
      (∀ (t : Fin T) q, fX t q ≠ 0 ∨ fZ t q ≠ 0 → (t, Sum.inl q) ∈ Φ) →
      (∀ (t : Fin T) r, ζZ t r ≠ 0 → (t, Sum.inr (Sum.inl r)) ∈ Φ) →
      (∀ (t : Fin T) r, ζX t r ≠ 0 → (t, Sum.inr (Sum.inr r)) ∈ Φ) →
      (∀ t < T, Relation.ReflTransGen
        (Step CA CB (mismatch CA CB (measSyn CA CB (hZ CA CB *ᵥ xX t + ζZ t))) ε ρ)
        (Lines.zero CA CB) (LX t)) →
      (∀ t < T, ∀ L',
        ¬ Step CA CB (mismatch CA CB (measSyn CA CB (hZ CA CB *ᵥ xX t + ζZ t))) ε ρ (LX t) L') →
      (∀ t < T, xX (t + 1) =
        xX t + output CA CB (measSyn CA CB (hZ CA CB *ᵥ xX t + ζZ t)) (LX t) + fX t) →
      (∀ t < T, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
        (false, false) (measSynX CA CB (hX CA CB *ᵥ xZ t + ζX t))) ε ρ)
        (Lines.zero CA.dual CB.dual) (LZ t)) →
      (∀ t < T, ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ xZ t + ζX t))) ε ρ (LZ t) L') →
      (∀ t < T, xZ (t + 1) = xZ t + outputU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ xZ t + ζX t)) (LZ t) + fZ t) →
      (hammingNorm (xX 0) : ℝ) ≤ ssK s D ε ρ α *
        ((s : ℝ) ^ 16 * ⌊ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16⌋₊) →
      (hammingNorm (xZ 0) : ℝ) ≤ ssK s D ε ρ α *
        ((s : ℝ) ^ 16 * ⌊ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16⌋₊) →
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
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < s := by
    have : 0 < 32768 * D ^ 3 := by positivity
    omega
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  have hn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have hc := ssRate_pos hε hε1 hρ hα hD hs0
  set k := ⌊ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16⌋₊ with hkdef
  have hk : (s : ℝ) ^ 16 * k ≤ ssRate s D ε ρ α * Fintype.card G := by
    have := Nat.floor_le (by positivity : 0 ≤ ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16)
    rw [← hkdef, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ssRate_spec hε hε1 hρ hα hD hs0 hn hk
  -- the distances
  have hdist := CSSCode.distGE_toStabCode_iff.1
    (distGE_linear hD hs hd hΔA.le hΔB.le hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob' hpunct
      hpunct')
  have hdistX : ∀ x ∈ (code CA CB).C_Z.dual,
      (hammingNorm x : ℝ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ) →
      x ∈ (code CA CB).C_X := fun x hx hlt => hdist.1 x hx (by exact_mod_cast hlt)
  have hdistZ : ∀ z ∈ (code CA CB).C_X.dual,
      (hammingNorm z : ℝ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ) →
      z ∈ (code CA CB).C_Z := fun z hz hlt => hdist.2 z hz (by exact_mod_cast hlt)
  have hdlt : (s : ℝ) ^ 2 * Fintype.card G / (4 * D) <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ) := by
    have := div_lt_natDiv_add_one (s ^ 2 * Fintype.card G) (4 * D) (by omega)
    rw [Nat.cast_add, Nat.cast_one]
    push_cast at this ⊢
    exact this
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
  have hcast : ((s ^ 8 : ℕ) : ℝ) ^ 2 = (s : ℝ) ^ 16 := by push_cast; ring
  -- the rate condition
  have hp : 2 * Real.exp 1 * (5 * Fintype.card G * (s ^ 8) ^ 2 : ℕ) * p ≤ (k : ℝ) + 1 := by
    have hfl := Nat.lt_floor_add_one (ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16)
    rw [← hkdef] at hfl
    have hpth' := hpth
    rw [ssThresholdM, le_div_iff₀ (by positivity)] at hpth'
    have e : 2 * Real.exp 1 * ((5 * Fintype.card G * (s ^ 8) ^ 2 : ℕ) : ℝ) * p =
        Fintype.card G * (p * (10 * Real.exp 1 * (s : ℝ) ^ 32)) / (s : ℝ) ^ 16 := by
      field_simp
      push_cast
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have h1' := mul_le_mul_of_nonneg_left hpth' hn
    have h2' : ssRate s D ε ρ α * Fintype.card G / (s : ℝ) ^ 16 * (s : ℝ) ^ 16 =
        ssRate s D ε ρ α * Fintype.card G := by field_simp
    have h3' := mul_le_mul_of_nonneg_right hfl.le (by positivity : (0 : ℝ) ≤ (s : ℝ) ^ 16)
    rw [h2'] at h3'
    nlinarith
  refine singleShot_pauli_memory_measured_stochastic (δ := 1 / (D : ℝ)) (L := 4) hε hε1 hρ hα
    (by positivity) hpe hpe' hΔA hΔB (pow_pos hs0 8) hδd hdA hdB hdA' hdB' (by norm_num) hlam
    hlam hl2 hl2 hA hB ?_ ?_ ?_ hdistX hdistZ hw hp0 k hp ?_ ?_ ?_ ?_ h4 ?_ ?_
  · rw [mul_one_div]; linarith
  · rw [mul_one_div]; exact hαδ
  · linarith
  · rw [hK, hcast]; exact le_rfl
  · rw [hcast]; exact h1
  · rw [hcast, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith
  · rw [hK, hcast]; exact lt_of_le_of_lt h3 hdlt
  · rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith
  · exact lt_of_le_of_lt h6 hdlt

end QuantumTanner
