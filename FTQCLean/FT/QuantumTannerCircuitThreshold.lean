/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.QuantumTannerSingleShotCircuit
import FTQCLean.Stabilizer.QuantumTannerSingleShotThreshold

/-!
# A circuit-level threshold for the single-shot quantum Tanner memory

This file puts the circuit-level memory `QuantumTanner.singleShot_memory_circuit_stochastic` in
the linear-distance regime of `QuantumTanner.distGE_linear` (`s⁸ ≤ Δ ≤ 2 s⁸`). The per-round budget
of
flipped spacetime bits is `k = ⌊c |G| / Δ²⌋`, where `c = ssRate s D Δ ε ρ α` is the rate of
`FTQCLean.Stabilizer.QuantumTannerSingleShotThreshold`. A round with `k` flipped bits has data
errors and measurement flips of total weight at most `Δ² k`.

The spacetime pattern of circuit noise of rate `p` is local stochastic at the rate
`extRate r c S p = (extK r S · p)^{1/(c+1)}`, with check weight `r = Δ²` and column weight
`c = 2 Δ²` (`ConstantOverheadCircuit.extRate`). The rate needed is
`θ = min 1 (c / (6 e Δ⁴))` (`QuantumTanner.ssRateCircuit`). So the circuit threshold is
`p₀ = θ^{2 Δ⁴ + 1} / extK (Δ²) S` (`QuantumTanner.ssThresholdCircuit`). It depends on the
code parameters `s, D, ε, ρ, α` and on the schedule depth `S`, not on the group.

For circuit noise of rate `p ≤ p₀` over `T` rounds, the memory fails with probability at most
`(T + 1) · 2^{-(k+1)}`, which is exponentially small in `|G|` for fixed `s`.

## Main results

* `QuantumTanner.ssRateCircuit`, `QuantumTanner.ssThresholdCircuit` and their positivity.
* `ConstantOverheadCircuit.extRate_le_of_le`: below `θ^{c+1} / extK r S` the spacetime rate is at
  most `θ`.
* `QuantumTanner.singleShot_memory_circuit_threshold`.

## Restrictions

As in `FTQCLean.FT.QuantumTannerSingleShotCircuit`: only the bit-flip sector with the `Z`-check
extraction circuit, and an arbitrary schedule.
-/

open Finset LinearCode RobustComplex Matrix ConstantOverheadCircuit

namespace ConstantOverheadCircuit

/-- **Below the circuit threshold the spacetime rate is small**: if `p ≤ θ^{c+1} / extK r S`,
then `extRate r c S p ≤ θ` and `extK r S · p ≤ θ^{c+1}`. -/
theorem extRate_le_of_le (r c S : ℕ) {p θ : ℝ} (hp0 : 0 ≤ p) (hθ : 0 ≤ θ)
    (hp : p ≤ θ ^ (c + 1) / extK r S) :
    extRate r c S p ≤ θ ∧ (extK r S : ℝ) * p ≤ θ ^ (c + 1) := by
  have hK : (0 : ℝ) < extK r S := by unfold extK; positivity
  have h1 : (extK r S : ℝ) * p ≤ θ ^ (c + 1) := by
    rw [le_div_iff₀ hK] at hp
    linarith
  refine ⟨?_, h1⟩
  rw [← pow_le_pow_iff_left₀ (extRate_nonneg r c S hp0) hθ (Nat.succ_ne_zero c),
    extRate_pow r c S hp0]
  exact h1

end ConstantOverheadCircuit

namespace QuantumTanner

/-- **The spacetime rate needed**: `θ = min 1 (c / (6 e Δ⁴))` with `c = ssRate s D Δ ε ρ α`. -/
noncomputable def ssRateCircuit (s D Δ : ℕ) (ε ρ α : ℝ) : ℝ :=
  min 1 (ssRate s D Δ ε ρ α / (6 * Real.exp 1 * (Δ : ℝ) ^ 4))

/-- **The circuit-level threshold**: `p₀ = θ^{2 Δ⁴ + 1} / extK (Δ²) S` with
`θ = ssRateCircuit s D Δ ε ρ α`. -/
noncomputable def ssThresholdCircuit (s D Δ : ℕ) (ε ρ α : ℝ) (S : ℕ) : ℝ :=
  ssRateCircuit s D Δ ε ρ α ^ (2 * (Δ * Δ) + 1) / extK (Δ * Δ) S

theorem ssRateCircuit_pos {s D Δ : ℕ} {ε ρ α : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hα : 0 < α) (hD : 1 ≤ D) (hs : 0 < s) (hΔ : 0 < Δ) : 0 < ssRateCircuit s D Δ ε ρ α := by
  have := ssRate_pos hε hε1 hρ hα hD hs hΔ
  unfold ssRateCircuit
  exact lt_min one_pos (by positivity)

theorem ssThresholdCircuit_pos {s D Δ : ℕ} {ε ρ α : ℝ} (S : ℕ) (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hα : 0 < α) (hD : 1 ≤ D) (hs : 0 < s) (hΔ : 0 < Δ) :
    0 < ssThresholdCircuit s D Δ ε ρ α S := by
  have := ssRateCircuit_pos hε hε1 hρ hα hD hs hΔ
  unfold ssThresholdCircuit extK
  positivity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

set_option synthInstance.maxSize 2048 in
/-- **A circuit-level threshold for the single-shot quantum Tanner memory.** In the
linear-distance regime (`s⁸ ≤ Δ ≤ 2 s⁸`), run `T` rounds of the extraction circuit of the
`Z`-checks
with schedule depth `S` under circuit noise of rate `p ≤ ssThresholdCircuit s D Δ ε ρ α S` (local
stochastic fault path `ω`, adversarial flips `x` with probability `κ ω x`). Let
`k = ⌊c |G| / Δ²⌋` with `c = ssRate s D Δ ε ρ α`. With probability at least
`1 - (T + 1) · 2^{-(k+1)}`, every round of the spacetime pattern has at most `k` flipped bits. On
each such fault path, whatever the decoder runs, the readout corrected by the Pauli frame and the
final decoder output lies in `C_X`. -/
theorem singleShot_memory_circuit_threshold {s D d Δ : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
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
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ)
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 8 * α ≤ ε / D)
    (hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (Δ : ℕ))
    {S T : ℕ} (τ : ZRow CA CB → Sq A B → Fin S)
    {w : Finset (ExtLoc (Sq A B) (ZRow CA CB) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (ExtLoc (Sq A B) (ZRow CA CB) S T) →
      (ExtLoc (Sq A B) (ZRow CA CB) S T → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1) (hp0 : 0 ≤ p)
    (hpth : p ≤ ssThresholdCircuit s D Δ ε ρ α S) :
    ∑ ω, ∑ x, (if ∃ t : Fin (T + 1), ⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊ <
        #((F2.support (bitVec (hZ CA CB) τ (restrictTo ω x))).filter (blockOf · = t))
        then w ω * κ ω x else 0) ≤
      (T + 1) * (1 / 2) ^ (⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊ + 1) ∧
    ∀ x : ExtLoc (Sq A B) (ZRow CA CB) S T → F2,
      (∀ t : Fin (T + 1), #((F2.support (bitVec (hZ CA CB) τ x)).filter (blockOf · = t)) ≤
        ⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊) →
      ∀ (F : ℕ → Sq A B → F2) (Lf : ℕ → Lines CA CB) (LF : Lines CA CB), F 0 = 0 →
      (∀ t (ht : t < T), Relation.ReflTransGen (Step CA CB (mismatch CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ)
        (Lines.zero CA CB) (Lf t)) →
      (∀ t (ht : t < T), ∀ L', ¬ Step CA CB (mismatch CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ
        (Lf t) L') →
      (∀ t (ht : t < T), F (t + 1) = F t + output CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))
        (Lf t)) →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB
        (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ) (Lines.zero CA CB) LF →
      (∀ L', ¬ Step CA CB (mismatch CA CB
        (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ LF L') →
      readout x + F T + output CA CB (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T))) LF ∈
        (code CA CB).C_X := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < s := by
    have : 0 < 32768 * D ^ 3 := by positivity
    omega
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs0
  have hn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (pow_pos hs0 8) hΔ
  have hc := ssRate_pos hε hε1 hρ hα hD hs0 hΔ0
  set k := ⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊ with hkdef
  have hk : (Δ : ℝ) ^ 2 * k ≤ ssRate s D Δ ε ρ α * Fintype.card G := by
    have := Nat.floor_le (by positivity : 0 ≤ ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2)
    rw [← hkdef, le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ssRate_spec hε hε1 hρ hα hD hΔ0 hn hk
  -- the rate of the spacetime pattern
  have hθ := ssRateCircuit_pos hε hε1 hρ hα hD hs0 hΔ0
  obtain ⟨hrate, hK⟩ := extRate_le_of_le (Δ * Δ) (2 * (Δ * Δ)) S hp0 hθ.le hpth
  have hp1 : (extK (Δ * Δ) S : ℝ) * p ≤ 1 :=
    hK.trans (pow_le_one₀ hθ.le (min_le_left _ _))
  have hrate' : extRate (Δ * Δ) (2 * (Δ * Δ)) S p ≤
      ssRate s D Δ ε ρ α / (6 * Real.exp 1 * (Δ : ℝ) ^ 4) := hrate.trans (min_le_right _ _)
  -- the distance
  have hdist := CSSCode.distGE_toStabCode_iff.1
    (distGE_linear hD hs hΔ hΔ' hd hΔA.le hΔB.le hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob'
      hpunct
      hpunct')
  have hdistX : ∀ x ∈ (code CA CB).C_Z.dual,
      (hammingNorm x : ℝ) < ((s ^ 10 * Fintype.card G / (4 * D * Δ) + 1 : ℕ) : ℝ) →
      x ∈ (code CA CB).C_X := fun x hx hlt => hdist.1 x hx (by exact_mod_cast hlt)
  have hdlt : (s : ℝ) ^ 10 * Fintype.card G / (4 * D * Δ) <
      ((s ^ 10 * Fintype.card G / (4 * D * Δ) + 1 : ℕ) : ℝ) := by
    have := div_lt_natDiv_add_one (s ^ 10 * Fintype.card G) (4 * D * Δ) (by positivity)
    rw [Nat.cast_add, Nat.cast_one]
    push_cast at this ⊢
    exact this
  have hl2 : lam ^ 2 ≤ 4 * ((Δ : ℕ) : ℝ) := hlamS
  have hδd : 1 / (D : ℝ) * ((Δ : ℕ) : ℝ) ≤ d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDr]
    have : ((Δ : ℕ) : ℝ) ≤ (D * d : ℕ) := by exact_mod_cast hd
    push_cast at this ⊢
    linarith
  have hK128 : 128 / (ε * (1 / (D : ℝ))) = 128 * D / ε := by field_simp
  have hcast : ((Δ : ℕ) : ℝ) ^ 2 = (Δ : ℝ) ^ 2 := rfl
  -- the rate condition
  have hp : 2 * Real.exp 1 * (3 * Fintype.card G * Δ ^ 2 : ℕ) *
      extRate (Δ * Δ) (2 * (Δ * Δ)) S p ≤ (k : ℝ) + 1 := by
    set q := extRate (Δ * Δ) (2 * (Δ * Δ)) S p with hq
    have hfl := Nat.lt_floor_add_one (ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2)
    rw [← hkdef] at hfl
    have hpth' := hrate'
    rw [le_div_iff₀ (by positivity)] at hpth'
    have e : 2 * Real.exp 1 * ((3 * Fintype.card G * Δ ^ 2 : ℕ) : ℝ) * q =
        Fintype.card G * (q * (6 * Real.exp 1 * (Δ : ℝ) ^ 4)) / (Δ : ℝ) ^ 2 := by
      field_simp
      push_cast
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have h1' := mul_le_mul_of_nonneg_left hpth' hn
    have h2' : ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2 * (Δ : ℝ) ^ 2 =
        ssRate s D Δ ε ρ α * Fintype.card G := by field_simp
    have h3' := mul_le_mul_of_nonneg_right hfl.le (by positivity : (0 : ℝ) ≤ (Δ : ℝ) ^ 2)
    rw [h2'] at h3'
    nlinarith
  refine singleShot_memory_circuit_stochastic (δ := 1 / (D : ℝ)) (L := 4)
    (b := ssK Δ D ε ρ α * ((Δ : ℝ) ^ 2 * k)) hε hε1 hρ hα (by positivity) hpe hΔA hΔB
    (lt_of_lt_of_le (pow_pos hs0 8) hΔ) hδd hdA hdB (by norm_num) hlam hlam hl2 hl2 hA hB ?_ ?_ ?_
      hdistX τ hw hκ0
    hκ1 hp0 hp1 k hp ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mul_one_div]; linarith
  · rw [mul_one_div]; exact hαδ
  · linarith
  · rw [hK128, hcast]; exact le_rfl
  · rw [hcast]; exact h1
  · rw [hcast, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith
  · rw [hK128, hcast]; exact lt_of_le_of_lt h3 hdlt
  · exact h4
  · rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith
  · exact lt_of_le_of_lt h6 hdlt

end QuantumTanner
