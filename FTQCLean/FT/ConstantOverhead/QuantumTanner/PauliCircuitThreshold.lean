/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.QuantumTanner.PauliCircuit
import FTQCLean.FT.ConstantOverhead.QuantumTanner.CircuitThreshold

/-!
# A circuit-level threshold for the Pauli single-shot quantum Tanner memory, with hooks

This file puts the circuit-level Pauli memory
`QuantumTanner.singleShot_pauli_memory_circuit_stochastic` in the linear-distance regime of
`QuantumTanner.distGE_linear` (`s⁸ ≤ Δ ≤ 2 s⁸`). The per-round budget of flipped spacetime bits
of each
sector is `k = ⌊c |G| / Δ²⌋` with `c = ssRate s D Δ ε ρ α`, as in
`FTQCLean.FT.ConstantOverhead.QuantumTanner.CircuitThreshold`.

The spacetime pattern of each sector of the CSS circuit is local stochastic at the rate
`spRate K m p = (K p)^{1/m}` with `K = secK r c S`, `m = secM r c`, `r = Δ²` and `c = 2 Δ²`
(`FTQCLean.FT.ConstantOverhead.Protocol.CSS`). The rate needed is `θ = ssRateCircuit s D Δ ε ρ α`,
so the threshold is `p₀ = θ^m / K` (`QuantumTanner.ssThresholdPauliCircuit`). It depends on the code
parameters and the schedule depth `S`, not on the group.

Below `p₀`, arbitrary two-qubit Pauli faults at every location of `T` rounds of the full CSS
extraction circuit, hooks included, make the memory fail in either sector with probability at
most `2 (T + 1) · 2^{-(k+1)}`.

## Main results

* `ConstantOverheadCSS.spRate_le_of_le`.
* `QuantumTanner.ssThresholdPauliCircuit`, `QuantumTanner.ssThresholdPauliCircuit_pos`.
* `QuantumTanner.singleShot_pauli_memory_circuit_threshold`.
-/

open Finset LinearCode RobustComplex Matrix ConstantOverheadCircuit ConstantOverheadCSS

namespace ConstantOverheadCSS

/-- **Below `θ^m / K` the spread rate is at most `θ`.** -/
theorem spRate_le_of_le {K m : ℕ} (hK : 0 < K) (hm : 0 < m) {p θ : ℝ} (hp0 : 0 ≤ p)
    (hθ : 0 ≤ θ) (hp : p ≤ θ ^ m / K) : spRate K m p ≤ θ ∧ (K : ℝ) * p ≤ θ ^ m := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : (K : ℝ) * p ≤ θ ^ m := by
    rw [le_div_iff₀ hK'] at hp
    linarith
  refine ⟨?_, h1⟩
  rw [← pow_le_pow_iff_left₀ (spRate_nonneg K m hp0) hθ hm.ne', spRate_pow K hm hp0]
  exact h1

end ConstantOverheadCSS

namespace QuantumTanner

/-- **The circuit-level Pauli threshold**: `p₀ = θ^m / K` with `θ = ssRateCircuit s D Δ ε ρ α`,
`K = secK Δ² (2 Δ²) S` and `m = secM Δ² (2 Δ²)`. -/
noncomputable def ssThresholdPauliCircuit (s D Δ : ℕ) (ε ρ α : ℝ) (S : ℕ) : ℝ :=
  ssRateCircuit s D Δ ε ρ α ^ secM (Δ * Δ) (2 * (Δ * Δ)) /
    secK (Δ * Δ) (2 * (Δ * Δ)) S

theorem ssThresholdPauliCircuit_pos {s D Δ : ℕ} {ε ρ α : ℝ} (S : ℕ) (hε : 0 < ε) (hε1 : ε < 1)
    (hρ : 0 < ρ) (hα : 0 < α) (hD : 1 ≤ D) (hs : 0 < s) (hΔ : 0 < Δ) :
    0 < ssThresholdPauliCircuit s D Δ ε ρ α S := by
  have := ssRateCircuit_pos hε hε1 hρ hα hD hs hΔ
  have hK : (0 : ℝ) < secK (Δ * Δ) (2 * (Δ * Δ)) S := by
    exact_mod_cast secK_pos _ _ _
  unfold ssThresholdPauliCircuit
  positivity

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

set_option synthInstance.maxSize 2048 in
/-- **A circuit-level threshold for the Pauli single-shot quantum Tanner memory, with hooks.** In
the linear-distance regime (`s⁸ ≤ Δ ≤ 2 s⁸`), run `T` rounds of the CSS extraction circuit
(schedules
`τX, τZ` of depth `S`) and a transversal readout under local stochastic circuit noise of rate
`p ≤ ssThresholdPauliCircuit s D Δ ε ρ α S`, with arbitrary two-qubit Pauli faults. Let
`k = ⌊c |G| / Δ²⌋` with `c = ssRate s D Δ ε ρ α`. With probability at least
`1 - 2 (T + 1) · 2^{-(k+1)}`, every round of both sectors has at most `k` flipped bits. For such
flips, whatever the decoders run, the corrected readouts lie in `C_X` and `C_Z`. -/
theorem singleShot_pauli_memory_circuit_threshold {s D d Δ : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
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
    {S T : ℕ} (τX : XRow CA CB → Sq A B → Fin S) (τZ : ZRow CA CB → Sq A B → Fin S)
    {w : Finset (CSSLoc (Sq A B) (XRow CA CB) (ZRow CA CB) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc (Sq A B) (XRow CA CB) (ZRow CA CB) S T) →
      (CSSLoc (Sq A B) (XRow CA CB) (ZRow CA CB) S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hpth : p ≤ ssThresholdPauliCircuit s D Δ ε ρ α S) :
    ∑ ω, ∑ e, (if (∃ t : Fin (T + 1), ⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊ <
        #((F2.support (bitVec (hZ CA CB) τZ
          (bitSecVec (hX CA CB) τX (hZ CA CB) τZ (realize ω e)))).filter (blockOf · = t))) ∨
        (∃ t : Fin (T + 1), ⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊ <
        #((F2.support (bitVec (hX CA CB) τX
          (phaseVec (hX CA CB) τX (hZ CA CB) τZ (realize ω e)))).filter (blockOf · = t)))
        then w ω * κ ω e else 0) ≤
      2 * ((T + 1) * (1 / 2) ^ (⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊ + 1)) ∧
    (∀ x : ExtLoc (Sq A B) (ZRow CA CB) S T → F2,
      (∀ t : Fin (T + 1), #((F2.support (bitVec (hZ CA CB) τZ x)).filter (blockOf · = t)) ≤
        ⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊) →
      ∀ (F : ℕ → Sq A B → F2) (Lf : ℕ → Lines CA CB) (LF : Lines CA CB), F 0 = 0 →
      (∀ t (ht : t < T), Relation.ReflTransGen (Step CA CB (mismatch CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τZ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ)
        (Lines.zero CA CB) (Lf t)) →
      (∀ t (ht : t < T), ∀ L', ¬ Step CA CB (mismatch CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τZ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))) ε ρ
        (Lf t) L') →
      (∀ t (ht : t < T), F (t + 1) = F t + output CA CB
        (measSyn CA CB ((fun j => measured (hZ CA CB) τZ x ⟨t, ht⟩ j) + hZ CA CB *ᵥ F t))
        (Lf t)) →
      Relation.ReflTransGen (Step CA CB (mismatch CA CB
        (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ) (Lines.zero CA CB) LF →
      (∀ L', ¬ Step CA CB (mismatch CA CB
        (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T)))) ε ρ LF L') →
      readout x + F T + output CA CB (measSyn CA CB (hZ CA CB *ᵥ (readout x + F T))) LF ∈
        (code CA CB).C_X) ∧
    (∀ z : ExtLoc (Sq A B) (XRow CA CB) S T → F2,
      (∀ t : Fin (T + 1), #((F2.support (bitVec (hX CA CB) τX z)).filter (blockOf · = t)) ≤
        ⌊ssRate s D Δ ε ρ α * Fintype.card G / (Δ : ℝ) ^ 2⌋₊) →
      ∀ (F : ℕ → Sq A B → F2) (Lf : ℕ → Lines CA.dual CB.dual) (LF : Lines CA.dual CB.dual),
      F 0 = 0 →
      (∀ t (ht : t < T), Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB ((fun j => measured (hX CA CB) τX z ⟨t, ht⟩ j) + hX CA CB *ᵥ F t))) ε ρ)
        (Lines.zero CA.dual CB.dual) (Lf t)) →
      (∀ t (ht : t < T), ∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB ((fun j => measured (hX CA CB) τX z ⟨t, ht⟩ j) + hX CA CB *ᵥ F t))) ε ρ
        (Lf t) L') →
      (∀ t (ht : t < T), F (t + 1) = F t + outputU CA.dual CB.dual (false, false)
        (measSynX CA CB ((fun j => measured (hX CA CB) τX z ⟨t, ht⟩ j) + hX CA CB *ᵥ F t))
        (Lf t)) →
      Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ (readout z + F T)))) ε ρ) (Lines.zero CA.dual CB.dual) LF →
      (∀ L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ (readout z + F T)))) ε ρ LF L') →
      readout z + F T + outputU CA.dual CB.dual (false, false)
        (measSynX CA CB (hX CA CB *ᵥ (readout z + F T))) LF ∈ (code CA CB).C_Z) := by
  obtain ⟨-, hs0, hΔ0, hδd⟩ := regime_bounds hD hs hΔ hd
  obtain ⟨hbk, hn1, hn2, hX, hb1, hb2, hbX⟩ :=
    ssRate_floor_spec hε hε1 hρ hα hD hs0 hΔ0 (Fintype.card G) rfl rfl
  have hθ := ssRateCircuit_pos hε hε1 hρ hα hD hs0 hΔ0
  obtain ⟨hrate, hK⟩ := spRate_le_of_le (secK_pos (Δ * Δ) (2 * (Δ * Δ)) S)
    (secM_pos (Δ * Δ) (2 * (Δ * Δ))) hp0 hθ.le hpth
  obtain ⟨hdistX, hdistZ⟩ := mem_of_hammingNorm_lt
    (distGE_linear hD hs hΔ hΔ' hd hΔA.le hΔB.le hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob'
      hpunct hpunct')
  exact singleShot_pauli_memory_circuit_stochastic (δ := 1 / (D : ℝ)) (L := 4) hε hε1 hρ hα
    (by positivity) hpe hpe' hΔA hΔB hΔ0 hδd hdA hdB hdA' hdB' (by norm_num) hlam hlam hlamS hlamS
    hA hB (by rw [mul_one_div]; linarith) (by rw [mul_one_div]; exact hαδ) (by linarith) hdistX
    hdistZ τX τZ hw hκ0 hκ1 hp0 (hK.trans (pow_le_one₀ hθ.le (min_le_left _ _))) _
    (two_exp_mul_le_floor_add_one hΔ0 _ (by norm_num) (hrate.trans ((min_le_right _ _).trans_eq
      (by norm_num)))) hbk hn1 hn2 hX hb1 hb2 hbX

end QuantumTanner
