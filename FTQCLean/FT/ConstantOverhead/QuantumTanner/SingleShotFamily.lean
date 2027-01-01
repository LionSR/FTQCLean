/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.QuantumTanner.PauliCircuitThreshold
import FTQCLean.FT.ConstantOverhead.QuantumTanner.Overhead

/-!
# A constant-overhead circuit-level single-shot memory from a family of quantum Tanner codes

A `QuantumTannerFamily` (`FTQCLean.FT.ConstantOverhead.QuantumTanner.Overhead`) gives quantum Tanner
codes of constant rate and linear distance. `SingleShotTannerFamily` adds the data of the
single-shot decoder of Leverrier–Zémor: the decoder parameters `ε, ρ, α` and the product expansion
of the local codes and of their duals at every size. The product expansion of random local codes is
a probabilistic statement that is a hypothesis here, as are the other fields of the family.

For such a family, the circuit-level Pauli memory of
`FTQCLean.FT.ConstantOverhead.QuantumTanner.PauliCircuitThreshold` holds at every size `m` below one
threshold `p₀ = ssThresholdPauliCircuit s D ε ρ α S`, independent of `m`. The per-round budget of
flipped spacetime bits is `k_m = ⌊c |G_m| / Δ²⌋`. This budget tends to infinity, so for a fixed
number of rounds, and even for a number of rounds polynomial in `|G_m|`, the failure bound
`2 (T + 1) · 2^{-(k_m+1)}` tends to `0`. All the qubits of the circuit
(data qubits and the ancillas of both types of checks) number at most `5 Δ²` per logical
qubit: **constant space overhead**.

## Main results

* `SingleShotTannerFamily`.
* `SingleShotTannerFamily.singleShot_memory`: the memory at size `m` below the threshold.
* `SingleShotTannerFamily.tendsto_budget`, `SingleShotTannerFamily.tendsto_failBound`, and
  `SingleShotTannerFamily.tendsto_failBound_poly` for polynomially many rounds.
* `SingleShotTannerFamily.card_circuitQubits_le`: the constant overhead.
-/

open Finset LinearCode RobustComplex Matrix QuantumTanner ConstantOverheadCircuit
  ConstantOverheadCSS

/-- **A family of quantum Tanner codes with the single-shot decoder of Leverrier–Zémor**: a
`QuantumTannerFamily` together with decoder parameters `ε, ρ, α` and the product expansion of the
local codes and of their duals at every size, in the regime of
`QuantumTanner.singleShot_pauli_memory_circuit_threshold`. -/
structure SingleShotTannerFamily extends QuantumTannerFamily where
  /-- The decoder's slack. -/
  ε : ℝ
  /-- The product-expansion constant. -/
  ρ : ℝ
  /-- The decoder's small-set constant. -/
  α : ℝ
  hε : 0 < ε
  hε1 : ε < 1
  hρ : 0 < ρ
  hα : 0 < α
  hpe : ∀ m, IsProductExpanding (CA m) (CB m) ρ
  hpe' : ∀ m, IsProductExpanding (CA m).dual (CB m).dual ρ
  hαL : 2048 * α ≤ (ε / D) ^ 2
  hαδ : 8 * α ≤ ε / D
  hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (Δ : ℕ)

namespace SingleShotTannerFamily

variable (Fam : SingleShotTannerFamily)

/-- The per-round budget of flipped spacetime bits at size `m`: `k_m = ⌊c |G_m| / Δ²⌋`. -/
noncomputable def budget (m : ℕ) : ℕ :=
  ⌊ssRate Fam.s Fam.D Fam.Δ Fam.ε Fam.ρ Fam.α * Fintype.card (Fam.G m) / (Fam.Δ : ℝ) ^ 2⌋₊

/-- The threshold of the family, for schedules of depth `S`. -/
noncomputable def threshold (S : ℕ) : ℝ :=
  ssThresholdPauliCircuit Fam.s Fam.D Fam.Δ Fam.ε Fam.ρ Fam.α S

theorem threshold_pos (S : ℕ) : 0 < Fam.threshold S :=
  ssThresholdPauliCircuit_pos S Fam.hε Fam.hε1 Fam.hρ Fam.hα Fam.hD Fam.s_pos Fam.Δ_pos

set_option maxHeartbeats 1000000 in
-- unifying the long two-sector conclusion with the instantiated threshold theorem is slow
set_option synthInstance.maxSize 2048 in
/-- **The circuit-level Pauli single-shot memory at size `m`.** Below the threshold of the family,
which does not depend on `m`, `T` rounds of the CSS extraction circuit of the code of size `m`
under local stochastic Pauli circuit noise keep every round of both sectors within the budget
`k_m`, except with probability at most `2 (T + 1) · 2^{-(k_m+1)}`. Within the budget, whatever
the decoders run, the corrected readouts have no logical error. -/
theorem singleShot_memory (m : ℕ) {S T : ℕ}
    (τX : XRow (Fam.CA m) (Fam.CB m) → Sq (Fam.A m) (Fam.B m) → Fin S)
    (τZ : ZRow (Fam.CA m) (Fam.CB m) → Sq (Fam.A m) (Fam.B m) → Fin S)
    {w : Finset (CSSLoc (Sq (Fam.A m) (Fam.B m)) (XRow (Fam.CA m) (Fam.CB m)) (ZRow (Fam.CA m)
      (Fam.CB m)) S T) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (CSSLoc (Sq (Fam.A m) (Fam.B m)) (XRow (Fam.CA m) (Fam.CB m)) (ZRow (Fam.CA m)
      (Fam.CB m)) S T) →
      (CSSLoc (Sq (Fam.A m) (Fam.B m)) (XRow (Fam.CA m) (Fam.CB m)) (ZRow (Fam.CA m)
        (Fam.CB m)) S T → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hpth : p ≤ Fam.threshold S) :
    ∑ ω, ∑ e, (if (∃ t : Fin (T + 1), Fam.budget m <
        #((F2.support (bitVec (hZ (Fam.CA m) (Fam.CB m)) τZ
          (bitSecVec (hX (Fam.CA m) (Fam.CB m)) τX (hZ (Fam.CA m) (Fam.CB m)) τZ
            (realize ω e)))).filter (blockOf · = t))) ∨
        (∃ t : Fin (T + 1), Fam.budget m <
        #((F2.support (bitVec (hX (Fam.CA m) (Fam.CB m)) τX
          (phaseVec (hX (Fam.CA m) (Fam.CB m)) τX (hZ (Fam.CA m) (Fam.CB m)) τZ
            (realize ω e)))).filter (blockOf · = t)))
        then w ω * κ ω e else 0) ≤
      2 * ((T + 1) * (1 / 2) ^ (Fam.budget m + 1)) ∧
    (∀ x : ExtLoc (Sq (Fam.A m) (Fam.B m)) (ZRow (Fam.CA m) (Fam.CB m)) S T → F2,
      (∀ t : Fin (T + 1), #((F2.support (bitVec (hZ (Fam.CA m) (Fam.CB m)) τZ x)).filter
        (blockOf · = t)) ≤
        Fam.budget m) →
      ∀ (F : ℕ → Sq (Fam.A m) (Fam.B m) → F2) (Lf : ℕ → Lines (Fam.CA m) (Fam.CB m)) (LF : Lines
        (Fam.CA m) (Fam.CB m)), F 0 = 0 →
      (∀ t (ht : t < T), Relation.ReflTransGen (Step (Fam.CA m) (Fam.CB m) (mismatch (Fam.CA m)
        (Fam.CB m)
        (measSyn (Fam.CA m) (Fam.CB m) ((fun j => measured (hZ (Fam.CA m) (Fam.CB m)) τZ x ⟨t,
          ht⟩ j) + hZ (Fam.CA m) (Fam.CB m) *ᵥ F t))) Fam.ε Fam.ρ)
        (Lines.zero (Fam.CA m) (Fam.CB m)) (Lf t)) →
      (∀ t (ht : t < T), ∀ L', ¬ Step (Fam.CA m) (Fam.CB m) (mismatch (Fam.CA m) (Fam.CB m)
        (measSyn (Fam.CA m) (Fam.CB m) ((fun j => measured (hZ (Fam.CA m) (Fam.CB m)) τZ x ⟨t,
          ht⟩ j) + hZ (Fam.CA m) (Fam.CB m) *ᵥ F t))) Fam.ε Fam.ρ
        (Lf t) L') →
      (∀ t (ht : t < T), F (t + 1) = F t + output (Fam.CA m) (Fam.CB m)
        (measSyn (Fam.CA m) (Fam.CB m) ((fun j => measured (hZ (Fam.CA m) (Fam.CB m)) τZ x ⟨t,
          ht⟩ j) + hZ (Fam.CA m) (Fam.CB m) *ᵥ F t))
        (Lf t)) →
      Relation.ReflTransGen (Step (Fam.CA m) (Fam.CB m) (mismatch (Fam.CA m) (Fam.CB m)
        (measSyn (Fam.CA m) (Fam.CB m) (hZ (Fam.CA m) (Fam.CB m) *ᵥ (readout x +
          F T)))) Fam.ε Fam.ρ) (Lines.zero (Fam.CA m) (Fam.CB m)) LF →
      (∀ L', ¬ Step (Fam.CA m) (Fam.CB m) (mismatch (Fam.CA m) (Fam.CB m)
        (measSyn (Fam.CA m) (Fam.CB m) (hZ (Fam.CA m) (Fam.CB m) *ᵥ (readout x +
          F T)))) Fam.ε Fam.ρ LF L') →
      readout x + F T + output (Fam.CA m) (Fam.CB m) (measSyn (Fam.CA m) (Fam.CB m) (hZ (Fam.CA m)
        (Fam.CB m) *ᵥ (readout x + F T))) LF ∈
        (code (Fam.CA m) (Fam.CB m)).C_X) ∧
    (∀ z : ExtLoc (Sq (Fam.A m) (Fam.B m)) (XRow (Fam.CA m) (Fam.CB m)) S T → F2,
      (∀ t : Fin (T + 1), #((F2.support (bitVec (hX (Fam.CA m) (Fam.CB m)) τX z)).filter
        (blockOf · = t)) ≤
        Fam.budget m) →
      ∀ (F : ℕ → Sq (Fam.A m) (Fam.B m) → F2) (Lf : ℕ → Lines (Fam.CA m).dual (Fam.CB m).dual)
        (LF : Lines (Fam.CA m).dual (Fam.CB m).dual),
      F 0 = 0 →
      (∀ t (ht : t < T), Relation.ReflTransGen (Step (Fam.CA m).dual (Fam.CB m).dual
        (mismatchU (Fam.CA m).dual (Fam.CB m).dual (false, false)
        (measSynX (Fam.CA m) (Fam.CB m) ((fun j => measured (hX (Fam.CA m) (Fam.CB m)) τX z ⟨t,
          ht⟩ j) + hX (Fam.CA m) (Fam.CB m) *ᵥ F t))) Fam.ε Fam.ρ)
        (Lines.zero (Fam.CA m).dual (Fam.CB m).dual) (Lf t)) →
      (∀ t (ht : t < T), ∀ L', ¬ Step (Fam.CA m).dual (Fam.CB m).dual (mismatchU (Fam.CA m).dual
        (Fam.CB m).dual (false, false)
        (measSynX (Fam.CA m) (Fam.CB m) ((fun j => measured (hX (Fam.CA m) (Fam.CB m)) τX z ⟨t,
          ht⟩ j) + hX (Fam.CA m) (Fam.CB m) *ᵥ F t))) Fam.ε Fam.ρ
        (Lf t) L') →
      (∀ t (ht : t < T), F (t + 1) = F t + outputU (Fam.CA m).dual (Fam.CB m).dual (false, false)
        (measSynX (Fam.CA m) (Fam.CB m) ((fun j => measured (hX (Fam.CA m) (Fam.CB m)) τX z ⟨t,
          ht⟩ j) + hX (Fam.CA m) (Fam.CB m) *ᵥ F t))
        (Lf t)) →
      Relation.ReflTransGen (Step (Fam.CA m).dual (Fam.CB m).dual (mismatchU (Fam.CA m).dual
        (Fam.CB m).dual (false, false)
        (measSynX (Fam.CA m) (Fam.CB m) (hX (Fam.CA m) (Fam.CB m) *ᵥ (readout z +
          F T)))) Fam.ε Fam.ρ) (Lines.zero (Fam.CA m).dual (Fam.CB m).dual) LF →
      (∀ L', ¬ Step (Fam.CA m).dual (Fam.CB m).dual (mismatchU (Fam.CA m).dual (Fam.CB m).dual
        (false, false)
        (measSynX (Fam.CA m) (Fam.CB m) (hX (Fam.CA m) (Fam.CB m) *ᵥ (readout z +
          F T)))) Fam.ε Fam.ρ LF L') →
      readout z + F T + outputU (Fam.CA m).dual (Fam.CB m).dual (false, false)
        (measSynX (Fam.CA m) (Fam.CB m) (hX (Fam.CA m) (Fam.CB m) *ᵥ (readout z + F T))) LF ∈ (code
          (Fam.CA m) (Fam.CB m)).C_Z) :=
  singleShot_pauli_memory_circuit_threshold Fam.hD Fam.hs Fam.hΔ Fam.hΔ' Fam.hd (Fam.cardA m)
    (Fam.cardB m) Fam.hlam Fam.hlamS
    (Fam.spectralA m) (Fam.spectralB m) (Fam.hdA m) (Fam.hdB m) (Fam.hdA' m) (Fam.hdB' m)
      (Fam.hrob m)
    (Fam.hrob' m) (Fam.hpunct m) (Fam.hpunct' m) Fam.hε Fam.hε1 Fam.hρ Fam.hα (Fam.hpe m)
      (Fam.hpe' m) Fam.hαL Fam.hαδ
    Fam.hbig τX τZ hw hκ0 hκ1 hp0 hpth

/-- **The budget grows without bound** with the group order. -/
theorem tendsto_budget : Filter.Tendsto Fam.budget Filter.atTop Filter.atTop := by
  have hc := ssRate_pos Fam.hε Fam.hε1 Fam.hρ Fam.hα Fam.hD Fam.s_pos Fam.Δ_pos
  have hs : (0 : ℝ) < (Fam.Δ : ℝ) ^ 2 := by have := Fam.Δ_pos; positivity
  have h1 : Filter.Tendsto (fun m => (Fintype.card (Fam.G m) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp Fam.card_tendsto
  have h2 : Filter.Tendsto (fun m => ssRate Fam.s Fam.D Fam.Δ Fam.ε Fam.ρ Fam.α *
      Fintype.card (Fam.G m) / (Fam.Δ : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    (h1.const_mul_atTop hc).atTop_div_const hs
  exact tendsto_nat_floor_atTop.comp h2

/-- **For a fixed number of rounds the failure bound tends to `0`.** -/
theorem tendsto_failBound (T : ℕ) :
    Filter.Tendsto (fun m => 2 * ((T + 1) * (1 / 2 : ℝ) ^ (Fam.budget m + 1))) Filter.atTop
      (nhds 0) := by
  have h : Filter.Tendsto (fun m => (1 / 2 : ℝ) ^ (Fam.budget m + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_atTop_mono (fun m => Nat.le_succ _) Fam.tendsto_budget)
  have := (h.const_mul ((T : ℝ) + 1)).const_mul 2
  simpa using this

/-- `(1/2)^N = exp (-(log 2) N)`. -/
theorem half_pow_eq_exp (N : ℕ) : (1 / 2 : ℝ) ^ N = Real.exp (-(Real.log 2 * N)) := by
  rw [show -(Real.log 2 * N) = N * (-Real.log 2) by ring, Real.exp_natCast_mul, Real.exp_neg,
    Real.exp_log two_pos, one_div]

/-- **Polynomially many rounds**: if the number of rounds `T m` at size `m` is at most
`a |G_m|^β`, the failure bound `2 (T m + 1) · 2^{-(k_m+1)}` still tends to `0`. -/
theorem tendsto_failBound_poly (β : ℕ) {a : ℝ} (T : ℕ → ℕ)
    (hT : ∀ m, (T m : ℝ) + 1 ≤ a * (Fintype.card (Fam.G m) : ℝ) ^ β) :
    Filter.Tendsto (fun m => 2 * ((T m + 1) * (1 / 2 : ℝ) ^ (Fam.budget m + 1))) Filter.atTop
      (nhds 0) := by
  have hc := ssRate_pos Fam.hε Fam.hε1 Fam.hρ Fam.hα Fam.hD Fam.s_pos Fam.Δ_pos
  have hs : (0 : ℝ) < (Fam.Δ : ℝ) ^ 2 := by have := Fam.Δ_pos; positivity
  set c : ℝ := ssRate Fam.s Fam.D Fam.Δ Fam.ε Fam.ρ Fam.α / (Fam.Δ : ℝ) ^ 2 * Real.log 2 with hcdef
  have hc0 : 0 < c := by
    have := Real.log_pos one_lt_two
    positivity
  clear_value c
  set n : ℕ → ℝ := fun m => (Fintype.card (Fam.G m) : ℝ) with hn
  have hn0 : ∀ m, 0 ≤ n m := fun m => Nat.cast_nonneg _
  -- the bound `2 a n^β exp (-c n)`
  have hbound : ∀ m, 2 * ((T m + 1) * (1 / 2 : ℝ) ^ (Fam.budget m + 1)) ≤
      2 * a * (n m ^ β * Real.exp (-(c * n m))) := by
    intro m
    have hk : ssRate Fam.s Fam.D Fam.Δ Fam.ε Fam.ρ Fam.α * n m / (Fam.Δ : ℝ) ^ 2 ≤
        (Fam.budget m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have he : (1 / 2 : ℝ) ^ (Fam.budget m + 1) ≤ Real.exp (-(c * n m)) := by
      rw [half_pow_eq_exp, Real.exp_le_exp, neg_le_neg_iff]
      have hl := Real.log_pos one_lt_two
      have : c * n m = Real.log 2 * (ssRate Fam.s Fam.D Fam.Δ Fam.ε Fam.ρ Fam.α * n m /
          (Fam.Δ : ℝ) ^ 2) := by rw [hcdef]; ring
      rw [this]
      push_cast
      exact mul_le_mul_of_nonneg_left hk hl.le
    have h1 := hT m
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (Fam.budget m + 1) := by positivity
    have h3 : (0 : ℝ) ≤ (T m : ℝ) + 1 := by positivity
    calc 2 * (((T m : ℝ) + 1) * (1 / 2 : ℝ) ^ (Fam.budget m + 1))
        ≤ 2 * ((a * n m ^ β) * Real.exp (-(c * n m))) := by
          gcongr
          exact h3.trans h1
      _ = 2 * a * (n m ^ β * Real.exp (-(c * n m))) := by ring
  -- `x^β exp (-c x) → 0`
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ β * Real.exp (-(c * x))) Filter.atTop (nhds 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero β).comp
      (Filter.tendsto_id.const_mul_atTop hc0)
    have h' := h.const_mul ((c ^ β)⁻¹)
    rw [mul_zero] at h'
    refine h'.congr fun x => ?_
    simp only [Function.comp, id]
    have := pow_ne_zero β hc0.ne'
    rw [mul_pow]
    field_simp
  have hn_lim : Filter.Tendsto n Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp Fam.card_tendsto
  have hup := (hlim.comp hn_lim).const_mul (2 * a)
  rw [mul_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun m => ?_) hbound
  positivity

/-- The data qubits and the ancillas of both types of checks number at most `5 n`. -/
theorem card_circuitQubits_le_blockLen (m : ℕ) :
    Fintype.card (Sq (Fam.A m) (Fam.B m)) + Fintype.card (ZRow (Fam.CA m) (Fam.CB m)) +
      Fintype.card (XRow (Fam.CA m) (Fam.CB m)) ≤ 5 * Fam.blockLen m := by
  have h := card_roundLocP_le (CA := Fam.CA m) (CB := Fam.CB m) (Fam.cardA m) (Fam.cardB m)
  simp only [RoundLocP, Fintype.card_sum] at h
  rw [QuantumTannerFamily.blockLen, ← mul_assoc]
  omega

/-- **Constant space overhead**: the data qubits and the ancillas of both types of checks number
at most `5 Δ²` per logical qubit. For a rate of at least `1 / 4` they number at most `20`
(`QuantumTannerExpanders.card_circuitQubits_le_mul`). -/
theorem card_circuitQubits_le (m : ℕ) :
    Fintype.card (Sq (Fam.A m) (Fam.B m)) + Fintype.card (ZRow (Fam.CA m) (Fam.CB m)) +
      Fintype.card (XRow (Fam.CA m) (Fam.CB m)) ≤
      5 * Fam.Δ ^ 2 * (Fam.qcode m).toStabCode.numLogical := by
  refine (Fam.card_circuitQubits_le_blockLen m).trans ?_
  rw [QuantumTannerFamily.blockLen, mul_assoc, mul_comm (Fintype.card _)]
  gcongr
  exact Fam.card_le_numLogical m

end SingleShotTannerFamily
