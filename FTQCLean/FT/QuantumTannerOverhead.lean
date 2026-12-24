/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadCSS
import FTQCLean.Stabilizer.QuantumTannerChecks

/-!
# Constant-overhead fault tolerance with quantum Tanner codes

A family of left-right Cayley complexes with growing groups `G m`, fixed local data, and local
codes in the explicit regime of `QuantumTanner.distGE_of_regime` gives quantum Tanner codes of
**constant rate and linear distance**. The local data are: `|A| = |B| = Δ = s⁸`, `λ ≤ 2 s⁴`,
local distance at least `s⁸ / D`, the robustness hypotheses, and local rates
`k_A + k_B = Δ` with `k_A ≠ k_B`. With the check matrices of `QuantumTanner.hX` and
`QuantumTanner.hZ`, these codes form a `CSSLDPCFamily`. They have checks of weight
`Δ² = s¹⁶`, every qubit in at most `2 s¹⁶` checks of each type, rate at least `1 / s¹⁶`, and
distance larger than `s² |G| / (4 D)`. Gottesman's constant-overhead theorem with both sectors
and hook errors then applies (`QuantumTannerFamily.quantumTanner_constant_overhead`).

The existence of such families is the probabilistic part of Leverrier–Zémor: random local codes
are robust and resistant to puncturing with high probability, and Ramanujan Cayley complexes
exist. That part is a hypothesis here, recorded as the fields of `QuantumTannerFamily`. The local
codes are constructed in `FTQCLean.FT.QuantumTannerRandomLocal`; the expanders are not, and with
generator sets of size exactly `s⁸` no known family qualifies
(`docs/paper-gaps/lz22_expander_hypothesis.tex`).

## Main results

* `QuantumTannerFamily`: the data of a family of quantum Tanner codes in the explicit regime.
* `QuantumTannerFamily.toCSSLDPCFamily`: the family as a constant-rate CSS LDPC family.
* `QuantumTannerFamily.quantumTanner_constant_overhead`: below a positive threshold, quantum
  Tanner codes run polynomial-depth circuits at spatial overhead `2 κ s¹⁶` under circuit noise.
-/

open Finset LinearCode RobustComplex QuantumTanner ConstantOverheadCSS

/-- **A family of quantum Tanner codes in the explicit regime**: groups `G m` of growing order,
generator sets of size `Δ = s⁸`, Ramanujan-like expansion `λ ≤ 2 s⁴`, local codes of distance at
least `dloc ≥ s⁸ / D` together with their duals, the robustness and puncturing hypotheses of
Leverrier–Zémor, local rates `k_A + k_B = Δ` with `k_A ≠ k_B`, and group orders growing by at
most a factor `γ`. -/
structure QuantumTannerFamily where
  /-- The groups. -/
  G : ℕ → Type
  [instGroup : ∀ m, Group (G m)]
  [instFintype : ∀ m, Fintype (G m)]
  [instDecEq : ∀ m, DecidableEq (G m)]
  /-- The left generator sets. -/
  A : ∀ m, Finset (G m)
  /-- The right generator sets. -/
  B : ∀ m, Finset (G m)
  /-- The left local codes. -/
  CA : ∀ m, LinearCode F2 (A m)
  /-- The right local codes. -/
  CB : ∀ m, LinearCode F2 (B m)
  /-- The size parameter: `Δ = s⁸`. -/
  s : ℕ
  /-- The inverse relative local distance. -/
  D : ℕ
  /-- The local distance. -/
  dloc : ℕ
  /-- The expansion constant. -/
  lam : ℝ
  hD : 1 ≤ D
  hs : 32768 * D ^ 3 ≤ s
  hd : s ^ 8 ≤ D * dloc
  cardA : ∀ m, (A m).card = s ^ 8
  cardB : ∀ m, (B m).card = s ^ 8
  hlam : 0 ≤ lam
  hlamS : lam ≤ 2 * s ^ 4
  spectralA : ∀ m (v : G m → ℝ), ∑ g, v g = 0 →
    ∑ g, leftOp (A m) v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2
  spectralB : ∀ m (v : G m → ℝ), ∑ g, v g = 0 →
    ∑ g, rightOp (B m) v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2
  hdA : ∀ m, ∀ a ∈ CA m, a ≠ 0 → dloc ≤ hammingNorm a
  hdB : ∀ m, ∀ b ∈ CB m, b ≠ 0 → dloc ≤ hammingNorm b
  hdA' : ∀ m, ∀ a ∈ (CA m).dual, a ≠ 0 → dloc ≤ hammingNorm a
  hdB' : ∀ m, ∀ b ∈ (CB m).dual, b ≠ 0 → dloc ≤ hammingNorm b
  hrob : ∀ m, IsRobust (CA m) (CB m) dloc dloc (s ^ 10)
  hrob' : ∀ m, IsRobust (CA m).dual (CB m).dual dloc dloc (s ^ 10)
  hpunct : ∀ m (A' : Finset (A m)) (B' : Finset (B m)), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
    IsRobust ((CA m).puncture A') ((CB m).puncture B') (dloc - s ^ 7) (dloc - s ^ 7) (s ^ 11)
  hpunct' : ∀ m (A' : Finset (A m)) (B' : Finset (B m)), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
    IsRobust ((CA m).dual.puncture A') ((CB m).dual.puncture B') (dloc - s ^ 7)
      (dloc - s ^ 7) (s ^ 11)
  hrank : ∀ m, Module.finrank F2 (CA m) + Module.finrank F2 (CB m) = s ^ 8
  hrank_ne : ∀ m, Module.finrank F2 (CA m) ≠ Module.finrank F2 (CB m)
  card_tendsto : Filter.Tendsto (fun m => Fintype.card (G m)) Filter.atTop Filter.atTop
  /-- The jump ratio of the group orders. -/
  γ : ℝ
  hγ_ge : 1 ≤ γ
  jump_le : ∀ m, (Fintype.card (G (m + 1)) : ℝ) ≤ γ * Fintype.card (G m)

attribute [instance] QuantumTannerFamily.instGroup QuantumTannerFamily.instFintype
  QuantumTannerFamily.instDecEq

namespace QuantumTannerFamily

variable (F : QuantumTannerFamily)

/-- The quantum Tanner code of block `m`. -/
abbrev qcode (m : ℕ) : CSSCode (Sq (F.A m) (F.B m)) := code (F.CA m) (F.CB m)

/-- The block length `n = |G| s¹⁶`. -/
def blockLen (m : ℕ) : ℕ := Fintype.card (F.G m) * F.s ^ 16

/-- The distance bound `s² |G| / (4 D) + 1`. -/
def dist (m : ℕ) : ℕ := F.s ^ 2 * Fintype.card (F.G m) / (4 * F.D) + 1

theorem distGE (m : ℕ) : (F.qcode m).toStabCode.DistGE (F.dist m) :=
  distGE_linear F.hD F.hs F.hd (F.cardA m).le (F.cardB m).le F.hlam F.hlamS (F.spectralA m)
    (F.spectralB m) (F.hdA m) (F.hdB m) (F.hdA' m) (F.hdB' m) (F.hrob m) (F.hrob' m)
    (F.hpunct m) (F.hpunct' m)

theorem card_qubits (m : ℕ) : Fintype.card (Sq (F.A m) (F.B m)) = F.blockLen m := by
  simp only [Sq, Fintype.card_prod, Fintype.card_coe, F.cardA, F.cardB, blockLen]
  ring

theorem s_pos : 0 < F.s := by
  have := Nat.one_le_pow 3 F.D F.hD; have := F.hs; omega

/-- The rate: `|G| ≤ k`, from `n (k_A - k_B)² ≤ k Δ²` and `k_A ≠ k_B`. -/
theorem card_le_numLogical (m : ℕ) :
    Fintype.card (F.G m) ≤ (F.qcode m).toStabCode.numLogical := by
  have h := card_mul_sq_le_numLogical (F.cardA m) (F.cardB m) (F.hrank m)
  have hne : ((Module.finrank F2 (F.CA m) : ℤ) - Module.finrank F2 (F.CB m)) ≠ 0 := by
    have := F.hrank_ne m; omega
  have h1 : (1 : ℤ) ≤ ((Module.finrank F2 (F.CA m) : ℤ) - Module.finrank F2 (F.CB m)) ^ 2 := by
    have := sq_pos_of_ne_zero hne; omega
  have hΔ : (0 : ℤ) < ((F.s ^ 8 : ℕ) : ℤ) ^ 2 := by
    have := F.s_pos
    positivity
  have h2 : ((Fintype.card (F.G m) : ℕ) : ℤ) * ((F.s ^ 8 : ℕ) : ℤ) ^ 2 ≤
      ((code (F.CA m) (F.CB m)).toStabCode.numLogical : ℤ) * ((F.s ^ 8 : ℕ) : ℤ) ^ 2 := by
    refine le_trans ?_ h
    push_cast
    exact le_mul_of_one_le_right (by positivity) h1
  have := le_of_mul_le_mul_right h2 hΔ
  exact_mod_cast this

theorem numLogical_le_blockLen (m : ℕ) : (F.qcode m).toStabCode.numLogical ≤ F.blockLen m := by
  have h := (F.qcode m).numLogical_toStabCode_add
  rw [F.card_qubits m] at h
  omega

theorem finrank_productCode_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (C₁ : LinearCode F2 ι₁) (C₂ : LinearCode F2 ι₂) :
    Module.finrank F2 (productCode C₁ C₂) ≤ Fintype.card ι₁ * Fintype.card ι₂ := by
  calc Module.finrank F2 (productCode C₁ C₂) ≤ Module.finrank F2 (ι₁ × ι₂ → F2) :=
        Submodule.finrank_le _
    _ = Fintype.card ι₁ * Fintype.card ι₂ := by simp

theorem card_A_mul_card_B (m : ℕ) : (F.A m).card * (F.B m).card = F.s ^ 16 := by
  rw [F.cardA, F.cardB]; ring

theorem finrank_le (m : ℕ) {C₁ : LinearCode F2 (F.A m)} {C₂ : LinearCode F2 (F.B m)} :
    Module.finrank F2 (productCode C₁ C₂) ≤ F.s ^ 16 := by
  have := finrank_productCode_le C₁ C₂
  simp only [Fintype.card_coe] at this
  rw [← F.card_A_mul_card_B m]; exact this

/-- **Quantum Tanner codes as a constant-rate CSS LDPC family**: checks of weight `s¹⁶`, every
qubit in at most `2 s¹⁶` checks of each type, at most `2 n` checks of each type, rate at least
`1 / s¹⁶`, and distance larger than `s² |G| / (4 D)`, which is linear in `n = s¹⁶ |G|`. -/
noncomputable def toCSSLDPCFamily : CSSLDPCFamily where
  Q m := Sq (F.A m) (F.B m)
  Cp m := (Bool × F.G m) × Fin (Module.finrank F2 (productCode (F.CA m) (F.CB m)))
  Cb m := (Bool × F.G m) × Fin (Module.finrank F2 (productCode (F.CA m).dual (F.CB m).dual))
  Op m := Fin (Module.finrank F2 (F.qcode m).C_Z.dual)
  Ob m := Fin (Module.finrank F2 (F.qcode m).C_X.dual)
  Pp m := (F.qcode m).zDistProblem (hX (F.CA m) (F.CB m))
  Pb m := (F.qcode m).xDistProblem (hZ (F.CA m) (F.CB m))
  n := F.blockLen
  k m := (F.qcode m).toStabCode.numLogical
  d := F.dist
  r := F.s ^ 16
  c := 2 * F.s ^ 16
  hrowp m j := by
    rw [CSSCode.zDistProblem_H, ← F.card_A_mul_card_B m]
    exact hammingNorm_row_chkMat_le _ _ _ isChart_00 isChart_11 j
  hcolp m q := by
    rw [CSSCode.zDistProblem_H]
    exact (hammingNorm_col_chkMat_le _ _ _ q).trans (Nat.mul_le_mul_left _ (F.finrank_le m))
  hrowb m j := by
    rw [CSSCode.xDistProblem_H, ← F.card_A_mul_card_B m]
    exact hammingNorm_row_chkMat_le _ _ _ isChart_10 isChart_01 j
  hcolb m q := by
    rw [CSSCode.xDistProblem_H]
    exact (hammingNorm_col_chkMat_le _ _ _ q).trans (Nat.mul_le_mul_left _ (F.finrank_le m))
  C_c := 2
  hC_c := zero_le_two
  card_Q m := (F.card_qubits m).le
  card_Cp m := by
    rw [card_rows]
    have := F.finrank_le m (C₁ := F.CA m) (C₂ := F.CB m)
    have h : 2 * Fintype.card (F.G m) * Module.finrank F2 (productCode (F.CA m) (F.CB m)) ≤
        2 * F.blockLen m := by
      rw [blockLen, mul_assoc 2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    exact_mod_cast h
  card_Cb m := by
    rw [card_rows]
    have := F.finrank_le m (C₁ := (F.CA m).dual) (C₂ := (F.CB m).dual)
    have h : 2 * Fintype.card (F.G m) *
        Module.finrank F2 (productCode (F.CA m).dual (F.CB m).dual) ≤ 2 * F.blockLen m := by
      rw [blockLen, mul_assoc 2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    exact_mod_cast h
  distp m := ((F.qcode m).distGE_zDistProblem_iff (ofGenerator_hX _ _) _).2
    (CSSCode.distGE_toStabCode_iff.1 (F.distGE m)).2
  distb m := ((F.qcode m).distGE_xDistProblem_iff (ofGenerator_hZ _ _) _).2
    (CSSCode.distGE_toStabCode_iff.1 (F.distGE m)).1
  hd_pos m := Nat.le_add_left _ _
  R := 1 / (F.s : ℝ) ^ 16
  hR_pos := by have := F.s_pos; positivity
  hk_pos m := lt_of_lt_of_le Fintype.card_pos (F.card_le_numLogical m)
  hk_le_n := F.numLogical_le_blockLen
  rate_ge m := by
    have hs : (0 : ℝ) < (F.s : ℝ) ^ 16 := by have := F.s_pos; positivity
    have h : (Fintype.card (F.G m) : ℝ) ≤ (F.qcode m).toStabCode.numLogical := by
      exact_mod_cast F.card_le_numLogical m
    simp only [blockLen, Nat.cast_mul, Nat.cast_pow]
    rw [one_div, ← mul_assoc, mul_comm _ (Fintype.card (F.G m) : ℝ), mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one]
    exact h
  d_growth := by
    have hn : Filter.Tendsto F.blockLen Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right _ (by
        have := F.s_pos; positivity)) F.card_tendsto
    refine ConstantOverhead.tendsto_div_log_of_rpow_le
      (c_d := 1 / (4 * F.D * F.s ^ 14 : ℝ)) (α := 1)
      (by have := F.s_pos; have := F.hD; positivity) one_pos hn fun m => ?_
    rw [Real.rpow_one]
    have hD0 : 0 < 4 * F.D := by have := F.hD; omega
    have hlt := Nat.lt_div_mul_add (a := F.s ^ 2 * Fintype.card (F.G m)) hD0
    have hlt' : ((F.s ^ 2 * Fintype.card (F.G m) : ℕ) : ℝ) <
        ((F.s ^ 2 * Fintype.card (F.G m) / (4 * F.D) + 1 : ℕ) : ℝ) * (4 * F.D : ℕ) := by
      exact_mod_cast (by rw [add_mul, one_mul]; exact hlt)
    have hs : (0 : ℝ) < (F.s : ℝ) ^ 14 := by have := F.s_pos; positivity
    have hD' : (0 : ℝ) < (4 * F.D : ℕ) := by exact_mod_cast hD0
    simp only [dist, blockLen]
    push_cast at hlt' hD' ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have e : (Fintype.card (F.G m) : ℝ) * (F.s : ℝ) ^ 16 =
        (F.s : ℝ) ^ 14 * ((F.s : ℝ) ^ 2 * Fintype.card (F.G m)) := by ring
    rw [e]
    calc (F.s : ℝ) ^ 14 * ((F.s : ℝ) ^ 2 * Fintype.card (F.G m))
        ≤ (F.s : ℝ) ^ 14 * (((F.s ^ 2 * Fintype.card (F.G m) / (4 * F.D) : ℕ) : ℝ) + 1) *
            (4 * F.D) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlt'.le hs.le
      _ = _ := by ring
  k_tendsto := Filter.tendsto_atTop_mono F.card_le_numLogical F.card_tendsto
  γ := F.γ
  hγ_ge := F.hγ_ge
  jump_le m := by
    simp only [blockLen, Nat.cast_mul, Nat.cast_pow]
    have := F.jump_le m
    have hs : (0 : ℝ) ≤ (F.s : ℝ) ^ 16 := by positivity
    nlinarith

/-- **Constant-overhead fault tolerance with quantum Tanner codes** (Gottesman's theorem with
both sectors and hook errors, instantiated with the good codes of Leverrier–Zémor). Below the
positive threshold `F.toCSSLDPCFamily.cssThreshold S`, every sufficiently wide polynomial-depth
computation runs at spatial overhead `2 κ s¹⁶` within total variation `ε` of ideal under circuit
noise on the extraction circuits of both types of checks. -/
theorem quantumTanner_constant_overhead (T S : ℕ) {κ : ℕ} {p A β ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < F.toCSSLDPCFamily.cssThreshold S) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, (F.qcode m).toStabCode.numLogical ≤ W ∧
        ((F.toCSSLDPCFamily.spacetimeFamily T).physQubits κ m W : ℝ) ≤
          (2 * (κ : ℝ) * (F.s : ℝ) ^ 16) * (W : ℝ) ∧
        (F.toCSSLDPCFamily.spacetimeFamily T).totalFail m W D
          (spRate (secK (F.s ^ 16) (2 * F.s ^ 16) S) (2 * secM (F.s ^ 16) (2 * F.s ^ 16)) p) ≤
          ε := by
  obtain ⟨W₀, hW₀, h⟩ := CSSLDPCFamily.css_constant_overhead_threshold
    (F := F.toCSSLDPCFamily) T S (κ := κ) hp0 hp hA hβ hε
  refine ⟨W₀, hW₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hphys, hfail, -⟩ := h W D hW hD
  have hrate : 2 * (κ : ℝ) / F.toCSSLDPCFamily.R = 2 * (κ : ℝ) * (F.s : ℝ) ^ 16 := by
    change 2 * (κ : ℝ) / (1 / (F.s : ℝ) ^ 16) = _
    rw [div_div_eq_mul_div, div_one]
  rw [hrate] at hphys
  exact ⟨m, hk, hphys, hfail⟩

end QuantumTannerFamily
