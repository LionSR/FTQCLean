/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.CSS
import FTQCLean.Classical.LDPC.Random

/-!
# Unconditional constant overhead from hypergraph products of random LDPC codes

The constant-overhead theorems for hypergraph-product codes
(`ConstantOverhead.hgp_constant_overhead_threshold`,
`ConstantOverhead.ClassicalExpanderFamily.hgp_css_constant_overhead`) take a
`ClassicalExpanderFamily`. That is a sequence of classical LDPC codes with bounded row and column
weights, constant rate, and linear distance for both `ker H` and `ker Hᵀ`. This file builds one
(`ConstantOverhead.randomLDPC`). Its codes are `(8, 16)`-regular Gallager codes on `16 (m + 1)` bits
with `8 (m + 1)` checks, chosen among the good configurations, which exist by
`LinearCode.exists_good_config`. They have rate at least `1 / 2` and distance at least
`16 (m + 1) / 200 + 1`, for `H` and for `Hᵀ`.

So the hypergraph-product route to constant-overhead fault tolerance (Gottesman; Tillich–Zémor
codes) holds with no hypothesis on the codes (`ConstantOverhead.randomLDPC_constant_overhead`,
`ConstantOverhead.randomLDPC_css_constant_overhead`).

## References

* D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, arXiv:1310.2984.
* J.-P. Tillich and G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to `n^{1/2}`*, arXiv:0903.0566.
* R. G. Gallager, *Low-density parity-check codes*, 1963.
-/

open Finset Matrix LinearCode ConstantOverheadCSS

namespace ConstantOverhead

theorem exists_good_config_succ (m : ℕ) :
    ∃ σ : Fin (16 * (m + 1)) × Fin 8 ≃ Fin (8 * (m + 1)) × Fin 16,
      (∀ x : Fin (16 * (m + 1)) → F2, x ≠ 0 → hammingNorm x < ldpcDist (m + 1) →
        ldpcCheck σ *ᵥ x ≠ 0) ∧
      (∀ y : Fin (8 * (m + 1)) → F2, y ≠ 0 → hammingNorm y < ldpcDist (m + 1) →
        ldpcCheck σ.symm *ᵥ y ≠ 0) :=
  exists_good_config (Nat.le_add_left 1 m)

/-- The configuration chosen at index `m`. -/
noncomputable def randomConfig (m : ℕ) : Fin (16 * (m + 1)) × Fin 8 ≃ Fin (8 * (m + 1)) × Fin 16 :=
  (exists_good_config_succ m).choose

theorem randomConfig_spec (m : ℕ) :
    (∀ x : Fin (16 * (m + 1)) → F2, x ≠ 0 → hammingNorm x < ldpcDist (m + 1) →
        ldpcCheck (randomConfig m) *ᵥ x ≠ 0) ∧
      (∀ y : Fin (8 * (m + 1)) → F2, y ≠ 0 → hammingNorm y < ldpcDist (m + 1) →
        ldpcCheck (randomConfig m).symm *ᵥ y ≠ 0) :=
  (exists_good_config_succ m).choose_spec

/-- The code checked by a `M × N` matrix has dimension at least `N - M`. -/
theorem sub_le_finrank_ofCheck {M N : ℕ} (H : Matrix (Fin M) (Fin N) F2) :
    N - M ≤ Module.finrank F2 (ofCheck H) := by
  have h := finrank_ofCheck_add_rank H
  have hr : H.rank ≤ M := by
    have := Matrix.rank_le_card_height H
    rwa [Fintype.card_fin] at this
  rw [Fintype.card_fin] at h
  omega

theorem le_ldpcDist (t : ℕ) : (1 / 200 : ℝ) * ((16 * t : ℕ) : ℝ) ≤ (ldpcDist t : ℝ) := by
  unfold ldpcDist
  have h : 16 * t < (16 * t / 200 + 1) * 200 := by
    have := Nat.lt_div_mul_add (a := 16 * t) (b := 200) (by norm_num)
    linarith
  have h' : ((16 * t : ℕ) : ℝ) ≤ ((16 * t / 200 + 1 : ℕ) : ℝ) * 200 := by exact_mod_cast h.le
  linarith

/-- **A classical expander family from random LDPC codes**: `(8, 16)`-regular Gallager codes on
`16 (m + 1)` bits, with rate at least `1 / 2` and linear distance for `H` and `Hᵀ`. -/
noncomputable def randomLDPC : ClassicalExpanderFamily where
  M m := 8 * (m + 1)
  N m := 16 * (m + 1)
  H m := ldpcCheck (randomConfig m)
  r₀ := 16
  c₀ := 8
  hr₀_pos := by norm_num
  hc₀_pos := by norm_num
  hrow m := ldpcCheck_rowWeightLe _
  hcol m := ldpcCheck_colWeightLe _
  hM_le_N m := by omega
  R₀ := 1 / 2
  hR₀_pos := by norm_num
  hK_pos m := by
    have := sub_le_finrank_ofCheck (ldpcCheck (randomConfig m))
    omega
  hK_rate m := by
    have h := sub_le_finrank_ofCheck (ldpcCheck (randomConfig m))
    have h' : ((16 * (m + 1) - 8 * (m + 1) : ℕ) : ℝ) ≤
        (Module.finrank F2 (ofCheck (ldpcCheck (randomConfig m))) : ℝ) := by exact_mod_cast h
    have e : ((16 * (m + 1) - 8 * (m + 1) : ℕ) : ℝ) = 1 / 2 * ((16 * (m + 1) : ℕ) : ℝ) := by
      rw [show 16 * (m + 1) - 8 * (m + 1) = 8 * (m + 1) by omega]
      push_cast; ring
    rw [e] at h'
    exact h'
  D m := ldpcDist (m + 1)
  c_D := 1 / 200
  hcD_pos := by norm_num
  hD_pos m := by unfold ldpcDist; omega
  hD_le_ker m := (natCast_le_minDist_ofCheck_iff _).2 fun x hx hxw =>
    (randomConfig_spec m).1 x hx hxw
  hD_le_kerT m := by
    rw [ldpcCheck_transpose]
    exact (natCast_le_minDist_ofCheck_iff _).2 fun y hy hyw => (randomConfig_spec m).2 y hy hyw
  hD_linear m := le_ldpcDist (m + 1)
  hN_tendsto := Filter.tendsto_atTop_mono (fun m => by simp only [id]; omega) Filter.tendsto_id
  γ₀ := 2
  hγ₀_ge := by norm_num
  hN_jump m := by
    have : 16 * (m + 1 + 1) ≤ 2 * (16 * (m + 1)) := by omega
    exact_mod_cast this

@[simp] theorem randomLDPC_R₀ : randomLDPC.R₀ = 1 / 2 := rfl

theorem randomLDPC_r₀ : randomLDPC.r₀ = 16 := rfl

theorem randomLDPC_c₀ : randomLDPC.c₀ = 8 := rfl

-- The thresholds below are closed real numbers once `randomLDPC` is unfolded; keep it opaque so
-- that weak head normalization does not evaluate them.
attribute [local irreducible] randomLDPC

/-- **Unconditional constant-overhead fault tolerance** (Gottesman), with hypergraph products of
random `(8, 16)`-regular LDPC codes. Below the Peierls threshold of the family, every
sufficiently wide polynomial-depth circuit runs with total failure probability at most `ε` and
spatial overhead at most `16 κ`. -/
theorem randomLDPC_constant_overhead {κ : ℕ} {p A β ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < peierlsThreshold randomLDPC.hgpΔ) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧
      ∀ W T : ℕ, W₀ ≤ W → (T : ℝ) ≤ A * (W : ℝ) ^ β →
        ∃ m : ℕ,
          (randomLDPC.hgpCode m).toStabCode.numLogical ≤ W ∧
          randomLDPC.toGoodLDPCFamilyX.totalFail m W T p +
            randomLDPC.toGoodLDPCFamilyZ.totalFail m W T p ≤ ε ∧
          (randomLDPC.toGoodLDPCFamilyX.physQubits κ m W : ℝ) ≤ (16 * (κ : ℝ)) * (W : ℝ) := by
  obtain ⟨W₀, hW₀, h⟩ := hgp_constant_overhead_threshold randomLDPC (κ := κ) hp0 hp hA hβ hε
  refine ⟨W₀, hW₀, fun W T hW hT => ?_⟩
  obtain ⟨m, hk, hfail, hphys, -⟩ := h W T hW hT
  refine ⟨m, hk, hfail, ?_⟩
  have e : 4 * (κ : ℝ) / randomLDPC.R₀ ^ 2 = 16 * κ := by rw [randomLDPC_R₀]; ring
  rwa [e] at hphys

set_option maxRecDepth 20000 in
-- The constants of the family are compared numerically.
/-- **Unconditional constant overhead under circuit noise**, both sectors, with hypergraph
products of random `(8, 16)`-regular LDPC codes: below the positive circuit threshold, every
sufficiently wide polynomial-depth computation runs at spatial overhead at most `16 κ`, within
total variation `ε` of ideal. -/
theorem randomLDPC_css_constant_overhead (T S : ℕ) {κ : ℕ} {p A β ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < randomLDPC.toCSSLDPCFamily.cssThreshold S) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hε : 0 < ε) :
    ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, (randomLDPC.hgpCode m).toStabCode.numLogical ≤ W ∧
        ((randomLDPC.toCSSLDPCFamily.spacetimeFamily T).physQubits κ m W : ℝ) ≤
          (16 * (κ : ℝ)) * (W : ℝ) ∧
        (randomLDPC.toCSSLDPCFamily.spacetimeFamily T).totalFail m W D
          (ConstantOverheadCSS.spRate (ConstantOverheadCSS.secK (16 + 8) (max 8 16) S)
            (2 * ConstantOverheadCSS.secM (16 + 8) (max 8 16)) p) ≤ ε := by
  obtain ⟨W₀, hW₀, h⟩ := randomLDPC.hgp_css_constant_overhead T S (κ := κ) hp0 hp hA hβ hε
  rw [randomLDPC_r₀, randomLDPC_c₀] at h
  refine ⟨W₀, hW₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hphys, hfail⟩ := h W D hW hD
  have e : 4 * (κ : ℝ) / randomLDPC.R₀ ^ 2 = 16 * κ := by rw [randomLDPC_R₀]; ring
  rw [e] at hphys
  exact ⟨m, hk, hphys, hfail⟩

set_option maxRecDepth 20000 in
-- The constants of the family are compared numerically.
/-- The circuit threshold of the random LDPC hypergraph-product family is positive. -/
theorem randomLDPC_cssThreshold_pos (S : ℕ) : 0 < randomLDPC.toCSSLDPCFamily.cssThreshold S :=
  randomLDPC.toCSSLDPCFamily.cssThreshold_pos S

end ConstantOverhead
