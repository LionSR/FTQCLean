/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Bridge
import FTQCLean.FT.Universal.PlainComp
import FTQCLean.FT.Universal.JointInput
import FTQCLean.FT.Tower.DistilledRecompose

/-!
# The threshold theorem for universal circuits under block-local CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4, with
Sections 13.3.2 (the `π/8` gadget), 13.4 and 13.5 (distillation of injected magic states), 14.3
(level reduction) and 14.7.5 (the count of locations).

For a Clifford + `T` word on a register and `ε > 0` there is a circuit of the memory model,
starting from physical preparations, which under every adversarial noise of rate at most `p`
with block-local CP faults reproduces the measurement distribution of the word applied to
`|0…0⟩` within `ε`, with a number of locations polylogarithmic in the size of the word over `ε`
per location of the word.

**Scope restriction:** the Steane code with `t = 1`; the memory model of the Clifford chain
(block-local CP faults that see the selected gate, noiseless classical memory and control);
`C(1363, 2) p ≤ 1 / 2` rather than the value of the threshold; the only non-Clifford physical
location is the preparation of `|A⟩`, with phase gates controlled by the memory; the register
starts in an arbitrary pure state not entangled with the environment; the word alphabet is `H`,
`T`, `T†`, `CNOT`, followed by the `Z` measurement of the register.

## Main statements

* `towerSpec_card_le`: the size of a level of the tower.
* `FProg.statDist_uProg_tower_le`: the bound at `r` rounds and level `l`.
* `FProg.exists_rl_polylog`: the choice of the rounds and the level.
* `FProg.threshold_cliffordT`: Theorem 10.4 for Clifford + `T` words.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip

/-- **The size of the level `l` of the tower**: at most `459 ^ l` locations per location. -/
theorem towerSpec_card_le {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
    (A : QSpec Q n Out) : ∀ l, (towerSpec A l).1 + 2 ≤ 459 ^ l * (n + 2)
  | 0 => by simp [towerSpec]
  | l + 1 => by
    have h := towerSpec_succ_le A l
    have ih := towerSpec_card_le A l
    calc (towerSpec A (l + 1)).1 + 2 ≤ 459 * ((towerSpec A l).1 + 2) := h
      _ ≤ 459 * (459 ^ l * (n + 2)) := Nat.mul_le_mul_left _ ih
      _ = 459 ^ (l + 1) * (n + 2) := by ring

namespace FProg

open CSSTower MTower MInj DistillTower MagicRealize CDist CompilingBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The bound at `r` rounds of distillation and the level `l`** (Gottesman, Theorem 10.4 with
Sections 13.4, 13.5 and 14.3): on the level `l` of the tower of the program of a Clifford + `T`
word of `k` gates on `m` qubits, started on any pure state `ψ` of its qubits, adversarial noise
of rate at most `p` with block-local CP faults gives the measurement distribution of the word
on `|0…0⟩` within `N C⁻¹ (C p) ^ (2 ^ l) + √X + X / 2`, `C = C(1363, 2)`,
`N = 56 · 15 ^ r k + 7 m + 3` and `X = k 105 ^ (2 ^ r - 1) (43 p) ^ (2 ^ r)`. -/
theorem statDist_uProg_tower_le (gl : List (RGate ι)) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ((1363).choose 2 : ℝ) * p ≤ 1 / 2) {I : Type} [Fintype I]
    (ψ : (towerQ (WQ gl r) l → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (ν : AdvNoise (((towerSpec (uProg gl r) l).2.withInput ψ hψ).circuit.noisyViewAny
      ((towerSpec (uProg gl r) l).2.withInput ψ hψ).layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out
        (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
      (locU r gl.length (Fintype.card ι) : ℝ) *
          (1 / ((1363).choose 2 : ℝ) * (((1363).choose 2 : ℝ) * p) ^ 2 ^ l) +
        (√(gl.length * (105 ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r)) +
          gl.length * (105 ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r) / 2) := by
  have hR : (towerSpec (uProg gl r) l).2.ResetFirst :=
    resetFirst_towerSpec (resetFirst_prog _ _ : (uProg gl r).ResetFirst) l
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_withInput hR ψ hψ ν
  have hν' : ∀ L, ν'.rate L ≤ p := fun L => by rw [hr]; exact hν L
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_towerSpec (uProg gl r) hp0 hp l ν' hν'
  have hδ : (0 : ℝ) ≤ 1 / ((1363).choose 2 : ℝ) * (((1363).choose 2 : ℝ) * p) ^ 2 ^ l := by
    positivity
  have h := statDist_prog_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (plain_wordCirc gl r) (by positivity : (0 : ℝ) ≤ 43 * p) hδ ν₀ hr₀
  rw [Fac.dep_depth] at h
  rw [← ho, ← ho₀, ← adaptLaw_ccirc_word]
  have hk : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := by
    exact_mod_cast card_TIdx_le gl.get
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r := by positivity
  refine le_trans h (add_le_add (mul_le_mul_of_nonneg_right ?_ hδ)
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  · exact_mod_cast length_uProg_le gl r
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

/-- **The number of distillation rounds, in logs**: `2 ^ r` of this size suffices for `k` magic
states at accuracy `ε`. -/
noncomputable def yU (p ε : ℝ) (k : ℕ) : ℝ :=
  max 1 (Real.log (min 1 (ε ^ 2 / 16) / (k + 1)) / Real.log (4515 * p))

/-- **The locations per unit of tower overhead**: `840 y⁴ k + 7 m + 3` for a word of `k` gates
on `m` qubits. -/
noncomputable def lbU (p ε : ℝ) (k m : ℕ) : ℝ := 840 * yU p ε k ^ 4 * k + 7 * m + 3

/-- **The number of levels, in logs**, for `L` locations per unit of overhead. -/
noncomputable def xU (p ε L : ℝ) : ℝ :=
  max 1 (Real.log (((1363).choose 2 : ℝ) * ε / (2 * L)) /
    Real.log (((1363).choose 2 : ℝ) * p))

theorem one_le_yU (p ε : ℝ) (k : ℕ) : 1 ≤ yU p ε k := le_max_left _ _

theorem one_le_xU (p ε L : ℝ) : 1 ≤ xU p ε L := le_max_left _ _

theorem lbU_pos (p ε : ℝ) (k m : ℕ) : 0 < lbU p ε k m := by
  unfold lbU
  have := one_le_yU p ε k
  positivity

/-- `log₂ 459 ≤ 9`: a level of the tower multiplies the size by at most `x⁹` for
`459 ^ l ≤ 459 x ^ (log₂ 459)`. -/
theorem logb_two_459_le_nine : Real.logb 2 459 ≤ 9 := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
  norm_num

/-- **The choice of the rounds and the level with polylogarithmic cost** (Gottesman,
Section 14.7.5): for `k` gates on `m` qubits, `C(1363, 2) p ≤ 1 / 2` and `ε > 0` there are `r`
and `l` such that the bound of `statDist_uProg_tower_le` is at most `ε` and the size
`459 ^ l (56 · 15 ^ r k + 7 m + 3)` is at most `459 x⁹ L`, `L = lbU`, `x = xU`. -/
theorem exists_rl_polylog (k m : ℕ) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp : ((1363).choose 2 : ℝ) * p ≤ 1 / 2) (hε : 0 < ε) :
    ∃ r l : ℕ,
      (locU r k m : ℝ) *
          (1 / ((1363).choose 2 : ℝ) * (((1363).choose 2 : ℝ) * p) ^ 2 ^ l) +
        (√(k * (105 ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r)) +
          k * (105 ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r) / 2) ≤ ε ∧
      (459 : ℝ) ^ l * locU r k m ≤ 459 * xU p ε (lbU p ε k m) ^ 9 * lbU p ε k m := by
  have hC : ((1363).choose 2 : ℝ) = 928203 := by
    rw [Nat.choose_two_right]
    norm_num
  have hy1 := one_le_yU p ε k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hLb := lbU_pos p ε k m
  have hx1 := one_le_xU p ε (lbU p ε k m)
  rw [hC] at hp ⊢
  rcases hp0.eq_or_lt with rfl | hp0
  · refine ⟨0, 0, by simpa using hε.le, ?_⟩
    have h1 : (locU 0 k m : ℝ) ≤ lbU 0 ε k m := by
      unfold locU lbU
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) hy1) hk]
    have h2 : 1 ≤ 459 * xU 0 ε (lbU 0 ε k m) ^ 9 := by nlinarith [one_le_pow₀ (n := 9) hx1]
    rw [pow_zero, one_mul]
    nlinarith
  -- the rounds of distillation
  have hq0 : 0 < 4515 * p := by positivity
  have hq1 : 4515 * p < 1 := by linarith
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  set δ := min 1 (ε ^ 2 / 16) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨r, hr1, hr2⟩ := DRec.exists_pow_two_pow_le hq0 hq1 (by positivity : 0 < δ / (k + 1))
    (by norm_num : (1 : ℝ) ≤ 15)
  change (15 : ℝ) ^ r ≤ 15 * yU p ε k ^ Real.logb 2 15 at hr2
  have h15 : (15 : ℝ) ^ r ≤ 15 * yU p ε k ^ 4 := by
    refine hr2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by exact_mod_cast DRec.logb_two_fifteen_le_four)
  have hloc : (locU r k m : ℝ) ≤ lbU p ε k m := by
    unfold locU lbU
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h15 hk]
  -- the levels
  set Lb := lbU p ε k m
  have hc0 : 0 < 928203 * p := by positivity
  have hc1 : 928203 * p < 1 := by linarith
  obtain ⟨l, hl1, hl2⟩ := DRec.exists_pow_two_pow_le hc0 hc1
    (by positivity : 0 < 928203 * ε / (2 * Lb)) (by norm_num : (1 : ℝ) ≤ 459)
  have hX : max 1 (Real.log (928203 * ε / (2 * Lb)) / Real.log (928203 * p)) = xU p ε Lb := by
    rw [xU, hC]
  rw [hX] at hl2
  have h459 : (459 : ℝ) ^ l ≤ 459 * xU p ε Lb ^ 9 := by
    refine hl2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast logb_two_459_le_nine)
  refine ⟨r, l, ?_, ?_⟩
  · have t1 : (locU r k m : ℝ) * (1 / 928203 * (928203 * p) ^ 2 ^ l) ≤ ε / 2 := by
      calc (locU r k m : ℝ) * (1 / 928203 * (928203 * p) ^ 2 ^ l)
          ≤ Lb * (1 / 928203 * (928203 * ε / (2 * Lb))) := by gcongr
        _ = ε / 2 := by field_simp
    set X := (k : ℝ) * (105 ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r)
    have hX0 : 0 ≤ X := by positivity
    have hXδ : X ≤ δ := by
      have hle : (105 : ℝ) ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r ≤ (4515 * p) ^ 2 ^ r := by
        calc (105 : ℝ) ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r ≤ 105 ^ 2 ^ r * (43 * p) ^ 2 ^ r :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 105) (Nat.sub_le _ _))
                (by positivity)
          _ = (4515 * p) ^ 2 ^ r := by rw [← mul_pow]; ring
      calc X ≤ k * (δ / (k + 1)) := mul_le_mul_of_nonneg_left (hle.trans hr1) hk
        _ ≤ δ := by
            rw [mul_div_assoc', div_le_iff₀ hk1]
            nlinarith
    have hX1 : X ≤ 1 := hXδ.trans (min_le_left _ _)
    have hsq : √X ≤ ε / 4 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [hXδ.trans (min_le_right _ _)]
    have hXs : X ≤ √X := by
      nlinarith [Real.sq_sqrt hX0, Real.sqrt_nonneg X, Real.sqrt_le_one.mpr hX1]
    linarith
  · calc (459 : ℝ) ^ l * locU r k m ≤ (459 * xU p ε Lb ^ 9) * Lb := by gcongr
      _ = _ := rfl

/-- **The threshold theorem for universal circuits under block-local CP faults** (Gottesman,
Theorem 10.4, with Sections 13.3.2, 13.4, 13.5 and the count of Section 14.7.5). For every
Clifford + `T` word `gl` (`H`, `T`, `T†`, `CNOT`) on the register `ι`, every `ε > 0` and every
`p` with `C(1363, 2) p ≤ 1 / 2`, there are a number `r` of distillation rounds and a level `l`
such that the level `l` of the tower of the program of the word, started on **any** pure state
`ψ` of its qubits, gives under every adversarial noise of rate at most `p` with block-local CP
faults an outcome distribution within `ε` of the measurement distribution of the word applied
to `|0…0⟩`; and it has at most `459 x⁹ L` locations, with
`L = 840 y⁴ k + 7 m + 3`, `y = max 1 (log (min 1 (ε² / 16) / (k + 1)) / log (4515 p))` and
`x = max 1 (log (C ε / (2 L)) / log (C p))` for a word of `k` gates on `m` qubits: a size
`O((k + m) polylog ((k + m) / ε))`, preparations of the raw magic states, factories and EC
gadgets included.

**Scope restriction:** the Steane code with `t = 1`; the memory model (block-local CP faults
seeing the selected gate, noiseless classical memory and control); `C(1363, 2) p ≤ 1 / 2`; the
physical non-Clifford location is the preparation of `|A⟩`; pure initial states of the register,
not entangled with the environment. -/
theorem threshold_cliffordT (gl : List (RGate ι)) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp : ((1363).choose 2 : ℝ) * p ≤ 1 / 2) (hε : 0 < ε) :
    ∃ r l : ℕ,
      (∀ {I : Type} [Fintype I] (ψ : (towerQ (WQ gl r) l → F2) → ℂ)
        (hψ : star ψ ⬝ᵥ ψ = 1)
        (ν : AdvNoise (((towerSpec (uProg gl r) l).2.withInput ψ hψ).circuit.noisyViewAny
          ((towerSpec (uProg gl r) l).2.withInput ψ hψ).layout.blk) I),
        (∀ L, ν.rate L ≤ p) →
        statDist ν.out
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
            ε) ∧
      (((towerSpec (uProg gl r) l).1 + 2 : ℕ) : ℝ) ≤
        459 * xU p ε (lbU p ε gl.length (Fintype.card ι)) ^ 9 *
          lbU p ε gl.length (Fintype.card ι) := by
  obtain ⟨r, l, hb, hs⟩ := exists_rl_polylog gl.length (Fintype.card ι) hp0 hp hε
  refine ⟨r, l, fun ψ hψ ν hν => (statDist_uProg_tower_le gl r l hp0 hp ψ hψ ν hν).trans hb,
    le_trans ?_ hs⟩
  have h1 : (((towerSpec (uProg gl r) l).1 + 2 : ℕ) : ℝ) ≤
      ((459 ^ l * ((progKs (wordCirc gl r)
        (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2) : ℕ) : ℝ) := by
    exact_mod_cast towerSpec_card_le (uProg gl r) l
  refine h1.trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast length_uProg_le gl r

end FProg

end MemTower

end HilbertMB
