/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Rates
import FTQCLean.FT.NearestNeighbor.SafeSwap.Tower

/-!
# The threshold rate with safe SWAPs at every level

Gottesman, Sections 13.4, 15.2.2 and 15.2.3. The threshold rate of the tower with safe SWAPs
(`QSpec.safeRouted`) for exchanges of neighbouring columns by `K` SWAPs is `1 / (2 safeC K)`. At
this rate an injection of a magic state has a small rate at the level `0`, and the faults charged to
the locations of the program of a word give a small total amplitude of the bad fault paths.

* On the lines offset by half a site of Figure 15.1a (`StripNbr`) a safe SWAP runs through a
  triangle and takes `K = 3` SWAPs (`isSwapRule_triangle`); the rate is about `5.7 · 10⁻²⁹`.
* On two neighbouring rows of the square lattice of Figure 15.1b (`RowsNbr`) it runs through a
  square and takes `K = 4` SWAPs (`isSwapRule_square`); the rate is about `3.2 · 10⁻²⁹`.

## Main definitions

* `HilbertMB.MemTower.FProg.safeThreshold`: the threshold rate `1 / (2 safeC K)`.

## Main statements

* `HilbertMB.MemTower.FProg.safeThreshold_three`, `HilbertMB.MemTower.FProg.safeThreshold_four`: the
  two rates.
* `HilbertMB.MemTower.FProg.sharpClose_safeStep`: the rates of the charged faults at the threshold
  rate.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 10.4, Sections 13.4, 15.2.2, 15.2.3; Lemma 15.7.
-/

open Finset

namespace HilbertMB

namespace MemTower

universe w

/-- The bounds at some total amplitude hold at a larger one. -/
theorem QSpec.SharpClose.mono_right {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
    [DecidableEq Out] {A : QSpec Q n Out} {ρ : Fin (n + 2) → ℝ} {ν : Out → ℝ} {e e' : ℝ}
    (h : QSpec.SharpClose.{w} A ρ ν e) (he : e ≤ e') : QSpec.SharpClose.{w} A ρ ν e' := by
  obtain ⟨𝒢, h1, h2⟩ := h
  exact ⟨𝒢, h1, fun V _ _ W hW => (h2 V W hW).trans he⟩

/-- **The constant of the level reduction is large** compared with the factor of the rate of an
injection and with the size of the level `0`. -/
theorem safeC_bounds (K : ℕ) : 10 ^ 8 * safeJ K ≤ safeC K ∧ 10 ^ 20 * ((K : ℝ) + 1) ≤ safeC K := by
  have hM : (3000000 : ℝ) * (K + 1) ≤ safeM K 147 2754 := by
    have h : 3000000 * (K + 1) ≤ safeM K 147 2754 := by
      unfold safeM safeLen
      omega
    exact_mod_cast h
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  unfold safeJ safeN safeC
  constructor <;> nlinarith

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC QHam SafeSwap

variable {K : ℕ}

/-- **The threshold rate** for exchanges of neighbouring columns by `K` safe SWAPs:
`1 / (2 safeC K)`. -/
noncomputable def safeThreshold (K : ℕ) : ℝ := 1 / (2 * safeC K)

theorem safeThreshold_pos (K : ℕ) : 0 < safeThreshold K := by
  have := safeC_pos K
  unfold safeThreshold
  positivity

theorem safeC_mul_safeThreshold (K : ℕ) : safeC K * safeThreshold K = 1 / 2 := by
  have := (safeC_pos K).ne'
  unfold safeThreshold
  field_simp

theorem one_le_safeJ (K : ℕ) : 1 ≤ safeJ K := by
  have := safeN_nonneg K
  unfold safeJ
  linarith

/-- The rate of an injection at the threshold rate is small. -/
theorem safeJ_mul_safeThreshold_le (K : ℕ) : 10 ^ 8 * (safeJ K * safeThreshold K) ≤ 1 / 2 := by
  rw [← safeC_mul_safeThreshold K, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (safeC_bounds K).1 (safeThreshold_pos K).le

/-- **The rates of the charged faults at the threshold rate** `p`: let the good fault paths of a
circuit `A` of `N` locations have the outcome law `ν` and its bad ones the amplitude
`(1 + a) ^ N (1 + malCost r ω) ^ k - 1` at the rates `ω` of the injections and `a` of the other
locations. If `M N y + k malCost r (2 safeJ K p) ≤ ε / (20 safeC K)`, then with `M` faults of rate
`y` charged to every location and one of rate `safeJ K p` to every injection the amplitude is at
most `ε`. -/
theorem sharpClose_safeStep {Q Out : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Out] {n : ℕ}
    {A : QSpec Q n Out} {ν : Out → ℝ} {r k M : ℕ}
    (hA : ∀ {a ω : ℝ}, 0 ≤ a → 0 ≤ ω → QSpec.SharpClose.{w} A
      (fun j => if A.injKind j = true then ω else a) ν
        ((1 + a) ^ (n + 2) * (1 + malCost r ω) ^ k - 1))
    {ε y : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hy0 : 0 ≤ y)
    (h : ((M * (n + 2) : ℕ) : ℝ) * y + k * malCost r (2 * safeJ K * safeThreshold K) ≤
      ε / (20 * safeC K)) :
    QSpec.SharpClose.{w} A (fun j => safeStep M
      (fun b => if b then safeJ K * safeThreshold K else y) (A.injKind j)) ν ε := by
  have hC := safeC_pos K
  have hp0 := safeThreshold_pos K
  have hJp := safeJ_mul_safeThreshold_le K
  have hJp0 : safeThreshold K ≤ safeJ K * safeThreshold K :=
    le_mul_of_one_le_left hp0.le (one_le_safeJ K)
  have hp : safeThreshold K / 10 = 1 / (20 * safeC K) := by
    rw [safeThreshold]
    field_simp
    norm_num
  set p := safeThreshold K
  have hC1 : 1 ≤ 20 * safeC K := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    linarith [(safeC_bounds K).2]
  set ε₁ := ε / (20 * safeC K) with hε₁'
  have hε₁ε : ε₁ ≤ ε / 20 := by
    have : 1 ≤ safeC K := by
      have hK : (0 : ℝ) ≤ K := K.cast_nonneg
      linarith [(safeC_bounds K).2]
    rw [hε₁', div_le_div_iff_of_pos_left hε (by positivity) (by norm_num)]
    linarith
  have hε₁p : ε₁ ≤ p / 10 := by
    rw [hp, hε₁']
    gcongr
  have hJ1 := one_le_safeJ K
  have hω0 : 0 ≤ 2 * safeJ K * p := by positivity
  have hY0 := malCost_nonneg r hω0
  have hk0 : 0 ≤ k * malCost r (2 * safeJ K * p) := by positivity
  have hDy1 : M * y ≤ ε₁ := by
    refine (mul_le_mul_of_nonneg_right ?_ hy0).trans (by linarith :
      ((M * (n + 2) : ℕ) : ℝ) * y ≤ ε₁)
    exact Nat.cast_le.2 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hc1 : (1 + y) ^ M - 1 ≤ 2 * M * y := QHam.one_add_pow_sub_one_le M hy0 (by linarith)
  have hc0 : 0 ≤ (1 + y) ^ M - 1 := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right hy0))
  have hsharp := hA hc0 hω0
  rw [add_sub_cancel, ← pow_mul] at hsharp
  refine (hsharp.anti (fun j => safeStep_nonneg _ ?_ _) fun j => ?_).mono_right ?_
  · rintro (_ | _)
    · exact hy0
    · exact hp0.le.trans hJp0
  · cases A.injKind j with
    | false => exact le_rfl
    | true =>
      simp only [safeStep, Bool.false_eq_true, ite_false, ite_true]
      have h4 : safeJ K * p * ((1 + y) ^ M - 1) ≤ (1 + y) ^ M - 1 :=
        mul_le_of_le_one_left hc0 (by linarith)
      have h5 : (1 + safeJ K * p) * (1 + y) ^ M - 1 =
          safeJ K * p + ((1 + y) ^ M - 1) + safeJ K * p * ((1 + y) ^ M - 1) := by ring
      rw [h5]
      linarith
  · exact (one_add_pow_mul_sub_one_le hy0 hY0 h (by linarith)).trans (by linarith)

/-- **The threshold rate on two offset lines**, about `5.7 · 10⁻²⁹`. -/
theorem safeThreshold_three : safeThreshold 3 = 1 / 17476266772172326387975372800 := by
  norm_num [safeThreshold, safeC, safeM, safeLen]

/-- The factor of the size per level is at most `2 ^ 29` for exchanges by three SWAPs. -/
theorem safeF_three_le : safeF 3 ≤ 2 ^ 29 := by norm_num [safeF, safeLen]

/-- **The threshold rate on two rows of the square lattice**, about `3.2 · 10⁻²⁹`. -/
theorem safeThreshold_four : safeThreshold 4 = 1 / 31063050279274521731689267200 := by
  norm_num [safeThreshold, safeC, safeM, safeLen]

/-- The factor of the size per level is at most `2 ^ 29` for exchanges by four SWAPs. -/
theorem safeF_four_le : safeF 4 ≤ 2 ^ 29 := by norm_num [safeF, safeLen]

end FProg

end MemTower

end HilbertMB
