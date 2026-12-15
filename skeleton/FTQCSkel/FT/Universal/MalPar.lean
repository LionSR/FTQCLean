/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.MalTower
import FTQCLean.FT.Universal.ParBook

/-!
# Theorem 10.4 with wait locations below the threshold of eq. (14.61)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 in the circuit
model of Definition 10.1, with the threshold of Theorem 14.7 and eq. (14.61) (p. 273),
Sections 13.5, 14.7.2 and 15.5.1.

`FProg.threshold_gateSet_wait` and `FProg.threshold_wait_quadratic` hold below
`wThreshold = 1 / (2 C(1363, 2) · 1836 ^ 2) ≈ 1.6 · 10⁻¹³`. This file restates them below the
two-type threshold `thrW ≥ 3.381 · 10⁻¹³` (`MalTower`): the ordinary locations below the
threshold `1 / W_mal` of eq. (14.61) for the refined malignant pairs, the injections below the
threshold `1 / 105` of eq. (14.61) for the distillation. The constant `K` of the size bound now
depends on `p`: as `p` approaches the threshold the levels and the rounds of distillation
needed grow without bound. The book allows this: its overhead depends on `p / p_T`
(Theorem 10.4, Section 14.7.2).

## Main definitions

* `FProg.errWm`: the error bound at `r` rounds and level `l` with the refined counts.

## Main statements

* `FProg.statDist_ftNoisyW_le_mal`, `FProg.exists_rl_wBound_mal`: the error, and the choice of
  `r` and `l` for a fixed `p` below `thrW`.
* `FProg.wThreshold_lt_thrW`: the new threshold is larger than `wThreshold`.
* `FProg.threshold_cliffordT_wait_mal`, `FProg.threshold_gateSet_wait_mal`,
  `FProg.threshold_wait_quadratic_mal`: Theorem 10.4 with wait locations below `thrW`.

## Remarks on the book

**Scope restriction (threshold):** the threshold is the two-type threshold `thrW` of `MalTower`
with its restrictions (refined pairs instead of minimal malignant sets, the factor `1836 ^ 2`
for wait locations, one count for every exRec type, a closed-form bound on the injection rate).
The other restrictions are those of `FProg.threshold_wait_quadratic`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Theorem 14.7 and eq. (14.61), Sections 14.7.2 and 15.5.1.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The error bound at `r` rounds and the level `l`, refined counts**, for a word of `k` gates
on `m` qubits at the rate `p`: `2 N ^ 2 (W_mal p) ^ (2 ^ l) / W_mal` for the
`N = 56 · 15 ^ r k + 7 m + 3` locations of the program, each preceded by at most `2 N` wait
locations, and the error `√X + X / 2` of the distilled magic states,
`X = k 105 ^ (2 ^ r - 1) (injW p) ^ (2 ^ r)`. -/
noncomputable def errWm (p : ℝ) (r l k m : ℕ) : ℝ :=
  2 * (locU r k m : ℝ) ^ 2 * (1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l) +
    (√(k * (105 ^ (2 ^ r - 1) * injW p ^ 2 ^ r)) +
      k * (105 ^ (2 ^ r - 1) * injW p ^ 2 ^ r) / 2)

/-- The bound on the injection rate is nonnegative below `1 / W_mal`. -/
theorem injW_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / (wMal : ℝ)) : 0 ≤ injW p := by
  have hw : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  have h : 0 < 1 - (wMal : ℝ) * p := by
    rw [lt_div_iff₀ hw] at hp
    linarith
  rw [injW_eq]
  positivity

/-- **The threshold of eq. (14.61) is larger than `wThreshold`**:
`1 / (2 C(1363, 2) · 1836 ^ 2) < 3381 · 10⁻¹⁶ ≤ thrW`. -/
theorem wThreshold_lt_thrW : wThreshold < thrW := by
  refine lt_of_lt_of_le ?_ le_thrW
  rw [wThreshold, wC_eq]
  norm_num

/-- **The error at `r` rounds and the level `l`, below the threshold of eq. (14.61)**: as
`statDist_ftNoisyW_le`, below `thrW`, with the bound `errWm`. -/
theorem statDist_ftNoisyW_le_mal (gl : List (RGate ι)) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thrW) {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errWm p r l gl.length (Fintype.card ι) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_ftW gl r l) ν
  have hC : (0 : ℝ) < wMal := by rw [wMal_eq]; norm_num
  obtain ⟨hp1, -⟩ := lt_of_lt_thrW hp0 hp
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_wtower_mal (uSched gl r) (isSched_uSched gl r)
    (isFull_uSched gl r) hp0 hp1 l ν' fun L => by rw [hr]; exact hν L
  set N₀ := (progKs (wordCirc gl r)
    (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 with hN₀
  set q : ℝ := injW p with hq
  set δ : ℝ := 1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l with hδ
  have hq0 : 0 ≤ q := injW_nonneg hp0 hp1
  have hδ0 : 0 ≤ δ := by positivity
  have hD : ∀ j, (uProg gl r).wlen (fun j => j.val) j ≤ 2 * N₀ := fun j =>
    ((uProg gl r).wlen_le _ j).trans (by have := j.isLt; omega)
  have hrr : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq0, hδ0]
  obtain ⟨ν₁, ho₁, hr₁⟩ := QSpec.profileReduces_wfill (uProg gl r) (fun j => j.val) hD I hrr
    ν₀ hr₀
  have h := statDist_prog_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (plain_wordCirc gl r) hq0 (by positivity : (0 : ℝ) ≤ 2 * N₀ * δ) ν₁ fun L => by
      refine (hr₁ L).trans (le_of_eq ?_)
      change (fun b => if b then q else ((2 * N₀ : ℕ) : ℝ) * δ) ((uProg gl r).injKind L) =
        if (uProg gl r).injKind L = true then q else 2 * N₀ * δ
      cases (uProg gl r).injKind L <;> simp
  have hw : wordLaw gl = (ccirc gl.get).adaptLaw (embed (cmag gl.get).ι sigmaT) :=
    (adaptLaw_ccirc_word gl).symm
  rw [Fac.dep_depth, ← hw] at h
  refine le_of_eq_of_le (congrArg (fun d => statDist d (wordLaw gl))
    (ho₁.trans (ho₀.trans ho)).symm) ?_
  have hk : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := by
    exact_mod_cast card_TIdx_le gl.get
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  have hN : (N₀ : ℝ) ≤ locU r gl.length (Fintype.card ι) := by
    exact_mod_cast length_uProg_le gl r
  have hN' : (N₀ : ℝ) * (2 * N₀ * δ) ≤ 2 * (locU r gl.length (Fintype.card ι) : ℝ) ^ 2 * δ := by
    have := mul_le_mul hN hN (Nat.cast_nonneg _) (by positivity)
    nlinarith
  unfold errWm
  refine le_trans h (add_le_add hN'
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

/-- **The number of distillation rounds below the threshold of eq. (14.61), in logs**:
`y = max 1 (log (min 1 (ε² / 16) / (k + 1)) / log (105 injW p))`. -/
noncomputable def yWm (p ε : ℝ) (k : ℕ) : ℝ :=
  max 1 (Real.log (min 1 (ε ^ 2 / 16) / (k + 1)) / Real.log (105 * injW p))

/-- **The locations of the program below the threshold of eq. (14.61), bounded in logs**:
`840 y⁴ k + 7 m + 3`, `y = yWm p ε k`. -/
noncomputable def lbWm (p ε : ℝ) (k m : ℕ) : ℝ := 840 * yWm p ε k ^ 4 * k + 7 * m + 3

/-- **The number of levels below the threshold of eq. (14.61), in logs**, for `L` locations:
`x = max 1 (log (W_mal ε / (4 L²)) / log (W_mal p))`. -/
noncomputable def xWm (p ε L : ℝ) : ℝ :=
  max 1 (Real.log ((wMal : ℝ) * ε / (4 * L ^ 2)) / Real.log ((wMal : ℝ) * p))

-- SKEL unit=g14.u147_book size=M route=exists_rl_wChoice with W_mal p < 1, 105 injW p < 1
/-- **The choice of the rounds and the level below the threshold of eq. (14.61)**: as
`exists_rl_wChoice`, for `0 < p < thrW`, with the contraction `W_mal p < 1` of the ordinary
rate and `105 injW p < 1` of the distillation (`lt_of_lt_thrW`). -/
theorem exists_rl_wChoice_mal (k m : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp : p < thrW)
    (hε : 0 < ε) :
    ∃ r l : ℕ, errWm p r l k m ≤ ε ∧
      (1836 * 459 : ℝ) ^ l * (locU r k m : ℝ) ^ 2 ≤
        842724 * xWm p ε (lbWm p ε k m) ^ 20 * lbWm p ε k m ^ 2 := by
  sorry

-- SKEL unit=g14.u147_book size=L route=exists_rl_wChoice_mal; x, y ≤ c(p) log (2 + T / ε)
/-- **The choice of the rounds and the level below the threshold of eq. (14.61)**: for a rate
`p` below `thrW` there is a constant `K` (depending on `p`) such that, for every word of `k`
gates on `m ≥ 1` qubits and every `ε > 0`, there are `r` and `l` with size bound
`(1836 · 459) ^ l (56 · 15 ^ r k + 7 m + 3) ^ 2` at most `K T ^ 2 log (2 + T / ε) ^ 28`,
`T = k + 2 m`, and, when `ε < 1`, with `errWm` at most `ε`. -/
theorem exists_rl_wBound_mal {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thrW) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k m : ℕ), 0 < m → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
      (ε < 1 → errWm p r l k m ≤ ε) ∧
      (1836 * 459 : ℝ) ^ l * (locU r k m : ℝ) ^ 2 ≤ wBound K 28 (k + 2 * m) ε := by
  sorry

/-- **The threshold theorem with wait locations for Clifford + `T` words, below the threshold
of eq. (14.61)**: as `threshold_cliffordT_wait`, for every rate `p < thrW`, with a constant `K`
depending on `p`.

**Scope restriction:** as `threshold_wait_quadratic_mal`. -/
theorem threshold_cliffordT_wait_mal :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤ wBound K 28 (gl.length + 2 * Fintype.card ι) ε := by
  intro p hp0 hp
  obtain ⟨K, hK0, hK⟩ := exists_rl_wBound_mal hp0 hp
  refine ⟨K, hK0, fun {ι} _ _ _ gl ε hε => ?_⟩
  obtain ⟨r, l, hb, hs⟩ := hK gl.length (Fintype.card ι) Fintype.card_pos hε
  refine ⟨r, l, isSched_ftW gl r l, isFull_ftW gl r l, fun ν hν => ?_,
    (ftSizeW_le gl r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_ftNoisyW_le_mal gl r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans h

/-- **The threshold theorem with wait locations for circuits over a finite gate set, below the
threshold of eq. (14.61)**: as `threshold_gateSet_wait`, for every rate `p < thrW`, with a
constant `K` depending on `p`.

**Scope restriction:** as `threshold_wait_quadratic_mal`, and ideal circuits without
intermediate measurements. -/
theorem threshold_gateSet_wait_mal {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤ wBound K 36 (c.length + 2 * Fintype.card ι) ε := by
  intro p hp0 hp
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_cliffordT_wait_mal hp0 hp
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨K, -, hK⟩ := wBound_comp hK₁ hK₂
  refine ⟨K, fun {ι} _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, herr, hsize⟩ := h₁ gl (half_pos hε)
  refine ⟨gl, r, l, hS, hF, fun ν hν => ?_,
    hsize.trans (hK c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

/-- **The threshold theorem for the basic model of fault tolerance below the threshold of
eq. (14.61)** (Gottesman, Theorem 10.4 with Theorem 14.7), in the circuit model of
Definition 10.1: as `threshold_wait_quadratic`, for every rate `p` below the two-type threshold
`thrW ≥ 3.381 · 10⁻¹³` of eq. (14.61) (`le_thrW`), with a constant `K` depending on `p`.

**Scope restriction:** the threshold is `thrW` of `MalTower` (refined malignant pairs, the
factor `1836 ^ 2` for wait locations, one count for all exRec types, a closed-form bound on the
injection rate); otherwise as `threshold_wait_quadratic`. -/
theorem threshold_wait_quadratic_mal {G : Type} [Finite G] {κ lam : G → Type}
    [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Finite (lam g)]
    (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∀ {p : ℝ}, 0 ≤ p → p < thrW → ∃ K : ℝ,
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : MCircuit κ lam ι R) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate (ι ⊕ R))) (r l : ℕ),
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (mLaw V c.instrs) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤
            wBound K 36 (c.instrs.length + 2 * (Fintype.card ι + Fintype.card R)) ε := by
  classical
  intro p hp0 hp
  have : ∀ g, Fintype (lam g) := fun g => Fintype.ofFinite (lam g)
  obtain ⟨K, hK⟩ := threshold_gateSet_wait_mal (deferU V) hp0 hp
  refine ⟨K, fun {ι R} _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, r, l, hS, hF, herr, hsize⟩ := hK (c.instrs.map defer) hε
  refine ⟨gl, r, l, hS, hF, fun ν hν => ?_, ?_⟩
  · rw [mLaw_eq_gateSetLaw]
    exact herr ν hν
  · rwa [List.length_map, Fintype.card_sum] at hsize

end FProg

end MemTower

end HilbertMB
