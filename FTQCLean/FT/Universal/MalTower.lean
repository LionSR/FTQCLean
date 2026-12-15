/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.TwoTypeFixedPoint
import FTQCLean.FT.ExRec.HilbertMemoryRefinedPairs
import FTQCLean.FT.Universal.ParTower
import FTQCLean.FT.Tower.QuantumTowerBookkeeping

/-!
# The universal tower with wait locations below the threshold of eq. (14.61)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 14.7 with
eq. (14.61) (p. 273), Theorem 14.6, Section 13.5 and Section 15.5.1.

The level reduction of the tower with wait locations (`HilbertMB.MemTower.wtower`) maps the
rates of the ordinary locations and of the injections by `fragStep C_w (20 · 1836) 1`
(`TSpec.profileReduces_next`), with `C_w = C(1363, 2) · 1836 ^ 2` all pairs of locations of the
largest exRec. This file counts the malignant pairs instead by the refined family of
`HilbertMemoryRefinedPairs` (no pair inside one trailing EC):
`W_mal = 877353 · 1836 ^ 2` (`wMal`). The two rates then follow the two-type flow
`MalignantEnumerator.twoStep` with the counts `M_2 = W_mal` of eq. (14.61), and the tower
works below the **two-type threshold** `thrW`: the ordinary rate solves (14.61) for these
counts, `p < 1 / W_mal`, and the bound `injW p` on the injection rate solves (14.61) for the
`105` malignant pairs of the distillation circuit (Section 13.5), `injW p < 1 / 105`.

## Main definitions

* `HilbertMB.MemTower.wMal`: the refined malignant count `877353 · 1836 ^ 2` of a level.
* `HilbertMB.MemTower.injW`: the bound `p (1 + 36721 / (1 - W_mal p))` on the injection rate.
* `HilbertMB.MemTower.thrW`: the two-type threshold of the universal tower.

## Main statements

* `HilbertMB.MemTower.TSpec.profileReduces_next_ref`: one level maps the rates by
  `fragStep W_mal (20 · 1836) 1`.
* `HilbertMB.MemTower.exists_advNoise_wtower_mal`: below `1 / W_mal`, noise of rate `p` on the
  level `l` is noise on the level `0` with the rates `(W_mal p) ^ (2 ^ l) / W_mal` and `injW p`.
* `HilbertMB.MemTower.lt_of_lt_thrW`, `HilbertMB.MemTower.le_thrW`: below `thrW`,
  `W_mal p < 1` and `105 injW p < 1`; and `thrW ≥ 3381 · 10⁻¹⁶`.

## Remarks on the book

**Scope restriction (malignant counts):** the counts are those of
`HilbertMemoryRefinedPairs` (every pair of the exRec outside one trailing EC, not the minimal
malignant sets of Theorem 14.7), multiplied by `1836 ^ 2` for the waits a location stands for
(`QSpec.profileReduces_wfill`), and one count serves every exRec type. The injection exRecs have
malignant singletons (faults of the encoder of the raw state), outside the scope of
Theorem 14.7; their rate is carried by the second component of `twoStep` and bounded by the
closed form `injW`, an upper bound of its limit, so `thrW` is a lower bound of the threshold of
the coupled flow of Section 14.7.6.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 14.7 and eq. (14.61) (pp. 272–273), Section 13.5, Section 15.5.1.
-/

open Finset MalignantEnumerator

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

/-- **The refined malignant count of a Steane level**: `C(1363, 2) - 2 C(226, 2)` pairs
(`QSpec.card_refPairs_le`). -/
def wRef : ℕ := 877353

/-- **The malignant count of a level with wait locations**: the refined count times the square
of the largest number of locations (waits and itself) a location stands for. -/
def wMal : ℕ := wRef * 1836 ^ 2

/-- **The counts of eq. (14.61) of a level with wait locations**: `M_2 = W_mal`, no other sizes. -/
noncomputable abbrev wCounts : ℕ → ℝ :=
  CSSTower.pairCountsOf wMal

/-- **The bound on the injection rate along the tower with wait locations**:
`p (1 + (20 · 1836 + 1) / (1 - W_mal p))` (`injW_eq`). -/
noncomputable def injW (p : ℝ) : ℝ :=
  injLimit wCounts 1 2 (20 * 1836) p

/-- **The two-type threshold of the universal tower with wait locations** (Theorem 14.7 with
injections): the supremum of the rates `p` with `W_mal p < 1` and `105 injW p < 1`. -/
noncomputable def thrW : ℝ :=
  twoThreshold wCounts 1 2 (20 * 1836) (CSSTower.pairCountsOf 105) 1 2

/-- The value `W_mal = 2957465718288`. -/
theorem wMal_eq : (wMal : ℝ) = 2957465718288 := by
  unfold wMal wRef
  norm_num

/-- The counts of a level with wait locations are nonnegative. -/
theorem wCounts_nonneg (r : ℕ) : 0 ≤ wCounts r :=
  CSSTower.pairCountsOf_nonneg (Nat.cast_nonneg _) r

/-- The threshold of eq. (14.61) for the counts of a level is `1 / W_mal`. -/
theorem fixedThreshold_wCounts : fixedThreshold wCounts 1 2 = 1 / (wMal : ℝ) :=
  CSSTower.fixedThreshold_pairCountsOf (by rw [wMal_eq]; norm_num)

/-- The contraction ratio of `c` pairs at `p` is `c p`. -/
theorem ratio_pairCountsOf (c p : ℝ) : ratio (CSSTower.pairCountsOf c) 1 2 p = c * p := by
  unfold ratio
  rw [CSSTower.poly_pairCountsOf]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · field_simp

/-- The closed form of the bound on the injection rate. -/
theorem injW_eq (p : ℝ) : injW p = p * (1 + (20 * 1836 + 1) / (1 - wMal * p)) := by
  rw [injW, injLimit, ratio_pairCountsOf]

/-- The map `fragStep` of the two rates with `t = 1` is the two-type flow of `C` pairs. -/
theorem fragStep_eq_twoStep (C N : ℝ) :
    fragStep C N 1 = twoStep (CSSTower.pairCountsOf C) 1 2 N := by
  funext r b
  cases b <;> simp [fragStep, twoStep, CSSTower.poly_pairCountsOf]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **One level maps the two rates by `fragStep W_mal (20 · 1836) 1`** (Theorem 14.6 with wait
locations, Theorem 14.7 with the refined malignant pairs): as `TSpec.profileReduces_next`, with
the refined count `877353` in place of `C(1363, 2)`. -/
theorem TSpec.profileReduces_next_ref [Nonempty Q] (T : TSpec Q Out)
    (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (T.next.spec.circuit.noisyViewAny T.next.spec.layout.blk)
      (T.spec.circuit.noisyViewAny T.spec.layout.blk) T.next.spec.injKind T.spec.injKind r
      (fragStep (wMal : ℝ) (20 * 1836) 1 r) := by
  intro ν hν
  have hr' : (0 : Bool → ℝ) ≤ fun b => if b then r true else (1836 : ℕ) * r false := by
    intro b
    cases b
    · exact mul_nonneg (by positivity) (hr false)
    · exact hr true
  obtain ⟨ν₁, h1, hν₁⟩ := T.spec.compile.profileReduces_wfill (T.spec.ctime T.time)
    (D := 1836) (QSpec.wlen_compile_le hS hF) I hr ν hν
  obtain ⟨ν₀, h0, hν₀⟩ := T.spec.profileReduces_ref I hr' ν₁ hν₁
  refine ⟨ν₀, h0.trans h1, fun L => (hν₀ L).trans_eq ?_⟩
  have key : fragStep ((877353 : ℕ) : ℝ) ((20 : ℕ) : ℝ) 1
      (fun b => if b then r true else (1836 : ℕ) * r false) =
      fragStep (wMal : ℝ) (20 * 1836) 1 r := by
    unfold wMal wRef
    funext b
    cases b <;> simp only [fragStep, Bool.false_eq_true, ite_false, ite_true, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat] <;> ring
  rw [key]

/-- **Theorem 14.7 for the tower with wait locations, level reduction** (eq. (14.61) with the
refined counts, Section 13.5). If the level `0` is a valid schedule without idle steps and
`p < 1 / W_mal`, noise of rate `p` on the level `l`, wait locations included, is noise on the
level `0` with the rate `(W_mal p) ^ (2 ^ l) / W_mal` at the ordinary locations and `injW p` at
the injections. -/
theorem exists_advNoise_wtower_mal [Nonempty Q] (T : TSpec Q Out) (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < 1 / (wMal : ℝ)) (l : ℕ)
    (ν : AdvNoise ((wtower T l).spec.circuit.noisyViewAny (wtower T l).spec.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (T.spec.circuit.noisyViewAny T.spec.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if T.spec.injKind L = true then injW p
        else 1 / (wMal : ℝ) * ((wMal : ℝ) * p) ^ 2 ^ l := by
  obtain ⟨ν₀, h1, h2⟩ := exists_advNoise_zero_twoStep (M := wCounts) (t := 1) (A := 2)
    (N := 20 * 1836)
    (Nc := fun k => (wtower T k).spec.circuit.noisyViewAny (wtower T k).spec.layout.blk)
    (kind := fun k => (wtower T k).spec.injKind) wCounts_nonneg le_rfl (by norm_num)
    (fun k r hr => by
      rw [← fragStep_eq_twoStep]
      exact (wtower T k).profileReduces_next_ref (isSched_wtower hS k) (isFull_wtower hS hF k)
        I hr)
    hp0 (by rwa [fixedThreshold_wCounts]) l ν hν
  have hs : ∀ l : ℕ, ∑ j ∈ range l, (1 + 1) ^ j + 1 = 2 ^ l := by
    intro l
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ, pow_succ, ← ih]; ring
  have hw : (wMal : ℝ) ≠ 0 := by rw [wMal_eq]; norm_num
  refine ⟨ν₀, h1, fun L => (h2 L).trans_eq ?_⟩
  change (if T.spec.injKind L = true then injW p
    else p * ratio wCounts 1 2 p ^ ∑ j ∈ range l, (1 + 1) ^ j) = _
  rw [ratio_pairCountsOf, ← hs l, pow_succ]
  congr 1
  field_simp

/-- **The two-type threshold of the universal tower is positive.** -/
theorem thrW_pos : 0 < thrW :=
  twoThreshold_pos wCounts_nonneg le_rfl (by norm_num)
    (CSSTower.pairCountsOf_nonneg (by norm_num)) le_rfl

/-- **Below the two-type threshold** both conditions of eq. (14.61) hold: `W_mal p < 1` for the
ordinary locations and `105 injW p < 1` for the distillation of the injected states. -/
theorem lt_of_lt_thrW {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thrW) :
    p < 1 / (wMal : ℝ) ∧ 105 * injW p < 1 := by
  rcases hp0.eq_or_lt with rfl | hp0
  · refine ⟨by rw [wMal_eq]; norm_num, ?_⟩
    rw [injW_eq]
    norm_num
  obtain ⟨-, h1, h2⟩ := (lt_twoThreshold_iff wCounts_nonneg le_rfl (by norm_num) hp0).1 hp
  rw [fixedThreshold_wCounts] at h1
  rw [CSSTower.fixedThreshold_pairCountsOf (by norm_num)] at h2
  refine ⟨h1, ?_⟩
  have h : injW p < 1 / 105 := h2
  linarith

/-- **A lower bound of the two-type threshold**: `thrW ≥ 3381 · 10⁻¹⁶`; at this rate
`W_mal p ≈ 0.99992` and `105 injW p ≈ 0.0161`. -/
theorem le_thrW : (3381 : ℝ) / 10 ^ 16 ≤ thrW := by
  refine le_twoThreshold_of_mem ⟨by norm_num, ?_, ?_⟩
  · rw [fixedThreshold_wCounts, wMal_eq]
    norm_num
  · change injW _ < _
    rw [CSSTower.fixedThreshold_pairCountsOf (by norm_num), injW_eq, wMal_eq]
    norm_num

end MemTower

end HilbertMB
