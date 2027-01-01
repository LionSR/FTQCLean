/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Pricing.Powers

/-!
# Time and space of extraction

The upper bound is a construction, including the hardware checks and the full quantum
instrument. The lower bound here only uses the zero syndrome on the identity input.
The inequalities are finite-size statements with integer rounding and explicit constants.
-/

open Finset Matrix ConstantOverheadCSS ExtractionSchedule

namespace AtomArray.Transport

variable {params : Params} {u v e s : ℕ}

/-- The smallest multiple of `e` with enough cells in the unpadded square. -/
def bitsPerSide (e N : ℕ) : ℕ := e * Nat.clog (4 ^ e) N

theorem cells_bound (he : 0 < e) {N : ℕ} (hN : 0 < N) :
    N ≤ 4 ^ bitsPerSide e N ∧ 4 ^ bitsPerSide e N ≤ 4 ^ e * N := by
  have hb : 1 < 4 ^ e := Nat.one_lt_pow he.ne' (by decide)
  rw [bitsPerSide, pow_mul]
  refine ⟨Nat.le_pow_clog hb N, ?_⟩
  by_cases h : 1 < N
  · have hq := Nat.clog_pos hb h
    have hp := Nat.pow_pred_clog_lt_self (4 ^ e) h
    calc
      (4 ^ e) ^ Nat.clog (4 ^ e) N =
          (4 ^ e) ^ ((Nat.clog (4 ^ e) N).pred + 1) := by
            exact congrArg (fun j ↦ (4 ^ e) ^ j) (Nat.succ_pred_eq_of_pos hq).symm
      _ ≤ 4 ^ e * N := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ hp.le
  · rw [show N = 1 by omega, Nat.clog_one_right, pow_zero, mul_one]
    exact hb.le

theorem roundTime_pow_le (he : 0 < e) {N : ℕ} (hN : 0 < N) (params : Params) (s S : ℕ) :
    roundTime params (bitsPerSide e N) S (ticks e s) ^ (2 * e) ≤
      roundScale params e s S ^ (2 * e) * (4 ^ e * N) := by
  refine (Nat.pow_le_pow_left (roundTime_le he params s S (Nat.clog (4 ^ e) N)) _).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  let q := Nat.clog (4 ^ e) N
  have hpow : (2 ^ q) ^ (2 * e) = 4 ^ bitsPerSide e N := by
    rw [← pow_mul, show q * (2 * e) = 2 * (e * q) by ring, pow_mul]
    rfl
  rw [hpow]
  exact (cells_bound he hN).2

/-- Upper bounds including the actual schedule, all data maps and the occupied array.
Here `N` counts both data and ancillary atoms. -/
def Realized {Q X Z : Type} [Fintype Q] [Fintype X] [Fintype Z]
    [DecidableEq Q] [DecidableEq X] [DecidableEq Z]
    (params : Params) (u v e s S : ℕ) (HX : Matrix X Q F2) (HZ : Matrix Z Q F2) : Prop :=
  let N := Fintype.card (Wire Q X Z)
  let t := bitsPerSide e N
  ∃ (p : Wire Q X Z → Point) (W : Finset Point) (c : FlatCircuit (Wire Q X Z)) (T : ℕ),
    Function.Injective p ∧ W.card ≤ 72 * (4 ^ e * N) ∧
    Implements params u (fun x ↦ v * x ^ e) W p p c (S * (48 * (t + 1) + 5) + 7) T ∧
    T ^ (2 * e) ≤ roundScale params e s S ^ (2 * e) * (4 ^ e * N) ∧
    Extracts (CSSCode.checkGenerators HX HZ) c .inl .inl 0

variable {Q X Z : Type} [Fintype Q] [Fintype X] [Fintype Z]
  [DecidableEq Q] [DecidableEq X] [DecidableEq Z]
  {HX : Matrix X Q F2} {HZ : Matrix Z Q F2} {S Δ : ℕ}

/-- **Upper bound for an arbitrary measuring schedule**, with no assumption on row weight
or rank. The depth of the abstract schedule is the parameter `S`. -/
theorem Zoned.realize (h : Zoned params) (he : 0 < e) (hs : params.tMove ≤ s)
    (hr : 6 * u * 2 ^ (e - 1) ≤ v * s ^ e)
    (hN : 0 < Fintype.card (Wire Q X Z)) (hXZ : HX * HZᵀ = 0)
    {τX : X → Q → Fin S} {τZ : Z → Q → Fin S} (hm : IsMeasuringCSS HX HZ τX τZ) :
    Realized params u v e s S HX HZ := by
  let t := bitsPerSide e (Fintype.card (Wire Q X Z))
  obtain ⟨hn, hc⟩ := cells_bound he hN
  have hslot : Fintype.card (Wire Q X Z) ≤ Fintype.card (Slot (t + 1)) := by
    rw [show Fintype.card (Slot (t + 1)) = 4 ^ (t + 1) by simp [Slot, ← mul_pow]]
    exact hn.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hslot
  obtain ⟨c, hrun, hex⟩ := (h.array he hs hr t).extraction p hn hXZ hm
  exact ⟨centre p, footprint t, c, _, centre_injective p,
    (card_footprint t).trans (Nat.mul_le_mul_left _ hc), hrun,
    roundTime_pow_le he hN _ _ _, hex⟩

/-- **Uniform CSS LDPC upper bound.** The physical schedule uses `O(Δ log N)` steps,
`O(N)` sites and time `O(Δ N^(1/(2e)))`, with no independence hypothesis on the checks. -/
theorem Zoned.ldpc (h : Zoned params) (he : 0 < e) (hs : params.tMove ≤ s)
    (hr : 6 * u * 2 ^ (e - 1) ≤ v * s ^ e)
    (hN : 0 < Fintype.card (Wire Q X Z)) (hXZ : HX * HZᵀ = 0) (hΔ : 0 < Δ)
    (hX : ∀ i, hammingNorm (HX.row i) ≤ Δ) (hZ : ∀ j, hammingNorm (HZ.row j) ≤ Δ)
    (hx : ∀ q, hammingNorm (HX.col q) ≤ Δ) (hz : ∀ q, hammingNorm (HZ.col q) ≤ Δ) :
    Realized params u v e s (2 * Δ) HX HZ := by
  obtain ⟨_, _, hm⟩ := exists_isMeasuringCSS HX HZ hXZ hΔ le_rfl hX hZ hx hz
  exact h.realize he hs hr hN hXZ hm

variable {A : Type} [Fintype A] [DecidableEq A] {c : Conf A}
  {σ : List (Op A)} {tr : Trace (Machine params A)} {d R : ℕ}

omit [DecidableEq X] [DecidableEq Z] in
/-- The matching converse allows arbitrary extra atoms, layouts and trajectories.
It uses no properties of the particular routing construction. -/
theorem extraction_lower (hXZ : HX * HZᵀ = 0)
    (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    {g f : Q ↪ A} {a : A → F2}
    (hx : Extracts (CSSCode.checkGenerators HX HZ) tr.moments.flatten g f a)
    (hd : (CSSCode.ofCheck HX HZ hXZ).toStabCode.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun x ↦ v * x ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e) :
    u ^ 2 * (CSSCode.ofCheck HX HZ hXZ).toStabCode.numLogical ^ 2 * d ≤
      108 * Fintype.card Q * Fintype.card A * v ^ 2 * tr.totalDur ^ (2 * e) := by
  obtain ⟨T, hT⟩ := hx.projector (CSSCode.ofCheck_isGeneratedBy _ _ hXZ)
  exact syndrome_time_bound hp hs hr g f a T _ hT hd hd' he hm hR hg

end AtomArray.Transport
