/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RoutedCP.SharpThreshold
import FTQCLean.FT.SafeSwap.Tower

/-!
# Clifford + `T` words on two lines with safe SWAPs at every level

Gottesman, Sections 13.4, 15.2.2 and 15.2.3. The fault-tolerant circuit of a word over `H`, `T`,
`T†`, `CNOT`: the tower with safe SWAPs (`QSpec.safeFT`) over the program of the word with `r`
rounds of distillation of magic states (`FProg.wordProg`). At a rate of at most
`1 / (2 safeC K)` for every location, exchanges with `K` SWAPs, the bad fault paths have a small
total amplitude for suitable `r` and `l`, with a size polynomial in the size of the word and in
`log (1 / ε)`.

## Main definitions

* `HilbertMB.MemTower.FProg.safeW`: **the fault-tolerant circuit of a word**.
* `HilbertMB.MemTower.FProg.safeThreshold`: the threshold rate `1 / (2 safeC K)`.

## Main statements

* `HilbertMB.MemTower.FProg.isLines_safeW`: it is a circuit on two lines with nearest-neighbour
  `CNOT`s.
* `HilbertMB.MemTower.FProg.sharpClose_safeStep`: the rates of the charged faults at the threshold
  rate.
* `HilbertMB.MemTower.FProg.exists_sharpClose_safeW`: **the choice of the rounds and the level**:
  good fault paths with the outcome law of the word, bad ones with the total amplitude `ε`, and the
  size.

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

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC QHam

/-- **The size bound at a fixed fraction of the error.** -/
theorem exists_routedBound_div {C c : ℝ} (hC : 0 ≤ C) (hc : 1 ≤ c) (d A : ℕ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (T : ℕ) {ε : ℝ}, 0 < ε → routedBound C d A T (ε / c) ≤ routedBound C' d A T ε := by
  have h2 := Real.log_pos one_lt_two
  have h3 := Real.log_nonneg hc
  refine ⟨C * (1 + Real.log c / Real.log 2) ^ A, by positivity, fun T {ε} hε => ?_⟩
  have ht : 0 ≤ (T : ℝ) / ε := by positivity
  have h4 : Real.log (2 + T / (ε / c)) ≤
      (1 + Real.log c / Real.log 2) * Real.log (2 + T / ε) := by
    rw [show (T : ℝ) / (ε / c) = c * (T / ε) by field_simp]
    have h5 : Real.log (2 + c * (T / ε)) ≤ Real.log c + Real.log (2 + T / ε) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have h6 : Real.log c ≤ Real.log c / Real.log 2 * Real.log (2 + T / ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) h3
    linarith
  have h0 : 0 ≤ Real.log (2 + T / (ε / c)) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ (T : ℝ) / (ε / c) := by positivity
    linarith
  unfold routedBound
  calc C * T ^ d * Real.log (2 + T / (ε / c)) ^ A
      ≤ C * T ^ d * ((1 + Real.log c / Real.log 2) * Real.log (2 + T / ε)) ^ A := by gcongr
    _ = _ := by rw [mul_pow]; ring

variable {Adj : ℕ × Bool → ℕ × Bool → Prop} {s : SwapRule} {K : ℕ} {ι : Type} [Fintype ι]
  [DecidableEq ι]

/-- **The program of a word resets every qubit before using it.** -/
theorem resetFirst_wordProg (gl : List (RGate ι)) (r : ℕ) : (wordProg gl r).ResetFirst :=
  QSpec.resetFirst_ofList_resetKs _ _ _ _ _

/-- **The fault-tolerant circuit on two lines with safe SWAPs** (Section 15.2.2) of a Clifford + `T`
word whose register is read at the end: the level `l` of the tower over the program of the word with
`r` rounds of distillation, run one location at a time. The neighbouring columns of the bottom line
are exchanged by the rule `s`. -/
noncomputable def safeW (hs : IsSwapRule Adj s K) (gl : List (RGate ι)) (r l : ℕ) :
    SiteSpec (ℕ × Bool) (Fin (safeWidth (Fintype.card (GQ gl r)) l) × Bool) (ι → F2) :=
  (wordProg gl r).safeFT hs l

/-- **The fault-tolerant circuit of a word is a circuit on two lines** with nearest-neighbour
`CNOT`s. -/
theorem isLines_safeW (hs : IsSwapRule Adj s K) (gl : List (RGate ι)) (r l : ℕ) :
    IsLines Adj (safeW hs gl r l)
      (safeSteps K (baseSteps K (Fintype.card (GQ gl r)) (lenG gl r + 2)) l) :=
  (wordProg gl r).isLines_safeFT hs l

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

/-- The locations charged to the locations of the program of a word, and the size of the level `0`:
at most `100 (K + 1) U ^ 4` for the `U = locU r k m` locations of the program. -/
theorem base_le (K : ℕ) (gl : List (RGate ι)) (r : ℕ) :
    safeM K (Fintype.card (GQ gl r)) (lenG gl r + 2) * (lenG gl r + 2) ≤
        100 * (K + 1) * locU r gl.length (Fintype.card ι) ^ 4 ∧
      baseSteps K (Fintype.card (GQ gl r)) (lenG gl r + 2) * (2 * Fintype.card (GQ gl r)) ≤
        100 * (K + 1) * locU r gl.length (Fintype.card ι) ^ 4 := by
  have h1 := lenG_add_two_le gl r
  have h2 := card_GQ_le gl r
  unfold safeM baseSteps safeLen
  generalize Fintype.card (GQ gl r) = c at *
  generalize lenG gl r = N at *
  generalize locU r gl.length (Fintype.card ι) = U at *
  obtain ⟨V, rfl⟩ : ∃ V, U = V + 2 := ⟨U - 2, by omega⟩
  have hc : c ≤ V + 2 := by omega
  have h3 : 6 * K * c + 1 ≤ 6 * (K + 1) * (V + 2) := by nlinarith [Nat.mul_le_mul_left (6 * K) hc]
  constructor
  · calc (6 * K * c + 1) * (N + 2 + 1) * (4 * c * 2) * (N + 2)
        ≤ 6 * (K + 1) * (V + 2) * (V + 2 + 1) * (4 * (V + 2) * 2) * (V + 2) := by gcongr
      _ ≤ 6 * (K + 1) * (V + 2) * (2 * (V + 2)) * (4 * (V + 2) * 2) * (V + 2) := by
          gcongr
          omega
      _ = 96 * (K + 1) * (V + 2) ^ 4 := by ring
      _ ≤ _ := by gcongr; norm_num
  · calc (1 + (6 * K * c + 1) * (N + 2)) * (2 * c)
        ≤ ((V + 2) * (V + 2) + 6 * (K + 1) * (V + 2) * (V + 2)) * (2 * (V + 2)) := by
          gcongr
          nlinarith
      _ = (14 + 12 * K) * (V + 2) ^ 3 * 1 := by ring
      _ ≤ (100 * (K + 1)) * (V + 2) ^ 3 * (V + 2) := by
          gcongr <;> omega
      _ = _ := by ring

/-- **The choice of the rounds and the level** (Theorem 10.4 with Sections 13.4 and 15.2.3): there
is a constant `C` such that for every word of `k` gates over `H`, `T`, `T†`, `CNOT` on `q ≥ 1`
qubits and `ε > 0` there are `r` and `l` for which the circuit `safeW hs gl r l` has at most
`C T ^ 4 log (2 + T / ε) ^ 45` locations, `T = k + 2 q`, and, when `ε < 1`, its good fault paths
have the outcome law of the word and its bad ones the total amplitude `ε` at the rate
`safeThreshold K` of every location. -/
theorem exists_sharpClose_safeW (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι))
      {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → QSpec.SharpClose.{w} (safeW hs gl r l).spec (fun _ => safeThreshold K)
          (wordLaw gl) ε) ∧
        (((safeW hs gl r l).n + 2 : ℕ) : ℝ) ≤
          routedBound C 4 45 (gl.length + 2 * Fintype.card ι) ε := by
  have hC := safeC_pos K
  obtain ⟨hb1, hb2⟩ := safeC_bounds K
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hJ1 := one_le_safeJ K
  have hC1 : 1 ≤ 20 * safeC K := by linarith
  have hF1 : (1 : ℝ) ≤ safeF K := Nat.one_le_cast.2 (Nat.mul_pos (Nat.succ_pos _) (by norm_num))
  obtain ⟨C₁, hC₁, h₁⟩ := exists_rl_routedBound (C := safeC K) (J := 2 * (2 * safeJ K))
    (B := 100 * (K + 1)) (F := safeF K) (a := 29) (d := 4) (A := 45) (by linarith) (by linarith)
    hF1 (by norm_num) (by linarith) (by linarith) (by exact_mod_cast ha) (by norm_num)
  obtain ⟨C, hC0, h₂⟩ := exists_routedBound_div hC₁ hC1 4 45
  refine ⟨C, hC0, fun {ι} _ _ _ gl {ε} hε => ?_⟩
  have hp0 := safeThreshold_pos K
  have hCp := safeC_mul_safeThreshold K
  have hJp := safeJ_mul_safeThreshold_le K
  have hε₁ : 0 < ε / (20 * safeC K) := by positivity
  obtain ⟨r, l, herr, hsize⟩ := h₁ hp0.le hCp.le gl.length (Fintype.card ι) Fintype.card_pos hε₁
  obtain ⟨hB1, hB2⟩ := base_le K gl r
  refine ⟨r, l, fun h1 => ?_, ?_⟩
  · set p := safeThreshold K with hp
    have hy0 : 0 ≤ 1 / safeC K * (safeC K * p) ^ 2 ^ l := by positivity
    have hω0 : 0 ≤ 2 * safeJ K * p := by positivity
    have hmal : gl.length * malCost r (2 * safeJ K * p) ≤ _ :=
      mul_malCost_le r gl.length hω0 (by linarith)
    have herr' := herr ((div_le_self hε.le hC1).trans_lt h1)
    unfold errRouted at herr'
    have hsqrt := Real.sqrt_nonneg (gl.length *
      (105 ^ (2 ^ r - 1) * (2 * (2 * safeJ K) * p) ^ 2 ^ r))
    have hDy := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hB1) hy0
    push_cast at hDy
    refine QSpec.SharpClose.safeBase_tower (resetFirst_wordProg gl r) hs hp0.le hCp.le
      (by linarith) l (sharpClose_safeStep (sharpClose_wordProg.{w} gl r) hε h1 hy0 ?_)
    push_cast
    linarith
  · refine le_trans ?_ (hsize.trans (h₂ _ hε))
    have h3 := (size_safeTower_le ((wordProg gl r).isLines_safeBase hs) hs
      (Nat.le_add_right 1 _) l).trans (Nat.mul_le_mul_left _ hB2)
    exact_mod_cast h3

end FProg

end MemTower

end HilbertMB
