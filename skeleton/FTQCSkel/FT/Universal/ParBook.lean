/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.BookForm
import FTQCSkel.FT.Universal.ParMeasure
import FTQCSkel.FT.Universal.ParTower

/-!
# The threshold theorem in the circuit model of the book: time steps and wait locations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (threshold
theorem for the basic model of fault tolerance), in the circuit model of Definition 10.1:
locations in time steps, a wait location on every qubit idle at a step (item 3), classical
computation free and flawless, its results controlling later locations (item 5); the noise of
Definition 10.3 with one rate for preparations, gates, wait locations and measurements. The
proof is that of Section 14.7.2, with Section 15.5.1 for the wait locations and
Section 15.1.1 for ideal circuits over other gates.

`FProg.threshold_gateSet` proves the theorem in a sequential model in which idle qubits are
noiseless. This file states it for circuits whose idle qubits carry noisy wait locations:

* the fault-tolerant circuit `FProg.ftW gl r l` is the level `l` of the tower with wait
  locations (`wtower`) of the program of a word, run one location per time step and filled
  with wait locations; it is a valid schedule without idle steps, and the noise acts on every
  one of its locations, wait locations included, with the same rate;
* the ideal circuit may measure qubits before its end and control later gates by the outcomes
  (`FProg.MCircuit`).

## Main definitions

* `FProg.uSched`, `FProg.ftW`, `FProg.ftNoisyW`, `FProg.ftSizeW`: the scheduled program of a
  word, its fault-tolerant circuit, the noisy circuit and its number of locations.
* `FProg.wThreshold`, `FProg.errW`, `FProg.wBound`: the threshold rate, the error bound at `r`
  rounds and level `l`, and the size bound `K T ^ 2 log (2 + T / ε) ^ a`.

## Main statements

* `FProg.statDist_ftNoisyW_le`, `FProg.ftSizeW_le`: the error and the size.
* `FProg.exists_rl_wBound`, `FProg.wBound_comp`: the choice of the rounds and the level.
* `FProg.threshold_cliffordT_wait`, `FProg.threshold_gateSet_wait`: Theorem 10.4 with wait
  locations for Clifford + `T` words and for circuits over a finite gate set.
* `FProg.threshold_wait_quadratic`: Theorem 10.4 with wait locations for ideal circuits with
  intermediate measurements and classically controlled gates.
-/

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The fault-tolerant circuit with wait locations -/

/-- **The program of a word in time steps**: one location of the program per time step, every
qubit carrying a wait location at every step between two of its locations. -/
noncomputable def uSched (gl : List (RGate ι)) (r : ℕ) : TSpec (WQ gl r) (ι → F2) where
  n := (uProg gl r).wn fun j => j.val
  spec := (uProg gl r).wfill fun j => j.val
  time := (uProg gl r).wtime fun j => j.val

theorem isSched_uSched (gl : List (RGate ι)) (r : ℕ) :
    (uSched gl r).spec.IsSched (uSched gl r).time :=
  QSpec.isSched_wfill (uProg gl r).isSched_val

theorem isFull_uSched (gl : List (RGate ι)) (r : ℕ) :
    (uSched gl r).spec.IsFull (uSched gl r).time :=
  QSpec.isFull_wfill (uProg gl r).isSched_val

/-- **The fault-tolerant circuit of a word, with wait locations**: the level `l` of the tower
with wait locations of the scheduled program of the word with `r` rounds of distillation. -/
noncomputable def ftW (gl : List (RGate ι)) (r l : ℕ) :
    TSpec (towerQ (WQ gl r) l) (ι → F2) :=
  wtower (uSched gl r) l

/-- **The fault-tolerant circuit is a circuit in time steps** (Definition 10.1). -/
theorem isSched_ftW (gl : List (RGate ι)) (r l : ℕ) :
    (ftW gl r l).spec.IsSched (ftW gl r l).time :=
  isSched_wtower (isSched_uSched gl r) l

/-- **No qubit of the fault-tolerant circuit is idle** (Definition 10.1, item 3). -/
theorem isFull_ftW (gl : List (RGate ι)) (r l : ℕ) :
    (ftW gl r l).spec.IsFull (ftW gl r l).time :=
  isFull_wtower (isSched_uSched gl r) (isFull_uSched gl r) l

/-- The fault-tolerant circuit resets every qubit before using it. -/
theorem resetFirst_ftW (gl : List (RGate ι)) (r l : ℕ) : (ftW gl r l).spec.ResetFirst :=
  resetFirst_wtower
    (QSpec.resetFirst_wfill (resetFirst_prog _ _ : (uProg gl r).ResetFirst) _) l

/-- **The fault-tolerant circuit with wait locations under noise**: block-local CP faults
seeing the selected gate at every location, wait locations included, its qubits, the
environments of the faults and a reference system starting in an arbitrary joint state. -/
noncomputable def ftNoisyW (gl : List (RGate ι)) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((ftW gl r l).n + 2)) (ι → F2) :=
  (ftW gl r l).spec.noisyJoint (resetFirst_ftW gl r l)

/-- **The number of locations of the fault-tolerant circuit**, wait locations included. -/
noncomputable def ftSizeW (gl : List (RGate ι)) (r l : ℕ) : ℕ :=
  (ftW gl r l).n + 2

/-- **The threshold rate with wait locations**: `p_T = 1 / (2 C_w)`,
`C_w = C(1363, 2) · 1836 ^ 2`. -/
noncomputable def wThreshold : ℝ := 1 / (2 * (wC : ℝ))

/-- **The error bound at `r` rounds and the level `l`**, for a word of `k` gates on `m`
qubits at the rate `p`: `2 N ^ 2 (C_w p) ^ (2 ^ l) / C_w` for the `N = 56 · 15 ^ r k + 7 m + 3`
locations of the program, each preceded by at most `2 N` wait locations, and the error
`√X + X / 2` of the distilled magic states, `X = k 105 ^ (2 ^ r - 1) (73443 p) ^ (2 ^ r)`. -/
noncomputable def errW (p : ℝ) (r l k m : ℕ) : ℝ :=
  2 * (locU r k m : ℝ) ^ 2 * (1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l) +
    (√(k * (105 ^ (2 ^ r - 1) * ((wInj : ℝ) * p) ^ 2 ^ r)) +
      k * (105 ^ (2 ^ r - 1) * ((wInj : ℝ) * p) ^ 2 ^ r) / 2)

/-- **The size bound**: `K T ^ 2 log (2 + T / ε) ^ a` for a circuit of `T` locations and the
accuracy `ε`. -/
noncomputable def wBound (K : ℝ) (a T : ℕ) (ε : ℝ) : ℝ :=
  K * (T : ℝ) ^ 2 * Real.log (2 + T / ε) ^ a

/-- **The error at `r` rounds and the level `l`, with wait locations**: below the threshold
rate, adversarial noise of rate at most `p` on the fault-tolerant circuit of a word, wait
locations included, started in an arbitrary joint state, gives the measurement distribution of
the word on `|0…0⟩` within `errW`. -/
theorem statDist_ftNoisyW_le (gl : List (RGate ι)) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < wThreshold) {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errW p r l gl.length (Fintype.card ι) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_ftW gl r l) ν
  have hC : (0 : ℝ) < wC :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.choose_pos (by norm_num)) (by positivity))
  have hCp : (wC : ℝ) * p ≤ 1 / 2 := by
    unfold wThreshold at hp
    rw [lt_div_iff₀ (by positivity)] at hp
    linarith
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_wtower (uSched gl r) (isSched_uSched gl r)
    (isFull_uSched gl r) hp0 hCp l ν' fun L => by rw [hr]; exact hν L
  set N₀ := (progKs (wordCirc gl r)
    (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 with hN₀
  set q : ℝ := (wInj : ℝ) * p with hq
  set δ : ℝ := 1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l with hδ
  have hq0 : 0 ≤ q := by positivity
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
  unfold errW
  refine le_trans h (add_le_add hN'
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

/-- **The size at `r` rounds and the level `l`**: at most
`(1836 · 459) ^ l (56 · 15 ^ r k + 7 m + 3) ^ 2` locations for a word of `k` gates on `m`
qubits. -/
theorem ftSizeW_le (gl : List (RGate ι)) (r l : ℕ) :
    (ftSizeW gl r l : ℝ) ≤ (1836 * 459) ^ l * (locU r gl.length (Fintype.card ι) : ℝ) ^ 2 := by
  have h1 := wtower_card_le (isSched_uSched gl r) (isFull_uSched gl r) l
  have h2 : (uSched gl r).n + 2 ≤ locU r gl.length (Fintype.card ι) ^ 2 :=
    (uProg gl r).wn_val_le.trans (Nat.pow_le_pow_left (length_uProg_le gl r) 2)
  have h3 : ftSizeW gl r l ≤ (1836 * 459) ^ l * locU r gl.length (Fintype.card ι) ^ 2 :=
    h1.trans (Nat.mul_le_mul_left _ h2)
  exact_mod_cast h3

/-- The constant `C_w = C(1363, 2) · 1836 ^ 2 = 3128875779888`. -/
theorem wC_eq : (wC : ℝ) = 3128875779888 := by
  unfold wC
  rw [Nat.choose_two_right]
  norm_num

/-- Below the threshold rate, `C_w p ≤ 1 / 2`. -/
theorem wC_mul_le_half {p : ℝ} (hp : p < wThreshold) : (wC : ℝ) * p ≤ 1 / 2 := by
  unfold wThreshold at hp
  rw [wC_eq] at hp ⊢
  rw [lt_div_iff₀ (by norm_num)] at hp
  linarith

/-- `log (105 · 73443 p) ≤ -5` below the threshold rate. -/
theorem log_wq_le_neg_five {p : ℝ} (hp0 : 0 < p) (hp : p < wThreshold) :
    Real.log (7711515 * p) ≤ -5 := by
  have h := wC_mul_le_half hp
  rw [wC_eq] at h
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_neg]
  have he : Real.exp 5 ≤ 149 := by
    have h := Real.exp_one_pow 5
    push_cast at h
    rw [← h]
    have := Real.exp_one_lt_d9
    have := Real.exp_pos 1
    calc Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := by gcongr
      _ ≤ 149 := by norm_num
  calc 7711515 * p ≤ 1 / 149 := by linarith
    _ ≤ (Real.exp 5)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos 5) he

/-- `log₂ (1836 · 459) ≤ 20`. -/
theorem logb_two_842724_le : Real.logb 2 842724 ≤ 20 := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
  norm_num

/-- **The number of distillation rounds with wait locations, in logs**:
`y = max 1 (log (min 1 (ε² / 16) / (k + 1)) / log (105 · 73443 p))`. -/
noncomputable def yW (p ε : ℝ) (k : ℕ) : ℝ :=
  max 1 (Real.log (min 1 (ε ^ 2 / 16) / (k + 1)) / Real.log (7711515 * p))

/-- **The locations of the program, bounded in logs**: `840 y⁴ k + 7 m + 3`. -/
noncomputable def lbW (p ε : ℝ) (k m : ℕ) : ℝ := 840 * yW p ε k ^ 4 * k + 7 * m + 3

/-- **The number of levels with wait locations, in logs**, for `L` locations:
`x = max 1 (log (C_w ε / (4 L²)) / log (C_w p))`. -/
noncomputable def xW (p ε L : ℝ) : ℝ :=
  max 1 (Real.log ((wC : ℝ) * ε / (4 * L ^ 2)) / Real.log ((wC : ℝ) * p))

/-- The number `y` of distillation rounds, in logs, is at least `1`. -/
theorem one_le_yW (p ε : ℝ) (k : ℕ) : 1 ≤ yW p ε k := le_max_left _ _

/-- The number `x` of levels, in logs, is at least `1`. -/
theorem one_le_xW (p ε L : ℝ) : 1 ≤ xW p ε L := le_max_left _ _

/-- The bound `840 y⁴ k + 7 m + 3` on the locations is positive. -/
theorem lbW_pos (p ε : ℝ) (k m : ℕ) : 0 < lbW p ε k m := by
  unfold lbW
  have := one_le_yW p ε k
  positivity

/-- **The choice of the rounds and the level with wait locations**: for `0 < p` below the
threshold and `ε > 0` there are `r` and `l` with `errW p r l k m ≤ ε` and size
`(1836 · 459) ^ l (56 · 15 ^ r k + 7 m + 3) ^ 2` at most `842724 x ^ 20 L ^ 2`, `L = lbW`,
`x = xW`. -/
theorem exists_rl_wChoice (k m : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp : p < wThreshold)
    (hε : 0 < ε) :
    ∃ r l : ℕ, errW p r l k m ≤ ε ∧
      (1836 * 459 : ℝ) ^ l * (locU r k m : ℝ) ^ 2 ≤
        842724 * xW p ε (lbW p ε k m) ^ 20 * lbW p ε k m ^ 2 := by
  have hCp := wC_mul_le_half hp
  have hC : (0 : ℝ) < wC := by rw [wC_eq]; norm_num
  have hW : (wInj : ℝ) = 73443 := by norm_num [wInj]
  have hy1 := one_le_yW p ε k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hLb := lbW_pos p ε k m
  have hx1 := one_le_xW p ε (lbW p ε k m)
  -- the rounds of distillation
  have hq0 : 0 < 7711515 * p := by positivity
  have hq1 : 7711515 * p < 1 := by
    have := log_wq_le_neg_five hp0 hp
    by_contra h
    have := Real.log_nonneg (not_lt.1 h)
    linarith
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  set δ := min 1 (ε ^ 2 / 16) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨r, hr1, hr2⟩ := DRec.exists_pow_two_pow_le hq0 hq1 (by positivity : 0 < δ / (k + 1))
    (by norm_num : (1 : ℝ) ≤ 15)
  change (15 : ℝ) ^ r ≤ 15 * yW p ε k ^ Real.logb 2 15 at hr2
  have h15 : (15 : ℝ) ^ r ≤ 15 * yW p ε k ^ 4 := by
    refine hr2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by exact_mod_cast DRec.logb_two_fifteen_le_four)
  have hloc : (locU r k m : ℝ) ≤ lbW p ε k m := by
    unfold locU lbW
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h15 hk]
  -- the levels
  set Lb := lbW p ε k m
  have hc0 : 0 < (wC : ℝ) * p := by positivity
  have hc1 : (wC : ℝ) * p < 1 := by linarith
  obtain ⟨l, hl1, hl2⟩ := DRec.exists_pow_two_pow_le hc0 hc1
    (by positivity : 0 < (wC : ℝ) * ε / (4 * Lb ^ 2)) (by norm_num : (1 : ℝ) ≤ 842724)
  change (842724 : ℝ) ^ l ≤ 842724 * xW p ε Lb ^ Real.logb 2 842724 at hl2
  have hB : (842724 : ℝ) ^ l ≤ 842724 * xW p ε Lb ^ 20 := by
    refine hl2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast logb_two_842724_le)
  have hloc0 : (0 : ℝ) ≤ locU r k m := Nat.cast_nonneg _
  have hloc2 : (locU r k m : ℝ) ^ 2 ≤ Lb ^ 2 := pow_le_pow_left₀ hloc0 hloc 2
  refine ⟨r, l, ?_, ?_⟩
  · have t1 : 2 * (locU r k m : ℝ) ^ 2 * (1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l) ≤ ε / 2 := by
      calc 2 * (locU r k m : ℝ) ^ 2 * (1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l)
          ≤ 2 * Lb ^ 2 * (1 / (wC : ℝ) * ((wC : ℝ) * ε / (4 * Lb ^ 2))) := by gcongr
        _ = ε / 2 := by field_simp; ring
    set X := (k : ℝ) * (105 ^ (2 ^ r - 1) * ((wInj : ℝ) * p) ^ 2 ^ r)
    have hX0 : 0 ≤ X := by positivity
    have hXδ : X ≤ δ := by
      have hle : (105 : ℝ) ^ (2 ^ r - 1) * ((wInj : ℝ) * p) ^ 2 ^ r ≤
          (7711515 * p) ^ 2 ^ r := by
        calc (105 : ℝ) ^ (2 ^ r - 1) * ((wInj : ℝ) * p) ^ 2 ^ r
            ≤ 105 ^ 2 ^ r * ((wInj : ℝ) * p) ^ 2 ^ r :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 105) (Nat.sub_le _ _))
                (by positivity)
          _ = (7711515 * p) ^ 2 ^ r := by rw [← mul_pow, hW]; ring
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
    unfold errW
    linarith
  · calc (1836 * 459 : ℝ) ^ l * (locU r k m : ℝ) ^ 2
        = (842724 : ℝ) ^ l * (locU r k m : ℝ) ^ 2 := by norm_num
      _ ≤ (842724 * xW p ε Lb ^ 20) * Lb ^ 2 := by gcongr

/-- **The choice of the rounds and the level** (Section 14.7.2, eqs. (14.58) to (14.60)):
there is a constant `K` such that, for every rate `p` below the threshold, every word of `k`
gates on `m ≥ 1` qubits and every `ε > 0`, there are `r` and `l` with size bound
`(1836 · 459) ^ l (56 · 15 ^ r k + 7 m + 3) ^ 2` at most `K T ^ 2 log (2 + T / ε) ^ 28`,
`T = k + 2 m`, and, when `ε < 1`, with `errW` at most `ε`. -/
theorem exists_rl_wBound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < wThreshold → ∀ (k m : ℕ), 0 < m →
      ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → errW p r l k m ≤ ε) ∧
        ((1836 * 459 : ℝ)) ^ l * (locU r k m : ℝ) ^ 2 ≤ wBound K 28 (k + 2 * m) ε := by
  have hl2 := Real.log_two_gt_d9
  refine ⟨842724 * 15 ^ 20 * 840 ^ 2, by positivity, ?_⟩
  intro p hp0 hp k m hm ε hε
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold wBound
  push_cast
  set K : ℝ := 842724 * 15 ^ 20 * 840 ^ 2 with hK
  set T : ℝ := k + 2 * m with hT
  set Λ := Real.log (2 + T / ε) with hΛ
  have hTε : 0 ≤ T / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hΛh : 1 / 2 ≤ Λ := by linarith
  have hbase : (1836 * 459 : ℝ) ^ 0 * (locU 0 k m : ℝ) ^ 2 ≤ K * T ^ 2 * Λ ^ 28 := by
    have hloc : (locU 0 k m : ℝ) ≤ 56 * T := by
      unfold locU
      push_cast
      linarith
    have hΛ28 : (1 / 2 : ℝ) ^ 28 ≤ Λ ^ 28 := pow_le_pow_left₀ (by norm_num) hΛh 28
    calc (1836 * 459 : ℝ) ^ 0 * (locU 0 k m : ℝ) ^ 2 = (locU 0 k m : ℝ) ^ 2 := by ring
      _ ≤ (56 * T) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hloc 2
      _ ≤ K * T ^ 2 * (1 / 2) ^ 28 := by
        rw [hK]
        nlinarith [sq_nonneg T]
      _ ≤ K * T ^ 2 * Λ ^ 28 := mul_le_mul_of_nonneg_left hΛ28 (by positivity)
  rcases le_or_gt 1 ε with h1 | h1
  · exact ⟨0, 0, fun h => absurd h1 (not_le.mpr h), hbase⟩
  rcases hp0.eq_or_lt with rfl | hp0
  · refine ⟨0, 0, fun _ => ?_, hbase⟩
    unfold errW
    simp only [mul_zero, pow_zero, pow_one, Real.sqrt_zero, zero_div, add_zero]
    exact hε.le
  obtain ⟨r, l, he, hs⟩ := exists_rl_wChoice k m hp0 hp hε
  refine ⟨r, l, fun _ => he, hs.trans ?_⟩
  have hTε' : T ≤ T / ε := le_div_self (by positivity) hε h1.le
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hΛ0 : 0 < Λ := by linarith
  have hy : yW p ε k ≤ Λ := by
    refine max_le hΛ1 ?_
    have hden := log_wq_le_neg_five hp0 hp
    have hmin : min 1 (ε ^ 2 / 16) = ε ^ 2 / 16 := min_eq_right (by nlinarith)
    have hεi : Real.log ε⁻¹ ≤ Λ := by
      refine Real.log_le_log (by positivity) ?_
      have : ε⁻¹ ≤ T / ε := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have hk1 : Real.log (k + 1) ≤ Λ := Real.log_le_log (by positivity) (by linarith)
    have h16 : Real.log 16 ≤ 2 * Λ := by
      have h := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ (2 + T / ε) ^ 2 by nlinarith)
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hnum : -(5 * Λ) ≤ Real.log (min 1 (ε ^ 2 / 16) / (k + 1)) := by
      rw [hmin, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv] at *
      push_cast
      linarith
    rw [div_le_iff_of_neg (by linarith)]
    nlinarith
  have hLb : lbW p ε k m ≤ 840 * T * Λ ^ 4 := by
    unfold lbW
    have h4 : yW p ε k ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ (by linarith [one_le_yW p ε k]) hy 4
    have h1' : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ1
    nlinarith [mul_le_mul_of_nonneg_left h4 hk,
      mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ m by positivity)]
  have hLpos := lbW_pos p ε k m
  have hx : xW p ε (lbW p ε k m) ≤ 15 * Λ := by
    refine max_le (by linarith) ?_
    have hC : (0 : ℝ) < wC := by rw [wC_eq]; norm_num
    have hden : Real.log ((wC : ℝ) * p) ≤ -Real.log 2 := by
      rw [← Real.log_inv]
      refine Real.log_le_log (by positivity) ?_
      have := wC_mul_le_half hp
      linarith
    have hq : 4 * lbW p ε k m ^ 2 / ((wC : ℝ) * ε) ≤ (2 + T / ε) ^ 2 * Λ ^ 8 := by
      rw [div_le_iff₀ (by positivity)]
      have hL2 : lbW p ε k m ^ 2 ≤ (840 * T * Λ ^ 4) ^ 2 := pow_le_pow_left₀ hLpos.le hLb 2
      have hT2 : T ^ 2 ≤ ε * (2 + T / ε) ^ 2 := by
        have hε2 : ε * (T / ε) ^ 2 ≤ ε * (2 + T / ε) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTε (by linarith) 2) hε.le
        have : T ^ 2 ≤ ε * (T / ε) ^ 2 := by
          have he : ε * (T / ε) ^ 2 = T ^ 2 / ε := by field_simp
          rw [he]
          exact le_div_self (sq_nonneg T) hε h1.le
        linarith
      have hW : (2822400 : ℝ) ≤ wC := by rw [wC_eq]; norm_num
      have h8 : 0 ≤ Λ ^ 8 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hT2 h8, mul_le_mul_of_nonneg_right hW
        (mul_nonneg (sq_nonneg T) h8), mul_nonneg (mul_nonneg hε.le (sq_nonneg (2 + T / ε))) h8]
    have hlog : Real.log (4 * lbW p ε k m ^ 2 / ((wC : ℝ) * ε)) ≤ 2 * Λ + 8 * Real.log Λ := by
      calc _ ≤ Real.log ((2 + T / ε) ^ 2 * Λ ^ 8) := Real.log_le_log (by positivity) hq
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          rfl
    have hlΛ := Real.log_le_sub_one_of_pos hΛ0
    have hnum : -(10 * Λ) ≤ Real.log ((wC : ℝ) * ε / (4 * lbW p ε k m ^ 2)) := by
      rw [← inv_div, Real.log_inv]
      linarith
    rw [div_le_iff_of_neg (by linarith)]
    nlinarith
  have hx0 : 0 ≤ xW p ε (lbW p ε k m) := by linarith [one_le_xW p ε (lbW p ε k m)]
  calc 842724 * xW p ε (lbW p ε k m) ^ 20 * lbW p ε k m ^ 2
      ≤ 842724 * (15 * Λ) ^ 20 * (840 * T * Λ ^ 4) ^ 2 := by gcongr
    _ = _ := by rw [hK]; ring

/-- **The size bound of a compiled circuit**: if a circuit of `n` gates on `m ≥ 1` qubits is
replaced by a word of `N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, a bound
`K₁ T' ^ 2 log (2 + T' / (ε / 2)) ^ 28` in `T' = N + 2 m` is a bound
`K T ^ 2 log (2 + T / ε) ^ 36` in `T = n + 2 m`. -/
theorem wBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < m → 0 < ε →
      (N : ℝ) ≤ polyBound K₂ 4 n (ε / 2) →
      wBound K₁ 28 (N + 2 * m) (ε / 2) ≤ wBound K 36 (n + 2 * m) ε := by
  set c : ℝ := 5 + 2 * Real.log (32 * (K₂ + 1)) with hc
  have hlc : 0 ≤ Real.log (32 * (K₂ + 1)) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K₁ * (16 * (K₂ + 1)) ^ 2 * c ^ 28, by positivity, ?_⟩
  intro n N m ε hm hε hN
  unfold polyBound at hN
  unfold wBound
  push_cast at hN ⊢
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set T : ℝ := n + 2 * m with hT
  set Λ := Real.log (2 + T / ε) with hΛ
  have hTε : 0 ≤ T / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hΛh : 1 / 2 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ4 : 1 ≤ 16 * Λ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hΛh 4
    norm_num at this
    linarith
  have h1 : Real.log (2 + n / (ε / 2)) ≤ 2 * Λ := by
    have hle : 2 + n / (ε / 2) ≤ 2 * (2 + T / ε) := by
      have : (n : ℝ) / (ε / 2) = 2 * (n / ε) := by field_simp
      have : (n : ℝ) / ε ≤ T / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      linarith
    calc _ ≤ Real.log (2 * (2 + T / ε)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Λ := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * Λ := by linarith
  have hn2 : 0 ≤ (n : ℝ) / (ε / 2) := by positivity
  have h1' : Real.log (2 + n / (ε / 2)) ^ 4 ≤ (2 * Λ) ^ 4 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 4
  have hN' : (N : ℝ) ≤ 16 * K₂ * n * Λ ^ 4 := by
    have := mul_le_mul_of_nonneg_left h1' (show 0 ≤ K₂ * n by positivity)
    linarith
  have hNm : (N : ℝ) + 2 * m ≤ 16 * (K₂ + 1) * T * Λ ^ 4 := by
    have : 2 * (m : ℝ) ≤ 2 * m * (16 * Λ ^ 4) := le_mul_of_one_le_right (by positivity) hΛ4
    nlinarith [mul_nonneg (mul_nonneg h₂ (show (0 : ℝ) ≤ m by positivity)) (pow_pos hΛ0 4).le,
      mul_nonneg hn (pow_pos hΛ0 4).le]
  have hB : 1 ≤ 16 * (K₂ + 1) * Λ ^ 4 := by nlinarith
  have h2 : 2 + (N + 2 * m) / (ε / 2) ≤ 32 * (K₂ + 1) * Λ ^ 4 * (2 + T / ε) := by
    have e1 : ((N : ℝ) + 2 * m) / (ε / 2) = 2 * ((N + 2 * m) / ε) := by field_simp
    have e2 : ((N : ℝ) + 2 * m) / ε ≤ 16 * (K₂ + 1) * Λ ^ 4 * (T / ε) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    nlinarith
  have hpos : 0 < 2 + ((N : ℝ) + 2 * m) / (ε / 2) := by positivity
  have h3 : Real.log (2 + (N + 2 * m) / (ε / 2)) ≤ c * Λ := by
    have hlΛ := Real.log_le_sub_one_of_pos hΛ0
    calc _ ≤ Real.log (32 * (K₂ + 1) * Λ ^ 4 * (2 + T / ε)) := Real.log_le_log hpos h2
      _ = Real.log (32 * (K₂ + 1)) + 4 * Real.log Λ + Λ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ c * Λ := by nlinarith
  have hN2 : 0 ≤ ((N : ℝ) + 2 * m) / (ε / 2) := by positivity
  have hL0 : 0 ≤ Real.log (2 + (N + 2 * m) / (ε / 2)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 28 ≤ (c * Λ) ^ 28 :=
    pow_le_pow_left₀ hL0 h3 28
  have h5 : ((N : ℝ) + 2 * m) ^ 2 ≤ (16 * (K₂ + 1) * T * Λ ^ 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hNm 2
  calc K₁ * (N + 2 * m) ^ 2 * Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 28
      ≤ K₁ * (16 * (K₂ + 1) * T * Λ ^ 4) ^ 2 * (c * Λ) ^ 28 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 h₁) h4 (pow_nonneg hL0 28) (by positivity)
    _ = _ := by ring

/-! ### Theorem 10.4 with wait locations -/

/-- **The threshold theorem with wait locations for Clifford + `T` words** (Theorem 10.4 in
the model of Definition 10.1). There is a constant `K` such that, for every rate `p` below
`p_T = 1 / (2 C_w)`, every word over `H`, `T`, `T†`, `CNOT` on a nonempty register and every
`ε > 0`, there are `r` and `l` such that the fault-tolerant circuit `ftW gl r l` is a circuit in
time steps without idle qubits, gives under every adversarial noise of rate at most `p` at
every location, wait locations included, an outcome distribution within `ε` of the measurement
distribution of the word on `|0…0⟩`, and has at most `K T ^ 2 log (2 + T / ε) ^ 28` locations,
`T = k + 2 m`.

**Scope restriction:** as `threshold_wait_quadratic`. -/
theorem threshold_cliffordT_wait :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤ wBound K 28 (gl.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K, hK0, hK⟩ := exists_rl_wBound
  refine ⟨K, hK0, fun {p} hp0 hp ι _ _ _ gl ε hε => ?_⟩
  obtain ⟨r, l, hb, hs⟩ := hK hp0 hp gl.length (Fintype.card ι) Fintype.card_pos hε
  refine ⟨r, l, isSched_ftW gl r l, isFull_ftW gl r l, fun ν hν => ?_,
    (ftSizeW_le gl r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_ftNoisyW_le gl r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans h

/-- **The threshold theorem with wait locations for circuits over a finite gate set**
(Theorem 10.4 in the model of Definition 10.1, with Section 15.1.1). As
`threshold_cliffordT_wait`, for every circuit `c` of gates of a finite family applied to
`|0…0⟩` and followed by the measurement of every qubit, with at most
`K T ^ 2 log (2 + T / ε) ^ 36` locations, `T = n + 2 m`.

**Scope restriction:** as `threshold_wait_quadratic`, and ideal circuits without intermediate
measurements. -/
theorem threshold_gateSet_wait {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (ftW gl r l).spec.IsSched (ftW gl r l).time ∧
          (ftW gl r l).spec.IsFull (ftW gl r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (ftSizeW gl r l : ℝ) ≤ wBound K 36 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_cliffordT_wait
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨K, -, hK⟩ := wBound_comp hK₁ hK₂
  refine ⟨K, fun {p} hp0 hp ι _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, herr, hsize⟩ := h₁ hp0 hp gl (half_pos hε)
  refine ⟨gl, r, l, hS, hF, fun ν hν => ?_,
    hsize.trans (hK c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

/-- **The threshold theorem for the basic model of fault tolerance** (Gottesman,
Theorem 10.4), in the circuit model of Definition 10.1: time steps, a noisy wait location on
every idle qubit, measurements at any time, free and flawless classical computation
controlling later gates, and one error rate for preparations, gates, wait locations and
measurements (Definition 10.3).

For a finite family of gates `V g b`, the gate `g` acting on at least one qubit and chosen by
the bits `b` of finitely many records, there is a constant `K` such that for every rate `p`
below the threshold `p_T = 1 / (2 C(1363, 2) · 1836 ^ 2)`, every ideal circuit `c` of the
family on a nonempty register `ι` with record slots `R` (gates controlled by records,
measurements of qubits into records, started on `|0…0⟩`, every qubit measured at the end)
and every `ε > 0`, there are a Clifford + `T` word `gl` on `ι ⊕ R`, a number `r` of
distillation rounds and a level `l` such that the fault-tolerant circuit `ftW gl r l`

* is a circuit in time steps in which every qubit carries a location at every step between
  two of its locations, a wait location when nothing else acts on it;
* under every adversarial noise of rate at most `p` at every location, wait locations
  included, with block-local CP faults, started in an arbitrary state of its qubits, gives an
  outcome distribution within `ε` of the outcome law of `c` (final measurement and records);
* has at most `K T ^ 2 log (2 + T / ε) ^ 36` locations, wait locations included, where
  `T = n + 2 (m + s)` for `n` instructions, `m` qubits and `s` record slots.

**Scope restriction:**

* the protocols are those of the concatenated Steane code with `t = 1` and distilled magic
  states, indexed by the two numbers `r` and `l` (the book indexes its family by one);
* the faults are block-local CP maps that see the gate selected by the controller; the
  classical memory and control are noiseless, as in Definition 10.1 (item 5);
* the size is quadratic in `T` up to logarithms, not linear: the logical program runs one
  location per time step, so a location may wait for all the others; inside a gadget the
  locations also run one per step, in windows of `459` steps per logical step;
* a qubit carries no wait location before its first location, after its last one, or between
  a location and the preparation that resets it;
* the ideal circuit prepares all its qubits in `|0⟩` at the start and lists its instructions
  one after the other; its own wait locations are not counted in `T`, and its measurements
  are deferred, so every qubit and every record costs a preparation and a final measurement;
* the classical control of a gate reads a bounded number of records through the finite
  family `V`, and every record slot is written at most once. -/
theorem threshold_wait_quadratic {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Finite (lam g)]
    (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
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
  have : ∀ g, Fintype (lam g) := fun g => Fintype.ofFinite (lam g)
  obtain ⟨K, hK⟩ := threshold_gateSet_wait (deferU V)
  refine ⟨K, fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, r, l, hS, hF, herr, hsize⟩ := hK hp0 hp (c.instrs.map defer) hε
  refine ⟨gl, r, l, hS, hF, fun ν hν => ?_, ?_⟩
  · rw [mLaw_eq_gateSetLaw]
    exact herr ν hν
  · rwa [List.length_map, Fintype.card_sum] at hsize

end FProg

end MemTower

end HilbertMB
