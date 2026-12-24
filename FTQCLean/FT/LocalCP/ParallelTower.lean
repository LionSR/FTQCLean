/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.WordPlacement
import FTQCLean.FT.RoutedCP.Rates
import FTQCLean.FT.GridCP.Levels

/-!
# The threshold theorem with nearest-neighbour gates and the size `T polylog (T / ε)`

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.2.2 with Theorem 10.4.
An adaptive word in time steps whose gates are local on a line of cells (`CRec.WordLocal`) runs on
two lines in parallel: its program with the factories is a circuit in cells
(`CRec.inCells_auProg`), hence a circuit on a line (`QSpec.InCells.onLine`), which is converted to
two lines at its own steps (`QSpec.lineBase`). Its level `0` has

`B (15 ^ r) ^ 7 b ^ 3 (h + 1) ^ 2 W`

locations and qubits, `W` the size of the word, `b` the number of qubits of a cell and `h` the
number of cells a `CNOT` spans (`CRec.lineBase_le`): it is linear in the size of the word, where a
program run one location at a time gives its fourth power. The levels are those of the tower on two
lines (`laneLayout`), or, with the two lines embedded into the square lattice, those of the tower on
the square lattice (`gridLayout`).

## Main definitions

* `CRec.cellBase`, `CRec.ftL`, `CRec.ftNoisyL`: the level `0`, the fault-tolerant circuit on the
  sites of any layout containing two lines, and under noise.

## Main statements

* `FProg.exists_rl_powBound`: the choice of the rounds and of the level.
* `CRec.placed_ftL`: every level is placed.
* `CRec.threshold_aword_layout`: Theorem 10.4 with gates local on the sites of a layout and size
  `K V log (2 + V / ε) ^ A`, `V = b ^ 3 (h + 1) ^ 2 W`.
-/

open Finset

namespace HilbertMB.MemTower.FProg

/-- **The rounds of distillation** for `105 J p ≤ 1 / 149` and `V ≥ k + 1`: there is `r` with magic
states of error `ε / 2` and `15 ^ r ≤ 240 log (2 + V / ε) ^ 4`. -/
theorem exists_rounds_of_add_one_le {J p ε : ℝ} {k V : ℕ} (hq0 : 0 < 105 * (J * p))
    (hq : 105 * (J * p) ≤ 1 / 149) (hε : 0 < ε) (h1 : ε < 1) (hkV : k + 1 ≤ V) :
    ∃ r : ℕ, √(k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r)) +
        k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r) / 2 ≤ ε / 2 ∧
      (15 : ℝ) ^ r ≤ 240 * Real.log (2 + V / ε) ^ 4 := by
  have hV : (k : ℝ) + 1 ≤ V := by exact_mod_cast hkV
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hVε : 0 ≤ (V : ℝ) / ε := by positivity
  obtain ⟨r, hr1, hr2⟩ := exists_rounds (k := k) (T := 2 * V) hq0 hq hε h1 (by linarith)
  have h4 : 2 * V / ε = 2 * (V / ε) := by ring
  rw [h4] at hr2
  have h2 : Real.log (2 + 2 * (V / ε)) ≤ 2 * Real.log (2 + V / ε) := by
    have h3 := Real.log_pow (2 + (V : ℝ) / ε) 2
    push_cast at h3
    rw [← h3]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h0 : 0 ≤ Real.log (2 + 2 * (V / ε)) := Real.log_nonneg (by linarith)
  refine ⟨r, hr1, hr2.trans ?_⟩
  calc 15 * Real.log (2 + 2 * (V / ε)) ^ 4 ≤ 15 * (2 * Real.log (2 + V / ε)) ^ 4 := by gcongr
    _ = 240 * Real.log (2 + V / ε) ^ 4 := by ring

/-- **The choice of the rounds and of the level for a level `0` linear in the size**: there is a
constant `K` such that, for every rate `p` with `C p ≤ 1 / 2`, all `V ≥ k + 1` and `ε > 0`, there
are `r` and `l` such that a level `0` of `X = B (15 ^ r) ^ e V` locations has, when `ε < 1`, the
error `X ^ 2 (C p) ^ (2 ^ l) / C` of the levels and that of the magic states together at most `ε`,
and `F ^ l X` is at most `K V log (2 + V / ε) ^ (a + 4 e)`. -/
theorem exists_rl_powBound {C J B F : ℝ} {a e : ℕ} (hJ : 0 < J) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hF1 : 1 ≤ F) (hCJ : 149 * (105 * J) ≤ 2 * C) (hF : F ≤ 2 ^ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → C * p ≤ 1 / 2 → ∀ (k V : ℕ), k + 1 ≤ V →
      ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → (B * (15 ^ r) ^ e * V) ^ 2 * (1 / C * (C * p) ^ 2 ^ l) +
          (√(k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r)) +
            k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r) / 2) ≤ ε) ∧
        F ^ l * (B * (15 ^ r) ^ e * V) ≤ polyBound K (a + 4 * e) V ε := by
  have hl2 := Real.log_two_gt_d9
  set M : ℝ := Real.log (2 * (B * 240 ^ e) ^ 2) with hM
  have hBe : 1 ≤ B * 240 ^ e := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num))
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith)
  set D : ℝ := M + 8 * e + 2 with hD
  have hD2 : 2 ≤ D := by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    linarith
  refine ⟨F * (2 * D) ^ a * (B * 240 ^ e) * 2 ^ (a + 4 * e), by positivity, ?_⟩
  intro p hp0 hp k V hkV ε hε
  have hV2 : (k : ℝ) + 1 ≤ V := by exact_mod_cast hkV
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hV0 : (0 : ℝ) < V := by linarith
  unfold polyBound
  set Λ := Real.log (2 + V / ε) with hΛ
  have hVε : 0 ≤ (V : ℝ) / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hΛ0 : 0 < Λ := by linarith
  have hbase : F ^ 0 * (B * (15 ^ 0) ^ e * V) ≤
      F * (2 * D) ^ a * (B * 240 ^ e) * 2 ^ (a + 4 * e) * V * Λ ^ (a + 4 * e) := by
    have hΛA : 1 ≤ (2 * Λ) ^ (a + 4 * e) := one_le_pow₀ (by linarith)
    have h1 : 1 ≤ F * (2 * D) ^ a := one_le_mul_of_one_le_of_one_le hF1 (one_le_pow₀ (by linarith))
    have h2 : (1 : ℝ) ≤ 240 ^ e := one_le_pow₀ (by norm_num)
    calc F ^ 0 * (B * (15 ^ 0) ^ e * V) = 1 * (B * 1 * V) * 1 := by simp
      _ ≤ (F * (2 * D) ^ a) * (B * 240 ^ e * V) * (2 * Λ) ^ (a + 4 * e) := by gcongr
      _ = _ := by rw [mul_pow 2 Λ]; ring
  rcases le_or_gt 1 ε with h1 | h1
  · exact ⟨0, 0, fun h => absurd h1 (not_le.mpr h), hbase⟩
  rcases hp0.eq_or_lt with rfl | hp0
  · refine ⟨0, 0, fun _ => ?_, hbase⟩
    simp only [mul_zero, pow_zero, pow_one, Real.sqrt_zero, zero_div, add_zero]
    exact hε.le
  have hVε' : (V : ℝ) ≤ V / ε := le_div_self hV0.le hε h1.le
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨r, hr1, hr2⟩ := exists_rounds_of_add_one_le (by positivity : 0 < 105 * (J * p))
    (by nlinarith) hε h1 hkV
  set X := B * (15 ^ r) ^ e * V with hX
  set Y := B * 240 ^ e * Λ ^ (4 * e) * V with hY
  have hY0 : 0 < Y := by positivity
  have hXY : X ≤ Y := by
    calc X ≤ B * (240 * Λ ^ 4) ^ e * V := by rw [hX]; gcongr
      _ = Y := by rw [hY, mul_pow, ← pow_mul]; ring
  have hc0 : 0 < C * p := by positivity
  have hx1 : 1 ≤ 2 * D * Λ := by nlinarith
  obtain ⟨l, hl1, hl2'⟩ := exists_pow_two_pow_le_pow hc0 (by linarith)
    (by positivity : 0 < C * ε / (2 * Y ^ 2)) hF1 hF hx1 (by
      have hden : Real.log (C * p) ≤ -Real.log 2 := by
        rw [← Real.log_inv]
        exact Real.log_le_log hc0 (by linarith)
      have hq : 2 * Y ^ 2 / (C * ε) ≤
          2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * (2 + V / ε) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hTd : (V : ℝ) ^ 2 ≤ ε * (2 + V / ε) ^ 2 := by
          have he : (V : ℝ) ^ 2 = ε ^ 2 * (V / ε) ^ 2 := by
            rw [← mul_pow, mul_div_cancel₀ _ hε.ne']
          rw [he]
          have h2 : ε ^ 2 ≤ ε := by nlinarith
          gcongr
          linarith
        calc 2 * Y ^ 2 = 2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * V ^ 2 := by
              rw [hY]
              ring
          _ ≤ 2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * (ε * (2 + V / ε) ^ 2) := by gcongr
          _ ≤ 2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * (ε * (2 + V / ε) ^ 2) * C :=
            le_mul_of_one_le_right (by positivity) hC
          _ = _ := by ring
      have hlog : Real.log (2 * Y ^ 2 / (C * ε)) ≤ D * Λ := by
        calc _ ≤ Real.log (2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * (2 + V / ε) ^ 2) :=
              Real.log_le_log (by positivity) hq
          _ = M + 8 * e * Real.log Λ + 2 * Λ := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            push_cast
            rfl
          _ ≤ M * Λ + 8 * e * Λ + 2 * Λ := by
            have h3 : Real.log Λ ≤ Λ := (Real.log_le_sub_one_of_pos hΛ0).trans (by linarith)
            have h4 : M ≤ M * Λ := le_mul_of_one_le_right hM0 hΛ1
            gcongr
          _ = _ := by rw [hD]; ring
      have hnum : -(D * Λ) ≤ Real.log (C * ε / (2 * Y ^ 2)) := by
        rw [← inv_div, Real.log_inv]
        linarith
      rw [div_le_iff_of_neg (by linarith)]
      have hDΛ : 0 < D * Λ := by positivity
      nlinarith)
  refine ⟨r, l, fun _ => ?_, ?_⟩
  · have h : X ^ 2 * (1 / C * (C * p) ^ 2 ^ l) ≤ ε / 2 := by
      calc X ^ 2 * (1 / C * (C * p) ^ 2 ^ l) ≤ Y ^ 2 * (1 / C * (C * ε / (2 * Y ^ 2))) := by
            gcongr
        _ = ε / 2 := by field_simp
    linarith
  · calc F ^ l * X ≤ F * (2 * D * Λ) ^ a * Y := by gcongr
      _ = F * (2 * D) ^ a * (B * 240 ^ e) * 1 * V * Λ ^ (a + 4 * e) := by
          rw [hY, mul_pow (2 * D) Λ, pow_add]
          ring
      _ ≤ F * (2 * D) ^ a * (B * 240 ^ e) * 2 ^ (a + 4 * e) * V * Λ ^ (a + 4 * e) := by
          have h2 : (1 : ℝ) ≤ 2 ^ (a + 4 * e) := one_le_pow₀ one_le_two
          gcongr

end HilbertMB.MemTower.FProg

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist MemEC

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k b : ℕ}
  (g : Fin k → ALetter ι R) {Out : Type} (rd : (ι → F2) → (R → F2) → Out)
  (c : ι → ℕ) (idx : ι → Fin b) (h : ℕ) (σ : Fin k → ℕ) (r : ℕ)

/-! ### The level `0` -/

/-- **The steps of the program in cells**: every step of `CRec.cellTime` stretched to one slot per
offset and one for the `CNOT`s between cells. -/
noncomputable def lineTime :=
  QSpec.stretch (cellW b r + 1) (cellTime g rd σ r)
    ((auProg g rd r).cellSlot (cellP g rd c r) (offP g rd idx σ r))

/-- **The columns of the qubits of the program.** -/
noncomputable def lineCol (u : AWQ g rd r) : ℕ :=
  cellW b r * cellP g rd c r u + (offP g rd idx σ r u).val

/-- The lanes of the level `0` have `laneH b h r + 1` ancillas. -/
noncomputable abbrev laneH (b h r : ℕ) : ℕ :=
  cellW b r * (h + 1)

/-- **The program of a local adaptive word on two lines**: all gates of a step of the word at once,
with their factories. -/
noncomputable def cellBase : LSpec (LQ (AWQ g rd r) (laneH b h r + 1)) Out :=
  (auProg g rd r).lineBase (lineTime g rd c idx σ r) (lineCol g rd c idx σ r) (laneH b h r)

variable {g c idx h σ}

theorem isSched_lineTime (hσ : AWSched g σ) :
    (auProg g rd r).IsSched (lineTime g rd c idx σ r) :=
  QSpec.isSched_stretch (isSched_cellTime g rd hσ r) (QSpec.cellSlot_lt _ _ _)

/-- **The program of a local adaptive word is a circuit on a line.** -/
theorem onLine_auProg (hσ : AWSched g σ) (hc : Function.Injective fun j => (c j, idx j))
    (hloc : WordLocal c h (sh g) σ) :
    (auProg g rd r).OnLine (lineTime g rd c idx σ r) (lineCol g rd c idx σ r) (laneH b h r) :=
  (inCells_auProg g rd hσ hc hloc r).onLine

/-! ### The size of the level `0` -/

/-- **The width of a cell**: at most `2400 b (15 ^ r) ^ 2` with its slots. -/
theorem cellW_add_one_le (hb : 0 < b) (r : ℕ) : cellW b r + 1 ≤ 2400 * b * (15 ^ r) ^ 2 := by
  have h1 := card_Q_depth r
  have h2 := card_L_depth r
  have hr : r < 15 ^ r := Nat.lt_pow_self (by norm_num)
  have hG : Fintype.card (GLoc r) ≤ 27 * 15 ^ r := by
    simp only [GLoc, Fintype.card_sum, Fintype.card_fin]
    omega
  have hP : (82 * r + 2) * Fintype.card (GLoc r) ≤ (84 * 15 ^ r) * (27 * 15 ^ r) :=
    Nat.mul_le_mul (by omega) hG
  have hb2 := Nat.mul_le_mul_left b hP
  have hX : 1 ≤ (15 ^ r) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  have hbX : b ≤ b * (15 ^ r) ^ 2 := Nat.le_mul_of_pos_right _ hX
  unfold cellW COff
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_unit]
  calc _ = 3 * b + b * ((82 * r + 2) * Fintype.card (GLoc r)) + 2 := by ring
    _ ≤ 3 * b + b * ((84 * 15 ^ r) * (27 * 15 ^ r)) + 2 * b := by omega
    _ = 5 * b + 2268 * (b * (15 ^ r) ^ 2) := by ring
    _ ≤ 5 * (b * (15 ^ r) ^ 2) + 2268 * (b * (15 ^ r) ^ 2) := by omega
    _ ≤ 2400 * b * (15 ^ r) ^ 2 := by nlinarith

/-- The number of locations and qubits of the level `0` before its `CNOT`s are routed. -/
noncomputable def lineN (g : Fin k → ALetter ι R) (σ : Fin k → ℕ) (b r : ℕ) : ℕ :=
  2 * (cellW b r + 1) * linN r (awsize g σ)

variable (g) in
/-- The program has at most as many qubits as locations. -/
theorem card_AWQ_le : Fintype.card (AWQ g rd r) ≤
    (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length := by
  rw [progKs, List.length_append, length_resetKs]
  exact Nat.le_add_right _ _

/-- **The locations of the program and the spans of its qubits** on the line. -/
theorem add_span_lineTime_le [Nonempty ι] (hσ : AWSched g σ) :
    (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 +
      ∑ u, (auProg g rd r).span (lineTime g rd c idx σ r) u ≤ lineN g σ b r := by
  have hs : ∀ u, (auProg g rd r).span (lineTime g rd c idx σ r) u ≤
      (cellW b r + 1) * ((auProg g rd r).span (awordTime g rd σ r) u + 1) := by
    intro u
    refine (QSpec.span_stretch_le (QSpec.cellSlot_lt _ _ _) u).trans ?_
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _
      (QSpec.span_retime_le (eq_of_unusedAt (opSched_awLabTime g rd hσ r)) u)) _
  have h1 := Finset.sum_le_sum fun u (_ : u ∈ (univ : Finset (AWQ g rd r))) => hs u
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at h1
  have h2 : ∑ u, (auProg g rd r).span (awordTime g rd σ r) u ≤ _ :=
    sum_span_progTime_le (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
      (awLabTime g rd σ r)
  have h3 := length_auProg_le g rd r
  have h4 := locA_add_span_le g rd σ r
  have h5 := card_AWQ_le g rd r
  unfold lineN
  clear hs
  generalize ∑ u, (auProg g rd r).span (awordTime g rd σ r) u = S at h1 h2
  generalize ∑ u, (auProg g rd r).span (lineTime g rd c idx σ r) u = S' at h1 ⊢
  generalize (progKs (awCirc g rd r)
    (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length = n at *
  generalize Fintype.card (AWQ g rd r) = q at *
  generalize linN r (awsize g σ) = L at *
  have h6 : S + q + (n + 2) ≤ 2 * L := by omega
  calc n + 2 + S' ≤ (cellW b r + 1) * (n + 2) + (cellW b r + 1) * (S + q) :=
        Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h1
    _ = (cellW b r + 1) * (S + q + (n + 2)) := by ring
    _ ≤ (cellW b r + 1) * (2 * L) := Nat.mul_le_mul_left _ h6
    _ = 2 * (cellW b r + 1) * L := by ring

/-- **The locations of the filled program on the line.** -/
theorem wn_lineTime_le [Nonempty ι] (hσ : AWSched g σ) :
    (auProg g rd r).wn (lineTime g rd c idx σ r) + 2 ≤ lineN g σ b r :=
  (QSpec.wn_add_two_le_span (isSched_lineTime rd r hσ)).trans (add_span_lineTime_le rd r hσ)

/-- **The locations attributed to one location of the program** on the line. -/
theorem wlen_lineTime_le [Nonempty ι] (hσ : AWSched g σ) (j) :
    (auProg g rd r).wlen (lineTime g rd c idx σ r) j ≤ lineN g σ b r :=
  ((auProg g rd r).wlen_le_sum_span _ j).trans
    ((Nat.add_le_add_right (by omega) _).trans (add_span_lineTime_le rd r hσ))

/-- **The size of the level `0`**: `V = b ^ 3 (h + 1) ^ 2 W` for a word of size `W`. -/
def lineV (g : Fin k → ALetter ι R) (σ : Fin k → ℕ) (b h : ℕ) : ℕ :=
  b ^ 3 * (h + 1) ^ 2 * awsize g σ

/-- The constant of the size of the level `0`. -/
def lineB : ℕ := 538 * 10000 * 2400 ^ 3

omit [DecidableEq R] in
/-- **The size of the level `0` is linear in the size of the word**: at most
`B (15 ^ r) ^ 7 b ^ 3 (h + 1) ^ 2 W`. -/
theorem lineBase_le (g : Fin k → ALetter ι R) (σ : Fin k → ℕ) (hb : 0 < b) (h r : ℕ) :
    (4 * laneH b h r + 5 + QSpec.lineM (laneH b h r)) * lineN g σ b r ≤
      lineB * (15 ^ r) ^ 7 * lineV g σ b h := by
  have hw := cellW_add_one_le hb r
  set w := cellW b r + 1 with hw'
  have hK : laneH b h r + 1 ≤ w * (h + 1) := by
    rw [hw', add_mul]
    exact Nat.add_le_add_left (by omega) _
  have h1 : 4 * laneH b h r + 5 + QSpec.lineM (laneH b h r) ≤ 269 * (w * (h + 1)) ^ 2 := by
    have h2 : 4 * laneH b h r + 5 + QSpec.lineM (laneH b h r) ≤ 269 * (laneH b h r + 1) ^ 2 := by
      unfold QSpec.lineM rD
      nlinarith [Nat.zero_le (laneH b h r)]
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 2))
  calc _ ≤ 269 * (w * (h + 1)) ^ 2 * lineN g σ b r := Nat.mul_le_mul_right _ h1
    _ = 538 * 10000 * w ^ 3 * (15 ^ r * (h + 1) ^ 2 * awsize g σ) := by
        unfold lineN linN
        rw [← hw']
        ring
    _ ≤ 538 * 10000 * (2400 * b * (15 ^ r) ^ 2) ^ 3 * (15 ^ r * (h + 1) ^ 2 * awsize g σ) := by
        gcongr
    _ = _ := by
        unfold lineB lineV
        ring

/-! ### The tower on the sites of a layout -/

section Layout

variable {S : Type} {R₁ K₁ G₁ : ℕ} (E : LevelLayout S R₁ K₁ G₁) (e : ℕ × Bool → S)

variable (g c idx h σ) in
/-- **The fault-tolerant circuit of a local adaptive word** on the sites of a layout, with `r`
rounds of distillation: the level `l` of the tower over the program on two lines, embedded by `e`.
-/
noncomputable def ftL (l : ℕ) :
    SiteSpec S (rtowerQ R₁ (LQ (AWQ g rd r) (laneH b h r + 1)) l) Out :=
  E.tower ((cellBase g rd c idx h σ r).mapSite e) l

/-- **The fault-tolerant circuit is a circuit in time steps** (Definition 10.1). -/
theorem isSched_ftL (hσ : AWSched g σ) (l : ℕ) :
    (ftL g rd c idx h σ r E e l).spec.IsSched (ftL g rd c idx h σ r E e l).time :=
  E.isSched_tower (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase (isSched_lineTime rd r hσ) _ _) l

/-- **No qubit of the fault-tolerant circuit is idle** (Definition 10.1, item 3). -/
theorem isFull_ftL (hσ : AWSched g σ) (l : ℕ) :
    (ftL g rd c idx h σ r E e l).spec.IsFull (ftL g rd c idx h σ r E e l).time :=
  E.isFull_tower (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase (isSched_lineTime rd r hσ) _ _)
    (QSpec.isFull_lineBase (isSched_lineTime rd r hσ) _ _) l

variable (g c idx h σ) in
/-- The fault-tolerant circuit resets every qubit before using it. -/
theorem resetFirst_ftL (l : ℕ) : (ftL g rd c idx h σ r E e l).spec.ResetFirst :=
  E.resetFirst_tower (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.resetFirst_lineBase (resetFirst_prog _ _ : (auProg g rd r).ResetFirst) _ _ _) l

variable {E e}

/-- **The fault-tolerant circuit of a local adaptive word is placed** (Section 15.2.2): every `CNOT`
acts on neighbouring sites, and a site holds one qubit in use at a time. -/
theorem placed_ftL {Adj : S → S → Prop} (hE : E.Fits Adj) (he : Function.Injective e)
    (hA : ∀ u v, LadderAdj u v → Adj (e u) (e v)) (hσ : AWSched g σ)
    (hc : Function.Injective fun j => (c j, idx j)) (hloc : WordLocal c h (sh g) σ) (l : ℕ) :
    (ftL g rd c idx h σ r E e l).Placed Adj :=
  LevelLayout.placed_tower hE (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase (isSched_lineTime rd r hσ) _ _)
    (SiteSpec.Placed.mapSite (onLine_auProg rd r hσ hc hloc).placed_lineBase he hA) l

/-- **The size at `r` rounds and the level `l`.** -/
theorem ftL_size_le [Nonempty ι] (hσ : AWSched g σ) (hb : 0 < b) (l : ℕ) :
    (((ftL g rd c idx h σ r E e l).n + 2 : ℕ) : ℝ) ≤
      (rF R₁ K₁ G₁ : ℝ) ^ l * ((lineB : ℝ) * (15 ^ r) ^ 7 * (lineV g σ b h : ℕ)) := by
  have hS := isSched_lineTime (c := c) (idx := idx) rd r hσ
  have h1 := E.tower_card_le (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase hS _ _) (QSpec.isFull_lineBase hS _ _) l
  have h2 := QSpec.lineBase_card_le hS (lineCol g rd c idx σ r) (laneH b h r)
    (wn_lineTime_le rd r hσ) ((card_AWQ_le g rd r).trans
      ((Nat.le_add_right _ 2).trans ((Nat.le_add_right _ _).trans
        (add_span_lineTime_le (c := c) (idx := idx) rd r hσ))))
  exact_mod_cast (Nat.le_of_add_right_le h1).trans
    (Nat.mul_le_mul_left _ (h2.trans (lineBase_le g σ hb h r)))

variable [Fintype Out] [DecidableEq Out]

variable (g c idx h σ E e) in
/-- **The fault-tolerant circuit of a local adaptive word under noise**: block-local CP faults
seeing the selected gate at every location, wait locations and routed gates included, its qubits,
the environments and a reference starting in an arbitrary joint state. -/
noncomputable def ftNoisyL (l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((ftL g rd c idx h σ r E e l).n + 2)) Out :=
  (ftL g rd c idx h σ r E e l).spec.noisyJoint (resetFirst_ftL g rd c idx h σ r E e l)

variable [Fintype R]

/-- **The error at `r` rounds and the level `l`**: for `C p ≤ 1 / 2`, `C = rC K₁ G₁`, adversarial
noise of rate at most `p` gives the outcome law of the word within
`X ^ 2 (C p) ^ (2 ^ l) / C` and the error of the magic states, `X` the size of the level `0`. -/
theorem statDist_ftNoisyL_le [Nonempty ι] (hg : SlotsInj g) (hσ : AWSched g σ) (hb : 0 < b)
    (l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : (rC K₁ G₁ : ℝ) * p ≤ 1 / 2) {I : Type} [Fintype I]
    (ν : AdvNoise (ftNoisyL g rd c idx h σ r E e l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (awLaw g rd) ≤
      ((lineB : ℝ) * (15 ^ r) ^ 7 * (lineV g σ b h : ℕ)) ^ 2 *
          (1 / rC K₁ G₁ * (rC K₁ G₁ * p) ^ 2 ^ l) +
        (√(k * (105 ^ (2 ^ r - 1) * (rInj K₁ G₁ * p) ^ 2 ^ r)) +
          k * (105 ^ (2 ^ r - 1) * (rInj K₁ G₁ * p) ^ 2 ^ r) / 2) := by
  refine (QSpec.noisyJoint_realizedIn (resetFirst_ftL g rd c idx h σ r E e l)).statDist_le
    (fun ν' hν' => ?_) ν hν
  have hC := rC_pos K₁ G₁
  have hS := isSched_lineTime (c := c) (idx := idx) rd r hσ
  obtain ⟨ν₀, ho, hr⟩ := E.exists_advNoise_tower (T := (cellBase g rd c idx h σ r).mapSite e)
    (QSpec.isSched_lineBase hS _ _) (QSpec.isFull_lineBase hS _ _) hp0 hp l ν' hν'
  refine le_of_eq_of_le (congrArg (statDist · (awLaw g rd)) ho.symm) ?_
  refine statDist_prog_of_profileReduces (accirc g rd) (amag g rd) r (plain_awCirc g rd r)
    (adaptLaw_accirc g hg rd) (card_TIdx_le (sh g))
    (fun hx => QSpec.profileReduces_lineBase hS (lineCol g rd c idx σ r) (laneH b h r)
      (wlen_lineTime_le rd r hσ) I hx) ?_ (by positivity) (by positivity) ν₀ hr
  have hX := lineBase_le g σ hb h r
  have h1 : lineN g σ b r ≤ lineB * (15 ^ r) ^ 7 * lineV g σ b h :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans hX
  have h2 : QSpec.lineM (laneH b h r) * lineN g σ b r ≤ lineB * (15 ^ r) ^ 7 * lineV g σ b h :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans hX
  have h3 : (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 ≤
      lineN g σ b r :=
    (Nat.le_add_right _ _).trans (add_span_lineTime_le (c := c) (idx := idx) rd r hσ)
  rw [sq]
  exact_mod_cast Nat.mul_le_mul (h3.trans h1) h2

end Layout

/-- **The threshold theorem with gates local on the sites of a layout and size `T polylog (T / ε)`**
(Section 15.2.2 with Theorem 10.4), for a layout `E` of sites with the neighbours `Adj` that
contains two lines. There is a constant `K` such that, for `C p ≤ 1 / 2`, `C = rC K₁ G₁`, every
adaptive word `g` in time steps `σ` whose qubits sit in cells of at most `b` qubits on a line, whose
`CNOT`s span at most `h` cells and, in one step, do not cross (`WordLocal`), and every `ε > 0`,
there are `r` and `l` such that the fault-tolerant circuit is a circuit in time steps without idle
qubits, every `CNOT` acts on neighbouring sites, a site holds one qubit in use at a time,
adversarial noise of rate at most `p` at every location, wait locations included, gives an outcome
law within `ε` of the word's, and the circuit has at most `K V log (2 + V / ε) ^ (a + 28)`
locations, `V = b ^ 3 (h + 1) ^ 2 W`, `W` the number of locations of the word. -/
theorem threshold_aword_layout {S : Type} {R₁ K₁ G₁ : ℕ} (E : LevelLayout S R₁ K₁ G₁)
    {Adj : S → S → Prop} (hE : E.Fits Adj) {e : ℕ × Bool → S} (he : Function.Injective e)
    (hA : ∀ u v, LadderAdj u v → Adj (e u) (e v)) {a : ℕ}
    (hCJ : 149 * (105 * (rInj K₁ G₁ : ℝ)) ≤ 2 * rC K₁ G₁) (hF : (rF R₁ K₁ G₁ : ℝ) ≤ 2 ^ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → (rC K₁ G₁ : ℝ) * p ≤ 1 / 2 →
      ∀ {ι R Out : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        [Fintype Out] [DecidableEq Out] {k : ℕ} (g : Fin k → ALetter ι R)
        (rd : (ι → F2) → (R → F2) → Out) (σ : Fin k → ℕ), SlotsInj g → AWSched g σ →
        ∀ {b h : ℕ} (c : ι → ℕ) (idx : ι → Fin b), (Function.Injective fun j => (c j, idx j)) →
        WordLocal c h (sh g) σ → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
          (ftL g rd c idx h σ r E e l).spec.IsSched (ftL g rd c idx h σ r E e l).time ∧
          (ftL g rd c idx h σ r E e l).spec.IsFull (ftL g rd c idx h σ r E e l).time ∧
          (ftL g rd c idx h σ r E e l).Placed Adj ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyL g rd c idx h σ r E e l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (awLaw g rd) ≤ ε) ∧
          (((ftL g rd c idx h σ r E e l).n + 2 : ℕ) : ℝ) ≤
            polyBound K (a + 28) (b ^ 3 * (h + 1) ^ 2 * awsize g σ) ε := by
  have hJ : (0 : ℝ) < rInj K₁ G₁ := Nat.cast_pos.2 (Nat.succ_pos _)
  have hF1 : (1 : ℝ) ≤ rF R₁ K₁ G₁ := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (by simp [rF]))
  have hC1 : (1 : ℝ) ≤ rC K₁ G₁ := Nat.one_le_cast.2 (Nat.cast_pos.1 (rC_pos K₁ G₁))
  have hB : (1 : ℝ) ≤ lineB := Nat.one_le_cast.2 (by norm_num [lineB])
  obtain ⟨K, hK0, hK⟩ := exists_rl_powBound (e := 7) hJ hC1 hB hF1 hCJ hF
  refine ⟨K, hK0, ?_⟩
  intro p hp0 hp ι R Out _ _ _ _ _ _ _ k g rd σ hg hσ b h c idx hc hloc ε hε
  have hb : 0 < b := (Nat.zero_le _).trans_lt (idx (Classical.arbitrary ι)).isLt
  have hm := Fintype.card_pos (α := ι)
  have hW : k + 1 ≤ lineV g σ b h := by
    have h1 : k + 1 ≤ awsize g σ := by unfold awsize; omega
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨r, l, hb', hs⟩ := hK hp0 hp k (lineV g σ b h) hW hε
  refine ⟨r, l, isSched_ftL rd r E e hσ l, isFull_ftL rd r E e hσ l,
    placed_ftL rd r hE he hA hσ hc hloc l, fun ν hν => ?_, (ftL_size_le rd r hσ hb l).trans hs⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · exact (statDist_ftNoisyL_le rd r hg hσ hb l hp0 hp ν hν).trans (hb' h1)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_awLaw g rd hg)).trans h1

end CRec
