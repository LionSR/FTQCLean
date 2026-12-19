/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParBook
import FTQCSkel.FT.LocalCP.Geom
import FTQCSkel.FT.LocalCP.Tower

/-!
# The threshold theorem on two lines with nearest-neighbour gates and CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355) and Section 15.2.3 (thresholds exist when only local gates are
allowed): a fault-tolerant quantum computer on two lines of qubits with nearest-neighbour gates,
for the noise of Definitions 10.2, 10.3 (CP faults with an environment, one rate for every
location, wait locations included) and the circuit model of Definition 10.1 (time steps,
parallel locations, a wait location on every idle qubit).

The fault-tolerant circuit `FProg.lftW gl r l` of a Clifford + `T` word is the level `l` of the
tower on two lines (`ltower`) over the program `uProg gl r` of the word, its qubits at the columns
`0, 1, …` of the bottom line (`colW`), converted to two lines with lanes as long as the register
(`lbase`). Every level is a circuit in time steps without idle qubits, placed on two lines
(`LSpec.Placed`): every `CNOT` acts on neighbours of two lines, and a site holds one qubit in use
at a time.

## Main definitions

* `FProg.colW`, `FProg.lftW`, `FProg.lftNoisyW`, `FProg.lftSizeW`: the fault-tolerant circuit on
  two lines, under noise, and its number of locations.
* `FProg.lThreshold`, `FProg.errL`, `FProg.lBound`: the threshold rate `1 / (2 lC)`, the error at
  `r` rounds and level `l`, and the size bound `K T ^ 4 log (2 + T / ε) ^ a`.

## Main statements

* `FProg.placed_lftW`: every level is placed on two lines.
* `FProg.statDist_lftNoisyW_le`, `FProg.lftSizeW_le`: the error and the size.
* `FProg.exists_rl_lBound`, `FProg.lBound_comp`: the choice of the rounds and the level.
* `FProg.threshold_cliffordT_local`, `FProg.threshold_gateSet_local`: the threshold theorem on
  two lines with nearest-neighbour gates, for Clifford + `T` words and for circuits over a
  finite gate set.

**Scope restriction** (the statements of `threshold_gateSet_local`):

* the faults are block-local CP maps seeing the gate selected by the controller, every qubit
  with its own environment, the ancillas used to move a qubit its own
  (`FTQCSkel.FT.LocalCP.WalkReal`); an environment attached to a site and passed from one qubit
  to the next one placed there is not covered;
* the size is `K T ^ 4 log (2 + T / ε) ^ 80`, not `T polylog`: the logical program runs one
  location at a time on one line, its `CNOT`s on qubits up to the size of the register apart;
* the protocols and the ideal circuits are those of `FProg.threshold_gateSet_wait` (concatenated
  Steane code with distilled magic states, two parameters `r` and `l`; no intermediate
  measurements in the ideal circuit).

The single line of qubits with a code of distance `5` (the last paragraph of Section 15.2.2) and
the numerical thresholds of Section 15.2.3 are not formalized here.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The columns of the qubits of the program**: an enumeration of its qubits. -/
noncomputable def colW (gl : List (RGate ι)) (r : ℕ) (q : WQ gl r) : ℕ :=
  (Fintype.equivFin (WQ gl r) q).val

/-- **The fault-tolerant circuit on two lines**: the level `l` of the tower on two lines over
the program of the word with `r` rounds of distillation, run one location at a time, its qubits
at the columns `colW`, with lanes as long as the register. -/
noncomputable def lftW (gl : List (RGate ι)) (r l : ℕ) :
    LSpec (ltowerQ (LQ (WQ gl r) (Fintype.card (WQ gl r))) l) (ι → F2) :=
  ltower (lbase (uProg gl r) (colW gl r) (Fintype.card (WQ gl r))) l

theorem isSched_lbase {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
    (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    (lbase A col R).spec.IsSched (lbase A col R).time := by
  dsimp only [lbase]
  exact QSpec.isSched_wfill (QSpec.isSched_ltime A.isSched_val col R)

theorem isFull_lbase {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
    (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    (lbase A col R).spec.IsFull (lbase A col R).time := by
  dsimp only [lbase]
  exact QSpec.isFull_wfill (QSpec.isSched_ltime A.isSched_val col R)

/-- **The fault-tolerant circuit on two lines is a circuit in time steps** (Definition 10.1). -/
theorem isSched_lftW (gl : List (RGate ι)) (r l : ℕ) :
    (lftW gl r l).spec.IsSched (lftW gl r l).time :=
  isSched_ltower (isSched_lbase _ _ _) l

/-- **No qubit of the fault-tolerant circuit on two lines is idle** (Definition 10.1,
item 3). -/
theorem isFull_lftW (gl : List (RGate ι)) (r l : ℕ) :
    (lftW gl r l).spec.IsFull (lftW gl r l).time :=
  isFull_ltower (isSched_lbase _ _ _) (isFull_lbase _ _ _) l

/-- The fault-tolerant circuit on two lines resets every qubit before using it. -/
theorem resetFirst_lftW (gl : List (RGate ι)) (r l : ℕ) : (lftW gl r l).spec.ResetFirst := by
  refine resetFirst_ltower ?_ l
  dsimp only [lbase]
  exact QSpec.resetFirst_wfill
    (QSpec.resetFirst_lconv (resetFirst_prog _ _ : (uProg gl r).ResetFirst) _ _) _

/-- The lanes of the level `0` are long enough for every `CNOT` of the program. -/
theorem walkDist_colW_lt (gl : List (RGate ι)) (r : ℕ) (a b : WQ gl r) :
    walkDist (colW gl r) a b + 1 ≤ Fintype.card (WQ gl r) := by
  have := (Fintype.equivFin (WQ gl r) a).isLt
  have := (Fintype.equivFin (WQ gl r) b).isLt
  unfold walkDist colW
  split_ifs <;> omega

/-- **The fault-tolerant circuit on two lines is placed on two lines** (Section 15.2.2): every
`CNOT` acts on neighbours of two lines, and a site holds one qubit in use at a time. -/
theorem placed_lftW (gl : List (RGate ι)) (r l : ℕ) : (lftW gl r l).Placed :=
  placed_ltower (isSched_lbase _ _ _) (isFull_lbase _ _ _)
    (placed_lbase _ _ (fun _ _ h => (Fintype.equivFin (WQ gl r)).injective (Fin.ext h))
      (Fintype.card (WQ gl r)) fun _ _ _ _ => walkDist_colW_lt gl r _ _) l

/-- **The fault-tolerant circuit on two lines under noise**: block-local CP faults seeing the
selected gate at every location, wait locations and walks included, its qubits, the
environments and a reference starting in an arbitrary joint state. -/
noncomputable def lftNoisyW (gl : List (RGate ι)) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((lftW gl r l).n + 2)) (ι → F2) :=
  (lftW gl r l).spec.noisyJoint (resetFirst_lftW gl r l)

/-- **The number of locations of the fault-tolerant circuit on two lines**, wait locations and
walks included. -/
noncomputable def lftSizeW (gl : List (RGate ι)) (r l : ℕ) : ℕ :=
  (lftW gl r l).n + 2

/-- **The threshold rate on two lines**: `p_T = 1 / (2 lC)`. -/
noncomputable def lThreshold : ℝ := 1 / (2 * (lC : ℝ))

/-- **The error bound on two lines at `r` rounds and the level `l`**, for a word of `k` gates
on `m` qubits at the rate `p`: `300 U ^ 4 (lC p) ^ (2 ^ l) / lC` for the `U = locU r k m`
locations of the program, each standing for at most `203 U ^ 3` locations of the level `0`
(walks and waits), and the error `√X + X / 2` of the distilled magic states,
`X = k 105 ^ (2 ^ r - 1) (lInj p) ^ (2 ^ r)`. -/
noncomputable def errL (p : ℝ) (r l k m : ℕ) : ℝ :=
  300 * (locU r k m : ℝ) ^ 4 * (1 / (lC : ℝ) * ((lC : ℝ) * p) ^ 2 ^ l) +
    (√(k * (105 ^ (2 ^ r - 1) * ((lInj : ℝ) * p) ^ 2 ^ r)) +
      k * (105 ^ (2 ^ r - 1) * ((lInj : ℝ) * p) ^ 2 ^ r) / 2)

/-- **The size bound on two lines**: `K T ^ 4 log (2 + T / ε) ^ a`. -/
noncomputable def lBound (K : ℝ) (a T : ℕ) (ε : ℝ) : ℝ :=
  K * (T : ℝ) ^ 4 * Real.log (2 + T / ε) ^ a

/-- The program has at least as many locations as qubits. -/
theorem card_WQ_add_two_le (gl : List (RGate ι)) (r : ℕ) :
    Fintype.card (WQ gl r) + 2 ≤ locU r gl.length (Fintype.card ι) := by
  refine le_trans ?_ (length_uProg_le gl r)
  rw [progKs, List.length_append, length_resetKs]
  exact Nat.add_le_add_right (Nat.le_add_right _ _) 2

/-- **The error on two lines at `r` rounds and the level `l`**: below the threshold rate,
adversarial noise of rate at most `p` on the fault-tolerant circuit on two lines, started in an
arbitrary joint state, gives the measurement distribution of the word on `|0…0⟩` within
`errL`. -/
theorem statDist_lftNoisyW_le (gl : List (RGate ι)) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < lThreshold) {I : Type} [Fintype I] (ν : AdvNoise (lftNoisyW gl r l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errL p r l gl.length (Fintype.card ι) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_lftW gl r l) ν
  have hC : (0 : ℝ) < lC :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.choose_pos (by norm_num)) (by norm_num [lD]))
  have hCp : (lC : ℝ) * p ≤ 1 / 2 := by
    unfold lThreshold at hp
    rw [lt_div_iff₀ (by positivity)] at hp
    linarith
  set W := Fintype.card (WQ gl r) with hW
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_ltower (lbase (uProg gl r) (colW gl r) W)
    (isSched_lbase _ _ _) (isFull_lbase _ _ _) hp0 hCp l ν' fun L => by rw [hr]; exact hν L
  set N₀ := (progKs (wordCirc gl r)
    (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length with hN₀
  set U := locU r gl.length (Fintype.card ι) with hU
  set D₀ := 2 * (7 * W + 1) * (N₀ + 1 + 2) + 1 with hD₀
  set q : ℝ := (lInj : ℝ) * p with hq
  set δ : ℝ := 1 / (lC : ℝ) * ((lC : ℝ) * p) ^ 2 ^ l with hδ
  have hq0 : 0 ≤ q := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hD : ∀ y, ((uProg gl r).lconv (colW gl r) W).wlen
      ((uProg gl r).ltime (colW gl r) W fun j => j.val) y ≤ D₀ :=
    QSpec.wlen_ltime_le (uProg gl r).isSched_val (G := N₀ + 1)
      (fun j q _ => ((uProg gl r).gap_le _ j q).trans (by have := j.isLt; omega)) (colW gl r) W
  have hrr : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq0, hδ0]
  obtain ⟨ν₁, ho₁, hr₁⟩ := QSpec.profileReduces_wfill ((uProg gl r).lconv (colW gl r) W)
    ((uProg gl r).ltime (colW gl r) W fun j => j.val) hD I hrr ν₀ hr₀
  have hrr₁ : (0 : Bool → ℝ) ≤ fun b => if b then q else (D₀ : ℝ) * δ := fun b => by
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity
  obtain ⟨ν₂, ho₂, hr₂⟩ := (uProg gl r).profileReduces_lconv (colW gl r) W I hrr₁ ν₁
    fun L => (hr₁ L).trans (le_of_eq (by
      cases ((uProg gl r).lconv (colW gl r) W).injKind L <;>
        simp only [Bool.false_eq_true, ite_false, ite_true]))
  have h := statDist_prog_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (plain_wordCirc gl r) hq0 (by positivity : (0 : ℝ) ≤ ((7 * W + 1 : ℕ) : ℝ) * (D₀ * δ))
    ν₂ fun L => by
      refine (hr₂ L).trans (le_of_eq ?_)
      change (fun b => if b then q else ((7 * W + 1 : ℕ) : ℝ) *
          (fun b => if b then q else (D₀ : ℝ) * δ) false) ((uProg gl r).injKind L) =
        if (uProg gl r).injKind L = true then q else ((7 * W + 1 : ℕ) : ℝ) * (D₀ * δ)
      cases (uProg gl r).injKind L <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  have hw : wordLaw gl = (ccirc gl.get).adaptLaw (embed (cmag gl.get).ι sigmaT) :=
    (adaptLaw_ccirc_word gl).symm
  rw [Fac.dep_depth, ← hw] at h
  refine le_of_eq_of_le (congrArg (fun d => statDist d (wordLaw gl))
    (ho₂.trans (ho₁.trans (ho₀.trans ho))).symm) ?_
  have hk : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := by
    exact_mod_cast card_TIdx_le gl.get
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  have hN : N₀ + 2 ≤ U := length_uProg_le gl r
  have hWU : W + 2 ≤ U := card_WQ_add_two_le gl r
  have hcoef : (N₀ + 2) * ((7 * W + 1) * D₀) ≤ 300 * U ^ 4 := by
    have h7 : 7 * W + 1 ≤ 7 * U := by omega
    have hD' : D₀ ≤ 29 * U ^ 2 := by nlinarith
    have hm := Nat.mul_le_mul hN (Nat.mul_le_mul h7 hD')
    have he : U * (7 * U * (29 * U ^ 2)) = 203 * U ^ 4 := by ring
    omega
  have hcoef' : (((N₀ + 2 : ℕ) : ℝ)) * (((7 * W + 1 : ℕ) : ℝ) * (D₀ * δ)) ≤
      300 * (U : ℝ) ^ 4 * δ := by
    have : (((N₀ + 2 : ℕ) : ℝ)) * (((7 * W + 1 : ℕ) : ℝ) * D₀) ≤ 300 * (U : ℝ) ^ 4 := by
      exact_mod_cast hcoef
    nlinarith
  unfold errL
  refine le_trans h (add_le_add hcoef'
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

/-- **The size on two lines at `r` rounds and the level `l`**: at most
`lF ^ l · 300 U ^ 4` locations, `U = locU r k m`. -/
theorem lftSizeW_le (gl : List (RGate ι)) (r l : ℕ) :
    (lftSizeW gl r l : ℝ) ≤
      (lF : ℝ) ^ l * (300 * (locU r gl.length (Fintype.card ι) : ℝ) ^ 4) := by
  set U := locU r gl.length (Fintype.card ι) with hU
  set W := Fintype.card (WQ gl r) with hW
  have h1 := ltower_card_le (isSched_lbase (uProg gl r) (colW gl r) W)
    (isFull_lbase (uProg gl r) (colW gl r) W) l
  have h2 : (lbase (uProg gl r) (colW gl r) W).n + 2 + Fintype.card (LQ (WQ gl r) W) ≤
      300 * U ^ 4 := by
    change ((uProg gl r).lconv (colW gl r) W).wn
      ((uProg gl r).ltime (colW gl r) W fun j => j.val) + 2 + _ ≤ _
    rw [QSpec.wn_add_two]
    set n := (progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length
    have hn : n + 2 ≤ U := length_uProg_le gl r
    have hWU : W + 2 ≤ U := card_WQ_add_two_le gl r
    have hD := QSpec.wlen_ltime_le (uProg gl r).isSched_val (G := n + 1)
      (fun j q _ => ((uProg gl r).gap_le _ j q).trans (by have := j.isLt; omega)) (colW gl r) W
    have hs := Finset.sum_le_card_nsmul Finset.univ _ _ fun y _ => hD y
    have hln := (uProg gl r).ln_add_two_le (colW gl r) W
    have hc : Fintype.card (LQ (WQ gl r) W) = W * (2 * W + 1) := by
      simp only [LQ, Lane, Fintype.card_prod, Fintype.card_option, Fintype.card_bool,
        Fintype.card_fin]
      ring
    simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    rw [hc]
    have hL : (uProg gl r).ln (colW gl r) W + 2 ≤ 9 * U ^ 2 := by nlinarith
    have hD' : 2 * (7 * W + 1) * (n + 1 + 2) + 1 ≤ 19 * U ^ 2 := by nlinarith
    have hm := Nat.mul_le_mul hL hD'
    nlinarith
  have h3 : lftSizeW gl r l ≤ lF ^ l * (300 * U ^ 4) := by
    unfold lftSizeW lftW
    exact (Nat.le_of_add_right_le h1).trans (Nat.mul_le_mul_left _ h2)
  exact_mod_cast h3

-- SKEL unit=g15.lcp_book size=L route=as exists_rl_wBound: logb 2 lF ≤ 42, U ^ 4 gives 16
/-- **The choice of the rounds and the level on two lines**: there is a constant `K` such that,
for every rate `p` below the threshold, every word of `k` gates on `m ≥ 1` qubits and every
`ε > 0`, there are `r` and `l` with size bound at most `K T ^ 4 log (2 + T / ε) ^ 64`,
`T = k + 2 m`, and, when `ε < 1`, with `errL` at most `ε`. -/
theorem exists_rl_lBound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < lThreshold → ∀ (k m : ℕ), 0 < m →
      ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → errL p r l k m ≤ ε) ∧
        (lF : ℝ) ^ l * (300 * (locU r k m : ℝ) ^ 4) ≤ lBound K 64 (k + 2 * m) ε := by
  sorry

/-- **The size bound of a compiled circuit on two lines**: a bound
`K₁ T' ^ 4 log (2 + T' / (ε / 2)) ^ 64` in `T' = N + 2 m`, for a word of
`N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, is a bound `K T ^ 4 log (2 + T / ε) ^ 80` in
`T = n + 2 m`. -/
theorem lBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < m → 0 < ε →
      (N : ℝ) ≤ polyBound K₂ 4 n (ε / 2) →
      lBound K₁ 64 (N + 2 * m) (ε / 2) ≤ lBound K 80 (n + 2 * m) ε := by
  set c : ℝ := 5 + 2 * Real.log (32 * (K₂ + 1)) with hc
  have hlc : 0 ≤ Real.log (32 * (K₂ + 1)) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K₁ * (16 * (K₂ + 1)) ^ 4 * c ^ 64, by positivity, ?_⟩
  intro n N m ε hm hε hN
  unfold polyBound at hN
  unfold lBound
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
  have h4 : Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 64 ≤ (c * Λ) ^ 64 :=
    pow_le_pow_left₀ hL0 h3 64
  have h5 : ((N : ℝ) + 2 * m) ^ 4 ≤ (16 * (K₂ + 1) * T * Λ ^ 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hNm 4
  calc K₁ * (N + 2 * m) ^ 4 * Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 64
      ≤ K₁ * (16 * (K₂ + 1) * T * Λ ^ 4) ^ 4 * (c * Λ) ^ 64 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 h₁) h4 (pow_nonneg hL0 64) (by positivity)
    _ = _ := by ring

/-- **The threshold theorem on two lines for Clifford + `T` words** (Section 15.2.2 with
Theorem 10.4). There is a constant `K` such that, for every rate `p` below
`p_T = 1 / (2 lC)`, every word over `H`, `T`, `T†`, `CNOT` on a nonempty register and every
`ε > 0`, there are `r` and `l` such that the fault-tolerant circuit `lftW gl r l` is a circuit in
time steps without idle qubits, placed on two lines with nearest-neighbour `CNOT`s, gives under
every adversarial noise of rate at most `p` at every location, wait locations included, an
outcome distribution within `ε` of the measurement distribution of the word on `|0…0⟩`, and has
at most `K T ^ 4 log (2 + T / ε) ^ 64` locations, `T = k + 2 m`.

**Scope restriction:** as the module docstring. -/
theorem threshold_cliffordT_local :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < lThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (lftW gl r l).spec.IsSched (lftW gl r l).time ∧
          (lftW gl r l).spec.IsFull (lftW gl r l).time ∧
          (lftW gl r l).Placed ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (lftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (lftSizeW gl r l : ℝ) ≤ lBound K 64 (gl.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K, hK0, hK⟩ := exists_rl_lBound
  refine ⟨K, hK0, fun {p} hp0 hp ι _ _ _ gl ε hε => ?_⟩
  obtain ⟨r, l, hb, hs⟩ := hK hp0 hp gl.length (Fintype.card ι) Fintype.card_pos hε
  refine ⟨r, l, isSched_lftW gl r l, isFull_lftW gl r l, placed_lftW gl r l, fun ν hν => ?_,
    (lftSizeW_le gl r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_lftNoisyW_le gl r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans h

/-- **The threshold theorem on two lines with nearest-neighbour gates and CP faults**
(Section 15.2.2 with Theorem 10.4 and Section 15.1.1). As `threshold_cliffordT_local`, for
every circuit `c` of gates of a finite family applied to `|0…0⟩` and followed by the
measurement of every qubit, with at most `K T ^ 4 log (2 + T / ε) ^ 80` locations,
`T = n + 2 m`: the fault-tolerant circuit is a circuit in time steps without idle qubits, every
`CNOT` acts on neighbours of two lines (a column, or neighbouring columns of the top line; in
particular neighbours of `Geometry.StripAdj` and of the square lattice), a site holds one qubit
in use at a time, and adversarial noise of rate at most `p` at every location, wait locations
included, gives an outcome distribution within `ε` of the outcome law of `c`.

**Scope restriction:** as the module docstring: block-local CP faults with one environment per
qubit; size quartic in `T` up to logarithms; the protocols and ideal circuits of
`threshold_gateSet_wait`. -/
theorem threshold_gateSet_local {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < lThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (lftW gl r l).spec.IsSched (lftW gl r l).time ∧
          (lftW gl r l).spec.IsFull (lftW gl r l).time ∧
          (lftW gl r l).Placed ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (lftNoisyW gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (lftSizeW gl r l : ℝ) ≤ lBound K 80 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_cliffordT_local
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨K, -, hK⟩ := lBound_comp hK₁ hK₂
  refine ⟨K, fun {p} hp0 hp ι _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, hP, herr, hsize⟩ := h₁ hp0 hp gl (half_pos hε)
  refine ⟨gl, r, l, hS, hF, hP, fun ν hν => ?_,
    hsize.trans (hK c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

end FProg

end MemTower

end HilbertMB
