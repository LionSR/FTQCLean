/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParBook
import FTQCSkel.FT.Universal.LinComp

/-!
# Theorem 10.4 with the size of the book for Clifford + `T` words in time steps

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (threshold
theorem for the basic model of fault tolerance: an ideal circuit of `T` locations, wait
locations included, is simulated to accuracy `ε` by a fault-tolerant circuit of
`O(T polylog (T / ε))` locations), in the circuit model of Definition 10.1, with the proof of
Section 14.7.2 and Section 15.5.1 for the wait locations.

`ParBook` runs the program of a word one location per step, which costs `T ^ 2`. Here the
word comes with time steps `σ` (`WSched`), and its program runs at the steps `wordTime`: the
consumer gate by gate at the steps of the word, each magic-state factory just in time and its
fifteen copies side by side. Levels `1` to `l` are the tower `wtower` of `ParTower`, unchanged.
The filled program has `O(15 ^ r W)` locations, `W = k + m + Σ wspan` the gates, qubits and
spans of the word in time steps, and at most as many wait locations before any one location;
the noise of the level `0` at a non-injection location is that many times the rate of a
logical location, which the choice of `l` absorbs.

## Main definitions

* `FProg.wordTime`, `FProg.linSched`: the program of a word in time steps, scheduled.
* `FProg.ftL`, `FProg.ftNoisyL`, `FProg.ftSizeL`: the fault-tolerant circuit, under noise, and
  its number of locations.
* `FProg.wsize`, `FProg.linN`, `FProg.errL`: the size of a word in time steps, the bound on the
  scheduled program, the error bound.

## Main statements

* `FProg.statDist_ftNoisyL_le`, `FProg.ftSizeL_le`: the error and the size at `r` and `l`.
* `FProg.exists_rl_linBound`: the choice of `r` and `l`.
* `FProg.threshold_cliffordT_lin`: Theorem 10.4 with the size `K W log (2 + W / ε) ^ 24`.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The scheduled program -/

/-- **The schedule of the program of a word in time steps** with `r` rounds of distillation. -/
noncomputable def wordTime (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ) :
    Fin ((progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length +
      2) → ℕ :=
  progTime (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))
    (wordLabTime gl σ r)

/-- The schedule of the program of a word in time steps is valid. -/
theorem isSched_wordTime {gl : List (RGate ι)} {σ : Fin gl.length → ℕ} (hσ : WSched gl.get σ)
    (r : ℕ) : (uProg gl r).IsSched (wordTime gl σ r) :=
  isSched_progTime _ _ (opSched_wordLabTime hσ r)

/-- **The program of a word in time steps**: its steps `wordTime`, every qubit carrying a wait
location at every step between two of its locations. -/
noncomputable def linSched (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ) :
    TSpec (WQ gl r) (ι → F2) where
  n := (uProg gl r).wn (wordTime gl σ r)
  spec := (uProg gl r).wfill (wordTime gl σ r)
  time := (uProg gl r).wtime (wordTime gl σ r)

/-- The program of a word in time steps is a circuit in time steps (Definition 10.1). -/
theorem isSched_linSched {gl : List (RGate ι)} {σ : Fin gl.length → ℕ} (hσ : WSched gl.get σ)
    (r : ℕ) : (linSched gl σ r).spec.IsSched (linSched gl σ r).time :=
  QSpec.isSched_wfill (isSched_wordTime hσ r)

/-- No qubit of the program of a word in time steps is idle (Definition 10.1, item 3). -/
theorem isFull_linSched {gl : List (RGate ι)} {σ : Fin gl.length → ℕ} (hσ : WSched gl.get σ)
    (r : ℕ) : (linSched gl σ r).spec.IsFull (linSched gl σ r).time :=
  QSpec.isFull_wfill (isSched_wordTime hσ r)

/-- **The fault-tolerant circuit of a word in time steps**: the level `l` of the tower with wait
locations of its scheduled program with `r` rounds of distillation. -/
noncomputable def ftL (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r l : ℕ) :
    TSpec (towerQ (WQ gl r) l) (ι → F2) :=
  wtower (linSched gl σ r) l

/-- **The fault-tolerant circuit is a circuit in time steps** (Definition 10.1). -/
theorem isSched_ftL {gl : List (RGate ι)} {σ : Fin gl.length → ℕ} (hσ : WSched gl.get σ)
    (r l : ℕ) : (ftL gl σ r l).spec.IsSched (ftL gl σ r l).time :=
  isSched_wtower (isSched_linSched hσ r) l

/-- **No qubit of the fault-tolerant circuit is idle** (Definition 10.1, item 3). -/
theorem isFull_ftL {gl : List (RGate ι)} {σ : Fin gl.length → ℕ} (hσ : WSched gl.get σ)
    (r l : ℕ) : (ftL gl σ r l).spec.IsFull (ftL gl σ r l).time :=
  isFull_wtower (isSched_linSched hσ r) (isFull_linSched hσ r) l

/-- The fault-tolerant circuit resets every qubit before using it. -/
theorem resetFirst_ftL (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r l : ℕ) :
    (ftL gl σ r l).spec.ResetFirst :=
  resetFirst_wtower
    (QSpec.resetFirst_wfill (resetFirst_prog _ _ : (uProg gl r).ResetFirst) _) l

/-- **The fault-tolerant circuit under noise**: block-local CP faults seeing the selected gate
at every location, wait locations included, started in an arbitrary joint state. -/
noncomputable def ftNoisyL (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((ftL gl σ r l).n + 2)) (ι → F2) :=
  (ftL gl σ r l).spec.noisyJoint (resetFirst_ftL gl σ r l)

/-- **The number of locations of the fault-tolerant circuit**, wait locations included. -/
noncomputable def ftSizeL (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r l : ℕ) : ℕ :=
  (ftL gl σ r l).n + 2

/-! ### Sizes and errors -/

/-- **The size of a word in time steps**: its gates, its qubits and the spans of its qubits. It
is at most three times the number of locations of the word in time steps (its gates, the
preparation and the measurement of every qubit, and the wait locations of every qubit between
its first and its last gate), and at least half of it. -/
def wsize (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) : ℕ :=
  gl.length + Fintype.card ι + ∑ j, wspan gl.get σ j

/-- **The bound on the scheduled program**: `10⁴ 15 ^ r W` locations. -/
def linN (r W : ℕ) : ℕ :=
  10000 * 15 ^ r * W

/-- **The error bound at `r` rounds and the level `l`** for a word of `k` gates whose scheduled
program has at most `N` locations and at most `N` locations attributed to each location: the
failure of the level, `N ^ 2 (C_w p) ^ (2 ^ l) / C_w`, and the error `√X + X / 2` of the
distilled magic states, `X = k 105 ^ (2 ^ r - 1) (73443 p) ^ (2 ^ r)`. -/
noncomputable def errL (p : ℝ) (r l k N : ℕ) : ℝ :=
  (N : ℝ) ^ 2 * (1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l) +
    (√(k * (105 ^ (2 ^ r - 1) * ((wInj : ℝ) * p) ^ 2 ^ r)) +
      k * (105 ^ (2 ^ r - 1) * ((wInj : ℝ) * p) ^ 2 ^ r) / 2)

/-- **The locations and the spans of the program of a word in time steps**: the bound
`56 · 15 ^ r k + 7 m + 3` on its locations plus the spans of its qubits, record qubits and spare
qubit is at most `10⁴ 15 ^ r W`. -/
theorem locU_add_span_le [Nonempty ι] (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ) :
    locU r gl.length (Fintype.card ι) +
      (∑ q : (wordCirc gl r).C.Q, (2 * opSpan (wordLabTime gl σ r) (wordCirc gl r).C.prog q + 2) +
        2 * Fintype.card (wordCirc gl r).C.L + 2) ≤ linN r (wsize gl σ) := by
  have hS := sum_opSpan_wordLabTime_le gl σ r
  have hQ : Fintype.card (wordCirc gl r).C.Q = Fintype.card ι + gl.length +
      Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).Q := by
    change Fintype.card ((ι ⊕ Fin gl.length) ⊕ (TIdx gl.get × (Fac.depth r).Q)) = _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hL : Fintype.card (wordCirc gl r).C.L =
      Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).L +
        (4 * gl.length + 2 * Fintype.card ι) := by
    change Fintype.card ((TIdx gl.get × (Fac.depth r).L) ⊕ (ccirc gl.get).C.L) = _
    rw [Fintype.card_sum, Fintype.card_prod, card_ccirc_L]
  have ht := card_TIdx_le gl.get
  have h1 := card_Q_depth r
  have h2 := card_L_depth r
  have hr : r < 15 ^ r := Nat.lt_pow_self (by norm_num)
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    hQ, hL]
  unfold locU linN wsize
  have hX : 0 < 15 ^ r := by positivity
  have e1 : 2 * (Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).Q) ≤
      7 * (gl.length * 15 ^ r) := by nlinarith
  have e2 : 2 * (Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).L) ≤
      35 * (gl.length * 15 ^ r) := by nlinarith
  have e3 : gl.length * r ≤ gl.length * 15 ^ r := Nat.mul_le_mul_left _ hr.le
  have e4 : gl.length ≤ gl.length * 15 ^ r := Nat.le_mul_of_pos_right _ hX
  have e5 : Fintype.card ι ≤ Fintype.card ι * 15 ^ r := Nat.le_mul_of_pos_right _ hX
  have e6 : ∑ j, wspan gl.get σ j ≤ (∑ j, wspan gl.get σ j) * 15 ^ r :=
    Nat.le_mul_of_pos_right _ hX
  have e7 : 1 ≤ Fintype.card ι * 15 ^ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize ∑ q, opSpan (wordLabTime gl σ r) (wordCirc gl r).C.prog q = O at hS ⊢
  generalize ∑ j, wspan gl.get σ j = W at hS e6 ⊢
  generalize Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).Q = a at e1 ⊢
  generalize Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).L = b at e2 ⊢
  generalize 15 ^ r = X at *
  linarith

/-- **The scheduled program of a word in time steps** has at most `10⁴ 15 ^ r W` locations,
wait locations included. -/
theorem wn_wordTime_le [Nonempty ι] {gl : List (RGate ι)} {σ : Fin gl.length → ℕ}
    (hσ : WSched gl.get σ) (r : ℕ) :
    (uProg gl r).wn (wordTime gl σ r) + 2 ≤ linN r (wsize gl σ) := by
  rw [QSpec.wn_add_two]
  exact (wtot_prog_le _ _ (opSched_wordLabTime hσ r)).trans
    ((Nat.add_le_add_right (length_uProg_le gl r) _).trans (locU_add_span_le gl σ r))

/-- **At most `10⁴ 15 ^ r W` locations are attributed to one location** of the program. -/
theorem wlen_wordTime_le [Nonempty ι] (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ)
    (j : Fin ((progKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2)) :
    (uProg gl r).wlen (wordTime gl σ r) j ≤ linN r (wsize gl σ) :=
  (wlen_prog_le _ _ _ j).trans ((Nat.add_le_add_right (by unfold locU; omega) _).trans
    (locU_add_span_le gl σ r))

/-- **The error at `r` rounds and the level `l`**: below the threshold rate, adversarial noise of
rate at most `p` on the fault-tolerant circuit of a word in time steps, wait locations included,
gives the measurement distribution of the word on `|0…0⟩` within `errL`. -/
theorem statDist_ftNoisyL_le [Nonempty ι] (gl : List (RGate ι)) (σ : Fin gl.length → ℕ)
    (hσ : WSched gl.get σ) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < wThreshold) {I : Type}
    [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errL p r l gl.length (linN r (wsize gl σ)) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_ftL gl σ r l) ν
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_wtower (linSched gl σ r) (isSched_linSched hσ r)
    (isFull_linSched hσ r) hp0 (wC_mul_le_half hp) l ν' fun L => by rw [hr]; exact hν L
  set N := linN r (wsize gl σ) with hN
  set q : ℝ := (wInj : ℝ) * p with hq
  set δ : ℝ := 1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l with hδ
  have hq0 : 0 ≤ q := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hrr : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq0, hδ0]
  obtain ⟨ν₁, ho₁, hr₁⟩ := QSpec.profileReduces_wfill (uProg gl r) (wordTime gl σ r)
    (wlen_wordTime_le gl σ r) I hrr ν₀ hr₀
  have h := statDist_prog_comp_le (ccirc gl.get) (cmag gl.get) (Fac.depth r)
    (plain_wordCirc gl r) hq0 (by positivity : (0 : ℝ) ≤ N * δ) ν₁ fun L => by
      refine (hr₁ L).trans (le_of_eq ?_)
      change (fun b => if b then q else (N : ℝ) * δ) ((uProg gl r).injKind L) =
        if (uProg gl r).injKind L = true then q else N * δ
      cases (uProg gl r).injKind L <;> simp
  have hw : wordLaw gl = (ccirc gl.get).adaptLaw (embed (cmag gl.get).ι sigmaT) :=
    (adaptLaw_ccirc_word gl).symm
  rw [Fac.dep_depth, ← hw] at h
  refine le_of_eq_of_le (congrArg (fun d => statDist d (wordLaw gl))
    (ho₁.trans (ho₀.trans ho)).symm) ?_
  have hk : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := by
    exact_mod_cast card_TIdx_le gl.get
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  have hN₀ : (((progKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (length_uProg_le gl r).trans ((Nat.le_add_right _ _).trans
      (locU_add_span_le gl σ r))
  have hN' : (((progKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 : ℕ) : ℝ) * (N * δ) ≤
      (N : ℝ) ^ 2 * δ := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hN₀ (by positivity)
  unfold errL
  refine le_trans h (add_le_add hN'
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

/-- **The size at `r` rounds and the level `l`**: at most `(1836 · 459) ^ l 10⁴ 15 ^ r W`. -/
theorem ftSizeL_le [Nonempty ι] {gl : List (RGate ι)} {σ : Fin gl.length → ℕ}
    (hσ : WSched gl.get σ) (r l : ℕ) :
    (ftSizeL gl σ r l : ℝ) ≤ (1836 * 459) ^ l * (linN r (wsize gl σ) : ℝ) := by
  have h1 := wtower_card_le (isSched_linSched hσ r) (isFull_linSched hσ r) l
  have h3 : ftSizeL gl σ r l ≤ (1836 * 459) ^ l * linN r (wsize gl σ) :=
    h1.trans (Nat.mul_le_mul_left _ (wn_wordTime_le hσ r))
  exact_mod_cast h3

-- SKEL unit=g10.lin_book size=M route=the proof of exists_rl_wChoice and exists_rl_wBound with
--   locU r k m ^ 2 replaced by linN r W (the error term N ^ 2 is the same shape as 2 locU ^ 2):
--   r from DRec.exists_pow_two_pow_le on 7711515 p (yW p ε k, 15 ^ r ≤ 15 y ^ 4, k ≤ W), l
--   from DRec.exists_pow_two_pow_le on C_w p with N ≤ 10⁴ · 15 y ^ 4 W (xW, 842724 ^ l ≤
--   842724 x ^ 20, logb_two_842724_le); then y ≤ c Λ and x ≤ c Λ, Λ = log (2 + W / ε), give
--   the size ≤ K W Λ ^ 24; p = 0 and ε ≥ 1 with r = l = 0
/-- **The choice of the rounds and the level** (Section 14.7.2, eqs. (14.58) to (14.60)): there
is a constant `K` such that, for every rate `p` below the threshold, all `k ≤ W` with `W ≥ 1`
and every `ε > 0`, there are `r` and `l` with size bound `(1836 · 459) ^ l 10⁴ 15 ^ r W` at most
`K W log (2 + W / ε) ^ 24` and, when `ε < 1`, with `errL` at most `ε`. -/
theorem exists_rl_linBound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < wThreshold → ∀ (k W : ℕ), k ≤ W → 0 < W →
      ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → errL p r l k (linN r W) ≤ ε) ∧
        (1836 * 459 : ℝ) ^ l * (linN r W : ℝ) ≤ polyBound K 24 W ε := by
  sorry

/-! ### Theorem 10.4 for words in time steps -/

/-- **The threshold theorem with the size of the book for Clifford + `T` words in time steps**
(Theorem 10.4 in the model of Definition 10.1). There is a constant `K` such that, for every
rate `p` below `p_T = 1 / (2 C(1363, 2) · 1836 ^ 2)`, every word over `H`, `T`, `T†`, `CNOT` on
a nonempty register with time steps `σ` (gates of one step on disjoint qubits) and every
`ε > 0`, there are `r` and `l` such that the fault-tolerant circuit `ftL gl σ r l` is a circuit
in time steps without idle qubits, gives under every adversarial noise of rate at most `p` at
every location, wait locations included, an outcome distribution within `ε` of the measurement
distribution of the word on `|0…0⟩`, and has at most `K W log (2 + W / ε) ^ 24` locations,
`W = wsize gl σ` (within a factor `3` of the number of locations of the word in time steps,
wait locations included).

**Scope restriction:** the concatenated Steane code with `t = 1` and distilled magic states,
indexed by two numbers `r` and `l` (the book indexes its family by one); block-local CP faults
seeing the gate selected by the noiseless classical controller (Definition 10.1, item 5); no
wait location on a qubit before its first location or after its last one. -/
theorem threshold_cliffordT_lin :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι))
        (σ : Fin gl.length → ℕ), WSched gl.get σ → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
          (ftL gl σ r l).spec.IsSched (ftL gl σ r l).time ∧
          (ftL gl σ r l).spec.IsFull (ftL gl σ r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (ftSizeL gl σ r l : ℝ) ≤ polyBound K 24 (wsize gl σ) ε := by
  obtain ⟨K, hK0, hK⟩ := exists_rl_linBound
  refine ⟨K, hK0, fun {p} hp0 hp ι _ _ _ gl σ hσ ε hε => ?_⟩
  have hm := Fintype.card_pos (α := ι)
  obtain ⟨r, l, hb, hs⟩ := hK hp0 hp gl.length (wsize gl σ) (by unfold wsize; omega)
    (by unfold wsize; omega) hε
  refine ⟨r, l, isSched_ftL hσ r l, isFull_ftL hσ r l, fun ν hν => ?_,
    (ftSizeL_le hσ r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_ftNoisyL_le gl σ hσ r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans h

end FProg

end MemTower

end HilbertMB
