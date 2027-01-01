/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Schedule.ParBook
import FTQCLean.FT.Universal.Schedule.LinComp

/-!
# The fault-tolerant circuit of a Clifford + `T` word in time steps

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
* `FProg.ftL`, `FProg.ftNoisyL`: the fault-tolerant circuit and the circuit under noise.
* `FProg.wsize`, `FProg.linN`, `FProg.errL`: the size of a word in time steps, the bound on the
  scheduled program, the error bound.

## Main statements

* `FProg.statDist_ftNoisyL_le`: the error at `r` and `l`.

Theorem 10.4 itself, for every finite family of instruments chosen by the records, is
`CRec.threshold_instrument` (`FTQCLean.FT.Universal.Adaptive.InstrumentFinal`).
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

/-- **At most `10⁴ 15 ^ r W` locations are attributed to one location** of the program. -/
theorem wlen_wordTime_le [Nonempty ι] (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ)
    (j : Fin ((progKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2)) :
    (uProg gl r).wlen (wordTime gl σ r) j ≤ linN r (wsize gl σ) :=
  (wlen_prog_le _ _ _ j).trans ((Nat.add_le_add_right (by unfold locU; omega) _).trans
    (locU_add_span_le gl σ r))

/-- **The program of a word in time steps with noise of two rates**: noise of rate at most `q` at
the injections and at most `δ` at the other locations, wait locations included, gives the
measurement distribution of the word on `|0…0⟩` within `N ^ 2 δ + √X + X / 2`, `N = 10⁴ 15 ^ r W`
and `X = k 105 ^ (2 ^ r - 1) q ^ (2 ^ r)`. -/
theorem statDist_linSched_le [Nonempty ι] (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ)
    {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 ≤ δ) {I : Type} [Fintype I]
    (ν : AdvNoise ((linSched gl σ r).spec.circuit.noisyViewAny (linSched gl σ r).spec.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ if (linSched gl σ r).spec.injKind L = true then q else δ) :
    statDist ν.out (wordLaw gl) ≤ (linN r (wsize gl σ) : ℝ) ^ 2 * δ +
      (√(gl.length * (105 ^ (2 ^ r - 1) * q ^ 2 ^ r)) +
        gl.length * (105 ^ (2 ^ r - 1) * q ^ 2 ^ r) / 2) := by
  refine statDist_prog_of_profileReduces (ccirc gl.get) (cmag gl.get) r (plain_wordCirc gl r)
    (adaptLaw_ccirc_word gl) (card_TIdx_le gl.get)
    (fun hx => QSpec.profileReduces_wfill (uProg gl r) (wordTime gl σ r)
      (wlen_wordTime_le gl σ r) I hx) ?_ hq hδ ν hν
  rw [sq]
  exact_mod_cast Nat.mul_le_mul_right _ ((length_uProg_le gl r).trans
    ((Nat.le_add_right _ _).trans (locU_add_span_le gl σ r)))

/-- **The error at `r` rounds and the level `l`**: below the threshold rate, adversarial noise of
rate at most `p` on the fault-tolerant circuit of a word in time steps, wait locations included,
gives the measurement distribution of the word on `|0…0⟩` within `errL`. -/
theorem statDist_ftNoisyL_le [Nonempty ι] (gl : List (RGate ι)) (σ : Fin gl.length → ℕ)
    (hσ : WSched gl.get σ) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < wThreshold) {I : Type}
    [Fintype I] (ν : AdvNoise (ftNoisyL gl σ r l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errL p r l gl.length (linN r (wsize gl σ)) := by
  refine (QSpec.noisyJoint_realizedIn (resetFirst_ftL gl σ r l)).statDist_le
    (fun ν' hν' => ?_) ν hν
  obtain ⟨ν₀, ho, hr⟩ := exists_advNoise_wtower (linSched gl σ r) (isSched_linSched hσ r)
    (isFull_linSched hσ r) hp0 (wC_mul_le_half hp) l ν' hν'
  refine le_of_eq_of_le (congrArg (statDist · (wordLaw gl)) ho.symm) ?_
  exact statDist_linSched_le gl σ r (by positivity) (by positivity) ν₀ hr

end FProg

end MemTower

end HilbertMB
