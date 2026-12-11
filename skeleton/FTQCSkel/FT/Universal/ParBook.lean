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

-- SKEL unit=g10.par_book size=M route=wtower, profileReduces_wfill (D = 2N), statDist_prog_comp_le
/-- **The error at `r` rounds and the level `l`, with wait locations**: below the threshold
rate, adversarial noise of rate at most `p` on the fault-tolerant circuit of a word, wait
locations included, started in an arbitrary joint state, gives the measurement distribution of
the word on `|0…0⟩` within `errW`. -/
theorem statDist_ftNoisyW_le (gl : List (RGate ι)) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < wThreshold) {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyW gl r l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errW p r l gl.length (Fintype.card ι) := by
  sorry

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

-- SKEL unit=g10.par_book size=L route=as exists_rl_polyBound, 1836 * 459 ≤ 2 ^ 20, 15 ≤ 2 ^ 4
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
  sorry

-- SKEL unit=g10.par_book size=M route=as polyBound_comp, with the square of N + 2 m
/-- **The size bound of a compiled circuit**: if a circuit of `n` gates on `m ≥ 1` qubits is
replaced by a word of `N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, a bound
`K₁ T' ^ 2 log (2 + T' / (ε / 2)) ^ 28` in `T' = N + 2 m` is a bound
`K T ^ 2 log (2 + T / ε) ^ 36` in `T = n + 2 m`. -/
theorem wBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < m → 0 < ε →
      (N : ℝ) ≤ polyBound K₂ 4 n (ε / 2) →
      wBound K₁ 28 (N + 2 * m) (ε / 2) ≤ wBound K 36 (n + 2 * m) ε := by
  sorry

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
