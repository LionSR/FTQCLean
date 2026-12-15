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

-- SKEL unit=g15.lcp_book size=S route=progKs = resetKs ++ _, length_resetKs, length_uProg_le
/-- The program has at least as many locations as qubits. -/
theorem card_WQ_add_two_le (gl : List (RGate ι)) (r : ℕ) :
    Fintype.card (WQ gl r) + 2 ≤ locU r gl.length (Fintype.card ι) := by
  sorry

-- SKEL unit=g15.lcp_book size=M route=joint, ltower, wfill, lconv, statDist_prog_comp_le
/-- **The error on two lines at `r` rounds and the level `l`**: below the threshold rate,
adversarial noise of rate at most `p` on the fault-tolerant circuit on two lines, started in an
arbitrary joint state, gives the measurement distribution of the word on `|0…0⟩` within
`errL`. -/
theorem statDist_lftNoisyW_le (gl : List (RGate ι)) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < lThreshold) {I : Type} [Fintype I] (ν : AdvNoise (lftNoisyW gl r l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errL p r l gl.length (Fintype.card ι) := by
  sorry

-- SKEL unit=g15.lcp_book size=S route=ltower_card_le; level 0 by wlen_ltime_le, ln_add_two_le
/-- **The size on two lines at `r` rounds and the level `l`**: at most
`lF ^ l · 300 U ^ 4` locations, `U = locU r k m`. -/
theorem lftSizeW_le (gl : List (RGate ι)) (r l : ℕ) :
    (lftSizeW gl r l : ℝ) ≤
      (lF : ℝ) ^ l * (300 * (locU r gl.length (Fintype.card ι) : ℝ) ^ 4) := by
  sorry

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

-- SKEL unit=g15.lcp_book size=M route=as wBound_comp, the fourth power adding 16 to the exponent
/-- **The size bound of a compiled circuit on two lines**: a bound
`K₁ T' ^ 4 log (2 + T' / (ε / 2)) ^ 64` in `T' = N + 2 m`, for a word of
`N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, is a bound `K T ^ 4 log (2 + T / ε) ^ 80` in
`T = n + 2 m`. -/
theorem lBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < m → 0 < ε →
      (N : ℝ) ≤ polyBound K₂ 4 n (ε / 2) →
      lBound K₁ 64 (N + 2 * m) (ε / 2) ≤ lBound K 80 (n + 2 * m) ε := by
  sorry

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
