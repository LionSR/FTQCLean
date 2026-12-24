/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.Tower
import FTQCLean.FT.RoutedCP.Program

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
* `FProg.lThreshold`, `FProg.lBound`: the threshold rate `1 / (2 lC)`, and the size bound
  `K T ^ 4 log (2 + T / ε) ^ a`.

## Main statements

* `FProg.placed_lftW`: every level is placed on two lines.
* `FProg.threshold_cliffordT_local`, `FProg.threshold_gateSet_local`: the threshold theorem on
  two lines with nearest-neighbour gates, for Clifford + `T` words and for circuits over a
  finite gate set.

**Scope restriction** (the statements of `threshold_gateSet_local`):

* the faults are block-local CP maps seeing the gate selected by the controller, every qubit
  with its own environment, the ancillas used to move a qubit its own
  (`FTQCLean.FT.RoutedCP.Realize`); an environment attached to a site and passed from one qubit
  to the next one placed there is not covered;
* the size is `K T ^ 4 log (2 + T / ε) ^ 80`, not `T polylog`: the logical program runs one
  location at a time on one line, its `CNOT`s on qubits up to the size of the register apart;
  `CRec.threshold_neighbours_local` runs it in parallel, with the size `T polylog` for ideal
  circuits of nearest-neighbour gates, and `CRec.threshold_adaptive_general_local` gives
  `n ^ 3 T polylog` for arbitrary ones;
* the protocols and the ideal circuits are those of `FProg.threshold_gateSet_wait` (concatenated
  Steane code with distilled magic states, two parameters `r` and `l`; no intermediate
  measurements in the ideal circuit, which the theorems just named have).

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
  colQ (WQ gl r) q

/-- **The fault-tolerant circuit on two lines**: the level `l` of the tower on two lines over
the program of the word with `r` rounds of distillation, run one location at a time, its qubits
at the columns `colW`, with lanes as long as the register. -/
noncomputable def lftW (gl : List (RGate ι)) (r l : ℕ) :
    LSpec (ltowerQ (LQ (WQ gl r) (Fintype.card (WQ gl r))) l) (ι → F2) :=
  ltower (lbase (uProg gl r) (colW gl r) (Fintype.card (WQ gl r))) l

/-- **The fault-tolerant circuit on two lines is a circuit in time steps** (Definition 10.1). -/
theorem isSched_lftW (gl : List (RGate ι)) (r l : ℕ) :
    (lftW gl r l).spec.IsSched (lftW gl r l).time :=
  isSched_routedW laneLayout gl r _ _ l

/-- **No qubit of the fault-tolerant circuit on two lines is idle** (Definition 10.1,
item 3). -/
theorem isFull_lftW (gl : List (RGate ι)) (r l : ℕ) :
    (lftW gl r l).spec.IsFull (lftW gl r l).time :=
  isFull_routedW laneLayout gl r _ _ l

/-- The lanes of the level `0` are long enough for every `CNOT` of the program. -/
theorem walkDist_colW_lt (gl : List (RGate ι)) (r : ℕ) (a b : WQ gl r) :
    walkDist (colW gl r) a b + 1 ≤ Fintype.card (WQ gl r) :=
  walkDist_colQ_lt a b

/-- **The fault-tolerant circuit on two lines is placed on two lines** (Section 15.2.2): every
`CNOT` acts on neighbours of two lines, and a site holds one qubit in use at a time. -/
theorem placed_lftW (gl : List (RGate ι)) (r l : ℕ) : (lftW gl r l).Placed :=
  LevelLayout.placed_tower fits_laneLayout (QSpec.isSched_routed (uProg gl r).isSched_val _ _)
    (placed_lbase _ _ colQ_injective
      (Fintype.card (WQ gl r)) fun _ _ _ _ => walkDist_colW_lt gl r _ _) l

/-- **The fault-tolerant circuit on two lines under noise**: block-local CP faults seeing the
selected gate at every location, wait locations and walks included, its qubits, the
environments and a reference starting in an arbitrary joint state. -/
noncomputable def lftNoisyW (gl : List (RGate ι)) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((lftW gl r l).n + 2)) (ι → F2) :=
  routedNoisyW laneLayout gl r (Routes.lane _ (colW gl r) (Fintype.card (WQ gl r)))
    (lsite (colW gl r)) l

/-- **The number of locations of the fault-tolerant circuit on two lines**, wait locations and
walks included. -/
noncomputable def lftSizeW (gl : List (RGate ι)) (r l : ℕ) : ℕ :=
  (lftW gl r l).n + 2

/-- **The threshold rate on two lines**: `p_T = 1 / (2 lC)`. -/
noncomputable def lThreshold : ℝ := 1 / (2 * (lC : ℝ))

/-- **The size bound on two lines**: `K T ^ 4 log (2 + T / ε) ^ a`. -/
noncomputable def lBound (K : ℝ) (a T : ℕ) (ε : ℝ) : ℝ :=
  routedBound K 4 a T ε

/-- **The size of the level `0` on two lines**: at most `300 U ^ 4` locations and qubits for the
`U = locU r k m` locations of the program. -/
theorem lftW_coef_le (gl : List (RGate ι)) (r : ℕ) :
    (4 * Fintype.card (WQ gl r) + 1) * Fintype.card (WQ gl r) +
      (lenW gl r + 2) * ((7 * Fintype.card (WQ gl r) + 1) *
        rD (Fintype.card (WQ gl r)) (lenW gl r + 1)) ≤
        300 * locU r gl.length (Fintype.card ι) ^ 4 := by
  have h1 := card_WQ_add_two_le gl r
  have h2 : lenW gl r + 2 ≤ _ := length_uProg_le gl r
  generalize lenW gl r = N at *
  generalize locU r gl.length (Fintype.card ι) = U at *
  generalize Fintype.card (WQ gl r) = c at *
  obtain ⟨V, rfl⟩ : ∃ V, U = V + 2 := ⟨U - 2, by omega⟩
  have hc : c ≤ V := by omega
  have hN : N ≤ V := by omega
  unfold rD
  calc _ ≤ (4 * V + 1) * V + (V + 2) * ((7 * V + 1) * (2 * (7 * V + 1) * (V + 1 + 2) + 1)) := by
        gcongr
    _ ≤ 300 * (V + 2) ^ 4 := by
        ring_nf
        gcongr <;> norm_num

/-- The constant `lC = C(1363, 2) (1030 lD) ^ 2 = 31740256887103811345426700`. -/
theorem lC_eq : (lC : ℝ) = 31740256887103811345426700 := by
  unfold lC rC rD
  rw [Nat.choose_two_right]
  norm_num

/-- The factor of the size per level, `lF = 2684085974425`. -/
theorem lF_eq : lF = 2684085974425 := rfl

/-- The factor of the rate of an injection on two lines, `lInj = 233907273203`. -/
theorem lInj_eq : lInj = 233907273203 := rfl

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
  have hC : (rC 147 2754 : ℝ) = _ := lC_eq
  have hJ : (rInj 147 2754 : ℝ) = _ := congrArg Nat.cast lInj_eq
  have hF : (rF 147 147 2754 : ℝ) = _ := congrArg Nat.cast lF_eq
  obtain ⟨K, hK0, hK⟩ := exists_rl_routedW laneLayout (B := 300) (d := 4) (a := 42) (A := 64)
    (by norm_num) (by norm_num) (by rw [hC, hJ]; norm_num) (by rw [hC]; norm_num)
    (by rw [hF]; norm_num) (by norm_num)
  refine ⟨K, hK0, fun {p} hp0 hp ι _ _ _ gl ε hε => ?_⟩
  obtain ⟨r, l, h⟩ := hK hp0 (p := p) (by
    rw [lThreshold, lC_eq, lt_div_iff₀ (by norm_num)] at hp
    rw [hC]
    linarith) gl hε
  exact ⟨r, l, isSched_lftW gl r l, isFull_lftW gl r l, placed_lftW gl r l,
    h _ _ (lftW_coef_le gl r)⟩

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
  obtain ⟨K, -, hK⟩ := routedBound_comp hK₁ hK₂ 4 64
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
