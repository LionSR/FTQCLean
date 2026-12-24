/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SafeSwap.Word
import FTQCLean.FT.Universal.JointInput

/-!
# The threshold theorem on two lines with safe SWAPs at every level, for CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Section 15.2.2
and Section 15.2.3 (thresholds exist when only local gates are allowed): a fault-tolerant quantum
computer on two lines of qubits with nearest-neighbour gates, for the noise of Definitions 10.2 and
10.3 (CP faults with an environment, one rate for every location, wait locations included) and the
circuit model of Definition 10.1 (time steps, parallel locations, a wait location on every idle
qubit).

The fault-tolerant circuit `FProg.safeW hs gl r l` of a Clifford + `T` word is the level `l` of the
tower over the program of the word with `r` rounds of distillation. The data sit on the bottom line,
one ancilla at every column of the top line. At every level, a qubit is moved as in the book: it
changes its place with its neighbour on the bottom line by a safe SWAP through the top line, so that
no fault of one gate damages both. The two lines are

* the lines offset by half a site of Figure 15.1a (`StripNbr`), where a safe SWAP runs through a
  triangle and takes three SWAPs;
* two neighbouring rows of the square lattice of Figure 15.1b (`RowsNbr`), where it runs through a
  square and takes four SWAPs.

## Main definitions

* `FProg.safeNoisyW`: the fault-tolerant circuit under noise.

## Main statements

* `FProg.threshold_cliffordT_safeSwap`, `FProg.threshold_gateSet_safeSwap`: the threshold theorem
  for a rule of exchange by `K ≤ 4` SWAPs.
* `FProg.threshold_cliffordT_local_safeSwap`, `FProg.threshold_gateSet_local_safeSwap`: **the
  threshold theorem on two offset lines**, for Clifford + `T` words and for circuits over a finite
  gate set; `FProg.safeThreshold_three`: the threshold rate, about `5.7 · 10⁻²⁹`.
* `FProg.threshold_cliffordT_grid_safeSwap`, `FProg.threshold_gateSet_grid_safeSwap`: **the
  threshold theorem on two rows of the square lattice**; `FProg.safeThreshold_four`: the threshold
  rate, about `3.2 · 10⁻²⁹`.

**Scope restriction** (the statements of this module):

* the faults are block-local CP maps seeing the gate selected by the controller, every wire with its
  own environment;
* the size is `K T ^ 4 log (2 + T / ε) ^ 61`, not `T polylog`: the logical program runs one location
  at a time, its `CNOT`s on qubits up to the size of the register apart;
  `FProg.threshold_layers_local_safeSwap` and `FProg.threshold_layers_grid_safeSwap` run it in
  parallel, with the size `T polylog` for ideal circuits local on a line;
* the ideal circuits have no intermediate measurements; the protocols use the concatenated Steane
  code with distilled magic states (two parameters `r` and `l`).
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC

variable {Adj : ℕ × Bool → ℕ × Bool → Prop} {s : SwapRule} {K : ℕ}

/-- **The fault-tolerant circuit with safe SWAPs under noise**: block-local CP faults seeing the
selected gate at every location, wait locations and SWAPs included, its qubits, the environments and
a reference starting in an arbitrary joint state. -/
noncomputable def safeNoisyW {ι : Type} [Fintype ι] [DecidableEq ι] (hs : IsSwapRule Adj s K)
    (gl : List (RGate ι)) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((safeW hs gl r l).n + 2)) (ι → F2) :=
  (safeW hs gl r l).spec.noisyJoint (isLines_safeW hs gl r l).2.1

/-- **The threshold theorem with safe SWAPs for Clifford + `T` words** (Section 15.2.2 with
Theorem 10.4), for a rule `s` that exchanges neighbouring columns of the bottom line of two lines by
`K` safe SWAPs between neighbours for `Adj`. There is a constant `C` such that, for every rate `p`
below `1 / (2 safeC K)`, every word over `H`, `T`, `T†`, `CNOT` on a nonempty register and every
`ε > 0`, there are `r` and `l` such that the fault-tolerant circuit `safeW hs gl r l` is a circuit
in time steps without idle qubits, every `CNOT` acts on neighbours, every site holds one qubit,
adversarial noise of rate at most `p` at every location, wait locations included, gives an outcome
distribution within `ε` of the measurement distribution of the word on `|0…0⟩`, and it has at most
`C T ^ 4 log (2 + T / ε) ^ 45` locations, `T = k + 2 m`.

**Scope restriction:** as the module docstring. -/
theorem threshold_cliffordT_safeSwap (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, p < safeThreshold K →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (safeW hs gl r l).spec.IsSched (safeW hs gl r l).time ∧
          (safeW hs gl r l).spec.IsFull (safeW hs gl r l).time ∧
          (safeW hs gl r l).Placed Adj ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (safeNoisyW hs gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (((safeW hs gl r l).n + 2 : ℕ) : ℝ) ≤
            routedBound C 4 45 (gl.length + 2 * Fintype.card ι) ε := by
  obtain ⟨C, hC0, h⟩ := exists_sharpClose_safeW.{0} hs ha
  refine ⟨C, hC0, fun {p} hp {ι} _ _ _ gl {ε} hε => ?_⟩
  obtain ⟨r, l, h1, h2⟩ := h gl hε
  have hL := isLines_safeW hs gl r l
  refine ⟨r, l, hL.1, hL.isFull, hL.2.2.1.2, fun {I} _ ν hν => ?_, h2⟩
  rcases lt_or_ge ε 1 with hε1 | hε1
  · obtain ⟨ν', ho, hρ⟩ := QSpec.exists_advNoise_joint hL.2.1 ν
    exact le_of_eq_of_le (congrArg (statDist · (wordLaw gl)) ho.symm)
      ((h1 hε1).statDist_advNoise_le (isProbDist_wordLaw gl) ν' fun L =>
        ((congrFun hρ L).le.trans (hν L)).trans hp.le)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans hε1

/-- **The threshold theorem with safe SWAPs for circuits over a finite gate set** (Section 15.2.2
with Theorem 10.4 and Section 15.1.1). As `threshold_cliffordT_safeSwap`, for every circuit `c` of
gates of a finite family applied to `|0…0⟩` and followed by the measurement of every qubit, with at
most `C T ^ 4 log (2 + T / ε) ^ 61` locations, `T = n + 2 m`.

**Scope restriction:** as the module docstring. -/
theorem threshold_gateSet_safeSwap (hs : IsSwapRule Adj s K) (ha : safeF K ≤ 2 ^ 29) {G : Type}
    [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, p < safeThreshold K →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (safeW hs gl r l).spec.IsSched (safeW hs gl r l).time ∧
          (safeW hs gl r l).spec.IsFull (safeW hs gl r l).time ∧
          (safeW hs gl r l).Placed Adj ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (safeNoisyW hs gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (((safeW hs gl r l).n + 2 : ℕ) : ℝ) ≤
            routedBound C 4 61 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := threshold_cliffordT_safeSwap hs ha
  obtain ⟨C₂, hC₂, h₂⟩ := exists_word_approx U
  obtain ⟨C, hC0, hC⟩ := routedBound_comp hC₁ hC₂ 4 45
  refine ⟨C, hC0, fun {p} hp {ι} _ _ _ c {ε} hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, hP, herr, hsize⟩ := h₁ hp gl (half_pos hε)
  refine ⟨gl, r, l, hS, hF, hP, fun ν hν => ?_,
    hsize.trans (hC c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

/-! ### Two lines offset by half a site -/

/-- The factor of the size per level is at most `2 ^ 29` for exchanges by three SWAPs. -/
theorem safeF_three_le : safeF 3 ≤ 2 ^ 29 := by norm_num [safeF, safeLen]

/-- **The threshold rate on two offset lines**, about `5.7 · 10⁻²⁹`. -/
theorem safeThreshold_three : safeThreshold 3 = 1 / 17476266772172326387975372800 := by
  norm_num [safeThreshold, safeC, safeM, safeLen]

/-- **The threshold theorem on two lines with safe SWAPs at every level, for Clifford + `T` words**
(Section 15.2.2 with Theorem 10.4). There is a constant `C` such that, for every rate `p` below
`safeThreshold 3`, every word over `H`, `T`, `T†`, `CNOT` on a nonempty register and every `ε > 0`,
there are `r` and `l` such that the fault-tolerant circuit, which moves its qubits by safe SWAPs
through the triangles of Figure 15.1a at every level, is a circuit in time steps without idle
qubits, every `CNOT` acts on neighbours of two offset lines, every site holds one qubit, adversarial
noise of rate at most `p` at every location, wait locations included, gives an outcome distribution
within `ε` of the measurement distribution of the word on `|0…0⟩`, and it has at most
`C T ^ 4 log (2 + T / ε) ^ 45` locations, `T = k + 2 m`.

**Scope restriction:** as the module docstring. -/
theorem threshold_cliffordT_local_safeSwap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, p < safeThreshold 3 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (safeW isSwapRule_triangle gl r l).spec.IsSched (safeW isSwapRule_triangle gl r l).time ∧
          (safeW isSwapRule_triangle gl r l).spec.IsFull (safeW isSwapRule_triangle gl r l).time ∧
          (safeW isSwapRule_triangle gl r l).Placed StripNbr ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (safeNoisyW isSwapRule_triangle gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (((safeW isSwapRule_triangle gl r l).n + 2 : ℕ) : ℝ) ≤
            routedBound C 4 45 (gl.length + 2 * Fintype.card ι) ε :=
  threshold_cliffordT_safeSwap isSwapRule_triangle safeF_three_le

/-- **The threshold theorem on two lines with nearest-neighbour gates and safe SWAPs at every
level** (Section 15.2.2 with Theorem 10.4 and Section 15.1.1). As
`threshold_cliffordT_local_safeSwap`, for every circuit `c` of gates of a finite family applied to
`|0…0⟩` and followed by the measurement of every qubit, with at most
`C T ^ 4 log (2 + T / ε) ^ 61` locations, `T = n + 2 m`.

**Scope restriction:** as the module docstring. -/
theorem threshold_gateSet_local_safeSwap {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, p < safeThreshold 3 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (safeW isSwapRule_triangle gl r l).spec.IsSched (safeW isSwapRule_triangle gl r l).time ∧
          (safeW isSwapRule_triangle gl r l).spec.IsFull (safeW isSwapRule_triangle gl r l).time ∧
          (safeW isSwapRule_triangle gl r l).Placed StripNbr ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (safeNoisyW isSwapRule_triangle gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (((safeW isSwapRule_triangle gl r l).n + 2 : ℕ) : ℝ) ≤
            routedBound C 4 61 (c.length + 2 * Fintype.card ι) ε :=
  threshold_gateSet_safeSwap isSwapRule_triangle safeF_three_le U

/-! ### Two rows of the square lattice -/

/-- The factor of the size per level is at most `2 ^ 29` for exchanges by four SWAPs. -/
theorem safeF_four_le : safeF 4 ≤ 2 ^ 29 := by norm_num [safeF, safeLen]

/-- **The threshold rate on two rows of the square lattice**, about `3.2 · 10⁻²⁹`. -/
theorem safeThreshold_four : safeThreshold 4 = 1 / 31063050279274521731689267200 := by
  norm_num [safeThreshold, safeC, safeM, safeLen]

/-- **The threshold theorem on the square lattice with safe SWAPs at every level, for Clifford + `T`
words** (Sections 15.2.1, 15.2.2 with Theorem 10.4). As `threshold_cliffordT_local_safeSwap`, on two
neighbouring rows of the square lattice, the qubits moved by safe SWAPs through the squares of
Figure 15.1b.

**Scope restriction:** as the module docstring; the circuit uses two rows of the lattice only. -/
theorem threshold_cliffordT_grid_safeSwap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, p < safeThreshold 4 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (safeW isSwapRule_square gl r l).spec.IsSched (safeW isSwapRule_square gl r l).time ∧
          (safeW isSwapRule_square gl r l).spec.IsFull (safeW isSwapRule_square gl r l).time ∧
          (safeW isSwapRule_square gl r l).Placed RowsNbr ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (safeNoisyW isSwapRule_square gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (((safeW isSwapRule_square gl r l).n + 2 : ℕ) : ℝ) ≤
            routedBound C 4 45 (gl.length + 2 * Fintype.card ι) ε :=
  threshold_cliffordT_safeSwap isSwapRule_square safeF_four_le

/-- **The threshold theorem on the square lattice with safe SWAPs at every level** (Sections 15.2.1,
15.2.2 with Theorem 10.4 and Section 15.1.1). As `threshold_cliffordT_grid_safeSwap`, for every
circuit `c` of gates of a finite family applied to `|0…0⟩` and followed by the measurement of every
qubit, with at most `C T ^ 4 log (2 + T / ε) ^ 61` locations, `T = n + 2 m`.

**Scope restriction:** as `threshold_cliffordT_grid_safeSwap`. -/
theorem threshold_gateSet_grid_safeSwap {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, p < safeThreshold 4 →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (safeW isSwapRule_square gl r l).spec.IsSched (safeW isSwapRule_square gl r l).time ∧
          (safeW isSwapRule_square gl r l).spec.IsFull (safeW isSwapRule_square gl r l).time ∧
          (safeW isSwapRule_square gl r l).Placed RowsNbr ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (safeNoisyW isSwapRule_square gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (((safeW isSwapRule_square gl r l).n + 2 : ℕ) : ℝ) ≤
            routedBound C 4 61 (c.length + 2 * Fintype.card ι) ε :=
  threshold_gateSet_safeSwap isSwapRule_square safeF_four_le U

end FProg

end MemTower

end HilbertMB
