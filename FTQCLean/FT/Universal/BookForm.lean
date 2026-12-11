/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.GateSet
import FTQCLean.FT.Universal.JointInput

/-!
# The threshold theorem in the form of the book

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (threshold
theorem for the basic model of fault tolerance), proved in Section 14.7.2, with Section 15.1.1
for ideal circuits over other gates.

`FProg.threshold_cliffordT` is the theorem for words over `H`, `T`, `T†`, `CNOT` under the
hypothesis `C(1363, 2) p ≤ 1 / 2`, on pure inputs and with a size given by explicit logarithms.
This file assembles the statements of `FTQCLean.FT.Universal.JointInput`,
`FTQCLean.FT.Universal.Polylog` and `FTQCLean.FT.Universal.GateSet` into the form of the book:

* a threshold rate `p_T = FProg.cpThreshold`, the conclusion holding for every `p < p_T`;
* a fault-tolerant circuit of at most `K T log (2 + T / ε) ^ a` locations for an ideal circuit
  of `T` locations, with a constant `K` independent of the circuit, of `ε` and of `p`;
* the qubits of the fault-tolerant circuit starting in an arbitrary state, mixed or entangled
  with the environments of the faults and with a reference system;
* ideal circuits over an arbitrary finite set of unitary gates.

**Scope restriction:** the fault-tolerant protocols are those of the concatenated Steane code
with `t = 1` and distilled magic states, indexed by the number `r` of distillation rounds and
the level `l`; the noise is adversarial local stochastic noise with block-local CP faults that
see the gate selected by the controller, with noiseless classical memory and control
(Definition 10.1, item 5), in a sequential model without wait locations on idle qubits; the
ideal circuit is a sequence of unitary gates on `|0…0⟩` followed by the measurement of every
qubit.

## Main definitions

* `FProg.ftNoisy`: the fault-tolerant circuit of a word at `r` rounds and level `l`, under
  noise, started in an arbitrary state.
* `FProg.ftSize`: its number of locations.

## Main statements

* `FProg.statDist_ftNoisy_le`, `FProg.ftSize_le`: the error and the size at `r` rounds and
  level `l`.
* `FProg.threshold_cliffordT_rate`: Theorem 10.4 for Clifford + `T` words.
* `FProg.threshold_gateSet`: Theorem 10.4 for circuits over a finite gate set.
-/

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every level of the tower of the program of a word resets every qubit before using it. -/
theorem resetFirst_towerSpec_uProg (gl : List (RGate ι)) (r l : ℕ) :
    (towerSpec (uProg gl r) l).2.ResetFirst :=
  resetFirst_towerSpec (resetFirst_prog _ _ : (uProg gl r).ResetFirst) l

/-- **The fault-tolerant circuit of a Clifford + `T` word under noise**: the level `l` of the
tower of the program of the word with `r` rounds of distillation, under block-local CP faults
seeing the selected gate, its qubits, the environments of the faults and a reference system
starting in an arbitrary joint state. -/
noncomputable def ftNoisy (gl : List (RGate ι)) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((towerSpec (uProg gl r) l).1 + 2)) (ι → F2) :=
  (towerSpec (uProg gl r) l).2.noisyJoint (resetFirst_towerSpec_uProg gl r l)

/-- **The number of locations of the fault-tolerant circuit** of a word at `r` rounds of
distillation and the level `l`. -/
noncomputable def ftSize (gl : List (RGate ι)) (r l : ℕ) : ℕ :=
  (towerSpec (uProg gl r) l).1 + 2

/-- **The error at `r` rounds and the level `l`, from any initial state**: below the threshold
rate, adversarial noise of rate at most `p` on the fault-tolerant circuit of a word, started in
an arbitrary joint state of its qubits, the environments and a reference, gives the measurement
distribution of the word on `|0…0⟩` within `errU`. -/
theorem statDist_ftNoisy_le (gl : List (RGate ι)) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < cpThreshold) {I : Type} [Fintype I] (ν : AdvNoise (ftNoisy gl r l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (wordLaw gl) ≤ errU p r l gl.length (Fintype.card ι) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_towerSpec_uProg gl r l) ν
  have h := statDist_uProg_tower_le gl r l hp0 (choose_mul_le_half hp) _
    (towerSpec (uProg gl r) l).2.input_norm ν' fun L => by rw [hr]; exact hν L
  exact le_of_eq_of_le (congrArg (fun d => statDist d (wordLaw gl)) ho.symm) h

/-- **The size at `r` rounds and the level `l`**: at most `459 ^ l (56 · 15 ^ r k + 7 m + 3)`
locations for a word of `k` gates on `m` qubits. -/
theorem ftSize_le (gl : List (RGate ι)) (r l : ℕ) :
    (ftSize gl r l : ℝ) ≤ 459 ^ l * locU r gl.length (Fintype.card ι) := by
  have h1 : (ftSize gl r l : ℝ) ≤ ((459 ^ l * ((progKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2) : ℕ) : ℝ) := by
    exact_mod_cast towerSpec_card_le (uProg gl r) l
  refine h1.trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast length_uProg_le gl r

/-- **The threshold theorem for Clifford + `T` words, with a threshold rate and a
polylogarithmic overhead** (Gottesman, Theorem 10.4). There is a constant `K` such that, for
every rate `p` below the threshold `p_T = 1 / (2 C(1363, 2))`, every word `gl` over `H`, `T`,
`T†`, `CNOT` on a nonempty register and every `ε > 0`, there are a number `r` of distillation
rounds and a level `l` such that the fault-tolerant circuit of the word, started in an arbitrary
state of its qubits (mixed, entangled with the environments of the faults or with a reference),
gives under every adversarial noise of rate at most `p` with block-local CP faults an outcome
distribution within `ε` of the measurement distribution of the word on `|0…0⟩`, and has at most
`K T log (2 + T / ε) ^ 13` locations, `T = k + 2 m` the number of locations of the word of `k`
gates on `m` qubits with its preparations and measurements.

**Scope restriction:** the concatenated Steane code with `t = 1`; block-local CP faults seeing
the selected gate, noiseless classical memory and control, no wait locations on idle qubits. -/
theorem threshold_cliffordT_rate :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < cpThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (gl : List (RGate ι)) {ε : ℝ},
        0 < ε → ∃ r l : ℕ,
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisy gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε) ∧
          (ftSize gl r l : ℝ) ≤ polyBound K 13 (gl.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K, hK0, hK⟩ := exists_rl_polyBound
  refine ⟨K, hK0, fun {p} hp0 hp ι _ _ _ gl ε hε => ?_⟩
  obtain ⟨r, l, hb, hs⟩ := hK hp0 hp gl.length (Fintype.card ι) Fintype.card_pos hε
  refine ⟨r, l, fun ν hν => ?_, (ftSize_le gl r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_ftNoisy_le gl r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_wordLaw gl)).trans h

/-- **The threshold theorem for circuits over a finite gate set** (Gottesman, Theorem 10.4 with
Section 15.1.1). For a finite family of unitary gates `U g`, each on at least one qubit, there
is a constant `K` such that, for every rate `p` below the threshold `p_T = 1 / (2 C(1363, 2))`,
every circuit `c` of gates of the family on a nonempty register, applied to `|0…0⟩` and followed
by the measurement of every qubit, and every `ε > 0`, there are a Clifford + `T` word `gl`, a
number `r` of distillation rounds and a level `l` such that the fault-tolerant circuit of the
word, started in an arbitrary state of its qubits, gives under every adversarial noise of rate
at most `p` with block-local CP faults an outcome distribution within `ε` of the measurement
distribution of `c`, and has at most `K T log (2 + T / ε) ^ 17` locations, `T = n + 2 m` the
number of locations of the circuit of `n` gates on `m` qubits with its preparations and
measurements.

**Scope restriction:** the concatenated Steane code with `t = 1`; block-local CP faults seeing
the selected gate, noiseless classical memory and control, no wait locations on idle qubits;
ideal circuits without intermediate measurements. -/
theorem threshold_gateSet {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)]
    [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < cpThreshold →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (c : List (Σ g, κ g ↪ ι)) {ε : ℝ},
        0 < ε → ∃ (gl : List (RGate ι)) (r l : ℕ),
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisy gl r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε) ∧
          (ftSize gl r l : ℝ) ≤ polyBound K 17 (c.length + 2 * Fintype.card ι) ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_cliffordT_rate
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨K, -, hK⟩ := polyBound_comp hK₁ hK₂
  refine ⟨K, fun {p} hp0 hp ι _ _ _ c ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, herr, hsize⟩ := h₁ hp0 hp gl (half_pos hε)
  refine ⟨gl, r, l, fun ν hν => ?_,
    hsize.trans (hK c.length gl.length (Fintype.card ι) Fintype.card_pos hε hlen)⟩
  have h := (statDist_triangle ν.out (wordLaw gl) (gateSetLaw U c)).trans
    (add_le_add (herr ν hν) hgl)
  linarith

end FProg

end MemTower

end HilbertMB
