/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.CrBook
import FTQCSkel.FT.Universal.CrCompSched
import FTQCSkel.FT.Universal.CrCompLaw
import FTQCLean.FT.Universal.LinMeas

/-!
# The threshold theorem with classical records and classical control

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (L8775) in the
basic model of Definition 10.1 (L8054–8100): circuits in time steps, wait locations, measurements
at any time, and free, flawless classical computation on all earlier outcomes choosing later
gates from a finite gate set (Section 15.1.1). The size of a circuit counts its quantum
locations only: records are classical memory.

An ideal adaptive circuit (`CRec.ACircuit`) is compiled into an adaptive Clifford + `T` word in
time steps (`CRec.cword`, `CRec.csched`): its classical control is the controller of the
circuit itself, a gate of kind `k` selected through control qubits loaded from the records and
one fixed Clifford + `T` word `w k` for the controlled unitary of the kind. The word is then made
fault tolerant (`CRec.ftA`): the records are classical cells of the memory model, decoded from
the records of the blocks at every level of the tower.

## Main definitions

* `CRec.ftC`, `CRec.ftNoisyC`, `CRec.ftSizeC`: the fault-tolerant circuit of an ideal adaptive
  circuit, under noise, its size.

## Main statements

* `CRec.exists_cword`: words of the controlled unitaries giving the outcome law within `ε`, of
  polylogarithmic size.
* `CRec.threshold_adaptive`: Theorem 10.4 for ideal adaptive circuits.
-/

open Finset

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

variable {K : Type} [Fintype K] [DecidableEq K] {κ A : K → Type} [∀ k, Fintype (κ k)]
  [∀ k, DecidableEq (κ k)] [∀ k, Nonempty (κ k)] [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

-- SKEL unit=g10.cr_claw size=M route=port of LinWord.exists_word_sched: choose the constants of
--   CompilingMultiQubit.exists_cliffordT_register_approx on κ k ⊕ A k, their sum K'; for
--   ε < 1 (else w = fun _ => [] and statDist_le_one with isProbDist_brLaw) take
--   δ = ε / (2 N), N = c.size ≥ c.layers.flatten.length; approximate ctrlU (Wsel V k), turn the
--   list into RGate words by MagicRealize.exists_rgate_word (the phases multiply);
--   statDist_cword_le; awsize_csched_le with Aκ = ∑ k, card (κ k), and
--   Lw w ≤ K' log (2 N / ε) ^ skExponent ≤ 16 K' log (2 + N / ε) ^ 4 (log_rpow_skExponent_le)
/-- **Words of the controlled unitaries** (Section 15.1.1): for every ideal adaptive circuit of
size `T` and `ε > 0` there are Clifford + `T` words of the controlled unitaries of the kinds whose
compiled word in time steps has size at most `K T log (2 + T / ε) ^ 4` and outcome law within `ε`
of the circuit, records free. -/
theorem exists_cword (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R]
      [DecidableEq R] (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
        ∃ w : ∀ k, List (RGate (κ k ⊕ A k)),
          (awsize (cword c w).get (csched c w) : ℝ) ≤ polyBound K₂ 4 c.size ε ∧
          statDist (awLaw (cword c w).get cRd) (aLaw V c) ≤ ε := by
  sorry

section FT

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R]

/-- **The fault-tolerant circuit of an ideal adaptive circuit** with the words `w` of the
controlled unitaries, `r` rounds of distillation and the level `l`: the fault-tolerant circuit of
its compiled word in time steps. Its classical control is the controller of the circuit. -/
noncomputable abbrev ftC (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ) :=
  ftA (cword c w).get cRd (csched c w) r l

/-- **The number of locations of the fault-tolerant circuit of an ideal adaptive circuit**, wait
locations included; records are classical and cost nothing. -/
noncomputable abbrev ftSizeC (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k)))
    (r l : ℕ) : ℕ :=
  ftSizeA (cword c w).get cRd (csched c w) r l

variable [Fintype R]

/-- **The fault-tolerant circuit of an ideal adaptive circuit under noise**: block-local CP
faults seeing the selected gate at every location, wait locations included. -/
noncomputable abbrev ftNoisyC (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k)))
    (r l : ℕ) :=
  ftNoisyA (cword c w).get cRd (csched c w) r l

end FT

/-- **The threshold theorem with classical records and classical control** (Theorem 10.4 in the
basic model of Definition 10.1). Fix a finite set of gate kinds, the kind `k` a family of
unitaries `V k a` on `κ k` qubits indexed by a finite type `A k`. Below the threshold rate, every
ideal adaptive circuit in time steps of size `T` (quantum locations only; the next gate is an
arbitrary function of all earlier measurement outcomes, and records cost nothing) has a
fault-tolerant circuit in time steps, wait locations included, with no idle qubit and whose
classical control is the controller of the circuit, such that adversarial noise of rate at most
`p` at every location gives an outcome distribution, final measurements and records, within `ε`
of the circuit's, and whose size is at most `K T log (2 + T / ε) ^ 28`.

**Scope restriction** (relative to Theorem 10.4 and Definition 10.1): the code family is the
Steane code with magic-state distillation, indexed by two numbers `r` and `l` (the book indexes
its family by one); the faults are block-local CP maps that may see the gate selected by the
noiseless classical controller (Definition 10.1, item 5, classical computation is flawless); no
wait location on a qubit before its first location or after its last one; the qubits and the
kind (gate or measurement) of every location are fixed in advance, and the records choose only
the parameter `a` of the gate `V k a` (the book allows the record to choose any gate of the
set: take one kind per footprint shape with `A k` the whole finite gate set of that shape); a
preparation in the middle of the circuit is a measurement followed by a controlled `X`; the
measurements are in the `Z` basis; within one time step the instructions act in the order of
the list, so a gate may depend on a measurement listed before it in the same step. -/
theorem threshold_adaptive (V : ∀ k, A k → Matrix.unitaryGroup (κ k → F2) ℂ) :
    ∃ Kc : ℝ, ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι R : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : ACircuit κ A ι R) {ε : ℝ}, 0 < ε →
          ∃ (w : ∀ k, List (RGate (κ k ⊕ A k))) (r l : ℕ),
            (ftC c w r l).spec.IsSched (ftC c w r l).time ∧
            (ftC c w r l).spec.IsFull (ftC c w r l).time ∧
            (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyC c w r l) I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (aLaw V c) ≤ ε) ∧
            (ftSizeC c w r l : ℝ) ≤ polyBound Kc 28 c.size ε := by
  obtain ⟨K₁, hK₁, h₁⟩ := threshold_aword_lin
  obtain ⟨K₂, hK₂, h₂⟩ := exists_cword V
  obtain ⟨Kc, -, hK⟩ := polyBound_comp_lin hK₁ hK₂
  refine ⟨Kc, fun {p} hp0 hp ι R _ _ _ _ _ c ε hε => ?_⟩
  obtain ⟨w, hsz, hw⟩ := h₂ c (half_pos hε)
  obtain ⟨r, l, hS, hF, herr, hsize⟩ := h₁ hp0 hp (cword c w).get cRd (csched c w)
    (slotsInj_cword c w) (awSched_csched c w) (half_pos hε)
  have hT : 0 < c.size := by
    have := Fintype.card_pos (α := ι)
    unfold ACircuit.size sizeT
    omega
  refine ⟨w, r, l, hS, hF, fun ν hν => ?_, hsize.trans (hK _ _ hT hε hsz)⟩
  have h := (statDist_triangle ν.out (awLaw (cword c w).get cRd) (aLaw V c)).trans
    (add_le_add (herr ν hν) hw)
  linarith

end CRec
