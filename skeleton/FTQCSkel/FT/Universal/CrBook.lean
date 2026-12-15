/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.CrBorn
import FTQCSkel.FT.Universal.CrSched
import FTQCLean.FT.Universal.LinBook

/-!
# The threshold theorem for adaptive words in time steps

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (L8775) in the
model of Definition 10.1 (time steps, wait locations, measurements at any time, free and flawless
classical computation on the records controlling later gates), with the proof of Section 14.7.2.

The fault-tolerant circuit of an adaptive word in time steps is built as for a plain word
(`FProg.ftL`): the program of the circuit of the word with its factories (`FProg.prog`), at the
steps `CRec.awLabTime`, with a wait location on every idle qubit, compiled `l` times with the
Steane code. The records of the measurement letters are cells of the classical memory of the
program: the logical record of a measurement location is decoded from the records of its block
at every level by the classical decoder of the memory model, exactly as the outcomes of the
injections, so a record costs no location and no qubit, however long it is kept. The phase flag
of a controlled phase gate reads these records through the same memory-controlled phase
locations as the feed-forward of an injection.

## Main definitions

* `CRec.auProg`, `CRec.alinSched`: the program of an adaptive word and its schedule.
* `CRec.ftA`, `CRec.ftNoisyA`, `CRec.ftSizeA`: the fault-tolerant circuit, under noise, its size.

## Main statements

* `CRec.statDist_ftNoisyA_le`, `CRec.ftSizeA_le`: error and size at `r` rounds and the level `l`.
* `CRec.threshold_aword_lin`: Theorem 10.4 for adaptive words in time steps.
-/

open Finset

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter ι R) {Out : Type} (rd : (ι → F2) → (R → F2) → Out)

/-- **The qubits of the program of an adaptive word** with `r` rounds of distillation: the
register, the ancillas of the gadgets, the qubits of the factories, the record qubits and the
spare qubit. -/
def AWQ (r : ℕ) : Type :=
  UQ (awCirc g rd r)

noncomputable instance (r : ℕ) : Fintype (AWQ g rd r) :=
  inferInstanceAs (Fintype (UQ (awCirc g rd r)))

noncomputable instance (r : ℕ) : DecidableEq (AWQ g rd r) :=
  inferInstanceAs (DecidableEq (UQ (awCirc g rd r)))

instance (r : ℕ) : Nonempty (AWQ g rd r) :=
  ⟨(Sum.inr none : UQ (awCirc g rd r))⟩

/-- **The program of an adaptive word** with `r` rounds of distillation: the preparation of `|A⟩`
on the raw magic states and of `|0⟩` on the other qubits, the factories, the word with its
gadgets, and the `Z` measurement of the register; the outcome is the readout `rd`. -/
noncomputable def auProg (r : ℕ) :
    QSpec (AWQ g rd r)
      (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length Out :=
  prog (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))

/-- **The schedule of the program of an adaptive word in time steps** with `r` rounds of
distillation. -/
noncomputable def awordTime (σ : Fin k → ℕ) (r : ℕ) :
    Fin ((progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length +
      2) → ℕ :=
  progTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
    (awLabTime g rd σ r)

/-- The schedule of the program of an adaptive word in time steps is valid. -/
theorem isSched_awordTime {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (auProg g rd r).IsSched (awordTime g rd σ r) :=
  isSched_progTime _ _ (opSched_awLabTime g rd hσ r)

/-- **The program of an adaptive word in time steps**: its steps `awordTime`, every qubit
carrying a wait location at every step between two of its locations. -/
noncomputable def alinSched (σ : Fin k → ℕ) (r : ℕ) : TSpec (AWQ g rd r) Out where
  n := (auProg g rd r).wn (awordTime g rd σ r)
  spec := (auProg g rd r).wfill (awordTime g rd σ r)
  time := (auProg g rd r).wtime (awordTime g rd σ r)

/-- The program of an adaptive word in time steps is a circuit in time steps. -/
theorem isSched_alinSched {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (alinSched g rd σ r).spec.IsSched (alinSched g rd σ r).time :=
  QSpec.isSched_wfill (isSched_awordTime g rd hσ r)

/-- No qubit of the program of an adaptive word in time steps is idle. -/
theorem isFull_alinSched {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (alinSched g rd σ r).spec.IsFull (alinSched g rd σ r).time :=
  QSpec.isFull_wfill (isSched_awordTime g rd hσ r)

/-- **The fault-tolerant circuit of an adaptive word in time steps**: the level `l` of the tower
with wait locations of its scheduled program with `r` rounds of distillation. -/
noncomputable def ftA (σ : Fin k → ℕ) (r l : ℕ) : TSpec (towerQ (AWQ g rd r) l) Out :=
  wtower (alinSched g rd σ r) l

/-- **The fault-tolerant circuit of an adaptive word is a circuit in time steps.** -/
theorem isSched_ftA {σ : Fin k → ℕ} (hσ : AWSched g σ) (r l : ℕ) :
    (ftA g rd σ r l).spec.IsSched (ftA g rd σ r l).time :=
  isSched_wtower (isSched_alinSched g rd hσ r) l

/-- **No qubit of the fault-tolerant circuit of an adaptive word is idle.** -/
theorem isFull_ftA {σ : Fin k → ℕ} (hσ : AWSched g σ) (r l : ℕ) :
    (ftA g rd σ r l).spec.IsFull (ftA g rd σ r l).time :=
  isFull_wtower (isSched_alinSched g rd hσ r) (isFull_alinSched g rd hσ r) l

/-- The fault-tolerant circuit of an adaptive word resets every qubit before using it. -/
theorem resetFirst_ftA (σ : Fin k → ℕ) (r l : ℕ) : (ftA g rd σ r l).spec.ResetFirst :=
  resetFirst_wtower
    (QSpec.resetFirst_wfill (resetFirst_prog _ _ : (auProg g rd r).ResetFirst) _) l

/-- **The number of locations of the fault-tolerant circuit of an adaptive word**, wait
locations included. -/
noncomputable def ftSizeA (σ : Fin k → ℕ) (r l : ℕ) : ℕ :=
  (ftA g rd σ r l).n + 2

-- SKEL unit=g10.cr_book size=S route=port of PlainComp.length_uProg_le: length_bodyKs_le of
--   awCirc, whose qubits and labels have the cardinalities of those of wordCirc (card_TIdx_le,
--   card_ccirc_L of sh g, card_Q_depth, card_L_depth)
/-- **The program of an adaptive word of `k` letters on `m` qubits has at most
`56 · 15 ^ r k + 7 m + 3` locations** (Section 14.7.5 at the logical level). -/
theorem length_auProg_le (r : ℕ) :
    (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 ≤
      locU r k (Fintype.card ι) := by
  sorry

-- SKEL unit=g10.cr_book size=S route=port of LinBook.locU_add_span_le with
--   sum_opSpan_awLabTime_le in place of sum_opSpan_wordLabTime_le; awsize for wsize
/-- **The locations and the spans of the program of an adaptive word in time steps**: at most
`10⁴ 15 ^ r W`, `W = awsize g σ`. -/
theorem locA_add_span_le [Nonempty ι] (σ : Fin k → ℕ) (r : ℕ) :
    locU r k (Fintype.card ι) +
      (∑ q : (awCirc g rd r).C.Q, (2 * opSpan (awLabTime g rd σ r) (awCirc g rd r).C.prog q + 2) +
        2 * Fintype.card (awCirc g rd r).C.L + 2) ≤ linN r (awsize g σ) := by
  sorry

-- SKEL unit=g10.cr_book size=S route=port of LinBook.ftSizeL_le: wtower_card_le and the bound
--   (auProg g rd r).wn + 2 ≤ linN r (awsize g σ) from wtot_prog_le, length_auProg_le and
--   locA_add_span_le
/-- **The size at `r` rounds and the level `l`**: at most `(1836 · 459) ^ l 10⁴ 15 ^ r W`. -/
theorem ftSizeA_le [Nonempty ι] {σ : Fin k → ℕ} (hσ : AWSched g σ) (r l : ℕ) :
    (ftSizeA g rd σ r l : ℝ) ≤ (1836 * 459) ^ l * (linN r (awsize g σ) : ℝ) := by
  sorry

variable [Fintype Out] [DecidableEq Out]

/-- **The fault-tolerant circuit of an adaptive word under noise**: block-local CP faults seeing
the selected gate at every location, wait locations included, started in an arbitrary joint
state. -/
noncomputable def ftNoisyA (σ : Fin k → ℕ) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((ftA g rd σ r l).n + 2)) Out :=
  (ftA g rd σ r l).spec.noisyJoint (resetFirst_ftA g rd σ r l)

variable [Fintype R]

-- SKEL unit=g10.cr_book size=M route=port of LinBook.statDist_ftNoisyL_le, LinBook.wn_wordTime_le
--   and LinBook.wlen_wordTime_le: QSpec.exists_advNoise_joint, exists_advNoise_wtower,
--   QSpec.profileReduces_wfill, Bridge.statDist_prog_comp_le with plain_awCirc, then
--   adaptLaw_accirc (this needs SlotsInj) in place of adaptLaw_ccirc_word
/-- **The error at `r` rounds and the level `l`**: below the threshold rate, adversarial noise of
rate at most `p` on the fault-tolerant circuit of an adaptive word in time steps, wait locations
included, gives an outcome distribution within `errL` of the outcome law of the word. -/
theorem statDist_ftNoisyA_le [Nonempty ι] (hg : SlotsInj g) {σ : Fin k → ℕ}
    (hσ : AWSched g σ) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < wThreshold) {I : Type}
    [Fintype I] (ν : AdvNoise (ftNoisyA g rd σ r l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (awLaw g rd) ≤ errL p r l k (linN r (awsize g σ)) := by
  sorry

-- SKEL unit=g10.cr_book size=S route=as LinBook.threshold_cliffordT_lin with exists_rl_linBound,
--   statDist_ftNoisyA_le and ftSizeA_le; for ε ≥ 1, statDist_le_one with isProbDist_brLaw
--   (the steps of wordB g are unitary: RGate.mat_mem_unitaryGroup, the phase gate; the slots
--   of wordB g are distinct by SlotsInj)
/-- **The threshold theorem for adaptive words in time steps** (Theorem 10.4 in the model of
Definition 10.1). There is a constant `K` such that, for every rate `p` below
`p_T = 1 / (2 C(1363, 2) · 1836 ^ 2)`, every adaptive word `g` (gates `H`, `T`, `T†`, `CNOT`,
measurements into record slots written once, phase gates `S` controlled by arbitrary functions
of the records) on a nonempty register with time steps `σ`, every classical readout `rd` and
every `ε > 0`, there are `r` and `l` such that the fault-tolerant circuit `ftA g rd σ r l` is a
circuit in time steps without idle qubits, gives under every adversarial noise of rate at most
`p` at every location, wait locations included, an outcome distribution within `ε` of the outcome
law of the word, and has at most `K W log (2 + W / ε) ^ 24` locations, `W = awsize g σ`. The
records cost nothing.

**Scope restriction:** the concatenated Steane code with `t = 1` and distilled magic states,
indexed by two numbers `r` and `l` (the book indexes its family by one); block-local CP faults
seeing the gate selected by the noiseless classical controller (Definition 10.1, item 5); no
wait location on a qubit before its first location or after its last one. -/
theorem threshold_aword_lin :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι R Out : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        [Fintype Out] [DecidableEq Out] {k : ℕ} (g : Fin k → ALetter ι R)
        (rd : (ι → F2) → (R → F2) → Out) (σ : Fin k → ℕ), SlotsInj g → AWSched g σ →
        ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
          (ftA g rd σ r l).spec.IsSched (ftA g rd σ r l).time ∧
          (ftA g rd σ r l).spec.IsFull (ftA g rd σ r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyA g rd σ r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (awLaw g rd) ≤ ε) ∧
          (ftSizeA g rd σ r l : ℝ) ≤ polyBound K 24 (awsize g σ) ε := by
  sorry

end CRec
