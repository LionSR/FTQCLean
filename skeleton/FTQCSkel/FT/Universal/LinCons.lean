/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CompiledDistilled
import FTQCSkel.FT.Universal.LinProg

/-!
# A parallel schedule of the consumer of a Clifford + `T` word

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (locations
in time steps, a wait location on every idle qubit) and Theorem 10.4 (the size
`O(T polylog (T / ε))` for an ideal circuit of `T` locations, wait locations included).

A word `g : Fin k → RGate ι` comes with steps `σ : Fin k → ℕ`; `WSched g σ` says that gates
sharing a step, or listed against the order of their steps, act on disjoint qubits. The ideal
circuit in time steps has, besides its `k` gates and the preparation and measurement of its
`m` qubits, the wait locations of every qubit between its first and its last gate, at most the
span `wspan g σ q`. The consumer `CDist.ccirc g` realizes the gate `i` by three locations; here
they run at the steps `B + 1 + 3 σ i`, `+ 1`, `+ 2`, the preparation of a qubit or ancilla and
the input wait of a magic state one step before, and the final measurement of a qubit one step
after its last gate. The schedule is valid, the magic state of the gate `i` is touched only in
the three steps from `B + 3 σ i`, and the spans of the consumer are three times those of the
word plus a constant per qubit and per gate.

## Main definitions

* `FProg.gateQs`, `FProg.WSched`: the qubits of a gate, a word in time steps.
* `FProg.gatesOn`, `FProg.wspan`, `FProg.wfirst`, `FProg.wlast`: the gates on a qubit and the
  steps from its first to its last gate.
* `FProg.consTime`: the steps of the consumer.

## Main statements

* `FProg.opSched_consTime`: the schedule of the consumer is valid.
* `FProg.consTime_tQ`: the window of a magic state.
* `FProg.sum_opSpan_consTime_le`: the spans of the consumer.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower MTower MInj MagicRealize CDist

variable {ι : Type}

/-- **The qubits of a gate of a word.** -/
def gateQs : RGate ι → List ι
  | .had j => [j]
  | .t j => [j]
  | .tdg j => [j]
  | .cx c u _ => [c, u]

variable {k : ℕ}

/-- **A word in time steps** (Definition 10.1): the gate `i` at the step `σ i`; two gates whose
steps are not in the order of the word act on disjoint qubits. -/
def WSched (g : Fin k → RGate ι) (σ : Fin k → ℕ) : Prop :=
  ∀ i j, i < j → σ j ≤ σ i → (gateQs (g i)).Disjoint (gateQs (g j))

variable [DecidableEq ι]

/-- **The gates acting on the qubit `q`.** -/
def gatesOn (g : Fin k → RGate ι) (q : ι) : Finset (Fin k) :=
  univ.filter fun i => q ∈ gateQs (g i)

/-- **The span of the qubit `q` in a word in time steps**: the number of steps from its first
to its last gate; `0` with at most one gate on `q`. The wait locations of `q` in the ideal
circuit are at most this number. -/
def wspan (g : Fin k → RGate ι) (σ : Fin k → ℕ) (q : ι) : ℕ :=
  (gatesOn g q ×ˢ gatesOn g q).sup fun p => σ p.2 - σ p.1

/-- **The step of the first gate on `q`**; `0` without a gate on `q`. -/
def wfirst (g : Fin k → RGate ι) (σ : Fin k → ℕ) (q : ι) : ℕ :=
  if h : (gatesOn g q).Nonempty then (gatesOn g q).inf' h σ else 0

/-- **The step of the last gate on `q`**; `0` without a gate on `q`. -/
def wlast (g : Fin k → RGate ι) (σ : Fin k → ℕ) (q : ι) : ℕ :=
  (gatesOn g q).sup σ

variable [Fintype ι]

/-- **The steps of the consumer of a word in time steps**, from the step `B`: the gate `i` at
`B + 1 + 3 σ i`, `+ 1`, `+ 2`; the input wait of its magic state and the preparation of its
ancilla at `B + 3 σ i`; the preparation of a qubit of the register at `B + 3 wfirst`, its final
measurement at `B + 3 wlast + 4`. -/
def consTime (g : Fin k → RGate ι) (σ : Fin k → ℕ) (B : ℕ) :
    TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι)) → ℕ
  | .inl i => B + 3 * σ i.val
  | .inr (.inl (.inl j)) => B + 3 * wfirst g σ j
  | .inr (.inl (.inr c)) => B + 3 * σ c.val
  | .inr (.inr (.inl (i, jj))) => B + 1 + 3 * σ i + jj.val
  | .inr (.inr (.inr j)) => B + 3 * wlast g σ j + 4

-- SKEL unit=g10.lin_cons size=L route=(ccirc g).C.prog = waits (waitPre over TIdx) ++ preps
--   (prepPre over ι ⊕ CIdx) ++ progG (lex over (i, jj)) ++ progM (over ι), all relabelled
--   (preCat twice). Pairs (x before y, step y ≤ step x): wait/wait, prep/prep, meas/meas act
--   on distinct qubits (tQ_injective, univ.toList nodup); wait vs prep: pQ_notMem; wait of tQ i
--   vs gate (i', jj): disjoint unless i' = i, then the gate is later; prep of j vs a gate on
--   inl j: wfirst ≤ σ i' (inf'_le) makes it later; gate (i, jj) vs (i', jj') with i < i':
--   step y ≤ step x forces σ i' ≤ σ i, so hσ gives disjoint register qubits (gateQs vs
--   RGate.ops supports), ancillas inr i ≠ inr i'; gate vs final measurement of j: σ ≤ wlast
--   (le_sup). Flags: (ccirc g).ph is phL g on the record shifted twice (withWaits, withPre);
--   phL on (i, jj) reads only (i, 1), so PhIndep holds for all pairs of distinct gates and for
--   waits, preparations and measurements (their flags are false)
/-- **The schedule of the consumer is valid** for a word in time steps. -/
theorem opSched_consTime {g : Fin k → RGate ι} {σ : Fin k → ℕ} (hσ : WSched g σ) (B : ℕ) :
    OpSched (ccirc g).ph (consTime g σ B) (ccirc g).C.prog := by
  sorry

-- SKEL unit=g10.lin_cons size=S route=the locations on tQ g i = inr i.val: the input wait
--   (B + 3 σ i), and the gadget of the T gate i (RGate.ops: cnot at jj = 0, meas at jj = 1,
--   steps B + 1 + 3 σ i, B + 2 + 3 σ i); gates i' ≠ i use the ancilla inr i' and the register;
--   prepPre does not prepare tQ (pQ_notMem)
/-- **The window of a magic state**: the locations on the magic qubit of the gate `i` are at
the steps `B + 3 σ i`, `+ 1`, `+ 2`. -/
theorem consTime_tQ {g : Fin k → RGate ι} {σ : Fin k → ℕ} {B : ℕ} (i : TIdx g)
    {x : (ccirc g).C.L × Op (ccirc g).C.Q} (hx : x ∈ (ccirc g).C.prog)
    (hq : tQ g i ∈ x.2.supp) :
    B + 3 * σ i.val ≤ consTime g σ B x.1 ∧ consTime g σ B x.1 < B + 3 * σ i.val + 3 := by
  sorry

-- SKEL unit=g10.lin_cons size=M route=Fintype.sum_sum_type over ι ⊕ Fin k. Register j: steps
--   in [B + 3 wfirst, B + 3 wlast + 4] (preparation, gates on j at B + 1 + 3 σ + jj, final
--   measurement), so opSpan ≤ 3 (wlast - wfirst) + 4 and wlast - wfirst ≤ wspan (attained:
--   exists_mem_eq_sup', exists_mem_eq_inf'); without gates on j, span 4. Ancilla inr i: steps
--   in [B + 3 σ i, B + 3 σ i + 3], span ≤ 3. Use sub_le_opSpan's dual: opSpan ≤ b - a when
--   every step on q lies in [a, b] (Finset.sup_le)
/-- **The spans of the consumer**: three times the spans of the word, four per qubit and three
per gate. -/
theorem sum_opSpan_consTime_le (g : Fin k → RGate ι) (σ : Fin k → ℕ) (B : ℕ) :
    ∑ q, opSpan (consTime g σ B) (ccirc g).C.prog q ≤
      3 * ∑ j, wspan g σ j + 4 * Fintype.card ι + 3 * k := by
  sorry

end FProg

end MemTower

end HilbertMB
