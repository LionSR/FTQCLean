/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.PauliLocality
import FTQCLean.FT.Tower.CSS.Circuits.SelectWires

/-!
# The gadgets of the repetition code for dephasing faults

The scheme of P. Aliferis and J. Preskill for biased noise encodes every qubit in the repetition
code of length `n = 2 t + 1` in the basis `X`: the code words of `|±⟩` are `|±⟩^{⊗ n}`, so that the
majority of `X` measurements of the `n` qubits corrects `t` dephasing faults, and the logical `Z`
is the parity of the `n` qubits. A logical location is a teleportation made of preparations of
`|+⟩`, measurements of `X` and `CPHASE` gates only:

* fresh blocks are prepared in `|+⟩^{⊗ n}`;
* the parities of the logical `Z` operators that define the location are measured `2 u + 1` times,
  each through an ancilla in `|+⟩` coupled by `CPHASE` gates to the qubits of the blocks and
  measured in the basis `X`;
* the qubits of the input blocks are measured in the basis `X`.

For a `CNOT` the parities are `Z_a Z_{a'}` and `Z_{a'} Z_c Z_{c'}`, with the inputs `a`, `c` and the
fresh blocks `a'`, `c'`; a wait is the teleportation with `Z_a Z_{a'}`; `|0⟩` is prepared by the
measurement of the parity of the fresh block, `|+⟩` is the fresh block; `Z` is measured by the
parity of the input block and `X` qubit by qubit.

As CSS circuits these gadgets carry a Hadamard on the ancilla. The gadget has the same labels for
every location (`BiasedRep.Lab`), and a label not used by a location prepares a spare qubit.

## Main definitions

* `BiasedRep.Lab`, `BiasedRep.Qb`: the labels of a gadget and the qubits.
* `BiasedRep.inc`: the blocks in the two parities of a location.
* `BiasedRep.gop`, `BiasedRep.gbasis`, `BiasedRep.gadList`: the gadget.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt step run run_append run_cons run_nil run_v_of_notMem
  run_r_of_notMem step_v_of_notMem step_r_of_ne)

/-! ### The gadget -/

/-- **The labels of a gadget**: the preparation of the qubit `i` of the fresh block `p`, the
preparation, the couplings and the measurement of the ancilla of the measurement `k` of the parity
`z`, the `X` measurement of the qubit `i` of the input `j`, and a last label after which the fresh
blocks take the place of the inputs. -/
inductive Lab (t u : ℕ) where
  /-- The preparation of a qubit of a fresh block. -/
  | fresh (p : Bool) (i : Fin (2 * t + 1))
  /-- The preparation of the ancilla. -/
  | anc (z : Bool) (k : Fin (2 * u + 1))
  /-- The coupling of a qubit of the block at the slot `s` to the ancilla. -/
  | cpl (z : Bool) (k : Fin (2 * u + 1)) (s : Bool × Bool) (i : Fin (2 * t + 1))
  /-- The measurement of the ancilla. -/
  | read (z : Bool) (k : Fin (2 * u + 1))
  /-- The measurement of a qubit of an input. -/
  | mx (j : Bool) (i : Fin (2 * t + 1))
  /-- The last label. -/
  | close
  deriving DecidableEq, Fintype

/-- **The qubits of the encoded circuit**: the blocks of the qubits, two fresh blocks, the ancilla
and spare qubits. -/
inductive Qb (Q : Type) (t : ℕ) where
  /-- A qubit of the block of a qubit. -/
  | data (q : Q) (i : Fin (2 * t + 1))
  /-- A qubit of a fresh block. -/
  | fresh (p : Bool) (i : Fin (2 * t + 1))
  /-- The ancilla. -/
  | anc
  /-- The spare qubits. -/
  | spare (b : Bool)
  deriving DecidableEq, Fintype

variable {Q : Type} {t u : ℕ}

/-- **The frame of the encoded circuit**: the ancilla, and one of the spare qubits. -/
def frame : Qb Q t → Bool
  | .data _ _ => false
  | .fresh _ _ => false
  | .anc => true
  | .spare b => b

/-- **The blocks in the parity `z`** of a location of basis `b`. A slot `(false, j)` is the input at
the position `j`, a slot `(true, j)` the fresh block for this position. -/
def inc (b : Bool) : Op Q → Bool → Bool × Bool → Bool
  | .cnot _ _ _, z, s => if z then s.1 || (s.2 != b) else s.2 == b
  | .wait _, z, s => !z && !s.2
  | .prep _, z, s => !b && !z && s.1 && !s.2
  | .meas _, z, s => !b && !s.2 && (s.1 == z)

/-- The inputs of a location measured qubit by qubit in the basis `X`. -/
def mxOn (b : Bool) : Op Q → Bool → Bool
  | .cnot _ _ _, _ => true
  | .wait _, j => !j
  | .meas _, j => b && !j
  | .prep _, _ => false

/-- **The qubit of a block at a slot.** -/
def src (op : Op Q) (s : Bool × Bool) (i : Fin (2 * t + 1)) : Qb Q t :=
  if s.1 then .fresh s.2 i else .data (op.qubit s.2) i

theorem src_ne_anc (op : Op Q) (s : Bool × Bool) (i : Fin (2 * t + 1)) : src op s i ≠ .anc := by
  unfold src
  split_ifs <;> simp

theorem src_ne_spare (op : Op Q) (s : Bool × Bool) (i : Fin (2 * t + 1)) (c : Bool) :
    src op s i ≠ .spare c := by
  unfold src
  split_ifs <;> simp

/-- **The location at a label of the gadget** of a location `op` of basis `b`. -/
def gop (b : Bool) (op : Op Q) : Lab t u → Op (Qb Q t)
  | .fresh p i => .prep (.fresh p i)
  | .anc _ _ => .prep .anc
  | .cpl z _ s i => if inc b op z s then .cnot (src op s i) .anc (src_ne_anc op s i)
      else .prep (.spare true)
  | .read _ _ => .meas .anc
  | .mx j i => if mxOn b op j then .meas (.data (op.qubit j) i) else .prep (.spare false)
  | .close => .prep (.spare false)

theorem gop_cpl_pos {b : Bool} {op : Op Q} {z : Bool} {s : Bool × Bool} (h : inc b op z s = true)
    (k : Fin (2 * u + 1)) (i : Fin (2 * t + 1)) :
    gop b op (.cpl z k s i) = .cnot (src op s i) .anc (src_ne_anc op s i) :=
  ite_eq_left h

theorem gop_cpl_neg {b : Bool} {op : Op Q} {z : Bool} {s : Bool × Bool} (h : ¬inc b op z s = true)
    (k : Fin (2 * u + 1)) (i : Fin (2 * t + 1)) :
    gop b op (.cpl z k s i) = .prep (.spare true) :=
  ite_eq_right h

theorem gop_mx_pos {b : Bool} {op : Op Q} {j : Bool} (h : mxOn b op j = true)
    (i : Fin (2 * t + 1)) :
    gop b op (.mx j i : Lab t u) = .meas (.data (op.qubit j) i) :=
  ite_eq_left h

theorem gop_mx_neg {b : Bool} {op : Op Q} {j : Bool} (h : ¬mxOn b op j = true)
    (i : Fin (2 * t + 1)) : gop b op (.mx j i : Lab t u) = .prep (.spare false) :=
  ite_eq_right h

/-- **The bases of the labels of a gadget**: `X` for the locations on the blocks, `Z` for those on
the ancilla, which carries a Hadamard. -/
def gbasis : Lab t u → Bool
  | .fresh _ _ => true
  | .anc _ _ => false
  | .cpl _ _ _ _ => false
  | .read _ _ => false
  | .mx _ _ => true
  | .close => true

/-- The couplings of one measurement of a parity. -/
noncomputable def cpls (z : Bool) (k : Fin (2 * u + 1)) : List (Lab t u) :=
  (univ : Finset ((Bool × Bool) × Fin (2 * t + 1))).toList.map fun y => .cpl z k y.1 y.2

/-- One measurement of a parity. -/
noncomputable def oneRound (w : Bool × Fin (2 * u + 1)) : List (Lab t u) :=
  .anc w.1 w.2 :: (cpls w.1 w.2 ++ [.read w.1 w.2])

variable (t u) in
/-- **The labels of a gadget in the order of the gadget.** -/
noncomputable def gadList : List (Lab t u) :=
  (univ : Finset (Bool × Fin (2 * t + 1))).toList.map (fun y => .fresh y.1 y.2) ++
    ((univ : Finset (Bool × Fin (2 * u + 1))).toList.flatMap oneRound ++
      ((univ : Finset (Bool × Fin (2 * t + 1))).toList.map (fun y => .mx y.1 y.2) ++ [.close]))

theorem mem_gadList (g : Lab t u) : g ∈ gadList t u := by
  unfold gadList oneRound cpls
  cases g <;> simp

theorem nodup_gadList : (gadList t u).Nodup := by
  unfold gadList
  refine List.nodup_append.mpr ⟨(nodup_toList _).map fun x y h => ?_, List.nodup_append.mpr
    ⟨List.nodup_flatMap.mpr ⟨fun w _ => ?_, ?_⟩, List.nodup_append.mpr
      ⟨(nodup_toList _).map fun x y h => ?_, List.nodup_singleton _, ?_⟩, ?_⟩, ?_⟩
  · simpa [Prod.ext_iff] using h
  · unfold oneRound cpls
    rw [List.nodup_cons]
    refine ⟨by simp, List.nodup_append.mpr ⟨(nodup_toList _).map fun x y h => ?_,
      List.nodup_singleton _, by simp; aesop⟩⟩
    simpa [Prod.ext_iff] using h
  · refine (nodup_toList _).imp fun {w w'} h g hg hg' => h ?_
    unfold oneRound cpls at hg hg'
    cases g <;> simp_all [Prod.ext_iff]
  · simpa [Prod.ext_iff] using h
  · simp
    aesop
  · unfold oneRound cpls
    simp
    aesop
  · unfold oneRound cpls
    simp
    aesop

end BiasedRep
