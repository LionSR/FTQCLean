/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.Program

/-!
# Circuits that reset every qubit before using it

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (a circuit
starts with preparations) and Section 13.5.

A circuit of the memory model is `QSpec.ResetFirst` if the first location on every qubit is a
preparation of `|0⟩` or of `|A⟩`. The programs of `FProg.prog` are of this kind, and the
compilation into the Steane code with EC gadgets keeps the property: every gadget prepares its
data, ancilla and verification qubits before using them. Hence every level of the tower of a
program starts from physical preparations.

## Main statements

* `QSpec.resetFirst_ofList_resetKs`, `FProg.resetFirst_prog`: programs reset first.
* `segOp_supp_fst`, `segOp_first_reset`: the segments of the compiler.
* `QSpec.ResetFirst.compile`, `resetFirst_towerSpec`: closure under compilation.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **A circuit that resets every qubit before using it**: for every qubit there is a location
preparing it in `|0⟩` or in `|A⟩` before which no location acts on it. -/
def QSpec.ResetFirst (A : QSpec Q n Out) : Prop :=
  ∀ q, ∃ j, (A.kind j = .prep q ∨ A.kind j = .inj q) ∧ ∀ i < j, q ∉ (A.kind i).supp

-- SKEL unit=g10.cp_reset_first size=M route=j = resetLoc q; earlier resets are on other qubits
/-- The circuit of a list beginning with a reset of every qubit resets first. -/
theorem QSpec.resetFirst_ofList_resetKs (q₀ : Q) (J : Finset Q) (body : List (QK Q))
    (hv : ∀ a ∈ resetKs J ++ body, a.Valid) (read : (Q → F2) → (Q → F2) → Out) :
    (QSpec.ofList q₀ (resetKs J ++ body) hv read).ResetFirst := by
  sorry

/-- **The program of a circuit with feed-forward resets every qubit before using it.** -/
theorem FProg.resetFirst_prog (A : MTower.FCircuit Out) (J : Finset A.C.Q) :
    (FProg.prog A J).ResetFirst :=
  QSpec.resetFirst_ofList_resetKs _ _ _ _ _

omit [Fintype Q] in
-- SKEL unit=g10.cp_reset_first size=M route=cases on a; conv ι rd acts on the image of ι
/-- A segment of the compiler acts on the blocks of its location only. -/
theorem segOp_supp_fst (a : QK Q) (t : ℕ) {y : Q × MQ} (hy : y ∈ (segOp a t).supp) :
    y.1 ∈ a.supp := by
  sorry

omit [Fintype Q] in
-- SKEL unit=g10.cp_reset_first size=L route=prep: vK then ecK; inj: iK then ecK; encoders first
/-- **The segment of a reset prepares every qubit of its block before using it**: the data
qubits in the encoder (the preparation of `|A⟩` on one of them for an injection), the ancilla
blocks and the verification copies in the verified preparations of the gadgets. -/
theorem segOp_first_reset {a : QK Q} {q : Q} (ha : a = .prep q ∨ a = .inj q) (x : MQ) :
    ∃ t < a.len, (segOp a t = .prep (q, x) ∨ segOp a t = .inj (q, x)) ∧
      ∀ s < t, (q, x) ∉ (segOp a s).supp := by
  sorry

-- SKEL unit=g10.cp_reset_first size=M route=locEq is monotone; the two segment lemmas
/-- **Compilation keeps the resets first** (the level-`1` circuit of a circuit starting from
physical preparations starts from physical preparations). -/
theorem QSpec.ResetFirst.compile {A : QSpec Q n Out} (h : A.ResetFirst) :
    A.compile.ResetFirst := by
  sorry

/-- **Every level of the tower of a circuit that resets first resets first.** -/
theorem resetFirst_towerSpec {A : QSpec Q n Out} (h : A.ResetFirst) :
    ∀ l, (towerSpec A l).2.ResetFirst
  | 0 => h
  | l + 1 => (resetFirst_towerSpec h l).compile

end MemTower

end HilbertMB
