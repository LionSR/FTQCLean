/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitSteaneAlphabet
import FTQCSkel.FT.Generic.KitSteaneCode

/-!
# The Steane code as a gadget kit

The gadget kit of the Steane code on blocks of `49` qubits (`MemEC.MQ`), over the qubit alphabet
`SteaneKit.alphabet`: the EC gadget is the Steane EC gadget `MemEC.ecOp` (`226` locations), the
gadgets of the Hadamard, the `CNOT`, the Paulis and the phases are transversal, the gadget of a
preparation is the verified preparation `MemEC.vOp`, the gadget of a measurement is the
transversal measurement followed by a verified preparation and the logical Pauli of the decoded
outcome, and the gadget of an injection is the encoder of the injected state `MemEC.injOp`. The
scratch of a block is one bit per qubit, written by the measurements of the qubit.

## Main definitions

* `SteaneKit.ecQ`, `gq`: the locations of the EC gadget and of the gadgets, as `MemEC.QOp`.
* `SteaneKit.steaneKit`: **the Steane kit**.

## Main statements

* `SteaneKit.ec_self`, `gad_self`, `fin_indep`: the gadgets read only records they wrote.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 12.3, 13.1, 13.3, 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

/-! ### The EC gadget -/

/-- The memory of the EC gadget, read from the slots of the qubits of the block. -/
def ecRd1 (m : MQ → F2) : R2 :=
  fun c p => m (ecSlot c p)

/-- **The location `i` of the EC gadget**, with one slot of memory per qubit. -/
noncomputable def ecQ (i : ℕ) : QOp MQ (MQ → F2) :=
  slotOp id ecRd1 (ecOp i)

theorem injOK_ecQ (i : ℕ) : InjOK u (ecQ i) :=
  injOK_slotOp _ _ _ (injOK_of_notInj (notInj_ecOp i))

theorem cxNe_ecQ (i : ℕ) : CxNe (ecQ i) :=
  cxNe_slotOp Function.injective_id _ _ (cxNe_ecOp i)

/-- **The EC gadget of the Steane kit**: the `226` locations of `MemEC.ecOp`. -/
noncomputable def ecProg (u : Prop) : Prog (alphabet u) MQ (MQ → F2) 224 :=
  progOf (fun i : Fin 226 => ecQ i.val) (fun i => injOK_ecQ i.val) fun i => cxNe_ecQ i.val

/-! ### The gadgets -/

/-- The memory of a gadget: the parameter of the location and one slot per qubit. -/
abbrev GM (σ : SSh u) : Type := σ.P × (Fin σ.ar × MQ → F2)

/-- A location with one slot of memory per qubit, in a memory that carries a parameter. -/
def wrap {P V : Type} (a : QOp V (V → F2)) : QOp V (P × (V → F2)) :=
  a.mapMem Prod.snd fun r s => (r.1, s)

/-- The location `i` of the verified preparation of the block `c`. -/
def vprepQ {k : ℕ} (c : Fin k) (i : ℕ) : QOp (Fin k × MQ) (Fin k × MQ → F2) :=
  slotOp (fun p => (c, Sum.inl p)) (fun m p => m (c, Sum.inl (p.1.succ, p.2))) (vOp i)

/-- The location `i` of the encoder of the injected state on the data qubits of the block
`c`. -/
def injQ {k : ℕ} (c : Fin k) (i : ℕ) : QOp (Fin k × MQ) (Fin k × MQ → F2) :=
  slotOp (fun j => (c, dq j)) (fun _ => ()) (injOp i)

/-- The measurement of the data qubit `i` of the block `c` in the basis `Z` (`x = false`) or
`X`, written in the slot of the qubit. -/
def measQ {k : ℕ} (x : Bool) (c : Fin k) (i : ℕ) : QOp (Fin k × MQ) (Fin k × MQ → F2) :=
  if x then .measX (c, dq (fin7 i)) fun m o => Function.update m (c, dq (fin7 i)) o
  else .meas (c, dq (fin7 i)) fun m o => Function.update m (c, dq (fin7 i)) o

/-- The location `i` of the gadget of a measurement: the seven measurements of the data qubits,
the verified preparation, and the logical `X` controlled by the decoded outcome. -/
def measG {P : Type} (x : Bool) (i : ℕ) : QOp (Fin 1 × MQ) (P × (Fin 1 × MQ → F2)) :=
  if i < 7 then wrap (measQ x 0 i)
  else if i < 99 then wrap (vprepQ 0 (i - 7))
  else .pauli (0, dq (fin7 i)) fun r => (decodeBit fun j => r.2 (0, dq j), 0)

/-- **The location `i` of the gadget of a shape.** -/
def gq : ∀ σ : SSh u, ℕ → QOp (Fin σ.ar × MQ) (GM σ)
  | .prep, i => wrap (vprepQ (0 : Fin 1) i)
  | .had, i => .had ((0 : Fin 1), dq (fin7 i))
  | .cx, i => .cx ((0 : Fin 2), dq (fin7 i)) ((1 : Fin 2), dq (fin7 i))
  | .measZ, i => measG false i
  | .measX, i => measG true i
  | .pauli, i => .pauli ((0 : Fin 1), dq (fin7 i)) fun r => r.1
  | .phase, i => .phase ((0 : Fin 1), dq (fin7 i)) fun r => show ZMod 4 from -(show ZMod 4 from r.1)
  | .inj _, i => wrap (injQ (0 : Fin 1) i)

/-- The number of locations of the gadget of a shape, less two. -/
def ngS : SSh u → ℕ
  | .prep => 90
  | .had => 5
  | .cx => 5
  | .measZ => 104
  | .measX => 104
  | .pauli => 5
  | .phase => 5
  | .inj _ => 19

theorem injOK_of (h : u) {α R : Type} (a : QOp α R) : InjOK u a := by
  cases a <;> first | exact h | trivial

theorem injOK_measG {P : Type} (x : Bool) (i : ℕ) :
    InjOK u (measG (P := P) x i) := by
  unfold measG
  split_ifs
  · refine injOK_mapMem _ _ _ ?_
    unfold measQ
    split_ifs <;> trivial
  · exact injOK_mapMem _ _ _ (injOK_slotOp _ _ _ (injOK_of_notInj (notInj_vOp _)))
  · trivial

theorem injOK_gq : ∀ (σ : SSh u) (i : ℕ), InjOK u (gq σ i)
  | .prep, i => injOK_mapMem _ _ _ (injOK_slotOp _ _ _ (injOK_of_notInj (notInj_vOp i)))
  | .had, _ => trivial
  | .cx, _ => trivial
  | .measZ, i => injOK_measG false i
  | .measX, i => injOK_measG true i
  | .pauli, _ => trivial
  | .phase, _ => trivial
  | .inj h, _ => injOK_of h _

theorem cxNe_measG {P : Type} (x : Bool) (i : ℕ) : CxNe (measG (P := P) x i) := by
  unfold measG
  split_ifs
  · refine cxNe_mapMem _ _ _ ?_
    unfold measQ
    split_ifs <;> exact fun _ _ e => by cases e
  · exact cxNe_mapMem _ _ _
      (cxNe_slotOp (fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).2) _ _ (cxNe_vOp _))
  · exact fun _ _ e => by cases e

theorem cxNe_gq : ∀ (σ : SSh u) (i : ℕ), CxNe (gq σ i)
  | .prep, i => cxNe_mapMem _ _ _
    (cxNe_slotOp (fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).2) _ _ (cxNe_vOp i))
  | .had, _ => fun _ _ e => by cases e
  | .cx, _ => fun _ _ e => by
    cases e
    exact fun h => absurd (show (0 : Fin 2) = 1 from congrArg Prod.fst h) (by decide)
  | .measZ, i => cxNe_measG false i
  | .measX, i => cxNe_measG true i
  | .pauli, _ => fun _ _ e => by cases e
  | .phase, _ => fun _ _ e => by cases e
  | .inj _, i => cxNe_mapMem _ _ _
    (cxNe_slotOp (fun _ _ h => dq_injective (Prod.ext_iff.1 h).2) _ _ (cxNe_injOp i))

/-- The scratch of the blocks of a location as a memory of one slot per qubit. -/
def unc {k : ℕ} (s : Fin k → MQ → F2) : Fin k × MQ → F2 :=
  fun x => s x.1 x.2

/-- The shape of the location `i` of the gadget of `σ`. -/
def gshS (σ : SSh u) (i : ℕ) : SSh u :=
  shOf (gq σ i) (injOK_gq σ i)

/-- The parameter of the location `i` of the gadget of `σ`. -/
def gselS (σ : SSh u) (i : ℕ) (p : σ.P) (s : Fin σ.ar → MQ → F2) : (gshS σ i).P :=
  selOf (gq σ i) (injOK_gq σ i) (p, unc s)

/-- The update of the scratch by the location `i` of the gadget of `σ`. -/
def gupdS (σ : SSh u) (i : ℕ) (p : σ.P) (s : Fin σ.ar → MQ → F2) (v : (gshS σ i).Ov) :
    Fin σ.ar → MQ → F2 :=
  fun c w => (updOf (gq σ i) (injOK_gq σ i) (p, unc s) v).2 (c, w)

/-- **The visible outcome of a location, read off the scratch after its gadget**: the Hamming
decoding of the slots of the data qubits, for a measurement. -/
def finS : ∀ σ : SSh u, (Fin σ.ar → MQ → F2) → σ.Ov
  | .prep, _ => ()
  | .had, _ => ()
  | .cx, _ => ()
  | .measZ, s => decodeBit fun j => s (0 : Fin 1) (dq j)
  | .measX, s => decodeBit fun j => s (0 : Fin 1) (dq j)
  | .pauli, _ => ()
  | .phase, _ => ()
  | .inj _, _ => ()

/-- The gadget of the shape `σ` for the parameter `p`, as a program. -/
def gadProg (σ : SSh u) (p : σ.P) :
    Prog (alphabet u) (Fin σ.ar × MQ) (Fin σ.ar → MQ → F2) (ngS σ) :=
  ⟨fun i => gshS σ i.val, fun i => posOf (gq σ i.val) (injOK_gq σ i.val) (cxNe_gq σ i.val),
    fun i => gselS σ i.val p, fun i => gupdS σ i.val p⟩

-- SKEL unit=g14.ks_kit size=M route=the controls of ecOp read, through ecRd1, only the slots
--   ecSlot c p of the measurements of the ancilla blocks and of the copies, each measured at
--   an earlier location of the gadget (MemEC.ecOp_meas, the lens statements ecK_lens); by
--   induction on the prefix, runTo s o k and runTo s' o k agree on every slot written before k
--   (updOf of slotOp is Function.update at the measured qubit, the identity otherwise)
/-- **The EC gadget reads only records it wrote.** -/
theorem ec_self (s s' : MQ → F2) (o : ∀ i, (alphabet u).Ov ((ecProg u).sh i))
    (i : Fin (224 + 2)) :
    (ecProg u).sel i ((ecProg u).runTo s o i) = (ecProg u).sel i ((ecProg u).runTo s' o i) := by
  sorry

-- SKEL unit=g14.ks_kit size=M route=cases on the shape. Transversal gadgets: selOf reads only
--   the parameter, which no update changes (updOf is the identity; induction on the prefix for
--   the first component of the memory). Preparation and injection: as ec_self, the controls of
--   vOp read the slots of the copies measured earlier (MemEC.vK_lens); the injection has no
--   controls. Measurement: the last seven locations read the data slots written by the first
--   seven and untouched by the verified preparation
/-- **The gadgets read only records they wrote.** -/
theorem gad_self (σ : SSh u) (p : σ.P) (s s' : Fin σ.ar → MQ → F2)
    (o : ∀ i, (alphabet u).Ov ((gadProg σ p).sh i)) (i : Fin (ngS σ + 2)) :
    (gadProg σ p).sel i ((gadProg σ p).runTo s o i) =
      (gadProg σ p).sel i ((gadProg σ p).runTo s' o i) := by
  sorry

-- SKEL unit=g14.ks_kit size=M route=Ov σ is Unit except for the measurements, whose gadget
--   does not depend on the parameter (P is Unit); there the data slots at the end are the
--   outcomes of the first seven locations whatever the initial scratch (the agreement lemma
--   of gad_self at the full length)
/-- **The visible outcome of a gadget depends only on its outcomes.** -/
theorem fin_indep (σ : SSh u) (p p' : σ.P) (s s' : Fin σ.ar → MQ → F2)
    (o : ∀ i, (alphabet u).Ov ((gadProg σ p).sh i)) :
    finS σ ((gadProg σ p).runTo s o (ngS σ + 2)) =
      finS σ ((gadProg σ p').runTo s' o (ngS σ + 2)) := by
  sorry

/-- **The Steane kit** (Gottesman, Definition 10.5, Sections 12.3, 13.1, 13.3): blocks of `49`
qubits, the Steane EC gadget, transversal Clifford gadgets, verified preparations, measurements
followed by a fresh logical state, and, when `u` holds, the encoder of an injected magic
state. -/
noncomputable def steaneKit (u : Prop) :
    Kit (alphabet u) MQ (MQ → F2) ((κS → F2) × WS) where
  code := steaneCode
  rdW := rdW
  rdW_dec := rdW_dec
  s0 := 0
  ne := 224
  ec := ecProg u
  ec_self := ec_self
  ng := ngS
  gsh σ i := gshS σ i.val
  gpos σ i := posOf (gq σ i.val) (injOK_gq σ i.val) (cxNe_gq σ i.val)
  gsel σ i := gselS σ i.val
  gupd σ i := gupdS σ i.val
  fin := finS
  gad_self := gad_self
  fin_indep := fin_indep
  glen := 106
  ng_le σ := by cases σ <;> simp [ngS]
  amax := 2
  ar_le σ := by cases σ <;> simp [alphabet, SSh.ar]

theorem steaneKit_gadAt (σ : SSh u) (p : σ.P) : (steaneKit u).gadAt σ p = gadProg σ p :=
  rfl

end SteaneKit

end HilbertMB
