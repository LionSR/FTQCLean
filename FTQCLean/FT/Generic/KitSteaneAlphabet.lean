/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitBase
import FTQCLean.FT.ExRec.HilbertMemoryCompile

/-!
# The qubit alphabet of the Steane kit

The gate alphabet of the Steane gadgets, as a `Kit.Alphabet` on qubits: preparation of `|0⟩`,
Hadamard, `CNOT`, `Z` and `X` measurements, a Pauli and a phase gate chosen by the classical
controller and, when the proposition `u` holds, the preparation of the magic state `|A⟩`. The
locations `MemEC.QOp` of the gadgets of the library are locations of this alphabet, with the
same instruments and memory updates.

## Main definitions

* `SteaneKit.SSh u`: the shapes; `SteaneKit.alphabet u`: **the alphabet**.
* `SteaneKit.InjOK`, `shOf`, `posOf`, `selOf`, `updOf`, `toO`: a location `QOp α R` as a
  location of the alphabet on the systems `α` with the memory `R`.
* `SteaneKit.progOf`: the program of a list of locations `QOp V Mm`.
* `SteaneKit.slotOp`: a gadget location placed along a map of the qubits, its controls reading
  the gadget memory in a memory of one slot per qubit, its measurements writing the slot of the
  measured qubit.

## Main statements

* `SteaneKit.lift_gate_shOf`, `updOf_vis`: the instrument and the memory update of the location
  of the alphabet are those of the `QOp`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Definition 10.5, Section 12.3, Section 13.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit

/-- **The shapes of the qubit alphabet**: preparation of `|0⟩`, Hadamard, `CNOT`, `Z` and `X`
measurement, classically controlled Pauli and phase gate, and, when `u` holds, the preparation
of the magic state `|A⟩`. -/
inductive SSh (u : Prop) : Type
  /-- The preparation of `|0⟩`. -/
  | prep
  /-- The Hadamard gate. -/
  | had
  /-- The `CNOT`. -/
  | cx
  /-- The `Z` measurement. -/
  | measZ
  /-- The `X` measurement, the qubit left in `|o⟩`. -/
  | measX
  /-- The Pauli `X^a Z^b`, `(a, b)` chosen by the controller. -/
  | pauli
  /-- The phase gate `diag(1, i^c)`, `c` chosen by the controller. -/
  | phase
  /-- The preparation of the magic state `|A⟩`. -/
  | inj (h : u)

/-- Two Paulis `X^x Z^z` and `X^x' Z^z'` that are equal as matrices have the same exponents. -/
theorem pauliM_injective {x z x' z' : F2} (h : pauliM x z = pauliM x' z') :
    x = x' ∧ z = z' := by
  have h1 := congrFun (congrFun h x) 0
  simp only [pauliM, Matrix.of_apply, zero_add, mul_zero, ZMod.val_zero, pow_zero,
    ite_true] at h1
  obtain rfl : x = x' := by_contra fun hne => by simp [hne] at h1
  have h2 := congrFun (congrFun h (1 + x)) 1
  simp only [pauliM, Matrix.of_apply, mul_one, ite_true] at h2
  refine ⟨rfl, ZMod.val_injective _ ?_⟩
  have hz := ZMod.val_lt z
  have hz' := ZMod.val_lt z'
  generalize z.val = a at *
  generalize z'.val = b at *
  interval_cases a <;> interval_cases b <;> norm_num at h2 <;> rfl

/-- Two phase gates `diag(1, i^c)` and `diag(1, i^c')` that are equal as matrices have the same
exponent. -/
theorem phaseM_injective {c c' : ZMod 4} (h : phaseM c = phaseM c') : c = c' := by
  have h1 := congrFun (congrFun h 1) 1
  simp only [phaseM, Matrix.diagonal_apply_eq, one_ne_zero, ite_false] at h1
  refine ZMod.val_injective _ ?_
  have hc := ZMod.val_lt c
  have hc' := ZMod.val_lt c'
  generalize c.val = a at *
  generalize c'.val = b at *
  interval_cases a <;> interval_cases b <;> norm_num [pow_succ, Complex.ext_iff] at h1 <;> rfl

namespace SSh

variable {u : Prop}

/-- The number of qubits of a location. -/
def ar : SSh u → ℕ
  | prep => 1
  | had => 1
  | cx => 2
  | measZ => 1
  | measX => 1
  | pauli => 1
  | phase => 1
  | inj _ => 1

/-- The outcomes: the bit found by a preparation, the measured bit. -/
def O : SSh u → Type
  | prep => F2
  | had => Unit
  | cx => Unit
  | measZ => F2
  | measX => F2
  | pauli => Unit
  | phase => Unit
  | inj _ => F2

instance instFintypeO : ∀ σ : SSh u, Fintype σ.O
  | prep => inferInstanceAs (Fintype F2)
  | had => inferInstanceAs (Fintype Unit)
  | cx => inferInstanceAs (Fintype Unit)
  | measZ => inferInstanceAs (Fintype F2)
  | measX => inferInstanceAs (Fintype F2)
  | pauli => inferInstanceAs (Fintype Unit)
  | phase => inferInstanceAs (Fintype Unit)
  | inj _ => inferInstanceAs (Fintype F2)

instance instDecEqO : ∀ σ : SSh u, DecidableEq σ.O
  | prep => inferInstanceAs (DecidableEq F2)
  | had => inferInstanceAs (DecidableEq Unit)
  | cx => inferInstanceAs (DecidableEq Unit)
  | measZ => inferInstanceAs (DecidableEq F2)
  | measX => inferInstanceAs (DecidableEq F2)
  | pauli => inferInstanceAs (DecidableEq Unit)
  | phase => inferInstanceAs (DecidableEq Unit)
  | inj _ => inferInstanceAs (DecidableEq F2)

/-- The parameters: the Pauli, the exponent of the phase gate. -/
def P : SSh u → Type
  | prep => Unit
  | had => Unit
  | cx => Unit
  | measZ => Unit
  | measX => Unit
  | pauli => F2 × F2
  | phase => ZMod 4
  | inj _ => Unit

/-- The visible outcomes: the measured bit. -/
def Ov : SSh u → Type
  | prep => Unit
  | had => Unit
  | cx => Unit
  | measZ => F2
  | measX => F2
  | pauli => Unit
  | phase => Unit
  | inj _ => Unit

/-- The visible part of an outcome. -/
def vis : ∀ σ : SSh u, σ.O → σ.Ov
  | prep, _ => ()
  | had, _ => ()
  | cx, _ => ()
  | measZ, o => o
  | measX, o => o
  | pauli, _ => ()
  | phase, _ => ()
  | inj _, _ => ()

/-- An outcome with a given visible part. -/
def rep : ∀ σ : SSh u, σ.Ov → σ.O
  | prep, _ => (0 : F2)
  | had, _ => ()
  | cx, _ => ()
  | measZ, o => o
  | measX, o => o
  | pauli, _ => ()
  | phase, _ => ()
  | inj _, _ => (0 : F2)

theorem vis_rep : ∀ (σ : SSh u) (v : σ.Ov), vis σ (rep σ v) = v
  | prep, _ => rfl
  | had, _ => rfl
  | cx, _ => rfl
  | measZ, _ => rfl
  | measX, _ => rfl
  | pauli, _ => rfl
  | phase, _ => rfl
  | inj _, _ => rfl

/-- **The Kraus operator of an outcome**: `|0⟩⟨x|`, `H`, `CNOT`, `|o⟩⟨o|`, `|o⟩⟨o| H`,
`X^a Z^b`, `diag(1, i^c)`, `|A⟩⟨x|`. -/
noncomputable def gate : ∀ σ : SSh u, σ.P → σ.O → Matrix (Fin σ.ar → F2) (Fin σ.ar → F2) ℂ
  | prep, _, x => place1 (0 : Fin 1) (ket0bra x)
  | had, _, _ => place1 (0 : Fin 1) hadM
  | cx, _, _ => cxQ (0 : Fin 2) (1 : Fin 2)
  | measZ, _, o => place1 (0 : Fin 1) (hZ o)
  | measX, _, o => place1 (0 : Fin 1) (hX o)
  | pauli, p, _ => place1 (0 : Fin 1) (pauliM p.1 p.2)
  | phase, c, _ => place1 (0 : Fin 1) (phaseM c)
  | inj _, _, x => place1 (0 : Fin 1) (ketAbra x)

theorem gate_proj : ∀ (σ : SSh u) (p : σ.P), (KFam.mk σ.O (gate σ p)).IsProj
  | prep, _ => isProj_placeFam1 (0 : Fin 1) isProj_ket0bra
  | had, _ => isProj_placeFam1 (0 : Fin 1) (KFam.isProj_unitFam hadM_unitary)
  | cx, _ => KFam.isProj_unitFam (cxQ_unitary (show (0 : Fin 2) ≠ 1 by simp))
  | measZ, _ => isProj_placeFam1 (0 : Fin 1) isProj_hZ
  | measX, _ => isProj_placeFam1 (0 : Fin 1) isProj_hX
  | pauli, p => isProj_placeFam1 (0 : Fin 1) (KFam.isProj_unitFam (pauliM_unitary p.1 p.2))
  | phase, c => isProj_placeFam1 (0 : Fin 1) (KFam.isProj_unitFam (phaseM_unitary c))
  | inj _, _ => isProj_placeFam1 (0 : Fin 1) isProj_ketAbra

/-- Different parameters give different instruments. -/
theorem gate_inj (σ : SSh u) : Function.Injective (gate σ) := by
  cases σ with
  | pauli =>
    intro p p' h
    have h' := CompiledEC.place1_injective (0 : Fin 1) (congrFun h ())
    exact Prod.ext_iff.2 (pauliM_injective h')
  | phase =>
    intro c c' h
    exact phaseM_injective (CompiledEC.place1_injective (0 : Fin 1) (congrFun h ()))
  | _ => exact fun _ _ _ => rfl

end SSh

/-- **The qubit alphabet of the Steane kit** (Gottesman, Definition 10.1): the locations of
`MemEC.QOp`, the injection of the magic state being a shape when `u` holds. -/
noncomputable def alphabet (u : Prop) : Kit.Alphabet F2 where
  Sh := SSh u
  ar := SSh.ar
  O := SSh.O
  P := SSh.P
  gate := SSh.gate
  gate_proj := SSh.gate_proj
  gate_inj := SSh.gate_inj
  Ov := SSh.Ov
  vis := SSh.vis
  rep := SSh.rep
  vis_rep := SSh.vis_rep
  Rd := F2
  rdL := id

/-! ### Placing qubit operators along embeddings -/

section Lift

variable {α β : Type} [Fintype β] [DecidableEq β]

/-- Placing a qubit operator along an embedding is placing it along the underlying injective
map. -/
theorem lift_eq_liftI [Fintype α] (ι : α ↪ β) (N : Matrix (α → F2) (α → F2) ℂ) :
    Kit.lift ι N = liftI ι N :=
  rfl

/-- A single-qubit operator placed at the qubit `q` along the constant map of `Fin 1`. -/
theorem liftI_const_place1 (q : β) (N : Matrix F2 F2 ℂ) :
    liftI (fun _ : Fin 1 => q) (place1 0 N) = place1 q N :=
  liftI_place1 (fun x y _ => Fin.ext (by omega)) 0 N

end Lift

/-! ### The locations `QOp` as locations of the alphabet -/

section OfQOp

variable {u : Prop} {α R : Type}

/-- A location that is an injection only if injections are shapes of the alphabet. -/
def InjOK (u : Prop) : QOp α R → Prop
  | .inj _ => u
  | _ => True

/-- The shape of a location. -/
def shOf : (a : QOp α R) → InjOK u a → SSh u
  | .prep _, _ => .prep
  | .had _, _ => .had
  | .cx _ _, _ => .cx
  | .meas _ _, _ => .measZ
  | .measX _ _, _ => .measX
  | .pauli _ _, _ => .pauli
  | .phase _ _, _ => .phase
  | .inj _, h => .inj h

/-- The qubits of a location, in the order of its shape. -/
def posF : (a : QOp α R) → (h : InjOK u a) → Fin (shOf a h).ar → α
  | .prep q, _ => fun _ => q
  | .had q, _ => fun _ => q
  | .cx q q', _ => ![q, q']
  | .meas q _, _ => fun _ => q
  | .measX q _, _ => fun _ => q
  | .pauli q _, _ => fun _ => q
  | .phase q _, _ => fun _ => q
  | .inj q, _ => fun _ => q

/-- Two indices below `1` are equal. -/
theorem fin_one_ext {k : ℕ} {x y : Fin k} (hx : x.val < 1) (hy : y.val < 1) : x = y :=
  Fin.ext (by omega)

theorem posF_injective : ∀ (a : QOp α R) (h : InjOK u a), CxNe a →
    Function.Injective (posF a h)
  | .prep _, _, _ => fun x y _ => fin_one_ext x.isLt y.isLt
  | .had _, _, _ => fun x y _ => fin_one_ext x.isLt y.isLt
  | .cx q q', _, hc => fun (x y : Fin 2) (hxy : (![q, q'] : Fin 2 → α) x = ![q, q'] y) => by
    have hne := hc q q' rfl
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact absurd hxy hne | exact absurd hxy.symm hne
  | .meas _ _, _, _ => fun x y _ => fin_one_ext x.isLt y.isLt
  | .measX _ _, _, _ => fun x y _ => fin_one_ext x.isLt y.isLt
  | .pauli _ _, _, _ => fun x y _ => fin_one_ext x.isLt y.isLt
  | .phase _ _, _, _ => fun x y _ => fin_one_ext x.isLt y.isLt
  | .inj _, _, _ => fun x y _ => fin_one_ext x.isLt y.isLt

/-- **The qubits of a location**, as an embedding of the systems of its shape. -/
def posOf (a : QOp α R) (h : InjOK u a) (hc : CxNe a) : Fin (shOf a h).ar ↪ α :=
  ⟨posF a h, posF_injective a h hc⟩

/-- The parameter chosen from the memory. -/
def selOf : (a : QOp α R) → (h : InjOK u a) → R → (shOf a h).P
  | .prep _, _ => fun _ => ()
  | .had _, _ => fun _ => ()
  | .cx _ _, _ => fun _ => ()
  | .meas _ _, _ => fun _ => ()
  | .measX _ _, _ => fun _ => ()
  | .pauli _ f, _ => f
  | .phase _ f, _ => f
  | .inj _, _ => fun _ => ()

/-- The update of the memory from the visible outcome. -/
def updOf : (a : QOp α R) → (h : InjOK u a) → R → (shOf a h).Ov → R
  | .prep _, _ => fun r _ => r
  | .had _, _ => fun r _ => r
  | .cx _ _, _ => fun r _ => r
  | .meas _ w, _ => w
  | .measX _ w, _ => w
  | .pauli _ _, _ => fun r _ => r
  | .phase _ _, _ => fun r _ => r
  | .inj _, _ => fun r _ => r

/-- The outcome of a location from that of its shape. -/
def toO : (a : QOp α R) → (h : InjOK u a) → (shOf a h).O → a.O
  | .prep _, _, o => o
  | .had _, _, o => o
  | .cx _ _, _, o => o
  | .meas _ _, _, o => o
  | .measX _ _, _, o => o
  | .pauli _ _, _, o => o
  | .phase _ _, _, o => o
  | .inj _, _, o => o

/-- Its inverse. -/
def ofO : (a : QOp α R) → (h : InjOK u a) → a.O → (shOf a h).O
  | .prep _, _, o => o
  | .had _, _, o => o
  | .cx _ _, _, o => o
  | .meas _ _, _, o => o
  | .measX _ _, _, o => o
  | .pauli _ _, _, o => o
  | .phase _ _, _, o => o
  | .inj _, _, o => o

theorem toO_ofO : ∀ (a : QOp α R) (h : InjOK u a) (o : a.O), toO a h (ofO a h o) = o
  | .prep _, _, _ => rfl
  | .had _, _, _ => rfl
  | .cx _ _, _, _ => rfl
  | .meas _ _, _, _ => rfl
  | .measX _ _, _, _ => rfl
  | .pauli _ _, _, _ => rfl
  | .phase _ _, _, _ => rfl
  | .inj _, _, _ => rfl

theorem ofO_toO : ∀ (a : QOp α R) (h : InjOK u a) (o : (shOf a h).O), ofO a h (toO a h o) = o
  | .prep _, _, _ => rfl
  | .had _, _, _ => rfl
  | .cx _ _, _, _ => rfl
  | .meas _ _, _, _ => rfl
  | .measX _ _, _, _ => rfl
  | .pauli _ _, _, _ => rfl
  | .phase _ _, _, _ => rfl
  | .inj _, _, _ => rfl

/-- **The memory update of the location of the alphabet is that of the `QOp`.** -/
theorem updOf_vis : ∀ (a : QOp α R) (h : InjOK u a) (r : R) (o : (shOf a h).O),
    updOf a h r (SSh.vis _ o) = a.upd r (toO a h o)
  | .prep _, _, _, _ => rfl
  | .had _, _, _, _ => rfl
  | .cx _ _, _, _, _ => rfl
  | .meas _ _, _, _, _ => rfl
  | .measX _ _, _, _, _ => rfl
  | .pauli _ _, _, _, _ => rfl
  | .phase _ _, _, _, _ => rfl
  | .inj _, _, _, _ => rfl

variable [DecidableEq α]

/-- The systems of the location of the alphabet are the qubits of the `QOp`. -/
theorem map_posOf (a : QOp α R) (h : InjOK u a) (hc : CxNe a) :
    (univ : Finset (Fin (shOf a h).ar)).map (posOf a h hc) = a.supp := by
  rw [Finset.map_eq_image]
  change univ.image (posF a h) = a.supp
  cases a with
  | cx q q' =>
    change (univ : Finset (Fin 2)).image ![q, q'] = {q, q'}
    ext b
    simp [Fin.exists_fin_two, eq_comm]
  | _ =>
    change (univ : Finset (Fin 1)).image (fun _ => _) = {_}
    ext b
    simp [posF, eq_comm]

variable [Fintype α]

/-- **The instrument of the location of the alphabet, placed, is that of the `QOp`.** -/
theorem lift_gate_shOf (a : QOp α R) (h : InjOK u a) (hc : CxNe a) (r : R)
    (o : (shOf a h).O) :
    Kit.lift (posOf a h hc) (SSh.gate (shOf a h) (selOf a h r) o) = a.gate r (toO a h o) := by
  rw [lift_eq_liftI]
  cases a with
  | cx q q' => exact liftI_cxQ (ι := ![q, q']) (posF_injective _ h hc) 0 1
  | _ => exact liftI_const_place1 _ _

end OfQOp

/-! ### Programs made of locations `QOp` -/

section Prog

variable {u : Prop} {V Mm : Type} {n : ℕ}

/-- **The program of a list of locations `QOp`** on the qubits `V` with the memory `Mm`. -/
def progOf (q : Fin (n + 2) → QOp V Mm) (hinj : ∀ i, InjOK u (q i)) (hcx : ∀ i, CxNe (q i)) :
    Prog (alphabet u) V Mm n where
  sh i := shOf (q i) (hinj i)
  pos i := posOf (q i) (hinj i) (hcx i)
  sel i := selOf (q i) (hinj i)
  upd i := updOf (q i) (hinj i)

variable [DecidableEq V]

/-- The systems of the locations of a program of locations `QOp` are their qubits. -/
theorem progOf_blk (q : Fin (n + 2) → QOp V Mm) (hinj : ∀ i, InjOK u (q i))
    (hcx : ∀ i, CxNe (q i)) (i : Fin (n + 2)) :
    (progOf q hinj hcx).blk i = (q i).supp :=
  map_posOf (q i) (hinj i) (hcx i)

variable [Fintype V] {Out : Type}

/-- The instruments of the circuit of a program of locations `QOp` are those of the
locations. -/
theorem progOf_gate (q : Fin (n + 2) → QOp V Mm) (hinj : ∀ i, InjOK u (q i))
    (hcx : ∀ i, CxNe (q i)) (ψ : (V → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (m0 : Mm)
    (read : Mm → (V → F2) → Out) (i : Fin (n + 2)) (m : Mm) (o : (shOf (q i) (hinj i)).O) :
    ((progOf q hinj hcx).cm ψ hψ m0 read).gate i m o = (q i).gate m (toO (q i) (hinj i) o) :=
  lift_gate_shOf (q i) (hinj i) (hcx i) m o

/-- The memory updates of the circuit of a program of locations `QOp` are those of the
locations. -/
theorem progOf_upd (q : Fin (n + 2) → QOp V Mm) (hinj : ∀ i, InjOK u (q i))
    (hcx : ∀ i, CxNe (q i)) (ψ : (V → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (m0 : Mm)
    (read : Mm → (V → F2) → Out) (i : Fin (n + 2)) (m : Mm) (o : (shOf (q i) (hinj i)).O) :
    ((progOf q hinj hcx).cm ψ hψ m0 read).upd i m o = (q i).upd m (toO (q i) (hinj i) o) :=
  updOf_vis (q i) (hinj i) m o

end Prog

/-! ### Gadget locations with a memory of one slot per qubit -/

section Slot

variable {u : Prop} {α R V : Type} [DecidableEq V]

/-- **A gadget location placed along `ι`, with a memory of one slot per qubit**: its controls
read the gadget memory through `rd`, its measurements write the slot of the measured qubit. -/
def slotOp (ι : α → V) (rd : (V → F2) → R) : QOp α R → QOp V (V → F2)
  | .prep a => .prep (ι a)
  | .had a => .had (ι a)
  | .cx a a' => .cx (ι a) (ι a')
  | .meas a _ => .meas (ι a) fun m o => Function.update m (ι a) o
  | .measX a _ => .measX (ι a) fun m o => Function.update m (ι a) o
  | .pauli a f => .pauli (ι a) (f ∘ rd)
  | .phase a f => .phase (ι a) (f ∘ rd)
  | .inj a => .inj (ι a)

/-- The placed location is the location of the compiled circuits of `MemTower.conv`. -/
theorem slotOp_eq_conv (ι : α → V) (rd : (V → F2) → R) :
    ∀ a : QOp α R, slotOp ι rd a = (conv ι rd a).op
  | .prep _ => rfl
  | .had _ => rfl
  | .cx _ _ => rfl
  | .meas _ _ => rfl
  | .measX _ _ => rfl
  | .pauli _ _ => rfl
  | .phase _ _ => rfl
  | .inj _ => rfl

theorem injOK_slotOp (ι : α → V) (rd : (V → F2) → R) :
    ∀ a : QOp α R, InjOK u a → InjOK u (slotOp ι rd a)
  | .prep _, _ => trivial
  | .had _, _ => trivial
  | .cx _ _, _ => trivial
  | .meas _ _, _ => trivial
  | .measX _ _, _ => trivial
  | .pauli _ _, _ => trivial
  | .phase _ _, _ => trivial
  | .inj _, h => h

theorem cxNe_slotOp {ι : α → V} (hι : Function.Injective ι) (rd : (V → F2) → R) :
    ∀ a : QOp α R, CxNe a → CxNe (slotOp ι rd a)
  | .prep _, _ => fun _ _ e => by cases e
  | .had _, _ => fun _ _ e => by cases e
  | .cx a a', h => fun x y e => by
    cases e
    exact fun h' => h a a' rfl (hι h')
  | .meas _ _, _ => fun _ _ e => by cases e
  | .measX _ _, _ => fun _ _ e => by cases e
  | .pauli _ _, _ => fun _ _ e => by cases e
  | .phase _ _, _ => fun _ _ e => by cases e
  | .inj _, _ => fun _ _ e => by cases e

/-- A location that is not an injection is allowed in every alphabet. -/
theorem injOK_of_notInj {a : QOp α R} (h : NotInj a) : InjOK u a := by
  cases a with
  | inj q => exact absurd rfl (h q)
  | _ => trivial

theorem injOK_mapMem {R' : Type} (get : R' → R) (set : R' → R → R') :
    ∀ a : QOp α R, InjOK u a → InjOK u (a.mapMem get set)
  | .prep _, _ => trivial
  | .had _, _ => trivial
  | .cx _ _, _ => trivial
  | .meas _ _, _ => trivial
  | .measX _ _, _ => trivial
  | .pauli _ _, _ => trivial
  | .phase _ _, _ => trivial
  | .inj _, h => h

end Slot

end SteaneKit

end HilbertMB
