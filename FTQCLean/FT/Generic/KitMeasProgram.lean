/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitMemory
import FTQCLean.FT.Generic.KitSteaneAlphabet
import FTQCLean.FT.MFGeneral.MeasKit
import FTQCLean.FT.MFUniversal.GadTransQ

/-!
# Programs with measurements as programs of a gadget table (Definition 10.1)

The gadgets of the kits `MeasKit` are lists of locations `MLoc`: preparations, Clifford gates,
measurements, and gates that depend on earlier outcomes and on parameters. A gadget table `Kit`
takes programs over an alphabet of shapes, whose locations read and update a classical memory.
This file writes the lists as such programs over the qubit alphabet of the Steane kit.

The memory holds the record of the outcomes: a measurement at the location `l` writes the entry
`l`. The first location clears the record, so that a gadget does not depend on what its scratch
memory contained before.

## Main definitions

* `Kit.Alphabet.withRd`: an alphabet with another readable part of the final readout.
* `KitMeas.alph u rdL`: the qubit alphabet of the Steane kit with the readable part `rdL`; it is
  `SteaneKit.alphabet u` for `rdL = id`.
* `KitMeas.opOf l k`: the location `k` with the number `l`, reading the parameters and the record.
* `KitMeas.mprog`: the program of a list of locations.

## Main statements

* `KitMeas.ideal_opOf`: the instrument and the update of the memory of a location are those of the
  list.
* `KitMeas.mprog_runTo_congr`: the record during a program depends on the outcomes of the program
  only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.5; Sections 12.2.3, 13.3.
-/

open Finset Matrix

namespace HilbertMB

/-- **An alphabet with another readable part of the final readout**: the shapes, their
instruments and their visible outcomes are those of `A`; of a basis state of a system the final
readout of a circuit shows the part `rdL`. -/
def Kit.Alphabet.withRd {Lb : Type} [Fintype Lb] [DecidableEq Lb] (A : Kit.Alphabet Lb)
    {Rd : Type} (rdL : Lb → Rd) : Kit.Alphabet Lb :=
  { A with Rd := Rd, rdL := rdL }

namespace KitMeas

open HilbertStrip MemEC MemTower SteaneKit SteaneCh Kit Wire

/-- **The qubit alphabet with the readable part `rdL`** (Gottesman, Definition 10.1): the
locations are those of the Steane kit. With `rdL = id` it is the alphabet of the Steane kit; a
code whose logical basis state is not a function of a readout of its qubits has
`rdL = fun _ => ()`. -/
noncomputable def alph (u : Prop) {Rd : Type} (rdL : F2 → Rd) : Kit.Alphabet F2 :=
  (alphabet u).withRd rdL

/-- With the whole basis state readable the alphabet is that of the Steane kit. -/
theorem alph_id (u : Prop) : alph u id = alphabet u := rfl

/-! ### The locations -/

section Loc

variable {V Bc : Type}

/-- **The location `k` with the number `l`** as a location with a memory: the memory holds the
parameters and the record of the outcomes. Waiting is the Pauli operator `X^0 Z^0`. -/
def opOf (l : ℕ) : MLoc V Bc → QOp V ((Bc → F2) × (ℕ → F2))
  | .idle a => .pauli a fun _ => (0, 0)
  | .cnot a b => .cx a b
  | .had a => .had a
  | .prep0 a => .prep a
  | .prepT a => .inj a
  | .phase a j => .phase a fun _ => j
  | .cphase c a j => .phase a fun m => if m.1 c = 1 then j else 0
  | .meas a => .meas a fun m b => (m.1, Function.update m.2 l b)
  | .pauli a f g => .pauli a fun m => (f m.2 m.1, g m.2 m.1)

/-- **The locations are well formed**, and a preparation of a magic state is among them only if
it is a shape of the alphabet. -/
def Fits (u : Prop) (P : List (MLoc V Bc)) : Prop :=
  ∀ k ∈ P, k.Ok ∧ ∀ a, k = .prepT a → u

/-- One program after another. -/
theorem Fits.append {u : Prop} {P Q : List (MLoc V Bc)} (hP : Fits u P) (hQ : Fits u Q) :
    Fits u (P ++ Q) := fun k hk => (List.mem_append.1 hk).elim (hP k) (hQ k)

/-- The locations are shapes of the alphabet. -/
theorem injOK_opOf {u : Prop} (l : ℕ) {k : MLoc V Bc} (hk : ∀ a, k = .prepT a → u) :
    InjOK u (opOf l k) := by
  cases k with
  | prepT a => exact hk a rfl
  | _ => trivial

/-- The two qubits of a `CNOT` differ. -/
theorem cxNe_opOf (l : ℕ) {k : MLoc V Bc} (hk : k.Ok) : CxNe (opOf l k) := by
  cases k with
  | cnot a b =>
    intro x y h
    cases h
    exact hk
  | _ => exact fun _ _ h => nomatch h

/-- The qubits of a location. -/
theorem supp_opOf [DecidableEq V] (l : ℕ) (k : MLoc V Bc) : (opOf l k).supp = k.wires := by
  cases k <;> rfl

/-- The update of the memory keeps the parameters. -/
theorem upd_opOf_fst (l : ℕ) (k : MLoc V Bc) (m : (Bc → F2) × (ℕ → F2)) (o : (opOf l k).O) :
    ((opOf l k).upd m o).1 = m.1 := by
  cases k <;> rfl

/-- The update of the record is that of a location with at most one fault. -/
theorem upd_opOf_snd (l : ℕ) (k : MLoc V Bc) (m : (Bc → F2) × (ℕ → F2)) (o : (opOf l k).O) :
    ((opOf l k).upd m o).2 = m.2 ∨
      k.isMeas = true ∧ ∃ b, ((opOf l k).upd m o).2 = Function.update m.2 l b := by
  cases k with
  | meas a => exact Or.inr ⟨rfl, o, rfl⟩
  | _ => exact Or.inl rfl

/-- The update of the record does not depend on the parameters. -/
theorem updOf_opOf_congr {u : Prop} (l : ℕ) (k : MLoc V Bc) (h : InjOK u (opOf l k))
    (θ θ' : Bc → F2) (r : ℕ → F2) (v : (shOf (opOf l k) h).Ov) :
    (updOf (opOf l k) h (θ, r) v).2 = (updOf (opOf l k) h (θ', r) v).2 := by
  cases k <;> rfl

/-- The Pauli matrices of the two developments agree. -/
theorem pauliM_eq (a b : F2) : pauliM a b = pauli1 a b := by
  ext x y
  simp only [pauliM, pauli1, Matrix.of_apply]
  refine if_congr Iff.rfl ?_ rfl
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> simp [ZMod.val_one]

/-- The phase gates of the two developments agree. -/
theorem phaseM_eq (j : ZMod 4) : MemEC.phaseM j = Wire.phaseM j := by
  unfold MemEC.phaseM Wire.phaseM
  congr 1
  funext x
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp

/-- The Pauli matrix `X^0 Z^0`. -/
theorem pauliM_zero : pauliM 0 0 = 1 := by
  ext x y
  simp [pauliM, Matrix.one_apply]

/-- The operator `|0⟩⟨b|` of a preparation. -/
theorem ket0bra_eq (b : F2) : ket0bra b = MLoc.ketbra (fun y => if y = 0 then 1 else 0) b := by
  ext x y
  simp only [ket0bra, MLoc.ketbra, Matrix.of_apply]
  by_cases h : x = 0
  · by_cases h' : y = b
    · rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h', ite_eq_left h]
    · rw [ite_eq_right fun e => h' e.2, ite_eq_right h']
  · rw [ite_eq_right fun e => h e.1, ite_eq_right h, ite_self]

/-- The operator `T|+⟩⟨b|` of a preparation of a magic state. -/
theorem ketAbra_eq (b : F2) : ketAbra b = MLoc.ketbra MLoc.tAmp b := by
  ext x y
  simp only [ketAbra, MLoc.ketbra, Matrix.of_apply]
  refine if_congr Iff.rfl ?_ rfl
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · rw [magicAmp, MLoc.tAmp, ite_eq_left rfl, ite_eq_right zero_ne_one, mul_one, one_div]
  · have h : ((Real.pi / 4 : ℝ) : ℂ) = Real.pi / 4 := by push_cast; rfl
    rw [magicAmp, MLoc.tAmp, ite_eq_right one_ne_zero, ite_eq_left rfl, h, mul_comm]
    exact (div_eq_mul_inv _ _).symm

/-- The operator `|b⟩⟨b|` of a measurement. -/
theorem hZ_eq (b : F2) : hZ b = Matrix.single b b 1 := by
  ext x y
  rw [Matrix.single_apply]
  exact if_congr ⟨fun h => ⟨(h.1.trans h.2).symm, h.2.symm⟩,
    fun h => ⟨h.1.symm.trans h.2, h.2.symm⟩⟩ rfl rfl

variable [Fintype V] [DecidableEq V]

/-- **A location acts and updates the memory as the location of the list without fault**
(Gottesman, Definition 10.1). -/
theorem ideal_opOf (l : ℕ) (k : MLoc V Bc) (θ : Bc → F2) (r : ℕ → F2) (o : (opOf l k).O) :
    k.Ideal θ l r ((opOf l k).upd (θ, r) o).2 ((opOf l k).gate (θ, r) o) := by
  have h1 : ∀ (q : V) (e : Matrix F2 F2 ℂ), BlockCode.place1 q e = on1 q e := fun q e =>
    (MFGad.on1_eq_place1 q e).symm
  cases k with
  | idle a =>
    refine ⟨rfl, ?_⟩
    change BlockCode.place1 a (pauliM 0 0) = 1
    rw [pauliM_zero, BlockCode.place1_one]
  | cnot a b => exact ⟨rfl, rfl⟩
  | had a => exact ⟨rfl, h1 _ _⟩
  | prep0 a => exact ⟨rfl, o, (h1 _ _).trans (congrArg (on1 a) (ket0bra_eq _))⟩
  | prepT a => exact ⟨rfl, o, (h1 _ _).trans (congrArg (on1 a) (ketAbra_eq _))⟩
  | phase a j => exact ⟨rfl, (h1 _ _).trans (congrArg (on1 a) (phaseM_eq j))⟩
  | cphase c a j => exact ⟨rfl, (h1 _ _).trans (congrArg (on1 a) (phaseM_eq _))⟩
  | meas a => exact ⟨o, rfl, (h1 _ _).trans (congrArg (on1 a) (hZ_eq _))⟩
  | pauli a f g => exact ⟨rfl, (h1 _ _).trans (congrArg (on1 a) (pauliM_eq _ _))⟩

end Loc

/-! ### The programs -/

section Program

variable {u : Prop} {Rd V Bc Mm : Type} {rdL : F2 → Rd} {n : ℕ} {P : List (MLoc V Bc)}

/-- The record read by the location `i`: the first location clears it. -/
def clr (i : ℕ) (r : ℕ → F2) : ℕ → F2 := if i = 0 then 0 else r

/-- The location `i` of a list of `n + 2` locations. -/
def getL (P : List (MLoc V Bc)) (hn : P.length = n + 2) (i : Fin (n + 2)) : MLoc V Bc :=
  P[i.val]'(by rw [hn]; exact i.isLt)

/-- A location of a list. -/
theorem getL_mem (hn : P.length = n + 2) (i : Fin (n + 2)) : getL P hn i ∈ P :=
  List.getElem_mem _

/-- A location of a list is a shape of the alphabet. -/
theorem injOK_getL (hP : Fits u P) (hn : P.length = n + 2) (i : Fin (n + 2)) :
    InjOK u (opOf i (getL P hn i)) :=
  injOK_opOf _ (hP _ (getL_mem hn i)).2

/-- The two qubits of a `CNOT` of a list differ. -/
theorem cxNe_getL (hP : Fits u P) (hn : P.length = n + 2) (i : Fin (n + 2)) :
    CxNe (opOf i (getL P hn i)) :=
  cxNe_opOf _ (hP _ (getL_mem hn i)).1

/-- **The program of a list of locations over the qubit alphabet**, with the parameters `θ` and a
memory from which the record is read by `rd` and into which it is written by `wr`. -/
noncomputable def mprog (rdL : F2 → Rd) (hP : Fits u P) (hn : P.length = n + 2)
    (rd : Mm → ℕ → F2) (wr : (ℕ → F2) → Mm) (θ : Bc → F2) : Prog (alph u rdL) V Mm n where
  sh i := shOf (opOf i (getL P hn i)) (injOK_getL hP hn i)
  pos i := posOf (opOf i (getL P hn i)) (injOK_getL hP hn i) (cxNe_getL hP hn i)
  sel i m := selOf (opOf i (getL P hn i)) (injOK_getL hP hn i) (θ, clr i (rd m))
  upd i m v := wr (updOf (opOf i (getL P hn i)) (injOK_getL hP hn i) (0, clr i (rd m)) v).2

variable {rd : Mm → ℕ → F2} {wr : (ℕ → F2) → Mm} {θ : Bc → F2}

/-- **The record during a program depends on the outcomes only**, not on the record before the
program. -/
theorem mprog_runTo_congr (hP : Fits u P) (hn : P.length = n + 2) (s s' : Mm)
    (o : ∀ i, (alph u rdL).Ov ((mprog rdL hP hn rd wr θ).sh i)) : ∀ k, k ≤ n + 2 → k ≠ 0 →
      (mprog rdL hP hn rd wr θ).runTo s o k = (mprog rdL hP hn rd wr θ).runTo s' o k
  | 0, _, h => absurd rfl h
  | k + 1, hk, _ => by
    have e := fun m => (mprog rdL hP hn rd wr θ).runTo_succ m o ⟨k, by omega⟩
    simp only at e
    rw [e, e]
    by_cases h0 : k = 0
    · subst h0
      rfl
    · rw [mprog_runTo_congr hP hn s s' o k (by omega) h0]

/-- **The choices of the controller depend on the outcomes only.** -/
theorem mprog_sel_congr (hP : Fits u P) (hn : P.length = n + 2) (s s' : Mm)
    (o : ∀ i, (alph u rdL).Ov ((mprog rdL hP hn rd wr θ).sh i)) (i : Fin (n + 2)) :
    (mprog rdL hP hn rd wr θ).sel i ((mprog rdL hP hn rd wr θ).runTo s o i) =
      (mprog rdL hP hn rd wr θ).sel i ((mprog rdL hP hn rd wr θ).runTo s' o i) := by
  by_cases h0 : i.val = 0
  · change selOf _ _ (θ, clr i.val _) = selOf _ _ (θ, clr i.val _)
    rw [clr, clr, ite_eq_left h0, ite_eq_left h0]
  · rw [mprog_runTo_congr hP hn s s' o i i.isLt.le h0]

end Program

end KitMeas

end HilbertMB
