/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Inputs.Pauli
import FTQCLean.FT.Tower.CSS.Circuits.SteaneGadgets
import FTQCLean.FT.Tower.Gadgets.Noiseless.OutJoint
import FTQCLean.FT.Tower.Architecture.QuantumLocal

/-!
# A CSS circuit placed on a register

Gottesman (`arXiv:1310.2984v3`, Section 2, lines 95–125) has one circuit acting on one register
of qubits, and one physical qubit may be used several times: a preparation location introduces a
fresh qubit (line 113), and a qubit whose life is over may be prepared again. A CSS program of
`FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` whose qubits are names of lifetimes is placed on a
register `R` of physical qubits by a map `f : C.Q → R` that need not be injective: names with the
same image are lifetimes of one physical qubit (`CSSTower.Circuit.fold`, every location acting on
the images of its qubits by `QLocal.mapOp`; labels, bases and read-out unchanged). The qubits of `R`
outside the image of `f` are idle.

The condition is the occupancy condition of `FTQCLean.FT.Tower.Architecture.QuantumLocal`
(`QLocal.OccOK f o P`): along the program, a preparation of `q` makes `q` the occupant of its
qubit `f q`, and every other location acts on occupants. So two names with the same image have
uses that do not interleave, and the later lifetime begins with its preparation. Under it the
record of the folded program from a point `(x, z)` of the register is the record of the program
from the point read through `f` (`CSSInput.grecord_fold`), and if every name outside the image of
`inp` is prepared before it is used and `f` is injective on that image, the Born-rule record
distribution of the folded circuit on a state `τ` of the register is that of the circuit on the
reduced state of `τ` on the images of the inputs, the other names in `|0⟩`
(`CSSInput.recDistI_fold`). If the names that the program acts on have distinct images, in
particular if `f` is injective, the occupancy condition holds (`QLocal.occOK_of_injOn`).

## Main definitions

* `CSSTower.Circuit.fold`: a circuit placed on a register along a map of its qubits.

## Main statements

* `CSSInput.grecord_fold`: the two-bit record of the folded circuit from a point of the register
  is the record of `C` from the point read through `f`.
* `CSSInput.recDistI_fold`: the record distribution of the folded circuit on a state of the
  register is that of `C` on the reduced state on the images of its inputs, the other qubits in
  `|0⟩`.
* `QLocal.occOK_of_injOn`: the occupancy condition for a map injective on the names that the
  program acts on.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 2, lines 95–125.
-/

open Matrix Finset CSSTower FTQCLean.Tower

namespace CSSTower.Circuit

variable {Out : Type}

/-- **A circuit folded onto a register** along the map `f` of its qubits: every location acts on
the images of its qubits (`QLocal.mapOp`); labels, bases and read-out unchanged. -/
abbrev fold (C : Circuit Out) {R : Type} [Fintype R] [DecidableEq R] (f : C.Q → R) :
    Circuit Out where
  Q := R
  L := C.L
  prog := C.prog.map fun x => (x.1, QLocal.mapOp f x.2)
  nodup := by
    rw [List.map_map]
    exact C.nodup
  complete l := by
    rw [List.map_map]
    exact C.complete l
  basis := C.basis
  readout := C.readout

end CSSTower.Circuit

namespace QLocal

variable {Q P L : Type} [DecidableEq Q] [DecidableEq P] [DecidableEq L]

/-- **One location, folded, on one picture**, with any fresh bit `w`: if the location acts on
occupants and the state `s'` of the register reads the occupants as the state `s` of the names,
with the same record, the same holds after the location, along the next occupancy. -/
theorem step_mapOp_fold {σ : Q → P} {o : P → Option Q} {op : CSSTower.Op Q}
    (hok : OpOK σ o op) (b : Bool) (l : L) (f : PF) (w : Bool) {s : PSt Q L} {s' : PSt P L}
    (hv : RelV σ o s'.v s.v) (hr : s'.r = s.r) :
    RelV σ (nextOcc σ o op) (step b l (mapOp σ op) f w s').v (step b l op f w s).v ∧
      (step b l (mapOp σ op) f w s').r = (step b l op f w s).r := by
  cases op with
  | prep q => exact ⟨hv.prep q _, hr⟩
  | cnot a c hac =>
    obtain ⟨ha, hc⟩ := hok
    obtain ⟨h', e⟩ := mapOp_cnot hac ha hc
    rw [e]
    have hv' : s'.v (σ a) = s.v a := hv a ha
    have hc' : s'.v (σ c) = s.v c := hv c hc
    cases b
    · simp only [step, Bool.false_eq_true, ↓reduceIte, nextOcc]
      refine ⟨?_, hr⟩
      rw [hv', hc']
      exact (hv.update ha _).update hc _
    · simp only [step, ↓reduceIte, nextOcc]
      refine ⟨?_, hr⟩
      rw [hv', hc']
      exact (hv.update ha _).update hc _
  | meas q =>
    have hq : o (σ q) = some q := hok
    have hq' : s'.v (σ q) = s.v q := hv q hq
    cases b
    · simp only [step, Bool.false_eq_true, ↓reduceIte, nextOcc, mapOp]
      exact ⟨hq' ▸ hv.update hq _, by rw [hq', hr]⟩
    · simp only [step, ↓reduceIte, nextOcc, mapOp]
      exact ⟨hq' ▸ hv.update hq _, hr⟩
  | wait q =>
    have hq : o (σ q) = some q := hok
    have hq' : s'.v (σ q) = s.v q := hv q hq
    simp only [step, nextOcc, mapOp]
    exact ⟨hq' ▸ hv.update hq _, hr⟩

/-- **The folded program has the record of the program**: along a program whose locations act
on occupants (`OccOK`), the run of the folded program from a state of the register that reads
the occupants as the state of the names, with the same record, has the record of the run of the
program. -/
theorem run_mapOp_fold (β : L → Bool) (F : L → PF) (ω : L → Bool)
    (Pg : List (L × CSSTower.Op Q))
    {σ : Q → P} {o : P → Option Q} (hocc : OccOK σ o Pg) {s : PSt Q L} {s' : PSt P L}
    (hv : RelV σ o s'.v s.v) (hr : s'.r = s.r) :
    (run β (Pg.map fun x => (x.1, mapOp σ x.2)) F ω s').r = (run β Pg F ω s).r := by
  induction Pg generalizing o s s' with
  | nil => exact hr
  | cons x Pg ih =>
    obtain ⟨h1, h2⟩ := hocc
    obtain ⟨hv', hr'⟩ := step_mapOp_fold h1 (β x.1) x.1 (F x.1) (ω x.1) hv hr
    exact ih h2 hv' hr'

omit [DecidableEq Q] [DecidableEq L] in
/-- **Names with distinct images act on occupants**: if `σ` is injective on the names that the
locations of a program act on, then from the occupancy in which every such name occupies its
image, every location acts on occupants. -/
theorem occOK_of_injOn {σ : Q → P} {Pg : List (L × CSSTower.Op Q)}
    (h : Set.InjOn σ {q | ∃ x ∈ Pg, q ∈ x.2.supp}) :
    ∃ o : P → Option Q, OccOK σ o Pg := by
  classical
  set U : Set Q := {q | ∃ x ∈ Pg, q ∈ x.2.supp}
  let o : P → Option Q := fun p => if hp : ∃ q ∈ U, σ q = p then some hp.choose else none
  have ho : ∀ q ∈ U, o (σ q) = some q := fun q hq => by
    have hp : ∃ q' ∈ U, σ q' = σ q := ⟨q, hq, rfl⟩
    simp only [o, hp, ↓reduceDIte]
    exact congrArg some (h hp.choose_spec.1 hq hp.choose_spec.2)
  refine ⟨o, ?_⟩
  have key : ∀ R : List (L × CSSTower.Op Q), (∀ x ∈ R, ∀ q ∈ x.2.supp, q ∈ U) →
      OccOK σ o R := by
    intro R
    induction R with
    | nil => intro _; trivial
    | cons x R ih =>
      intro hR
      have hx : ∀ q ∈ x.2.supp, o (σ q) = some q := fun q hq =>
        ho q (hR x List.mem_cons_self q hq)
      have hnext : nextOcc σ o x.2 = o := by
        rcases x with ⟨l, op⟩
        cases op with
        | prep q => exact Function.update_eq_self_iff.2 (hx q (by simp [Op.supp])).symm
        | _ => rfl
      refine ⟨?_, ?_⟩
      · rcases x with ⟨l, op⟩
        cases op with
        | prep q => trivial
        | cnot a b hab => exact ⟨hx a (by simp [Op.supp]), hx b (by simp [Op.supp])⟩
        | meas q => exact hx q (by simp [Op.supp])
        | wait q => exact hx q (by simp [Op.supp])
      · rw [hnext]
        exact ih fun y hy => hR y (List.mem_cons_of_mem _ hy)
  exact key Pg fun x hx q hq => ⟨x, hx, hq⟩

end QLocal

namespace CSSInput

variable {Out : Type} (C : Circuit Out) {R : Type} [Fintype R] [DecidableEq R] (f : C.Q → R)

/-- **The record of the folded circuit**: if the locations of `C` act on occupants along its
program from some occupancy `o` (`QLocal.OccOK`), the two-bit record of `C.fold f` from the
point `(x, z)` of the register is the record of `C` from the point `(x ∘ f, z ∘ f)`. -/
theorem grecord_fold {o : R → Option C.Q} (hocc : QLocal.OccOK f o C.prog) (x z : R → Bool)
    (F : C.L → Fault) (ω : C.L → Bool) :
    grecord (C.fold f) x z F ω = grecord C (fun q => x (f q)) (fun q => z (f q)) F ω := by
  have hX : (run C.basis (C.fold f).prog (fun l => (F l).1) ω ⟨x, 0⟩).r =
      (run C.basis C.prog (fun l => (F l).1) ω ⟨fun q => x (f q), 0⟩).r :=
    QLocal.run_mapOp_fold _ _ _ _ hocc (fun _ _ => rfl) rfl
  have hZ : (run (fun l => !C.basis l) (C.fold f).prog (fun l => (F l).2) ω ⟨z, 0⟩).r =
      (run (fun l => !C.basis l) C.prog (fun l => (F l).2) ω ⟨fun q => z (f q), 0⟩).r :=
    QLocal.run_mapOp_fold _ _ _ _ hocc (fun _ _ => rfl) rfl
  funext l
  simp only [grecord, grec, grun]
  rw [hX, hZ]

/-- **The folded circuit on a state of the register** (Gottesman `arXiv:1310.2984v3`, Section 2,
lines 95–125: lifetimes of one physical qubit, a fresh one introduced by a preparation): let the
locations of `C` act on occupants along its program from some occupancy (`QLocal.OccOK`), let
every qubit of `C` outside the image of `inp` be prepared before it is used, and let `f` be
injective on that image. Then the Born-rule record distribution of `C.fold f` on a state `τ` of
the register is that of `C` on the reduced state of `τ` on the images of the inputs, the other
qubits of `C` in `|0⟩`. -/
theorem recDistI_fold {o : R → Option C.Q} (hocc : QLocal.OccOK f o C.prog) {O : Type}
    [Fintype O] (inp : O ↪ C.Q) (hP : PrepFirst (Set.range inp) C.prog)
    (hinj : Function.Injective (f ∘ inp)) (τ : Matrix (R → F2) (R → F2) ℂ) (F : C.L → Fault)
    (r : C.L → Bool) :
    recDistI (C.fold f) τ F r =
      recDistI C (outExt inp (outTrace ⟨f ∘ inp, hinj⟩ τ)) F r := by
  classical
  rw [recDistI_eq, recDistI_eq_outTrace C inp hP, outTrace_outExt, sum_ppCoef_outTrace_mul]
  refine congrArg Complex.re (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_)
  have e : (fun ω => grecord (C.fold f) x z F ω) = fun ω => grecord C
      (Function.extend inp (fun o => x (f (inp o))) 0)
      (Function.extend inp (fun o => z (f (inp o))) 0) F ω := by
    funext ω
    rw [grecord_fold C f hocc]
    refine grecord_congr C hP ?_ ?_ F ω
    · rintro q ⟨o, rfl⟩
      rw [inp.injective.extend_apply]
    · rintro q ⟨o, rfl⟩
      rw [inp.injective.extend_apply]
  rw [e]
  rfl

end CSSInput
