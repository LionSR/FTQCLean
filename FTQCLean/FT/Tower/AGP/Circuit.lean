/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit

/-!
# CSS circuits with classically controlled wiring

The gadgets of Aliferis, Gottesman and Preskill (arXiv:quant-ph/0504218, Section 8) prepare encoded
ancillas, verify them, and use only the verified ones. A circuit of this kind is not a fixed list
of locations on fixed wires: which block plays the role of the ancilla depends on earlier
measurement outcomes. This file defines the circuits (`AGP.AStep`), their semantics (`AGP.exec`,
`AGP.arun`) and the basic facts about runs; `FTQCLean.FT.Tower.AGP.Adaptive` has the facts that
the level reduction uses.

A program is a list of steps of three kinds.

* `loc l op`: a location of the shapes of `CSSTower.Op`, which may be faulty. A measured qubit is
  discarded.
* `sel q c`: the wire `q` is exchanged with the wire `c r`, where `r` is the record so far. This is
  a relabelling of the wires by the classical control, not a physical operation.
* `fix q f g`: the Pauli operator `X ^ f r * Z ^ g r` on `q`. This is an update of the Pauli frame
  in the classical control, not a physical operation.

The state (`AGP.St`) consists of the `X` and `Z` bits of the phase-space model of
`FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit`, the record, and two pieces of bookkeeping that no
step reads: for every wire the location that acted on it last, and for every location the locations
that acted last on its input wires (its *context*). The context determines the extended rectangle of
the location, which here depends on the measurement outcomes.

Source: P. Aliferis, D. Gottesman, J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218v3, Sections 7 and 8.
-/

open Finset

namespace AGP

open CSSTower

/-- **A step** of a circuit with classical control: a location, a relabelling of a wire, or an
update of the Pauli frame of a wire; the last two are noiseless functions of the record. -/
inductive AStep (Q L : Type) where
  /-- A location of the circuit. -/
  | loc (l : L) (op : Op Q)
  /-- The wire `q` is exchanged with the wire chosen by the record. -/
  | sel (q : Q) (c : (L → Bool) → Q)
  /-- A Pauli correction of the wire `q`, chosen by the record. -/
  | fix (q : Q) (fx fz : (L → Bool) → Bool)

/-- **The state of a run**: the `X` and `Z` bits of the wires, the record, the last location (and
its output) on every wire, and the context of every location. -/
@[ext]
structure St (Q L K : Type) where
  /-- The `X` bits. -/
  x : Q → Bool
  /-- The `Z` bits. -/
  z : Q → Bool
  /-- The record. -/
  r : L → Bool
  /-- The last location on every wire, if the wire is in use. -/
  last : Q → Option K
  /-- The context of every location. -/
  ctx : L → Option K × Option K

section Defs

variable {Q L K : Type} [DecidableEq Q] [DecidableEq L]

/-- The initial state. -/
def St.init : St Q L K :=
  ⟨0, 0, 0, fun _ => none, fun _ => (none, none)⟩

/-- A measured qubit is discarded. -/
def kill : Op Q → (Q → Bool) → Q → Bool
  | .meas q, v => Function.update v q 0
  | _, v => v

/-- The last locations after the location with outputs `mk false`, `mk true`. -/
def after (mk : Bool → K) : Op Q → (Q → Option K) → Q → Option K
  | .prep q, f => Function.update f q (some (mk false))
  | .cnot a c _, f => Function.update (Function.update f a (some (mk false))) c (some (mk true))
  | .meas q, f => Function.update f q none
  | .wait q, f => Function.update f q (some (mk false))

/-- The context of a location: the last locations on its inputs. A preparation has no input. -/
def inputs : Op Q → (Q → Option K) → Option K × Option K
  | .prep _, _ => (none, none)
  | .cnot a c _, f => (f a, f c)
  | .meas q, f => (f q, none)
  | .wait q, f => (f q, none)

/-- **One step** with the bases `β`, the faults `F` and the tape `ω`. The `X` and `Z` bits of a
location follow `CSSTower.step` in the two pictures. -/
def exec (mk : L → Bool → K) (β : L → Bool) (F : L → Fault) (ω : L → Bool) (s : St Q L K) :
    AStep Q L → St Q L K
  | .loc l op =>
    let sx := step (β l) l op (F l).1 (ω l) ⟨s.x, s.r⟩
    let sz := step (!β l) l op (F l).2 (ω l) ⟨s.z, sx.r⟩
    ⟨kill op sx.v, kill op sz.v, sz.r, after (mk l) op s.last,
      Function.update s.ctx l (inputs op s.last)⟩
  | .sel q c =>
    ⟨s.x ∘ Equiv.swap q (c s.r), s.z ∘ Equiv.swap q (c s.r), s.r,
      s.last ∘ Equiv.swap q (c s.r), s.ctx⟩
  | .fix q fx fz =>
    ⟨Function.update s.x q (s.x q + fx s.r), Function.update s.z q (s.z q + fz s.r), s.r,
      s.last, s.ctx⟩

/-- **The run** of a program. -/
def arun (mk : L → Bool → K) (β : L → Bool) (F : L → Fault) (ω : L → Bool)
    (P : List (AStep Q L)) (s : St Q L K) : St Q L K :=
  P.foldl (exec mk β F ω) s

variable {mk : L → Bool → K} {β : L → Bool} {F : L → Fault} {ω : L → Bool}

@[simp]
theorem arun_nil (s : St Q L K) : arun mk β F ω [] s = s := rfl

@[simp]
theorem arun_cons (t : AStep Q L) (P : List (AStep Q L)) (s : St Q L K) :
    arun mk β F ω (t :: P) s = arun mk β F ω P (exec mk β F ω s t) := rfl

theorem arun_append (P P' : List (AStep Q L)) (s : St Q L K) :
    arun mk β F ω (P ++ P') s = arun mk β F ω P' (arun mk β F ω P s) := by
  simp [arun, List.foldl_append]

/-- The label of a step, if it is a location. -/
def AStep.lab? : AStep Q L → Option L
  | .loc l _ => some l
  | _ => none

/-- The labels of the locations of a program. -/
def labels (P : List (AStep Q L)) : List L :=
  P.filterMap AStep.lab?

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem labels_nil : labels ([] : List (AStep Q L)) = [] := rfl

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem labels_loc (l : L) (op : Op Q) (P : List (AStep Q L)) :
    labels (.loc l op :: P) = l :: labels P := rfl

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem labels_sel (q : Q) (c : (L → Bool) → Q) (P : List (AStep Q L)) :
    labels (.sel q c :: P) = labels P := rfl

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem labels_fix (q : Q) (f g : (L → Bool) → Bool) (P : List (AStep Q L)) :
    labels (.fix q f g :: P) = labels P := rfl

omit [DecidableEq Q] [DecidableEq L] in
@[simp]
theorem labels_append (P P' : List (AStep Q L)) : labels (P ++ P') = labels P ++ labels P' :=
  List.filterMap_append ..

/-- What a state says about one wire: its bits and its last location. -/
def St.w (s : St Q L K) (u : Q) : Bool × Bool × Option K :=
  (s.x u, s.z u, s.last u)

/-- What a state says about one label: its record and its context. -/
def St.o (s : St Q L K) (l : L) : Bool × (Option K × Option K) :=
  (s.r l, s.ctx l)

omit [DecidableEq Q] [DecidableEq L] in
theorem w_eq_iff {Q' L' : Type} {s : St Q L K} {s' : St Q' L' K} {u : Q} {v : Q'} :
    s.w u = s'.w v ↔ s.x u = s'.x v ∧ s.z u = s'.z v ∧ s.last u = s'.last v := by
  simp [St.w]

omit [DecidableEq Q] [DecidableEq L] in
theorem o_eq_iff {Q' L' : Type} {s : St Q L K} {s' : St Q' L' K} {l : L} {l' : L'} :
    s.o l = s'.o l' ↔ s.r l = s'.r l' ∧ s.ctx l = s'.ctx l' := by
  simp [St.o]

/-! ### Locality -/

/-- A location changes only the wires of its support. -/
theorem exec_loc_w_of_notMem {l : L} {op : Op Q} {s : St Q L K} {u : Q} (hu : u ∉ op.supp) :
    (exec mk β F ω s (.loc l op)).w u = s.w u := by
  cases op <;> cases hb : β l <;>
    simp_all [Op.supp, exec, step, kill, after, St.w]

/-- A location changes only the entry of its label in the record and the contexts. -/
theorem exec_loc_o_of_ne {l l' : L} {op : Op Q} {s : St Q L K} (h : l' ≠ l) :
    (exec mk β F ω s (.loc l op)).o l' = s.o l' := by
  cases op <;> cases hb : β l <;> simp_all [exec, step, St.o]

/-- The effect of a location on its wires depends only on these wires. -/
theorem exec_loc_w_congr {l : L} {op : Op Q} {s s' : St Q L K}
    (h : ∀ u ∈ op.supp, s.w u = s'.w u) {u : Q} (hu : u ∈ op.supp) :
    (exec mk β F ω s (.loc l op)).w u = (exec mk β F ω s' (.loc l op)).w u := by
  cases op with
  | cnot a c hac =>
    have ha := w_eq_iff.mp (h a (by simp [Op.supp]))
    have hc := w_eq_iff.mp (h c (by simp [Op.supp]))
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
    cases hb : β l <;> rcases hu with rfl | rfl <;>
      simp [exec, step, kill, after, St.w, hb, hac, ha, hc]
  | _ q =>
    have ha := w_eq_iff.mp (h q (by simp [Op.supp]))
    simp only [Op.supp, List.mem_singleton] at hu
    subst hu
    cases hb : β l <;> simp [exec, step, kill, after, St.w, hb, ha]

/-- The entry written by a location depends only on its wires. -/
theorem exec_loc_o_congr {l : L} {op : Op Q} {s s' : St Q L K}
    (h : ∀ u ∈ op.supp, s.w u = s'.w u) (hl : s.o l = s'.o l) :
    (exec mk β F ω s (.loc l op)).o l = (exec mk β F ω s' (.loc l op)).o l := by
  obtain ⟨hr, -⟩ := o_eq_iff.mp hl
  cases op with
  | cnot a c hac =>
    have ha := w_eq_iff.mp (h a (by simp [Op.supp]))
    have hc := w_eq_iff.mp (h c (by simp [Op.supp]))
    cases hb : β l <;> simp [exec, step, inputs, St.o, hb, ha, hc, hr]
  | _ q =>
    have ha := w_eq_iff.mp (h q (by simp [Op.supp]))
    cases hb : β l <;> simp [exec, step, inputs, St.o, hb, ha, hr]

theorem exec_o_of_ne {t : AStep Q L} {l : L} (h : t.lab? ≠ some l) (s : St Q L K) :
    (exec mk β F ω s t).o l = s.o l := by
  cases t with
  | loc l' op => exact exec_loc_o_of_ne fun h' => h (by rw [h']; rfl)
  | sel q c => rfl
  | fix q f g => rfl

/-- A run changes only the entries of its labels in the record and the contexts. -/
theorem arun_o_of_notMem {P : List (AStep Q L)} {l : L} (h : l ∉ labels P) (s : St Q L K) :
    (arun mk β F ω P s).o l = s.o l := by
  induction P generalizing s with
  | nil => rfl
  | cons t P ih =>
    have h1 : t.lab? ≠ some l := fun h' => h (by simp [labels, h'])
    have h2 : l ∉ labels P := fun h' => h (by
      cases t <;> simp [h'])
    rw [arun_cons, ih h2, exec_o_of_ne h1]

/-- The run depends only on the faults and the tape at the labels of the program. -/
theorem arun_congr {F' : L → Fault} {ω' : L → Bool} {P : List (AStep Q L)}
    (h : ∀ l ∈ labels P, F l = F' l ∧ ω l = ω' l) (s : St Q L K) :
    arun mk β F ω P s = arun mk β F' ω' P s := by
  induction P generalizing s with
  | nil => rfl
  | cons t P ih =>
    have h2 : ∀ l ∈ labels P, F l = F' l ∧ ω l = ω' l := fun l hl => h l (by cases t <;> simp [hl])
    have h1 : exec mk β F ω s t = exec mk β F' ω' s t := by
      cases t with
      | loc l op =>
        obtain ⟨e1, e2⟩ := h l (by simp)
        simp only [exec, e1, e2]
      | sel q c => rfl
      | fix q f g => rfl
    rw [arun_cons, arun_cons, h1, ih h2]

/-! ### Lists of locations -/

/-- A list of locations as a program. -/
abbrev locs (P : List (L × Op Q)) : List (AStep Q L) :=
  P.map fun x => .loc x.1 x.2

omit [DecidableEq Q] [DecidableEq L] in
theorem labels_map_loc {α : Type*} (is : List α) (g : α → L) (f : α → Op Q) :
    labels (is.map fun i => AStep.loc (g i) (f i)) = is.map g := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.map_cons, labels_loc, ih, List.map_cons]

omit [DecidableEq Q] [DecidableEq L] in
theorem labels_locs (P : List (L × Op Q)) : labels (locs P) = P.map Prod.fst :=
  labels_map_loc P _ _

end Defs

end AGP
