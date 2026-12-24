/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SteaneGadgets

/-!
# CSS circuits with classically controlled wiring

The gadgets of Aliferis, Gottesman and Preskill (arXiv:quant-ph/0504218, Section 8) prepare encoded
ancillas, verify them, and use only the verified ones. A circuit of this kind is not a fixed list
of locations on fixed wires: which block plays the role of the ancilla depends on earlier
measurement outcomes. This file defines the circuits (`AGP.AStep`), their semantics (`AGP.exec`,
`AGP.arun`) and the facts about runs that the level reduction uses.

A program is a list of steps of three kinds.

* `loc l op`: a location of the shapes of `CSSTower.Op`, which may be faulty. A measured qubit is
  discarded.
* `sel q c`: the wire `q` is exchanged with the wire `c r`, where `r` is the record so far. This is
  a relabelling of the wires by the classical control, not a physical operation.
* `fix q f g`: the Pauli operator `X ^ f r * Z ^ g r` on `q`. This is an update of the Pauli frame
  in the classical control, not a physical operation.

The state (`AGP.St`) consists of the `X` and `Z` bits of the phase-space model of
`FTQCLean.FT.Tower.PauliCircuit`, the record, and two pieces of bookkeeping that no step reads: for
every wire the location that acted on it last, and for every location the locations that acted last
on its input wires (its *context*). The context determines the extended rectangle of the location,
which here depends on the measurement outcomes.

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

theorem kill_add (op : Op Q) (v v' : Q → Bool) : kill op (v + v') = kill op v + kill op v' := by
  cases op <;> try rfl
  funext u
  simp only [kill, Function.update_apply, Pi.add_apply]
  split_ifs <;> rfl

/-- **A list of locations is additive** in the faults, the tape and the bits of the initial
state. -/
theorem arun_locs_add (P : List (L × Op Q)) (F F' : L → Fault) (ω ω' : L → Bool)
    (s s' s'' : St Q L K) (hx : s''.x = s.x + s'.x) (hz : s''.z = s.z + s'.z)
    (hr : s''.r = s.r + s'.r) :
    (arun mk β (F + F') (ω + ω') (locs P) s'').x =
        (arun mk β F ω (locs P) s).x + (arun mk β F' ω' (locs P) s').x ∧
      (arun mk β (F + F') (ω + ω') (locs P) s'').z =
        (arun mk β F ω (locs P) s).z + (arun mk β F' ω' (locs P) s').z ∧
      (arun mk β (F + F') (ω + ω') (locs P) s'').r =
        (arun mk β F ω (locs P) s).r + (arun mk β F' ω' (locs P) s').r := by
  induction P generalizing s s' s'' with
  | nil => exact ⟨hx, hz, hr⟩
  | cons y P ih =>
    obtain ⟨l, op⟩ := y
    have e1 := step_add (β l) l op (F l).1 (F' l).1 (ω l) (ω' l) ⟨s.x, s.r⟩ ⟨s'.x, s'.r⟩
    have e2 := step_add (!β l) l op (F l).2 (F' l).2 (ω l) (ω' l)
      ⟨s.z, (step (β l) l op (F l).1 (ω l) ⟨s.x, s.r⟩).r⟩
      ⟨s'.z, (step (β l) l op (F' l).1 (ω' l) ⟨s'.x, s'.r⟩).r⟩
    have e1' : step (β l) l op ((F + F') l).1 ((ω + ω') l) ⟨s''.x, s''.r⟩ =
        step (β l) l op (F l).1 (ω l) ⟨s.x, s.r⟩ +
          step (β l) l op (F' l).1 (ω' l) ⟨s'.x, s'.r⟩ := by
      rw [← e1, hx, hr]; rfl
    refine ih _ _ _ ?_ ?_ ?_
    · simp only [exec]
      rw [e1', PSt.add_v, kill_add]
    · simp only [exec]
      rw [e1', hz, ← kill_add, ← PSt.add_v, ← e2]; rfl
    · simp only [exec]
      rw [e1', hz, ← PSt.add_r, ← e2]; rfl

/-- The last locations and the contexts of a list of locations do not depend on the bases, the
faults, the tape and the bits. -/
theorem arun_locs_last {β' : L → Bool} (P : List (L × Op Q)) (F F' : L → Fault) (ω ω' : L → Bool)
    (s s' : St Q L K) (h1 : s.last = s'.last) (h2 : s.ctx = s'.ctx) :
    (arun mk β F ω (locs P) s).last = (arun mk β' F' ω' (locs P) s').last ∧
      (arun mk β F ω (locs P) s).ctx = (arun mk β' F' ω' (locs P) s').ctx := by
  induction P generalizing s s' with
  | nil => exact ⟨h1, h2⟩
  | cons y P ih => exact ih _ _ (by simp only [exec, h1]) (by simp only [exec, h1, h2])

/-- The bits and the record of a list of locations do not depend on the bookkeeping. -/
theorem arun_locs_bits {K' : Type} {mk' : L → Bool → K'} (P : List (L × Op Q)) (s : St Q L K)
    (s' : St Q L K') (hx : s.x = s'.x) (hz : s.z = s'.z) (hr : s.r = s'.r) :
    (arun mk β F ω (locs P) s).x = (arun mk' β F ω (locs P) s').x ∧
      (arun mk β F ω (locs P) s).z = (arun mk' β F ω (locs P) s').z ∧
        (arun mk β F ω (locs P) s).r = (arun mk' β F ω (locs P) s').r := by
  induction P generalizing s s' with
  | nil => exact ⟨hx, hz, hr⟩
  | cons y P ih =>
    exact ih _ _ (by simp only [exec, hx, hr]) (by simp only [exec, hx, hz, hr])
      (by simp only [exec, hx, hz, hr])

/-- Runs with different faults and tapes agree if every location acts in the same way. -/
theorem arun_locs_congr {F' : L → Fault} {ω' : L → Bool} (P : List (L × Op Q))
    (h : ∀ x ∈ P, ∀ s : St Q L K, exec mk β F ω s (.loc x.1 x.2) =
      exec mk β F' ω' s (.loc x.1 x.2)) (s : St Q L K) :
    arun mk β F ω (locs P) s = arun mk β F' ω' (locs P) s := by
  induction P generalizing s with
  | nil => rfl
  | cons y P ih =>
    change arun mk β F ω (locs P) _ = arun mk β F' ω' (locs P) _
    rw [h y List.mem_cons_self]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _

/-- **Duality**: exchanging all bases and the two parts of the faults exchanges the pictures. -/
theorem arun_locs_dual (P : List (L × Op Q)) (s s' : St Q L K) (hx : s'.x = s.z) (hz : s'.z = s.x)
    (hr : s'.r = s.r) :
    (arun mk (fun l => !β l) (fun l => ((F l).2, (F l).1)) ω (locs P) s').x =
        (arun mk β F ω (locs P) s).z ∧
      (arun mk (fun l => !β l) (fun l => ((F l).2, (F l).1)) ω (locs P) s').z =
        (arun mk β F ω (locs P) s).x ∧
      (arun mk (fun l => !β l) (fun l => ((F l).2, (F l).1)) ω (locs P) s').r =
        (arun mk β F ω (locs P) s).r := by
  induction P generalizing s s' with
  | nil => exact ⟨hx, hz, hr⟩
  | cons y P ih =>
    obtain ⟨l, op⟩ := y
    refine ih _ _ ?_ ?_ ?_ <;> cases hb : β l <;> cases op <;>
      simp [exec, step, kill, hb, hx, hz, hr]

/-- The `X` bits, and the records of the locations with basis `false`, depend only on the `X`
parts of the faults. -/
theorem arun_locs_x {F' : L → Fault} (hF : ∀ l, (F l).1 = (F' l).1) (P : List (L × Op Q))
    (s s' : St Q L K) (hx : s.x = s'.x) (hr : ∀ l, β l = false → s.r l = s'.r l) :
    (arun mk β F ω (locs P) s).x = (arun mk β F' ω (locs P) s').x ∧
      ∀ l, β l = false →
        (arun mk β F ω (locs P) s).r l = (arun mk β F' ω (locs P) s').r l := by
  induction P generalizing s s' with
  | nil => exact ⟨hx, hr⟩
  | cons y P ih =>
    obtain ⟨l, op⟩ := y
    refine ih _ _ ?_ fun l' hl' => ?_
    · cases hb : β l <;> cases op <;> simp [exec, step, kill, hb, hx, hF]
    · by_cases hll : l' = l
      · subst hll
        cases op <;> simp [exec, step, hl', hx, hF, hr _ hl']
      · cases hb : β l <;> cases op <;> simp [exec, step, hb, hll, hr _ hl']

/-- The wires in use after a location: a preparation puts a wire in use. -/
def grow (D : Q → Bool) : Op Q → Q → Bool
  | .prep q => Function.update D q true
  | _ => D

/-- Does the location act only on wires in use? -/
def inUse (D : Q → Bool) : Op Q → Bool
  | .prep _ => true
  | .cnot a c _ => D a && D c
  | .meas q => D q
  | .wait q => D q

/-- Does every location of the list act only on wires in use? -/
def closed : (Q → Bool) → List (L × Op Q) → Bool
  | _, [] => true
  | D, x :: P => inUse D x.2 && closed (grow D x.2) P

/-- **A list of locations which prepares its wires** does not depend on their initial state. -/
theorem arun_locs_closed (P : List (L × Op Q)) (D : Q → Bool) (hD : closed D P = true)
    (s s' : St Q L K) (hw : ∀ u, D u = true → s.w u = s'.w u) (ho : ∀ l, s.o l = s'.o l) :
    (∀ u, P.foldl (fun D x => grow D x.2) D u = true →
      (arun mk β F ω (locs P) s).w u = (arun mk β F ω (locs P) s').w u) ∧
    ∀ l, (arun mk β F ω (locs P) s).o l = (arun mk β F ω (locs P) s').o l := by
  induction P generalizing s s' D with
  | nil => exact ⟨hw, ho⟩
  | cons y P ih =>
    obtain ⟨l, op⟩ := y
    simp only [closed, Bool.and_eq_true] at hD
    have hprep : ∀ q, op = .prep q → (exec mk β F ω s (.loc l op)).w q =
        (exec mk β F ω s' (.loc l op)).w q ∧
        (exec mk β F ω s (.loc l op)).o l = (exec mk β F ω s' (.loc l op)).o l := by
      rintro q rfl
      have := (o_eq_iff.mp (ho l)).1
      cases hb : β l <;> simp [exec, step, kill, after, inputs, St.w, St.o, hb, this]
    have hsupp : (∃ q, op = .prep q) ∨ ∀ u ∈ op.supp, s.w u = s'.w u := by
      cases op with
      | prep q => exact .inl ⟨q, rfl⟩
      | cnot a c h =>
        simp only [inUse, Bool.and_eq_true] at hD
        refine .inr fun u hu => ?_
        simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact hw _ hD.1.1
        · exact hw _ hD.1.2
      | _ q =>
        refine .inr fun u hu => ?_
        simp only [Op.supp, List.mem_singleton] at hu
        exact hu ▸ hw _ hD.1
    refine ih _ hD.2 _ _ (fun u hu => ?_) fun l' => ?_
    · by_cases hus : u ∈ op.supp
      · rcases hsupp with ⟨q, rfl⟩ | h
        · simp only [Op.supp, List.mem_singleton] at hus
          exact hus ▸ (hprep q rfl).1
        · exact exec_loc_w_congr h hus
      · rw [exec_loc_w_of_notMem hus, exec_loc_w_of_notMem hus]
        refine hw u ?_
        cases op with
        | prep q =>
          simp only [Op.supp, List.mem_singleton] at hus
          simpa [grow, hus] using hu
        | _ => exact hu
    · by_cases hl : l' = l
      · subst hl
        rcases hsupp with ⟨q, rfl⟩ | h
        · exact (hprep q rfl).2
        · exact exec_loc_o_congr h (ho _)
      · rw [exec_loc_o_of_ne hl, exec_loc_o_of_ne hl]
        exact ho l'

/-! ### Embedding a small program -/

section Embed

variable {Q₀ L₀ : Type} [DecidableEq Q₀] [DecidableEq L₀]

/-- The state seen through maps of wires and labels. -/
def St.pull (ι : Q₀ → Q) (lab : L₀ → L) (s : St Q L K) : St Q₀ L₀ K :=
  ⟨s.x ∘ ι, s.z ∘ ι, s.r ∘ lab, s.last ∘ ι, s.ctx ∘ lab⟩

theorem step_pull (ι : Q₀ → Q) (hι : Function.Injective ι) (lab : L₀ → L)
    (hlab : Function.Injective lab) (b : Bool) (l : L₀) (op : Op Q₀) (f : PF) (w : Bool)
    (s : PSt Q L) :
    (⟨(step b (lab l) (op.map ι hι) f w s).v ∘ ι, (step b (lab l) (op.map ι hι) f w s).r ∘ lab⟩ :
      PSt Q₀ L₀) = step b l op f w ⟨s.v ∘ ι, s.r ∘ lab⟩ := by
  have h1 := step_map ι hι b (lab l) op f w s
  have h2 := step_relab lab hlab b l op f w (s.comap ι)
  rw [← h1] at h2
  exact h2

theorem exec_pull (ι : Q₀ → Q) (hι : Function.Injective ι) (lab : L₀ → L)
    (hlab : Function.Injective lab) (l : L₀) (op : Op Q₀) (s : St Q L K) :
    (exec mk β F ω s (.loc (lab l) (op.map ι hι))).pull ι lab =
      exec (fun l => mk (lab l)) (β ∘ lab) (F ∘ lab) (ω ∘ lab) (s.pull ι lab) (.loc l op) := by
  have e1 := step_pull ι hι lab hlab (β (lab l)) l op (F (lab l)).1 (ω (lab l)) ⟨s.x, s.r⟩
  have e2 := step_pull ι hι lab hlab (!β (lab l)) l op (F (lab l)).2 (ω (lab l))
    ⟨s.z, (step (β (lab l)) (lab l) (op.map ι hι) (F (lab l)).1 (ω (lab l)) ⟨s.x, s.r⟩).r⟩
  have hk : ∀ v : Q → Bool, kill (op.map ι hι) v ∘ ι = kill op (v ∘ ι) := by
    intro v
    cases op <;> simp [kill, Op.map, Function.update_comp_eq_of_injective _ hι]
  simp only [exec, St.pull, Function.comp_apply]
  rw [← e1]
  simp only at e2 ⊢
  rw [← e2]
  ext u
  · exact congrFun (hk _) u
  · exact congrFun (hk _) u
  · rfl
  · cases op <;> simp [after, Op.map, Function.update_apply, hι.eq_iff]
  · cases op <;> simp [inputs, Op.map, Function.update_apply, hlab.eq_iff]
  · cases op <;> simp [inputs, Op.map, Function.update_apply, hlab.eq_iff]

/-- **Localization**: a list of locations moved along injective maps of wires and labels, seen
through these maps, is the original list. -/
theorem arun_pull (ι : Q₀ → Q) (hι : Function.Injective ι) (lab : L₀ → L)
    (hlab : Function.Injective lab) (P : List (L₀ × Op Q₀)) (s : St Q L K) :
    (arun mk β F ω (P.map fun x => .loc (lab x.1) (x.2.map ι hι)) s).pull ι lab =
      arun (fun l => mk (lab l)) (β ∘ lab) (F ∘ lab) (ω ∘ lab) (locs P) (s.pull ι lab) := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, arun_cons, ih, exec_pull ι hι lab hlab]

omit [DecidableEq Q₀] [DecidableEq L₀] in
/-- The moved program leaves the wires outside the image alone. -/
theorem arun_map_w_of_notMem (ι : Q₀ → Q) (hι : Function.Injective ι) (lab : L₀ → L)
    (P : List (L₀ × Op Q₀)) {u : Q} (hu : ∀ v, u ≠ ι v) (s : St Q L K) :
    (arun mk β F ω (P.map fun x => .loc (lab x.1) (x.2.map ι hι)) s).w u = s.w u := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [List.map_cons, arun_cons, ih, exec_loc_w_of_notMem]
    obtain ⟨l, op⟩ := x
    cases op <;> simp [Op.map, Op.supp, hu]

end Embed

end Defs

/-! ### Transversal steps on blocks of seven wires -/

section Transversal

variable {B L K : Type} [DecidableEq B] [DecidableEq L] {mk : L → Bool → K} {β : L → Bool}
  {F : L → Fault} {ω : L → Bool}

/-- **A transversal list of locations** acts on every position separately. -/
theorem arun_pos (lab : Fin 7 → L) (hlab : Function.Injective lab) (f : Fin 7 → Op (B × Fin 7))
    (hsupp : ∀ i, ∀ u ∈ (f i).supp, u.2 = i) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ s : St (B × Fin 7) L K,
      (∀ u, (arun mk β F ω (is.map fun i => .loc (lab i) (f i)) s).w u =
        if u.2 ∈ is then (exec mk β F ω s (.loc (lab u.2) (f u.2))).w u else s.w u) ∧
      ∀ i ∈ is, (arun mk β F ω (is.map fun i => .loc (lab i) (f i)) s).o (lab i) =
        (exec mk β F ω s (.loc (lab i) (f i))).o (lab i)
  | [], _, s => ⟨fun _ => by simp, fun _ h => by simp at h⟩
  | i :: is, hnd, s => by
    rw [List.nodup_cons] at hnd
    set s₁ := exec mk β F ω s (.loc (lab i) (f i)) with hs₁
    obtain ⟨ih1, ih2⟩ := arun_pos lab hlab f hsupp is hnd.2 s₁
    have hoff : ∀ u, u.2 ≠ i → s₁.w u = s.w u := fun u hu =>
      exec_loc_w_of_notMem fun h => hu (hsupp i u h)
    have hw : ∀ j ∈ is, ∀ u ∈ (f j).supp, s₁.w u = s.w u := fun j hj u hu =>
      hoff u (by rw [hsupp j u hu]; rintro rfl; exact hnd.1 hj)
    have hl : ∀ j ∈ is, s₁.o (lab j) = s.o (lab j) := fun j hj =>
      exec_loc_o_of_ne fun h => hnd.1 (hlab h ▸ hj)
    refine ⟨fun u => ?_, fun j hj => ?_⟩
    · rw [List.map_cons, arun_cons, ih1 u]
      by_cases h1 : u.2 ∈ is
      · rw [ite_eq_left h1, ite_eq_left (List.mem_cons_of_mem _ h1)]
        by_cases h2 : u ∈ (f u.2).supp
        · exact exec_loc_w_congr (hw _ h1) h2
        · rw [exec_loc_w_of_notMem h2, exec_loc_w_of_notMem h2]
          exact hoff u (by rintro h; exact hnd.1 (h ▸ h1))
      · rw [ite_eq_right h1]
        by_cases h2 : u.2 = i
        · rw [ite_eq_left (by simp [h2]), h2]
        · rw [ite_eq_right (by simp [h2, h1]), hoff u h2]
    · rw [List.map_cons, arun_cons]
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [arun_o_of_notMem]
        rw [labels_map_loc]
        intro this
        obtain ⟨k, hk, he⟩ := List.mem_map.mp this
        exact hnd.1 (hlab he ▸ hk)
      · rw [ih2 j hj]
        exact exec_loc_o_congr (hw j hj) (hl j hj)

/-- The program of a transversal location. -/
abbrev tloc (lab : Fin 7 → L) (f : Fin 7 → Op (B × Fin 7)) : List (AStep (B × Fin 7) L) :=
  (List.finRange 7).map fun i => .loc (lab i) (f i)

theorem arun_tloc (lab : Fin 7 → L) (hlab : Function.Injective lab) (f : Fin 7 → Op (B × Fin 7))
    (hsupp : ∀ i, ∀ u ∈ (f i).supp, u.2 = i) (s : St (B × Fin 7) L K) :
    (∀ u, (arun mk β F ω (tloc lab f) s).w u =
      (exec mk β F ω s (.loc (lab u.2) (f u.2))).w u) ∧
    ∀ i, (arun mk β F ω (tloc lab f) s).o (lab i) =
      (exec mk β F ω s (.loc (lab i) (f i))).o (lab i) := by
  obtain ⟨h1, h2⟩ := arun_pos (mk := mk) (β := β) (F := F) (ω := ω) lab hlab f hsupp
    (List.finRange 7) (List.nodup_finRange 7) s
  exact ⟨fun u => by rw [h1 u, ite_eq_left (List.mem_finRange _)],
    fun i => h2 i (List.mem_finRange i)⟩

/-- **A transversal relabelling** exchanges two blocks. -/
theorem arun_tsel (b : B) (c : (L → Bool) → B) (s : St (B × Fin 7) L K) :
    let s' := arun mk β F ω ((List.finRange 7).map fun i => .sel (b, i) fun r => (c r, i)) s
    (∀ u i, s'.w (u, i) = s.w (Equiv.swap b (c s.r) u, i)) ∧ s'.r = s.r ∧ s'.ctx = s.ctx := by
  have key : ∀ is : List (Fin 7), is.Nodup → ∀ s : St (B × Fin 7) L K,
      let s' := arun mk β F ω (is.map fun i => .sel (b, i) fun r => (c r, i)) s
      (∀ u i, s'.w (u, i) = if i ∈ is then s.w (Equiv.swap b (c s.r) u, i) else s.w (u, i)) ∧
        s'.r = s.r ∧ s'.ctx = s.ctx := by
    intro is
    induction is with
    | nil => exact fun _ s => ⟨fun _ _ => by simp, rfl, rfl⟩
    | cons j is ih =>
      intro hnd s
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2, h3⟩ := ih hnd.2 (exec mk β F ω s (.sel (b, j) fun r => (c r, j)))
      refine ⟨fun u i => ?_, h2, h3⟩
      have hsw : ∀ v : B, (exec mk β F ω s (.sel (b, j) fun r => (c r, j))).w (v, i) =
          if i = j then s.w (Equiv.swap b (c s.r) v, i) else s.w (v, i) := by
        intro v
        change s.w (Equiv.swap (b, j) (c s.r, j) (v, i)) = _
        by_cases hij : i = j
        · subst hij
          simp only [Equiv.swap_apply_def, Prod.mk.injEq, and_true, ite_true]
          split_ifs <;> rfl
        · rw [Equiv.swap_apply_of_ne_of_ne (by simp [hij]) (by simp [hij]), ite_eq_right hij]
      have := h1 u i
      rw [List.map_cons, arun_cons, this]
      by_cases hi : i ∈ is
      · have hij : i ≠ j := by rintro rfl; exact hnd.1 hi
        rw [ite_eq_left hi, ite_eq_left (List.mem_cons_of_mem _ hi), hsw, ite_eq_right hij]
        rfl
      · rw [ite_eq_right hi, hsw]
        by_cases hij : i = j <;> simp [hij, hi]
  obtain ⟨h1, h2, h3⟩ := key (List.finRange 7) (List.nodup_finRange 7) s
  exact ⟨fun u i => by rw [h1 u i, ite_eq_left (List.mem_finRange i)], h2, h3⟩

/-- **A transversal correction** adds a word to a block. -/
theorem arun_tfix (b : B) (fx fz : (L → Bool) → W7) (s : St (B × Fin 7) L K) :
    let s' := arun mk β F ω
      ((List.finRange 7).map fun i => .fix (b, i) (fun r => fx r i) fun r => fz r i) s
    (∀ i, s'.x (b, i) = s.x (b, i) + fx s.r i) ∧ (∀ i, s'.z (b, i) = s.z (b, i) + fz s.r i) ∧
      (∀ u i, u ≠ b → s'.w (u, i) = s.w (u, i)) ∧ s'.r = s.r ∧ s'.last = s.last ∧
        s'.ctx = s.ctx := by
  have key : ∀ is : List (Fin 7), is.Nodup → ∀ s : St (B × Fin 7) L K,
      let s' := arun mk β F ω
        (is.map fun i => .fix (b, i) (fun r => fx r i) fun r => fz r i) s
      (∀ i, s'.x (b, i) = s.x (b, i) + if i ∈ is then fx s.r i else 0) ∧
        (∀ i, s'.z (b, i) = s.z (b, i) + if i ∈ is then fz s.r i else 0) ∧
        (∀ u i, u ≠ b → s'.w (u, i) = s.w (u, i)) ∧ s'.r = s.r ∧ s'.last = s.last ∧
          s'.ctx = s.ctx := by
    intro is
    induction is with
    | nil => exact fun _ s => ⟨fun _ => by simp, fun _ => by simp, fun _ _ _ => rfl, rfl, rfl, rfl⟩
    | cons j is ih =>
      intro hnd s
      rw [List.nodup_cons] at hnd
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hnd.2
        (exec mk β F ω s (.fix (b, j) (fun r => fx r j) fun r => fz r j))
      refine ⟨fun i => ?_, fun i => ?_, fun u i hu => ?_, h4, h5, h6⟩
      · rw [List.map_cons, arun_cons, h1 i]
        by_cases hij : i = j
        · subst hij; simp [exec, hnd.1]
        · simp [exec, hij]
      · rw [List.map_cons, arun_cons, h2 i]
        by_cases hij : i = j
        · subst hij; simp [exec, hnd.1]
        · simp [exec, hij]
      · rw [List.map_cons, arun_cons, h3 u i hu]
        simp [exec, St.w, hu]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key (List.finRange 7) (List.nodup_finRange 7) s
  exact ⟨fun i => by rw [h1 i, ite_eq_left (List.mem_finRange i)],
    fun i => by rw [h2 i, ite_eq_left (List.mem_finRange i)], h3, h4, h5, h6⟩

end Transversal

end AGP
