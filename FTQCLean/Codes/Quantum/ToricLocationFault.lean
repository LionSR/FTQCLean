/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricPropagation

/-!
# Single physical faults and toric hooks

There are no idle wires in a CNOT matching. Preparation and destructive measurement
each have one simultaneous idle per data wire. A separately counted final data idle
can be appended before a perfect terminal measurement. All Pauli insertions act on
location outputs. A fault on a measured classical bit toggles only that bit.
-/

open Matrix Finset
open Toric.Extraction.Direction

namespace Toric.Extraction

variable {L : ℕ}

def Sector.component {ι : Type} : Sector → Pauli ι → (ι → F2)
  | .x, P => P.x
  | .z, P => P.z

/-- Only the spreading species of ancilla contributes data hooks. -/
def hot (s : Sector) (u : Bits L) (a : Anc L) : F2 :=
  if s.spreads a then u (.inl a) else 0

/-- Incoming data cannot create a new spreading ancilla, even on subsequent checks. -/
theorem hot_act (s : Sector) (d : Direction) (u : Bits L) : hot s (act s d u) = hot s u := by
  funext a
  simp only [hot, act, Sum.elim_inl]
  split <;> simp_all

private theorem data_act (s : Sector) (d : Direction) (u : Bits L) :
    data (act s d u) = data u + hot s u ∘ (partner d).symm := by
  funext e
  simp only [act, data, hot, Sum.elim_inr, Pi.add_apply, Function.comp_apply]
  split <;> simp

/-- Error restricted to one prepared ancilla, together with an optional data error
on its current interaction partner. -/
private def seed (a : Anc L) (e : Edge L) (c q : F2) : Bits L :=
  Sum.elim (Pi.single a c) (Pi.single e q)

private def pulse (a : Anc L) (d : Direction) (c : F2) : Edge L → F2 :=
  Pi.single (partner d a) c

private theorem project_hot (s : Sector) (a : Anc L) (e : Edge L) (c q : F2) :
    hot s (seed a e c q) = Pi.single a (if s.spreads a then c else 0) := by
  funext b
  by_cases h : b = a <;> simp [hot, seed, h]

private theorem move_single (d : Direction) (a : Anc L) (c : F2) :
    Pi.single a c ∘ (partner d).symm = pulse a d c := by
  funext e
  change (Pi.single a c : Anc L → F2) ((partner d).symm e) =
    (Pi.single (partner d a) c : Edge L → F2) e
  simp [Pi.single_apply, Equiv.symm_apply_eq]

private def tailPauli (ds : List Direction) (P : Pauli (Wire L)) :=
  ds.foldl (fun F d => propagate d F) P

private theorem tail_formula (ds : List Direction) (s : Sector) (P : Pauli (Wire L)) :
    data (s.component (tailPauli ds P)) =
      data (s.component P) + (ds.map (fun d => hot s (s.component P) ∘ (partner d).symm)).sum := by
  induction ds generalizing P with
  | nil => simp [tailPauli]
  | cons d ds ih =>
    have hc : s.component (propagate d P) = act s d (s.component P) := by cases s <;> rfl
    change data (s.component (tailPauli ds (propagate d P))) = _
    rw [ih, hc, data_act, hot_act]
    simp [add_assoc]

private theorem tails_seed (ds : List Direction) (s : Sector) (P : Pauli (Wire L))
    (a : Anc L) (e : Edge L) (c q : F2) (h : s.component P = seed a e c q) :
    data (s.component (tailPauli ds P)) = Pi.single e q +
      (ds.map (fun d => pulse a d (if s.spreads a then c else 0))).sum := by
  simp only [tail_formula, h, project_hot, move_single]
  rfl

private def sitePauli {ι : Type} [DecidableEq ι] (i : ι) (Q : Pauli Unit) : Pauli ι :=
  ⟨Pi.single i (Q.x ()), Pi.single i (Q.z ()), Q.phase⟩

private def cellPauli (d : Direction) (a : Anc L) (Q : Pauli Bool) : Pauli (Wire L) :=
  ⟨seed a (partner d a) (Q.x false) (Q.x true),
   seed a (partner d a) (Q.z false) (Q.z true), Q.phase⟩

/-- All locations of one round. In a two-qubit Pauli, `false` is the ancilla and
`true` is the data. Both are outputs of the specified CNOT. -/
inductive Fault (L : ℕ)
  | prep (w : Wire L) (Q : Pauli Unit)
  | cnot (d : Direction) (a : Anc L) (Q : Pauli Bool)
  | read (a : Anc L) (b : F2)
  | readIdle (e : Edge L) (Q : Pauli Unit)
  | finalIdle (e : Edge L) (Q : Pauli Unit)

def quiet (L : ℕ) : Insertions L := ⟨1, fun _ => 1, 0, 1⟩

/-- The concrete after-location Pauli or classical bit flip for a single fault. -/
def Fault.insert : Fault L → Insertions L
  | .prep w Q => { quiet L with prepared := sitePauli w Q }
  | .cnot d a Q => { quiet L with afterCnot := fun j => if j = d then cellPauli d a Q else 1 }
  | .read a b => { quiet L with readError := Pi.single a b }
  | .readIdle e Q | .finalIdle e Q => { quiet L with outputIdle := sitePauli e Q }

private theorem propagate_one (d : Direction) : propagate d (1 : Pauli (Wire L)) = 1 := by
  have h (s : Sector) : act s d (0 : Bits L) = 0 := by
    funext w
    rcases w with a | e <;> simp [act]
  exact GenPauli.ext_iff.mpr ⟨h _, h _, rfl⟩

/-- Remaining CNOT matchings after an insertion on the specified gate outputs. -/
def later : Direction → List Direction
  | .east => [.north, .south, .west]
  | .north => [.south, .west]
  | .south => [.west]
  | .west => []

private theorem cnot_frame (d : Direction) (a : Anc L) (Q : Pauli Bool) :
    (Fault.cnot d a Q).insert.finalFrame = tailPauli (later d) (cellPauli d a Q) := by
  cases d <;> simp [Insertions.finalFrame, frameAfter, Fault.insert, quiet, schedule,
    tailPauli, later, propagate_one]

/-- The data part of an arbitrary two-qubit Pauli insertion consists of its current
data component and the spreading ancilla component on exactly the remaining legs. -/
theorem cnot_output (s : Sector) (d : Direction) (a : Anc L) (Q : Pauli Bool) :
    s.component (Fault.cnot d a Q).insert.output =
      pulse a d (s.component Q true) + ((later d).map fun j =>
        pulse a j (if s.spreads a then s.component Q false else 0)).sum := by
  change s.component (1 * dataPauli _) = _
  rw [one_mul, cnot_frame]
  exact (by cases s <;> rfl :
    s.component (dataPauli (tailPauli (later d) (cellPauli d a Q))) =
    data (s.component (tailPauli (later d) (cellPauli d a Q)))).trans
      (tails_seed _ s _ a _ _ _ (by cases s <;> rfl))

/-- Four legs of the actual physical generator attached to an ancilla. -/
def legs (a : Anc L) : Edge L → F2 :=
  pulse a .east 1 + pulse a .north 1 + pulse a .south 1 + pulse a .west 1

private theorem delta_flip (e q : Edge L) :
    (Pi.single q 1 : Edge L → F2) e = (Pi.single e 1 : Edge L → F2) q := by
  simp [Pi.single_apply, eq_comm]

theorem legs_star (hL : 2 ≤ L) (v : Site L) :
    legs (.inl v) = (hgpHX (ringRepCheck L hL) (ringRepCheck L hL)).row v := by
  funext q
  have h := congrFun (checks_mulVec_eq_boundary hL (Pi.single q 1)) v
  rw [Matrix.mulVec_single_one] at h
  let D : Edge L → F2 := Pi.single q 1
  change _ = D (partner .west (.inl v)) + D (partner .east (.inl v)) +
    (D (partner .north (.inl v)) + D (partner .south (.inl v))) at h
  change _ = (hgpHX _ _) v q
  refine Eq.trans ?_ h.symm
  simp only [legs, pulse, Pi.add_apply, D, ← delta_flip]
  abel

theorem legs_face (hL : 2 ≤ L) (u : Site L) :
    legs (.inr u) = (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL)).row u := by
  funext q
  have h := congrFun (zChecks_mulVec_eq_plaquetteBoundary hL (Pi.single q 1)) u
  rw [Matrix.mulVec_single_one] at h
  let D : Edge L → F2 := Pi.single q 1
  change _ = D (partner .south (.inr u)) + D (partner .north (.inr u)) +
    (D (partner .east (.inr u)) + D (partner .west (.inr u))) at h
  change _ = (hgpHZ _ _) u q
  refine Eq.trans ?_ h.symm
  simp only [legs, pulse, Pi.add_apply, D, ← delta_flip]
  abel

def Sector.stabilizers (s : Sector) (hL : 2 ≤ L) : Submodule F2 (Edge L → F2) :=
  match s with
  | .x => (toricCode L hL).C_X
  | .z => (toricCode L hL).C_Z

private theorem legs_mem (s : Sector) (hL : 2 ≤ L) (a : Anc L) (h : s.spreads a = true) :
    legs a ∈ s.stabilizers hL := by
  cases s <;> cases a <;> first
    | contradiction
    | rw [legs_star hL]; exact LinearCode.row_mem_ofGenerator _ _
    | rw [legs_face hL]; exact LinearCode.row_mem_ofGenerator _ _

/-- At most one labelled horizontal and one labelled vertical edge are occupied.
The coefficients may vanish and the two coordinates need not agree. -/
def OneEach (c : Edge L → F2) : Prop :=
  ∃ (i j : Site L) (b v : F2), c = Pi.single (.inl i) b + Pi.single (.inr j) v

private theorem ne_pair (a : Anc L) (b c : F2) : OneEach (pulse a .east b + pulse a .north c) := by
  cases a with
  | inl v => exact ⟨_, _, b, c, rfl⟩
  | inr u => exact ⟨_, _, c, b, add_comm _ _⟩

private theorem sw_pair (a : Anc L) (b c : F2) : OneEach (pulse a .south b + pulse a .west c) := by
  cases a with
  | inl v => exact ⟨_, _, c, b, add_comm _ _⟩
  | inr u => exact ⟨_, _, b, c, rfl⟩

/-- The data component differs from a one-edge-per-direction representative by
a stabilizer of the same CSS sector. -/
def Reduced (s : Sector) (hL : 2 ≤ L) (e : Edge L → F2) : Prop :=
  ∃ k ∈ s.stabilizers hL, OneEach (e + k)

private theorem pulse_zero (a : Anc L) (d : Direction) : pulse a d 0 = 0 := Pi.single_zero _

private theorem reduce_suffix (s : Sector) (hL : 2 ≤ L) (a : Anc L) (d : Direction) (c q : F2)
    (hc : c ≠ 0 → legs a ∈ s.stabilizers hL) :
    Reduced s hL (pulse a d q + ((later d).map (fun j => pulse a j c)).sum) := by
  have n (b u : F2) := ne_pair a b u
  have w (b u : F2) := sw_pair a b u
  have hz := (s.stabilizers hL).zero_mem
  have twice (t : Edge L → F2) : (2 : ℤ) • t = 0 := by
    simpa only [two_zsmul] using F2.vec_add_self t
  have three : pulse a north 1 + (pulse a south 1 + pulse a west 1) + legs a =
      pulse a east 1 := by unfold legs; abel_nf; simp only [twice, zero_add]
  have four : pulse a east 1 + (pulse a north 1 + (pulse a south 1 + pulse a west 1)) +
      legs a = 0 := by unfold legs; abel_nf; simp only [twice, zero_add]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one q with rfl | rfl <;> cases d <;>
    simp only [later, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      pulse_zero, zero_add, add_zero]
  all_goals first
    | refine ⟨0, hz, ?_⟩; rw [add_zero]; first
        | simpa only [pulse_zero, add_zero, zero_add] using n 0 0
        | simpa only [pulse_zero, add_zero, zero_add] using n 1 0
        | simpa only [pulse_zero, add_zero, zero_add] using n 0 1
        | simpa only [pulse_zero, add_zero, zero_add] using w 1 0
        | simpa only [pulse_zero, add_zero, zero_add] using w 0 1
        | exact w 1 1
    | refine ⟨legs a, hc one_ne_zero, ?_⟩
      first
        | rw [three]; simpa only [pulse_zero, add_zero] using n 1 0
        | rw [four]; simpa only [pulse_zero, add_zero] using n 0 0

/-- The reduced bound includes the data leg hit by the same faulty CNOT. -/
theorem reduced_cnot (s : Sector) (hL : 2 ≤ L) (d : Direction) (a : Anc L) (Q : Pauli Bool) :
    Reduced s hL (s.component (Fault.cnot d a Q).insert.output) := by
  rw [cnot_output]
  apply reduce_suffix
  intro h
  by_cases hs : s.spreads a
  · exact legs_mem _ hL _ hs
  · simp [hs] at h

theorem component_data (s : Sector) (P : Pauli (Wire L)) :
    s.component (dataPauli P) = data (s.component P) := by cases s <;> rfl

private theorem component_site {ι : Type} [DecidableEq ι] (s : Sector) (i : ι) (Q : Pauli Unit) :
    s.component (sitePauli i Q) = Pi.single i (s.component Q ()) := by cases s <;> rfl

private theorem prep_frame (w : Wire L) (Q : Pauli Unit) :
    (Fault.prep w Q).insert.finalFrame = tailPauli schedule (sitePauli w Q) := by
  simp [Insertions.finalFrame, frameAfter, Fault.insert, quiet, schedule, tailPauli]

theorem quiet_frame : (quiet L).finalFrame = 1 := by
  simp [Insertions.finalFrame, frameAfter, quiet, schedule, propagate_one]

theorem quiet_output : (quiet L).output = 1 := by
  change 1 * dataPauli (quiet L).finalFrame = 1
  rw [quiet_frame, one_mul]
  rfl

theorem quiet_flip : (quiet L).flip = 0 := by
  change 0 + readFlip (quiet L).finalFrame = 0
  rw [quiet_frame, zero_add]
  funext a; cases a <;> rfl

private theorem tail_component (s : Sector) (ds : List Direction) (P : Pauli (Wire L)) :
    s.component (tailPauli ds P) = ds.foldl (fun u d => act s d u) (s.component P) := by
  induction ds generalizing P with
  | nil => rfl
  | cons d ds ih =>
    change s.component (tailPauli ds (propagate d P)) = _
    rw [ih]
    cases s <;> rfl

theorem prep_frame_component (s : Sector) (w : Wire L) (Q : Pauli Unit) :
    s.component (Fault.prep w Q).insert.finalFrame =
      schedule.foldl (fun u d => act s d u) (Pi.single w (s.component Q ())) := by
  rw [prep_frame, tail_component, component_site]

theorem cnot_frame_component (s : Sector) (d : Direction) (a : Anc L) (Q : Pauli Bool) :
    s.component (Fault.cnot d a Q).insert.finalFrame =
      (later d).foldl (fun u j => act s j u)
        (Pi.single (.inl a) (s.component Q false) +
          Pi.single (.inr (partner d a)) (s.component Q true)) := by
  rw [cnot_frame, tail_component]
  congr 1
  funext w
  rcases w with b | e <;> cases s <;>
    simp [cellPauli, seed, Sector.component, Pi.single_apply]

private theorem oneEach_zero (hL : 2 ≤ L) : OneEach (0 : Edge L → F2) := by
  have : NeZero L := ⟨by omega⟩
  exact ⟨(0,0), (0,0), 0, 0, by simp⟩

theorem oneEach_single (e : Edge L) (b : F2) : OneEach (Pi.single e b) := by
  cases e with
  | inl i => exact ⟨i, i, b, 0, by simp⟩
  | inr j => exact ⟨j, j, 0, b, by simp⟩

private theorem reduced_of_oneEach (s : Sector) (hL : 2 ≤ L) {e : Edge L → F2} (h : OneEach e) :
    Reduced s hL e := ⟨0, (s.stabilizers hL).zero_mem, by simpa using h⟩

private theorem prep_data (s : Sector) (e : Edge L) (Q : Pauli Unit) :
    s.component (Fault.prep (.inr e) Q).insert.output = Pi.single e (s.component Q ()) := by
  change s.component (1 * dataPauli _) = _
  rw [one_mul, component_data, prep_frame, tail_formula, component_site]
  have hot0 : hot s (Pi.single (.inr e) (s.component Q ())) = 0 := by
    funext a; simp [hot]
  rw [hot0]
  simp only [schedule, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  funext i
  simp [data, Pi.single_apply]

private theorem prep_anc (s : Sector) (a : Anc L) (Q : Pauli Unit) :
    s.component (Fault.prep (.inl a) Q).insert.output =
      if s.spreads a && s.component Q () != 0 then legs a else 0 := by
  change s.component (1 * dataPauli _) = _
  rw [one_mul, component_data, prep_frame]
  have hs : s.component (sitePauli (.inl a) Q) = seed a (partner .east a) (s.component Q ()) 0 := by
    rw [component_site]
    funext w
    rcases w with v | e <;> simp [seed, Pi.single_apply]
  rw [tails_seed _ _ _ _ _ _ _ hs]
  rcases F2.eq_zero_or_eq_one (s.component Q ()) with hc | hc <;>
    cases s.spreads a <;>
    simp [hc, schedule, pulse_zero, legs, add_assoc]

/-- Every allowed physical location contributes at most one horizontal and one vertical
data edge per Pauli sector after multiplying by a same-sector stabilizer. -/
theorem Fault.reduced (F : Fault L) (hL : 2 ≤ L) (s : Sector) :
    Reduced s hL (s.component F.insert.output) := by
  cases F with
  | cnot d a Q => exact reduced_cnot s hL d a Q
  | prep w Q =>
    cases w with
    | inl a =>
      rw [prep_anc]
      split
      next h =>
        have hs := (Bool.and_eq_true_iff.mp h).1
        exact ⟨legs a, legs_mem s hL a hs, by rw [F2.vec_add_self]; exact oneEach_zero hL⟩
      next => exact reduced_of_oneEach s hL (oneEach_zero hL)
    | inr e => rw [prep_data]; exact reduced_of_oneEach s hL (oneEach_single _ _)
  | read a b =>
    change Reduced s hL (s.component (1 * dataPauli (quiet L).finalFrame))
    rw [quiet_frame, one_mul]
    apply reduced_of_oneEach s hL
    exact (by cases s <;> exact oneEach_zero hL)
  | readIdle e Q | finalIdle e Q =>
    change Reduced s hL (s.component (sitePauli e Q * dataPauli (quiet L).finalFrame))
    rw [quiet_frame, show dataPauli (1 : Pauli (Wire L)) = 1 from rfl, mul_one, component_site]
    exact reduced_of_oneEach s hL (oneEach_single _ _)

/-- A hardware location independent of which Pauli struck it. -/
inductive Slot (L : ℕ)
  | prep (w : Wire L)
  | cnot (d : Direction) (a : Anc L)
  | read (a : Anc L)
  | readIdle (e : Edge L)
  | finalIdle (e : Edge L)
  deriving DecidableEq

def Fault.slot : Fault L → Slot L
  | .prep w _ => .prep w
  | .cnot d a _ => .cnot d a
  | .read a _ => .read a
  | .readIdle e _ => .readIdle e
  | .finalIdle e _ => .finalIdle e

/-- Superpose two lists of insertions at the same physical time slices. -/
def Insertions.combine (h k : Insertions L) : Insertions L :=
  ⟨h.prepared * k.prepared, fun d => h.afterCnot d * k.afterCnot d,
    h.readError + k.readError, h.outputIdle * k.outputIdle⟩

private theorem sitePauli_mul {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (P Q : Pauli Unit) :
    sitePauli i (P * Q) = sitePauli i P * sitePauli i Q := by
  apply GenPauli.ext_iff.mpr
  simp [sitePauli, Pi.single_add, dotProduct, Pi.single_apply]

private theorem cellPauli_mul (d : Direction) (a : Anc L) (P Q : Pauli Bool) :
    cellPauli d a (P * Q) = cellPauli d a P * cellPauli d a Q := by
  apply GenPauli.ext_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · funext w
    cases w <;> simp [cellPauli, seed, Pi.single_add]
  · funext w
    cases w <;> simp [cellPauli, seed, Pi.single_add]
  · simp [cellPauli, seed, dotProduct, Fintype.sum_sum_type,
      Pi.single_apply, add_comm]

/-- At one hardware slot the product of two arbitrary insertion labels is a
single allowed label. This includes different nonidentity two-output Paulis
and retains the phase of their ordered product. -/
theorem Fault.exists_product (f g : Fault L) (same : f.slot = g.slot) :
    ∃ h : Fault L, h.slot = f.slot ∧ h.insert = f.insert.combine g.insert := by
  cases f <;> cases g <;> simp_all only [slot, Slot.prep.injEq, Slot.cnot.injEq, Slot.read.injEq,
    Slot.readIdle.injEq, Slot.finalIdle.injEq, reduceCtorEq] <;> obtain ⟨⟩ := same
  case prep.prep w P Q =>
    exact ⟨.prep w (P * Q), rfl, by simp [insert, Insertions.combine, quiet, sitePauli_mul]⟩
  case cnot.cnot =>
    subst_vars
    rename_i P d a Q
    refine ⟨.cnot d a (P * Q), rfl, ?_⟩
    simp only [insert, Insertions.combine, quiet, one_mul, add_zero, Insertions.mk.injEq,
      true_and, and_true, cellPauli_mul]
    funext j
    by_cases h : j = d <;> simp [h]
  case read.read a p q =>
    exact ⟨.read a (p+q), rfl, by simp [insert, Insertions.combine, quiet, Pi.single_add]⟩
  case readIdle.readIdle e P Q =>
    exact ⟨.readIdle e (P * Q), rfl, by simp [insert, Insertions.combine, quiet, sitePauli_mul]⟩
  case finalIdle.finalIdle e P Q =>
    exact ⟨.finalIdle e (P * Q), rfl, by simp [insert, Insertions.combine, quiet, sitePauli_mul]⟩

/-- The physical wire identifying a location in the four-layer schedule.
For a CNOT this is the ancilla; the data output is its matching partner. -/
def Slot.anchor : Slot L → Wire L
  | .prep w => w
  | .cnot _ a | .read a => .inl a
  | .readIdle e | .finalIdle e => .inr e

theorem Fault.prepared_off (f : Fault L) (s : Sector) {w : Wire L}
    (hw : w ≠ f.slot.anchor) : s.component f.insert.prepared w = 0 := by
  cases f <;> cases s <;> simp_all [slot, Slot.anchor, insert, quiet, sitePauli, Sector.component]

theorem Fault.afterCnot_off (f : Fault L) (s : Sector) (d : Direction) {w : Wire L}
    (hw : w ≠ f.slot.anchor) (hm : (Sum.elim (fun a => Sum.inr (partner d a))
      (fun e => Sum.inl ((partner d).symm e)) w : Wire L) ≠ f.slot.anchor) :
    s.component (f.insert.afterCnot d) w = 0 := by
  cases f with
  | cnot j a Q =>
    by_cases h : d = j
    · subst j
      cases w with
      | inl b =>
        have hb : b ≠ a := fun e => hw (congrArg Sum.inl e)
        cases s <;> simp [insert, cellPauli, seed, Sector.component, hb]
      | inr e =>
        have he : e ≠ partner d a := by
          rintro rfl
          exact hm (by simp [slot, Slot.anchor])
        cases s <;> simp [insert, cellPauli, seed, Sector.component, he]
    · cases s <;> simp [insert, h, Sector.component]
  | _ => cases s <;> rfl

theorem Fault.outputIdle_off (f : Fault L) (s : Sector) {e : Edge L}
    (he : Sum.inr e ≠ f.slot.anchor) : s.component f.insert.outputIdle e = 0 := by
  cases f <;> cases s <;> simp_all [slot, Slot.anchor, insert, quiet, sitePauli, Sector.component]

theorem Fault.readError_off (f : Fault L) {a : Anc L}
    (ha : Sum.inl a ≠ f.slot.anchor) : f.insert.readError a = 0 := by
  cases f <;> simp_all [slot, Slot.anchor, insert, quiet]

/-- A charged history lists each faulty hardware location at most once per round.
The additional final idle layer is available only after the last round. -/
def Admissible : List (List (Fault L)) → Prop
  | [] => True
  | fs :: rest => (fs.map Fault.slot).Nodup ∧
      (rest ≠ [] → ∀ e, Slot.finalIdle e ∉ fs.map Fault.slot) ∧ Admissible rest

theorem finalIdle_component (s : Sector) (e : Edge L) (Q : Pauli Unit) :
    s.component (Fault.finalIdle e Q).insert.output = Pi.single e (s.component Q ()) := by
  change s.component (sitePauli e Q * dataPauli (quiet L).finalFrame) = _
  rw [quiet_frame, show dataPauli (1 : Pauli (Wire L)) = 1 from rfl, mul_one, component_site]

/-- Keep the indicated binary Pauli component and drop its irrelevant phase. -/
def Sector.projectPauli {ι : Type} (s : Sector) (P : Pauli ι) : Pauli ι :=
  match s with | .x => Pauli.ofX P.x | .z => Pauli.ofZ P.z

/-- Only face measurements can be flipped in the X-only circuit; only stars
in the Z-only circuit. -/
def Sector.keepRead (s : Sector) (a : Anc L) (b : F2) : F2 :=
  match s, a with
  | .x, .inr _ | .z, .inl _ => b
  | _, _ => 0

def Insertions.project (s : Sector) (h : Insertions L) : Insertions L :=
  ⟨s.projectPauli h.prepared, fun d => s.projectPauli (h.afterCnot d),
   fun a => s.keepRead a (h.readError a), s.projectPauli h.outputIdle⟩

/-- Project both outputs of every CNOT at the same physical slot. Inert
projected labels are permitted and still cost at most the original history. -/
def Fault.project (s : Sector) : Fault L → Fault L
  | .prep w Q => .prep w (s.projectPauli Q)
  | .cnot d a Q => .cnot d a (s.projectPauli Q)
  | .read a b => .read a (s.keepRead a b)
  | .readIdle e Q => .readIdle e (s.projectPauli Q)
  | .finalIdle e Q => .finalIdle e (s.projectPauli Q)

@[simp] theorem Fault.slot_project (s : Sector) (f : Fault L) :
    (f.project s).slot = f.slot := by cases f <;> rfl

@[simp] theorem projectPauli_one {ι : Type} (s : Sector) :
    s.projectPauli (1 : Pauli ι) = 1 := by cases s <;> rfl

private theorem project_site {ι : Type} [DecidableEq ι] (s : Sector) (i : ι) (Q : Pauli Unit) :
    sitePauli i (s.projectPauli Q) = s.projectPauli (sitePauli i Q) := by
  cases s <;> apply GenPauli.ext_iff.mpr <;> simp [sitePauli, Sector.projectPauli]

private theorem project_cell (s : Sector) (d : Direction) (a : Anc L) (Q : Pauli Bool) :
    cellPauli d a (s.projectPauli Q) = s.projectPauli (cellPauli d a Q) := by
  have hz (a : Anc L) (e : Edge L) : seed a e 0 0 = 0 := by
    funext w
    cases w <;> simp [seed]
  cases s <;> apply GenPauli.ext_iff.mpr <;> simp [cellPauli, Sector.projectPauli, hz]

theorem Fault.insert_project (s : Sector) (f : Fault L) :
    (f.project s).insert = f.insert.project s := by
  have hz : (fun a : Anc L => s.keepRead a 0) = 0 := by
    funext a
    cases s <;> cases a <;> rfl
  cases f with
  | prep w Q | readIdle w Q | finalIdle w Q =>
    simp [project, insert, quiet, Insertions.project, project_site, hz]
  | cnot d a Q =>
    simp only [project, insert, Insertions.project, quiet, projectPauli_one, Pi.zero_apply, hz,
      project_cell, Insertions.mk.injEq, true_and, and_true]
    funext j
    by_cases h : j = d <;> simp [h]
  | read a b =>
    simp only [project, insert, quiet, Insertions.project, projectPauli_one, Insertions.mk.injEq,
      true_and, and_true]
    funext v
    by_cases h : v = a
    · subst v
      simp
    · cases s <;> cases v <;> simp [Pi.single_eq_of_ne h, Sector.keepRead]

end Toric.Extraction
