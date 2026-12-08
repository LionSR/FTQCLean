/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDetectorGeometry
import FTQCLean.Codes.Quantum.ToricMatching

/-!
# The integer cover of the Z-error detector circuit

Sparse lists count multiplicity modulo two. Placing their entries on a torus
therefore respects any collisions under the quotient, including parallel data
wires at size two. A sparse step is the Z part of the actual CNOT matching.
-/

namespace Toric.Extraction.DetectorCover

open Direction

abbrev Point := ℤ × ℤ

inductive Kind | star | face | horizontal | vertical
  deriving DecidableEq, Repr

abbrev LiftWire := Kind × Point

/-- Counting list entries after placement, in characteristic two. -/
def parity {α β : Type*} [DecidableEq β] (place : α → β) : List α → β → F2
  | [] => 0
  | a :: as => Pi.single (place a) 1 + parity place as

@[simp] theorem parity_nil {α β : Type*} [DecidableEq β] (p : α → β) :
    parity p [] = 0 := rfl

@[simp] theorem parity_cons {α β : Type*} [DecidableEq β] (p : α → β) (a : α) (as : List α) :
    parity p (a :: as) = Pi.single (p a) 1 + parity p as := rfl

@[simp] theorem parity_append {α β : Type*} [DecidableEq β] (p : α → β) (xs ys : List α) :
    parity p (xs ++ ys) = parity p xs + parity p ys := by
  induction xs <;> simp [*, add_assoc]

/-- Cancel duplicate entries before taking a possibly noninjective quotient. -/
def cancel {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as =>
    let rest := cancel as
    if a ∈ rest then rest.erase a else a :: rest

theorem parity_cancel {α β : Type*} [DecidableEq α] [DecidableEq β] (p : α → β) (xs : List α) :
    parity p (cancel xs) = parity p xs := by
  have erase (a : α) (ys : List α) (h : a ∈ ys) :
      parity p (ys.erase a) = Pi.single (p a) 1 + parity p ys := by
    induction ys with
    | nil => simp at h
    | cons b bs ih =>
      by_cases e : b = a
      · subst b
        simp [← add_assoc, F2.vec_add_self]
      · have ha : a ∈ bs := (List.mem_cons.mp h).resolve_left (Ne.symm e)
        rw [List.erase_cons_tail (by simpa using e : ¬(b == a)), parity_cons, parity_cons, ih ha,
          add_left_comm]
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [cancel, parity_cons]
    split
    · rename_i h
      rw [erase _ _ h, ih]
    · simp [ih]

variable {L : ℕ}

private def shift (i : Fin L) (n : ℤ) : Fin L := ((finRotate L) ^ n) i

private theorem shift_up (i : Fin L) (n : ℤ) :
    shift i (n+1) = finRotate L (shift i n) := by
  rw [shift, add_comm, zpow_add, zpow_one]
  rfl

private theorem shift_down (i : Fin L) (n : ℤ) :
    shift i (n-1) = (finRotate L).symm (shift i n) := by
  apply (finRotate L).injective
  rw [Equiv.apply_symm_apply, ← shift_up]
  simp

def site (o : Site L) (p : Point) : Site L := (shift o.1 p.1, shift o.2 p.2)

@[simp] theorem site_origin (o : Site L) : site o (0,0) = o := by simp [site, shift]

/-- With the offset fixed, translating a physical anchor is injective on every torus. -/
theorem site_injective (p : Point) : Function.Injective (fun o : Site L => site o p) := by
  intro a b h
  exact Prod.ext (((finRotate L) ^ p.1).injective (congrArg Prod.fst h))
    (((finRotate L) ^ p.2).injective (congrArg Prod.snd h))

def wire (o : Site L) : LiftWire → Wire L
  | (.star,p) => .inl (.inl (site o p))
  | (.face,p) => .inl (.inr (site o p))
  | (.horizontal,p) => .inr (.inl (site o p))
  | (.vertical,p) => .inr (.inr (site o p))

/-- Physical data output of each star or face CNOT on the cover, in HGP coordinates. -/
def dataLeg (d : Direction) (face : Bool) (p : Point) : LiftWire :=
  match d, face with
  | east, false => (.horizontal, p.1+1,p.2)
  | east, true => (.vertical,p)
  | north, false => (.vertical,p)
  | north, true => (.horizontal,p.1,p.2+1)
  | south, false => (.vertical,p.1,p.2-1)
  | south, true => (.horizontal,p)
  | west, false => (.horizontal,p)
  | west, true => (.vertical,p.1-1,p.2)

def anc (b : Bool) (p : Site L) : Anc L := if b then .inr p else .inl p

theorem wire_leg (o : Site L) (d : Direction) (b : Bool) (p : Point) :
    wire o (dataLeg d b p) = .inr (partner d (anc b (site o p))) := by
  rcases p with ⟨i,j⟩
  cases d <;> cases b <;>
    simp [dataLeg, wire, site, anc, partner, shift_up, shift_down, -finRotate_apply,
    -finRotate_symm_apply] <;> rfl

/-- Propagation of one Z pulse. Face-ancilla Z spreads to data; data Z spreads
to a star ancilla only in a matching that uses that star. -/
def step (d : Direction) (w : LiftWire) : List LiftWire :=
  let p := w.2
  w :: (match w.1, d with
    | .face, _ => [dataLeg d true p]
    | .horizontal, east => [(.star,p.1-1,p.2)]
    | .horizontal, west | .vertical, north => [(.star,p)]
    | .vertical, south => [(.star,p.1,p.2+1)]
    | _, _ => [])

private theorem act_anc (d : Direction) (a : Anc L) :
    act .z d (Pi.single (.inl a) 1) = Pi.single (.inl a) 1 +
      (if Sector.z.spreads a then Pi.single (.inr (partner d a)) 1 else 0) := by
  funext w
  rcases w with b | e
  · cases a <;> cases b <;> simp [act, Sector.spreads, Pi.single_apply]
  · by_cases h : (partner d).symm e = a
    · obtain rfl := (partner d).symm_apply_eq.mp h
      cases a <;> simp [act, Sector.spreads, Pi.single_apply]
    · have hh : e ≠ partner d a := fun k => h ((partner d).symm_apply_eq.mpr k)
      cases a <;> simp [act, Sector.spreads, Pi.single_apply, h, hh]

private theorem act_edge (d : Direction) (a : Anc L) :
    act .z d (Pi.single (.inr (partner d a)) 1) = Pi.single (.inr (partner d a)) 1 +
      (if Sector.z.spreads a then 0 else Pi.single (.inl a) 1) := by
  funext w
  rcases w with b | e
  · by_cases h : b = a
    · subst b
      cases a <;> simp [act, Sector.spreads, Pi.single_apply]
    · cases a <;> simp [act, Sector.spreads, Pi.single_apply, h]
  · cases a <;> simp [act, Sector.spreads, Pi.single_apply]

theorem step_correct (o : Site L) (d : Direction) (w : LiftWire) :
    parity (wire o) (step d w) = act .z d (Pi.single (wire o w) 1) := by
  obtain ⟨k,i,j⟩ := w
  cases k with
  | star => simp [step, wire, act_anc, Sector.spreads]
  | face =>
    simp only [step, parity_cons, parity_nil, add_zero, wire_leg]
    exact (act_anc d (.inr (site o (i,j)))).symm
  | horizontal | vertical =>
    have h (e : Edge L) := act_edge d ((partner d).symm e)
    simp only [Equiv.apply_symm_apply] at h
    cases d <;> simp [step, wire, h, partner, site, shift_down, shift_up, Sector.spreads,
      -finRotate_apply, -finRotate_symm_apply]
    all_goals rfl

theorem flatStep_correct (o : Site L) (d : Direction) (ws : List LiftWire) :
    parity (wire o) (ws.flatMap (step d)) = act .z d (parity (wire o) ws) := by
  induction ws with
  | nil =>
    funext w
    rcases w with a | e <;> simp [act]
  | cons w ws ih => simp [step_correct, ih, act_add]

/-- Current readout flips are just the pulses on star ancillas. -/
def starRead : LiftWire → List Point
  | (.star,p) => [p]
  | _ => []

theorem starRead_correct (o : Site L) (ws : List LiftWire) :
    parity (site o) (ws.flatMap starRead) = stars (parity (wire o) ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨k,p⟩ := w
    funext u
    cases k <;> simp [starRead, wire, ih, stars, Pi.single_apply]

/-- Endpoints of a data error in the perfect spatial check. -/
def ends : LiftWire → List Point
  | (.horizontal,(i,j)) => [(i-1,j),(i,j)]
  | (.vertical,(i,j)) => [(i,j),(i,j+1)]
  | _ => []

theorem ends_correct (o : Site L) (ws : List LiftWire) :
    parity (site o) (ws.flatMap ends) = boundary (data (parity (wire o) ws)) := by
  have hs (w : LiftWire) :
      parity (site o) (ends w) = boundary (data (Pi.single (wire o w) 1)) := by
    obtain ⟨k,i,j⟩ := w
    have ha (a : Anc L) : data (Pi.single (.inl a) 1) = 0 := by
      funext e
      simp [data]
    have he (q : Edge L) : data (Pi.single (.inr q) 1) = Pi.single q 1 := by
      funext e
      simp [data, Pi.single_apply]
    cases k <;> simp [ends, wire, ha, he, boundary_single_edge, pairSyndrome, edgeEnds,
      site, shift_up, shift_down]
  induction ws with
  | nil => exact (boundary.map_zero).symm
  | cons w ws ih =>
    simp only [List.flatMap_cons, parity_append, parity_cons, ih, hs]
    exact (boundary.map_add _ _).symm

end Toric.Extraction.DetectorCover
