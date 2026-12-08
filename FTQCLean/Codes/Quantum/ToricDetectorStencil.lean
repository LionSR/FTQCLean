/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDetectorCover
import FTQCLean.Codes.Quantum.ToricCircuitDistance

/-!
# Exact two-endpoint stencil of toric circuit Z faults

Compute an individual Z-sector signature at the origin of the integer cover.
Placement at a physical site commutes with all four CNOTs, star readout and
the perfect terminal boundary. A finite kernel computation on the fault
alphabet therefore works for every torus and experiment duration.
-/

namespace Toric.Extraction.DetectorCover

open Direction

/-- Binary components of the after-location alphabet, with wire orientation
and check family retained. The two kinds of data idle have the same column. -/
inductive Shape
  | prep (w : Kind) (z : Bool)
  | cnot (d : Direction) (face ancZ dataZ : Bool)
  | read (face flip : Bool)
  | idle (vertical z : Bool)
  deriving DecidableEq, Repr

private def ak (b : Bool) : Kind := if b then .face else .star
private def ek (b : Bool) : Kind := if b then .vertical else .horizontal
private def hits {α : Type*} (on : Bool) (v : α) : List α := if on then [v] else []

private def Shape.input : Shape → List LiftWire
  | .prep k z => hits z (k,0)
  | .cnot d b c q => hits c (ak b,0) ++ hits q (dataLeg d b 0)
  | _ => []

private def Shape.layers : Shape → List Direction
  | .prep .. => schedule
  | .cnot d .. => later d
  | _ => []

private def Shape.frame (g : Shape) : List LiftWire :=
  g.layers.foldl (fun us d => us.flatMap (step d)) g.input

private def Shape.idles : Shape → List LiftWire
  | .idle b z => hits z (ek b,0)
  | _ => []

private def Shape.flips : Shape → List Point
  | .read false z => hits z 0
  | _ => []

private def Shape.early (g : Shape) := g.flips ++ g.frame.flatMap starRead
private def Shape.late (g : Shape) := (g.idles ++ g.frame).flatMap ends ++ g.early

/-- Cancel repeated detector endpoints in spacetime before periodic identification. -/
def stencil (g : Shape) : List (Bool × Point) :=
  cancel ((g.early.map (fun p => (false,p))) ++ g.late.map (fun p => (true,p)))

/-- Complete enumeration of the *local* pulse types on the infinite cover.
Both bits on the CNOT outputs are independent. -/
theorem stencil_size (g : Shape) : (stencil g).length = 0 ∨ (stencil g).length = 2 := by
  cases g with
  | prep k z => cases k <;> cases z <;> decide
  | cnot d b c q => cases d <;> cases b <;> cases c <;> cases q <;> decide
  | read b z | idle b z => cases b <;> cases z <;> decide

variable {L T : ℕ}

@[local simp] private theorem at_zero (o : Site L) : site o 0 = o := site_origin o

private def on (b : F2) : Bool := b != 0

private def locate : Wire L → Kind × Site L
  | .inl (.inl p) => (.star,p)
  | .inl (.inr p) => (.face,p)
  | .inr (.inl p) => (.horizontal,p)
  | .inr (.inr p) => (.vertical,p)

/-- Anchor and local Z pulse type of a physical fault. -/
def form : Fault L → Site L × Shape
  | .prep w Q => ((locate w).2, .prep (locate w).1 (on (Q.z ())))
  | .cnot d (.inl p) Q => (p, .cnot d false (on (Q.z false)) (on (Q.z true)))
  | .cnot d (.inr p) Q => (p, .cnot d true (on (Q.z false)) (on (Q.z true)))
  | .read (.inl p) z => (p,.read false (on z))
  | .read (.inr p) z => (p,.read true (on z))
  | .readIdle (.inl p) Q | .finalIdle (.inl p) Q => (p,.idle false (on (Q.z ())))
  | .readIdle (.inr p) Q | .finalIdle (.inr p) Q => (p,.idle true (on (Q.z ())))

private theorem parity_hits {α β : Type*} [DecidableEq β] (p : α → β) (x : α) (b : F2) :
    parity p (hits (on b) x) = Pi.single (p x) b := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [hits, on]

private theorem frame_fold (o : Site L) (ds : List Direction) (ws : List LiftWire) :
    parity (wire o) (ds.foldl (fun us d => us.flatMap (step d)) ws) =
      ds.foldl (fun u d => act .z d u) (parity (wire o) ws) := by
  induction ds generalizing ws with
  | nil => rfl
  | cons d ds ih => simp [ih, flatStep_correct]

private theorem frame_correct (f : Fault L) :
    parity (wire (form f).1) (form f).2.frame = f.insert.finalFrame.z := by
  cases f with
  | prep w Q =>
    have h := prep_frame_component .z w Q
    rcases w with (p | p) | (p | p) <;>
      simpa [Shape.frame, Shape.layers, Shape.input, form, locate, frame_fold, parity_hits,
        wire, Sector.component] using h.symm
  | cnot d a Q =>
    have h := cnot_frame_component .z d a Q
    cases a <;> simp only [Shape.frame, Shape.layers, Shape.input, form, frame_fold, parity_append,
      parity_hits, wire_leg, at_zero] <;> simpa [ak, anc, wire, Sector.component] using h.symm
  | read a b =>
    cases a <;> change 0 = (quiet L).finalFrame.z <;> rw [quiet_frame] <;> rfl
  | readIdle e Q | finalIdle e Q =>
    cases e <;> change 0 = (quiet L).finalFrame.z <;> rw [quiet_frame] <;> rfl

private theorem flips_correct (f : Fault L) :
    parity (site (form f).1) (form f).2.flips = f.insert.readError ∘ Sum.inl := by
  cases f with
  | prep w Q => rfl
  | cnot d a Q => cases a <;> rfl
  | read a b =>
    cases a <;> funext u <;>
      simp [Shape.flips, form, parity_hits, Fault.insert, Pi.single_apply, quiet]
  | readIdle e Q | finalIdle e Q => cases e <;> rfl

private theorem idles_correct (f : Fault L) :
    data (parity (wire (form f).1) (form f).2.idles) = f.insert.outputIdle.z := by
  cases f with
  | prep w Q => rfl
  | cnot d a Q => cases a <;> rfl
  | read a b => cases a <;> rfl
  | readIdle e Q | finalIdle e Q =>
    have hi : (Fault.readIdle e Q).insert.outputIdle.z = Pi.single e (Q.z ()) := rfl
    change _ = (Fault.readIdle e Q).insert.outputIdle.z
    rw [hi]
    cases e <;> funext q <;>
      simp [Shape.idles, form, parity_hits, wire, ek, data, Pi.single_apply]

private theorem early_correct (f : Fault L) :
    parity (site (form f).1) (form f).2.early = f.insert.flip ∘ Sum.inl := by
  rw [Shape.early, parity_append, flips_correct, starRead_correct, frame_correct]
  rfl

private theorem late_correct (hL : 2 ≤ L) (f : Fault L) :
    parity (site (form f).1) (form f).2.late = f.insert.nextDetector hL ∘ Sum.inl := by
  rw [Shape.late, parity_append, early_correct, ends_correct, parity_append]
  have hadd (u v : Bits L) : data (u+v) = data u + data v := rfl
  rw [hadd, idles_correct, frame_correct]
  funext u
  simp only [Function.comp_apply, Insertions.nextDetector, Pi.add_apply, syndrome_checks]
  rfl

abbrev Detector (L T : ℕ) := Fin (T + 1) × Site L

/-- Place a local endpoint at its immediate or delayed detector time. -/
def time (t : Fin T) (b : Bool) : Fin (T + 1) := if b then t.succ else t.castSucc

private theorem parity_time (o : Site L) (t : Fin T) (b : Bool) (ps : List Point)
    (k : Fin (T + 1)) (u : Site L) :
    parity (fun q : Bool × Point => (time t q.1, site o q.2)) (ps.map fun p => (b,p)) (k,u) =
      if k = time t b then parity (site o) ps u else 0 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, parity_cons, Pi.add_apply, ih]
    by_cases h : k = time t b <;> simp [Pi.single_apply, h]

/-- Z-error (star) sector of the actual physical difference detector column.
The last detector time is included. -/
def zSignature (hL : 2 ≤ L) (t : Fin T) (f : Fault L) (v : Detector L T) : F2 :=
  detectorColumn hL t f v.1 (.inl v.2)

theorem signature_eq_stencil (hL : 2 ≤ L) (t : Fin T) (f : Fault L) :
    zSignature hL t f = parity (fun q : Bool × Point => (time t q.1, site (form f).1 q.2))
      (stencil (form f).2) := by
  funext ⟨k,u⟩
  rw [stencil, parity_cancel, parity_append, Pi.add_apply, parity_time, parity_time,
    early_correct, late_correct hL]
  simp [zSignature, detectorColumn, time, Fin.ext_iff]

/-- The star column of an arbitrary Pauli label can be realized by projecting
the actual fault at the same location to its Z component. -/
theorem signature_project (hL : 2 ≤ L) (t : Fin T) (f : Fault L) :
    zSignature hL t (f.project .z) = zSignature hL t f := by
  rw [signature_eq_stencil, signature_eq_stencil]
  cases f with
  | prep w Q => rfl
  | cnot d a Q => cases a <;> rfl
  | read a b => cases a <;> rfl
  | readIdle e Q | finalIdle e Q => cases e <;> rfl

private def placeVertex (t : Fin T) (o : Site L) (q : Bool × Point) : Detector L T :=
  (time t q.1,site o q.2)

/-- Compute the two labelled detector endpoints directly from the small
integer stencil. If endpoints coincide after periodic placement they cancel. -/
def faultEndpoints (t : Fin T) (f : Fault L) : Option (Detector L T × Detector L T) :=
  match stencil (form f).2 with
  | [a,b] =>
    let u := placeVertex t (form f).1 a
    let v := placeVertex t (form f).1 b
    if u = v then none else some (u,v)
  | _ => none

/-- Specification of the executable endpoint extractor against the actual
physical difference column, including terminal detector times. -/
theorem faultEndpoints_spec (hL : 2 ≤ L) (t : Fin T) (f : Fault L) :
    match faultEndpoints t f with
    | none => zSignature hL t f = 0
    | some (u,v) => u ≠ v ∧ zSignature hL t f = Pi.single u 1 + Pi.single v 1 := by
  rw [signature_eq_stencil]
  unfold faultEndpoints
  let p := placeVertex t (form f).1
  generalize h : stencil (form f).2 = xs
  have hlen := stencil_size (form f).2
  rw [h] at hlen
  rcases xs with _ | ⟨a, _ | ⟨b, ys⟩⟩
  · rfl
  · simp at hlen
  · have he : ys = [] := by simpa using hlen
    subst ys
    change match (if p a = p b then none else some (p a,p b)) with
      | none => parity p [a,b] = 0
      | some (u,v) => u ≠ v ∧ parity p [a,b] = Pi.single u 1 + Pi.single v 1
    by_cases eq : p a = p b <;> simp [eq,F2.vec_add_self]

theorem signature_endpoints (hL : 2 ≤ L) (t : Fin T) (f : Fault L) :
    zSignature hL t f = 0 ∨ ∃ u v : Detector L T, u ≠ v ∧
      zSignature hL t f = Pi.single u 1 + Pi.single v 1 := by
  have spec := faultEndpoints_spec hL t f
  cases h : faultEndpoints t f <;> rw [h] at spec
  case none => exact Or.inl spec
  case some p => exact Or.inr ⟨p.1,p.2,spec⟩

/-- All possible detector vertices at the same anchor and layer, independently
of which of the projected output bits flipped. -/
private def Shape.ports (g : Shape) : List (Bool × Point) :=
  (match g with
  | .prep k _ => stencil (.prep k true)
  | .cnot d b _ _ => stencil (.cnot d b true false) ++ stencil (.cnot d b false true) ++
      stencil (.cnot d b true true)
  | .read b _ => stencil (.read b true)
  | .idle b _ => stencil (.idle b true)).eraseDups

private theorem ports_spec (g : Shape) :
    g.ports.length ≤ 3 ∧ ∀ q ∈ stencil g, q ∈ g.ports := by
  cases g with
  | prep k z => cases k <;> cases z <;> decide
  | cnot d b c q => cases d <;> cases b <;> cases c <;> cases q <;> decide
  | read b z | idle b z => cases b <;> cases z <;> decide

theorem nonzero_mem {α β : Type*} [DecidableEq β] (p : α → β) (xs : List α) (u : β)
    (hn : parity p xs u ≠ 0) : ∃ x ∈ xs, p x = u := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : u = p a
    · exact ⟨a,List.mem_cons_self ..,e.symm⟩
    · obtain ⟨b,hb,he⟩ := ih (by simpa [Pi.single_apply,e] using hn)
      exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

private def placedPorts (t : Fin T) (f : Fault L) : Finset (Detector L T) :=
  ((form f).2.ports.map (fun q => (time t q.1, site (form f).1 q.2))).toFinset

private theorem placedPorts_slot (t : Fin T) (f g : Fault L) (hs : f.slot = g.slot) :
    placedPorts t f = placedPorts t g := by
  cases f <;> cases g <;> cases hs
  all_goals first | rfl | (rename_i w _ _; cases w <;> rfl)

/-- The union of the supports of all physical labels at this slot has at most
three vertices, including after projection to a size-two periodic lattice. -/
theorem slot_ports (hL : 2 ≤ L) (t : Fin T) (f : Fault L) :
    ∃ P : Finset (Detector L T), P.card ≤ 3 ∧ ∀ (g : Fault L), g.slot = f.slot →
      ∀ v, zSignature hL t g v ≠ 0 → v ∈ P := by
  refine ⟨placedPorts t f, ?_, ?_⟩
  · exact (List.toFinset_card_le _).trans (by simpa using (ports_spec (form f).2).1)
  · intro g hs v hv
    rw [← placedPorts_slot t g f hs]
    rw [signature_eq_stencil] at hv
    obtain ⟨x,hx,e⟩ := nonzero_mem _ _ _ hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,(ports_spec _).2 x hx,e⟩)

/-- An individually invisible label leaves only a Z stabilizer in this sector.
The zero-signature test includes the next detector even in the last round. -/
theorem stabilizer_of_zero_signature (hL : 2 ≤ L) (t : Fin T) (f : Fault L)
    (hz : zSignature hL t f = 0) : f.insert.output.z ∈ (toricCode L hL).C_Z := by
  have closed : boundary f.insert.output.z = 0 := by
    funext u
    have a := congrFun hz (t.castSucc,u)
    have b := congrFun hz (t.succ,u)
    simp [zSignature, detectorColumn] at a b
    simpa [Insertions.nextDetector, syndrome_checks, a] using b
  have hw := short_closed hL .z f.insert.output.z closed
    (fun o => lt_of_le_of_lt (f.cutWeight hL .z o) (by omega))
  simpa using (correction_iff hL _ f.insert.output.z 0).mpr
    ⟨by simpa using closed, by simpa [primal] using hw⟩

end Toric.Extraction.DetectorCover
