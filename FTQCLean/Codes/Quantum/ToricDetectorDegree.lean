/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricPlaquetteMatching

/-!
# Degree of the charged circuit detector multigraph

Root a local stencil at one published detector. Its time bit fixes the round
and its spatial offset fixes the hardware anchor, even on a size-two torus.
A mark remembers the two-output fault shape and whether an idle was final.
Counting these marks bounds the number of incident *labelled edges*.
-/

namespace Toric.Extraction.DetectorGraph

open DetectorCover Direction

variable {L T : ℕ}

/-- The two values of a bit (DKLP §7: time bits and sector bits of the stencil). -/
def bits := [false,true]

/-- All local pulse types of the four-step schedule (DKLP §7, Fig. 15). -/
def shapes : List Shape :=
  ([Kind.star,.face,.horizontal,.vertical].flatMap fun k => bits.map (.prep k)) ++
  ([east,north,south,west].flatMap fun d => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map (.cnot d b c)) ++
  (bits.flatMap fun b => bits.map (.read b)) ++ (bits.flatMap fun b => bits.map (.idle b))

/-- Every fault shape occurs in the shape list (DKLP §7, Fig. 15). -/
theorem mem_shapes (g : Shape) : g ∈ shapes := by
  cases g with
  | prep k z => cases k <;> cases z <;> decide
  | cnot d b c q => cases d <;> cases b <;> cases c <;> cases q <;> decide
  | read b z | idle b z => cases b <;> cases z <;> decide

/-- Whether a fault is at a final idle slot (DKLP §7: the idle of the last round). -/
def isFinal : Fault L → Bool
  | .finalIdle .. => true
  | _ => false

/-- The possible final flags of a pulse type (DKLP §7). -/
def clocks : Shape → List Bool
  | .idle .. => bits
  | _ => [false]

/-- The final-round flag of a fault lies in the clock list of its form (DKLP §7). -/
theorem clock_mem (f : Fault L) : isFinal f ∈ clocks (form f).2 := by
  cases f with
  | prep w P => rcases w with (p | p) | (p | p) <;> simp [isFinal, form, clocks]
  | cnot d a P | read a P => cases a <;> simp [isFinal, form, clocks]
  | readIdle e P | finalIdle e P => cases e <;> simp [isFinal, form, clocks, bits]

/-- The hardware slot of an anchored pulse type (DKLP §7). -/
def slotOf (o : Site L) (g : Shape) (final : Bool) : Slot L :=
  match g with
  | .prep k _ => .prep (wire o (k,0))
  | .cnot d b .. => .cnot d (anc b o)
  | .read b _ => .read (anc b o)
  | .idle b _ =>
    let e : Edge L := if b then .inr o else .inl o
    if final then .finalIdle e else .readIdle e

/-- The anchor, pulse type and final flag of a fault determine its slot (DKLP §7). -/
theorem slotOf_form (f : Fault L) : slotOf (form f).1 (form f).2 (isFinal f) = f.slot := by
  have h (o : Site L) : site o 0 = o := site_origin o
  cases f with
  | prep w P =>
    rcases w with (p | p) | (p | p)
    all_goals apply congrArg Slot.prep
    all_goals first | apply congrArg Sum.inl | apply congrArg Sum.inr
    all_goals first | apply congrArg Sum.inl | apply congrArg Sum.inr
    all_goals exact h p
  | cnot d a P | read a P => cases a <;> rfl
  | readIdle e P | finalIdle e P => cases e <;> rfl

/-- A mark: pulse type, final flag and stencil point (DKLP §7). -/
abbrev Mark := Shape × Bool × (Bool × Point)

/-- All marks (DKLP §7: every way a single fault can meet a detector). -/
def marks : List Mark := shapes.flatMap fun g => (clocks g).flatMap fun z =>
  (stencil g).map fun q => (g,z,q)

/-- The stencil has `60` marks (DKLP §7). -/
theorem marks_length : marks.length = 60 := by decide

/-- A distinct hardware slot and nonzero edge of that slot, incident at `v`. -/
abbrev Incident (hL : 2 ≤ L) (v : Detector L T) :=
  {a : (i : ChargedLocation L T) × LocalEdge hL i // a.2.val v ≠ 0}

/-- Every location incident to a detector carries a stencil mark (DKLP §7). -/
theorem has_mark (hL : 2 ≤ L) (v : Detector L T) (e : Incident hL v) :
    ∃ (f : LocationLabel e.val.1) (q : Bool × Point),
      zSignature hL e.val.1.val.1 f.val = e.val.2.val ∧ q ∈ stencil (form f.val).2 ∧
      (Fin.succIf e.val.1.val.1 q.1, site (form f.val).1 q.2) = v := by
  obtain ⟨f,hf⟩ := e.val.2.property.2
  have hv := e.property
  rw [← hf, signature_eq_stencil] at hv
  obtain ⟨q,hq,hv⟩ := nonzero_mem _ _ _ hv
  exact ⟨f,q,hf,hq,hv⟩

/-- The detector time stamp is injective in the round (DKLP §7). -/
theorem time_injective (b : Bool) :
    Function.Injective (fun t : Fin T => Fin.succIf t b) := by
  cases b <;> intro t u h <;> apply Fin.ext
  all_goals have eq := congrArg Fin.val h; simp_all [Fin.succIf]

/-- **The stencil marking of the incident links** (DKLP §7). Each link incident to a detector
receives a mark of the stencil list, injectively, and the pulse type of the mark is the form of a
label of the link's location. Both the untyped degree bound `degree_le` and the typed counts of
`FTQCLean.FT.Counting.ToricTypedDegree` are read off this one injection. -/
theorem exists_injective_mark (hL : 2 ≤ L) (v : Detector L T) :
    ∃ tag : Incident hL v → Mark, Function.Injective tag ∧
      ∀ e, tag e ∈ marks ∧ ∃ f : LocationLabel e.val.1, (tag e).1 = (form f.val).2 := by
  classical
  choose f q sig mem pos using has_mark hL v
  let tag (e : Incident hL v) : Mark := ((form (f e).val).2,isFinal (f e).val,q e)
  have valid (e) : tag e ∈ marks := List.mem_flatMap.mpr ⟨_,mem_shapes _,List.mem_flatMap.mpr
    ⟨_,clock_mem _,List.mem_map.mpr ⟨_,mem e,rfl⟩⟩⟩
  refine ⟨tag, ?_, fun e => ⟨valid e, f e, rfl⟩⟩
  intro e g same
  have shape := congrArg Prod.fst same
  have final := congrArg (fun a : Mark => a.2.1) same
  have offset := congrArg (fun a : Mark => a.2.2) same
  change q e = q g at offset
  have place := (pos e).trans (pos g).symm
  rw [offset] at place
  have ht := time_injective _ (congrArg Prod.fst place)
  have ho := site_injective _ (congrArg Prod.snd place)
  change (form (f e).val).2 = (form (f g).val).2 at shape
  change isFinal (f e).val = isFinal (f g).val at final
  change (form (f e).val).1 = (form (f g).val).1 at ho
  have slot : slotOf (form (f e).val).1 (form (f e).val).2 (isFinal (f e).val) =
      slotOf (form (f g).val).1 (form (f g).val).2 (isFinal (f g).val) := by rw [ho,shape,final]
  rw [slotOf_form,slotOf_form,(f e).property,(f g).property] at slot
  have hi : e.val.1 = g.val.1 := Subtype.ext (Prod.ext ht slot)
  have hw : e.val.2.val = g.val.2.val := by
    rw [← sig e, ← sig g, signature_eq_stencil, signature_eq_stencil]
    rw [ht, ho, shape]
  apply Subtype.ext
  exact Sigma.ext hi (Subtype.heq_iff_coe_eq (fun x => by rw [hi]) |>.mpr hw)

/-- Count the links at `v` whose mark satisfies `P` by the marks satisfying `P` (DKLP §7). -/
theorem card_incident_le_marks (hL : 2 ≤ L) (v : Detector L T) (P : Incident hL v → Prop)
    (Q : Mark → Prop) [DecidablePred Q]
    (hPQ : ∀ e, P e → ∀ f : LocationLabel e.val.1, ∀ m : Mark, m.1 = (form f.val).2 → Q m) :
    Nat.card {e // P e} ≤ (marks.filter fun m => Q m).length := by
  classical
  obtain ⟨tag, inj, h⟩ := exists_injective_mark hL v
  let enc (e : {e // P e}) : {m // m ∈ (marks.filter fun m => Q m).toFinset} :=
    ⟨tag e.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(h e.val).1, by
      obtain ⟨f, hf⟩ := (h e.val).2
      simpa using hPQ e.val e.property f (tag e.val) hf⟩)⟩
  calc Nat.card {e // P e}
      ≤ Nat.card {m // m ∈ (marks.filter fun m => Q m).toFinset} :=
        Nat.card_le_card_of_injective enc fun a b eq =>
          Subtype.ext (inj (congrArg Subtype.val eq))
    _ = (marks.filter fun m => Q m).toFinset.card := Nat.card_eq_finsetCard _
    _ ≤ (marks.filter fun m => Q m).length := List.toFinset_card_le _

/-- Locations with the same two endpoints remain distinct. End effects and
periodic identifications can only lower this uniform incidence bound. -/
theorem degree_le (hL : 2 ≤ L) (v : Detector L T) :
    Nat.card (Incident hL v) ≤ 60 := by
  have h := card_incident_le_marks hL v (fun _ => True) (fun _ => True) fun _ _ _ _ _ => trivial
  simp only [decide_true, List.filter_true, marks_length] at h
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)).symm.le.trans h

/-- Count plaquette signatures at the original slots in physical coordinates. -/
abbrev FaceIncident (hL : 2 ≤ L) (v : Detector L T) :=
  {a : ChargedLocation L T × Word L T // a.2 v ≠ 0 ∧ ∃ f : LocationLabel a.1,
    (fun k : Detector L T => detectorColumn hL a.1.val.1 f.val k.1 (.inr k.2)) = a.2}

theorem face_degree_le (hL : 2 ≤ L) (v : Detector L T) : Nat.card (FaceIncident hL v) ≤ 60 := by
  let send (e : FaceIncident hL v) : Incident hL v :=
    ⟨⟨CircuitDual.location (CircuitDual.physical L) e.val.1, e.val.2,
      fun hz => e.property.1 (congrFun hz v), by
        obtain ⟨f,eq⟩ := e.property.2
        refine ⟨CircuitDual.label (CircuitDual.physical L) e.val.1 f,?_⟩
        exact (funext fun (k : Detector L T) =>
          CircuitDual.column_dual hL e.val.1.val.1 k.1 f.val k.2).trans eq⟩,
      e.property.1⟩
  have inj : Function.Injective send := by
    intro e f eq
    apply Subtype.ext
    apply Prod.ext
    · exact (CircuitDual.location (CircuitDual.physical L)).injective
        (congrArg (fun s : Incident hL v => s.val.1) eq)
    · exact congrArg (fun s : Incident hL v => s.val.2.val) eq
  exact (Nat.card_le_card_of_injective send inj).trans (degree_le hL v)

end Toric.Extraction.DetectorGraph
