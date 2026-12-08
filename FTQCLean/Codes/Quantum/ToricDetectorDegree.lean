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

private def bits := [false,true]
private def shapes : List Shape :=
  ([Kind.star,.face,.horizontal,.vertical].flatMap fun k => bits.map (.prep k)) ++
  ([east,north,south,west].flatMap fun d => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map (.cnot d b c)) ++
  (bits.flatMap fun b => bits.map (.read b)) ++ (bits.flatMap fun b => bits.map (.idle b))

private theorem mem_shapes (g : Shape) : g ∈ shapes := by
  cases g with
  | prep k z => cases k <;> cases z <;> decide
  | cnot d b c q => cases d <;> cases b <;> cases c <;> cases q <;> decide
  | read b z | idle b z => cases b <;> cases z <;> decide

private def isFinal : Fault L → Bool
  | .finalIdle .. => true
  | _ => false

private def clocks : Shape → List Bool
  | .idle .. => bits
  | _ => [false]

private theorem clock_mem (f : Fault L) : isFinal f ∈ clocks (form f).2 := by
  cases f with
  | prep w P => rcases w with (p | p) | (p | p) <;> simp [isFinal, form, clocks]
  | cnot d a P | read a P => cases a <;> simp [isFinal, form, clocks]
  | readIdle e P | finalIdle e P => cases e <;> simp [isFinal, form, clocks, bits]

private def slotOf (o : Site L) (g : Shape) (final : Bool) : Slot L :=
  match g with
  | .prep k _ => .prep (wire o (k,0))
  | .cnot d b .. => .cnot d (anc b o)
  | .read b _ => .read (anc b o)
  | .idle b _ =>
    let e : Edge L := if b then .inr o else .inl o
    if final then .finalIdle e else .readIdle e

private theorem slotOf_form (f : Fault L) : slotOf (form f).1 (form f).2 (isFinal f) = f.slot := by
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

private abbrev Mark := Shape × Bool × (Bool × Point)
private def marks : List Mark := shapes.flatMap fun g => (clocks g).flatMap fun z =>
  (stencil g).map fun q => (g,z,q)

private theorem marks_length : marks.length = 60 := by decide

/-- A distinct hardware slot and nonzero edge of that slot, incident at `v`. -/
abbrev Incident (hL : 2 ≤ L) (v : Detector L T) :=
  {a : (i : ChargedLocation L T) × LocalEdge hL i // a.2.val v ≠ 0}

private theorem has_mark (hL : 2 ≤ L) (v : Detector L T) (e : Incident hL v) :
    ∃ (f : LocationLabel e.val.1) (q : Bool × Point),
      zSignature hL e.val.1.val.1 f.val = e.val.2.val ∧ q ∈ stencil (form f.val).2 ∧
      (time e.val.1.val.1 q.1, site (form f.val).1 q.2) = v := by
  obtain ⟨f,hf⟩ := e.val.2.property.2
  have hv := e.property
  rw [← hf, signature_eq_stencil] at hv
  obtain ⟨q,hq,hv⟩ := nonzero_mem _ _ _ hv
  exact ⟨f,q,hf,hq,hv⟩

private theorem time_injective (b : Bool) :
    Function.Injective (fun t : Fin T => time t b) := by
  cases b <;> intro t u h <;> apply Fin.ext
  all_goals have eq := congrArg Fin.val h; simp_all [time]

/-- Locations with the same two endpoints remain distinct. End effects and
periodic identifications can only lower this uniform incidence bound. -/
theorem degree_le (hL : 2 ≤ L) (v : Detector L T) :
    Nat.card (Incident hL v) ≤ 60 := by
  classical
  choose f q sig mem pos using has_mark hL v
  let tag (e : Incident hL v) : Mark := ((form (f e).val).2,isFinal (f e).val,q e)
  have valid (e) : tag e ∈ marks := List.mem_flatMap.mpr ⟨_,mem_shapes _,List.mem_flatMap.mpr
    ⟨_,clock_mem _,List.mem_map.mpr ⟨_,mem e,rfl⟩⟩⟩
  have inj : Function.Injective tag := by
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
  let enc (e : Incident hL v) : {m // m ∈ marks.toFinset} :=
    ⟨tag e,List.mem_toFinset.mpr (valid e)⟩
  calc
    Nat.card (Incident hL v) ≤ Nat.card {m // m ∈ marks.toFinset} :=
      Nat.card_le_card_of_injective enc (fun _ _ eq => inj (congrArg Subtype.val eq))
    _ = marks.toFinset.card := Nat.card_eq_finsetCard marks.toFinset
    _ ≤ marks.length := List.toFinset_card_le _
    _ = 60 := marks_length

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
