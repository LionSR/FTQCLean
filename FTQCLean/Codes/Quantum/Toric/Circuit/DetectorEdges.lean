/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorStencil
import FTQCLean.Codes.Quantum.Toric.Circuit.DetectorSwitch

/-!
# The labelled toric circuit detector graph

A nonzero star-detector signature is an unoriented edge. Edges with the
same endpoints at different charged hardware locations remain distinct.
At a single location the possible edges form a clique on at most three
vertices. Global Pauli phases have no effect on these binary statements.
-/

namespace Toric.Extraction.DetectorGraph

open Finset DetectorCover

variable {L T : ℕ}

abbrev Word (L T : ℕ) := Detector L T → F2

def incidence (u v : Detector L T) : Word L T := Pi.single u 1 + Pi.single v 1

def localWord (hL : 2 ≤ L) {i : ChargedLocation L T} (l : Option (LocationLabel i)) : Word L T :=
  fromLabel l (zSignature hL i.val.1)

private theorem signature_product (hL : 2 ≤ L) (t : Fin T) {f g h : Fault L}
    (eq : h.insert = f.insert.combine g.insert) :
    zSignature hL t h = zSignature hL t f + zSignature hL t g := by
  funext ⟨k,u⟩
  by_cases a : k.val = t.val <;> by_cases b : k.val = t.val + 1 <;>
    simp [zSignature, detectorColumn, eq, flip_combine, nextDetector_combine, a, b]

/-- Multiplication at a shared slot realizes the sum with at most one
occupied slot, even for distinct two-output CNOT labels. -/
theorem localWord_add (hL : 2 ≤ L) {i : ChargedLocation L T} (p q : Option (LocationLabel i)) :
    ∃ r : Option (LocationLabel i), localWord hL r = localWord hL p + localWord hL q := by
  cases p with
  | none => exact ⟨q, (zero_add _).symm⟩
  | some f =>
    cases q with
    | none => exact ⟨some f, (add_zero _).symm⟩
    | some g =>
      obtain ⟨h,hs,he⟩ := f.val.exists_product g.val (f.property.trans g.property.symm)
      exact ⟨some ⟨h,hs.trans f.property⟩, signature_product hL _ he⟩

/-- A graph edge is indexed by its charged location and its distinct, nonzero
incidence column. Multiple Pauli labels giving that column are identified here. -/
abbrev LocalEdge (hL : 2 ≤ L) (i : ChargedLocation L T) :=
  {e : Word L T // e ≠ 0 ∧ ∃ f : LocationLabel i, zSignature hL i.val.1 f.val = e}

theorem LocalEdge.endpoints {hL : 2 ≤ L} {i : ChargedLocation L T} (e : LocalEdge hL i) :
    ∃ u v : Detector L T, u ≠ v ∧ e.val = incidence u v := by
  obtain ⟨f,hf⟩ := e.property.2
  exact (hf ▸ signature_endpoints hL i.val.1 f.val).resolve_left e.property.1

def AtEdge (hL : 2 ≤ L) (i : ChargedLocation L T) (u v : Detector L T) : Prop :=
  u ≠ v ∧ ∃ f : LocationLabel i, zSignature hL i.val.1 f.val = incidence u v

theorem AtEdge.symm {hL : 2 ≤ L} {i : ChargedLocation L T} {u v : Detector L T}
    (h : AtEdge hL i u v) : AtEdge hL i v u := by
  obtain ⟨ne,f,hf⟩ := h
  exact ⟨ne.symm,f,by simpa [incidence,add_comm] using hf⟩

private theorem AtEdge.trans_of_ne {hL : 2 ≤ L} {i : ChargedLocation L T}
    {u v w : Detector L T} (h : AtEdge hL i u v) (k : AtEdge hL i v w) (ne : u ≠ w) :
    AtEdge hL i u w := by
  obtain ⟨_,f,hf⟩ := h
  obtain ⟨_,g,hg⟩ := k
  obtain ⟨r,hr,eq⟩ := f.val.exists_product g.val (f.property.trans g.property.symm)
  refine ⟨ne,⟨r,hr.trans f.property⟩,?_⟩
  rw [signature_product hL _ eq, hf, hg]
  simp [incidence, add_assoc, ← add_assoc (Pi.single v 1) (Pi.single v 1), F2.vec_add_self]

private def zeroFault : (s : Slot L) → {f : Fault L // f.slot = s}
  | .prep w => ⟨.prep w 1,rfl⟩
  | .cnot d a => ⟨.cnot d a 1,rfl⟩
  | .read a => ⟨.read a 0,rfl⟩
  | .readIdle e => ⟨.readIdle e 1,rfl⟩
  | .finalIdle e => ⟨.finalIdle e 1,rfl⟩

/-- Exactly the vertices incident to some realizable edge at this location. -/
noncomputable def activeVertices (hL : 2 ≤ L) (i : ChargedLocation L T) :
    Finset (Detector L T) := by
  classical
  exact univ.filter (fun u => ∃ v, AtEdge hL i u v)

private theorem mem_active {hL : 2 ≤ L} {i : ChargedLocation L T} {u : Detector L T} :
    u ∈ activeVertices hL i ↔ ∃ v, AtEdge hL i u v := by classical simp [activeVertices]

theorem card_active_le (hL : 2 ≤ L) (i : ChargedLocation L T) :
    (activeVertices hL i).card ≤ 3 := by
  obtain ⟨P,bound,cover⟩ := slot_ports hL i.val.1 (zeroFault i.val.2).val
  apply le_trans (card_le_card (show activeVertices hL i ⊆ P from ?_)) bound
  intro u hu
  obtain ⟨v,ne,f,hf⟩ := mem_active.mp hu
  apply cover f.val (f.property.trans (zeroFault i.val.2).property.symm) u
  simp [hf, incidence, ne]

/-- Thus the nonempty local edge choices form either a single edge or the
whole triangle. Every pair of distinct active vertices has a physical label. -/
theorem atEdge_iff (hL : 2 ≤ L) (i : ChargedLocation L T) (u v : Detector L T) :
    AtEdge hL i u v ↔ u ∈ activeVertices hL i ∧ v ∈ activeVertices hL i ∧ u ≠ v := by
  classical
  constructor
  · intro h
    exact ⟨mem_active.mpr ⟨v,h⟩, mem_active.mpr ⟨u,h.symm⟩, h.1⟩
  · rintro ⟨hu,hv,uv⟩
    obtain ⟨a,ea⟩ := mem_active.mp hu
    obtain ⟨b,eb⟩ := mem_active.mp hv
    by_contra no
    have av : a ≠ v := fun e => no (e ▸ ea)
    have bu : b ≠ u := fun e => no (e ▸ eb.symm)
    have ab : a ≠ b := fun e => no (ea.trans_of_ne (e ▸ eb.symm) uv)
    have ha := mem_active.mpr ⟨u,ea.symm⟩
    have hb := mem_active.mpr ⟨v,eb.symm⟩
    have sub : {u,v,a,b} ⊆ activeVertices hL i := by
      simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hu ⟨hv,ha,hb⟩
    have four : ({u,v,a,b} : Finset _).card = 4 := by
      simp [uv, ea.1, bu.symm, av.symm, eb.1, ab]
    have := (card_le_card sub).trans (card_active_le hL i)
    omega

/-- Replacing a label by another with the same signature at the same slot
changes the final Z data by a stabilizer, even at distance two. -/
theorem same_local_signature_stabilizer (hL : 2 ≤ L) (t : Fin T) (f g : Fault L)
    (slot : f.slot = g.slot) (same : zSignature hL t f = zSignature hL t g) :
    f.insert.output.z + g.insert.output.z ∈ (toricCode L hL).C_Z := by
  obtain ⟨r,_,eq⟩ := f.exists_product g slot
  have hz : zSignature hL t r = 0 := by rw [signature_product hL _ eq, same, F2.vec_add_self]
  have h := stabilizer_of_zero_signature hL t r hz
  rw [eq] at h
  exact (output_combine .z f.insert g.insert) ▸ h

end Toric.Extraction.DetectorGraph
