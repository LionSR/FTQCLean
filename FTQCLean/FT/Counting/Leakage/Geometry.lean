/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.ThresholdDefs

/-!
# Spatial distance of the toric extraction circuit with leakage

A strengthening of the effective-distance proposition in
`docs/new-results/leakage-surface.tex`. In the Pauli-mixture model of
`LeakageThresholdDefs`, an arbitrary number of faulty rounds at one wire can
touch only two parallel cuts per orientation in each sector. In fact the same
holds for the union over all four wires with a common HGP coordinate. This gives
distance at least `⌈L/2⌉` independently of the lifetime, including persistent
leakage. A detector affected by any such fault is in the surrounding 3 by 3 box.

We prove both statements from the action of each actual matching. The sector
matters: at an ancilla the spreading species has a smaller allowed region than
the species that can be read out.
-/

open Finset

namespace Toric.Extraction.Leakage

variable {L T : ℕ}

/-- The HGP coordinate, forgetting the species of the wire. -/
def coord : Wire L → Site L
  | .inl (.inl u) | .inl (.inr u) | .inr (.inl u) | .inr (.inr u) => u

/-- A slot acting on one of the four wires at `u`. -/
def AtSite (u : Site L) (s : Slot L) : Prop := ∃ w ∈ touched s, coord w = u

theorem anchor_mem_touched (s : Slot L) : s.anchor ∈ touched s := by
  cases s <;> simp [touched, Slot.anchor]

/-- One step or less in a periodic coordinate. -/
def Near (i j : Fin L) : Prop := j = i ∨ j = finRotate L i ∨ j = (finRotate L).symm i

/-- Chebyshev radius one on the torus, including the centre. -/
def Box (u v : Site L) : Prop := Near u.1 v.1 ∧ Near u.2 v.2

private def Plus (i j : Fin L) : Prop := j = i ∨ j = finRotate L i
private def Minus (i j : Fin L) : Prop := j = i ∨ j = (finRotate L).symm i

private theorem Plus.near {i j : Fin L} (h : Plus i j) : Near i j :=
  h.imp_right Or.inl

private theorem Minus.near {i j : Fin L} (h : Minus i j) : Near i j :=
  h.imp_right Or.inr

private theorem Plus.down {i j : Fin L} (h : Plus i j) : Near i ((finRotate L).symm j) := by
  rcases h with rfl | rfl
  · exact .inr (.inr rfl)
  · exact .inl (Equiv.symm_apply_apply _ _)

private theorem Minus.up {i j : Fin L} (h : Minus i j) : Near i (finRotate L j) := by
  rcases h with rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inl (Equiv.apply_symm_apply _ _)

/-- Region invariant under CNOT propagation, in the physical HGP coordinates. -/
private def Cone (u : Site L) : Sector → Wire L → Prop
  | .z, .inl (.inl v) | .x, .inl (.inr v) => Box u v
  | .z, .inl (.inr v) => Plus u.1 v.1 ∧ Minus u.2 v.2
  | .x, .inl (.inl v) => Minus u.1 v.1 ∧ Plus u.2 v.2
  | .z, .inr (.inl v) => Plus u.1 v.1 ∧ Near u.2 v.2
  | .z, .inr (.inr v) => Near u.1 v.1 ∧ Minus u.2 v.2
  | .x, .inr (.inl v) => Near u.1 v.1 ∧ Plus u.2 v.2
  | .x, .inr (.inr v) => Minus u.1 v.1 ∧ Near u.2 v.2

private theorem cone_self (w : Wire L) (s : Sector) : Cone (coord w) s w := by
  rcases w with (v | v) | (v | v) <;> cases s <;> exact ⟨.inl rfl, .inl rfl⟩

private theorem Cone.box {u : Site L} {s : Sector} {w : Wire L} (h : Cone u s w) :
    Box u (coord w) := by
  rcases w with (v | v) | (v | v) <;> cases s <;> simp only [Cone, coord, Box] at *
  all_goals exact ⟨by first | exact h.1 | exact h.1.near,
    by first | exact h.2 | exact h.2.near⟩

private theorem mate_in_cone (s : Sector) (d : Direction) (a : Anc L) :
    Cone (coord (.inl a)) s (.inr (partner d a)) ∧
      Cone (coord (.inr (partner d a))) s (.inl a) := by
  rcases a with ⟨i,j⟩ | ⟨i,j⟩ <;> cases s <;> cases d <;>
    constructor <;> constructor
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | apply Or.inr; first
      | exact (Equiv.apply_symm_apply (finRotate L) _).symm
      | exact (Equiv.symm_apply_apply (finRotate L) _).symm
      | exact Or.inl (Equiv.apply_symm_apply (finRotate L) _).symm
      | exact Or.inr (Equiv.symm_apply_apply (finRotate L) _).symm

private theorem cone_touched {u : Site L} {slot : Slot L} (h : AtSite u slot)
    (s : Sector) (w : Wire L) (hw : w ∈ touched slot) : Cone u s w := by
  obtain ⟨v, hv, rfl⟩ := h
  cases slot with
  | cnot d a =>
    simp only [touched, mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact cone_self _ _
    · exact (mate_in_cone s d a).1
    · exact (mate_in_cone s d a).2
    · exact cone_self _ _
  | _ =>
    simp only [touched, mem_singleton] at hv hw
    rw [hw, hv]
    exact cone_self _ _

theorem AtSite.anchor_box {u : Site L} {slot : Slot L} (h : AtSite u slot) :
    Box u (coord slot.anchor) :=
  (cone_touched h .z _ (anchor_mem_touched _)).box

private theorem spread {u : Site L} {s : Sector} (d : Direction) (a : Anc L)
    (ha : s.spreads a = true) (h : Cone u s (.inl a)) : Cone u s (.inr (partner d a)) := by
  cases s <;> cases a <;> try contradiction
  · change Minus _ _ ∧ Plus _ _ at h
    cases d
    · exact ⟨h.1.up, h.2⟩
    · exact ⟨h.1, h.2.near⟩
    · exact ⟨h.1, h.2.down⟩
    · exact ⟨h.1.near, h.2⟩
  · change Plus _ _ ∧ Minus _ _ at h
    cases d
    · exact ⟨h.1.near, h.2⟩
    · exact ⟨h.1, h.2.up⟩
    · exact ⟨h.1, h.2.near⟩
    · exact ⟨h.1.down, h.2⟩

private theorem gather {u : Site L} {s : Sector} (d : Direction) (a : Anc L)
    (ha : ¬s.spreads a = true) (h : Cone u s (.inr (partner d a))) : Cone u s (.inl a) := by
  cases s <;> cases a <;> try contradiction
  · cases d
    · exact ⟨(show Minus _ _ from h.1).near, h.2⟩
    · have hy := (show Plus _ (finRotate L _) from h.2).down
      rw [Equiv.symm_apply_apply] at hy
      exact ⟨h.1, hy⟩
    · exact ⟨h.1, (show Plus _ _ from h.2).near⟩
    · have hx := (show Minus _ ((finRotate L).symm _) from h.1).up
      rw [Equiv.apply_symm_apply] at hx
      exact ⟨hx, h.2⟩
  · cases d
    · have hx := (show Plus _ (finRotate L _) from h.1).down
      rw [Equiv.symm_apply_apply] at hx
      exact ⟨hx, h.2⟩
    · exact ⟨h.1, (show Minus _ _ from h.2).near⟩
    · have hy := (show Minus _ ((finRotate L).symm _) from h.2).up
      rw [Equiv.apply_symm_apply] at hy
      exact ⟨h.1, hy⟩
    · exact ⟨(show Plus _ _ from h.1).near, h.2⟩

private theorem act_off {u : Site L} {s : Sector} (d : Direction) (v : Bits L)
    (hv : ∀ w, ¬ Cone u s w → v w = 0) (w : Wire L) (hw : ¬ Cone u s w) :
    act s d v w = 0 := by
  cases w with
  | inl a =>
    simp only [act, Sum.elim_inl, hv _ hw, zero_add]
    split
    · rfl
    · next ha => exact hv _ fun h => hw (gather d a ha h)
  | inr e =>
    obtain ⟨a, rfl⟩ := (partner d).surjective e
    simp only [act, Sum.elim_inr, Equiv.symm_apply_apply, hv _ hw, zero_add]
    split
    · next ha => exact hv _ fun h => hw (spread d a ha h)
    · rfl

private theorem afterCnot_off (f : Fault L) (s : Sector) (d : Direction) (w : Wire L)
    (hw : w ∉ touched f.slot) : s.component (f.insert.afterCnot d) w = 0 := by
  cases f with
  | cnot j a Q =>
    by_cases hd : d = j
    · subst j
      apply Fault.afterCnot_off
      · exact fun e => hw (by rw [e]; apply anchor_mem_touched)
      · intro e
        apply hw
        cases w with
        | inl b => contradiction
        | inr b =>
          have : (partner d).symm b = a := Sum.inl.inj e
          simp [Fault.slot, touched, (partner d).symm_apply_eq.mp this]
    · cases s <;> simp [Fault.insert, hd, Sector.component]
  | _ => cases s <;> rfl

private theorem frame_off {u : Site L} {f : Fault L} (h : AtSite u f.slot)
    (s : Sector) (ds : List Direction) (P : Pauli (Wire L))
    (hP : ∀ w, ¬ Cone u s w → s.component P w = 0) (w : Wire L) (hw : ¬ Cone u s w) :
    s.component (frameAfter f.insert ds P) w = 0 := by
  induction ds generalizing P with
  | nil => exact hP w hw
  | cons d ds ih =>
    apply ih
    intro v hv
    have zero := afterCnot_off f s d v fun hmem => hv (cone_touched h s v hmem)
    have prop : s.component (propagate d P) = act s d (s.component P) := by cases s <;> rfl
    rw [component_mul, Pi.add_apply, zero, zero_add, prop]
    exact act_off d _ hP v hv

private theorem finalFrame_off {u : Site L} {f : Fault L} (h : AtSite u f.slot)
    (s : Sector) (w : Wire L) (hw : ¬ Cone u s w) :
    s.component f.insert.finalFrame w = 0 :=
  frame_off h s schedule _ (fun _ hv => f.prepared_off s fun he =>
    hv (he.symm ▸ cone_touched h s _ (anchor_mem_touched _))) w hw

private theorem output_off {u : Site L} {f : Fault L} (h : AtSite u f.slot)
    (s : Sector) (e : Edge L) (he : ¬ Cone u s (.inr e)) :
    s.component f.insert.output e = 0 := by
  have hi := f.outputIdle_off s (e := e) fun eq =>
    he (eq.symm ▸ cone_touched h s _ (anchor_mem_touched _))
  rw [Insertions.output, component_mul, Pi.add_apply, hi, zero_add, component_data]
  exact finalFrame_off h _ _ he

/-- Any detector excited by a slot at the site is in its 3 by 3 box.
This includes the perfect terminal syndrome. -/
theorem detector_box (hL : 2 ≤ L) {u : Site L} {f : Fault L} (h : AtSite u f.slot)
    {t k : ℕ} {a : Anc L} (hd : detectorColumn hL t f k a ≠ 0) :
    Box u (coord (.inl a)) := by
  by_contra hn
  have off (s : Sector) : ¬ Cone u s (.inl a) := fun h => hn h.box
  have hf : f.insert.flip a = 0 := by
    have he : Sum.inl a ≠ f.slot.anchor := fun e => hn (e.symm ▸ h.anchor_box)
    rw [Insertions.flip, Pi.add_apply, f.readError_off he, zero_add]
    cases a with
    | inl v => exact finalFrame_off h .z _ (off .z)
    | inr v => exact finalFrame_off h .x _ (off .x)
  have hg (s : Sector) (hs : ¬ s.spreads a = true) (d : Direction) :
      s.component f.insert.output (partner d a) = 0 :=
    output_off h _ _ fun he => off _ (gather d a hs he)
  have hsyn : Pauli.syndrome (checks hL) f.insert.output a = 0 := by
    rw [syndrome_checks]
    cases a with
    | inl v =>
      have z := hg .z (by simp [Sector.spreads])
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (z .west) (z .east))
        (congrArg₂ (· + ·) (z .north) (z .south))).trans (show (0 : F2) + 0 + (0 + 0) = 0 by simp)
    | inr v =>
      have x := hg .x (by simp [Sector.spreads])
      exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (x .south) (x .north))
        (congrArg₂ (· + ·) (x .east) (x .west))).trans (show (0 : F2) + 0 + (0 + 0) = 0 by simp)
  exact hd (by simp only [detectorColumn, Insertions.nextDetector, Pi.add_apply,
    hf, hsyn, add_zero, ite_self])

/-! ### The two-cut bound -/

/-- The two possible cut coordinates in each physical direction. The dual
winding swaps axes, so the first physical coordinate there labels vertical edges. -/
private def cuts (s : Sector) (u : Site L) : Finset (Fin L) × Finset (Fin L) :=
  match s with
  | .z => ({u.1, finRotate L u.1}, {u.2, (finRotate L).symm u.2})
  | .x => ({u.1, (finRotate L).symm u.1}, {u.2, finRotate L u.2})

private theorem winding_off {u v : Site L} {f : Fault L} (h : AtSite u f.slot)
    (s : Sector) (hi : v.1 ∉ (cuts s u).1) (hj : v.2 ∉ (cuts s u).2) :
    sectorWinding s v (s.component f.insert.output) = 0 := by
  cases s with
  | z =>
    apply Prod.ext
    · exact sum_eq_zero (s := univ) fun j _ => output_off h .z (.inl (v.1,j)) fun hc =>
        hi (mem_insert.mpr (hc.1.imp_right mem_singleton.mpr))
    · exact sum_eq_zero (s := univ) fun i _ => output_off h .z (.inr (i,v.2)) fun hc =>
        hj (mem_insert.mpr (hc.2.imp_right mem_singleton.mpr))
  | x =>
    apply Prod.ext
    · exact sum_eq_zero (s := univ) fun i _ => output_off h .x (.inl (i,v.2)) fun hc =>
        hj (mem_insert.mpr (hc.2.imp_right mem_singleton.mpr))
    · exact sum_eq_zero (s := univ) fun j _ => output_off h .x (.inr (v.1,j)) fun hc =>
        hi (mem_insert.mpr (hc.1.imp_right mem_singleton.mpr))

private theorem exists_missed_cut {X : Type*} (M : Finset X)
    (c : X → Finset (Fin L)) (hc : ∀ x, (c x).card ≤ 2) (hm : 2 * M.card < L) :
    ∃ i, ∀ x ∈ M, i ∉ c x := by
  have hcard : (M.biUnion c).card < (univ : Finset (Fin L)).card := by
    rw [card_univ, Fintype.card_fin]
    exact (card_biUnion_le_card_mul _ _ 2 (fun x _ => hc x)).trans_lt (by omega)
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨i, fun x hx h => hi (mem_biUnion.mpr ⟨x, hx, h⟩)⟩

/-- If every mechanism is confined to the four wires at one HGP coordinate,
an undetected logical history needs at least half the side length in mechanisms.
There is no bound on how many rounds a mechanism can affect. -/
theorem spatial_distance (hL : 2 ≤ L) {X : Type*}
    (fp : X → Finset (ChargedLocation L T)) (site : X → Site L)
    (locality : ∀ x, ∀ i ∈ fp x, AtSite (site x) i.val.2)
    (F : FaultAssignment L T) (M : Finset X) (hF : Mechanism.Explains fp F M)
    (silent : records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1)
    (fail : CircuitLogicalFailure hL F (emptyAssignment L T)) : L ≤ 2 * M.card := by
  by_contra! small
  have zero (s : Sector) : ∃ v : Site L, sectorWinding s v (s.component
      (evolved (assignedRounds F) 1)) = sectorWinding s v (s.component
        (evolved (assignedRounds (emptyAssignment L T)) 1)) := by
    obtain ⟨i, hi⟩ := exists_missed_cut M (fun x => (cuts s (site x)).1)
      (by intro x; cases s <;> exact card_le_two) small
    obtain ⟨j, hj⟩ := exists_missed_cut M (fun x => (cuts s (site x)).2)
      (by intro x; cases s <;> exact card_le_two) small
    refine ⟨(i,j), ?_⟩
    rw [sectorWinding_evolved, sectorWinding_evolved]
    apply sum_congr rfl
    intro k _
    cases hk : F k with
    | none => simp [sectorWindingTerm, hk, emptyAssignment, fromLabel]
    | some f =>
      obtain ⟨x, hx, hkx⟩ := mem_biUnion.mp (hF (show k ∈ occupiedSites F by
        simp [occupiedSites, hk]))
      have hat : AtSite (site x) f.val.slot := f.property.symm ▸ locality x k hkx
      simpa [sectorWindingTerm, hk, emptyAssignment, fromLabel] using
        winding_off (v := (i,j)) hat s (hi x hx) (hj x hx)
  obtain ⟨z, hz⟩ := zero .z
  obtain ⟨x, hx⟩ := zero .x
  have last := congrArg List.getLast? silent
  rw [last_record, last_record, Option.some.injEq] at last
  exact fail ((pauliCorrection_iff hL z x _ _).mpr ⟨last, hz, hx⟩)

/-- The coordinate of an ordinary fault or leaking wire. -/
def mechSite : Mech L T → Site L
  | .inl i => coord i.val.2.anchor
  | .inr (w, _) => coord w

theorem footprint_atSite (ℓ : ℕ) (x : Mech L T) (i : ChargedLocation L T)
    (hi : i ∈ footprint ℓ x) : AtSite (mechSite x) i.val.2 := by
  rcases x with k | ⟨w,t⟩
  · obtain rfl : i = k := mem_singleton.mp hi
    exact ⟨_, anchor_mem_touched _, rfl⟩
  · exact ⟨w, (mem_filter.mp hi).2.2.2, rfl⟩

/-- **Lifetime-independent effective distance**, for the original individual
mechanisms of `LeakageThresholdDefs`, with no restriction on the lifetime. -/
theorem le_two_mul_card_of_logical (hL : 2 ≤ L) (ℓ : ℕ) (F : FaultAssignment L T)
    (M : Finset (Mech L T)) (hF : Mechanism.Explains (footprint ℓ) F M)
    (silent : records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1)
    (fail : CircuitLogicalFailure hL F (emptyAssignment L T)) : L ≤ 2 * M.card :=
  spatial_distance hL _ mechSite (footprint_atSite ℓ) F M hF silent fail

end Toric.Extraction.Leakage
