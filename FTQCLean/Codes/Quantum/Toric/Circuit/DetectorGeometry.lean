/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Circuit.Detectors

/-!
# Spatial locality of physical toric circuit detectors

Each CNOT matching permits staying at a wire or crossing to its labelled
partner. The perfect terminal check adds at most one more matching edge.
Counting permutations of wires also bounds the number of *sources* capable
of reaching a detector, uniformly in the torus size.
-/

open Finset

namespace Toric.Extraction

variable {L : ℕ}

/-- Cross the actual CNOT cell containing a wire. On a size-two torus the two
parallel data edges remain distinct wires in the domain of this equivalence. -/
def matchingMate (d : Direction) : Equiv.Perm (Wire L) where
  toFun := Sum.elim (fun a => .inr (partner d a)) (fun e => .inl ((partner d).symm e))
  invFun := Sum.elim (fun a => .inr (partner d a)) (fun e => .inl ((partner d).symm e))
  left_inv := by rintro (a | e) <;> simp
  right_inv := by rintro (a | e) <;> simp

private abbrev Routes (L : ℕ) := List (Equiv.Perm (Wire L))

private def extend (ps : Routes L) (d : Direction) : Routes L :=
  ps ++ ps.map (fun p => p.trans (matchingMate d))

private def reaches (ps : Routes L) (u w : Wire L) : Prop := ∃ p ∈ ps, p u = w

private theorem reaches_stay {ps : Routes L} {u w} (hw : reaches ps u w) (d : Direction) :
    reaches (extend ps d) u w := by
  obtain ⟨p,hp,rfl⟩ := hw
  exact ⟨p, List.mem_append_left _ hp, rfl⟩

private theorem reaches_cross {ps : Routes L} {u w} (hw : reaches ps u w) (d : Direction) :
    reaches (extend ps d) u (matchingMate d w) := by
  obtain ⟨p,hp,rfl⟩ := hw
  exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hp), rfl⟩

private theorem mate_mate (d : Direction) (w : Wire L) :
    matchingMate d (matchingMate d w) = w := (matchingMate d).left_inv w

private theorem act_zero (s : Sector) (d : Direction) (u : Bits L) (w : Wire L)
    (hw : u w = 0) (hm : u (matchingMate d w) = 0) : act s d u w = 0 := by
  cases w with
  | inl a =>
    change u (.inr (partner d a)) = 0 at hm
    simp [act, hw, hm]
  | inr e =>
    change u (.inl ((partner d).symm e)) = 0 at hm
    simp [act, hw, hm]

private theorem frame_cone (f : Fault L) (s : Sector) (ds : List Direction)
    (ps : Routes L) (P : Pauli (Wire L)) (ha : reaches ps f.slot.anchor f.slot.anchor)
    (hP : ∀ w, ¬ reaches ps f.slot.anchor w → s.component P w = 0)
    (w : Wire L) (hw : ¬ reaches (ds.foldl extend ps) f.slot.anchor w) :
    s.component (frameAfter f.insert ds P) w = 0 := by
  induction ds generalizing ps P with
  | nil => exact hP w hw
  | cons d ds ih =>
    refine ih (extend ps d) _ (reaches_stay ha d) ?_ hw
    intro v hv
    have hn : ¬ reaches ps f.slot.anchor v := fun h => hv (reaches_stay h d)
    have hm : ¬ reaches ps f.slot.anchor (matchingMate d v) := fun h =>
      hv (mate_mate d v ▸ reaches_cross h d)
    have hoff := f.afterCnot_off s d (w := v) (fun e => hn (e.symm ▸ ha))
      (fun e => hm (e.symm ▸ ha))
    rw [component_mul, Pi.add_apply, hoff, zero_add]
    have hp : s.component (propagate d P) = act s d (s.component P) := by cases s <;> rfl
    rw [hp]
    exact act_zero _ _ _ _ (hP _ hn) (hP _ hm)

private def layerRoutes (L : ℕ) : Routes L := schedule.foldl extend [Equiv.refl _]

private theorem refl_reaches (w : Wire L) : reaches [Equiv.refl _] w w :=
  ⟨_, List.mem_singleton_self _, rfl⟩

private theorem route_stays (w : Wire L) : reaches (layerRoutes L) w w :=
  reaches_stay (reaches_stay (reaches_stay (reaches_stay (refl_reaches w) _) _) _) _

private theorem finalFrame_off (f : Fault L) (s : Sector) (w : Wire L)
    (hw : ¬ reaches (layerRoutes L) f.slot.anchor w) :
    s.component f.insert.finalFrame w = 0 :=
  frame_cone f s schedule _ _ (refl_reaches _) (fun _ hv =>
    f.prepared_off s (fun e => hv (e.symm ▸ refl_reaches _))) w hw

private theorem output_off (f : Fault L) (s : Sector) (e : Edge L)
    (he : ¬ reaches (layerRoutes L) f.slot.anchor (.inr e)) :
    s.component f.insert.output e = 0 := by
  have hi := f.outputIdle_off s (e := e) (fun h => he (h.symm ▸ route_stays _))
  have hf := finalFrame_off f s (.inr e) he
  simpa only [Insertions.output, component_mul, Pi.add_apply, hi, zero_add, component_data,
    data] using hf

private theorem flip_off (f : Fault L) (a : Anc L)
    (ha : ¬ reaches (layerRoutes L) f.slot.anchor (.inl a)) : f.insert.flip a = 0 := by
  have hi := f.readError_off (a := a) (fun h => ha (h.symm ▸ route_stays _))
  rw [Insertions.flip, Pi.add_apply, hi, zero_add]
  cases a with
  | inl v => exact finalFrame_off f .z _ ha
  | inr u => exact finalFrame_off f .x _ ha

/-- Sixteen possible routes through four matchings. At the next detector one
can stay or traverse one of the four legs of its spatial check. -/
private def detectorRoutes (L : ℕ) : Routes L :=
  layerRoutes L ++ schedule.flatMap (fun d =>
    (layerRoutes L).map (fun p => p.trans (matchingMate d)))

private theorem route_count : (detectorRoutes L).length = 80 := rfl

private theorem layer_sub {u w : Wire L} (h : reaches (layerRoutes L) u w) :
    reaches (detectorRoutes L) u w := by
  obtain ⟨p,hp,eq⟩ := h
  exact ⟨p, List.mem_append_left _ hp, eq⟩

private theorem check_leg {u w : Wire L} (d : Direction) (h : reaches (layerRoutes L) u w) :
    reaches (detectorRoutes L) u (matchingMate d w) := by
  obtain ⟨p,hp,rfl⟩ := h
  have hd : d ∈ schedule := by cases d <;> decide
  exact ⟨_, List.mem_append_right _
    (List.mem_flatMap.mpr ⟨d,hd,List.mem_map_of_mem hp⟩), rfl⟩

private theorem next_off (hL : 2 ≤ L) (f : Fault L) (a : Anc L)
    (ha : ¬ reaches (detectorRoutes L) f.slot.anchor (.inl a)) :
    f.insert.nextDetector hL a = 0 := by
  have hg (d : Direction) (s : Sector) : s.component f.insert.output (partner d a) = 0 := by
    apply output_off
    intro h
    apply ha
    have e := check_leg d h
    simpa [matchingMate] using e
  rw [Insertions.nextDetector, Pi.add_apply, flip_off f a (fun h => ha (layer_sub h)), add_zero,
    syndrome_checks]
  cases a with
  | inl v =>
    change f.insert.output.z (partner .west (.inl v)) + f.insert.output.z (partner .east (.inl v)) +
      (f.insert.output.z (partner .north (.inl v)) +
        f.insert.output.z (partner .south (.inl v))) = 0
    simpa only [Sector.component, add_zero] using congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (hg .west .z) (hg .east .z))
      (congrArg₂ (· + ·) (hg .north .z) (hg .south .z))
  | inr u =>
    change f.insert.output.x (partner .south (.inr u)) +
      f.insert.output.x (partner .north (.inr u)) +
      (f.insert.output.x (partner .east (.inr u)) + f.insert.output.x (partner .west (.inr u))) = 0
    simpa only [Sector.component, add_zero] using congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (hg .south .x) (hg .north .x))
      (congrArg₂ (· + ·) (hg .east .x) (hg .west .x))

/-- Candidate detector wires for a fault anchored at `w`. -/
def detectorNeighborhood (w : Wire L) : Finset (Wire L) :=
  ((detectorRoutes L).map (fun p => p w)).toFinset

/-- Candidate anchors for faults capable of reaching `w`. -/
def detectorSources (w : Wire L) : Finset (Wire L) :=
  ((detectorRoutes L).map (fun p => p.symm w)).toFinset

theorem card_detectorNeighborhood_le (w : Wire L) : (detectorNeighborhood w).card ≤ 80 := by
  simpa [detectorNeighborhood, route_count] using
    (List.toFinset_card_le ((detectorRoutes L).map (fun p => p w)))

theorem card_detectorSources_le (w : Wire L) : (detectorSources w).card ≤ 80 := by
  simpa [detectorSources, route_count] using
    (List.toFinset_card_le ((detectorRoutes L).map (fun p => p.symm w)))

theorem mem_detectorSources_iff (u w : Wire L) :
    u ∈ detectorSources w ↔ w ∈ detectorNeighborhood u := by
  simp only [detectorSources, detectorNeighborhood, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨p,hp,(p.symm_apply_eq.mp e).symm⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨p,hp,p.symm_apply_eq.mpr e.symm⟩

/-- A nonzero physical detector lies at its round or the following round, on a
check in the finite matching neighborhood of the location's anchor. -/
theorem detectorColumn_locality (hL : 2 ≤ L) (t k : ℕ) (f : Fault L) (a : Anc L)
    (h : detectorColumn hL t f k a ≠ 0) :
    (k = t ∨ k = t+1) ∧ Sum.inl a ∈ detectorNeighborhood f.slot.anchor := by
  constructor
  · by_contra! hn
    exact h (by simp [detectorColumn, hn.1, hn.2])
  · by_contra hn
    have hr : ¬ reaches (detectorRoutes L) f.slot.anchor (.inl a) := by
      simpa [detectorNeighborhood, reaches] using hn
    exact h (by simp [detectorColumn, flip_off f a (fun v => hr (layer_sub v)), next_off hL f a hr])

end Toric.Extraction
