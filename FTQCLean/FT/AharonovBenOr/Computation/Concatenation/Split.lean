/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.ChangeOfGates
import FTQCLean.FT.AharonovBenOr.Network.Read.RecursiveReadout

/-!
# A noisy run of two procedures in sequence

The time steps of a composed procedure are chosen once for the whole
procedure. Every noisy run of it is nevertheless a noisy run of the
first part followed by a noisy run of the second, each with its own
time steps, and the numbers of faults add.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C : Ports} {G : Alphabet Q} {J I : Type}

namespace Recast

open Seam

/-- Noisy runs do not depend on the names of the locations, nor on names never used. -/
theorem permitted_names [Nonempty Q] [Countable I] {y : Rows G J A B} {z : Rows G I A B}
    {N : Net G J A B} (i : J ↪ I) (h : Reorders N y.net) (k : Reorders (N.index i) z.net)
    (hn : N.events.Nodup) (a : I → Bool) (L : Transfer Q A B) :
    Permitted z a L ↔ Permitted y (a ∘ i) L := by
  classical
  obtain ⟨c, hc⟩ := exists_injective_nat I
  have hs := reorder_names k c
  rw [Net.index_twice] at hs
  have hp (j : I) : decide (∃ x, c x = c j ∧ a x = true) = a j := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun ⟨x, hx, hy⟩ => hc hx ▸ hy, fun hj => ⟨j, rfl, hj⟩⟩
  refine cuts hs (reorder_names h (c ∘ i)) ?_
    (fun n => decide (∃ x, c x = n ∧ a x = true)) a (a ∘ i) hp (fun j => hp (i j)) L
  rw [Net.events_index]
  exact hn.map (hc.comp i.injective)

theorem permitted_append {t : Rows G J A B} {v : Rows G J B C} {a : J → Bool}
    {L : Transfer Q A C} (h : Permitted (t.append v) a L) :
    ∃ L₁ L₂, Permitted t a L₁ ∧ Permitted v a L₂ ∧ L = L₂.comp L₁ := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨x, y, he⟩ := t.append_cut v a d
  exact ⟨_, _, ⟨x, rfl⟩, ⟨y, rfl⟩, LinearMap.ext he⟩

theorem slot_bijective (u : Script G A B) :
    Function.Bijective (Script.slot u (le_refl u.events.length)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(Script.slot u le_rfl).injective, by rw [(Script.tag u).size, Fintype.card_fin]⟩

theorem schedule_fired (u : Script G A B) (ht : u.Timed) (a : Fin u.events.length → Bool) :
    (schedule u ht).net.fired a =
      (Script.tag u).net.fired (a ∘ Script.slot u le_rfl) := by
  have h : Reorders (Script.place u le_rfl) (schedule u ht).net := Net.timeline_spec _ _
  unfold Net.fired
  rw [← (h.events.filter a).length_eq, Script.place, Net.events_index, List.filter_map,
    List.length_map]

/-- Naming the locations by the script itself gives the same noisy runs. -/
theorem schedule_tag [Nonempty Q] (u : Script G A B) (ht : u.Timed)
    {z : Rows G (Script.tag u).keys A B} (hz : Reorders (Script.tag u).net z.net)
    (a : Fin u.events.length → Bool) (L : Transfer Q A B) :
    Permitted (schedule u ht) a L ↔ Permitted z (a ∘ Script.slot u le_rfl) L :=
  permitted_names (Script.slot u le_rfl) hz (Net.timeline_spec _ _) (Script.tag u).once a L

theorem fired_pair {K : Type} (x : Net G J A B) (y : Net G K B C) (b : J ⊕ K → Bool) :
    ((x.index Sum.inl).thenDo (y.index Sum.inr)).fired b =
      x.fired (b ∘ Sum.inl) + y.fired (b ∘ Sum.inr) := by
  unfold Net.fired
  rw [Net.events, List.filter_append, List.length_append, Net.events_index, Net.events_index,
    List.filter_map, List.filter_map, List.length_map, List.length_map]

/-- Every noisy run of `u` followed by `v` is a noisy run of `u` followed by one of `v`. -/
theorem schedule_split [Nonempty Q] (u : Script G A B) (v : Script G B C)
    (hu : u.Timed) (hv : v.Timed) (a : Fin (u.thenDo v).events.length → Bool)
    {L : Transfer Q A C} (h : Permitted (schedule (u.thenDo v) ⟨hu, hv⟩) a L) :
    ∃ (b : Fin u.events.length → Bool) (c : Fin v.events.length → Bool)
      (L₁ : Transfer Q A B) (L₂ : Transfer Q B C),
      Permitted (schedule u hu) b L₁ ∧ Permitted (schedule v hv) c L₂ ∧ L = L₂.comp L₁ ∧
        (schedule u hu).net.fired b + (schedule v hv).net.fired c =
          (schedule (u.thenDo v) ⟨hu, hv⟩).net.fired a := by
  have timed {A B : Ports} (w : Script G A B) (hw : w.Timed) : (Script.tag w).net.Timed := by
    rwa [← Net.forget_timed, (Script.tag w).erases]
  let x := (Script.tag u).net.timeline (timed u hu)
  let y := (Script.tag v).net.timeline (timed v hv)
  have hx : Reorders (Script.tag u).net x.net := Net.timeline_spec _ _
  have hy : Reorders (Script.tag v).net y.net := Net.timeline_spec _ _
  let K := (Script.tag u).keys ⊕ (Script.tag v).keys
  have name {A B : Ports} {J : Type} (w : Net G J A B) (hw : w.Timed) (f : J → K) :
      (w.index f).Timed := by
    rwa [← Net.forget_timed, Net.forget_index, Net.forget_timed]
  let x' := ((Script.tag u).net.index (Sum.inl : _ → K)).timeline (name _ (timed u hu) _)
  let y' := ((Script.tag v).net.index (Sum.inr : _ → K)).timeline (name _ (timed v hv) _)
  have hx' : Reorders ((Script.tag u).net.index (Sum.inl : _ → K)) x'.net :=
    Net.timeline_spec _ _
  have hy' : Reorders ((Script.tag v).net.index (Sum.inr : _ → K)) y'.net :=
    Net.timeline_spec _ _
  let e : K → Fin (u.thenDo v).events.length := Script.slot (u.thenDo v) le_rfl
  obtain ⟨L₁, L₂, h₁, h₂, rfl⟩ := permitted_append
    ((schedule_tag (u.thenDo v) ⟨hu, hv⟩ (z := x'.append y')
      ((hx'.seq hy').trans (Rows.append_spec _ _)) a L).mp h)
  let p := (Equiv.ofBijective _ (slot_bijective u)).symm
  let q := (Equiv.ofBijective _ (slot_bijective v)).symm
  have hp (k) : p (Script.slot u le_rfl k) = k :=
    (Equiv.ofBijective _ (slot_bijective u)).symm_apply_apply k
  have hq (k) : q (Script.slot v le_rfl k) = k :=
    (Equiv.ofBijective _ (slot_bijective v)).symm_apply_apply k
  have eu : (fun j => a (e (.inl (p j)))) ∘ Script.slot u le_rfl = fun k => a (e (.inl k)) :=
    funext fun k => by simp only [Function.comp_apply, hp]
  have ev : (fun j => a (e (.inr (q j)))) ∘ Script.slot v le_rfl = fun k => a (e (.inr k)) :=
    funext fun k => by simp only [Function.comp_apply, hq]
  refine ⟨fun j => a (e (.inl (p j))), fun j => a (e (.inr (q j))), L₁, L₂, ?_, ?_, rfl, ?_⟩
  · rw [schedule_tag u hu hx, eu]
    exact (permitted_names ⟨Sum.inl, Sum.inl_injective⟩ hx hx' (Script.tag u).once _ _).mp h₁
  · rw [schedule_tag v hv hy, ev]
    exact (permitted_names ⟨Sum.inr, Sum.inr_injective⟩ hy hy' (Script.tag v).once _ _).mp h₂
  refine Eq.trans ?_ (schedule_fired (u.thenDo v) ⟨hu, hv⟩ a).symm
  rw [schedule_fired, schedule_fired, eu, ev]
  exact (fired_pair (Script.tag u).net (Script.tag v).net fun k => a (e k)).symm

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
