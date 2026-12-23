/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Address
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Slide
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Aligned

/-!
# One injection of occupied locations for both old and augmented paths
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

variable {u : Rows G (Fin m) A B} {v : Rows H (Fin n) A B}

theorem ledger (e : Fin n ≃ Fin m) (he : (v.net.events.map e).Perm u.net.events) :
    ∃ r : v.net.Live ↪ u.net.Live, ∀ (F : Finset v.net.Live) (j : Fin n),
      u.flags (F.map r) (e j) = v.flags F j := by
  let r : v.net.Live ↪ u.net.Live :=
    ⟨fun i => ⟨e i.val, List.mem_toFinset.mpr (he.mem_iff.mp
      (List.mem_map.mpr ⟨i.val, List.mem_toFinset.mp i.property, rfl⟩))⟩,
      fun i j h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩
  refine ⟨r, fun F j => ?_⟩
  rw [Rows.flags, Rows.flags, Finset.map_map]
  apply decide_eq_decide.mpr
  rw [mem_map, mem_map]
  exact exists_congr fun i => and_congr_right fun _ => e.injective.eq_iff

/-- The same renaming works on every old and augmented path, with the
actual existentially chosen time cuts on both sides. -/
theorem SameSites.schedule_match [Nonempty Q] {x : Script G A B} {y : Script H A B}
    (h : SameSites x y) (ht : x.Timed) :
    let a := schedule x ht
    let b := schedule y (h.timed ht)
    ∃ r : b.net.Live ↪ a.net.Live, ∀ F L,
      Permitted a (a.flags (F.map r)) L ↔ Permitted b (b.flags F) L := by
  intro a b
  obtain ⟨e, hp⟩ := h.placed
  have ha : Reorders (Script.place x le_rfl) a.net := Net.timeline_spec _ _
  have hb : Reorders (Script.place y le_rfl) b.net := Net.timeline_spec _ _
  obtain ⟨_, hz, hk⟩ := hp.reorder ha
  obtain ⟨t, rfl, hm⟩ := align a hk
  have he : (b.net.events.map e).Perm a.net.events := by
    refine (hb.events.symm.map e).trans ?_
    rw [← Net.events_index, hk.events]
    exact hz.events
  obtain ⟨r, hr⟩ := ledger (u := a) (v := b) e he
  refine ⟨r, fun F L => (hm _ _).trans ?_⟩
  exact slide e hz hb (Script.place_once _ _) _ _ (hr F) L

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
