/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Elapsed

/-!
# Chronological positions inside a distillation round

The order comes from the executable program. Its 1,146 distinct
instructions have fixed indices, independent of outcomes. Every
child is stored through the end of its load instruction.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Calendar

noncomputable def sequence := Timing.schedule.map Prod.fst

theorem length : sequence.length = 1146 := by
  rw [sequence, List.length_map, Timing.length]

noncomputable def slots : Fin sequence.length ≃ ActiveAddr :=
  Equiv.ofBijective sequence.get
    ⟨Timing.nodup.injective_get, fun x => List.mem_iff_get.mp (Timing.cover x)⟩

noncomputable def index (a : ActiveAddr) : Fin 1146 :=
  (slots.symm a).cast length

theorem index_unique : Function.Injective index :=
  (finCongr length).injective.comp slots.symm.injective

theorem position (l r : List Timing.Slot) (a : ActiveAddr) (u : Option QRM15Point)
    (eq : Timing.schedule = l ++ (a, u) :: r) : (index a).val = l.length := by
  have lt : l.length < sequence.length := by
    rw [sequence, List.length_map, eq, List.length_append, List.length_cons]
    omega
  let i : Fin sequence.length := ⟨l.length, lt⟩
  have hit : slots i = a := by
    unfold sequence at lt
    change (Timing.schedule.map Prod.fst)[l.length] = a
    rw [List.getElem_map]
    simp [eq, List.getElem_append_right]
  change (slots.symm a).val = _
  rw [← hit, Equiv.symm_apply_apply]

noncomputable def atPort : Addr → Fin 1146
  | .inl (a, _) => index a
  | .inr (_, i) => i

theorem active (a : ActiveAddr) (i : Fin 4) : atPort (.inl (a, i)) = index a := rfl

theorem standby (u : QRM15Point) (i : Fin (Hold.delay u)) :
    (atPort (Hold.address u i)).val = i.val := rfl

theorem release (u : QRM15Point) : (index (Timing.loadPort u)).val + 1 = Hold.delay u := by
  obtain ⟨l, r, e, h⟩ := Timing.release_at u
  rw [position _ _ _ _ e, h]

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
