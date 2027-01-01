/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Trace
import FTQCLean.FT.Surface.Factory.Source.Wait

/-!
# Matching child storage to the actual injection ticks

The trace uses each active address once. The entries marked as loads
are exactly the fifteen child labels in consumption order. For each
label, its storage lasts through the sweep of its load tick. Its last
protected state is consumed immediately afterward.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Timing

variable {k : ℕ}

private theorem uniform_length {α : Type} (f : α → List Slot)
    (n : ℕ) (h : ∀ x, (f x).length = n) (l : List α) :
    (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.length_append, h, ih,
      List.length_cons, Nat.mul_succ, add_comm]

theorem slots_length (b : Fin k → ActiveAddr) : (slots b).length = k := by simp [slots]

theorem moves_length (b : MoveAddr → ActiveAddr) : (moves b).length = 33 := by
  rw [moves, List.length_cons, uniform_length _ 8 (fun _ => slots_length _)]
  simp

theorem column_length (u : QRM15Point) : (column u).length = 74 := by
  simp [column, injection, moves_length, slots_length]

theorem check_length (i : Fin 4) : (check i).length = 9 := by
  simp [check, slots_length]

theorem length : schedule.length = 1146 := by
  rw [schedule, List.length_append, uniform_length _ _ column_length,
    uniform_length _ _ check_length]
  simp

private theorem slots_cover (b : Fin k → ActiveAddr) (j : Fin k) :
    b j ∈ (slots b).map Prod.fst := by
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩, rfl⟩

private theorem moves_cover (b : MoveAddr → ActiveAddr) (j : MoveAddr) :
    b j ∈ (moves b).map Prod.fst := by
  rw [moves, List.map_cons, List.map_flatMap]
  rcases j with ⟨⟩ | ⟨i, t⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, by simp, slots_cover _ t⟩)

private theorem injection_cover (b : Fin 8 → ActiveAddr) (u : QRM15Point) (j : Fin 8) :
    b j ∈ (injection b u).map Prod.fst := by
  rw [injection, List.map_cons]
  cases j using Fin.cases with
  | zero => exact List.mem_cons_self
  | succ i => exact List.mem_cons_of_mem _ (slots_cover _ i)

private theorem column_cover (u : QRM15Point) (j : SegmentAddr) :
    Sum.inl (u, j) ∈ (column u).map Prod.fst := by
  rw [column, List.map_append, List.map_append, List.mem_append, List.mem_append]
  rcases j with j | j | j
  · exact Or.inl (moves_cover _ j)
  · exact Or.inr (Or.inl (injection_cover _ _ j))
  · exact Or.inr (Or.inr (moves_cover _ j))

private theorem check_cover (i : Fin 4) (j : Fin 8 ⊕ Unit) :
    Sum.inr (i, j) ∈ (check i).map Prod.fst := by
  rw [check, List.map_append, List.mem_append]
  rcases j with j | ⟨⟩
  · exact Or.inl (slots_cover _ j)
  · simp

theorem cover (i : ActiveAddr) : i ∈ schedule.map Prod.fst := by
  rw [schedule, List.map_append, List.map_flatMap, List.map_flatMap, List.mem_append]
  rcases i with ⟨u, j⟩ | ⟨u, j⟩
  · exact Or.inl (List.mem_flatMap.mpr ⟨u, by simp, column_cover _ _⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨u, by simp, check_cover _ _⟩)

theorem nodup : (schedule.map Prod.fst).Nodup := by
  classical
  have full : (schedule.map Prod.fst).toFinset = univ := by
    ext i
    simp [cover i]
  rw [List.nodup_iff_length_dedup_eq, ← List.card_toFinset, full,
    card_univ, active_card, List.length_map, length]

private theorem slots_children (b : Fin k → ActiveAddr) :
    (slots b).filterMap Prod.snd = [] := by simp [slots, List.filterMap_map]

private theorem moves_children (b : MoveAddr → ActiveAddr) :
    (moves b).filterMap Prod.snd = [] := by
  simp [moves, List.filterMap_flatMap, slots_children]

theorem children : schedule.filterMap Prod.snd = (univ : Finset QRM15Point).toList.reverse := by
  have h (u : QRM15Point) : (column u).filterMap Prod.snd = [u] := by
    simp [column, injection, moves_children, slots_children]
  have g (i : Fin 4) : (check i).filterMap Prod.snd = [] := by simp [check, slots_children]
  simp [schedule, List.filterMap_flatMap, h, g]

def loadPort (u : QRM15Point) : ActiveAddr := .inl (u, .inr (.inl 0))

theorem release_at (u : QRM15Point) :
    ∃ l r : List Slot, schedule = l ++ (loadPort u, some u) :: r ∧
      l.length + 1 = Hold.delay u := by
  obtain ⟨s, t, h⟩ := List.mem_iff_append.mp (show u ∈ (univ : Finset QRM15Point).toList by simp)
  let a := moves (fun j => .inl (u, .inl j))
  let rem := slots (fun j : Fin 7 => .inl (u, .inr (.inl j.succ))) ++
    moves (fun j => .inl (u, .inr (.inr j)))
  refine ⟨t.reverse.flatMap column ++ a,
    rem ++ s.reverse.flatMap column ++ (univ : Finset (Fin 4)).toList.reverse.flatMap check,
    ?_, ?_⟩
  · rw [schedule, h, List.reverse_append, List.reverse_cons, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton]
    simp only [column, injection, List.append_assoc, List.cons_append, loadPort, a, rem]
  · rw [List.length_append, uniform_length _ _ column_length, List.length_reverse,
      Hold.delay_at u _ _ h]
    have ha : a.length = 33 := moves_length _
    omega

end Timing

end LatticeSurgery.Seam.Parallel.Register.Factory
