/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Visible

/-!
# A schedule fixed before drawing faults

Each stage reserves d possible readout faults after a gap of b.
Thus no solve begun before the stage can see its first pulse.
Consecutive stages cost b + d reports and the whole schedule
fits in the ordinary preparation time of the square patch.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {T b d n k l : ℕ}

def tick (b d k : ℕ) := k * (b + d)

theorem tick_succ : tick b d (k + 1) = tick b d k + b + d := by
  simp [tick, Nat.succ_mul, add_assoc]

theorem tick_mono (h : k ≤ l) : tick b d k ≤ tick b d l :=
  Nat.mul_le_mul_right _ h

theorem fits (h : n + 2 * (b + 2) = d) :
    tick b d n ≤ d ^ 2 := by
  unfold tick
  rw [← h]
  nlinarith

def box (T b d k : ℕ) : Finset (Fin (T + 1)) :=
  univ.filter (fun j => tick b d k + b ≤ j.val ∧ j.val < tick b d (k + 1))

theorem box_card (endTime : tick b d (k + 1) ≤ T + 1) :
    (box T b d k).card = d := by
  let emb : Fin (T + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have e : (box T b d k).map emb = Ico (tick b d k + b) (tick b d (k + 1)) := by
    ext j
    constructor
    · intro h
      obtain ⟨u,v,rfl⟩ := mem_map.mp h
      exact mem_Ico.mpr (mem_filter.mp v).2
    intro h
    obtain ⟨u,v⟩ := mem_Ico.mp h
    exact mem_map.mpr ⟨⟨j,lt_of_lt_of_le v endTime⟩,
      mem_filter.mpr ⟨mem_univ _, u,v⟩, rfl⟩
  rw [← card_map (f := emb), e, Nat.card_Ico, tick_succ]
  omega

theorem isolate {i : Fin (T + 2)} {j : Fin (T + 1)}
    (lo : tick b d k ≤ i.val) (hi : i.val < tick b d (k + 1))
    (view : j ∈ visible T i.val b) (hit : j ∈ box T b d l) : l = k := by
  obtain ⟨u,v⟩ := (mem_filter.mp view).2
  obtain ⟨x,y⟩ := (mem_filter.mp hit).2
  rcases lt_trichotomy l k with h|h|h
  · have : tick b d (l + 1) ≤ tick b d k := tick_mono h
    omega
  · exact h
  have : tick b d (k + 1) ≤ tick b d l := tick_mono h
  omega

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
