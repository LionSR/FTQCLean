/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Tableau

/-!
# Peak workspace at the layer where it is actually occupied
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def occupancy (s : Multiset (Node G J E)) (k : ℕ) : ℕ :=
  ((s.filter (fun p => p.1 = k)).map pinCount).sum

theorem singleton_layer (u : Net G J A B) (ht : u.ticks = 1)
    (t : ℕ) (z : A → Tip G J E) (k : ℕ) :
    occupancy (diagram u t z).2 k = if k = t then u.space else 0 := by
  unfold occupancy
  have hn (p) (h : p ∈ (diagram u t z).2) : p.1 = t := by
    have e := record_bounds u t z p h
    omega
  split
  next e =>
    subst k
    rw [Multiset.filter_eq_self.mpr hn]
    exact (slice_resources u ht t z).2.symm
  next e =>
    have h (p) (hp : p ∈ (diagram u t z).2) : p.1 ≠ k :=
      (hn p hp) ▸ (Ne.symm e)
    rw [Multiset.filter_eq_nil.mpr h, Multiset.map_zero, Multiset.sum_zero]

theorem next_occupancy (u : Net G J A B) (v : Net G J B C) (hu : u.ticks = 1)
    (t : ℕ) (z : A → Tip G J E) (k : ℕ) :
    occupancy (diagram (u.thenDo v) t z).2 k =
      if k = t then u.space
      else occupancy (diagram v (t + 1) (diagram u t z).1).2 k := by
  split
  next e =>
    subst k
    rw [occupancy, front_tick u v hu]
    exact (slice_resources u hu t z).2.symm
  next e =>
    have h := singleton_layer u hu t z k
    rw [ite_eq_right e] at h
    unfold occupancy at h ⊢
    rw [diagram, hu, Multiset.filter_add, Multiset.map_add, Multiset.sum_add, h, zero_add]

theorem peak_workspace (u : Rows G J A B) (f : J → L) (t : ℕ) (z : A → Tip G L E) :
    (∀ k, occupancy (diagram (u.net.index f) t z).2 k ≤ u.net.space) ∧
    ∃ k < t + u.net.ticks, t ≤ k ∧ occupancy (diagram (u.net.index f) t z).2 k = u.net.space := by
  induction u generalizing t with
  | last u hu =>
    have h := singleton_layer (u.index f) ((u.ticks_index f).trans hu) t z
    simp only [Rows.net, h, Net.space_index, hu]
    exact ⟨fun k => by split <;> omega, t, by omega, le_rfl, ite_eq_left rfl⟩
  | cons u hu v hv =>
    have h := next_occupancy (u.index f) (v.net.index f)
      ((u.ticks_index f).trans hu) t z
    obtain ⟨a, j, hj, hn, he⟩ := hv (t + 1) (diagram (u.index f) t z).1
    simp only [Rows.net, Net.index, h, Net.space_index, Net.ticks, hu, Net.space]
    constructor
    · intro k
      split
      · exact le_max_left _ _
      exact (a k).trans (le_max_right _ _)
    rcases le_total v.net.space u.space with e | e
    · exact ⟨t, by omega, le_rfl, by rw [ite_eq_left rfl, max_eq_left e]⟩
    exact ⟨j, by omega, by omega, by rw [ite_eq_right (by omega), he, max_eq_right e]⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
