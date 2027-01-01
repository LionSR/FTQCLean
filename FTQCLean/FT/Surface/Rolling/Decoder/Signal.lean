/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Calendar

/-!
# Predetermined readout addresses and the resulting signal

The schedule selects locations, independently of the support.
Several hits in a block are allowed. For a solve in the block,
every visible report has either zero or exactly its designated
increment, even if the solve extends past the block.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {Q : Type} {T : ℕ} (b d n : ℕ) (u : ℕ → Q → F2)
    (f : Fin (T + 1) → Q → Prop)

def Selected (j : Fin (T + 1)) (c : Q) : Prop :=
  ∃ k < n, j ∈ box T b d k ∧ u k c = 1

open Classical in
noncomputable def pulse (j : Fin (T + 1)) (c : Q) : F2 :=
  if Selected b d n u j c ∧ f j c then 1 else 0

def Covers : Prop :=
  ∀ k < n, ∃ j ∈ box T b d k, ∃ c, u k c = 1 ∧ f j c

theorem off (j : Fin (T + 1)) (hj : tick b d n ≤ j.val) :
    pulse b d n u f j = 0 := by
  funext c
  apply ite_eq_right
  rintro ⟨⟨k,hk,g,_⟩,_⟩
  exact (not_le_of_gt (mem_filter.mp g).2.2)
    ((tick_mono (Nat.succ_le_of_lt hk)).trans hj)

variable [DecidableEq Q] {k : ℕ} {i : Fin (T + 2)} {j : Fin (T + 1)}

theorem signal (hk : k < n) (anchored : ∃ c, u k = Pi.single c 1)
    (lo : tick b d k ≤ i.val) (hi : i.val < tick b d (k + 1))
    (view : j ∈ visible T i.val b) :
    pulse b d n u f j = 0 ∨ pulse b d n u f j = u k := by
  obtain ⟨c,hc⟩ := anchored
  have same (a : Q) :
      Selected b d n u j a ↔ j ∈ box T b d k ∧ a = c := by
    constructor
    · rintro ⟨l,_,g,h⟩
      have := isolate lo hi view g
      subst l
      rw [hc] at h
      exact ⟨g, by by_contra ne; simp [Pi.single_eq_of_ne ne] at h⟩
    rintro ⟨g,rfl⟩
    exact ⟨k,hk,g,by rw [hc, Pi.single_eq_same]⟩
  by_cases hit : j ∈ box T b d k ∧ f j c
  · right
    rw [hc]
    funext a
    by_cases h : a = c
    · subst a
      simp [pulse, same, hit.1, hit.2]
    simp [pulse, same, h]
  left
  funext a
  apply ite_eq_right
  rw [same]
  rintro ⟨⟨g,rfl⟩,h⟩
  exact hit ⟨g,h⟩

theorem hit_signal (hk : k < n) (anchored : ∃ c, u k = Pi.single c 1)
    (hj : j ∈ box T b d k) {c : Q} (hc : u k c = 1) (hf : f j c) :
    pulse b d n u f j = u k := by
  obtain ⟨lo,hi⟩ := (mem_filter.mp hj).2
  have s := signal b d n u f (i := j.castSucc) (j := j) hk anchored
    (by simp only [Fin.val_castSucc]; omega) hi
    (mem_filter.mpr ⟨mem_univ _,le_rfl,by simp only [Fin.val_castSucc]; omega⟩)
  refine s.resolve_left fun a => one_ne_zero (α := F2) ?_
  have e : pulse b d n u f j c = 1 := ite_eq_left ⟨⟨k,hk,hj,hc⟩,hf⟩
  exact e.symm.trans (congrFun a c)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
