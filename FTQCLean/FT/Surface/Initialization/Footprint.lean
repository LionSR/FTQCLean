/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Components

/-!
# Footprints on the last layer of a preparation

Take one more noisy scan than the patch has data qubits. For a
cluster smaller than the patch there is a round among the last
s + 1 with no report error in this cluster. We will cut there.
A cluster as large as the patch can pay for the entire output.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open FrameDem

namespace EndLayer

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] {T : ℕ}

def late (T s : ℕ) (i : Fin (T + 2)) : Prop := T + 1 ≤ i.val + 4 * (s + 1) ^ 2

instance (T s : ℕ) : DecidablePred (late T s) := fun i => Nat.decLe (T + 1)
  (i.val + 4 * (s + 1) ^ 2)

def foot (C : Finset (Fault P Q T)) : Finset P :=
  if Fintype.card P ≤ C.card then univ
  else (C.toLeft.filter fun a => late T C.card a.1).image Prod.snd

omit [Fintype Q] [DecidableEq Q] in
theorem size (C : Finset (Fault P Q T)) : (foot C).card ≤ C.card := by
  unfold foot
  split
  · simpa
  exact card_image_le.trans ((card_filter_le _ _).trans card_toLeft_le)

def roots (Q : Type) [Fintype Q] [DecidableEq Q] (T : ℕ) (p : P) (s : ℕ) : Finset (Fault P Q T) :=
  if Fintype.card P ≤ s then univ
  else (univ.filter (late T s)).image fun i => Sum.inl (i, p)

theorem hit (p : P) (C : Finset (Fault P Q T)) (h : p ∈ foot C) :
    ∃ v ∈ roots Q T p C.card, v ∈ C := by
  unfold roots foot at *
  split at h
  · rename_i he
    simp only [he, ↓reduceIte]
    have pos := Fintype.card_pos_iff.mpr (show Nonempty P from ⟨p⟩)
    obtain ⟨v, hv⟩ := card_pos.mp (pos.trans_le he)
    exact ⟨v, mem_univ _, hv⟩
  · rename_i he
    simp only [he, ↓reduceIte]
    obtain ⟨⟨i, u⟩, hu, rfl⟩ := mem_image.mp h
    obtain ⟨a, b⟩ := mem_filter.mp hu
    exact ⟨_, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, b⟩, rfl⟩, mem_toLeft.mp a⟩

omit [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] in
theorem late_count (T s : ℕ) :
    (univ.filter (late T s)).card ≤ 4 * (s + 1) ^ 2 + 1 := by
  rw [← card_range (4 * _ + 1)]
  apply card_le_card_of_injOn (fun i : Fin (T + 2) => T + 1 - i.val)
  · intro i hi
    have h : T + 1 ≤ i.val + 4 * (s + 1) ^ 2 := (mem_filter.mp hi).2
    apply mem_range.mpr
    change T + 1 - i.val < _
    omega
  intro i _ j _ h
  change T + 1 - i.val = T + 1 - j.val at h
  exact Fin.ext (by omega)

theorem bound (checks : Fintype.card Q ≤ Fintype.card P) (time : T ≤ Fintype.card P)
    (p : P) (s : ℕ) (hs : 0 < s) : (roots Q T p s).card ≤ 32 ^ s := by
  have big : 8 * (s + 1) ^ 2 ≤ 32 ^ s := by
    have h : s + 1 ≤ 2 ^ s := Nat.lt_two_pow_self
    have e : (s + 1) ^ 2 ≤ 4 ^ s := by
      refine (Nat.pow_le_pow_left h 2).trans_eq ?_
      rw [← pow_mul, mul_comm, pow_mul]
      rfl
    rw [show (32 : ℕ) = 8 * 4 by decide, mul_pow]
    exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by decide : 0 < 8) hs) e
  refine le_trans ?_ big
  unfold roots
  split
  · rename_i h
    rw [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    have a := time.trans h
    have b := checks.trans h
    refine (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right a 2) h)
      (Nat.mul_le_mul (Nat.add_le_add_right a 1) b)).trans ?_
    nlinarith
  exact card_image_le.trans ((late_count T s).trans (by nlinarith))

def shadow (P Q : Type) [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (checks : Fintype.card Q ≤ Fintype.card P) : Shadow (Fault P Q (Fintype.card P)) P where
  foot := foot
  roots := roots Q _
  size := size
  bound := bound checks le_rfl
  hit := hit

omit [DecidableEq P] [DecidableEq Q] in
theorem quiet {g : Fault P Q T → F2} (h : (F2.support g).card ≤ T) :
    ∃ i : Fin (T + 1), flip g i = 0 ∧ T ≤ i.val + (F2.support g).card := by
  classical
  let C := F2.support g
  let I (j : Fin (C.card + 1)) : Fin (T + 1) := ⟨T - j.val, by omega⟩
  by_contra! bad
  have exists_site (j : Fin (C.card + 1)) : ∃ c : Q, (I j, c) ∈ C.toRight := by
    have ne : flip g (I j) ≠ 0 := fun e => (bad _ e).not_ge (by
      change T ≤ T - j.val + C.card
      omega)
    by_contra! hn
    apply ne
    exact funext fun c => not_ne_iff.mp fun a => hn c (mem_toRight.mpr (F2.mem_support.mpr a))
  choose c hc using exists_site
  have le : Fintype.card (Fin (C.card + 1)) ≤ Fintype.card C.toRight := by
    apply Fintype.card_le_of_injective (fun j => (⟨_, hc j⟩ : C.toRight))
    intro i j he
    have eq := congrArg (fun a : C.toRight => a.val.1.val) he
    change T - i.val = T - j.val at eq
    change C.card ≤ T at h
    exact Fin.ext (by omega)
  rw [Fintype.card_fin, Fintype.card_coe] at le
  exact Nat.not_succ_le_self _ (le.trans card_toRight_le)

end EndLayer

end LatticeSurgery.Seam.Parallel.Initialization
