/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.SurfaceLineLoss

/-!
# Short bends of the open surface code

A single syndrome defect on a repetition chain has precisely two
preimages, a prefix and the complementary suffix. Thus every bend
runs along two adjacent rows and has a uniquely specified change of
row once the corner and the initial row are given.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch

variable {m n a b d t : ℕ}
  {e : Qubit m n ≃ Qubit a b} {X Y W : Finset (Qubit a b)}

/-- An oriented nearest-neighbour edge of the first chain together
with a cut in the second. -/
@[ext] structure Turn (m n : ℕ) where
  r : Fin m
  up : Bool
  s : Fin n
  deriving DecidableEq

/-- Select one endpoint of a nearest-neighbour edge. -/
def endpoint (r : Fin m) (up : Bool) : Fin (m + 1) := if up then r.succ else r.castSucc

theorem flip_ne (r : Fin m) (up : Bool) : endpoint r up ≠ endpoint r (!up) := by
  cases up <;> simp [endpoint, Fin.ext_iff]

theorem adjacent (r : Fin m) (up : Bool) (i : Fin (m + 1)) :
    openRepCheck m r i ≠ 0 ↔ i = endpoint r up ∨ i = endpoint r (!up) := by
  cases up <;> simp [openRepCheck, endpoint, Fin.ext_iff, or_comm] <;> tauto

namespace Turn

def row (T : Turn m n) (j : Fin (n + 1)) : Fin (m + 1) :=
  if j ≤ T.s.castSucc then endpoint T.r T.up else endpoint T.r (!T.up)

def site (T : Turn m n) (e : Qubit m n ≃ Qubit a b) (j : Fin (n + 1)) : Qubit a b :=
  e (.inl (T.row j, j))

def corner (T : Turn m n) (e : Qubit m n ≃ Qubit a b) : Qubit a b :=
  e (.inr (T.r, T.s))

def sites (T : Turn m n) (e : Qubit m n ≃ Qubit a b) (C : Finset (Fin (n + 1))) :=
  C.image (T.site e)

def path (T : Turn m n) (e : Qubit m n ≃ Qubit a b) :=
  insert (T.corner e) (T.sites e univ)

private def front (s : Fin n) (j : Fin (n + 1)) : F2 := if j ≤ s.castSucc then 1 else 0
private def back (s : Fin n) (j : Fin (n + 1)) : F2 := if j ≤ s.castSucc then 0 else 1

private theorem front_add (s : Fin n) : front s + back s = 1 := by
  funext j
  by_cases h : j ≤ s.castSucc <;> simp [front, back, h]

private theorem front_check (s : Fin n) :
    openRepCheck n *ᵥ front s = Pi.single s 1 := by
  funext i
  rw [openRepCheck_mulVec_apply, Pi.single_apply]
  rcases lt_trichotomy i s with h | rfl | h
  · simp [front, h.ne, h.le, h, CharTwo.add_self_eq_zero]
  · simp [front]
  · simp [front, h.ne', h.not_ge, h.le]

private theorem back_check (s : Fin n) :
    openRepCheck n *ᵥ back s = Pi.single s 1 := by
  have h := (repetition_kernel (ofCheck_openRepCheck_eq_span n) (front s + back s)).mpr
    (.inr (front_add _))
  rw [mulVec_add, front_check] at h
  exact (add_left_cancel (h.trans (show (0 : Fin n → F2) = Pi.single s 1 + Pi.single s 1 from
    funext fun _ => (CharTwo.add_self_eq_zero _).symm)))

private theorem front_or_back (D : Bend (openRepCheck m) (openRepCheck n) d) (hd : 0 < d) :
    n + 1 = d ∧ ((D.x = front D.s ∧ D.y = back D.s) ∨
                 (D.x = back D.s ∧ D.y = front D.s)) := by
  have hall : D.x + D.y = 1 := by
    refine ((repetition_kernel (ofCheck_openRepCheck_eq_span n) _).mp D.check).resolve_left ?_
    intro h
    have hw := D.weight
    rw [h, hammingNorm_zero] at hw
    omega
  constructor
  · have hw := D.weight
    rw [hall] at hw
    simpa [hammingNorm] using hw
  have h0 : openRepCheck n *ᵥ (D.x - front D.s) = 0 := by
    rw [mulVec_sub, D.leftCheck, front_check, sub_self]
  rcases (repetition_kernel (ofCheck_openRepCheck_eq_span n) _).mp h0 with h | h
  · have hx := sub_eq_zero.mp h
    rw [hx, ← front_add D.s] at hall
    exact .inl ⟨hx, add_left_cancel hall⟩
  · have hy : D.y = front D.s := by
      apply add_left_cancel (a := D.x)
      rw [hall, ← h]
      exact funext fun _ => CharTwo.sub_eq_add _ _
    rw [hy, add_comm D.x, ← front_add D.s] at hall
    exact .inr ⟨add_left_cancel hall, hy⟩

private theorem mem_path (T : Turn m n) {q : Qubit a b} :
    q ∈ T.path e ↔ q = T.corner e ∨
      (∃ j, e (.inl (endpoint T.r T.up, j)) = q ∧ front T.s j ≠ 0) ∨
      (∃ j, e (.inl (endpoint T.r (!T.up), j)) = q ∧ back T.s j ≠ 0) := by
  simp only [path, mem_insert, sites, mem_image, mem_univ, true_and, site, row]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨j, h⟩
    by_cases hj : j ≤ T.s.castSucc
    · exact .inl ⟨j, by simpa [hj] using h, by simp [front, hj]⟩
    · exact .inr ⟨j, by simpa [hj] using h, by simp [back, hj]⟩
  · rintro (⟨j, rfl, hj⟩ | ⟨j, rfl, hj⟩)
    · have h : j ≤ T.s.castSucc := by simpa [front] using hj
      exact ⟨j, by simp [h]⟩
    · have h : ¬ j ≤ T.s.castSucc := fun h => hj (by simp [back, h])
      exact ⟨j, by simp [h]⟩

private def toBend (T : Turn m n) : Bend (openRepCheck m) (openRepCheck n) (n + 1) where
  a := endpoint T.r T.up
  b := endpoint T.r (!T.up)
  r := T.r
  s := T.s
  x := front T.s
  y := back T.s
  ne := flip_ne _ _
  active := mem_activeSites.mp (by rw [active]; exact mem_univ _)
  edge := adjacent _ _
  leftCheck := front_check _
  rightCheck := back_check _
  apart j h := by simp [front] at h; simp [back, h]
  weight := by rw [front_add]; simp [hammingNorm]

private theorem exists_path (D : Bend (openRepCheck m) (openRepCheck n) d) (hd : 0 < d)
    (e : Qubit m n ≃ Qubit a b) : n + 1 = d ∧ ∃ T : Turn m n, D.path e = T.path e := by
  obtain ⟨hl, h⟩ := front_or_back D hd
  have hp : ∃ up, D.a = endpoint D.r up ∧ D.b = endpoint D.r (!up) := by
    have ha := (adjacent D.r false _).mp ((D.edge _).mpr (.inl rfl))
    have hb := (adjacent D.r false _).mp ((D.edge _).mpr (.inr rfl))
    rcases ha with h | h <;> rcases hb with k | k
    · exact (D.ne (h.trans k.symm)).elim
    · exact ⟨false, h, k⟩
    · exact ⟨true, h, k⟩
    · exact (D.ne (h.trans k.symm)).elim
  obtain ⟨up, ha, hb⟩ := hp
  refine ⟨hl, ?_⟩
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨⟨D.r, up, D.s⟩, ?_⟩
    ext q
    rw [D.mem_path, mem_path, Bend.OnSegment, hx, hy, ha, hb]
    rfl
  · refine ⟨⟨D.r, !up, D.s⟩, ?_⟩
    ext q
    simp only [D.mem_path, mem_path, Bend.OnSegment, hx, hy, ha, hb, Bool.not_not]
    exact or_congr Iff.rfl or_comm

theorem bendIn_iff (hd : 0 < d) :
    BendIn (openRepCheck m) (openRepCheck n) d e W ↔
      n + 1 = d ∧ ∃ T : Turn m n, T.path e ⊆ W := by
  constructor
  · rintro ⟨D, h⟩
    obtain ⟨hl, T, he⟩ := exists_path D hd e
    exact ⟨hl, T, he ▸ (D.path_subset_iff.mpr h : D.path e ⊆ W)⟩
  · rintro ⟨rfl, T, h⟩
    refine ⟨T.toBend, T.toBend.path_subset_iff.mp ?_⟩
    have he : T.toBend.path e = T.path e := by
      ext q
      rw [Bend.mem_path, mem_path]
      rfl
    exact he.symm ▸ h

end Turn

end HGP.OpenPatch
