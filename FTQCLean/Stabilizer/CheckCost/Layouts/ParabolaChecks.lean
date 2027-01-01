/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.AffineTriangles
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Nat.Log

/-!
# Translation families of balanced large sites

Embed three Pauli classes on the parabola `(x,x²)` over a finite
field of characteristic three. A nonzero difference of two such
points determines the ordered pair. Thus distinct translates meet
in at most one row. The remaining sites are the affine triangles
in the union of the complete tripartite graphs.
-/

open Finset Function

namespace Symp.Checks.Classes

variable {K : Type*} [Field K]

/-- One translate in the plane. -/
def arc (v : K × K) : K ↪ K × K where
  toFun x := (x, x ^ 2) + v
  inj' := fun _ _ h => (Prod.mk.inj (add_right_cancel h)).1

theorem arc_translate (v w : K × K) (x : K) : arc v x + w = arc (v + w) x :=
  add_assoc _ _ _

variable [DecidableEq K]

/-- The family of large sites. -/
def orbit (P : Classes K) (v : K × K) := P.map (arc v)

theorem shift (P : Classes K) {x y : K × K} (hh : Linked (orbit P) x y) (v : K × K) :
    Linked (orbit P) (x + v) (y + v) := by
  obtain ⟨u, hu⟩ := hh
  obtain ⟨hx, hy, _⟩ := (orbit P u).inside hu
  rw [orbit, active_map] at hx hy
  obtain ⟨a, _, rfl⟩ := mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := mem_map.mp hy
  rw [orbit, adj_map] at hu
  exact ⟨u + v, by rw [arc_translate, arc_translate, orbit, adj_map]; exact hu⟩

variable [CharP K 3]

omit [DecidableEq K] in
theorem exponent_three (x : K) : x + x + x = 0 := by
  have hh : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  calc
    _ = 3 * x := by ring
    _ = 0 := by rw [hh, zero_mul]

/-- A nonzero difference determines both coordinates on the
parabola. In particular distinct translates have no common pair. -/
theorem orbit_linear (P : Classes K) : Linear (orbit P) := by
  intro v w x y hn hx hy hx' hy'
  rw [orbit, active_map] at hx hy hx' hy'
  obtain ⟨a, _, ha⟩ := mem_map.mp hx
  obtain ⟨b, _, hb⟩ := mem_map.mp hy
  obtain ⟨c, _, hc⟩ := mem_map.mp hx'
  obtain ⟨d, _, hd⟩ := mem_map.mp hy'
  have hne : a ≠ b := by rintro rfl; exact hn (ha.symm.trans hb)
  have h₁ := ha.trans hc.symm
  have h₂ := hb.trans hd.symm
  have h₃ : (a, a ^ 2) - (b, b ^ 2) = (c, c ^ 2) - (d, d ^ 2) := by
    change (a, a ^ 2) + v = (c, c ^ 2) + w at h₁
    change (b, b ^ 2) + v = (d, d ^ 2) + w at h₂
    rw [← add_sub_add_right_eq_sub _ _ v, h₁, h₂, add_sub_add_right_eq_sub]
  have h₄ : a - b = c - d := congrArg Prod.fst h₃
  have h₅ : a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2 := congrArg Prod.snd h₃
  have h₆ : a + b = c + d := by
    rw [sq_sub_sq, sq_sub_sq, ← h₄] at h₅
    exact mul_right_cancel₀ (sub_ne_zero.mpr hne) h₅
  have he : a = c := by
    have ht : (2 : K) ≠ 0 := by
      simpa using (mt (CharP.cast_eq_zero_iff K 3 2).mp (by decide))
    apply mul_left_cancel₀ ht
    linear_combination h₆ + h₄
  subst c
  exact add_left_cancel h₁

/-- All translates of a prescribed local pattern, resolved by
triangles on the same plane of row labels. -/
theorem orbit_resolution (P : Classes K) :
    ∃ T : Tri (orbit P) → Classes (K × K),
      Resolution (orbit P) T #P.a #P.b #P.c := by
  apply resolve _ (orbit_linear P) _ (shift P)
  · intro v
    simp [orbit, map]
  intro v
  exact Prod.ext (exponent_three v.1) (exponent_three v.2)

omit [DecidableEq K] [CharP K 3] [Field K] in
/-- Select three classes of given sizes. -/
theorem select [Fintype K] {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : a + b + c ≤ Fintype.card K) :
    ∃ P : Classes K, #P.a = a ∧ #P.b = b ∧ #P.c = c := by
  let I := Fin a ⊕ Fin b ⊕ Fin c
  have h : Fintype.card I ≤ Fintype.card K := by simpa [I, add_assoc] using hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let A := (univ : Finset (Fin a)).map (Function.Embedding.inl : Fin a ↪ I)
  let B : Finset (Fin b ⊕ Fin c) := (univ : Finset (Fin b)).map Function.Embedding.inl
  let C : Finset (Fin b ⊕ Fin c) := (univ : Finset (Fin c)).map Function.Embedding.inr
  let f : Fin b ⊕ Fin c ↪ I := Function.Embedding.inr
  have h₁ : #A = a := by simp [A]
  have h₂ : #B = b := by simp [B]
  have h₃ : #C = c := by simp [C]
  let Q : Classes I :=
    ⟨A, B.map f, C.map f, Finset.disjoint_map_inl_map_inr _ _, Finset.disjoint_map_inl_map_inr _ _,
      (disjoint_map _).mpr (Finset.disjoint_map_inl_map_inr _ _),
      card_pos.mp (by omega), (card_pos.mp (show 0 < #B by omega)).map,
      (card_pos.mp (show 0 < #C by omega)).map⟩
  exact ⟨Q.map e, by simp [Q, map, h₁, h₂, h₃]⟩

end Symp.Checks.Classes
