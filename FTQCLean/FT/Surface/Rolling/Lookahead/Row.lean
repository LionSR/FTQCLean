/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Square

/-!
# One spatial row of the actual square patch

The two complementary pieces have the same single measured
endpoint. Their sum changes the logical bit. Only the last
qubit changes when the growing piece is extended by one.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

variable {m : ℕ}

def left (m a : ℕ) : Qubit m m → F2 :=
  Sum.elim (fun q => if q.1.val = 0 ∧ q.2.val < a then 1 else 0) 0

def right (m a : ℕ) := xL m m + left m a

def detector (j : Fin m) : RZ m m := (0,j)

theorem syndrome (j : Fin m) :
    HZ m m *ᵥ left m (j.val + 1) = Pi.single (detector j) 1 := by
  funext ⟨a,t⟩
  rw [HZ_mulVec_inl _ (fun _ => rfl), openRepCheck_mulVec_apply]
  simp only [left, Sum.elim_inl, Fin.val_castSucc, Fin.val_succ,
    Pi.single_apply, detector, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | rfl | omega

theorem lengths (a : ℕ) (ha : a ≤ m + 1) :
    hammingNorm (left m a) = a ∧ hammingNorm (right m a) = m + 1 - a := by
  let S := univ.filter (fun j : Fin (m + 1) => j.val < a)
  have e : S.card = a := by
    let emb : Fin (m + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have t : S.map emb = range a := by
      ext j
      constructor
      · intro u
        obtain ⟨v,h,rfl⟩ := mem_map.mp u
        exact mem_range.mpr (mem_filter.mp h).2
      intro u
      have h := mem_range.mp u
      exact mem_map.mpr ⟨⟨j,by omega⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
    rw [← card_map (f := emb), t, card_range]
  let emb : Fin (m + 1) ↪ Qubit m m :=
    ⟨fun j => .inl (0,j), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩
  have inside (U : Finset (Fin (m + 1))) (i j : Fin (m + 1)) :
      Sum.inl (i,j) ∈ U.map emb ↔ i = 0 ∧ j ∈ U := by
    constructor
    · intro h
      obtain ⟨t,ht,e⟩ := mem_map.mp h
      have a : ((0 : Fin (m + 1)),t) = (i,j) := Sum.inl.inj e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact ⟨rfl,ht⟩
    rintro ⟨rfl,hj⟩
    exact mem_map.mpr ⟨j,hj,rfl⟩
  have l : F2.support (left m a) = S.map emb := by
    ext q
    rcases q with ⟨i,j⟩|v
    · rw [inside]
      simp [S, left]
    simp [mem_map, emb, left]
  have r : F2.support (right m a) = Sᶜ.map emb := by
    ext q
    rcases q with ⟨i,j⟩|v
    · rw [F2.mem_support, inside]
      by_cases h : i = 0 <;> by_cases k : j.val < a <;>
        simp [S, right, xL, left, h, k, CharTwo.add_self_eq_zero]
      omega
    simp [mem_map, emb, right, xL, left]
  rw [← F2.card_support, ← F2.card_support, l, r, card_map, card_map, card_compl,
    Fintype.card_fin, e]
  exact ⟨rfl,rfl⟩

theorem step (i : Fin (m + 1)) :
    left m i.val + left m (i.val + 1) = Pi.single (.inl (0,i)) 1 := by
  funext q
  rcases q with ⟨a,t⟩|v
  · simp only [Pi.add_apply, left, Sum.elim_inl, Pi.single_apply,
      Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | rfl | omega
  simp [left]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
