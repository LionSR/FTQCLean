/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Tiles

/-!
# Actual loader and decoder panels are parallel copies
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Tiling

def rowMap (S : Ports) (f : B → X) (x : grid B S) : X × S := (f x.1, x.2)

theorem unit_tile (R : Net G (Fin m) S S) (tag : one → Fin m → J) (f : one → X) :
    Tiling R X {f ()} (Panel.single R tag).net
      (rowMap S (B := one) (X := X) f) (rowMap S (B := one) (X := X) f) :=
  (Tiling.leaf (X := X) (u := R) (f ()) (tag ())).wires (Panel.oneRow S) (Panel.oneRow S)

theorem tile_rows (R : Net G (Fin m) S S) (n : ℕ) (tag : stripe n → Fin m → J)
    (f : stripe n → X) (hf : Function.Injective f) :
    Tiling R X (univ.image f) (Panel.stripes R n tag).net
      (rowMap S (B := stripe n) (X := X) f) (rowMap S (B := stripe n) (X := X) f) := by
  induction n with
  | zero =>
    have he : univ.image f = {f ()} := by
      ext i
      simp only [mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨⟩, rfl⟩
        rfl
      exact fun h => ⟨(), h.symm⟩
    rw [he]
    exact unit_tile _ _ _
  | succ n ih =>
    let l := fun i : stripe n => f (.inl i)
    let r := fun i : one => f (.inr i)
    have hd : Disjoint (univ.image l) {r ()} := by
      rw [disjoint_singleton_right]
      rintro hj
      obtain ⟨i, _, h⟩ := mem_image.mp hj
      cases hf h
    have he : univ.image f = univ.image l ∪ {r ()} := by
      ext i
      simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨j | ⟨⟩, rfl⟩
        · exact Or.inl ⟨j, rfl⟩
        exact Or.inr rfl
      rintro (⟨j, rfl⟩ | rfl)
      · exact ⟨.inl j, rfl⟩
      exact ⟨.inr (), rfl⟩
    have hp := ih (fun i => tag (.inl i)) l (fun _ _ h => Sum.inl.inj (hf h))
    have hq := unit_tile R (fun i => tag (.inr i)) (X := X) r
    have hu := (hp.side hq hd).wires (splitGrid (stripe n) one S) (splitGrid (stripe n) one S)
    have hz : Sum.elim (rowMap S (B := stripe n) (X := X) l) (rowMap S (B := one) (X := X) r) ∘
        splitGrid (stripe n) one S = rowMap S (B := stripe (n + 1)) (X := X) f := by
      funext x
      rcases x with ⟨j | j, i⟩ <;> rfl
    rw [he, ← hz]
    exact hu

theorem panel (R : Net G (Fin m) S S) [Nonempty B] (tag : B → Fin m → J) :
    Tiling R B univ (Panel.assemble R tag).net id id := by
  let e := stripeOrder B
  have h := tile_rows R _ (tag ∘ e.symm) (X := B) e.symm e.symm.injective
  have hu := h.wires (gridMove S e) (gridMove S e)
  have he : univ.image e.symm = univ := by
    ext i
    exact iff_of_true (mem_image.mpr ⟨e i, mem_univ _, e.symm_apply_apply i⟩) (mem_univ _)
  have ho : rowMap S (B := stripe _) (X := B) e.symm ∘ gridMove S e = id := by
    funext x
    exact Prod.ext (e.symm_apply_apply x.1) rfl
  rw [he, ho] at hu
  exact hu

end Tiling

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
