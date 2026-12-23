/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Realization

/-!
# Parallel physical racks are disjoint copies of a rectangular circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

def tilePorts (A : Ports) (f : S → X) (p : grid A S) : X × A := (f p.2, p.1)

variable (u : Net G J A B)

theorem one_column (tag : one → J → I) (f : one → X) :
    Tiling u X {f ()} (Rack.single u tag).net
      (tilePorts A (S := one) (X := X) f) (tilePorts B (S := one) (X := X) f) :=
  (Tiling.leaf (X := X) (u := u) (f ()) (tag ())).wires (loneColumn A) (loneColumn B)

theorem stripe_columns (n : ℕ) (tag : stripe n → J → I)
    (f : stripe n → X) (hf : Function.Injective f) :
    Tiling u X (univ.image f) (Rack.stripes u n tag).net
      (tilePorts A (S := stripe n) (X := X) f)
      (tilePorts B (S := stripe n) (X := X) f) := by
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
    exact one_column _ _ _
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
    have hq := one_column u (fun i => tag (.inr i)) (X := X) r
    have hu := (hp.side hq hd).wires (across A (stripe n) one) (across B (stripe n) one)
    have hz (C : Ports) :
        Sum.elim (tilePorts C (S := stripe n) (X := X) l) (tilePorts C (S := one) (X := X) r) ∘
          across C (stripe n) one = tilePorts C (S := stripe (n + 1)) (X := X) f := by
      funext y
      rcases y with ⟨i, j | j⟩ <;> rfl
    rw [he, ← hz, ← hz]
    exact hu

theorem rack_columns [Nonempty S] (tag : S → J → I) :
    Tiling u S univ (Rack.make u (S := S) tag).net Prod.swap Prod.swap := by
  let e := stripeOrder S
  have h := stripe_columns u _ (tag ∘ e.symm) (X := S) e.symm e.symm.injective
  have hu := h.wires (orderColumns A e) (orderColumns B e)
  have he : univ.image e.symm = univ := by
    ext i
    exact iff_of_true (mem_image.mpr ⟨e i, mem_univ _, e.symm_apply_apply i⟩) (mem_univ _)
  have ho (C : Ports) :
      tilePorts C (S := stripe _) (X := S) e.symm ∘ orderColumns C e = Prod.swap := by
    funext y
    exact Prod.ext (e.symm_apply_apply y.2) rfl
  rw [he, ho, ho] at hu
  exact hu

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
