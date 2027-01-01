/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.ParabolaChecks
import FTQCLean.Stabilizer.CheckCost.Corners.CubeTile
import FTQCLean.Stabilizer.CheckCost.Corners.Price

/-!
# Finite tiles attaining the peak-constrained corner price

For `4 ≤ D ≤ 16` use the cube. For every larger peak `D`,
take the three most equal Pauli classes and translate the
parabola over the next ternary field. The number of rows is
at most `9 D²`. Both incidence prices match the corresponding
converse coefficients exactly.
-/

open Finset

namespace Symp.Checks

theorem Tile.number {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {g : κ → Symp ι F2} {s d v n r : ℕ} (hg : Tile g s d v)
    (hi : Fintype.card ι = n) (hj : Fintype.card κ = r) :
    ∃ f : Fin r → Symp (Fin n) F2, Tile f s d v := by
  let e := Fintype.equivFinOfCardEq hi
  let p := (Fintype.equivFinOfCardEq hj).symm
  let f := fun j => reindex e (g (p j))
  refine ⟨f, hg.separate.relabel e p, fun j k => (form_reindex _ _ _).trans (hg.orthogonal _ _),
    ?_, ?_, ?_⟩
  · rintro ⟨i, t⟩
    apply (hg.layer (e.symm i, t)).trans
    refine le_of_eq (Eq.symm (card_equiv p fun j => ?_))
    have ht : columns f (i, t) j = columns g (e.symm i, t) (p j) := by fin_cases t <;> rfl
    simp only [labels, mem_filter, mem_univ, true_and, ht]
  · intro i
    apply le_trans _ (hg.load (e.symm i))
    exact le_of_eq (card_equiv p fun j => by
      simp only [mem_filter, mem_univ, mem_support, f, reindex_apply_inl, reindex_apply_inr])
  exact (Fintype.sum_equiv p _ _ fun j => weight_reindex _ _).le.trans hg.total

namespace Corners

variable {a b c D A B : ℕ}

/-- Number of rows in the translation construction. -/
def planeSize (D : ℕ) := (3 ^ Nat.clog 3 D) ^ 2

theorem planeSize_bounds (hd : 2 ≤ D) :
    D ^ 2 ≤ planeSize D ∧ planeSize D ≤ 9 * D ^ 2 := by
  have hh : 0 < Nat.clog 3 D := Nat.clog_pos (by decide) hd
  have hi : 3 ^ Nat.clog 3 D ≤ 3 * D := by
    have he := Nat.pow_lt_of_lt_clog (show Nat.clog 3 D - 1 < Nat.clog 3 D by omega)
    calc
      _ = 3 * 3 ^ (Nat.clog 3 D - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hh]
      _ ≤ 3 * D := Nat.mul_le_mul_left _ he.le
  exact ⟨Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _,
    (Nat.pow_le_pow_left hi 2).trans_eq (by ring)⟩

/-- The order, incidence count and local charge of the affine family. -/
theorem plane (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (he : a + b + c = D) :
    ∃ t, 3 * t = (a * b + a * c + b * c) * planeSize D ∧
      ∃ g : Fin (planeSize D) → Symp (Fin (planeSize D + t)) F2,
        Tile g 2 D (D * planeSize D + 3 * t) := by
  classical
  let e := Nat.clog 3 D
  have he₀ : e ≠ 0 := (Nat.clog_pos (by decide : 1 < 3) (show 1 < D by omega)).ne'
  let K := GaloisField 3 e
  let : Fintype K := Fintype.ofFinite _
  have hk : Fintype.card K = 3 ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 e he₀]
  have hs : Fintype.card (K × K) = planeSize D := by
    rw [Fintype.card_prod, hk, planeSize, sq]
  obtain ⟨P, h₁, h₂, h₃⟩ := Classes.select (K := K) (show 0 < a by omega)
    (show 0 < b by omega) (show 0 < c by omega)
    (by rw [he, hk]; exact Nat.le_pow_clog (by decide) _)
  obtain ⟨T, hT⟩ := Classes.orbit_resolution P
  rw [h₁, h₂, h₃] at hT
  let : Fintype (Classes.Tri (Classes.orbit P)) := Fintype.ofFinite _
  have hh := hT.card
  rw [hs] at hh
  refine ⟨_, hh, ?_⟩
  have ht := hT.tile ha hb hc
  rw [he, hs] at ht
  exact ht.number (by rw [Fintype.card_sum, hs]) hs

private theorem balanced (hd : 6 ≤ D) :
    ∃ a b c, 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ a + b + c = D ∧
      a * b + a * c + b * c = D ^ 2 / 3 := by
  let x := D / 3
  have hx : 2 ≤ x := by unfold x; omega
  rcases (show D = x * 3 ∨ D = x * 3 + 1 ∨ D = x * 3 + 2 by unfold x; omega) with h | h | h
  · refine ⟨x, x, x, hx, hx, hx, by omega, ?_⟩
    have hh : D ^ 2 = 3 * (x * x + x * x + x * x) := by rw [h]; ring
    omega
  · refine ⟨x, x, x + 1, hx, hx, by omega, by omega, ?_⟩
    have hh : D ^ 2 = 3 * (x * x + x * (x + 1) + x * (x + 1)) + 1 := by rw [h]; ring
    omega
  refine ⟨x, x + 1, x + 1, hx, by omega, by omega, by omega, ?_⟩
  have hh : D ^ 2 = 3 * (x * (x + 1) + x * (x + 1) + (x + 1) * (x + 1)) + 1 := by
    rw [h]
    ring
  omega

/-- A tile with mean charge `3 + 3A/B`. -/
def Witness (D A B : ℕ) : Prop :=
  ∃ l r v, 0 < l ∧ B * v = 3 * (A + B) * l ∧ r ≤ 9 * D ^ 2 ∧
    ∃ g : Fin r → Symp (Fin l) F2, Tile g 2 D v

theorem cube_witness (hd : 4 ≤ D) : Witness D 1 7 := by
  refine ⟨14, 12, 48, by decide, by decide, by nlinarith, cubeRows, ?_⟩
  exact { cube_tile with load := fun i => (cube_tile.load i).trans hd }

/-- The larger peaks allow progressively cheaper layouts. -/
theorem plane_witness (hd : 6 ≤ D) : Witness D (D - 3) (3 + D ^ 2 / 3) := by
  obtain ⟨a, b, c, ha, hb, hc, hh, h₁⟩ := balanced hd
  obtain ⟨t, ht, g, hg⟩ := plane ha hb hc hh
  rw [h₁] at ht
  obtain ⟨h₂, h₃⟩ := planeSize_bounds (show 2 ≤ D by omega)
  refine ⟨_, _, _, by nlinarith, ?_, h₃, g, hg⟩
  let m := D ^ 2 / 3
  have h : D - 3 + (3 + m) = D + m := by omega
  rw [h]
  change (3 + m) * _ = _
  change 3 * t = m * planeSize D at ht
  linarith [congrArg (D * ·) ht, congrArg (m * ·) ht]

end Corners
end Symp.Checks
