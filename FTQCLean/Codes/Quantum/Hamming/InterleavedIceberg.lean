/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.Iceberg
import FTQCLean.Stabilizer.Concatenation.InterleavedWidth

/-!
# Trading two single-check layers for one Iceberg layer

New exact construction for even component length `m ≥ 4`. Use `w`
Iceberg layers, then `x` layers with only the Z check and `y` layers
with only the X check. The resulting sector distances are
`2^(w+x)` and `2^(w+y)`, and the code encodes
`(m-2)^w (m-1)^(x+y)` qubits in `m^(w+x+y)` sites.
-/

open Finset

namespace CSSCode.Width

/-- The first `w` levels use the two checks of an Iceberg code. -/
def layer (r w x i : ℕ) : CSSCode (Fin (2 * r)) :=
  if i < w then Zoo.Iceberg.css r else Parity.layer (2 * r) x (i - w)

private theorem split_prod (f g : ℕ → ℕ) (w u c : ℕ) (h : ∀ i < w, f i = c)
    (h' : ∀ i, f (w + i) = g i) :
    (∏ i ∈ range (w + u), f i) = c ^ w * ∏ i ∈ range u, g i := by
  rw [prod_range_add]
  have he := prod_congr (s₁ := range w) (s₂ := range w)
    (f := f) (g := fun _ => c) rfl (fun i hi => h i (mem_range.mp hi))
  simp [he, h']

variable {r w x : ℕ}

private theorem layer_sectors (hr : 2 ≤ r) (w x i : ℕ) :
    (layer r w x i).xDistance = ↑(if i < w then 2 else if i - w < x then 2 else 1 : ℕ) ∧
    (layer r w x i).zDistance = ↑(if i < w then 2 else if i - w < x then 1 else 2 : ℕ) := by
  unfold layer
  split
  · simp [Zoo.Iceberg.xDistance_css hr, Zoo.Iceberg.zDistance_css hr]
  · exact Parity.layer_sectors (by omega) x (i - w)

private theorem sector_prod (w x y c d : ℕ) :
    (∏ i ∈ range (w + (x + y)), if i < w then 2 else if i - w < x then c else d) =
      2 ^ w * (c ^ x * d ^ y) := by
  rw [← Parity.product_split]
  apply split_prod
  · exact fun i hi => ite_eq_left hi
  · simp

variable {K : ℕ → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {lx lz : ∀ i, K i → Fin (2 * r) → F2} (f : ∀ i, (layer r w x i).IsLogicalBasis (lx i) (lz i))

theorem mixed_parameters (hr : 2 ≤ r) (y : ℕ) :
    let P := iterate (layer r w x) f (w + (x + y))
    P.toStabCode.numLogical = (2 * r - 2) ^ w * (2 * r - 1) ^ (x + y) ∧
    P.xDistance = ↑(2 ^ (w + x) : ℕ) ∧ P.zDistance = ↑(2 ^ (w + y) : ℕ) := by
  dsimp only
  constructor
  · rw [numLogical_iterate]
    have h := split_prod (fun i => (layer r w x i).toStabCode.numLogical)
      (fun _ => 2 * r - 1) w (x + y) (2 * r - 2)
      (fun i hi => by
        rw [layer, ite_eq_left hi]
        exact Zoo.Iceberg.numLogical_code (by omega))
      (fun i => by
        rw [layer, ite_eq_right (by omega)]
        exact Parity.logical_layer (by omega) _ _)
    simpa using h
  · have h := distances_iterate (layer r w x) f (fun i => (layer_sectors hr w x i).1)
      (fun i => (layer_sectors hr w x i).2) (w + (x + y))
    simpa only [sector_prod, one_pow, mul_one, one_mul, pow_add] using h

/-- A concrete attainable point with specified numbers of the three
types of components. -/
theorem mixed_attains {m a b : ℕ} (hm : 4 ≤ m) (he : Even m) (w x y : ℕ)
    (ha : Nat.clog 2 a ≤ w + x) (hb : Nat.clog 2 b ≤ w + y) :
    InterleavedParameters m a b (m ^ (w + (x + y)))
      ((m - 2) ^ w * (m - 1) ^ (x + y)) := by
  obtain ⟨r, rfl⟩ := he
  rw [← two_mul] at hm ⊢
  choose lx lz f using fun i => (layer r w x i).exists_isLogicalBasis
  obtain ⟨hk, hx, hz⟩ := mixed_parameters f (by omega) y
  have hn : Fintype.card (IterIndex (fun _ => Fin (2 * r)) (w + (x + y))) =
      (2 * r) ^ (w + (x + y)) := by simp [card_iterIndex]
  rw [← hn, ← hk]
  refine .code _ f _ (by simp) ?_ ?_
  · rw [← le_xDistance_iff, hx, Nat.cast_le]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp ha
  · rw [← le_zDistance_iff, hz, Nat.cast_le]
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hb

end CSSCode.Width
