/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.Common

/-!
# Finite distance-three work certificate with endpoint savings

For `s` stars and `x` extra endpoints per side, put `w = s + x`
and `b = 2w + s`. A layout of `j` panels with `2w` edges and
total load `p` gives a code with `k = b² − 2w + j` and
`n = k + 3b + 1`. Its gate premium is at most `8b − w + p − 3j`.
Increasing `x` saves `x/3` relative to the same board width with
only even-degree panels, before paying for the panels.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

variable {H X D J : Type*} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] [Fintype J]
  {M : Pairs H X (Outer H X D)}

namespace Filling

variable (F : Filling M) (L : Layout M J)

noncomputable def light :
    Light (Row H X D) (Twin H X D) (Face H X D) (H ⊕ D) where
  d := F.doubles
  t := F.triangles
  s := F.stars
  single := F.single_injective
  edge := F.pair_injective
  two := F.pair_size
  leaf := F.leaves_inj
  leaf_size := F.leaves_size
  leaf_ne := F.leaf_ne_pair
  outside := F.center_out
  star := F.whole_inj

open Piece

private theorem ledger_sign (j k : Row H X D) :
    (∑ i, edgeSign j k (F.required i)) =
      common.sign j k + (∑ b, ∑ w, edgeSign j k (anchor (M.x b w), anchor (M.y b w))) +
      ∑ b, ∑ p, edgeSign j k (ray (F.stars p) b) := by
  rw [common_sign, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [required]
  ac_rfl

theorem balance (ht : 4 ≤ Fintype.card (Index H X D)) (j k : Row H X D) :
    (∑ i, edgeSign j k (F.given i)) =
    (∑ i, ((L.heavy ht).sites i).sign j k) + ∑ b, ∑ p, edgeSign j k (ray (F.stars p) b) := by
  rw [L.heavy_sign, ← F.ledger_sign]
  obtain ⟨e, he⟩ := F.partners
  exact (Fintype.sum_equiv e _ _ fun i => congrArg (edgeSign j k) (he i).symm).symm

include F in
theorem code {s w b : ℕ} (hs : Fintype.card (H ⊕ D) = s)
    (hw : Fintype.card (Outer H X D) = w) (hb : 2 * w + s = b) (hl : 4 ≤ b) :
    StabCode.Work (b ^ 2 + 4 * w + 3 * s + 1 + Fintype.card J)
      (b ^ 2 - 2 * w + Fintype.card J) 3 (3 * b ^ 2 + 15 * w + 11 * s + 1 + L.price) := by
  have ht : Fintype.card (Index H X D) = b := by
    rw [index_count, hs]
    rw [Fintype.card_sum, hs] at hw
    omega
  have hh := hl.trans ht.ge
  apply F.light.budget (L.heavy hh)
  · rw [twin_count, face_count, ht, hw, hs, Fintype.card_option]
    omega
  · rw [row_count, ht]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) b
    omega
  · rw [twin_count, face_count, L.heavy_price, row_count, ht, hw, hs]
    omega
  exact F.balance L hh

end Filling

/-- **Tripartite work bound** from any eligible panel layout.
The surplus ordinary centers are supplied automatically. -/
theorem Layout.work {W : Type*} [Fintype W] {P : Pairs H X W} (L : Layout P J) {s w b : ℕ}
    (hw : Fintype.card W = w) (hx : s + Fintype.card X = w) (hb : 2 * w + s = b)
    (hh : 4 * Fintype.card H + 2 * Fintype.card X + 4 ≤ s) :
    StabCode.Work (b ^ 2 + 4 * w + 3 * s + 1 + Fintype.card J)
      (b ^ 2 - 2 * w + Fintype.card J) 3 (3 * b ^ 2 + 15 * w + 11 * s + 1 + L.price) := by
  let D := Fin (s - Fintype.card H)
  have hs : Fintype.card (H ⊕ D) = s := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  have he : Fintype.card (Outer H X D) = w := by rw [Fintype.card_sum, hs, hx]
  let e := Fintype.equivOfCardEq (he.trans hw.symm)
  obtain ⟨F⟩ := fill (P.reindex e) (by omega)
  exact F.code (L.reindex e) hs he hb (by omega)

end Symp.Checks.TripartiteLatin
