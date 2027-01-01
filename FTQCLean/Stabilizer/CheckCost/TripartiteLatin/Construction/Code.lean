/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Common
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Extra

/-!
# Finite distance-three work certificate with endpoint savings

For `s` stars and `x` extra endpoints per side, put `w = s + x`
and `b = 2w + s`. A layout of `j` panels with `2w` edges and
total load `p` plus `r` internal triangles gives a code
with `k = b² − 2w + j + r` and `n = k + 3b + 1`.
Each extra batch of `2b` edges adds `2b−2` logical qubits
and two checks. Its gate premium costs six more than the
original `8b − w + p − 3j`.
Increasing `x` saves `x/3` relative to the same board width with
only even-degree panels, before paying for the panels.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

variable {H X D J R : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] [Fintype J] [Fintype R]
  {M : Pairs H X (Slots H X D ρ)}

namespace Filling

variable (F : Filling M) (L : Layout M J R)

noncomputable def light :
    Light (Row H X D ρ) (Twin H X D) (Face H X D ρ) (H ⊕ D) where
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

private theorem avoid (x y : Hub H X)
    (h : ∀ b w, ends (x, y) ≠ ends (M.x b w, M.y b w)) (j) :
    ends (F.given j) ≠ ends (anchor x, anchor y) := by
  obtain ⟨e, he⟩ := F.partners
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [he]
  rcases i with ⟨i, j⟩ | ⟨⟨b, i⟩, z⟩ | ⟨b, p⟩ | ⟨b, w⟩
  · simp [required, ends_eq, anchor, line]
  · simp [required, ends_eq, anchor, line]
  · cases b <;> simp [required, ends_eq, ray, stars, anchor, hub, symbol, front, back]
  intro he'
  apply h b w
  simpa only [required, ends_eq, Embedding.apply_eq_iff_eq] using he'.symm

/-- Use an internal triangle for each spare triple in the layout. -/
noncomputable def extended (L : Layout M J R) :
    Light (Row H X D ρ) (Twin H X D) (Face H X D ρ ⊕ R) (H ⊕ D) := by
  refine extendLight F.light (fun r => liftTrio anchor (L.extra r)) ?_ ?_ ?_ ?_
  · intro a b h
    simp only [lift_ends] at h
    exact L.simple (map_injective _ h)
  · intro r i
    rw [lift_ends, card_map]
    exact L.two r i
  · intro r i j
    rw [lift_side]
    exact F.avoid _ _ (L.apart r i) j
  intro r i p
  rw [lift_side]
  change leaves (F.stars p) ≠ _
  simp [leaves, stars, symbol, front, anchor, hub, ends_eq]

open Piece

private theorem ledger_sign (j k : Row H X D ρ) :
    (∑ i, edgeSign j k (F.required i)) =
      common.sign j k + (∑ b, ∑ w, edgeSign j k (anchor (M.x b w), anchor (M.y b w))) +
      ∑ b, ∑ p, edgeSign j k (ray (F.stars p) b) := by
  rw [common_sign, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [required]
  ac_rfl

theorem balance (ht : 4 ≤ Fintype.card (Index H X D)) (j k : Row H X D ρ) :
    (∑ i, edgeSign j k (supplied F.doubles (F.extended L).t i)) =
    (∑ i, ((L.heavy ht).sites i).sign j k) + ∑ b, ∑ p, edgeSign j k (ray (F.stars p) b) := by
  have hh : (∑ i, edgeSign j k (F.given i)) = (∑ i, edgeSign j k (F.required i)) := by
    obtain ⟨e, he⟩ := F.partners
    exact (Fintype.sum_equiv e _ _ fun i => congrArg (edgeSign j k) (he i).symm).symm
  change (∑ i, edgeSign j k (supplied F.doubles
    (Sum.elim F.triangles (fun r => liftTrio anchor (L.extra r))) i)) = _
  unfold given at hh
  rw [extra_sum, hh, ledger_sign, L.heavy_sign]
  simp only [lift_corners]
  ac_rfl

include F in
theorem code {s w b k : ℕ} (hs : Fintype.card (H ⊕ D) = s)
    (hw : Fintype.card (Outer H X D) = w) (hb : 2 * w + s = b) (hl : 4 ≤ b)
    (hk : k + 2 * w + 2 * ρ = b ^ 2 + 2 * ρ * b + Fintype.card J + Fintype.card R) :
    StabCode.Work (k + (3 * b + 2 * ρ + 1)) k 3
      (3 * (b ^ 2 + 2 * ρ * b) + 15 * w + 11 * s + 2 * ρ + 1 + L.price +
        3 * Fintype.card R) := by
  have ht : Fintype.card (Index H X D) = b := by
    rw [index_count, hs]
    rw [Fintype.card_sum, hs] at hw
    omega
  have hh := hl.trans ht.ge
  apply (F.extended L).budget (L.heavy hh)
  · rw [twin_count, Fintype.card_sum (α := Face H X D ρ) (β := R), face_count,
      ht, hw, hs, Fintype.card_option]
    omega
  · rw [row_count, ht]
  · rw [twin_count, Fintype.card_sum (α := Face H X D ρ) (β := R), face_count,
      L.heavy_price, row_count, ht, hw, hs]
    omega
  exact F.balance L hh

end Filling

/-- Fill the board, including `ρ` full batches on each side. -/
theorem Layout.place {W : Type*} [Fintype W] {P : Pairs H X W} (L : Layout P J R) {s w b : ℕ}
    (hw : Fintype.card W = w + ρ * b) (hs : Fintype.card (H ⊕ D) = s)
    (hx : s + Fintype.card X = w) (hb : 2 * w + s = b)
    (hh : 4 * Fintype.card H + 2 * Fintype.card X + 4 ≤ s)
    (ht : ρ = 0 ∨ 8 * (Fintype.card (Hub H X) + 1) < b)
    (ha : 3 * Fintype.card (Hub H X) + 4 * ρ + 5 ≤ b) :
    ∃ (M : Pairs H X (Slots H X D ρ)) (A : Layout M J R),
      Nonempty (Filling M) ∧ A.price = L.price := by
  have hi : Fintype.card (Index H X D) = b := by rw [index_count, hs]; omega
  have he : Fintype.card (Slots H X D ρ) = Fintype.card W := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, hs, hi, hw, hx]
  let e := Fintype.equivOfCardEq he
  exact ⟨_, L.reindex e, fill _ (by omega) (by omega) (by omega), rfl⟩

/-- **Tripartite work bound** from any eligible panel layout.
The surplus ordinary centers are supplied automatically. -/
theorem Layout.work {W : Type*} [Fintype W] {P : Pairs H X W} (L : Layout P J R) {s w b : ℕ}
    (hw : Fintype.card W = w) (hx : s + Fintype.card X = w) (hb : 2 * w + s = b)
    (hh : 4 * Fintype.card H + 2 * Fintype.card X + 4 ≤ s) :
    StabCode.Work (b ^ 2 + 4 * w + 3 * s + 1 + Fintype.card J + Fintype.card R)
      (b ^ 2 - 2 * w + Fintype.card J + Fintype.card R) 3
      (3 * b ^ 2 + 15 * w + 11 * s + 1 + L.price + 3 * Fintype.card R) := by
  let D := Fin (s - Fintype.card H)
  have hs : Fintype.card (H ⊕ D) = s := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  have he : Fintype.card (Outer H X D) = w := by rw [Fintype.card_sum, hs, hx]
  obtain ⟨_, A, ⟨F⟩, hp⟩ := L.place (ρ := 0) (by simpa using hw) hs hx hb hh (by simp)
    (by rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]; omega)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) b
  have hf := F.code A (k := b ^ 2 - 2 * w + Fintype.card J + Fintype.card R)
    hs he hb (by omega) (by omega)
  rw [hp] at hf
  convert hf using 1 <;> omega

end Symp.Checks.TripartiteLatin
