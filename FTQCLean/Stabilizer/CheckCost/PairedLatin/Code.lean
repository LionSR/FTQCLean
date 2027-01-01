/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairedLatin.CommonSite

/-!
# Paired Latin codes with a finite work certificate

For `u` centers and `j` extra panels on `h` of those centers,
the length is `9u²+7u+1+j`. The code carries at least
`9u²−2u+j` logical qubits using at most `27u²+26u+1+h`
incidences. All counts include the common site. No independence
hypothesis on the proposed generators is needed.
-/

open Finset Function

-- Some of the finite types contain all site or row classes.
set_option synthInstance.maxSize 512

namespace Symp.Checks.PairedLatin

variable {H D W J : Type*} [DecidableEq H] [DecidableEq D] [DecidableEq W]
  [Fintype H] [Fintype D] [Fintype W] [Fintype J]
  {M : Chords H W}

namespace Filling

variable (F : Filling M D) (B : Panels M J)

noncomputable def light (hw : Fintype.card W = Fintype.card (H ⊕ D)) (hs : M.Simple) :
    Light (Vertex H D W) (Double (H ⊕ D) W) (Triangle (H ⊕ D) W) (H ⊕ D) where
  d := F.doubles
  t := F.triangles
  s := F.stars
  single := F.single_injective hw
  edge := F.pair_injective hs hw
  two := F.pair_size hs hw
  leaf := F.leaves_inj
  leaf_size := F.leaves_size
  leaf_ne := F.leaf_ne_pair hs hw
  outside := F.center_out
  star := F.whole_inj

open Piece

private theorem inventory_sign (j k : Vertex H D W) :
    (∑ i, edgeSign j k (F.required i)) =
      common.sign j k + (∑ b, ∑ w, edgeSign j k (anchor (M.x b w), anchor (M.y b w))) +
      ∑ b, ∑ p, edgeSign j k (ray (F.stars p) b) := by
  rw [common_sign, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [required]
  ac_rfl

theorem balance (hw : Fintype.card W = Fintype.card (H ⊕ D))
    (ht : 4 ≤ Fintype.card (Track (H ⊕ D) W)) (j k : Vertex H D W) :
    (∑ i, edgeSign j k (F.given i)) =
    (∑ i, ((B.heavy ht).sites i).sign j k) + ∑ b, ∑ p, edgeSign j k (ray (F.stars p) b) := by
  rw [B.heavy_sign, ← F.inventory_sign]
  obtain ⟨e, he⟩ := F.partners B.simple hw
  exact (Fintype.sum_equiv e _ _ fun i => congrArg (edgeSign j k) (he i).symm).symm

include F B in
theorem code {u : ℕ} (hp : Fintype.card (H ⊕ D) = u) (hw : Fintype.card W = u)
    (hu : 4 ≤ u) :
    StabCode.Work (9 * u ^ 2 + 7 * u + 1 + Fintype.card J)
      (9 * u ^ 2 - 2 * u + Fintype.card J) 3 (27 * u ^ 2 + 26 * u + 1 + Fintype.card H) := by
  have ht : 4 ≤ Fintype.card (Track (H ⊕ D) W) := by
    rw [Fintype.card_sum, Fintype.card_sum (α := H ⊕ D) (β := W), hp, hw]
    omega
  have he := hw.trans hp.symm
  apply (F.light he B.simple).budget (B.heavy ht)
  · rw [double_count hp hw, triangle_count hp hw, hp, Fintype.card_option]
    omega
  · rw [vertex_count hp hw]
    have := Nat.le_self_pow (by decide : 2 ≠ 0) u
    omega
  · rw [double_count hp hw, triangle_count hp hw, hp]
    have hh := B.heavy_price ht
    rw [vertex_count hp hw] at hh
    omega
  exact F.balance B he ht

end Filling

omit [DecidableEq W] in
/-- **General paired Latin work bound.** The number of ordinary
centers adjusts to the prescribed set of heavy centers. -/
theorem Panels.work (B : Panels M J) {u : ℕ} (hw : Fintype.card W = u)
    (hh : 4 * Fintype.card H + 4 ≤ u) :
    StabCode.Work (9 * u ^ 2 + 7 * u + 1 + Fintype.card J)
      (9 * u ^ 2 - 2 * u + Fintype.card J) 3 (27 * u ^ 2 + 26 * u + 1 + Fintype.card H) := by
  classical
  let D := Fin (u - Fintype.card H)
  have hp : Fintype.card (H ⊕ D) = u := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨F⟩ := exists_filling M (hw.trans hp.symm) (by omega)
  exact F.code B hp hw (by omega)

end Symp.Checks.PairedLatin
