/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.GroupedGap
import FTQCLean.FT.Erasure.Hazard.Overlapping

/-!
# Packing local erasure processes into a larger array

Choose disjoint blocks of sites and disjoint sets of trigger locations.
A selected trigger must cause at least the losses specified in its own
block. It may also erase sites anywhere else. Additional trigger
locations can have arbitrary footprints. The resulting converse pays
for all sites outside the packing.
-/

open Finset Real PatternLoss

namespace HazardLoss

variable {ι κ β γ α k : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {m : ℕ}

private theorem packed_common (v : Fin m → κ ↪ ι)
    (hv : Pairwise fun i j => Disjoint (univ.map (v i)) (univ.map (v j)))
    {Z : Finset ι} {Y : Fin m → Finset κ} (h : ∀ i, (Y i).map (v i) ⊆ Z) :
    (#Zᶜ : ℝ) ≤ (Fintype.card ι : ℝ) - m * (Fintype.card κ : ℝ) + ∑ i, (#(Y i)ᶜ : ℝ) := by
  have hs : (univ.biUnion fun i => (Y i).map (v i)) ⊆ Z :=
    biUnion_subset.2 fun i _ => h i
  have hc := card_le_card hs
  rw [card_biUnion (fun i _ j _ hij => (hv hij).mono
    (map_subset_map.2 (subset_univ _)) (map_subset_map.2 (subset_univ _)))] at hc
  simp only [card_map] at hc
  have hc' : (∑ i, ((Y i).card : ℝ)) ≤ Z.card := by exact_mod_cast hc
  simp only [card_compl, Nat.cast_sub (card_le_univ _), sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin]
  linarith only [hc']

variable [Fintype α] [DecidableEq α] [Fintype k] [DecidableEq k] [Nonempty k]
    {U : KrausFamily k (ι → α)} {D : KrausFamily (ι → Option α) k}

/-- **All-code converse from disjoint local models.** Each local
trigger j in group i has footprint J i j. It suffices that the
corresponding physical trigger covers this footprint. The trigger
probabilities and the local models can vary from group to group. -/
theorem fidelity_le_packing [Nonempty κ]
    {H : β → Finset ι} {p : β → ℝ} (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (v : Fin m → κ ↪ ι) (e : Fin m → γ ↪ β)
    (hv : Pairwise fun i j => Disjoint (univ.map (v i)) (univ.map (v j)))
    (he : Pairwise fun i j => Disjoint (univ.map (e i)) (univ.map (e j)))
    (J : Fin m → γ → Finset κ) (hJ : ∀ i j, (J i j).map (v i) ⊆ H (e i j))
    {b : Fin m → ℝ} (hb : ∀ i, CommonBound (lost (J i)) (faultWeight (p ∘ e i)) (b i))
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hK : ((Fintype.card ι : ℝ) - m * (Fintype.card κ : ℝ) + (∑ i, b i) +
      θ * ((Fintype.card κ : ℝ) + 2) * m) * log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity (lost H) (faultWeight p) U D ≤ 2 * exp (-θ ^ 2 * m / 9) := by
  let Q (i) (X : Finset β) := lost (J i) (univ.filter fun j => e i j ∈ X)
  have hs (i) (X Y : Finset β) (h : ∀ j ∈ univ.map (e i), j ∈ X ↔ j ∈ Y) : Q i X = Q i Y := by
    unfold Q
    congr 1
    exact filter_congr fun j _ => h _ (mem_map.2 ⟨j, mem_univ _, rfl⟩)
  let R := Refresh.ofFlags p (fun i => univ.map (e i)) he Q hs
  have hQ (i) : CommonBound (Q i) (faultWeight p) (b i) := by
    intro f L hL hf
    exact (sum_faultWeight_comp (e i) p (fun T => f (lost (J i) T))).le.trans (hb i f L hL hf)
  have hi (i) (X : Finset β) : (Q i X).map (v i) ⊆ lost H X := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    obtain ⟨j, hj, hyj⟩ := (mem_lost (J i)).1 hy
    exact (mem_lost H).2 ⟨e i j, (mem_filter.1 hj).2, hJ i j (mem_map.2 ⟨y, hyj, rfl⟩)⟩
  refine R.fidelity_le_gap (faultWeight_nonneg hp hp') (sum_faultWeight p) hQ ?_
    hU hD hd hθ hθ' hK
  intro X Y
  exact packed_common v hv fun i => by
    rw [map_union]
    exact union_subset_union (hi i X) (hi i Y)

end HazardLoss
