/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ClusterLoops
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ClusterScore
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.ErrorDimension
import FTQCLean.Stabilizer.Hilbert.Preparation.SyndromeDeficit

/-!
# Preparation versus local defect density

A band defined by sparse changes in every large connected region
protects the logical pairs surviving the short normalizer span.
Applying the quadratic deficit estimate to its local-density score
controls the probability of small local densities, even at extensive
total energy and with discarded workspace.
-/

open Finset Pauli Matrix

namespace StabCode

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι} {G : κ → Pauli ι}
    {w δ r m s t : ℕ} {g : ℝ} {A : Finset (κ → F2)} {α a : ℝ} {z : κ → F2}
    {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

omit [DecidableEq κ] in
/-- Simultaneous protection throughout a list of syndrome sectors,
including coherences between different sectors. -/
theorem IsGeneratedBy.protects_sparseChanges (hG : S.IsGeneratedBy G)
    (h : ConfinesComponents G r m α) (hα : 0 ≤ α) (hm : 2 * (m + s) ≤ r)
    (hd : ∀ u ∈ A, SparseChanges G A u r s α) :
    (syndromeBand G A).Protects s (2 ^ S.distanceQubits r) :=
  hG.protects_band_of_le le_sup_left fun u hu _ =>
    (hG.loopSpace_le_of_sparseChanges h hα hm (hd u hu)).trans le_sup_right

private theorem localDisagreement_le (G : κ → Pauli ι) (u v z : κ → F2) (C : Finset ι) :
    localDisagreement G u v C ≤ #(QCode.failures z u ∩ incidentChecks G C) +
      #(QCode.failures z v ∩ incidentChecks G C) := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro j hj
  obtain ⟨h, hn⟩ := mem_filter.1 hj
  by_cases hu : z j = u j
  · exact mem_union_right _ (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, hu.symm ▸ hn⟩, h⟩)
  · exact mem_union_left _ (mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, hu⟩, h⟩)

/-- Low defect density relative to any fixed sign pattern suffices.
The density inequality trades off the spread `s` with the density `a`. -/
theorem sparseChanges_of_clusterScore (hα : 0 ≤ α)
    (ha : 4 * a * (r + 1) ≤ α * (r + 1 - 2 * (s : ℝ)))
    (hc : ∀ y ∈ A, clusterScore G r (QCode.failures z y) < a * (r + 1)) :
    ∀ u ∈ A, SparseChanges G A u r s α := by
  intro u hu v hv C hC hr
  have h₁ := density_lt_of_clusterScore_lt hC hr (hc u hu)
  have h₂ := density_lt_of_clusterScore_lt hC hr (hc v hv)
  have h₃ := Nat.cast_le (α := ℝ) |>.2 (localDisagreement_le G u v z C)
  rw [Nat.cast_add] at h₃
  have ht : (r : ℝ) + 1 ≤ #C := by exact_mod_cast hr
  have hh : 4 * a * #C ≤ α * (#C - 2 * (s : ℝ)) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (r : ℝ) + 1)
    linarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg #C),
      mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * α * s)]
  linarith

/-- **Preparation obstruction at extensive total energy.** A single
surviving pair suffices. The parameter `a` is a density per qubit. -/
theorem IsGeneratedBy.cluster_deficit (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : ConfinesComponents G r m α) (hα : 0 ≤ α) (hm : 2 * (m + s) ≤ r)
    (ha : 4 * a * (r + 1) ≤ α * (r + 1 - 2 * (s : ℝ)))
    (hk : QCode.VolumeGap ι η F2 s t (2 ^ S.distanceQubits r) g)
    (hu : QCode.Spread U s t) (x : ι ⊕ η → F2) (z : κ → F2) :
    DeficitBound (syndromeMass (fun j => GenPauli.inl (G j)) (QCode.prepared U x))
      (fun y => clusterScore G r (QCode.failures z y)) (↑(s * δ) * ↑(t * w) / g) ↑(s * δ)
        (a * (r + 1)) := by
  let A := univ.filter fun y => clusterScore G r (QCode.failures z y) < a * (r + 1)
  have hd := sparseChanges_of_clusterScore (G := G) (A := A) (z := z) hα ha
    (fun _ hy => (mem_filter.1 hy).2)
  exact hG.syndrome_deficit hw hδ hu (hG.protects_sparseChanges h hα hm hd)
    hk x z (clusterScore_isUnitXOS G r)
    fun _ hy => mem_filter.2 ⟨mem_univ _, hy⟩

/-- **Strong converse for a local density test.** Given a target
density `b` below the protected density `a`, every step of length
`R + s δ` improves the error probability by a factor of `d`. -/
theorem IsGeneratedBy.cluster_tail {j : ℕ} {b d R : ℝ} (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : ConfinesComponents G r m α) (hα : 0 ≤ α) (hm : 2 * (m + s) ≤ r)
    (ha : 4 * a * (r + 1) ≤ α * (r + 1 - 2 * (s : ℝ)))
    (hk : QCode.VolumeGap ι η F2 s t (2 ^ S.distanceQubits r) g)
    (hu : QCode.Spread U s t) (x : ι ⊕ η → F2) (z : κ → F2)
    (hb : 0 ≤ b) (hr : 0 < R) (hd : 0 ≤ d)
    (he : d * (↑(s * δ) * ↑(t * w) / g * (a * (r + 1))) ≤ R ^ 2)
    (hj : b * (r + 1) + j * (R + ↑(s * δ)) ≤ a * (r + 1) + ↑(s * δ)) :
    d ^ j * ∑ y with clusterScore G r (QCode.failures z y) ≤ b * (r + 1),
      syndromeMass (fun k => GenPauli.inl (G k)) (QCode.prepared U x) y ≤ 1 := by
  have hc := hG.cluster_deficit hw hδ h hα hm ha hk hu x z
  refine (hc.pow_mul_tail_le (by positivity) hr hd he hj).trans_eq ?_
  have hB := hG.withWorkspace (η := η)
  rw [sum_syndromeMass hB.isHermitian hB.commute, QCode.norm_prepared hu.unitary, one_pow]

end StabCode
