/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Preparation.BandPreparation
import FTQCLean.Quantum.Code.Preparation.CheckThreshold
import FTQCLean.Quantum.Code.Preparation.VolumeGap

/-!
# Preparation bounds for locally constrained syndrome lists

An arbitrary maximum of weighted violation counts can define the
accepted region. For example, require low density in every connected
set of a prescribed size or larger. The subspace need only protect
a single qubit against errors of the forward spread.
-/

open Matrix Pauli Finset

namespace StabCode

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι} {G : κ → Pauli ι} {w δ s t K : ℕ} {g : ℝ}
    {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ} {b : ℝ}
    {A : Finset (κ → F2)} {c : Finset κ → ℝ}

/-- **Quadratic deficit estimate with arbitrary workspace.**
Only the score sublevel set has to lie in the protected band. -/
theorem IsGeneratedBy.syndrome_deficit (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hp : (syndromeBand G A).Protects s K)
    (hk : QCode.VolumeGap ι η F2 s t K g)
    (x : ι ⊕ η → F2) (z : κ → F2) (hc : IsUnitXOS c)
    (ha : ∀ y, c (QCode.failures z y) < b → y ∈ A) :
    DeficitBound (syndromeMass (fun j => GenPauli.inl (G j)) (QCode.prepared U x))
      (fun y => c (QCode.failures z y)) (↑(s * δ) * ↑(t * w) / g) ↑(s * δ) b := by
  obtain ⟨P, T, hB, hs, hw', hδ', hn⟩ := hG.data_checkBand (η := η) univ z hw hδ
  have he : (syndromeBand G univ).withWorkspace η = ⊤ := by
    have ht : syndromeBand G univ = ⊤ := by
      simpa [syndromeBand] using iSup_syndromeSpace hG.isHermitian hG.commute
    rw [ht]
    exact eq_top_iff.2 fun _ _ _ => Submodule.mem_top
  rw [he] at hB
  have hh (y) (hy : c (QCode.failures z y) < b) :
      (syndromeSpace G y).withWorkspace η ≤ (syndromeBand G A).withWorkspace η :=
    fun _ hv u => Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem (ha _ hy) (hv u))
  obtain ⟨hd, hb⟩ := h.affected_bounds T hs hδ' x
  have ht := (QCode.sum_affected_le hb hδ').trans
    (Nat.mul_le_mul_left t (Nat.mul_le_mul_right δ hn))
  obtain ⟨u, hu, hu', hgap⟩ := hp.exists_input_gap h hk _ hd ht
  have hv := hB.threshold T hs hw' hδ' hc hh hgap hu h hk.pos x hu'
  have heq (y) :
      syndromeMass (fun j => GenPauli.inl (G j)) (QCode.prepared U x) y =
        ‖WithLp.toLp 2 (((syndromeSpace G y).withWorkspace η).projMatrix *ᵥ U.col x)‖ ^ 2 := by
    rw [syndromeMass_eq, syndromeSpace_inl]
    rfl
  rw [funext heq]
  exact hv

end StabCode
