/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneThreeRoundRectangle

/-!
# Fixed-record transfer on arbitrary incoming Steane syndrome sectors

For a faulty leading EC the physical branch can act on the logical component of
each incident sector. The transfer entries below are linear maps on the code.
Only 22 outgoing sectors survive the one-error filter. On clean encoded input the
stronger Hadamard replacement has scalar residual Pauli coefficients.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.HadamardRect

namespace Steane713.Syndrome.Layout.ThreeRound.Hadamard

def correctableSectors : Finset Sector := univ.filter fun s => (representative s).weight ≤ 1

theorem sector_counts : Fintype.card Sector = 64 ∧ correctableSectors.card = 22 := by decide

private noncomputable def row (s : Sector) : Ket →ₗ[ℂ] code.codeSpace :=
  (LinearMap.proj s).comp sectorCoordinates.toLinearMap

noncomputable def embedSector (s : Sector) : code.codeSpace →ₗ[ℂ] Ket :=
  (Pauli.toMatrix (representative s)).mulVecLin.comp code.codeSpace.subtype

private theorem row_column (s u : Sector) (ψ : code.codeSpace) :
    row u (embedSector s ψ) = (Pi.single s ψ : Sector → code.codeSpace) u := by
  have h : sectorCoordinates (embedSector s ψ) = Pi.single s ψ := by
    apply sectorCoordinates.symm.injective
    change assemble (sectorCoordinates _) = assemble _
    rw [assemble_coordinates, assemble_single]
    rfl
  exact congrFun h u

/-- A noncorrectable syndrome has zero amplitude on the entire one-error subspace,
also when the data are entangled across different logical and syndrome components. -/
theorem filter_row_zero {u : Sector} (hu : u ∉ correctableSectors) {d : Ket}
    (hd : d ∈ code.errorSpace 1) : sectorCoordinates d u = 0 := by
  have incl : code.errorSpace 1 ≤ LinearMap.ker (row u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨P, hP, ψ, hψ, rfl⟩
    have near {v : Ket} (hv : v ∈ errorSpan ψ) : v ∈ LinearMap.ker (row u) := by
      apply map_errorSpan (L := LinearMap.id) (T := LinearMap.ker (row u)) _ hv
      intro x z hw
      let s : Sector := (report x, report z)
      obtain ⟨hx,hz⟩ := decode_components hw
      have he : representative s = xz x z := by simp [s, representative, hx, hz]
      have hs : s ∈ correctableSectors := mem_filter.mpr ⟨mem_univ _, he ▸ hw⟩
      have hne : u ≠ s := fun h => hu (h ▸ hs)
      change row u (act (xz x z) ψ) = 0
      rw [← he]
      change row u (embedSector s ⟨ψ,hψ⟩) = 0
      rw [row_column, Pi.single_eq_of_ne hne]
    exact near (act_mem hP ψ)
  exact incl hd

/-- The entry between two syndrome sectors of the actual linear branch, including
all raw Kraus factors. The input and output are encoded qubit amplitudes. -/
noncomputable def transfer (L : Ket →ₗ[ℂ] Ket) (u s : Sector) :
    code.codeSpace →ₗ[ℂ] code.codeSpace :=
  (row u).comp (L.comp (embedSector s))

private theorem transfer_row (L : Ket →ₗ[ℂ] Ket) (u : Sector) (d : Ket) :
    row u (L d) = ∑ s, transfer L u s (sectorCoordinates d s) := by
  conv_lhs => rw [← assemble_coordinates d, assemble_apply, map_sum, map_sum]
  rfl

/-- Resolve a physical map with filtered range into its actual syndrome transfer entries. -/
theorem filtered_transfer {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : Ket →ₗ[ℂ] Ket) (hf : ∀ d, L d ∈ code.errorSpace 1) (next : Ket →ₗ[ℂ] V) (d : Ket) :
    next (L d) = ∑ u ∈ correctableSectors, ∑ s : Sector,
      next (embedSector u (transfer L u s (sectorCoordinates d s))) := by
  have restore : next (L d) = ∑ u : Sector, next (embedSector u (row u (L d))) := by
    conv_lhs => rw [← assemble_coordinates (L d), assemble_apply, map_sum]
    rfl
  rw [restore, ← sum_subset (subset_univ correctableSectors)]
  · apply sum_congr rfl
    intro u _
    rw [transfer_row, map_sum, map_sum]
  · intro u _ hu
    have hz : row u (L d) = 0 := filter_row_zero hu (hf d)
    rw [hz, map_zero, map_zero]

/-- The sum ranges over all 64 incoming logical components, including for a faulty leading EC.
This exact replacement before an arbitrary continuation omits the 42 forbidden output
sectors. It allows logical maps depending on both syndrome labels. -/
theorem truncated_all_inputs {V : Type*} [AddCommGroup V] [Module ℂ V]
    (p : Arm) (b : Transcript) (next : Ket →ₗ[ℂ] V) (d : Ket) :
    next (p.prefix b d) = ∑ u ∈ correctableSectors, ∑ s : Sector,
      next (embedSector u (transfer (p.prefix b) u s (sectorCoordinates d s))) :=
  filtered_transfer _ (p.prefix_arbitrary b) next d

end Steane713.Syndrome.Layout.ThreeRound.Hadamard
