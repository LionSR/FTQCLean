/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.BellReadout
import FTQCLean.Quantum.Channel.Control.BellMass
import FTQCLean.Quantum.Channel.Recovery.Correction

/-!
# Recovering a remotely prepared state

The good set may be chosen by a decoder, and need not be
a Hamming ball. The same recovery map works for every source.
The joint controller measurement, classical reply and recovery
map themselves are ideal in these statements.
-/

open Finset Matrix KrausFamily Pauli
open scoped ComplexOrder MatrixOrder

namespace BellPair

variable {ι Ω B : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [Fintype B] [DecidableEq B]
    {L : Ω → Symp ι F2} {K : Ω → Matrix (ι → F2) (ι → F2) ℂ}
    {V : Matrix (ι → F2) B ℂ} {D : KrausFamily (ι → F2) B}
    {𝓔 : Set (Matrix (ι → F2) (ι → F2) ℂ)} {G : Finset (Symp ι F2)}
    {ρ : Matrix B B ℂ} {ω : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ}

/-- **With a twirl.** For an arbitrary realization and an arbitrary
source the trace error after recovery is at most the probability
of a label outside the corrected set. -/
theorem decode_twirl (hV : Vᴴ * V = 1) (hd : IsQECCWith V D 𝓔)
    (hg : ∀ v ∈ G, (hermBasis ι).op v ∈ 𝓔)
    (hk : ∑ i, (K i)ᴴ * K i = 1)
    (hb : ∑ i, branch (pauliMenu L i) (K i) = V * ρ * Vᴴ)
    (hp : ρ.PosSemidef) (hr : ρ.trace = 1) (hw : ω.PosSemidef) (ht : ω.trace = 1) :
    traceDistance
      ((D.comp (readout (pauliMenu L) K)).map ((hermBasis ι).bilateralTwirl ω)) ρ ≤
        1 - ∑ v ∈ G, (hermBasis ι).bellProb ω v := by
  refine (hermBasis ι).traceDistance_twirl_le G
    (hd.isTP.comp (readout_isTP (pauliMenu_unitary L) hk)) hw ht hp hr ?_
  intro v hv
  have he : (KrausFamily.single ((hermBasis ι).op v)).IsTP := by
    rw [isTP_iff_effect_eq_one, effect_single, HermitianErrorBasis.conjTranspose_op,
      HermitianErrorBasis.op_mul_self]
  have hm := hd.map_map_eq hV he (fun _ => Submodule.subset_span (hg v hv)) ρ
  rw [map_comp, readout_pauliBell, hb]
  rwa [KrausFamily.map_single, HermitianErrorBasis.conjTranspose_op] at hm

private theorem conjugated_mem (hg : ∀ v ∈ G, (hermBasis ι).op v ∈ 𝓔)
    (c : Symp ι F2 → ℂ) (u : Symp ι F2) :
    (hermBasis ι).op u * (∑ v ∈ G, c v • (hermBasis ι).op v)ᵀ * ((hermBasis ι).op u)ᴴ ∈
      Submodule.span ℂ 𝓔 := by
  simp only [transpose_sum, transpose_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
  obtain ⟨z, _, hz⟩ := exists_conjugated_transpose u v
  rw [hz]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hg v hv))

/-- **Coherent source without shared randomness.** If each ideal
branch gives the target, the squared fidelity after recovery is at
least the mass in the corrected Bell subspace. The state can be
mixed and the code can be degenerate. -/
theorem decode_coherent (hd : IsQECCWith V D 𝓔)
    (hg : ∀ v ∈ G, (hermBasis ι).op v ∈ 𝓔)
    (hk : ∑ i, (K i)ᴴ * K i = 1)
    (hb : ∀ i, ∃ p : ℂ, branch (pauliMenu L i) (K i) = p • (V * ρ * Vᴴ))
    (hr : ρ.trace = 1) (hw : ω.PosSemidef) :
    ∑ v ∈ G, (hermBasis ι).bellProb ω v ≤
      rootFidelity ((D.comp (readout (pauliMenu L) K)).map ω) ρ ^ 2 := by
  have ht := hd.isTP.comp (readout_isTP (pauliMenu_unitary L) hk)
  refine (hermBasis ι).bellProb_le_fidelity_sq G ht hw fun c => ?_
  dsimp only
  rw [← trace_map ht, map_comp, readout_error (pauliMenu_unitary L), map_sum, trace_sum,
    Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨p, hp⟩ := hb i
  obtain ⟨z, hz⟩ := hd.span.map_conj (conjugated_mem hg c (L i))
  rw [hp, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc _ (V * ρ),
    ← Matrix.mul_assoc _ V, map_smul, pauliMenu, hz, smul_smul, trace_smul, hr,
    smul_eq_mul, mul_one]

end BellPair
