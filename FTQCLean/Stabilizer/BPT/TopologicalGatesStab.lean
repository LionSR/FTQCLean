/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BPT.Cleaning
import FTQCLean.Stabilizer.BPT.TopologicalGates
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Stabilizer.Hilbert.Encoder

/-!
# Locality-preserving logical gates of stabilizer codes

`BravyiKoenig.mem_hierarchy_of_isLocalityPreserving` takes, besides locality, three hypotheses
on the codes: the logical Pauli operators can be cleaned off thickened regions, every operator
supported on a remaining region compresses to a scalar, and the regions cover the qubits. For
stabilizer codes the first two follow from correctability of the regions:

* an element of the stabilizer fixes the encoder (`toMatrix N * J = J`);
* the Cleaning Lemma turns the logical operator of every logical Pauli operator into one acting
  trivially on a correctable region (`StabCode.IsCorrectable.exists_toMatrix_mul_encoderMatrix`);
* an operator supported on a correctable region is a combination of Pauli operators supported
  there, each detectable, so it compresses to a scalar on the code
  (`StabCode.IsCorrectable.exists_compress_eq_smul`; this is the lemma of Bravyi–König that an
  operator on a correctable region acts on the code as a scalar).

With these, Theorem 1 of Bravyi–König holds for stabilizer codes on any graph once the thickened
regions and the remaining region are correctable
(`BravyiKoenig.mem_hierarchy_of_isLocalityPreserving_stabCode`); the encoding isometries are the
encoders of logical frames (`StabCode.LogicalFrame.encoderMatrix`), so that the logical Pauli
operators are the standard ones. The partition of the lattice `[L]^D` into correctable regions
is in `FTQCLean/Stabilizer/BPT/TopologicalGatesLattice.lean`.

Sources: S. Bravyi, R. König, *Classification of topologically protected gates for local
stabilizer codes*, Phys. Rev. Lett. 110, 170503 (2013), arXiv:1206.1609v1, Theorem 1 and its
proof (Cleaning Lemma, Union Lemma, and the scalar action of operators on correctable regions);
S. Bravyi, B. Terhal, arXiv:0810.1983, Lemma 1 (Cleaning Lemma).

## Main statements

* `StabCode.LogicalFrame.toMatrix_mul_encoderMatrix_of_mem`
* `StabCode.IsCorrectable.exists_toMatrix_mul_encoderMatrix`
* `StabCode.IsCorrectable.exists_compress_eq_smul`
* `BravyiKoenig.mem_hierarchy_of_isLocalityPreserving_stabCode`
-/

open Matrix Symp

namespace StabCode

open Pauli

variable {ι lam : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι}

/-- An element of the stabilizer fixes the encoder of a logical frame: `N J = J`
(Gottesman, Section 3.4.2; used in Bravyi–König, arXiv:1206.1609, proof of Theorem 1). -/
theorem LogicalFrame.toMatrix_mul_encoderMatrix_of_mem (L : S.LogicalFrame lam)
    (z : L.ZeroState) {N : Pauli ι} (hN : N ∈ S) :
    toMatrix N * L.encoderMatrix z = L.encoderMatrix z := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun ψ => ?_
  simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  have hmem : L.encoderMatrix z *ᵥ ψ ∈ S.codeSpace :=
    L.range_encoderMatrix z ▸ LinearMap.mem_range_self (L.encoderMatrix z).mulVecLin ψ
  exact hmem N hN

/-- **Cleaning off a correctable region, for the encoder** (Bravyi–Terhal, Lemma 1;
Bravyi–König, arXiv:1206.1609, proof of Theorem 1). If `M` is correctable, every logical Pauli
operator `q` is implemented on the code by a Pauli operator acting trivially on `M`:
`p J = J q` with `p` supported on the complement of `M`. -/
theorem IsCorrectable.exists_toMatrix_mul_encoderMatrix {M : Finset ι}
    (hM : S.IsCorrectable (M : Set ι)) (L : S.LogicalFrame lam) (z : L.ZeroState)
    (q : Pauli lam) :
    ∃ p : Pauli ι, toMatrix p * L.encoderMatrix z = L.encoderMatrix z * toMatrix q ∧
      ManyBody.IsSupportedOn (X := fun _ : ι => F2) (toMatrix p) (Finset.univ \ M) := by
  have hP : (L.toHom q).toSymp ∈ dual S.hat :=
    mem_normalizer_iff_toSymp.1 (L.toHom_mem_normalizer q)
  obtain ⟨h, hh, hsub⟩ := hM.exists_sub_mem_supported_compl hP
  obtain ⟨N, hN, rfl⟩ := mem_hat.1 hh
  refine ⟨L.toHom q * N, ?_, (Pauli.isSupportedOn_toMatrix _).mono ?_⟩
  · rw [map_mul, Matrix.mul_assoc, L.toMatrix_mul_encoderMatrix_of_mem z hN,
      L.toMatrix_toHom_mul_encoderMatrix]
  · intro i hi
    rw [← toSymp_mul_eq_sub] at hsub
    have := mem_supported_iff.1 hsub
    rw [GenPauli.support_def] at hi
    have hi' := this (Finset.mem_coe.2 hi)
    simpa using hi'

/-- **Operators on a correctable region act on the code as scalars** (Bravyi–König,
arXiv:1206.1609, proof of Theorem 1: "any operator supported on a correctable region acts
trivially on the code space"). If `C` is correctable, every operator `O` supported on `C`
compresses to a scalar, `J† O J = c 1`: `O` is a combination of Pauli operators supported on `C`
(Gottesman, Corollary 2.5), each detectable since correctability leaves no logical operator on
`C` (Gottesman, Theorem 3.4). -/
theorem IsCorrectable.exists_compress_eq_smul {C : Finset ι} (hC : S.IsCorrectable (C : Set ι))
    (L : S.LogicalFrame lam) (z : L.ZeroState) {O : Matrix (ι → F2) (ι → F2) ℂ}
    (hO : ManyBody.IsSupportedOn (X := fun _ : ι => F2) O C) :
    ∃ c : ℂ, (L.encoderMatrix z)ᴴ * O * L.encoderMatrix z = c • 1 := by
  refine (L.encoder z).mem_detectable_iff.1 ?_
  have hspan : O ∈ Submodule.span ℂ ((fun P : Pauli ι => toMatrix P) '' {P | P.support ⊆ C}) := by
    rw [GenPauli.span_toMatrix_support_subset phaseChar isPrimitive_phaseChar_toPhase C]
    exact hO
  refine Submodule.span_le.2 ?_ hspan
  rintro _ ⟨P, hP, rfl⟩
  refine toMatrix_mem_detectable_iff.2 fun hN => hC (Submodule.mem_inf.2
    ⟨mem_normalizer_iff_toSymp.1 hN, mem_supported_iff.2 ?_⟩)
  rw [← GenPauli.support_def]
  exact_mod_cast hP

/-- The projector onto the code space is `J J†` for the encoder `J` of a logical frame. -/
theorem LogicalFrame.projector_eq (L : S.LogicalFrame lam) (z : L.ZeroState) :
    S.projector = L.encoderMatrix z * (L.encoderMatrix z)ᴴ := by
  rw [S.projector_eq_projMatrix]
  exact (L.encoder z).projMatrix_eq

end StabCode

namespace BravyiKoenig

open Pauli Clifford ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph V}

/-- **Bravyi–König, Theorem 1 (general form), for stabilizer codes on a graph.** Let `S₁`, `S₂`
be stabilizer codes on the qubits `V`, with logical frames `L₁`, `L₂` of the same logical qubits
`κ` and encoders `J₁`, `J₂` (`StabCode.LogicalFrame.encoderMatrix`). Let `U` be a unitary with
`U Π₁ U† = Π₂` (the projectors onto the code spaces), locality preserving with radius `ρ` for a
graph `G` on the qubits, and `2^(D-1) ρ ≤ R`. If regions `Λ 0, …, Λ (D-1)` and `C` cover the
qubits, the neighbourhood `N_R(Λ 0)` is correctable for `S₁`, every `N_R(Λ j)` is correctable
for `S₂`, and `C` is correctable for `S₂`, then the logical operator `J₂† U J₁` lies in the
level `D` of the Clifford hierarchy.

The cleaning and correctability hypotheses of `mem_hierarchy_of_isLocalityPreserving` are
derived here from correctability (Cleaning Lemma, and the scalar action of operators on
correctable regions). The regions for the lattice `[L]^D` are constructed in
`BravyiKoenig.mem_hierarchy_of_isLocalityPreserving_lattice`. -/
theorem mem_hierarchy_of_isLocalityPreserving_stabCode {S₁ S₂ : StabCode V}
    (L₁ : S₁.LogicalFrame κ) (L₂ : S₂.LogicalFrame κ) (z₁ : L₁.ZeroState) (z₂ : L₂.ZeroState)
    {U : Matrix (V → F2) (V → F2) ℂ} (hU : U ∈ unitaryGroup (V → F2) ℂ)
    (hmor : U * S₁.projector * Uᴴ = S₂.projector) {ρ : ℕ} (hloc : IsLocalityPreserving G U ρ)
    {D : ℕ} (hD : 1 ≤ D) (Λ : ℕ → Finset V) (C : Finset V)
    (hcover : ∀ v, v ∈ C ∨ ∃ j < D, v ∈ Λ j) {R : ℕ} (hR : 2 ^ (D - 1) * ρ ≤ R)
    (hcorr₁ : S₁.IsCorrectable (graphNeighborhood G (Λ 0) R : Set V))
    (hcorr₂ : ∀ j < D, S₂.IsCorrectable (graphNeighborhood G (Λ j) R : Set V))
    (hC : S₂.IsCorrectable (C : Set V)) :
    (⟨(L₂.encoderMatrix z₂)ᴴ * U * L₁.encoderMatrix z₁,
        logical_mem_unitaryGroup (L₁.conjTranspose_encoderMatrix_mul_self z₁)
          (L₂.conjTranspose_encoderMatrix_mul_self z₂) hU
          (by rw [← L₁.projector_eq z₁, ← L₂.projector_eq z₂]; exact hmor)⟩ :
      Matrix.unitaryGroup (κ → F2) ℂ) ∈ hierarchy κ D :=
  mem_hierarchy_of_isLocalityPreserving (L₁.conjTranspose_encoderMatrix_mul_self z₁)
    (L₂.conjTranspose_encoderMatrix_mul_self z₂) hU
    (by rw [← L₁.projector_eq z₁, ← L₂.projector_eq z₂]; exact hmor) hloc hD Λ C hcover hR
    (fun q => hcorr₁.exists_toMatrix_mul_encoderMatrix L₁ z₁ q)
    (fun j hj q => (hcorr₂ j hj).exists_toMatrix_mul_encoderMatrix L₂ z₂ q)
    (fun _ hO => hC.exists_compress_eq_smul L₂ z₂ hO)

end BravyiKoenig
