/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.PauliPairs
import FTQCLean.Stabilizer.TopologicalCodes.BPT.Cleaning
import FTQCLean.Stabilizer.ErrorStructure.Erasure.CutEntanglement
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Degeneracy of the entanglement spectrum of every logical state

Across any cut, every eigenspace of a codeword's reduced state has dimension
divisible by `2 ^ cutEbits`. This holds for arbitrary logical superpositions,
including on uncorrectable regions, where the spectrum need not be flat.
A restricted check acts on the codeword like an operator on the other side.
It therefore commutes with the marginal. Apply the Pauli-pair dimension theorem
to each eigenspace using a Darboux basis of the restricted space.

For the stabilizer-state case compare Fattal et al., quant-ph/0406168, Theorem 1.
-/

open Module Matrix Symp ManyBody
open scoped InnerProductSpace

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {A : Finset ι}

private theorem exists_cutPauli (v : S.cutSpace A) :
    ∃ L, Pauli.toMatrix (Pauli.herm v.val) = placeOn (X := fun _ => F2) A L := by
  apply (Matrix.isSupportedOn_iff_exists_placeOn (X := fun _ : ι => F2) (S := A)).1
  apply (Pauli.isSupportedOn_toMatrix _).mono
  rw [GenPauli.support_def, Pauli.toSymp_herm]
  exact mem_supported_iff.1 (S.cutSpace_le_supported A v.property)

private noncomputable def cutPauli (v : S.cutSpace A) : Matrix (↥A → F2) (↥A → F2) ℂ :=
  (exists_cutPauli v).choose

private theorem placeOn_cutPauli (v : S.cutSpace A) :
    placeOn (X := fun _ => F2) A (cutPauli v) = Pauli.toMatrix (Pauli.herm v.val) :=
  (exists_cutPauli v).choose_spec.symm

private theorem cutPauli_sq (v : S.cutSpace A) : cutPauli v * cutPauli v = 1 := by
  apply placeOn_injective (X := fun _ => F2) A
  rw [placeOn_mul (X := fun _ : ι => F2) A, placeOn_cutPauli, placeOn_one]
  exact Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_herm _)

private theorem cutPauli_comm (v w : S.cutSpace A) (h : form v.val w.val = 0) :
    cutPauli v * cutPauli w = cutPauli w * cutPauli v := by
  apply placeOn_injective (X := fun _ => F2) A
  rw [placeOn_mul (X := fun _ : ι => F2) A, placeOn_mul (X := fun _ : ι => F2) A,
    placeOn_cutPauli, placeOn_cutPauli, Pauli.toMatrix_mul_eq_iff,
    Pauli.toSymp_herm, Pauli.toSymp_herm]
  exact h

private theorem cutPauli_anti (v w : S.cutSpace A) (h : form v.val w.val = 1) :
    cutPauli v * cutPauli w = -(cutPauli w * cutPauli v) := by
  apply placeOn_injective (X := fun _ => F2) A
  rw [← neg_one_smul ℂ (cutPauli w * cutPauli v), placeOn_smul, neg_one_smul,
    placeOn_mul (X := fun _ : ι => F2) A, placeOn_mul (X := fun _ : ι => F2) A,
    placeOn_cutPauli, placeOn_cutPauli,
    Pauli.toMatrix_mul_eq_neg_iff, Pauli.toSymp_herm, Pauli.toSymp_herm]
  exact h

/-- Conjugation of a local observable by a stabilizer only sees its restriction. -/
private theorem conjugate_restriction (g : Pauli ι) (hg : g.IsHermitian)
    (M : Matrix (ι → F2) (ι → F2) ℂ) (hM : M.IsSupportedOn A)
    (P : Pauli ι) (hP : P.IsHermitian)
    (he : P.toSymp = Symp.restrict (A : Set ι) g.toSymp) :
    Pauli.toMatrix P * M * Pauli.toMatrix P = Pauli.toMatrix g * M * Pauli.toMatrix g := by
  have hcomp : (g * P).support ⊆ Aᶜ := by
    rw [GenPauli.support_def, GenPauli.toSymp_mul, he]
    have hu : g.toSymp ∈ supported ((A : Set ι) ∪ (A : Set ι)ᶜ) := by simp
    have h := Symp.sub_restrict_mem_supported hu
    rw [sub_eq_add_neg, show -Symp.restrict (A : Set ι) g.toSymp =
      Symp.restrict (A : Set ι) g.toSymp by funext i; exact F2.neg_eq _] at h
    exact fun _ hi => Finset.mem_compl.2 (mem_supported_iff.1 h hi)
  have hcomm := ((Pauli.isSupportedOn_toMatrix (g * P)).mono hcomp).commute_of_disjoint
    hM disjoint_compl_left
  rw [map_mul] at hcomm
  have h := congrArg (fun N => Pauli.toMatrix g * N * Pauli.toMatrix P) hcomm
  simpa only [← Matrix.mul_assoc, Pauli.toMatrix_mul_self_of_isHermitian hg, Matrix.one_mul,
    Matrix.mul_assoc _ (Pauli.toMatrix P) (Pauli.toMatrix P),
    Pauli.toMatrix_mul_self_of_isHermitian hP, Matrix.mul_one] using h

private theorem trace_conjugate_fixed {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    {g : Pauli ι} (hg : g ∈ S) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    (Pauli.toMatrix g * M * Pauli.toMatrix g * vecMulVec ψ (star ψ)).trace =
      (M * vecMulVec ψ (star ψ)).trace := by
  have hl := mem_codeSpace.1 hψ g hg
  have hr := congrArg star hl
  rw [star_mulVec, Pauli.conjTranspose_toMatrix, (S.isHermitian hg : g⁻¹ = g)] at hr
  rw [Matrix.mul_assoc _ (Pauli.toMatrix g), mul_vecMulVec, hl, Matrix.mul_assoc,
    trace_mul_comm, Matrix.mul_assoc, vecMulVec_mul, hr]

private theorem cutPauli_commutes_reduced {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (v : S.cutSpace A) :
    let ρ := reducedOn (X := fun _ => F2) A (vecMulVec ψ (star ψ))
    ρ * cutPauli v = cutPauli v * ρ := by
  obtain ⟨s, hs, hv⟩ := v.property
  obtain ⟨g, hg, rfl⟩ := mem_hat.1 hs
  let ρ := reducedOn (X := fun _ => F2) A (vecMulVec ψ (star ψ))
  have hi : cutPauli v * ρ * cutPauli v = ρ := by
    apply Matrix.eq_of_forall_trace_mul_eq
    intro K
    rw [Matrix.mul_assoc (cutPauli v) ρ, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc (cutPauli v) K, Matrix.trace_mul_comm ρ K]
    unfold ρ
    rw [← Matrix.trace_placeOn_mul (X := fun _ : ι => F2) A,
      ← Matrix.trace_placeOn_mul (X := fun _ : ι => F2) A,
      placeOn_mul (X := fun _ : ι => F2) A, placeOn_mul (X := fun _ : ι => F2) A,
      placeOn_cutPauli, conjugate_restriction g (S.isHermitian hg) _
        (isSupportedOn_placeOn (X := fun _ : ι => F2) A K)
        _ (Pauli.isHermitian_herm _) ((Pauli.toSymp_herm _).trans hv.symm),
      trace_conjugate_fixed hψ hg]
  have h := congrArg (fun M => cutPauli v * M) hi
  simpa only [← Matrix.mul_assoc, cutPauli_sq, Matrix.one_mul] using h

/-- **Entanglement spectrum multiplicity.** Each eigenspace of the marginal
of any pure codeword has dimension divisible by the forced Schmidt rank.
There is no normalization or correctability assumption. -/
theorem two_pow_cutEbits_dvd_finrank_eigenspace {ψ : EuclideanSpace ℂ (ι → F2)}
    (hψ : WithLp.ofLp ψ ∈ S.codeSpace) (A : Finset ι) (μ : ℂ) :
    2 ^ S.cutEbits A ∣ finrank ℂ (End.eigenspace
      (toEuclideanLin (regionState (X := fun _ => F2) ψ A)) μ) := by
  obtain ⟨B⟩ := exists_darbouxBasis (S.cutSpace A)
  let x (i : Fin (S.cutEbits A)) : S.cutSpace A := ⟨B.hypX i, B.hypX_mem i⟩
  let z (i : Fin (S.cutEbits A)) : S.cutSpace A := ⟨B.hypZ i, B.hypZ_mem i⟩
  let T (v : S.cutSpace A) := toEuclideanLin (cutPauli v)
  let ρ := regionState (X := fun _ => F2) ψ A
  have hmul (v w : S.cutSpace A) :
      T v * T w = toEuclideanLin (cutPauli v * cutPauli w) :=
    (Matrix.toEuclideanLin_mul _ _).symm
  have hsq (v : S.cutSpace A) : T v * T v = 1 := by
    rw [hmul, cutPauli_sq]
    exact Matrix.toLpLin_one 2
  have hpres (v : S.cutSpace A) : ∀ y ∈ End.eigenspace (toEuclideanLin ρ) μ,
      T v y ∈ End.eigenspace (toEuclideanLin ρ) μ := by
    have hcomm : ρ * cutPauli v = cutPauli v * ρ := cutPauli_commutes_reduced hψ v
    intro y hy
    rw [End.mem_eigenspace_iff] at hy ⊢
    unfold T
    rw [← toEuclideanLin_mul_apply, hcomm, toEuclideanLin_mul_apply, hy, map_smul]
  refine End.two_pow_dvd_finrank_of_pauliPairs (fun i => T (x i)) (fun i => T (z i))
    (fun _ => hsq _) (fun _ => hsq _) ?_ ?_ ?_ _ (fun _ => hpres _) (fun _ => hpres _)
  · intro i
    have h : form (x i).val (z i).val = 1 := (B.form_hypX_hypZ i i).trans (ite_eq_left rfl)
    rw [hmul, hmul, cutPauli_anti (x i) (z i) h, map_neg]
  · intro i j hij
    have h : form (z i).val (x j).val = 0 := (B.form_hypZ_hypX i j).trans (ite_eq_right hij.ne)
    rw [hmul, hmul, cutPauli_comm (z i) (x j) h]
  · intro i j _
    rw [hmul, hmul, cutPauli_comm (z i) (z j) (B.form_hypZ_hypZ i j)]

end StabCode
