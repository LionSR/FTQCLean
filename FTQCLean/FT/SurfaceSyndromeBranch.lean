/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeSeries

/-!
# Recorded instrument equality up to a common sign

For a fixed physical draw the circuit and the effective instrument agree
up to one real sign on the entire input space. This implies equality of
each unnormalized branch with any untouched reference. The sign is only
a relation between matrix representatives. It is never a control input.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open scoped Kronecker

variable {I A B J : Type}

/-- One sign works for all recorded tapes of this fixed draw. -/
def Represents (K L : I → Matrix B A ℂ) : Prop := ∃ e : F2, ∀ i, K i = F2.sign ℂ e • L i

namespace Represents

variable {K L : I → Matrix B A ℂ}

theorem calibrated (h : Represents K L) : ∃ e : F2, ∀ i, F2.sign ℂ e • K i = L i := by
  obtain ⟨e, k⟩ := h
  exact ⟨e, fun i => by rw [k, smul_smul, F2.sign_mul_self, one_smul]⟩

private theorem sign_real (e : F2) : star (F2.sign ℂ e) = F2.sign ℂ e := by
  simp [F2.sign]

theorem reference [Fintype A] [Fintype J] [DecidableEq J] (h : Represents K L) (i : I)
    (ρ : Matrix (A × J) (A × J) ℂ) :
    (K i ⊗ₖ (1 : Matrix J J ℂ)) * ρ * (K i ⊗ₖ (1 : Matrix J J ℂ))ᴴ =
      (L i ⊗ₖ (1 : Matrix J J ℂ)) * ρ * (L i ⊗ₖ (1 : Matrix J J ℂ))ᴴ := by
  obtain ⟨e, k⟩ := h
  rw [k, smul_kronecker, Matrix.conjTranspose_smul, sign_real, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, F2.sign_mul_self, one_smul]

theorem tp [Fintype I] [Fintype B] [DecidableEq A] (h : Represents K L)
    (t : Kraus.IsTP L) : Kraus.IsTP K := by
  obtain ⟨e, k⟩ := h
  unfold Kraus.IsTP at *
  refine Eq.trans (sum_congr rfl fun i _ => ?_) t
  rw [k, Matrix.conjTranspose_smul, sign_real, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, F2.sign_mul_self, one_smul]

theorem comp {C : Type} [Fintype B] {M N : J → Matrix C B ℂ}
    (a : Represents K L) (b : Represents M N) :
    Represents (fun p : I × J => M p.2 * K p.1) (fun p => N p.2 * L p.1) := by
  obtain ⟨e, k⟩ := a
  obtain ⟨f, m⟩ := b
  exact ⟨e + f, fun p => by
    simp only [k, m, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_add]⟩

theorem after {C : Type} [Fintype A] (h : Represents K L) (M : Matrix A C ℂ) :
    Represents (fun i => K i * M) (fun i => L i * M) := by
  obtain ⟨e, k⟩ := h
  exact ⟨e, fun i => by simp only [k, Matrix.smul_mul]⟩

theorem resolves [Fintype I] [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
    {P : J → Matrix A A ℂ} {S : Submodule ℂ (A → ℂ)} {label : I → J}
    {M N : I → Matrix A A ℂ} (h : Represents M N) (r : Resolves S N P label) :
    Resolves S M P label where
  actual := h.tp r.actual
  ideal := r.ideal
  maps := r.maps
  cut := r.cut
  branch i := by
    obtain ⟨e, k⟩ := h
    obtain ⟨a, l⟩ := r.branch i
    exact ⟨F2.sign ℂ e * a, fun ψ hψ => by rw [k, Matrix.smul_mulVec, l ψ hψ, smul_smul]⟩

end Represents

end LatticeSurgery.Seam.Parallel.Memory.Extraction
