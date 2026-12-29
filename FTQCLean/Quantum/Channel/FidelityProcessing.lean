/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.State.PurificationOverlap
import QICLean.Channel.KrausMap.KrausFamily

/-!
# Grouped purifications and fidelity under channels

Store a purification as a family of matrices with a common row
index. This handles the usual data processing inequality and
state-dependent choices of ensembles with the same argument.
-/

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {A R Ω : Type*} [Fintype A] [DecidableEq A] [Fintype R] [Fintype Ω]
    {X Y : Ω → Matrix A R ℂ} {ρ σ : Matrix A A ℂ}

private def packCols (X : Ω → Matrix A R ℂ) : Matrix A (Ω × R) ℂ :=
  Matrix.of fun i p => X p.1 i p.2

omit [DecidableEq A] [Fintype A] in
private theorem packCols_mul (X Y : Ω → Matrix A R ℂ) :
    packCols X * (packCols Y)ᴴ = ∑ i, X i * (Y i)ᴴ := by
  ext i j
  simp [packCols, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem re_trace_sum_le_rootFidelity (hx : ∑ i, X i * (X i)ᴴ = ρ)
    (hy : ∑ i, Y i * (Y i)ᴴ = σ) :
    (∑ i, X i * (Y i)ᴴ).trace.re ≤ rootFidelity ρ σ := by
  rw [← packCols_mul]
  exact re_trace_mul_conjTranspose_le_rootFidelity ((packCols_mul X X).trans hx)
    ((packCols_mul Y Y).trans hy)

theorem exists_purification_family (hx : ∑ i, X i * (X i)ᴴ = ρ) (hσ : σ.PosSemidef)
    (hd : Fintype.card A ≤ Fintype.card (Ω × R)) :
    ∃ Y : Ω → Matrix A R ℂ, ∑ i, Y i * (Y i)ᴴ = σ ∧
      (∑ i, X i * (Y i)ᴴ).trace = (rootFidelity ρ σ : ℂ) := by
  obtain ⟨Z, hz, he⟩ :=
    exists_purification_overlap ((packCols_mul X X).trans hx) hσ hd
  let Y (i : Ω) : Matrix A R ℂ := Matrix.of fun a b => Z a (i, b)
  have hY : packCols Y = Z := rfl
  exact ⟨Y, by rw [← packCols_mul, hY, hz], by rw [← packCols_mul, hY, he]⟩

end Matrix

/-- **Fidelity data processing** under any finite channel. The
input states may be unnormalized and the output dimension arbitrary. -/
theorem KrausFamily.IsTP.rootFidelity_le {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {K : KrausFamily A B}
    (hk : K.IsTP) {ρ σ : Matrix A A ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    rootFidelity ρ σ ≤ rootFidelity (K.map ρ) (K.map σ) := by
  obtain ⟨Y, hY, he⟩ := exists_purification_overlap hρ.sqrt_gram hσ le_rfl
  have hp (V W : Matrix A A ℂ) :
      ∑ i, K.op i * V * (K.op i * W)ᴴ = K.map (V * Wᴴ) := by
    simp only [KrausFamily.map_apply, conjTranspose_mul, Matrix.mul_assoc]
  have h := re_trace_sum_le_rootFidelity (X := fun i => K.op i * CFC.sqrt ρ)
    (Y := fun i => K.op i * Y) (hp _ _) (hp _ _)
  rwa [hp, KrausFamily.trace_map hk, he, Complex.ofReal_re, hρ.sqrt_gram, hY] at h
