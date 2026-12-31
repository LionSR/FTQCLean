/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.RecoveryCost

/-!
# Kraus count and a pure environment of specified size

If a control preserves the register size, a bound on its Kraus count
is exactly a bound on the dimension of a clean ancillary register. The
ancilla starts in a prescribed basis state, a unitary acts on both
registers, then the ancilla is discarded. Its dimension need only be
an upper bound on the Kraus count and need not equal it.

This is the finite dimensional Stinespring construction with no
additional copy of the input register.
-/

open Matrix
open scoped Kronecker

namespace KrausFamily

variable {X K : Type} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]

/-- A unitary realization on the register and a pure environment. -/
def PureEnvironment (k₀ : K) (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) : Prop :=
  ∃ U : Matrix (X × K) (X × K) ℂ, U.IsUnitaryBetween ∧
    ∀ ρ : Matrix X X ℂ, Φ ρ =
      let J := basisInclusion (Function.Embedding.sectL X k₀)
      partialTraceRight (U * (J * ρ * Jᴴ) * Uᴴ)

theorem IsTP.pureEnvironment {D : KrausFamily X X} (hd : D.IsTP)
    (k₀ : K) (hk : Fintype.card D.Index ≤ Fintype.card K) : PureEnvironment k₀ D.map := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
  let B := basisInclusion e
  have hb : Bᴴ * B = 1 := basisInclusion_isIsometry e
  let L := (1 : Matrix X X ℂ) ⊗ₖ B
  let S := stinespringVGen D.op
  let J := basisInclusion (Function.Embedding.sectL X k₀)
  have hj : Jᴴ * J = 1 := basisInclusion_isIsometry _
  have hs : Sᴴ * S = 1 := D.stinespringVGen_conjTranspose_mul.trans hd
  have hl : Lᴴ * L = 1 := IsIsometry.kronecker _ _ (by simp [IsIsometry]) hb
  have he : (L * S)ᴴ * (L * S) = Jᴴ * J := hj.symm ▸ IsIsometry.mul _ _ hl hs
  obtain ⟨U, hu, hU⟩ := Reliability.Decode.transport (L * S) J rfl he
  refine ⟨U, hu, fun ρ ↦ ?_⟩
  have hr : U * (J * ρ * Jᴴ) * Uᴴ = L * (S * ρ * Sᴴ) * Lᴴ := by
    calc
      _ = (U * J) * ρ * (U * J)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [← hU]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  change D.map ρ = partialTraceRight (U * (J * ρ * Jᴴ) * Uᴴ)
  rw [hr, show L = (1 : Matrix X X ℂ) ⊗ₖ B from rfl,
    partialTraceRight_kronecker_conj_of_right_isometry _ _ hb, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, D.map_eq_partialTraceRight]

/-- The Kraus representation is existential, so repeated or zero
operators in a given representation do not affect the price. -/
theorem pureEnvironment_iff (k₀ : K) (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) :
    PureEnvironment k₀ Φ ↔ ∃ D : KrausFamily X X, D.IsTP ∧
      Fintype.card D.Index ≤ Fintype.card K ∧ D.map = Φ := by
  constructor
  · rintro ⟨U, hu, he⟩
    let J := basisInclusion (Function.Embedding.sectL X k₀)
    let S := U * J
    let D : KrausFamily X X := ⟨K, fun k ↦ S.submatrix (fun x ↦ (x, k)) id⟩
    have hs : Sᴴ * S = 1 := IsIsometry.mul _ _ hu.1 (basisInclusion_isIsometry _)
    have hd : D.IsTP := D.stinespringVGen_conjTranspose_mul.symm.trans hs
    refine ⟨D, hd, le_rfl, LinearMap.ext fun ρ ↦ ?_⟩
    rw [he, D.map_eq_partialTraceRight]
    change partialTraceRight (S * ρ * Sᴴ) = partialTraceRight (U * (J * ρ * Jᴴ) * Uᴴ)
    simp only [S, conjTranspose_mul, Matrix.mul_assoc]
  · rintro ⟨D, hd, hk, rfl⟩
    exact hd.pureEnvironment k₀ hk

end KrausFamily
