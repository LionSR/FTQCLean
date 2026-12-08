/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Matrix.KroneckerEmbed
import QICLean.Algebra.PartialTrace
import QICLean.Channel.KrausMap.KrausFamilyProd
import Mathlib.Analysis.Matrix.Order

/-!
# Marginals of product Kraus channels

We use the trace-preserving property on the discarded factor and linear
extension from the spanning Kronecker products. The input can be correlated,
and the retained factor can include a reference.

The clean witness replaces the discarded input by any chosen density matrix
and allows a different encoder to act on it.
-/

open Matrix
open scoped ComplexOrder Kronecker

namespace KrausFamily

variable {A A' B B' C : Type}
variable [Fintype A] [Fintype B] [Fintype B'] [DecidableEq B]

/-- A trace-preserving operation on the discarded factor has no effect on the
joint retained marginal. The retained operation may itself be a selected branch. -/
theorem partialTraceRight_map_prod (P : KrausFamily A A') (Q : KrausFamily B B')
    (hQ : Q.IsTP) (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight ((P.prod Q).map ρ) = P.map (partialTraceRight ρ) := by
  have h :
      (partialTraceRightLM ∘ₗ (P.prod Q).map) = P.map ∘ₗ partialTraceRightLM := by
    apply Matrix.linearMap_ext_kronecker
    intro x y
    change partialTraceRight ((P.prod Q).map (x ⊗ₖ y)) =
      P.map (partialTraceRight (x ⊗ₖ y))
    rw [map_prod, partialTraceRight_kronecker, partialTraceRight_kronecker,
      trace_map hQ, LinearMap.map_smul]
  exact LinearMap.congr_fun h ρ

variable {L : Type} [Fintype A'] [Fintype C] [DecidableEq C]

/-- Extend a specified logical good/reference density matrix by a clean input.
If the actual good-side operation and the ideal good encoder agree on the joint
good/reference output, the two encoded outputs have that same joint marginal.
The actual bad input and the replacement can have different basis types. -/
theorem cleanEncoding_extension [Fintype L] [DecidableEq L]
    (P : KrausFamily A A') (Q : KrausFamily B B')
    (G : KrausFamily L A') (E : KrausFamily C B') (hQ : Q.IsTP) (hG : G.IsTP) (hE : E.IsTP)
    (ρ : Matrix (A × B) (A × B) ℂ)
    {good : Matrix L L ℂ} (hg : good.PosSemidef) (hgt : good.trace = 1)
    {clean : Matrix C C ℂ} (hc : clean.PosSemidef) (hct : clean.trace = 1)
    (hmatch : P.map (partialTraceRight ρ) = G.map good) :
    let ξ := good ⊗ₖ clean
    ξ.PosSemidef ∧ ξ.trace = 1 ∧ partialTraceRight ξ = good ∧
      ((G.prod E).map ξ).PosSemidef ∧ ((G.prod E).map ξ).trace = 1 ∧
      partialTraceRight ((P.prod Q).map ρ) = partialTraceRight ((G.prod E).map ξ) := by
  classical
  have hξ := hg.kronecker hc
  have ht : (good ⊗ₖ clean).trace = 1 := by rw [trace_kronecker, hgt, hct, one_mul]
  have hm : partialTraceRight (good ⊗ₖ clean) = good := by
    rw [partialTraceRight_kronecker, hct, one_smul]
  have hGE := hG.prod hE
  refine ⟨hξ, ht, hm, (isKrausCPTP_map hGE).map_posSemidef hξ,
    (trace_map hGE _).trans ht, ?_⟩
  rw [partialTraceRight_map_prod P Q hQ, partialTraceRight_map_prod G E hE, hm, hmatch]

/-- Leading block-local correction admits a clean encoding witness on arbitrary
input. Use the entire actual good/reference input marginal for the retained
input, and any specified clean density matrix for the replacement. -/
theorem leadingCorrection_clean_witness [DecidableEq A]
    (P : KrausFamily A A') (Q : KrausFamily B B')
    (E : KrausFamily C B') (hP : P.IsTP) (hQ : Q.IsTP) (hE : E.IsTP)
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) (hρt : ρ.trace = 1)
    {clean : Matrix C C ℂ} (hc : clean.PosSemidef) (hct : clean.trace = 1) :
    let ξ := partialTraceRight ρ ⊗ₖ clean
    ξ.PosSemidef ∧ ξ.trace = 1 ∧ partialTraceRight ξ = partialTraceRight ρ ∧
      ((P.prod E).map ξ).PosSemidef ∧ ((P.prod E).map ξ).trace = 1 ∧
      partialTraceRight ((P.prod Q).map ρ) = partialTraceRight ((P.prod E).map ξ) :=
  cleanEncoding_extension P Q P E hQ hP hE ρ hρ.partialTraceRight
    ((trace_partialTraceRight ρ).trans hρt) hc hct rfl

end KrausFamily
