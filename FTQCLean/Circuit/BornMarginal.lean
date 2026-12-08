/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.DecodeMarginal
import QICLean.Algebra.PartialTrace

/-! # Exact decoded Born laws from a retained marginal -/

open Finset
open scoped BigOperators ComplexOrder

namespace FTQCLean

variable {C D B : Type} [Fintype C] [Fintype D] [Fintype B]
  [DecidableEq C] [DecidableEq B]

/-- Summing the raw diagonal over all compatible discarded symbols equals the
corresponding diagonal of the reduced operator. Positivity is not needed. -/
theorem sum_diagonal_fst (ρ : Matrix (C × D) (C × D) ℂ) (c : C) :
    (∑ a : C × D with a.1 = c, (ρ a a).re) = (ρ.partialTraceRight c c).re := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Matrix.partialTraceRight_apply, Complex.re_sum]
  have h (c' : C) : (∑ d : D, if c' = c then (ρ (c', d) (c', d)).re else 0) =
      if c' = c then ∑ d : D, (ρ (c', d) (c', d)).re else 0 := by
    by_cases hc : c' = c <;> simp [hc]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact decoding under a hypothesis on the observed diagonal only. The
retained register can include a measured reference, to obtain a joint law. -/
theorem decodedBorn_eq_of_retained_diagonal
    (decode : C × D → B) (reference : B → C)
    (ρ : Matrix (C × D) (C × D) ℂ) (hρ : ρ.PosSemidef) (p : B → ℝ)
    (hinj : Function.Injective reference)
    (hdecode : ∀ a b, a.1 = reference b → decode a = b)
    (hclean : ∀ c, (ρ.partialTraceRight c c).re = ∑ b with reference b = c, p b)
    (b : B) : (∑ a with decode a = b, (ρ a a).re) = p b :=
  decodedLaw_eq_of_marginal decode Prod.fst reference (fun a => (ρ a a).re) p
    (fun _ => hρ.diag_nonneg.1) hinj hdecode
    (fun c => (sum_diagonal_fst ρ c).trans (hclean c)) b

/-- A sufficient way to establish the observed-diagonal hypothesis is to
compare against an ideal state with an explicitly encoded Born law. -/
theorem decodedBorn_eq_of_ideal_diagonal [DecidableEq D]
    (decode : C × D → B) (encode : B → C × D)
    (ρ ρ₀ : Matrix (C × D) (C × D) ℂ) (hρ : ρ.PosSemidef) (p : B → ℝ)
    (hinj : Function.Injective (Prod.fst ∘ encode))
    (hdecode : ∀ a b, a.1 = (encode b).1 → decode a = b)
    (hdiag : ∀ a, (ρ₀ a a).re = ∑ b with encode b = a, p b)
    (htrace : ρ.partialTraceRight = ρ₀.partialTraceRight)
    (b : B) : (∑ a with decode a = b, (ρ a a).re) = p b := by
  classical
  refine decodedBorn_eq_of_retained_diagonal decode (Prod.fst ∘ encode)
    ρ hρ p hinj hdecode (fun c => ?_) b
  rw [htrace, ← sum_diagonal_fst]
  simp_rw [hdiag]
  have he : univ.filter (fun a : B => encode a ∈
      univ.filter (fun x : C × D => x.1 = c)) =
      univ.filter (fun a : B => (encode a).1 = c) := by ext a; simp
  rw [Finset.sum_fiberwise_eq_sum_filter, he]
  congr 1

end FTQCLean
