/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.BornMarginal
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.AlphabetBasis

/-! # Exact terminal readout over a finite qudit alphabet -/

open Finset
open scoped BigOperators ComplexOrder

namespace FTQCLean.AharonovBenOr.Word

variable {ι α : Type} [DecidableEq α]
  {m r k : Nat}

abbrev QuditOutputBasis (mask : ι → Labels m r) (α : Type) :=
  (CleanAddress mask → α) × (DirtyAddress mask → α)

/-- The ideal terminal repetition encoding on all physical coordinates. -/
def encodeRepetition (mask : ι → Labels m r) (b : ι → α) : QuditOutputBasis mask α :=
  basisSplit α mask (fun i => repetition (b i) r)

/-- Decode all logical symbols from raw outputs by recursive majority. -/
def decodeReadout (alphabet : List α) (fallback : α) (mask : ι → Labels m r)
    (a : QuditOutputBasis mask α) : ι → α :=
  fun i => majority alphabet fallback ((basisSplit α mask).symm a i)

theorem decodeReadout_of_clean_eq
    (alphabet : List α) (fallback : α) (mask : ι → Labels m r)
    (hradius : 2 * k < m) (hm : ∀ i, Labels.Sparse k (mask i))
    (hall : ∀ a, a ∈ alphabet) (a : QuditOutputBasis mask α) (b : ι → α)
    (hview : a.1 = (encodeRepetition mask b).1) :
    decodeReadout alphabet fallback mask a = b := by
  apply majority_of_basisSplit_clean_eq alphabet fallback mask hradius hm (fun i => hall (b i))
  rwa [Equiv.apply_symm_apply]

variable [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Equality of retained reduced states suffices for exact qudit readout on
all logical outputs jointly. This assertion does not posit a fault-tolerant
syndrome circuit: it consumes the clean marginal identity. -/
theorem decodedReadout_eq_of_ideal_diagonal
    (alphabet : List α) (fallback : α) (mask : ι → Labels m r)
    (hradius : 2 * k < m) (hm : ∀ i, Labels.Sparse k (mask i))
    (hall : ∀ a, a ∈ alphabet)
    (ρ ρ₀ : Matrix (QuditOutputBasis mask α) (QuditOutputBasis mask α) ℂ)
    (hρ : ρ.PosSemidef) (p : (ι → α) → ℝ)
    (hdiag : ∀ a, (ρ₀ a a).re = ∑ b with encodeRepetition mask b = a, p b)
    (htrace : ρ.partialTraceRight = ρ₀.partialTraceRight)
    (b : ι → α) : (∑ a with decodeReadout alphabet fallback mask a = b, (ρ a a).re) = p b := by
  have hd := decodeReadout_of_clean_eq alphabet fallback mask hradius hm hall
  have hinj : Function.Injective (Prod.fst ∘ encodeRepetition (α := α) mask) := by
    intro x y he
    exact (hd (encodeRepetition mask x) x rfl).symm.trans (hd (encodeRepetition mask x) y he)
  exact FTQCLean.decodedBorn_eq_of_ideal_diagonal (decodeReadout alphabet fallback mask)
    (encodeRepetition mask) ρ ρ₀ hρ p hinj hd hdiag htrace b

end FTQCLean.AharonovBenOr.Word
