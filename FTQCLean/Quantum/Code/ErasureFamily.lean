/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Erasure

/-!
# Erasures on an arbitrary family of sets (Proposition 2.12)

**Proposition 2.12** (Gottesman, p. 40): let `ℰ` be a set of erasure errors, each one
corresponding to a set of erased sites. Then `Q` corrects `ℰ` iff the reduced state `ρ_S` on `S`
is the same for all codewords whenever `S ∈ ℰ`. Here the family of erased sets is an arbitrary
set `𝓢` of finite sets of sites, and the errors are the erasure errors `erasureOp S x` with
`S ∈ 𝓢`. Two erasure errors on different sets have orthogonal ranges (the flags differ), so
the conditions only involve one set at a time, as the book remarks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 2.5, Proposition 2.12 and its proof, pp. 40-41.

## Main definitions

* `erasureErrorsOn X 𝓢`: the erasure errors on the sets of the family `𝓢`.

## Main statements

* `QCode.corrects_erasureErrorsOn_iff_detects`: correcting the erasures of `𝓢` is detecting
  every operator supported on a member of `𝓢`.
* `QCode.corrects_erasureErrorsOn_iff_regionMatrix`: Proposition 2.12.
-/

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}

/-- The erasure errors on the sets of erased sites of the family `𝓢` (Gottesman,
Proposition 2.12, p. 40): one erasure error `erasureOp S x` for each `S ∈ 𝓢` and each
configuration `x`. -/
def erasureErrorsOn (X : ι → Type*) [∀ i, DecidableEq (X i)] (𝓢 : Set (Finset ι)) :
    Set (Matrix (∀ i, Option (X i)) (∀ i, X i) ℂ) :=
  {E | ∃ S ∈ 𝓢, ∃ x : ∀ i, X i, E = erasureOp S x}

namespace QCode

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- A code corrects the erasure errors on the sets of a family `𝓢` exactly when, for each
`S ∈ 𝓢`, it detects every operator supported on `S` (Gottesman, proof of Proposition 2.12,
p. 41). -/
theorem corrects_erasureErrorsOn_iff_detects {Q : QCode (∀ i, X i)} {𝓢 : Set (Finset ι)} :
    Corrects Q (erasureErrorsOn X 𝓢) ↔
      ∀ S ∈ 𝓢, Detects Q (ManyBody.supportedOperators X S) := by
  constructor
  · intro h S hS
    refine corrects_erasureOp_iff.mp (h.mono ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨S, hS, x, rfl⟩
  · rintro h E ⟨S, hS, x, rfl⟩ F ⟨T, -, y, rfl⟩
    rw [conjTranspose_erasureOp_mul_erasureOp]
    split_ifs
    · exact h S hS (ManyBody.place_mem_supportedOperators _)
    · exact zero_mem _

/-- **Proposition 2.12** (Gottesman, p. 40): a code corrects the erasure errors on the sets of
an arbitrary family `𝓢` exactly when, for every `S ∈ 𝓢`, the reduced state on `S` is the same
for all normalized codewords. Without normalization: the partial trace of `|ψ⟩⟨ψ|` over the
sites outside `S` is `⟨ψ, ψ⟩` times an operator `ρ_S` that does not depend on `ψ`. -/
theorem corrects_erasureErrorsOn_iff_regionMatrix {Q : QCode (∀ i, X i)}
    {𝓢 : Set (Finset ι)} :
    Corrects Q (erasureErrorsOn X 𝓢) ↔
      ∀ S ∈ 𝓢, ∃ ρ₀ : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ,
        ∀ ψ ∈ Q, ManyBody.regionMatrix (vecMulVec ψ (star ψ)) S = (star ψ ⬝ᵥ ψ) • ρ₀ := by
  rw [corrects_erasureErrorsOn_iff_detects]
  exact forall₂_congr fun _ _ ↦ detects_supportedOperators_iff_regionMatrix

end QCode
