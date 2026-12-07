/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Distance
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Erasure errors and reduced states

An erasure of a site replaces its state by a flag state `⊥` orthogonal to all its basis
states: the basis type `X i` of the site becomes `Option (X i)`, with `none` as the flag. An
erasure error on a set `S` of sites is therefore a rectangular operator, from the register `X`
to the register `fun i ↦ Option (X i)`. Since the flags show which sites were erased, a code
corrects erasures on up to `t` sites exactly when, for each set `S` of at most `t` sites, it
corrects all operators supported on `S`; and this holds exactly when the distance is at least
`t + 1`. A code corrects all operators supported on `S` exactly when the reduced state on `S`
is the same for all codewords.

Source: Gottesman, Definition 1.6 (p. 17), Definition 1.10 (p. 18), Section 2.4.2 (p. 33,
erasures as maps from qubits to qutrits), Theorem 2.10 (p. 39), Proposition 2.12 (p. 40).

## Main definitions

* `Matrix.erasureOp S x`: the erasure error on the sites of `S` that sends the configuration
  `x` on `S` to the flags and annihilates the other configurations on `S`.
* `erasureErrors X t`: the erasure errors on sets of at most `t` sites.

## Main statements

* `QCode.corrects_erasureOp_iff`: correcting the erasures on `S` is the same as detecting all
  operators supported on `S`.
* `QCode.distGE_succ_iff_corrects_erasureErrors`: Theorem 2.10: distance at least `t + 1`
  exactly when the code corrects `t` erasure errors, with one recovery for all sets.
* `QCode.detects_supportedOperators_iff_reducedOn`: Proposition 2.12.
-/

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}

namespace Matrix

/-- The erasure error on the set `S` of sites labelled by the configuration `x`: on a site of
`S` it is `|⊥⟩⟨x i|`, where `⊥ = none` is the flag state, and on a site outside `S` it is the
inclusion of the basis states of the site (Gottesman, Definitions 1.6 and 1.10, pp. 17-18).
Only the values of `x` on `S` matter.

**Book ambiguity:** Definition 1.6 describes a qubit erasure error as an error "which maps all
qubit states to a third state". No single linear operator does that; the erasure of a site is
the operation with the Kraus operators `|⊥⟩⟨a|`, one for each basis state `a`, and these are
the factors used here. -/
def erasureOp [∀ i, DecidableEq (X i)] (S : Finset ι) (x : ∀ i, X i) :
    Matrix (∀ i, Option (X i)) (∀ i, X i) ℂ :=
  piKron fun i ↦
    if i ∈ S then Matrix.single none (x i) (1 : ℂ)
    else Matrix.of fun (a : Option (X i)) (b : X i) ↦ if a = some b then 1 else 0

end Matrix

/-- The erasure errors on sets of at most `t` sites of the register `X`
(Gottesman, Definition 1.10, p. 18). Each has a definite set of erased sites. -/
def erasureErrors (X : ι → Type*) [∀ i, DecidableEq (X i)] (t : ℕ) :
    Set (Matrix (∀ i, Option (X i)) (∀ i, X i) ℂ) :=
  {E | ∃ S : Finset ι, S.card ≤ t ∧ ∃ x : ∀ i, X i, E = erasureOp S x}

namespace QCode

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

-- SKEL unit=quantum.erasure size=M route=`(erasureOp S x)ᴴ * erasureOp S y` is the matrix unit
--   on `S` placed on the register (`piKron_mul`, `placeOn_apply`); these span the operators
--   supported on `S` (`isSupportedOn_iff_exists_placeOn`), which contain `1` and are closed
--   under `ᴴ` and products
/-- A code corrects the erasure errors on a fixed set `S` of sites exactly when it detects
every operator supported on `S` (Gottesman, proof of Proposition 2.12, p. 41: once `S` is
fixed, correcting erasures on `S` is correcting arbitrary operators supported on `S`). -/
theorem corrects_erasureOp_iff {Q : QCode (∀ i, X i)} {S : Finset ι} :
    Corrects Q (Set.range (erasureOp (X := X) S)) ↔ Detects Q (supportedOperators X S) := by
  sorry

-- SKEL unit=quantum.erasure size=M route=erasure errors with different sets of erased sites
--   have `Eᴴ F = 0`, because a flag is orthogonal to the basis states; for equal sets use
--   `corrects_erasureOp_iff`
/-- **Correction of erasure errors** (Gottesman, Theorem 2.10, p. 39): a code has distance at
least `t + 1` exactly when it corrects the erasure errors on all sets of at most `t` sites. In
particular a code of distance `d` corrects `d - 1` erasure errors. One recovery serves all
sets of erased sites, because the flags record which sites were erased. -/
theorem distGE_succ_iff_corrects_erasureErrors {Q : QCode (∀ i, X i)} {t : ℕ} :
    DistGE Q (t + 1) ↔ Corrects Q (erasureErrors X t) := by
  sorry

-- SKEL unit=quantum.erasure size=M route=by `mem_detectable_iff_diag` and
--   `isSupportedOn_iff_exists_placeOn` the left side says that `Tr (K ρ_S(ψ))` is a multiple
--   of `⟨ψ, ψ⟩` for every `K` (`trace_placeOn_mul`); take `ρ₀` from a unit codeword
/-- **Erasures and reduced states** (Gottesman, Proposition 2.12, p. 40): a code corrects the
erasures on the set `S`, that is, it detects every operator supported on `S`, exactly when the
reduced state on `S` is the same for all normalized codewords. Without normalization: the
partial trace of `|ψ⟩⟨ψ|` over the sites outside `S` is `⟨ψ, ψ⟩` times a fixed operator. -/
theorem detects_supportedOperators_iff_reducedOn {Q : QCode (∀ i, X i)} {S : Finset ι} :
    Detects Q (supportedOperators X S) ↔
      ∃ ρ₀ : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ, ∀ ψ ∈ Q,
        reducedOn S (vecMulVec ψ (star ψ)) = (star ψ ⬝ᵥ ψ) • ρ₀ := by
  sorry

end QCode
