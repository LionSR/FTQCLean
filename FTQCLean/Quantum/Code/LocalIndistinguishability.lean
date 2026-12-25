/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Singleton

/-!
# Local indistinguishability of codewords

A code of distance `d` hides its encoded information from every set of fewer than `d` sites:
the reduced state of a normalized codeword on such a set does not depend on the codeword, and
no measurement on those sites tells two codewords apart. For a code of distance `2 t + 1`, the
sets in question are those of at most `2 t` sites.

Source: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 1, Section 2.4, Theorem 2.10.

## Main statements

* `QCode.DistGE.regionMatrix_eq`: for a code of distance at least `d` and a set `S` of fewer than
  `d` sites, normalized codewords have the same reduced state on `S`.
* `QCode.DistGE.regionMatrix_eq_of_card_le`: Theorem 2.10, for distance `2 t + 1` and at most `2 t`
  sites.
* `QCode.DistGE.expectation_eq`: normalized codewords give the same expectation value to every
  operator supported on fewer than `d` sites.
-/

open Matrix

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **Local indistinguishability** (Trivedi, NAT3045 (2026), Part 1, Theorem 2.10, in the form
"fewer than `d` sites"): if the code `Q` has distance at least `d` and `S` is a set of fewer
than `d` sites, then two codewords of equal norm have the same partial trace over the sites
outside `S`; for normalized codewords this is the same reduced state on `S`. -/
theorem DistGE.regionMatrix_eq {Q : QCode (∀ i, X i)} {d : ℕ} (hQ : DistGE Q d) {S : Finset ι}
    (hS : S.card < d) {ψ₁ ψ₂ : (∀ i, X i) → ℂ} (h₁ : ψ₁ ∈ Q) (h₂ : ψ₂ ∈ Q)
    (hn : star ψ₁ ⬝ᵥ ψ₁ = star ψ₂ ⬝ᵥ ψ₂) :
    ManyBody.regionMatrix (vecMulVec ψ₁ (star ψ₁)) S =
      ManyBody.regionMatrix (vecMulVec ψ₂ (star ψ₂)) S := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_regionMatrix_vecMulVec_eq (hQ S hS)
  rw [hρ₀ ψ₁ h₁ ψ₁ h₁, hρ₀ ψ₂ h₂ ψ₂ h₂, hn]

/-- **Local indistinguishability** (Trivedi, NAT3045 (2026), Part 1, Theorem 2.10): for a code
of distance `2 t + 1`, normalized codewords `ψ₁`, `ψ₂` satisfy
`Tr_{Sᶜ} |ψ₁⟩⟨ψ₁| = Tr_{Sᶜ} |ψ₂⟩⟨ψ₂|` for every set `S` of at most `2 t` sites.

The theorem holds for any register, not only for qubits, and only needs distance at least
`2 t + 1`. The codewords are states, that is, unit vectors, as the proof's use of
`⟨ψᵢ|ψᵢ⟩ = 1` presumes; the printed statement, for any two codewords, fails for `ψ₂ = 2 ψ₁`.
Recorded in `docs/paper-gaps/trivedi_local_indistinguishability_normalization.tex`. -/
theorem DistGE.regionMatrix_eq_of_card_le {Q : QCode (∀ i, X i)} {t : ℕ}
    (hQ : DistGE Q (2 * t + 1)) {S : Finset ι} (hS : S.card ≤ 2 * t)
    {ψ₁ ψ₂ : (∀ i, X i) → ℂ} (h₁ : ψ₁ ∈ Q) (h₂ : ψ₂ ∈ Q) (hn₁ : star ψ₁ ⬝ᵥ ψ₁ = 1)
    (hn₂ : star ψ₂ ⬝ᵥ ψ₂ = 1) :
    ManyBody.regionMatrix (vecMulVec ψ₁ (star ψ₁)) S =
      ManyBody.regionMatrix (vecMulVec ψ₂ (star ψ₂)) S :=
  hQ.regionMatrix_eq (Nat.lt_succ_of_le hS) h₁ h₂ (hn₁.trans hn₂.symm)

/-- No measurement on fewer than `d` sites distinguishes normalized codewords of a code of
distance at least `d`: every operator supported there has the same expectation value in both
(Trivedi, NAT3045 (2026), Part 1, Section 2.4, the remark before Theorem 2.10 and the first
step of its proof). -/
theorem DistGE.expectation_eq {Q : QCode (∀ i, X i)} {d : ℕ} (hQ : DistGE Q d) {S : Finset ι}
    (hS : S.card < d) {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hA : A ∈ ManyBody.supportedOperators X S)
    {ψ₁ ψ₂ : (∀ i, X i) → ℂ} (h₁ : ψ₁ ∈ Q) (h₂ : ψ₂ ∈ Q) (hn₁ : star ψ₁ ⬝ᵥ ψ₁ = 1)
    (hn₂ : star ψ₂ ⬝ᵥ ψ₂ = 1) :
    star ψ₁ ⬝ᵥ (A *ᵥ ψ₁) = star ψ₂ ⬝ᵥ (A *ᵥ ψ₂) := by
  obtain ⟨c, hc⟩ := hQ S hS hA
  rw [hc ψ₁ h₁ ψ₁ h₁, hc ψ₂ h₂ ψ₂ h₂, hn₁, hn₂]

end QCode
