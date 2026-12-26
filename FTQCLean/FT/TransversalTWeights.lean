/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal

/-!
# Codes with transversal `π/8` gates: the weight conditions of eq. (11.38)

Let `C` be a CSS code whose `X`-type code `C_X` (the book's `C₂⊥`) has all weights divisible by
`8`, and let `u` be a word such that `wt(u · x)` is divisible by `4` for every `x ∈ C_X`. Since
`wt(u + x) = wt u + wt x − 2 wt(u · x)`, every word of the coset `u + C_X` has the weight of `u`
modulo `8`, so the transversal `π/8` gate `R_{π/8}^{⊗n}` multiplies the coset state
`|u + C_X⟩` by `e^{i(φ + π wt u / 4)}` with `φ = −nπ/8`. If this holds for every `u` in the
book's `C₁ = C_Z⊥`, the transversal `π/8` gate preserves the code space.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 11.5.1, eqs. (11.36)–(11.38).

## Main statements

* `CSSCode.hammingNorm_add_mod_eight_of_weights`: the weight computation before eq. (11.38).
* `CSSCode.transversalT_mulVec_cosetState_of_weights`: eq. (11.38).
* `CSSCode.map_codeSpace_transversalT_of_weights`: the transversal `π/8` gate is a valid gadget
  for a CSS code formed from such a pair of codes.
-/

open Matrix

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- For binary words, `wt(x + y) + 2 wt(x · y) = wt x + wt y`, where `x · y` is the entrywise
product. -/
private theorem hammingNorm_add_add_two_mul_aux (x y : ι → F2) :
    hammingNorm (x + y) + 2 * hammingNorm (fun i => x i * y i) =
      hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if x i + y i ≠ 0 then 1 else 0) + 2 * (if x i * y i ≠ 0 then 1 else 0) =
    (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0)
  generalize x i = a
  generalize y i = b
  revert a b
  decide

/-- The weight computation before eq. (11.38) (Gottesman, Section 11.5.1): if every word of
`C_X` has weight divisible by `8` and `wt(u · x)` is divisible by `4` for every `x ∈ C_X`, then
every word of the coset `u + C_X` has the weight of `u` modulo `8`. -/
theorem hammingNorm_add_mod_eight_of_weights (C : CSSCode ι)
    (h8 : ∀ x ∈ C.C_X, 8 ∣ hammingNorm x) {u : ι → F2}
    (h4 : ∀ x ∈ C.C_X, 4 ∣ hammingNorm (fun i => u i * x i)) :
    ∀ x ∈ C.C_X, hammingNorm (u + x) % 8 = hammingNorm u % 8 := by
  intro x hx
  have h := hammingNorm_add_add_two_mul_aux u x
  obtain ⟨a, ha⟩ := h8 x hx
  obtain ⟨b, hb⟩ := h4 x hx
  omega

variable [DecidableEq ι]

/-- The eighth root of unity `e^{i k π/4}` depends only on `k mod 8`. -/
private theorem exp_nat_mul_pi_div_four_I_mod (k : ℕ) :
    Complex.exp (((k % 8 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp ((k : ℂ) * (Real.pi / 4) * Complex.I) := by
  have hsplit : (k : ℂ) * (Real.pi / 4) * Complex.I =
      ((k / 8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((k % 8 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I := by
    have hnat : (k : ℂ) = 8 * ((k / 8 : ℕ) : ℂ) + ((k % 8 : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod k 8).symm
    rw [hnat]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]

/-- **Eq. (11.38)** (Gottesman, Section 11.5.1): if every word of `C_X` (the book's `C₂⊥`) has
weight divisible by `8` and `wt(u · x)` is divisible by `4` for every `x ∈ C_X`, then the
transversal `π/8` gate multiplies the coset state `|u + C_X⟩` by `e^{i(φ + π wt u / 4)}`, where
`φ = −nπ/8`. The book takes `u` in `C₁`; the identity holds for every such `u`. -/
theorem transversalT_mulVec_cosetState_of_weights (C : CSSCode ι)
    (h8 : ∀ x ∈ C.C_X, 8 ∣ hammingNorm x) {u : ι → F2}
    (h4 : ∀ x ∈ C.C_X, 4 ∣ hammingNorm (fun i => u i * x i)) :
    Clifford.transversalT ι *ᵥ C.cosetState u =
      Complex.exp ((-(Fintype.card ι : ℂ) * (Real.pi / 8) +
        (hammingNorm u : ℂ) * (Real.pi / 4)) * Complex.I) • C.cosetState u := by
  rw [transversalT_mulVec_cosetState C u (C.hammingNorm_add_mod_eight_of_weights h8 h4),
    exp_nat_mul_pi_div_four_I_mod, ← Complex.exp_add, add_mul]

/-- **The transversal `π/8` gate is a valid gadget** (Gottesman, Section 11.5.1, after
eq. (11.38)): if every word of `C_X` (the book's `C₂⊥`) has weight divisible by `8` and
`wt(u · x)` is divisible by `4` for all `u ∈ C_Z⊥` (the book's `C₁`) and `x ∈ C_X`, then the
transversal `π/8` gate maps the code space onto itself. -/
theorem map_codeSpace_transversalT_of_weights (C : CSSCode ι)
    (h8 : ∀ x ∈ C.C_X, 8 ∣ hammingNorm x)
    (h4 : ∀ u ∈ C.C_Z.dual, ∀ x ∈ C.C_X, 4 ∣ hammingNorm (fun i => u i * x i)) :
    C.toStabCode.codeSpace.map (Clifford.transversalT ι).mulVecLin =
      C.toStabCode.codeSpace :=
  C.map_codeSpace_transversalT fun u hu =>
    C.hammingNorm_add_mod_eight_of_weights h8 (h4 u hu)

end CSSCode
