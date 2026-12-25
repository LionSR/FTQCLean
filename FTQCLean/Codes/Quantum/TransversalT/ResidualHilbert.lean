/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.LevelHilbert
import FTQCLean.Codes.Quantum.TransversalT.Residual

/-!
# Length bound for every level and every Z distance: the Hilbert-space statement

**Theorem** (`two_pow_mul_le_of_transversalRot`). Let `C` be a CSS code on `n` qubits, with any
number of logical qubits, whose code space is mapped to itself by `(R_{π/2^l})^{⊗n}`
(`transversalRot`), `1 ≤ l`, such that the `2^(l-1)`-th power of this gate is not a scalar on the
code space, and whose Z distance is at least `d ≥ 2`. Then `n + 1 ≥ 2^(l-1) (d + 1)`.

At `d = 3` this is `n ≥ 2^(l+1) - 1` (`two_pow_succ_le_of_transversalRot`). For `T` (`l = 3`)
it gives `n ≥ 23` at `d = 5` and `n ≥ 31` at `d = 7`, weaker than the linear-programming bounds
`29` and `39` of `Hilbert.lean`, which use the X distance as well. The point is that it holds
for every level and every distance.
-/

open Finset

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open CSSCode

/-- The hypotheses of `Level.two_pow_mul_le` from the code space. -/
theorem isLevelCode_of_transversalRot {C : CSSCode ι} {l d : ℕ} (hl : 1 ≤ l)
    (hR : ∀ ψ ∈ C.toStabCode.codeSpace, (transversalRot (Real.pi / 2 ^ l) ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((transversalRot (Real.pi / 2 ^ l) ι) ^ (2 ^ (l - 1))).mulVec ψ = c • ψ)
    (hZ : C.ZDistGE d) : ∃ x, Level.IsLevelCode C.C_X x l d := by
  obtain ⟨x, hx, hodd⟩ : ∃ x ∈ C.C_Z.dual, hammingNorm x % 2 = 1 := by
    by_contra hall
    push Not at hall
    apply hNC
    refine ⟨Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 2 ^ l : ℝ) * Complex.I) ^
      (2 ^ (l - 1)), fun ψ hψ => funext fun s => ?_⟩
    rw [transversalRot_pow_mulVec, Pi.smul_apply, smul_eq_mul, rotEntry, mul_pow]
    by_cases hs : s ∈ C.C_Z.dual
    · rw [exp_pow_of_even hl (Nat.even_iff.2 (by have := hall s hs; omega)), mul_one]
    · rw [(codeSpace_invariant hψ).2 s hs, mul_zero, mul_zero]
  refine ⟨x, fun a ha => ?_, fun a ha => ?_, Nat.odd_iff.2 hodd, fun u hu hxu => ?_⟩
  · have := weight_mod_two_pow hR C.C_Z.dual.zero_mem ha
    simp only [zero_add, hammingNorm_zero, Nat.zero_mod] at this
    exact_mod_cast Nat.dvd_of_mod_eq_zero this
  · have := (Nat.modEq_iff_dvd.1 (weight_mod_two_pow hR hx ha).symm)
    exact_mod_cast this
  · by_contra hlt
    have huZ := hZ u hu (by omega)
    apply hxu
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hx u huZ

/-- **A CSS code with a transversal gate of level `l` and Z distance `d` has at least
`2^(l-1) (d + 1) - 1` qubits.** -/
theorem two_pow_mul_le_of_transversalRot {C : CSSCode ι} {l d : ℕ} (hl : 1 ≤ l)
    (hR : ∀ ψ ∈ C.toStabCode.codeSpace, (transversalRot (Real.pi / 2 ^ l) ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((transversalRot (Real.pi / 2 ^ l) ι) ^ (2 ^ (l - 1))).mulVec ψ = c • ψ)
    (hd : 2 ≤ d) (hZ : C.ZDistGE d) : 2 ^ (l - 1) * (d + 1) ≤ Fintype.card ι + 1 := by
  obtain ⟨x, hx⟩ := isLevelCode_of_transversalRot hl hR hNC hZ
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  exact Level.two_pow_mul_le k hx hd

end TransversalT
