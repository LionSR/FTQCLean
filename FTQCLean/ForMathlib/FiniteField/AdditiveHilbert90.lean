/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness

/-!
# Additive Hilbert 90 for finite fields

Let `L / K` be an extension of finite fields with `|K| = q` and `[L : K] = n`. The
*Artin–Schreier map* `℘ y = y ^ q - y` is `K`-linear.

## Main results

* `AdditiveHilbert90.trace_frob`: the trace is invariant under the Frobenius, so `Tr ∘ ℘ = 0`.
* `AdditiveHilbert90.finrank_ker_le_one`: `ker ℘ = {y | y ^ q = y}` has at most `q` elements, so
  it is at most one-dimensional.
* `AdditiveHilbert90.range_eq_ker_trace`: `range ℘ = ker Tr`.
* `AdditiveHilbert90.trace_eq_zero_iff` (**additive Hilbert 90**): `Tr_{L/K}(a) = 0` if and only
  if `a = y ^ q - y` for some `y ∈ L`. For `K = 𝔽_p` this is the solvability criterion for
  Artin–Schreier equations `y ^ p - y = a`.
* `AdditiveHilbert90.card_ker_trace`: the trace-zero elements number `q ^ (n - 1)`.

## References

* R. Lidl, H. Niederreiter, *Finite Fields*, Cambridge University Press (1997), Theorem 2.25.
-/

open Module Polynomial

namespace AdditiveHilbert90

variable (K L : Type*) [Field K] [Field L] [Fintype K] [Finite L] [Algebra K L]

/-- The Artin–Schreier map `y ↦ y ^ q - y` as a `K`-linear map. -/
noncomputable def wp : L →ₗ[K] L :=
  (FiniteField.frobeniusAlgHom K L).toLinearMap - LinearMap.id

variable {K L}

omit [Finite L] in
lemma wp_apply (y : L) : wp K L y = y ^ Fintype.card K - y := rfl

/-- **Frobenius invariance of the trace.** `Tr (y ^ q) = Tr y`. -/
theorem trace_frob (y : L) :
    Algebra.trace K L (y ^ Fintype.card K) = Algebra.trace K L y := by
  apply (algebraMap K L).injective
  rw [trace_eq_sum_automorphisms, trace_eq_sum_automorphisms]
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hτ : τ y = y ^ Fintype.card K := rfl
  rw [← hτ]
  exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl

theorem trace_comp_wp : Algebra.trace K L ∘ₗ wp K L = 0 := by
  ext y
  simp [wp_apply, trace_frob]

/-- `ker ℘` consists of roots of `X ^ q - X`, so it has at most `q` elements. -/
theorem card_ker_le :
    Nat.card (LinearMap.ker (wp K L)) ≤ Fintype.card K := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  set P : L[X] := X ^ Fintype.card K - X
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  calc Nat.card (LinearMap.ker (wp K L))
      ≤ P.roots.toFinset.card := by
        rw [← Nat.card_eq_finsetCard]
        refine Nat.card_le_card_of_injective
          (fun y => (⟨y.1, ?_⟩ : P.roots.toFinset)) fun a b h => ?_
        · rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
          have := y.2
          rw [LinearMap.mem_ker, wp_apply] at this
          simp [P, this]
        · exact Subtype.ext (congrArg Subtype.val h :)
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = Fintype.card K := FiniteField.X_pow_card_sub_X_natDegree_eq L hq

theorem finrank_ker_le_one : finrank K (LinearMap.ker (wp K L)) ≤ 1 := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have h := card_ker_le (K := K) (L := L)
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card] at h
  by_contra hlt
  have : Fintype.card K ^ 2 ≤ Fintype.card K ^ finrank K (LinearMap.ker (wp K L)) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- **`range ℘ = ker Tr`.** -/
theorem range_eq_ker_trace : LinearMap.range (wp K L) = LinearMap.ker (Algebra.trace K L) := by
  have hle : LinearMap.range (wp K L) ≤ LinearMap.ker (Algebra.trace K L) := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, trace_comp_wp, LinearMap.zero_apply]
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker (wp K L)
  have h2 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [Module.Dual.range_eq_top_of_ne_zero (Algebra.trace_ne_zero K L), finrank_top,
    finrank_self] at h2
  have h3 := finrank_ker_le_one (K := K) (L := L)
  omega

/-- **Additive Hilbert 90.** `Tr_{L/K}(a) = 0` if and only if `a = y ^ q - y` for some `y`. -/
theorem trace_eq_zero_iff (a : L) :
    Algebra.trace K L a = 0 ↔ ∃ y : L, y ^ Fintype.card K - y = a := by
  rw [← LinearMap.mem_ker, ← range_eq_ker_trace, LinearMap.mem_range]
  rfl

/-- The trace-zero elements form a hyperplane: there are `q ^ (n - 1)` of them. -/
theorem card_ker_trace :
    Nat.card (LinearMap.ker (Algebra.trace K L)) = Fintype.card K ^ (finrank K L - 1) := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
  have h2 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [Module.Dual.range_eq_top_of_ne_zero (Algebra.trace_ne_zero K L), finrank_top,
    finrank_self] at h2
  congr 1
  omega

end AdditiveHilbert90
