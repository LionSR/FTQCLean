/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Pauli.Matrix.Qubit
import FTQCSkel.Pauli.Weight
import FTQCSkel.Quantum.Code.Distance

/-!
# Pauli matrices as local operators

The matrix of an element of a Pauli group is supported, as an operator on the register, on the
support of the element, and its weight as an operator is the weight of the element. The
matrices of the elements supported on a set of sites span the operators supported on that set,
and those of the elements of weight at most `t` span the errors on at most `t` sites. Hence a
code on qubits corrects all errors on `t` qubits as soon as it corrects the Pauli operators of
weight at most `t`, and its distance can be read on the Pauli operators.

The statements about supports hold for the representation of any Pauli group `GenPauli ι φ` by
a character of its phases; they are stated in that generality and specialised to qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Definition 1.9 and Corollary 2.5 with the remark after it, pp. 18 and 33-34, and
Section 3.2, p. 45.

## Main statements

* `GenPauli.isSupportedOn_toMatrix_iff`: the matrix of `P` is supported on `T` exactly when
  the support of `P` is contained in `T`.
* `GenPauli.opWeight_toMatrix`: the two notions of weight agree.
* `GenPauli.span_toMatrix_weight_le`: the matrices of the elements of weight at most `t` span
  the errors on at most `t` sites.
* `QCode.corrects_siteErrors_iff_pauli`: Corollary 2.5 for Pauli errors.
* `QCode.distGE_iff_pauli`: the distance of a code on qubits is decided by Pauli operators.
-/

open Matrix

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] [Fintype K] [DecidableEq K]
  [AddCommGroup A] {φ : K →+ A}

-- SKEL unit=stab.bridge size=M route=`toMatrix_apply`: the entry at `(t, s)` vanishes unless
--   `t = s + P.x`, so unless `t` and `s` agree outside the support; the nonzero entries are
--   `χ P.phase * χ (φ (P.z ⬝ᵥ s))`, and `P.z ⬝ᵥ s` only involves the sites of the support
/-- The matrix of an element of a Pauli group is supported on the support of the element
(Gottesman, Definition 1.9, p. 18, and Section 3.2, p. 45). -/
theorem isSupportedOn_toMatrix (χ : AddChar A ℂ) (P : GenPauli ι φ) :
    Matrix.IsSupportedOn (X := fun _ : ι => K) (toMatrix χ P) P.support := by
  sorry

-- SKEL unit=stab.bridge size=M route=one way `isSupportedOn_toMatrix` and
--   `Matrix.IsSupportedOn.mono`; conversely at a site `i ∉ T` with `P.x i ≠ 0` an entry with
--   different values at `i` is nonzero, and with `P.x i = 0`, `P.z i ≠ 0` primitivity gives
--   `a` with `χ (φ (P.z i * a)) ≠ 1`, so two diagonal entries differing only at `i` differ
/-- The matrix of an element of a Pauli group is supported on a set of sites exactly when the
support of the element is contained in it (Gottesman, Definition 1.9, p. 18). -/
theorem isSupportedOn_toMatrix_iff (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (P : GenPauli ι φ) (T : Finset ι) :
    Matrix.IsSupportedOn (X := fun _ : ι => K) (toMatrix χ P) T ↔ P.support ⊆ T := by
  sorry

-- SKEL unit=stab.bridge size=S route=`Matrix.opSupport_subset_iff` and
--   `isSupportedOn_toMatrix_iff` show that the operator support is `P.support`
/-- The weight of the matrix of an element of a Pauli group, as an operator on the register,
is the weight of the element (Gottesman, Definition 1.9, p. 18). -/
theorem opWeight_toMatrix (χ : AddChar A ℂ) (hψ : (χ.compAddMonoidHom φ).IsPrimitive)
    (P : GenPauli ι φ) :
    Matrix.opWeight (X := fun _ : ι => K) (toMatrix χ P) = P.weight := by
  sorry

-- SKEL unit=stab.bridge size=L route=`⊆` by `isSupportedOn_toMatrix`; for `⊇` expand an
--   operator `M` supported on `T` in the basis `matrixBasis` (`eq_sum_trace_smul_toMatrix`):
--   the coefficient of `ofSymp v` is a trace of `(toMatrix (ofSymp v))ᴴ * M`, which vanishes
--   when the support of `v` is not in `T` (sum over the value at a site outside `T`, where
--   `M` acts as the identity and the Pauli matrix is traceless)
/-- The matrices of the elements of a Pauli group supported on a set `T` of sites span the
operators supported on `T` (Gottesman, Corollary 2.5, p. 33). -/
theorem span_toMatrix_support_subset [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (T : Finset ι) :
    Submodule.span ℂ ((fun P : GenPauli ι φ => toMatrix χ P) '' {P | P.support ⊆ T}) =
      Subalgebra.toSubmodule (supportedOperators (fun _ : ι => K) T).toSubalgebra := by
  sorry

-- SKEL unit=stab.bridge size=S route=`siteErrors` is the supremum of the operators supported
--   on the sets with at most `t` sites; apply `span_toMatrix_support_subset` to each and
--   `Submodule.span_iUnion`
/-- The matrices of the elements of a Pauli group of weight at most `t` span the errors on at
most `t` sites (Gottesman, Corollary 2.5 and the remark after it, pp. 33-34). -/
theorem span_toMatrix_weight_le [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (t : ℕ) :
    Submodule.span ℂ ((fun P : GenPauli ι φ => toMatrix χ P) '' {P | P.weight ≤ t}) =
      siteErrors (fun _ : ι => K) t := by
  sorry

end GenPauli

namespace Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a Pauli operator on qubits is supported on the support of the operator. -/
theorem isSupportedOn_toMatrix (P : Pauli ι) :
    Matrix.IsSupportedOn (X := fun _ : ι => F2) (toMatrix P) P.support :=
  GenPauli.isSupportedOn_toMatrix phaseChar P

/-- The weight of a Pauli matrix on qubits is the weight of the Pauli operator. -/
theorem opWeight_toMatrix (P : Pauli ι) :
    Matrix.opWeight (X := fun _ : ι => F2) (toMatrix P) = P.weight :=
  GenPauli.opWeight_toMatrix phaseChar isPrimitive_phaseChar_toPhase P

/-- A Pauli matrix of weight at most `t` is an error on at most `t` qubits. -/
theorem toMatrix_mem_siteErrors {P : Pauli ι} {t : ℕ} (h : P.weight ≤ t) :
    toMatrix P ∈ siteErrors (fun _ : ι => F2) t :=
  (isSupportedOn_toMatrix P).mem_siteErrors h

/-- The Pauli matrices of weight at most `t` span the errors on at most `t` qubits (Gottesman,
Corollary 2.5 and the remark after it, pp. 33-34). -/
theorem span_toMatrix_weight_le (t : ℕ) :
    Submodule.span ℂ (toMatrix '' {P : Pauli ι | P.weight ≤ t}) =
      siteErrors (fun _ : ι => F2) t :=
  GenPauli.span_toMatrix_weight_le phaseChar isPrimitive_phaseChar_toPhase t

end Pauli

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A code on qubits corrects all errors on at most `t` qubits exactly when it corrects the
Pauli operators of weight at most `t`
(Gottesman, Corollary 2.5, p. 33, in the form of the remark after it). -/
theorem corrects_siteErrors_iff_pauli {Q : QCode (ι → F2)} {t : ℕ} :
    Corrects Q (siteErrors (fun _ : ι => F2) t : Set (Matrix (ι → F2) (ι → F2) ℂ)) ↔
      Corrects Q (Pauli.toMatrix '' {P : Pauli ι | P.weight ≤ t}) := by
  rw [← Pauli.span_toMatrix_weight_le, corrects_span_iff]

/-- A code on qubits has distance at least `2 t + 1` exactly when it corrects the Pauli
operators of weight at most `t`. -/
theorem distGE_iff_corrects_pauli {Q : QCode (ι → F2)} {t : ℕ} :
    DistGE (X := fun _ : ι => F2) Q (2 * t + 1) ↔
      Corrects Q (Pauli.toMatrix '' {P : Pauli ι | P.weight ≤ t}) := by
  rw [distGE_iff_corrects_siteErrors, corrects_siteErrors_iff_pauli]

/-- A code on qubits has distance at least `d + 1` exactly when every Pauli operator of weight
at most `d` is detectable. -/
theorem distGE_succ_iff_pauli {Q : QCode (ι → F2)} {d : ℕ} :
    DistGE (X := fun _ : ι => F2) Q (d + 1) ↔
      ∀ P : Pauli ι, P.weight ≤ d → Pauli.toMatrix P ∈ detectable Q := by
  rw [distGE_succ_iff_siteErrors_le, ← Pauli.span_toMatrix_weight_le, Submodule.span_le]
  constructor
  · intro h P hP
    exact h ⟨P, hP, rfl⟩
  · rintro h _ ⟨P, hP, rfl⟩
    exact h P hP

/-- A code on qubits has distance at least `d` exactly when every Pauli operator of weight less
than `d` is detectable. -/
theorem distGE_iff_pauli {Q : QCode (ι → F2)} {d : ℕ} :
    DistGE (X := fun _ : ι => F2) Q d ↔
      ∀ P : Pauli ι, P.weight < d → Pauli.toMatrix P ∈ detectable Q := by
  cases d with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => distGE_zero Q⟩
  | succ d =>
    rw [distGE_succ_iff_pauli]
    exact forall_congr' fun P => ⟨fun h hw => h (Nat.le_of_lt_succ hw),
      fun h hw => h (Nat.lt_succ_of_le hw)⟩

end QCode
