/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Symplectic.Counting
import FTQCLean.Pauli.Qubit
/-!
# Independent Pauli operators and prescribed commutation

A family of Pauli operators is *independent* when their symplectic vectors are linearly
independent. For an independent family `P` and any choice of values `s`, there is a Pauli
operator `Q` whose symplectic form with each `P i` is `s i`; for qubits this means that `Q`
commutes with `P i` when `s i = 0` and anticommutes with it when `s i = 1`. Up to phase there are
`2 ^ (2n - m)` such operators for `m` independent operators on `n` qubits.

Source: Gottesman, Section 3.4.3 (Definition 3.14 and Lemma 3.15, p. 57).

## Main definitions

* `GenPauli.IsIndependent`: linear independence of the symplectic vectors.

## Main statements

* `GenPauli.exists_forall_form_eq`: Lemma 3.15, existence, for every Pauli group over a field.
* `Pauli.card_forall_form_eq`, `Pauli.card_forall_form_eq'`: Lemma 3.15, the count, up to phase
  and in the Pauli group.
-/

namespace GenPauli

variable {ι K A m : Type*} [Field K] [AddCommGroup A] {φ : K →+ A}

/-- A family of Pauli operators is independent when their symplectic vectors are linearly
independent (Gottesman, Definition 3.14, p. 57). -/
def IsIndependent (P : m → GenPauli ι φ) : Prop :=
  LinearIndependent K fun i => (P i).toSymp

theorem isIndependent_iff {P : m → GenPauli ι φ} :
    IsIndependent P ↔ LinearIndependent K fun i => (P i).toSymp :=
  Iff.rfl

/-- Independence depends only on the symplectic vectors: phases do not matter. -/
theorem isIndependent_congr {P Q : m → GenPauli ι φ} (h : ∀ i, (P i).toSymp = (Q i).toSymp) :
    IsIndependent P ↔ IsIndependent Q := by
  rw [isIndependent_iff, isIndependent_iff, funext h]

/-- An independent family consists of distinct operators. -/
theorem IsIndependent.injective {P : m → GenPauli ι φ} (hP : IsIndependent P) :
    Function.Injective P :=
  fun _ _ hij => LinearIndependent.injective hP (congrArg toSymp hij)

/-- For an independent family of Pauli operators and any choice of values, there is a Pauli
operator whose symplectic form with each member of the family is the chosen value (Gottesman,
Lemma 3.15, p. 57, existence part; the book states it for qubits). -/
theorem exists_forall_form_eq [Fintype ι] (P : m → GenPauli ι φ) (hP : IsIndependent P)
    (s : m → K) :
    ∃ Q : GenPauli ι φ, ∀ i, Symp.form (P i).toSymp Q.toSymp = s i := by
  obtain ⟨w, hw⟩ :=
    LinearMap.BilinForm.exists_forall_apply_eq Symp.form_nondegenerate _ hP s
  exact ⟨ofSymp w, fun i => by rw [toSymp_ofSymp]; exact hw i⟩

/-- The elements of a Pauli group whose symplectic vector satisfies a condition `p` correspond to
the pairs of a vector satisfying `p` and a phase. -/
def subtypeEquivProd {R B : Type*} [CommRing R] [AddCommGroup B] {ψ : R →+ B}
    (p : Symp ι R → Prop) : {Q : GenPauli ι ψ // p Q.toSymp} ≃ {v // p v} × B where
  toFun Q := (⟨Q.val.toSymp, Q.property⟩, Q.val.phase)
  invFun va := ⟨⟨Symp.x va.1.val, Symp.z va.1.val, va.2⟩, by
    simpa [GenPauli.toSymp] using va.1.property⟩
  left_inv Q := by ext <;> rfl
  right_inv va := by ext1 <;> simp [GenPauli.toSymp]

end GenPauli

namespace Pauli

variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- The symplectic space of `n` qubits has `2 ^ (2n)` elements. -/
theorem card_symp : Nat.card (Symp ι F2) = 2 ^ (2 * Fintype.card ι) := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι ⊕ ι), Fintype.card_sum, Nat.card_zmod,
    two_mul]

/-- For `m` independent Pauli operators on `n` qubits and any choice of commutation values,
the number of symplectic vectors with these values is `2 ^ (2n - m)` (Gottesman, Lemma 3.15,
p. 57, counting part).

**Book erratum:** the book states this as the number of Pauli operators. It is the number of
Pauli operators up to phase; see `card_forall_form_eq'` for the count in the Pauli group. -/
theorem card_forall_form_eq (P : m → Pauli ι) (hP : GenPauli.IsIndependent P) (s : m → F2) :
    Nat.card {v : Symp ι F2 // ∀ i, Symp.form (P i).toSymp v = s i} * 2 ^ Fintype.card m =
      2 ^ (2 * Fintype.card ι) := by
  rw [← card_symp, ← LinearMap.BilinForm.card_forall_apply_eq Symp.form_nondegenerate _ hP s,
    Nat.card_zmod]

/-- For `m` independent Pauli operators on `n` qubits and any choice of commutation values,
the number of elements of the Pauli group with these values is `4 * 2 ^ (2n - m)`: four phases
for each solution in the symplectic space (Gottesman, Lemma 3.15, p. 57, corrected count). -/
theorem card_forall_form_eq' (P : m → Pauli ι) (hP : GenPauli.IsIndependent P) (s : m → F2) :
    Nat.card {Q : Pauli ι // ∀ i, Symp.form (P i).toSymp Q.toSymp = s i} * 2 ^ Fintype.card m =
      4 * 2 ^ (2 * Fintype.card ι) := by
  rw [Nat.card_congr (GenPauli.subtypeEquivProd (ψ := F2.toPhase)
    fun v => ∀ i, Symp.form (P i).toSymp v = s i), Nat.card_prod, Nat.card_zmod, mul_comm _ 4,
    mul_assoc, card_forall_form_eq P hP s]

/-- There are at most `2n` independent Pauli operators on `n` qubits. -/
theorem IsIndependent.card_le {P : m → Pauli ι} (hP : GenPauli.IsIndependent P) :
    Fintype.card m ≤ 2 * Fintype.card ι := by
  have h := hP.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, ← two_mul] at h

end Pauli
