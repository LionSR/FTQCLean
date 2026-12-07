/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Weight
import FTQCLean.Symplectic.Reindex
import Mathlib.Algebra.Group.Prod

/-!
# Pauli groups of several registers

Relabelling the sites along an equivalence is an isomorphism of Pauli groups. The Pauli group of
two registers side by side receives the product of the two Pauli groups: `tensor (P, Q)` is the
tensor product `P ⊗ Q`. The map is a surjective homomorphism; it is not injective, since a phase
can be moved from one factor to the other. Operators on the first register commute with
operators on the second.

Source: Gottesman, Section 3.1 (Definition 3.2: the Pauli group on `n` qubits consists of tensor
products of single-qubit Pauli operators), Section 8.1.

## Main definitions

* `GenPauli.reindex`: relabelling of sites.
* `GenPauli.tensor`, `GenPauli.inl`, `GenPauli.inr`: tensor product over `ι ⊕ κ`.

## Main statements

* `GenPauli.toSymp_tensor`, `GenPauli.toSymp_reindex`.
* `GenPauli.tensor_surjective`, `GenPauli.tensor_eq_one_iff`.
* `GenPauli.inl_commute_inr`.
-/

open Matrix

namespace GenPauli

variable {ι κ K A : Type*} [CommRing K] [AddCommGroup A] {φ : K →+ A} [Fintype ι] [Fintype κ]

/-- Relabel the sites of the Pauli group along an equivalence. -/
def reindex (e : ι ≃ κ) : GenPauli ι φ ≃* GenPauli κ φ where
  toFun P := ⟨P.x ∘ e.symm, P.z ∘ e.symm, P.phase⟩
  invFun P := ⟨P.x ∘ e, P.z ∘ e, P.phase⟩
  left_inv P := by ext1 <;> simp [Function.comp_assoc]
  right_inv P := by ext1 <;> simp [Function.comp_assoc]
  map_mul' P Q := by
    ext1
    · rfl
    · rfl
    · have h : (P.z ∘ e.symm) ⬝ᵥ (Q.x ∘ e.symm) = P.z ⬝ᵥ Q.x :=
        Fintype.sum_equiv e.symm _ _ fun _ => rfl
      simp only [mul_phase, h]

@[simp] theorem reindex_x (e : ι ≃ κ) (P : GenPauli ι φ) : (reindex e P).x = P.x ∘ e.symm := rfl

@[simp] theorem reindex_z (e : ι ≃ κ) (P : GenPauli ι φ) : (reindex e P).z = P.z ∘ e.symm := rfl

@[simp] theorem reindex_phase (e : ι ≃ κ) (P : GenPauli ι φ) : (reindex e P).phase = P.phase :=
  rfl

@[simp] theorem reindex_symm (e : ι ≃ κ) :
    (reindex e : GenPauli ι φ ≃* GenPauli κ φ).symm = reindex e.symm := rfl

theorem toSymp_reindex (e : ι ≃ κ) (P : GenPauli ι φ) :
    (reindex e P).toSymp = Symp.reindex e P.toSymp :=
  (Symp.reindex_mk e P.x P.z).symm

theorem reindex_scalar (e : ι ≃ κ) (a : A) :
    reindex e (scalar a : GenPauli ι φ) = scalar a := rfl

theorem weight_reindex [DecidableEq K] (e : ι ≃ κ) (P : GenPauli ι φ) :
    (reindex e P).weight = P.weight := by
  rw [weight_def, toSymp_reindex, Symp.weight_reindex, weight_def]

/-- The tensor product of Pauli operators on two registers, as a group homomorphism from the
product of the two Pauli groups. -/
def tensor : GenPauli ι φ × GenPauli κ φ →* GenPauli (ι ⊕ κ) φ where
  toFun PQ := ⟨Sum.elim PQ.1.x PQ.2.x, Sum.elim PQ.1.z PQ.2.z, PQ.1.phase + PQ.2.phase⟩
  map_one' := by ext1 <;> simp
  map_mul' PQ RS := by
    ext1
    · funext j; cases j <;> rfl
    · funext j; cases j <;> rfl
    · simp only [mul_phase, Prod.fst_mul, Prod.snd_mul, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, map_add]
      abel

@[simp] theorem tensor_x (PQ : GenPauli ι φ × GenPauli κ φ) :
    (tensor PQ).x = Sum.elim PQ.1.x PQ.2.x := rfl

@[simp] theorem tensor_z (PQ : GenPauli ι φ × GenPauli κ φ) :
    (tensor PQ).z = Sum.elim PQ.1.z PQ.2.z := rfl

@[simp] theorem tensor_phase (PQ : GenPauli ι φ × GenPauli κ φ) :
    (tensor PQ).phase = PQ.1.phase + PQ.2.phase := rfl

theorem toSymp_tensor (PQ : GenPauli ι φ × GenPauli κ φ) :
    (tensor PQ).toSymp = Symp.sumElim PQ.1.toSymp PQ.2.toSymp := rfl

/-- An operator on the first of two registers, extended by the identity. -/
def inl : GenPauli ι φ →* GenPauli (ι ⊕ κ) φ := tensor.comp (MonoidHom.inl _ _)

/-- An operator on the second of two registers, extended by the identity. -/
def inr : GenPauli κ φ →* GenPauli (ι ⊕ κ) φ := tensor.comp (MonoidHom.inr _ _)

theorem tensor_eq_inl_mul_inr (PQ : GenPauli ι φ × GenPauli κ φ) :
    tensor PQ = inl PQ.1 * inr PQ.2 := by
  rw [inl, inr, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul]
  simp

/-- Operators on different registers commute. -/
theorem inl_commute_inr (P : GenPauli ι φ) (Q : GenPauli κ φ) :
    Commute (inl P : GenPauli (ι ⊕ κ) φ) (inr Q) := by
  rw [inl, inr, MonoidHom.comp_apply, MonoidHom.comp_apply]
  exact (MonoidHom.commute_inl_inr P Q).map tensor

/-- Every operator on two registers is a tensor product. -/
theorem tensor_surjective :
    Function.Surjective (tensor : GenPauli ι φ × GenPauli κ φ → GenPauli (ι ⊕ κ) φ) := by
  intro P
  refine ⟨(⟨P.x ∘ Sum.inl, P.z ∘ Sum.inl, P.phase⟩, ⟨P.x ∘ Sum.inr, P.z ∘ Sum.inr, 0⟩), ?_⟩
  ext1
  · funext j; cases j <;> rfl
  · funext j; cases j <;> rfl
  · simp

/-- A tensor product is the identity exactly when the factors are opposite phases. -/
theorem tensor_eq_one_iff {PQ : GenPauli ι φ × GenPauli κ φ} :
    tensor PQ = 1 ↔ ∃ a, PQ.1 = scalar a ∧ PQ.2 = scalar (-a) := by
  obtain ⟨⟨x, z, a⟩, ⟨x', z', b⟩⟩ := PQ
  constructor
  · intro h
    have hx := congrArg GenPauli.x h
    have hz := congrArg GenPauli.z h
    have hp := congrArg GenPauli.phase h
    simp only [tensor_x, tensor_z, tensor_phase, one_x, one_z, one_phase] at hx hz hp
    refine ⟨a, ?_, ?_⟩
    · ext1
      · funext i; exact congrFun hx (Sum.inl i)
      · funext i; exact congrFun hz (Sum.inl i)
      · rfl
    · ext1
      · funext i; exact congrFun hx (Sum.inr i)
      · funext i; exact congrFun hz (Sum.inr i)
      · exact eq_neg_of_add_eq_zero_right hp
  · rintro ⟨c, h1, h2⟩
    obtain ⟨rfl, rfl, rfl⟩ := (GenPauli.mk.injEq _ _ _ _ _ _).mp h1
    obtain ⟨rfl, rfl, rfl⟩ := (GenPauli.mk.injEq _ _ _ _ _ _).mp h2
    ext1
    · funext j; cases j <;> rfl
    · funext j; cases j <;> rfl
    · simp

theorem weight_tensor [DecidableEq K] (PQ : GenPauli ι φ × GenPauli κ φ) :
    (tensor PQ).weight = PQ.1.weight + PQ.2.weight := by
  rw [weight_def, toSymp_tensor, Symp.weight_sumElim, weight_def, weight_def]

end GenPauli
