/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Logical

/-!
# Imposing additional stabilizers on a logical register

Given any stabilizer S with a logical frame L, and an outer stabilizer
R on its logical qubits, take the preimage of R under the logical action
on the normalizer of S. This is a stabilizer on the original qubits,
with the phases of S preserved. Its logical qubit count is that of R.

A physical logical operator survives the additional checks exactly when
its induced logical Pauli survives R. No block partition is required.
-/

namespace StabCode.LogicalFrame

variable {ι lam : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (L : S.LogicalFrame lam) (R : StabCode lam)

/-- Impose an outer code on the logical qubits, keeping every check of S. -/
noncomputable def restrictLogical : StabCode ι where
  toSubgroup := (R.toSubgroup.comap L.logicalHom).map S.normalizer.subtype
  neg_one_notMem' := by
    rintro ⟨P, hP, he⟩
    have hn : P = ⟨L.toHom (-1), L.toHom_mem_normalizer _⟩ :=
      Subtype.ext (he.trans L.toHom_neg_one.symm)
    change L.logicalHom P ∈ R at hP
    rw [hn, logicalHom_toHom] at hP
    exact R.neg_one_notMem hP

theorem mem_restrictLogical {P : Pauli ι} (hP : P ∈ S.normalizer) :
    P ∈ L.restrictLogical R ↔ L.logicalHom ⟨P, hP⟩ ∈ R := by
  constructor
  · rintro ⟨N, hN, he⟩
    have h : N = ⟨P, hP⟩ := Subtype.ext he
    exact (h ▸ hN : (⟨P, hP⟩ : S.normalizer) ∈ R.toSubgroup.comap L.logicalHom)
  exact fun h => ⟨⟨P, hP⟩, h, rfl⟩

theorem le_restrictLogical : S ≤ L.restrictLogical R := by
  intro P hP
  rw [L.mem_restrictLogical R (S.mem_normalizer_of_mem hP), L.logicalHom_eq_one_iff.2 hP]
  exact one_mem R

theorem restrictLogical_le_normalizer : (L.restrictLogical R).toSubgroup ≤ S.normalizer := by
  rintro P ⟨N, _, rfl⟩
  exact N.property

private theorem lift_mul {P : Pauli lam} {Q : Pauli ι} (hQ : Q ∈ S) :
    L.logicalHom ⟨L.toHom P * Q, mul_mem (L.toHom_mem_normalizer P)
      (S.mem_normalizer_of_mem hQ)⟩ = P := by
  change L.logicalHom ((⟨L.toHom P, L.toHom_mem_normalizer _⟩ : S.normalizer) *
    ⟨Q, S.mem_normalizer_of_mem hQ⟩) = P
  rw [map_mul, L.logicalHom_toHom, L.logicalHom_eq_one_iff.2 hQ, mul_one]

private noncomputable def bijection : R × S ≃ L.restrictLogical R where
  toFun x := ⟨L.toHom x.1 * x.2.val, (L.mem_restrictLogical R
    (mul_mem (L.toHom_mem_normalizer _) (S.mem_normalizer_of_mem x.2.property))).2
      (by rw [L.lift_mul x.2.property]; exact x.1.property)⟩
  invFun x :=
    let N : S.normalizer := ⟨x.val, L.restrictLogical_le_normalizer R x.property⟩
    (⟨L.logicalHom N, (L.mem_restrictLogical R N.property).1 x.property⟩,
      ⟨_, L.toHom_logicalHom_inv_mul_mem N⟩)
  left_inv x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact L.lift_mul x.2.property
    · dsimp
      rw [L.lift_mul x.2.property, inv_mul_cancel_left]
  right_inv x := by
    apply Subtype.ext
    exact mul_inv_cancel_left _ _

theorem rank_restrictLogical : (L.restrictLogical R).rank = R.rank + S.rank := by
  have hc := Nat.card_congr (L.bijection R)
  rw [Nat.card_prod, R.card_eq, S.card_eq, (L.restrictLogical R).card_eq, ← pow_add] at hc
  exact (Nat.pow_right_inj (by decide : 1 < 2)).1 hc.symm

@[simp] theorem numLogical_restrictLogical :
    (L.restrictLogical R).numLogical = R.numLogical := by
  have hs := S.rank_add_numLogical
  have hr := R.rank_add_numLogical
  have hh := (L.restrictLogical R).rank_add_numLogical
  rw [rank_restrictLogical] at hh
  have := L.card_eq
  omega

private theorem form_lift (P Q : S.normalizer) :
    Symp.form (L.toHom (L.logicalHom P)).toSymp Q.val.toSymp =
      Symp.form P.val.toSymp Q.val.toSymp := by
  have h := mem_normalizer_iff_toSymp.1 Q.property _
    (toSymp_mem_hat (L.toHom_logicalHom_inv_mul_mem P))
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, map_add, map_neg,
    LinearMap.add_apply, LinearMap.neg_apply] at h
  exact neg_add_eq_zero.1 h

/-- The commutation form is exactly that of the induced actions. -/
theorem form_logicalHom (P Q : S.normalizer) :
    Symp.form (L.logicalHom P).toSymp (L.logicalHom Q).toSymp =
      Symp.form P.val.toSymp Q.val.toSymp := by
  rw [← L.form_toHom]
  let Q' : S.normalizer := ⟨L.toHom (L.logicalHom Q), L.toHom_mem_normalizer _⟩
  exact (L.form_lift P Q').trans ((Symp.form_comm _ _).trans
    ((L.form_lift Q P).trans (Symp.form_comm _ _)))

theorem mem_normalizer_restrictLogical (P : S.normalizer) :
    P.val ∈ (L.restrictLogical R).normalizer ↔ L.logicalHom P ∈ R.normalizer := by
  constructor
  · intro h Q hQ
    let Q' : S.normalizer := ⟨L.toHom Q, L.toHom_mem_normalizer Q⟩
    have he : L.logicalHom Q' = Q := L.logicalHom_toHom Q
    apply Pauli.commute_iff.2
    rw [← he, L.form_logicalHom]
    exact Pauli.commute_iff.1 (h Q'.val ((L.mem_restrictLogical R Q'.property).2 (he ▸ hQ)))
  · intro h Q hQ
    let Q' : S.normalizer := ⟨Q, L.restrictLogical_le_normalizer R hQ⟩
    have he := Pauli.commute_iff.1 (h _ ((L.mem_restrictLogical R Q'.property).1 hQ))
    exact Pauli.commute_iff.2 ((L.form_logicalHom Q' P).symm.trans he)

theorem mem_hat_restrictLogical (P : S.normalizer) :
    P.val.toSymp ∈ (L.restrictLogical R).hat ↔ (L.logicalHom P).toSymp ∈ R.hat := by
  rw [toSymp_mem_hat_iff, toSymp_mem_hat_iff]
  refine exists_congr fun a => ?_
  let Q : S.normalizer := ⟨GenPauli.scalar a, S.scalar_mem_normalizer a⟩
  have he : L.logicalHom Q = GenPauli.scalar a := L.logicalHom_scalar a
  rw [L.mem_restrictLogical R (mul_mem Q.property P.property)]
  change L.logicalHom (Q * P) ∈ R ↔ _
  rw [map_mul, he]

end StabCode.LogicalFrame
