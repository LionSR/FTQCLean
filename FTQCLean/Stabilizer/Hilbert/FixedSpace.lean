/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import FTQCLean.ForMathlib.Matrix.GroupAverage
import FTQCLean.Pauli.PhaseFree
import FTQCLean.Stabilizer.Hilbert.PauliBridge

/-!
# The code space of a subgroup of a Pauli group

The Hilbert-space theory of stabilizers, for the Pauli group `GenPauli ι φ` represented by a
character `χ` of the phases. For qubits this is Sections 3.1-3.4 of Gottesman's book, for qudits
of prime dimension Section 8.1 and for registers over a finite field Section 8.2; the proofs are
the same, and the statements for `StabCode`, `QuditStabCode`, `FieldStabCode` and
`EvenFieldStabCode` specialize the ones here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Definitions 3.3, 3.4, 8.2 and 8.6, Propositions 3.1-3.3 and 8.5, Theorems 3.4, 8.2, 8.6.

## Main definitions

* `GenPauli.fixedSpace χ T`: the states fixed by every operator in the set `T`.
* `GenPauli.stabilizer χ Q`: the operators that fix every state of `Q`.

## Main statements

* `GenPauli.PhaseFree.finrank_fixedSpace_mul_card`: the dimension of the code space.
* `GenPauli.PhaseFree.stabilizer_fixedSpace`: `S(T(S)) = S`.
* `GenPauli.PhaseFree.toMatrix_mem_detectable_iff`, `GenPauli.PhaseFree.distGE_fixedSpace_iff`:
  detectable Pauli operators and the distance.
-/

open Matrix Module

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] [Fintype K] [DecidableEq K]
  [AddCommGroup A] {φ : K →+ A} (χ : AddChar A ℂ)

/-! ### Fixed spaces and stabilizers -/

/-- The space of the states fixed by every Pauli operator of the set `T` (Gottesman,
Definition 3.4, p. 46, and eq. (8.51), p. 132). -/
def fixedSpace (T : Set (GenPauli ι φ)) : QCode (ι → K) where
  carrier := {ψ | ∀ P ∈ T, toMatrix χ P *ᵥ ψ = ψ}
  add_mem' ha hb P hP := by rw [mulVec_add, ha P hP, hb P hP]
  zero_mem' _ _ := mulVec_zero _
  smul_mem' c _ ha P hP := by rw [mulVec_smul, ha P hP]

/-- The Pauli operators that fix every state of `Q` (Gottesman, Definition 3.3, p. 46, and
eq. (8.50), p. 132). -/
def stabilizer (φ : K →+ A) (Q : QCode (ι → K)) : Subgroup (GenPauli ι φ) where
  carrier := {P | ∀ ψ ∈ Q, toMatrix χ P *ᵥ ψ = ψ}
  mul_mem' hP hP' ψ hψ := by rw [map_mul, ← mulVec_mulVec, hP' ψ hψ, hP ψ hψ]
  one_mem' _ _ := by rw [map_one, one_mulVec]
  inv_mem' {P} hP ψ hψ := by
    conv_lhs => rw [← hP ψ hψ, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]

variable {χ}

theorem fixedSpace_anti {T T' : Set (GenPauli ι φ)} (h : T ⊆ T') :
    fixedSpace χ T' ≤ fixedSpace χ T :=
  fun _ hψ P hP => hψ P (h hP)

/-- A set of operators fixes the states of `Q` exactly when `Q` is in its fixed space. -/
theorem subset_stabilizer_iff {T : Set (GenPauli ι φ)} {Q : QCode (ι → K)} :
    T ⊆ stabilizer χ φ Q ↔ Q ≤ fixedSpace χ T :=
  ⟨fun h _ hψ _ hP => h hP _ hψ, fun h _ hP _ hψ => h hψ _ hP⟩

/-- A state fixed by a set of Pauli operators is fixed by the subgroup they generate
(Gottesman, Section 3.3, p. 47). -/
theorem fixedSpace_closure (T : Set (GenPauli ι φ)) :
    fixedSpace χ (Subgroup.closure T : Set (GenPauli ι φ)) = fixedSpace χ T :=
  le_antisymm (fixedSpace_anti Subgroup.subset_closure) (subset_stabilizer_iff.1
    ((Subgroup.closure_le _).2 (subset_stabilizer_iff.2 le_rfl)))

@[simp] theorem fixedSpace_bot :
    fixedSpace χ ((⊥ : Subgroup (GenPauli ι φ)) : Set (GenPauli ι φ)) = ⊤ :=
  eq_top_iff.2 fun ψ _ P hP => by rw [Subgroup.mem_bot.1 hP, map_one, one_mulVec]

/-- No nonzero state is fixed by a nontrivial phase (Gottesman, Proposition 3.1, p. 46). -/
theorem fixedSpace_eq_bot_of_scalar_mem {T : Set (GenPauli ι φ)} {a : A} (ha : χ a ≠ 1)
    (h : (scalar a : GenPauli ι φ) ∈ T) : fixedSpace χ T = ⊥ := by
  refine eq_bot_iff.2 fun ψ hψ => ?_
  have h1 := hψ (scalar a) h
  rw [toMatrix_scalar, smul_mulVec, one_mulVec] at h1
  have hsub : (χ a - 1) • ψ = 0 := by rw [sub_smul, one_smul, h1, sub_self]
  exact (Submodule.mem_bot ℂ).2 ((smul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 ha))

/-- A nontrivial phase fixes the states of `Q` only when `Q` is zero. -/
theorem scalar_mem_stabilizer_iff {Q : QCode (ι → K)} {a : A} (ha : χ a ≠ 1) :
    (scalar a : GenPauli ι φ) ∈ stabilizer χ φ Q ↔ Q = ⊥ := by
  constructor
  · exact fun h => eq_bot_iff.2 ((subset_stabilizer_iff.1 subset_rfl).trans
      (fixedSpace_eq_bot_of_scalar_mem ha h).le)
  · rintro rfl ψ hψ
    rw [(Submodule.mem_bot ℂ).1 hψ, mulVec_zero]

/-- The stabilizer of a nonzero subspace has no nontrivial phase (Gottesman, Propositions 3.1
and 8.5, pp. 46 and 133). -/
theorem phaseFree_stabilizer (hχ : Function.Injective χ) {Q : QCode (ι → K)} (hQ : Q ≠ ⊥) :
    PhaseFree (stabilizer χ φ Q) := by
  intro a ha
  by_contra h0
  exact hQ ((scalar_mem_stabilizer_iff fun h => h0 (hχ (h.trans χ.map_zero_eq_one.symm))).1 ha)

/-- An operator that commutes with a set of operators preserves its fixed space. -/
theorem toMatrix_mulVec_mem_fixedSpace {T : Set (GenPauli ι φ)} {N : GenPauli ι φ}
    (hN : ∀ Q ∈ T, Commute Q N) {ψ : (ι → K) → ℂ} (hψ : ψ ∈ fixedSpace χ T) :
    toMatrix χ N *ᵥ ψ ∈ fixedSpace χ T := by
  intro Q hQ
  rw [mulVec_mulVec, (toMatrix_commute χ (hN Q hQ)).eq, ← mulVec_mulVec, hψ Q hQ]

/-! ### The code space of a subgroup without phases -/

namespace PhaseFree

variable [Finite A] {S : Subgroup (GenPauli ι φ)}

/-- The dimension of the code space times the number of elements of the stabilizer is the
dimension of the Hilbert space (Gottesman, Propositions 3.3 and 8.5, pp. 48 and 133). -/
theorem finrank_fixedSpace_mul_card (hS : PhaseFree S)
    (hχ : (χ.compAddMonoidHom φ).IsPrimitive) :
    finrank ℂ (fixedSpace χ (S : Set (GenPauli ι φ))) * Nat.card S =
      Fintype.card K ^ Fintype.card ι := by
  have h := finrank_mul_card_of_trace_eq_zero (Q := fixedSpace χ (S : Set (GenPauli ι φ)))
    (conjTranspose_toMatrix χ) (fun _ => Iff.rfl) fun P hP hP1 => by
      rw [trace_toMatrix χ hχ, ite_eq_right fun h0 => hP1 (hS.eq_one_of_toSymp_eq_zero hP h0)]
  rwa [Fintype.card_fun] at h

/-- The code space is not zero. -/
theorem fixedSpace_ne_bot (hS : PhaseFree S) (hχ : (χ.compAddMonoidHom φ).IsPrimitive) :
    fixedSpace χ (S : Set (GenPauli ι φ)) ≠ ⊥ := by
  intro h
  have h1 := hS.finrank_fixedSpace_mul_card hχ
  rw [h, finrank_bot, zero_mul] at h1
  exact (pow_pos Fintype.card_pos _).ne h1

/-- A subgroup without phases is the group of all Pauli operators that fix its code space:
`S(T(S)) = S` (Gottesman, Propositions 3.2 and 8.5, pp. 47 and 133). -/
theorem stabilizer_fixedSpace (hS : PhaseFree S) (hχ : (χ.compAddMonoidHom φ).IsPrimitive)
    (hχ' : Function.Injective χ) :
    stabilizer χ φ (fixedSpace χ (S : Set (GenPauli ι φ))) = S := by
  set Q := fixedSpace χ (S : Set (GenPauli ι φ)) with hQ
  have hle : S ≤ stabilizer χ φ Q := subset_stabilizer_iff.2 le_rfl
  have hfix : fixedSpace χ (stabilizer χ φ Q : Set (GenPauli ι φ)) = Q :=
    le_antisymm (fixedSpace_anti hle) (subset_stabilizer_iff.1 subset_rfl)
  have hS' := phaseFree_stabilizer (φ := φ) hχ' (hS.fixedSpace_ne_bot hχ)
  have h1 := hS'.finrank_fixedSpace_mul_card hχ
  rw [← hQ, hfix, ← hS.finrank_fixedSpace_mul_card hχ] at h1
  have hpos : 0 < finrank ℂ Q :=
    Nat.pos_of_ne_zero fun h0 => hS.fixedSpace_ne_bot hχ (Submodule.finrank_eq_zero.1 h0)
  exact (Subgroup.eq_of_le_of_card_ge hle (Nat.eq_of_mul_eq_mul_left hpos h1).le).symm

/-- A Pauli operator is detectable by the code space exactly when it is outside the centralizer
or an element of the stabilizer up to phase (Gottesman, Theorems 3.4, 8.2 and 8.6, pp. 50, 127
and 132). -/
theorem toMatrix_mem_detectable_iff (hS : PhaseFree S)
    (hχ : (χ.compAddMonoidHom φ).IsPrimitive) (hχ' : Function.Injective χ) {P : GenPauli ι φ} :
    toMatrix χ P ∈ QCode.detectable (fixedSpace χ (S : Set (GenPauli ι φ))) ↔
      (P ∈ Subgroup.centralizer (S : Set (GenPauli ι φ)) → P.toSymp ∈ toSympAddSubgroup S) := by
  constructor
  · rintro ⟨c, hc⟩ hP
    obtain ⟨Q, hQ, htr⟩ := exists_trace_ne_zero_of_compression_eq_smul (S := S)
      (conjTranspose_toMatrix χ) (fun _ => Iff.rfl) (hS.fixedSpace_ne_bot hχ)
      (fun Q hQ => (toMatrix_commute χ (hP Q hQ)).eq) hc
    rw [trace_toMatrix χ hχ, ne_eq, ite_eq_right_iff, Classical.not_imp, toSymp_mul] at htr
    rw [eq_neg_of_add_eq_zero_left htr.1, ← toSymp_inv]
    exact toSymp_mem_toSympAddSubgroup (inv_mem hQ)
  · intro h
    by_cases hP : P ∈ Subgroup.centralizer (S : Set (GenPauli ι φ))
    · obtain ⟨a, ha⟩ := toSymp_mem_toSympAddSubgroup_iff.1 (h hP)
      refine ⟨χ (-a), fun ψ _ θ hθ => ?_⟩
      have hPa : P = scalar (-a) * (scalar a * P) := by
        rw [← mul_assoc, ← scalar_add, neg_add_cancel, scalar_zero, one_mul]
      rw [hPa, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, smul_mulVec, hθ _ ha,
        dotProduct_smul, smul_eq_mul]
    · rw [Subgroup.mem_centralizer_iff] at hP
      push Not at hP
      obtain ⟨Q, hQ, hnc⟩ := hP
      have hω : χ (φ (Symp.form Q.toSymp P.toSymp)) ≠ 1 := fun h1 =>
        hnc (commute_iff.2 (hχ' (h1.trans χ.map_zero_eq_one.symm)))
      refine ⟨0, fun ψ hψ θ hθ => ?_⟩
      rw [zero_mul]
      exact star_dotProduct_mulVec_eq_zero_of_phase hω (toMatrix_mul_comm χ Q P)
        (by rw [conjTranspose_toMatrix]; exact hψ Q⁻¹ (inv_mem hQ)) (hθ Q hQ)

/-- The code space has distance at least `d` exactly when every operator of weight less than `d`
in the centralizer is an element of the stabilizer up to phase (Gottesman, Theorems 3.4, 8.2 and
8.6, pp. 50, 127 and 132). -/
theorem distGE_fixedSpace_iff (hS : PhaseFree S) (hχ : (χ.compAddMonoidHom φ).IsPrimitive)
    (hχ' : Function.Injective χ) {d : ℕ} :
    QCode.DistGE (X := fun _ : ι => K) (fixedSpace χ (S : Set (GenPauli ι φ))) d ↔
      ∀ P ∈ Subgroup.centralizer (S : Set (GenPauli ι φ)), P.weight < d →
        P.toSymp ∈ toSympAddSubgroup S := by
  rw [QCode.distGE_iff_genPauli (φ := φ) χ hχ]
  exact forall_congr' fun P => (imp_congr_right fun _ =>
    hS.toMatrix_mem_detectable_iff hχ hχ').trans imp.swap

end PhaseFree

end GenPauli
