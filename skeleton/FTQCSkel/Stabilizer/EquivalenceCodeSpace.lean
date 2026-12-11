/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Equivalence
import FTQCLean.Stabilizer.Equivalence
import FTQCLean.Stabilizer.Hilbert.CodeSpace
import FTQCLean.Stabilizer.LCEquivalence

/-!
# Equivalent stabilizers have equivalent code spaces

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 2.8, p. 42, calls two codes equivalent when one is obtained from the other by a
unitary on each qubit and a permutation of the qubits. For stabilizers the library has two
relations: `StabCode.IsEquivalent` (an automorphism of the Pauli group that fixes `i` and
preserves the weight carries one stabilizer to the other) and `StabCode.LCEquiv` (a product of
one-qubit Hadamard and phase gates does). This file connects them with each other and with the
code spaces: a weight-preserving automorphism is a permutation of the qubits followed by a
local Clifford operation, and a local Clifford operation is the conjugation by a product of
one-qubit unitaries. The statements are used for the uniqueness of the five-qubit code
(Section 8.2.2, p. 134), where the classification is done on stabilizers and the conclusion is
about code spaces.

## Main statements

* `StabCode.LCEquiv.isEquivalent`: locally Clifford equivalent stabilizers are equivalent.
* `StabCode.LCEquiv.exists_localUnitary`: locally Clifford equivalent stabilizers have code
  spaces related by a unitary on each qubit.
* `StabCode.IsEquivalent.exists_reindex_lcEquiv`: an equivalence is a local Clifford
  equivalence up to a permutation of the qubits.
* `StabCode.IsEquivalent.codeSpace`: equivalent stabilizers have equivalent code spaces.
-/

open Matrix

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : StabCode ι}

omit [DecidableEq ι] in
/-- A local automorphism of the Pauli group preserves the support of every Pauli operator. -/
theorem _root_.PauliAut.IsLocal.support_apply {φ : PauliAut ι} (hφ : φ.IsLocal) (P : Pauli ι) :
    (φ P).support = P.support := by
  ext k
  simp only [GenPauli.mem_support]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have := hφ.apply_eq_zero h'.1 h'.2
    tauto
  · intro h
    by_contra h'
    push Not at h'
    have := hφ.inv.apply_eq_zero (P := φ P) h'.1 h'.2
    rw [PauliAut.inv_apply_apply] at this
    tauto

/-- Locally Clifford equivalent stabilizers are equivalent: a local Clifford operation fixes
`i` and preserves the support, hence the weight, of every Pauli operator. -/
theorem LCEquiv.isEquivalent (h : LCEquiv S T) : S.IsEquivalent T := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨PauliAut.toMulAut φ, φ.apply_scalar 1, fun P => ?_, fun P => ?_⟩
  · rw [PauliAut.toMulAut_apply, GenPauli.weight_eq_card_support,
      GenPauli.weight_eq_card_support, hφ.isLocal.support_apply]
  · rw [PauliAut.toMulAut_apply, mem_mapAut, PauliAut.inv_apply_apply]

/-- A sum over the two values of a bit. -/
private theorem sum_F2 (g : F2 → ℂ) : ∑ x : F2, g x = g 0 + g 1 :=
  Fin.sum_univ_two g

/-- The one-qubit Hadamard matrix is unitary. -/
private theorem qubit_hadamard_mem_unitaryGroup : Qubit.hadamard ∈ unitaryGroup F2 ℂ := by
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext a b
  rw [Qubit.hadamard, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar,
    hsq, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_F2]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [conjTranspose_apply, show (1 : F2).val = 1 from rfl] <;>
    norm_num

/-- The one-qubit rotations `R_θ` are unitary. -/
private theorem qubit_rot_mem_unitaryGroup (θ : ℝ) : Qubit.rot θ ∈ unitaryGroup F2 ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, Qubit.rot, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  convert diagonal_one with a
  change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

omit [Fintype ι] in
/-- The one-qubit matrix `K` on the qubit `j` and the identity elsewhere, as a family of
one-qubit matrices, is unitary when `K` is. -/
private theorem update_mem_unitaryGroup {K : Matrix F2 F2 ℂ} (hK : K ∈ unitaryGroup F2 ℂ)
    (j i : ι) : Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) j K i ∈ unitaryGroup F2 ℂ := by
  by_cases hi : i = j
  · subst hi
    simpa using hK
  · simp [Function.update_of_ne hi]

/-- A product of one-qubit unitaries is unitary. -/
private theorem piKron_mem_unitaryGroup {V : ι → Matrix F2 F2 ℂ}
    (hV : ∀ i, V i ∈ unitaryGroup F2 ℂ) : piKron V ∈ unitaryGroup (ι → F2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, piKron_conjTranspose, piKron_mul]
  have h1 : (fun i => (V i)ᴴ * V i) = fun _ => (1 : Matrix F2 F2 ℂ) :=
    funext fun i => Unitary.star_mul_self_of_mem (hV i)
  rw [h1, piKron_one]

/-- **A local Clifford operation is the conjugation by a product of one-qubit unitaries.** -/
theorem _root_.PauliAut.IsLocalClifford.exists_piKron {φ : PauliAut ι}
    (hφ : φ.IsLocalClifford) :
    ∃ V : ι → Matrix F2 F2 ℂ, (∀ i, V i ∈ unitaryGroup F2 ℂ) ∧
      ∀ P : Pauli ι, piKron V * toMatrix P = toMatrix (φ P) * piKron V := by
  have hφ' : φ ∈ Subgroup.closure
      (Set.range (PauliAut.hadamard (ι := ι)) ∪ Set.range (PauliAut.phaseGate (ι := ι))) := hφ
  clear hφ
  induction hφ' using Subgroup.closure_induction with
  | mem ψ hψ =>
    rcases hψ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨_, update_mem_unitaryGroup qubit_hadamard_mem_unitaryGroup j,
        Clifford.hadamard_mul_toMatrix j⟩
    · exact ⟨_, update_mem_unitaryGroup (qubit_rot_mem_unitaryGroup (Real.pi / 4)) j,
        Clifford.phaseGate_mul_toMatrix j⟩
  | one => exact ⟨fun _ => 1, fun _ => one_mem _, fun P => by simp⟩
  | mul ψ χ _ _ ihψ ihχ =>
    obtain ⟨V, hV, h⟩ := ihψ
    obtain ⟨W, hW, h'⟩ := ihχ
    refine ⟨fun i => V i * W i, fun i => mul_mem (hV i) (hW i), fun P => ?_⟩
    rw [← piKron_mul, Matrix.mul_assoc, h' P, ← Matrix.mul_assoc, h (χ P), Matrix.mul_assoc,
      PauliAut.mul_apply]
  | inv ψ _ ih =>
    obtain ⟨V, hV, h⟩ := ih
    have hU := piKron_mem_unitaryGroup hV
    have hUU : piKron V * (piKron V)ᴴ = 1 := Unitary.mul_star_self_of_mem hU
    have hU'U : (piKron V)ᴴ * piKron V = 1 := Unitary.star_mul_self_of_mem hU
    refine ⟨fun i => (V i)ᴴ, fun i => Unitary.star_mem (hV i), fun P => ?_⟩
    have hP := h (ψ⁻¹ P)
    rw [PauliAut.apply_inv_apply] at hP
    rw [← piKron_conjTranspose]
    calc (piKron V)ᴴ * toMatrix P
        = (piKron V)ᴴ * (toMatrix P * piKron V) * (piKron V)ᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]
      _ = toMatrix (ψ⁻¹ P) * (piKron V)ᴴ := by
          rw [← hP, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]

/-- **Locally Clifford equivalent stabilizers have code spaces related by a unitary on each
qubit**: a local Clifford operation is the conjugation by a product of one-qubit unitaries,
which carries the code space of `S` onto that of `T`. -/
theorem LCEquiv.exists_localUnitary (h : LCEquiv S T) :
    ∃ V : ι → Matrix F2 F2 ℂ, (∀ i, V i ∈ Matrix.unitaryGroup F2 ℂ) ∧
      T.codeSpace = QCode.localUnitary V S.codeSpace := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨V, hV, hconj⟩ := hφ.exists_piKron
  refine ⟨V, hV, ?_⟩
  rw [QCode.localUnitary, codeSpace, codeSpace, coe_mapAut]
  exact (map_fixedSpace_of_forall_mul_eq (U := piKron V) (piKron_mem_unitaryGroup hV)
    φ hconj _).symm

omit [DecidableEq ι] in
/-- The weights of two Pauli operators add up to the weight of their product exactly when their
supports are disjoint. -/
theorem _root_.Pauli.weight_mul_eq_add_iff {P Q : Pauli ι} :
    (P * Q).weight = P.weight + Q.weight ↔ Disjoint P.support Q.support := by
  classical
  have hsub : (P * Q).support ⊆ P.support ∪ Q.support := by
    intro i hi
    rw [Finset.mem_union, GenPauli.mem_support, GenPauli.mem_support]
    by_contra h
    push Not at h
    rw [GenPauli.mem_support] at hi
    simp [h.1.1, h.1.2, h.2.1, h.2.2] at hi
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support,
    GenPauli.weight_eq_card_support]
  constructor
  · intro h
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_add_card_inter P.support Q.support
    have h3 : 0 < (P.support ∩ Q.support).card :=
      Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hne)
    omega
  · intro h
    have heq : (P * Q).support = P.support ∪ Q.support := by
      refine le_antisymm hsub fun i hi => ?_
      rcases Finset.mem_union.1 hi with hi | hi
      · have hq : i ∉ Q.support := Finset.disjoint_left.1 h hi
        simp only [GenPauli.mem_support, not_or, not_not] at hq hi
        simpa [hq.1, hq.2] using hi
      · have hp : i ∉ P.support := Finset.disjoint_right.1 h hi
        simp only [GenPauli.mem_support, not_or, not_not] at hp hi
        simpa [hp.1, hp.2] using hi
    rw [heq, Finset.card_union_of_disjoint h]

/-- A weight-preserving automorphism of the Pauli group detects the qubit `k` at the qubit `a`
supporting the image of `X_k`: a Pauli operator acts on `k` exactly when its image acts
on `a`. -/
private theorem mem_support_iff_of_weight {f : Pauli ι ≃* Pauli ι}
    (hw : ∀ P, (f P).weight = P.weight) {k a : ι} (ha : (f (X k)).support = {a})
    (R : Pauli ι) : k ∈ R.support ↔ a ∈ (f R).support := by
  have hX : (X k : Pauli ι).support = {k} := GenPauli.support_X k
  rw [← not_iff_not, ← Finset.disjoint_singleton_right, ← Finset.disjoint_singleton_right,
    ← hX, ← ha, ← Pauli.weight_mul_eq_add_iff, ← Pauli.weight_mul_eq_add_iff,
    ← map_mul, hw, hw, hw]

/-- **An equivalence of stabilizers is a local Clifford equivalence up to a permutation of the
qubits**: a weight-preserving automorphism of the Pauli group carries the operators supported
on one qubit to operators supported on one qubit, which defines the permutation; what remains
acts qubit-wise. -/
theorem IsEquivalent.exists_reindex_lcEquiv (h : S.IsEquivalent T) :
    ∃ σ : Equiv.Perm ι, LCEquiv S (T.reindex σ) := by
  obtain ⟨f, h1, hw, hm⟩ := h
  have hex : ∀ k, ∃ a, (f (X k)).support = {a} := fun k =>
    Finset.card_eq_one.1 (by rw [← GenPauli.weight_eq_card_support, hw]; exact GenPauli.weight_X k)
  choose τ hτ using hex
  have hkey : ∀ k R, k ∈ R.support ↔ τ k ∈ (f R).support := fun k =>
    mem_support_iff_of_weight hw (hτ k)
  have hinj : Function.Injective τ := fun k k' hkk' => by
    have := (hkey k (X k')).2 (by rw [hkk', hτ k']; exact Finset.mem_singleton_self _)
    rwa [GenPauli.support_X, Finset.mem_singleton] at this
  let σ : Equiv.Perm ι := (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)).symm
  have hσ : ∀ k, σ.symm k = τ k := fun k => rfl
  let φ : PauliAut ι := PauliAut.mk (f.trans (GenPauli.reindex σ)) fun a => by
    rw [MulEquiv.trans_apply, map_scalar_of_map_scalar_one h1, GenPauli.reindex_scalar]
  have hφ : ∀ P, φ P = GenPauli.reindex σ (f P) := fun P => rfl
  have hloc : φ.IsLocal := by
    intro P Q k hx hz
    have hk : k ∉ (P * Q⁻¹).support := by
      rw [GenPauli.mem_support]
      simp only [GenPauli.mul_x, GenPauli.mul_z, GenPauli.inv_x, GenPauli.inv_z, Pi.add_apply,
        Pi.neg_apply, hx, hz, add_neg_cancel]
      simp
    rw [hkey k, map_mul, map_inv] at hk
    simp only [GenPauli.mem_support, GenPauli.mul_x, GenPauli.mul_z, GenPauli.inv_x,
      GenPauli.inv_z, Pi.add_apply, Pi.neg_apply, not_or, not_not, ← sub_eq_add_neg,
      sub_eq_zero] at hk
    simp only [hφ, GenPauli.reindex_x, GenPauli.reindex_z, Function.comp_apply, hσ]
    exact hk
  refine ⟨σ, φ, PauliAut.isLocalClifford_iff_isLocal.2 hloc, ?_⟩
  ext P
  obtain ⟨Q, rfl⟩ := φ.surjective P
  rw [mem_mapAut, PauliAut.inv_apply_apply, mem_reindex, hφ, MulEquiv.symm_apply_apply, hm]

/-- **Equivalent stabilizers have equivalent code spaces** (Gottesman, Definition 2.8, p. 42):
the code space of the second is obtained from that of the first by a unitary on each qubit
followed by a permutation of the qubits. -/
theorem IsEquivalent.codeSpace (h : S.IsEquivalent T) :
    QCode.IsEquivalent S.codeSpace T.codeSpace := by
  obtain ⟨σ, hloc⟩ := h.exists_reindex_lcEquiv
  obtain ⟨V, hV, hcs⟩ := hloc.exists_localUnitary
  refine ⟨σ⁻¹, V, hV, ?_⟩
  have h1 : QCode.permuteSites σ T.codeSpace = QCode.localUnitary V S.codeSpace := by
    rw [← hcs, codeSpace_reindex]
    rfl
  rw [← h1, QCode.permuteSites_permuteSites, inv_mul_cancel, QCode.permuteSites_one]

end StabCode
