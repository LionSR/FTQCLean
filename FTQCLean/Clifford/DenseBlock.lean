/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UniversalityInfinite

/-!
# Theorem 6.9 through blocks on a sub-register

Gottesman's Theorem 6.9 (the Clifford group together with any gate outside it is dense) is
proved in the library for one qubit and, on any register, for the groups that are infinite
modulo phases. This file transports the statement from a sub-register to the register.

Let `e : κ → ι` be an injective map of qubits. A matrix on the register `ι` is *block diagonal
along `e`* if it does not change the qubits outside the range of `e`; for every basis state `s`
of the register its *block at `s`* is the matrix on the register `κ` obtained by freezing the
qubits outside the range of `e` at their values in `s`. Blocks are multiplicative on block
diagonal matrices, every Clifford unitary of `κ` is the block of a block diagonal Clifford
unitary of `ι`, and finiteness modulo phases passes to blocks. Hence a group `G ≥ C_ι` that is
finite modulo phases induces, at every `s`, a group `H ≥ C_κ` that is finite modulo phases and
contains the blocks of the block diagonal elements of `G`
(`CliffordDense.exists_subgroup_blockAt_mem`). Consequently an extra gate that is block
diagonal along `e` makes `G` dense as soon as one of its blocks makes every group containing
`C_κ` infinite modulo phases: for instance a block outside `C_κ` when `κ` is one qubit
(`CliffordDense.dense_of_clifford_le_of_blockAt_unique`), which covers every multiplexed
one-qubit gate with a non-Clifford block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9, p. 107 (stated without proof).

## Main definitions

* `CliffordDense.glue`: a basis state of the register with the qubits `e k` overwritten.
* `CliffordDense.IsBlockDiag`: matrices that leave the qubits outside the range of `e` alone.
* `CliffordDense.blockAt`: the block of a matrix at a basis state.
* `CliffordDense.blockSubgroup`: the blocks at a basis state of the block diagonal elements of a
  group of unitaries.

## Main statements

* `CliffordDense.blockAt_mul`: blocks are multiplicative.
* `CliffordDense.exists_clifford_blockAt_eq`: Clifford unitaries of the sub-register are blocks
  of Clifford unitaries of the register.
* `CliffordDense.exists_subgroup_blockAt_mem`: the induced group on the sub-register.
* `CliffordDense.dense_of_clifford_le_of_blockAt`,
  `CliffordDense.dense_of_clifford_le_of_blockAt_notMem`,
  `CliffordDense.dense_of_clifford_le_of_blockAt_unique`: Theorem 6.9 for an extra gate with a
  suitable block.
-/

open Matrix ClosedSubgroupTangent UniversalityInfinite

namespace CliffordDense

variable {ι κ : Type*}

open Classical in
/-- The basis state of the register `ι` that agrees with `x` on the qubits `e k` and with `s`
on the other qubits. -/
noncomputable def glue (e : κ → ι) (s : ι → F2) (x : κ → F2) : ι → F2 := fun i =>
  if h : ∃ k, e k = i then x h.choose else s i

theorem glue_apply {e : κ → ι} (he : Function.Injective e) (s : ι → F2) (x : κ → F2) (k : κ) :
    glue e s x (e k) = x k := by
  have h : ∃ k', e k' = e k := ⟨k, rfl⟩
  simp only [glue, dite_eq_left h]
  exact congrArg x (he h.choose_spec)

theorem glue_apply_of_forall_ne {e : κ → ι} (s : ι → F2) (x : κ → F2) {i : ι}
    (hi : ∀ k, e k ≠ i) : glue e s x i = s i := by
  have h : ¬ ∃ k, e k = i := fun ⟨k, hk⟩ => hi k hk
  simp only [glue, dite_eq_right h]

/-- Gluing the values of `s` into `s` gives `s`. -/
theorem glue_comp_self {e : κ → ι} (he : Function.Injective e) (s : ι → F2) :
    glue e s (s ∘ e) = s := by
  funext i
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h
    exact glue_apply he s _ k
  · exact glue_apply_of_forall_ne s _ fun k hk => h ⟨k, hk⟩

theorem glue_injective {e : κ → ι} (he : Function.Injective e) (s : ι → F2) :
    Function.Injective (glue e s) := fun x y h => by
  funext k
  rw [← glue_apply he s x k, ← glue_apply he s y k, h]

/-- Flipping the qubit `k` of the sub-register before gluing flips the qubit `e k` of the
register. -/
theorem glue_add_single [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : Function.Injective e)
    (s : ι → F2) (x : κ → F2) (k : κ) :
    glue e s (x + Pi.single k 1) = glue e s x + Pi.single (e k) 1 := by
  funext i
  by_cases h : ∃ k', e k' = i
  · obtain ⟨k', rfl⟩ := h
    rw [Pi.add_apply, glue_apply he, glue_apply he, Pi.add_apply]
    by_cases hk : k' = k
    · subst hk
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (he.ne hk)]
  · have hi : ∀ k', e k' ≠ i := fun k' hk' => h ⟨k', hk'⟩
    rw [Pi.add_apply, glue_apply_of_forall_ne s _ hi, glue_apply_of_forall_ne s _ hi,
      Pi.single_eq_of_ne (fun hik => hi k hik.symm), add_zero]

/-- Changing the qubit `k` of the sub-register before gluing changes the qubit `e k` of the
register. -/
theorem glue_update [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : Function.Injective e)
    (s : ι → F2) (x : κ → F2) (k : κ) (a : F2) :
    glue e s (Function.update x k a) = Function.update (glue e s x) (e k) a := by
  funext i
  by_cases h : ∃ k', e k' = i
  · obtain ⟨k', rfl⟩ := h
    rw [glue_apply he]
    by_cases hk : k' = k
    · subst hk
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hk, Function.update_of_ne (he.ne hk), glue_apply he]
  · have hi : ∀ k', e k' ≠ i := fun k' hk' => h ⟨k', hk'⟩
    rw [glue_apply_of_forall_ne s _ hi, Function.update_of_ne (fun hik => hi k hik.symm),
      glue_apply_of_forall_ne s _ hi]

/-- Gluing into `s` depends only on the values of `s` outside the range of `e`. -/
theorem glue_congr {e : κ → ι} {s t : ι → F2} (h : ∀ i, (∀ k, e k ≠ i) → s i = t i)
    (x : κ → F2) : glue e s x = glue e t x := by
  funext i
  by_cases hi : ∃ k, e k = i
  · simp only [glue, dite_eq_left hi]
  · simp only [glue, dite_eq_right hi]
    exact h i fun k hk => hi ⟨k, hk⟩

/-- A basis state that agrees with `s` outside the range of `e` is obtained by gluing its own
values on the range of `e` into `s`. -/
theorem glue_comp_of_forall_ne {e : κ → ι} (he : Function.Injective e) {s u : ι → F2}
    (h : ∀ i, (∀ k, e k ≠ i) → u i = s i) : glue e s (u ∘ e) = u :=
  (glue_congr (fun i hi => (h i hi).symm) _).trans (glue_comp_self he u)

/-- A matrix on the register `ι` is block diagonal along `e` if its nonzero entries relate
basis states that agree on the qubits outside the range of `e`. -/
def IsBlockDiag (e : κ → ι) (U : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ s t, U s t ≠ 0 → ∀ i, (∀ k, e k ≠ i) → s i = t i

/-- The block of `U` at the basis state `s`: the matrix on the register `κ` obtained by
freezing the qubits outside the range of `e` at their values in `s`. -/
noncomputable def blockAt (e : κ → ι) (s : ι → F2) (U : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (κ → F2) (κ → F2) ℂ :=
  U.submatrix (glue e s) (glue e s)

theorem blockAt_apply (e : κ → ι) (s : ι → F2) (U : Matrix (ι → F2) (ι → F2) ℂ)
    (x y : κ → F2) : blockAt e s U x y = U (glue e s x) (glue e s y) := rfl

theorem blockAt_conjTranspose (e : κ → ι) (s : ι → F2) (U : Matrix (ι → F2) (ι → F2) ℂ) :
    blockAt e s Uᴴ = (blockAt e s U)ᴴ := rfl

theorem blockAt_smul (e : κ → ι) (s : ι → F2) (c : ℂ) (U : Matrix (ι → F2) (ι → F2) ℂ) :
    blockAt e s (c • U) = c • blockAt e s U := rfl

theorem IsBlockDiag.conjTranspose {e : κ → ι} {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : IsBlockDiag e U) : IsBlockDiag e Uᴴ := fun s t hst i hi =>
  (hU t s (by simpa [Matrix.conjTranspose_apply] using hst) i hi).symm

theorem IsBlockDiag.smul {e : κ → ι} {U : Matrix (ι → F2) (ι → F2) ℂ} (hU : IsBlockDiag e U)
    (c : ℂ) : IsBlockDiag e (c • U) := fun s t hst i hi =>
  hU s t (fun h => hst (by simp [h])) i hi

section Fin

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem isBlockDiag_diagonal (e : κ → ι) (d : (ι → F2) → ℂ) :
    IsBlockDiag e (Matrix.diagonal d) := fun s t hst i _ => by
  by_cases h : s = t
  · rw [h]
  · exact absurd (Matrix.diagonal_apply_ne d h) hst

theorem IsBlockDiag.mul {e : κ → ι} {U V : Matrix (ι → F2) (ι → F2) ℂ} (hU : IsBlockDiag e U)
    (hV : IsBlockDiag e V) : IsBlockDiag e (U * V) := fun s t hst i hi => by
  rw [Matrix.mul_apply] at hst
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hst
  exact (hU s u (left_ne_zero_of_mul hu) i hi).trans (hV u t (right_ne_zero_of_mul hu) i hi)

omit [DecidableEq ι] in
/-- The identity is block diagonal. -/
theorem isBlockDiag_one (e : κ → ι) : IsBlockDiag e (1 : Matrix (ι → F2) (ι → F2) ℂ) := by
  rw [← Matrix.diagonal_one]
  exact isBlockDiag_diagonal e _

/-- An entry of a one-qubit gate on a register: it vanishes unless the two basis states agree
off the qubit `j`, and is then the entry of the one-qubit matrix. -/
private theorem onSite_apply {ν : Type*} [Fintype ν] [DecidableEq ν] (j : ν)
    (K : Matrix F2 F2 ℂ) (t s : ν → F2) :
    Qubit.onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  unfold Qubit.onSite
  rw [Matrix.piKron_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

/-- A one-qubit gate on a qubit in the range of `e` is block diagonal along `e`. -/
theorem isBlockDiag_onSite (e : κ → ι) (k : κ) (K : Matrix F2 F2 ℂ) :
    IsBlockDiag e (Qubit.onSite (e k) K) := fun s t hst i hi => by
  rw [onSite_apply] at hst
  split_ifs at hst with h
  · exact h i (hi k).symm
  · exact absurd rfl hst

/-- A controlled-NOT between qubits in the range of `e` is block diagonal along `e`. -/
theorem isBlockDiag_cnot (e : κ → ι) (c t : κ) :
    IsBlockDiag e (Clifford.cnot (e c) (e t)) := fun s' s hst i hi => by
  simp only [Clifford.cnot, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at hst
  rw [hst, Function.update_of_ne (hi t).symm]

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The block of a diagonal matrix is diagonal. -/
theorem blockAt_diagonal {e : κ → ι} (he : Function.Injective e) (s : ι → F2)
    (d : (ι → F2) → ℂ) :
    blockAt e s (Matrix.diagonal d) = Matrix.diagonal fun x => d (glue e s x) := by
  ext x y
  rw [blockAt_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp only [(glue_injective he s).eq_iff]

omit [DecidableEq ι] [DecidableEq κ] in
theorem blockAt_one {e : κ → ι} (he : Function.Injective e) (s : ι → F2) :
    blockAt e s (1 : Matrix (ι → F2) (ι → F2) ℂ) = 1 := by
  rw [← Matrix.diagonal_one, blockAt_diagonal he, Matrix.diagonal_one]

/-- The block of a one-qubit gate on the qubit `e k` is the same gate on the qubit `k`. -/
theorem blockAt_onSite {e : κ → ι} (he : Function.Injective e) (s : ι → F2) (k : κ)
    (K : Matrix F2 F2 ℂ) : blockAt e s (Qubit.onSite (e k) K) = Qubit.onSite k K := by
  ext x y
  rw [blockAt_apply, onSite_apply, onSite_apply, glue_apply he, glue_apply he]
  have hiff : (∀ i ≠ e k, glue e s x i = glue e s y i) ↔ ∀ k' ≠ k, x k' = y k' := by
    refine ⟨fun h k' hk' => ?_, fun h i hi => ?_⟩
    · rw [← glue_apply he s x k', ← glue_apply he s y k']
      exact h _ (he.ne hk')
    · by_cases hr : ∃ k', e k' = i
      · obtain ⟨k', rfl⟩ := hr
        rw [glue_apply he, glue_apply he]
        exact h k' fun hk => hi (hk ▸ rfl)
      · have hi' : ∀ k', e k' ≠ i := fun k' hk' => hr ⟨k', hk'⟩
        rw [glue_apply_of_forall_ne s x hi', glue_apply_of_forall_ne s y hi']
  by_cases h : ∀ k' ≠ k, x k' = y k'
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]

/-- The block of the controlled-NOT with control `e c` and target `e t` is the controlled-NOT
with control `c` and target `t`. -/
theorem blockAt_cnot {e : κ → ι} (he : Function.Injective e) (s : ι → F2) (c t : κ) :
    blockAt e s (Clifford.cnot (e c) (e t)) = Clifford.cnot c t := by
  ext x y
  rw [blockAt_apply, Clifford.cnot, Clifford.cnot, Matrix.of_apply, Matrix.of_apply,
    glue_apply he, glue_apply he, ← glue_update he]
  simp only [(glue_injective he s).eq_iff]

/-- Blocks are multiplicative when the right factor is block diagonal. -/
theorem blockAt_mul {e : κ → ι} (he : Function.Injective e) (s : ι → F2)
    (U : Matrix (ι → F2) (ι → F2) ℂ) {V : Matrix (ι → F2) (ι → F2) ℂ} (hV : IsBlockDiag e V) :
    blockAt e s (U * V) = blockAt e s U * blockAt e s V := by
  ext x y
  rw [blockAt_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (glue e s) (glue_injective he s) _ _ (fun u hu => ?_)
    fun z => rfl).symm
  by_contra hne
  have hu' := hV u (glue e s y) (right_ne_zero_of_mul hne)
  exact hu ⟨u ∘ e, glue_comp_of_forall_ne he fun i hi =>
    (hu' i hi).trans (glue_apply_of_forall_ne s y hi)⟩

/-- The blocks of a block diagonal unitary are unitary. -/
theorem blockAt_mem_unitaryGroup {e : κ → ι} (he : Function.Injective e) (s : ι → F2)
    {U : Matrix (ι → F2) (ι → F2) ℂ} (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (hb : IsBlockDiag e U) : blockAt e s U ∈ Matrix.unitaryGroup (κ → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← blockAt_conjTranspose,
    ← blockAt_mul he s U hb.conjTranspose, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hU, blockAt_one he]

/-- Every element of the group generated by the Hadamard, phase and controlled-NOT gates of the
sub-register is the block, at every basis state, of a block diagonal element of the group
generated by the same gates on the register. -/
theorem exists_closure_gateSet_blockAt_eq {e : κ → ι} (he : Function.Injective e)
    {V : Matrix.unitaryGroup (κ → F2) ℂ} (hV : V ∈ Subgroup.closure (Clifford.gateSet κ)) :
    ∃ W ∈ Subgroup.closure (Clifford.gateSet ι),
      IsBlockDiag e (W : Matrix (ι → F2) (ι → F2) ℂ) ∧
      ∀ s, blockAt e s (W : Matrix (ι → F2) (ι → F2) ℂ) = (V : Matrix (κ → F2) (κ → F2) ℂ) := by
  induction hV using Subgroup.closure_induction with
  | mem V hV =>
    rcases hV with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨c, t, hct, hj⟩
    · exact ⟨⟨_, Clifford.hadamard_mem_unitaryGroup (e j)⟩,
        Subgroup.subset_closure (Or.inl ⟨e j, rfl⟩), isBlockDiag_onSite e j Qubit.hadamard,
        fun s => (blockAt_onSite he s j Qubit.hadamard).trans hj.symm⟩
    · exact ⟨⟨_, Clifford.rot_mem_unitaryGroup (Real.pi / 4) (e j)⟩,
        Subgroup.subset_closure (Or.inr (Or.inl ⟨e j, rfl⟩)),
        isBlockDiag_onSite e j (Qubit.rot (Real.pi / 4)),
        fun s => (blockAt_onSite he s j (Qubit.rot (Real.pi / 4))).trans hj.symm⟩
    · exact ⟨⟨_, Clifford.cnot_mem_unitaryGroup (he.ne hct)⟩,
        Subgroup.subset_closure (Or.inr (Or.inr ⟨e c, e t, he.ne hct, rfl⟩)),
        isBlockDiag_cnot e c t, fun s => (blockAt_cnot he s c t).trans hj.symm⟩
  | one => exact ⟨1, one_mem _, isBlockDiag_one e, fun s => blockAt_one he s⟩
  | mul V₁ V₂ _ _ h₁ h₂ =>
    obtain ⟨W₁, hW₁, hb₁, hs₁⟩ := h₁
    obtain ⟨W₂, hW₂, hb₂, hs₂⟩ := h₂
    refine ⟨W₁ * W₂, mul_mem hW₁ hW₂, hb₁.mul hb₂, fun s => ?_⟩
    rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, blockAt_mul he s _ hb₂, hs₁,
      hs₂]
  | inv V _ h =>
    obtain ⟨W, hW, hb, hs⟩ := h
    refine ⟨W⁻¹, inv_mem hW, hb.conjTranspose, fun s => ?_⟩
    change blockAt e s (star W.val) = star V.val
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, blockAt_conjTranspose, hs]

/-- A scalar relating two unitary matrices has norm one. -/
private theorem norm_eq_one_of_val_eq_smul {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix.unitaryGroup n ℂ} {c : ℂ} (h : (A : Matrix n n ℂ) = c • (B : Matrix n n ℂ)) :
    ‖c‖ = 1 := by
  obtain ⟨a⟩ := ‹Nonempty n›
  have h1 := Matrix.UnitaryGroup.star_mul_self A
  rw [h, star_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.UnitaryGroup.star_mul_self,
    smul_smul] at h1
  have h2 := congrFun (congrFun h1 a) a
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def,
    Complex.conj_mul'] at h2
  have h3 : ‖c‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 h3

/-- Every Clifford unitary of the sub-register is the block, at every basis state, of a block
diagonal Clifford unitary of the register. -/
theorem exists_clifford_blockAt_eq {e : κ → ι} (he : Function.Injective e)
    {C : Matrix.unitaryGroup (κ → F2) ℂ} (hC : C ∈ Clifford κ) :
    ∃ U ∈ Clifford ι, IsBlockDiag e (U : Matrix (ι → F2) (ι → F2) ℂ) ∧
      ∀ s, blockAt e s (U : Matrix (ι → F2) (ι → F2) ℂ) = (C : Matrix (κ → F2) (κ → F2) ℂ) := by
  obtain ⟨c, V, hV, hCV⟩ := Clifford.exists_smul_mem_closure_gateSet ⟨C, hC⟩
  obtain ⟨W, hW, hb, hs⟩ := exists_closure_gateSet_blockAt_eq he hV
  refine ⟨⟨c • (W : Matrix (ι → F2) (ι → F2) ℂ), Universality.smul_mem_unitaryGroup
      (norm_eq_one_of_val_eq_smul hCV) W.property⟩,
    Universality.smul_mem_clifford (Clifford.closure_gateSet_le hW) rfl, hb.smul c,
    fun s => ?_⟩
  change blockAt e s (c • (W : Matrix (ι → F2) (ι → F2) ℂ)) = _
  rw [blockAt_smul, hs]
  exact hCV.symm

/-- The blocks at the basis state `s` of the block diagonal elements of a group `G` of unitaries
of the register, as a group of unitaries of the sub-register. -/
def blockSubgroup {e : κ → ι} (he : Function.Injective e)
    (G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)) (s : ι → F2) :
    Subgroup (Matrix.unitaryGroup (κ → F2) ℂ) where
  carrier := {V | ∃ g ∈ G, IsBlockDiag e (g : Matrix (ι → F2) (ι → F2) ℂ) ∧
    (V : Matrix (κ → F2) (κ → F2) ℂ) = blockAt e s (g : Matrix (ι → F2) (ι → F2) ℂ)}
  mul_mem' := by
    rintro V₁ V₂ ⟨g₁, hg₁, hb₁, hV₁⟩ ⟨g₂, hg₂, hb₂, hV₂⟩
    refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, hb₁.mul hb₂, ?_⟩
    rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, hV₁, hV₂,
      blockAt_mul he s _ hb₂]
  one_mem' := ⟨1, one_mem G, isBlockDiag_one e, (blockAt_one he s).symm⟩
  inv_mem' := by
    rintro V ⟨g, hg, hb, hV⟩
    refine ⟨g⁻¹, inv_mem hg, hb.conjTranspose, ?_⟩
    change star V.val = blockAt e s (star g.val)
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, hV, blockAt_conjTranspose]

/-- **The induced group on a sub-register.** Let `G` contain the Clifford group of the register
and be finite modulo phases, and let `U ∈ G` be block diagonal along the injective map `e`.
Then, for every basis state `s`, some subgroup of the unitary group of the sub-register
contains its Clifford group, is finite modulo phases and contains the block of `U` at `s`. -/
theorem exists_subgroup_blockAt_mem {e : κ → ι} (he : Function.Injective e)
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} (hCG : Clifford ι ≤ G)
    (hG : FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)))
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G)
    (hb : IsBlockDiag e (U : Matrix (ι → F2) (ι → F2) ℂ)) (s : ι → F2) :
    ∃ H : Subgroup (Matrix.unitaryGroup (κ → F2) ℂ), Clifford κ ≤ H ∧
      FiniteModPhases (H : Set (Matrix.unitaryGroup (κ → F2) ℂ)) ∧
      ∃ V ∈ H, (V : Matrix (κ → F2) (κ → F2) ℂ) =
        blockAt e s (U : Matrix (ι → F2) (ι → F2) ℂ) := by
  classical
  refine ⟨blockSubgroup he G s, fun C hC => ?_, ?_,
    ⟨_, blockAt_mem_unitaryGroup he s U.property hb⟩, ⟨U, hU, hb, rfl⟩, rfl⟩
  · obtain ⟨W, hW, hbW, hsW⟩ := exists_clifford_blockAt_eq he hC
    exact ⟨W, hCG hW, hbW, (hsW s).symm⟩
  obtain ⟨F, hF⟩ := hG
  let f : Matrix.unitaryGroup (ι → F2) ℂ → Matrix.unitaryGroup (κ → F2) ℂ := fun h =>
    if hh : IsBlockDiag e (h : Matrix (ι → F2) (ι → F2) ℂ) then
      ⟨blockAt e s h, blockAt_mem_unitaryGroup he s h.property hh⟩ else 1
  refine ⟨F.image f, ?_⟩
  rintro V ⟨g, hg, hb, hV⟩
  obtain ⟨h, hhF, c, hgc⟩ := hF g hg
  have hc : c ≠ 0 := by
    rintro rfl
    have h1 := Matrix.UnitaryGroup.star_mul_self g
    rw [hgc, zero_smul, Matrix.mul_zero] at h1
    exact zero_ne_one h1
  have hbh : IsBlockDiag e (h : Matrix (ι → F2) (ι → F2) ℂ) := by
    have : (h : Matrix (ι → F2) (ι → F2) ℂ) = c⁻¹ • (g : Matrix (ι → F2) (ι → F2) ℂ) := by
      rw [hgc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact this ▸ hb.smul c⁻¹
  refine ⟨f h, Finset.mem_image_of_mem f hhF, c, ?_⟩
  simp only [f, dite_eq_left hbh]
  rw [hV, hgc, blockAt_smul]

/-- **Theorem 6.9 for an extra gate with a block that forces infinitely many elements.** Let
`G` contain the Clifford group of the register and a unitary `U` that is block diagonal along
the injective map `e`. If every group containing the Clifford group of the sub-register and the
block of `U` at some basis state `s` is infinite modulo phases, then `G` is dense. -/
theorem dense_of_clifford_le_of_blockAt {e : κ → ι} (he : Function.Injective e)
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} (hCG : Clifford ι ≤ G)
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G)
    (hb : IsBlockDiag e (U : Matrix (ι → F2) (ι → F2) ℂ)) (s : ι → F2)
    (hκ : ∀ H : Subgroup (Matrix.unitaryGroup (κ → F2) ℂ), Clifford κ ≤ H →
      (∃ V ∈ H, (V : Matrix (κ → F2) (κ → F2) ℂ) =
        blockAt e s (U : Matrix (ι → F2) (ι → F2) ℂ)) →
      ¬ FiniteModPhases (H : Set (Matrix.unitaryGroup (κ → F2) ℂ))) :
    Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  refine dense_of_clifford_le_of_not_finiteModPhases hCG fun hG => ?_
  obtain ⟨H, hCH, hH, hV⟩ := exists_subgroup_blockAt_mem he hCG hG hU hb s
  exact hκ H hCH hV hH

/-- **Theorem 6.9 for an extra gate with a non-Clifford block**, on a sub-register whose
Clifford group is maximal among the groups that are finite modulo phases. -/
theorem dense_of_clifford_le_of_blockAt_notMem {e : κ → ι} (he : Function.Injective e)
    (hmax : CliffordMaximal κ) {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G)
    (hb : IsBlockDiag e (U : Matrix (ι → F2) (ι → F2) ℂ)) (s : ι → F2)
    {V : Matrix.unitaryGroup (κ → F2) ℂ}
    (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = blockAt e s (U : Matrix (ι → F2) (ι → F2) ℂ))
    (hVC : V ∉ Clifford κ) : Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  refine dense_of_clifford_le_of_blockAt he hCG hU hb s fun H hCH ⟨W, hW, hWe⟩ hH => hVC ?_
  have hVW : V = W := Subtype.ext (hV.trans hWe.symm)
  exact hVW ▸ hmax H hCH hH hW

/-- **Theorem 6.9 for a multiplexed one-qubit gate with a non-Clifford block.** Let `G`
contain the Clifford group of the register and a unitary `U` that leaves all qubits but one
alone (`κ` has one element, `e` names the qubit). If the block of `U` at some basis state is
not a one-qubit Clifford unitary, then `G` is dense. -/
theorem dense_of_clifford_le_of_blockAt_unique [Unique κ] {e : κ → ι}
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G)
    (hb : IsBlockDiag e (U : Matrix (ι → F2) (ι → F2) ℂ)) (s : ι → F2)
    {V : Matrix.unitaryGroup (κ → F2) ℂ}
    (hV : (V : Matrix (κ → F2) (κ → F2) ℂ) = blockAt e s (U : Matrix (ι → F2) (ι → F2) ℂ))
    (hVC : V ∉ Clifford κ) : Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_clifford_le_of_blockAt_notMem (Function.injective_of_subsingleton e)
    cliffordMaximal_unique hCG hU hb s hV hVC

end Fin

end CliffordDense
