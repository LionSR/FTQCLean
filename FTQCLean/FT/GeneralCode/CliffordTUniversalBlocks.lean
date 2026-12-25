/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.CliffordTUniversal
import FTQCLean.FT.GeneralCode.BlockBridge

/-!
# `H`, `T` and `CNOT` are universal for blocks of several logical qubits

`FTQCLean.FT.GeneralCode.CliffordTUniversal` proves that `H`, `T` on one block and `CNOT` on two
blocks form a universal set of logical gates (`QCode.IsUniversal`, Definition 10.5) when each block
carries one logical qubit. This file treats blocks of any number of logical qubits `lam`: the
logical system of a block is `lam → F2`, and `N` blocks carry the logical qubits `Fin N × lam`.

## Main results

* `QCode.applyOnBlock_eq_piKron`: a one-block operator applied to block `c` is the product
  operator with that factor at `c`.
* `QCode.reindex_onSite_pair`, `QCode.reindex_cnot_same_block`,
  `QCode.reindex_cnot_two_blocks`: read on the blocks, a one-qubit gate on the logical qubit
  `(c, q)` is the gate on qubit `q` of block `c`; a `CNOT` between two logical qubits of block `c`
  is the `CNOT` of block `c`; a `CNOT` between logical qubits of different blocks `c ≠ c'` is the
  two-block `CNOT` applied to the blocks `c, c'`.
* `QCode.isUniversal_blocks` (**the universality part of Theorem 13.3 for `k` logical qubits per
  block**): the single-block gates `H_q`, `T_q` and `CNOT_{q q'}` (`q ≠ q'`, inside a block) and
  the two-block gates `CNOT_{(0, q), (1, q')}` form a universal set of logical gates.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.5,
  Section 13.2.3, Theorem 13.3.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QCode

section Blocks

variable {lam : Type} [Fintype lam] [DecidableEq lam]

/-- **A one-block operator applied to block `c`** is the product operator with that factor at
`c` and the identity elsewhere. -/
theorem applyOnBlock_eq_piKron {L : Type} [DecidableEq L] {N : ℕ} (c : Fin N)
    (K : Matrix L L ℂ) :
    applyOnBlock c K = Matrix.piKronecker (Function.update (fun _ => (1 : Matrix L L ℂ)) c K) := by
  ext σ τ
  rw [applyOnBlock, Matrix.of_apply, Matrix.piKronecker_apply, Fintype.prod_eq_mul_prod_compl c,
    Function.update_self]
  congr 1
  have h : ∏ d ∈ ({c}ᶜ : Finset (Fin N)),
      Function.update (fun _ => (1 : Matrix L L ℂ)) c K d (σ d) (τ d) =
        ∏ d ∈ ({c}ᶜ : Finset (Fin N)), if σ d = τ d then (1 : ℂ) else 0 := by
    refine Finset.prod_congr rfl fun d hd => ?_
    have hdc : d ≠ c := by simpa using hd
    rw [Function.update_of_ne hdc, Matrix.one_apply]
  rw [h, Finset.prod_boole]
  simp only [Finset.mem_compl, Finset.mem_singleton]

omit [Fintype lam] in
/-- Regrouping commutes with updating one logical qubit. -/
theorem qubitBlocks_update {N : ℕ} (τ : Fin N → lam → F2) (c : Fin N) (q : lam) (v : F2) :
    qubitBlocks (Fin N) lam (Function.update ((qubitBlocks (Fin N) lam).symm τ) (c, q) v) =
      Function.update τ c (Function.update (τ c) q v) := by
  funext d i
  by_cases hd : d = c
  · subst hd
    by_cases hi : i = q
    · subst hi
      simp
    · simp [hi]
  · simp [hd]

/-- **A one-qubit gate on the logical qubit `(c, q)`**, read on the blocks, is the gate on qubit
`q` applied to block `c`. -/
theorem reindex_onSite_pair {N : ℕ} (c : Fin N) (q : lam) (K : Matrix F2 F2 ℂ) :
    Matrix.reindex (qubitBlocks (Fin N) lam) (qubitBlocks (Fin N) lam) (Qubit.onSite (c, q) K) =
      applyOnBlock c (Qubit.onSite q K) := by
  rw [applyOnBlock_eq_piKron, Qubit.onSite_eq_piKronecker, Matrix.piKronecker_prod,
      Matrix.reindex_apply,
    Matrix.submatrix_submatrix]
  simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  congr 1
  funext d
  by_cases hd : d = c
  · subst hd
    rw [Function.update_self, Qubit.onSite_eq_piKronecker]
    congr 1
    funext i
    by_cases hi : i = q
    · subst hi
      simp
    · simp [hi]
  · rw [Function.update_of_ne hd]
    have : (fun i => Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) (c, q) K (d, i)) =
        fun _ => 1 := by
      funext i
      rw [Function.update_of_ne (by simp [hd])]
    rw [this, Matrix.piKronecker_one]

/-- **A `CNOT` between two logical qubits of block `c`**, read on the blocks, is the `CNOT` of
block `c`. -/
theorem reindex_cnot_same_block {N : ℕ} (c : Fin N) (q q' : lam) :
    Matrix.reindex (qubitBlocks (Fin N) lam) (qubitBlocks (Fin N) lam)
        (Clifford.cnot (c, q) (c, q')) = applyOnBlock c (Clifford.cnot q q') := by
  ext σ τ
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, applyOnBlock, Matrix.of_apply, Clifford.cnot,
    Matrix.of_apply, Clifford.cnot, Matrix.of_apply, ite_zero_mul_ite_zero, one_mul]
  refine if_congr ?_ rfl rfl
  rw [Equiv.symm_apply_eq, qubitBlocks_update, Function.eq_update_iff]
  rfl

/-- The two-block `CNOT` from the logical qubit `q` of block `0` to the logical qubit `q'` of
block `1`, read on the blocks. -/
def crossCNOTBlocks (q q' : lam) : Matrix (Fin 2 → lam → F2) (Fin 2 → lam → F2) ℂ :=
  (Clifford.cnot ((0 : Fin 2), q) ((1 : Fin 2), q')).submatrix
    (qubitBlocks (Fin 2) lam).symm (qubitBlocks (Fin 2) lam).symm

/-- The embedding of `Fin 2` onto two distinct blocks. -/
def pairEmb {N : ℕ} {c c' : Fin N} (h : c ≠ c') : Fin 2 ↪ Fin N :=
  ⟨![c, c'], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- **A `CNOT` between logical qubits of two different blocks `c ≠ c'`**, read on the blocks, is
the two-block `CNOT` applied to the blocks `c, c'`. -/
theorem reindex_cnot_two_blocks {N : ℕ} {c c' : Fin N} (h : c ≠ c') (q q' : lam) :
    Matrix.reindex (qubitBlocks (Fin N) lam) (qubitBlocks (Fin N) lam)
        (Clifford.cnot (c, q) (c', q')) = applyOnBlocks (pairEmb h) (crossCNOTBlocks q q') := by
  ext σ τ
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, applyOnBlocks, Matrix.of_apply,
    crossCNOTBlocks, Matrix.submatrix_apply, Clifford.cnot, Matrix.of_apply, Clifford.cnot,
    Matrix.of_apply, ite_zero_mul_ite_zero, one_mul]
  refine if_congr ?_ rfl rfl
  rw [Equiv.symm_apply_eq, qubitBlocks_update, Function.eq_update_iff, Equiv.symm_apply_eq,
    qubitBlocks_update]
  have h0 : (pairEmb h) 0 = c := rfl
  have h1 : (pairEmb h) 1 = c' := rfl
  constructor
  · rintro ⟨hc', hrest⟩
    refine ⟨funext fun i => ?_, fun d hd => hrest d fun hdc => hd ⟨1, by rw [h1, hdc]⟩⟩
    fin_cases i
    · simpa [h0, h1, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] using hrest c h
    · simpa [h0, h1] using hc'
  · rintro ⟨hf, hrest⟩
    refine ⟨by simpa [h0, h1] using congrFun hf 1, fun d hd => ?_⟩
    by_cases hdc : d = c
    · subst hdc
      simpa [h0, h1, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] using congrFun hf 0
    · exact hrest d fun ⟨i, hi⟩ => by
        fin_cases i
        · exact hdc (by rw [← hi]; rfl)
        · exact hd (by rw [← hi]; rfl)

/-- The single-block logical gates of blocks of the logical qubits `lam`: `H_q` (`inl q`), `T_q`
(`inr (inl q)`) and `CNOT_{q q'}` with `q ≠ q'` (`inr (inr ⟨(q, q'), _⟩)`). -/
noncomputable def blockGate₁ : lam ⊕ lam ⊕ {p : lam × lam // p.1 ≠ p.2} →
    Matrix (lam → F2) (lam → F2) ℂ
  | Sum.inl q => Clifford.hadamard q
  | Sum.inr (Sum.inl q) => Clifford.tGate q
  | Sum.inr (Sum.inr p) => Clifford.cnot p.val.1 p.val.2

/-- **`H`, `T`, `CNOT` inside a block and `CNOT` between two blocks are universal for blocks of
any number of logical qubits** (Definition 10.5, Section 13.2.3, Theorem 13.3): every unitary of
determinant one on `N` blocks of the logical qubits `lam` is approximated to any accuracy by
products of `H_q`, `T_q`, `CNOT_{q q'}` (`q ≠ q'`) applied to single blocks and of the two-block
`CNOT_{(0, q), (1, q')}` applied to pairs of blocks. -/
theorem isUniversal_blocks :
    IsUniversal (L := lam → F2) blockGate₁ (fun _ : lam × lam => 2)
      (fun g => crossCNOTBlocks g.1 g.2) := by
  intro N W ε hε
  set e := qubitBlocks (Fin N) lam
  set Φ := reindexStarAlgEquiv (L := Fin N × lam → F2) (L' := Fin N → lam → F2) e
  have hW' : Φ.symm W.val ∈ Matrix.specialUnitaryGroup (Fin N × lam → F2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    have hu := Matrix.mem_unitaryGroup_iff.mp W.property.1
    have hdet : W.val.det = 1 := W.property.2
    refine ⟨?_, ?_⟩
    · rw [← map_star, ← map_mul, hu, map_one]
    · change (Matrix.reindex e.symm e.symm W.val).det = 1
      rw [Matrix.det_reindex_self, hdet]
  obtain ⟨V, hV, -, hnorm⟩ :=
    Universality.exists_cliffordT_approx_specialUnitary (ι := Fin N × lam) ⟨_, hW'⟩ hε
  set S : Set (Matrix (Fin N → lam → F2) (Fin N → lam → F2) ℂ) :=
    {M | ∃ (c : Fin N) (g : lam ⊕ lam ⊕ {p : lam × lam // p.1 ≠ p.2}),
        M = applyOnBlock c (blockGate₁ g)} ∪
      {M | ∃ (g : lam × lam) (f : Fin 2 ↪ Fin N), M = applyOnBlocks f (crossCNOTBlocks g.1 g.2)}
  -- the preimage of the closure under `Φ`
  let P : Submonoid (Matrix (Fin N × lam → F2) (Fin N × lam → F2) ℂ) :=
    (Submonoid.closure S).comap
      (Φ : Matrix (Fin N × lam → F2) (Fin N × lam → F2) ℂ →* Matrix (Fin N → lam → F2)
        (Fin N → lam → F2) ℂ)
  have hH : ∀ p : Fin N × lam, Clifford.hadamard p ∈ P := fun p =>
    Submonoid.subset_closure (Or.inl ⟨p.1, Sum.inl p.2, by
      change Matrix.reindex e e (Qubit.onSite (p.1, p.2) Qubit.hadamard) = _
      rw [reindex_onSite_pair]
      rfl⟩)
  have hT : ∀ p : Fin N × lam, Clifford.tGate p ∈ P := fun p =>
    Submonoid.subset_closure (Or.inl ⟨p.1, Sum.inr (Sum.inl p.2), by
      change Matrix.reindex e e (Qubit.onSite (p.1, p.2) (Qubit.rot (Real.pi / 8))) = _
      rw [reindex_onSite_pair]
      rfl⟩)
  have hCX : ∀ p p' : Fin N × lam, p ≠ p' → Clifford.cnot p p' ∈ P := by
    rintro ⟨c, q⟩ ⟨c', q'⟩ hne
    by_cases hc : c = c'
    · subst hc
      have hq : q ≠ q' := fun hq => hne (by rw [hq])
      exact Submonoid.subset_closure (Or.inl ⟨c, Sum.inr (Sum.inr ⟨(q, q'), hq⟩), by
        change Matrix.reindex e e (Clifford.cnot (c, q) (c, q')) = _
        rw [reindex_cnot_same_block]
        rfl⟩)
    · exact Submonoid.subset_closure (Or.inr ⟨(q, q'), pairEmb hc, by
        change Matrix.reindex e e (Clifford.cnot (c, q) (c', q')) = _
        rw [reindex_cnot_two_blocks hc]⟩)
  have hinv : ∀ {x : Matrix.unitaryGroup (Fin N × lam → F2) ℂ} {n : ℕ}, x.val ∈ P →
      x ^ (n + 1) = 1 → (x⁻¹).val ∈ P := by
    intro x n hx hn
    rw [inv_eq_of_mul_eq_one_right (b := x ^ n) (by rw [← pow_succ']; exact hn),
      SubmonoidClass.coe_pow]
    exact Submonoid.pow_mem _ hx n
  have hmem : ∀ x ∈ Universality.cliffordTSubgroup (Fin N × lam), x.val ∈ P := by
    intro x hx
    induction hx using Subgroup.closure_induction'' with
    | mem x hx =>
      rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, h, rfl⟩
      · exact hH j
      · exact hT j
      · exact hCX c t h
    | inv_mem x hx =>
      rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c, t, h, rfl⟩
      · exact hinv (n := 1) (hH j) (Subtype.ext (by
          rw [SubmonoidClass.coe_pow, pow_two]; exact Clifford.hadamard_mul_self j))
      · exact hinv (n := 15) (hT j) (Subtype.ext (by
          rw [SubmonoidClass.coe_pow]; exact tGate_pow_sixteen j))
      · exact hinv (n := 1) (hCX c t h) (Subtype.ext (by
          rw [SubmonoidClass.coe_pow, pow_two]; exact Clifford.cnot_mul_cnot h))
    | one => exact Submonoid.one_mem _
    | mul x y _ _ hx hy => exact Submonoid.mul_mem _ hx hy
  refine ⟨Φ V.val, hmem V hV, ?_⟩
  have hΦ : W.val = Φ (Φ.symm W.val) := (Φ.apply_symm_apply W.val).symm
  rw [hΦ, ← map_sub]
  change ‖Matrix.reindex e e _‖ < ε
  rw [norm_reindex]
  exact hnorm

end Blocks

end QCode
