/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.DenseBlock
import FTQCLean.Clifford.DenseLocal
/-!
# Theorem 6.9 for a diagonal extra gate

Gottesman's Theorem 6.9: a group of gates that contains the Clifford group and a gate outside
it is dense. The book states it without proof; for two or more qubits the general statement is
the maximality of the Clifford group among the groups that are finite modulo phases (Nebe,
Rains and Sloane), proved in `FTQCLean.Clifford.Maximal`. This file proves the theorem directly,
on any number of qubits, when the extra gate is **diagonal** in the computational basis: this covers
the `T` gate, the controlled-phase gate, `CCZ`, the multiply controlled `Z` gates and every
diagonal gate of the Clifford hierarchy.

Let `G ≥ C_n` be finite modulo phases and `diag(d) ∈ G`. A diagonal matrix is block diagonal
along every set of qubits, and its blocks are diagonal. The blocks on one, two and three qubits
lie in groups that contain the Clifford group of these qubits and are finite modulo phases
(`CliffordDense.exists_subgroup_blockAt_mem`). On one qubit such a group is the Clifford group
(`UniversalityInfinite.cliffordMaximal_unique`), which gives the edge condition of a quadratic
phase; on two and three qubits the square and cube conditions follow from
`CliffordDense.sq_eq_of_finiteModPhases_two` and
`CliffordDense.prod_eq_of_finiteModPhases_three`. So `d` is a quadratic phase and `diag(d)` is a
Clifford unitary (`CliffordDense.diagonal_mem_clifford_iff`). A group that contains the
Clifford group and a diagonal gate outside it is therefore infinite modulo phases, hence dense
(`UniversalityInfinite.dense_of_clifford_le_of_not_finiteModPhases`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9, p. 107.

## Main statements

* `CliffordDense.diagonal_mem_clifford_of_finiteModPhases`: in a group that contains the
  Clifford group and is finite modulo phases, every diagonal element is a Clifford unitary.
* `CliffordDense.dense_of_clifford_le_of_diagonal`: **Theorem 6.9 for a diagonal extra gate**.
* `CliffordDense.dense_closure_clifford_sup_zpowers_of_diagonal`: the Clifford group and one
  diagonal gate outside it generate a dense group.
-/

open Matrix ClosedSubgroupTangent UniversalityInfinite

namespace CliffordDense

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In a group that contains the Clifford group and is finite modulo phases, the diagonal
matrix of the entries of a diagonal element at the basis states that agree with `x` outside the
range of an injective map `e` lies in a group that contains the Clifford group of the
sub-register and is finite modulo phases. -/
theorem exists_subgroup_diagonal_glue_mem {κ : Type*} [Fintype κ] [DecidableEq κ] {e : κ → ι}
    (he : Function.Injective e) {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) (hG : FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)))
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G) {d : (ι → F2) → ℂ}
    (hd : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d) (x : ι → F2) :
    ∃ H : Subgroup (Matrix.unitaryGroup (κ → F2) ℂ), Clifford κ ≤ H ∧
      FiniteModPhases (H : Set (Matrix.unitaryGroup (κ → F2) ℂ)) ∧
      ∃ V ∈ H,
        (V : Matrix (κ → F2) (κ → F2) ℂ) = Matrix.diagonal fun y => d (glue e x y) := by
  obtain ⟨H, hCH, hH, V, hV, hVe⟩ :=
    exists_subgroup_blockAt_mem he hCG hG hU (hd ▸ isBlockDiag_diagonal e d) x
  exact ⟨H, hCH, hH, V, hV, by rw [hVe, hd, blockAt_diagonal he]⟩

/-- In a group that contains the Clifford group and is finite modulo phases, the entries of a
diagonal element at two basis states that differ in one qubit have the same fourth power. -/
theorem pow_four_eq_of_finiteModPhases {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) (hG : FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)))
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G) {d : (ι → F2) → ℂ}
    (hd : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d) (x : ι → F2) (j : ι) :
    d (x + Pi.single j 1) ^ 4 = d x ^ 4 := by
  have he : Function.Injective fun _ : Unit => j := Function.injective_of_subsingleton _
  obtain ⟨H, hCH, hH, V, hV, hVe⟩ := exists_subgroup_diagonal_glue_mem he hCG hG hU hd x
  have h := (isQuadraticPhase_of_mem_clifford hVe (cliffordMaximal_unique H hCH hH hV)).1
    (x ∘ fun _ => j) ()
  simpa only [glue_add_single he, glue_comp_self he] using h

omit [Fintype ι] [DecidableEq ι] in
/-- The map `![j, k]` from two qubits is injective when `j ≠ k`. -/
theorem injective_vecCons_two {j k : ι} (hjk : j ≠ k) : Function.Injective ![j, k] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- The map `![j, k, l]` from three qubits is injective when `j`, `k`, `l` are distinct. -/
theorem injective_vecCons_three {j k l : ι} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Function.Injective ![j, k, l] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- In a group that contains the Clifford group and is finite modulo phases, the entries of a
diagonal element satisfy the square condition of a quadratic phase. -/
theorem sq_eq_of_finiteModPhases {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) (hG : FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)))
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G) {d : (ι → F2) → ℂ}
    (hd : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d) (x : ι → F2) {j k : ι}
    (hjk : j ≠ k) :
    (d x * d (x + Pi.single j 1 + Pi.single k 1)) ^ 2 =
      (d (x + Pi.single j 1) * d (x + Pi.single k 1)) ^ 2 := by
  have he := injective_vecCons_two hjk
  obtain ⟨H, hCH, hH, V, hV, hVe⟩ := exists_subgroup_diagonal_glue_mem he hCG hG hU hd x
  have h := sq_eq_of_finiteModPhases_two hCH hH hV hVe
    (fun y i => pow_four_eq_of_finiteModPhases hCH hH hV hVe y i) (x ∘ ![j, k])
  simpa only [glue_add_single he, glue_comp_self he, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] using h

/-- In a group that contains the Clifford group and is finite modulo phases, the entries of a
diagonal element satisfy the cube condition of a quadratic phase. -/
theorem prod_eq_of_finiteModPhases {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) (hG : FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)))
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G) {d : (ι → F2) → ℂ}
    (hd : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d) (x : ι → F2) {j k l : ι}
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    d x * d (x + Pi.single j 1 + Pi.single k 1) * d (x + Pi.single j 1 + Pi.single l 1) *
        d (x + Pi.single k 1 + Pi.single l 1) =
      d (x + Pi.single j 1) * d (x + Pi.single k 1) * d (x + Pi.single l 1) *
        d (x + Pi.single j 1 + Pi.single k 1 + Pi.single l 1) := by
  have he := injective_vecCons_three hjk hjl hkl
  obtain ⟨H, hCH, hH, V, hV, hVe⟩ := exists_subgroup_diagonal_glue_mem he hCG hG hU hd x
  have h := prod_eq_of_finiteModPhases_three hCH hH hV hVe
    (fun y i => pow_four_eq_of_finiteModPhases hCH hH hV hVe y i)
    (fun y i i' hii' => sq_eq_of_finiteModPhases hCH hH hV hVe y hii') (x ∘ ![j, k, l])
  simpa only [glue_add_single he, glue_comp_self he, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h

/-- **The Clifford group is maximal among diagonal extensions.** In a group that contains the
Clifford group and is finite modulo phases, every diagonal element is a Clifford unitary: the
diagonal case of the maximality of the Clifford group (`UniversalityInfinite.CliffordMaximal`),
on any number of qubits. -/
theorem diagonal_mem_clifford_of_finiteModPhases
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} (hCG : Clifford ι ≤ G)
    (hG : FiniteModPhases (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)))
    {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G) {d : (ι → F2) → ℂ}
    (hd : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d) : U ∈ Clifford ι :=
  mem_clifford_of_isQuadraticPhase hd
    ⟨fun x j => pow_four_eq_of_finiteModPhases hCG hG hU hd x j,
      fun x _ _ hjk => sq_eq_of_finiteModPhases hCG hG hU hd x hjk,
      fun x _ _ _ hjk hjl hkl => prod_eq_of_finiteModPhases hCG hG hU hd x hjk hjl hkl⟩

/-- **Gottesman, Theorem 6.9, for a diagonal extra gate.** On any number of qubits, a subgroup
of `U(2^n)` that contains the Clifford group and a diagonal unitary outside the Clifford group
is dense in `U(2^n)`. -/
theorem dense_of_clifford_le_of_diagonal {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)}
    (hCG : Clifford ι ≤ G) {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ G)
    {d : (ι → F2) → ℂ} (hd : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d)
    (hUC : U ∉ Clifford ι) : Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_clifford_le_of_not_finiteModPhases hCG fun hG =>
    hUC (diagonal_mem_clifford_of_finiteModPhases hCG hG hU hd)

/-- **Clifford gates and any diagonal gate outside the Clifford group are universal**: the
group they generate is dense in `U(2^n)`. -/
theorem dense_closure_clifford_sup_zpowers_of_diagonal {U : Matrix.unitaryGroup (ι → F2) ℂ}
    {d : (ι → F2) → ℂ} (hd : (U : Matrix (ι → F2) (ι → F2) ℂ) = Matrix.diagonal d)
    (hUC : U ∉ Clifford ι) :
    Dense ((Clifford ι ⊔ Subgroup.zpowers U : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)) :
      Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_of_clifford_le_of_diagonal le_sup_left
    (le_sup_right (a := Clifford ι) (Subgroup.mem_zpowers U)) hd hUC

end CliffordDense
