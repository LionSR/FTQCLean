/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SteaneTransversalClifford
import FTQCLean.Codes.Quantum.TransversalCliffords
import FTQCLean.Quantum.Channel.Twirling
import FTQCLean.Clifford.Hierarchy

/-!
# Multi-block transversal gates of the 7-qubit code

Gottesman, Section 11.3 (p. 185), shows that `U^⊗7` is a valid gadget on `m` blocks of the
7-qubit code for every `m`-qubit Clifford `U` (it performs the logical `U*`), and states: "This is
the full list of transversal gate gadgets for the 7-qubit code. To get a gate outside the Clifford
group, we will need another construction." This file proves the converse for any number `m` of
blocks (the blocks are indexed by an arbitrary finite type `β`; `β = Unit` is one block):

* a product `⨂ⱼ Wⱼ` of **arbitrary** `m`-qubit unitaries `W₀, …, W₆`, `Wⱼ` acting on the `j`-th
  qubits of the `m` blocks, maps the code space of the `m` blocks onto itself only if every `Wⱼ`
  is an `m`-qubit Clifford unitary (`mem_clifford_of_map_codeSpace`);
* more precisely, it does so **iff** `W₀` is Clifford and `Wⱼ = cⱼ Qⱼ W₀` for phases `cⱼ` and
  Pauli operators `Qⱼ` with `⨂ⱼ Qⱼ` a logical Pauli operator of the `m` blocks
  (`map_codeSpace_colKron_iff`): the transversal gates of `m` blocks are exactly `N · W₀^⊗7`;
* such a gate acts on the encoded qubits as the Clifford unitary `N̄ · W₀*`
  (`exists_logical_clifford`, `autLogical_colwise`);
* `W^⊗7` is a gadget of `m` blocks iff `W` is an `m`-qubit Clifford (`map_codeSpace_tensorPow_iff`),
  and then it performs `W*` (`exists_tensorPow_mul_encoderMatrix`);
* consequently `T` (on any qubit of any column) and `CCZ` (three blocks) are never transversal,
  while `CNOT^⊗7` on two blocks is, and performs the logical CNOT.

At the level of the Pauli group, `mapAut_colwise_iff` characterizes the column-wise Clifford
operations preserving the stabilizer of `m` blocks, and `mapAut_sitewise_iff` is the single-block
statement in the register `Fin 7` (the analogue of `Code422.mapAut_sitewise_iff`).

## The argument

Let `a` be a row of the Hamming check matrix (support `A`, `|A| = 4`) and `σ` an `m`-qubit
Pauli operator. Then `σ^{⊗a}` (`σ` on the columns of `A`) is a stabilizer element of the `m`
blocks, so `V = (⨂ Wⱼ) σ^{⊗a} (⨂ Wⱼ)†` fixes the code space: `tr (V Π) = tr Π = 2^m`. Expanding
`Π = 2^{-6m} ∑_{s ∈ S^{⊗m}} s`, a stabilizer element contributes only if it is trivial off `A`, and
those are exactly the `τ^{⊗a}` for the `4^m` Hermitian `m`-qubit Pauli operators `τ`. Writing
`ρⱼ = Wⱼ σ Wⱼ†` and `cⱼ(τ) = 2^{-m} tr (τ ρⱼ)` for its Pauli coefficients, this gives
`∑_τ ∏_{j ∈ A} cⱼ(τ) = 1` (`sum_prod_coeff_eq_one`). Each `ρⱼ` is unitary, so by Parseval
`∑_τ |cⱼ(τ)|² = 1`. The inequality of arithmetic and geometric means and
`∑_τ |cⱼ(τ)|⁴ ≤ (∑_τ |cⱼ(τ)|²)²` then force each `cⱼ` to have a single nonzero coefficient
(`normSq_mul_normSq_eq_zero`): `ρⱼ = μ τ` with `|μ| = 1`, and `μ = ±1` for Hermitian `σ`. So
`Wⱼ` conjugates Pauli matrices to Pauli matrices. Every column lies in the support of some row.

Unlike the single-block argument of `Codes/Quantum/SteaneTransversalClifford.lean` (Bloch
vectors of `2 × 2` traceless involutions), this uses the Pauli expansion of `m`-qubit operators
(`Pauli.hermBasis`), and needs no tracelessness. The finer statement (`Wⱼ = cⱼ Qⱼ W₀`) follows
because a stabilizer element `Q^{⊗a}` must be mapped to a stabilizer element: the `[7, 3, 4]`
words supported in a row are `0` and the row, so the images `uⱼ(Q)` agree (as symplectic
vectors) on each row, and any two rows overlap.

## Model and restrictions

The register of `m` blocks is `β × Fin 7` (block `b`, qubit `j`), with the stabilizer
`Steane713.code.blockPower β`, and the transversal unitary is `Matrix.colKron (Equiv.refl _) W`.
The gates are unitary; non-unitary gadgets (with ancillas or measurements) are not covered. Only
gates acting column by column on blocks of the same code are considered.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 11.3, pp. 184–185, eqs. (11.18)–(11.26).

## Main statements

* `SteaneMultiBlock.mem_clifford_of_map_codeSpace`: each column of a code-preserving product is
  an `m`-qubit Clifford unitary.
* `SteaneMultiBlock.map_codeSpace_colKron_iff`: the full list `N · W₀^⊗7` (up to phases).
* `SteaneMultiBlock.exists_logical_clifford`: the logical gate is `N̄ · W₀*`.
* `SteaneMultiBlock.map_codeSpace_tensorPow_iff`: `W^⊗7` preserves the code iff `W` is Clifford.
* `SteaneMultiBlock.mapAut_colwise_iff`, `SteaneMultiBlock.mapAut_sitewise_iff`: the Pauli-group
  forms, for `m` blocks and for one block.
* `SteaneMultiBlock.map_codeSpace_colKron_ne_of_tGate`, `map_codeSpace_colKron_ne_of_ccz`,
  `map_codeSpace_cnot_tensorPow`, `autLogical_transversalPow_cnot`: examples.
-/

open Matrix Finset Pauli

namespace SteaneMultiBlock

/-! ### Column products of matrices -/

section Columns

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α] [DecidableEq β]
  (e : α ≃ β × ι)

/-- The trace of a column-wise tensor product is the product of the traces. -/
theorem trace_colKron (A : ι → Matrix (β → F2) (β → F2) ℂ) :
    (colKron e A).trace = ∏ i, (A i).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, colKron_apply]
  rw [Finset.prod_univ_sum (fun _ => Finset.univ), Fintype.piFinset_univ]
  exact Fintype.sum_equiv (colConfigEquiv e) _ _ fun _ => rfl

/-- A column-wise tensor product of unitaries is unitary. -/
theorem colKron_mem_unitaryGroup {W : ι → Matrix (β → F2) (β → F2) ℂ}
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (β → F2) ℂ) :
    colKron e W ∈ Matrix.unitaryGroup (α → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, conjTranspose_colKron,
    colKron_mul]
  have h : (fun i => (W i)ᴴ * W i) = 1 := by
    funext i
    exact Unitary.star_mul_self_of_mem (hW i)
  rw [h, colKron_one]

/-- Conjugating a column-wise tensor product by another one, column by column. -/
theorem colKron_conj (W A : ι → Matrix (β → F2) (β → F2) ℂ) :
    colKron e W * colKron e A * (colKron e W)ᴴ = colKron e fun i => W i * A i * (W i)ᴴ := by
  rw [conjTranspose_colKron, colKron_mul, colKron_mul]

/-- The matrix of the repeated operator `Q^{⊗c}`. -/
theorem toMatrix_colRep (c : ι → F2) (Q : Pauli β) :
    toMatrix (colRep e c Q) = colKron e fun i => toMatrix (if c i = 0 then 1 else Q) := by
  rw [colRep_apply, toMatrix_colProd]

/-- The expectation of a Pauli operator in a column-wise tensor product factorizes over the
columns. -/
theorem trace_colKron_mul_toMatrix (R : ι → Matrix (β → F2) (β → F2) ℂ)
    (P : Pauli α) :
    (colKron e R * toMatrix P).trace =
      Complex.I ^ P.phase.val * ∏ i, (R i * toMatrix (colSlice e P i)).trace := by
  conv_lhs => rw [eq_scalar_mul_colProd_colSlice e P]
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, toMatrix_colProd,
    Matrix.mul_smul, colKron_mul, Matrix.trace_smul, trace_colKron, smul_eq_mul]

/-- **Column-wise Clifford unitaries.** If each `W i` intertwines the Pauli matrices with the
Clifford operation `u i`, then `⨂ᵢ W i` intertwines them with `⨂ᵢ u i`. -/
theorem colKron_mul_toMatrix_colwise {W : ι → Matrix (β → F2) (β → F2) ℂ}
    {u : ι → PauliAut β} (hW : ∀ i (Q : Pauli β), W i * toMatrix Q = toMatrix (u i Q) * W i)
    (P : Pauli α) :
    colKron e W * toMatrix P = toMatrix (PauliAut.colwise e u P) * colKron e W := by
  conv_lhs => rw [eq_scalar_mul_colProd_colSlice e P]
  conv_rhs => rw [eq_scalar_mul_colProd_colSlice e P]
  rw [PauliAut.colwise_scalar_mul_colProd]
  simp only [map_mul, toMatrix_scalar, toMatrix_colProd, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, colKron_mul]
  congr 2
  funext i
  exact hW i _

omit [DecidableEq α] [DecidableEq β] in
/-- The column-wise action on a repeated operator. -/
theorem colwise_colRep (u : ι → PauliAut β) (c : ι → F2) (Q : Pauli β) :
    PauliAut.colwise e u (colRep e c Q) = colProd e fun j => if c j = 0 then 1 else u j Q := by
  rw [colRep_apply, PauliAut.colwise_colProd]
  congr 1
  funext j
  split_ifs <;> simp

/-- A column-wise tensor product of Clifford unitaries is a Clifford unitary, acting on the
Pauli group column by column. -/
theorem exists_colKron_mem_clifford {W : ι → Matrix (β → F2) (β → F2) ℂ}
    (hW : ∀ i, W i ∈ Matrix.unitaryGroup (β → F2) ℂ)
    (hC : ∀ i, (⟨W i, hW i⟩ : Matrix.unitaryGroup (β → F2) ℂ) ∈ Clifford β) :
    ∃ hC' : (⟨colKron e W, colKron_mem_unitaryGroup e hW⟩ : Matrix.unitaryGroup (α → F2) ℂ) ∈
        Clifford α,
      Clifford.conjAut ⟨_, hC'⟩ =
        PauliAut.colwise e fun i => Clifford.conjAut ⟨⟨W i, hW i⟩, hC i⟩ :=
  Clifford.exists_conjAut_eq_of_forall_mul_eq _ _
    (colKron_mul_toMatrix_colwise e fun i Q => Clifford.mul_toMatrix ⟨⟨W i, hW i⟩, hC i⟩ Q)

end Columns

/-! ### The concentration lemma -/

/-- **Four unit vectors whose coordinate products add up to `1` are concentrated.** If
`a j : V → ℂ` are unit vectors (`∑_v |a j v|² = 1`) for the four indices `j ∈ A` and
`∑_v ∏_{j ∈ A} a j v = 1`, then each `a j` has at most one nonzero coordinate. The proof is the
inequality of arithmetic and geometric means, `∏_j |a j v| ≤ ¼ ∑_j |a j v|⁴`, together with
`∑_v |a j v|⁴ ≤ (∑_v |a j v|²)² = 1`, with equality only for concentrated vectors. -/
theorem normSq_mul_normSq_eq_zero {V ι : Type*} [Fintype V] {A : Finset ι} (hA : #A = 4)
    (a : ι → V → ℂ) (hn : ∀ j ∈ A, ∑ v, Complex.normSq (a j v) = 1)
    (hs : ∑ v, ∏ j ∈ A, a j v = 1) :
    ∀ j ∈ A, ∀ v w, v ≠ w → Complex.normSq (a j v) * Complex.normSq (a j w) = 0 := by
  classical
  set p : ι → V → ℝ := fun j v => Complex.normSq (a j v) with hpdef
  have hp0 : ∀ j v, 0 ≤ p j v := fun j v => Complex.normSq_nonneg _
  -- the defect `D j = ∑_{v ≠ w} p_v p_w ≥ 0` satisfies `∑_v p_v² = 1 - D j`
  set D : ι → ℝ := fun j => ∑ v, ∑ w, if v = w then 0 else p j v * p j w with hDdef
  have hD0 : ∀ j, 0 ≤ D j := fun j => sum_nonneg fun v _ => sum_nonneg fun w _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hp0 j v) (hp0 j w)
  have hsq : ∀ j ∈ A, ∑ v, p j v ^ 2 = 1 - D j := by
    intro j hj
    have h1 : (∑ v, p j v) ^ 2 = ∑ v, ∑ w, p j v * p j w := by rw [sq, sum_mul_sum]
    have h2 : ∀ v, ∑ w, p j v * p j w =
        p j v ^ 2 + ∑ w, (if v = w then 0 else p j v * p j w) := by
      intro v
      have : ∀ w, p j v * p j w =
          (if v = w then p j v * p j w else 0) + (if v = w then 0 else p j v * p j w) := by
        intro w
        split_ifs <;> simp
      rw [sum_congr rfl fun w _ => this w, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _),
        sq]
    rw [sum_congr rfl fun v _ => h2 v, sum_add_distrib] at h1
    have h3 : (∑ v, p j v) = 1 := hn j hj
    rw [h3] at h1
    simp only [hDdef]
    linarith
  -- the norm of the sum is `1`
  have hnorm : (1 : ℝ) ≤ ∑ v, ∏ j ∈ A, ‖a j v‖ := by
    have h := norm_sum_le (univ : Finset V) fun v => ∏ j ∈ A, a j v
    rw [hs, norm_one] at h
    simpa only [norm_prod] using h
  have hfour : ∀ j v, ‖a j v‖ ^ 4 = p j v ^ 2 := by
    intro j v
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.sq_norm]
  obtain ⟨j₁, B, hj₁, rfl, hB⟩ := card_eq_succ.1 hA
  obtain ⟨j₂, j₃, j₄, h23, h24, h34, rfl⟩ := card_eq_three.1 hB
  simp only [mem_insert, mem_singleton, not_or] at hj₁
  obtain ⟨h12, h13, h14⟩ := hj₁
  have hprod : ∀ f : ι → ℝ, ∏ j ∈ (insert j₁ {j₂, j₃, j₄} : Finset ι), f j =
      f j₁ * f j₂ * f j₃ * f j₄ := by
    intro f
    rw [prod_insert (by simp [h12, h13, h14]), prod_insert (by simp [h23, h24]),
      prod_pair h34]
    ring
  simp only [hprod] at hnorm
  have hamgm : ∑ v, ‖a j₁ v‖ * ‖a j₂ v‖ * ‖a j₃ v‖ * ‖a j₄ v‖ ≤
      ∑ v, (p j₁ v ^ 2 + p j₂ v ^ 2 + p j₃ v ^ 2 + p j₄ v ^ 2) / 4 := by
    refine sum_le_sum fun v _ => ?_
    have := SteaneTransversal.amgm_four_le ‖a j₁ v‖ ‖a j₂ v‖ ‖a j₃ v‖ ‖a j₄ v‖
    rwa [hfour, hfour, hfour, hfour] at this
  rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, hsq j₁ (by simp),
    hsq j₂ (by simp), hsq j₃ (by simp), hsq j₄ (by simp)] at hamgm
  have hz : ∀ j ∈ (insert j₁ {j₂, j₃, j₄} : Finset ι), D j = 0 := by
    have := hD0 j₁; have := hD0 j₂; have := hD0 j₃; have := hD0 j₄
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> linarith
  intro j hj v w hvw
  have h0 := hz j hj
  simp only [hDdef] at h0
  have hv := (sum_eq_zero_iff_of_nonneg fun v _ => sum_nonneg fun w _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hp0 j v) (hp0 j w)).1 h0 v (mem_univ v)
  have hw := (sum_eq_zero_iff_of_nonneg fun w _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hp0 j v) (hp0 j w)).1 hv w (mem_univ w)
  rwa [ite_eq_right hvw] at hw

/-! ### The stabilizer of `m` blocks of the 7-qubit code, near a row -/

section Steane

open Hamming743 SteaneTransversal

variable {β : Type} [Fintype β]

/-- The repeated operator `Q^{⊗a}` on a row `a` of the check matrix (weight `4`) is a
stabilizer element of `m` blocks, for every `m`-qubit Pauli operator `Q`. -/
theorem colRep_row_mem (i : Fin 3) (Q : Pauli β) :
    colRep (Equiv.refl (β × Fin 7)) (row i) Q ∈ Steane713.code.blockPower β :=
  CSSCode.colRep_mem_blockPower Steane713.css (row_mem_dual i) (row_mem_dual i)
    (Steane713.isDoublyEven _ (row_mem_dual i)) Q

/-- A word of the `[7, 3, 4]` code supported in the support of a row is a multiple of the row. -/
theorem eq_row_mul_of_mem_dual {i : Fin 3} {x : Fin 7 → F2} (hx : x ∈ code.dual)
    (hsupp : ∀ j, row i j = 0 → x j = 0) {j₀ : Fin 7} (hj₀ : row i j₀ = 1) (j : Fin 7) :
    x j = row i j * x j₀ := by
  rcases eq_zero_or_eq_row hx hsupp with rfl | rfl
  · simp
  · rw [hj₀, mul_one]

/-- **The stabilizer elements of `m` blocks that are trivial off a row** are the repeated
operators `(herm v)^{⊗a}`. -/
theorem exists_eq_colRep_herm {i : Fin 3} {P : Pauli (β × Fin 7)}
    (hP : P ∈ Steane713.code.blockPower β)
    (hoff : ∀ j, row i j = 0 → (colSlice (Equiv.refl (β × Fin 7)) P j).toSymp = 0) :
    ∃ v : Symp β F2, P = colRep (Equiv.refl (β × Fin 7)) (row i) (herm v) := by
  obtain ⟨j₀, hj₀⟩ := exists_row_eq_one' i
  obtain ⟨hx, hz, hph⟩ := (CSSCode.mem_blockPower_iff Steane713.css).1 hP
  have hoffx : ∀ b j, row i j = 0 → P.x (b, j) = 0 := fun b j hj =>
    congrFun (congrArg Symp.x (hoff j hj)) b
  have hoffz : ∀ b j, row i j = 0 → P.z (b, j) = 0 := fun b j hj =>
    congrFun (congrArg Symp.z (hoff j hj)) b
  refine ⟨Symp.mk (fun b => P.x (b, j₀)) (fun b => P.z (b, j₀)), ?_⟩
  ext1
  · funext ⟨b, j⟩
    rw [colRep_x]
    exact eq_row_mul_of_mem_dual (hx b) (fun j hj => hoffx b j hj) hj₀ j
  · funext ⟨b, j⟩
    rw [colRep_z]
    exact eq_row_mul_of_mem_dual (hz b) (fun j hj => hoffz b j hj) hj₀ j
  · rw [colRep_phase, hph,
      (ZMod.natCast_eq_zero_iff _ 4).2 (Steane713.isDoublyEven _ (row_mem_dual i)), zero_mul]

theorem colRep_row_herm_injective (i : Fin 3) :
    Function.Injective fun v : Symp β F2 => colRep (Equiv.refl (β × Fin 7)) (row i) (herm v) := by
  obtain ⟨j₀, hj₀⟩ := exists_row_eq_one' i
  intro v w h
  apply Symp.ext_xz <;> funext b
  · have := congrFun (congrArg GenPauli.x h) (b, j₀)
    simpa [hj₀] using this
  · have := congrFun (congrArg GenPauli.z h) (b, j₀)
    simpa [hj₀] using this

theorem prod_row_ite (i : Fin 3) (c : ℂ) (g : Fin 7 → ℂ) :
    ∏ j, (if row i j = 0 then c else g j) = c ^ 3 * ∏ j ∈ {j | row i j = 1}, g j := by
  have h1 : #({j | row i j = 0} : Finset (Fin 7)) = 3 := by
    revert i
    decide
  rw [prod_ite, prod_const, h1]
  congr 1
  refine prod_congr (filter_congr fun j _ => ?_) fun _ _ => rfl
  rcases F2.eq_zero_or_eq_one (row i j) with h | h <;> simp [h]

local notation "E" => Equiv.refl (_ × Fin 7)

variable [DecidableEq β] {W : Fin 7 → Matrix (β → F2) (β → F2) ℂ}

/-- **The key trace identity for `m` blocks.** If `⨂ⱼ Wⱼ` (with `Wⱼ` acting on the `j`-th
qubits of the `m` blocks) maps the code space of `m` blocks of the 7-qubit code onto itself,
then for every row `a` of the check matrix (support `A`, of size `4`) and every `m`-qubit Pauli
operator `σ`, the Pauli coefficients `cⱼ(v) = 2^{-m} tr (herm v · Wⱼ σ Wⱼ†)` satisfy
`∑_v ∏_{j ∈ A} cⱼ(v) = 1`. -/
theorem sum_prod_coeff_eq_one (hW : ∀ j, (W j)ᴴ * W j = 1)
    (hmap : (Steane713.code.blockPower β).codeSpace.map
        (colKron (Equiv.refl (β × Fin 7)) W).mulVecLin = (Steane713.code.blockPower β).codeSpace)
    (i : Fin 3) (σ : Pauli β) :
    ∑ v, ∏ j ∈ {j | row i j = 1}, (Pauli.hermBasis β).coeff (W j * toMatrix σ * (W j)ᴴ) v =
      1 := by
  set S := Steane713.code.blockPower β
  set F := Pauli.hermBasis β
  set d : ℂ := (Fintype.card (β → F2) : ℂ) with hd
  have hd0 : d ≠ 0 := HermitianErrorBasis.cardC_ne_zero _
  have hd2 : d = 2 ^ Fintype.card β := by
    rw [hd, Fintype.card_fun, ZMod.card]
    push_cast
    rfl
  set R : Fin 7 → Matrix (β → F2) (β → F2) ℂ :=
    fun j => W j * toMatrix (if row i j = 0 then 1 else σ) * (W j)ᴴ with hRdef
  have hW' : ∀ j, W j * (W j)ᴴ = 1 := fun j => mul_eq_one_comm.1 (hW j)
  have hU : (colKron E W)ᴴ * colKron E W = 1 := by
    rw [conjTranspose_colKron, colKron_mul]
    simp only [hW]
    exact colKron_one E
  have hV : colKron E W * toMatrix (colRep E (row i) σ) * (colKron E W)ᴴ = colKron E R := by
    rw [toMatrix_colRep, colKron_conj]
  have hfix := conj_mul_projMatrix hU hmap (colRep_row_mem i σ)
  rw [hV] at hfix
  have htr : (colKron E R * S.codeSpace.projMatrix).trace = d := by
    rw [hfix, Submodule.trace_projMatrix, StabCode.finrank_codeSpace,
      StabCode.numLogical_blockPower, Steane713.numLogical_code, mul_one, hd2]
    push_cast
    rfl
  rw [trace_mul_projMatrix, StabCode.card_eq, StabCode.rank_blockPower, Steane713.rank_code]
    at htr
  -- only the repeated operators `(herm v)^{⊗a}` contribute
  set T := (univ : Finset (Symp β F2)).image fun v => colRep E (row i) (herm v)
  have hT : T ⊆ stabFinset S := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := mem_image.1 hP
    exact mem_stabFinset.2 (colRep_row_mem i _)
  have hzero : ∀ P ∈ stabFinset S, P ∉ T → (colKron E R * toMatrix P).trace = 0 := by
    intro P hP hPT
    by_contra hne
    rw [trace_colKron_mul_toMatrix] at hne
    have hfac := fun j => prod_ne_zero_iff.1 (right_ne_zero_of_mul hne) j (mem_univ j)
    obtain ⟨v, rfl⟩ := exists_eq_colRep_herm (i := i) (mem_stabFinset.1 hP) fun j hj => by
      have h1 := hfac j
      simp only [hRdef, hj, ↓reduceIte, map_one, Matrix.mul_one, hW', Matrix.one_mul,
        trace_toMatrix] at h1
      by_contra h2
      exact h1 (ite_eq_right_iff.2 fun h => absurd h h2)
    exact hPT (mem_image_of_mem _ (mem_univ v))
  rw [← sum_subset hT hzero, sum_image fun v _ w _ h => colRep_row_herm_injective i h] at htr
  -- the contribution of `(herm v)^{⊗a}`
  have hterm : ∀ v, (colKron E R * toMatrix (colRep E (row i) (herm v))).trace =
      d ^ 3 * (d ^ 4 * ∏ j ∈ {j | row i j = 1}, F.coeff (W j * toMatrix σ * (W j)ᴴ) v) := by
    intro v
    rw [toMatrix_colRep, colKron_mul, trace_colKron]
    have hfac : ∀ j, (R j * toMatrix (if row i j = 0 then 1 else herm v)).trace =
        if row i j = 0 then d else d * F.coeff (W j * toMatrix σ * (W j)ᴴ) v := by
      intro j
      by_cases hj : row i j = 0
      · simp only [hRdef, hj, ↓reduceIte, map_one, Matrix.mul_one, hW', Matrix.trace_one, hd]
      · simp only [hRdef, hj, ↓reduceIte]
        rw [HermitianErrorBasis.coeff, Pauli.hermBasis_op, mul_inv_cancel_left₀ hd0,
          Matrix.trace_mul_comm]
    rw [prod_congr rfl fun j _ => hfac j, prod_row_ite, prod_mul_distrib, prod_const,
      card_row_eq_one]
  simp only [hterm] at htr
  rw [← mul_sum, ← mul_sum] at htr
  have h6 : ((2 ^ (Fintype.card β * 6) : ℕ) : ℂ) = d ^ 6 := by
    rw [hd2]
    push_cast
    ring
  rw [h6] at htr
  have key : d * ∑ v, ∏ j ∈ {j | row i j = 1}, F.coeff (W j * toMatrix σ * (W j)ᴴ) v = d * 1 := by
    rw [mul_one]
    calc d * _ = (d ^ 6)⁻¹ * (d ^ 3 * (d ^ 4 * _)) := by field_simp
      _ = d := htr
  exact mul_left_cancel₀ hd0 key

/-- **Each column unitary of a code-preserving product conjugates Hermitian Pauli matrices to
Pauli matrices.** If `⨂ⱼ Wⱼ` maps the code space of `m` blocks of the 7-qubit code onto
itself, then `Wⱼ σ Wⱼ†` is `±` a Hermitian Pauli matrix for every Hermitian `m`-qubit Pauli
matrix `σ`. -/
theorem exists_conj_herm_eq (hW : ∀ j, (W j)ᴴ * W j = 1)
    (hmap : (Steane713.code.blockPower β).codeSpace.map (colKron E W).mulVecLin =
      (Steane713.code.blockPower β).codeSpace)
    (j : Fin 7) (u : Symp β F2) :
    ∃ Q : Pauli β, W j * toMatrix (herm u) * (W j)ᴴ = toMatrix Q := by
  obtain ⟨i, hi⟩ := exists_row_eq_one j
  set F := Pauli.hermBasis β
  set ρ : Fin 7 → Matrix (β → F2) (β → F2) ℂ := fun k => W k * toMatrix (herm u) * (W k)ᴴ
    with hρdef
  have hW' : ∀ k, W k * (W k)ᴴ = 1 := fun k => mul_eq_one_comm.1 (hW k)
  have hH : (toMatrix (herm u))ᴴ = toMatrix (herm u) := (isHermitian_toMatrix_herm u).eq
  have hH2 : toMatrix (herm u) * toMatrix (herm u) = 1 :=
    toMatrix_mul_self_of_isHermitian (isHermitian_herm u)
  have hsq : ∀ k, ρ k * ρ k = 1 := fun k => by
    calc ρ k * ρ k = W k * (toMatrix (herm u) * ((W k)ᴴ * W k) * toMatrix (herm u)) * (W k)ᴴ :=
          by simp only [hρdef, Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, hH2, Matrix.mul_one, hW']
  have hunit : ∀ k, (ρ k)ᴴ * ρ k = 1 := fun k => by
    have : (ρ k)ᴴ = ρ k := by
      simp only [hρdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH,
        Matrix.mul_assoc]
    rw [this, hsq]
  have hpars : ∀ k, ∑ v, Complex.normSq (F.coeff (ρ k) v) = 1 := fun k => by
    have h := F.sum_normSq_coeff (ρ k)
    rw [hunit, Matrix.trace_one, inv_mul_cancel₀ (HermitianErrorBasis.cardC_ne_zero _)] at h
    exact_mod_cast h
  have hs := sum_prod_coeff_eq_one hW hmap i (herm u)
  have hconc := normSq_mul_normSq_eq_zero (card_row_eq_one i) (fun k v => F.coeff (ρ k) v)
    (fun k _ => hpars k) hs j (by simp [hi])
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, Complex.normSq (F.coeff (ρ j) v₀) ≠ 0 := by
    by_contra h
    push Not at h
    have := hpars j
    simp [h] at this
  have hzero : ∀ w, w ≠ v₀ → F.coeff (ρ j) w = 0 := fun w hw =>
    Complex.normSq_eq_zero.1 ((mul_eq_zero.1 (hconc v₀ w (Ne.symm hw))).resolve_left hv₀)
  have hρ : ρ j = F.coeff (ρ j) v₀ • toMatrix (herm v₀) := by
    conv_lhs => rw [F.eq_sum_coeff (ρ j)]
    rw [sum_eq_single v₀ (fun w _ hw => by rw [hzero w hw, zero_smul]) (by simp)]
    rfl
  set μ := F.coeff (ρ j) v₀
  have hμ : μ * μ = 1 := by
    have h := hsq j
    rw [hρ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, toMatrix_mul_self_of_isHermitian
      (isHermitian_herm v₀)] at h
    have := congrFun (congrFun h 0) 0
    simpa using this
  rcases mul_self_eq_one_iff.1 hμ with h | h
  · exact ⟨herm v₀, by change ρ j = _; rw [hρ, h, one_smul]⟩
  · exact ⟨-herm v₀, by change ρ j = _; rw [hρ, h, toMatrix_neg, neg_one_smul]⟩

omit [DecidableEq β] in
/-- Every Pauli operator is a phase times the Hermitian operator above its vector. -/
theorem eq_scalar_mul_herm (P : Pauli β) :
    P = scalar (P.phase - (Pauli.numY P.toSymp : ZMod 4)) * herm P.toSymp := by
  rw [GenPauli.scalar_mul_eq]
  exact GenPauli.ext rfl rfl (by simp)

/-- **Every column unitary of a code-preserving product is an `m`-qubit Clifford unitary**
(Gottesman, Section 11.3, p. 185, for `m` blocks). If `W₀, …, W₆` are `m`-qubit unitaries and
`⨂ⱼ Wⱼ`, with `Wⱼ` acting on the `j`-th qubits of the `m` blocks, maps the code space of `m`
blocks of the 7-qubit code onto itself, then each `Wⱼ` lies in the `m`-qubit Clifford group. -/
theorem mem_clifford_of_map_codeSpace (hW : ∀ j, W j ∈ Matrix.unitaryGroup (β → F2) ℂ)
    (hmap : (Steane713.code.blockPower β).codeSpace.map (colKron E W).mulVecLin =
      (Steane713.code.blockPower β).codeSpace)
    (j : Fin 7) : (⟨W j, hW j⟩ : Matrix.unitaryGroup (β → F2) ℂ) ∈ Clifford β := by
  rw [Clifford.mem_iff]
  intro P
  obtain ⟨Q, hQ⟩ := exists_conj_herm_eq (fun k => Unitary.star_mul_self_of_mem (hW k)) hmap j
    P.toSymp
  refine ⟨scalar (P.phase - (Pauli.numY P.toSymp : ZMod 4)) * Q, ?_⟩
  change W j * toMatrix P * (W j)ᴴ = _
  conv_lhs => rw [eq_scalar_mul_herm P]
  rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, hQ, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-! ### Column-wise Clifford operations preserving the stabilizer of `m` blocks -/

omit [DecidableEq β] in
/-- `⨂ⱼ (qⱼ · φ) = (⨂ⱼ qⱼ) · φ^⊗7`. -/
theorem colwise_inner_mul (q : Fin 7 → Pauli β) (φ : PauliAut β) :
    PauliAut.colwise E (fun j => PauliAut.inner (q j) * φ) =
      PauliAut.inner (colProd E q) * PauliAut.transversalPow E φ := by
  rw [show (fun j => PauliAut.inner (q j) * φ) =
      (fun j => PauliAut.inner (q j)) * fun _ => φ from rfl, PauliAut.colwise_mul,
    PauliAut.colwise_inner]
  rfl

omit [DecidableEq β] in
/-- A logical Pauli operator times a transversal Clifford operation `φ^⊗7` preserves the
stabilizer of `m` blocks. -/
theorem mapAut_colwise_inner_mul {q : Fin 7 → Pauli β}
    (hN : colProd E q ∈ (Steane713.code.blockPower β).normalizer) (φ : PauliAut β) :
    (Steane713.code.blockPower β).mapAut
        (PauliAut.colwise E fun j => PauliAut.inner (q j) * φ) =
      Steane713.code.blockPower β := by
  rw [colwise_inner_mul]
  exact StabCode.mapAut_mul_of_eq (StabCode.mapAut_inner_eq_iff.2 hN)
    (Steane713.mapAut_transversalPow_blockPower β φ)

omit [DecidableEq β] in
/-- Every two rows of the check matrix of the Hamming code overlap. -/
theorem exists_row_inter (i i' : Fin 3) : ∃ l, row i l = 1 ∧ row i' l = 1 := by
  revert i i'
  decide

omit [Fintype β] [DecidableEq β] in
/-- **Column operators that are stabilizer elements on every row agree.** If, for every row `a`
of the check matrix, the operator `fⱼ` placed on the columns `j ∈ supp a` (and `1` elsewhere) has
every block row in the `[7, 3, 4]` code, then all the `fⱼ` have the same symplectic vector. -/
theorem toSymp_eq_of_forall_row {f : Fin 7 → Pauli β}
    (hx : ∀ (i : Fin 3) (b : β),
      (fun j => (if row i j = 0 then (1 : Pauli β) else f j).x b) ∈ code.dual)
    (hz : ∀ (i : Fin 3) (b : β),
      (fun j => (if row i j = 0 then (1 : Pauli β) else f j).z b) ∈ code.dual)
    (j k : Fin 7) : (f j).toSymp = (f k).toSymp := by
  -- on one row, the factors agree
  have hrow : ∀ (i : Fin 3) (j k : Fin 7), row i j = 1 → row i k = 1 →
      (f j).toSymp = (f k).toSymp := by
    intro i j k hj hk
    apply Symp.ext_xz <;> funext b
    · have := eq_row_mul_of_mem_dual (hx i b) (fun l hl => by simp [hl]) hj k
      rw [GenPauli.x_toSymp, GenPauli.x_toSymp]
      simpa [hj, hk] using this.symm
    · have := eq_row_mul_of_mem_dual (hz i b) (fun l hl => by simp [hl]) hj k
      rw [GenPauli.z_toSymp, GenPauli.z_toSymp]
      simpa [hj, hk] using this.symm
  obtain ⟨i, hi⟩ := exists_row_eq_one j
  obtain ⟨i', hi'⟩ := exists_row_eq_one k
  obtain ⟨l, hl, hl'⟩ := exists_row_inter i i'
  exact (hrow i j l hi hl).trans (hrow i' l k hl' hi')

omit [DecidableEq β] in
/-- **A code-preserving column-wise Clifford operation has the same symplectic action on every
column.** -/
theorem toSymp_apply_eq_of_mapAut {u : Fin 7 → PauliAut β}
    (h : (Steane713.code.blockPower β).mapAut (PauliAut.colwise E u) =
      Steane713.code.blockPower β) (Q : Pauli β) (j k : Fin 7) :
    (u j Q).toSymp = (u k Q).toSymp := by
  have hmem : ∀ i : Fin 3, colProd E (fun j => if row i j = 0 then 1 else u j Q) ∈
      Steane713.code.blockPower β := fun i => by
    rw [← colwise_colRep]
    exact (StabCode.apply_mem_iff_of_mapAut_eq h).2 (colRep_row_mem i Q)
  exact toSymp_eq_of_forall_row (f := fun j => u j Q)
    (fun i b => ((CSSCode.mem_blockPower_iff Steane713.css).1 (hmem i)).1 b)
    (fun i b => ((CSSCode.mem_blockPower_iff Steane713.css).1 (hmem i)).2.1 b) j k

omit [DecidableEq β] in
/-- **The transversal Clifford gadgets of `m` blocks of the 7-qubit code** (Gottesman,
Section 11.3, p. 185: "this is the full list of transversal gate gadgets for the 7-qubit code").
A column-wise Clifford operation `⨂ⱼ uⱼ`, with `uⱼ` acting on the `j`-th qubits of the `m`
blocks, preserves the stabilizer of `m` blocks iff it is `N · u₀^⊗7` for a logical Pauli
operator `N = ⨂ⱼ qⱼ` of the `m` blocks: `uⱼ = qⱼ · u₀` for all `j`, with `⨂ⱼ qⱼ` in the
normalizer. -/
theorem mapAut_colwise_iff (u : Fin 7 → PauliAut β) :
    (Steane713.code.blockPower β).mapAut (PauliAut.colwise E u) = Steane713.code.blockPower β ↔
      ∃ q : Fin 7 → Pauli β, colProd E q ∈ (Steane713.code.blockPower β).normalizer ∧
        ∀ j, u j = PauliAut.inner (q j) * u 0 := by
  classical
  have hsplit : ∀ q : Fin 7 → Pauli β, (∀ j, u j = PauliAut.inner (q j) * u 0) →
      PauliAut.colwise E u =
        PauliAut.inner (colProd E q) * PauliAut.transversalPow E (u 0) := by
    intro q hq
    rw [show PauliAut.colwise E u =
        PauliAut.colwise E ((fun j => PauliAut.inner (q j)) * fun _ => u 0) from
        congrArg _ (funext hq), PauliAut.colwise_mul, PauliAut.colwise_inner]
    rfl
  have hT := Steane713.mapAut_transversalPow_blockPower β (u 0)
  constructor
  · intro h
    have hq : ∀ j, ∃ q : Pauli β, u j = PauliAut.inner q * u 0 := fun j =>
      PauliAut.exists_eq_inner_mul_of_toSymp (fun b => toSymp_apply_eq_of_mapAut h _ j 0)
        (fun b => toSymp_apply_eq_of_mapAut h _ j 0)
    choose q hq using hq
    refine ⟨q, StabCode.mapAut_inner_eq_iff.1 ?_, hq⟩
    have : PauliAut.inner (colProd E q) =
        PauliAut.colwise E u * (PauliAut.transversalPow E (u 0))⁻¹ := by
      rw [hsplit q hq, mul_inv_cancel_right]
    rw [this]
    exact StabCode.mapAut_mul_of_eq h (StabCode.mapAut_inv_of_eq hT)
  · rintro ⟨q, hN, hq⟩
    rw [hsplit q hq]
    exact StabCode.mapAut_mul_of_eq (StabCode.mapAut_inner_eq_iff.2 hN) hT

/-- **The logical action of a transversal gadget of `m` blocks** (Gottesman, Section 11.3): the
gadget `N · u₀^⊗7` performs the logical Pauli operator of `N` after the complex conjugate of
`u₀`. -/
theorem autLogical_colwise {u : Fin 7 → PauliAut β} {q : Fin 7 → Pauli β}
    (hN : colProd E q ∈ (Steane713.code.blockPower β).normalizer)
    (hq : ∀ j, u j = PauliAut.inner (q j) * u 0)
    (h : (Steane713.code.blockPower β).mapAut (PauliAut.colwise E u) =
      Steane713.code.blockPower β) :
    (Steane713.blockFrame β).autLogical h =
      PauliAut.inner ((Steane713.blockFrame β).logicalHom ⟨_, hN⟩) *
        PauliAut.complexConj (u 0) := by
  have hT := Steane713.mapAut_transversalPow_blockPower β (u 0)
  have hI := StabCode.mapAut_inner_eq_iff.2 hN
  have heq : PauliAut.colwise E u =
      PauliAut.inner (colProd E q) * PauliAut.transversalPow E (u 0) := by
    rw [show PauliAut.colwise E u =
        PauliAut.colwise E ((fun j => PauliAut.inner (q j)) * fun _ => u 0) from
        congrArg _ (funext hq), PauliAut.colwise_mul, PauliAut.colwise_inner]
    rfl
  rw [(Steane713.blockFrame β).autLogical_congr heq h (StabCode.mapAut_mul_of_eq hI hT),
    (Steane713.blockFrame β).autLogical_mul hI hT, (Steane713.blockFrame β).autLogical_inner hN,
    Steane713.autLogical_transversalPow]

omit [Fintype β] [DecidableEq β] in
/-- **The single-block transversal Clifford gadgets of the 7-qubit code** (Gottesman,
Section 11.3, p. 185: "this is the full list of transversal gate gadgets for the 7-qubit code"):
a tensor product `⨂ⱼ uⱼ` of single-qubit Clifford operations preserves the stabilizer iff it is
`P · V^⊗7` for a logical Pauli operator `P ∈ N(S)` and a single-qubit Clifford operation `V`.
(Compare `Code422.mapAut_sitewise_iff` for the `[[4, 2, 2]]` code.) -/
theorem mapAut_sitewise_iff (u : Fin 7 → PauliAut Unit) :
    Steane713.code.mapAut (PauliAut.sitewise u) = Steane713.code ↔
      ∃ P ∈ Steane713.code.normalizer, ∃ V : PauliAut Unit,
        PauliAut.sitewise u = PauliAut.inner P * PauliAut.transversal1 V := by
  have hT : ∀ V : PauliAut Unit, Steane713.code.mapAut (PauliAut.transversal1 V) =
      Steane713.code := fun V =>
    Steane713.css.mapAut_transversal1 Steane713.isSelfDual Steane713.isDoublyEven V
  constructor
  · intro h
    set e := (Equiv.punitProd (Fin 7)).symm
    have hmem : ∀ (i : Fin 3) (Q : Pauli Unit),
        colProd e (fun j => if row i j = 0 then 1 else u j Q) ∈ Steane713.code := by
      intro i Q
      rw [← colwise_colRep]
      exact (StabCode.apply_mem_iff_of_mapAut_eq h).2
        (CSSCode.colRep_mem_toStabCode Steane713.css (row_mem_dual i) (row_mem_dual i)
          (Steane713.isDoublyEven _ (row_mem_dual i)) Q)
    have hsymp : ∀ (Q : Pauli Unit) (j : Fin 7), (u j Q).toSymp = (u 0 Q).toSymp :=
      fun Q j => toSymp_eq_of_forall_row (f := fun j => u j Q)
        (fun i b => (CSSCode.mem_toStabCode.1 (hmem i Q)).1)
        (fun i b => (CSSCode.mem_toStabCode.1 (hmem i Q)).2.1) j 0
    have hq : ∀ j, ∃ q : Pauli Unit, u j = PauliAut.inner q * u 0 := fun j =>
      PauliAut.exists_eq_inner_mul_of_toSymp (fun _ => hsymp _ j) (fun _ => hsymp _ j)
    choose q hq using hq
    have hu : PauliAut.sitewise u =
        PauliAut.inner (colProd e q) * PauliAut.transversal1 (u 0) := by
      rw [← PauliAut.sitewise_inner, PauliAut.transversal1, PauliAut.transversalPow,
        ← PauliAut.sitewise, ← PauliAut.sitewise_mul]
      congr 1
      funext i
      exact hq i
    refine ⟨_, StabCode.mapAut_inner_eq_iff.1 ?_, u 0, hu⟩
    have : PauliAut.inner (colProd e q) =
        PauliAut.sitewise u * (PauliAut.transversal1 (u 0))⁻¹ := by
      rw [hu, mul_inv_cancel_right]
    rw [this]
    exact StabCode.mapAut_mul_of_eq h (StabCode.mapAut_inv_of_eq (hT _))
  · rintro ⟨P, hP, V, hV⟩
    rw [hV]
    exact StabCode.mapAut_mul_of_eq (StabCode.mapAut_inner_eq_iff.2 hP) (hT V)

/-! ### The unitaries -/

/-- If `⨂ⱼ Wⱼ` preserves the code space of `m` blocks, it is a Clifford unitary acting
column-wise, and this action preserves the stabilizer. -/
theorem exists_colKron_clifford_mapAut (hW : ∀ j, W j ∈ Matrix.unitaryGroup (β → F2) ℂ)
    (hmap : (Steane713.code.blockPower β).codeSpace.map (colKron E W).mulVecLin =
      (Steane713.code.blockPower β).codeSpace) :
    ∃ (hC : ∀ j, (⟨W j, hW j⟩ : Matrix.unitaryGroup (β → F2) ℂ) ∈ Clifford β)
      (hC' : (⟨colKron E W, colKron_mem_unitaryGroup E hW⟩ :
        Matrix.unitaryGroup (β × Fin 7 → F2) ℂ) ∈ Clifford (β × Fin 7)),
      Clifford.conjAut ⟨_, hC'⟩ =
          PauliAut.colwise E (fun j => Clifford.conjAut ⟨⟨W j, hW j⟩, hC j⟩) ∧
        (Steane713.code.blockPower β).mapAut
            (PauliAut.colwise E fun j => Clifford.conjAut ⟨⟨W j, hW j⟩, hC j⟩) =
          Steane713.code.blockPower β := by
  have hC := mem_clifford_of_map_codeSpace hW hmap
  obtain ⟨hC', hconj⟩ := exists_colKron_mem_clifford E hW hC
  refine ⟨hC, hC', hconj, ?_⟩
  rw [← hconj]
  exact (Clifford.map_codeSpace_eq_iff ⟨_, hC'⟩ _).1 hmap

/-- **The transversal gates of `m` blocks of the 7-qubit code** (Gottesman, Section 11.3,
p. 185, for `m` blocks): a product `⨂ⱼ Wⱼ` of arbitrary `m`-qubit unitaries, `Wⱼ` acting on the
`j`-th qubits of the `m` blocks, maps the code space of `m` blocks onto itself iff `W₀` is an
`m`-qubit Clifford unitary and `Wⱼ = cⱼ Qⱼ W₀` for phases `cⱼ` and `m`-qubit Pauli operators
`Qⱼ` whose product `⨂ⱼ Qⱼ` is a logical Pauli operator of the `m` blocks. In words: the
transversal gates are exactly `N · W₀^⊗7` up to phase, for a logical Pauli operator `N` and an
`m`-qubit Clifford `W₀`. -/
theorem map_codeSpace_colKron_iff (hW : ∀ j, W j ∈ Matrix.unitaryGroup (β → F2) ℂ) :
    (Steane713.code.blockPower β).codeSpace.map (colKron E W).mulVecLin =
        (Steane713.code.blockPower β).codeSpace ↔
      (⟨W 0, hW 0⟩ : Matrix.unitaryGroup (β → F2) ℂ) ∈ Clifford β ∧
        ∃ q : Fin 7 → Pauli β, colProd E q ∈ (Steane713.code.blockPower β).normalizer ∧
          ∃ c : Fin 7 → ℂ, (∀ j, star (c j) * c j = 1) ∧
            ∀ j, W j = c j • (toMatrix (q j) * W 0) := by
  constructor
  · intro hmap
    obtain ⟨hC, -, -, h⟩ := exists_colKron_clifford_mapAut hW hmap
    obtain ⟨q, hN, hq⟩ := (mapAut_colwise_iff _).1 h
    refine ⟨hC 0, q, hN, ?_⟩
    have hc : ∀ j, ∃ c : ℂ, star c * c = 1 ∧ W j = c • (toMatrix (q j) * W 0) := by
      intro j
      refine Clifford.exists_smul_eq_of_forall_conj_eq (hW j)
        (Submonoid.mul_mem _ (toMatrix_mem_unitaryGroup (q j)) (hW 0)) fun P => ?_
      have h1 := Clifford.toMatrix_conjAut ⟨⟨W j, hW j⟩, hC j⟩ P
      have h0 := Clifford.toMatrix_conjAut ⟨⟨W 0, hW 0⟩, hC 0⟩ P
      change toMatrix _ = W j * toMatrix P * (W j)ᴴ at h1
      change toMatrix _ = W 0 * toMatrix P * (W 0)ᴴ at h0
      rw [← h1, hq j, PauliAut.mul_apply, PauliAut.inner_apply, map_mul, map_mul, h0,
        ← conjTranspose_toMatrix, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    choose c hc1 hc2 using hc
    exact ⟨c, hc1, hc2⟩
  · rintro ⟨hC0, q, hN, c, hc1, hc2⟩
    set u₀ := Clifford.conjAut ⟨⟨W 0, hW 0⟩, hC0⟩
    have hj : ∀ j (P : Pauli β), W j * toMatrix P =
        toMatrix ((PauliAut.inner (q j) * u₀) P) * W j := by
      intro j P
      have h0 := Clifford.mul_toMatrix ⟨⟨W 0, hW 0⟩, hC0⟩ P
      change W 0 * toMatrix P = toMatrix (u₀ P) * W 0 at h0
      have hqq : toMatrix (q j)⁻¹ * toMatrix (q j) = 1 := by
        rw [← map_mul, inv_mul_cancel, map_one]
      rw [hc2 j, PauliAut.mul_apply, PauliAut.inner_apply, map_mul, map_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc, h0]
      refine congrArg _ ?_
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (toMatrix (q j)⁻¹), hqq, Matrix.one_mul]
    obtain ⟨hC', hconj⟩ := Clifford.exists_conjAut_eq_of_forall_mul_eq
      (colKron_mem_unitaryGroup E hW) _ (colKron_mul_toMatrix_colwise E hj)
    refine (Clifford.map_codeSpace_eq_iff ⟨_, hC'⟩ _).2 ?_
    rw [hconj]
    exact mapAut_colwise_inner_mul hN u₀

/-- **The logical gate of an `m`-block transversal gate is determined** (Gottesman,
Section 11.3): if `⨂ⱼ Wⱼ` maps the code space of `m` blocks of the 7-qubit code onto itself,
then `W₀` is a Clifford unitary `U₀`, and on the code space `⨂ⱼ Wⱼ` acts as a Clifford unitary
`V` of the `m` encoded qubits whose action on the logical Pauli group is a logical Pauli
operator `N` after the complex conjugate of `U₀`: `(⨂ⱼ Wⱼ) E = E V` for the encoder `E` of the
`m` blocks. -/
theorem exists_logical_clifford (hW : ∀ j, W j ∈ Matrix.unitaryGroup (β → F2) ℂ)
    (hmap : (Steane713.code.blockPower β).codeSpace.map (colKron E W).mulVecLin =
      (Steane713.code.blockPower β).codeSpace)
    (z : (Steane713.blockFrame β).ZeroState) :
    ∃ (U₀ : Clifford β) (N : Pauli β) (V : Clifford β),
      ((U₀ : Matrix.unitaryGroup (β → F2) ℂ) : Matrix (β → F2) (β → F2) ℂ) = W 0 ∧
      Clifford.conjAut V = PauliAut.inner N * PauliAut.complexConj (Clifford.conjAut U₀) ∧
      colKron E W * (Steane713.blockFrame β).encoderMatrix z =
        (Steane713.blockFrame β).encoderMatrix z *
          ((V : Matrix.unitaryGroup (β → F2) ℂ) : Matrix (β → F2) (β → F2) ℂ) := by
  obtain ⟨hC, hC', hconj, h⟩ := exists_colKron_clifford_mapAut hW hmap
  obtain ⟨q, hN, hq⟩ := (mapAut_colwise_iff _).1 h
  have hU : (Steane713.code.blockPower β).mapAut (Clifford.conjAut ⟨_, hC'⟩) =
      Steane713.code.blockPower β := by
    rw [hconj]
    exact h
  obtain ⟨V, hV, hE⟩ := (Steane713.blockFrame β).exists_clifford_mul_encoderMatrix z _ hU
  refine ⟨⟨⟨W 0, hW 0⟩, hC 0⟩, (Steane713.blockFrame β).logicalHom ⟨_, hN⟩, V, rfl, ?_, hE⟩
  rw [hV, (Steane713.blockFrame β).autLogical_congr hconj hU h, autLogical_colwise hN hq h]

/-! ### Transversal `W^⊗7` on `m` blocks -/

/-- **`W^⊗7` is a gadget of `m` blocks of the 7-qubit code iff `W` is a Clifford unitary**
(Gottesman, Section 11.3, pp. 184–185). For an arbitrary `m`-qubit unitary `W`, applying `W`
to the `j`-th qubits of the `m` blocks for every `j` maps the code space of the `m` blocks onto
itself exactly when `W` lies in the `m`-qubit Clifford group. The converse direction is new
here; the forward direction is `CSSCode.map_codeSpace_tensorPow_blockPower`. -/
theorem map_codeSpace_tensorPow_iff {V : Matrix (β → F2) (β → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (β → F2) ℂ) :
    (Steane713.code.blockPower β).codeSpace.map (colKron E fun _ => V).mulVecLin =
        (Steane713.code.blockPower β).codeSpace ↔
      (⟨V, hV⟩ : Matrix.unitaryGroup (β → F2) ℂ) ∈ Clifford β :=
  ⟨fun hmap => mem_clifford_of_map_codeSpace (W := fun _ => V) (fun _ => hV) hmap 0,
    fun hC => CSSCode.map_codeSpace_tensorPow_blockPower Steane713.css Steane713.isSelfDual
      Steane713.isDoublyEven ⟨⟨V, hV⟩, hC⟩⟩

/-- **A code-preserving `W^⊗7` performs the logical `W*`** (Gottesman, Section 11.3, p. 185): if
`W^⊗7` maps the code space of `m` blocks onto itself, then `W` is a Clifford unitary `U` and on
the code space `W^⊗7 E = c E U*` for a phase `c`, where `U*` is the complex conjugate of `U`. -/
theorem exists_tensorPow_mul_encoderMatrix {V : Matrix (β → F2) (β → F2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (β → F2) ℂ)
    (hmap : (Steane713.code.blockPower β).codeSpace.map (colKron E fun _ => V).mulVecLin =
      (Steane713.code.blockPower β).codeSpace)
    (z : (Steane713.blockFrame β).ZeroState) :
    ∃ hC : (⟨V, hV⟩ : Matrix.unitaryGroup (β → F2) ℂ) ∈ Clifford β, ∃ c : ℂ, star c * c = 1 ∧
      colKron E (fun _ => V) * (Steane713.blockFrame β).encoderMatrix z =
        c • ((Steane713.blockFrame β).encoderMatrix z *
          ((Clifford.conj ⟨⟨V, hV⟩, hC⟩ : Matrix.unitaryGroup (β → F2) ℂ) :
            Matrix (β → F2) (β → F2) ℂ)) := by
  have hC := (map_codeSpace_tensorPow_iff hV).1 hmap
  exact ⟨hC, Steane713.tensorPow_mul_encoderMatrix β ⟨⟨V, hV⟩, hC⟩ z⟩

/-! ### Which gates are transversal -/

/-- **No transversal gate of `m` blocks has a non-Clifford column.** -/
theorem map_codeSpace_colKron_ne_of_notMem_clifford
    (hW : ∀ j, W j ∈ Matrix.unitaryGroup (β → F2) ℂ) {k : Fin 7}
    (hk : (⟨W k, hW k⟩ : Matrix.unitaryGroup (β → F2) ℂ) ∉ Clifford β) :
    (Steane713.code.blockPower β).codeSpace.map (colKron E W).mulVecLin ≠
      (Steane713.code.blockPower β).codeSpace :=
  fun hmap => hk (mem_clifford_of_map_codeSpace hW hmap k)

/-- **The `T` gate is not transversal on any number of blocks** (Gottesman, Section 11.3): no
product `⨂ⱼ Wⱼ` of unitaries on the columns of `m` blocks of the 7-qubit code with a `T` gate
`Wₖ = T_b` on some qubit `b` of some column `k` maps the code space onto itself. -/
theorem map_codeSpace_colKron_ne_of_tGate (hW : ∀ j, W j ∈ Matrix.unitaryGroup (β → F2) ℂ)
    {k : Fin 7} {b : β} (hk : W k = Clifford.tGate b) :
    (Steane713.code.blockPower β).codeSpace.map (colKron E W).mulVecLin ≠
      (Steane713.code.blockPower β).codeSpace := by
  refine map_codeSpace_colKron_ne_of_notMem_clifford hW (k := k) ?_
  have : (⟨W k, hW k⟩ : Matrix.unitaryGroup (β → F2) ℂ) =
      ⟨Clifford.tGate b, Clifford.tGate_mem_unitaryGroup b⟩ := Subtype.ext hk
  rw [this]
  exact Clifford.tGate_notMem_clifford b

/-- **The Toffoli-type gate `CCZ` is not transversal on three blocks**: no product `⨂ⱼ Wⱼ` on
three blocks of the 7-qubit code with a column `Wₖ = CCZ` maps the code space onto itself. -/
theorem map_codeSpace_colKron_ne_of_ccz {W : Fin 7 → Matrix (Fin 3 → F2) (Fin 3 → F2) ℂ}
    (hW : ∀ j, W j ∈ Matrix.unitaryGroup (Fin 3 → F2) ℂ) {k : Fin 7}
    (hk : W k = Clifford.ccz 0 1 2) :
    (Steane713.code.blockPower (Fin 3)).codeSpace.map (colKron E W).mulVecLin ≠
      (Steane713.code.blockPower (Fin 3)).codeSpace := by
  refine map_codeSpace_colKron_ne_of_notMem_clifford hW (k := k) ?_
  have : (⟨W k, hW k⟩ : Matrix.unitaryGroup (Fin 3 → F2) ℂ) =
      ⟨Clifford.ccz 0 1 2, Clifford.ccz_mem_unitaryGroup 0 1 2⟩ := Subtype.ext hk
  rw [this]
  exact Clifford.ccz_notMem_clifford (by decide) (by decide) (by decide)

/-- **Transversal CNOT between two blocks** (Gottesman, Section 11.3, eq. (11.21)): `CNOT^⊗7`,
the CNOT from the `j`-th qubit of the first block to the `j`-th qubit of the second, maps the
code space of two blocks of the 7-qubit code onto itself. This is also a concrete instance of the
hypothesis of `mem_clifford_of_map_codeSpace`. -/
theorem map_codeSpace_cnot_tensorPow :
    (Steane713.code.blockPower (Fin 2)).codeSpace.map
        (colKron E fun _ => Clifford.cnot (0 : Fin 2) 1).mulVecLin =
      (Steane713.code.blockPower (Fin 2)).codeSpace :=
  (map_codeSpace_tensorPow_iff (Clifford.cnot_mem_unitaryGroup (by decide))).2
    (Clifford.exists_conjAut_eq_of_forall_mul_eq _ (PauliAut.cnot 0 1 (by decide))
      (Clifford.cnot_mul_toMatrix 0 1 (by decide))).1

/-- **Transversal CNOT performs the logical CNOT** (Gottesman, Section 11.3, eq. (11.21)): the
CNOT is real, so the complex conjugation of `autLogical_transversalPow` does nothing. -/
theorem autLogical_transversalPow_cnot
    (h : (Steane713.code.blockPower (Fin 2)).mapAut
      (PauliAut.transversalPow E (PauliAut.cnot (0 : Fin 2) 1 (by decide))) =
        Steane713.code.blockPower (Fin 2)) :
    (Steane713.blockFrame (Fin 2)).autLogical h = PauliAut.cnot 0 1 (by decide) := by
  rw [Steane713.autLogical_transversalPow, PauliAut.complexConj_eq_iff]
  decide

end Steane

end SteaneMultiBlock
