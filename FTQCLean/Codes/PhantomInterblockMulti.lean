/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.PhantomMatrixSum

/-!
# `CNOT` circuits across many phantom codeblocks

arXiv:2601.20927 (phantom codes), Thm. `thm:phantom_css_interblock_cnot_circuits`: a logical
`CNOT` circuit on `2^a` codeblocks of a CSS phantom code needs physical depth at most
`2 (2^a - 1)` when its `CNOT`s are unidirectional (the block matrix is block upper triangular),
and at most `4 (2^a - 1)` in general up to a permutation of the logical qubits.

A logical `CNOT` circuit on blocks `β`, each carrying the logical qubits `lam`, is the
invertible binary matrix `X` (the top-left block of its symplectic matrix), viewed as a
`β × β` matrix of `lam × lam` blocks (`Matrix β β (Matrix lam lam F₂)`; `Matrix.comp` identifies
it with a binary matrix on `β × lam`). The layers are

* **in-block layers** `diag(C_b)`, `C_b ∈ GL(lam, F₂)`, which a phantom code realizes by qubit
  permutations (`CSSCode.LogicalBasis.PhantomIn.exists_inBlock`) and which cost no depth;
* **transversal layers** `1 + N`, where `N` has blocks `0` or `1`, at most one nonzero block in
  each block row and column, and `N² = 0`: transversal `CNOT`s between disjoint pairs of blocks,
  of physical depth one.

`CSSCode.MultiBlock.Achievable d X` says that `X` is a product of in-block layers and `d`
transversal layers.

## Main results

* `CSSCode.MultiBlock.Achievable.mul`, `Achievable.fromBlocks`, `Achievable.reindex`: sequential
  and parallel composition, and relabelling of blocks.
* `CSSCode.MultiBlock.achievable_round`: one round of the cyclic schedule of the source (a
  unidirectional `CNOT` circuit along a perfect matching of two halves) has depth two, by
  [Malcolm et al., Lemma IX.7] (`CSSCode.Interblock.det_ne_zero_or_sumTwoUnits`).
* `CSSCode.MultiBlock.achievable_upper`, `achievable_lower`: `[[1, W], [0, 1]]` and
  `[[1, 0], [W, 1]]` on two halves of `m` blocks each have depth `2m` (the cyclic schedule of `m`
  rounds).
* `CSSCode.MultiBlock.achievable_of_isBlockUpper`: **the unidirectional part of
  `thm:phantom_css_interblock_cnot_circuits`**: a block upper triangular `X` on `2^a` blocks with
  invertible diagonal blocks has depth at most `2 (2^a - 1)`, with no permutation of the logical
  qubits.

**Scope restriction (depth model):** depth is counted in the matrix model above (transversal
layer one, in-block layer zero); the physical realization of an in-block layer is the single-block
`CSSCode.LogicalBasis.PhantomIn.exists_inBlock`, not assembled here over all blocks. Recorded in
`docs/paper-gaps/koh26_phantom_codes_scope.tex`, Section 5.

The general bound `4 (2^a - 1)` up to a permutation (the source's block LU decomposition of an
arbitrary invertible block matrix after a permutation) is
`CSSCode.MultiBlock.exists_isLogicalPerm_mul_achievable` in `Codes/PhantomInterblockGeneral.lean`;
see `docs/paper-gaps/koh26_phantom_codes_scope.tex`.
-/

open Matrix

namespace CSSCode

namespace MultiBlock

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

section Layers

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- An **in-block layer** (arXiv:2601.20927, App. `app:basics/addressable_cnots`): a block
diagonal matrix `diag(C_b)` with invertible blocks, realized in a phantom code by qubit
permutations of each block. -/
def IsInBlock (X : Matrix β β (Matrix lam lam F2)) : Prop :=
  ∃ C : β → Matrix lam lam F2, (∀ b, (C b).det ≠ 0) ∧ X = diagonal C

/-- A **transversal layer** (arXiv:2601.20927, proof of
Thm. `thm:phantom_css_interblock_cnot_circuits`: "All `CNOT` interactions in a matching are on
disjoint pairs of codeblocks"): `X = 1 + N` with blocks of `N` equal to `0` or `1`, at most one
nonzero block in each block row and each block column, and `N² = 0`. Its physical depth is one. -/
def IsTransversal (X : Matrix β β (Matrix lam lam F2)) : Prop :=
  ∃ N : Matrix β β (Matrix lam lam F2), X = 1 + N ∧ (∀ t s, N t s = 0 ∨ N t s = 1) ∧
    (∀ t s s', N t s ≠ 0 → N t s' ≠ 0 → s = s') ∧
    (∀ t t' s, N t s ≠ 0 → N t' s ≠ 0 → t = t') ∧ N * N = 0

/-- `X` is a product of in-block layers and exactly `d` transversal layers, written as
`(C₁ T₁) ⋯ (C_d T_d) C_f` (arXiv:2601.20927, Thm. `thm:phantom_css_interblock_cnot_circuits`:
the physical depth is the number of transversal layers). -/
def Achievable (d : ℕ) (X : Matrix β β (Matrix lam lam F2)) : Prop :=
  ∃ l : List (Matrix β β (Matrix lam lam F2) × Matrix β β (Matrix lam lam F2)),
    ∃ Cf : Matrix β β (Matrix lam lam F2), l.length = d ∧
      (∀ p ∈ l, IsInBlock p.1 ∧ IsTransversal p.2) ∧ IsInBlock Cf ∧
      X = (l.map fun p => p.1 * p.2).prod * Cf

omit [Fintype β] in
/-- The identity is an in-block layer. -/
theorem isInBlock_one : IsInBlock (1 : Matrix β β (Matrix lam lam F2)) :=
  ⟨fun _ => 1, fun _ => by rw [det_one]; exact one_ne_zero, diagonal_one.symm⟩

/-- In-block layers are closed under products. -/
theorem IsInBlock.mul {X Y : Matrix β β (Matrix lam lam F2)} (hX : IsInBlock X)
    (hY : IsInBlock Y) : IsInBlock (X * Y) := by
  obtain ⟨C, hC, rfl⟩ := hX
  obtain ⟨D, hD, rfl⟩ := hY
  refine ⟨fun b => C b * D b, fun b => by rw [det_mul]; exact mul_ne_zero (hC b) (hD b), ?_⟩
  rw [diagonal_mul_diagonal]

/-- The identity is a transversal layer (with no `CNOT`s). -/
theorem isTransversal_one : IsTransversal (1 : Matrix β β (Matrix lam lam F2)) :=
  ⟨0, by simp, fun _ _ => Or.inl rfl, fun _ _ _ h => absurd rfl h,
    fun _ _ _ h => absurd rfl h, by simp⟩

/-- An in-block layer alone has depth zero. -/
theorem achievable_zero_of_isInBlock {X : Matrix β β (Matrix lam lam F2)} (hX : IsInBlock X) :
    Achievable 0 X :=
  ⟨[], X, rfl, by simp, hX, by simp⟩

/-- A transversal layer alone has depth one. -/
theorem achievable_one_of_isTransversal {X : Matrix β β (Matrix lam lam F2)}
    (hX : IsTransversal X) : Achievable 1 X :=
  ⟨[(1, X)], 1, rfl, by simp [isInBlock_one, hX], isInBlock_one, by simp⟩

/-- **Sequential composition**: depths add. -/
theorem Achievable.mul {d d' : ℕ} {X Y : Matrix β β (Matrix lam lam F2)} (hX : Achievable d X)
    (hY : Achievable d' Y) : Achievable (d + d') (X * Y) := by
  obtain ⟨l, Cf, hl, hlv, hCf, rfl⟩ := hX
  obtain ⟨l', Cf', hl', hlv', hCf', rfl⟩ := hY
  rcases l' with _ | ⟨⟨C₀, T₀⟩, r⟩
  · refine ⟨l, Cf * Cf', by simp_all, hlv, hCf.mul hCf', ?_⟩
    simp [Matrix.mul_assoc]
  · have h0 := hlv' (C₀, T₀) (by simp)
    refine ⟨l ++ (Cf * C₀, T₀) :: r, Cf', ?_, ?_, hCf', ?_⟩
    · simp only [List.length_append, List.length_cons] at hl' ⊢; omega
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hlv p hp
      · rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨hCf.mul h0.1, h0.2⟩
        · exact hlv' p (by simp [hp])
    · simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      simp only [Matrix.mul_assoc]

/-- Depth can always be padded by identity layers. -/
theorem Achievable.mono {d d' : ℕ} {X : Matrix β β (Matrix lam lam F2)} (hX : Achievable d X)
    (h : d ≤ d') : Achievable d' X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simpa using hX
  | succ k ih =>
    have := (ih (by omega)).mul (achievable_one_of_isTransversal (isTransversal_one (β := β)
      (lam := lam)))
    rw [Matrix.mul_one] at this
    simpa [Nat.add_assoc] using this

/-- In-block layers are invertible. -/
theorem IsInBlock.isUnit {X : Matrix β β (Matrix lam lam F2)} (hX : IsInBlock X) : IsUnit X := by
  obtain ⟨C, hC, rfl⟩ := hX
  refine ⟨⟨diagonal C, diagonal fun b => (C b)⁻¹, ?_, ?_⟩, rfl⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext b
    exact mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hC b))
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext b
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hC b))

/-- Transversal layers are invertible (indeed involutions over `F₂`). -/
theorem IsTransversal.isUnit {X : Matrix β β (Matrix lam lam F2)} (hX : IsTransversal X) :
    IsUnit X := by
  obtain ⟨N, rfl, -, -, -, hN⟩ := hX
  have hF : ∀ x : F2, x + x = 0 := by decide
  have hNN : N + N = 0 := by
    ext t s i j
    simp [hF]
  have hsq : (1 + N) * (1 + N) = 1 := by
    rw [add_mul, one_mul, mul_add, mul_one, hN, add_zero, add_assoc, hNN,
      add_zero]
  exact ⟨⟨1 + N, 1 + N, hsq, hsq⟩, rfl⟩

/-- Achievable circuits are invertible. -/
theorem Achievable.isUnit {d : ℕ} {X : Matrix β β (Matrix lam lam F2)} (hX : Achievable d X) :
    IsUnit X := by
  obtain ⟨l, Cf, -, hl, hCf, rfl⟩ := hX
  refine IsUnit.mul ?_ hCf.isUnit
  induction l with
  | nil => simp
  | cons p r ih =>
    rw [List.map_cons, List.prod_cons]
    have hp := hl p (by simp)
    exact (hp.1.isUnit.mul hp.2.isUnit).mul (ih fun q hq => hl q (by simp [hq]))

end Layers

section Relabel

variable {β β' : Type*} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']

omit [Fintype β] [Fintype β'] in
/-- In-block layers are preserved by relabelling the blocks. -/
theorem IsInBlock.reindex {X : Matrix β β (Matrix lam lam F2)} (hX : IsInBlock X) (e : β ≃ β') :
    IsInBlock (Matrix.reindex e e X) := by
  obtain ⟨C, hC, rfl⟩ := hX
  exact ⟨C ∘ e.symm, fun b => hC _, by simp [reindex_apply, submatrix_diagonal_equiv]⟩

/-- Transversal layers are preserved by relabelling the blocks. -/
theorem IsTransversal.reindex {X : Matrix β β (Matrix lam lam F2)} (hX : IsTransversal X)
    (e : β ≃ β') : IsTransversal (Matrix.reindex e e X) := by
  obtain ⟨N, rfl, h01, hrow, hcol, hN⟩ := hX
  refine ⟨Matrix.reindex e e N, ?_, fun t s => h01 _ _, fun t s s' h h' => ?_,
    fun t t' s h h' => ?_, ?_⟩
  · simp [reindex_apply, submatrix_add, submatrix_one_equiv]
  · exact e.symm.injective (hrow _ _ _ h h')
  · exact e.symm.injective (hcol _ _ _ h h')
  · rw [← coe_reindexRingEquiv, ← map_mul, hN, map_zero]

/-- **Relabelling the blocks** preserves the depth. -/
theorem Achievable.reindex {d : ℕ} {X : Matrix β β (Matrix lam lam F2)} (hX : Achievable d X)
    (e : β ≃ β') : Achievable d (Matrix.reindex e e X) := by
  obtain ⟨l, Cf, hl, hlv, hCf, rfl⟩ := hX
  refine ⟨l.map fun p => (Matrix.reindex e e p.1, Matrix.reindex e e p.2),
    Matrix.reindex e e Cf, by simp [hl], ?_, hCf.reindex e, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨(hlv q hq).1.reindex e, (hlv q hq).2.reindex e⟩
  · rw [← coe_reindexRingEquiv, map_mul, map_list_prod, List.map_map, List.map_map]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    simp

end Relabel

section Parallel

variable {β₁ β₂ : Type*} [Fintype β₁] [DecidableEq β₁] [Fintype β₂] [DecidableEq β₂]

omit [Fintype β₁] [Fintype β₂] in
/-- In-block layers on two disjoint sets of blocks combine. -/
theorem IsInBlock.fromBlocks {X₁ : Matrix β₁ β₁ (Matrix lam lam F2)}
    {X₂ : Matrix β₂ β₂ (Matrix lam lam F2)} (h₁ : IsInBlock X₁) (h₂ : IsInBlock X₂) :
    IsInBlock (Matrix.fromBlocks X₁ 0 0 X₂) := by
  obtain ⟨C₁, hC₁, rfl⟩ := h₁
  obtain ⟨C₂, hC₂, rfl⟩ := h₂
  exact ⟨Sum.elim C₁ C₂, fun b => by cases b <;> simp [hC₁, hC₂], fromBlocks_diagonal _ _⟩

/-- Transversal layers on two disjoint sets of blocks combine. -/
theorem IsTransversal.fromBlocks {X₁ : Matrix β₁ β₁ (Matrix lam lam F2)}
    {X₂ : Matrix β₂ β₂ (Matrix lam lam F2)} (h₁ : IsTransversal X₁) (h₂ : IsTransversal X₂) :
    IsTransversal (Matrix.fromBlocks X₁ 0 0 X₂) := by
  obtain ⟨N₁, rfl, a₁, r₁, c₁, n₁⟩ := h₁
  obtain ⟨N₂, rfl, a₂, r₂, c₂, n₂⟩ := h₂
  refine ⟨Matrix.fromBlocks N₁ 0 0 N₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← fromBlocks_one, fromBlocks_add]; simp
  · rintro (t | t) (s | s) <;> simp [a₁, a₂]
  · rintro (t | t) (s | s) (s' | s') h h' <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq] at h h' ⊢ <;>
      first | exact absurd rfl h | exact absurd rfl h' | exact r₁ _ _ _ h h' |
        exact r₂ _ _ _ h h'
  · rintro (t | t) (t' | t') (s | s) h h' <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq] at h h' ⊢ <;>
      first | exact absurd rfl h | exact absurd rfl h' | exact c₁ _ _ _ h h' |
        exact c₂ _ _ _ h h'
  · rw [fromBlocks_multiply]; simp [n₁, n₂]

/-- Two lists of layers of equal length run in parallel on disjoint sets of blocks. -/
theorem exists_list_fromBlocks :
    ∀ (l₁ : List (Matrix β₁ β₁ (Matrix lam lam F2) × Matrix β₁ β₁ (Matrix lam lam F2)))
      (l₂ : List (Matrix β₂ β₂ (Matrix lam lam F2) × Matrix β₂ β₂ (Matrix lam lam F2))),
      l₁.length = l₂.length → (∀ p ∈ l₁, IsInBlock p.1 ∧ IsTransversal p.2) →
      (∀ p ∈ l₂, IsInBlock p.1 ∧ IsTransversal p.2) →
      ∃ l : List (Matrix (β₁ ⊕ β₂) (β₁ ⊕ β₂) (Matrix lam lam F2) ×
          Matrix (β₁ ⊕ β₂) (β₁ ⊕ β₂) (Matrix lam lam F2)),
        l.length = l₁.length ∧ (∀ p ∈ l, IsInBlock p.1 ∧ IsTransversal p.2) ∧
        (l.map fun p => p.1 * p.2).prod = Matrix.fromBlocks
          (l₁.map fun p => p.1 * p.2).prod 0 0 (l₂.map fun p => p.1 * p.2).prod
  | [], [], _, _, _ => ⟨[], rfl, by simp, by simp [fromBlocks_one]⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | p :: r, q :: r', h, hp, hq => by
    obtain ⟨l, hl, hlv, hprod⟩ := exists_list_fromBlocks r r' (by simpa using h)
      (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx]))
    have hp0 := hp p (by simp)
    have hq0 := hq q (by simp)
    refine ⟨(Matrix.fromBlocks p.1 0 0 q.1, Matrix.fromBlocks p.2 0 0 q.2) :: l,
      by simp [hl], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hp0.1.fromBlocks hq0.1, hp0.2.fromBlocks hq0.2⟩
      · exact hlv x hx
    · simp only [List.map_cons, List.prod_cons, hprod, fromBlocks_multiply]
      simp

/-- **Parallel composition**: circuits of depth `d` on two disjoint sets of blocks run together
in depth `d` (arXiv:2601.20927, proof of Thm. `thm:phantom_css_interblock_cnot_circuits`:
"their cyclic schedules can be performed in parallel"). -/
theorem Achievable.fromBlocks {d : ℕ} {X₁ : Matrix β₁ β₁ (Matrix lam lam F2)}
    {X₂ : Matrix β₂ β₂ (Matrix lam lam F2)} (h₁ : Achievable d X₁) (h₂ : Achievable d X₂) :
    Achievable d (Matrix.fromBlocks X₁ 0 0 X₂) := by
  obtain ⟨l₁, C₁, hl₁, hv₁, hC₁, rfl⟩ := h₁
  obtain ⟨l₂, C₂, hl₂, hv₂, hC₂, rfl⟩ := h₂
  obtain ⟨l, hl, hv, hprod⟩ := exists_list_fromBlocks l₁ l₂ (hl₁.trans hl₂.symm) hv₁ hv₂
  refine ⟨l, Matrix.fromBlocks C₁ 0 0 C₂, hl.trans hl₁, hv, hC₁.fromBlocks hC₂, ?_⟩
  rw [hprod, fromBlocks_multiply]
  simp

end Parallel

section Round

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The block matrix with block `D b` at `(b, σ b)` for the blocks `b` with `m b`, and `0`
elsewhere: one round of interblock `CNOT`s along the matching `b ↦ σ b` (arXiv:2601.20927, proof
of Thm. `thm:phantom_css_interblock_cnot_circuits`, the summands `V^{(j)}`). -/
def matchBlock (σ : Equiv.Perm β) (m : β → Prop) [DecidablePred m]
    (D : β → Matrix lam lam F2) : Matrix β β (Matrix lam lam F2) :=
  Matrix.of fun b c => if c = σ b ∧ m b then D b else 0

/-- The transversal `CNOT`s from block `σ b` of the second half into block `b` of the first
half, for the blocks `b` with `m b`, form a transversal layer. -/
theorem isTransversal_matchBlock (σ : Equiv.Perm β) (m : β → Prop) [DecidablePred m] :
    IsTransversal (Matrix.fromBlocks 1 (matchBlock σ m fun _ => (1 : Matrix lam lam F2)) 0 1) := by
  refine ⟨Matrix.fromBlocks 0 (matchBlock σ m fun _ => 1) 0 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← fromBlocks_one, fromBlocks_add]; simp
  · rintro (t | t) (s | s) <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, matchBlock, of_apply] <;>
      first | (split_ifs <;> simp) | simp
  · rintro (t | t) (s | s) (s' | s') h h' <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
        at h h' ⊢ <;>
      try first | exact absurd rfl h | exact absurd rfl h'
    simp only [matchBlock, of_apply] at h h'
    split_ifs at h h' with e e'
    · rw [e.1, e'.1]
    · exact absurd rfl h'
    · exact absurd rfl h
    · exact absurd rfl h
  · rintro (t | t) (t' | t') (s | s) h h' <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
        at h h' ⊢ <;>
      try first | exact absurd rfl h | exact absurd rfl h'
    simp only [matchBlock, of_apply] at h h'
    split_ifs at h h' with e e'
    · exact σ.injective (e.1.symm.trans e'.1)
    · exact absurd rfl h'
    · exact absurd rfl h
    · exact absurd rfl h
  · rw [fromBlocks_multiply]; simp

/-- **One transversal layer between in-block layers** (arXiv:2601.20927, eq. `cb_from_ib`, on
disjoint pairs of blocks): for invertible `D b`,
`[[1, matchBlock σ m D], [0, 1]] = diag(D, 1) · [[1, matchBlock σ m 1], [0, 1]] · diag(D⁻¹, 1)`
has depth one. -/
theorem achievable_matchBlock (σ : Equiv.Perm β) (m : β → Prop) [DecidablePred m]
    {D : β → Matrix lam lam F2} (hD : ∀ b, (D b).det ≠ 0) :
    Achievable 1 (Matrix.fromBlocks 1 (matchBlock σ m D) 0 1) := by
  have hl : IsInBlock (Matrix.fromBlocks (diagonal D) 0 0 (1 : Matrix β β (Matrix lam lam F2))) :=
    IsInBlock.fromBlocks (X₁ := diagonal D) ⟨D, hD, rfl⟩ isInBlock_one
  have hr : IsInBlock (Matrix.fromBlocks (diagonal fun b => (D b)⁻¹) 0 0
      (1 : Matrix β β (Matrix lam lam F2))) :=
    IsInBlock.fromBlocks (X₁ := diagonal fun b => (D b)⁻¹) ⟨fun b => (D b)⁻¹,
      fun b => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hD b))).ne_zero,
      rfl⟩ isInBlock_one
  refine ⟨[(Matrix.fromBlocks (diagonal D) 0 0 1,
    Matrix.fromBlocks 1 (matchBlock σ m fun _ => 1) 0 1)],
    Matrix.fromBlocks (diagonal fun b => (D b)⁻¹) 0 0 1, rfl, ?_, hr, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    exact ⟨hl, isTransversal_matchBlock σ m⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      fromBlocks_multiply]
    have hDD : diagonal D * diagonal (fun b => (D b)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext b
      exact mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hD b))
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hDD]
    congr 1
    ext b c : 1
    simp only [matchBlock, Matrix.mul_apply, diagonal_apply, of_apply]
    rw [Finset.sum_eq_single b]
    · split_ifs <;> simp_all
    · intro b' _ hb'; simp [Ne.symm hb']
    · simp

/-- **One round of the cyclic schedule has depth two** (arXiv:2601.20927, proof of
Thm. `thm:phantom_css_interblock_cnot_circuits`: "Each round contains only lower- or
upper-block-triangular submatrices, … and so takes depth at most two"): for every permutation `σ`
and every family `A`, the unidirectional circuit `[[1, V], [0, 1]]` with `V` supported on the
blocks `(b, σ b)` has depth two, by [Malcolm et al., Lemma IX.7]. -/
theorem achievable_round (σ : Equiv.Perm β) (A : β → Matrix lam lam F2) :
    Achievable 2 (Matrix.fromBlocks 1 (matchBlock σ (fun _ => True) A) 0 1) := by
  classical
  have hdec : ∀ b, ∃ P Q : Matrix lam lam F2, P.det ≠ 0 ∧ Q.det ≠ 0 ∧
      A b = P + (if (A b).det = 0 then Q else 0) := by
    intro b
    by_cases h : (A b).det = 0
    · obtain ⟨P, Q, hP, hQ, e⟩ := Interblock.sumTwoUnits_of_det_eq_zero h
      exact ⟨P, Q, hP, hQ, by rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact e⟩
    · exact ⟨A b, 1, h, by rw [det_one]; exact one_ne_zero,
        by rw [ite_eq_right_of_eq_false _ _ (eq_false h), add_zero]⟩
  choose P Q hP hQ hA using hdec
  have hsplit : matchBlock σ (fun _ => True) A =
      matchBlock σ (fun _ => True) P + matchBlock σ (fun b => (A b).det = 0) Q := by
    ext b c : 1
    have hAb := hA b
    clear hA
    simp only [matchBlock, of_apply, Matrix.add_apply, and_true]
    split_ifs at hAb ⊢ <;> simp_all
  have h := (achievable_matchBlock σ (fun _ => True) hP).mul
    (achievable_matchBlock σ (fun b => (A b).det = 0) hQ)
  rw [fromBlocks_multiply] at h
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at h
  rw [hsplit, add_comm]
  exact h

end Round

section Schedule

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- `[[1, V], [0, 1]] · [[1, W], [0, 1]] = [[1, V + W], [0, 1]]`. -/
theorem fromBlocks_one_mul_fromBlocks_one (V W : Matrix β β (Matrix lam lam F2)) :
    (Matrix.fromBlocks 1 V 0 1 : Matrix (β ⊕ β) (β ⊕ β) (Matrix lam lam F2)) *
        Matrix.fromBlocks 1 W 0 1 = Matrix.fromBlocks 1 (V + W) 0 1 := by
  rw [fromBlocks_multiply]
  simp [add_comm]

/-- **The cyclic schedule** (arXiv:2601.20927, proof of
Thm. `thm:phantom_css_interblock_cnot_circuits`: "a `V` that is `2^b k × 2^b k` in size requires
`2^b` rounds in its cyclic scheduling"): the unidirectional circuit `[[1, W], [0, 1]]` between two
halves of `m` blocks each has depth at most `2m`. Round `j` pairs block `b` of the first half with
block `b + j` (mod `m`) of the second half. -/
theorem achievable_upper (W : Matrix β β (Matrix lam lam F2)) :
    Achievable (2 * Fintype.card β) (Matrix.fromBlocks 1 W 0 1) := by
  classical
  rcases h : Fintype.card β with _ | m
  · have : IsEmpty β := Fintype.card_eq_zero_iff.1 h
    have : Matrix.fromBlocks 1 W 0 1 = (1 : Matrix (β ⊕ β) (β ⊕ β) (Matrix lam lam F2)) := by
      ext i j : 1
      rcases i with i | i <;> exact isEmptyElim i
    rw [this]
    exact achievable_zero_of_isInBlock isInBlock_one
  · let e : β ≃ Fin (m + 1) := Fintype.equivFinOfCardEq h
    let σ : Fin (m + 1) → Equiv.Perm β := fun j => (e.trans (Equiv.addRight j)).trans e.symm
    let V : Fin (m + 1) → Matrix β β (Matrix lam lam F2) := fun j =>
      matchBlock (σ j) (fun _ => True) fun b => W b (σ j b)
    have hσ : ∀ j b c, c = σ j b ↔ j = e c - e b := by
      intro j b c
      simp only [σ, Equiv.trans_apply, Equiv.coe_addRight]
      constructor
      · rintro rfl; simp
      · intro hj; rw [hj]; simp
    have hW : W = ∑ j, V j := by
      ext b c : 1
      rw [Matrix.sum_apply, Finset.sum_eq_single (e c - e b)]
      · simp only [V, matchBlock, of_apply, and_true]
        rw [ite_eq_left_of_eq_true _ _ (eq_true ((hσ _ b c).2 rfl)), ← (hσ _ b c).2 rfl]
      · intro j _ hj
        simp only [V, matchBlock, of_apply, and_true]
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h' => hj ((hσ j b c).1 h'))]
      · simp
    have key : ∀ s : Finset (Fin (m + 1)),
        Achievable (2 * s.card) (Matrix.fromBlocks 1 (∑ j ∈ s, V j) 0 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, Finset.card_empty, Nat.mul_zero, fromBlocks_one]
        exact achievable_zero_of_isInBlock isInBlock_one
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, ← fromBlocks_one_mul_fromBlocks_one,
          Finset.card_insert_of_notMem hj]
        have := (achievable_round (σ j) fun b => W b (σ j b)).mul ih
        rwa [show 2 + 2 * s.card = 2 * (s.card + 1) by ring] at this
    have := key Finset.univ
    rwa [← hW, Finset.card_univ, Fintype.card_fin] at this

/-- The lower-triangular analogue: `[[1, 0], [W, 1]]` has depth at most `2m`. -/
theorem achievable_lower (W : Matrix β β (Matrix lam lam F2)) :
    Achievable (2 * Fintype.card β) (Matrix.fromBlocks 1 0 W 1) := by
  have := (achievable_upper (lam := lam) W).reindex (Equiv.sumComm β β)
  simpa [reindex_apply, fromBlocks_submatrix_sum_swap_sum_swap] using this

end Schedule

section Unidirectional

/-- A logical `CNOT` circuit on `N` blocks is **unidirectional** (block upper triangular, all
`CNOT`s from a later block into an earlier one or within a block) with invertible diagonal
blocks (arXiv:2601.20927, Thm. `thm:phantom_css_interblock_cnot_circuits`: "when the `CNOT` gates
are unidirectional"). -/
def IsBlockUpper {N : ℕ} (X : Matrix (Fin N) (Fin N) (Matrix lam lam F2)) : Prop :=
  (∀ b c, c < b → X b c = 0) ∧ ∀ b, (X b b).det ≠ 0

/-- The two halves of `2^{a+1}` blocks, in order (arXiv:2601.20927, proof of
Thm. `thm:phantom_css_interblock_cnot_circuits`, the recursive split into two halves). -/
def halves (a : ℕ) : Fin (2 ^ a) ⊕ Fin (2 ^ a) ≃ Fin (2 ^ (a + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ]; ring))

/-- The first half of `halves a` keeps the index. -/
theorem halves_inl_val (a : ℕ) (i : Fin (2 ^ a)) : (halves a (Sum.inl i)).val = i.val := by
  simp [halves]

/-- The second half of `halves a` shifts the index by `2^a`. -/
theorem halves_inr_val (a : ℕ) (i : Fin (2 ^ a)) :
    (halves a (Sum.inr i)).val = 2 ^ a + i.val := by
  simp [halves, add_comm]

/-- **Unidirectional `CNOT` circuits on `2^a` phantom codeblocks** (arXiv:2601.20927,
Thm. `thm:phantom_css_interblock_cnot_circuits`, second part): a block upper triangular logical
`CNOT` circuit with invertible diagonal blocks is in-block layers and at most `2 (2^a - 1)`
transversal layers, with no permutation of the logical qubits. -/
theorem achievable_of_isBlockUpper :
    ∀ (a : ℕ) (X : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) (Matrix lam lam F2)), IsBlockUpper X →
      Achievable (2 * (2 ^ a - 1)) X
  | 0, X, hX => by
    refine achievable_zero_of_isInBlock ⟨fun b => X b b, hX.2, ?_⟩
    ext b c : 1
    have : b = c := Fin.ext (by have := b.isLt; have := c.isLt; simp only [pow_zero] at *; omega)
    subst this
    simp
  | a + 1, X, hX => by
    set Xr := X.submatrix (halves a) (halves a) with hXrdef
    have hC : Xr.toBlocks₂₁ = 0 := by
      ext i j : 1
      apply hX.1
      rw [Fin.lt_def, halves_inl_val, halves_inr_val]
      omega
    have hupA : IsBlockUpper Xr.toBlocks₁₁ := by
      refine ⟨fun b c hbc => hX.1 _ _ ?_, fun b => hX.2 _⟩
      rw [Fin.lt_def, halves_inl_val, halves_inl_val]; exact hbc
    have hupD : IsBlockUpper Xr.toBlocks₂₂ := by
      refine ⟨fun b c hbc => hX.1 _ _ ?_, fun b => hX.2 _⟩
      rw [Fin.lt_def, halves_inr_val, halves_inr_val]
      have := Fin.lt_def.1 hbc
      omega
    have hA := achievable_of_isBlockUpper a _ hupA
    have hD := achievable_of_isBlockUpper a _ hupD
    have hAu := hA.isUnit
    have hfac : Xr = Matrix.fromBlocks Xr.toBlocks₁₁ 0 0 Xr.toBlocks₂₂ *
        Matrix.fromBlocks 1 (Ring.inverse Xr.toBlocks₁₁ * Xr.toBlocks₁₂) 0 1 := by
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ hAu, Matrix.one_mul]
      rw [← hC]
      exact (fromBlocks_toBlocks Xr).symm
    have hXr : Achievable (2 * (2 ^ a - 1) + 2 * Fintype.card (Fin (2 ^ a))) Xr := by
      rw [hfac]
      exact (hA.fromBlocks hD).mul (achievable_upper _)
    have h := hXr.reindex (halves a)
    have hX' : Matrix.reindex (halves a) (halves a) Xr = X := by
      ext i j : 1
      simp [hXrdef, reindex_apply]
    rw [hX', Fintype.card_fin] at h
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have e : 2 * (2 ^ a - 1) + 2 * 2 ^ a = 2 * (2 ^ (a + 1) - 1) := by
      rw [pow_succ]; omega
    rwa [e] at h

end Unidirectional

end MultiBlock

end CSSCode
