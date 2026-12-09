/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.CSSReindex
import FTQCLean.Stabilizer.HGP

/-!
# Planar surface codes and holes

Trivedi, NAT3045 (2026), Part 2, §5.1–§5.3. A planar code on a rectangular patch of the square
lattice with open boundaries is the hypergraph product of two open-boundary repetition codes
(`openRepCheck`), each entering either as it is or transposed. In the product form
`CSSCode.hgp H₁ H₂`, the `X`-checks (vertices) are indexed by `r₁ × n₂`, the `Z`-checks (faces)
by `n₁ × r₂`, and the qubits (edges) by `(n₁ × n₂) ⊕ (r₁ × r₂)`. A direction with smooth
boundaries is a factor `(openRepCheck m)ᵀ` on the vertex side and `openRepCheck m` on the face
side; a direction with rough boundaries carries dangling edges and is the factor
`(openRepCheck m)ᵀ` on the face side.

## Main definitions

* `planarCode m n`: the lattice with `L_x = m + 1`, `L_y = n` vertices, smooth top and bottom
  boundaries and rough left and right boundaries (Example 2 of §5.1).
* `smoothPlanarCode m n`: the lattice with `L_x = m + 1`, `L_y = n + 1` vertices and only smooth
  boundaries (Example 1 of §5.1).
* `planarHoleCode m n S`: the code of `planarCode m n` with the face checks in `S` removed, that
  is, with `|S|` smooth holes, each one missing face (§5.3).

## Main results

* `card_qubits_planarCode`, `numLogical_planarCode`, `distance_planarCode`: the counts of
  Example 2 and the parameters `[[2 L_x L_y + L_x - L_y, 1, min L_x (L_y + 1)]]`;
  for `L_x = L_y = L` this is the `[[2L², 1, L]]` code of §5.2.
* `rank_hgpHX_planarCode`, `rank_hgpHZ_planarCode`: all vertex and face checks are independent.
* `numLogical_smoothPlanarCode`, `rank_hgpHX_smoothPlanarCode`, `rank_hgpHZ_smoothPlanarCode`:
  the all-smooth lattice has `L_x L_y - 1` independent vertex checks and encodes nothing.
* `CSSCode.hgp_transpose_transpose`, `planarCode_self_eq_reindex_dual_surfaceCode`: transposing
  both factors exchanges `X` and `Z`; the code `surfaceCode m` is `planarCode m m` with the roles
  of `X` and `Z` exchanged and the two kinds of qubits swapped.
* `numLogical_planarHoleCode`: `|S|` holes give `|S| + 1` logical qubits (§5.3).
-/

open Matrix

/-! ### Transposing both factors of a hypergraph product -/

section Transpose

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

omit [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂] [DecidableEq r₁] [DecidableEq n₂] in
/-- The `X`-checks of `hgp H₁ᵀ H₂ᵀ` are the `Z`-checks of `hgp H₁ H₂`, with the two blocks of
qubits exchanged. Used for Trivedi, NAT3045 (2026), Part 2, §5. -/
theorem hgpHX_transpose_transpose (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    hgpHX H₁ᵀ H₂ᵀ = (hgpHZ H₁ H₂).submatrix (Equiv.refl _) (Equiv.sumComm _ _) := by
  ext ⟨a, b⟩ (⟨c, d⟩ | ⟨c, d⟩) <;> simp

omit [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂] [DecidableEq n₁] [DecidableEq r₂] in
/-- The `Z`-checks of `hgp H₁ᵀ H₂ᵀ` are the `X`-checks of `hgp H₁ H₂`, with the two blocks of
qubits exchanged. Used for Trivedi, NAT3045 (2026), Part 2, §5. -/
theorem hgpHZ_transpose_transpose (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    hgpHZ H₁ᵀ H₂ᵀ = (hgpHX H₁ H₂).submatrix (Equiv.refl _) (Equiv.sumComm _ _) := by
  ext ⟨a, b⟩ (⟨c, d⟩ | ⟨c, d⟩) <;> simp

/-- Transposing both factors of a hypergraph product exchanges the roles of `X` and `Z`, up to
swapping the two blocks of qubits. Used for Trivedi, NAT3045 (2026), Part 2, §5. -/
theorem CSSCode.hgp_transpose_transpose (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    CSSCode.hgp H₁ᵀ H₂ᵀ = (CSSCode.hgp H₁ H₂).dual.reindex (Equiv.sumComm _ _) := by
  ext y
  · rw [CSSCode.hgp, CSSCode.ofCheck_C_X, hgpHX_transpose_transpose,
      LinearCode.mem_ofGenerator_submatrix]
    rfl
  · rw [CSSCode.hgp, CSSCode.ofCheck_C_Z, hgpHZ_transpose_transpose,
      LinearCode.mem_ofGenerator_submatrix]
    rfl

end Transpose

private theorem openRepCheck_ofCheck_ne_bot (m : ℕ) :
    LinearCode.ofCheck (openRepCheck m) ≠ ⊥ := fun h ↦ by
  have hf := finrank_ofCheck_openRepCheck m
  rw [h, finrank_bot] at hf
  exact zero_ne_one hf

/-! ### Example 2: smooth top and bottom, rough left and right -/

/-- The planar code on `L_x × L_y` vertices with `L_x = m + 1` and `L_y = n`, smooth top and
bottom boundaries and rough left and right boundaries (Trivedi, NAT3045 (2026), Part 2, §5.1,
Example 2). Vertices are `Fin (m + 1) × Fin n`, faces are `Fin m × Fin (n + 1)`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/surface> -/
def planarCode (m n : ℕ) : CSSCode ((Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))) :=
  CSSCode.hgp (openRepCheck m)ᵀ (openRepCheck n)ᵀ

/-- The planar code of Example 2 has `L_x (L_y + 1) + L_y (L_x - 1)` qubits (Trivedi, NAT3045
(2026), Part 2, §5.1, Example 2). -/
theorem card_qubits_planarCode (m n : ℕ) :
    Fintype.card ((Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))) =
      (m + 1) * (n + 1) + n * m := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- All `L_x L_y` vertex checks of the planar code of Example 2 are independent (Trivedi,
NAT3045 (2026), Part 2, §5.1, Example 2). -/
theorem rank_hgpHX_planarCode (m n : ℕ) :
    (hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ).rank = (m + 1) * n := by
  have h := finrank_mul_add_rank_hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ
  rw [transpose_transpose, ofCheck_openRepCheck_transpose_eq_bot, finrank_bot, mul_zero,
    zero_add, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- All `(L_x - 1)(L_y + 1)` face checks of the planar code of Example 2 are independent
(Trivedi, NAT3045 (2026), Part 2, §5.1, Example 2). -/
theorem rank_hgpHZ_planarCode (m n : ℕ) :
    (hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ).rank = m * (n + 1) := by
  have h := finrank_mul_add_rank_hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ
  rw [ofCheck_openRepCheck_transpose_eq_bot, finrank_bot, zero_mul, zero_add, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

/-- The planar code of Example 2 encodes one logical qubit (Trivedi, NAT3045 (2026), Part 2,
§5.1, Example 2). -/
theorem numLogical_planarCode (m n : ℕ) : (planarCode m n).toStabCode.numLogical = 1 := by
  rw [planarCode, CSSCode.numLogical_hgp, transpose_transpose, transpose_transpose,
    ofCheck_openRepCheck_transpose_eq_bot, finrank_bot, finrank_ofCheck_openRepCheck,
    finrank_ofCheck_openRepCheck]
  simp

/-- The `X`-distance of the planar code of Example 2 is `L_x = m + 1` (Trivedi, NAT3045 (2026),
Part 2, §5.2). -/
theorem xDistance_planarCode (m n : ℕ) : (planarCode m n).xDistance = (m + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · have h := CSSCode.xDistance_hgp_le_leftTranspose (openRepCheck m)ᵀ (openRepCheck n)ᵀ
      (by rw [transpose_transpose]; exact openRepCheck_ofCheck_ne_bot n)
    rwa [transpose_transpose, minDist_ofCheck_openRepCheck] at h
  · have h := CSSCode.min_minDist_le_xDistance_hgp (openRepCheck m)ᵀ (openRepCheck n)ᵀ
    rwa [transpose_transpose, ofCheck_openRepCheck_transpose_eq_bot, LinearCode.minDist_bot,
      minDist_ofCheck_openRepCheck, min_top_left] at h

/-- The `Z`-distance of the planar code of Example 2 is `L_y + 1 = n + 1` (Trivedi, NAT3045
(2026), Part 2, §5.2). -/
theorem zDistance_planarCode (m n : ℕ) : (planarCode m n).zDistance = (n + 1 : ℕ) := by
  rw [planarCode, CSSCode.zDistance_hgp_eq_xDistance_swap]
  exact xDistance_planarCode n m

/-- The distance of the planar code of Example 2 is `min L_x (L_y + 1)`; for a square lattice,
`L_x = L_y = L`, it is `L`, and the code is the `[[2L², 1, L]]` code of §5.2 (Trivedi, NAT3045
(2026), Part 2, §5.2). -/
theorem distance_planarCode (m n : ℕ) :
    (planarCode m n).toStabCode.distance = min ((m + 1 : ℕ) : ℕ∞) ((n + 1 : ℕ) : ℕ∞) := by
  rw [CSSCode.distance_toStabCode, xDistance_planarCode, zDistance_planarCode]

/-- The square planar code, `L_x = L_y = L` with `L = m + 1`, is a `[[2L², 1, L]]` code (Trivedi,
NAT3045 (2026), Part 2, §5.1, Example 2, and §5.2). -/
theorem planarCode_square (m : ℕ) :
    Fintype.card ((Fin m × Fin (m + 1)) ⊕ (Fin (m + 1) × Fin (m + 1 + 1))) = 2 * (m + 1) ^ 2 ∧
      (planarCode m (m + 1)).toStabCode.numLogical = 1 ∧
      (planarCode m (m + 1)).toStabCode.distance = (m + 1 : ℕ) := by
  refine ⟨?_, numLogical_planarCode m (m + 1), ?_⟩
  · rw [card_qubits_planarCode]
    ring
  · rw [distance_planarCode, min_eq_left (by exact_mod_cast Nat.le_succ (m + 1))]

/-- The surface code `surfaceCode m` is the planar code of Example 2 with `L_x = m + 1` and
`L_y = m`, with the roles of `X` and `Z` exchanged and the two kinds of qubits swapped (Trivedi,
NAT3045 (2026), Part 2, §5.1). -/
theorem planarCode_self_eq_reindex_dual_surfaceCode (m : ℕ) :
    planarCode m m = (surfaceCode m).dual.reindex (Equiv.sumComm _ _) :=
  CSSCode.hgp_transpose_transpose _ _

/-! ### Example 1: only smooth boundaries -/

/-- The planar code on `L_x × L_y` vertices with `L_x = m + 1`, `L_y = n + 1` and only smooth
boundaries (Trivedi, NAT3045 (2026), Part 2, §5.1, Example 1). Vertices are
`Fin (m + 1) × Fin (n + 1)`, faces are `Fin m × Fin n`. -/
def smoothPlanarCode (m n : ℕ) : CSSCode ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :=
  CSSCode.hgp (openRepCheck m)ᵀ (openRepCheck n)

/-- The all-smooth lattice has `L_x (L_y - 1) + L_y (L_x - 1)` qubits (Trivedi, NAT3045 (2026),
Part 2, §5.1, Example 1). -/
theorem card_qubits_smoothPlanarCode (m n : ℕ) :
    Fintype.card ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) =
      (m + 1) * n + (n + 1) * m := by
  simp [mul_comm, add_comm]

/-- The vertex checks of the all-smooth lattice have rank `L_x L_y - 1` (Trivedi, NAT3045
(2026), Part 2, §5.1, Example 1). -/
theorem rank_hgpHX_smoothPlanarCode (m n : ℕ) :
    (hgpHX (openRepCheck m)ᵀ (openRepCheck n)).rank + 1 = (m + 1) * (n + 1) := by
  have h := finrank_mul_add_rank_hgpHX (openRepCheck m)ᵀ (openRepCheck n)
  rw [transpose_transpose, finrank_ofCheck_openRepCheck, finrank_ofCheck_openRepCheck,
    Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- The `(L_x - 1)(L_y - 1)` face checks of the all-smooth lattice are independent (Trivedi,
NAT3045 (2026), Part 2, §5.1, Example 1). -/
theorem rank_hgpHZ_smoothPlanarCode (m n : ℕ) :
    (hgpHZ (openRepCheck m)ᵀ (openRepCheck n)).rank = m * n := by
  have h := finrank_mul_add_rank_hgpHZ (openRepCheck m)ᵀ (openRepCheck n)
  rw [ofCheck_openRepCheck_transpose_eq_bot, finrank_bot, zero_mul, zero_add, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

/-- The all-smooth lattice encodes no logical qubit: its code space is one-dimensional (Trivedi,
NAT3045 (2026), Part 2, §5.1, Example 1). -/
theorem numLogical_smoothPlanarCode (m n : ℕ) :
    (smoothPlanarCode m n).toStabCode.numLogical = 0 := by
  rw [smoothPlanarCode, CSSCode.numLogical_hgp, transpose_transpose,
    ofCheck_openRepCheck_transpose_eq_bot, finrank_bot, ofCheck_openRepCheck_transpose_eq_bot,
    finrank_bot]
  simp

/-! ### Holes -/

/-- Removing rows from a matrix with independent rows keeps them independent.
Used for Trivedi, NAT3045 (2026), Part 2, §5. -/
private theorem rank_submatrix_subtype_of_rank_eq {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    (A : Matrix ρ ι F2) (hA : A.rank = Fintype.card ρ) (p : ρ → Prop) [DecidablePred p] :
    (A.submatrix (Subtype.val : {r // p r} → ρ) id).rank = Fintype.card {r // p r} := by
  have hli : LinearIndependent F2 A.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row,
      hA]
  exact (hli.comp _ Subtype.val_injective).rank_matrix

/-- The checks of `planarCode m n` after removing the face checks in `S`.
Used for Trivedi, NAT3045 (2026), Part 2, §5. -/
private theorem hgpHX_mul_submatrix_hgpHZ_transpose (m n : ℕ) (S : Finset (Fin m × Fin (n + 1))) :
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ *
      ((hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
        (Subtype.val : {p // p ∉ S} → Fin m × Fin (n + 1)) id)ᵀ = 0 := by
  ext i j
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose (openRepCheck m)ᵀ
    (openRepCheck n)ᵀ) i) j.1
  simpa [Matrix.mul_apply] using h

/-- The planar code of Example 2 with the face checks in `S` removed: each removed face is a
smooth hole with `a_x = a_y = 0` in the notation of §5.3, which removes no qubit and no vertex
check (Trivedi, NAT3045 (2026), Part 2, §5.3). -/
def planarHoleCode (m n : ℕ) (S : Finset (Fin m × Fin (n + 1))) :
    CSSCode ((Fin m × Fin n) ⊕ (Fin (m + 1) × Fin (n + 1))) :=
  CSSCode.ofCheck (hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ)
    ((hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ).submatrix
      (Subtype.val : {p // p ∉ S} → Fin m × Fin (n + 1)) id)
    (hgpHX_mul_submatrix_hgpHZ_transpose m n S)

/-- With no hole the code is the planar code of Example 2.
Used for Trivedi, NAT3045 (2026), Part 2, §5. -/
theorem planarHoleCode_empty (m n : ℕ) : planarHoleCode m n ∅ = planarCode m n := by
  ext y
  · rfl
  · rw [planarHoleCode, planarCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, CSSCode.ofCheck_C_Z]
    exact LinearCode.mem_ofGenerator_submatrix _
      (Equiv.subtypeUnivEquiv fun _ ↦ Finset.notMem_empty _) (Equiv.refl _)

/-- **Smooth holes.** A lattice with `m` smooth holes, each missing one face, encodes `m + 1`
logical qubits: `n - m_x - m_z = m + 1` (Trivedi, NAT3045 (2026), Part 2, §5.3, with
`a_x = a_y = 0`). -/
theorem numLogical_planarHoleCode (m n : ℕ) (S : Finset (Fin m × Fin (n + 1))) :
    (planarHoleCode m n S).toStabCode.numLogical = S.card + 1 := by
  have h := CSSCode.numLogical_ofCheck_add _ _ (hgpHX_mul_submatrix_hgpHZ_transpose m n S)
  have hZ := rank_submatrix_subtype_of_rank_eq _ (by
    rw [rank_hgpHZ_planarCode, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
    (fun p : Fin m × Fin (n + 1) ↦ p ∉ S)
  rw [rank_hgpHX_planarCode, hZ, card_qubits_planarCode, Fintype.card_subtype_compl,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  have hS : S.card ≤ m * (n + 1) := by simpa using S.card_le_univ
  have hsum : (m + 1) * (n + 1) + n * m = (m + 1) * n + m * (n + 1) + 1 := by ring
  rw [Fintype.card_coe, hsum] at h
  change (planarHoleCode m n S).toStabCode.numLogical + _ + _ = _ at h
  omega
