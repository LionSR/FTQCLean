/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Loss
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.Equivalence
import FTQCLean.Stabilizer.GraphState
import FTQCLean.Stabilizer.HGP

/-!
# Rotated surface codes, XZZX surface codes, and the Bravyi–Terhal–Poulin 2D tradeoffs

This module formalizes three foundational results in two-dimensional topological quantum error
correction:

1. **Rotated surface code family `[[(2m + 1)², 1, 2m + 1]]`** (Bombín–Martin-Delgado 2007;
   Tomita–Svore 2014): for every `m : ℕ`, we construct the rotated surface code on the
   `(2m + 1) × (2m + 1)` square lattice with `(2m + 2) * m` `X`-checks and `(2m + 2) * m`
   `Z`-checks (weight `4` in the bulk and weight `2` on the boundaries, qubit degree `≤ 2` per
   type). We prove exact CSS orthogonality `HX * HZᵀ = 0`, full row rank of `HX` and `HZ` (hence
   exact `k = 1`), and exact distances `d_X = d_Z = d = 2m + 1` for all `m : ℕ` via row/column
   homology equivalence and exact `90°` rotational duality.
2. **XZZX surface code `[[(2m + 1)², 1, 2m + 1]]` and biased-noise 1D decoupling** (Bonilla
   Ataides, Tuckett, Bartlett, Flammia, and Brown, *Nature Communications* 12, 2172 (2021),
   `arXiv:2009.07851`): applying single-qubit Hadamard gates on the odd checkerboard sublattice
   `(r + c) % 2 = 1` produces a local-Clifford equivalent stabilizer code whose every bulk
   stabilizer is the identical translation-invariant `XZZX` plaquette (`X` on `(r, c)` and
   `(r + 1, c + 1)`, `Z` on `(r, c + 1)` and `(r + 1, c)`). Under pure-`Z` errors `Pauli.ofZ z`
   (and symmetrically under pure-`X` errors `Pauli.ofX x`), the syndrome decouples completely
   across the `4m + 1` diagonals `r - c = const` (resp. anti-diagonals `r + c = const`) into
   independent 1D repetition codes: every off-diagonal is pinned by a weight-1 boundary check,
   while the main diagonal hosts the unique nontrivial pure-`Z` logical operator of weight
   `2m + 1` (and zero nontrivial pure-`Z` stabilizers exist).
3. **Bravyi–Terhal–Poulin (BPT) 2D local stabilizer code tradeoffs** (Bravyi–Terhal 2009,
   `0810.1983`; Bravyi–Poulin–Terhal 2010, `0909.5200`; Gottesman Ch. 19): for any 2D spatially
   local stabilizer code `S` on `Fin L × Fin L` with interaction range `r ≥ 1`, we prove:
   * the stabilizer erasure Singleton bound `S.numLogical ≤ C.card` for any `A ∪ B ∪ C = univ`
     with `A` and `B` correctable erasures,
   * the separated-union lemma and the BPT expansion lemma (`M₁` and a width-`r` collar `M₂`
     correctable imply `M₁ ∪ M₂` correctable),
   * the **Bravyi–Terhal distance bound** `S.distance ≤ r * L` whenever `1 ≤ S.numLogical`,
   * the **Bravyi–Poulin–Terhal tradeoff** `S.numLogical * d ^ 2 ≤ 500 * r ^ 4 * L ^ 2` for every
     `L, d : ℕ` with `S.DistGE d`,
   and verify that both `rotatedSurfaceCode m` and `xzzxSurfaceCode m` satisfy `IsLocal2D _ 2`.

## Main definitions

* `gridRot90`, `rotHX`, `rotHZ`, `rotatedSurfaceCode`: the rotated surface code family
  `[[(2m + 1)², 1, 2m + 1]]`.
* `rotXLog`, `rotZLog`, `rotZRow`: explicit logical `X`/`Z` string representatives.
* `oddCheckerboard`, `checkerboardH`, `xzzxSurfaceCode`, `xzzxGenerators`, `bulkCheckIdx`:
  the XZZX surface code obtained by checkerboard Hadamard conjugation.
* `xzzxZDiag`, `xzzxMainDiag`, `xzzxAntiDiag`: diagonal decoupling index and the unique pure-`Z`
  and pure-`X` logical strings of the XZZX surface code.
* `BPT.IsLocal2D`, `BPT.IsSeparated`: 2D interaction range and spatial separation on
  `Fin L × Fin L`.

## Main statements

* `rotHX_mul_rotHZ_transpose`: exact CSS orthogonality `rotHX m * (rotHZ m)ᵀ = 0`.
* `rowWeightLe_rotHX`, `colWeightLe_rotHX`, `rowWeightLe_rotHZ`, `colWeightLe_rotHZ`:
  exact LDPC weight bounds (check weight `≤ 4`, per-type qubit degree `≤ 2`).
* `rank_rotHX`, `rank_rotHZ`, `rotatedSurfaceCode_numLogical`: exact `k = 1` for all `m : ℕ`.
* `rotatedSurfaceCode_xDistance`, `rotatedSurfaceCode_zDistance`, `rotatedSurfaceCode_distance`:
  exact `d_X = d_Z = d = 2 * m + 1` for all `m : ℕ`.
* `xzzxSurfaceCode_isEquivalent`, `xzzxSurfaceCode_numLogical`, `xzzxSurfaceCode_distance`:
  local-Clifford equivalence and exact `[[(2m + 1)², 1, 2m + 1]]` parameters for the XZZX code.
* `xzzxGenerators_bulk`, `xzzx_pureZ_syndrome_bulk`, `xzzx_pureZ_syndrome_decouples`,
  `xzzxSurfaceCode_pureZ_normalizer_iff`, `xzzxSurfaceCode_pureZ_mem_iff`,
  `xzzxSurfaceCode_pureX_normalizer_iff`, `xzzxSurfaceCode_pureX_mem_iff`:
  identical `XZZX` bulk plaquettes and pure-bias 1D repetition decoupling.
* `BPT.numLogical_le_card_of_correctsErasure`, `BPT.correctsErasure_union_of_separated`,
  `BPT.correctsErasure_union_of_collar`, `BPT.correctsErasure_square`:
  erasure Singleton bound, separated union, expansion lemma, and concentric collar induction.
* `BPT.bpt_distance_le`, `BPT.bpt_tradeoff`, `BPT.bpt_tradeoff_card`:
  Bravyi–Terhal `d ≤ r * L` and Bravyi–Poulin–Terhal `k * d² ≤ 500 * r⁴ * L²`.
* `rotatedSurfaceCode_isLocal2D`, `xzzxSurfaceCode_isLocal2D`: 2D range-`2` locality of both
  surface-code families.
-/

open Finset Matrix Module

/-! ## Helper lemmas -/

private theorem enat_le_of_forall_natCast_le {a b : ℕ∞}
    (h : ∀ d : ℕ, (d : ℕ∞) ≤ a → (d : ℕ∞) ≤ b) : a ≤ b := by
  cases b with
  | top => exact le_top
  | coe n =>
    cases a with
    | top =>
      have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := h (n + 1) le_top
      exact absurd (Nat.cast_le.1 h1) (by omega)
    | coe m => exact h m le_rfl

private theorem enat_eq_of_forall_natCast_le_iff {a b : ℕ∞}
    (h : ∀ d : ℕ, (d : ℕ∞) ≤ a ↔ (d : ℕ∞) ≤ b) : a = b :=
  le_antisymm (enat_le_of_forall_natCast_le fun d hd => (h d).1 hd)
    (enat_le_of_forall_natCast_le fun d hd => (h d).2 hd)

private theorem rank_submatrix_equiv {K m n m' n' : Type*} [Field K] [Finite n] [Finite n']
    (H : Matrix m n K) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (H.submatrix e₁ e₂).rank = H.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le H e₁ e₂) ?_
  have h := Matrix.rank_submatrix_le (H.submatrix e₁ e₂) e₁.symm e₂.symm
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h
  exact h

/-! ## Part 1: Rotated Surface Code Family `[[(2m + 1)², 1, 2m + 1]]` -/

section RotatedSurfaceCode

/-- The `90°` counterclockwise rotation of the `(2m + 1) × (2m + 1)` qubit grid, sending
`(r, c) ↦ (c, 2m - r)`. -/
def gridRot90 (m : ℕ) :
    (Fin (2 * m + 1) × Fin (2 * m + 1)) ≃ (Fin (2 * m + 1) × Fin (2 * m + 1)) where
  toFun p := (p.2, p.1.rev)
  invFun p := (p.2.rev, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp] theorem gridRot90_apply (m : ℕ) (r c : Fin (2 * m + 1)) :
    gridRot90 m (r, c) = (c, r.rev) :=
  rfl

@[simp] theorem gridRot90_symm_apply (m : ℕ) (r c : Fin (2 * m + 1)) :
    (gridRot90 m).symm (r, c) = (c.rev, r) :=
  rfl

/-- Row indicator of the `a`-th row band of `X`-checks: covers `{0}` for `a = 0` (top boundary),
`{a - 1, a}` for `1 ≤ a ≤ 2m` (bulk), and `{2m}` for `a = 2m + 1` (bottom boundary). -/
def rotXRowInd (m : ℕ) (a : Fin (2 * m + 2)) (r : Fin (2 * m + 1)) : F2 :=
  if r.val = a.val ∨ r.val + 1 = a.val then 1 else 0

/-- Column indicator of the `(a, j)`-th `X`-check: covers `{c₀, c₀ + 1}` where
`c₀ = 2 * j + (a + 1) % 2`. -/
def rotXColInd (m : ℕ) (a : Fin (2 * m + 2)) (j : Fin m) (c : Fin (2 * m + 1)) : F2 :=
  let c₀ := 2 * j.val + (a.val + 1) % 2
  if c.val = c₀ ∨ c.val = c₀ + 1 then 1 else 0

/-- The `X`-parity-check matrix of the rotated surface code of distance `2m + 1`.
Rows are indexed by `(a, j) : Fin (2m + 2) × Fin m`: `a = 0` gives the `m` top weight-2 boundary
checks, `1 ≤ a ≤ 2m` gives the `2m²` bulk weight-4 plaquettes, and `a = 2m + 1` gives the `m`
bottom weight-2 boundary checks. -/
def rotHX (m : ℕ) :
    Matrix (Fin (2 * m + 2) × Fin m) (Fin (2 * m + 1) × Fin (2 * m + 1)) F2 :=
  Matrix.of fun (a, j) (r, c) => rotXRowInd m a r * rotXColInd m a j c

/-- The `Z`-parity-check matrix of the rotated surface code of distance `2m + 1`, obtained from
`rotHX m` by `90°` grid rotation `gridRot90 m`. -/
def rotHZ (m : ℕ) :
    Matrix (Fin (2 * m + 2) × Fin m) (Fin (2 * m + 1) × Fin (2 * m + 1)) F2 :=
  (rotHX m).submatrix id (gridRot90 m)

theorem rotHX_apply (m : ℕ) (a : Fin (2 * m + 2)) (j : Fin m) (r c : Fin (2 * m + 1)) :
    rotHX m (a, j) (r, c) = rotXRowInd m a r * rotXColInd m a j c :=
  rfl

theorem rotHZ_apply (m : ℕ) (b : Fin (2 * m + 2)) (i : Fin m) (r c : Fin (2 * m + 1)) :
    rotHZ m (b, i) (r, c) = rotXRowInd m b c * rotXColInd m b i r.rev :=
  rfl

/-- Applying `gridRot90 m` twice (a `180°` rotation) preserves `rotHX m` up to reversing the check
indices `(a, j) ↦ (a.rev, j.rev)`. -/
theorem rotHX_comp_rot180 (m : ℕ) (a : Fin (2 * m + 2)) (j : Fin m) (r c : Fin (2 * m + 1)) :
    rotHX m (a, j) (r.rev, c.rev) = rotHX m (a.rev, j.rev) (r, c) := by
  simp only [rotHX_apply, rotXRowInd, rotXColInd, Fin.val_rev]
  have hr : (2 * m + 1 - (r.val + 1) = a.val ∨ 2 * m + 1 - (r.val + 1) + 1 = a.val) ↔
      (r.val = 2 * m + 2 - (a.val + 1) ∨ r.val + 1 = 2 * m + 2 - (a.val + 1)) := by omega
  have hc : (2 * m + 1 - (c.val + 1) = 2 * j.val + (a.val + 1) % 2 ∨
      2 * m + 1 - (c.val + 1) = 2 * j.val + (a.val + 1) % 2 + 1) ↔
      (c.val = 2 * (m - (j.val + 1)) + (2 * m + 2 - (a.val + 1) + 1) % 2 ∨
      c.val = 2 * (m - (j.val + 1)) + (2 * m + 2 - (a.val + 1) + 1) % 2 + 1) := by omega
  simp only [hr, hc]

/-- `rotHZ m` reindexed by `gridRot90 m` is `rotHX m` with reversed check indices. -/
theorem rotHZ_submatrix_gridRot90 (m : ℕ) :
    (rotHZ m).submatrix id (gridRot90 m) =
      (rotHX m).submatrix (Prod.map Fin.rev Fin.rev) id := by
  ext ⟨a, j⟩ ⟨r, c⟩
  simp only [Matrix.submatrix_apply, id_eq, Prod.map_apply, rotHZ, gridRot90_apply]
  exact rotHX_comp_rot180 m a j r c

/-! ### CSS orthogonality `rotHX * rotHZᵀ = 0` -/

/-- A 1D sum `∑ c, rotXColInd m a j c * rotXRowInd m b c` vanishes whenever `(a + b) % 2 = 0`. -/
private theorem sum_rotXColInd_mul_rotXRowInd_eq_zero_of_even (m : ℕ)
    (a b : Fin (2 * m + 2)) (j : Fin m) (hpar : (a.val + b.val) % 2 = 0) :
    ∑ c : Fin (2 * m + 1), rotXColInd m a j c * rotXRowInd m b c = 0 := by
  set c₀ := 2 * j.val + (a.val + 1) % 2 with hc₀_def
  have hc₀_lt : c₀ < 2 * m + 1 := by omega
  have hc₁_lt : c₀ + 1 < 2 * m + 1 := by omega
  let f₀ : Fin (2 * m + 1) := ⟨c₀, hc₀_lt⟩
  let f₁ : Fin (2 * m + 1) := ⟨c₀ + 1, hc₁_lt⟩
  have hne : f₀ ≠ f₁ := fun h => by
    have hv := congrArg Fin.val h
    simp only [f₀, f₁] at hv
    omega
  have hterm : ∀ c : Fin (2 * m + 1), c ≠ f₀ → c ≠ f₁ →
      rotXColInd m a j c * rotXRowInd m b c = 0 := by
    intro c h0 h1
    have h0' : c.val ≠ c₀ := fun h => h0 (Fin.ext h)
    have h1' : c.val ≠ c₀ + 1 := fun h => h1 (Fin.ext h)
    simp [rotXColInd, ← hc₀_def, h0', h1']
  have hsum : ∑ c : Fin (2 * m + 1), rotXColInd m a j c * rotXRowInd m b c =
      rotXColInd m a j f₀ * rotXRowInd m b f₀ + rotXColInd m a j f₁ * rotXRowInd m b f₁ := by
    rw [← Finset.sum_subset (s₁ := {f₀, f₁}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro c _ hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      exact hterm c hc.1 hc.2
  rw [hsum]
  have hcol0 : rotXColInd m a j f₀ = 1 := by simp [rotXColInd, f₀, ← hc₀_def]
  have hcol1 : rotXColInd m a j f₁ = 1 := by simp [rotXColInd, f₁, ← hc₀_def]
  rw [hcol0, hcol1, one_mul, one_mul]
  have hiff : (c₀ = b.val ∨ c₀ + 1 = b.val) ↔ (c₀ + 1 = b.val ∨ c₀ + 1 + 1 = b.val) := by omega
  simp only [rotXRowInd, f₀, f₁, hiff, F2.add_self]

/-- A 1D sum `∑ r, rotXRowInd m a r * rotXColInd m b i r.rev` vanishes whenever
`(a + b) % 2 = 1`. -/
private theorem sum_rotXRowInd_mul_rotXColInd_rev_eq_zero_of_odd (m : ℕ)
    (a b : Fin (2 * m + 2)) (i : Fin m) (hpar : (a.val + b.val) % 2 = 1) :
    ∑ r : Fin (2 * m + 1), rotXRowInd m a r * rotXColInd m b i r.rev = 0 := by
  rw [Fintype.sum_equiv (Equiv.ofBijective Fin.rev Fin.rev_bijective) _
    (fun r => rotXColInd m b i r * rotXRowInd m a.rev r)]
  · have hpar' : (b.val + a.rev.val) % 2 = 0 := by rw [Fin.val_rev]; omega
    exact sum_rotXColInd_mul_rotXRowInd_eq_zero_of_even m b a.rev i hpar'
  · intro r
    rw [mul_comm]
    congr 1
    simp only [rotXRowInd, Fin.val_rev]
    have hiff : (r.val = a.val ∨ r.val + 1 = a.val) ↔
        (2 * m + 1 - (r.val + 1) = 2 * m + 2 - (a.val + 1) ∨
          2 * m + 1 - (r.val + 1) + 1 = 2 * m + 2 - (a.val + 1)) := by omega
    simp [hiff]

/-- Exact CSS orthogonality for the rotated surface code: `rotHX m * (rotHZ m)ᵀ = 0` for all
`m : ℕ`. -/
theorem rotHX_mul_rotHZ_transpose (m : ℕ) : rotHX m * (rotHZ m)ᵀ = 0 := by
  ext ⟨a, j⟩ ⟨b, i⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_prod_type,
    rotHX_apply, rotHZ_apply]
  have hfac : ∑ r : Fin (2 * m + 1), ∑ c : Fin (2 * m + 1),
      rotXRowInd m a r * rotXColInd m a j c * (rotXRowInd m b c * rotXColInd m b i r.rev) =
      (∑ r : Fin (2 * m + 1), rotXRowInd m a r * rotXColInd m b i r.rev) *
        (∑ c : Fin (2 * m + 1), rotXColInd m a j c * rotXRowInd m b c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hfac]
  rcases Nat.mod_two_eq_zero_or_one (a.val + b.val) with h0 | h1
  · rw [sum_rotXColInd_mul_rotXRowInd_eq_zero_of_even m a b j h0, mul_zero]
  · rw [sum_rotXRowInd_mul_rotXColInd_rev_eq_zero_of_odd m a b i h1, zero_mul]

/-- The rotated surface CSS code of distance `2m + 1` on `(2m + 1)²` qubits
(Bombín–Martin-Delgado 2007; Tomita–Svore 2014). -/
def rotatedSurfaceCode (m : ℕ) : CSSCode (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  CSSCode.ofCheck (rotHX m) (rotHZ m) (rotHX_mul_rotHZ_transpose m)

/-- The rotated surface code of distance `2m + 1` uses exactly `(2m + 1)²` physical qubits. -/
theorem rotatedSurfaceCode_card (m : ℕ) :
    Fintype.card (Fin (2 * m + 1) × Fin (2 * m + 1)) = (2 * m + 1) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin, sq]

/-! ### LDPC sparsity: check weights `≤ 4` and per-type qubit degrees `≤ 2` -/

/-- Every `X`-check of `rotatedSurfaceCode m` has weight at most `4` (`4` in the bulk, `2` on the
top and bottom boundaries). -/
theorem rowWeightLe_rotHX (m : ℕ) : (rotHX m).RowWeightLe 4 := by
  rintro ⟨a, j⟩
  set c₀ := 2 * j.val + (a.val + 1) % 2 with hc₀_def
  let rows : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter fun r => r.val = a.val ∨ r.val + 1 = a.val
  let cols : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter fun c => c.val = c₀ ∨ c.val = c₀ + 1
  have hsub : (Finset.univ.filter fun p : Fin (2 * m + 1) × Fin (2 * m + 1) =>
      (rotHX m).row (a, j) p ≠ 0) ⊆ rows ×ˢ cols := by
    intro ⟨r, c⟩ hp
    have hp' := (Finset.mem_filter.1 hp).2
    simp only [Matrix.row_apply, rotHX_apply, ne_eq, mul_eq_zero, not_or] at hp'
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    · by_contra h; exact hp'.1 (by simp [rotXRowInd, h])
    · by_contra h; exact hp'.2 (by simp [rotXColInd, ← hc₀_def, h])
  have hrows : rows.card ≤ 2 := by
    let s : Finset ℕ := {a.val, a.val - 1}
    have hinj : ∀ r ∈ rows, r.val ∈ s := by
      intro r hr
      simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      omega
    calc rows.card = (rows.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ s.card := Finset.card_le_card (Finset.image_subset_iff.2 hinj)
      _ ≤ 2 := Finset.card_le_two
  have hcols : cols.card ≤ 2 := by
    let s : Finset ℕ := {c₀, c₀ + 1}
    have hinj : ∀ c ∈ cols, c.val ∈ s := by
      intro c hc
      simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp only [s, Finset.mem_insert, Finset.mem_singleton]
      exact hc
    calc cols.card = (cols.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ s.card := Finset.card_le_card (Finset.image_subset_iff.2 hinj)
      _ ≤ 2 := Finset.card_le_two
  calc hammingNorm ((rotHX m).row (a, j))
      ≤ (rows ×ˢ cols).card := Finset.card_le_card hsub
    _ = rows.card * cols.card := Finset.card_product _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul hrows hcols
    _ = 4 := rfl

/-- Every qubit participates in at most `2` `X`-checks of `rotatedSurfaceCode m`. -/
theorem colWeightLe_rotHX (m : ℕ) : (rotHX m).ColWeightLe 2 := by
  rintro ⟨r, c⟩
  let S : Finset (Fin (2 * m + 2) × Fin m) :=
    Finset.univ.filter fun p => (rotHX m).col (r, c) p ≠ 0
  have hinj : Set.InjOn Prod.fst (S : Set (Fin (2 * m + 2) × Fin m)) := by
    rintro ⟨a₁, j₁⟩ h₁ ⟨a₂, j₂⟩ h₂ (rfl : a₁ = a₂)
    have h₁' := (Finset.mem_filter.1 (Finset.mem_coe.1 h₁)).2
    have h₂' := (Finset.mem_filter.1 (Finset.mem_coe.1 h₂)).2
    simp only [Matrix.col_apply, rotHX_apply, ne_eq, mul_eq_zero, not_or] at h₁' h₂'
    have hc₁ : c.val = 2 * j₁.val + (a₁.val + 1) % 2 ∨
        c.val = 2 * j₁.val + (a₁.val + 1) % 2 + 1 := by
      by_contra h; exact h₁'.2 (by simp [rotXColInd, h])
    have hc₂ : c.val = 2 * j₂.val + (a₁.val + 1) % 2 ∨
        c.val = 2 * j₂.val + (a₁.val + 1) % 2 + 1 := by
      by_contra h; exact h₂'.2 (by simp [rotXColInd, h])
    have hj : j₁ = j₂ := Fin.ext (by omega)
    exact Prod.ext rfl hj
  have himg : S.image Prod.fst ⊆ {⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩} := by
    intro a ha
    obtain ⟨⟨a', j⟩, hmem, rfl⟩ := Finset.mem_image.1 ha
    have hmem' := (Finset.mem_filter.1 hmem).2
    simp only [Matrix.col_apply, rotHX_apply, ne_eq, mul_eq_zero, not_or] at hmem'
    have hr : r.val = a'.val ∨ r.val + 1 = a'.val := by
      by_contra h; exact hmem'.1 (by simp [rotXRowInd, h])
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  calc hammingNorm ((rotHX m).col (r, c))
      = S.card := rfl
    _ = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ({⟨r.val, by omega⟩, ⟨r.val + 1, by omega⟩} : Finset (Fin (2 * m + 2))).card :=
        Finset.card_le_card himg
    _ ≤ 2 := Finset.card_le_two

/-- Every `Z`-check of `rotatedSurfaceCode m` has weight at most `4`. -/
theorem rowWeightLe_rotHZ (m : ℕ) : (rotHZ m).RowWeightLe 4 := by
  intro k
  have hrow : (rotHZ m).row k = (rotHX m).row k ∘ gridRot90 m := rfl
  rw [hrow, hammingNorm_comp_equiv]
  exact rowWeightLe_rotHX m k

/-- Every qubit participates in at most `2` `Z`-checks of `rotatedSurfaceCode m`. -/
theorem colWeightLe_rotHZ (m : ℕ) : (rotHZ m).ColWeightLe 2 := fun q =>
  colWeightLe_rotHX m (gridRot90 m q)

/-- Every qubit has `X`-check degree at most `4`. -/
theorem colWeightLe_rotHX_four (m : ℕ) : (rotHX m).ColWeightLe 4 :=
  (colWeightLe_rotHX m).mono (by omega)

/-- Every qubit has `Z`-check degree at most `4`. -/
theorem colWeightLe_rotHZ_four (m : ℕ) : (rotHZ m).ColWeightLe 4 :=
  (colWeightLe_rotHZ m).mono (by omega)

/-! ### Full row rank of `rotHX` and `rotHZ`, hence exact `k = 1` -/

/-- The rows of `rotHX m` are linearly independent: `ker (rotHX m)ᵀ = ⊥`. -/
theorem ofCheck_rotHX_transpose_eq_bot (m : ℕ) :
    LinearCode.ofCheck (rotHX m)ᵀ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  rw [LinearCode.mem_ofCheck] at hu
  have hzero : ∀ (j : ℕ) (hj : j < m) (a : Fin (2 * m + 2)), u (a, ⟨j, hj⟩) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hodd : ∀ a : Fin (2 * m + 2), a.val % 2 = 1 → u (a, ⟨j, hj⟩) = 0 := by
        intro a ha
        let r : Fin (2 * m + 1) := ⟨a.val - 1, by omega⟩
        let c : Fin (2 * m + 1) := ⟨2 * j, by omega⟩
        have heq := congrFun hu (r, c)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at heq
        rw [Finset.sum_eq_single (a, ⟨j, hj⟩)] at heq
        · have h1 : rotHX m (a, ⟨j, hj⟩) (r, c) = 1 := by
            simp only [rotHX_apply, rotXRowInd, rotXColInd, r, c]
            have h1a : a.val - 1 = a.val ∨ a.val - 1 + 1 = a.val := by omega
            have h1b : (a.val + 1) % 2 = 0 := by omega
            simp [h1a, h1b]
          simpa [h1] using heq
        · rintro ⟨a', j'⟩ _ hne
          by_cases hval : rotHX m (a', j') (r, c) = 0
          · simp [hval]
          · simp only [rotHX_apply, mul_eq_zero, not_or] at hval
            have hr' : r.val = a'.val ∨ r.val + 1 = a'.val := by
              by_contra h; exact hval.1 (by simp [rotXRowInd, h])
            have hc' : c.val = 2 * j'.val + (a'.val + 1) % 2 ∨
                c.val = 2 * j'.val + (a'.val + 1) % 2 + 1 := by
              by_contra h; exact hval.2 (by simp [rotXColInd, h])
            dsimp only [r, c] at hr' hc'
            rcases hr' with hre | hro
            · have hjlt : j'.val < j := by omega
              rw [ih j'.val hjlt j'.isLt a', mul_zero]
            · exfalso
              have ha' : a' = a := Fin.ext (by omega)
              have hj' : j' = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
              exact hne (Prod.ext ha' hj')
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      intro a
      rcases Nat.mod_two_eq_zero_or_one a.val with heven | hodd'
      · let r : Fin (2 * m + 1) := ⟨a.val, by omega⟩
        let c : Fin (2 * m + 1) := ⟨2 * j + 1, by omega⟩
        have heq := congrFun hu (r, c)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at heq
        rw [Finset.sum_eq_single (a, ⟨j, hj⟩)] at heq
        · have h1 : rotHX m (a, ⟨j, hj⟩) (r, c) = 1 := by
            simp only [rotHX_apply, rotXRowInd, rotXColInd, r, c]
            have h1b : (a.val + 1) % 2 = 1 := by omega
            simp [h1b]
          simpa [h1] using heq
        · rintro ⟨a', j'⟩ _ hne
          by_cases hval : rotHX m (a', j') (r, c) = 0
          · simp [hval]
          · simp only [rotHX_apply, mul_eq_zero, not_or] at hval
            have hr' : r.val = a'.val ∨ r.val + 1 = a'.val := by
              by_contra h; exact hval.1 (by simp [rotXRowInd, h])
            have hc' : c.val = 2 * j'.val + (a'.val + 1) % 2 ∨
                c.val = 2 * j'.val + (a'.val + 1) % 2 + 1 := by
              by_contra h; exact hval.2 (by simp [rotXColInd, h])
            dsimp only [r, c] at hr' hc'
            rcases hr' with hre | hro
            · exfalso
              have ha' : a' = a := Fin.ext (by omega)
              have hj' : j' = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
              exact hne (Prod.ext ha' hj')
            · have hj'eq : j' = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
              rw [hj'eq, hodd a' (by omega), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · exact hodd a hodd'
  funext ⟨a, j⟩
  exact hzero j.val j.isLt a

/-- `rotHX m` has full row rank `(2m + 2) * m`. -/
theorem rank_rotHX (m : ℕ) : (rotHX m).rank = (2 * m + 2) * m := by
  have h := LinearCode.finrank_ofCheck_add_rank (rotHX m)ᵀ
  rw [ofCheck_rotHX_transpose_eq_bot, finrank_bot, zero_add, Matrix.rank_transpose,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- `rotHZ m` has full row rank `(2m + 2) * m`. -/
theorem rank_rotHZ (m : ℕ) : (rotHZ m).rank = (2 * m + 2) * m :=
  (rank_submatrix_equiv (rotHX m) (Equiv.refl _) (gridRot90 m)).trans (rank_rotHX m)

/-- The rotated surface code `rotatedSurfaceCode m` encodes exactly `k = 1` logical qubit for
every `m : ℕ`. -/
theorem rotatedSurfaceCode_numLogical (m : ℕ) :
    (rotatedSurfaceCode m).toStabCode.numLogical = 1 := by
  have h := CSSCode.numLogical_ofCheck_add (rotHX m) (rotHZ m) (rotHX_mul_rotHZ_transpose m)
  rw [rank_rotHX, rank_rotHZ, rotatedSurfaceCode_card] at h
  change (rotatedSurfaceCode m).toStabCode.numLogical + (2 * m + 2) * m + (2 * m + 2) * m =
    (2 * m + 1) ^ 2 at h
  have hpoly : 1 + (2 * m + 2) * m + (2 * m + 2) * m = (2 * m + 1) ^ 2 := by ring
  omega

/-! ### Exact logical strings and distances `d_X = d_Z = d = 2m + 1` -/

/-- The horizontal `Z`-string along row `r₀`. -/
def rotZRow (m : ℕ) (r₀ : Fin (2 * m + 1)) : (Fin (2 * m + 1) × Fin (2 * m + 1)) → F2 :=
  fun p => if p.1 = r₀ then 1 else 0

/-- Canonical logical `Z` string: the top horizontal row `r = 0`. -/
def rotZLog (m : ℕ) : (Fin (2 * m + 1) × Fin (2 * m + 1)) → F2 :=
  rotZRow m 0

/-- Canonical logical `X` string: the left vertical column `c = 0`. -/
def rotXLog (m : ℕ) : (Fin (2 * m + 1) × Fin (2 * m + 1)) → F2 :=
  fun p => if p.2 = 0 then 1 else 0

theorem rotXLog_eq_rotZLog_comp (m : ℕ) :
    rotXLog m = rotZLog m ∘ gridRot90 m := by
  funext ⟨r, c⟩
  rfl

/-- Every horizontal row `rotZRow m r₀` commutes with every `X`-check. -/
theorem rotHX_mulVec_rotZRow (m : ℕ) (r₀ : Fin (2 * m + 1)) :
    rotHX m *ᵥ rotZRow m r₀ = 0 := by
  funext ⟨a, j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, rotHX_apply, rotZRow,
    Pi.zero_apply]
  rw [Finset.sum_eq_single r₀]
  · simp only [↓reduceIte, mul_one]
    rw [← Finset.mul_sum]
    set c₀ := 2 * j.val + (a.val + 1) % 2 with hc₀_def
    let f₀ : Fin (2 * m + 1) := ⟨c₀, by omega⟩
    let f₁ : Fin (2 * m + 1) := ⟨c₀ + 1, by omega⟩
    have hne : f₀ ≠ f₁ := fun h => by
      have hv := congrArg Fin.val h
      simp only [f₀, f₁] at hv
      omega
    have hcol : ∑ c : Fin (2 * m + 1), rotXColInd m a j c = 0 := by
      rw [← Finset.sum_subset (s₁ := {f₀, f₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
        have h0 : rotXColInd m a j f₀ = 1 := by simp [rotXColInd, f₀, ← hc₀_def]
        have h1 : rotXColInd m a j f₁ = 1 := by simp [rotXColInd, f₁, ← hc₀_def]
        rw [h0, h1, F2.add_self]
      · intro c _ hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        have h0' : c.val ≠ c₀ := fun h => hc.1 (Fin.ext h)
        have h1' : c.val ≠ c₀ + 1 := fun h => hc.2 (Fin.ext h)
        simp [rotXColInd, ← hc₀_def, h0', h1']
    rw [hcol, mul_zero]
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ => by simp [hr]
  · intro h; exact absurd (Finset.mem_univ r₀) h

theorem rotHX_mulVec_rotZLog (m : ℕ) : rotHX m *ᵥ rotZLog m = 0 :=
  rotHX_mulVec_rotZRow m 0

theorem rotHZ_mulVec_rotXLog (m : ℕ) : rotHZ m *ᵥ rotXLog m = 0 := by
  funext k
  have h : (rotHZ m *ᵥ rotXLog m) k = (rotHX m *ᵥ rotZLog m) k := by
    simp only [Matrix.mulVec, dotProduct, rotHZ, Matrix.submatrix_apply, id_eq,
      rotXLog_eq_rotZLog_comp, Function.comp_apply]
    exact Fintype.sum_equiv (gridRot90 m) _ _ fun _ => rfl
  rw [h, rotHX_mulVec_rotZLog]

/-- `rotXLog m` and `rotZLog m` overlap at the unique corner qubit `(0, 0)`. -/
theorem rotXLog_dotProduct_rotZLog (m : ℕ) : rotXLog m ⬝ᵥ rotZLog m = 1 := by
  simp only [dotProduct, Fintype.sum_prod_type, rotXLog, rotZLog, rotZRow]
  rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
  · rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    exact Finset.sum_eq_zero fun c _ => by simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `rotXLog m` has Hamming weight `2m + 1`. -/
theorem hammingNorm_rotXLog (m : ℕ) : hammingNorm (rotXLog m) = 2 * m + 1 := by
  rw [hammingNorm]
  have heq : (Finset.univ.filter fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => rotXLog m p ≠ 0) =
      Finset.univ.image fun r : Fin (2 * m + 1) => (r, (0 : Fin (2 * m + 1))) := by
    ext ⟨r, c⟩
    simp [rotXLog, eq_comm]
  rw [heq, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, Finset.card_fin]

/-- Two adjacent horizontal rows `r` and `r + 1` differ by a sum of `Z`-stabilizer checks. -/
theorem rotZRow_add_succ_mem_C_Z (m : ℕ) (r : ℕ) (hr : r < 2 * m) :
    rotZRow m ⟨r, by omega⟩ + rotZRow m ⟨r + 1, by omega⟩ ∈
      (rotatedSurfaceCode m).C_Z := by
  rw [rotatedSurfaceCode, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  let i₀ : Fin m := ⟨(2 * m - 1 - r) / 2, by omega⟩
  let coeff : Fin (2 * m + 2) × Fin m → F2 :=
    fun p => if p.2 = i₀ ∧ p.1.val % 2 = r % 2 then 1 else 0
  refine ⟨coeff, ?_⟩
  funext ⟨r', c'⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, coeff, rotHZ_apply, Pi.add_apply,
    rotZRow]
  have hsum : ∑ b : Fin (2 * m + 2), ∑ i : Fin m,
      (if i = i₀ ∧ b.val % 2 = r % 2 then (1 : F2) else 0) *
        (rotXRowInd m b c' * rotXColInd m b i r'.rev) =
      ∑ b : Fin (2 * m + 2),
        (if b.val % 2 = r % 2 then rotXRowInd m b c' * rotXColInd m b i₀ r'.rev else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i₀]
    · by_cases hb : b.val % 2 = r % 2 <;> simp [hb]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  rw [hsum]
  let b₀ : Fin (2 * m + 2) :=
    if c'.val % 2 = r % 2 then ⟨c'.val, by omega⟩ else ⟨c'.val + 1, by omega⟩
  have hb₀_par : b₀.val % 2 = r % 2 := by
    simp only [b₀]; split_ifs with h <;> simp <;> omega
  have hb₀_row : rotXRowInd m b₀ c' = 1 := by
    simp only [b₀]; split_ifs <;> simp [rotXRowInd]
  rw [Finset.sum_eq_single b₀]
  · simp only [hb₀_par, ↓reduceIte, hb₀_row, one_mul, rotXColInd, Fin.val_rev, i₀]
    have hiff : (2 * m + 1 - (r'.val + 1) = 2 * ((2 * m - 1 - r) / 2) + (b₀.val + 1) % 2 ∨
        2 * m + 1 - (r'.val + 1) = 2 * ((2 * m - 1 - r) / 2) + (b₀.val + 1) % 2 + 1) ↔
        (r' = ⟨r, by omega⟩ ∨ r' = ⟨r + 1, by omega⟩) := by
      simp only [Fin.ext_iff]
      omega
    simp only [hiff]
    by_cases h1 : r' = ⟨r, by omega⟩
    · simp [h1]
    · by_cases h2 : r' = ⟨r + 1, by omega⟩ <;> simp [h1, h2]
  · intro b _ hbne
    by_cases hpar : b.val % 2 = r % 2
    · simp only [hpar, ↓reduceIte]
      have hrow0 : rotXRowInd m b c' = 0 := by
        simp only [rotXRowInd, ite_eq_right_iff, one_ne_zero, imp_false, not_or]
        have hbne' : b.val ≠ b₀.val := fun h => hbne (Fin.ext h)
        simp only [b₀] at hbne'
        split_ifs at hbne' with hc <;> simp only at hbne' <;> omega
      rw [hrow0, zero_mul]
    · simp [hpar]
  · intro h; exact absurd (Finset.mem_univ b₀) h

/-- Every horizontal row `rotZRow m r₀` is homologically equivalent modulo `C_Z` to `rotZLog m`. -/
theorem rotZRow_add_rotZLog_mem_C_Z (m : ℕ) (r₀ : Fin (2 * m + 1)) :
    rotZRow m r₀ + rotZLog m ∈ (rotatedSurfaceCode m).C_Z := by
  obtain ⟨r, hr⟩ := r₀
  induction r with
  | zero =>
    have : rotZRow m ⟨0, hr⟩ + rotZLog m = 0 := by
      funext p; simp [rotZLog, F2.add_self]
    rw [this]
    exact Submodule.zero_mem _
  | succ r ih =>
    have hprev := ih (by omega)
    have hstep := rotZRow_add_succ_mem_C_Z m r (by omega)
    have heq : rotZRow m ⟨r + 1, hr⟩ + rotZLog m =
        (rotZRow m ⟨r, by omega⟩ + rotZLog m) +
          (rotZRow m ⟨r, by omega⟩ + rotZRow m ⟨r + 1, hr⟩) := by
      funext p
      simp only [Pi.add_apply]
      generalize rotZRow m ⟨r, by omega⟩ p = a
      generalize rotZRow m ⟨r + 1, hr⟩ p = b
      generalize rotZLog m p = c
      revert a b c; decide
    rw [heq]
    exact Submodule.add_mem _ hprev hstep

/-- Every `X`-logical operator in `C_Z.dual \ C_X` anticommutes with `rotZLog m`. -/
theorem dotProduct_rotZLog_eq_one_of_notMem_C_X (m : ℕ)
    {x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2}
    (hx : x ∈ (rotatedSurfaceCode m).C_Z.dual) (hnot : x ∉ (rotatedSurfaceCode m).C_X) :
    x ⬝ᵥ rotZLog m = 1 := by
  let φ : (rotatedSurfaceCode m).C_Z.dual →ₗ[F2] F2 :=
    { toFun := fun v => v.val ⬝ᵥ rotZLog m
      map_add' := fun v w => add_dotProduct v.val w.val (rotZLog m)
      map_smul' := fun c v => smul_dotProduct c v.val (rotZLog m) }
  let K : Submodule F2 (rotatedSurfaceCode m).C_Z.dual :=
    (rotatedSurfaceCode m).C_X.comap (rotatedSurfaceCode m).C_Z.dual.subtype
  have hKle : K ≤ LinearMap.ker φ := by
    intro v hv
    rw [LinearMap.mem_ker]
    change v.val ⬝ᵥ rotZLog m = 0
    have hz : rotZLog m ∈ (rotatedSurfaceCode m).C_X.dual := by
      rw [rotatedSurfaceCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck]
      exact rotHX_mulVec_rotZLog m
    exact LinearCode.mem_dual.1 hz v.val hv
  have hXmem : rotXLog m ∈ (rotatedSurfaceCode m).C_Z.dual := by
    rw [rotatedSurfaceCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    exact rotHZ_mulVec_rotXLog m
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨y • ⟨rotXLog m, hXmem⟩, ?_⟩
    rw [map_smul]
    change y * (rotXLog m ⬝ᵥ rotZLog m) = y
    rw [rotXLog_dotProduct_rotZLog, mul_one]
  have hKdim : finrank F2 K = (2 * m + 2) * m := by
    have hmap : K.map (rotatedSurfaceCode m).C_Z.dual.subtype = (rotatedSurfaceCode m).C_X :=
      Submodule.map_comap_eq_self (by
        rw [Submodule.range_subtype]
        exact (rotatedSurfaceCode m).orth)
    rw [← Submodule.finrank_map_subtype_eq _ K, hmap, rotatedSurfaceCode, CSSCode.ofCheck_C_X,
      LinearCode.finrank_ofGenerator, rank_rotHX]
  have hCZdim : finrank F2 (rotatedSurfaceCode m).C_Z = (2 * m + 2) * m := by
    rw [rotatedSurfaceCode, CSSCode.ofCheck_C_Z, LinearCode.finrank_ofGenerator, rank_rotHZ]
  have hDdim : finrank F2 (rotatedSurfaceCode m).C_Z.dual = (2 * m + 2) * m + 1 := by
    have h1 := LinearCode.finrank_dual_add_finrank (rotatedSurfaceCode m).C_Z
    rw [hCZdim, rotatedSurfaceCode_card] at h1
    have hpoly : 1 + (2 * m + 2) * m + (2 * m + 2) * m = (2 * m + 1) ^ 2 := by ring
    omega
  have hker_dim : finrank F2 (LinearMap.ker φ) = (2 * m + 2) * m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, hDdim] at hrn
    omega
  have hKeq : K = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hKle (by omega)
  have hne : φ ⟨x, hx⟩ ≠ 0 := by
    intro h0
    have hmem : (⟨x, hx⟩ : (rotatedSurfaceCode m).C_Z.dual) ∈ K := by
      rw [hKeq]; exact h0
    exact hnot hmem
  exact F2.eq_one_of_ne_zero hne

/-- The `X`-distance of `rotatedSurfaceCode m` is at least `2m + 1`. -/
theorem rotatedSurfaceCode_xDistGE (m : ℕ) : (rotatedSurfaceCode m).XDistGE (2 * m + 1) := by
  intro x hx hw
  by_contra hnot
  have hdot : x ⬝ᵥ rotZLog m = 1 := dotProduct_rotZLog_eq_one_of_notMem_C_X m hx hnot
  have hrow_ne : ∀ r : Fin (2 * m + 1), ∃ c : Fin (2 * m + 1), x (r, c) ≠ 0 := by
    intro r
    have hdiff := rotZRow_add_rotZLog_mem_C_Z m r
    have horth : (rotZRow m r + rotZLog m) ⬝ᵥ x = 0 := LinearCode.mem_dual.1 hx _ hdiff
    rw [add_dotProduct, dotProduct_comm (rotZRow m r), dotProduct_comm (rotZLog m), hdot] at horth
    have hxr : x ⬝ᵥ rotZRow m r = 1 := by
      generalize x ⬝ᵥ rotZRow m r = v at horth ⊢
      revert v horth; decide
    by_contra hall
    push Not at hall
    have h0 : x ⬝ᵥ rotZRow m r = 0 := by
      simp only [dotProduct, Fintype.sum_prod_type, rotZRow]
      refine Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun c' _ => ?_
      by_cases hrr' : r' = r
      · subst hrr'; simp [hall c']
      · simp [hrr']
    rw [h0] at hxr
    exact zero_ne_one hxr
  choose f hf using hrow_ne
  let emb : Fin (2 * m + 1) ↪ Fin (2 * m + 1) × Fin (2 * m + 1) :=
    ⟨fun r => (r, f r), fun r₁ r₂ h => congrArg Prod.fst h⟩
  have hsub : Finset.univ.map emb ⊆ Finset.univ.filter fun p => x p ≠ 0 := by
    intro p hp
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf r⟩
  have hcard : 2 * m + 1 ≤ hammingNorm x := by
    calc 2 * m + 1 = (Finset.univ.map emb).card := by rw [Finset.card_map, Finset.card_fin]
      _ ≤ hammingNorm x := Finset.card_le_card hsub
  omega

/-- Exact `X`-distance of `rotatedSurfaceCode m`: `d_X = 2m + 1`. -/
theorem rotatedSurfaceCode_xDistance (m : ℕ) :
    (rotatedSurfaceCode m).xDistance = 2 * m + 1 := by
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 (rotatedSurfaceCode_xDistGE m))
  have hXmem : rotXLog m ∈ (rotatedSurfaceCode m).C_Z.dual := by
    rw [rotatedSurfaceCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    exact rotHZ_mulVec_rotXLog m
  have hXnot : rotXLog m ∉ (rotatedSurfaceCode m).C_X := by
    intro hin
    have hz : rotZLog m ∈ (rotatedSurfaceCode m).C_X.dual := by
      rw [rotatedSurfaceCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck]
      exact rotHX_mulVec_rotZLog m
    have h0 := LinearCode.mem_dual.1 hz (rotXLog m) hin
    rw [rotXLog_dotProduct_rotZLog] at h0
    exact one_ne_zero h0
  calc (rotatedSurfaceCode m).xDistance
      ≤ (hammingNorm (rotXLog m) : ℕ∞) :=
        iInf_le (fun x : {x // x ∈ (rotatedSurfaceCode m).C_Z.dual ∧
          x ∉ (rotatedSurfaceCode m).C_X} => (hammingNorm x.val : ℕ∞)) ⟨rotXLog m, hXmem, hXnot⟩
    _ = 2 * m + 1 := by rw [hammingNorm_rotXLog]; norm_cast

/-- `90°` rotation symmetry between `ZDistGE` and `XDistGE` of `rotatedSurfaceCode m`. -/
theorem rotatedSurfaceCode_zDistGE_iff_xDistGE (m d : ℕ) :
    (rotatedSurfaceCode m).ZDistGE d ↔ (rotatedSurfaceCode m).XDistGE d := by
  let e := gridRot90 m
  let revCheck : (Fin (2 * m + 2) × Fin m) ≃ (Fin (2 * m + 2) × Fin m) :=
    Equiv.prodCongr (Equiv.ofBijective Fin.rev Fin.rev_bijective)
      (Equiv.ofBijective Fin.rev Fin.rev_bijective)
  have hrev_invol : ∀ k, revCheck (revCheck k) = k := fun ⟨a, j⟩ => by
    simp [revCheck]
  have hrotHZ_e : ∀ k q, rotHZ m k (e q) = rotHX m (revCheck k) q := by
    intro ⟨a, j⟩ ⟨r, c⟩
    exact rotHX_comp_rot180 m a j r c
  have hrotHX_symm : ∀ k q, rotHX m k (e.symm q) = rotHZ m (revCheck k) q := by
    intro k q
    have h := hrotHZ_e (revCheck k) (e.symm q)
    rw [e.apply_symm_apply, hrev_invol] at h
    exact h.symm
  have hmul : ∀ z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2,
      rotHX m *ᵥ z = 0 ↔ rotHZ m *ᵥ (z ∘ e) = 0 := by
    intro z
    have hcomp : rotHZ m *ᵥ (z ∘ e) = rotHX m *ᵥ z := by
      funext k
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
      have hsub : ∀ p, rotHZ m k p = rotHX m k (e p) := fun _ => rfl
      simp_rw [hsub]
      exact Fintype.sum_equiv e (fun p => rotHX m k (e p) * z (e p))
        (fun q => rotHX m k q * z q) (fun _ => rfl)
    rw [hcomp]
  have hgen : ∀ z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2,
      z ∈ LinearCode.ofGenerator (rotHZ m) ↔ z ∘ e ∈ LinearCode.ofGenerator (rotHX m) := by
    intro z
    simp only [LinearCode.mem_ofGenerator]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c ∘ revCheck, ?_⟩
      funext q
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply]
      have h1 : ∀ k, c k * rotHZ m k (e q) = c k * rotHX m (revCheck k) q := fun k => by
        rw [hrotHZ_e]
      simp_rw [h1]
      exact (Fintype.sum_equiv revCheck (fun k => c k * rotHX m (revCheck k) q)
        (fun k => c (revCheck k) * rotHX m k q) (fun k => by rw [hrev_invol])).symm
    · rintro ⟨c, hc⟩
      refine ⟨c ∘ revCheck, ?_⟩
      funext q
      have hq := congrFun hc (e.symm q)
      simp only [Matrix.vecMul, dotProduct, Function.comp_apply, e.apply_symm_apply] at hq ⊢
      rw [← hq]
      have h1 : ∀ k, c k * rotHX m k (e.symm q) = c k * rotHZ m (revCheck k) q := fun k => by
        rw [hrotHX_symm]
      simp_rw [h1]
      exact (Fintype.sum_equiv revCheck (fun k => c k * rotHZ m (revCheck k) q)
        (fun k => c (revCheck k) * rotHZ m k q) (fun k => by rw [hrev_invol])).symm
  simp only [rotatedSurfaceCode, CSSCode.zDistGE_ofCheck_iff, CSSCode.xDistGE_ofCheck_iff]
  constructor
  · intro h x hx hw
    have hx' : rotHX m *ᵥ (x ∘ e.symm) = 0 :=
      (hmul (x ∘ e.symm)).2 (by simpa [Function.comp_assoc] using hx)
    have hw' : hammingNorm (x ∘ e.symm) < d := by rwa [hammingNorm_comp_equiv]
    have hmem := (hgen (x ∘ e.symm)).1 (h (x ∘ e.symm) hx' hw')
    simpa [Function.comp_assoc] using hmem
  · intro h z hz hw
    exact (hgen z).2 (h (z ∘ e) ((hmul z).1 hz) (by rwa [hammingNorm_comp_equiv]))

/-- Exact `Z`-distance of `rotatedSurfaceCode m`: `d_Z = 2m + 1`. -/
theorem rotatedSurfaceCode_zDistance (m : ℕ) :
    (rotatedSurfaceCode m).zDistance = 2 * m + 1 := by
  have heq : (rotatedSurfaceCode m).zDistance = (rotatedSurfaceCode m).xDistance := by
    refine enat_eq_of_forall_natCast_le_iff fun d => ?_
    rw [CSSCode.le_zDistance_iff, CSSCode.le_xDistance_iff]
    exact rotatedSurfaceCode_zDistGE_iff_xDistGE m d
  rw [heq, rotatedSurfaceCode_xDistance]

/-- Exact quantum distance of `rotatedSurfaceCode m`: `d = 2m + 1` for every `m : ℕ`, completing
the exact `[[(2m + 1)², 1, 2m + 1]]` parameter family. -/
theorem rotatedSurfaceCode_distance (m : ℕ) :
    (rotatedSurfaceCode m).toStabCode.distance = 2 * m + 1 := by
  rw [CSSCode.distance_toStabCode, rotatedSurfaceCode_xDistance, rotatedSurfaceCode_zDistance,
    min_self]

end RotatedSurfaceCode

/-! ## Part 2: XZZX Surface Code and Pure-Bias 1D Repetition Decoupling -/

section XZZXSurfaceCode

/-- Applying single-qubit Hadamard gates on any subset `T` preserves Pauli supports. -/
theorem PauliAut.support_hadamardOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (P : Pauli ι) :
    (PauliAut.hadamardOn T P).support = P.support := by
  ext j
  simp only [GenPauli.mem_support, (PauliAut.hadamardOn_x_z T P j).1,
    (PauliAut.hadamardOn_x_z T P j).2]
  by_cases hj : j ∈ T <;> simp [hj, or_comm]

/-- Applying single-qubit Hadamard gates on any subset `T` preserves Pauli weights. -/
theorem PauliAut.weight_hadamardOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (P : Pauli ι) :
    (PauliAut.hadamardOn T P).weight = P.weight := by
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support, support_hadamardOn]

/-- Conjugating any stabilizer code by single-qubit Hadamards on `T` yields an equivalent
stabilizer code. -/
theorem StabCode.isEquivalent_mapAut_hadamardOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : StabCode ι) (T : Finset ι) :
    S.IsEquivalent (S.mapAut (PauliAut.hadamardOn T)) := by
  refine ⟨PauliAut.toMulAut (PauliAut.hadamardOn T), PauliAut.apply_scalar _ 1,
    fun P => PauliAut.weight_hadamardOn T P, fun P => ?_⟩
  simp [StabCode.mem_mapAut]

/-- Mapping a generating family of `S` by a Pauli automorphism `φ` generates `S.mapAut φ`. -/
theorem StabCode.IsGeneratedBy.mapAut {ι κ : Type*} [Fintype ι] {S : StabCode ι}
    {M : κ → Pauli ι} (h : S.IsGeneratedBy M) (φ : PauliAut ι) :
    (S.mapAut φ).IsGeneratedBy fun k => φ (M k) :=
  h.map ((PauliAut.toMulAut φ : Pauli ι ≃* Pauli ι) : Pauli ι →* Pauli ι)
    (by change φ (-1) = -1; rw [PauliAut.apply_neg, map_one])

/-- The odd checkerboard sublattice `{(r, c) | (r + c) % 2 = 1}` of the `(2m + 1) × (2m + 1)`
grid. -/
def oddCheckerboard (m : ℕ) : Finset (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  Finset.univ.filter fun p => (p.1.val + p.2.val) % 2 = 1

/-- The local-Clifford automorphism applying Hadamard `H` to every qubit on `oddCheckerboard m`. -/
def checkerboardH (m : ℕ) : PauliAut (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  PauliAut.hadamardOn (oddCheckerboard m)

/-- `checkerboardH m` belongs to the local Clifford group. -/
theorem checkerboardH_mem_localClifford (m : ℕ) :
    checkerboardH m ∈ PauliAut.localClifford (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  PauliAut.hadamardOn_mem_localClifford (oddCheckerboard m)

/-- The XZZX surface code of distance `2m + 1` (Bonilla Ataides et al., *Nature Communications*
12, 2172 (2021), `arXiv:2009.07851`), obtained from `rotatedSurfaceCode m` by applying `H` on the
odd checkerboard sublattice. -/
def xzzxSurfaceCode (m : ℕ) : StabCode (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  (rotatedSurfaceCode m).toStabCode.mapAut (checkerboardH m)

/-- The transformed stabilizer check generators of `xzzxSurfaceCode m`. -/
def xzzxGenerators (m : ℕ) :
    (Fin (2 * m + 2) × Fin m) ⊕ (Fin (2 * m + 2) × Fin m) →
      Pauli (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
  fun k => checkerboardH m (CSSCode.checkGenerators (rotHX m) (rotHZ m) k)

/-- `xzzxGenerators m` generates `xzzxSurfaceCode m`. -/
theorem xzzxSurfaceCode_isGeneratedBy (m : ℕ) :
    (xzzxSurfaceCode m).IsGeneratedBy (xzzxGenerators m) :=
  (CSSCode.ofCheck_isGeneratedBy (rotHX m) (rotHZ m) (rotHX_mul_rotHZ_transpose m)).mapAut
    (checkerboardH m)

/-- `xzzxSurfaceCode m` is local-Clifford equivalent to `rotatedSurfaceCode m`. -/
theorem xzzxSurfaceCode_isEquivalent (m : ℕ) :
    (rotatedSurfaceCode m).toStabCode.IsEquivalent (xzzxSurfaceCode m) :=
  StabCode.isEquivalent_mapAut_hadamardOn _ (oddCheckerboard m)

/-- `xzzxSurfaceCode m` encodes `k = 1` logical qubit for every `m : ℕ`. -/
theorem xzzxSurfaceCode_numLogical (m : ℕ) : (xzzxSurfaceCode m).numLogical = 1 := by
  rw [(xzzxSurfaceCode_isEquivalent m).numLogical_eq, rotatedSurfaceCode_numLogical]

/-- `xzzxSurfaceCode m` has exact quantum distance `d = 2m + 1` for every `m : ℕ`. -/
theorem xzzxSurfaceCode_distance (m : ℕ) : (xzzxSurfaceCode m).distance = 2 * m + 1 := by
  rw [(xzzxSurfaceCode_isEquivalent m).distance_eq, rotatedSurfaceCode_distance]

/-! ### Explicit Pauli components of XZZX generators and identical `XZZX` bulk plaquettes -/

theorem xzzxGenerators_inl_x (m : ℕ) (a : Fin (2 * m + 2)) (j : Fin m)
    (q : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    (xzzxGenerators m (Sum.inl (a, j))).x q =
      if (q.1.val + q.2.val) % 2 = 1 then 0 else rotHX m (a, j) q := by
  have h := (PauliAut.hadamardOn_x_z (oddCheckerboard m)
    (CSSCode.checkGenerators (rotHX m) (rotHZ m) (Sum.inl (a, j))) q).1
  simpa [xzzxGenerators, checkerboardH, oddCheckerboard, CSSCode.checkGenerators_inl] using h

theorem xzzxGenerators_inl_z (m : ℕ) (a : Fin (2 * m + 2)) (j : Fin m)
    (q : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    (xzzxGenerators m (Sum.inl (a, j))).z q =
      if (q.1.val + q.2.val) % 2 = 1 then rotHX m (a, j) q else 0 := by
  have h := (PauliAut.hadamardOn_x_z (oddCheckerboard m)
    (CSSCode.checkGenerators (rotHX m) (rotHZ m) (Sum.inl (a, j))) q).2
  simpa [xzzxGenerators, checkerboardH, oddCheckerboard, CSSCode.checkGenerators_inl] using h

theorem xzzxGenerators_inr_x (m : ℕ) (b : Fin (2 * m + 2)) (i : Fin m)
    (q : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    (xzzxGenerators m (Sum.inr (b, i))).x q =
      if (q.1.val + q.2.val) % 2 = 1 then rotHZ m (b, i) q else 0 := by
  have h := (PauliAut.hadamardOn_x_z (oddCheckerboard m)
    (CSSCode.checkGenerators (rotHX m) (rotHZ m) (Sum.inr (b, i))) q).1
  simpa [xzzxGenerators, checkerboardH, oddCheckerboard, CSSCode.checkGenerators_inr] using h

theorem xzzxGenerators_inr_z (m : ℕ) (b : Fin (2 * m + 2)) (i : Fin m)
    (q : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    (xzzxGenerators m (Sum.inr (b, i))).z q =
      if (q.1.val + q.2.val) % 2 = 1 then 0 else rotHZ m (b, i) q := by
  have h := (PauliAut.hadamardOn_x_z (oddCheckerboard m)
    (CSSCode.checkGenerators (rotHX m) (rotHZ m) (Sum.inr (b, i))) q).2
  simpa [xzzxGenerators, checkerboardH, oddCheckerboard, CSSCode.checkGenerators_inr] using h

/-- Index of the bulk plaquette with top-left corner `(r, c) : Fin (2m) × Fin (2m)` inside the
generator index set of `xzzxSurfaceCode m`. -/
def bulkCheckIdx (m : ℕ) (r c : Fin (2 * m)) :
    (Fin (2 * m + 2) × Fin m) ⊕ (Fin (2 * m + 2) × Fin m) :=
  if (r.val + c.val) % 2 = 0 then
    Sum.inl (⟨r.val + 1, by omega⟩, ⟨c.val / 2, by omega⟩)
  else
    Sum.inr (⟨c.val + 1, by omega⟩, ⟨(2 * m - 1 - r.val) / 2, by omega⟩)

/-- **Uniform `XZZX` bulk plaquette theorem**: every bulk stabilizer `(r, c) : Fin (2m) × Fin (2m)`
of `xzzxSurfaceCode m` — regardless of whether it originated from an `X`- or `Z`-plaquette of
`rotatedSurfaceCode m` — acts as `X` on the top-left `(r, c)` and bottom-right `(r + 1, c + 1)`
corners, and as `Z` on the top-right `(r, c + 1)` and bottom-left `(r + 1, c)` corners. -/
theorem xzzxGenerators_bulk (m : ℕ) (r c : Fin (2 * m))
    (q : Fin (2 * m + 1) × Fin (2 * m + 1)) :
    let tl : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨r.val, by omega⟩, ⟨c.val, by omega⟩)
    let tr : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨r.val, by omega⟩, ⟨c.val + 1, by omega⟩)
    let bl : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨r.val + 1, by omega⟩, ⟨c.val, by omega⟩)
    let br : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨r.val + 1, by omega⟩, ⟨c.val + 1, by omega⟩)
    (xzzxGenerators m (bulkCheckIdx m r c)).x q = (if q = tl ∨ q = br then 1 else 0) ∧
    (xzzxGenerators m (bulkCheckIdx m r c)).z q = (if q = tr ∨ q = bl then 1 else 0) := by
  rcases q with ⟨r', c'⟩
  dsimp only
  by_cases hpar : (r.val + c.val) % 2 = 0
  · simp only [bulkCheckIdx, hpar, ↓reduceIte]
    rw [xzzxGenerators_inl_x, xzzxGenerators_inl_z]
    have hHX : rotHX m (⟨r.val + 1, by omega⟩, ⟨c.val / 2, by omega⟩) (r', c') =
        if (r'.val = r.val ∨ r'.val = r.val + 1) ∧ (c'.val = c.val ∨ c'.val = c.val + 1)
        then 1 else 0 := by
      simp only [rotHX_apply, rotXRowInd, rotXColInd]
      have h1 : (r'.val = r.val + 1 ∨ r'.val + 1 = r.val + 1) ↔
          (r'.val = r.val ∨ r'.val = r.val + 1) := by omega
      have h2 : 2 * (c.val / 2) + (r.val + 1 + 1) % 2 = c.val := by omega
      simp only [h1, h2]
      by_cases hr' : r'.val = r.val ∨ r'.val = r.val + 1 <;>
        by_cases hc' : c'.val = c.val ∨ c'.val = c.val + 1 <;> simp [hr', hc']
    rw [hHX]
    constructor
    · by_cases h1 : (r', c') = (⟨r.val, by omega⟩, ⟨c.val, by omega⟩) ∨
          (r', c') = (⟨r.val + 1, by omega⟩, ⟨c.val + 1, by omega⟩)
      · simp only [h1, ↓reduceIte]
        simp only [Prod.mk.injEq, Fin.ext_iff] at h1
        have hpar' : (r'.val + c'.val) % 2 ≠ 1 := by omega
        have hbox : (r'.val = r.val ∨ r'.val = r.val + 1) ∧
            (c'.val = c.val ∨ c'.val = c.val + 1) := by omega
        simp [hpar', hbox]
      · simp only [h1, ↓reduceIte]
        simp only [Prod.mk.injEq, Fin.ext_iff, not_or] at h1
        split_ifs with hp hb
        · rfl
        · exfalso; omega
        · rfl
    · by_cases h1 : (r', c') = (⟨r.val, by omega⟩, ⟨c.val + 1, by omega⟩) ∨
          (r', c') = (⟨r.val + 1, by omega⟩, ⟨c.val, by omega⟩)
      · simp only [h1, ↓reduceIte]
        simp only [Prod.mk.injEq, Fin.ext_iff] at h1
        have hpar' : (r'.val + c'.val) % 2 = 1 := by omega
        have hbox : (r'.val = r.val ∨ r'.val = r.val + 1) ∧
            (c'.val = c.val ∨ c'.val = c.val + 1) := by omega
        simp [hpar', hbox]
      · simp only [h1, ↓reduceIte]
        simp only [Prod.mk.injEq, Fin.ext_iff, not_or] at h1
        split_ifs with hp hb
        · exfalso; omega
        · rfl
        · rfl
  · simp only [bulkCheckIdx, hpar, ↓reduceIte]
    rw [xzzxGenerators_inr_x, xzzxGenerators_inr_z]
    have hHZ : rotHZ m (⟨c.val + 1, by omega⟩, ⟨(2 * m - 1 - r.val) / 2, by omega⟩) (r', c') =
        if (r'.val = r.val ∨ r'.val = r.val + 1) ∧ (c'.val = c.val ∨ c'.val = c.val + 1)
        then 1 else 0 := by
      simp only [rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev]
      have h1 : (c'.val = c.val + 1 ∨ c'.val + 1 = c.val + 1) ↔
          (c'.val = c.val ∨ c'.val = c.val + 1) := by omega
      have h2 : (2 * m + 1 - (r'.val + 1) =
            2 * ((2 * m - 1 - r.val) / 2) + (c.val + 1 + 1) % 2 ∨
          2 * m + 1 - (r'.val + 1) =
            2 * ((2 * m - 1 - r.val) / 2) + (c.val + 1 + 1) % 2 + 1) ↔
          (r'.val = r.val ∨ r'.val = r.val + 1) := by omega
      simp only [h1, h2]
      by_cases hr' : r'.val = r.val ∨ r'.val = r.val + 1 <;>
        by_cases hc' : c'.val = c.val ∨ c'.val = c.val + 1 <;> simp [hr', hc']
    rw [hHZ]
    constructor
    · by_cases h1 : (r', c') = (⟨r.val, by omega⟩, ⟨c.val, by omega⟩) ∨
          (r', c') = (⟨r.val + 1, by omega⟩, ⟨c.val + 1, by omega⟩)
      · simp only [h1, ↓reduceIte]
        simp only [Prod.mk.injEq, Fin.ext_iff] at h1
        have hpar' : (r'.val + c'.val) % 2 = 1 := by omega
        have hbox : (r'.val = r.val ∨ r'.val = r.val + 1) ∧
            (c'.val = c.val ∨ c'.val = c.val + 1) := by omega
        simp [hpar', hbox]
      · simp only [h1, ↓reduceIte]
        simp only [Prod.mk.injEq, Fin.ext_iff, not_or] at h1
        split_ifs with hp hb
        · exfalso; omega
        · rfl
        · rfl
    · by_cases h1 : (r', c') = (⟨r.val, by omega⟩, ⟨c.val + 1, by omega⟩) ∨
          (r', c') = (⟨r.val + 1, by omega⟩, ⟨c.val, by omega⟩)
      · simp only [h1, ↓reduceIte]
        simp only [Prod.mk.injEq, Fin.ext_iff] at h1
        have hpar' : (r'.val + c'.val) % 2 ≠ 1 := by omega
        have hbox : (r'.val = r.val ∨ r'.val = r.val + 1) ∧
            (c'.val = c.val ∨ c'.val = c.val + 1) := by omega
        simp [hpar', hbox]
      · simp only [h1, ↓reduceIte]
        simp only [Prod.mk.injEq, Fin.ext_iff, not_or] at h1
        split_ifs with hp hb
        · rfl
        · exfalso; omega
        · rfl

/-! ### Biased-noise 1D repetition decoupling for pure-`Z` and pure-`X` errors -/

/-- The pure-`Z` syndrome of `Pauli.ofZ z` against any check `g` is simply `g.x ⬝ᵥ z`. -/
private theorem syndrome_ofZ_eq_dotProduct {ι κ : Type*} [Fintype ι]
    (M : κ → Pauli ι) (z : ι → F2) (k : κ) :
    Pauli.syndrome M (Pauli.ofZ z) k = (M k).x ⬝ᵥ z := by
  simp [Pauli.syndrome_apply, Symp.form_apply]

/-- The pure-`X` syndrome of `Pauli.ofX x` against any check `g` is simply `g.z ⬝ᵥ x`. -/
private theorem syndrome_ofX_eq_dotProduct {ι κ : Type*} [Fintype ι]
    (M : κ → Pauli ι) (x : ι → F2) (k : κ) :
    Pauli.syndrome M (Pauli.ofX x) k = (M k).z ⬝ᵥ x := by
  simp [Pauli.syndrome_apply, Symp.form_apply]

/-- For every bulk plaquette `(r, c)`, the pure-`Z` syndrome is the 1D repetition parity check
`z (r, c) + z (r + 1, c + 1)` along the diagonal `r - c = const`. -/
theorem xzzx_pureZ_syndrome_bulk (m : ℕ) (z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2)
    (r c : Fin (2 * m)) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z) (bulkCheckIdx m r c) =
      z (⟨r.val, by omega⟩, ⟨c.val, by omega⟩) +
        z (⟨r.val + 1, by omega⟩, ⟨c.val + 1, by omega⟩) := by
  rw [syndrome_ofZ_eq_dotProduct]
  let tl : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨r.val, by omega⟩, ⟨c.val, by omega⟩)
  let br : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨r.val + 1, by omega⟩, ⟨c.val + 1, by omega⟩)
  have hne : tl ≠ br := fun h => by
    have := congrArg (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.1.val) h
    simp [tl, br] at this
  have hdot : (xzzxGenerators m (bulkCheckIdx m r c)).x ⬝ᵥ z =
      ∑ q ∈ ({tl, br} : Finset _), (xzzxGenerators m (bulkCheckIdx m r c)).x q * z q := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [(xzzxGenerators_bulk m r c q).1]
    simp [tl, br, hq.1, hq.2]
  rw [hdot, Finset.sum_pair hne, (xzzxGenerators_bulk m r c tl).1,
    (xzzxGenerators_bulk m r c br).1]
  simp [tl, br]

/-- For every bulk plaquette `(r, c)`, the pure-`X` syndrome is the 1D repetition parity check
`x (r, c + 1) + x (r + 1, c)` along the anti-diagonal `r + c = const`. -/
theorem xzzx_pureX_syndrome_bulk (m : ℕ) (x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2)
    (r c : Fin (2 * m)) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofX x) (bulkCheckIdx m r c) =
      x (⟨r.val, by omega⟩, ⟨c.val + 1, by omega⟩) +
        x (⟨r.val + 1, by omega⟩, ⟨c.val, by omega⟩) := by
  rw [syndrome_ofX_eq_dotProduct]
  let tr : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨r.val, by omega⟩, ⟨c.val + 1, by omega⟩)
  let bl : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨r.val + 1, by omega⟩, ⟨c.val, by omega⟩)
  have hne : tr ≠ bl := fun h => by
    have := congrArg (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.1.val) h
    simp [tr, bl] at this
  have hdot : (xzzxGenerators m (bulkCheckIdx m r c)).z ⬝ᵥ x =
      ∑ q ∈ ({tr, bl} : Finset _), (xzzxGenerators m (bulkCheckIdx m r c)).z q * x q := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [(xzzxGenerators_bulk m r c q).2]
    simp [tr, bl, hq.1, hq.2]
  rw [hdot, Finset.sum_pair hne, (xzzxGenerators_bulk m r c tr).2,
    (xzzxGenerators_bulk m r c bl).2]
  simp [tr, bl]

/-- The diagonal index `δ = r - c ∈ ℤ` on which the `X`-support of the `k`-th XZZX check lies. -/
def xzzxZDiag (m : ℕ) :
    (Fin (2 * m + 2) × Fin m) ⊕ (Fin (2 * m + 2) × Fin m) → ℤ
  | Sum.inl (a, j) => (a.val : ℤ) - ((2 * j.val + (a.val + 1) % 2 + 1 : ℕ) : ℤ)
  | Sum.inr (b, i) => ((2 * m : ℕ) : ℤ) - ((2 * i.val + (b.val + 1) % 2 : ℕ) : ℤ) - (b.val : ℤ)

/-- Every XZZX generator's `X`-support is contained in a single diagonal `r - c = xzzxZDiag m k`. -/
theorem xzzxGenerators_x_support_on_single_diag (m : ℕ)
    (k : (Fin (2 * m + 2) × Fin m) ⊕ (Fin (2 * m + 2) × Fin m))
    (q : Fin (2 * m + 1) × Fin (2 * m + 1)) (hq : (xzzxGenerators m k).x q ≠ 0) :
    (q.1.val : ℤ) - (q.2.val : ℤ) = xzzxZDiag m k := by
  rcases q with ⟨r, c⟩
  cases k with
  | inl p =>
    rcases p with ⟨a, j⟩
    rw [xzzxGenerators_inl_x] at hq
    simp only [ne_eq, ite_eq_left_iff, not_forall] at hq
    obtain ⟨hpar, hHX⟩ := hq
    simp only [rotHX_apply, mul_eq_zero, not_or] at hHX
    have hr : r.val = a.val ∨ r.val + 1 = a.val := by
      by_contra h; exact hHX.1 (by simp [rotXRowInd, h])
    have hc : c.val = 2 * j.val + (a.val + 1) % 2 ∨
        c.val = 2 * j.val + (a.val + 1) % 2 + 1 := by
      by_contra h; exact hHX.2 (by simp [rotXColInd, h])
    simp only [xzzxZDiag]
    omega
  | inr p =>
    rcases p with ⟨b, i⟩
    rw [xzzxGenerators_inr_x] at hq
    simp only [ne_eq, ite_eq_right_iff, not_forall] at hq
    obtain ⟨hpar, hHZ⟩ := hq
    simp only [rotHZ_apply, mul_eq_zero, not_or] at hHZ
    have hc : c.val = b.val ∨ c.val + 1 = b.val := by
      by_contra h; exact hHZ.1 (by simp [rotXRowInd, h])
    have hr : 2 * m - r.val = 2 * i.val + (b.val + 1) % 2 ∨
        2 * m - r.val = 2 * i.val + (b.val + 1) % 2 + 1 := by
      by_contra h
      exact hHZ.2 (by simp [rotXColInd, Fin.val_rev]; omega)
    simp only [xzzxZDiag]
    omega

/-- **XZZX Pure-`Z` Biased-Noise Decoupling Theorem**: under pure-`Z` errors `Pauli.ofZ z`, the
syndrome bit of every check `k` depends exclusively on the values of `z` along the single
diagonal `r - c = xzzxZDiag m k`; no check couples two distinct diagonals. -/
theorem xzzx_pureZ_syndrome_decouples (m : ℕ)
    (z₁ z₂ : Fin (2 * m + 1) × Fin (2 * m + 1) → F2)
    (k : (Fin (2 * m + 2) × Fin m) ⊕ (Fin (2 * m + 2) × Fin m))
    (hdiag : ∀ q : Fin (2 * m + 1) × Fin (2 * m + 1),
      (q.1.val : ℤ) - (q.2.val : ℤ) = xzzxZDiag m k → z₁ q = z₂ q) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z₁) k =
      Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z₂) k := by
  rw [syndrome_ofZ_eq_dotProduct, syndrome_ofZ_eq_dotProduct]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : (xzzxGenerators m k).x q = 0
  · simp [hq]
  · rw [hdiag q (xzzxGenerators_x_support_on_single_diag m k q hq)]

/-- The main diagonal indicator `r = c` of weight `2m + 1`: the unique nontrivial pure-`Z`
logical string of `xzzxSurfaceCode m`. -/
def xzzxMainDiag (m : ℕ) : (Fin (2 * m + 1) × Fin (2 * m + 1)) → F2 :=
  fun p => if p.1 = p.2 then 1 else 0

/-- The main anti-diagonal indicator `r + c = 2m` of weight `2m + 1`: the unique nontrivial
pure-`X` logical string of `xzzxSurfaceCode m`. -/
def xzzxAntiDiag (m : ℕ) : (Fin (2 * m + 1) × Fin (2 * m + 1)) → F2 :=
  fun p => if p.1.val + p.2.val = 2 * m then 1 else 0

/-- `xzzxMainDiag m` has Hamming weight `2m + 1`. -/
theorem hammingNorm_xzzxMainDiag (m : ℕ) : hammingNorm (xzzxMainDiag m) = 2 * m + 1 := by
  rw [hammingNorm]
  have heq : (Finset.univ.filter fun p : Fin (2 * m + 1) × Fin (2 * m + 1) =>
      xzzxMainDiag m p ≠ 0) = Finset.univ.image fun r : Fin (2 * m + 1) => (r, r) := by
    ext ⟨r, c⟩
    simp [xzzxMainDiag, eq_comm]
  rw [heq, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, Finset.card_fin]

/-- `xzzxAntiDiag m` has Hamming weight `2m + 1`. -/
theorem hammingNorm_xzzxAntiDiag (m : ℕ) : hammingNorm (xzzxAntiDiag m) = 2 * m + 1 := by
  rw [hammingNorm]
  have heq : (Finset.univ.filter fun p : Fin (2 * m + 1) × Fin (2 * m + 1) =>
      xzzxAntiDiag m p ≠ 0) = Finset.univ.image fun r : Fin (2 * m + 1) => (r, r.rev) := by
    ext ⟨r, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, xzzxAntiDiag, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨r, rfl, Fin.ext (by rw [Fin.val_rev]; omega)⟩
    · rintro ⟨r', rfl, rfl⟩
      rw [Fin.val_rev]
      omega
  rw [heq, Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, Finset.card_fin]

/-- Every top boundary check pins `z (0, 2j + 2) = 0` under pure-`Z` noise. -/
private theorem xzzx_pureZ_syndrome_top (m : ℕ)
    (z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) (j : Fin m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z) (Sum.inl (⟨0, by omega⟩, j)) =
      z (⟨0, by omega⟩, ⟨2 * j.val + 2, by omega⟩) := by
  rw [syndrome_ofZ_eq_dotProduct, dotProduct]
  let q₀ : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨0, by omega⟩, ⟨2 * j.val + 2, by omega⟩)
  rw [Finset.sum_eq_single q₀]
  · have h1 : (xzzxGenerators m (Sum.inl (⟨0, by omega⟩, j))).x q₀ = 1 := by
      rw [xzzxGenerators_inl_x]
      simp only [q₀, rotHX_apply, rotXRowInd, rotXColInd]
      simp
    rw [h1, one_mul]
  · intro q _ hq
    have h0 : (xzzxGenerators m (Sum.inl (⟨0, by omega⟩, j))).x q = 0 := by
      by_contra hnz
      rcases q with ⟨r, c⟩
      rw [xzzxGenerators_inl_x] at hnz
      simp only [ite_eq_left_iff, not_forall] at hnz
      obtain ⟨hpar, hHX⟩ := hnz
      simp only [rotHX_apply, mul_eq_zero, not_or] at hHX
      have hr : r.val = 0 ∨ r.val + 1 = 0 := by
        by_contra h; exact hHX.1 (by simp only [rotXRowInd, h, ↓reduceIte])
      have hc : c.val = 2 * j.val + (0 + 1) % 2 ∨ c.val = 2 * j.val + (0 + 1) % 2 + 1 := by
        by_contra h; exact hHX.2 (by simp only [rotXColInd, h, ↓reduceIte])
      apply hq
      ext <;> dsimp [q₀] <;> omega
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ q₀) h

/-- Every bottom boundary check pins `z (2m, 2j) = 0` under pure-`Z` noise. -/
private theorem xzzx_pureZ_syndrome_bottom (m : ℕ)
    (z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) (j : Fin m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z) (Sum.inl (⟨2 * m + 1, by omega⟩, j)) =
      z (⟨2 * m, by omega⟩, ⟨2 * j.val, by omega⟩) := by
  rw [syndrome_ofZ_eq_dotProduct, dotProduct]
  let q₀ : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨2 * m, by omega⟩, ⟨2 * j.val, by omega⟩)
  rw [Finset.sum_eq_single q₀]
  · have h1 : (xzzxGenerators m (Sum.inl (⟨2 * m + 1, by omega⟩, j))).x q₀ = 1 := by
      rw [xzzxGenerators_inl_x]
      simp only [q₀, rotHX_apply, rotXRowInd, rotXColInd]
      simp [show (2 * m + 1 + 1) % 2 = 0 by omega]
    rw [h1, one_mul]
  · intro q _ hq
    have h0 : (xzzxGenerators m (Sum.inl (⟨2 * m + 1, by omega⟩, j))).x q = 0 := by
      by_contra hnz
      rcases q with ⟨r, c⟩
      rw [xzzxGenerators_inl_x] at hnz
      simp only [ite_eq_left_iff, not_forall] at hnz
      obtain ⟨hpar, hHX⟩ := hnz
      simp only [rotHX_apply, mul_eq_zero, not_or] at hHX
      have hr : r.val = 2 * m + 1 ∨ r.val + 1 = 2 * m + 1 := by
        by_contra h; exact hHX.1 (by simp only [rotXRowInd, h, ↓reduceIte])
      have hc : c.val = 2 * j.val + (2 * m + 1 + 1) % 2 ∨
          c.val = 2 * j.val + (2 * m + 1 + 1) % 2 + 1 := by
        by_contra h; exact hHX.2 (by simp only [rotXColInd, h, ↓reduceIte])
      apply hq
      ext <;> dsimp [q₀] <;> omega
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ q₀) h

/-- Every left boundary check pins `z (2m - 2i - 1, 0) = 0` under pure-`Z` noise. -/
private theorem xzzx_pureZ_syndrome_left (m : ℕ)
    (z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) (i : Fin m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z) (Sum.inr (⟨0, by omega⟩, i)) =
      z (⟨2 * m - 2 * i.val - 1, by omega⟩, ⟨0, by omega⟩) := by
  rw [syndrome_ofZ_eq_dotProduct, dotProduct]
  let q₀ : Fin (2 * m + 1) × Fin (2 * m + 1) :=
    (⟨2 * m - 2 * i.val - 1, by omega⟩, ⟨0, by omega⟩)
  rw [Finset.sum_eq_single q₀]
  · have h1 : (xzzxGenerators m (Sum.inr (⟨0, by omega⟩, i))).x q₀ = 1 := by
      rw [xzzxGenerators_inr_x]
      simp only [q₀, rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev]
      simp only [show (2 * m - 2 * i.val - 1 + 0) % 2 = 1 by omega, true_or,
        show 2 * m + 1 - (2 * m - 2 * i.val - 1 + 1) = 2 * i.val + (0 + 1) % 2 ∨
          2 * m + 1 - (2 * m - 2 * i.val - 1 + 1) = 2 * i.val + (0 + 1) % 2 + 1 by omega,
        ↓reduceIte, mul_one]
    rw [h1, one_mul]
  · intro q _ hq
    have h0 : (xzzxGenerators m (Sum.inr (⟨0, by omega⟩, i))).x q = 0 := by
      by_contra hnz
      rcases q with ⟨r, c⟩
      rw [xzzxGenerators_inr_x] at hnz
      simp only [ite_eq_right_iff, not_forall] at hnz
      obtain ⟨hpar, hHZ⟩ := hnz
      simp only [rotHZ_apply, mul_eq_zero, not_or] at hHZ
      have hc : c.val = 0 ∨ c.val + 1 = 0 := by
        by_contra h; exact hHZ.1 (by simp only [rotXRowInd, h, ↓reduceIte])
      have hr : 2 * m - r.val = 2 * i.val + (0 + 1) % 2 ∨
          2 * m - r.val = 2 * i.val + (0 + 1) % 2 + 1 := by
        by_contra h; exact hHZ.2 (by simp [rotXColInd, Fin.val_rev]; omega)
      apply hq
      ext <;> dsimp [q₀] <;> omega
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ q₀) h

/-- Every right boundary check pins `z (2m - 2i - 1, 2m) = 0` under pure-`Z` noise. -/
private theorem xzzx_pureZ_syndrome_right (m : ℕ)
    (z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) (i : Fin m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z) (Sum.inr (⟨2 * m + 1, by omega⟩, i)) =
      z (⟨2 * m - 2 * i.val - 1, by omega⟩, ⟨2 * m, by omega⟩) := by
  rw [syndrome_ofZ_eq_dotProduct, dotProduct]
  let q₀ : Fin (2 * m + 1) × Fin (2 * m + 1) :=
    (⟨2 * m - 2 * i.val - 1, by omega⟩, ⟨2 * m, by omega⟩)
  rw [Finset.sum_eq_single q₀]
  · have h1 : (xzzxGenerators m (Sum.inr (⟨2 * m + 1, by omega⟩, i))).x q₀ = 1 := by
      rw [xzzxGenerators_inr_x]
      simp only [q₀, rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev]
      simp only [show (2 * m - 2 * i.val - 1 + 2 * m) % 2 = 1 by omega, or_true,
        show 2 * m + 1 - (2 * m - 2 * i.val - 1 + 1) = 2 * i.val + (2 * m + 1 + 1) % 2 ∨
          2 * m + 1 - (2 * m - 2 * i.val - 1 + 1) = 2 * i.val + (2 * m + 1 + 1) % 2 + 1 by omega,
        ↓reduceIte, mul_one]
    rw [h1, one_mul]
  · intro q _ hq
    have h0 : (xzzxGenerators m (Sum.inr (⟨2 * m + 1, by omega⟩, i))).x q = 0 := by
      by_contra hnz
      rcases q with ⟨r, c⟩
      rw [xzzxGenerators_inr_x] at hnz
      simp only [ite_eq_right_iff, not_forall] at hnz
      obtain ⟨hpar, hHZ⟩ := hnz
      simp only [rotHZ_apply, mul_eq_zero, not_or] at hHZ
      have hc : c.val = 2 * m + 1 ∨ c.val + 1 = 2 * m + 1 := by
        by_contra h; exact hHZ.1 (by simp only [rotXRowInd, h, ↓reduceIte])
      have hr : 2 * m - r.val = 2 * i.val + (2 * m + 1 + 1) % 2 ∨
          2 * m - r.val = 2 * i.val + (2 * m + 1 + 1) % 2 + 1 := by
        by_contra h; exact hHZ.2 (by simp [rotXColInd, Fin.val_rev]; omega)
      apply hq
      ext <;> dsimp [q₀] <;> omega
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ q₀) h

/-- `Pauli.ofZ (xzzxMainDiag m)` commutes with every check of `xzzxSurfaceCode m`. -/
theorem xzzxMainDiag_mem_normalizer (m : ℕ) :
    (Pauli.ofZ (xzzxMainDiag m) : Pauli _) ∈ (xzzxSurfaceCode m).normalizer := by
  rw [← (xzzxSurfaceCode_isGeneratedBy m).syndrome_eq_zero_iff]
  funext k
  rw [syndrome_ofZ_eq_dotProduct]
  change (xzzxGenerators m k).x ⬝ᵥ xzzxMainDiag m = 0
  by_cases hdiag : xzzxZDiag m k = 0
  · cases k with
    | inl p =>
      rcases p with ⟨a, j⟩
      simp only [xzzxZDiag] at hdiag
      set c₀ := 2 * j.val + (a.val + 1) % 2 with hc₀_def
      have ha1 : 1 ≤ a.val := by omega
      have ha2 : a.val ≤ 2 * m := by omega
      have hc0 : c₀ = a.val - 1 := by omega
      let q₁ : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨a.val - 1, by omega⟩, ⟨a.val - 1, by omega⟩)
      let q₂ : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨a.val, by omega⟩, ⟨a.val, by omega⟩)
      have hne : q₁ ≠ q₂ := fun h => by
        have := congrArg (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.1.val) h
        simp only [q₁, q₂] at this; omega
      have hsum : (xzzxGenerators m (Sum.inl (a, j))).x ⬝ᵥ xzzxMainDiag m =
          (xzzxGenerators m (Sum.inl (a, j))).x q₁ * xzzxMainDiag m q₁ +
            (xzzxGenerators m (Sum.inl (a, j))).x q₂ * xzzxMainDiag m q₂ := by
        rw [dotProduct]
        rw [← Finset.sum_subset (s₁ := ({q₁, q₂} : Finset _)) (Finset.subset_univ _)]
        · exact Finset.sum_pair hne
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          by_cases hqq : q.1 = q.2
          · have hx0 : (xzzxGenerators m (Sum.inl (a, j))).x q = 0 := by
              rcases q with ⟨r, c⟩
              simp only at hqq; subst hqq
              rw [xzzxGenerators_inl_x]
              have hp : (r.val + r.val) % 2 ≠ 1 := by omega
              simp only [hp, ↓reduceIte, rotHX_apply, rotXRowInd]
              have hnr : ¬ (r.val = a.val ∨ r.val + 1 = a.val) := by
                intro hr
                rcases hr with hr | hr
                · exact hq.2 (Prod.ext (Fin.ext hr) (Fin.ext hr))
                · exact hq.1 (Prod.ext (Fin.ext (by dsimp [q₁]; omega))
                    (Fin.ext (by dsimp [q₁]; omega)))
              simp [hnr]
            rw [hx0, zero_mul]
          · simp [xzzxMainDiag, hqq]
      rw [hsum]
      have hx1 : (xzzxGenerators m (Sum.inl (a, j))).x q₁ = 1 := by
        rw [xzzxGenerators_inl_x]
        simp only [q₁, rotHX_apply, rotXRowInd, rotXColInd, ← hc₀_def]
        simp only [show (a.val - 1 + (a.val - 1)) % 2 ≠ 1 by omega,
          show a.val - 1 = a.val ∨ a.val - 1 + 1 = a.val by omega,
          show a.val - 1 = c₀ ∨ a.val - 1 = c₀ + 1 by omega, ↓reduceIte, mul_one]
      have hx2 : (xzzxGenerators m (Sum.inl (a, j))).x q₂ = 1 := by
        rw [xzzxGenerators_inl_x]
        simp only [q₂, rotHX_apply, rotXRowInd, rotXColInd, ← hc₀_def]
        simp only [show (a.val + a.val) % 2 ≠ 1 by omega, true_or,
          show a.val = c₀ ∨ a.val = c₀ + 1 by omega, ↓reduceIte, mul_one]
      have hm1 : xzzxMainDiag m q₁ = 1 := by simp [xzzxMainDiag, q₁]
      have hm2 : xzzxMainDiag m q₂ = 1 := by simp [xzzxMainDiag, q₂]
      rw [hx1, hx2, hm1, hm2, mul_one, F2.add_self]
    | inr p =>
      rcases p with ⟨b, i⟩
      refine Finset.sum_eq_zero fun ⟨r, c⟩ _ => ?_
      by_cases hrc : r = c
      · subst hrc
        rw [xzzxGenerators_inr_x]
        have hp : (r.val + r.val) % 2 ≠ 1 := by omega
        simp [hp]
      · simp [xzzxMainDiag, hrc]
  · refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hx : (xzzxGenerators m k).x q = 0
    · simp [hx]
    · have hq := xzzxGenerators_x_support_on_single_diag m k q hx
      have hne : q.1 ≠ q.2 := fun h => by
        rw [h, sub_self] at hq
        exact hdiag hq.symm
      simp [xzzxMainDiag, hne]

/-- **XZZX Pure-`Z` Classification Theorem**: a pure-`Z` Pauli error `Pauli.ofZ z` commutes with
every stabilizer of `xzzxSurfaceCode m` if and only if `z = 0` or `z = xzzxMainDiag m`. -/
theorem xzzxSurfaceCode_pureZ_normalizer_iff (m : ℕ)
    (z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) :
    (Pauli.ofZ z : Pauli _) ∈ (xzzxSurfaceCode m).normalizer ↔
      z = 0 ∨ z = xzzxMainDiag m := by
  constructor
  · intro hN
    have hsyn : Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z) = 0 :=
      (xzzxSurfaceCode_isGeneratedBy m).syndrome_eq_zero_iff.2 hN
    have hstep : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
        z (⟨r, by omega⟩, ⟨c, by omega⟩) = z (⟨r + 1, by omega⟩, ⟨c + 1, by omega⟩) := by
      intro r c hr hc
      have h0 := congrFun hsyn (bulkCheckIdx m ⟨r, hr⟩ ⟨c, hc⟩)
      rw [xzzx_pureZ_syndrome_bulk] at h0
      exact CharTwo.add_eq_zero.1 h0
    have hshift : ∀ (k r c : ℕ) (hr : r + k < 2 * m + 1) (hc : c + k < 2 * m + 1),
        z (⟨r, by omega⟩, ⟨c, by omega⟩) = z (⟨r + k, hr⟩, ⟨c + k, hc⟩) := by
      intro k
      induction k with
      | zero => intro r c hr hc; rfl
      | succ k ih =>
        intro r c hr hc
        exact (ih r c (by omega) (by omega)).trans (hstep (r + k) (c + k) (by omega) (by omega))
    have hoff : ∀ (r c : Fin (2 * m + 1)), r ≠ c → z (r, c) = 0 := by
      intro ⟨r, hr⟩ ⟨c, hc⟩ hne
      have hne' : r ≠ c := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · rcases Nat.mod_two_eq_zero_or_one (c - r) with hev | hod
        · have h1 := hshift r 0 (c - r) (by omega) (by omega)
          have hpin := congrFun hsyn (Sum.inl (⟨0, by omega⟩, ⟨(c - r) / 2 - 1, by omega⟩))
          rw [xzzx_pureZ_syndrome_top] at hpin
          have heq1 : ((⟨r, hr⟩, ⟨c, hc⟩) : Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨0 + r, by omega⟩, ⟨c - r + r, by omega⟩) := by ext <;> dsimp <;> omega
          have heq2 : ((⟨0, by omega⟩, ⟨c - r, by omega⟩) : Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨0, by omega⟩, ⟨2 * ((c - r) / 2 - 1) + 2, by omega⟩) :=
            Prod.ext rfl (Fin.ext (by dsimp; omega))
          rw [heq1, ← h1, heq2, hpin]; rfl
        · have h1 := hshift (2 * m - c) r c (by omega) (by omega)
          have hpin := congrFun hsyn (Sum.inr (⟨2 * m + 1, by omega⟩, ⟨(c - r - 1) / 2, by omega⟩))
          rw [xzzx_pureZ_syndrome_right] at hpin
          have heq2 : ((⟨r + (2 * m - c), by omega⟩, ⟨c + (2 * m - c), by omega⟩) :
                Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨2 * m - 2 * ((c - r - 1) / 2) - 1, by omega⟩, ⟨2 * m, by omega⟩) := by
            ext <;> dsimp <;> omega
          rw [h1, heq2, hpin]; rfl
      · rcases Nat.mod_two_eq_zero_or_one (r - c) with hev | hod
        · have h1 := hshift (2 * m - r) r c (by omega) (by omega)
          have hpin := congrFun hsyn
            (Sum.inl (⟨2 * m + 1, by omega⟩, ⟨(2 * m - (r - c)) / 2, by omega⟩))
          rw [xzzx_pureZ_syndrome_bottom] at hpin
          have heq2 : ((⟨r + (2 * m - r), by omega⟩, ⟨c + (2 * m - r), by omega⟩) :
                Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨2 * m, by omega⟩, ⟨2 * ((2 * m - (r - c)) / 2), by omega⟩) := by
            ext <;> dsimp <;> omega
          rw [h1, heq2, hpin]; rfl
        · have h1 := hshift c (r - c) 0 (by omega) (by omega)
          have hpin := congrFun hsyn
            (Sum.inr (⟨0, by omega⟩, ⟨(2 * m - 1 - (r - c)) / 2, by omega⟩))
          rw [xzzx_pureZ_syndrome_left] at hpin
          have heq1 : ((⟨r, hr⟩, ⟨c, hc⟩) : Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨r - c + c, by omega⟩, ⟨0 + c, by omega⟩) := by ext <;> dsimp <;> omega
          have heq2 : ((⟨r - c, by omega⟩, ⟨0, by omega⟩) : Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨2 * m - 2 * ((2 * m - 1 - (r - c)) / 2) - 1, by omega⟩, ⟨0, by omega⟩) :=
            Prod.ext (Fin.ext (by dsimp; omega)) rfl
          rw [heq1, ← h1, heq2, hpin]; rfl
    have hdiag : ∀ r : Fin (2 * m + 1), z (r, r) = z (0, 0) := by
      intro ⟨r, hr⟩
      have h1 := hshift r 0 0 (by omega) (by omega)
      simpa using h1.symm
    rcases F2.eq_zero_or_eq_one (z (0, 0)) with h0 | h1
    · left
      funext ⟨r, c⟩
      by_cases hrc : r = c
      · subst hrc; rw [hdiag r, h0]; rfl
      · exact hoff r c hrc
    · right
      funext ⟨r, c⟩
      by_cases hrc : r = c
      · subst hrc; simp only [xzzxMainDiag, ↓reduceIte]; rw [hdiag r, h1]
      · simp [xzzxMainDiag, hrc, hoff r c hrc]
  · rintro (rfl | rfl)
    · have : (Pauli.ofZ (0 : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) : Pauli _) = 1 :=
        GenPauli.ext rfl rfl rfl
      rw [this]
      exact one_mem _
    · exact xzzxMainDiag_mem_normalizer m

/-- `Pauli.ofZ (xzzxMainDiag m)` is a nontrivial logical operator of `xzzxSurfaceCode m`. -/
theorem xzzxSurfaceCode_pureZ_mainDiag_logical (m : ℕ) :
    (Pauli.ofZ (xzzxMainDiag m) : Pauli _) ∈ (xzzxSurfaceCode m).normalizer ∧
      (Pauli.ofZ (xzzxMainDiag m) : Pauli _).toSymp ∉ (xzzxSurfaceCode m).hat := by
  refine ⟨xzzxMainDiag_mem_normalizer m, fun hmem => ?_⟩
  obtain ⟨P, hP, hsymp⟩ := StabCode.mem_hat.1 hmem
  have hinv : (checkerboardH m)⁻¹ P ∈ (rotatedSurfaceCode m).toStabCode :=
    StabCode.mem_mapAut.1 hP
  have hQ_fix : ∀ q : Fin (2 * m + 1) × Fin (2 * m + 1),
      ((checkerboardH m) (Pauli.ofZ (xzzxMainDiag m))).x q = 0 ∧
      ((checkerboardH m) (Pauli.ofZ (xzzxMainDiag m))).z q = xzzxMainDiag m q := by
    intro ⟨r, c⟩
    change (PauliAut.hadamardOn (oddCheckerboard m) (Pauli.ofZ (xzzxMainDiag m))).x (r, c) = 0 ∧
      (PauliAut.hadamardOn (oddCheckerboard m) (Pauli.ofZ (xzzxMainDiag m))).z (r, c) =
        xzzxMainDiag m (r, c)
    have hxz := PauliAut.hadamardOn_x_z (oddCheckerboard m) (Pauli.ofZ (xzzxMainDiag m)) (r, c)
    simp only [GenPauli.ofZ_x, GenPauli.ofZ_z, Pi.zero_apply] at hxz
    rw [hxz.1, hxz.2]
    by_cases hrc : r = c
    · subst hrc
      have hnot : (r, r) ∉ oddCheckerboard m := by
        simp only [oddCheckerboard, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      simp [hnot]
    · simp [xzzxMainDiag, hrc]
  have hP_toSymp : ((checkerboardH m)⁻¹ P).toSymp =
      (Pauli.ofZ (xzzxMainDiag m) : Pauli _).toSymp := by
    have hsymp' : (checkerboardH m (Pauli.ofZ (xzzxMainDiag m) : Pauli _)).toSymp = P.toSymp := by
      rw [hsymp]
      apply Symp.ext_xz <;> funext q
      · exact (hQ_fix q).1
      · exact (hQ_fix q).2
    obtain ⟨a, ha⟩ := GenPauli.toSymp_eq_iff.1 hsymp'
    rw [ha, map_mul, PauliAut.apply_scalar, PauliAut.inv_apply_apply, GenPauli.toSymp_mul,
      GenPauli.toSymp_scalar, zero_add]
  have hZmem : xzzxMainDiag m ∈ (rotatedSurfaceCode m).C_Z := by
    have hz : ((checkerboardH m)⁻¹ P).z ∈ (rotatedSurfaceCode m).C_Z := hinv.2.1
    have hzeq : ((checkerboardH m)⁻¹ P).z = xzzxMainDiag m := congrArg Symp.z hP_toSymp
    rwa [hzeq] at hz
  have hXmem : rotXLog m ∈ (rotatedSurfaceCode m).C_Z.dual := by
    rw [rotatedSurfaceCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    exact rotHZ_mulVec_rotXLog m
  have h0 : xzzxMainDiag m ⬝ᵥ rotXLog m = 0 := LinearCode.mem_dual.1 hXmem _ hZmem
  have h1 : xzzxMainDiag m ⬝ᵥ rotXLog m = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, xzzxMainDiag, rotXLog]
    rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c = (0 : Fin (2 * m + 1))
      · subst hc; simp [hr]
      · simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1] at h0
  exact one_ne_zero h0

/-- The XZZX surface code has NO nontrivial pure-`Z` stabilizers:
`Pauli.ofZ z ∈ xzzxSurfaceCode m ↔ z = 0`. -/
theorem xzzxSurfaceCode_pureZ_mem_iff (m : ℕ)
    (z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) :
    (Pauli.ofZ z : Pauli _) ∈ xzzxSurfaceCode m ↔ z = 0 := by
  constructor
  · intro hS
    have hN : (Pauli.ofZ z : Pauli _) ∈ (xzzxSurfaceCode m).normalizer :=
      (xzzxSurfaceCode m).mem_normalizer_of_mem hS
    rcases (xzzxSurfaceCode_pureZ_normalizer_iff m z).1 hN with rfl | rfl
    · rfl
    · exact absurd (StabCode.toSymp_mem_hat hS) (xzzxSurfaceCode_pureZ_mainDiag_logical m).2
  · rintro rfl
    have : (Pauli.ofZ (0 : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) : Pauli _) = 1 :=
      GenPauli.ext rfl rfl rfl
    rw [this]
    exact one_mem _

/-- Every pure-`Z` error `z` other than `0` and the full main diagonal `xzzxMainDiag m` (even of
weight up to `(2m + 1)² - 1`) produces a nonzero syndrome in `xzzxSurfaceCode m`. -/
theorem xzzx_pureZ_syndrome_ne_zero_of_ne (m : ℕ)
    {z : Fin (2 * m + 1) × Fin (2 * m + 1) → F2}
    (hz0 : z ≠ 0) (hzd : z ≠ xzzxMainDiag m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofZ z) ≠ 0 := by
  intro h0
  have hN := (xzzxSurfaceCode_isGeneratedBy m).syndrome_eq_zero_iff.1 h0
  rcases (xzzxSurfaceCode_pureZ_normalizer_iff m z).1 hN with rfl | rfl
  · exact hz0 rfl
  · exact hzd rfl

/-! ### Pure-`X` anti-diagonal boundary pins and classification -/

private theorem xzzx_pureX_syndrome_top (m : ℕ)
    (x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) (j : Fin m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofX x) (Sum.inl (⟨0, by omega⟩, j)) =
      x (⟨0, by omega⟩, ⟨2 * j.val + 1, by omega⟩) := by
  rw [syndrome_ofX_eq_dotProduct, dotProduct]
  let q₀ : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨0, by omega⟩, ⟨2 * j.val + 1, by omega⟩)
  rw [Finset.sum_eq_single q₀]
  · have h1 : (xzzxGenerators m (Sum.inl (⟨0, by omega⟩, j))).z q₀ = 1 := by
      rw [xzzxGenerators_inl_z]
      simp only [q₀, rotHX_apply, rotXRowInd, rotXColInd]
      simp
    rw [h1, one_mul]
  · intro q _ hq
    have h0 : (xzzxGenerators m (Sum.inl (⟨0, by omega⟩, j))).z q = 0 := by
      by_contra hnz
      rcases q with ⟨r, c⟩
      rw [xzzxGenerators_inl_z] at hnz
      simp only [ite_eq_right_iff, not_forall] at hnz
      obtain ⟨hpar, hHX⟩ := hnz
      simp only [rotHX_apply, mul_eq_zero, not_or] at hHX
      have hr : r.val = 0 ∨ r.val + 1 = 0 := by
        by_contra h; exact hHX.1 (by simp only [rotXRowInd, h, ↓reduceIte])
      have hc : c.val = 2 * j.val + (0 + 1) % 2 ∨ c.val = 2 * j.val + (0 + 1) % 2 + 1 := by
        by_contra h; exact hHX.2 (by simp only [rotXColInd, h, ↓reduceIte])
      apply hq
      ext <;> dsimp [q₀] <;> omega
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ q₀) h

private theorem xzzx_pureX_syndrome_bottom (m : ℕ)
    (x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) (j : Fin m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofX x) (Sum.inl (⟨2 * m + 1, by omega⟩, j)) =
      x (⟨2 * m, by omega⟩, ⟨2 * j.val + 1, by omega⟩) := by
  rw [syndrome_ofX_eq_dotProduct, dotProduct]
  let q₀ : Fin (2 * m + 1) × Fin (2 * m + 1) := (⟨2 * m, by omega⟩, ⟨2 * j.val + 1, by omega⟩)
  rw [Finset.sum_eq_single q₀]
  · have h1 : (xzzxGenerators m (Sum.inl (⟨2 * m + 1, by omega⟩, j))).z q₀ = 1 := by
      rw [xzzxGenerators_inl_z]
      simp only [q₀, rotHX_apply, rotXRowInd, rotXColInd]
      simp only [show (2 * m + (2 * j.val + 1)) % 2 = 1 by omega, or_true,
        show 2 * j.val + 1 = 2 * j.val + (2 * m + 1 + 1) % 2 ∨
          2 * j.val + 1 = 2 * j.val + (2 * m + 1 + 1) % 2 + 1 by omega, ↓reduceIte, mul_one]
    rw [h1, one_mul]
  · intro q _ hq
    have h0 : (xzzxGenerators m (Sum.inl (⟨2 * m + 1, by omega⟩, j))).z q = 0 := by
      by_contra hnz
      rcases q with ⟨r, c⟩
      rw [xzzxGenerators_inl_z] at hnz
      simp only [ite_eq_right_iff, not_forall] at hnz
      obtain ⟨hpar, hHX⟩ := hnz
      simp only [rotHX_apply, mul_eq_zero, not_or] at hHX
      have hr : r.val = 2 * m + 1 ∨ r.val + 1 = 2 * m + 1 := by
        by_contra h; exact hHX.1 (by simp only [rotXRowInd, h, ↓reduceIte])
      have hc : c.val = 2 * j.val + (2 * m + 1 + 1) % 2 ∨
          c.val = 2 * j.val + (2 * m + 1 + 1) % 2 + 1 := by
        by_contra h; exact hHX.2 (by simp only [rotXColInd, h, ↓reduceIte])
      apply hq
      ext <;> dsimp [q₀] <;> omega
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ q₀) h

private theorem xzzx_pureX_syndrome_left (m : ℕ)
    (x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) (i : Fin m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofX x) (Sum.inr (⟨0, by omega⟩, i)) =
      x (⟨2 * m - 2 * i.val - 2, by omega⟩, ⟨0, by omega⟩) := by
  rw [syndrome_ofX_eq_dotProduct, dotProduct]
  let q₀ : Fin (2 * m + 1) × Fin (2 * m + 1) :=
    (⟨2 * m - 2 * i.val - 2, by omega⟩, ⟨0, by omega⟩)
  rw [Finset.sum_eq_single q₀]
  · have h1 : (xzzxGenerators m (Sum.inr (⟨0, by omega⟩, i))).z q₀ = 1 := by
      rw [xzzxGenerators_inr_z]
      simp only [q₀, rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev]
      simp only [show (2 * m - 2 * i.val - 2 + 0) % 2 ≠ 1 by omega, true_or,
        show 2 * m + 1 - (2 * m - 2 * i.val - 2 + 1) = 2 * i.val + (0 + 1) % 2 ∨
          2 * m + 1 - (2 * m - 2 * i.val - 2 + 1) = 2 * i.val + (0 + 1) % 2 + 1 by omega,
        ↓reduceIte, mul_one]
    rw [h1, one_mul]
  · intro q _ hq
    have h0 : (xzzxGenerators m (Sum.inr (⟨0, by omega⟩, i))).z q = 0 := by
      by_contra hnz
      rcases q with ⟨r, c⟩
      rw [xzzxGenerators_inr_z] at hnz
      simp only [ite_eq_left_iff, not_forall] at hnz
      obtain ⟨hpar, hHZ⟩ := hnz
      simp only [rotHZ_apply, mul_eq_zero, not_or] at hHZ
      have hc : c.val = 0 ∨ c.val + 1 = 0 := by
        by_contra h; exact hHZ.1 (by simp only [rotXRowInd, h, ↓reduceIte])
      have hr : 2 * m - r.val = 2 * i.val + (0 + 1) % 2 ∨
          2 * m - r.val = 2 * i.val + (0 + 1) % 2 + 1 := by
        by_contra h; exact hHZ.2 (by simp [rotXColInd, Fin.val_rev]; omega)
      apply hq
      ext <;> dsimp [q₀] <;> omega
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ q₀) h

private theorem xzzx_pureX_syndrome_right (m : ℕ)
    (x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) (i : Fin m) :
    Pauli.syndrome (xzzxGenerators m) (Pauli.ofX x) (Sum.inr (⟨2 * m + 1, by omega⟩, i)) =
      x (⟨2 * m - 2 * i.val, by omega⟩, ⟨2 * m, by omega⟩) := by
  rw [syndrome_ofX_eq_dotProduct, dotProduct]
  let q₀ : Fin (2 * m + 1) × Fin (2 * m + 1) :=
    (⟨2 * m - 2 * i.val, by omega⟩, ⟨2 * m, by omega⟩)
  rw [Finset.sum_eq_single q₀]
  · have h1 : (xzzxGenerators m (Sum.inr (⟨2 * m + 1, by omega⟩, i))).z q₀ = 1 := by
      rw [xzzxGenerators_inr_z]
      simp only [q₀, rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev]
      simp only [show (2 * m - 2 * i.val + 2 * m) % 2 ≠ 1 by omega, or_true,
        show 2 * m + 1 - (2 * m - 2 * i.val + 1) = 2 * i.val + (2 * m + 1 + 1) % 2 ∨
          2 * m + 1 - (2 * m - 2 * i.val + 1) = 2 * i.val + (2 * m + 1 + 1) % 2 + 1 by omega,
        ↓reduceIte, mul_one]
    rw [h1, one_mul]
  · intro q _ hq
    have h0 : (xzzxGenerators m (Sum.inr (⟨2 * m + 1, by omega⟩, i))).z q = 0 := by
      by_contra hnz
      rcases q with ⟨r, c⟩
      rw [xzzxGenerators_inr_z] at hnz
      simp only [ite_eq_left_iff, not_forall] at hnz
      obtain ⟨hpar, hHZ⟩ := hnz
      simp only [rotHZ_apply, mul_eq_zero, not_or] at hHZ
      have hc : c.val = 2 * m + 1 ∨ c.val + 1 = 2 * m + 1 := by
        by_contra h; exact hHZ.1 (by simp only [rotXRowInd, h, ↓reduceIte])
      have hr : 2 * m - r.val = 2 * i.val + (2 * m + 1 + 1) % 2 ∨
          2 * m - r.val = 2 * i.val + (2 * m + 1 + 1) % 2 + 1 := by
        by_contra h; exact hHZ.2 (by simp [rotXColInd, Fin.val_rev]; omega)
      apply hq
      ext <;> dsimp [q₀] <;> omega
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ q₀) h

/-- `Pauli.ofX (xzzxAntiDiag m)` commutes with every check of `xzzxSurfaceCode m`. -/
theorem xzzxAntiDiag_mem_normalizer (m : ℕ) :
    (Pauli.ofX (xzzxAntiDiag m) : Pauli _) ∈ (xzzxSurfaceCode m).normalizer := by
  rw [← (xzzxSurfaceCode_isGeneratedBy m).syndrome_eq_zero_iff]
  funext k
  rw [syndrome_ofX_eq_dotProduct]
  change (xzzxGenerators m k).z ⬝ᵥ xzzxAntiDiag m = 0
  cases k with
  | inl p =>
    rcases p with ⟨a, j⟩
    refine Finset.sum_eq_zero fun ⟨r, c⟩ _ => ?_
    by_cases hrc : r.val + c.val = 2 * m
    · rw [xzzxGenerators_inl_z]
      have hp : (r.val + c.val) % 2 ≠ 1 := by omega
      simp [hp]
    · simp [xzzxAntiDiag, hrc]
  | inr p =>
    rcases p with ⟨b, i⟩
    set r₀ := 2 * i.val + (b.val + 1) % 2 with hr₀_def
    by_cases hanti : b.val = r₀ + 1
    · have hb1 : 1 ≤ b.val := by omega
      have hb2 : b.val ≤ 2 * m := by omega
      let q₁ : Fin (2 * m + 1) × Fin (2 * m + 1) :=
        (⟨2 * m - b.val, by omega⟩, ⟨b.val, by omega⟩)
      let q₂ : Fin (2 * m + 1) × Fin (2 * m + 1) :=
        (⟨2 * m + 1 - b.val, by omega⟩, ⟨b.val - 1, by omega⟩)
      have hne : q₁ ≠ q₂ := fun h => by
        have := congrArg (fun p : Fin (2 * m + 1) × Fin (2 * m + 1) => p.2.val) h
        simp only [q₁, q₂] at this; omega
      have hsum : (xzzxGenerators m (Sum.inr (b, i))).z ⬝ᵥ xzzxAntiDiag m =
          (xzzxGenerators m (Sum.inr (b, i))).z q₁ * xzzxAntiDiag m q₁ +
            (xzzxGenerators m (Sum.inr (b, i))).z q₂ * xzzxAntiDiag m q₂ := by
        rw [dotProduct]
        rw [← Finset.sum_subset (s₁ := ({q₁, q₂} : Finset _)) (Finset.subset_univ _)]
        · exact Finset.sum_pair hne
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          by_cases hrc : q.1.val + q.2.val = 2 * m
          · have hz0 : (xzzxGenerators m (Sum.inr (b, i))).z q = 0 := by
              rcases q with ⟨r, c⟩
              dsimp only at hrc
              rw [xzzxGenerators_inr_z]
              have hp : (r.val + c.val) % 2 ≠ 1 := by omega
              simp only [hp, ↓reduceIte, rotHZ_apply, rotXRowInd]
              have hnc : ¬ (c.val = b.val ∨ c.val + 1 = b.val) := by
                intro hc
                rcases hc with hc | hc
                · exact hq.1 (Prod.ext (Fin.ext (by dsimp [q₁]; omega)) (Fin.ext hc))
                · exact hq.2 (Prod.ext (Fin.ext (by dsimp [q₂]; omega))
                    (Fin.ext (by dsimp [q₂]; omega)))
              simp [hnc]
            rw [hz0, zero_mul]
          · simp [xzzxAntiDiag, hrc]
      rw [hsum]
      have hz1 : (xzzxGenerators m (Sum.inr (b, i))).z q₁ = 1 := by
        rw [xzzxGenerators_inr_z]
        simp only [q₁, rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev, ← hr₀_def]
        simp only [show (2 * m - b.val + b.val) % 2 ≠ 1 by omega, true_or,
          show 2 * m + 1 - (2 * m - b.val + 1) = r₀ ∨
            2 * m + 1 - (2 * m - b.val + 1) = r₀ + 1 by omega, ↓reduceIte, mul_one]
      have hz2 : (xzzxGenerators m (Sum.inr (b, i))).z q₂ = 1 := by
        rw [xzzxGenerators_inr_z]
        simp only [q₂, rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev, ← hr₀_def]
        simp only [show (2 * m + 1 - b.val + (b.val - 1)) % 2 ≠ 1 by omega,
          show b.val - 1 = b.val ∨ b.val - 1 + 1 = b.val by omega,
          show 2 * m + 1 - (2 * m + 1 - b.val + 1) = r₀ ∨
            2 * m + 1 - (2 * m + 1 - b.val + 1) = r₀ + 1 by omega, ↓reduceIte, mul_one]
      have ha1 : xzzxAntiDiag m q₁ = 1 := by simp [xzzxAntiDiag, q₁]; omega
      have ha2 : xzzxAntiDiag m q₂ = 1 := by simp [xzzxAntiDiag, q₂]; omega
      rw [hz1, hz2, ha1, ha2, mul_one, F2.add_self]
    · refine Finset.sum_eq_zero fun ⟨r, c⟩ _ => ?_
      by_cases hrc : r.val + c.val = 2 * m
      · have hz0 : (xzzxGenerators m (Sum.inr (b, i))).z (r, c) = 0 := by
          rw [xzzxGenerators_inr_z]
          have hp : (r.val + c.val) % 2 ≠ 1 := by omega
          simp only [hp, ↓reduceIte, rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev]
          by_cases hc : c.val = b.val ∨ c.val + 1 = b.val
          · have hnr : ¬ (2 * m + 1 - (r.val + 1) = 2 * i.val + (b.val + 1) % 2 ∨
                2 * m + 1 - (r.val + 1) = 2 * i.val + (b.val + 1) % 2 + 1) := by omega
            simp only [hnr, ↓reduceIte, mul_zero]
          · simp [hc]
        rw [hz0, zero_mul]
      · simp [xzzxAntiDiag, hrc]

/-- **XZZX Pure-`X` Classification Theorem**: a pure-`X` Pauli error `Pauli.ofX x` commutes with
every stabilizer of `xzzxSurfaceCode m` if and only if `x = 0` or `x = xzzxAntiDiag m`. -/
theorem xzzxSurfaceCode_pureX_normalizer_iff (m : ℕ)
    (x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) :
    (Pauli.ofX x : Pauli _) ∈ (xzzxSurfaceCode m).normalizer ↔
      x = 0 ∨ x = xzzxAntiDiag m := by
  constructor
  · intro hN
    have hsyn : Pauli.syndrome (xzzxGenerators m) (Pauli.ofX x) = 0 :=
      (xzzxSurfaceCode_isGeneratedBy m).syndrome_eq_zero_iff.2 hN
    have hstep : ∀ (r c : ℕ) (hr : r < 2 * m) (hc : c < 2 * m),
        x (⟨r, by omega⟩, ⟨c + 1, by omega⟩) = x (⟨r + 1, by omega⟩, ⟨c, by omega⟩) := by
      intro r c hr hc
      have h0 := congrFun hsyn (bulkCheckIdx m ⟨r, hr⟩ ⟨c, hc⟩)
      rw [xzzx_pureX_syndrome_bulk] at h0
      exact CharTwo.add_eq_zero.1 h0
    have hshift : ∀ (k r c : ℕ) (hr : r + k < 2 * m + 1) (hc1 : k ≤ c) (hc2 : c < 2 * m + 1),
        x (⟨r, by omega⟩, ⟨c, hc2⟩) = x (⟨r + k, hr⟩, ⟨c - k, by omega⟩) := by
      intro k
      induction k with
      | zero => intro r c hr hc1 hc2; rfl
      | succ k ih =>
        intro r c hr hc1 hc2
        have h1 := ih r c (by omega) (by omega) hc2
        have h2 := hstep (r + k) (c - k - 1) (by omega) (by omega)
        have heq1 : ((⟨r + k, by omega⟩, ⟨c - k, by omega⟩) :
              Fin (2 * m + 1) × Fin (2 * m + 1)) =
            (⟨r + k, by omega⟩, ⟨c - k - 1 + 1, by omega⟩) :=
          Prod.ext rfl (Fin.ext (by dsimp; omega))
        have heq2 : ((⟨r + k + 1, by omega⟩, ⟨c - k - 1, by omega⟩) :
              Fin (2 * m + 1) × Fin (2 * m + 1)) =
            (⟨r + (k + 1), hr⟩, ⟨c - (k + 1), by omega⟩) := by ext <;> dsimp <;> omega
        rw [h1, heq1, h2, heq2]
    have hoff : ∀ (r c : Fin (2 * m + 1)), r.val + c.val ≠ 2 * m → x (r, c) = 0 := by
      intro ⟨r, hr⟩ ⟨c, hc⟩ hne
      dsimp only at hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · rcases Nat.mod_two_eq_zero_or_one (r + c) with hev | hod
        · have h1 := hshift c r c (by omega) le_rfl hc
          have hpin := congrFun hsyn
            (Sum.inr (⟨0, by omega⟩, ⟨(2 * m - 2 - (r + c)) / 2, by omega⟩))
          rw [xzzx_pureX_syndrome_left] at hpin
          have heq2 : ((⟨r + c, by omega⟩, ⟨c - c, by omega⟩) :
                Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨2 * m - 2 * ((2 * m - 2 - (r + c)) / 2) - 2, by omega⟩, ⟨0, by omega⟩) := by
            ext <;> dsimp <;> omega
          rw [h1, heq2, hpin]; rfl
        · have h1 := hshift r 0 (r + c) (by omega) (by omega) (by omega)
          have hpin := congrFun hsyn (Sum.inl (⟨0, by omega⟩, ⟨(r + c - 1) / 2, by omega⟩))
          rw [xzzx_pureX_syndrome_top] at hpin
          have heq1 : ((⟨r, hr⟩, ⟨c, hc⟩) : Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨0 + r, by omega⟩, ⟨r + c - r, by omega⟩) := by ext <;> dsimp <;> omega
          have heq2 : ((⟨0, by omega⟩, ⟨r + c, by omega⟩) : Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨0, by omega⟩, ⟨2 * ((r + c - 1) / 2) + 1, by omega⟩) :=
            Prod.ext rfl (Fin.ext (by dsimp; omega))
          rw [heq1, ← h1, heq2, hpin]; rfl
      · rcases Nat.mod_two_eq_zero_or_one (r + c) with hev | hod
        · have h1 := hshift (2 * m - c) (r + c - 2 * m) (2 * m) (by omega) (by omega) (by omega)
          have hpin := congrFun hsyn
            (Sum.inr (⟨2 * m + 1, by omega⟩, ⟨(4 * m - (r + c)) / 2, by omega⟩))
          rw [xzzx_pureX_syndrome_right] at hpin
          have heq1 : ((⟨r, hr⟩, ⟨c, hc⟩) : Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨r + c - 2 * m + (2 * m - c), by omega⟩, ⟨2 * m - (2 * m - c), by omega⟩) := by
            ext <;> dsimp <;> omega
          have heq2 : ((⟨r + c - 2 * m, by omega⟩, ⟨2 * m, by omega⟩) :
                Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨2 * m - 2 * ((4 * m - (r + c)) / 2), by omega⟩, ⟨2 * m, by omega⟩) :=
            Prod.ext (Fin.ext (by dsimp; omega)) rfl
          rw [heq1, ← h1, heq2, hpin]; rfl
        · have h1 := hshift (2 * m - r) r c (by omega) (by omega) hc
          have hpin := congrFun hsyn
            (Sum.inl (⟨2 * m + 1, by omega⟩, ⟨(r + c - 2 * m - 1) / 2, by omega⟩))
          rw [xzzx_pureX_syndrome_bottom] at hpin
          have heq2 : ((⟨r + (2 * m - r), by omega⟩, ⟨c - (2 * m - r), by omega⟩) :
                Fin (2 * m + 1) × Fin (2 * m + 1)) =
              (⟨2 * m, by omega⟩, ⟨2 * ((r + c - 2 * m - 1) / 2) + 1, by omega⟩) := by
            ext <;> dsimp <;> omega
          rw [h1, heq2, hpin]; rfl
    have hdiag : ∀ r : Fin (2 * m + 1),
        x (r, r.rev) = x (⟨0, by omega⟩, ⟨2 * m, by omega⟩) := by
      intro ⟨r, hr⟩
      have h1 := hshift r 0 (2 * m) (by omega) (by omega) (by omega)
      have heq : ((⟨r, hr⟩, (⟨r, hr⟩ : Fin (2 * m + 1)).rev) :
            Fin (2 * m + 1) × Fin (2 * m + 1)) =
          (⟨0 + r, by omega⟩, ⟨2 * m - r, by omega⟩) :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      rw [heq, ← h1]
    rcases F2.eq_zero_or_eq_one (x (⟨0, by omega⟩, ⟨2 * m, by omega⟩)) with h0 | h1
    · left
      funext ⟨r, c⟩
      by_cases hrc : r.val + c.val = 2 * m
      · have hcr : c = r.rev := Fin.ext (by rw [Fin.val_rev]; omega)
        rw [hcr, hdiag r, h0]; rfl
      · exact hoff r c hrc
    · right
      funext ⟨r, c⟩
      by_cases hrc : r.val + c.val = 2 * m
      · have hcr : c = r.rev := Fin.ext (by rw [Fin.val_rev]; omega)
        simp only [xzzxAntiDiag, hrc, ↓reduceIte]
        rw [hcr, hdiag r, h1]
      · simp [xzzxAntiDiag, hrc, hoff r c hrc]
  · rintro (rfl | rfl)
    · have : (Pauli.ofX (0 : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) : Pauli _) = 1 :=
        GenPauli.ext rfl rfl rfl
      rw [this]
      exact one_mem _
    · exact xzzxAntiDiag_mem_normalizer m

/-- The pure-`Z` main diagonal and pure-`X` anti-diagonal anticommute, meeting at `(m, m)`. -/
theorem xzzxMainDiag_anticommute_xzzxAntiDiag (m : ℕ) :
    ¬ Commute (Pauli.ofZ (xzzxMainDiag m) : Pauli _) (Pauli.ofX (xzzxAntiDiag m)) := by
  intro hcomm
  rw [Commute.symm_iff, CSSCode.commute_ofX_ofZ_iff] at hcomm
  have h1 : xzzxAntiDiag m ⬝ᵥ xzzxMainDiag m = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, xzzxAntiDiag, xzzxMainDiag]
    rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (2 * m + 1))]
    · rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (2 * m + 1))]
      · have hm : m + m = 2 * m := by omega
        simp [hm]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hrc : r = c
      · subst hrc
        have hne : r.val + r.val ≠ 2 * m := fun heq => hr (Fin.ext (by dsimp; omega))
        simp [hne]
      · simp [hrc]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1] at hcomm
  exact one_ne_zero hcomm

/-- The XZZX surface code has NO nontrivial pure-`X` stabilizers:
`Pauli.ofX x ∈ xzzxSurfaceCode m ↔ x = 0`. -/
theorem xzzxSurfaceCode_pureX_mem_iff (m : ℕ)
    (x : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) :
    (Pauli.ofX x : Pauli _) ∈ xzzxSurfaceCode m ↔ x = 0 := by
  constructor
  · intro hS
    have hN : (Pauli.ofX x : Pauli _) ∈ (xzzxSurfaceCode m).normalizer :=
      (xzzxSurfaceCode m).mem_normalizer_of_mem hS
    rcases (xzzxSurfaceCode_pureX_normalizer_iff m x).1 hN with rfl | rfl
    · rfl
    · exact absurd
        ((StabCode.mem_normalizer.1 (xzzxMainDiag_mem_normalizer m) _ hS).symm)
        (xzzxMainDiag_anticommute_xzzxAntiDiag m)
  · rintro rfl
    have : (Pauli.ofX (0 : Fin (2 * m + 1) × Fin (2 * m + 1) → F2) : Pauli _) = 1 :=
      GenPauli.ext rfl rfl rfl
    rw [this]
    exact one_mem _

end XZZXSurfaceCode

/-! ## Part 3: Bravyi–Terhal–Poulin (BPT) 2D Local Stabilizer Code Tradeoffs -/

namespace BPT

/-! ### Stabilizer Erasure Singleton Bound -/

private theorem finrank_symp_supported {ι : Type*} (C : Finset ι) :
    finrank F2 (Symp.supported (C : Set ι) : Submodule F2 (Symp ι F2)) = 2 * C.card := by
  classical
  let e : (Symp.supported (C : Set ι) : Submodule F2 (Symp ι F2)) ≃ₗ[F2]
      ({i // i ∈ C} → F2) × ({i // i ∈ C} → F2) :=
    { toFun := fun v => (fun i => Symp.x v.val i.val, fun i => Symp.z v.val i.val)
      map_add' := fun _ _ => Prod.ext rfl rfl
      map_smul' := fun _ _ => Prod.ext rfl rfl
      invFun := fun p =>
        ⟨Symp.mk (fun i => if h : i ∈ C then p.1 ⟨i, h⟩ else 0)
          (fun i => if h : i ∈ C then p.2 ⟨i, h⟩ else 0),
          fun i hi => by simp [Finset.mem_coe.not.1 hi]⟩
      left_inv := fun v => by
        apply Subtype.ext
        apply Symp.ext_xz <;> funext i <;> by_cases hi : i ∈ C
        · simp [hi]
        · simp [hi, (v.property i hi).1]
        · simp [hi]
        · simp [hi, (v.property i hi).2]
      right_inv := fun p => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [hi]) }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, two_mul]

/-- **Stabilizer Erasure Singleton Bound** (Bravyi–Terhal 2009 / Bravyi–Poulin–Terhal 2010):
if a stabilizer code `S` corrects erasures on `A` and corrects erasures on `B`, and `A ∪ B ∪ C`
covers all physical qubits, then `S.numLogical ≤ C.card`. -/
theorem numLogical_le_card_of_correctsErasure {ι : Type*} [Fintype ι]
    {S : StabCode ι} {A B C : Finset ι}
    (hA : S.CorrectsErasure A) (hB : S.CorrectsErasure B)
    (hcover : ∀ i : ι, i ∈ A ∨ i ∈ B ∨ i ∈ C) :
    S.numLogical ≤ C.card := by
  classical
  have hcleanA : Symp.dual S.hat ≤ S.hat ⊔ Symp.supported (A : Set ι)ᶜ := by
    have h1 := Symp.dual_le_dual (StabCode.correctsErasure_iff_symp.1 hA)
    rwa [Symp.dual_inf, Symp.dual_dual, Symp.dual_supported] at h1
  set U : Submodule F2 (Symp ι F2) := Symp.dual S.hat ⊓ Symp.supported (A : Set ι)ᶜ
  have hsup : S.hat ⊔ U = Symp.dual S.hat := by
    refine le_antisymm (sup_le S.hat_le_dual inf_le_left) fun v hv => ?_
    obtain ⟨s, hs, w, hw, hsw⟩ := Submodule.mem_sup.1 (hcleanA hv)
    have hwD : w ∈ Symp.dual S.hat := by
      have : w = v - s := by rw [← hsw]; abel
      rw [this]
      exact sub_mem hv (S.hat_le_dual hs)
    rw [← hsw]
    exact Submodule.add_mem_sup hs ⟨hwD, hw⟩
  have hdimU : finrank F2 U = finrank F2 (S.hat ⊓ U : Submodule F2 (Symp ι F2)) +
      2 * S.numLogical := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.hat U
    rw [hsup, S.finrank_dual_hat] at hmod
    have hr := S.rank_add_numLogical
    rw [StabCode.rank] at hr
    omega
  let resC : U →ₗ[F2] (Symp.supported (C : Set ι) : Submodule F2 (Symp ι F2)) :=
    { toFun := fun u => ⟨Symp.restrict (C : Set ι) u.val, Symp.restrict_mem_supported _ _⟩
      map_add' := fun u v => Subtype.ext (map_add _ _ _)
      map_smul' := fun c u => Subtype.ext (map_smul _ _ _) }
  have hker_le : (LinearMap.ker resC).map U.subtype ≤ S.hat ⊓ U := by
    rintro _ ⟨⟨u, hu⟩, hker, rfl⟩
    refine ⟨?_, hu⟩
    have huC : ∀ i ∈ C, u (Sum.inl i) = 0 ∧ u (Sum.inr i) = 0 := by
      intro i hi
      have h0 : Symp.restrict (C : Set ι) u = 0 := congrArg Subtype.val hker
      have h1 := congrFun h0 (Sum.inl i)
      have h2 := congrFun h0 (Sum.inr i)
      simp only [Symp.restrict_apply_inl, Symp.restrict_apply_inr, Finset.mem_coe, hi, ↓reduceIte,
        Pi.zero_apply] at h1 h2
      exact ⟨h1, h2⟩
    have huB : u ∈ Symp.supported (B : Set ι) := by
      intro i hi
      rcases hcover i with hiA | hiB | hiC
      · exact hu.2 i (Set.notMem_compl_iff.2 hiA)
      · exact absurd hiB hi
      · exact huC i hiC
    exact StabCode.correctsErasure_iff_symp.1 hB ⟨hu.1, huB⟩
  have hker_dim : finrank F2 (LinearMap.ker resC) ≤
      finrank F2 (S.hat ⊓ U : Submodule F2 (Symp ι F2)) := by
    rw [← Submodule.finrank_map_subtype_eq U (LinearMap.ker resC)]
    exact Submodule.finrank_mono hker_le
  have hrange_dim : finrank F2 (LinearMap.range resC) ≤ 2 * C.card := by
    calc finrank F2 (LinearMap.range resC)
        ≤ finrank F2 (Symp.supported (C : Set ι) : Submodule F2 (Symp ι F2)) :=
          Submodule.finrank_le _
      _ = 2 * C.card := finrank_symp_supported C
  have hrn := LinearMap.finrank_range_add_finrank_ker resC
  omega

/-- If `A` and `B` are both correctable erasures covering all qubits, then `S` encodes `0`
logical qubits. -/
theorem numLogical_eq_zero_of_correctsErasure_union {ι : Type*} [Fintype ι]
    {S : StabCode ι} {A B : Finset ι}
    (hA : S.CorrectsErasure A) (hB : S.CorrectsErasure B)
    (hcover : ∀ i : ι, i ∈ A ∨ i ∈ B) :
    S.numLogical = 0 := by
  have h := numLogical_le_card_of_correctsErasure (C := ∅) hA hB fun i =>
    (hcover i).imp id Or.inl
  simpa using h

/-! ### 2D Locality, Separation, Separated-Union Lemma, and BPT Expansion Lemma -/

/-- A stabilizer code `S` on the `L × L` grid `Fin L × Fin L` is 2D spatially local with
interaction range `r` if `S` is generated by a set `G` of Pauli operators each fitting inside an
`r × r` box (every pair of qubits in `g.support` has `L_∞`-distance strictly less than `r`). -/
def IsLocal2D (L r : ℕ) (S : StabCode (Fin L × Fin L)) : Prop :=
  ∃ G : Set (Pauli (Fin L × Fin L)),
    Subgroup.closure G = S.toSubgroup ∧
    ∀ g ∈ G, ∀ p ∈ g.support, ∀ q ∈ g.support,
      p.1.val < q.1.val + r ∧ p.2.val < q.2.val + r

/-- Two regions `U, V ⊆ Fin L × Fin L` are `r`-separated when every `p ∈ U` and `q ∈ V` have
`L_∞`-distance at least `r`. -/
def IsSeparated {L : ℕ} (r : ℕ) (U V : Finset (Fin L × Fin L)) : Prop :=
  ∀ p ∈ U, ∀ q ∈ V,
    q.1.val + r ≤ p.1.val ∨ p.1.val + r ≤ q.1.val ∨
    q.2.val + r ≤ p.2.val ∨ p.2.val + r ≤ q.2.val

theorem IsSeparated.disjoint {L r : ℕ} (hr : 1 ≤ r) {U V : Finset (Fin L × Fin L)}
    (h : IsSeparated r U V) : Disjoint U V := by
  rw [Finset.disjoint_left]
  intro p hpU hpV
  have hsep := h p hpU p hpV
  omega

theorem IsSeparated.symm {L r : ℕ} {U V : Finset (Fin L × Fin L)}
    (h : IsSeparated r U V) : IsSeparated r V U := by
  intro q hq p hp
  rcases h p hp q hq with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

/-- A generator of range `r` cannot meet two `r`-separated regions simultaneously. -/
private theorem disjoint_or_disjoint_of_isSeparated {L r : ℕ}
    {g : Pauli (Fin L × Fin L)} {U V : Finset (Fin L × Fin L)}
    (hg : ∀ p ∈ g.support, ∀ q ∈ g.support, p.1.val < q.1.val + r ∧ p.2.val < q.2.val + r)
    (hsep : IsSeparated r U V) :
    Disjoint g.support U ∨ Disjoint g.support V := by
  by_contra h
  rw [not_or, Finset.not_disjoint_iff, Finset.not_disjoint_iff] at h
  obtain ⟨⟨p, hpg, hpU⟩, ⟨q, hqg, hqV⟩⟩ := h
  have h1 := hg p hpg q hqg
  have h2 := hg q hqg p hpg
  have h3 := hsep p hpU q hqV
  omega

/-- Membership in `Symp.dual S.hat` can be checked against any generating set `G` of `S`. -/
private theorem mem_dual_hat_of_closure {ι : Type*} [Fintype ι] {S : StabCode ι}
    {G : Set (Pauli ι)} (hG : Subgroup.closure G = S.toSubgroup) {v : Symp ι F2}
    (hv : ∀ g ∈ G, Symp.form g.toSymp v = 0) : v ∈ Symp.dual S.hat := by
  rintro _ ⟨P, hP, rfl⟩
  have hP' : P ∈ Subgroup.closure G := by rwa [hG]
  clear hP
  induction hP' using Subgroup.closure_induction with
  | mem g hg => exact hv g hg
  | one => simp
  | mul P Q _ _ ihP ihQ =>
    rw [GenPauli.toSymp_mul, map_add, LinearMap.add_apply, ihP, ihQ, add_zero]
  | inv P _ ihP =>
    rw [GenPauli.toSymp_inv, map_neg, LinearMap.neg_apply, ihP, neg_zero]

/-- **BPT Separated-Union Lemma**: if `U` and `V` are `r`-separated correctable erasure regions of
a range-`r` 2D local code `S`, then `U ∪ V` is also correctable. -/
theorem correctsErasure_union_of_separated {L r : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) (hr : 1 ≤ r) {U V : Finset (Fin L × Fin L)}
    (hU : S.CorrectsErasure U) (hV : S.CorrectsErasure V) (hsep : IsSeparated r U V) :
    S.CorrectsErasure (U ∪ V) := by
  obtain ⟨G, hG, hbox⟩ := hloc
  have hdisj : Disjoint U V := hsep.disjoint hr
  rw [StabCode.correctsErasure_iff_symp]
  intro v ⟨hvD, hvUV⟩
  let vU : Symp (Fin L × Fin L) F2 := Symp.restrict (U : Set (Fin L × Fin L)) v
  let vV : Symp (Fin L × Fin L) F2 := Symp.restrict (V : Set (Fin L × Fin L)) v
  have hv_split : v = vU + vV := by
    apply Symp.ext_xz <;> funext p
    · change v (Sum.inl p) = (if p ∈ U then v (Sum.inl p) else 0) +
        (if p ∈ V then v (Sum.inl p) else 0)
      by_cases hpU : p ∈ U
      · have hpV : p ∉ V := Finset.disjoint_left.1 hdisj hpU
        simp [hpU, hpV]
      · by_cases hpV : p ∈ V
        · simp [hpU, hpV]
        · have hpUV : p ∉ ((U ∪ V : Finset _) : Set _) := by simp [hpU, hpV]
          simp [hpU, hpV, (hvUV p hpUV).1]
    · change v (Sum.inr p) = (if p ∈ U then v (Sum.inr p) else 0) +
        (if p ∈ V then v (Sum.inr p) else 0)
      by_cases hpU : p ∈ U
      · have hpV : p ∉ V := Finset.disjoint_left.1 hdisj hpU
        simp [hpU, hpV]
      · by_cases hpV : p ∈ V
        · simp [hpU, hpV]
        · have hpUV : p ∉ ((U ∪ V : Finset _) : Set _) := by simp [hpU, hpV]
          simp [hpU, hpV, (hvUV p hpUV).2]
  have hvU_D : vU ∈ Symp.dual S.hat := by
    refine mem_dual_hat_of_closure hG fun g hg => ?_
    have hgS : g ∈ S := by
      rw [← StabCode.mem_toSubgroup, ← hG]
      exact Subgroup.subset_closure hg
    have hgv : Symp.form g.toSymp v = 0 := hvD g.toSymp (StabCode.toSymp_mem_hat hgS)
    rcases disjoint_or_disjoint_of_isSeparated (hbox g hg) hsep with hdgU | hdgV
    · refine Symp.form_eq_zero_of_disjoint (s := (g.support : Set _)) (t := (U : Set _))
        (Finset.disjoint_coe.2 hdgU) ?_ (Symp.restrict_mem_supported _ _)
      exact Symp.mem_supported_iff.2 subset_rfl
    · have hgvV : Symp.form g.toSymp vV = 0 :=
        Symp.form_eq_zero_of_disjoint (s := (g.support : Set _)) (t := (V : Set _))
          (Finset.disjoint_coe.2 hdgV) (Symp.mem_supported_iff.2 subset_rfl)
          (Symp.restrict_mem_supported _ _)
      rw [hv_split, map_add, hgvV, add_zero] at hgv
      exact hgv
  have hvU_S : vU ∈ S.hat :=
    StabCode.correctsErasure_iff_symp.1 hU ⟨hvU_D, Symp.restrict_mem_supported _ _⟩
  have hvV_D : vV ∈ Symp.dual S.hat := by
    have : vV = v - vU := by rw [hv_split]; abel
    rw [this]
    exact sub_mem hvD (S.hat_le_dual hvU_S)
  have hvV_S : vV ∈ S.hat :=
    StabCode.correctsErasure_iff_symp.1 hV ⟨hvV_D, Symp.restrict_mem_supported _ _⟩
  rw [hv_split]
  exact add_mem hvU_S hvV_S

/-- Multi-region separated union: any finite family of pairwise `r`-separated correctable regions
has a correctable union. -/
theorem correctsErasure_biUnion_of_separated {α : Type*}
    {L r : ℕ} {S : StabCode (Fin L × Fin L)} (hloc : IsLocal2D L r S) (hr : 1 ≤ r)
    (I : Finset α) (F : α → Finset (Fin L × Fin L))
    (hcorr : ∀ i ∈ I, S.CorrectsErasure (F i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsSeparated r (F i) (F j)) :
    S.CorrectsErasure (I.biUnion F) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, StabCode.correctsErasure_iff_symp]
    intro v ⟨_, hv⟩
    rw [Finset.coe_empty, Symp.supported_empty, SetLike.mem_coe, Submodule.mem_bot] at hv
    rw [hv]
    exact zero_mem _
  | insert a I ha ih =>
    rw [Finset.biUnion_insert]
    have hFa : S.CorrectsErasure (F a) := hcorr a (Finset.mem_insert_self a I)
    have hFI : S.CorrectsErasure (I.biUnion F) :=
      ih (fun i hi => hcorr i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hsep i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)
    have hsep' : IsSeparated r (F a) (I.biUnion F) := by
      intro p hp q hq
      obtain ⟨j, hjI, hqj⟩ := Finset.mem_biUnion.1 hq
      exact hsep a (Finset.mem_insert_self a I) j (Finset.mem_insert_of_mem hjI)
        (fun h => ha (h ▸ hjI)) p hp q hqj
    exact correctsErasure_union_of_separated hloc hr hFa hFI hsep'

/-- **Bravyi–Poulin–Terhal Expansion Lemma** (PRL 104, 050503 (2010), Lemma 2): if `M₁` is
correctable, `M₂` is correctable, and `M₂` forms a width-`r` collar separating `M₁` from
`(M₁ ∪ M₂)ᶜ`, then `M₁ ∪ M₂` is correctable. -/
theorem correctsErasure_union_of_collar {L r : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) {M₁ M₂ : Finset (Fin L × Fin L)}
    (hM₁ : S.CorrectsErasure M₁) (hM₂ : S.CorrectsErasure M₂)
    (hcollar : IsSeparated r M₁ (M₁ ∪ M₂)ᶜ) :
    S.CorrectsErasure (M₁ ∪ M₂) := by
  obtain ⟨G, hG, hbox⟩ := hloc
  have hclean₂ : Symp.dual S.hat ≤ S.hat ⊔ Symp.supported (M₂ : Set (Fin L × Fin L))ᶜ := by
    have h1 := Symp.dual_le_dual (StabCode.correctsErasure_iff_symp.1 hM₂)
    rwa [Symp.dual_inf, Symp.dual_dual, Symp.dual_supported] at h1
  rw [StabCode.correctsErasure_iff_symp]
  intro v ⟨hvD, hvM⟩
  rw [← Symp.dual_dual S.hat]
  intro w hwD
  -- Clean `w` off the collar `M₂`
  obtain ⟨s, hs, w', hw'M₂, hsw⟩ := Submodule.mem_sup.1 (hclean₂ hwD)
  have hw'D : w' ∈ Symp.dual S.hat := by
    have : w' = w - s := by rw [← hsw]; abel
    rw [this]
    exact sub_mem hwD (S.hat_le_dual hs)
  let w₁ : Symp (Fin L × Fin L) F2 := Symp.restrict (M₁ : Set (Fin L × Fin L)) w'
  let wOut : Symp (Fin L × Fin L) F2 :=
    Symp.restrict (((M₁ ∪ M₂)ᶜ : Finset (Fin L × Fin L)) : Set (Fin L × Fin L)) w'
  have hw₁M := Symp.restrict_mem_supported ((M₁ : Finset (Fin L × Fin L)) : Set (Fin L × Fin L)) w'
  have hwOutM := Symp.restrict_mem_supported
    (((M₁ ∪ M₂)ᶜ : Finset (Fin L × Fin L)) : Set (Fin L × Fin L)) w'
  have hw'_split : w' = w₁ + wOut := by
    apply Symp.ext_xz <;> funext p
    · change w' (Sum.inl p) = (if p ∈ M₁ then w' (Sum.inl p) else 0) +
        (if p ∈ (M₁ ∪ M₂)ᶜ then w' (Sum.inl p) else 0)
      by_cases hp₂ : p ∈ M₂
      · have h0 := (hw'M₂ p (Set.notMem_compl_iff.2 hp₂)).1
        simp [h0, hp₂]
      · by_cases hp₁ : p ∈ M₁
        · simp [hp₁]
        · simp [hp₁, hp₂]
    · change w' (Sum.inr p) = (if p ∈ M₁ then w' (Sum.inr p) else 0) +
        (if p ∈ (M₁ ∪ M₂)ᶜ then w' (Sum.inr p) else 0)
      by_cases hp₂ : p ∈ M₂
      · have h0 := (hw'M₂ p (Set.notMem_compl_iff.2 hp₂)).2
        simp [h0, hp₂]
      · by_cases hp₁ : p ∈ M₁
        · simp [hp₁]
        · simp [hp₁, hp₂]
  have hw₁_D : w₁ ∈ Symp.dual S.hat := by
    refine mem_dual_hat_of_closure hG fun g hg => ?_
    have hgS : g ∈ S := by
      rw [← StabCode.mem_toSubgroup, ← hG]
      exact Subgroup.subset_closure hg
    have hgw' : Symp.form g.toSymp w' = 0 := hw'D g.toSymp (StabCode.toSymp_mem_hat hgS)
    rcases disjoint_or_disjoint_of_isSeparated (hbox g hg) hcollar with hdg₁ | hdgOut
    · exact Symp.form_eq_zero_of_disjoint (s := (g.support : Set _)) (t := (M₁ : Set _))
        (Finset.disjoint_coe.2 hdg₁) (Symp.mem_supported_iff.2 subset_rfl) hw₁M
    · have hgwOut : Symp.form g.toSymp wOut = 0 :=
        Symp.form_eq_zero_of_disjoint (s := (g.support : Set _))
          (t := (((M₁ ∪ M₂)ᶜ : Finset _) : Set _))
          (Finset.disjoint_coe.2 hdgOut) (Symp.mem_supported_iff.2 subset_rfl) hwOutM
      rw [hw'_split, map_add, hgwOut, add_zero] at hgw'
      exact hgw'
  have hw₁_S : w₁ ∈ S.hat :=
    StabCode.correctsErasure_iff_symp.1 hM₁ ⟨hw₁_D, hw₁M⟩
  have hform_s : Symp.form s v = 0 := hvD s hs
  have hform_w₁ : Symp.form w₁ v = 0 := hvD w₁ hw₁_S
  have hform_wOut : Symp.form wOut v = 0 :=
    Symp.form_eq_zero_of_disjoint (s := (((M₁ ∪ M₂)ᶜ : Finset _) : Set _))
      (t := ((M₁ ∪ M₂ : Finset _) : Set _))
      (Finset.disjoint_coe.2 disjoint_compl_left) hwOutM hvM
  rw [← hsw, map_add, LinearMap.add_apply, hform_s, zero_add, hw'_split, map_add,
    LinearMap.add_apply, hform_w₁, hform_wOut, add_zero]

/-! ### Bravyi–Terhal 2D Distance Bound `d ≤ r * L` -/

/-- The axis-aligned box `[x₀, x₁) × [y₀, y₁)` clipped to `Fin L × Fin L`. -/
def box (L x₀ x₁ y₀ y₁ : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun p => x₀ ≤ p.1.val ∧ p.1.val < x₁ ∧ y₀ ≤ p.2.val ∧ p.2.val < y₁

/-- Cardinality of a clipped box is at most `(x₁ - x₀) * (y₁ - y₀)`. -/
theorem card_box_le (L x₀ x₁ y₀ y₁ : ℕ) :
    (box L x₀ x₁ y₀ y₁).card ≤ (x₁ - x₀) * (y₁ - y₀) := by
  let sx : Finset (Fin L) := Finset.univ.filter fun x => x₀ ≤ x.val ∧ x.val < x₁
  let sy : Finset (Fin L) := Finset.univ.filter fun y => y₀ ≤ y.val ∧ y.val < y₁
  have hsub : box L x₀ x₁ y₀ y₁ ⊆ sx ×ˢ sy := by
    intro ⟨x, y⟩ hp
    simp only [box, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1, hp.2.1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2.2.1, hp.2.2.2⟩⟩
  have hcard1D : ∀ a b : ℕ, (Finset.univ.filter fun x : Fin L => a ≤ x.val ∧ x.val < b).card ≤
      b - a := by
    intro a b
    let S := Finset.univ.filter fun x : Fin L => a ≤ x.val ∧ x.val < b
    have hinj : Set.InjOn (fun x : Fin L => x.val - a) (S : Set (Fin L)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact Fin.ext (by omega)
    have himg : S.image (fun x : Fin L => x.val - a) ⊆ Finset.range (b - a) := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ht
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_range.2 (by omega)
    calc S.card = (S.image (fun x : Fin L => x.val - a)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (b - a)).card := Finset.card_le_card himg
      _ = b - a := Finset.card_range _
  calc (box L x₀ x₁ y₀ y₁).card
      ≤ (sx ×ˢ sy).card := Finset.card_le_card hsub
    _ = sx.card * sy.card := Finset.card_product _ _
    _ ≤ (x₁ - x₀) * (y₁ - y₀) := Nat.mul_le_mul (hcard1D x₀ x₁) (hcard1D y₀ y₁)

/-- **Bravyi–Terhal No-Go Distance Bound** (New J. Phys. 11, 043029 (2009), `0810.1983`):
no 2D range-`r` local stabilizer code on `Fin L × Fin L` encoding at least one logical qubit can
have distance `≥ r * L + 1`. -/
theorem not_distGE_strip {L r : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) (hr : 1 ≤ r) (hk : 1 ≤ S.numLogical) :
    ¬ S.DistGE (r * L + 1) := by
  intro hd
  let strip : Fin (L / r + 1) → Finset (Fin L × Fin L) :=
    fun k => box L (k.val * r) ((k.val + 1) * r) 0 L
  have hstrip_corr : ∀ k : Fin (L / r + 1), S.CorrectsErasure (strip k) := by
    intro k
    refine StabCode.correctsErasure_of_card_lt hd ?_
    have hcard := card_box_le L (k.val * r) ((k.val + 1) * r) 0 L
    have hsub : (k.val + 1) * r - k.val * r = r := by rw [add_mul, one_mul]; omega
    rw [hsub, Nat.sub_zero] at hcard
    change (box L (k.val * r) ((k.val + 1) * r) 0 L).card < r * L + 1
    omega
  have hstrip_sep : ∀ k₁ k₂ : Fin (L / r + 1),
      k₁.val % 2 = k₂.val % 2 → k₁ ≠ k₂ → IsSeparated r (strip k₁) (strip k₂) := by
    intro k₁ k₂ hpar hne p hp q hq
    simp only [strip, box, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hne' : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · have h2 : k₁.val + 2 ≤ k₂.val := by omega
      have hmul : (k₁.val + 2) * r ≤ k₂.val * r := Nat.mul_le_mul_right r h2
      have : p.1.val + r ≤ q.1.val := by linarith
      exact Or.inr (Or.inl this)
    · have h2 : k₂.val + 2 ≤ k₁.val := by omega
      have hmul : (k₂.val + 2) * r ≤ k₁.val * r := Nat.mul_le_mul_right r h2
      have : q.1.val + r ≤ p.1.val := by linarith
      exact Or.inl this
  let Ieven : Finset (Fin (L / r + 1)) := Finset.univ.filter fun k => k.val % 2 = 0
  let Iodd : Finset (Fin (L / r + 1)) := Finset.univ.filter fun k => k.val % 2 = 1
  have hA : S.CorrectsErasure (Ieven.biUnion strip) :=
    correctsErasure_biUnion_of_separated hloc hr Ieven strip (fun k _ => hstrip_corr k)
      fun k₁ hk₁ k₂ hk₂ hne =>
        hstrip_sep k₁ k₂
          ((Finset.mem_filter.1 hk₁).2.trans (Finset.mem_filter.1 hk₂).2.symm) hne
  have hB : S.CorrectsErasure (Iodd.biUnion strip) :=
    correctsErasure_biUnion_of_separated hloc hr Iodd strip (fun k _ => hstrip_corr k)
      fun k₁ hk₁ k₂ hk₂ hne =>
        hstrip_sep k₁ k₂
          ((Finset.mem_filter.1 hk₁).2.trans (Finset.mem_filter.1 hk₂).2.symm) hne
  have hcover : ∀ p : Fin L × Fin L, p ∈ Ieven.biUnion strip ∨ p ∈ Iodd.biUnion strip := by
    intro ⟨x, y⟩
    have hq_lt : x.val / r < L / r + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt x.isLt))
    let k : Fin (L / r + 1) := ⟨x.val / r, hq_lt⟩
    have hmem : (x, y) ∈ strip k := by
      simp only [strip, box, Finset.mem_filter, Finset.mem_univ, true_and, k]
      refine ⟨?_, ?_, Nat.zero_le _, y.isLt⟩
      · exact Nat.div_mul_le_self x.val r
      · rw [add_mul, one_mul]
        have hdm := Nat.div_add_mod x.val r
        have hmod := Nat.mod_lt x.val (by omega : 0 < r)
        nlinarith
    rcases Nat.mod_two_eq_zero_or_one k.val with hev | hod
    · exact Or.inl (Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hev⟩, hmem⟩)
    · exact Or.inr (Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hod⟩, hmem⟩)
  have hk0 := numLogical_eq_zero_of_correctsErasure_union hA hB hcover
  omega

/-- **Bravyi–Terhal Distance Bound**: every 2D range-`r` local stabilizer code on `Fin L × Fin L`
with `k ≥ 1` satisfies `S.distance ≤ r * L`. -/
theorem bpt_distance_le {L r : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) (hr : 1 ≤ r) (hk : 1 ≤ S.numLogical) :
    S.distance ≤ (r * L : ℕ) := by
  by_contra hgt
  rw [not_le] at hgt
  have hle : ((r * L + 1 : ℕ) : ℕ∞) ≤ S.distance := by
    cases h : S.distance with
    | top => exact le_top
    | coe d =>
      rw [h] at hgt
      have hlt : r * L < d := Nat.cast_lt.1 hgt
      exact Nat.cast_le.2 (by omega)
  exact not_distGE_strip hloc hr hk (StabCode.le_distance_iff.1 hle)

/-! ### Concentric Collar Induction and Bravyi–Poulin–Terhal `k d² ≤ 500 r⁴ L²` Tradeoff -/

/-- **Concentric Collar Induction**: in a 2D range-`r` local stabilizer code of distance at least
`d`, every `(2 T r) × (2 T r)` square (even clipped against the grid boundary) is a correctable
erasure whenever `8 * T * r ^ 2 < d`. -/
theorem correctsErasure_square {L r d T : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) (hd : S.DistGE d) (hTr : 8 * T * r ^ 2 < d)
    (x₀ y₀ : ℕ) :
    S.CorrectsErasure (box L x₀ (x₀ + 2 * T * r) y₀ (y₀ + 2 * T * r)) := by
  let M : ℕ → Finset (Fin L × Fin L) := fun t =>
    box L (x₀ + (T - t) * r) (x₀ + (T + t) * r) (y₀ + (T - t) * r) (y₀ + (T + t) * r)
  have hM : ∀ t ≤ T, S.CorrectsErasure (M t) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hempty : M 0 = ∅ := by
        ext p
        simp only [M, box, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero, add_zero,
          Finset.notMem_empty, iff_false]
        omega
      rw [hempty, StabCode.correctsErasure_iff_symp]
      intro v ⟨_, hv⟩
      rw [Finset.coe_empty, Symp.supported_empty, SetLike.mem_coe, Submodule.mem_bot] at hv
      rw [hv]
      exact zero_mem _
    | succ t ih =>
      intro ht
      have hMt : S.CorrectsErasure (M t) := ih (by omega)
      have hsub : M t ⊆ M (t + 1) := by
        intro p hp
        simp only [M, box, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h1 : (T - (t + 1)) * r ≤ (T - t) * r := Nat.mul_le_mul_right r (by omega)
        have h2 : (T + t) * r ≤ (T + (t + 1)) * r := Nat.mul_le_mul_right r (by omega)
        omega
      let C := M (t + 1) \ M t
      have hunion : M t ∪ C = M (t + 1) := Finset.union_sdiff_of_subset hsub
      have hC_card : C.card < d := by
        let xL := x₀ + (T - (t + 1)) * r
        let xR := x₀ + (T + (t + 1)) * r
        let yB := y₀ + (T - (t + 1)) * r
        let yT := y₀ + (T + (t + 1)) * r
        let b1 := box L xL (xL + r) yB yT
        let b2 := box L (x₀ + (T + t) * r) xR yB yT
        let b3 := box L xL xR yB (yB + r)
        let b4 := box L xL xR (y₀ + (T + t) * r) yT
        have hC_sub : C ⊆ (b1 ∪ b2) ∪ (b3 ∪ b4) := by
          intro p hp
          simp only [C, Finset.mem_sdiff, M, box, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp
          have hstep1 : (T - (t + 1)) * r + r = (T - t) * r := by
            have : T - (t + 1) + 1 = T - t := by omega
            calc (T - (t + 1)) * r + r = (T - (t + 1) + 1) * r := by ring
              _ = (T - t) * r := by rw [this]
          have hout : p.1.val < x₀ + (T - t) * r ∨ x₀ + (T + t) * r ≤ p.1.val ∨
              p.2.val < y₀ + (T - t) * r ∨ y₀ + (T + t) * r ≤ p.2.val := by
            by_contra h; push Not at h; exact hp.2 h
          rcases hout with h1 | h2 | h3 | h4
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1.1, by omega, hp.1.2.2.1, hp.1.2.2.2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1.1, hp.1.2.1, hp.1.2.2.1, by omega⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1.1, hp.1.2.1, h4, hp.1.2.2.2⟩))
        have hw : xR - xL ≤ 2 * T * r := by
          have : (T + (t + 1)) - (T - (t + 1)) ≤ 2 * T := by omega
          calc xR - xL = (T + (t + 1)) * r - (T - (t + 1)) * r := by omega
            _ = ((T + (t + 1)) - (T - (t + 1))) * r := (Nat.sub_mul _ _ _).symm
            _ ≤ 2 * T * r := Nat.mul_le_mul_right r this
        have hh : yT - yB ≤ 2 * T * r := by
          have : (T + (t + 1)) - (T - (t + 1)) ≤ 2 * T := by omega
          calc yT - yB = (T + (t + 1)) * r - (T - (t + 1)) * r := by omega
            _ = ((T + (t + 1)) - (T - (t + 1))) * r := (Nat.sub_mul _ _ _).symm
            _ ≤ 2 * T * r := Nat.mul_le_mul_right r this
        have hstepR : xR - (x₀ + (T + t) * r) = r := by
          have : (T + (t + 1)) * r = (T + t) * r + r := by ring
          omega
        have hstepT : yT - (y₀ + (T + t) * r) = r := by
          have : (T + (t + 1)) * r = (T + t) * r + r := by ring
          omega
        have hb1 : b1.card ≤ 2 * T * r ^ 2 := by
          calc b1.card ≤ (xL + r - xL) * (yT - yB) := card_box_le L _ _ _ _
            _ = r * (yT - yB) := by rw [Nat.add_sub_cancel_left]
            _ ≤ r * (2 * T * r) := Nat.mul_le_mul_left r hh
            _ = 2 * T * r ^ 2 := by ring
        have hb2 : b2.card ≤ 2 * T * r ^ 2 := by
          calc b2.card ≤ (xR - (x₀ + (T + t) * r)) * (yT - yB) := card_box_le L _ _ _ _
            _ = r * (yT - yB) := by rw [hstepR]
            _ ≤ r * (2 * T * r) := Nat.mul_le_mul_left r hh
            _ = 2 * T * r ^ 2 := by ring
        have hb3 : b3.card ≤ 2 * T * r ^ 2 := by
          calc b3.card ≤ (xR - xL) * (yB + r - yB) := card_box_le L _ _ _ _
            _ = (xR - xL) * r := by rw [Nat.add_sub_cancel_left]
            _ ≤ (2 * T * r) * r := Nat.mul_le_mul_right r hw
            _ = 2 * T * r ^ 2 := by ring
        have hb4 : b4.card ≤ 2 * T * r ^ 2 := by
          calc b4.card ≤ (xR - xL) * (yT - (y₀ + (T + t) * r)) := card_box_le L _ _ _ _
            _ = (xR - xL) * r := by rw [hstepT]
            _ ≤ (2 * T * r) * r := Nat.mul_le_mul_right r hw
            _ = 2 * T * r ^ 2 := by ring
        have hC_le : C.card ≤ 8 * T * r ^ 2 := by
          have h1 := Finset.card_le_card hC_sub
          have h2 := Finset.card_union_le (b1 ∪ b2) (b3 ∪ b4)
          have h3 := Finset.card_union_le b1 b2
          have h4 := Finset.card_union_le b3 b4
          have h8 : 2 * T * r ^ 2 + 2 * T * r ^ 2 + 2 * T * r ^ 2 + 2 * T * r ^ 2 =
              8 * T * r ^ 2 := by ring
          omega
        omega
      have hC_corr : S.CorrectsErasure C := StabCode.correctsErasure_of_card_lt hd hC_card
      have hsep : IsSeparated r (M t) (M t ∪ C)ᶜ := by
        rw [hunion]
        intro p hp q hq
        simp only [Finset.mem_compl, M, box, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        have hstep1 : (T - (t + 1)) * r + r = (T - t) * r := by
          have : T - (t + 1) + 1 = T - t := by omega
          calc (T - (t + 1)) * r + r = (T - (t + 1) + 1) * r := by ring
            _ = (T - t) * r := by rw [this]
        have hstep2 : (T + t) * r + r = (T + (t + 1)) * r := by ring
        by_contra h
        push Not at h
        exact hq ⟨by omega, by omega, by omega, by omega⟩
      rw [← hunion]
      exact correctsErasure_union_of_collar hloc hMt hC_corr hsep
  have hMT : M T = box L x₀ (x₀ + 2 * T * r) y₀ (y₀ + 2 * T * r) := by
    simp only [M, Nat.sub_self, zero_mul, add_zero, show T + T = 2 * T by omega]
  rw [← hMT]
  exact hM T le_rfl

private def bptAtile (L s P N : ℕ) (q : Fin N × Fin N) : Finset (Fin L × Fin L) :=
  box L (q.1.val * P) (q.1.val * P + s) (q.2.val * P) (q.2.val * P + s)

private def bptBtile (L r s P N : ℕ) :
    (Fin N × Fin N) ⊕ (Fin N × Fin N) → Finset (Fin L × Fin L)
  | Sum.inl q =>
      box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P + r) (q.2.val * P + s - r)
  | Sum.inr q =>
      box L (q.1.val * P + r) (q.1.val * P + s - r) (q.2.val * P + s) ((q.2.val + 1) * P)

private def bptCtile (L r s P N : ℕ) (q : Fin N × Fin N) : Finset (Fin L × Fin L) :=
  box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P) (q.2.val * P + r) ∪
  box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P + s - r) ((q.2.val + 1) * P) ∪
  box L (q.1.val * P) (q.1.val * P + r) (q.2.val * P + s) ((q.2.val + 1) * P) ∪
  box L (q.1.val * P + s - r) (q.1.val * P + s) (q.2.val * P + s) ((q.2.val + 1) * P)

private theorem correctsErasure_bptAtile {L r d T N : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) (hr : 1 ≤ r) (hd : S.DistGE d) (hTr : 8 * T * r ^ 2 < d) :
    S.CorrectsErasure (Finset.univ.biUnion (bptAtile L (2 * T * r) (2 * T * r + r) N)) := by
  set s := 2 * T * r
  set P := s + r
  refine correctsErasure_biUnion_of_separated hloc hr Finset.univ (bptAtile L s P N)
    (fun q _ => correctsErasure_square hloc hd hTr (q.1.val * P) (q.2.val * P)) ?_
  intro q₁ _ q₂ _ hne p hp q hq
  simp only [bptAtile, box, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have hne' : q₁.1.val ≠ q₂.1.val ∨ q₁.2.val ≠ q₂.2.val := by
    by_contra h; push Not at h
    exact hne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  rcases hne' with hx | hy
  · rcases Nat.lt_or_gt_of_ne hx with hlt | hgt
    · have hmul : (q₁.1.val + 1) * P ≤ q₂.1.val * P := Nat.mul_le_mul_right P hlt
      have hstep : (q₁.1.val + 1) * P = q₁.1.val * P + s + r := by rw [add_mul, one_mul]; omega
      exact Or.inr (Or.inl (by omega))
    · have hmul : (q₂.1.val + 1) * P ≤ q₁.1.val * P := Nat.mul_le_mul_right P hgt
      have hstep : (q₂.1.val + 1) * P = q₂.1.val * P + s + r := by rw [add_mul, one_mul]; omega
      exact Or.inl (by omega)
  · rcases Nat.lt_or_gt_of_ne hy with hlt | hgt
    · have hmul : (q₁.2.val + 1) * P ≤ q₂.2.val * P := Nat.mul_le_mul_right P hlt
      have hstep : (q₁.2.val + 1) * P = q₁.2.val * P + s + r := by rw [add_mul, one_mul]; omega
      exact Or.inr (Or.inr (Or.inr (by omega)))
    · have hmul : (q₂.2.val + 1) * P ≤ q₁.2.val * P := Nat.mul_le_mul_right P hgt
      have hstep : (q₂.2.val + 1) * P = q₂.2.val * P + s + r := by rw [add_mul, one_mul]; omega
      exact Or.inr (Or.inr (Or.inl (by omega)))

private theorem correctsErasure_bptBtile {L r d T N : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) (hr : 1 ≤ r) (hd : S.DistGE d) (hT : 2 ≤ T)
    (hTr : 8 * T * r ^ 2 < d) :
    S.CorrectsErasure (Finset.univ.biUnion (bptBtile L r (2 * T * r) (2 * T * r + r) N)) := by
  set s := 2 * T * r
  set P := s + r
  have hs4r : 4 * r ≤ s := by
    change 4 * r ≤ 2 * T * r
    have h4 : 4 ≤ 2 * T := by omega
    exact Nat.mul_le_mul_right r h4
  have h2Tr_lt : 2 * T * r ^ 2 < d := by
    have : 8 * T * r ^ 2 = 4 * (2 * T * r ^ 2) := by ring
    omega
  refine correctsErasure_biUnion_of_separated hloc hr Finset.univ (bptBtile L r s P N) ?_ ?_
  · rintro (q | q) _
    · refine StabCode.correctsErasure_of_card_lt hd ?_
      have hc := card_box_le L (q.1.val * P + s) ((q.1.val + 1) * P)
        (q.2.val * P + r) (q.2.val * P + s - r)
      have h1 : (q.1.val + 1) * P - (q.1.val * P + s) = r := by rw [add_mul, one_mul]; omega
      have h2 : q.2.val * P + s - r - (q.2.val * P + r) ≤ s := by omega
      have h3 : r * s = 2 * T * r ^ 2 := by change r * (2 * T * r) = 2 * T * r ^ 2; ring
      have hle : (bptBtile L r s P N (Sum.inl q)).card ≤ 2 * T * r ^ 2 :=
        calc (bptBtile L r s P N (Sum.inl q)).card
            ≤ ((q.1.val + 1) * P - (q.1.val * P + s)) *
                (q.2.val * P + s - r - (q.2.val * P + r)) := hc
          _ ≤ r * s := by rw [h1]; exact Nat.mul_le_mul_left r h2
          _ = 2 * T * r ^ 2 := h3
      omega
    · refine StabCode.correctsErasure_of_card_lt hd ?_
      have hc := card_box_le L (q.1.val * P + r) (q.1.val * P + s - r)
        (q.2.val * P + s) ((q.2.val + 1) * P)
      have h1 : q.1.val * P + s - r - (q.1.val * P + r) ≤ s := by omega
      have h2 : (q.2.val + 1) * P - (q.2.val * P + s) = r := by rw [add_mul, one_mul]; omega
      have h3 : s * r = 2 * T * r ^ 2 := by change 2 * T * r * r = 2 * T * r ^ 2; ring
      have hle : (bptBtile L r s P N (Sum.inr q)).card ≤ 2 * T * r ^ 2 :=
        calc (bptBtile L r s P N (Sum.inr q)).card
            ≤ (q.1.val * P + s - r - (q.1.val * P + r)) *
                ((q.2.val + 1) * P - (q.2.val * P + s)) := hc
          _ ≤ s * r := by rw [h2]; exact Nat.mul_le_mul_right r h1
          _ = 2 * T * r ^ 2 := h3
      omega
  · rintro (q₁ | q₁) _ (q₂ | q₂) _ hne p hp q hq
    · simp only [bptBtile, box, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hne' : q₁.1.val ≠ q₂.1.val ∨ q₁.2.val ≠ q₂.2.val := by
        by_contra h; push Not at h
        exact hne (congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
      rcases hne' with hx | hy
      · rcases Nat.lt_or_gt_of_ne hx with hlt | hgt
        · have hmul : (q₁.1.val + 1) * P ≤ q₂.1.val * P := Nat.mul_le_mul_right P hlt
          exact Or.inr (Or.inl (by omega))
        · have hmul : (q₂.1.val + 1) * P ≤ q₁.1.val * P := Nat.mul_le_mul_right P hgt
          exact Or.inl (by omega)
      · rcases Nat.lt_or_gt_of_ne hy with hlt | hgt
        · have hmul : (q₁.2.val + 1) * P ≤ q₂.2.val * P := Nat.mul_le_mul_right P hlt
          have hstep : (q₁.2.val + 1) * P = q₁.2.val * P + s + r := by rw [add_mul, one_mul]; omega
          exact Or.inr (Or.inr (Or.inr (by omega)))
        · have hmul : (q₂.2.val + 1) * P ≤ q₁.2.val * P := Nat.mul_le_mul_right P hgt
          have hstep : (q₂.2.val + 1) * P = q₂.2.val * P + s + r := by rw [add_mul, one_mul]; omega
          exact Or.inr (Or.inr (Or.inl (by omega)))
    · simp only [bptBtile, box, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      by_cases hlt : q₁.1.val < q₂.1.val
      · have hmul : (q₁.1.val + 1) * P ≤ q₂.1.val * P := Nat.mul_le_mul_right P hlt
        exact Or.inr (Or.inl (by omega))
      · have hle : q₂.1.val * P ≤ q₁.1.val * P := Nat.mul_le_mul_right P (by omega)
        exact Or.inl (by omega)
    · simp only [bptBtile, box, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      by_cases hlt : q₂.1.val < q₁.1.val
      · have hmul : (q₂.1.val + 1) * P ≤ q₁.1.val * P := Nat.mul_le_mul_right P hlt
        exact Or.inl (by omega)
      · have hle : q₁.1.val * P ≤ q₂.1.val * P := Nat.mul_le_mul_right P (by omega)
        exact Or.inr (Or.inl (by omega))
    · simp only [bptBtile, box, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hne' : q₁.1.val ≠ q₂.1.val ∨ q₁.2.val ≠ q₂.2.val := by
        by_contra h; push Not at h
        exact hne (congrArg Sum.inr (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
      rcases hne' with hx | hy
      · rcases Nat.lt_or_gt_of_ne hx with hlt | hgt
        · have hmul : (q₁.1.val + 1) * P ≤ q₂.1.val * P := Nat.mul_le_mul_right P hlt
          have hstep : (q₁.1.val + 1) * P = q₁.1.val * P + s + r := by rw [add_mul, one_mul]; omega
          exact Or.inr (Or.inl (by omega))
        · have hmul : (q₂.1.val + 1) * P ≤ q₁.1.val * P := Nat.mul_le_mul_right P hgt
          have hstep : (q₂.1.val + 1) * P = q₂.1.val * P + s + r := by rw [add_mul, one_mul]; omega
          exact Or.inl (by omega)
      · rcases Nat.lt_or_gt_of_ne hy with hlt | hgt
        · have hmul : (q₁.2.val + 1) * P ≤ q₂.2.val * P := Nat.mul_le_mul_right P hlt
          exact Or.inr (Or.inr (Or.inr (by omega)))
        · have hmul : (q₂.2.val + 1) * P ≤ q₁.2.val * P := Nat.mul_le_mul_right P hgt
          exact Or.inr (Or.inr (Or.inl (by omega)))

private theorem card_bptCtile_biUnion_le {L r s N : ℕ} (hs : r ≤ s) :
    ((Finset.univ : Finset (Fin N × Fin N)).biUnion (bptCtile L r s (s + r) N)).card ≤
      5 * r ^ 2 * N ^ 2 := by
  set P := s + r
  have hCtile_card : ∀ q : Fin N × Fin N, (bptCtile L r s P N q).card ≤ 5 * r ^ 2 := by
    intro q
    have h1 : (box L (q.1.val * P + s) ((q.1.val + 1) * P)
        (q.2.val * P) (q.2.val * P + r)).card ≤ r ^ 2 := by
      have hc := card_box_le L (q.1.val * P + s) ((q.1.val + 1) * P)
        (q.2.val * P) (q.2.val * P + r)
      have ha : (q.1.val + 1) * P - (q.1.val * P + s) = r := by rw [add_mul, one_mul]; omega
      have hb : q.2.val * P + r - q.2.val * P = r := by omega
      rw [ha, hb, ← sq] at hc; exact hc
    have h2 : (box L (q.1.val * P + s) ((q.1.val + 1) * P)
        (q.2.val * P + s - r) ((q.2.val + 1) * P)).card ≤ 2 * r ^ 2 := by
      have hc := card_box_le L (q.1.val * P + s) ((q.1.val + 1) * P)
        (q.2.val * P + s - r) ((q.2.val + 1) * P)
      have ha : (q.1.val + 1) * P - (q.1.val * P + s) = r := by rw [add_mul, one_mul]; omega
      have hb : (q.2.val + 1) * P - (q.2.val * P + s - r) = 2 * r := by
        rw [add_mul, one_mul]; omega
      rw [ha, hb] at hc
      calc _ ≤ r * (2 * r) := hc
        _ = 2 * r ^ 2 := by ring
    have h3 : (box L (q.1.val * P) (q.1.val * P + r)
        (q.2.val * P + s) ((q.2.val + 1) * P)).card ≤ r ^ 2 := by
      have hc := card_box_le L (q.1.val * P) (q.1.val * P + r)
        (q.2.val * P + s) ((q.2.val + 1) * P)
      have ha : q.1.val * P + r - q.1.val * P = r := by omega
      have hb : (q.2.val + 1) * P - (q.2.val * P + s) = r := by rw [add_mul, one_mul]; omega
      rw [ha, hb, ← sq] at hc; exact hc
    have h4 : (box L (q.1.val * P + s - r) (q.1.val * P + s)
        (q.2.val * P + s) ((q.2.val + 1) * P)).card ≤ r ^ 2 := by
      have hc := card_box_le L (q.1.val * P + s - r) (q.1.val * P + s)
        (q.2.val * P + s) ((q.2.val + 1) * P)
      have ha : q.1.val * P + s - (q.1.val * P + s - r) = r := by omega
      have hb : (q.2.val + 1) * P - (q.2.val * P + s) = r := by rw [add_mul, one_mul]; omega
      rw [ha, hb, ← sq] at hc; exact hc
    have hu1 := Finset.card_union_le
      (box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P) (q.2.val * P + r) ∪
        box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P + s - r) ((q.2.val + 1) * P) ∪
        box L (q.1.val * P) (q.1.val * P + r) (q.2.val * P + s) ((q.2.val + 1) * P))
      (box L (q.1.val * P + s - r) (q.1.val * P + s) (q.2.val * P + s) ((q.2.val + 1) * P))
    have hu2 := Finset.card_union_le
      (box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P) (q.2.val * P + r) ∪
        box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P + s - r) ((q.2.val + 1) * P))
      (box L (q.1.val * P) (q.1.val * P + r) (q.2.val * P + s) ((q.2.val + 1) * P))
    have hu3 := Finset.card_union_le
      (box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P) (q.2.val * P + r))
      (box L (q.1.val * P + s) ((q.1.val + 1) * P) (q.2.val * P + s - r) ((q.2.val + 1) * P))
    dsimp only [bptCtile]
    omega
  calc ((Finset.univ : Finset (Fin N × Fin N)).biUnion (bptCtile L r s P N)).card
      ≤ ∑ q ∈ (Finset.univ : Finset (Fin N × Fin N)), (bptCtile L r s P N q).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ (Finset.univ : Finset (Fin N × Fin N)), 5 * r ^ 2 :=
        Finset.sum_le_sum fun q _ => hCtile_card q
    _ = (Finset.univ : Finset (Fin N × Fin N)).card * (5 * r ^ 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 5 * r ^ 2 * N ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq]; ring

private theorem mem_box_iff {L x₀ x₁ y₀ y₁ : ℕ} {x y : Fin L} :
    (x, y) ∈ box L x₀ x₁ y₀ y₁ ↔ x₀ ≤ x.val ∧ x.val < x₁ ∧ y₀ ≤ y.val ∧ y.val < y₁ := by
  simp [box]

private theorem bpt_tiling_cover {L r s N : ℕ} (hP_pos : 0 < s + r)
    (hdiv : ∀ x : Fin L, x.val / (s + r) < N) (p : Fin L × Fin L) :
    p ∈ Finset.univ.biUnion (bptAtile L s (s + r) N) ∨
      p ∈ Finset.univ.biUnion (bptBtile L r s (s + r) N) ∨
      p ∈ Finset.univ.biUnion (bptCtile L r s (s + r) N) := by
  set P := s + r
  rcases p with ⟨x, y⟩
  let q : Fin N × Fin N := (⟨x.val / P, hdiv x⟩, ⟨y.val / P, hdiv y⟩)
  have hx_lo : q.1.val * P ≤ x.val := Nat.div_mul_le_self x.val P
  have hx_hi : x.val < (q.1.val + 1) * P := by
    have hdm := Nat.div_add_mod x.val P
    have hmod := Nat.mod_lt x.val hP_pos
    have : (q.1.val + 1) * P = P * (x.val / P) + P := by dsimp [q]; ring
    omega
  have hy_lo : q.2.val * P ≤ y.val := Nat.div_mul_le_self y.val P
  have hy_hi : y.val < (q.2.val + 1) * P := by
    have hdm := Nat.div_add_mod y.val P
    have hmod := Nat.mod_lt y.val hP_pos
    have : (q.2.val + 1) * P = P * (y.val / P) + P := by dsimp [q]; ring
    omega
  by_cases hxA : x.val < q.1.val * P + s
  · by_cases hyA : y.val < q.2.val * P + s
    · exact Or.inl (Finset.mem_biUnion.2 ⟨q, Finset.mem_univ q,
        mem_box_iff.2 ⟨hx_lo, hxA, hy_lo, hyA⟩⟩)
    · by_cases hxB : q.1.val * P + r ≤ x.val ∧ x.val < q.1.val * P + s - r
      · exact Or.inr (Or.inl (Finset.mem_biUnion.2 ⟨Sum.inr q, Finset.mem_univ _,
          mem_box_iff.2 ⟨hxB.1, hxB.2, by omega, hy_hi⟩⟩))
      · right; right
        refine Finset.mem_biUnion.2 ⟨q, Finset.mem_univ q, ?_⟩
        by_cases hxL : x.val < q.1.val * P + r
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_box_iff.2 ⟨hx_lo, hxL, by omega, hy_hi⟩))
        · exact Finset.mem_union_right _
            (mem_box_iff.2 ⟨by omega, hxA, by omega, hy_hi⟩)
  · by_cases hyB : q.2.val * P + r ≤ y.val ∧ y.val < q.2.val * P + s - r
    · exact Or.inr (Or.inl (Finset.mem_biUnion.2 ⟨Sum.inl q, Finset.mem_univ _,
        mem_box_iff.2 ⟨by omega, hx_hi, hyB.1, hyB.2⟩⟩))
    · right; right
      refine Finset.mem_biUnion.2 ⟨q, Finset.mem_univ q, ?_⟩
      by_cases hyB' : y.val < q.2.val * P + r
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_box_iff.2 ⟨by omega, hx_hi, hy_lo, hyB'⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_box_iff.2 ⟨by omega, hx_hi, by omega, hy_hi⟩)))

/-- **Bravyi–Poulin–Terhal 2D Tradeoff Theorem** (PRL 104, 050503 (2010), `0909.5200`; Gottesman
Ch. 19): for every 2D range-`r` local stabilizer code `S` (`r ≥ 1`) on `Fin L × Fin L` with
distance at least `d`,
`S.numLogical * d ^ 2 ≤ 500 * r ^ 4 * L ^ 2`. -/
theorem bpt_tradeoff {L r d : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) (hr : 1 ≤ r) (hd : S.DistGE d) :
    S.numLogical * d ^ 2 ≤ 500 * r ^ 4 * L ^ 2 := by
  by_cases hd_small : d ≤ 16 * r ^ 2
  · have hk_le : S.numLogical ≤ L ^ 2 := by
      have h := S.rank_add_numLogical
      rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h
      omega
    have hd2 : d ^ 2 ≤ 256 * r ^ 4 := (Nat.pow_le_pow_left hd_small 2).trans_eq (by ring)
    calc S.numLogical * d ^ 2
        ≤ L ^ 2 * (256 * r ^ 4) := Nat.mul_le_mul hk_le hd2
      _ = 256 * r ^ 4 * L ^ 2 := by ring
      _ ≤ 500 * r ^ 4 * L ^ 2 :=
        Nat.mul_le_mul_right (L ^ 2) (Nat.mul_le_mul_right (r ^ 4) (by norm_num))
  · push Not at hd_small
    set T := (d - 1) / (8 * r ^ 2) with hT_def
    have hr2_pos : 0 < 8 * r ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hr 2)
    have hT2 : 2 ≤ T := by
      rw [hT_def, Nat.le_div_iff_mul_le hr2_pos]
      have : 2 * (8 * r ^ 2) = 16 * r ^ 2 := by ring
      omega
    have hTr_lt : 8 * T * r ^ 2 < d := by
      have h1 : T * (8 * r ^ 2) ≤ d - 1 := Nat.div_mul_le_self (d - 1) (8 * r ^ 2)
      have h2 : 8 * T * r ^ 2 = T * (8 * r ^ 2) := by ring
      omega
    set s := 2 * T * r with hs_def
    set P := s + r with hP_def
    have hP_pos : 0 < P := by omega
    have hd_le_5rP : d ≤ 5 * r * P := by
      have hdiv : d - 1 < (T + 1) * (8 * r ^ 2) := by
        have hdm := Nat.div_add_mod (d - 1) (8 * r ^ 2)
        have hmod := Nat.mod_lt (d - 1) hr2_pos
        rw [← hT_def] at hdm
        linarith
      have hpoly : (T + 1) * (8 * r ^ 2) ≤ 5 * r * P := by
        rw [hP_def, hs_def]
        linarith [Nat.mul_le_mul_right (r ^ 2) hT2, Nat.zero_le (r ^ 2)]
      omega
    by_cases hLs : L ≤ s
    · have huniv : (Finset.univ : Finset (Fin L × Fin L)) =
          box L 0 (0 + 2 * T * r) 0 (0 + 2 * T * r) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_univ, box, Finset.mem_filter, true_and, zero_add, true_iff]
        exact ⟨Nat.zero_le _, by omega, Nat.zero_le _, by omega⟩
      have hA : S.CorrectsErasure (Finset.univ : Finset (Fin L × Fin L)) := by
        rw [huniv]
        exact correctsErasure_square hloc hd hTr_lt 0 0
      have hB : S.CorrectsErasure (∅ : Finset (Fin L × Fin L)) :=
        StabCode.correctsErasure_of_card_lt hd (by simp; omega)
      have hk0 : S.numLogical = 0 :=
        numLogical_eq_zero_of_correctsErasure_union hA hB fun p => Or.inl (Finset.mem_univ p)
      rw [hk0, zero_mul]
      exact Nat.zero_le _
    · push Not at hLs
      set N := (L + P - 1) / P with hN_def
      have hs4r : 4 * r ≤ s := by
        rw [hs_def]
        have h4 : 4 ≤ 2 * T := by omega
        exact Nat.mul_le_mul_right r h4
      have hNP_le : N * P ≤ 2 * L := by
        by_cases hLP : L ≤ P
        · have hN1 : N ≤ 1 := by
            rw [hN_def]
            have hlt : L + P - 1 < 2 * P := by omega
            have hdiv : (L + P - 1) / P < 2 := (Nat.div_lt_iff_lt_mul hP_pos).2 hlt
            omega
          have hP2L : P ≤ 2 * L := by omega
          calc N * P ≤ 1 * P := Nat.mul_le_mul_right P hN1
            _ = P := one_mul P
            _ ≤ 2 * L := hP2L
        · have h1 : N * P ≤ L + P - 1 := Nat.div_mul_le_self (L + P - 1) P
          omega
      have hdiv_lt_N : ∀ x : Fin L, x.val / P < N := by
        intro x
        change x.val / P + 1 ≤ N
        rw [hN_def, Nat.le_div_iff_mul_le hP_pos]
        have h1 : x.val / P * P ≤ x.val := Nat.div_mul_le_self x.val P
        have h2 : x.val + 1 ≤ L := x.isLt
        have h3 : (x.val / P + 1) * P = x.val / P * P + P := by ring
        omega
      have hA_corr : S.CorrectsErasure (Finset.univ.biUnion (bptAtile L s P N)) :=
        correctsErasure_bptAtile hloc hr hd hTr_lt
      have hB_corr : S.CorrectsErasure (Finset.univ.biUnion (bptBtile L r s P N)) :=
        correctsErasure_bptBtile hloc hr hd hT2 hTr_lt
      have hC_card : ((Finset.univ : Finset (Fin N × Fin N)).biUnion
          (bptCtile L r s P N)).card ≤ 5 * r ^ 2 * N ^ 2 :=
        card_bptCtile_biUnion_le (by omega)
      have hcover := bpt_tiling_cover hP_pos hdiv_lt_N
      have hk_le : S.numLogical ≤ 5 * r ^ 2 * N ^ 2 :=
        (numLogical_le_card_of_correctsErasure hA_corr hB_corr hcover).trans hC_card
      have hkP2 : S.numLogical * P ^ 2 ≤ 20 * r ^ 2 * L ^ 2 := by
        have hNP2 : (N * P) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hNP_le 2
        calc S.numLogical * P ^ 2
            ≤ (5 * r ^ 2 * N ^ 2) * P ^ 2 := Nat.mul_le_mul_right (P ^ 2) hk_le
          _ = 5 * r ^ 2 * (N * P) ^ 2 := by ring
          _ ≤ 5 * r ^ 2 * (2 * L) ^ 2 := Nat.mul_le_mul_left _ hNP2
          _ = 20 * r ^ 2 * L ^ 2 := by ring
      have hd2 : d ^ 2 ≤ (5 * r * P) ^ 2 := Nat.pow_le_pow_left hd_le_5rP 2
      calc S.numLogical * d ^ 2
          ≤ S.numLogical * (5 * r * P) ^ 2 := Nat.mul_le_mul_left _ hd2
        _ = 25 * r ^ 2 * (S.numLogical * P ^ 2) := by ring
        _ ≤ 25 * r ^ 2 * (20 * r ^ 2 * L ^ 2) := Nat.mul_le_mul_left _ hkP2
        _ = 500 * r ^ 4 * L ^ 2 := by ring

/-- Bravyi–Poulin–Terhal tradeoff expressed in terms of the total number of physical qubits
`n = Fintype.card (Fin L × Fin L)`: `k * d² ≤ 500 * r⁴ * n`. -/
theorem bpt_tradeoff_card {L r d : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : IsLocal2D L r S) (hr : 1 ≤ r) (hd : S.DistGE d) :
    S.numLogical * d ^ 2 ≤ 500 * r ^ 4 * Fintype.card (Fin L × Fin L) := by
  rw [Fintype.card_prod, Fintype.card_fin, ← sq]
  exact bpt_tradeoff hloc hr hd

end BPT

/-! ## Connecting Surface Codes to 2D Locality -/

/-- Every stabilizer generator of `rotatedSurfaceCode m` fits inside a `2 × 2` plaquette box, so
`rotatedSurfaceCode m` is 2D local with range `r = 2`. -/
theorem rotatedSurfaceCode_isLocal2D (m : ℕ) :
    BPT.IsLocal2D (2 * m + 1) 2 (rotatedSurfaceCode m).toStabCode := by
  refine ⟨Set.range (CSSCode.checkGenerators (rotHX m) (rotHZ m)),
    CSSCode.ofCheck_isGeneratedBy (rotHX m) (rotHZ m) (rotHX_mul_rotHZ_transpose m), ?_⟩
  rintro _ ⟨k, rfl⟩ ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂
  cases k with
  | inl p =>
    rcases p with ⟨a, j⟩
    simp only [CSSCode.checkGenerators_inl, GenPauli.mem_support, GenPauli.ofX_x, GenPauli.ofX_z,
      Pi.zero_apply, ne_eq, not_true_eq_false, or_false, Matrix.row_apply, rotHX_apply,
      mul_eq_zero, not_or] at h₁ h₂
    have hr₁ : r₁.val = a.val ∨ r₁.val + 1 = a.val := by
      by_contra h; exact h₁.1 (by simp [rotXRowInd, h])
    have hr₂ : r₂.val = a.val ∨ r₂.val + 1 = a.val := by
      by_contra h; exact h₂.1 (by simp [rotXRowInd, h])
    have hc₁ : c₁.val = 2 * j.val + (a.val + 1) % 2 ∨
        c₁.val = 2 * j.val + (a.val + 1) % 2 + 1 := by
      by_contra h; exact h₁.2 (by simp [rotXColInd, h])
    have hc₂ : c₂.val = 2 * j.val + (a.val + 1) % 2 ∨
        c₂.val = 2 * j.val + (a.val + 1) % 2 + 1 := by
      by_contra h; exact h₂.2 (by simp [rotXColInd, h])
    dsimp only
    omega
  | inr p =>
    rcases p with ⟨b, i⟩
    simp only [CSSCode.checkGenerators_inr, GenPauli.mem_support, GenPauli.ofZ_x, GenPauli.ofZ_z,
      Pi.zero_apply, ne_eq, not_true_eq_false, false_or, Matrix.row_apply, rotHZ_apply,
      mul_eq_zero, not_or] at h₁ h₂
    have hc₁ : c₁.val = b.val ∨ c₁.val + 1 = b.val := by
      by_contra h; exact h₁.1 (by simp [rotXRowInd, h])
    have hc₂ : c₂.val = b.val ∨ c₂.val + 1 = b.val := by
      by_contra h; exact h₂.1 (by simp [rotXRowInd, h])
    have hr₁ : 2 * m - r₁.val = 2 * i.val + (b.val + 1) % 2 ∨
        2 * m - r₁.val = 2 * i.val + (b.val + 1) % 2 + 1 := by
      by_contra h
      exact h₁.2 (by
        simp only [rotXColInd]
        rw [Fin.val_rev]
        have hne : ¬ (2 * m + 1 - (r₁.val + 1) = 2 * i.val + (b.val + 1) % 2 ∨
            2 * m + 1 - (r₁.val + 1) = 2 * i.val + (b.val + 1) % 2 + 1) := by omega
        simp only [hne, ↓reduceIte])
    have hr₂ : 2 * m - r₂.val = 2 * i.val + (b.val + 1) % 2 ∨
        2 * m - r₂.val = 2 * i.val + (b.val + 1) % 2 + 1 := by
      by_contra h
      exact h₂.2 (by
        simp only [rotXColInd]
        rw [Fin.val_rev]
        have hne : ¬ (2 * m + 1 - (r₂.val + 1) = 2 * i.val + (b.val + 1) % 2 ∨
            2 * m + 1 - (r₂.val + 1) = 2 * i.val + (b.val + 1) % 2 + 1) := by omega
        simp only [hne, ↓reduceIte])
    dsimp only
    omega

private theorem isLocal2D_mapAut {L r : ℕ} {S : StabCode (Fin L × Fin L)}
    (hloc : BPT.IsLocal2D L r S) (f : PauliAut (Fin L × Fin L))
    (hsupp : ∀ P : Pauli (Fin L × Fin L), (f P).support = P.support) :
    BPT.IsLocal2D L r (S.mapAut f) := by
  obtain ⟨G, hG, hbox⟩ := hloc
  refine ⟨f '' G, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, StabCode.mem_toSubgroup, StabCode.mem_mapAut,
        PauliAut.inv_apply_apply, ← StabCode.mem_toSubgroup, ← hG]
      exact Subgroup.subset_closure hg
    · intro P hP
      have hQ : f⁻¹ P ∈ Subgroup.closure G := by
        rw [hG, StabCode.mem_toSubgroup]
        exact StabCode.mem_mapAut.1 hP
      suffices h : ∀ Q ∈ Subgroup.closure G, f Q ∈ Subgroup.closure (f '' G) by
        simpa [PauliAut.apply_inv_apply] using h (f⁻¹ P) hQ
      intro Q hQ'
      induction hQ' using Subgroup.closure_induction with
      | mem g hg => exact Subgroup.subset_closure ⟨g, hg, rfl⟩
      | one => rw [map_one]; exact one_mem _
      | mul a b _ _ iha ihb => rw [map_mul]; exact mul_mem iha ihb
      | inv a _ iha => rw [map_inv]; exact inv_mem iha
  · rintro _ ⟨g, hg, rfl⟩ p hp q hq
    rw [hsupp] at hp hq
    exact hbox g hg p hp q hq

/-- Every stabilizer generator of `xzzxSurfaceCode m` fits inside a `2 × 2` plaquette box, so
`xzzxSurfaceCode m` is 2D local with range `r = 2`. -/
theorem xzzxSurfaceCode_isLocal2D (m : ℕ) :
    BPT.IsLocal2D (2 * m + 1) 2 (xzzxSurfaceCode m) :=
  isLocal2D_mapAut (rotatedSurfaceCode_isLocal2D m) (checkerboardH m)
    (PauliAut.support_hadamardOn (oddCheckerboard m))
