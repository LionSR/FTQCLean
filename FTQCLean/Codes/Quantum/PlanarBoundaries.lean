/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGP

/-!
# Planar surface codes with rough and smooth boundaries, and with holes

This file formalizes the boundary analysis of §17.1.4 for rectangular patches of the square
lattice. A rectangular patch is the hypergraph product of two one-dimensional chains of
alternating bits and checks. The vertical chain (first factor) ends in a bit at a rough
boundary and in a check at a smooth one; the horizontal chain (second factor) the other way
around. With two open repetition codes this is `surfaceCode`, whose top and bottom are rough
(logical `Z̄` runs from top to bottom) and whose left and right sides are smooth (logical `X̄`
runs from left to right). The bookkeeping of which chain end gives which boundary is fixed by
these two logical operators.

## Main results

* `Planar.halfRepCheck`, `Planar.ofCheck_halfRepCheck_eq_bot`,
  `Planar.ofCheck_halfRepCheck_transpose_eq_bot`: the chain with a bit at one end and a check at
  the other is a square matrix with trivial kernel and cokernel.
* `Planar.patch`, `Planar.numLogical_patch`: **the number of logical qubits of a rectangular
  patch with boundary types `(top, bottom, left, right)`** is `1` if the top and bottom have
  one type and the left and right sides the other type, and `0` otherwise.
* `Planar.numLogical_book_patch` (Fig. 17.11): two smooth and two rough boundaries, like types
  opposite, encode one qubit; `Planar.numLogical_rotated_patch`: the same with the types
  exchanged (the patch after the rotation of §17.3.4) also encodes one qubit;
  `Planar.numLogical_corner_patch`: two adjacent rough and two adjacent smooth boundaries (the
  ancilla patches of the rotation in §17.3.4) encode none;
  `Planar.numLogical_three_one_patch`: three boundaries of one type and one of the other (the
  patches split off at the end of the rotation) encode none;
  `Planar.numLogical_uniform_patch`: four boundaries of one type encode none.
* `Planar.xDistance_book_patch`, `Planar.zDistance_book_patch`: **the distance of a planar
  code with boundaries.** On an `(a + 1) × (b + 1)` patch with rough top and bottom and smooth
  sides, every nontrivial logical `X` operator has weight at least the width `b + 1` and every
  nontrivial logical `Z` operator at least the height `a + 1`, and both bounds are attained by
  strings joining the two boundaries of the same type. `Planar.xDistance_rotated_patch` and
  `Planar.zDistance_rotated_patch` give the exchanged lengths for the rotated patch.
* `Planar.holeCode`, `Planar.numLogical_holeCode` (Fig. 17.12): **a planar code with `h` holes**.
  Start from the patch whose four sides are smooth, which encodes nothing, and remove the face
  operators `Z_f` of `h` faces (smooth holes). The resulting code encodes exactly `h` qubits.
  `Planar.hole_loop_logical` shows that the loop of `Z` around a removed face is a nontrivial
  logical operator of weight at most `4`, so the distance is at most the circumference of a
  hole, as stated in §17.1.4.

## Left out

Holes made by removing more than one face together with the qubits inside, rough holes,
distances between holes, and surfaces of higher genus.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.1.4 (Figs. 17.11 and 17.12) and §17.3.4 ("Moving and Rotating Surface Code Patches").
-/

open Finset Matrix Module

namespace Planar

/-! ### The chain with one bit end and one check end -/

/-- The `m × m` check matrix of a chain of `m` bits and `m` checks, starting with a bit and
ending with a check: check `i` acts on bits `i` and `i + 1`, so the last check acts on the last
bit alone. -/
def halfRepCheck (m : ℕ) : Matrix (Fin m) (Fin m) F2 :=
  Matrix.of fun i j => if j.val = i.val ∨ j.val = i.val + 1 then 1 else 0

theorem halfRepCheck_mulVec_apply (m : ℕ) (x : Fin m → F2) (i : Fin m) :
    (halfRepCheck m *ᵥ x) i = x i + if h : i.val + 1 < m then x ⟨i.val + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, halfRepCheck, Matrix.of_apply]
  split_ifs with h
  · have hne : i ≠ ⟨i.val + 1, h⟩ := fun e => by simpa using congrArg Fin.val e
    rw [← Finset.sum_subset (Finset.subset_univ {i, ⟨i.val + 1, h⟩}) (fun j _ hj => ?_),
      Finset.sum_pair hne]
    · have h1 : (i.val = i.val ∨ i.val = i.val + 1) := Or.inl rfl
      have h2 : (i.val + 1 = i.val ∨ i.val + 1 = i.val + 1) := Or.inr rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), one_mul,
        one_mul]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : j.val ≠ i.val := fun e => hj.1 (Fin.ext e)
      have h2 : j.val ≠ i.val + 1 := fun e => hj.2 (Fin.ext e)
      simp [h1, h2]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have h1 : j.val ≠ i.val := fun e => hj (Fin.ext e)
      have h2 : j.val ≠ i.val + 1 := by omega
      simp [h1, h2]
    · simp

theorem halfRepCheck_transpose_mulVec_apply (m : ℕ) (y : Fin m → F2) (j : Fin m) :
    ((halfRepCheck m)ᵀ *ᵥ y) j = y j + if h : 0 < j.val then y ⟨j.val - 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, halfRepCheck, Matrix.of_apply]
  split_ifs with h
  · have hne : j ≠ ⟨j.val - 1, by omega⟩ := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ {j, ⟨j.val - 1, by omega⟩}) (fun i _ hi => ?_),
      Finset.sum_pair hne]
    · have h1 : (j.val = j.val ∨ j.val = j.val + 1) := Or.inl rfl
      have h2 : (j.val = j.val - 1 ∨ j.val = j.val - 1 + 1) := Or.inr (by omega)
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), one_mul,
        one_mul]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 : j.val ≠ i.val := fun e => hi.1 (Fin.ext e.symm)
      have h2 : j.val ≠ i.val + 1 := fun e => hi.2 (Fin.ext (by simp; omega))
      simp [h1, h2]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      have h1 : j.val ≠ i.val := fun e => hi (Fin.ext e.symm)
      have h2 : j.val ≠ i.val + 1 := by omega
      simp [h1, h2]
    · simp

/-- The chain starting with a bit and ending with a check has no nonzero codeword. -/
theorem ofCheck_halfRepCheck_eq_bot (m : ℕ) : LinearCode.ofCheck (halfRepCheck m) = ⊥ := by
  ext x
  rw [LinearCode.mem_ofCheck, Submodule.mem_bot]
  refine ⟨fun hx => ?_, fun hx => by rw [hx, Matrix.mulVec_zero]⟩
  have key : ∀ k, ∀ j : Fin m, m - 1 - j.val = k → x j = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have h := congrFun hx j
      rw [halfRepCheck_mulVec_apply] at h
      split_ifs at h with h'
      · omega
      · simpa using h
    | succ k ih =>
      intro j hj
      have h := congrFun hx j
      rw [halfRepCheck_mulVec_apply] at h
      split_ifs at h with h'
      · rw [ih ⟨j.val + 1, h'⟩ (by simp only; omega)] at h
        simpa using h
      · omega
  exact funext fun j => key _ j rfl

/-- The chain starting with a bit and ending with a check has no nonzero cocycle either. -/
theorem ofCheck_halfRepCheck_transpose_eq_bot (m : ℕ) :
    LinearCode.ofCheck (halfRepCheck m)ᵀ = ⊥ := by
  ext y
  rw [LinearCode.mem_ofCheck, Submodule.mem_bot]
  refine ⟨fun hy => ?_, fun hy => by rw [hy, Matrix.mulVec_zero]⟩
  have key : ∀ k, ∀ j : Fin m, j.val = k → y j = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have h := congrFun hy j
      rw [halfRepCheck_transpose_mulVec_apply] at h
      split_ifs at h with h'
      · omega
      · simpa using h
    | succ k ih =>
      intro j hj
      have h := congrFun hy j
      rw [halfRepCheck_transpose_mulVec_apply] at h
      split_ifs at h with h'
      · rw [ih ⟨j.val - 1, by omega⟩ (by simp only; omega)] at h
        simpa using h
      · omega
  exact funext fun j => key _ j rfl

/-! ### Chains with typed ends and rectangular patches -/

/-- The two kinds of boundary of a surface code. -/
inductive Boundary
  | rough
  | smooth
  deriving DecidableEq

/-- The two kinds of end cell of a one-dimensional chain. -/
inductive End
  | bit
  | check
  deriving DecidableEq

/-- The number of checks of a chain with ends `e₀`, `e₁` and parameter `m`. -/
def chainRows : End → End → ℕ → ℕ
  | .bit, .bit, m => m
  | .bit, .check, m => m
  | .check, .bit, m => m
  | .check, .check, m => m + 1

/-- The number of bits of a chain with ends `e₀`, `e₁` and parameter `m`. -/
def chainCols : End → End → ℕ → ℕ
  | .bit, .bit, m => m + 1
  | .bit, .check, m => m
  | .check, .bit, m => m
  | .check, .check, m => m

/-- The check matrix of the chain with ends `e₀` and `e₁`. -/
def chain : (e₀ e₁ : End) → (m : ℕ) → Matrix (Fin (chainRows e₀ e₁ m)) (Fin (chainCols e₀ e₁ m)) F2
  | .bit, .bit, m => openRepCheck m
  | .bit, .check, m => halfRepCheck m
  | .check, .bit, m => (halfRepCheck m)ᵀ
  | .check, .check, m => (openRepCheck m)ᵀ

/-- The kernel of a chain is one-dimensional exactly when both ends are bits. -/
theorem finrank_ofCheck_chain (e₀ e₁ : End) (m : ℕ) :
    finrank F2 (LinearCode.ofCheck (chain e₀ e₁ m)) =
      if e₀ = .bit ∧ e₁ = .bit then 1 else 0 := by
  cases e₀ <;> cases e₁
  · exact finrank_ofCheck_openRepCheck m
  · change finrank F2 (LinearCode.ofCheck (halfRepCheck m)) = 0
    rw [ofCheck_halfRepCheck_eq_bot, finrank_bot]
  · change finrank F2 (LinearCode.ofCheck (halfRepCheck m)ᵀ) = 0
    rw [ofCheck_halfRepCheck_transpose_eq_bot, finrank_bot]
  · exact finrank_ofCheck_openRepCheck_transpose m

/-- The cokernel of a chain is one-dimensional exactly when both ends are checks. -/
theorem finrank_ofCheck_chain_transpose (e₀ e₁ : End) (m : ℕ) :
    finrank F2 (LinearCode.ofCheck (chain e₀ e₁ m)ᵀ) =
      if e₀ = .check ∧ e₁ = .check then 1 else 0 := by
  cases e₀ <;> cases e₁
  · exact finrank_ofCheck_openRepCheck_transpose m
  · change finrank F2 (LinearCode.ofCheck (halfRepCheck m)ᵀ) = 0
    rw [ofCheck_halfRepCheck_transpose_eq_bot, finrank_bot]
  · change finrank F2 (LinearCode.ofCheck (halfRepCheck m)ᵀᵀ) = 0
    rw [Matrix.transpose_transpose, ofCheck_halfRepCheck_eq_bot, finrank_bot]
  · change finrank F2 (LinearCode.ofCheck (openRepCheck m)ᵀᵀ) = 1
    rw [Matrix.transpose_transpose, finrank_ofCheck_openRepCheck]

/-- The chain end in the vertical direction: a rough boundary ends in a bit. -/
def vEnd : Boundary → End
  | .rough => .bit
  | .smooth => .check

/-- The chain end in the horizontal direction: a smooth boundary ends in a bit. -/
def hEnd : Boundary → End
  | .smooth => .bit
  | .rough => .check

/-- The rectangular surface-code patch with the given boundary types, built on a vertical chain
with parameter `a` and a horizontal chain with parameter `b`. -/
def patch (a b : ℕ) (top bottom left right : Boundary) :=
  CSSCode.hgp (chain (vEnd top) (vEnd bottom) a) (chain (hEnd left) (hEnd right) b)

/-- **Logical qubits of a rectangular patch.** One logical qubit if the top and bottom have one
boundary type and the left and right sides the other, none otherwise. -/
theorem numLogical_patch (a b : ℕ) (top bottom left right : Boundary) :
    (patch a b top bottom left right).toStabCode.numLogical =
      if top = bottom ∧ left = right ∧ top ≠ left then 1 else 0 := by
  rw [patch, CSSCode.numLogical_hgp, finrank_ofCheck_chain, finrank_ofCheck_chain,
    finrank_ofCheck_chain_transpose, finrank_ofCheck_chain_transpose]
  cases top <;> cases bottom <;> cases left <;> cases right <;> simp [vEnd, hEnd]

/-- **Fig. 17.11.** Rough top and bottom, smooth sides: one logical qubit. -/
theorem numLogical_book_patch (a b : ℕ) :
    (patch a b .rough .rough .smooth .smooth).toStabCode.numLogical = 1 := by
  simp [numLogical_patch]

/-- The patch with the boundary types exchanged, the result of the rotation of §17.3.4, also
encodes one logical qubit. -/
theorem numLogical_rotated_patch (a b : ℕ) :
    (patch a b .smooth .smooth .rough .rough).toStabCode.numLogical = 1 := by
  simp [numLogical_patch]

/-- **The rotation ancilla of §17.3.4.** Two adjacent rough boundaries (top and right) and two
adjacent smooth boundaries (bottom and left): no logical qubit. -/
theorem numLogical_corner_patch (a b : ℕ) :
    (patch a b .rough .smooth .smooth .rough).toStabCode.numLogical = 0 := by
  simp [numLogical_patch]

/-- Three boundaries of one type and one of the other, as for the ancillas split off at the
end of the rotation of §17.3.4: no logical qubit. -/
theorem numLogical_three_one_patch (a b : ℕ) (β : Boundary) {top bottom left right : Boundary}
    (h : [top, bottom, left, right].count β = 3) :
    (patch a b top bottom left right).toStabCode.numLogical = 0 := by
  rw [numLogical_patch]
  cases β <;> cases top <;> cases bottom <;> cases left <;> cases right <;> simp_all

/-- Four boundaries of the same type: no logical qubit. -/
theorem numLogical_uniform_patch (a b : ℕ) (β : Boundary) :
    (patch a b β β β β).toStabCode.numLogical = 0 := by
  simp [numLogical_patch]

/-- The patch with rough top and bottom and smooth sides is `CSSCode.hgp` of two open
repetition codes; for `a = b` it is `surfaceCode`. -/
theorem patch_book (a b : ℕ) :
    patch a b .rough .rough .smooth .smooth =
      CSSCode.hgp (openRepCheck a) (openRepCheck b) := rfl

theorem patch_book_self (m : ℕ) : patch m m .rough .rough .smooth .smooth = surfaceCode m := rfl

/-- The rotated patch is `CSSCode.hgp` of two transposed open repetition codes. -/
theorem patch_rotated (a b : ℕ) :
    patch a b .smooth .smooth .rough .rough =
      CSSCode.hgp (openRepCheck a)ᵀ (openRepCheck b)ᵀ := rfl

private theorem ofCheck_openRepCheck_ne_bot (m : ℕ) : LinearCode.ofCheck (openRepCheck m) ≠ ⊥ :=
  fun h => by
    have hf := finrank_ofCheck_openRepCheck m
    rw [h, finrank_bot] at hf
    omega

theorem xDistance_hgp_open (a b : ℕ) :
    (CSSCode.hgp (openRepCheck a) (openRepCheck b)).xDistance = (b + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · exact (CSSCode.xDistance_hgp_le_right _ _ (ofCheck_openRepCheck_ne_bot a)).trans
      (minDist_ofCheck_openRepCheck b).le
  · have h := CSSCode.min_minDist_le_xDistance_hgp (openRepCheck a) (openRepCheck b)
    rwa [minDist_ofCheck_openRepCheck, ofCheck_openRepCheck_transpose_eq_bot,
      LinearCode.minDist_bot, min_top_right] at h

theorem xDistance_hgp_open_transpose (a b : ℕ) :
    (CSSCode.hgp (openRepCheck a)ᵀ (openRepCheck b)ᵀ).xDistance = (a + 1 : ℕ) := by
  refine le_antisymm ?_ ?_
  · refine (CSSCode.xDistance_hgp_le_leftTranspose _ _ ?_).trans ?_
    · rw [Matrix.transpose_transpose]; exact ofCheck_openRepCheck_ne_bot b
    · rw [Matrix.transpose_transpose, minDist_ofCheck_openRepCheck]
  · have h := CSSCode.min_minDist_le_xDistance_hgp (openRepCheck a)ᵀ (openRepCheck b)ᵀ
    rwa [Matrix.transpose_transpose, minDist_ofCheck_openRepCheck,
      ofCheck_openRepCheck_transpose_eq_bot, LinearCode.minDist_bot, min_top_left] at h

/-- **Distance of `X̄` on a planar patch.** With rough top and bottom and smooth sides, the
minimum weight of a nontrivial logical `X` operator is the width `b + 1` of the patch: the
length of a string from one smooth side to the other. -/
theorem xDistance_book_patch (a b : ℕ) :
    (patch a b .rough .rough .smooth .smooth).xDistance = (b + 1 : ℕ) :=
  xDistance_hgp_open a b

/-- **Distance of `Z̄` on a planar patch.** The minimum weight of a nontrivial logical `Z`
operator is the height `a + 1`: the length of a string from the top rough boundary to the
bottom one. -/
theorem zDistance_book_patch (a b : ℕ) :
    (patch a b .rough .rough .smooth .smooth).zDistance = (a + 1 : ℕ) :=
  (CSSCode.zDistance_hgp_eq_xDistance_swap (openRepCheck a) (openRepCheck b)).trans
    (xDistance_hgp_open b a)

/-- The distance of the patch is the shorter side. -/
theorem distance_book_patch (a b : ℕ) :
    (patch a b .rough .rough .smooth .smooth).toStabCode.distance = (min a b + 1 : ℕ) := by
  rw [CSSCode.distance_toStabCode, xDistance_book_patch, zDistance_book_patch]
  rcases le_total a b with h | h
  · rw [min_eq_right (by exact_mod_cast Nat.succ_le_succ h), min_eq_left h]
  · rw [min_eq_left (by exact_mod_cast Nat.succ_le_succ h), min_eq_right h]

/-- On the rotated patch the logical `X` operator runs vertically, between the smooth top and
bottom: its minimum weight is the height `a + 1`. -/
theorem xDistance_rotated_patch (a b : ℕ) :
    (patch a b .smooth .smooth .rough .rough).xDistance = (a + 1 : ℕ) :=
  xDistance_hgp_open_transpose a b

/-- On the rotated patch the logical `Z` operator runs horizontally, between the rough sides:
its minimum weight is the width `b + 1`. -/
theorem zDistance_rotated_patch (a b : ℕ) :
    (patch a b .smooth .smooth .rough .rough).zDistance = (b + 1 : ℕ) :=
  (CSSCode.zDistance_hgp_eq_xDistance_swap (openRepCheck a)ᵀ (openRepCheck b)ᵀ).trans
    (xDistance_hgp_open_transpose b a)

/-! ### Holes (Fig. 17.12) -/

/-- The patch whose four sides are smooth. -/
abbrev SmoothQubit (a b : ℕ) : Type := (Fin a × Fin (b + 1)) ⊕ (Fin (a + 1) × Fin b)

/-- Its `X` checks (one per vertex). -/
def smoothHX (a b : ℕ) := hgpHX (openRepCheck a)ᵀ (openRepCheck b)

/-- Its `Z` checks (one per face). -/
def smoothHZ (a b : ℕ) := hgpHZ (openRepCheck a)ᵀ (openRepCheck b)

theorem smooth_patch_eq (a b : ℕ) :
    patch a b .smooth .smooth .smooth .smooth =
      CSSCode.hgp (openRepCheck a)ᵀ (openRepCheck b) := rfl

/-- The faces of the smooth patch carry independent `Z` checks. -/
theorem rank_smoothHZ (a b : ℕ) : (smoothHZ a b).rank = a * b := by
  have h := finrank_mul_add_rank_hgpHZ (openRepCheck a)ᵀ (openRepCheck b)
  rw [ofCheck_openRepCheck_transpose_eq_bot, finrank_bot, zero_mul, zero_add] at h
  change (hgpHZ _ _).rank = a * b
  simpa using h

theorem linearIndependent_smoothHZ (a b : ℕ) : LinearIndependent F2 (smoothHZ a b).row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    Matrix.finrank_span_range_row, rank_smoothHZ]
  simp

/-- The `Z` checks that remain after removing the faces in `F`. -/
def holeHZ (a b : ℕ) (F : Finset (Fin a × Fin b)) :
    Matrix {f : Fin a × Fin b // f ∉ F} (SmoothQubit a b) F2 :=
  (smoothHZ a b).submatrix Subtype.val id

theorem holeHZ_css (a b : ℕ) (F : Finset (Fin a × Fin b)) :
    smoothHX a b * (holeHZ a b F)ᵀ = 0 := by
  have h := hgpHX_mul_hgpHZ_transpose (openRepCheck a)ᵀ (openRepCheck b)
  ext i f
  have := congrFun (congrFun h i) f.val
  simpa [holeHZ, smoothHX, smoothHZ, Matrix.mul_apply] using this

/-- **A surface code with smooth holes.** The smooth patch with the face operators of the faces
in `F` removed. -/
def holeCode (a b : ℕ) (F : Finset (Fin a × Fin b)) : CSSCode (SmoothQubit a b) :=
  CSSCode.ofCheck (smoothHX a b) (holeHZ a b F) (holeHZ_css a b F)

/-- The smooth patch without holes encodes nothing. -/
theorem numLogical_smooth_patch (a b : ℕ) :
    (patch a b .smooth .smooth .smooth .smooth).toStabCode.numLogical = 0 := by
  simp [numLogical_patch]

/-- **Fig. 17.12: `h` holes give `h` logical qubits.** Removing `h` faces from the smooth patch
gives a code encoding exactly `h` qubits. -/
theorem numLogical_holeCode (a b : ℕ) (F : Finset (Fin a × Fin b)) :
    (holeCode a b F).toStabCode.numLogical = F.card := by
  have h1 := CSSCode.numLogical_ofCheck_add (smoothHX a b) (holeHZ a b F) (holeHZ_css a b F)
  have h0 := CSSCode.numLogical_ofCheck_add (smoothHX a b) (smoothHZ a b)
    (hgpHX_mul_hgpHZ_transpose (openRepCheck a)ᵀ (openRepCheck b))
  have hk0 : (CSSCode.ofCheck (smoothHX a b) (smoothHZ a b)
      (hgpHX_mul_hgpHZ_transpose (openRepCheck a)ᵀ (openRepCheck b))).toStabCode.numLogical =
      0 := numLogical_smooth_patch a b
  have hrank : (holeHZ a b F).rank = a * b - F.card := by
    have hli : LinearIndependent F2 (holeHZ a b F).row :=
      (linearIndependent_smoothHZ a b).comp Subtype.val Subtype.val_injective
    rw [hli.rank_matrix, Fintype.card_subtype_compl, Fintype.card_coe]
    simp
  rw [rank_smoothHZ, hk0] at h0
  have hF : F.card ≤ a * b := by
    have := Finset.card_le_univ F
    simpa using this
  rw [holeCode]
  omega

/-- **The loop around a hole.** For a removed face `f`, the `Z` operator on the boundary of `f`
commutes with every check, is not a product of the remaining checks, and has weight at most
`4`: a nontrivial logical operator whose weight is the circumference of the hole. -/
theorem hole_loop_logical (a b : ℕ) (F : Finset (Fin a × Fin b)) {f : Fin a × Fin b}
    (hf : f ∈ F) :
    (smoothHZ a b).row f ∈ (holeCode a b F).C_X.dual ∧
      (smoothHZ a b).row f ∉ (holeCode a b F).C_Z ∧
      hammingNorm ((smoothHZ a b).row f) ≤ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [holeCode, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    funext i
    have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose (openRepCheck a)ᵀ
      (openRepCheck b)) i) f
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, smoothHX, smoothHZ] using h
  · rw [holeCode, CSSCode.ofCheck_C_Z, LinearCode.ofGenerator]
    have hrange : Set.range (holeHZ a b F).row = (smoothHZ a b).row '' {g | g ∉ F} := by
      rw [← Subtype.range_coe_subtype, ← Set.range_comp]
      rfl
    rw [hrange]
    exact (linearIndependent_smoothHZ a b).notMem_span_image (by simpa using hf)
  · have h := rowWeightLe_hgpHZ (H₁ := (openRepCheck a)ᵀ) (H₂ := openRepCheck b)
      (c₁w := 2) (r₂w := 2) (by simpa using rowWeightLe_openRepCheck a)
      (rowWeightLe_openRepCheck b) f
    exact h

/-- With at least one hole the `Z` distance is at most the circumference `4` of a hole. -/
theorem zDistance_holeCode_le (a b : ℕ) {F : Finset (Fin a × Fin b)} (hF : F.Nonempty) :
    (holeCode a b F).zDistance ≤ 4 := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨h1, h2, h3⟩ := hole_loop_logical a b F hf
  refine (iInf_le (fun x : {x // x ∈ (holeCode a b F).C_X.dual ∧ x ∉ (holeCode a b F).C_Z} =>
    (hammingNorm x.val : ℕ∞)) ⟨_, h1, h2⟩).trans ?_
  exact_mod_cast h3

end Planar
