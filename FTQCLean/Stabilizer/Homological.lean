/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Decoding
import FTQCLean.Stabilizer.HGP
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Homological CSS codes, chain-complex tensor products, single-shot QEC, and 3D/4D toric codes

A finite based chain complex `C : BasedComplex` over `F2` consists of finite basis sets
`C.Cell i` (`i : ℕ`) and boundary matrices `C.d i : Matrix (C.Cell i) (C.Cell (i + 1)) F2`
satisfying `C.d i * C.d (i + 1) = 0`. At any degree `i + 1`, setting `HX := C.d i` and
`HZ := (C.d (i + 1))ᵀ` yields a CSS code `C.css i : CSSCode (C.Cell (i + 1))` whose number of
encoded logical qubits equals the `(i + 1)`-th Betti number `C.betti (i + 1) = dim H_{i + 1}(C)`.

Given two finite based chain complexes `C₁` and `C₂`, their homological tensor product
`C₁.tensor C₂` has `k`-cells indexed by `Σ p : Antidiag k, C₁.Cell p.1.1 × C₂.Cell p.1.2` and
Leibniz boundary operator `∂(x ⊗ y) = (∂x) ⊗ y + x ⊗ (∂y)` (sign-free over `F2`). We prove:
* the two-term tensor product `(ofMatrix H₁).tensor (ofMatrix H₂ᵀ)` produces a CSS code isomorphic
  to the Tillich–Zémor hypergraph product `CSSCode.hgp H₁ H₂`;
* the explicit Künneth formula over `F2`:
  `(C₁.tensor C₂).betti k = ∑ p ∈ Finset.antidiagonal k, C₁.betti p.1 * C₂.betti p.2`.

Longer chain complexes supply redundant linear relations among parity checks — **metachecks**
`M * H = 0` — enabling single-shot fault-tolerant error correction (Bombín 2015; Campbell 2019).
We define `IsMetacheck`, `IsExactMetacheck` (and its quantitative form `IsExactBelow`),
Campbell's `(t, f)`-soundness (`IsSound`), and two-stage single-shot decoding (`singleShotRepair`,
`singleShotDecode`: minimum-weight syndrome repair with the metachecks followed by minimum-weight
decoding), prove Campbell's residual error bound (Theorem 2) and its homological-equivalence
consequence for CSS codes, and establish uniform multi-round stability across arbitrarily many
noisy rounds.

Finally, iterating the homological tensor product of the 1D circle complex `circleComplex L hL`
(starting from the point `pointComplex`) constructs the general `D`-dimensional toric complex
`toricComplex L hL D` and the 2D, 3D, and 4D toric complexes (`toric2D`, `toric3D`, `toric4D`),
with exact cell counts `D.choose k * L ^ D`, exact Betti numbers `D.choose k` (giving `k = 2`,
`k = 3`, `k = 6` logical qubits), exact LDPC check and metacheck weights (`(6, 4; 6)` in 3D and
`(8; 6, 6; 8)` in 4D), and the `Z`-metachecks (3D) and both `X`- and `Z`-metachecks (4D) that
come for free from the longer chain complex.

Sources:
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Chapters 17–18;
* H. Bombín, *Single-Shot Fault-Tolerant Quantum Error Correction*, Phys. Rev. X 5, 031043 (2015),
  arXiv:1404.5504;
* E. T. Campbell, *A theory of single-shot error correction for adversarial noise*,
  Quantum Sci. Technol. 4, 025006 (2019), arXiv:1805.09271 (Definition 2, Theorem 2);
* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
  J. Math. Phys. 43, 4452 (2002), arXiv:quant-ph/0110143.

## Main definitions

* `BasedComplex`: finite based chain complex over `F2`.
* `BasedComplex.css`: CSS code extracted at degree `i + 1`.
* `BasedComplex.betti`: Betti numbers `dim H_k(C)`.
* `BasedComplex.ofMatrix`: two-term chain complex associated to a binary matrix.
* `BasedComplex.tensor`: homological tensor product `C₁ ⊗ C₂`.
* `BasedComplex.ChainEquiv`, `BasedComplex.normalForm`: chain equivalences and normal-form
  complexes over `F2`.
* `IsMetacheck`, `IsExactMetacheck`, `IsExactBelow`, `IsSound`: metachecks, homological exactness
  (globally and below a weight), and Campbell's `(t, f)`-soundness.
* `singleShotRepair`, `singleShotDecode`, `singleShotMultiRound`: two-stage single-shot decoder
  and multi-round dynamics.
* `BasedComplex.pointComplex`, `BasedComplex.circleComplex`, `BasedComplex.toricComplex`,
  `BasedComplex.toric2D`, `BasedComplex.toric3D`, `BasedComplex.toric4D`: `D`-dimensional toric
  chain complexes and codes.

## Main statements

* `BasedComplex.numLogical_css_eq_betti`: `(C.css i).toStabCode.numLogical = C.betti (i + 1)`.
* `tensor_twoTerm_d0`, `tensor_twoTerm_d1_transpose`, `tensor_twoTerm_css_C_X`,
  `tensor_twoTerm_css_C_Z`, `tensor_twoTerm_css_numLogical`, `tensor_twoTerm_css_distance`:
  isomorphism between `(ofMatrix H₁).tensor (ofMatrix H₂ᵀ)` and `CSSCode.hgp H₁ H₂`.
* `BasedComplex.exists_chainEquiv_normalForm`, `BasedComplex.ChainEquiv.betti_eq`: every complex
  is chain-equivalent to a normal form with the same Betti numbers.
* `BasedComplex.betti_tensor_eq`: explicit Künneth formula over `F2`.
* `singleShot_residual_syndrome`, `singleShot_residual_ker_and_weight`,
  `singleShot_residual_mem_of_distGE`, `CSSCode.singleShot_x_homologically_equiv`,
  `CSSCode.singleShot_z_homologically_equiv`: Campbell's single-shot residual error theorem
  (Theorem 2).
* `singleShot_multiRound_bounded`, `singleShot_multiRound_idealFinal_correct`,
  `CSSCode.singleShot_multiRound_bounded`, `CSSCode.singleShot_multiRound_idealFinal_correct`:
  uniform multi-round single-shot stability across `T` noisy rounds.
* `BasedComplex.card_cell_toricComplex`, `BasedComplex.betti_toricComplex`,
  `BasedComplex.numLogical_toricComplex_css`, `BasedComplex.hammingNorm_row_toricComplex`,
  `BasedComplex.hammingNorm_col_toricComplex`: exact parameters and LDPC weights of the
  `D`-dimensional toric codes.
* `BasedComplex.numLogical_toric3D_css`, `BasedComplex.numLogical_toric4D_css`,
  `BasedComplex.isMetacheck_toric3D_Z`, `BasedComplex.isMetacheck_toric4D_X`,
  `BasedComplex.isMetacheck_toric4D_Z`, `BasedComplex.hammingNorm_xCheck_toric3D`, ...:
  parameters, check weights, and metachecks of the 2D, 3D, and 4D toric codes.
-/

open Finset Matrix Module
open scoped Kronecker

/-! ### Part 1: Finite based chain complexes over `F2` -/

/-- A finite based chain complex over `F2`, indexed by `ℕ`. For each `i : ℕ`, the boundary matrix
`d i : Matrix (Cell i) (Cell (i + 1)) F2` represents `∂_{i + 1} : C_{i + 1} → C_i` via `mulVec`,
and satisfies `d i * d (i + 1) = 0`. -/
structure BasedComplex where
  /-- The finite basis of `i`-cells in homological degree `i : ℕ`. -/
  Cell : ℕ → Type
  /-- Finiteness of the `i`-cells. -/
  [fin : ∀ i, Fintype (Cell i)]
  /-- Decidable equality on the `i`-cells. -/
  [dec : ∀ i, DecidableEq (Cell i)]
  /-- The boundary matrix `∂_{i + 1} : C_{i + 1} → C_i`. -/
  d : (i : ℕ) → Matrix (Cell i) (Cell (i + 1)) F2
  /-- The chain-complex boundary-squared-zero condition `d i * d (i + 1) = 0`. -/
  sq : ∀ i, d i * d (i + 1) = 0

attribute [instance] BasedComplex.fin BasedComplex.dec

namespace BasedComplex

/-- The CSS code extracted at degree `i + 1` of a `BasedComplex`: qubits sit on `C.Cell (i + 1)`,
with `X`-check matrix `HX := C.d i` and `Z`-check matrix `HZ := (C.d (i + 1))ᵀ`. -/
def css (C : BasedComplex) (i : ℕ) : CSSCode (C.Cell (i + 1)) :=
  CSSCode.ofCheck (C.d i) (C.d (i + 1))ᵀ (by rw [Matrix.transpose_transpose]; exact C.sq i)

@[simp]
theorem css_C_X (C : BasedComplex) (i : ℕ) :
    (C.css i).C_X = LinearCode.ofGenerator (C.d i) :=
  rfl

@[simp]
theorem css_C_Z (C : BasedComplex) (i : ℕ) :
    (C.css i).C_Z = LinearCode.ofGenerator (C.d (i + 1))ᵀ :=
  rfl

/-- The submodule of `k`-cycles of `C`: all `0`-chains at `k = 0`, and `ker (C.d i)` at
`k = i + 1`. -/
def cycles (C : BasedComplex) : (k : ℕ) → Submodule F2 (C.Cell k → F2)
  | 0 => ⊤
  | i + 1 => LinearMap.ker (C.d i).mulVecLin

/-- The submodule of `k`-boundaries of `C`: `range (C.d k)`. -/
def boundaries (C : BasedComplex) (k : ℕ) : Submodule F2 (C.Cell k → F2) :=
  LinearMap.range (C.d k).mulVecLin

/-- Every `k`-boundary is a `k`-cycle (`im ∂_{k + 1} ≤ ker ∂_k`). -/
theorem boundaries_le_cycles (C : BasedComplex) : ∀ k, C.boundaries k ≤ C.cycles k
  | 0 => le_top
  | i + 1 => by
    rintro _ ⟨x, rfl⟩
    change (C.d i) *ᵥ ((C.d (i + 1)) *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, C.sq i, Matrix.zero_mulVec]

/-- The `k`-th Betti number `dim H_k(C)` of a finite based chain complex over `F2`:
`betti C 0 = |Cell 0| - rank (d 0)` and
`betti C (i + 1) = dim (ker (d i)) - rank (d (i + 1))`. -/
noncomputable def betti (C : BasedComplex) : ℕ → ℕ
  | 0 => Fintype.card (C.Cell 0) - (C.d 0).rank
  | i + 1 => Module.finrank F2 (LinearMap.ker (C.d i).mulVecLin) - (C.d (i + 1)).rank

theorem finrank_boundaries (C : BasedComplex) (k : ℕ) :
    Module.finrank F2 (C.boundaries k) = (C.d k).rank :=
  Matrix.finrank_range_mulVecLin _

theorem finrank_cycles_zero (C : BasedComplex) :
    Module.finrank F2 (C.cycles 0) = Fintype.card (C.Cell 0) := by
  rw [cycles, finrank_top, Module.finrank_fintype_fun_eq_card]

theorem finrank_cycles_succ (C : BasedComplex) (i : ℕ) :
    Module.finrank F2 (C.cycles (i + 1)) = Module.finrank F2 (LinearMap.ker (C.d i).mulVecLin) :=
  rfl

theorem rank_le_finrank_cycles (C : BasedComplex) (k : ℕ) :
    (C.d k).rank ≤ Module.finrank F2 (C.cycles k) := by
  rw [← finrank_boundaries]
  exact Submodule.finrank_mono (C.boundaries_le_cycles k)

/-- Non-truncating additive identity for `C.betti k`:
`betti C k + rank (d k) = finrank (cycles C k)`. -/
theorem betti_add_rank (C : BasedComplex) :
    ∀ k, C.betti k + (C.d k).rank = Module.finrank F2 (C.cycles k)
  | 0 => by
    have h := C.rank_le_finrank_cycles 0
    rw [finrank_cycles_zero] at h
    rw [betti, finrank_cycles_zero]
    omega
  | i + 1 => by
    have h := C.rank_le_finrank_cycles (i + 1)
    rw [finrank_cycles_succ] at h
    rw [betti, finrank_cycles_succ]
    omega

/-- Non-truncating degree-`0` identity: `betti C 0 + rank (d 0) = |Cell 0|`. -/
theorem betti_zero_add_rank (C : BasedComplex) :
    C.betti 0 + (C.d 0).rank = Fintype.card (C.Cell 0) := by
  simpa [finrank_cycles_zero] using C.betti_add_rank 0

/-- Non-truncating positive-degree identity:
`betti C (i + 1) + rank (d i) + rank (d (i + 1)) = |Cell (i + 1)|`. -/
theorem betti_succ_add_ranks (C : BasedComplex) (i : ℕ) :
    C.betti (i + 1) + (C.d i).rank + (C.d (i + 1)).rank = Fintype.card (C.Cell (i + 1)) := by
  have h1 := C.betti_add_rank (i + 1)
  have h2 := Matrix.finrank_ker_mulVecLin_add_rank (C.d i)
  rw [finrank_cycles_succ] at h1
  omega

/-- The number of encoded logical qubits of `C.css i` equals the `(i + 1)`-th Betti number
`C.betti (i + 1) = dim H_{i + 1}(C)`. -/
theorem numLogical_css_eq_betti (C : BasedComplex) (i : ℕ) :
    (C.css i).toStabCode.numLogical = C.betti (i + 1) := by
  have h1 := CSSCode.numLogical_ofCheck_add (C.d i) (C.d (i + 1))ᵀ
    (by rw [Matrix.transpose_transpose]; exact C.sq i)
  rw [Matrix.rank_transpose] at h1
  have h2 := C.betti_succ_add_ranks i
  change (C.css i).toStabCode.numLogical + (C.d i).rank + (C.d (i + 1)).rank =
    Fintype.card (C.Cell (i + 1)) at h1
  omega

/-- Explicit kernel-minus-rank formula for the number of logical qubits of `C.css i`. -/
theorem numLogical_css_eq_finrank_sub_rank (C : BasedComplex) (i : ℕ) :
    (C.css i).toStabCode.numLogical =
      Module.finrank F2 (LinearMap.ker (C.d i).mulVecLin) - (C.d (i + 1)).rank :=
  C.numLogical_css_eq_betti i

/-! ### Two-term chain complexes from binary matrices -/

/-- The two-term chain complex `n --(H)--> r` concentrated in degrees `1` and `0`, with empty
cell types in all degrees `≥ 2`. -/
def ofMatrix {r n : Type} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
    (H : Matrix r n F2) : BasedComplex where
  Cell
    | 0 => r
    | 1 => n
    | _ + 2 => Empty
  fin
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  dec
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  d
    | 0 => H
    | _ + 1 => 0
  sq
    | 0 => Matrix.mul_zero H
    | _ + 1 => Matrix.zero_mul 0

@[simp]
theorem betti_ofMatrix_zero {r n : Type} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
    (H : Matrix r n F2) :
    (ofMatrix H).betti 0 = Module.finrank F2 (LinearCode.ofCheck Hᵀ) := by
  have h1 := (ofMatrix H).betti_zero_add_rank
  have h2 := LinearCode.finrank_ofCheck_add_rank Hᵀ
  rw [Matrix.rank_transpose] at h2
  change (ofMatrix H).betti 0 + H.rank = Fintype.card r at h1
  omega

@[simp]
theorem betti_ofMatrix_one {r n : Type} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
    (H : Matrix r n F2) :
    (ofMatrix H).betti 1 = Module.finrank F2 (LinearCode.ofCheck H) := by
  have h0 : ((ofMatrix H).d 1).rank = 0 := by
    change (0 : Matrix n Empty F2).rank = 0
    exact Matrix.rank_zero
  change Module.finrank F2 (LinearMap.ker H.mulVecLin) - ((ofMatrix H).d 1).rank = _
  rw [h0, Nat.sub_zero]
  rfl

@[simp]
theorem betti_ofMatrix_add_two {r n : Type} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
    (H : Matrix r n F2) (k : ℕ) :
    (ofMatrix H).betti (k + 2) = 0 := by
  have h := (ofMatrix H).betti_succ_add_ranks (k + 1)
  have hcard : Fintype.card ((ofMatrix H).Cell (k + 1 + 1)) = 0 := Fintype.card_empty
  change (ofMatrix H).betti (k + 1 + 1) = 0
  omega

end BasedComplex

/-! ### Homological tensor product of finite based chain complexes -/

/-- Degree pairs `(a, b) : ℕ × ℕ` with `a + b = k`, represented as the subtype of
`Finset.antidiagonal k`. -/
abbrev Antidiag (k : ℕ) : Type :=
  {p : ℕ × ℕ // p ∈ Finset.antidiagonal k}

/-- Helper constructing an element of `Antidiag k` from a proof `a + b = k`. -/
def Antidiag.mk {k : ℕ} (a b : ℕ) (h : a + b = k) : Antidiag k :=
  ⟨(a, b), Finset.mem_antidiagonal.2 h⟩

theorem Antidiag.add_eq {k : ℕ} (p : Antidiag k) : p.val.1 + p.val.2 = k :=
  Finset.mem_antidiagonal.1 p.property

namespace BasedComplex

/-- The `((a, b), (a', b'))` block of the Leibniz boundary matrix of `C₁ ⊗ C₂`:
equals `C₁.d a ⊗ₖ 1` when `(a', b') = (a + 1, b)`, `1 ⊗ₖ C₂.d b` when `(a', b') = (a, b + 1)`,
and `0` otherwise. -/
def tensorBlock (C₁ C₂ : BasedComplex) (a b a' b' : ℕ) :
    Matrix (C₁.Cell a × C₂.Cell b) (C₁.Cell a' × C₂.Cell b') F2 :=
  if h1 : a' = a + 1 ∧ b' = b then
    Matrix.of fun p q => if p.2 = h1.2 ▸ q.2 then C₁.d a p.1 (h1.1 ▸ q.1) else 0
  else if h2 : a' = a ∧ b' = b + 1 then
    Matrix.of fun p q => if p.1 = h2.1 ▸ q.1 then C₂.d b p.2 (h2.2 ▸ q.2) else 0
  else
    0

@[simp]
theorem tensorBlock_succ_left (C₁ C₂ : BasedComplex) (a b : ℕ) :
    tensorBlock C₁ C₂ a b (a + 1) b =
      C₁.d a ⊗ₖ (1 : Matrix (C₂.Cell b) (C₂.Cell b) F2) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [tensorBlock, Matrix.kroneckerMap_apply, Matrix.one_apply]

@[simp]
theorem tensorBlock_succ_right (C₁ C₂ : BasedComplex) (a b : ℕ) :
    tensorBlock C₁ C₂ a b a (b + 1) =
      (1 : Matrix (C₁.Cell a) (C₁.Cell a) F2) ⊗ₖ C₂.d b := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [tensorBlock, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem tensorBlock_eq_zero (C₁ C₂ : BasedComplex) {a b a' b' : ℕ}
    (h1 : ¬(a' = a + 1 ∧ b' = b)) (h2 : ¬(a' = a ∧ b' = b + 1)) :
    tensorBlock C₁ C₂ a b a' b' = 0 := by
  simp [tensorBlock, h1, h2]

/-- The homological tensor product `C₁ ⊗ C₂` of two finite based chain complexes over `F2`.
Its `k`-cells are pairs `(c₁, c₂) : C₁.Cell a × C₂.Cell b` with `a + b = k`, and its boundary
operator satisfies the sign-free Leibniz rule `∂(x ⊗ y) = ∂x ⊗ y + x ⊗ ∂y` over `F2`. -/
def tensor (C₁ C₂ : BasedComplex) : BasedComplex where
  Cell k := Σ p : Antidiag k, C₁.Cell p.val.1 × C₂.Cell p.val.2
  d k := Matrix.of fun row col =>
    tensorBlock C₁ C₂ row.1.val.1 row.1.val.2 col.1.val.1 col.1.val.2 row.2 col.2
  sq k := by
    ext ⟨⟨⟨a, b⟩, hab⟩, p⟩ ⟨⟨⟨a₂, b₂⟩, hab₂⟩, q⟩
    have hab' : a + b = k := Finset.mem_antidiagonal.1 hab
    have hab₂' : a₂ + b₂ = k + 2 := Finset.mem_antidiagonal.1 hab₂
    have hmul :
        ((Matrix.of fun (r : Σ u : Antidiag k, C₁.Cell u.val.1 × C₂.Cell u.val.2)
            (c : Σ v : Antidiag (k + 1), C₁.Cell v.val.1 × C₂.Cell v.val.2) =>
            tensorBlock C₁ C₂ r.1.val.1 r.1.val.2 c.1.val.1 c.1.val.2 r.2 c.2) *
         (Matrix.of fun (r : Σ v : Antidiag (k + 1), C₁.Cell v.val.1 × C₂.Cell v.val.2)
            (c : Σ w : Antidiag (k + 2), C₁.Cell w.val.1 × C₂.Cell w.val.2) =>
            tensorBlock C₁ C₂ r.1.val.1 r.1.val.2 c.1.val.1 c.1.val.2 r.2 c.2))
          ⟨⟨(a, b), hab⟩, p⟩ ⟨⟨(a₂, b₂), hab₂⟩, q⟩ =
        ∑ m : Antidiag (k + 1),
          (tensorBlock C₁ C₂ a b m.val.1 m.val.2 *
            tensorBlock C₁ C₂ m.val.1 m.val.2 a₂ b₂) p q := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma]
    rw [hmul, Matrix.zero_apply]
    by_cases hLL : a₂ = a + 2 ∧ b₂ = b
    · obtain ⟨h₁, h₂⟩ := hLL
      subst a₂ b₂
      let m₀ : Antidiag (k + 1) := Antidiag.mk (a + 1) b (by omega)
      rw [Finset.sum_eq_single m₀]
      · change (tensorBlock C₁ C₂ a b (a + 1) b *
          tensorBlock C₁ C₂ (a + 1) b (a + 1 + 1) b) p q = 0
        rw [tensorBlock_succ_left, tensorBlock_succ_left, ← Matrix.mul_kronecker_mul, C₁.sq a,
          Matrix.zero_kronecker, Matrix.zero_apply]
      · intro m _ hm
        have hneq : m.val ≠ (a + 1, b) := fun heq => hm (Subtype.ext heq)
        have hzero : tensorBlock C₁ C₂ a b m.val.1 m.val.2 = 0 ∨
            tensorBlock C₁ C₂ m.val.1 m.val.2 (a + 2) b = 0 := by
          by_cases h1 : m.val.1 = a + 1 ∧ m.val.2 = b
          · exact absurd (Prod.ext h1.1 h1.2) hneq
          · by_cases h2 : m.val.1 = a ∧ m.val.2 = b + 1
            · right
              exact tensorBlock_eq_zero C₁ C₂ (by omega) (by omega)
            · left
              exact tensorBlock_eq_zero C₁ C₂ h1 h2
        rcases hzero with h | h <;> simp [h]
      · intro h; exact absurd (Finset.mem_univ m₀) h
    · by_cases hRR : a₂ = a ∧ b₂ = b + 2
      · obtain ⟨h₁, h₂⟩ := hRR
        subst a₂ b₂
        let m₀ : Antidiag (k + 1) := Antidiag.mk a (b + 1) (by omega)
        rw [Finset.sum_eq_single m₀]
        · change (tensorBlock C₁ C₂ a b a (b + 1) *
            tensorBlock C₁ C₂ a (b + 1) a (b + 1 + 1)) p q = 0
          rw [tensorBlock_succ_right, tensorBlock_succ_right, ← Matrix.mul_kronecker_mul, C₂.sq b,
            Matrix.kronecker_zero, Matrix.zero_apply]
        · intro m _ hm
          have hneq : m.val ≠ (a, b + 1) := fun heq => hm (Subtype.ext heq)
          have hzero : tensorBlock C₁ C₂ a b m.val.1 m.val.2 = 0 ∨
              tensorBlock C₁ C₂ m.val.1 m.val.2 a (b + 2) = 0 := by
            by_cases h2 : m.val.1 = a ∧ m.val.2 = b + 1
            · exact absurd (Prod.ext h2.1 h2.2) hneq
            · by_cases h1 : m.val.1 = a + 1 ∧ m.val.2 = b
              · right
                exact tensorBlock_eq_zero C₁ C₂ (by omega) (by omega)
              · left
                exact tensorBlock_eq_zero C₁ C₂ h1 h2
          rcases hzero with h | h <;> simp [h]
        · intro h; exact absurd (Finset.mem_univ m₀) h
      · by_cases hLR : a₂ = a + 1 ∧ b₂ = b + 1
        · obtain ⟨rfl, rfl⟩ := hLR
          let m₁ : Antidiag (k + 1) := Antidiag.mk (a + 1) b (by omega)
          let m₂ : Antidiag (k + 1) := Antidiag.mk a (b + 1) (by omega)
          have hne : m₁ ≠ m₂ := fun h => by
            have := congrArg (fun x : Antidiag (k + 1) => x.val.1) h
            dsimp [m₁, m₂, Antidiag.mk] at this
            omega
          rw [← Finset.sum_subset (Finset.subset_univ ({m₁, m₂} : Finset (Antidiag (k + 1))))]
          · rw [Finset.sum_pair hne]
            change (tensorBlock C₁ C₂ a b (a + 1) b *
                tensorBlock C₁ C₂ (a + 1) b (a + 1) (b + 1)) p q +
              (tensorBlock C₁ C₂ a b a (b + 1) *
                tensorBlock C₁ C₂ a (b + 1) (a + 1) (b + 1)) p q = 0
            simp only [tensorBlock_succ_left, tensorBlock_succ_right]
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            simp only [Matrix.mul_one, Matrix.one_mul, F2.add_self]
          · intro m _ hm
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
            have h1 : ¬(m.val.1 = a + 1 ∧ m.val.2 = b) := fun h =>
              hm.1 (Subtype.ext (Prod.ext h.1 h.2))
            have h2 : ¬(m.val.1 = a ∧ m.val.2 = b + 1) := fun h =>
              hm.2 (Subtype.ext (Prod.ext h.1 h.2))
            rw [tensorBlock_eq_zero C₁ C₂ h1 h2, Matrix.zero_mul, Matrix.zero_apply]
        · refine Finset.sum_eq_zero fun m _ => ?_
          have hzero : tensorBlock C₁ C₂ a b m.val.1 m.val.2 = 0 ∨
              tensorBlock C₁ C₂ m.val.1 m.val.2 a₂ b₂ = 0 := by
            by_cases h1 : m.val.1 = a + 1 ∧ m.val.2 = b
            · right
              exact tensorBlock_eq_zero C₁ C₂ (fun h => hLL ⟨by omega, by omega⟩)
                (fun h => hLR ⟨by omega, by omega⟩)
            · by_cases h2 : m.val.1 = a ∧ m.val.2 = b + 1
              · right
                exact tensorBlock_eq_zero C₁ C₂ (fun h => hLR ⟨by omega, by omega⟩)
                  (fun h => hRR ⟨by omega, by omega⟩)
              · left
                exact tensorBlock_eq_zero C₁ C₂ h1 h2
          rcases hzero with h | h <;> simp [h]

/-- Exact cell count of the homological tensor product `C₁ ⊗ C₂` in degree `k`. -/
theorem card_cell_tensor (C₁ C₂ : BasedComplex) (k : ℕ) :
    Fintype.card ((C₁.tensor C₂).Cell k) =
      ∑ p ∈ Finset.antidiagonal k, Fintype.card (C₁.Cell p.1) * Fintype.card (C₂.Cell p.2) := by
  change Fintype.card (Σ p : Antidiag k, C₁.Cell p.val.1 × C₂.Cell p.val.2) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod]
  exact Finset.sum_coe_sort (Finset.antidiagonal k)
    (fun p => Fintype.card (C₁.Cell p.1) * Fintype.card (C₂.Cell p.2))

private theorem hammingNorm_prod_ite_left' {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [Zero γ] [DecidableEq γ] (a₀ : α) (g : β → γ) :
    hammingNorm (fun p : α × β => if a₀ = p.1 then g p.2 else 0) = hammingNorm g := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ a₀) h

private theorem hammingNorm_prod_ite_right' {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Zero γ] [DecidableEq γ] (b₀ : β) (f : α → γ) :
    hammingNorm (fun p : α × β => if b₀ = p.2 then f p.1 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b₀]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ b₀) h

private theorem hammingNorm_sigma {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {γ : Type*} [Zero γ] [DecidableEq γ] (f : (Σ a, β a) → γ) :
    hammingNorm f = ∑ a, hammingNorm (fun b => f ⟨a, b⟩) := by
  simp only [hammingNorm, Finset.card_filter]
  exact Fintype.sum_sigma _

/-- Exact Hamming weight of each row of `(C₁.tensor C₂).d k`: the coboundary weight of a product
cell is the sum of the coboundary weights of its factors. -/
theorem hammingNorm_row_tensor (C₁ C₂ : BasedComplex) (k : ℕ)
    (r : (C₁.tensor C₂).Cell k) :
    hammingNorm (((C₁.tensor C₂).d k).row r) =
      hammingNorm ((C₁.d r.1.val.1).row r.2.1) + hammingNorm ((C₂.d r.1.val.2).row r.2.2) := by
  rcases r with ⟨⟨⟨a, b⟩, hab⟩, ⟨x, y⟩⟩
  have hab' : a + b = k := Finset.mem_antidiagonal.1 hab
  change hammingNorm (fun q : (Σ m : Antidiag (k + 1), C₁.Cell m.val.1 × C₂.Cell m.val.2) =>
    tensorBlock C₁ C₂ a b q.1.val.1 q.1.val.2 (x, y) q.2) =
    hammingNorm ((C₁.d a).row x) + hammingNorm ((C₂.d b).row y)
  rw [hammingNorm_sigma]
  change ∑ m : Antidiag (k + 1),
    hammingNorm (fun q => tensorBlock C₁ C₂ a b m.val.1 m.val.2 (x, y) q) = _
  let m₁ : Antidiag (k + 1) := Antidiag.mk (a + 1) b (by omega)
  let m₂ : Antidiag (k + 1) := Antidiag.mk a (b + 1) (by omega)
  have hne : m₁ ≠ m₂ := fun h => by
    have := congrArg (fun u : Antidiag (k + 1) => u.val.1) h
    dsimp [m₁, m₂, Antidiag.mk] at this
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({m₁, m₂} : Finset (Antidiag (k + 1))))]
  · rw [Finset.sum_pair hne]
    change hammingNorm (fun q => tensorBlock C₁ C₂ a b (a + 1) b (x, y) q) +
      hammingNorm (fun q => tensorBlock C₁ C₂ a b a (b + 1) (x, y) q) = _
    rw [tensorBlock_succ_left, tensorBlock_succ_right]
    have hL : (fun q : C₁.Cell (a + 1) × C₂.Cell b =>
        (C₁.d a ⊗ₖ (1 : Matrix (C₂.Cell b) (C₂.Cell b) F2)) (x, y) q) =
        fun q => if y = q.2 then (C₁.d a).row x q.1 else 0 := by
      funext ⟨x', y'⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.row]
    have hR : (fun q : C₁.Cell a × C₂.Cell (b + 1) =>
        ((1 : Matrix (C₁.Cell a) (C₁.Cell a) F2) ⊗ₖ C₂.d b) (x, y) q) =
        fun q => if x = q.1 then (C₂.d b).row y q.2 else 0 := by
      funext ⟨x', y'⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.row]
    rw [hL, hR, hammingNorm_prod_ite_right', hammingNorm_prod_ite_left']
  · intro m _ hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have h1 : ¬(m.val.1 = a + 1 ∧ m.val.2 = b) := fun h =>
      hm.1 (Subtype.ext (Prod.ext h.1 h.2))
    have h2 : ¬(m.val.1 = a ∧ m.val.2 = b + 1) := fun h =>
      hm.2 (Subtype.ext (Prod.ext h.1 h.2))
    rw [tensorBlock_eq_zero C₁ C₂ h1 h2]
    exact hammingNorm_zero

/-- The boundary weight of a cell `x` of degree `n`: the Hamming weight of the column of
`C.d (n - 1)` indexed by `x` (and `0` for `0`-cells). -/
def boundaryWeight (C : BasedComplex) : (n : ℕ) → C.Cell n → ℕ
  | 0, _ => 0
  | a + 1, x => hammingNorm ((C.d a).col x)

/-- Exact Hamming weight of each column of `(C₁.tensor C₂).d k`: the boundary weight of a product
cell is the sum of the boundary weights of its factors. -/
theorem hammingNorm_col_tensor (C₁ C₂ : BasedComplex) (k : ℕ)
    (c : (C₁.tensor C₂).Cell (k + 1)) :
    hammingNorm (((C₁.tensor C₂).d k).col c) =
      C₁.boundaryWeight c.1.val.1 c.2.1 + C₂.boundaryWeight c.1.val.2 c.2.2 := by
  rcases c with ⟨⟨⟨a', b'⟩, hab'⟩, ⟨x', y'⟩⟩
  have hsum : a' + b' = k + 1 := Finset.mem_antidiagonal.1 hab'
  change hammingNorm (fun p : (Σ m : Antidiag k, C₁.Cell m.val.1 × C₂.Cell m.val.2) =>
    tensorBlock C₁ C₂ p.1.val.1 p.1.val.2 a' b' p.2 (x', y')) =
    C₁.boundaryWeight a' x' + C₂.boundaryWeight b' y'
  rw [hammingNorm_sigma]
  change ∑ m : Antidiag k,
    hammingNorm (fun p => tensorBlock C₁ C₂ m.val.1 m.val.2 a' b' p (x', y')) = _
  cases a' with
  | zero =>
    cases b' with
    | zero => omega
    | succ b =>
      let m₀ : Antidiag k := Antidiag.mk 0 b (by omega)
      rw [Finset.sum_eq_single m₀]
      · change hammingNorm (fun p => tensorBlock C₁ C₂ 0 b 0 (b + 1) p (x', y')) =
          0 + hammingNorm ((C₂.d b).col y')
        rw [tensorBlock_succ_right, zero_add]
        have heq : (fun p : C₁.Cell 0 × C₂.Cell b =>
            ((1 : Matrix (C₁.Cell 0) (C₁.Cell 0) F2) ⊗ₖ C₂.d b) p (x', y')) =
            fun p => if x' = p.1 then (C₂.d b).col y' p.2 else 0 := by
          funext ⟨x, y⟩
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.col, eq_comm]
        rw [heq, hammingNorm_prod_ite_left']
      · intro m _ hm
        have h1 : ¬(0 = m.val.1 + 1 ∧ b + 1 = m.val.2) := by omega
        have h2 : ¬(0 = m.val.1 ∧ b + 1 = m.val.2 + 1) := fun h =>
          hm (Subtype.ext (Prod.ext h.1.symm (show m.val.2 = b by omega)))
        rw [tensorBlock_eq_zero C₁ C₂ h1 h2]
        exact hammingNorm_zero
      · intro h; exact absurd (Finset.mem_univ m₀) h
  | succ a =>
    cases b' with
    | zero =>
      let m₀ : Antidiag k := Antidiag.mk a 0 (by omega)
      rw [Finset.sum_eq_single m₀]
      · change hammingNorm (fun p => tensorBlock C₁ C₂ a 0 (a + 1) 0 p (x', y')) =
          hammingNorm ((C₁.d a).col x') + 0
        rw [tensorBlock_succ_left, add_zero]
        have heq : (fun p : C₁.Cell a × C₂.Cell 0 =>
            (C₁.d a ⊗ₖ (1 : Matrix (C₂.Cell 0) (C₂.Cell 0) F2)) p (x', y')) =
            fun p => if y' = p.2 then (C₁.d a).col x' p.1 else 0 := by
          funext ⟨x, y⟩
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.col, eq_comm]
        rw [heq, hammingNorm_prod_ite_right']
      · intro m _ hm
        have h1 : ¬(a + 1 = m.val.1 + 1 ∧ 0 = m.val.2) := fun h =>
          hm (Subtype.ext (Prod.ext (show m.val.1 = a by omega) h.2.symm))
        have h2 : ¬(a + 1 = m.val.1 ∧ 0 = m.val.2 + 1) := by omega
        rw [tensorBlock_eq_zero C₁ C₂ h1 h2]
        exact hammingNorm_zero
      · intro h; exact absurd (Finset.mem_univ m₀) h
    | succ b =>
      let m₁ : Antidiag k := Antidiag.mk a (b + 1) (by omega)
      let m₂ : Antidiag k := Antidiag.mk (a + 1) b (by omega)
      have hne : m₁ ≠ m₂ := fun h => by
        have := congrArg (fun u : Antidiag k => u.val.1) h
        dsimp [m₁, m₂, Antidiag.mk] at this
        omega
      rw [← Finset.sum_subset (Finset.subset_univ ({m₁, m₂} : Finset (Antidiag k)))]
      · rw [Finset.sum_pair hne]
        change hammingNorm (fun p => tensorBlock C₁ C₂ a (b + 1) (a + 1) (b + 1) p (x', y')) +
          hammingNorm (fun p => tensorBlock C₁ C₂ (a + 1) b (a + 1) (b + 1) p (x', y')) =
          hammingNorm ((C₁.d a).col x') + hammingNorm ((C₂.d b).col y')
        rw [tensorBlock_succ_left, tensorBlock_succ_right]
        have hL : (fun p : C₁.Cell a × C₂.Cell (b + 1) =>
            (C₁.d a ⊗ₖ (1 : Matrix (C₂.Cell (b + 1)) (C₂.Cell (b + 1)) F2)) p (x', y')) =
            fun p => if y' = p.2 then (C₁.d a).col x' p.1 else 0 := by
          funext ⟨x, y⟩
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.col, eq_comm]
        have hR : (fun p : C₁.Cell (a + 1) × C₂.Cell b =>
            ((1 : Matrix (C₁.Cell (a + 1)) (C₁.Cell (a + 1)) F2) ⊗ₖ C₂.d b) p (x', y')) =
            fun p => if x' = p.1 then (C₂.d b).col y' p.2 else 0 := by
          funext ⟨x, y⟩
          simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.col, eq_comm]
        rw [hL, hR, hammingNorm_prod_ite_right', hammingNorm_prod_ite_left']
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have h1 : ¬(a + 1 = m.val.1 + 1 ∧ b + 1 = m.val.2) := fun h =>
          hm.1 (Subtype.ext (Prod.ext (show m.val.1 = a by omega) h.2.symm))
        have h2 : ¬(a + 1 = m.val.1 ∧ b + 1 = m.val.2 + 1) := fun h =>
          hm.2 (Subtype.ext (Prod.ext h.1.symm (show m.val.2 = b by omega)))
        rw [tensorBlock_eq_zero C₁ C₂ h1 h2]
        exact hammingNorm_zero

end BasedComplex

/-! ### CSS code equivalence under coordinate and check relabelings -/

private theorem ofGenerator_submatrix_equiv {r₁ r₂ n₁ n₂ : Type*} [Finite r₁] [Finite r₂]
    (H : Matrix r₂ n₂ F2) (eR : r₁ ≃ r₂) (eC : n₁ ≃ n₂) :
    LinearCode.ofGenerator (H.submatrix eR eC) =
      LinearCode.restrict eC (LinearCode.ofGenerator H) := by
  have := Fintype.ofFinite r₁
  have := Fintype.ofFinite r₂
  ext x
  rw [LinearCode.mem_ofGenerator, LinearCode.mem_restrict]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨(c ∘ eR.symm) ᵥ* H, LinearCode.vecMul_mem_ofGenerator H _, ?_⟩
    funext j
    have h := congrFun hc j
    simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply] at h ⊢
    rw [← h]
    exact (Fintype.sum_equiv eR (fun i => c i * H (eR i) (eC j))
      (fun i => c (eR.symm i) * H i (eC j)) (fun i => by simp)).symm
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hy
    refine ⟨c ∘ eR, ?_⟩
    funext j
    simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv eR (fun i => c (eR i) * H (eR i) (eC j))
      (fun i => c i * H i (eC j)) (fun _ => rfl)

private theorem dual_restrict_equiv {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (e : n₁ ≃ n₂) (C : LinearCode F2 n₂) :
    (LinearCode.restrict e C).dual = LinearCode.restrict e C.dual := by
  ext y
  rw [LinearCode.mem_dual, LinearCode.mem_restrict]
  constructor
  · intro hy
    refine ⟨y ∘ e.symm, LinearCode.mem_dual.2 fun x hx => ?_, by ext i; simp⟩
    have h := hy (x ∘ e) ⟨x, hx, rfl⟩
    simpa [dotProduct] using
      (Fintype.sum_equiv e (fun i => x (e i) * y i) (fun j => x j * y (e.symm j))
        (fun i => by simp)).symm.trans h
  · rintro ⟨z, hz, rfl⟩ _ ⟨x, hx, rfl⟩
    have h := LinearCode.mem_dual.1 hz x hx
    exact (Fintype.sum_equiv e (fun i => x (e i) * z (e i)) (fun j => x j * z j)
      (fun _ => rfl)).trans h

private theorem finrank_restrict_equiv {n₁ n₂ : Type*}
    (e : n₁ ≃ n₂) (C : LinearCode F2 n₂) :
    Module.finrank F2 (LinearCode.restrict e C) = Module.finrank F2 C := by
  let φ : C ≃ₗ[F2] LinearCode.restrict e C :=
    { toFun := fun x => ⟨x.val ∘ e, x.val, x.property, rfl⟩
      invFun := fun y => ⟨y.val ∘ e.symm, by
        obtain ⟨x, hx, hxy⟩ := y.property
        have : y.val ∘ e.symm = x := by
          funext j
          rw [← hxy]
          simp
        rwa [this]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (by ext j; simp)
      right_inv := fun y => Subtype.ext (by ext i; simp) }
  exact φ.finrank_eq.symm

private theorem css_equiv_numLogical {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {C₁ : CSSCode n₁} {C₂ : CSSCode n₂} (e : n₁ ≃ n₂)
    (hX : C₁.C_X = LinearCode.restrict e C₂.C_X)
    (hZ : C₁.C_Z = LinearCode.restrict e C₂.C_Z) :
    C₁.toStabCode.numLogical = C₂.toStabCode.numLogical := by
  have h1 := C₁.numLogical_toStabCode_add
  have h2 := C₂.numLogical_toStabCode_add
  rw [hX, hZ, finrank_restrict_equiv, finrank_restrict_equiv, Fintype.card_congr e] at h1
  omega

private theorem css_equiv_xDistance {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {C₁ : CSSCode n₁} {C₂ : CSSCode n₂} (e : n₁ ≃ n₂)
    (hX : C₁.C_X = LinearCode.restrict e C₂.C_X)
    (hZ : C₁.C_Z = LinearCode.restrict e C₂.C_Z) :
    C₁.xDistance = C₂.xDistance := by
  have hiff : ∀ d : ℕ, (d : ℕ∞) ≤ C₁.xDistance ↔ (d : ℕ∞) ≤ C₂.xDistance := by
    intro d
    rw [CSSCode.le_xDistance_iff, CSSCode.le_xDistance_iff, CSSCode.XDistGE, CSSCode.XDistGE,
      hX, hZ, dual_restrict_equiv]
    constructor
    · intro h x hx hw
      have hmem := h (x ∘ e) ⟨x, hx, rfl⟩ (by rwa [hammingNorm_comp_equiv])
      obtain ⟨y, hy, hyx⟩ := hmem
      have : x = y := funext fun j => by
        have := congrFun hyx (e.symm j)
        simpa using this.symm
      rwa [this]
    · rintro h _ ⟨x, hx, rfl⟩ hw
      change hammingNorm (x ∘ e) < d at hw
      rw [hammingNorm_comp_equiv] at hw
      exact ⟨x, h x hx hw, rfl⟩
  cases ha : C₁.xDistance with
  | top =>
    cases hb : C₂.xDistance with
    | top => rfl
    | coe m =>
      have := (hiff (m + 1)).1 (ha ▸ le_top)
      rw [hb] at this
      exact absurd (Nat.cast_le.1 this) (by omega)
  | coe n =>
    cases hb : C₂.xDistance with
    | top =>
      have := (hiff (n + 1)).2 (hb ▸ le_top)
      rw [ha] at this
      exact absurd (Nat.cast_le.1 this) (by omega)
    | coe m =>
      have hnm : n ≤ m := Nat.cast_le.1 (hb ▸ (hiff n).1 (ha ▸ le_rfl))
      have hmn : m ≤ n := Nat.cast_le.1 (ha ▸ (hiff m).2 (hb ▸ le_rfl))
      exact congrArg Nat.cast (le_antisymm hnm hmn)

private theorem css_equiv_zDistance {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {C₁ : CSSCode n₁} {C₂ : CSSCode n₂} (e : n₁ ≃ n₂)
    (hX : C₁.C_X = LinearCode.restrict e C₂.C_X)
    (hZ : C₁.C_Z = LinearCode.restrict e C₂.C_Z) :
    C₁.zDistance = C₂.zDistance := by
  have h := css_equiv_xDistance (C₁ := C₁.dual) (C₂ := C₂.dual) e hZ hX
  simpa using h

private theorem css_equiv_distance {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {C₁ : CSSCode n₁} {C₂ : CSSCode n₂} (e : n₁ ≃ n₂)
    (hX : C₁.C_X = LinearCode.restrict e C₂.C_X)
    (hZ : C₁.C_Z = LinearCode.restrict e C₂.C_Z) :
    C₁.toStabCode.distance = C₂.toStabCode.distance := by
  rw [CSSCode.distance_toStabCode, CSSCode.distance_toStabCode,
    css_equiv_xDistance e hX hZ, css_equiv_zDistance e hX hZ]

/-! ### Correspondence between two-term tensor products and `CSSCode.hgp` -/

section TwoTermHGP

variable {r₁ n₁ r₂ n₂ : Type}
  [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- Coordinate equivalence on degree-`0` cells of `(ofMatrix H₁).tensor (ofMatrix H₂ᵀ)`. -/
def twoTermEquiv₀ (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    ((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).Cell 0 ≃ r₁ × n₂ where
  toFun c :=
    match c with
    | ⟨⟨(0, 0), _⟩, p⟩ => p
    | ⟨⟨(0, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 1, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun p := ⟨Antidiag.mk 0 0 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => omega
    | succ a => omega
  right_inv _ := rfl

/-- Coordinate equivalence on degree-`1` cells (qubits) of `(ofMatrix H₁).tensor (ofMatrix H₂ᵀ)`,
matching the qubit index type `(n₁ × n₂) ⊕ (r₁ × r₂)` of `CSSCode.hgp H₁ H₂`. -/
def twoTermEquiv₁ (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    ((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).Cell 1 ≃
      (n₁ × n₂) ⊕ (r₁ × r₂) where
  toFun c :=
    match c with
    | ⟨⟨(1, 0), _⟩, p⟩ => Sum.inl p
    | ⟨⟨(0, 1), _⟩, p⟩ => Sum.inr p
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 2, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun
    | Sum.inl p => ⟨Antidiag.mk 1 0 rfl, p⟩
    | Sum.inr p => ⟨Antidiag.mk 0 1 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 => rfl
    | 0, 1 => rfl
    | 0, 0 => omega
    | 0, _ + 2 => omega
    | 1, _ + 1 => omega
    | _ + 2, _ => omega
  right_inv q := by cases q <;> rfl

/-- Coordinate equivalence on degree-`2` cells of `(ofMatrix H₁).tensor (ofMatrix H₂ᵀ)`. -/
def twoTermEquiv₂ (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    ((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).Cell 2 ≃ n₁ × r₂ where
  toFun c :=
    match c with
    | ⟨⟨(1, 1), _⟩, p⟩ => p
    | ⟨⟨(2, 0), _⟩, (x, _)⟩ => Empty.elim x
    | ⟨⟨(0, 2), _⟩, (_, y)⟩ => Empty.elim y
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 3), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(2, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 3, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun p := ⟨Antidiag.mk 1 1 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 1 => rfl
    | 2, 0 => exact Empty.elim p.1
    | 0, 2 => exact Empty.elim p.2
    | 0, 0 => omega
    | 0, 1 => omega
    | 0, _ + 3 => omega
    | 1, 0 => omega
    | 1, _ + 2 => omega
    | 2, _ + 1 => omega
    | _ + 3, _ => omega
  right_inv _ := rfl

/-- The `0`-th boundary matrix of `(ofMatrix H₁).tensor (ofMatrix H₂ᵀ)` coincides with `hgpHX H₁ H₂`
under `twoTermEquiv₀` and `twoTermEquiv₁`. -/
theorem tensor_twoTerm_d0 (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    ((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).d 0 =
      (hgpHX H₁ H₂).submatrix (twoTermEquiv₀ H₁ H₂) (twoTermEquiv₁ H₁ H₂) := by
  ext r c
  rcases r with ⟨⟨⟨a, b⟩, hab⟩, ⟨i₁, j₂⟩⟩
  rcases c with ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
  have h1 := Finset.mem_antidiagonal.1 hab
  have h2 := Finset.mem_antidiagonal.1 hab'
  match a, b, a', b' with
  | 0, 0, 1, 0 =>
    rcases q with ⟨j₁, j₂'⟩
    change BasedComplex.tensorBlock (BasedComplex.ofMatrix H₁) (BasedComplex.ofMatrix H₂ᵀ)
      0 0 1 0 (i₁, j₂) (j₁, j₂') = _
    rw [BasedComplex.tensorBlock_succ_left]
    change (H₁ ⊗ₖ (1 : Matrix n₂ n₂ F2)) (i₁, j₂) (j₁, j₂') =
      hgpHX H₁ H₂ (i₁, j₂) (Sum.inl (j₁, j₂'))
    simp [hgpHX, Matrix.kroneckerMap_apply, Matrix.one_apply]
  | 0, 0, 0, 1 =>
    rcases q with ⟨i₁', i₂⟩
    change BasedComplex.tensorBlock (BasedComplex.ofMatrix H₁) (BasedComplex.ofMatrix H₂ᵀ)
      0 0 0 1 (i₁, j₂) (i₁', i₂) = _
    rw [BasedComplex.tensorBlock_succ_right]
    change ((1 : Matrix r₁ r₁ F2) ⊗ₖ H₂ᵀ) (i₁, j₂) (i₁', i₂) =
      hgpHX H₁ H₂ (i₁, j₂) (Sum.inr (i₁', i₂))
    simp [hgpHX, Matrix.kroneckerMap_apply, Matrix.one_apply]
  | 0, 0, 0, 0 => omega
  | 0, 0, 0, _ + 2 => omega
  | 0, 0, 1, _ + 1 => omega
  | 0, 0, _ + 2, _ => omega
  | 0, _ + 1, _, _ => omega
  | _ + 1, _, _, _ => omega

/-- The transpose of the `1`-st boundary matrix of `(ofMatrix H₁).tensor (ofMatrix H₂ᵀ)` coincides
with `hgpHZ H₁ H₂` under `twoTermEquiv₂` and `twoTermEquiv₁`. -/
theorem tensor_twoTerm_d1_transpose (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).d 1)ᵀ =
      (hgpHZ H₁ H₂).submatrix (twoTermEquiv₂ H₁ H₂) (twoTermEquiv₁ H₁ H₂) := by
  ext r c
  rcases r with ⟨⟨⟨a, b⟩, hab⟩, p⟩
  rcases c with ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
  have h1 := Finset.mem_antidiagonal.1 hab
  have h2 := Finset.mem_antidiagonal.1 hab'
  match a, b, a', b' with
  | 1, 1, 1, 0 =>
    rcases p with ⟨j₁, i₂⟩
    rcases q with ⟨j₁', j₂⟩
    change BasedComplex.tensorBlock (BasedComplex.ofMatrix H₁) (BasedComplex.ofMatrix H₂ᵀ)
      1 0 1 1 (j₁', j₂) (j₁, i₂) = _
    rw [BasedComplex.tensorBlock_succ_right]
    change ((1 : Matrix n₁ n₁ F2) ⊗ₖ H₂ᵀ) (j₁', j₂) (j₁, i₂) =
      hgpHZ H₁ H₂ (j₁, i₂) (Sum.inl (j₁', j₂))
    change (1 : Matrix n₁ n₁ F2) j₁' j₁ * H₂ᵀ j₂ i₂ = (1 : Matrix n₁ n₁ F2) j₁ j₁' * H₂ i₂ j₂
    by_cases h : j₁ = j₁'
    · subst h; rfl
    · rw [show (1 : Matrix n₁ n₁ F2) j₁' j₁ = 0 from Matrix.one_apply_ne (Ne.symm h),
        show (1 : Matrix n₁ n₁ F2) j₁ j₁' = 0 from Matrix.one_apply_ne h, zero_mul, zero_mul]
  | 1, 1, 0, 1 =>
    rcases p with ⟨j₁, i₂⟩
    rcases q with ⟨i₁, i₂'⟩
    change BasedComplex.tensorBlock (BasedComplex.ofMatrix H₁) (BasedComplex.ofMatrix H₂ᵀ)
      0 1 1 1 (i₁, i₂') (j₁, i₂) = _
    rw [BasedComplex.tensorBlock_succ_left]
    change (H₁ ⊗ₖ (1 : Matrix r₂ r₂ F2)) (i₁, i₂') (j₁, i₂) =
      hgpHZ H₁ H₂ (j₁, i₂) (Sum.inr (i₁, i₂'))
    change H₁ i₁ j₁ * (1 : Matrix r₂ r₂ F2) i₂' i₂ = H₁ᵀ j₁ i₁ * (1 : Matrix r₂ r₂ F2) i₂ i₂'
    by_cases h : i₂ = i₂'
    · subst h; rfl
    · rw [show (1 : Matrix r₂ r₂ F2) i₂' i₂ = 0 from Matrix.one_apply_ne (Ne.symm h),
        show (1 : Matrix r₂ r₂ F2) i₂ i₂' = 0 from Matrix.one_apply_ne h, mul_zero, mul_zero]
  | 2, 0, _, _ => exact Empty.elim p.1
  | 0, 2, _, _ => exact Empty.elim p.2
  | 0, 0, _, _ => omega
  | 0, 1, _, _ => omega
  | 0, _ + 3, _, _ => omega
  | 1, 0, _, _ => omega
  | 1, _ + 2, _, _ => omega
  | 2, _ + 1, _, _ => omega
  | _ + 3, _, _, _ => omega
  | 1, 1, 0, 0 => omega
  | 1, 1, 0, _ + 2 => omega
  | 1, 1, 1, _ + 1 => omega
  | 1, 1, _ + 2, _ => omega

/-- The `X`-stabilizer code of `((ofMatrix H₁).tensor (ofMatrix H₂ᵀ)).css 0` is isomorphic via
`twoTermEquiv₁` to that of `CSSCode.hgp H₁ H₂`. -/
theorem tensor_twoTerm_css_C_X (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).css 0).C_X =
      LinearCode.restrict (twoTermEquiv₁ H₁ H₂) (CSSCode.hgp H₁ H₂).C_X := by
  rw [BasedComplex.css_C_X, tensor_twoTerm_d0, ofGenerator_submatrix_equiv]
  rfl

/-- The `Z`-stabilizer code of `((ofMatrix H₁).tensor (ofMatrix H₂ᵀ)).css 0` is isomorphic via
`twoTermEquiv₁` to that of `CSSCode.hgp H₁ H₂`. -/
theorem tensor_twoTerm_css_C_Z (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).css 0).C_Z =
      LinearCode.restrict (twoTermEquiv₁ H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z := by
  rw [BasedComplex.css_C_Z, tensor_twoTerm_d1_transpose, ofGenerator_submatrix_equiv]
  rfl

/-- The two-term homological tensor product CSS code encodes the same number of logical qubits as
`CSSCode.hgp H₁ H₂`. -/
theorem tensor_twoTerm_css_numLogical (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).css 0).toStabCode.numLogical =
      (CSSCode.hgp H₁ H₂).toStabCode.numLogical :=
  css_equiv_numLogical (twoTermEquiv₁ H₁ H₂)
    (tensor_twoTerm_css_C_X H₁ H₂) (tensor_twoTerm_css_C_Z H₁ H₂)

/-- The two-term homological tensor product CSS code has the same `X`-distance as
`CSSCode.hgp H₁ H₂`. -/
theorem tensor_twoTerm_css_xDistance (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).css 0).xDistance =
      (CSSCode.hgp H₁ H₂).xDistance :=
  css_equiv_xDistance (twoTermEquiv₁ H₁ H₂)
    (tensor_twoTerm_css_C_X H₁ H₂) (tensor_twoTerm_css_C_Z H₁ H₂)

/-- The two-term homological tensor product CSS code has the same `Z`-distance as
`CSSCode.hgp H₁ H₂`. -/
theorem tensor_twoTerm_css_zDistance (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).css 0).zDistance =
      (CSSCode.hgp H₁ H₂).zDistance :=
  css_equiv_zDistance (twoTermEquiv₁ H₁ H₂)
    (tensor_twoTerm_css_C_X H₁ H₂) (tensor_twoTerm_css_C_Z H₁ H₂)

/-- The two-term homological tensor product CSS code has the same stabilizer distance as
`CSSCode.hgp H₁ H₂`. -/
theorem tensor_twoTerm_css_distance (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) :
    (((BasedComplex.ofMatrix H₁).tensor (BasedComplex.ofMatrix H₂ᵀ)).css 0).toStabCode.distance =
      (CSSCode.hgp H₁ H₂).toStabCode.distance :=
  css_equiv_distance (twoTermEquiv₁ H₁ H₂)
    (tensor_twoTerm_css_C_X H₁ H₂) (tensor_twoTerm_css_C_Z H₁ H₂)

end TwoTermHGP

/-! ### Chain equivalences, normal forms, and the Künneth formula over `F2` -/

namespace BasedComplex

/-- A chain equivalence between two finite based chain complexes over `F2`, specified by invertible
degreewise transition matrices `toMat n` and `invMat n` intertwining the boundary operators. -/
structure ChainEquiv (C₁ C₂ : BasedComplex) where
  /-- Forward transition matrix in each degree. -/
  toMat : (n : ℕ) → Matrix (C₂.Cell n) (C₁.Cell n) F2
  /-- Inverse transition matrix in each degree. -/
  invMat : (n : ℕ) → Matrix (C₁.Cell n) (C₂.Cell n) F2
  /-- Left inverse identity `invMat n * toMat n = 1`. -/
  left_inv : ∀ n, invMat n * toMat n = 1
  /-- Right inverse identity `toMat n * invMat n = 1`. -/
  right_inv : ∀ n, toMat n * invMat n = 1
  /-- Chain-map commutation `toMat n * C₁.d n = C₂.d n * toMat (n + 1)`. -/
  comm : ∀ n, toMat n * C₁.d n = C₂.d n * toMat (n + 1)

namespace ChainEquiv

/-- Inversion of a chain equivalence. -/
def symm {C₁ C₂ : BasedComplex} (e : ChainEquiv C₁ C₂) : ChainEquiv C₂ C₁ where
  toMat := e.invMat
  invMat := e.toMat
  left_inv := e.right_inv
  right_inv := e.left_inv
  comm n := by
    calc e.invMat n * C₂.d n
        = e.invMat n * (C₂.d n * (e.toMat (n + 1) * e.invMat (n + 1))) := by
            rw [e.right_inv, Matrix.mul_one]
      _ = e.invMat n * ((C₂.d n * e.toMat (n + 1)) * e.invMat (n + 1)) := by
            rw [Matrix.mul_assoc]
      _ = e.invMat n * ((e.toMat n * C₁.d n) * e.invMat (n + 1)) := by
            rw [e.comm n]
      _ = (e.invMat n * e.toMat n) * (C₁.d n * e.invMat (n + 1)) := by
            simp [Matrix.mul_assoc]
      _ = C₁.d n * e.invMat (n + 1) := by
            rw [e.left_inv, Matrix.one_mul]

/-- Chain-equivalent complexes have the same number of cells in every degree. -/
theorem card_cell_eq {C₁ C₂ : BasedComplex} (e : ChainEquiv C₁ C₂) (n : ℕ) :
    Fintype.card (C₁.Cell n) = Fintype.card (C₂.Cell n) := by
  let φ : (C₁.Cell n → F2) ≃ₗ[F2] (C₂.Cell n → F2) :=
    { (e.toMat n).mulVecLin with
      invFun := fun y => e.invMat n *ᵥ y
      left_inv := fun x => by
        change e.invMat n *ᵥ (e.toMat n *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, e.left_inv, Matrix.one_mulVec]
      right_inv := fun y => by
        change e.toMat n *ᵥ (e.invMat n *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, e.right_inv, Matrix.one_mulVec] }
  have h := φ.finrank_eq
  rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h

/-- Chain-equivalent complexes have boundary matrices of the same rank in every degree. -/
theorem rank_d_eq {C₁ C₂ : BasedComplex} (e : ChainEquiv C₁ C₂) (n : ℕ) :
    (C₁.d n).rank = (C₂.d n).rank := by
  refine le_antisymm ?_ ?_
  · have h1 : C₁.d n = e.invMat n * (C₂.d n * e.toMat (n + 1)) := by
      rw [← e.comm n, ← Matrix.mul_assoc, e.left_inv, Matrix.one_mul]
    rw [h1]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  · have h2 : C₂.d n = e.toMat n * (C₁.d n * e.invMat (n + 1)) := by
      have hc : e.invMat n * C₂.d n = C₁.d n * e.invMat (n + 1) := e.symm.comm n
      rw [← hc, ← Matrix.mul_assoc, e.right_inv, Matrix.one_mul]
    rw [h2]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- Chain-equivalent complexes have identical Betti numbers in all degrees. -/
theorem betti_eq {C₁ C₂ : BasedComplex} (e : ChainEquiv C₁ C₂) :
    ∀ k, C₁.betti k = C₂.betti k
  | 0 => by
    have h1 := C₁.betti_zero_add_rank
    have h2 := C₂.betti_zero_add_rank
    rw [e.card_cell_eq 0, e.rank_d_eq 0] at h1
    omega
  | i + 1 => by
    have h1 := C₁.betti_succ_add_ranks i
    have h2 := C₂.betti_succ_add_ranks i
    rw [e.card_cell_eq (i + 1), e.rank_d_eq i, e.rank_d_eq (i + 1)] at h1
    omega

/-- Block-diagonal Kronecker transition matrix for the tensor product of two chain equivalences. -/
def tensorMat {C₁ C₁' C₂ C₂' : BasedComplex}
    (P₁ : (n : ℕ) → Matrix (C₁'.Cell n) (C₁.Cell n) F2)
    (P₂ : (n : ℕ) → Matrix (C₂'.Cell n) (C₂.Cell n) F2) (k : ℕ) :
    Matrix ((C₁'.tensor C₂').Cell k) ((C₁.tensor C₂).Cell k) F2 :=
  Matrix.of fun row col =>
    if h : col.1 = row.1 then
      (P₁ row.1.val.1 ⊗ₖ P₂ row.1.val.2) row.2 (h ▸ col.2)
    else
      0

private theorem tensorMat_apply_same {C₁ C₁' C₂ C₂' : BasedComplex}
    (P₁ : (n : ℕ) → Matrix (C₁'.Cell n) (C₁.Cell n) F2)
    (P₂ : (n : ℕ) → Matrix (C₂'.Cell n) (C₂.Cell n) F2) {k : ℕ} (u : Antidiag k)
    (p : C₁'.Cell u.val.1 × C₂'.Cell u.val.2) (q : C₁.Cell u.val.1 × C₂.Cell u.val.2) :
    tensorMat P₁ P₂ k ⟨u, p⟩ ⟨u, q⟩ = (P₁ u.val.1 ⊗ₖ P₂ u.val.2) p q :=
  dite_eq_left rfl

private theorem tensorMat_apply_ne {C₁ C₁' C₂ C₂' : BasedComplex}
    (P₁ : (n : ℕ) → Matrix (C₁'.Cell n) (C₁.Cell n) F2)
    (P₂ : (n : ℕ) → Matrix (C₂'.Cell n) (C₂.Cell n) F2) {k : ℕ} {u w : Antidiag k} (h : w ≠ u)
    (p : C₁'.Cell u.val.1 × C₂'.Cell u.val.2) (q : C₁.Cell w.val.1 × C₂.Cell w.val.2) :
    tensorMat P₁ P₂ k ⟨u, p⟩ ⟨w, q⟩ = 0 :=
  dite_eq_right h

private theorem tensorMat_mul {C₁ C₁' C₁'' C₂ C₂' C₂'' : BasedComplex}
    (P₁ : (n : ℕ) → Matrix (C₁''.Cell n) (C₁'.Cell n) F2)
    (P₂ : (n : ℕ) → Matrix (C₂''.Cell n) (C₂'.Cell n) F2)
    (Q₁ : (n : ℕ) → Matrix (C₁'.Cell n) (C₁.Cell n) F2)
    (Q₂ : (n : ℕ) → Matrix (C₂'.Cell n) (C₂.Cell n) F2) (k : ℕ) :
    tensorMat P₁ P₂ k * tensorMat Q₁ Q₂ k =
      tensorMat (fun n => P₁ n * Q₁ n) (fun n => P₂ n * Q₂ n) k := by
  ext ⟨u, p⟩ ⟨w, q⟩
  change ∑ x : (Σ v : Antidiag k, C₁'.Cell v.val.1 × C₂'.Cell v.val.2),
      tensorMat P₁ P₂ k ⟨u, p⟩ x * tensorMat Q₁ Q₂ k x ⟨w, q⟩ =
    tensorMat (fun n => P₁ n * Q₁ n) (fun n => P₂ n * Q₂ n) k ⟨u, p⟩ ⟨w, q⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single u]
  · by_cases huw : w = u
    · subst huw
      rw [tensorMat_apply_same, Matrix.mul_kronecker_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun y _ => by rw [tensorMat_apply_same, tensorMat_apply_same]
    · rw [tensorMat_apply_ne _ _ huw]
      exact Finset.sum_eq_zero fun y _ => by rw [tensorMat_apply_ne _ _ huw, mul_zero]
  · intro v _ hvu
    exact Finset.sum_eq_zero fun y _ => by rw [tensorMat_apply_ne _ _ hvu, zero_mul]
  · intro h; exact absurd (Finset.mem_univ u) h

private theorem tensorMat_one (C₁ C₂ : BasedComplex) (k : ℕ) :
    tensorMat (fun n => (1 : Matrix (C₁.Cell n) (C₁.Cell n) F2))
      (fun n => (1 : Matrix (C₂.Cell n) (C₂.Cell n) F2)) k = 1 := by
  ext ⟨u, p⟩ ⟨w, q⟩
  by_cases h : w = u
  · subst h
    rw [tensorMat_apply_same, Matrix.one_kronecker_one]
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.one_apply_eq]
      exact (Matrix.one_apply_eq _).symm
    · rw [Matrix.one_apply_ne hpq]
      refine (Matrix.one_apply_ne fun heq => hpq ?_).symm
      exact eq_of_heq (Sigma.mk.inj heq).2
  · rw [tensorMat_apply_ne _ _ h]
    refine (Matrix.one_apply_ne fun heq => h ?_).symm
    exact (congrArg Sigma.fst heq).symm

/-- Functoriality of the homological tensor product on chain equivalences. -/
def tensor {C₁ C₁' C₂ C₂' : BasedComplex}
    (e₁ : ChainEquiv C₁ C₁') (e₂ : ChainEquiv C₂ C₂') :
    ChainEquiv (C₁.tensor C₂) (C₁'.tensor C₂') where
  toMat := tensorMat e₁.toMat e₂.toMat
  invMat := tensorMat e₁.invMat e₂.invMat
  left_inv k := by
    rw [tensorMat_mul]
    simp only [e₁.left_inv, e₂.left_inv]
    exact tensorMat_one C₁ C₂ k
  right_inv k := by
    rw [tensorMat_mul]
    simp only [e₁.right_inv, e₂.right_inv]
    exact tensorMat_one C₁' C₂' k
  comm k := by
    ext ⟨⟨⟨a, b⟩, hab⟩, p⟩ ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
    have hL : (tensorMat e₁.toMat e₂.toMat k * (C₁.tensor C₂).d k)
        ⟨⟨(a, b), hab⟩, p⟩ ⟨⟨(a', b'), hab'⟩, q⟩ =
        ((e₁.toMat a ⊗ₖ e₂.toMat b) * tensorBlock C₁ C₂ a b a' b') p q := by
      change ∑ x : (Σ v : Antidiag k, C₁.Cell v.val.1 × C₂.Cell v.val.2),
          tensorMat e₁.toMat e₂.toMat k ⟨⟨(a, b), hab⟩, p⟩ x *
            tensorBlock C₁ C₂ x.1.val.1 x.1.val.2 a' b' x.2 q = _
      rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨(a, b), hab⟩, Matrix.mul_apply]
      · exact Finset.sum_congr rfl fun y _ => by rw [tensorMat_apply_same]
      · intro v _ hv
        exact Finset.sum_eq_zero fun y _ => by rw [tensorMat_apply_ne _ _ hv, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ((C₁'.tensor C₂').d k * tensorMat e₁.toMat e₂.toMat (k + 1))
        ⟨⟨(a, b), hab⟩, p⟩ ⟨⟨(a', b'), hab'⟩, q⟩ =
        (tensorBlock C₁' C₂' a b a' b' * (e₁.toMat a' ⊗ₖ e₂.toMat b')) p q := by
      change ∑ x : (Σ v : Antidiag (k + 1), C₁'.Cell v.val.1 × C₂'.Cell v.val.2),
          tensorBlock C₁' C₂' a b x.1.val.1 x.1.val.2 p x.2 *
            tensorMat e₁.toMat e₂.toMat (k + 1) x ⟨⟨(a', b'), hab'⟩, q⟩ = _
      rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨(a', b'), hab'⟩, Matrix.mul_apply]
      · exact Finset.sum_congr rfl fun y _ => by rw [tensorMat_apply_same]
      · intro v _ hv
        exact Finset.sum_eq_zero fun y _ => by rw [tensorMat_apply_ne _ _ (Ne.symm hv), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    by_cases h1 : a' = a + 1 ∧ b' = b
    · obtain ⟨h₁, h₂⟩ := h1
      subst a' b'
      rw [tensorBlock_succ_left, tensorBlock_succ_left, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, e₁.comm a]
    · by_cases h2 : a' = a ∧ b' = b + 1
      · obtain ⟨h₁, h₂⟩ := h2
        subst a' b'
        rw [tensorBlock_succ_right, tensorBlock_succ_right, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, e₂.comm b]
      · rw [tensorBlock_eq_zero C₁ C₂ h1 h2, tensorBlock_eq_zero C₁' C₂' h1 h2, Matrix.mul_zero,
          Matrix.zero_mul]

end ChainEquiv

/-- Shift a `ℕ → ℕ` sequence up by one degree, placing `0` in degree `0`. -/
def shiftZero (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => r n

/-- The boundary matrix of `normalForm b r` in degree `n`: it sends the basis vector `E_{n + 1, j}`
to `B_{n, j}` and annihilates all other basis vectors. -/
def normalFormD (b r : ℕ → ℕ) (n : ℕ) :
    Matrix (Fin (b n) ⊕ Fin (r n) ⊕ Fin (shiftZero r n))
      (Fin (b (n + 1)) ⊕ Fin (r (n + 1)) ⊕ Fin (r n)) F2 :=
  fun row col =>
    Sum.elim (fun _ => 0)
      (Sum.elim (fun i => Sum.elim (fun _ => 0)
        (Sum.elim (fun _ => 0) (fun j => if i = j then 1 else 0)) col) (fun _ => 0)) row

/-- The canonical normal-form chain complex over `F2` with Betti numbers `b n` and boundary ranks
`r n`: in degree `n`, the basis splits as
`H_n ⊕ B_n ⊕ E_n := Fin (b n) ⊕ Fin (r n) ⊕ Fin (shiftZero r n)`, and `d n` sends `E_{n + 1}`
identically onto `B_n` while annihilating `H_{n + 1}` and `B_{n + 1}`. -/
abbrev normalForm (b r : ℕ → ℕ) : BasedComplex where
  Cell n := Fin (b n) ⊕ Fin (r n) ⊕ Fin (shiftZero r n)
  d n := normalFormD b r n
  sq n := by
    ext row col
    change ∑ mid : Fin (b (n + 1)) ⊕ Fin (r (n + 1)) ⊕ Fin (r n),
      normalFormD b r n row mid * normalFormD b r (n + 1) mid col = 0
    refine Finset.sum_eq_zero fun mid _ => ?_
    rcases mid with m | m | m <;> rcases row with i | i | i <;>
      first | exact zero_mul _ | exact mul_zero _

private theorem normalForm_d_apply (b r : ℕ → ℕ) (n : ℕ)
    (row : (normalForm b r).Cell n) (col : (normalForm b r).Cell (n + 1)) :
    (normalForm b r).d n row col =
      Sum.elim (fun _ => 0)
        (Sum.elim (fun i => Sum.elim (fun _ => 0)
          (Sum.elim (fun _ => 0) (fun j => if i = (j : Fin (r n)) then 1 else 0)) col)
          (fun _ => 0)) row :=
  rfl

private theorem normalFormD_mulVec_H (b r : ℕ → ℕ) (n : ℕ)
    (v : (Fin (b (n + 1)) ⊕ Fin (r (n + 1)) ⊕ Fin (r n)) → F2) (i : Fin (b n)) :
    (normalFormD b r n *ᵥ v) (Sum.inl i) = 0 := by
  simp [Matrix.mulVec, dotProduct, normalFormD]

private theorem normalFormD_mulVec_B (b r : ℕ → ℕ) (n : ℕ)
    (v : (Fin (b (n + 1)) ⊕ Fin (r (n + 1)) ⊕ Fin (r n)) → F2) (i : Fin (r n)) :
    (normalFormD b r n *ᵥ v) (Sum.inr (Sum.inl i)) = v (Sum.inr (Sum.inr i)) := by
  simp [Matrix.mulVec, dotProduct, normalFormD, Fintype.sum_sum_type]

private theorem normalFormD_mulVec_E (b r : ℕ → ℕ) (n : ℕ)
    (v : (Fin (b (n + 1)) ⊕ Fin (r (n + 1)) ⊕ Fin (r n)) → F2) (i : Fin (shiftZero r n)) :
    (normalFormD b r n *ᵥ v) (Sum.inr (Sum.inr i)) = 0 := by
  simp [Matrix.mulVec, dotProduct, normalFormD]

set_option linter.longDeclaration false in
/-- Every finite based chain complex `C` over `F2` is chain-equivalent to the canonical normal-form
complex `normalForm C.betti (fun n => (C.d n).rank)`. -/
theorem exists_chainEquiv_normalForm (C : BasedComplex) :
    Nonempty (ChainEquiv C (normalForm C.betti (fun n => (C.d n).rank))) := by
  set b : ℕ → ℕ := C.betti
  set r : ℕ → ℕ := fun n => (C.d n).rank
  -- Step 1: for each degree `n`, choose complements `H n` of `boundaries n` in `cycles n` and
  -- `E n` of `cycles n` in `C.Cell n → F2`.
  have hsplit : ∀ n, ∃ (H E : Submodule F2 (C.Cell n → F2)),
      H ≤ C.cycles n ∧
      C.boundaries n ⊓ H = ⊥ ∧
      C.boundaries n ⊔ H = C.cycles n ∧
      IsCompl (C.cycles n) E := by
    intro n
    let Bsub : Submodule F2 (C.cycles n) := (C.boundaries n).comap (C.cycles n).subtype
    obtain ⟨Hsub, hBH⟩ := Bsub.exists_isCompl
    let H : Submodule F2 (C.Cell n → F2) := Hsub.map (C.cycles n).subtype
    obtain ⟨E, hZE⟩ := (C.cycles n).exists_isCompl
    have hHle : H ≤ C.cycles n := Submodule.map_subtype_le _ _
    have hinf : C.boundaries n ⊓ H = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxB, hxH⟩
      obtain ⟨⟨y, hyZ⟩, hyH, rfl⟩ := hxH
      have h0 : (⟨y, hyZ⟩ : C.cycles n) ∈ Bsub ⊓ Hsub := ⟨hxB, hyH⟩
      rw [hBH.inf_eq_bot, Submodule.mem_bot] at h0
      exact (Submodule.mem_bot F2).2 (congrArg Subtype.val h0)
    have hsup : C.boundaries n ⊔ H = C.cycles n := by
      refine le_antisymm (sup_le (C.boundaries_le_cycles n) hHle) fun x hx => ?_
      have hx' : (⟨x, hx⟩ : C.cycles n) ∈ Bsub ⊔ Hsub := by
        rw [hBH.sup_eq_top]; trivial
      obtain ⟨⟨u, huZ⟩, huB, ⟨v, hvZ⟩, hvH, huv⟩ := Submodule.mem_sup.1 hx'
      have hx_eq : x = u + v := (congrArg Subtype.val huv).symm
      rw [hx_eq]
      exact Submodule.add_mem_sup huB ⟨⟨v, hvZ⟩, hvH, rfl⟩
    exact ⟨H, E, hHle, hinf, hsup, hZE⟩
  choose H E hHle hBHinf hBHsup hZE using hsplit
  -- Step 2: compute `finrank (H n) = b n` and build adapted bases for `H n`, `B n`, and `E n`.
  have hfinH : ∀ n, Module.finrank F2 (H n) = b n := by
    intro n
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (C.boundaries n) (H n)
    rw [hBHsup n, hBHinf n, finrank_bot, add_zero, finrank_boundaries] at h1
    have h2 : b n + (C.d n).rank = Module.finrank F2 (C.cycles n) := C.betti_add_rank n
    omega
  let hBasis : ∀ n, Module.Basis (Fin (b n)) F2 (H n) :=
    fun n => (Module.finBasis F2 (H n)).reindex (finCongr (hfinH n))
  let bBasis : ∀ n, Module.Basis (Fin (r n)) F2 (C.boundaries n) :=
    fun n => (Module.finBasis F2 (C.boundaries n)).reindex (finCongr (C.finrank_boundaries n))
  -- Linear isomorphism `E (i + 1) ≃ₗ[F2] boundaries i` induced by `C.d i`.
  let dLin : ∀ i, E (i + 1) →ₗ[F2] C.boundaries i := fun i =>
    { toFun := fun x => ⟨C.d i *ᵥ (x : C.Cell (i + 1) → F2), (x : C.Cell (i + 1) → F2), rfl⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun a x => Subtype.ext (Matrix.mulVec_smul (C.d i) a _) }
  let dIso : ∀ i, E (i + 1) ≃ₗ[F2] C.boundaries i := fun i =>
    LinearEquiv.ofBijective (dLin i)
      ⟨fun x y hxy => by
        apply Subtype.ext
        have hker : x.val - y.val ∈ C.cycles (i + 1) := by
          change (C.d i) *ᵥ (x.val - y.val) = 0
          rw [Matrix.mulVec_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        have hmem : x.val - y.val ∈ C.cycles (i + 1) ⊓ E (i + 1) :=
          ⟨hker, (E (i + 1)).sub_mem x.property y.property⟩
        rw [(hZE (i + 1)).inf_eq_bot, Submodule.mem_bot] at hmem
        exact sub_eq_zero.1 hmem,
       fun ⟨y, x, hxy⟩ => by
        have hx : x ∈ C.cycles (i + 1) ⊔ E (i + 1) := by
          rw [(hZE (i + 1)).sup_eq_top]; trivial
        obtain ⟨z, hz, e, he, hze⟩ := Submodule.mem_sup.1 hx
        refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
        change C.d i *ᵥ e = y
        have hz0 : C.d i *ᵥ z = 0 := hz
        calc C.d i *ᵥ e
            = C.d i *ᵥ z + C.d i *ᵥ e := by rw [hz0, zero_add]
          _ = C.d i *ᵥ (z + e) := (Matrix.mulVec_add _ _ _).symm
          _ = C.d i *ᵥ x := by rw [hze]
          _ = y := hxy⟩
  let eVec : ∀ n, Fin (shiftZero r n) → (C.Cell n → F2)
    | 0 => Fin.elim0
    | i + 1 => fun j => ((dIso i).symm (bBasis i j) : C.Cell (i + 1) → F2)
  have heVec_mem : ∀ n (j : Fin (shiftZero r n)), eVec n j ∈ E n := by
    intro n
    cases n with
    | zero => intro j; exact Fin.elim0 j
    | succ i => intro j; exact ((dIso i).symm (bBasis i j)).property
  have hd_eVec : ∀ i (j : Fin (r i)),
      C.d i *ᵥ eVec (i + 1) j = (bBasis i j : C.Cell i → F2) := by
    intro i j
    exact congrArg Subtype.val ((dIso i).apply_symm_apply (bBasis i j))
  -- Step 3: assemble the degreewise linear map `ψ n` from normal-form coordinates to chains.
  let ψ : ∀ n, ((Fin (b n) ⊕ Fin (r n) ⊕ Fin (shiftZero r n)) → F2) →ₗ[F2] (C.Cell n → F2) :=
    fun n =>
    { toFun := fun v =>
        (∑ j : Fin (b n), v (Sum.inl j) • (hBasis n j : C.Cell n → F2)) +
        (∑ j : Fin (r n), v (Sum.inr (Sum.inl j)) • (bBasis n j : C.Cell n → F2)) +
        (∑ j : Fin (shiftZero r n), v (Sum.inr (Sum.inr j)) • eVec n j)
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum,
          mul_smul] }
  -- Step 4: each `ψ n` is bijective (injective between spaces of equal dimension).
  have hψ_inj : ∀ n, Function.Injective (ψ n) := by
    intro n
    rw [injective_iff_map_eq_zero]
    intro v hv
    set uH := ∑ j : Fin (b n), v (Sum.inl j) • (hBasis n j : C.Cell n → F2)
    set uB := ∑ j : Fin (r n), v (Sum.inr (Sum.inl j)) • (bBasis n j : C.Cell n → F2)
    set uE := ∑ j : Fin (shiftZero r n), v (Sum.inr (Sum.inr j)) • eVec n j
    have huH : uH ∈ H n :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hBasis n j).property
    have huB : uB ∈ C.boundaries n :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bBasis n j).property
    have huE : uE ∈ E n := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (heVec_mem n j)
    have hsum0 : uH + uB + uE = 0 := hv
    have huHB_Z : uH + uB ∈ C.cycles n :=
      (C.cycles n).add_mem (hHle n huH) (C.boundaries_le_cycles n huB)
    have huE0 : uE = 0 := by
      have hmem : uE ∈ C.cycles n ⊓ E n :=
        ⟨by rw [show uE = -(uH + uB) by exact eq_neg_of_add_eq_zero_right hsum0]
            exact (C.cycles n).neg_mem huHB_Z, huE⟩
      rwa [(hZE n).inf_eq_bot, Submodule.mem_bot] at hmem
    have huHB0 : uH + uB = 0 := by rwa [huE0, add_zero] at hsum0
    have huB0 : uB = 0 := by
      have hmem : uB ∈ C.boundaries n ⊓ H n :=
        ⟨huB, by rw [show uB = -uH by exact eq_neg_of_add_eq_zero_right huHB0]
                 exact (H n).neg_mem huH⟩
      rwa [hBHinf n, Submodule.mem_bot] at hmem
    have huH0 : uH = 0 := by rwa [huB0, add_zero] at huHB0
    have hvH : ∀ j : Fin (b n), v (Sum.inl j) = 0 := by
      have hsub : ∑ j : Fin (b n), v (Sum.inl j) • hBasis n j = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero]
        exact huH0
      exact fun j => Fintype.linearIndependent_iff.1 (hBasis n).linearIndependent _ hsub j
    have hvB : ∀ j : Fin (r n), v (Sum.inr (Sum.inl j)) = 0 := by
      have hsub : ∑ j : Fin (r n), v (Sum.inr (Sum.inl j)) • bBasis n j = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, Submodule.coe_zero]
        exact huB0
      exact fun j => Fintype.linearIndependent_iff.1 (bBasis n).linearIndependent _ hsub j
    have hvE : ∀ j : Fin (shiftZero r n), v (Sum.inr (Sum.inr j)) = 0 := by
      cases n with
      | zero => intro j; exact Fin.elim0 j
      | succ i =>
        have hsub : ∑ j : Fin (r i), v (Sum.inr (Sum.inr j)) • bBasis i j = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum, Submodule.coe_zero]
          have hlin : C.d i *ᵥ uE =
              ∑ j : Fin (r i), v (Sum.inr (Sum.inr j)) • (bBasis i j : C.Cell i → F2) := by
            rw [Matrix.mulVec_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, hd_eVec i j]
          rw [huE0, Matrix.mulVec_zero] at hlin
          exact hlin.symm
        exact fun j => Fintype.linearIndependent_iff.1 (bBasis i).linearIndependent _ hsub j
    funext c
    rcases c with j | j | j
    · exact hvH j
    · exact hvB j
    · exact hvE j
  have hfin_eq : ∀ n, Module.finrank F2 ((Fin (b n) ⊕ Fin (r n) ⊕ Fin (shiftZero r n)) → F2) =
      Module.finrank F2 (C.Cell n → F2) := by
    intro n
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    cases n with
    | zero =>
      have h : b 0 + r 0 = Fintype.card (C.Cell 0) := C.betti_zero_add_rank
      simp only [shiftZero]
      omega
    | succ i =>
      have h : b (i + 1) + r i + r (i + 1) = Fintype.card (C.Cell (i + 1)) :=
        C.betti_succ_add_ranks i
      simp only [shiftZero]
      omega
  let ψEquiv : ∀ n, ((Fin (b n) ⊕ Fin (r n) ⊕ Fin (shiftZero r n)) → F2) ≃ₗ[F2]
      (C.Cell n → F2) := fun n =>
    LinearEquiv.ofBijective (ψ n)
      ⟨hψ_inj n, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_eq n)).1
        (hψ_inj n)⟩
  -- Step 5: `ψ` intertwines the normal-form boundary `normalFormD b r n` with `C.d n`.
  have hψ_comm : ∀ n (v : (Fin (b (n + 1)) ⊕ Fin (r (n + 1)) ⊕ Fin (r n)) → F2),
      C.d n *ᵥ ψ (n + 1) v = ψ n (normalFormD b r n *ᵥ v) := by
    intro n v
    have h1 : C.d n *ᵥ (∑ j : Fin (b (n + 1)),
        v (Sum.inl j) • (hBasis (n + 1) j : C.Cell (n + 1) → F2)) = 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : C.d n *ᵥ (hBasis (n + 1) j : C.Cell (n + 1) → F2) = 0 :=
        hHle (n + 1) (hBasis (n + 1) j).property
      rw [Matrix.mulVec_smul, hz, smul_zero]
    have h2 : C.d n *ᵥ (∑ j : Fin (r (n + 1)),
        v (Sum.inr (Sum.inl j)) • (bBasis (n + 1) j : C.Cell (n + 1) → F2)) = 0 := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz : C.d n *ᵥ (bBasis (n + 1) j : C.Cell (n + 1) → F2) = 0 :=
        C.boundaries_le_cycles (n + 1) (bBasis (n + 1) j).property
      rw [Matrix.mulVec_smul, hz, smul_zero]
    have h3 : C.d n *ᵥ (∑ j : Fin (r n), v (Sum.inr (Sum.inr j)) • eVec (n + 1) j) =
        ∑ j : Fin (r n), v (Sum.inr (Sum.inr j)) • (bBasis n j : C.Cell n → F2) := by
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mulVec_smul, hd_eVec n j]
    change C.d n *ᵥ ((∑ j : Fin (b (n + 1)),
        v (Sum.inl j) • (hBasis (n + 1) j : C.Cell (n + 1) → F2)) +
      (∑ j : Fin (r (n + 1)),
        v (Sum.inr (Sum.inl j)) • (bBasis (n + 1) j : C.Cell (n + 1) → F2)) +
      (∑ j : Fin (r n), v (Sum.inr (Sum.inr j)) • eVec (n + 1) j)) =
      (∑ j : Fin (b n), (normalFormD b r n *ᵥ v) (Sum.inl j) • (hBasis n j : C.Cell n → F2)) +
      (∑ j : Fin (r n),
        (normalFormD b r n *ᵥ v) (Sum.inr (Sum.inl j)) • (bBasis n j : C.Cell n → F2)) +
      (∑ j : Fin (shiftZero r n), (normalFormD b r n *ᵥ v) (Sum.inr (Sum.inr j)) • eVec n j)
    rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, h3]
    simp only [normalFormD_mulVec_H, normalFormD_mulVec_B, normalFormD_mulVec_E, zero_smul,
      Finset.sum_const_zero, zero_add, add_zero]
  -- Step 6: convert `ψEquiv` to matrices and invert to obtain `ChainEquiv C N`.
  let eNC : ChainEquiv (normalForm b r) C :=
    { toMat := fun n => LinearMap.toMatrix' (ψEquiv n).toLinearMap
      invMat := fun n => LinearMap.toMatrix' (ψEquiv n).symm.toLinearMap
      left_inv := fun n => by
        have h : (ψEquiv n).symm.toLinearMap.comp (ψEquiv n).toLinearMap = LinearMap.id :=
          LinearMap.ext fun x => (ψEquiv n).symm_apply_apply x
        exact (LinearMap.toMatrix'_comp _ _).symm.trans
          ((congrArg LinearMap.toMatrix' h).trans LinearMap.toMatrix'_id)
      right_inv := fun n => by
        have h : (ψEquiv n).toLinearMap.comp (ψEquiv n).symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x => (ψEquiv n).apply_symm_apply x
        exact (LinearMap.toMatrix'_comp _ _).symm.trans
          ((congrArg LinearMap.toMatrix' h).trans LinearMap.toMatrix'_id)
      comm := fun n => by
        apply Matrix.mulVecLin_injective
        refine LinearMap.ext fun v => ?_
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
        exact (hψ_comm n v).symm }
  exact ⟨eNC.symm⟩

/-! ### Exact rank of `(normalForm b₁ r₁ ⊗ normalForm b₂ r₂).d k` and the Künneth formula -/

/-- The tensor product of two normal-form complexes. -/
private abbrev nfT (b₁ r₁ b₂ r₂ : ℕ → ℕ) : BasedComplex :=
  (normalForm b₁ r₁).tensor (normalForm b₂ r₂)

/-- A cell of a normal-form complex is closed if it is not an `E`-cell, i.e. its boundary is `0`. -/
private def NFClosed {b r : ℕ → ℕ} {n : ℕ} (x : (normalForm b r).Cell n) : Prop :=
  ∀ j, x ≠ Sum.inr (Sum.inr j)

private theorem normalForm_d_closed (b r : ℕ → ℕ) (n : ℕ) (x : (normalForm b r).Cell n)
    {y : (normalForm b r).Cell (n + 1)} (hy : NFClosed y) : (normalForm b r).d n x y = 0 := by
  rcases y with j | j | j
  · rcases x with _ | _ | _ <;> rfl
  · rcases x with _ | _ | _ <;> rfl
  · exact absurd rfl (hy j)

private theorem normalForm_d_E (b r : ℕ → ℕ) (n : ℕ) (x : (normalForm b r).Cell n)
    (i : Fin (r n)) :
    (normalForm b r).d n x (Sum.inr (Sum.inr i)) = if x = Sum.inr (Sum.inl i) then 1 else 0 := by
  change normalFormD b r n x (Sum.inr (Sum.inr i)) = _
  rcases x with x | x | x <;> simp [normalFormD]

/-- The column of `E i ⊗ y` in `(nfT b₁ r₁ b₂ r₂).d k`, restricted to rows of the same bidegree. -/
private theorem nfT_d_succL (b₁ r₁ b₂ r₂ : ℕ → ℕ) {k a b : ℕ} (hab : (a, b) ∈ antidiagonal k)
    (hab' : (a + 1, b) ∈ antidiagonal (k + 1)) (i : Fin (r₁ a)) (y : (normalForm b₂ r₂).Cell b)
    (x₀ : (normalForm b₁ r₁).Cell a) (y₀ : (normalForm b₂ r₂).Cell b) :
    (nfT b₁ r₁ b₂ r₂).d k ⟨⟨(a, b), hab⟩, (x₀, y₀)⟩
        ⟨⟨(a + 1, b), hab'⟩, (Sum.inr (Sum.inr i), y)⟩ =
      if x₀ = Sum.inr (Sum.inl i) ∧ y₀ = y then 1 else 0 := by
  change tensorBlock (normalForm b₁ r₁) (normalForm b₂ r₂) a b (a + 1) b (x₀, y₀)
    (Sum.inr (Sum.inr i), y) = _
  rw [tensorBlock_succ_left, Matrix.kroneckerMap_apply, normalForm_d_E, Matrix.one_apply]
  by_cases hx : x₀ = Sum.inr (Sum.inl i) <;> by_cases hy : y₀ = y <;> simp [hx, hy]

/-- The column of `x ⊗ E j` in `(nfT b₁ r₁ b₂ r₂).d k`, restricted to rows of the same
bidegree. -/
private theorem nfT_d_succR (b₁ r₁ b₂ r₂ : ℕ → ℕ) {k a b : ℕ} (hab : (a, b) ∈ antidiagonal k)
    (hab' : (a, b + 1) ∈ antidiagonal (k + 1)) (x : (normalForm b₁ r₁).Cell a) (j : Fin (r₂ b))
    (x₀ : (normalForm b₁ r₁).Cell a) (y₀ : (normalForm b₂ r₂).Cell b) :
    (nfT b₁ r₁ b₂ r₂).d k ⟨⟨(a, b), hab⟩, (x₀, y₀)⟩
        ⟨⟨(a, b + 1), hab'⟩, (x, Sum.inr (Sum.inr j))⟩ =
      if x₀ = x ∧ y₀ = Sum.inr (Sum.inl j) then 1 else 0 := by
  change tensorBlock (normalForm b₁ r₁) (normalForm b₂ r₂) a b a (b + 1) (x₀, y₀)
    (x, Sum.inr (Sum.inr j)) = _
  rw [tensorBlock_succ_right, Matrix.kroneckerMap_apply, normalForm_d_E, Matrix.one_apply]
  by_cases hx : x₀ = x <;> by_cases hy : y₀ = Sum.inr (Sum.inl j) <;> simp [hx, hy]

/-- Off the pivot row `B i ⊗ y`, the column of `E i ⊗ y` vanishes on every row whose first factor
is closed (and everywhere if `y` is closed). -/
private theorem nfT_d_succL_other (b₁ r₁ b₂ r₂ : ℕ → ℕ) {k a b : ℕ}
    (hab : (a, b) ∈ antidiagonal k) (hab' : (a + 1, b) ∈ antidiagonal (k + 1))
    (i : Fin (r₁ a)) (y : (normalForm b₂ r₂).Cell b) (r : (nfT b₁ r₁ b₂ r₂).Cell k)
    (hr : r ≠ ⟨⟨(a, b), hab⟩, (Sum.inr (Sum.inl i), y)⟩) (h : NFClosed y ∨ NFClosed r.2.1) :
    (nfT b₁ r₁ b₂ r₂).d k r ⟨⟨(a + 1, b), hab'⟩, (Sum.inr (Sum.inr i), y)⟩ = 0 := by
  rcases r with ⟨⟨⟨a₀, b₀⟩, h₀⟩, ⟨x₀, y₀⟩⟩
  by_cases h1 : a₀ = a ∧ b₀ = b
  · obtain ⟨ha, hb⟩ := h1
    subst a b
    refine (nfT_d_succL b₁ r₁ b₂ r₂ h₀ hab' i y x₀ y₀).trans (ite_eq_right ?_)
    rintro ⟨rfl, rfl⟩
    exact hr rfl
  · change tensorBlock (normalForm b₁ r₁) (normalForm b₂ r₂) a₀ b₀ (a + 1) b (x₀, y₀)
      (Sum.inr (Sum.inr i), y) = 0
    by_cases h2 : a + 1 = a₀ ∧ b = b₀ + 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [tensorBlock_succ_right, Matrix.kroneckerMap_apply]
      rcases h with hy | hx
      · rw [normalForm_d_closed _ _ _ _ hy, mul_zero]
      · exact mul_eq_zero_of_left (Matrix.one_apply_ne (hx i)) _
    · rw [tensorBlock_eq_zero _ _ (fun h' => h1 ⟨by omega, h'.2.symm⟩) h2, Matrix.zero_apply]

/-- Off the pivot row `x ⊗ B j`, the column of `x ⊗ E j` vanishes when `x` is closed. -/
private theorem nfT_d_succR_other (b₁ r₁ b₂ r₂ : ℕ → ℕ) {k a b : ℕ}
    (hab : (a, b) ∈ antidiagonal k) (hab' : (a, b + 1) ∈ antidiagonal (k + 1))
    (x : (normalForm b₁ r₁).Cell a) (hx : NFClosed x) (j : Fin (r₂ b))
    (r : (nfT b₁ r₁ b₂ r₂).Cell k) (hr : r ≠ ⟨⟨(a, b), hab⟩, (x, Sum.inr (Sum.inl j))⟩) :
    (nfT b₁ r₁ b₂ r₂).d k r ⟨⟨(a, b + 1), hab'⟩, (x, Sum.inr (Sum.inr j))⟩ = 0 := by
  rcases r with ⟨⟨⟨a₀, b₀⟩, h₀⟩, ⟨x₀, y₀⟩⟩
  by_cases h1 : a₀ = a ∧ b₀ = b
  · obtain ⟨ha, hb⟩ := h1
    subst a b
    refine (nfT_d_succR b₁ r₁ b₂ r₂ h₀ hab' x j x₀ y₀).trans (ite_eq_right ?_)
    rintro ⟨rfl, rfl⟩
    exact hr rfl
  · change tensorBlock (normalForm b₁ r₁) (normalForm b₂ r₂) a₀ b₀ a (b + 1) (x₀, y₀)
      (x, Sum.inr (Sum.inr j)) = 0
    by_cases h2 : a = a₀ + 1 ∧ b + 1 = b₀
    · obtain ⟨rfl, rfl⟩ := h2
      rw [tensorBlock_succ_left, Matrix.kroneckerMap_apply, normalForm_d_closed _ _ _ _ hx,
        zero_mul]
    · rw [tensorBlock_eq_zero _ _ h2 (fun h' => h1 ⟨h'.1.symm, by omega⟩), Matrix.zero_apply]

/-- The boundary of `x ⊗ y` with both factors closed vanishes. -/
private theorem nfT_d_closed (b₁ r₁ b₂ r₂ : ℕ → ℕ) {k a b : ℕ}
    (hab : (a, b) ∈ antidiagonal (k + 1)) (x : (normalForm b₁ r₁).Cell a) (hx : NFClosed x)
    (y : (normalForm b₂ r₂).Cell b) (hy : NFClosed y) (r : (nfT b₁ r₁ b₂ r₂).Cell k) :
    (nfT b₁ r₁ b₂ r₂).d k r ⟨⟨(a, b), hab⟩, (x, y)⟩ = 0 := by
  rcases r with ⟨⟨⟨a₀, b₀⟩, h₀⟩, ⟨x₀, y₀⟩⟩
  change tensorBlock (normalForm b₁ r₁) (normalForm b₂ r₂) a₀ b₀ a b (x₀, y₀) (x, y) = 0
  by_cases h1 : a = a₀ + 1 ∧ b = b₀
  · obtain ⟨rfl, rfl⟩ := h1
    rw [tensorBlock_succ_left, Matrix.kroneckerMap_apply, normalForm_d_closed _ _ _ _ hx, zero_mul]
  · by_cases h2 : a = a₀ ∧ b = b₀ + 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [tensorBlock_succ_right, Matrix.kroneckerMap_apply, normalForm_d_closed _ _ _ _ hy,
        mul_zero]
    · rw [tensorBlock_eq_zero _ _ h1 h2, Matrix.zero_apply]

/-- Index set of the pivots of `(nfT b₁ r₁ b₂ r₂).d k`: pairs `(B i, y)` (pivot column
`E i ⊗ y`) and pairs `(H i, B j)` (pivot column `H i ⊗ E j`). -/
private abbrev PivotIdx (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ) : Type :=
  Σ p : Antidiag k,
    (Fin (r₁ p.val.1) × (normalForm b₂ r₂).Cell p.val.2) ⊕ (Fin (b₁ p.val.1) × Fin (r₂ p.val.2))

private def pivotRow (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ) :
    PivotIdx b₁ r₁ b₂ r₂ k → (nfT b₁ r₁ b₂ r₂).Cell k
  | ⟨p, Sum.inl (i, y)⟩ => ⟨p, (Sum.inr (Sum.inl i), y)⟩
  | ⟨p, Sum.inr (i, j)⟩ => ⟨p, (Sum.inl i, Sum.inr (Sum.inl j))⟩

private def pivotCol (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ) :
    PivotIdx b₁ r₁ b₂ r₂ k → (nfT b₁ r₁ b₂ r₂).Cell (k + 1)
  | ⟨⟨(a, b), h⟩, Sum.inl (i, y)⟩ =>
    ⟨⟨(a + 1, b), by rw [Finset.mem_antidiagonal] at h ⊢; omega⟩, (Sum.inr (Sum.inr i), y)⟩
  | ⟨⟨(a, b), h⟩, Sum.inr (i, j)⟩ =>
    ⟨⟨(a, b + 1), by rw [Finset.mem_antidiagonal] at h ⊢; omega⟩, (Sum.inl i, Sum.inr (Sum.inr j))⟩

private theorem pivotRow_injective (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ) :
    Function.Injective (pivotRow b₁ r₁ b₂ r₂ k) := by
  intro s t h
  rcases s with ⟨p, ⟨i, y⟩ | ⟨i, j⟩⟩ <;> rcases t with ⟨q, ⟨i', y'⟩ | ⟨i', j'⟩⟩ <;>
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
    simp_all only [heq_eq_eq, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
      false_and]

private theorem pivotRow_closed (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ) (s : PivotIdx b₁ r₁ b₂ r₂ k) :
    NFClosed (pivotRow b₁ r₁ b₂ r₂ k s).2.1 := by
  rcases s with ⟨p, ⟨i, y⟩ | ⟨i, j⟩⟩ <;> intro j' h <;> cases h

private theorem d_pivotRow_pivotCol (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ)
    (s t : PivotIdx b₁ r₁ b₂ r₂ k) :
    (nfT b₁ r₁ b₂ r₂).d k (pivotRow b₁ r₁ b₂ r₂ k s) (pivotCol b₁ r₁ b₂ r₂ k t) =
      if s = t then 1 else 0 := by
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl]
    rcases s with ⟨⟨⟨a, b⟩, h⟩, ⟨i, y⟩ | ⟨i, j⟩⟩
    · exact (nfT_d_succL b₁ r₁ b₂ r₂ h _ i y _ y).trans (ite_eq_left ⟨rfl, rfl⟩)
    · exact (nfT_d_succR b₁ r₁ b₂ r₂ h _ (Sum.inl i) j _ _).trans (ite_eq_left ⟨rfl, rfl⟩)
  · rw [ite_eq_right hst]
    have hrow : pivotRow b₁ r₁ b₂ r₂ k s ≠ pivotRow b₁ r₁ b₂ r₂ k t := fun e =>
      hst (pivotRow_injective b₁ r₁ b₂ r₂ k e)
    rcases t with ⟨⟨⟨a, b⟩, h⟩, ⟨i, y⟩ | ⟨i, j⟩⟩
    · exact nfT_d_succL_other b₁ r₁ b₂ r₂ h _ i y _ hrow
        (Or.inr (pivotRow_closed b₁ r₁ b₂ r₂ k s))
    · exact nfT_d_succR_other b₁ r₁ b₂ r₂ h _ (Sum.inl i) (by intro _ h; cases h) j _ hrow

private theorem col_nfT_zero_or_pivot (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ)
    (c : (nfT b₁ r₁ b₂ r₂).Cell (k + 1)) :
    ((nfT b₁ r₁ b₂ r₂).d k).col c = 0 ∨
      ∃ s : PivotIdx b₁ r₁ b₂ r₂ k,
        ((nfT b₁ r₁ b₂ r₂).d k).col c = ((nfT b₁ r₁ b₂ r₂).d k).col (pivotCol b₁ r₁ b₂ r₂ k s) := by
  rcases c with ⟨⟨⟨a', b'⟩, h'⟩, ⟨x', y'⟩⟩
  rcases x' with i | i | i
  · rcases y' with j | j | j
    · exact Or.inl (funext fun r => nfT_d_closed _ _ _ _ h' _ (by intro _ h; cases h) _
        (by intro _ h; cases h) r)
    · exact Or.inl (funext fun r => nfT_d_closed _ _ _ _ h' _ (by intro _ h; cases h) _
        (by intro _ h; cases h) r)
    · cases b' with
      | zero => exact Fin.elim0 j
      | succ b =>
        exact Or.inr ⟨⟨⟨(a', b), by rw [Finset.mem_antidiagonal] at h' ⊢; omega⟩,
          Sum.inr (i, j)⟩, rfl⟩
  · rcases y' with j | j | j
    · exact Or.inl (funext fun r => nfT_d_closed _ _ _ _ h' _ (by intro _ h; cases h) _
        (by intro _ h; cases h) r)
    · exact Or.inl (funext fun r => nfT_d_closed _ _ _ _ h' _ (by intro _ h; cases h) _
        (by intro _ h; cases h) r)
    · cases b' with
      | zero => exact Fin.elim0 j
      | succ b =>
        have hp : (a', b) ∈ antidiagonal k := by
          rw [Finset.mem_antidiagonal] at h' ⊢; omega
        refine Or.inr ⟨⟨⟨(a', b), hp⟩, Sum.inl (i, Sum.inr (Sum.inl j))⟩, funext fun r => ?_⟩
        by_cases hr : r = ⟨⟨(a', b), hp⟩, (Sum.inr (Sum.inl i), Sum.inr (Sum.inl j))⟩
        · subst hr
          exact ((nfT_d_succR b₁ r₁ b₂ r₂ hp h' _ j _ _).trans (ite_eq_left ⟨rfl, rfl⟩)).trans
            ((nfT_d_succL b₁ r₁ b₂ r₂ hp _ i _ _ _).trans (ite_eq_left ⟨rfl, rfl⟩)).symm
        · exact (nfT_d_succR_other b₁ r₁ b₂ r₂ hp h' _ (by intro _ h; cases h) j r hr).trans
            (nfT_d_succL_other b₁ r₁ b₂ r₂ hp _ i _ r hr
              (Or.inl (by intro _ h; cases h))).symm
  · cases a' with
    | zero => exact Fin.elim0 i
    | succ a =>
      exact Or.inr ⟨⟨⟨(a, b'), by rw [Finset.mem_antidiagonal] at h' ⊢; omega⟩,
        Sum.inl (i, y')⟩, rfl⟩

private theorem rank_d_nfT (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ) :
    ((nfT b₁ r₁ b₂ r₂).d k).rank = Fintype.card (PivotIdx b₁ r₁ b₂ r₂ k) := by
  set D := (nfT b₁ r₁ b₂ r₂).d k
  refine le_antisymm ?_ ?_
  · have hle : LinearMap.range D.mulVecLin ≤
        Submodule.span F2 (Set.range fun s : PivotIdx b₁ r₁ b₂ r₂ k =>
          D.col (pivotCol b₁ r₁ b₂ r₂ k s)) := by
      rintro _ ⟨v, rfl⟩
      have hv : D.mulVecLin v = ∑ c, v c • D.col c := by
        ext row
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
      rw [hv]
      refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
      rcases col_nfT_zero_or_pivot b₁ r₁ b₂ r₂ k c with h0 | ⟨s, hs⟩
      · rw [h0]; exact Submodule.zero_mem _
      · rw [hs]; exact Submodule.subset_span ⟨s, rfl⟩
    rw [← Matrix.finrank_range_mulVecLin]
    exact (Submodule.finrank_mono hle).trans (finrank_range_le_card _)
  · have hsub : D.submatrix (pivotRow b₁ r₁ b₂ r₂ k) (pivotCol b₁ r₁ b₂ r₂ k) = 1 := by
      ext s t
      rw [Matrix.submatrix_apply, Matrix.one_apply]
      exact d_pivotRow_pivotCol b₁ r₁ b₂ r₂ k s t
    rw [← Matrix.rank_one (R := F2) (n := PivotIdx b₁ r₁ b₂ r₂ k), ← hsub]
    exact Matrix.rank_submatrix_le D _ _

/-- `antiSum f g m = ∑_{a + b = m} f a * g b`. -/
private def antiSum (f g : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ p ∈ antidiagonal m, f p.1 * g p.2

private theorem antiSum_shiftZero_left (f g : ℕ → ℕ) (k : ℕ) :
    antiSum (shiftZero f) g (k + 1) = antiSum f g k := by
  rw [antiSum, antiSum, Finset.Nat.sum_antidiagonal_succ]
  simp [shiftZero]

private theorem antiSum_shiftZero_right (f g : ℕ → ℕ) (k : ℕ) :
    antiSum f (shiftZero g) (k + 1) = antiSum f g k := by
  rw [antiSum, antiSum, Finset.Nat.sum_antidiagonal_succ']
  simp [shiftZero]

private theorem antiSum_shiftZero_left_zero (f g : ℕ → ℕ) : antiSum (shiftZero f) g 0 = 0 := by
  simp [antiSum, shiftZero]

private theorem antiSum_shiftZero_right_zero (f g : ℕ → ℕ) : antiSum f (shiftZero g) 0 = 0 := by
  simp [antiSum, shiftZero]

private theorem card_pivotIdx (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ) :
    Fintype.card (PivotIdx b₁ r₁ b₂ r₂ k) =
      antiSum r₁ b₂ k + antiSum r₁ r₂ k + antiSum r₁ (shiftZero r₂) k + antiSum b₁ r₂ k := by
  have h : Fintype.card (PivotIdx b₁ r₁ b₂ r₂ k) = ∑ p ∈ antidiagonal k,
      (r₁ p.1 * (b₂ p.2 + (r₂ p.2 + shiftZero r₂ p.2)) + b₁ p.1 * r₂ p.2) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Finset.sum_coe_sort (antidiagonal k)
      (fun p => r₁ p.1 * (b₂ p.2 + (r₂ p.2 + shiftZero r₂ p.2)) + b₁ p.1 * r₂ p.2)
  rw [h]
  simp only [antiSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem card_cell_nfT (b₁ r₁ b₂ r₂ : ℕ → ℕ) (m : ℕ) :
    Fintype.card ((nfT b₁ r₁ b₂ r₂).Cell m) =
      antiSum b₁ b₂ m + antiSum b₁ r₂ m + antiSum b₁ (shiftZero r₂) m +
      antiSum r₁ b₂ m + antiSum r₁ r₂ m + antiSum r₁ (shiftZero r₂) m +
      antiSum (shiftZero r₁) b₂ m + antiSum (shiftZero r₁) r₂ m +
      antiSum (shiftZero r₁) (shiftZero r₂) m := by
  rw [card_cell_tensor]
  simp only [Fintype.card_sum, Fintype.card_fin, antiSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem betti_nfT (b₁ r₁ b₂ r₂ : ℕ → ℕ) (k : ℕ) :
    (nfT b₁ r₁ b₂ r₂).betti k = ∑ p ∈ antidiagonal k, b₁ p.1 * b₂ p.2 := by
  change _ = antiSum b₁ b₂ k
  cases k with
  | zero =>
    have h0 := (nfT b₁ r₁ b₂ r₂).betti_zero_add_rank
    rw [rank_d_nfT, card_pivotIdx, card_cell_nfT] at h0
    simp only [antiSum_shiftZero_left_zero, antiSum_shiftZero_right_zero] at h0
    omega
  | succ i =>
    have hi := (nfT b₁ r₁ b₂ r₂).betti_succ_add_ranks i
    rw [rank_d_nfT, rank_d_nfT, card_pivotIdx, card_pivotIdx, card_cell_nfT,
      antiSum_shiftZero_left r₁ (shiftZero r₂)] at hi
    simp only [antiSum_shiftZero_left, antiSum_shiftZero_right] at hi
    omega

/-- **Explicit Künneth formula over `F2`**: for any two finite based chain complexes `C₁` and `C₂`,
the `k`-th Betti number of the homological tensor product `C₁ ⊗ C₂` is
`∑ p ∈ Finset.antidiagonal k, C₁.betti p.1 * C₂.betti p.2`. -/
theorem betti_tensor_eq (C₁ C₂ : BasedComplex) (k : ℕ) :
    (C₁.tensor C₂).betti k =
      ∑ p ∈ Finset.antidiagonal k, C₁.betti p.1 * C₂.betti p.2 := by
  obtain ⟨e₁⟩ := C₁.exists_chainEquiv_normalForm
  obtain ⟨e₂⟩ := C₂.exists_chainEquiv_normalForm
  rw [(e₁.tensor e₂).betti_eq k]
  exact betti_nfT C₁.betti (fun n => (C₁.d n).rank) C₂.betti (fun n => (C₂.d n).rank) k

end BasedComplex

/-! ### Metachecks and single-shot error correction -/

section SingleShot

variable {ι ρ μ : Type*} [Fintype ι] [Fintype ρ]

/-- `M` is a metacheck matrix for the check matrix `H`: every row of `M` is a linear relation among
the rows of `H`, i.e. `M * H = 0` (Campbell 2019, Section 3). -/
def IsMetacheck (M : Matrix μ ρ F2) (H : Matrix ρ ι F2) : Prop :=
  M * H = 0

/-- `M` is an exact metacheck matrix for `H`: `M * H = 0` and, conversely, every vector satisfying
all metachecks is a syndrome of `H` (`ker M = im H`, homological exactness). -/
def IsExactMetacheck (M : Matrix μ ρ F2) (H : Matrix ρ ι F2) : Prop :=
  IsMetacheck M H ∧ ∀ s : ρ → F2, M *ᵥ s = 0 → ∃ e : ι → F2, H *ᵥ e = s

/-- Exactness of the metachecks `M` for `H` below weight `w`: every vector of weight less than `w`
satisfying all metachecks is a syndrome of `H`. This is the form in which exactness is used: it
holds, for instance, whenever the metacode `ker M / im H` has minimum weight at least `w`. -/
def IsExactBelow (M : Matrix μ ρ F2) (H : Matrix ρ ι F2) (w : ℕ) : Prop :=
  ∀ s : ρ → F2, M *ᵥ s = 0 → hammingNorm s < w → ∃ e : ι → F2, H *ᵥ e = s

/-- Campbell's `(t, f)`-soundness of a check matrix `H` (Campbell 2019, Definition 2): every error
whose syndrome has weight less than `t` has the same syndrome as an error of weight at most `f`
of the syndrome weight. -/
def IsSound (H : Matrix ρ ι F2) (t : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ e : ι → F2, hammingNorm (H *ᵥ e) < t →
    ∃ e' : ι → F2, H *ᵥ e' = H *ᵥ e ∧ hammingNorm e' ≤ f (hammingNorm (H *ᵥ e))

/-- Every syndrome of `H` satisfies every metacheck of `H`. -/
theorem IsMetacheck.mulVec_mulVec {M : Matrix μ ρ F2} {H : Matrix ρ ι F2} (hM : IsMetacheck M H)
    (e : ι → F2) : M *ᵥ (H *ᵥ e) = 0 := by
  rw [Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec]

/-- An exact metacheck is exact below every weight. -/
theorem IsExactMetacheck.isExactBelow {M : Matrix μ ρ F2} {H : Matrix ρ ι F2}
    (hM : IsExactMetacheck M H) (w : ℕ) : IsExactBelow M H w :=
  fun s hs _ => hM.2 s hs

/-- Stage 1 of single-shot decoding: repair the measured syndrome `s` by adding a minimum-weight
vector with the observed metasyndrome `M *ᵥ s`, producing a vector satisfying all metachecks. -/
noncomputable def singleShotRepair (M : Matrix μ ρ F2) (s : ρ → F2) : ρ → F2 :=
  s + LinearCode.minWeightDecoder M (M *ᵥ s)

/-- Two-stage single-shot decoding: repair the measured syndrome with the metachecks `M`, then
decode the repaired syndrome with the minimum-weight decoder of `H`. -/
noncomputable def singleShotDecode (H : Matrix ρ ι F2) (M : Matrix μ ρ F2) (s : ρ → F2) :
    ι → F2 :=
  LinearCode.minWeightDecoder H (singleShotRepair M s)

/-- The repaired syndrome satisfies every metacheck. -/
theorem mulVec_singleShotRepair (M : Matrix μ ρ F2) (s : ρ → F2) :
    M *ᵥ singleShotRepair M s = 0 := by
  rw [singleShotRepair, Matrix.mulVec_add, LinearCode.mulVec_minWeightDecoder ⟨s, rfl⟩,
    F2.vec_add_self]

/-- The syndrome repair is no heavier than the syndrome measurement error `u`. -/
theorem hammingNorm_singleShotRepair_le {M : Matrix μ ρ F2} {H : Matrix ρ ι F2}
    (hM : IsMetacheck M H) (e : ι → F2) (u : ρ → F2) :
    hammingNorm (LinearCode.minWeightDecoder M (M *ᵥ (H *ᵥ e + u))) ≤ hammingNorm u := by
  refine LinearCode.hammingNorm_minWeightDecoder_le ?_
  rw [Matrix.mulVec_add, hM.mulVec_mulVec, zero_add]

/-- **Syndrome of the single-shot residual.** If the syndrome measurement error `u` is light enough
for the metachecks to be exact (`2 * |u| < w`), the residual error `e + ê` left by single-shot
decoding has a syndrome of weight at most `2 * |u|`, whatever the data error `e`. -/
theorem singleShot_residual_syndrome {M : Matrix μ ρ F2} {H : Matrix ρ ι F2} {w : ℕ}
    (hM : IsMetacheck M H) (hex : IsExactBelow M H w) (e : ι → F2) (u : ρ → F2)
    (huw : 2 * hammingNorm u < w) :
    H *ᵥ singleShotDecode H M (H *ᵥ e + u) = singleShotRepair M (H *ᵥ e + u) ∧
      hammingNorm (H *ᵥ (e + singleShotDecode H M (H *ᵥ e + u))) ≤ 2 * hammingNorm u := by
  have hMs : M *ᵥ (H *ᵥ e + u) = M *ᵥ u := by
    rw [Matrix.mulVec_add, hM.mulVec_mulVec, zero_add]
  obtain ⟨r, hr_def⟩ : ∃ r, LinearCode.minWeightDecoder M (M *ᵥ (H *ᵥ e + u)) = r := ⟨_, rfl⟩
  have hrep_def : singleShotRepair M (H *ᵥ e + u) = H *ᵥ e + u + r := by
    rw [singleShotRepair, hr_def]
  have hr : hammingNorm r ≤ hammingNorm u := by
    rw [← hr_def]
    exact hammingNorm_singleShotRepair_le hM e u
  have hMr : M *ᵥ r = M *ᵥ u := by
    rw [← hr_def, LinearCode.mulVec_minWeightDecoder ⟨_, rfl⟩, hMs]
  have hMur : M *ᵥ (u + r) = 0 := by rw [Matrix.mulVec_add, hMr, F2.vec_add_self]
  have hur := hammingNorm_add_le u r
  obtain ⟨e₀, he₀⟩ := hex (u + r) hMur (by omega)
  have hrep : singleShotRepair M (H *ᵥ e + u) = H *ᵥ (e + e₀) := by
    rw [hrep_def, Matrix.mulVec_add, he₀, add_assoc]
  have hdec : H *ᵥ singleShotDecode H M (H *ᵥ e + u) = singleShotRepair M (H *ᵥ e + u) :=
    LinearCode.mulVec_minWeightDecoder ⟨e + e₀, hrep.symm⟩
  refine ⟨hdec, ?_⟩
  have hsyn : H *ᵥ (e + singleShotDecode H M (H *ᵥ e + u)) = u + r := by
    rw [Matrix.mulVec_add, hdec, hrep_def, ← add_assoc, ← add_assoc, F2.vec_add_self, zero_add]
  rw [hsyn]
  omega

/-- **Campbell's single-shot residual error theorem** (Campbell 2019, Theorem 2), in kernel form.
Let `M` be a metacheck matrix for the `(t, f)`-sound check matrix `H` (with `f` monotone), exact
below weight `w`. If the syndrome measurement error `u` satisfies `2 * |u| < t` and `2 * |u| < w`,
then for every data error `e` the residual `e + ê` left by two-stage single-shot decoding agrees,
modulo `ker H`, with an error `e'` of weight at most `f (2 * |u|)`; moreover the decoder output
`ê` has weight at most `|e| + f (2 * |u|)`. -/
theorem singleShot_residual_ker_and_weight {M : Matrix μ ρ F2} {H : Matrix ρ ι F2} {t w : ℕ}
    {f : ℕ → ℕ} (hM : IsMetacheck M H) (hex : IsExactBelow M H w) (hsound : IsSound H t f)
    (hf : Monotone f) (e : ι → F2) (u : ρ → F2) (hut : 2 * hammingNorm u < t)
    (huw : 2 * hammingNorm u < w) :
    ∃ e' : ι → F2, H *ᵥ (e + singleShotDecode H M (H *ᵥ e + u) + e') = 0 ∧
      hammingNorm e' ≤ f (2 * hammingNorm u) ∧
      hammingNorm (singleShotDecode H M (H *ᵥ e + u)) ≤ hammingNorm e + f (2 * hammingNorm u) := by
  obtain ⟨hdec, hwt⟩ := singleShot_residual_syndrome hM hex e u huw
  set d := singleShotDecode H M (H *ᵥ e + u)
  obtain ⟨e', he', he'w⟩ := hsound (e + d) (by omega)
  have he'w' : hammingNorm e' ≤ f (2 * hammingNorm u) := he'w.trans (hf hwt)
  refine ⟨e', ?_, he'w', ?_⟩
  · rw [Matrix.mulVec_add, he', F2.vec_add_self]
  · have hsyn : H *ᵥ (e + e') = singleShotRepair M (H *ᵥ e + u) := by
      rw [← hdec, Matrix.mulVec_add, he', Matrix.mulVec_add, ← add_assoc, F2.vec_add_self,
        zero_add]
    exact (LinearCode.hammingNorm_minWeightDecoder_le hsyn).trans
      ((hammingNorm_add_le e e').trans (by omega))

/-- **Single-shot residual up to stabilizers.** In the setting of
`singleShot_residual_ker_and_weight`, let `S` be a space of stabilizers such that every vector of
`ker H` of weight less than `d` lies in `S`. If `2 * |e| + 2 * f (2 * |u|) < d`, then the residual
`e + ê` is equivalent modulo `S` to an error of weight at most `f (2 * |u|)`. -/
theorem singleShot_residual_mem_of_distGE {M : Matrix μ ρ F2} {H : Matrix ρ ι F2} {t w d : ℕ}
    {f : ℕ → ℕ} {S : Submodule F2 (ι → F2)}
    (hd : ∀ x : ι → F2, H *ᵥ x = 0 → hammingNorm x < d → x ∈ S)
    (hM : IsMetacheck M H) (hex : IsExactBelow M H w) (hsound : IsSound H t f)
    (hf : Monotone f) (e : ι → F2) (u : ρ → F2) (hut : 2 * hammingNorm u < t)
    (huw : 2 * hammingNorm u < w) (hed : 2 * hammingNorm e + 2 * f (2 * hammingNorm u) < d) :
    ∃ e' : ι → F2, hammingNorm e' ≤ f (2 * hammingNorm u) ∧
      e + singleShotDecode H M (H *ᵥ e + u) + e' ∈ S := by
  obtain ⟨e', hker, he', hdec⟩ :=
    singleShot_residual_ker_and_weight hM hex hsound hf e u hut huw
  refine ⟨e', he', hd _ hker ?_⟩
  have h1 := hammingNorm_add_le (e + singleShotDecode H M (H *ᵥ e + u)) e'
  have h2 := hammingNorm_add_le e (singleShotDecode H M (H *ᵥ e + u))
  omega

/-- **Single-shot correction of `X` errors in a CSS code** (Campbell 2019, Theorem 2, homological
form). Let `C = CSSCode.ofCheck HX HZ h` have `X`-distance at least `d`, and let `MZ` be a
metacheck matrix for the `Z`-checks `HZ`, exact below weight `w`, with `HZ` `(t, f)`-sound. For an
`X` error `x` and a syndrome measurement error `u` with `2 * |u| < t`, `2 * |u| < w` and
`2 * |x| + 2 * f (2 * |u|) < d`, the residual `x + xh` after single-shot decoding differs by an
`X`-stabilizer from an error of weight at most `f (2 * |u|)`. -/
theorem CSSCode.singleShot_x_homologically_equiv {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) {MZ : Matrix μ ρZ F2}
    {t w d : ℕ} {f : ℕ → ℕ} (hdist : (CSSCode.ofCheck HX HZ h).XDistGE d)
    (hM : IsMetacheck MZ HZ) (hex : IsExactBelow MZ HZ w) (hsound : IsSound HZ t f)
    (hf : Monotone f) (x : ι → F2) (u : ρZ → F2) (hut : 2 * hammingNorm u < t)
    (huw : 2 * hammingNorm u < w) (hxd : 2 * hammingNorm x + 2 * f (2 * hammingNorm u) < d) :
    ∃ x' : ι → F2, hammingNorm x' ≤ f (2 * hammingNorm u) ∧
      x + singleShotDecode HZ MZ (HZ *ᵥ x + u) + x' ∈ (CSSCode.ofCheck HX HZ h).C_X :=
  singleShot_residual_mem_of_distGE ((CSSCode.xDistGE_ofCheck_iff HX HZ h).1 hdist) hM hex
    hsound hf x u hut huw hxd

/-- **Single-shot correction of `Z` errors in a CSS code** (Campbell 2019, Theorem 2, homological
form): the `Z`-type counterpart of `CSSCode.singleShot_x_homologically_equiv`, with metachecks
`MX` for the `X`-checks `HX`. -/
theorem CSSCode.singleShot_z_homologically_equiv {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) {MX : Matrix μ ρX F2}
    {t w d : ℕ} {f : ℕ → ℕ} (hdist : (CSSCode.ofCheck HX HZ h).ZDistGE d)
    (hM : IsMetacheck MX HX) (hex : IsExactBelow MX HX w) (hsound : IsSound HX t f)
    (hf : Monotone f) (z : ι → F2) (u : ρX → F2) (hut : 2 * hammingNorm u < t)
    (huw : 2 * hammingNorm u < w) (hzd : 2 * hammingNorm z + 2 * f (2 * hammingNorm u) < d) :
    ∃ z' : ι → F2, hammingNorm z' ≤ f (2 * hammingNorm u) ∧
      z + singleShotDecode HX MX (HX *ᵥ z + u) + z' ∈ (CSSCode.ofCheck HX HZ h).C_Z :=
  singleShot_residual_mem_of_distGE ((CSSCode.zDistGE_ofCheck_iff HX HZ h).1 hdist) hM hex
    hsound hf z u hut huw hzd

/-! #### Multi-round single-shot error correction -/

/-- The residual error after `T` rounds of noisy single-shot error correction: in round `τ`, the
data error `e τ` occurs, the syndrome is measured with measurement error `u τ`, and the output of
two-stage single-shot decoding is applied as a correction. -/
noncomputable def singleShotMultiRound (H : Matrix ρ ι F2) (M : Matrix μ ρ F2) (e : ℕ → ι → F2)
    (u : ℕ → ρ → F2) : ℕ → ι → F2
  | 0 => 0
  | T + 1 =>
    singleShotMultiRound H M e u T + e T +
      singleShotDecode H M (H *ᵥ (singleShotMultiRound H M e u T + e T) + u T)

/-- **Uniform multi-round stability of single-shot error correction.** Let `S ≤ ker H` be a space
of stabilizers such that every vector of `ker H` of weight less than `d` lies in `S`, and let the
data and measurement errors of every round have weights at most `we` and `wu`. If
`2 * wu < t`, `2 * wu < w` and `2 * (f (2 * wu) + we) + 2 * f (2 * wu) < d`, then after any number
`T` of noisy rounds the residual error is equivalent modulo `S` to an error of weight at most
`f (2 * wu)`: the residual does not accumulate. -/
theorem singleShot_multiRound_bounded {M : Matrix μ ρ F2} {H : Matrix ρ ι F2} {t w d we wu : ℕ}
    {f : ℕ → ℕ} {S : Submodule F2 (ι → F2)} (hS : ∀ x ∈ S, H *ᵥ x = 0)
    (hd : ∀ x : ι → F2, H *ᵥ x = 0 → hammingNorm x < d → x ∈ S)
    (hM : IsMetacheck M H) (hex : IsExactBelow M H w) (hsound : IsSound H t f)
    (hf : Monotone f) (e : ℕ → ι → F2) (u : ℕ → ρ → F2) (he : ∀ τ, hammingNorm (e τ) ≤ we)
    (hu : ∀ τ, hammingNorm (u τ) ≤ wu) (hut : 2 * wu < t) (huw : 2 * wu < w)
    (hwd : 2 * (f (2 * wu) + we) + 2 * f (2 * wu) < d) :
    ∀ T, ∃ r : ι → F2, hammingNorm r ≤ f (2 * wu) ∧ singleShotMultiRound H M e u T + r ∈ S := by
  intro T
  induction T with
  | zero => exact ⟨0, by simp, by simp [singleShotMultiRound]⟩
  | succ T ih =>
    obtain ⟨r, hr, hrS⟩ := ih
    set R := singleShotMultiRound H M e u T
    set y := r + e T
    have hsyn : H *ᵥ (R + e T) = H *ᵥ y := by
      have h0 := hS _ hrS
      rw [Matrix.mulVec_add] at h0
      have hR : H *ᵥ R = H *ᵥ r := by
        have h1 := congrArg (· + H *ᵥ r) h0
        simpa only [add_assoc, F2.vec_add_self, add_zero, zero_add] using h1
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hR]
    have hfu : f (2 * hammingNorm (u T)) ≤ f (2 * wu) := hf (by have := hu T; omega)
    have hy : hammingNorm y ≤ f (2 * wu) + we :=
      (hammingNorm_add_le r (e T)).trans (by have := he T; omega)
    obtain ⟨r', hr', hr'S⟩ := singleShot_residual_mem_of_distGE hd hM hex hsound hf y (u T)
      (by have := hu T; omega) (by have := hu T; omega) (by omega)
    refine ⟨r', hr'.trans hfu, ?_⟩
    have hstep : singleShotMultiRound H M e u (T + 1) =
        R + e T + singleShotDecode H M (H *ᵥ y + u T) := by
      rw [← hsyn]
      rfl
    have key : (y + singleShotDecode H M (H *ᵥ y + u T) + r') + (R + r) =
        (R + e T + singleShotDecode H M (H *ᵥ y + u T) + r') + (r + r) := by
      simp only [y]
      abel
    rw [hstep, ← add_zero (R + e T + _ + r'), ← F2.vec_add_self r, ← key]
    exact S.add_mem hr'S hrS

/-- **Correctness of a final ideal round after multi-round single-shot error correction.** In the
setting of `singleShot_multiRound_bounded`, after `T` noisy rounds followed by a round with data
error `e T` and a perfect syndrome measurement decoded by the minimum-weight decoder of `H`, the
total residual error lies in the stabilizer space `S`: the encoded information is preserved. -/
theorem singleShot_multiRound_idealFinal_correct {M : Matrix μ ρ F2} {H : Matrix ρ ι F2}
    {t w d we wu : ℕ} {f : ℕ → ℕ} {S : Submodule F2 (ι → F2)} (hS : ∀ x ∈ S, H *ᵥ x = 0)
    (hd : ∀ x : ι → F2, H *ᵥ x = 0 → hammingNorm x < d → x ∈ S)
    (hM : IsMetacheck M H) (hex : IsExactBelow M H w) (hsound : IsSound H t f)
    (hf : Monotone f) (e : ℕ → ι → F2) (u : ℕ → ρ → F2) (he : ∀ τ, hammingNorm (e τ) ≤ we)
    (hu : ∀ τ, hammingNorm (u τ) ≤ wu) (hut : 2 * wu < t) (huw : 2 * wu < w)
    (hwd : 2 * (f (2 * wu) + we) + 2 * f (2 * wu) < d) (T : ℕ) :
    singleShotMultiRound H M e u T + e T +
        LinearCode.minWeightDecoder H (H *ᵥ (singleShotMultiRound H M e u T + e T)) ∈ S := by
  obtain ⟨r, hr, hrS⟩ :=
    singleShot_multiRound_bounded hS hd hM hex hsound hf e u he hu hut huw hwd T
  set R := singleShotMultiRound H M e u T
  set y := r + e T
  have hsyn : H *ᵥ (R + e T) = H *ᵥ y := by
    have h0 := hS _ hrS
    rw [Matrix.mulVec_add] at h0
    have hR : H *ᵥ R = H *ᵥ r := by
      have h1 := congrArg (· + H *ᵥ r) h0
      simpa only [add_assoc, F2.vec_add_self, add_zero, zero_add] using h1
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hR]
  have hy : hammingNorm y ≤ f (2 * wu) + we :=
    (hammingNorm_add_le r (e T)).trans (by have := he T; omega)
  set xh := LinearCode.minWeightDecoder H (H *ᵥ y)
  have hxh : hammingNorm xh ≤ hammingNorm y := LinearCode.hammingNorm_minWeightDecoder_le rfl
  have hHxh : H *ᵥ xh = H *ᵥ y := LinearCode.mulVec_minWeightDecoder ⟨y, rfl⟩
  have hyS : y + xh ∈ S := by
    refine hd _ ?_ ?_
    · rw [Matrix.mulVec_add, hHxh, F2.vec_add_self]
    · have := hammingNorm_add_le y xh
      omega
  have key : (y + xh) + (R + r) = (R + e T + xh) + (r + r) := by
    simp only [y]
    abel
  rw [hsyn, ← add_zero (R + e T + xh), ← F2.vec_add_self r, ← key]
  exact S.add_mem hyS hrS

/-- The `X`-stabilizers of `CSSCode.ofCheck HX HZ h` lie in the kernel of `HZ`. -/
theorem CSSCode.mulVec_eq_zero_of_mem_C_X_ofCheck {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) {x : ι → F2}
    (hx : x ∈ (CSSCode.ofCheck HX HZ h).C_X) : HZ *ᵥ x = 0 := by
  have h1 := (CSSCode.ofCheck HX HZ h).orth hx
  rwa [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at h1

/-- **Multi-round single-shot stability for `X` errors in a CSS code.** If `C = ofCheck HX HZ h`
has `X`-distance at least `d` and the metachecks `MZ` of the `(t, f)`-sound `Z`-checks `HZ` are
exact below weight `w`, then under per-round data and measurement error weights at most `we` and
`wu` with `2 * wu < t`, `2 * wu < w` and `2 * (f (2 * wu) + we) + 2 * f (2 * wu) < d`, the residual
`X` error after any number of rounds is equivalent modulo `X`-stabilizers to an error of weight at
most `f (2 * wu)`. -/
theorem CSSCode.singleShot_multiRound_bounded {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) {MZ : Matrix μ ρZ F2}
    {t w d we wu : ℕ} {f : ℕ → ℕ} (hdist : (CSSCode.ofCheck HX HZ h).XDistGE d)
    (hM : IsMetacheck MZ HZ) (hex : IsExactBelow MZ HZ w) (hsound : IsSound HZ t f)
    (hf : Monotone f) (e : ℕ → ι → F2) (u : ℕ → ρZ → F2) (he : ∀ τ, hammingNorm (e τ) ≤ we)
    (hu : ∀ τ, hammingNorm (u τ) ≤ wu) (hut : 2 * wu < t) (huw : 2 * wu < w)
    (hwd : 2 * (f (2 * wu) + we) + 2 * f (2 * wu) < d) (T : ℕ) :
    ∃ r : ι → F2, hammingNorm r ≤ f (2 * wu) ∧
      singleShotMultiRound HZ MZ e u T + r ∈ (CSSCode.ofCheck HX HZ h).C_X :=
  _root_.singleShot_multiRound_bounded
    (fun _ hx => CSSCode.mulVec_eq_zero_of_mem_C_X_ofCheck HX HZ h hx)
    ((CSSCode.xDistGE_ofCheck_iff HX HZ h).1 hdist) hM hex hsound hf e u he hu hut huw hwd T

/-- **Multi-round single-shot correctness for `X` errors in a CSS code**: in the setting of
`CSSCode.singleShot_multiRound_bounded`, `T` noisy rounds followed by one round with a perfect
syndrome measurement leave a residual `X` error that is an `X`-stabilizer. -/
theorem CSSCode.singleShot_multiRound_idealFinal_correct {ρX ρZ : Type*} [Fintype ρX]
    [Fintype ρZ] (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0)
    {MZ : Matrix μ ρZ F2} {t w d we wu : ℕ} {f : ℕ → ℕ}
    (hdist : (CSSCode.ofCheck HX HZ h).XDistGE d)
    (hM : IsMetacheck MZ HZ) (hex : IsExactBelow MZ HZ w) (hsound : IsSound HZ t f)
    (hf : Monotone f) (e : ℕ → ι → F2) (u : ℕ → ρZ → F2) (he : ∀ τ, hammingNorm (e τ) ≤ we)
    (hu : ∀ τ, hammingNorm (u τ) ≤ wu) (hut : 2 * wu < t) (huw : 2 * wu < w)
    (hwd : 2 * (f (2 * wu) + we) + 2 * f (2 * wu) < d) (T : ℕ) :
    singleShotMultiRound HZ MZ e u T + e T +
        LinearCode.minWeightDecoder HZ (HZ *ᵥ (singleShotMultiRound HZ MZ e u T + e T)) ∈
      (CSSCode.ofCheck HX HZ h).C_X :=
  _root_.singleShot_multiRound_idealFinal_correct
    (fun _ hx => CSSCode.mulVec_eq_zero_of_mem_C_X_ofCheck HX HZ h hx)
    ((CSSCode.xDistGE_ofCheck_iff HX HZ h).1 hdist) hM hex hsound hf e u he hu hut huw hwd T

end SingleShot

/-! ### Metachecks of homological codes, and `D`-dimensional toric codes -/

namespace BasedComplex

/-- `X`-metachecks of a homological code: for `C.css (i + 1)`, whose `X`-checks are
`C.d (i + 1)`, the boundary matrix `C.d i` is a metacheck matrix. -/
theorem isMetacheck_css_X (C : BasedComplex) (i : ℕ) : IsMetacheck (C.d i) (C.d (i + 1)) :=
  C.sq i

/-- `Z`-metachecks of a homological code: for `C.css i`, whose `Z`-checks are `(C.d (i + 1))ᵀ`,
the transposed boundary matrix `(C.d (i + 2))ᵀ` is a metacheck matrix. -/
theorem isMetacheck_css_Z (C : BasedComplex) (i : ℕ) :
    IsMetacheck (C.d (i + 2))ᵀ (C.d (i + 1))ᵀ := by
  rw [IsMetacheck, ← Matrix.transpose_mul, C.sq (i + 1), Matrix.transpose_zero]

/-- The point: the chain complex with a single `0`-cell and no other cells. -/
def pointComplex : BasedComplex :=
  ofMatrix (0 : Matrix (Fin 1) (Fin 0) F2)

/-- The circle of length `L ≥ 2`: the cycle graph with `L` vertices (`0`-cells) and `L` edges
(`1`-cells), with boundary matrix `ringRepCheck L hL`. -/
def circleComplex (L : ℕ) (hL : 2 ≤ L) : BasedComplex :=
  ofMatrix (ringRepCheck L hL)

/-- The `D`-dimensional torus of linear size `L ≥ 2`, as the `D`-fold homological tensor power
of `circleComplex L hL` (starting from `pointComplex`). Its `k`-cells are the `k`-dimensional
cubes of the periodic cubic lattice `(ℤ / L)^D`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/higher_dimensional_surface> -/
def toricComplex (L : ℕ) (hL : 2 ≤ L) : ℕ → BasedComplex
  | 0 => pointComplex
  | D + 1 => (toricComplex L hL D).tensor (circleComplex L hL)

/-- The 2D toric complex.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/toric> -/
abbrev toric2D (L : ℕ) (hL : 2 ≤ L) : BasedComplex := toricComplex L hL 2

/-- The 3D toric complex.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/3d_surface> -/
abbrev toric3D (L : ℕ) (hL : 2 ≤ L) : BasedComplex := toricComplex L hL 3

/-- The 4D toric complex.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/4d_surface> -/
abbrev toric4D (L : ℕ) (hL : 2 ≤ L) : BasedComplex := toricComplex L hL 4

theorem card_cell_pointComplex : ∀ k, Fintype.card (pointComplex.Cell k) = Nat.choose 0 k
  | 0 => by change Fintype.card (Fin 1) = 1; simp
  | 1 => by change Fintype.card (Fin 0) = 0; simp
  | k + 2 => by change Fintype.card Empty = Nat.choose 0 (k + 2); simp

theorem card_cell_circleComplex (L : ℕ) (hL : 2 ≤ L) :
    ∀ k, Fintype.card ((circleComplex L hL).Cell k) = Nat.choose 1 k * L
  | 0 => by change Fintype.card (Fin L) = 1 * L; simp
  | 1 => by change Fintype.card (Fin L) = 1 * L; simp
  | k + 2 => by
    change Fintype.card Empty = Nat.choose 1 (k + 2) * L
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    exact Fintype.card_empty

theorem betti_pointComplex : ∀ k, pointComplex.betti k = Nat.choose 0 k
  | 0 => by
    have h := pointComplex.betti_zero_add_rank
    rw [card_cell_pointComplex] at h
    have h0 : (pointComplex.d 0).rank = 0 := Matrix.rank_zero
    rw [h0] at h
    simpa using h
  | k + 1 => by
    have h := pointComplex.betti_succ_add_ranks k
    rw [card_cell_pointComplex] at h
    simp only [Nat.choose_zero_succ] at h ⊢
    omega

theorem betti_circleComplex (L : ℕ) (hL : 2 ≤ L) :
    ∀ k, (circleComplex L hL).betti k = Nat.choose 1 k
  | 0 => by
    rw [circleComplex, betti_ofMatrix_zero, finrank_ofCheck_ringRepCheck_transpose]
    rfl
  | 1 => by
    rw [circleComplex, betti_ofMatrix_one, finrank_ofCheck_ringRepCheck]
    rfl
  | k + 2 => by
    rw [circleComplex, betti_ofMatrix_add_two]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- The `D`-dimensional toric complex has `D.choose k * L ^ D` cells of dimension `k`. -/
theorem card_cell_toricComplex (L : ℕ) (hL : 2 ≤ L) (D k : ℕ) :
    Fintype.card ((toricComplex L hL D).Cell k) = D.choose k * L ^ D := by
  induction D generalizing k with
  | zero =>
    rw [pow_zero, mul_one]
    exact card_cell_pointComplex k
  | succ D ih =>
    rw [toricComplex, card_cell_tensor, Nat.add_choose_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ih, card_cell_circleComplex]
    ring

/-- The Betti numbers of the `D`-dimensional torus are `dim H_k = D.choose k`, by the Künneth
formula over `F2`. -/
theorem betti_toricComplex (L : ℕ) (hL : 2 ≤ L) (D k : ℕ) :
    (toricComplex L hL D).betti k = D.choose k := by
  induction D generalizing k with
  | zero => exact betti_pointComplex k
  | succ D ih =>
    rw [toricComplex, betti_tensor_eq, Nat.add_choose_eq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ih, betti_circleComplex]

/-- A cell of the `D`-dimensional toric complex has dimension at most `D`. -/
theorem le_of_toricComplex_cell (L : ℕ) (hL : 2 ≤ L) {D k : ℕ}
    (x : (toricComplex L hL D).Cell k) : k ≤ D := by
  by_contra h
  have hcard := card_cell_toricComplex L hL D k
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul] at hcard
  exact (Fintype.card_eq_zero_iff.1 hcard).false x

/-- The CSS code `(toricComplex L hL D).css i` (qubits on `(i + 1)`-cells) encodes
`D.choose (i + 1)` logical qubits. -/
theorem numLogical_toricComplex_css (L : ℕ) (hL : 2 ≤ L) (D i : ℕ) :
    ((toricComplex L hL D).css i).toStabCode.numLogical = D.choose (i + 1) := by
  rw [numLogical_css_eq_betti, betti_toricComplex]

/-! #### Exact check and metacheck weights -/

private def cycSucc (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩

private def cycPred (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : Fin L :=
  ⟨(i.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩

private theorem ringRepCheck_apply' (L : ℕ) (hL : 2 ≤ L) (i j : Fin L) :
    ringRepCheck L hL i j = if j = i ∨ j = cycSucc L hL i then 1 else 0 :=
  rfl

private theorem cycSucc_ne_self (L : ℕ) (hL : 2 ≤ L) (i : Fin L) : cycSucc L hL i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycSucc] at hv
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at hv; omega

private theorem cycPred_cycSucc (L : ℕ) (hL : 2 ≤ L) (i : Fin L) :
    cycPred L hL (cycSucc L hL i) = i := by
  apply Fin.ext
  dsimp [cycPred, cycSucc]
  rw [Nat.mod_add_mod, show i.val + 1 + (L - 1) = i.val + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

private theorem cycSucc_cycPred (L : ℕ) (hL : 2 ≤ L) (i : Fin L) :
    cycSucc L hL (cycPred L hL i) = i := by
  apply Fin.ext
  dsimp [cycPred, cycSucc]
  rw [Nat.mod_add_mod, show i.val + (L - 1) + 1 = i.val + L by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

/-- Every row of `ringRepCheck L hL` has Hamming weight exactly `2`. -/
private theorem hammingNorm_row_ringRepCheck (L : ℕ) (hL : 2 ≤ L) (i : Fin L) :
    hammingNorm ((ringRepCheck L hL).row i) = 2 := by
  have h : (Finset.univ.filter fun j => (ringRepCheck L hL).row i j ≠ 0) =
      {i, cycSucc L hL i} := by
    ext j
    simp only [Matrix.row, ringRepCheck_apply', ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hammingNorm, h, Finset.card_pair (cycSucc_ne_self L hL i).symm]

/-- Every column of `ringRepCheck L hL` has Hamming weight exactly `2`. -/
private theorem hammingNorm_col_ringRepCheck (L : ℕ) (hL : 2 ≤ L) (j : Fin L) :
    hammingNorm ((ringRepCheck L hL).col j) = 2 := by
  have h : (Finset.univ.filter fun i => (ringRepCheck L hL).col j i ≠ 0) =
      {j, cycPred L hL j} := by
    ext i
    simp only [Matrix.col, Matrix.transpose_apply, ringRepCheck_apply', ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, cycPred_cycSucc])
    · rintro (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, cycSucc_cycPred])
  have hne : j ≠ cycPred L hL j := fun h => cycSucc_ne_self L hL (cycPred L hL j)
    (by rw [cycSucc_cycPred]; exact h)
  rw [hammingNorm, h, Finset.card_pair hne]

theorem le_one_of_circleComplex_cell (L : ℕ) (hL : 2 ≤ L) {k : ℕ}
    (x : (circleComplex L hL).Cell k) : k ≤ 1 := by
  by_contra h
  have hcard := card_cell_circleComplex L hL k
  rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul] at hcard
  exact (Fintype.card_eq_zero_iff.1 hcard).false x

private theorem hammingNorm_row_circleComplex (L : ℕ) (hL : 2 ≤ L) :
    ∀ (k : ℕ) (r : (circleComplex L hL).Cell k),
      hammingNorm (((circleComplex L hL).d k).row r) = 2 * (1 - k)
  | 0, r => hammingNorm_row_ringRepCheck L hL r
  | k + 1, _ => by
    rw [show 2 * (1 - (k + 1)) = 0 by omega]
    exact hammingNorm_zero

private theorem boundaryWeight_circleComplex (L : ℕ) (hL : 2 ≤ L) :
    ∀ (k : ℕ) (x : (circleComplex L hL).Cell k), (circleComplex L hL).boundaryWeight k x = 2 * k
  | 0, _ => rfl
  | 1, x => hammingNorm_col_ringRepCheck L hL x
  | k + 2, x => absurd (le_one_of_circleComplex_cell L hL x) (by omega)

/-- Every `k`-cell of the `D`-dimensional toric complex lies in the boundary of exactly
`2 * (D - k)` cells of dimension `k + 1`: the rows of `d k` have weight `2 * (D - k)`. -/
theorem hammingNorm_row_toricComplex (L : ℕ) (hL : 2 ≤ L) (D : ℕ) :
    ∀ (k : ℕ) (r : (toricComplex L hL D).Cell k),
      hammingNorm (((toricComplex L hL D).d k).row r) = 2 * (D - k) := by
  induction D with
  | zero =>
    intro k r
    rw [show 2 * (0 - k) = 0 by omega]
    cases k <;> exact hammingNorm_zero
  | succ D ih =>
    intro k
    change ∀ r : ((toricComplex L hL D).tensor (circleComplex L hL)).Cell k,
      hammingNorm ((((toricComplex L hL D).tensor (circleComplex L hL)).d k).row r) =
        2 * (D + 1 - k)
    intro r
    rw [hammingNorm_row_tensor, ih, hammingNorm_row_circleComplex]
    have h1 := le_of_toricComplex_cell L hL r.2.1
    have h2 := le_one_of_circleComplex_cell L hL r.2.2
    have h3 := Antidiag.add_eq r.1
    omega

/-- Every `k`-cell of the `D`-dimensional toric complex has boundary weight `2 * k`. -/
theorem boundaryWeight_toricComplex (L : ℕ) (hL : 2 ≤ L) (D : ℕ) :
    ∀ (k : ℕ) (x : (toricComplex L hL D).Cell k),
      (toricComplex L hL D).boundaryWeight k x = 2 * k := by
  induction D with
  | zero =>
    intro k x
    have := le_of_toricComplex_cell L hL x
    obtain rfl : k = 0 := by omega
    rfl
  | succ D ih =>
    intro k
    cases k with
    | zero => intro _; rfl
    | succ m =>
      change ∀ x : ((toricComplex L hL D).tensor (circleComplex L hL)).Cell (m + 1),
        hammingNorm ((((toricComplex L hL D).tensor (circleComplex L hL)).d m).col x) =
          2 * (m + 1)
      intro x
      rw [hammingNorm_col_tensor, ih, boundaryWeight_circleComplex]
      have h3 := Antidiag.add_eq x.1
      omega

/-- Every `(k + 1)`-cell of the `D`-dimensional toric complex has exactly `2 * (k + 1)` faces:
the columns of `d k` have weight `2 * (k + 1)`. -/
theorem hammingNorm_col_toricComplex (L : ℕ) (hL : 2 ≤ L) (D k : ℕ)
    (c : (toricComplex L hL D).Cell (k + 1)) :
    hammingNorm (((toricComplex L hL D).d k).col c) = 2 * (k + 1) :=
  boundaryWeight_toricComplex L hL D (k + 1) c

/-! #### The 2D, 3D, and 4D toric codes -/

/-- The 2D toric code `(toric2D L hL).css 0` has `2 * L ^ 2` qubits. -/
theorem card_qubits_toric2D (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card ((toric2D L hL).Cell 1) = 2 * L ^ 2 := by
  rw [card_cell_toricComplex]
  rfl

/-- The 2D toric code encodes `2` logical qubits. -/
theorem numLogical_toric2D_css (L : ℕ) (hL : 2 ≤ L) :
    ((toric2D L hL).css 0).toStabCode.numLogical = 2 := by
  rw [numLogical_toricComplex_css]
  rfl

/-- The 3D toric code `(toric3D L hL).css 0` (qubits on edges) has `3 * L ^ 3` qubits. -/
theorem card_qubits_toric3D (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card ((toric3D L hL).Cell 1) = 3 * L ^ 3 := by
  rw [card_cell_toricComplex]
  rfl

/-- The 3D toric code encodes `3` logical qubits. -/
theorem numLogical_toric3D_css (L : ℕ) (hL : 2 ≤ L) :
    ((toric3D L hL).css 0).toStabCode.numLogical = 3 := by
  rw [numLogical_toricComplex_css]
  rfl

/-- Every `X`-check (vertex) of the 3D toric code has weight `6`. -/
theorem hammingNorm_xCheck_toric3D (L : ℕ) (hL : 2 ≤ L) (r : (toric3D L hL).Cell 0) :
    hammingNorm (((toric3D L hL).d 0).row r) = 6 :=
  hammingNorm_row_toricComplex L hL 3 0 r

/-- Every `Z`-check (face) of the 3D toric code has weight `4`. -/
theorem hammingNorm_zCheck_toric3D (L : ℕ) (hL : 2 ≤ L) (r : (toric3D L hL).Cell 2) :
    hammingNorm (((toric3D L hL).d 1)ᵀ.row r) = 4 :=
  hammingNorm_col_toricComplex L hL 3 1 r

/-- Every qubit (edge) of the 3D toric code lies in `2` `X`-checks and `4` `Z`-checks. -/
theorem hammingNorm_qubit_toric3D (L : ℕ) (hL : 2 ≤ L) (q : (toric3D L hL).Cell 1) :
    hammingNorm (((toric3D L hL).d 0).col q) = 2 ∧
      hammingNorm (((toric3D L hL).d 1)ᵀ.col q) = 4 :=
  ⟨hammingNorm_col_toricComplex L hL 3 0 q, hammingNorm_row_toricComplex L hL 3 1 q⟩

/-- The `Z`-checks of the 3D toric code carry the metachecks `(d 2)ᵀ` (one per cube). -/
theorem isMetacheck_toric3D_Z (L : ℕ) (hL : 2 ≤ L) :
    IsMetacheck ((toric3D L hL).d 2)ᵀ ((toric3D L hL).d 1)ᵀ :=
  isMetacheck_css_Z _ 0

/-- Every `Z`-metacheck (cube) of the 3D toric code has weight `6`. -/
theorem hammingNorm_zMetacheck_toric3D (L : ℕ) (hL : 2 ≤ L) (r : (toric3D L hL).Cell 3) :
    hammingNorm (((toric3D L hL).d 2)ᵀ.row r) = 6 :=
  hammingNorm_col_toricComplex L hL 3 2 r

/-- The 4D toric code `(toric4D L hL).css 1` (qubits on faces) has `6 * L ^ 4` qubits. -/
theorem card_qubits_toric4D (L : ℕ) (hL : 2 ≤ L) :
    Fintype.card ((toric4D L hL).Cell 2) = 6 * L ^ 4 := by
  rw [card_cell_toricComplex]
  rfl

/-- The 4D toric code encodes `6` logical qubits. -/
theorem numLogical_toric4D_css (L : ℕ) (hL : 2 ≤ L) :
    ((toric4D L hL).css 1).toStabCode.numLogical = 6 := by
  rw [numLogical_toricComplex_css]
  rfl

/-- Every `X`-check (edge) of the 4D toric code has weight `6`. -/
theorem hammingNorm_xCheck_toric4D (L : ℕ) (hL : 2 ≤ L) (r : (toric4D L hL).Cell 1) :
    hammingNorm (((toric4D L hL).d 1).row r) = 6 :=
  hammingNorm_row_toricComplex L hL 4 1 r

/-- Every `Z`-check (cube) of the 4D toric code has weight `6`. -/
theorem hammingNorm_zCheck_toric4D (L : ℕ) (hL : 2 ≤ L) (r : (toric4D L hL).Cell 3) :
    hammingNorm (((toric4D L hL).d 2)ᵀ.row r) = 6 :=
  hammingNorm_col_toricComplex L hL 4 2 r

/-- Every qubit (face) of the 4D toric code lies in `4` `X`-checks and `4` `Z`-checks. -/
theorem hammingNorm_qubit_toric4D (L : ℕ) (hL : 2 ≤ L) (q : (toric4D L hL).Cell 2) :
    hammingNorm (((toric4D L hL).d 1).col q) = 4 ∧
      hammingNorm (((toric4D L hL).d 2)ᵀ.col q) = 4 :=
  ⟨hammingNorm_col_toricComplex L hL 4 1 q, hammingNorm_row_toricComplex L hL 4 2 q⟩

/-- The `X`-checks of the 4D toric code carry the metachecks `d 0` (one per vertex). -/
theorem isMetacheck_toric4D_X (L : ℕ) (hL : 2 ≤ L) :
    IsMetacheck ((toric4D L hL).d 0) ((toric4D L hL).d 1) :=
  isMetacheck_css_X _ 0

/-- The `Z`-checks of the 4D toric code carry the metachecks `(d 3)ᵀ` (one per hypercube). -/
theorem isMetacheck_toric4D_Z (L : ℕ) (hL : 2 ≤ L) :
    IsMetacheck ((toric4D L hL).d 3)ᵀ ((toric4D L hL).d 2)ᵀ :=
  isMetacheck_css_Z _ 1

/-- Every `X`-metacheck (vertex) of the 4D toric code has weight `8`. -/
theorem hammingNorm_xMetacheck_toric4D (L : ℕ) (hL : 2 ≤ L) (r : (toric4D L hL).Cell 0) :
    hammingNorm (((toric4D L hL).d 0).row r) = 8 :=
  hammingNorm_row_toricComplex L hL 4 0 r

/-- Every `Z`-metacheck (hypercube) of the 4D toric code has weight `8`. -/
theorem hammingNorm_zMetacheck_toric4D (L : ℕ) (hL : 2 ≤ L) (r : (toric4D L hL).Cell 4) :
    hammingNorm (((toric4D L hL).d 3)ᵀ.row r) = 8 :=
  hammingNorm_col_toricComplex L hL 4 3 r

end BasedComplex
