/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode

/-!
# Two-dimensional color codes on closed surfaces

A two-dimensional color code is defined by a two-colex: a 3-valent cellulation of a surface whose
faces are properly 3-colored. The library's `ColorComplex2D` records the faces as vertex sets
with a coloring such that faces of one color are disjoint, faces are even and any two faces meet
evenly; its CSS code `ColorComplex2D.toCSSCode` is self-dual (`ColorComplex2D.isSelfDual`), with
one `X`- and one `Z`-check on every face.

On a closed surface every vertex lies on one face of each color (`ColorComplex2D.IsClosed`).
Summing the faces of one color then gives the all-ones vector, for each of the three colors, so
the face checks satisfy two independent relations, and

`k ≥ |V| + 4 - 2 |F|`.

The graph of a two-colex is 3-valent, so it has `|E| = 3 |V| / 2` edges and Euler characteristic
`χ = |V| - |E| + |F| = |F| - |V| / 2` (`ColorComplex2D.eulerChar`); the bound reads
`k ≥ 4 - 2 χ`. The 6.6.6 color code on the torus (`ColorCode2D.hex666`, `χ = 0`) is closed and
attains the bound with `k = 4`.

Source: H. Bombin and M. A. Martin-Delgado, *Topological quantum distillation*, Phys. Rev. Lett.
97, 180501 (2006), arXiv:quant-ph/0605138 (the two-colexes, and `k = 4 - 2 χ` on a closed
surface). Error Correction Zoo: <https://errorcorrectionzoo.org/c/2d_color>,
<https://errorcorrectionzoo.org/c/color>.

**Scope restriction (lower bound):** the source states the equality `k = 4 - 2 χ`, which needs
the homology of the surface; here only the inequality `k ≥ 4 - 2 χ` is proved for every closed
color complex, and the equality only for the torus family `hex666`.

## Main definitions

* `ColorComplex2D.IsClosed`: every vertex lies on a face of every color.
* `ColorComplex2D.colorVec`: the indicator of the faces of one color.
* `ColorComplex2D.eulerChar`: `|F| - |V| / 2`, the Euler characteristic of a closed two-colex.

## Main statements

* `ColorComplex2D.colorVec_vecMul_checkMatrix`: on a closed complex the faces of one color sum
  to the all-ones vector.
* `ColorComplex2D.even_card_of_isClosed`: a closed complex has an even number of vertices.
* `ColorComplex2D.card_add_four_le_numLogical_add`: `|V| + 4 ≤ k + 2 |F|`.
* `ColorComplex2D.four_sub_two_mul_eulerChar_le_numLogical`: `4 - 2 χ ≤ k`.
* `ColorCode2D.hex666_isClosed`, `ColorCode2D.hex666_eulerChar`,
  `ColorCode2D.hex666_numLogical_eq_four_sub_two_mul_eulerChar`: the torus family is closed,
  has `χ = 0` and attains `k = 4 - 2 χ`.
-/

open Finset Matrix Module

namespace ColorComplex2D

variable {V F : Type*} [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]

/-- A color complex is *closed* when every vertex lies on a face of every color, as for a
two-colex of a closed surface (Bombin–Martin-Delgado, arXiv:quant-ph/0605138; Error Correction
Zoo: <https://errorcorrectionzoo.org/c/2d_color>). -/
def IsClosed (K : ColorComplex2D V F) : Prop :=
  ∀ v c, ∃ f, K.color f = c ∧ v ∈ K.face f

/-- On a closed complex the face of a given color at a vertex is unique, since faces of one color
are disjoint. -/
theorem IsClosed.existsUnique {K : ColorComplex2D V F} (hK : K.IsClosed) (v : V) (c : Fin 3) :
    ∃! f, K.color f = c ∧ v ∈ K.face f := by
  obtain ⟨f, hf⟩ := hK v c
  refine ⟨f, hf, fun g hg => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.1 (K.disjoint_same_color g f hne (hg.1.trans hf.1.symm)) hg.2 hf.2

/-- The indicator of the faces of color `c`. -/
def colorVec (K : ColorComplex2D V F) (c : Fin 3) : F → F2 :=
  fun f => if K.color f = c then 1 else 0

/-- **Color-sum identity**: on a closed complex the checks of the faces of any one color sum to
the all-ones vector (Bombin–Martin-Delgado, arXiv:quant-ph/0605138). -/
theorem colorVec_vecMul_checkMatrix {K : ColorComplex2D V F} (hK : K.IsClosed) (c : Fin 3) :
    K.colorVec c ᵥ* K.checkMatrix = 1 := by
  funext v
  obtain ⟨f, hf, huniq⟩ := hK.existsUnique v c
  simp only [Matrix.vecMul, dotProduct, checkMatrix_apply, colorVec, Pi.one_apply]
  rw [Finset.sum_eq_single f]
  · simp [hf.1, hf.2]
  · intro g _ hg
    by_cases h1 : K.color g = c
    · by_cases h2 : v ∈ K.face g
      · exact absurd (huniq g ⟨h1, h2⟩) hg
      · simp [h2]
    · simp [h1]
  · simp

/-- A closed complex has an even number of vertices: the all-ones vector is a sum of faces, and
faces are even. -/
theorem even_card_of_isClosed {K : ColorComplex2D V F} (hK : K.IsClosed) :
    Even (Fintype.card V) := by
  have hmem : (1 : V → F2) ∈ K.toCSSCode.C_X := by
    rw [toCSSCode_C_X, LinearCode.mem_ofGenerator]
    exact ⟨_, colorVec_vecMul_checkMatrix hK 0⟩
  have h := K.even_hammingNorm_C_X hmem
  have h1 : hammingNorm (1 : V → F2) = Fintype.card V := by
    rw [hammingNorm]
    congr 1
    ext v
    simp
  rw [h1] at h
  exact even_iff_two_dvd.2 h

/-- **Two relations among the face checks**: on a closed complex with faces of all three colors,
the checks span a space of dimension at most `|F| - 2`. -/
theorem finrank_C_X_add_two_le {K : ColorComplex2D V F} (hK : K.IsClosed)
    (hcol : ∀ c, ∃ f, K.color f = c) :
    Module.finrank F2 K.toCSSCode.C_X + 2 ≤ Fintype.card F := by
  have hrange : LinearMap.range K.checkMatrixᵀ.mulVecLin = K.toCSSCode.C_X := by
    ext x
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.mulVec_transpose,
      toCSSCode_C_X, LinearCode.mem_ofGenerator]
  have hrn := LinearMap.finrank_range_add_finrank_ker K.checkMatrixᵀ.mulVecLin
  rw [hrange, Module.finrank_fintype_fun_eq_card] at hrn
  let d : Fin 2 → F → F2 := ![K.colorVec 0 + K.colorVec 1, K.colorVec 0 + K.colorVec 2]
  have hmem : ∀ i, d i ∈ LinearMap.ker K.checkMatrixᵀ.mulVecLin := by
    intro i
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    have h11 : (1 : V → F2) + 1 = 0 := funext fun _ => (by decide : (1 : F2) + 1 = 0)
    fin_cases i <;> simp [d, Matrix.add_vecMul, colorVec_vecMul_checkMatrix hK, h11]
  obtain ⟨f₁, hf₁⟩ := hcol 1
  obtain ⟨f₂, hf₂⟩ := hcol 2
  have hli : LinearIndependent F2 (fun i => (⟨d i, hmem i⟩ :
      LinearMap.ker K.checkMatrixᵀ.mulVecLin)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    have h1 := congrFun (congrArg Subtype.val hg) f₁
    have h2 := congrFun (congrArg Subtype.val hg) f₂
    have e1 : g 0 = 0 := by simpa [d, colorVec, hf₁] using h1
    have e2 : g 1 = 0 := by simpa [d, colorVec, hf₂] using h2
    intro i
    fin_cases i
    · exact e1
    · exact e2
  have hk := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hk
  omega

/-- **The number of logical qubits of a closed color code** (Bombin–Martin-Delgado,
arXiv:quant-ph/0605138; Error Correction Zoo: <https://errorcorrectionzoo.org/c/2d_color>):
`|V| + 4 ≤ k + 2 |F|`.

**Scope restriction (lower bound):** the source has the equality `k = 4 - 2 χ`; only the
inequality is proved here. -/
theorem card_add_four_le_numLogical_add {K : ColorComplex2D V F} (hK : K.IsClosed)
    (hcol : ∀ c, ∃ f, K.color f = c) :
    Fintype.card V + 4 ≤ K.toStabCode.numLogical + 2 * Fintype.card F := by
  have hadd := K.toCSSCode.numLogical_toStabCode_add
  have hcx := finrank_C_X_add_two_le hK hcol
  rw [← K.isSelfDual] at hadd
  change K.toStabCode.numLogical + Module.finrank F2 K.toCSSCode.C_X +
    Module.finrank F2 K.toCSSCode.C_X = Fintype.card V at hadd
  omega

/-- The Euler characteristic `χ = |V| - |E| + |F| = |F| - |V| / 2` of a closed two-colex, whose
graph is 3-valent with `|E| = 3 |V| / 2` edges (Bombin–Martin-Delgado, arXiv:quant-ph/0605138).
For a closed complex `|V|` is even (`even_card_of_isClosed`), so the division is exact. -/
def eulerChar (_K : ColorComplex2D V F) : ℤ :=
  Fintype.card F - (Fintype.card V / 2 : ℕ)

/-- **`k ≥ 4 - 2 χ` for closed color codes** (Bombin–Martin-Delgado, arXiv:quant-ph/0605138; Error
Correction Zoo: <https://errorcorrectionzoo.org/c/2d_color>).

**Scope restriction (lower bound):** the source has the equality `k = 4 - 2 χ`, which needs the
homology of the surface; only the inequality is proved here. -/
theorem four_sub_two_mul_eulerChar_le_numLogical {K : ColorComplex2D V F} (hK : K.IsClosed)
    (hcol : ∀ c, ∃ f, K.color f = c) :
    4 - 2 * K.eulerChar ≤ K.toStabCode.numLogical := by
  have h := card_add_four_le_numLogical_add hK hcol
  obtain ⟨m, hm⟩ := even_card_of_isClosed hK
  have hdiv : Fintype.card V / 2 = m := by omega
  rw [eulerChar, hdiv]
  omega

end ColorComplex2D

namespace ColorCode2D

/-- The 6.6.6 color code on the `3m × 3n` torus is closed: every vertex lies on a hexagon of
each color. -/
theorem hex666_isClosed (m n : ℕ) [NeZero m] [NeZero n] : (hex666 m n).IsClosed := by
  intro v c
  by_contra h
  simp only [not_exists, not_and] at h
  have hsum := congrFun (hex666_colorVec_vecMul m n c) v
  simp only [Matrix.vecMul, dotProduct, ColorComplex2D.checkMatrix_apply, Pi.one_apply] at hsum
  rw [Finset.sum_eq_zero fun f _ => ?_] at hsum
  · exact zero_ne_one hsum
  · by_cases hf : hexColor m n f = c
    · simp [h f hf]
    · simp [hexColorVec, hf]

/-- The torus has Euler characteristic `0`. -/
theorem hex666_eulerChar (m n : ℕ) [NeZero m] [NeZero n] : (hex666 m n).eulerChar = 0 := by
  rw [ColorComplex2D.eulerChar, hex666_card_faces, hex666_card_qubits]
  have : 18 * m * n / 2 = 9 * m * n := by
    rw [show 18 * m * n = 2 * (9 * m * n) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [this, sub_self]

/-- **The torus 6.6.6 color codes attain `k = 4 - 2 χ`** (Bombin–Martin-Delgado,
arXiv:quant-ph/0605138; Error Correction Zoo: <https://errorcorrectionzoo.org/c/2d_color>). -/
theorem hex666_numLogical_eq_four_sub_two_mul_eulerChar (m n : ℕ) [NeZero m] [NeZero n] :
    ((hex666 m n).toStabCode.numLogical : ℤ) = 4 - 2 * (hex666 m n).eulerChar := by
  rw [hex666_numLogical_eq_four, hex666_eulerChar]
  rfl

end ColorCode2D
