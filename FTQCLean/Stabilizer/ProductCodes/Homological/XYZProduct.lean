/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.CodeCounting
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# XYZ product codes

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.6, main.tex L617–623) describe the **XYZ
product** of three classical codes (Leverrier–Apers–Vuillot, arXiv:2011.09746): a stabilizer
code that is not CSS, built on the threefold tensor product of the three Tanner graphs, whose
checks contain Pauli `X`, `Y` and `Z` operators. The Chamon code (Bravyi–Leemhuis–Terhal,
arXiv:1006.4871) is the XYZ product of three cyclic repetition codes.

## The construction

For check matrices `H_i : 𝔽₂^{m_i × n_i}` (`i = 1, 2, 3`) the cells are triples
`(a₁, a₂, a₃)` with `a_i ∈ n_i ⊕ m_i` (a bit or a check of the `i`-th code). A cell is
**even** or **odd** according to the number of its check coordinates. The qubits are the even
cells, `n₁n₂n₃ + n₁m₂m₃ + m₁n₂m₃ + m₁m₂n₃` of them, and there is one generator for every odd
cell. Two cells are adjacent in direction `i` when they agree off the coordinate `i` and their
`i`-th coordinates are adjacent in the Tanner graph of `H_i`. The generator of an odd cell `c`
acts on every adjacent qubit by the Pauli of the direction of adjacency: `X` in direction `1`,
`Y` in direction `2` and `Z` in direction `3`.

The generators commute (`XYZProduct.form_gen`): two odd cells that differ in the coordinates
`i ≠ j` have two common neighbours, obtained by changing one coordinate or the other, and at
each of them the two generators act by the two different Paulis of `i` and `j`; the two
anticommuting positions cancel. The code is `XYZProduct.code`, a stabilizer with the span of the
generators as its classes (signs `+1`).

## Main definitions

* `XYZProduct.Cell`, `XYZProduct.Qubit`, `XYZProduct.Check`: cells, even and odd cells.
* `XYZProduct.gen`: the generator of an odd cell, as a symplectic vector.
* `XYZProduct.code`: the XYZ product code.
* `XYZProduct.chamon`: the Chamon code, the XYZ product of three cyclic repetition codes.

## Main statements

* `XYZProduct.form_gen`: the generators commute.
* `XYZProduct.hat_code`: the classes of the code are the span of the generators.
* `XYZProduct.card_qubit`: `n₁n₂n₃ + n₁m₂m₃ + m₁n₂m₃ + m₁m₂n₃` qubits.
* `XYZProduct.card_qubit_chamon`: `4 n₁n₂n₃` qubits for the Chamon code.

This file contains the construction, the commutation of the generators and the number of
physical qubits. The number `4 gcd(n₁, n₂, n₃)` of logical qubits of the Chamon code (L623, after
Bravyi–Leemhuis–Terhal) is `XYZProduct.numLogical_chamon` in
`FTQCLean/Stabilizer/TopologicalCodes/ChamonCount.lean`.
-/

open Finset Matrix

namespace XYZProduct

section Adjacency

variable {m n : Type*}

/-- The **Tanner graph adjacency** of a check matrix `H : 𝔽₂^{m × n}`, a symmetric matrix on
bits and checks: a bit `b` and a check `c` are adjacent when `H c b = 1`. -/
def adj (H : Matrix m n F2) : n ⊕ m → n ⊕ m → F2
  | Sum.inl b, Sum.inr c => H c b
  | Sum.inr c, Sum.inl b => H c b
  | _, _ => 0

theorem adj_comm (H : Matrix m n F2) (a b : n ⊕ m) : adj H a b = adj H b a := by
  cases a <;> cases b <;> rfl

/-- The level of a vertex of the Tanner graph: `0` for a bit, `1` for a check. -/
def level : n ⊕ m → ZMod 2
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- Adjacent vertices of the Tanner graph have different levels. -/
theorem level_add_level_of_adj_ne_zero (H : Matrix m n F2) {a b : n ⊕ m} (h : adj H a b ≠ 0) :
    level a + level b = 1 := by
  cases a <;> cases b <;> first | exact absurd rfl h | rfl

end Adjacency

variable {m₁ n₁ m₂ n₂ m₃ n₃ : Type*}
  [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂] [Fintype m₃] [Fintype n₃]
  [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂] [DecidableEq m₃]
  [DecidableEq n₃]

variable (m₁ n₁ m₂ n₂ m₃ n₃) in
/-- The cells of the threefold product of the Tanner graphs. -/
abbrev Cell : Type _ := (n₁ ⊕ m₁) × (n₂ ⊕ m₂) × (n₃ ⊕ m₃)

/-- The parity of the number of check coordinates of a cell. -/
def parity (c : Cell m₁ n₁ m₂ n₂ m₃ n₃) : ZMod 2 := level c.1 + level c.2.1 + level c.2.2

variable (m₁ n₁ m₂ n₂ m₃ n₃) in
/-- The qubits: the even cells. -/
abbrev Qubit : Type _ := {c : Cell m₁ n₁ m₂ n₂ m₃ n₃ // parity c = 0}

variable (m₁ n₁ m₂ n₂ m₃ n₃) in
/-- The checks: the odd cells. -/
abbrev Check : Type _ := {c : Cell m₁ n₁ m₂ n₂ m₃ n₃ // parity c = 1}

variable (H₁ : Matrix m₁ n₁ F2) (H₂ : Matrix m₂ n₂ F2) (H₃ : Matrix m₃ n₃ F2)

/-- Adjacency in direction `1`. -/
def dir₁ (c q : Cell m₁ n₁ m₂ n₂ m₃ n₃) : F2 := adj H₁ c.1 q.1 * if c.2 = q.2 then 1 else 0

/-- Adjacency in direction `2`. -/
def dir₂ (c q : Cell m₁ n₁ m₂ n₂ m₃ n₃) : F2 :=
  adj H₂ c.2.1 q.2.1 * if c.1 = q.1 ∧ c.2.2 = q.2.2 then 1 else 0

/-- Adjacency in direction `3`. -/
def dir₃ (c q : Cell m₁ n₁ m₂ n₂ m₃ n₃) : F2 :=
  adj H₃ c.2.2 q.2.2 * if c.1 = q.1 ∧ c.2.1 = q.2.1 then 1 else 0

/-- The **generator** of the cell `c` (Leverrier–Apers–Vuillot, arXiv:2011.09746; review §4.6,
L617–620): `X` on the qubits adjacent in direction `1`, `Y` in direction `2`, `Z` in
direction `3`; as a symplectic vector, `x = dir₁ + dir₂` and `z = dir₂ + dir₃`. -/
def gen (c : Cell m₁ n₁ m₂ n₂ m₃ n₃) : Symp (Qubit m₁ n₁ m₂ n₂ m₃ n₃) F2 :=
  Symp.mk (fun q => dir₁ H₁ c q.val + dir₂ H₂ c q.val) (fun q => dir₂ H₂ c q.val + dir₃ H₃ c q.val)

/-- The overlap of the generators of `c` and `c'` in the directions `f` and `g`, summed over the
qubits. -/
def overlap (f g : Cell m₁ n₁ m₂ n₂ m₃ n₃ → Cell m₁ n₁ m₂ n₂ m₃ n₃ → F2)
    (c c' : Cell m₁ n₁ m₂ n₂ m₃ n₃) : F2 :=
  ∑ q : Qubit m₁ n₁ m₂ n₂ m₃ n₃, f c q.val * g c' q.val

omit [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂] [DecidableEq m₃]
  [DecidableEq n₃] in
theorem overlap_eq_sum (f g : Cell m₁ n₁ m₂ n₂ m₃ n₃ → Cell m₁ n₁ m₂ n₂ m₃ n₃ → F2)
    (c c' : Cell m₁ n₁ m₂ n₂ m₃ n₃) :
    overlap f g c c' = ∑ q, if parity q = 0 then f c q * g c' q else 0 := by
  rw [overlap, ← Finset.sum_filter]
  exact (Finset.sum_subtype (univ.filter fun q => parity q = 0) (fun q => by simp)
    (fun q => f c q * g c' q)).symm

/-- **Directions `1` and `2` commute**: the overlap of `c` in direction `1` with `c'` in
direction `2`, at the common neighbour `(c'₁, c₂, c₃)`, equals the overlap of `c` in
direction `2` with `c'` in direction `1`, at `(c₁, c'₂, c₃)`. -/
theorem overlap₁₂ (c c' : Cell m₁ n₁ m₂ n₂ m₃ n₃) :
    overlap (dir₁ H₁) (dir₂ H₂) c c' = overlap (dir₂ H₂) (dir₁ H₁) c c' := by
  obtain ⟨a, b, e⟩ := c
  obtain ⟨a', b', e'⟩ := c'
  rw [overlap_eq_sum, overlap_eq_sum, Fintype.sum_eq_single (a', b, e),
    Fintype.sum_eq_single (a, b', e)]
  · simp only [dir₁, dir₂, parity, true_and, and_true, mul_ite, mul_one, mul_zero, ite_true]
    by_cases he : e = e'
    · subst he
      simp only [ite_true]
      by_cases h1 : adj H₁ a a' = 0
      · simp [h1, adj_comm H₁ a' a]
      by_cases h2 : adj H₂ b' b = 0
      · simp [h2, adj_comm H₂ b b']
      have l1 := level_add_level_of_adj_ne_zero H₁ h1
      have l2 := level_add_level_of_adj_ne_zero H₂ h2
      rw [adj_comm H₁ a' a, adj_comm H₂ b b', mul_comm]
      have key : ∀ x y z w v : ZMod 2, x + y = 1 → w + z = 1 →
          (y + z + v = 0 ↔ x + w + v = 0) := by decide
      simp only [key _ _ _ _ _ l1 l2]
    · simp [Ne.symm he]
  · intro q hq
    obtain ⟨x, y, z⟩ := q
    simp only [dir₁, dir₂, Prod.mk.injEq]
    split_ifs <;> simp_all
  · intro q hq
    obtain ⟨x, y, z⟩ := q
    simp only [dir₁, dir₂, Prod.mk.injEq]
    split_ifs <;> simp_all

theorem overlap₁₃ (c c' : Cell m₁ n₁ m₂ n₂ m₃ n₃) :
    overlap (dir₁ H₁) (dir₃ H₃) c c' = overlap (dir₃ H₃) (dir₁ H₁) c c' := by
  obtain ⟨a, b, e⟩ := c
  obtain ⟨a', b', e'⟩ := c'
  rw [overlap_eq_sum, overlap_eq_sum, Fintype.sum_eq_single (a', b, e),
    Fintype.sum_eq_single (a, b, e')]
  · simp only [dir₁, dir₃, parity, true_and, and_true, mul_ite, mul_one, mul_zero, ite_true]
    by_cases hb : b = b'
    · subst hb
      simp only [ite_true]
      by_cases h1 : adj H₁ a a' = 0
      · simp [h1, adj_comm H₁ a' a]
      by_cases h3 : adj H₃ e' e = 0
      · simp [h3, adj_comm H₃ e e']
      have l1 := level_add_level_of_adj_ne_zero H₁ h1
      have l3 := level_add_level_of_adj_ne_zero H₃ h3
      rw [adj_comm H₁ a' a, adj_comm H₃ e e', mul_comm]
      have key : ∀ x x' y z z' : ZMod 2, x + x' = 1 → z' + z = 1 →
          (x' + y + z = 0 ↔ x + y + z' = 0) := by decide
      simp only [key _ _ _ _ _ l1 l3]
    · simp [Ne.symm hb]
  · intro q hq
    obtain ⟨x, y, z⟩ := q
    simp only [dir₁, dir₃, Prod.mk.injEq]
    split_ifs <;> simp_all
  · intro q hq
    obtain ⟨x, y, z⟩ := q
    simp only [dir₁, dir₃, Prod.mk.injEq]
    split_ifs <;> simp_all

theorem overlap₂₃ (c c' : Cell m₁ n₁ m₂ n₂ m₃ n₃) :
    overlap (dir₂ H₂) (dir₃ H₃) c c' = overlap (dir₃ H₃) (dir₂ H₂) c c' := by
  obtain ⟨a, b, e⟩ := c
  obtain ⟨a', b', e'⟩ := c'
  rw [overlap_eq_sum, overlap_eq_sum, Fintype.sum_eq_single (a, b', e),
    Fintype.sum_eq_single (a, b, e')]
  · simp only [dir₂, dir₃, parity, and_true, mul_ite, mul_one, mul_zero, ite_true]
    by_cases ha : a = a'
    · subst ha
      simp only [ite_true]
      by_cases h2 : adj H₂ b b' = 0
      · simp [h2, adj_comm H₂ b' b]
      by_cases h3 : adj H₃ e' e = 0
      · simp [h3, adj_comm H₃ e e']
      have l2 := level_add_level_of_adj_ne_zero H₂ h2
      have l3 := level_add_level_of_adj_ne_zero H₃ h3
      rw [adj_comm H₂ b' b, adj_comm H₃ e e', mul_comm]
      have key : ∀ x y y' z z' : ZMod 2, y + y' = 1 → z' + z = 1 →
          (x + y' + z = 0 ↔ x + y + z' = 0) := by decide
      simp only [key _ _ _ _ _ l2 l3]
    · simp [Ne.symm ha]
  · intro q hq
    obtain ⟨x, y, z⟩ := q
    simp only [dir₂, dir₃]
    split_ifs <;> simp_all
  · intro q hq
    obtain ⟨x, y, z⟩ := q
    simp only [dir₂, dir₃]
    split_ifs <;> simp_all

/-- **The generators commute** (Leverrier–Apers–Vuillot, arXiv:2011.09746; review §4.6,
L617–619): the symplectic form of two generators is `O₂₁ + O₃₁ + O₃₂ − O₁₂ − O₁₃ − O₂₃`, where
`O_{ij}` is the overlap of the first in direction `i` with the second in direction `j`, and
`O_{ij} = O_{ji}`. -/
theorem form_gen (c c' : Cell m₁ n₁ m₂ n₂ m₃ n₃) :
    Symp.form (gen H₁ H₂ H₃ c) (gen H₁ H₂ H₃ c') = 0 := by
  have h12 := overlap₁₂ H₁ H₂ c c'
  have h13 := overlap₁₃ H₁ H₃ c c'
  have h23 := overlap₂₃ H₂ H₃ c c'
  simp only [overlap] at h12 h13 h23
  simp only [gen, Symp.form_mk, dotProduct, add_mul, mul_add, Finset.sum_add_distrib]
  rw [h12, h13, h23]
  ring

variable (m₁ n₁ m₂ n₂ m₃ n₃) in
/-- The classes of the XYZ product code: the span of the generators of the odd cells. -/
def span : Submodule F2 (Symp (Qubit m₁ n₁ m₂ n₂ m₃ n₃) F2) :=
  Submodule.span F2 (Set.range fun c : Check m₁ n₁ m₂ n₂ m₃ n₃ => gen H₁ H₂ H₃ c.val)

theorem isIsotropic_span : Symp.IsIsotropic (span m₁ n₁ m₂ n₂ m₃ n₃ H₁ H₂ H₃) := by
  rw [Symp.IsIsotropic, span, LinearMap.BilinForm.isTotallyIsotropic_span_iff]
  rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
  exact form_gen H₁ H₂ H₃ c.val c'.val

/-- **The XYZ product code** (Leverrier–Apers–Vuillot, arXiv:2011.09746; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.6, L617–620): the stabilizer generated by the generators of the odd
cells, with signs `+1`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/xyz_product> -/
noncomputable def code : StabCode (Qubit m₁ n₁ m₂ n₂ m₃ n₃) :=
  StabCode.ofSigns (isIsotropic_span H₁ H₂ H₃) fun _ => false

theorem hat_code : (code H₁ H₂ H₃).hat = span m₁ n₁ m₂ n₂ m₃ n₃ H₁ H₂ H₃ :=
  StabCode.hat_ofSigns _ _

/-- The number of logical qubits is the number of qubits minus the dimension of the span of
the generators. -/
theorem numLogical_code_add :
    (code H₁ H₂ H₃).numLogical + Module.finrank F2 (span m₁ n₁ m₂ n₂ m₃ n₃ H₁ H₂ H₃) =
      Fintype.card (Qubit m₁ n₁ m₂ n₂ m₃ n₃) := by
  rw [← (code H₁ H₂ H₃).rank_add_numLogical, StabCode.rank, hat_code, add_comm]

omit [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂] [DecidableEq m₃]
  [DecidableEq n₃] in
variable (m₁ n₁ m₂ n₂ m₃ n₃) in
/-- **The number of physical qubits** of the XYZ product:
`n₁n₂n₃ + n₁m₂m₃ + m₁n₂m₃ + m₁m₂n₃`, one for each cell with an even number of check
coordinates. -/
theorem card_qubit : Fintype.card (Qubit m₁ n₁ m₂ n₂ m₃ n₃) =
    Fintype.card n₁ * Fintype.card n₂ * Fintype.card n₃ +
      Fintype.card n₁ * Fintype.card m₂ * Fintype.card m₃ +
      Fintype.card m₁ * Fintype.card n₂ * Fintype.card m₃ +
      Fintype.card m₁ * Fintype.card m₂ * Fintype.card n₃ := by
  rw [Fintype.card_subtype, Finset.card_filter]
  have h2 : (1 + 1 : ZMod 2) = 0 := rfl
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, parity, level, h2]
  ring

/-! ### The Chamon code -/

/-- **The Chamon code** (Chamon, PRL 94 (2005) 040402; Bravyi–Leemhuis–Terhal,
arXiv:1006.4871; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.6, L623): the XYZ product of the
cyclic repetition codes of lengths `L₁, L₂, L₃ ≥ 2`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/chamon> -/
noncomputable def chamon (L₁ L₂ L₃ : ℕ) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    StabCode (Qubit (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) :=
  code (ringRepCheck L₁ h₁) (ringRepCheck L₂ h₂) (ringRepCheck L₃ h₃)

/-- The Chamon code has `4 L₁ L₂ L₃` qubits, the even sites of the `2L₁ × 2L₂ × 2L₃` torus. -/
theorem card_qubit_chamon (L₁ L₂ L₃ : ℕ) :
    Fintype.card (Qubit (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) =
      4 * (L₁ * L₂ * L₃) := by
  rw [card_qubit]
  simp only [Fintype.card_fin]
  ring

end XYZProduct
