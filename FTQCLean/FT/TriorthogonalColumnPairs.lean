/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.TriorthogonalLitinski

/-!
# The Clifford correction of a semi-triorthogonal matrix by column pairs

Litinski (*A Game of Surface Codes*, arXiv:1808.02892, §3.2, after eq. `semitriorth1`): a
semi-triorthogonal matrix, whose rows satisfy the conditions of eq. `triorth` only modulo `2`,
can be made triorthogonal modulo `8`, `4` and `2` by adding columns, and "since the additional
columns come in pairs, this Clifford correction always consists of `Z`-type π/4 rotations".

* `appendPairs G C`: the columns of `G` followed by each column of `C` twice; the counts
  `weight`, `overlap` and `overlap3` grow by twice those of `C` (`weight_appendPairs`,
  `overlap_appendPairs`, `overlap3_appendPairs`).
* `exists_appendPairs_isTriorthogonal842`: **every** semi-triorthogonal matrix with rows
  `Fin m` becomes triorthogonal mod 8/4/2 after appending a suitable family of column pairs.
  The construction (`corr`): one pair with support `{a, b}` for each pair of rows `a < b`
  whose overlap is `2 mod 4`, then up to three pairs with support `{a}` for each row `a`, to
  bring its weight to `0 mod 8`.
* `rot_pair_mul_encodeMat`: two equal columns `j ≠ j'` contribute the two π/8 rotations
  `(Z_j)_{π/8} (Z_{j'})_{π/8}` after the encoding, which equal the single `Z`-type π/4
  rotation `(Z(c))_{π/4}` about the common column `c` before it; a π/4 rotation about a Pauli
  operator is a Clifford operation.

Source: D. Litinski, *A Game of Surface Codes: large-scale quantum computing with lattice
surgery*, Quantum 3 (2019) 128, arXiv:1808.02892, §3.2, eqs. `triorth`, `semitriorth1`,
`semitriorth2`, and the paragraph after them; S. Bravyi, J. Haah, arXiv:1209.2426.
-/

open Matrix

namespace LitinskiTriorthogonal

section Append

variable {ρ ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The columns of `G` followed by each column of `C` twice. -/
def appendPairs (G : ρ → ι → F2) (C : ρ → κ → F2) : ρ → ι ⊕ (κ ⊕ κ) → F2 :=
  fun a => Sum.elim (G a) (Sum.elim (C a) (C a))

theorem weight_appendPairs (G : ρ → ι → F2) (C : ρ → κ → F2) (a : ρ) :
    weight (appendPairs G C) a = weight G a + 2 * weight C a := by
  simp only [weight, appendPairs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

theorem overlap_appendPairs (G : ρ → ι → F2) (C : ρ → κ → F2) (a b : ρ) :
    overlap (appendPairs G C) a b = overlap G a b + 2 * overlap C a b := by
  simp only [overlap, appendPairs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

theorem overlap3_appendPairs (G : ρ → ι → F2) (C : ρ → κ → F2) (a b c : ρ) :
    overlap3 (appendPairs G C) a b c = overlap3 G a b c + 2 * overlap3 C a b c := by
  simp only [overlap3, appendPairs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

end Append

section Correction

variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- The pair of rows `a < b` receives a correction pair: their overlap is `2 mod 4`. -/
def PairOn (G : Fin m → ι → F2) (p : Fin m × Fin m) : Prop :=
  p.1 < p.2 ∧ overlap G p.1 p.2 / 2 % 2 = 1

instance (G : Fin m → ι → F2) (p : Fin m × Fin m) : Decidable (PairOn G p) := by
  unfold PairOn; infer_instance

/-- The number of correction pairs `{a, b}` containing the row `x`. -/
def pairCount (G : Fin m → ι → F2) (x : Fin m) : ℕ :=
  ∑ p : Fin m × Fin m, if PairOn G p ∧ (x = p.1 ∨ x = p.2) then 1 else 0

/-- The number of correction pairs `{x}` for the row `x`, in `0, …, 3`. -/
def need (G : Fin m → ι → F2) (x : Fin m) : ℕ :=
  (4 - (weight G x / 2 + pairCount G x) % 4) % 4

/-- The correction columns: one column with support `{a, b}` for each pair of rows in
`PairOn`, and `need G x` columns with support `{x}` for each row `x` (the other columns are
zero). Each is appended twice by `appendPairs`. -/
def corr (G : Fin m → ι → F2) : Fin m → (Fin m × Fin m) ⊕ (Fin m × Fin 3) → F2 := fun x =>
  Sum.elim (fun p => if PairOn G p ∧ (x = p.1 ∨ x = p.2) then 1 else 0)
    (fun zi => if zi.1 = x ∧ zi.2.val < need G x then 1 else 0)

theorem val_ite (c : Prop) [Decidable c] : ((if c then 1 else 0 : F2)).val = if c then 1 else 0 :=
  by split_ifs <;> rfl

theorem sum_fin_three_lt {k : ℕ} (hk : k < 4) :
    (∑ i : Fin 3, if i.val < k then 1 else 0) = k := by
  interval_cases k <;> decide

theorem need_lt (G : Fin m → ι → F2) (x : Fin m) : need G x < 4 := Nat.mod_lt _ (by norm_num)

theorem weight_corr (G : Fin m → ι → F2) (x : Fin m) :
    weight (corr G) x = pairCount G x + need G x := by
  simp only [weight, corr, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, val_ite,
    pairCount, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single x]
  · simp only [true_and]
    exact sum_fin_three_lt (need_lt G x)
  · intro z _ hz
    simp [hz]
  · simp

theorem overlap_corr_self (G : Fin m → ι → F2) (x : Fin m) :
    overlap (corr G) x x = weight (corr G) x := by
  simp only [overlap, weight]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (show ∀ b : F2, b = 0 ∨ b = 1 by decide) (corr G x j) with h | h <;> rw [h] <;> rfl

theorem overlap_corr_of_ne (G : Fin m → ι → F2) {x y : Fin m} (hxy : x ≠ y) :
    overlap (corr G) x y =
      (if PairOn G (x, y) then 1 else 0) + if PairOn G (y, x) then 1 else 0 := by
  simp only [overlap, corr, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, val_ite,
    ite_zero_mul_ite_zero, mul_one]
  have h2 : ∀ zi : Fin m × Fin 3,
      ¬ ((zi.1 = x ∧ zi.2.val < need G x) ∧ zi.1 = y ∧ zi.2.val < need G y) :=
    fun zi h => hxy (h.1.1.symm.trans h.2.1)
  simp only [h2, ite_false, Finset.sum_const_zero, add_zero]
  have hiff : ∀ p : Fin m × Fin m,
      ((PairOn G p ∧ (x = p.1 ∨ x = p.2)) ∧ PairOn G p ∧ (y = p.1 ∨ y = p.2)) ↔
        (p = (x, y) ∧ PairOn G (x, y)) ∨ (p = (y, x) ∧ PairOn G (y, x)) := by
    rintro ⟨a, b⟩
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hp, hx⟩, -, hy⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl ⟨⟨rfl, rfl⟩, hp⟩
      · exact Or.inr ⟨⟨rfl, rfl⟩, hp⟩
      · exact absurd rfl hxy
    · rintro (⟨⟨rfl, rfl⟩, hp⟩ | ⟨⟨rfl, rfl⟩, hp⟩)
      · exact ⟨⟨hp, Or.inl rfl⟩, hp, Or.inr rfl⟩
      · exact ⟨⟨hp, Or.inr rfl⟩, hp, Or.inl rfl⟩
  have hne : (x, y) ≠ (y, x) := fun h => hxy (Prod.mk.inj h).1
  rw [Finset.sum_congr rfl fun p _ => if_congr (hiff p) rfl rfl]
  rw [Finset.sum_eq_add (x, y) (y, x) hne]
  · simp [hne, hne.symm]
  · intro p _ hp
    simp [hp.1, hp.2]
  · simp
  · simp

theorem overlap_comm (G : Fin m → ι → F2) (a b : Fin m) : overlap G a b = overlap G b a := by
  simp only [overlap, mul_comm]

theorem overlap_self (G : Fin m → ι → F2) (a : Fin m) : overlap G a a = weight G a := by
  simp only [overlap, weight]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (show ∀ b : F2, b = 0 ∨ b = 1 by decide) (G a j) with h | h <;> rw [h] <;> rfl

/-- **The Clifford correction by column pairs** (Litinski, arXiv:1808.02892, §3.2, after
eq. `semitriorth1`): every semi-triorthogonal matrix becomes triorthogonal modulo `8`, `4` and
`2` after appending each column of a suitable matrix twice. -/
theorem exists_appendPairs_isTriorthogonal842 {G : Fin m → ι → F2}
    (hG : IsSemiTriorthogonal G) :
    ∃ (κ : Type) (_ : Fintype κ) (C : Fin m → κ → F2),
      IsTriorthogonal842 (appendPairs G C) := by
  refine ⟨_, inferInstance, corr G, ?_, ?_, ?_⟩
  · intro x
    rw [weight_appendPairs, weight_corr]
    have h2 := hG.1 x
    have hn : need G x = (4 - (weight G x / 2 + pairCount G x) % 4) % 4 := rfl
    omega
  · intro x y
    rw [overlap_appendPairs]
    by_cases hxy : x = y
    · subst hxy
      rw [overlap_corr_self, weight_corr, overlap_self]
      have h2 := hG.1 x
      have hn : need G x = (4 - (weight G x / 2 + pairCount G x) % 4) % 4 := rfl
      omega
    · rw [overlap_corr_of_ne G hxy]
      have h2 := hG.2.1 x y
      have hc := overlap_comm G x y
      simp only [PairOn]
      rcases lt_trichotomy x y with h | h | h
      · simp only [h, true_and, not_lt.2 h.le, false_and, ite_false, add_zero]
        split_ifs <;> omega
      · exact absurd h hxy
      · simp only [h, true_and, not_lt.2 h.le, false_and, ite_false, zero_add]
        split_ifs <;> omega
  · intro a b c
    rw [overlap3_appendPairs]
    exact dvd_add (hG.2.2 a b c) (dvd_mul_right 2 _)

end Correction

section Rotations

open Pauli PauliRotationCalculus TriorthogonalRotations

variable {ρ ι : Type} [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

theorem toMatrix_ofZ_mul_self (c : ρ → F2) :
    toMatrix (GenPauli.ofZ c : Pauli ρ) * toMatrix (GenPauli.ofZ c : Pauli ρ) = 1 := by
  rw [← map_mul, ← GenPauli.ofZ_add, show c + c = 0 by funext i; exact CharTwo.add_self_eq_zero _]
  exact map_one _

/-- **A column pair is a `Z`-type π/4 rotation** (Litinski, arXiv:1808.02892, §3.2: "since the
additional columns come in pairs, this Clifford correction always consists of `Z`-type π/4
rotations"). If the columns `j` and `j'` of `M` are equal to `c`, the two π/8 rotations on the
qubits `j` and `j'` after the encoding equal the π/4 rotation `(Z(c))_{π/4}` before it. -/
theorem rot_pair_mul_encodeMat (M : Matrix ρ ι F2) {j j' : ι} (h : ∀ a, M a j = M a j') :
    rot (Real.pi / 8) (toMatrix (Z j)) * rot (Real.pi / 8) (toMatrix (Z j')) * encodeMat M =
      encodeMat M * rot (Real.pi / 4) (toMatrix (GenPauli.ofZ (fun a ↦ M a j) : Pauli ρ)) := by
  have hcol : (fun a ↦ M a j') = fun a ↦ M a j := funext fun a => (h a).symm
  rw [Matrix.mul_assoc, rot_Z_mul_encodeMat, ← Matrix.mul_assoc, rot_Z_mul_encodeMat,
    Matrix.mul_assoc, hcol, rot_mul_rot (toMatrix_ofZ_mul_self _)]
  congr 3
  ring

end Rotations

end LitinskiTriorthogonal
