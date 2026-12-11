/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicFactories
import FTQCLean.Codes.Quantum.ReedMuller

/-!
# Triorthogonal punctured Reed–Muller codes with transversal `T†`

For `1 ≤ r` and `3r < m`, puncture the Reed–Muller code `R(r, m)` at the origin and take

* the all-ones word as the single logical row (`G₁`), of weight `2^m - 1`;
* the monomials `x_S` with `1 ≤ |S| ≤ r` as stabilizer rows (`G₀`), of weight `2^{m - |S|}`.

A product of rows is the monomial of the union of their variable sets, of weight `2^{m - |U|}`
when `U ≠ ∅`. As `|U| ≤ 3r < m` this is even, so the matrix is triorthogonal
(`PuncturedRMTriorthogonal.triorthogonal`). It encodes one logical qubit in `2^m - 1` physical
qubits.

The stabilizer weights `2^{m - |S|}` are divisible by `8` and the pairwise overlaps by `4`, and the
logical weight is `2^m - 1 ≡ 7 (mod 8)`. Hence transversal `T` on every qubit acts as logical
`T†` (`PuncturedRMTriorthogonal.transversalT_logical`). For `(r, m) = (1, 4)` this is the
`[[15, 1, 3]]` quantum Reed–Muller code used in 15-to-1 distillation.

## References

* S. Bravyi and J. Haah, *Magic-state distillation with low overhead*, PRA 86, 052329 (2012).
* E. Knill, R. Laflamme and W. Zurek, *Threshold accuracy for quantum computation*,
  arXiv:quant-ph/9610011 (1996).
* J. T. Anderson, G. Duclos-Cianci and D. Poulin, *Fault-tolerant conversion between the Steane
  and Reed-Muller quantum codes*, PRL 113, 080501 (2014).
-/

open Finset Matrix Module

namespace PuncturedRMTriorthogonal

/-- The `2^m - 1` qubits: the nonzero points of `𝔽₂^m`. -/
abbrev Qubit (m : ℕ) := {x : Fin m → ZMod 2 // x ≠ 0}

/-- Labels of the stabilizer rows: the variable sets `S` with `1 ≤ |S| ≤ r`. -/
abbrev StabIdx (m r : ℕ) := {S : Finset (Fin m) // S.Nonempty ∧ #S ≤ r}

variable {m r : ℕ}

theorem card_qubit (m : ℕ) : Fintype.card (Qubit m) + 1 = 2 ^ m := card_ne_zero_fin_fun m

/-- Puncturing at the origin keeps the weight of a word vanishing there. -/
theorem hammingNorm_subtype_of_zero (f : (Fin m → ZMod 2) → ZMod 2) (h0 : f 0 = 0) :
    hammingNorm (fun x : Qubit m => f x.1) = hammingNorm f := by
  classical
  unfold hammingNorm
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨⟨y, fun h => hy (by rw [h]; exact h0)⟩, hy, rfl⟩

/-- A punctured monomial in a nonempty set `U` of variables has weight `2^{m - |U|}`. -/
theorem hammingNorm_puncturedMonomial {U : Finset (Fin m)} (hU : U.Nonempty) :
    hammingNorm (puncturedMonomial U) = 2 ^ (m - #U) := by
  have h0 : reedMullerMonomial U 0 = 0 := by
    obtain ⟨i, hi⟩ := hU
    exact Finset.prod_eq_zero hi rfl
  have h := hammingNorm_reedMullerMonomial U
  have hle : #U ≤ m := (card_le_univ U).trans_eq (Fintype.card_fin m)
  rw [show puncturedMonomial U = fun x : Qubit m => reedMullerMonomial U x.1 from rfl,
    hammingNorm_subtype_of_zero _ h0]
  rw [show 2 ^ m = 2 ^ (m - #U) * 2 ^ #U by rw [← pow_add, Nat.sub_add_cancel hle]] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

theorem two_pow_dvd_hammingNorm_puncturedMonomial {U : Finset (Fin m)} (hU : U.Nonempty)
    {j : ℕ} (hj : #U + j ≤ m) : 2 ^ j ∣ hammingNorm (puncturedMonomial U) := by
  rw [hammingNorm_puncturedMonomial hU]
  exact pow_dvd_pow 2 (by omega)

theorem puncturedMonomial_mul (S T : Finset (Fin m)) :
    puncturedMonomial S * puncturedMonomial T = puncturedMonomial (S ∪ T) := by
  funext x
  exact congrFun (reedMullerMonomial_mul S T) x.1

theorem puncturedMonomial_mul_apply (S T : Finset (Fin m)) (x : Qubit m) :
    puncturedMonomial S x * puncturedMonomial T x = puncturedMonomial (S ∪ T) x :=
  congrFun (puncturedMonomial_mul S T) x

/-! ### The triorthogonal matrix -/

variable (m r) in
/-- The logical row: the all-ones word, i.e. the empty monomial. -/
def G₁ : Matrix Unit (Qubit m) F2 := fun _ => puncturedMonomial ∅

variable (m r) in
/-- The stabilizer rows: the monomials of degree `1, …, r`. -/
def G₀ : Matrix (StabIdx m r) (Qubit m) F2 := fun S => puncturedMonomial S.1

/-- The variable set of a row. -/
def rowSet : Unit ⊕ StabIdx m r → Finset (Fin m)
  | Sum.inl _ => ∅
  | Sum.inr S => S.1

theorem row_eq (a : Unit ⊕ StabIdx m r) :
    Sum.elim (G₁ m).row (G₀ m r).row a = puncturedMonomial (rowSet a) := by
  cases a <;> rfl

theorem card_rowSet_le (a : Unit ⊕ StabIdx m r) : #(rowSet a) ≤ r := by
  cases a with
  | inl _ => simp [rowSet]
  | inr S => exact S.2.2

theorem rowSet_nonempty_of_ne {a b : Unit ⊕ StabIdx m r} (hab : a ≠ b) :
    (rowSet a ∪ rowSet b).Nonempty := by
  cases a with
  | inl u =>
    cases b with
    | inl v => exact absurd (by rw [Subsingleton.elim u v]) hab
    | inr T => exact T.2.1.mono subset_union_right
  | inr S => exact S.2.1.mono subset_union_left

theorem hammingNorm_logical : hammingNorm ((G₁ m).row ()) = 2 ^ m - 1 := by
  classical
  have h : (G₁ m).row () = fun _ => 1 := by
    funext x
    simp [G₁, Matrix.row]
  rw [h]
  have hc := card_qubit m
  have : hammingNorm (fun _ : Qubit m => (1 : F2)) = Fintype.card (Qubit m) := by
    simp [hammingNorm]
  omega

/-- The quantum code: `2^m - 1` physical qubits. -/
theorem card_qubit_eq : Fintype.card (Qubit m) = 2 ^ m - 1 := by
  have := card_qubit m
  omega

variable (hr : 1 ≤ r) (hm : 3 * r < m)
include hr hm

omit hr in
theorem linearIndependent_rows : LinearIndependent F2 (Sum.elim (G₁ m).row (G₀ m r).row) := by
  let f : Unit ⊕ StabIdx m r → {S : Finset (Fin m) // #S < m} := fun a =>
    ⟨rowSet a, by have := card_rowSet_le a; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h : rowSet a = rowSet b := congrArg Subtype.val hab
    cases a with
    | inl u =>
      cases b with
      | inl v => rw [Subsingleton.elim u v]
      | inr T => exact absurd h.symm T.2.1.ne_empty
    | inr S =>
      cases b with
      | inl v => exact absurd h S.2.1.ne_empty
      | inr T => exact congrArg Sum.inr (Subtype.ext h)
  have heq : Sum.elim (G₁ m).row (G₀ m r).row =
      (fun S : {S : Finset (Fin m) // #S < m} => puncturedMonomial S.1) ∘ f := by
    funext a
    exact row_eq a
  rw [heq]
  exact (linearIndependent_puncturedMonomial_lt m).comp f hf

omit hr in
/-- Products of two distinct rows have even weight. -/
theorem even_pairwise {a b : Unit ⊕ StabIdx m r} (hab : a ≠ b) :
    2 ∣ hammingNorm (fun q => Sum.elim (G₁ m).row (G₀ m r).row a q *
      Sum.elim (G₁ m).row (G₀ m r).row b q) := by
  simp only [row_eq, puncturedMonomial_mul_apply]
  have := card_union_le (rowSet a) (rowSet b)
  have := card_rowSet_le a
  have := card_rowSet_le b
  have h := two_pow_dvd_hammingNorm_puncturedMonomial (j := 1)
    (rowSet_nonempty_of_ne hab) (by omega)
  rw [pow_one] at h
  exact h

omit hr in
/-- Products of three distinct rows have even weight. -/
theorem even_triple {a b c : Unit ⊕ StabIdx m r} (hab : a ≠ b) :
    2 ∣ hammingNorm (fun q => Sum.elim (G₁ m).row (G₀ m r).row a q *
      Sum.elim (G₁ m).row (G₀ m r).row b q * Sum.elim (G₁ m).row (G₀ m r).row c q) := by
  simp only [row_eq, puncturedMonomial_mul_apply]
  have := card_union_le (rowSet a ∪ rowSet b) (rowSet c)
  have := card_union_le (rowSet a) (rowSet b)
  have := card_rowSet_le a
  have := card_rowSet_le b
  have := card_rowSet_le c
  have hU : (rowSet a ∪ rowSet b ∪ rowSet c).Nonempty :=
    (rowSet_nonempty_of_ne hab).mono subset_union_left
  have h := two_pow_dvd_hammingNorm_puncturedMonomial (j := 1) hU (by omega)
  rw [pow_one] at h
  exact h

/-- The punctured Reed–Muller triorthogonal matrix, for `1 ≤ r` and `3r < m`. -/
def triorthogonal : TriorthogonalMatrix Unit (StabIdx m r) (Qubit m) where
  G₁ := G₁ m
  G₀ := G₀ m r
  linearIndependent := linearIndependent_rows hm
  even_stabilizer_weight S := by
    have := S.2.2
    have h := two_pow_dvd_hammingNorm_puncturedMonomial (j := 1) S.2.1 (by omega)
    rw [pow_one] at h
    exact h
  odd_logical_weight _ := by
    rw [hammingNorm_logical]
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hk, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  even_pairwise_overlap _ _ hab := even_pairwise hm hab
  even_triple_overlap _ _ _ hab _ _ := even_triple hm hab

/-- The quantum code encodes one logical qubit. -/
theorem numLogical : (triorthogonal hr hm).toCSSCode.toStabCode.numLogical = 1 := by
  rw [TriorthogonalMatrix.numLogical_eq, Fintype.card_unit]

/-- Transversal `T` on every qubit is stabilizer balanced. -/
theorem isStabilizerBalanced : (triorthogonal hr hm).IsStabilizerBalanced (fun _ => true) := by
  refine TriorthogonalMatrix.isStabilizerBalanced_true_of_dvd _ (fun S => ?_)
    (fun S₁ S₂ hne => ?_) (fun _ S => ?_)
  · exact two_pow_dvd_hammingNorm_puncturedMonomial (j := 3) S.2.1 (by have := S.2.2; omega)
  · change 4 ∣ hammingNorm (fun q => puncturedMonomial S₁.1 q * puncturedMonomial S₂.1 q)
    simp only [puncturedMonomial_mul_apply]
    refine two_pow_dvd_hammingNorm_puncturedMonomial (j := 2)
      (S₁.2.1.mono subset_union_left) ?_
    have := card_union_le S₁.1 S₂.1
    have := S₁.2.2
    have := S₂.2.2
    omega
  · change 4 ∣ hammingNorm (fun q => puncturedMonomial ∅ q * puncturedMonomial S.1 q)
    simp only [puncturedMonomial_mul_apply, empty_union]
    exact two_pow_dvd_hammingNorm_puncturedMonomial (j := 2) S.2.1 (by have := S.2.2; omega)

/-- Uniform transversal `T` is a pure logical `T†`: the logical row has weight `7 (mod 8)`. -/
theorem isPureLogicalTDag : (triorthogonal hr hm).IsPureLogicalTDag (fun _ => true) where
  toIsStabilizerBalanced := isStabilizerBalanced hr hm
  logical_seven _ := by
    rw [signedWeight_true, Int.cast_natCast]
    change ((hammingNorm ((G₁ m).row ()) : ℕ) : ZMod 8) = 7
    rw [hammingNorm_logical]
    obtain ⟨k, hk⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    rw [hk, pow_add]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [Nat.cast_sub (by omega), Nat.cast_mul]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [show (2 : ZMod 8) ^ 3 = 0 by decide, mul_zero, zero_sub]
    decide
  logical_pair_zero j₁ j₂ h := absurd (Subsingleton.elim j₁ j₂) h

/-- **Transversal `T` implements logical `T†`** on the punctured Reed–Muller triorthogonal code,
up to a global phase. -/
theorem transversalT_logical (a : Unit → F2) :
    Clifford.transversalSignedT (fun _ : Qubit m => true) *ᵥ (triorthogonal hr hm).logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle (fun _ : Qubit m => true) : ℂ) * Complex.I) *
        Complex.exp (-(hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        (triorthogonal hr hm).logicalBasis a :=
  (triorthogonal hr hm).transversalTDag_logical (isPureLogicalTDag hr hm) a

end PuncturedRMTriorthogonal
