/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicFactories
import FTQCLean.Codes.Quantum.ReedMuller
import FTQCLean.Classical.ReedMuller.McEliece

/-!
# Triorthogonal punctured Reed–Muller codes with transversal `T†`

For `1 ≤ r` and `3r < m`, puncture the Reed–Muller code `R(r, m)` at the origin and take

* the all-ones word as the single logical row (`G₁`), of weight `2^m - 1`;
* the monomials `x_S` with `1 ≤ |S| ≤ r` as stabilizer rows (`G₀`), of weight `2^{m - |S|}`.

A product of rows is the monomial of the union of their variable sets, of weight `2^{m - |U|}`
when `U ≠ ∅`. As `|U| ≤ 3r < m` this is even, so the matrix is triorthogonal
(`PuncturedRMTriorthogonal.triorthogonal`). It encodes one logical qubit in `2^m - 1` physical
qubits and has distance exactly `2^{r+1} - 1` (`PuncturedRMTriorthogonal.distance_eq`). The
logical candidates are the punctured Reed–Muller codes `R*(r, m)` and `R*(m - r - 1, m)`
(`PuncturedRMTriorthogonal.le_hammingNorm_puncturedReedMuller`), and the complemented monomials
`∏_{i ∈ S} (1 + x_i)` attain the `X`- and `Z`-distances `2^{m-r} - 1` and `2^{r+1} - 1`.

The stabilizer weights `2^{m - |S|}` are divisible by `8` and the pairwise overlaps by `4`, and the
logical weight is `2^m - 1 ≡ 7 (mod 8)`. Hence transversal `T` on every qubit acts as logical
`T†` (`PuncturedRMTriorthogonal.transversalT_logical`). For `(r, m) = (1, 4)` this is the
`[[15, 1, 3]]` quantum Reed–Muller code used in 15-to-1 distillation.

**Distillation.** For any CSS code with `Z`-distance at least `d`, a round of distillation with
input error rate `p ≤ 1/(2n)` outputs error rate at most `2 (n choose d) p^d`
(`CSSCode.postSelectedErr_le_of_zDistGE`). For this family that is order `2^{r+1} - 1`
suppression (`PuncturedRMTriorthogonal.postSelectedErr_le`).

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
    hammingNorm (fun x : Qubit m => f x.val) = hammingNorm f := by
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
  rw [show puncturedMonomial U = fun x : Qubit m => reedMullerMonomial U x.val from rfl,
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
  exact congrFun (reedMullerMonomial_mul S T) x.val

theorem puncturedMonomial_mul_apply (S T : Finset (Fin m)) (x : Qubit m) :
    puncturedMonomial S x * puncturedMonomial T x = puncturedMonomial (S ∪ T) x :=
  congrFun (puncturedMonomial_mul S T) x

/-- Puncturing at the origin loses at most one unit of weight. -/
theorem hammingNorm_le_puncture_add_one (f : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm f ≤ hammingNorm (fun x : Qubit m => f x.val) + 1 := by
  classical
  unfold hammingNorm
  calc #({y | f y ≠ 0} : Finset _)
      ≤ #(insert 0 (({x | f x.val ≠ 0} : Finset (Qubit m)).map (
          Function.Embedding.subtype _))) := by
        refine card_le_card fun y hy => ?_
        rw [mem_insert, mem_map]
        by_cases h0 : y = 0
        · exact Or.inl h0
        · exact Or.inr ⟨⟨y, h0⟩, by simpa using hy, rfl⟩
    _ ≤ _ := by rw [← card_map (Function.Embedding.subtype _)]; exact card_insert_le _ _

/-- **Distance of punctured Reed–Muller codes**: a nonzero word of `R*(s, m)` has weight at least
`2^{m - s} - 1`. -/
theorem le_hammingNorm_puncturedReedMuller {s : ℕ} {c : Qubit m → ZMod 2}
    (hc : c ∈ puncturedReedMuller s m) (hc0 : c ≠ 0) : 2 ^ (m - s) - 1 ≤ hammingNorm c := by
  obtain ⟨f, hf, rfl⟩ := LinearCode.mem_restrict.1 hc
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hc0 rfl
  have h1 := (LinearCode.natCast_le_minDist_iff _).1 (pow_le_minDist_reedMuller m s) f hf hf0
  have h2 := hammingNorm_le_puncture_add_one f
  change 2 ^ (m - s) - 1 ≤ hammingNorm (fun x : Qubit m => f x.val)
  omega

/-- If the word does not vanish at the origin, puncturing loses exactly one unit of weight. -/
theorem hammingNorm_eq_puncture_add_one (f : (Fin m → ZMod 2) → ZMod 2) (h0 : f 0 ≠ 0) :
    hammingNorm f = hammingNorm (fun x : Qubit m => f x.val) + 1 := by
  classical
  unfold hammingNorm
  have : ({y | f y ≠ 0} : Finset _) =
      insert 0 (({x | f x.val ≠ 0} : Finset (Qubit m)).map (Function.Embedding.subtype _)) := by
    ext y
    rw [mem_insert, mem_map, mem_filter]
    by_cases hy : y = 0
    · subst hy
      simp [h0]
    · simp only [mem_univ, true_and, hy, false_or]
      constructor
      · intro h
        exact ⟨⟨y, hy⟩, by simpa using h, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
  rw [this, card_insert_of_notMem, card_map]
  rw [mem_map]
  rintro ⟨x, _, hx⟩
  exact x.property hx

/-- A Hamming weight is invariant under a permutation of the coordinates. -/
theorem hammingNorm_comp_equiv {α : Type*} [Fintype α] (f : α → ZMod 2) (e : α ≃ α) :
    hammingNorm (f ∘ e) = hammingNorm f := by
  classical
  unfold hammingNorm
  rw [← card_map e.toEmbedding]
  congr 1
  ext y
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.comp_apply,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨e.symm y, by simpa using hy, by simp⟩

/-- The complemented monomial `∏_{i ∈ S} (1 + x_i)`, the indicator of `{x : x_i = 0, i ∈ S}`. -/
def coMonomial (S : Finset (Fin m)) : (Fin m → ZMod 2) → ZMod 2 := fun x => ∏ i ∈ S, (1 + x i)

theorem coMonomial_eq (S : Finset (Fin m)) :
    coMonomial S = reedMullerMonomial S ∘ Equiv.addRight 1 := by
  funext x
  simp only [coMonomial, Function.comp_apply, Equiv.coe_addRight, reedMullerMonomial_apply,
    Pi.add_apply, Pi.one_apply, add_comm]

theorem hammingNorm_coMonomial (S : Finset (Fin m)) :
    hammingNorm (coMonomial S) = 2 ^ (m - #S) := by
  have h := hammingNorm_reedMullerMonomial S
  have hle : #S ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
  rw [coMonomial_eq, hammingNorm_comp_equiv]
  rw [show 2 ^ m = 2 ^ (m - #S) * 2 ^ #S by rw [← pow_add, Nat.sub_add_cancel hle]] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

theorem coMonomial_zero (S : Finset (Fin m)) : coMonomial S 0 = 1 := by
  simp [coMonomial]

theorem coMonomial_mem_reedMuller (S : Finset (Fin m)) : coMonomial S ∈ reedMuller #S m := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : coMonomial (∅ : Finset (Fin m)) = 1 := by funext x; simp [coMonomial]
    rw [this]
    exact one_mem_reedMuller 0 m
  | insert a S ha ih =>
    have h1 : (1 + reedMullerMonomial {a} : (Fin m → ZMod 2) → ZMod 2) ∈ reedMuller 1 m :=
      Submodule.add_mem _ (one_mem_reedMuller 1 m)
        (reedMullerMonomial_mem_reedMuller (by simp))
    have heq : coMonomial (insert a S) = (1 + reedMullerMonomial {a}) * coMonomial S := by
      funext x
      simp only [coMonomial, prod_insert ha, Pi.mul_apply, Pi.add_apply, Pi.one_apply,
        reedMullerMonomial_singleton]
    rw [heq, card_insert_of_notMem ha, add_comm]
    exact ReedMuller.mul_mem_reedMuller h1 ih

/-- A word of `R*(s, m)⁰` extends to a word of `R(s, m)` vanishing at the origin. -/
theorem exists_of_mem_puncturedReedMullerEven {s : ℕ} {c : Qubit m → ZMod 2}
    (hc : c ∈ puncturedReedMullerEven s m) :
    ∃ g ∈ reedMuller s m, g 0 = 0 ∧ c = fun x : Qubit m => g x.val := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, ⟨h1, h2⟩, rfl⟩ := hx
    refine ⟨reedMullerMonomial S, reedMullerMonomial_mem_reedMuller h2, ?_, rfl⟩
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #S)
    exact Finset.prod_eq_zero hi rfl
  | zero => exact ⟨0, Submodule.zero_mem _, rfl, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, hg0, rfl⟩ := hx
    obtain ⟨g', hg', hg0', rfl⟩ := hy
    exact ⟨g + g', Submodule.add_mem _ hg hg', by simp [hg0, hg0'], rfl⟩
  | smul a x _ hx =>
    obtain ⟨g, hg, hg0, rfl⟩ := hx
    exact ⟨a • g, Submodule.smul_mem _ a hg, by simp [hg0], rfl⟩

/-- The punctured complemented monomial lies in `R*(s, m)` for `|S| ≤ s`. -/
theorem puncture_coMonomial_mem {s : ℕ} {S : Finset (Fin m)} (hS : #S ≤ s) :
    (fun x : Qubit m => coMonomial S x.val) ∈ puncturedReedMuller s m :=
  LinearCode.mem_restrict.2 ⟨_, reedMuller_mono hS m (coMonomial_mem_reedMuller S), rfl⟩

/-- ... but not in `R*(s, m)⁰` when `s < m`. -/
theorem puncture_coMonomial_notMem {s : ℕ} (hs : s < m) {S : Finset (Fin m)} (hS : #S ≤ s) :
    (fun x : Qubit m => coMonomial S x.val) ∉ puncturedReedMullerEven s m := by
  intro h
  obtain ⟨g, hg, hg0, hcg⟩ := exists_of_mem_puncturedReedMullerEven h
  set d := coMonomial S - g
  have hd : d ∈ reedMuller s m :=
    Submodule.sub_mem _ (reedMuller_mono hS m (coMonomial_mem_reedMuller S)) hg
  have hd0 : d 0 = 1 := by simp [d, coMonomial_zero, hg0]
  have hdx : (fun x : Qubit m => d x.val) = 0 := by
    funext x
    have := congrFun hcg x
    simp only [d, Pi.sub_apply, Pi.zero_apply]
    rw [this, sub_self]
  have hw := hammingNorm_eq_puncture_add_one d (by rw [hd0]; exact one_ne_zero)
  rw [hdx, hammingNorm_zero] at hw
  have hne : d ≠ 0 := fun h => by rw [h] at hd0; exact zero_ne_one hd0
  have h1 := (LinearCode.natCast_le_minDist_iff _).1 (pow_le_minDist_reedMuller m s) d hd hne
  have h2 : 2 ≤ 2 ^ (m - s) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem hammingNorm_puncture_coMonomial (S : Finset (Fin m)) :
    hammingNorm (fun x : Qubit m => coMonomial S x.val) = 2 ^ (m - #S) - 1 := by
  have h := hammingNorm_eq_puncture_add_one (coMonomial S)
    (by rw [coMonomial_zero]; exact one_ne_zero)
  rw [hammingNorm_coMonomial] at h
  omega

/-! ### The triorthogonal matrix -/

variable (m r) in
/-- The logical row: the all-ones word, i.e. the empty monomial. -/
def G₁ : Matrix Unit (Qubit m) F2 := fun _ => puncturedMonomial ∅

variable (m r) in
/-- The stabilizer rows: the monomials of degree `1, …, r`. -/
def G₀ : Matrix (StabIdx m r) (Qubit m) F2 := fun S => puncturedMonomial S.val

/-- The variable set of a row. -/
def rowSet : Unit ⊕ StabIdx m r → Finset (Fin m)
  | Sum.inl _ => ∅
  | Sum.inr S => S.val

theorem row_eq (a : Unit ⊕ StabIdx m r) :
    Sum.elim (G₁ m).row (G₀ m r).row a = puncturedMonomial (rowSet a) := by
  cases a <;> rfl

theorem card_rowSet_le (a : Unit ⊕ StabIdx m r) : #(rowSet a) ≤ r := by
  cases a with
  | inl _ => simp [rowSet]
  | inr S => exact S.property.2

theorem rowSet_nonempty_of_ne {a b : Unit ⊕ StabIdx m r} (hab : a ≠ b) :
    (rowSet a ∪ rowSet b).Nonempty := by
  cases a with
  | inl u =>
    cases b with
    | inl v => exact absurd (by rw [Subsingleton.elim u v]) hab
    | inr T => exact T.property.1.mono subset_union_right
  | inr S => exact S.property.1.mono subset_union_left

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
      | inr T => exact absurd h.symm T.property.1.ne_empty
    | inr S =>
      cases b with
      | inl v => exact absurd h S.property.1.ne_empty
      | inr T => exact congrArg Sum.inr (Subtype.ext h)
  have heq : Sum.elim (G₁ m).row (G₀ m r).row =
      (fun S : {S : Finset (Fin m) // #S < m} => puncturedMonomial S.val) ∘ f := by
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
    have := S.property.2
    have h := two_pow_dvd_hammingNorm_puncturedMonomial (j := 1) S.property.1 (by omega)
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
  · exact two_pow_dvd_hammingNorm_puncturedMonomial (j := 3) S.property.1
      (by have := S.property.2; omega)
  · change 4 ∣ hammingNorm (fun q => puncturedMonomial S₁.val q * puncturedMonomial S₂.val q)
    simp only [puncturedMonomial_mul_apply]
    refine two_pow_dvd_hammingNorm_puncturedMonomial (j := 2)
      (S₁.property.1.mono subset_union_left) ?_
    have := card_union_le S₁.val S₂.val
    have := S₁.property.2
    have := S₂.property.2
    omega
  · change 4 ∣ hammingNorm (fun q => puncturedMonomial ∅ q * puncturedMonomial S.val q)
    simp only [puncturedMonomial_mul_apply, empty_union]
    exact two_pow_dvd_hammingNorm_puncturedMonomial (j := 2) S.property.1
      (by have := S.property.2; omega)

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

/-! ### Distance `2^{r+1} - 1` -/

/-- The `X`-stabilizers are the punctured Reed–Muller code without constants, `R*(r, m)⁰`. -/
theorem C_X_eq : (triorthogonal hr hm).toCSSCode.C_X = puncturedReedMullerEven r m := by
  rw [TriorthogonalMatrix.toCSSCode_C_X, LinearCode.ofGenerator, puncturedReedMullerEven]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.val, ⟨card_pos.2 S.property.1, S.property.2⟩, rfl⟩
  · rintro ⟨S, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨S, card_pos.1 h1, h2⟩, rfl⟩

/-- The `Z`-logical candidates `C_X^⊥` form the punctured code `R*(m - r - 1, m)`. -/
theorem dual_C_X_eq :
    (triorthogonal hr hm).toCSSCode.C_X.dual = puncturedReedMuller (m - r - 1) m := by
  rw [C_X_eq]
  obtain ⟨s, rfl⟩ : ∃ s, m = r + s + 1 := ⟨m - r - 1, by omega⟩
  rw [dual_puncturedReedMullerEven, show r + s + 1 - r - 1 = s by omega]

/-- The `X`-logical candidates `C_Z^⊥` form the punctured code `R*(r, m)`. -/
theorem dual_C_Z_eq : (triorthogonal hr hm).toCSSCode.C_Z.dual = puncturedReedMuller r m := by
  rw [TriorthogonalMatrix.toCSSCode_dual_C_Z, LinearCode.ofGenerator, puncturedReedMuller_eq_span]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨rowSet a, card_rowSet_le a, (row_eq a).symm⟩
  · rintro ⟨S, hS, rfl⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Sum.inl (), rfl⟩
    · exact ⟨Sum.inr ⟨S, hne, hS⟩, rfl⟩

/-- `Z`-distance at least `2^{r+1} - 1`. -/
theorem zDistGE : (triorthogonal hr hm).toCSSCode.ZDistGE (2 ^ (r + 1) - 1) := by
  intro z hz hw
  rw [dual_C_X_eq] at hz
  by_contra hzC
  have hz0 : z ≠ 0 := fun h => hzC (h ▸ Submodule.zero_mem _)
  have := le_hammingNorm_puncturedReedMuller hz hz0
  rw [show m - (m - r - 1) = r + 1 by omega] at this
  omega

/-- `X`-distance at least `2^{m-r} - 1`. -/
theorem xDistGE' : (triorthogonal hr hm).toCSSCode.XDistGE (2 ^ (m - r) - 1) := by
  intro x hx hw
  rw [dual_C_Z_eq] at hx
  by_contra hxC
  have hx0 : x ≠ 0 := fun h => hxC (h ▸ Submodule.zero_mem _)
  have h1 := le_hammingNorm_puncturedReedMuller hx hx0
  omega

/-- `X`-distance at least `2^{r+1} - 1`. -/
theorem xDistGE : (triorthogonal hr hm).toCSSCode.XDistGE (2 ^ (r + 1) - 1) := by
  intro x hx hw
  have h2 : 2 ^ (r + 1) ≤ 2 ^ (m - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact xDistGE' hr hm x hx (by omega)

/-- **The punctured Reed–Muller triorthogonal code is a `[[2^m - 1, 1, ≥ 2^{r+1} - 1]]` code**,
for `1 ≤ r` and `3r < m`, with transversal `T†` (`transversalT_logical`). -/
theorem distGE : (triorthogonal hr hm).toCSSCode.toStabCode.DistGE (2 ^ (r + 1) - 1) :=
  CSSCode.distGE_toStabCode_iff.2 ⟨xDistGE hr hm, zDistGE hr hm⟩

omit hr hm in
theorem exists_card_eq {k : ℕ} (hk : k ≤ m) : ∃ S : Finset (Fin m), #S = k := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (show k ≤ #(univ : Finset (Fin m)) by rw [card_univ, Fintype.card_fin]; exact hk)
  exact ⟨S, hS⟩

/-- The `X`-distance is exactly `2^{m-r} - 1`. -/
theorem xDistance_eq : (triorthogonal hr hm).toCSSCode.xDistance = (2 ^ (m - r) - 1 : ℕ) := by
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 (xDistGE' hr hm))
  obtain ⟨S, hS⟩ := exists_card_eq (m := m) (k := r) (by omega)
  have hmem : (fun x : Qubit m => coMonomial S x.val) ∈
      (triorthogonal hr hm).toCSSCode.C_Z.dual := by
    rw [dual_C_Z_eq]
    exact puncture_coMonomial_mem hS.le
  have hnot : (fun x : Qubit m => coMonomial S x.val) ∉ (triorthogonal hr hm).toCSSCode.C_X := by
    rw [C_X_eq]
    exact puncture_coMonomial_notMem (by omega) hS.le
  have hle := iInf_le (fun u : {u : Qubit m → F2 // u ∈ (triorthogonal hr hm).toCSSCode.C_Z.dual ∧
      u ∉ (triorthogonal hr hm).toCSSCode.C_X} => (hammingNorm u.val : ℕ∞)) ⟨_, hmem, hnot⟩
  rw [hammingNorm_puncture_coMonomial, hS] at hle
  exact hle

/-- The `Z`-distance is exactly `2^{r+1} - 1`. -/
theorem zDistance_eq : (triorthogonal hr hm).toCSSCode.zDistance = (2 ^ (r + 1) - 1 : ℕ) := by
  refine le_antisymm ?_ (CSSCode.le_zDistance_iff.2 (zDistGE hr hm))
  obtain ⟨S, hS⟩ := exists_card_eq (m := m) (k := m - r - 1) (by omega)
  have hmem : (fun x : Qubit m => coMonomial S x.val) ∈
      (triorthogonal hr hm).toCSSCode.C_X.dual := by
    rw [dual_C_X_eq]
    exact puncture_coMonomial_mem hS.le
  have hnot : (fun x : Qubit m => coMonomial S x.val) ∉ (triorthogonal hr hm).toCSSCode.C_Z := by
    intro h
    have hd : (triorthogonal hr hm).toCSSCode.C_Z = puncturedReedMullerEven (m - r - 1) m := by
      have key : (puncturedReedMullerEven (m - r - 1) m).dual = puncturedReedMuller r m := by
        have := dual_puncturedReedMullerEven (m - r - 1) r
        rwa [show m - r - 1 + r + 1 = m by omega] at this
      rw [← LinearCode.dual_dual (triorthogonal hr hm).toCSSCode.C_Z, dual_C_Z_eq, ← key,
        LinearCode.dual_dual]
    rw [hd] at h
    exact puncture_coMonomial_notMem (by omega) hS.le h
  have hle := iInf_le (fun u : {u : Qubit m → F2 // u ∈ (triorthogonal hr hm).toCSSCode.C_X.dual ∧
      u ∉ (triorthogonal hr hm).toCSSCode.C_Z} => (hammingNorm u.val : ℕ∞)) ⟨_, hmem, hnot⟩
  rw [hammingNorm_puncture_coMonomial, hS, show m - (m - r - 1) = r + 1 by omega] at hle
  exact hle

/-- **The punctured Reed–Muller triorthogonal code has distance exactly `2^{r+1} - 1`.** -/
theorem distance_eq :
    (triorthogonal hr hm).toCSSCode.toStabCode.distance = (2 ^ (r + 1) - 1 : ℕ) := by
  rw [CSSCode.distance_toStabCode, xDistance_eq, zDistance_eq]
  have h2 : 2 ^ (r + 1) ≤ 2 ^ (m - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact min_eq_right (by exact_mod_cast Nat.sub_le_sub_right h2 1)

end PuncturedRMTriorthogonal

/-! ### Error suppression of order `d` in distillation -/

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Order-`d` error suppression**: if every undetected logical `Z` error has weight at least `d`
(`C.ZDistGE d`, `1 ≤ d`), then under independent `Z` noise of rate `0 ≤ p ≤ 1` the probability
of an undetected logical error is at most `(n choose d) p^d`. -/
theorem logicalZErrProb_le_choose_of_zDistGE (C : CSSCode ι) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : C.ZDistGE d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    C.logicalZErrProb p ≤ ((Fintype.card ι).choose d : ℝ) * p ^ d := by
  classical
  have hls := isLocalStochastic_faultWeight (p := fun _ : ι => p) (fun _ => hp0) (fun _ => hp1)
  have hsub : (univ.filter fun Φ : Finset ι => faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z) ⊆
      univ.filter fun Φ : Finset ι => d - 1 < #(Φ ∩ univ) := by
    intro Φ hΦ
    obtain ⟨hmem, hnot⟩ := (Finset.mem_filter.1 hΦ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ Φ, ?_⟩
    rw [Finset.inter_univ]
    by_contra hle
    have hlt : hammingNorm (faultVec Φ) < d := by
      rw [hammingNorm_faultVec]
      omega
    exact hnot (hd (faultVec Φ) hmem hlt)
  have h1 : C.logicalZErrProb p ≤
      ∑ Φ with d - 1 < #(Φ ∩ (univ : Finset ι)), faultWeight (fun _ => p) Φ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ =>
      faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ
  have h2 := hls.sum_card_inter_le (univ : Finset ι) (d - 1) (q := p) (fun _ _ => le_rfl)
  rw [Nat.sub_add_cancel hd1, card_univ] at h2
  exact h1.trans h2

theorem one_sub_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hmul : (1 - (n : ℝ) * p) * (1 - p) ≤ (1 - p) ^ n * (1 - p) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg p)
    push_cast
    nlinarith

/-- **Post-selected order-`d` error suppression**: for `0 ≤ p ≤ 1 / (2n)`, the output error rate
of a distillation round on a code with `C.ZDistGE d` is at most `2 (n choose d) p^d`. -/
theorem postSelectedErr_le_of_zDistGE (C : CSSCode ι) {d : ℕ} (hd1 : 1 ≤ d) (hd : C.ZDistGE d)
    (hne : 0 < Fintype.card ι) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / (2 * (Fintype.card ι : ℝ))) :
    C.logicalZErrProb p / C.acceptProb p ≤ 2 * ((Fintype.card ι).choose d : ℝ) * p ^ d := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 hne
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hne
  have hp1 : p ≤ 1 := by
    have h2 : 1 / (2 * (Fintype.card ι : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact hp.trans h2
  have hnp : (Fintype.card ι : ℝ) * p ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hp hn_pos.le
    calc (Fintype.card ι : ℝ) * p ≤ (Fintype.card ι : ℝ) * (1 / (2 * (Fintype.card ι : ℝ))) :=
          this
      _ = 1 / 2 := by field_simp
  have hacc : (1 / 2 : ℝ) ≤ C.acceptProb p :=
    calc (1 / 2 : ℝ) ≤ 1 - (Fintype.card ι : ℝ) * p := by linarith
      _ ≤ (1 - p) ^ Fintype.card ι := one_sub_mul_le_one_sub_pow hp1 (Fintype.card ι)
      _ ≤ C.acceptProb p := C.acceptProb_ge hp0 hp1
  have hacc_pos : 0 < C.acceptProb p := by linarith
  have hnum := C.logicalZErrProb_le_choose_of_zDistGE hd1 hd hp0 hp1
  rw [div_le_iff₀ hacc_pos]
  calc C.logicalZErrProb p ≤ ((Fintype.card ι).choose d : ℝ) * p ^ d := hnum
    _ = (2 * ((Fintype.card ι).choose d : ℝ) * p ^ d) * (1 / 2) := by ring
    _ ≤ (2 * ((Fintype.card ι).choose d : ℝ) * p ^ d) * C.acceptProb p :=
        mul_le_mul_of_nonneg_left hacc (by positivity)

end CSSCode

namespace PuncturedRMTriorthogonal

variable {m r : ℕ} (hr : 1 ≤ r) (hm : 3 * r < m)

/-- **Distillation with the punctured Reed–Muller triorthogonal codes**: one round of
`(2^m - 1)`-to-`1` distillation of `T` states with input error rate `p ≤ 1 / (2 (2^m - 1))`
outputs error rate at most `2 (2^m - 1 choose d) p^d` with `d = 2^{r+1} - 1`. For `(r, m) = (1, 4)`
this is the cubic suppression of 15-to-1 distillation. -/
theorem postSelectedErr_le {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / (2 * ((2 ^ m - 1 : ℕ) : ℝ))) :
    (triorthogonal hr hm).toCSSCode.logicalZErrProb p /
        (triorthogonal hr hm).toCSSCode.acceptProb p ≤
      2 * (((2 ^ m - 1).choose (2 ^ (r + 1) - 1) : ℕ) : ℝ) * p ^ (2 ^ (r + 1) - 1) := by
  have hd1 : 1 ≤ 2 ^ (r + 1) - 1 := by
    have : 2 ≤ 2 ^ (r + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcard := card_qubit_eq (m := m)
  have hne : 0 < Fintype.card (Qubit m) := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := (triorthogonal hr hm).toCSSCode.postSelectedErr_le_of_zDistGE hd1 (zDistGE hr hm) hne
    hp0 (by rw [hcard]; exact hp)
  rwa [hcard] at this

/-- One round of distillation with the punctured Reed–Muller triorthogonal code: the
post-selected output error rate as a function of the input rate. -/
noncomputable def distillStep (p : ℝ) : ℝ :=
  (triorthogonal hr hm).toCSSCode.logicalZErrProb p / (triorthogonal hr hm).toCSSCode.acceptProb p

/-- **Recursive distillation with the punctured Reed–Muller triorthogonal codes.** Put
`n = 2^m - 1`, `d = 2^{r+1} - 1` and `c = 2 (n choose d)`. If `p ≤ 1/(2n)` and `c p^{d-1} ≤ 1`,
then after `l` rounds the error rate is at most `p (c p^{d-1})^{1 + d + ⋯ + d^{l-1}}`, which
decays like `p^{d^l}`. -/
theorem distillStep_iterate_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / (2 * ((2 ^ m - 1 : ℕ) : ℝ)))
    (hθ : 2 * (((2 ^ m - 1).choose (2 ^ (r + 1) - 1) : ℕ) : ℝ) * p ^ (2 ^ (r + 1) - 1 - 1) ≤ 1)
    (l : ℕ) :
    0 ≤ (distillStep hr hm)^[l] p ∧
      (distillStep hr hm)^[l] p ≤
        p * (2 * (((2 ^ m - 1).choose (2 ^ (r + 1) - 1) : ℕ) : ℝ) * p ^ (2 ^ (r + 1) - 1 - 1)) ^
          ∑ j ∈ range l, (2 ^ (r + 1) - 1 - 1 + 1) ^ j := by
  have hd1 : 1 ≤ 2 ^ (r + 1) - 1 := by
    have : 2 ≤ 2 ^ (r + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn : (1 : ℝ) ≤ ((2 ^ m - 1 : ℕ) : ℝ) := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (by omega : 1 ≤ 2 ^ m - 1)
  have hp1 : ∀ q, q ≤ p → q ≤ 1 := fun q hq => hq.trans (hp.trans (by
    rw [div_le_one (by positivity)]; linarith))
  refine iterate_le_mul_pow (by positivity) l hp0 hθ (fun q hq0 hqp => ?_) (fun q hq0 hqp => ?_)
  · exact div_nonneg ((triorthogonal hr hm).toCSSCode.logicalZErrProb_nonneg hq0 (hp1 q hqp))
      ((pow_nonneg (by linarith [hp1 q hqp]) _).trans
        ((triorthogonal hr hm).toCSSCode.acceptProb_ge hq0 (hp1 q hqp)))
  · rw [Nat.sub_add_cancel hd1]
    exact postSelectedErr_le hr hm hq0 (hqp.trans hp)

end PuncturedRMTriorthogonal
