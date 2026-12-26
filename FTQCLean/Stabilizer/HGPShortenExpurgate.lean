/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGPHomomorphism

/-!
# Shortening and expurgating

arXiv:2407.18490 (Xu et al.), Def. `def:puncturing_oper` (*Puncturing and shortening*) and
Def. `def:augmenting_oper` (*Augmenting and expurgating*).

* **Shortening** a code `C` on the bits `S` keeps the codewords vanishing on `S` and deletes the
  bits `S` (eqs. `shorten_1`, `shortern_2`): `LinearCode.shorten`.
* **Expurgating** `C` by the checks `H₀` keeps the codewords satisfying `H₀`:
  `rs(G_{-H₀}) = rs(G) ∩ ker H₀` (`LinearCode.expurgate`).

The source states that these are dual to puncturing and augmenting the check matrix. In terms of
codes: the code of the punctured check matrix `H^S = H|_{n∖S}` is the shortened code
(`LinearCode.ofCheck_puncture`), the code of the augmented check matrix `H^{+H₀}` is the
expurgated code (`LinearCode.ofCheck_fromRows`), and the code of `punctureAugment H S H₀` is the
shortened code expurgated by `H₀` (`LinearCode.ofCheck_punctureAugment`). Neither operation
decreases the distance (`LinearCode.le_minDist_shorten`, `LinearCode.minDist_le_minDist_expurgate`;
the source: "augmenting ... `d′ ≥ d`").
-/

open Matrix

namespace LinearCode

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The words vanishing on the bits `S`. -/
def vanishOn (S : Finset n) : LinearCode F2 n where
  carrier := {c | ∀ j ∈ S, c j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := rfl
  smul_mem' a c hc j hj := by simp [hc j hj]

omit [Fintype n] [DecidableEq n] in
theorem mem_vanishOn {S : Finset n} {c : n → F2} : c ∈ vanishOn S ↔ ∀ j ∈ S, c j = 0 :=
  Iff.rfl

/-- **Shortening** `C` on `S` (arXiv:2407.18490, Def. `def:puncturing_oper`, eqs. `shorten_1`,
`shortern_2`): the codewords vanishing on `S`, with the bits of `S` deleted. -/
def shorten (C : LinearCode F2 n) (S : Finset n) : LinearCode F2 {j // j ∉ S} :=
  restrict Subtype.val (C ⊓ vanishOn S)

/-- **Expurgating** `C` by the checks `H₀` (arXiv:2407.18490, Def. `def:augmenting_oper`):
`rs(G_{-H₀}) = rs(G) ∩ ker H₀`. -/
def expurgate {m ι : Type*} [Fintype ι] (C : LinearCode F2 ι) (H₀ : Matrix m ι F2) :
    LinearCode F2 ι :=
  C ⊓ ofCheck H₀

/-- For a word vanishing on `S`, the syndrome is that of its restriction to the remaining bits
under the punctured check matrix. -/
theorem mulVec_eq_submatrix_mulVec {r : Type*} (H : Matrix r n F2) {S : Finset n} {c : n → F2}
    (hc : ∀ j ∈ S, c j = 0) :
    H *ᵥ c = H.submatrix id (Subtype.val : {j // j ∉ S} → n) *ᵥ (c ∘ Subtype.val) := by
  funext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∉ S)]
  have h0 : ∑ j : {j // ¬ j ∉ S}, H i j.val * c j.val = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hc j.val (not_not.1 j.property), mul_zero]
  rw [h0, add_zero]

/-- The zero extension of a word on the remaining bits. -/
def extendZero {S : Finset n} (y : {j // j ∉ S} → F2) : n → F2 :=
  fun j => if h : j ∈ S then 0 else y ⟨j, h⟩

omit [Fintype n] in
theorem extendZero_vanish {S : Finset n} (y : {j // j ∉ S} → F2) :
    ∀ j ∈ S, extendZero y j = 0 := fun j hj => by
  simp [extendZero, hj]

omit [Fintype n] in
theorem extendZero_comp {S : Finset n} (y : {j // j ∉ S} → F2) :
    extendZero y ∘ Subtype.val = y := by
  classical
  funext j
  simp [extendZero, j.property]

/-- **Puncturing the check matrix shortens the code** (arXiv:2407.18490,
Def. `def:puncturing_oper`: "the generator matrix of `H^S` is `G_S`"). -/
theorem ofCheck_puncture {r : Type*} (H : Matrix r n F2) (S : Finset n) :
    ofCheck (H.submatrix id (Subtype.val : {j // j ∉ S} → n)) = shorten (ofCheck H) S := by
  ext y
  rw [mem_ofCheck, shorten, mem_restrict]
  constructor
  · intro hy
    refine ⟨extendZero y, ⟨mem_ofCheck.2 ?_, extendZero_vanish y⟩, extendZero_comp y⟩
    rw [mulVec_eq_submatrix_mulVec H (extendZero_vanish y), extendZero_comp, hy]
  · rintro ⟨c, ⟨hcH, hcS⟩, rfl⟩
    rw [← mulVec_eq_submatrix_mulVec H hcS]
    exact mem_ofCheck.1 hcH

/-- **Augmenting the check matrix expurgates the code** (arXiv:2407.18490,
Def. `def:augmenting_oper`): `ker (H; H₀) = ker H ∩ ker H₀`. -/
theorem ofCheck_fromRows {r m ι : Type*} [Fintype ι] (H : Matrix r ι F2) (H₀ : Matrix m ι F2) :
    ofCheck (fromRows H H₀) = expurgate (ofCheck H) H₀ := by
  ext c
  rw [expurgate, Submodule.mem_inf, mem_ofCheck, mem_ofCheck, mem_ofCheck, fromRows_mulVec]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨h₁, h₂⟩
    funext i
    cases i with
    | inl i => exact congrFun h₁ i
    | inr i => exact congrFun h₂ i

/-- **The puncture–augment code** (arXiv:2407.18490, Defs. `def:puncturing_oper` and
`def:augmenting_oper`): the code of `H^{S,+H₀}` is the shortened code expurgated by `H₀`. -/
theorem ofCheck_punctureAugment {r m : Type*}
    (H : Matrix r n F2) (S : Finset n) (H₀ : Matrix m {j // j ∉ S} F2) :
    ofCheck (punctureAugment H S H₀) = expurgate (shorten (ofCheck H) S) H₀ := by
  rw [punctureAugment, ofCheck_fromRows, ofCheck_puncture]

/-- Deleting bits on which a word vanishes does not change its weight. -/
private theorem hammingNorm_comp_val {S : Finset n} {c : n → F2} (hc : ∀ j ∈ S, c j = 0) :
    hammingNorm (c ∘ (Subtype.val : {j // j ∉ S} → n)) = hammingNorm c := by
  classical
  unfold hammingNorm
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.subtype_apply, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    exact ⟨⟨j, fun hS => hj (hc j hS)⟩, hj, rfl⟩

/-- **Shortening does not decrease the distance**: every nonzero word of the shortened code is
a nonzero codeword of `C` of the same weight. -/
theorem le_minDist_shorten (C : LinearCode F2 n) (S : Finset n) {d : ℕ}
    (hd : (d : ℕ∞) ≤ ClassicalCode.minDist (C : Set (n → F2))) :
    (d : ℕ∞) ≤ ClassicalCode.minDist (shorten C S : Set ({j // j ∉ S} → F2)) := by
  rw [natCast_le_minDist_iff] at hd ⊢
  rintro _ ⟨c, ⟨hcC, hcS⟩, rfl⟩ hy
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hy rfl
  change d ≤ hammingNorm (c ∘ Subtype.val)
  rw [hammingNorm_comp_val hcS]
  exact hd c hcC hc0

/-- **Expurgating does not decrease the distance** (arXiv:2407.18490,
Def. `def:augmenting_oper` and the following remark, `d′ ≥ d`). -/
theorem minDist_le_minDist_expurgate {m ι : Type*} [Fintype ι] (C : LinearCode F2 ι)
    (H₀ : Matrix m ι F2) :
    ClassicalCode.minDist (C : Set (ι → F2)) ≤
      ClassicalCode.minDist (expurgate C H₀ : Set (ι → F2)) :=
  ClassicalCode.minDist_anti fun _ hx => hx.1

end LinearCode
