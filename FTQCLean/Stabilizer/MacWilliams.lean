/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.MacWilliams
import FTQCLean.Stabilizer.Distance

/-!
# Quantum weight enumerators and the MacWilliams identity for stabilizer codes

For a stabilizer `S` on `n` qubits with `r` independent generators and `k = n - r` encoded qubits,
the weight enumerator coefficients `A_j` and `B_j` count the elements of weight `j` in the
symplectic subspace `S.hat` (equivalently, the elements of `S` of weight `j`) and in its
symplectic dual `Symp.dual S.hat` (the classes of the normalizer `N(S)` of weight `j`).

The distance and degeneracy of `S` are determined by these counts: `S` has distance at least `d`
if and only if `B_j = A_j` for all `0 < j < d` (Theorem 7.7), and `S` is degenerate for errors of
weight at most `t` if and only if `A_j > 0` for some `0 < j ≤ 2 * t`.

The quantum MacWilliams identity (Theorem 7.8) expresses the dual weight distribution `B_j` in
terms of `A_i` and the quaternary Krawtchouk polynomials `K_j(i)` (with alphabet size `4`, so
`c = 3`), and equivalently as the bivariate polynomial identity
`2 ^ r * B(x, y) = A(x + 3 y, x - y)`. It follows from `ClassicalCode.macWilliams_pairing` by
transporting `S.hat` along `Symp ι F2 ≃+ (ι → F2 × F2)` with the one-qubit commutation sign.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 7.4 (Definition 7.1, Theorems 7.7 and 7.8, eqs. (7.66)-(7.80)), pp. 115-120.

## Main definitions

* `StabCode.weightCount S j`: the stabilizer weight enumerator coefficient `A_j`
  (Definition 7.1).
* `StabCode.dualWeightCount S j`: the normalizer weight enumerator coefficient `B_j`
  (Definition 7.1).
* `StabCode.weightEnumerator S x y`, `StabCode.dualWeightEnumerator S x y`: the homogeneous
  weight enumerator polynomials `A(x, y)` and `B(x, y)` (Definition 7.1).

## Main statements

* `StabCode.weightCount_eq_card_filter_pauli`: `A_j` counts the elements of `S` of weight `j`.
* `StabCode.sum_weightCount`, `StabCode.sum_dualWeightCount`: `∑ A_j = 2 ^ r` and
  `∑ B_j = 2 ^ (n + k)`.
* `StabCode.distGE_iff_dualWeightCount_eq`: `S` has distance at least `d` iff `B_j = A_j` for all
  `0 < j < d` (Theorem 7.7).
* `StabCode.isDegenerateFor_iff_exists_weightCount_pos`: degeneracy for weight `t` in terms of
  `A_j`.
* `StabCode.macWilliams`, `StabCode.macWilliams_dual`: the quantum MacWilliams identity and its
  inverse in Krawtchouk form (Theorem 7.8).
* `StabCode.macWilliams_rat`, `StabCode.macWilliams_dual_rat`: the rational form over `ℚ`.
* `StabCode.macWilliams_enumerator`, `StabCode.macWilliams_dual_enumerator`: the homogeneous
  bivariate form `2 ^ r * B(x, y) = A(x + 3 y, x - y)` and its inverse (Theorem 7.8).
* `StabCode.macWilliams_polynomial`, `StabCode.macWilliams_dual_polynomial`: the univariate
  polynomial form over `R[X]`.
-/

open Finset Module Polynomial

namespace StabCode

variable {ι : Type*} [Fintype ι]

/-! ### Weight enumerator coefficients -/

/-- The stabilizer weight enumerator coefficient `A_j`: the number of classes in `S.hat` of
weight `j`, which equals the number of elements of `S` of weight `j` (Gottesman, Definition 7.1,
p. 115, specialized to stabilizer codes). -/
noncomputable def weightCount (S : StabCode ι) (j : ℕ) : ℕ :=
  {v : Symp ι F2 | v ∈ S.hat ∧ Symp.weight v = j}.ncard

/-- The normalizer weight enumerator coefficient `B_j`: the number of classes in the symplectic
dual `Symp.dual S.hat` of weight `j` (Gottesman, Definition 7.1, p. 115, specialized to
stabilizer codes). -/
noncomputable def dualWeightCount (S : StabCode ι) (j : ℕ) : ℕ :=
  {v : Symp ι F2 | v ∈ Symp.dual S.hat ∧ Symp.weight v = j}.ncard

/-- The coefficient `A_j` counts the elements of the stabilizer `S` of weight `j`. -/
theorem weightCount_eq_card_filter_pauli (S : StabCode ι) (j : ℕ) :
    S.weightCount j = {P : Pauli ι | P ∈ S ∧ P.weight = j}.ncard := by
  let e : {P : Pauli ι // P ∈ S ∧ P.weight = j} ≃
      {v : Symp ι F2 // v ∈ S.hat ∧ Symp.weight v = j} :=
    Equiv.ofBijective (fun P => ⟨P.val.toSymp, toSymp_mem_hat P.property.1, P.property.2⟩)
      ⟨fun P Q h =>
          Subtype.ext (S.eq_of_toSymp_eq P.property.1 Q.property.1 (congrArg Subtype.val h)),
        fun ⟨_, hv, hw⟩ =>
          let ⟨P, hP, hPv⟩ := mem_hat.1 hv
          ⟨⟨P, hP, by rwa [GenPauli.weight_def, hPv]⟩, Subtype.ext hPv⟩⟩
  rw [weightCount, Set.ncard_def, Set.ncard_def]
  exact (Nat.card_congr e).symm

/-- The number of elements of the normalizer `N(S)` of weight `j` is `4 * B_j`, since each class
in `Symp.dual S.hat` lifts to four Pauli operators differing by phases. -/
theorem card_filter_normalizer_eq_four_mul_dualWeightCount (S : StabCode ι) (j : ℕ) :
    {P : Pauli ι | P ∈ S.normalizer ∧ P.weight = j}.ncard = 4 * S.dualWeightCount j := by
  let e : {P : Pauli ι // P ∈ S.normalizer ∧ P.weight = j} ≃
      {v : Symp ι F2 // v ∈ Symp.dual S.hat ∧ Symp.weight v = j} × ZMod 4 :=
    { toFun := fun P =>
        (⟨P.val.toSymp, mem_normalizer_iff_toSymp.1 P.property.1, P.property.2⟩, P.val.phase)
      invFun := fun p => ⟨GenPauli.scalar p.2 * GenPauli.ofSymp p.1.val,
        mem_normalizer_iff_toSymp.2 (by simp [p.1.property.1]),
        by simpa [GenPauli.weight_def] using p.1.property.2⟩
      left_inv := fun P => Subtype.ext (GenPauli.eq_scalar_mul_ofSymp P.val).symm
      right_inv := fun p => Prod.ext (Subtype.ext (by simp)) (by simp [GenPauli.scalar_mul_eq]) }
  rw [Set.ncard_def, dualWeightCount, Set.ncard_def]
  change Nat.card {P : Pauli ι // P ∈ S.normalizer ∧ P.weight = j} =
    4 * Nat.card {v : Symp ι F2 // v ∈ Symp.dual S.hat ∧ Symp.weight v = j}
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, mul_comm]

/-- A stabilizer has a unique element of weight zero, namely the identity (`A_0 = 1`). -/
@[simp] theorem weightCount_zero (S : StabCode ι) : S.weightCount 0 = 1 := by
  rw [weightCount]
  have h : {v : Symp ι F2 | v ∈ S.hat ∧ Symp.weight v = 0} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Symp.weight_eq_zero, Set.mem_singleton_iff,
      and_iff_right_iff_imp]
    rintro rfl
    exact zero_mem _
  rw [h, Set.ncard_singleton]

/-- The normalizer of a stabilizer has a unique class of weight zero (`B_0 = 1`). -/
@[simp] theorem dualWeightCount_zero (S : StabCode ι) : S.dualWeightCount 0 = 1 := by
  rw [dualWeightCount]
  have h : {v : Symp ι F2 | v ∈ Symp.dual S.hat ∧ Symp.weight v = 0} = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Symp.weight_eq_zero, Set.mem_singleton_iff,
      and_iff_right_iff_imp]
    rintro rfl
    exact zero_mem _
  rw [h, Set.ncard_singleton]

/-- Every stabilizer class lies in the normalizer, so `A_j ≤ B_j` (Gottesman, Section 7.4,
p. 116). -/
theorem weightCount_le_dualWeightCount (S : StabCode ι) (j : ℕ) :
    S.weightCount j ≤ S.dualWeightCount j :=
  Set.ncard_le_ncard (fun _ ⟨hv, hw⟩ => ⟨S.hat_le_dual hv, hw⟩) (Set.toFinite _)

/-- `A_j = 0` iff `S.hat` has no vector of weight `j`. -/
theorem weightCount_eq_zero_iff {S : StabCode ι} {j : ℕ} :
    S.weightCount j = 0 ↔ ∀ v ∈ S.hat, Symp.weight v ≠ j := by
  rw [weightCount, Set.ncard_eq_zero (hs := Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp

/-- `B_j = 0` iff `Symp.dual S.hat` has no vector of weight `j`. -/
theorem dualWeightCount_eq_zero_iff {S : StabCode ι} {j : ℕ} :
    S.dualWeightCount j = 0 ↔ ∀ v ∈ Symp.dual S.hat, Symp.weight v ≠ j := by
  rw [dualWeightCount, Set.ncard_eq_zero (hs := Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  simp

/-- `0 < A_j` iff `S.hat` contains a vector of weight `j`. -/
theorem weightCount_pos_iff {S : StabCode ι} {j : ℕ} :
    0 < S.weightCount j ↔ ∃ v ∈ S.hat, Symp.weight v = j := by
  rw [Nat.pos_iff_ne_zero, ne_eq, weightCount_eq_zero_iff]
  push Not
  rfl

/-- `0 < B_j` iff `Symp.dual S.hat` contains a vector of weight `j`. -/
theorem dualWeightCount_pos_iff {S : StabCode ι} {j : ℕ} :
    0 < S.dualWeightCount j ↔ ∃ v ∈ Symp.dual S.hat, Symp.weight v = j := by
  rw [Nat.pos_iff_ne_zero, ne_eq, dualWeightCount_eq_zero_iff]
  push Not
  rfl

/-- Conjugation by a Pauli operator does not change `A_j`. -/
@[simp] theorem weightCount_conj (E : Pauli ι) (S : StabCode ι) (j : ℕ) :
    (S.conj E).weightCount j = S.weightCount j := by
  rw [weightCount, hat_conj, weightCount]

/-- Conjugation by a Pauli operator does not change `B_j`. -/
@[simp] theorem dualWeightCount_conj (E : Pauli ι) (S : StabCode ι) (j : ℕ) :
    (S.conj E).dualWeightCount j = S.dualWeightCount j := by
  rw [dualWeightCount, hat_conj, dualWeightCount]

/-- There are no stabilizer elements of weight greater than the number of qubits. -/
theorem weightCount_eq_zero_of_card_lt (S : StabCode ι) {j : ℕ} (hj : Fintype.card ι < j) :
    S.weightCount j = 0 :=
  weightCount_eq_zero_iff.2 fun v _ hv => (hj.trans_le (hv ▸ Symp.weight_le_card v)).false

/-- There are no normalizer classes of weight greater than the number of qubits. -/
theorem dualWeightCount_eq_zero_of_card_lt (S : StabCode ι) {j : ℕ} (hj : Fintype.card ι < j) :
    S.dualWeightCount j = 0 :=
  dualWeightCount_eq_zero_iff.2 fun v _ hv => (hj.trans_le (hv ▸ Symp.weight_le_card v)).false

/-! ### Transport to words over `F2 × F2` and sums of weight counts -/

/-- The additive equivalence identifying a symplectic vector `(x | z)` on `ι` with a word
`i ↦ (x i, z i)` of length `ι` over the four-element alphabet `F2 × F2`. -/
private def sympToWord (ι : Type*) : Symp ι F2 ≃+ (ι → F2 × F2) where
  toFun v i := (v (Sum.inl i), v (Sum.inr i))
  invFun f := Symp.mk (fun i => (f i).1) (fun i => (f i).2)
  left_inv v := funext fun x => by cases x <;> rfl
  right_inv _ := funext fun _ => rfl
  map_add' _ _ := funext fun _ => rfl

/-- The symplectic weight equals the Hamming weight of the corresponding word over `F2 × F2`. -/
private theorem hammingNorm_sympToWord (v : Symp ι F2) :
    hammingNorm (sympToWord ι v) = Symp.weight v := by
  simp only [hammingNorm, Symp.weight, Symp.support]
  congr 1
  ext i
  by_cases h1 : v (Sum.inl i) = 0 <;> simp [sympToWord, h1]

/-- Transporting a set of symplectic vectors along `sympToWord` preserves weight counts. -/
private theorem weightCount_image_sympToWord (A : Set (Symp ι F2)) (j : ℕ) :
    ClassicalCode.weightCount (sympToWord ι '' A) j =
      {v : Symp ι F2 | v ∈ A ∧ Symp.weight v = j}.ncard := by
  rw [ClassicalCode.weightCount]
  have h : {x : ι → F2 × F2 | x ∈ sympToWord ι '' A ∧ hammingNorm x = j} =
      sympToWord ι '' {v : Symp ι F2 | v ∈ A ∧ Symp.weight v = j} := by
    ext x
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hw⟩
      exact ⟨v, ⟨hv, hammingNorm_sympToWord v ▸ hw⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hw⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, by rw [hammingNorm_sympToWord, hw]⟩
  rw [h, Set.ncard_image_of_injective _ (sympToWord ι).injective]

/-- The weight counts of a subspace of `Symp ι F2` sum to `2 ^ dim V`. -/
private theorem sum_symp_weightCount (V : Submodule F2 (Symp ι F2)) :
    ∑ j ∈ range (Fintype.card ι + 1), {v : Symp ι F2 | v ∈ V ∧ Symp.weight v = j}.ncard =
      2 ^ finrank F2 V := by
  have h := ClassicalCode.sum_weightCount (sympToWord ι '' (V : Set (Symp ι F2)))
  simp only [weightCount_image_sympToWord, SetLike.mem_coe] at h
  rw [h, Set.ncard_image_of_injective _ (sympToWord ι).injective, Set.ncard_def]
  change Nat.card V = 2 ^ finrank F2 V
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod]

/-- The stabilizer weight counts sum to the size `2 ^ r` of the stabilizer. -/
theorem sum_weightCount (S : StabCode ι) :
    ∑ j ∈ range (Fintype.card ι + 1), S.weightCount j = 2 ^ S.rank :=
  sum_symp_weightCount S.hat

/-- The normalizer weight counts sum to `2 ^ (n + k)`. -/
theorem sum_dualWeightCount (S : StabCode ι) :
    ∑ j ∈ range (Fintype.card ι + 1), S.dualWeightCount j =
      2 ^ (Fintype.card ι + S.numLogical) := by
  simpa only [dualWeightCount, finrank_dual_hat] using sum_symp_weightCount (Symp.dual S.hat)

/-! ### Distance and degeneracy from weight enumerators (Theorem 7.7) -/

/-- `B_j = A_j` iff every class of weight `j` in the normalizer already lies in the stabilizer. -/
theorem dualWeightCount_eq_weightCount_iff {S : StabCode ι} {j : ℕ} :
    S.dualWeightCount j = S.weightCount j ↔
      ∀ v ∈ Symp.dual S.hat, Symp.weight v = j → v ∈ S.hat := by
  have hsub : {v : Symp ι F2 | v ∈ S.hat ∧ Symp.weight v = j} ⊆
      {v : Symp ι F2 | v ∈ Symp.dual S.hat ∧ Symp.weight v = j} :=
    fun _ ⟨hv, hw⟩ => ⟨S.hat_le_dual hv, hw⟩
  constructor
  · intro h v hv hw
    have heq := Set.eq_of_subset_of_ncard_le hsub (le_of_eq h) (Set.toFinite _)
    have hv' : v ∈ {u : Symp ι F2 | u ∈ S.hat ∧ Symp.weight u = j} :=
      heq.symm ▸ ⟨hv, hw⟩
    exact hv'.1
  · intro h
    rw [dualWeightCount, weightCount]
    congr 1
    exact Set.Subset.antisymm (fun v ⟨hv, hw⟩ => ⟨h v hv hw, hw⟩) hsub

/-- A stabilizer has distance at least `d` if and only if `B_j = A_j` for all `0 < j < d`
(Gottesman, Theorem 7.7, p. 116, for stabilizer codes). -/
theorem distGE_iff_dualWeightCount_eq {S : StabCode ι} {d : ℕ} :
    S.DistGE d ↔ ∀ j, 0 < j → j < d → S.dualWeightCount j = S.weightCount j := by
  rw [distGE_iff_symp]
  constructor
  · intro h j _ hjd
    exact dualWeightCount_eq_weightCount_iff.2 fun v hv hw => h v hv (hw ▸ hjd)
  · intro h v hv hvd
    by_cases hw0 : Symp.weight v = 0
    · rw [Symp.weight_eq_zero.1 hw0]
      exact zero_mem _
    · exact dualWeightCount_eq_weightCount_iff.1
        (h (Symp.weight v) (Nat.pos_of_ne_zero hw0) hvd) v hv rfl

/-- A stabilizer has exact distance `d` if and only if `B_j = A_j` for all `0 < j < d` and
`A_d < B_d` (Gottesman, Theorem 7.7, p. 116, for stabilizer codes). -/
theorem distance_eq_iff_dualWeightCount {S : StabCode ι} {d : ℕ} :
    S.distance = d ↔
      (∀ j, 0 < j → j < d → S.dualWeightCount j = S.weightCount j) ∧
        S.weightCount d < S.dualWeightCount d := by
  constructor
  · intro h
    have hge : S.DistGE d := le_distance_iff.1 h.ge
    have hlt : ¬ S.DistGE (d + 1) := by
      rw [← le_distance_iff, h]
      exact not_le.2 (Nat.cast_lt.2 (Nat.lt_succ_self d))
    have hfor := distGE_iff_dualWeightCount_eq.1 hge
    refine ⟨hfor, lt_of_le_of_ne (S.weightCount_le_dualWeightCount d) fun heq => hlt ?_⟩
    rw [distGE_iff_dualWeightCount_eq]
    intro j hj0 hjd
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjd with h' | rfl
    · exact hfor j hj0 h'
    · exact heq.symm
  · rintro ⟨hfor, hlt⟩
    have hge : (d : ℕ∞) ≤ S.distance :=
      le_distance_iff.2 (distGE_iff_dualWeightCount_eq.2 hfor)
    have hd0 : 0 < d := by
      by_contra hd
      have h0 : d = 0 := by omega
      subst h0
      simp at hlt
    have hnot : ¬ ((d + 1 : ℕ) : ℕ∞) ≤ S.distance := by
      rw [le_distance_iff, distGE_iff_dualWeightCount_eq]
      intro h
      exact (ne_of_gt hlt) (h d hd0 (Nat.lt_succ_self d))
    have hle : S.distance ≤ d := by
      cases h : S.distance with
      | top =>
        exfalso
        exact hnot (by rw [h]; exact le_top)
      | coe m =>
        rw [h] at hnot
        have : ¬ d + 1 ≤ m := fun hm => hnot (Nat.cast_le.2 hm)
        exact Nat.cast_le.2 (by omega)
    exact le_antisymm hle hge

/-- A stabilizer is degenerate for errors of weight at most `t` if and only if some positive
weight `j ≤ 2 * t` has `A_j > 0` (Gottesman, Section 7.4, p. 116). -/
theorem isDegenerateFor_iff_exists_weightCount_pos {S : StabCode ι} {t : ℕ} :
    S.IsDegenerateFor t ↔ ∃ j, 0 < j ∧ j ≤ 2 * t ∧ 0 < S.weightCount j := by
  constructor
  · rintro ⟨P, hP, hP1, hPw⟩
    refine ⟨P.weight, ?_, hPw, weightCount_pos_iff.2 ⟨P.toSymp, toSymp_mem_hat hP, rfl⟩⟩
    by_contra h0
    have hw0 : Symp.weight P.toSymp = 0 := by
      rw [← GenPauli.weight_def]
      omega
    exact hP1 (S.eq_one_of_toSymp_eq_zero hP (Symp.weight_eq_zero.1 hw0))
  · rintro ⟨j, hj0, hjt, hpos⟩
    obtain ⟨v, hv, hw⟩ := weightCount_pos_iff.1 hpos
    obtain ⟨P, hP, rfl⟩ := mem_hat.1 hv
    refine ⟨P, hP, ?_, by rwa [GenPauli.weight_def, hw]⟩
    rintro rfl
    rw [GenPauli.toSymp_one, Symp.weight_zero] at hw
    omega

/-- A stabilizer is degenerate if and only if some positive weight strictly less than the distance
has `A_j > 0` (Gottesman, Definition 3.9 and Section 7.4, p. 116). -/
theorem isDegenerate_iff_exists_weightCount_pos {S : StabCode ι} :
    S.IsDegenerate ↔
      ∃ j : ℕ, 0 < j ∧ (j : ℕ∞) < S.distance ∧ 0 < S.weightCount j := by
  constructor
  · rintro ⟨P, hP, hP1, hPd⟩
    refine ⟨P.weight, ?_, hPd, weightCount_pos_iff.2 ⟨P.toSymp, toSymp_mem_hat hP, rfl⟩⟩
    by_contra h0
    have hw0 : Symp.weight P.toSymp = 0 := by
      rw [← GenPauli.weight_def]
      omega
    exact hP1 (S.eq_one_of_toSymp_eq_zero hP (Symp.weight_eq_zero.1 hw0))
  · rintro ⟨j, hj0, hjd, hpos⟩
    obtain ⟨v, hv, hw⟩ := weightCount_pos_iff.1 hpos
    obtain ⟨P, hP, rfl⟩ := mem_hat.1 hv
    refine ⟨P, hP, ?_, by rwa [GenPauli.weight_def, hw]⟩
    rintro rfl
    rw [GenPauli.toSymp_one, Symp.weight_zero] at hw
    omega

/-! ### The quantum MacWilliams identity (Theorem 7.8) -/

/-- The nontrivial additive character of `F2` taking values `±1` in `ℤ`. -/
private def signChar : AddChar F2 ℤ where
  toFun a := if a = 0 then 1 else -1
  map_zero_eq_one' := by decide
  map_add_eq_mul' := by decide

private theorem signChar_eq_one_iff (a : F2) : signChar a = 1 ↔ a = 0 := by
  revert a; decide

/-- The one-qubit commutation sign pairing on `F2 × F2`:
`(a, b) ↦ (-1) ^ (a.1 * b.2 + a.2 * b.1)`. -/
private def sympPairing (a b : F2 × F2) : ℤ :=
  signChar (a.1 * b.2 + a.2 * b.1)

private theorem sympPairing_add_left (a a' b : F2 × F2) :
    sympPairing (a + a') b = sympPairing a b * sympPairing a' b := by
  revert a a' b; decide

private theorem sympPairing_zero_left (b : F2 × F2) : sympPairing 0 b = 1 := by
  revert b; decide

private theorem sympPairing_zero_right (a : F2 × F2) : sympPairing a 0 = 1 := by
  revert a; decide

private theorem sum_sympPairing (a : F2 × F2) (ha : a ≠ 0) :
    ∑ b : F2 × F2, sympPairing a b = 0 := by
  revert a ha; decide

/-- The coordinatewise product of the one-qubit pairing equals the global commutation sign
`signChar (Symp.form v w)`. -/
private theorem prod_sympPairing (v w : Symp ι F2) :
    ∏ k : ι, sympPairing (sympToWord ι v k) (sympToWord ι w k) = signChar (Symp.form v w) := by
  simp only [sympPairing, ← AddChar.map_sum_eq_prod]
  congr 1
  rw [Symp.form_eq_add, dotProduct, dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp [sympToWord, mul_comm]

/-- Transporting along `sympToWord` identifies the symplectic dual with the pairing dual for
`sympPairing`. -/
private theorem pairingDual_image_sympToWord (V : Submodule F2 (Symp ι F2)) :
    ClassicalCode.pairingDual sympPairing (sympToWord ι '' (V : Set (Symp ι F2))) =
      sympToWord ι '' (Symp.dual V : Set (Symp ι F2)) := by
  ext y
  obtain ⟨w, rfl⟩ := (sympToWord ι).surjective y
  simp only [ClassicalCode.mem_pairingDual, Set.mem_image, SetLike.mem_coe,
    (sympToWord ι).injective.eq_iff, exists_eq_right, Symp.mem_dual]
  constructor
  · intro h v hv
    have := h (sympToWord ι v) ⟨v, hv, rfl⟩
    rwa [prod_sympPairing, signChar_eq_one_iff] at this
  · rintro h _ ⟨v, hv, rfl⟩
    rw [prod_sympPairing, h v hv, AddChar.map_zero_eq_one]

/-- The MacWilliams identity in `ℤ` for any subspace `V` of `Symp ι F2` and its symplectic
dual `Symp.dual V`. -/
private theorem symp_macWilliams_int (V : Submodule F2 (Symp ι F2)) (j : ℕ) :
    (2 ^ finrank F2 V : ℤ) *
      ({v : Symp ι F2 | v ∈ Symp.dual V ∧ Symp.weight v = j}.ncard : ℤ) =
      ∑ i ∈ range (Fintype.card ι + 1),
        ({v : Symp ι F2 | v ∈ V ∧ Symp.weight v = i}.ncard : ℤ) *
          krawtchouk 3 (Fintype.card ι) j i := by
  have h := ClassicalCode.macWilliams_pairing sympPairing
    sympPairing_add_left sympPairing_zero_left sympPairing_zero_right sum_sympPairing
    (V.toAddSubgroup.map (sympToWord ι).toAddMonoidHom) j
  have hcoe : ((V.toAddSubgroup.map (sympToWord ι).toAddMonoidHom :
      AddSubgroup (ι → F2 × F2)) : Set (ι → F2 × F2)) =
      sympToWord ι '' (V : Set (Symp ι F2)) := by
    rw [AddSubgroup.coe_map, Submodule.coe_toAddSubgroup]
    rfl
  have hcard : Nat.card (V.toAddSubgroup.map (sympToWord ι).toAddMonoidHom) =
      2 ^ finrank F2 V := by
    rw [Nat.card_congr
        (V.toAddSubgroup.equivMapOfInjective (sympToWord ι).toAddMonoidHom
          (sympToWord ι).injective).toEquiv.symm,
      show Nat.card V.toAddSubgroup = Nat.card V from rfl,
      Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod]
  have hA : Fintype.card (F2 × F2) - 1 = 3 := by decide
  rw [hcoe, hcard, pairingDual_image_sympToWord, hA] at h
  simp only [weightCount_image_sympToWord, Int.cast_id] at h
  simpa using h

/-- The quantum MacWilliams identity for a stabilizer code, in Krawtchouk form over any
commutative ring `R`:
`2 ^ r * B_j = ∑ i ≤ n, A_i * K_j(i)` with quaternary Krawtchouk polynomials (`c = 3`)
(Gottesman, Theorem 7.8, pp. 118-120, for stabilizer codes). -/
theorem macWilliams {R : Type*} [CommRing R] (S : StabCode ι) (j : ℕ) :
    (2 ^ S.rank : R) * (S.dualWeightCount j : R) =
      ∑ i ∈ range (Fintype.card ι + 1),
        (S.weightCount i : R) * (krawtchouk 3 (Fintype.card ι) j i : R) := by
  have h := congrArg (Int.cast : ℤ → R) (symp_macWilliams_int S.hat j)
  push_cast at h
  exact h

/-- The inverse quantum MacWilliams identity for a stabilizer code, expressing `A_j` in terms of
`B_i`: `2 ^ (n + k) * A_j = ∑ i ≤ n, B_i * K_j(i)`
(Gottesman, Theorem 7.8, p. 118, applied to the dual subspace `Symp.dual S.hat`). -/
theorem macWilliams_dual {R : Type*} [CommRing R] (S : StabCode ι) (j : ℕ) :
    (2 ^ (Fintype.card ι + S.numLogical) : R) * (S.weightCount j : R) =
      ∑ i ∈ range (Fintype.card ι + 1),
        (S.dualWeightCount i : R) * (krawtchouk 3 (Fintype.card ι) j i : R) := by
  have h := symp_macWilliams_int (Symp.dual S.hat) j
  rw [finrank_dual_hat, Symp.dual_dual] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  exact h'

/-- The quantum MacWilliams identity over `ℚ`:
`B_j = (2 ^ r)⁻¹ * ∑ i ≤ n, A_i * K_j(i)` (Gottesman, Theorem 7.8, p. 118). -/
theorem macWilliams_rat (S : StabCode ι) (j : ℕ) :
    (S.dualWeightCount j : ℚ) =
      (2 ^ S.rank : ℚ)⁻¹ *
        ∑ i ∈ range (Fintype.card ι + 1),
          (S.weightCount i : ℚ) * (krawtchouk 3 (Fintype.card ι) j i : ℚ) := by
  rw [← S.macWilliams (R := ℚ) j, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- The inverse quantum MacWilliams identity over `ℚ`:
`A_j = (2 ^ (n + k))⁻¹ * ∑ i ≤ n, B_i * K_j(i)` (Gottesman, Theorem 7.8, p. 118). -/
theorem macWilliams_dual_rat (S : StabCode ι) (j : ℕ) :
    (S.weightCount j : ℚ) =
      (2 ^ (Fintype.card ι + S.numLogical) : ℚ)⁻¹ *
        ∑ i ∈ range (Fintype.card ι + 1),
          (S.dualWeightCount i : ℚ) * (krawtchouk 3 (Fintype.card ι) j i : ℚ) := by
  rw [← S.macWilliams_dual (R := ℚ) j, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-! ### Weight enumerator polynomials and the homogeneous MacWilliams identity -/

/-- The homogeneous weight enumerator `A(x, y) = ∑ j ≤ n, A_j * x ^ (n - j) * y ^ j` of a
stabilizer code (Gottesman, Definition 7.1, p. 115). -/
noncomputable def weightEnumerator {R : Type*} [Semiring R] (S : StabCode ι) (x y : R) : R :=
  ∑ j ∈ range (Fintype.card ι + 1), (S.weightCount j : R) * x ^ (Fintype.card ι - j) * y ^ j

/-- The homogeneous dual weight enumerator `B(x, y) = ∑ j ≤ n, B_j * x ^ (n - j) * y ^ j` of a
stabilizer code (Gottesman, Definition 7.1, p. 115). -/
noncomputable def dualWeightEnumerator {R : Type*} [Semiring R] (S : StabCode ι) (x y : R) : R :=
  ∑ j ∈ range (Fintype.card ι + 1),
    (S.dualWeightCount j : R) * x ^ (Fintype.card ι - j) * y ^ j

/-- Evaluating the weight enumerator at `(1, 1)` gives `2 ^ r`. -/
@[simp] theorem weightEnumerator_one_one {R : Type*} [Semiring R] (S : StabCode ι) :
    S.weightEnumerator (1 : R) 1 = 2 ^ S.rank := by
  simp only [weightEnumerator, one_pow, mul_one, ← Nat.cast_sum, sum_weightCount, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Evaluating the dual weight enumerator at `(1, 1)` gives `2 ^ (n + k)`. -/
@[simp] theorem dualWeightEnumerator_one_one {R : Type*} [Semiring R] (S : StabCode ι) :
    S.dualWeightEnumerator (1 : R) 1 = 2 ^ (Fintype.card ι + S.numLogical) := by
  simp only [dualWeightEnumerator, one_pow, mul_one, ← Nat.cast_sum, sum_dualWeightCount,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Evaluating the weight enumerator at `(1, 0)` gives `A_0 = 1`. -/
@[simp] theorem weightEnumerator_one_zero {R : Type*} [Semiring R] (S : StabCode ι) :
    S.weightEnumerator (1 : R) 0 = 1 := by
  rw [weightEnumerator, sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro h
    exact absurd (mem_range.2 (Nat.succ_pos _)) h

/-- Evaluating the dual weight enumerator at `(1, 0)` gives `B_0 = 1`. -/
@[simp] theorem dualWeightEnumerator_one_zero {R : Type*} [Semiring R] (S : StabCode ι) :
    S.dualWeightEnumerator (1 : R) 0 = 1 := by
  rw [dualWeightEnumerator, sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro h
    exact absurd (mem_range.2 (Nat.succ_pos _)) h

/-- The coefficients of `(C x + C a * X) ^ k` are `a ^ i * x ^ (k - i) * (k choose i)`. -/
private theorem coeff_C_add_C_mul_X_pow {R : Type*} [CommRing R] (x a : R) (k i : ℕ) :
    ((C x + C a * X) ^ k).coeff i = a ^ i * x ^ (k - i) * (k.choose i : R) := by
  rw [add_comm, add_pow]
  have hterm : ∀ m ∈ range (k + 1),
      (C a * X) ^ m * C x ^ (k - m) * (k.choose m : R[X]) =
        C (a ^ m * x ^ (k - m) * (k.choose m : R)) * X ^ m := fun m _ => by
    simp only [mul_pow, ← C_pow, ← C_eq_natCast, C_mul]
    ring
  rw [sum_congr rfl hterm, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [mem_range, not_lt] at h
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le h)]

/-- The homogeneous generating identity of the Krawtchouk polynomials over any commutative ring:
`∑ j ≤ n, K_j(z) * x ^ (n - j) * y ^ j = (x + c * y) ^ (n - z) * (x - y) ^ z` for `z ≤ n`. -/
private theorem sum_krawtchouk_mul_pow {R : Type*} [CommRing R] (c n z : ℕ) (hz : z ≤ n)
    (x y : R) :
    ∑ j ∈ range (n + 1), (krawtchouk c n j z : R) * x ^ (n - j) * y ^ j =
      (x + (c : R) * y) ^ (n - z) * (x - y) ^ z := by
  let Q : R[X] := (C x + C ((c : R) * y) * X) ^ (n - z) * (C x + C (-y) * X) ^ z
  have hcoeff : ∀ j, Q.coeff j = (krawtchouk c n j z : R) * x ^ (n - j) * y ^ j := by
    intro j
    rw [coeff_mul, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      krawtchouk]
    push_cast
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hm)
    simp only [Prod.swap, coeff_C_add_C_mul_X_pow]
    by_cases h1 : m ≤ z
    · by_cases h2 : j - m ≤ n - z
      · have hxpow : x ^ (n - z - (j - m)) * x ^ (z - m) = x ^ (n - j) := by
          rw [← pow_add]
          congr 1
          omega
        have hypow : y ^ (j - m) * y ^ m = y ^ j := by
          rw [← pow_add]
          congr 1
          omega
        calc ((c : R) * y) ^ (j - m) * x ^ (n - z - (j - m)) * ((n - z).choose (j - m) : R) *
              ((-y) ^ m * x ^ (z - m) * (z.choose m : R))
            = (-1 : R) ^ m * (c : R) ^ (j - m) * (z.choose m : R) * ((n - z).choose (j - m) : R) *
                (x ^ (n - z - (j - m)) * x ^ (z - m)) * (y ^ (j - m) * y ^ m) := by
              rw [mul_pow, neg_eq_neg_one_mul, mul_pow]
              ring
          _ = (-1 : R) ^ m * (c : R) ^ (j - m) * (z.choose m : R) * ((n - z).choose (j - m) : R) *
                x ^ (n - j) * y ^ j := by
              rw [hxpow, hypow]
      · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h2)]
    · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h1)]
  have hdeg : Q.natDegree < n + 1 := by
    have h1 : ((C x + C ((c : R) * y) * X) ^ (n - z)).natDegree ≤ n - z := by compute_degree
    have h2 : ((C x + C (-y) * X) ^ z).natDegree ≤ z := by compute_degree
    have h3 : Q.natDegree ≤ (n - z) + z := natDegree_mul_le.trans (add_le_add h1 h2)
    omega
  have hQ : ∑ j ∈ range (n + 1), C (Q.coeff j) * X ^ j = Q :=
    (as_sum_range_C_mul_X_pow' Q hdeg).symm
  simp_rw [hcoeff] at hQ
  have heval := congrArg (evalRingHom (1 : R)) hQ
  simpa only [Q, map_sum, map_mul, map_pow, map_add, coe_evalRingHom, eval_C, eval_X, one_pow,
    mul_one, ← sub_eq_add_neg] using heval

/-- Turning a Krawtchouk relation `s * b j = ∑ i ≤ n, a i * K_j(i)` into the homogeneous
bivariate identity `s * ∑ b_j x^(n-j) y^j = ∑ a_i (x + 3y)^(n-i) (x - y)^i`. -/
private theorem enumerator_eq_of_krawtchouk {R : Type*} [CommRing R] {n : ℕ} (s : R)
    (a b : ℕ → R)
    (h : ∀ j, s * b j = ∑ i ∈ range (n + 1), a i * (krawtchouk 3 n j i : R)) (x y : R) :
    s * ∑ j ∈ range (n + 1), b j * x ^ (n - j) * y ^ j =
      ∑ i ∈ range (n + 1), a i * (x + 3 * y) ^ (n - i) * (x - y) ^ i := by
  rw [mul_sum]
  calc ∑ j ∈ range (n + 1), s * (b j * x ^ (n - j) * y ^ j)
      = ∑ j ∈ range (n + 1), (s * b j) * x ^ (n - j) * y ^ j :=
        sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          a i * ((krawtchouk 3 n j i : R) * x ^ (n - j) * y ^ j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [h j, sum_mul, sum_mul]
        exact sum_congr rfl fun _ _ => by ring
    _ = ∑ i ∈ range (n + 1), a i *
          ∑ j ∈ range (n + 1), (krawtchouk 3 n j i : R) * x ^ (n - j) * y ^ j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    _ = ∑ i ∈ range (n + 1), a i * (x + 3 * y) ^ (n - i) * (x - y) ^ i := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_krawtchouk_mul_pow 3 n i (Nat.lt_succ_iff.1 (mem_range.1 hi)) x y,
          Nat.cast_ofNat, mul_assoc]

/-- The quantum MacWilliams identity in homogeneous bivariate form over any commutative ring `R`:
`2 ^ r * B(x, y) = A(x + 3 y, x - y)` (Gottesman, Theorem 7.8, eq. (7.66), p. 118, for stabilizer
codes). -/
theorem macWilliams_enumerator {R : Type*} [CommRing R] (S : StabCode ι) (x y : R) :
    (2 ^ S.rank : R) * S.dualWeightEnumerator x y = S.weightEnumerator (x + 3 * y) (x - y) :=
  enumerator_eq_of_krawtchouk (2 ^ S.rank : R) (fun i => (S.weightCount i : R))
    (fun j => (S.dualWeightCount j : R)) (fun j => S.macWilliams j) x y

/-- The inverse quantum MacWilliams identity in homogeneous bivariate form over any commutative
ring `R`: `2 ^ (n + k) * A(x, y) = B(x + 3 y, x - y)` (Gottesman, Theorem 7.8, p. 118). -/
theorem macWilliams_dual_enumerator {R : Type*} [CommRing R] (S : StabCode ι) (x y : R) :
    (2 ^ (Fintype.card ι + S.numLogical) : R) * S.weightEnumerator x y =
      S.dualWeightEnumerator (x + 3 * y) (x - y) :=
  enumerator_eq_of_krawtchouk (2 ^ (Fintype.card ι + S.numLogical) : R)
    (fun i => (S.dualWeightCount i : R)) (fun j => (S.weightCount j : R))
    (fun j => S.macWilliams_dual j) x y

/-- The homogeneous quantum MacWilliams identity over `ℚ`:
`B(x, y) = (2 ^ r)⁻¹ * A(x + 3 y, x - y)` (Gottesman, Theorem 7.8, eq. (7.66), p. 118). -/
theorem macWilliams_enumerator_rat (S : StabCode ι) (x y : ℚ) :
    S.dualWeightEnumerator x y =
      (2 ^ S.rank : ℚ)⁻¹ * S.weightEnumerator (x + 3 * y) (x - y) := by
  rw [← S.macWilliams_enumerator x y, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- The inverse homogeneous quantum MacWilliams identity over `ℚ`:
`A(x, y) = (2 ^ (n + k))⁻¹ * B(x + 3 y, x - y)`. -/
theorem macWilliams_dual_enumerator_rat (S : StabCode ι) (x y : ℚ) :
    S.weightEnumerator x y =
      (2 ^ (Fintype.card ι + S.numLogical) : ℚ)⁻¹ *
        S.dualWeightEnumerator (x + 3 * y) (x - y) := by
  rw [← S.macWilliams_dual_enumerator x y, inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- The quantum MacWilliams identity as a univariate polynomial identity in `R[X]`:
`2 ^ r * ∑ j ≤ n, B_j X ^ j = ∑ i ≤ n, A_i (1 + 3 X) ^ (n - i) (1 - X) ^ i`
(Gottesman, Theorem 7.8, p. 118). -/
theorem macWilliams_polynomial {R : Type*} [CommRing R] (S : StabCode ι) :
    (2 ^ S.rank : R[X]) *
        ∑ j ∈ range (Fintype.card ι + 1), C (S.dualWeightCount j : R) * X ^ j =
      ∑ i ∈ range (Fintype.card ι + 1),
        C (S.weightCount i : R) * (1 + 3 * X) ^ (Fintype.card ι - i) * (1 - X) ^ i := by
  simpa [weightEnumerator, dualWeightEnumerator] using
    S.macWilliams_enumerator (1 : R[X]) X

/-- The inverse quantum MacWilliams identity as a univariate polynomial identity in `R[X]`:
`2 ^ (n + k) * ∑ j ≤ n, A_j X ^ j = ∑ i ≤ n, B_i (1 + 3 X) ^ (n - i) (1 - X) ^ i`. -/
theorem macWilliams_dual_polynomial {R : Type*} [CommRing R] (S : StabCode ι) :
    (2 ^ (Fintype.card ι + S.numLogical) : R[X]) *
        ∑ j ∈ range (Fintype.card ι + 1), C (S.weightCount j : R) * X ^ j =
      ∑ i ∈ range (Fintype.card ι + 1),
        C (S.dualWeightCount i : R) * (1 + 3 * X) ^ (Fintype.card ι - i) * (1 - X) ^ i := by
  simpa [weightEnumerator, dualWeightEnumerator] using
    S.macWilliams_dual_enumerator (1 : R[X]) X

end StabCode
