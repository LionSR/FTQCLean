/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Tradeoff
import QICLean.ManyBody.Sites.Product.ProductVector
import FTQCLean.Circuit.GateSupport
import FTQCLean.Clifford.CCZPropagation

/-!
# Schmidt-rank accounting for mobile qubits

A cut in space induces a different cut of the register after a move. Crossing it with one
qubit can double the Schmidt rank, as can applying a CZ across it. A single-site branch
operator (possibly nonunitary) is free. These rules compose along any fixed branch and
apply to the actual matrices of the operations.
-/

open Finset Matrix
open scoped ComplexOrder
open ManyBody (cutMatrix cutRank cutRank_compl cutRank_le_prod_card)

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {p q r : ι → Point} {E F : List Link}
  {K M : Matrix (ι → F2) (ι → F2) ℂ}

theorem crossings_append (E F : List Link) (U : Finset Point) :
    crossings (E ++ F) U = crossings E U + crossings F U := by
  simp [crossings]

/-- One link per atom between two snapshots. Coincident endpoints cost zero. -/
noncomputable def moveLinks (p q : ι → Point) : List Link :=
  (univ : Finset ι).toList.map fun i ↦ (p i, q i)

omit [DecidableEq ι] in
theorem sum_moveLinks (p q : ι → Point) (f : Link → ℕ) :
    ((moveLinks p q).map f).sum = ∑ i, f (p i, q i) := by
  classical
  rw [moveLinks, List.map_map, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

theorem crossings_moveLinks (p q : ι → Point) (U : Finset Point) :
    crossings (moveLinks p q) U =
      (sites q U \ sites p U).card + (sites p U \ sites q U).card := by
  rw [crossings, sum_moveLinks]
  have card_diff (x y : ι → Point) : (sites x U \ sites y U).card =
      ∑ i, if x i ∈ U ∧ y i ∉ U then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext i
    simp
  rw [card_diff, card_diff, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hp : p i ∈ U <;> by_cases hq : q i ∈ U <;> simp [crosses, hp, hq]

omit [Fintype ι] in
private theorem rank_union [Finite ι] (ψ : (ι → F2) → ℂ) {A D : Finset ι} (h : Disjoint A D) :
    cutRank (A ∪ D) ψ ≤ 2 ^ A.card * cutRank D ψ := by
  let := Fintype.ofFinite ι
  have hprod : cutRank A ψ ≤ 2 ^ A.card := by
    simpa [F2, ZMod.card] using cutRank_le_prod_card (D := A) ψ
  refine le_trans ?_ (Nat.mul_le_mul_right _ hprod)
  let v : EuclideanSpace ℂ (ι → F2) := WithLp.toLp 2 ψ
  have he (S : Finset ι) :
      (ManyBody.regionMatrix (vecMulVec ψ (star ψ)) S).rank = cutRank S ψ :=
    ManyBody.rank_regionState_eq_cutRank (X := fun _ : ι ↦ F2) v S
  rw [← he, ← he, ← he]
  exact ManyBody.rank_regionMatrix_union_le _ (posSemidef_vecMulVec_self_star _) A D h

omit [Fintype ι] in
/-- Moving a register across a fixed spatial cut costs at most one factor of two per qubit
which changes sides. There is no assumption on how the input is entangled. -/
theorem cutRank_change [Finite ι] (ψ : (ι → F2) → ℂ) (S T : Finset ι) :
    cutRank T ψ ≤ 2 ^ ((T \ S).card + (S \ T).card) * cutRank S ψ := by
  let := Fintype.ofFinite ι
  have h₁ := rank_union ψ (disjoint_sdiff_inter T S)
  rw [sdiff_union_inter] at h₁
  have hd : Disjoint (S \ T) Sᶜ := disjoint_left.mpr fun _ hi hj ↦
    (mem_compl.mp hj) (mem_sdiff.mp hi).1
  have he : S \ T ∪ Sᶜ = (T ∩ S)ᶜ := by ext; simp; tauto
  have h₂ := rank_union ψ hd
  rw [he, cutRank_compl, cutRank_compl] at h₂
  rw [pow_add, mul_assoc]
  exact h₁.trans (Nat.mul_le_mul_left _ h₂)

/-- A branch with matrix `K` has the indicated rank growth between two placements. -/
def Acts (p q : ι → Point) (E : List Link) (K : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ (U : Finset Point) (ψ : (ι → F2) → ℂ),
    cutRank (sites q U) (K *ᵥ ψ) ≤ 2 ^ crossings E U * cutRank (sites p U) ψ

theorem Acts.one (p : ι → Point) : Acts p p [] 1 := by
  intro U ψ
  simp [crossings]

theorem Acts.move (p q : ι → Point) : Acts p q (moveLinks p q) 1 := by
  intro U ψ
  rw [one_mulVec, crossings_moveLinks]
  exact cutRank_change ψ _ _

theorem Acts.comp (h : Acts p q E K) (h' : Acts q r F M) :
    Acts p r (E ++ F) (M * K) := by
  intro U ψ
  rw [crossings_append, add_comm, pow_add, mul_assoc, ← mulVec_mulVec]
  exact (h' U _).trans (Nat.mul_le_mul_left _ (h U ψ))

theorem Acts.pays (h : Acts p q E K) {ψ : (ι → F2) → ℂ} (hψ : Pays p F ψ) :
    Pays q (F ++ E) (K *ᵥ ψ) := by
  intro U
  rw [crossings_append, add_comm, pow_add]
  exact (h U ψ).trans (Nat.mul_le_mul_left _ (hψ U))

/-- An arbitrary tensor product pays for all cuts without links. -/
theorem pays_product (p : ι → Point) (v : ι → F2 → ℂ) :
    Pays p [] (fun x ↦ ∏ i, v i (x i)) := by
  intro U
  let S := sites p U
  let a := fun x : {i // i ∈ S} → F2 ↦ ∏ i, v i.val (x i)
  let b := fun y : {i // i ∉ S} → F2 ↦ ∏ i, v i.val (y i)
  have he : cutMatrix S (fun x : ι → F2 ↦ ∏ i, v i (x i)) = vecMulVec a b := by
    ext x y
    exact QuantumCircuit.productVector_cutEquiv_symm v S x y
  change (cutMatrix S _).rank ≤ _
  rw [he]
  exact rank_vecMulVec_le _ _

private theorem one_site_le {S : Finset ι} (hK : K.IsSupportedOn S) (hs : S.card ≤ 1)
    (D : Finset ι) (ψ : (ι → F2) → ℂ) : cutRank D (K *ᵥ ψ) ≤ cutRank D ψ := by
  refine ManyBody.cutRank_mulVec_le_of_mem_supportedOperators (S := S) hK ?_ ψ
  by_cases h : Disjoint S D
  · exact Or.inr h
  obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h
  exact Or.inl fun j hj ↦ (card_le_one_iff.mp hs hi hj) ▸ hi'

/-- This includes conditioning on any outcome of a local measurement. -/
theorem Acts.single (p : ι → Point) {S : Finset ι} (hK : K.IsSupportedOn S) (hs : S.card ≤ 1) :
    Acts p p [] K := by
  intro U ψ
  simpa [crossings] using one_site_le hK hs (sites p U) ψ

private theorem cz_le (a b : ι) (D : Finset ι) (ψ : (ι → F2) → ℂ) :
    cutRank D (Clifford.cz a b *ᵥ ψ) ≤ 2 * cutRank D ψ := by
  let Z := fun i : ι ↦ Pauli.toMatrix (Pauli.Z i)
  have hz (i : ι) : (Z i).IsSupportedOn {i} := by
    simpa only [GenPauli.support_Z] using Pauli.isSupportedOn_toMatrix (Pauli.Z i)
  let A := (1 / 2 : ℂ) • (1 + Z a)
  let B := (1 / 2 : ℂ) • (1 - Z a)
  have hA : A.IsSupportedOn {a} := ((isSupportedOn_one _).add (hz a)).smul _
  have hB : B.IsSupportedOn {a} := ((isSupportedOn_one _).sub (hz a)).smul _
  have he : Clifford.cz a b = A + B * Z b := by
    rw [Clifford.cz_eq_pauli_sum]
    simp only [A, B, Z, smul_mul_assoc, Matrix.sub_mul, Matrix.one_mul, ← smul_add, ← add_sub_assoc]
  rw [he, add_mulVec, ← mulVec_mulVec, cutRank, ManyBody.cutMatrix_add, two_mul]
  exact (rank_add_le ..).trans (Nat.add_le_add (one_site_le hA (by simp) D ψ)
    ((one_site_le hB (by simp) D _).trans (one_site_le (hz b) (by simp) D ψ)))

/-- A Rydberg CZ needs one link, including when its two sites lie on opposite sides. -/
theorem Acts.cz (p : ι → Point) {a b : ι} (hab : a ≠ b) :
    Acts p p [(p a, p b)] (Clifford.cz a b) := by
  intro U ψ
  simp only [crossings, List.map_singleton, List.sum_singleton, crosses]
  split
  · rename_i hx
    rw [pow_zero, one_mul]
    have hg : (Clifford.cz a b).IsSupportedOn {a, b} :=
      (CliffordGate.CZ a b hab).isSupportedOn_toMatrix
    refine ManyBody.cutRank_mulVec_le_of_mem_supportedOperators (S := {a, b}) hg ?_ ψ
    by_cases ha : p a ∈ U
    · left
      simp [insert_subset_iff, ha, hx.mp ha]
    · right
      simp [ha, hx.not.mp ha]
  · rw [pow_one]
    exact cz_le a b _ ψ

end AtomArray.Transport
