/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.RandomSparseGeneric

/-!
# High-rank words in a random dual tensor code

Let `C₁ = ofGenerator G` and `C₂ = ofCheck H` with `G, H` uniform `k × n` matrices. This file
bounds the probability that a fixed word `x` of column rank `m` lies in `C₁ ⊞ C₂`.

The argument replaces Kalachev–Panteleev's Lemma 4. That lemma is stated for uniform subspaces,
and its displayed proof uses the wrong codimension. Here:

* If `x ∈ C₁ ⊞ C₂`, every row `h` of `H` satisfies `x h ∈ C₁`. So the rows of `H` lie in
  `P_G = x⁻¹(C₁)`, which has dimension at most `n - m + dim (X ∩ C₁)`. Here `X` is the column
  space of `x`.
* If `dim (X ∩ C₁) < j`, at most `q^{k (n - m + j - 1)}` matrices `H` qualify.
* `dim (X ∩ C₁) ≥ j` needs `j` independent words of `X` in the row space of `G`. This has
  probability at most `q^{m j} q^{k j} q^{-n j}`. It is impossible when `j > k`.

Taking `j = ⌈m / 2⌉` when `m ≤ 2k` and `j = k + 1` otherwise gives probability at most
`2 q^{-k ⌈(t + 1) / 2⌉}` for every `m > t`, when `4 k ≤ n` and `t < 2 k`. A union bound over the
words of weight at most `w` follows.

## Main results

* `LinearCode.colComb`, `LinearCode.colComb_mem_of_mem_dualTensor`.
* `LinearCode.finrank_rowSpace`: the row and column spaces have the same dimension.
* `LinearCode.card_mem_dualTensor_sub_le`, `LinearCode.card_mem_dualTensor_le`,
  `LinearCode.card_mem_dualTensor_mul_le`.
* `LinearCode.card_exists_highRank_le`.

## References

* G. Kalachev and P. Panteleev, *Two-sided robustly testable codes*, arXiv:2206.09973, Lemma 4
  and the proof of Theorem 1.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

variable {K ι ι₁ ι₂ κ κ₁ κ₂ : Type*} [Field K]

/-! ### Column combinations -/

section Columns

variable [Fintype ι₂]

/-- The combination `v ↦ ∑ⱼ vⱼ x_{·, j}` of the columns of an array. -/
def colComb (x : ι₁ × ι₂ → K) : (ι₂ → K) →ₗ[K] (ι₁ → K) :=
  Matrix.mulVecLin (Matrix.of fun i j => x (i, j))

theorem range_colComb (x : ι₁ × ι₂ → K) : LinearMap.range (colComb x) = colSpace x := rfl

/-- **Column combinations of a dual tensor word**: if `x ∈ C₁ ⊞ C₂`, then `x v ∈ C₁` for every
`v ∈ C₂^⊥`. -/
theorem colComb_mem_of_mem_dualTensor [Finite ι₁] {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {x : ι₁ × ι₂ → K} (hx : x ∈ dualTensor C₁ C₂) {v : ι₂ → K} (hv : v ∈ C₂.dual) :
    colComb x v ∈ C₁ := by
  cases nonempty_fintype ι₁
  refine map_rowComb_dual_le (transp_mem_dualTensor hx) ⟨v, hv, ?_⟩
  funext i
  simp only [rowComb_apply, colComb, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, transp, mul_comm]

/-- The row and column spaces of an array have the same dimension. -/
theorem finrank_rowSpace [Fintype ι₁] (x : ι₁ × ι₂ → K) :
    finrank K (rowSpace x) = finrank K (colSpace x) := by
  rw [← colSpace_transp]
  have h := Matrix.rank_transpose (Matrix.of fun i j => x (i, j))
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at h
  exact h

/-- The preimage of `U` under the column combinations has dimension at most
`n₂ - dim X + dim (X ∩ U)`. -/
theorem finrank_comap_colComb_add_le [Finite ι₁] (x : ι₁ × ι₂ → K) (U : LinearCode K ι₁) :
    finrank K (U.comap (colComb x)) + finrank K (colSpace x) ≤
      Fintype.card ι₂ + finrank K (colSpace x ⊓ U : LinearCode K ι₁) := by
  set f := colComb x
  set P := U.comap f
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have h3 : finrank K (LinearMap.ker (f.domRestrict P)) ≤ finrank K (LinearMap.ker f) := by
    rw [LinearMap.ker_domRestrict,
      (Submodule.equivMapOfInjective _ P.injective_subtype _).finrank_eq,
      Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have h4 : LinearMap.range f = colSpace x := rfl
  rw [h4] at h1 h2
  omega

end Columns

/-- `X' ∩ U` has at most the codimension in `X'` that `X ∩ U` has in `X ≥ X'`. -/
theorem finrank_inf_add_le [Finite ι] {X X' U : Submodule K (ι → K)} (h : X' ≤ X) :
    finrank K (X ⊓ U : Submodule K (ι → K)) + finrank K X' ≤
      finrank K X + finrank K (X' ⊓ U : Submodule K (ι → K)) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ U) X'
  have h2 : finrank K ((X ⊓ U) ⊔ X' : Submodule K (ι → K)) ≤ finrank K X :=
    Submodule.finrank_mono (sup_le inf_le_left h)
  have h3 : finrank K ((X ⊓ U) ⊓ X' : Submodule K (ι → K)) ≤
      finrank K (X' ⊓ U : Submodule K (ι → K)) :=
    Submodule.finrank_mono (le_inf inf_le_right (inf_le_left.trans inf_le_right))
  omega

/-! ### Counting matrices -/

section Count

variable [Fintype K]

open scoped Classical in
/-- Matrices whose rows all lie in `P`. -/
theorem card_forall_row_mem [Fintype ι] [Fintype κ] (P : Submodule K (ι → K)) :
    #{H : Matrix κ ι K | ∀ r, H r ∈ P} = (Fintype.card K ^ finrank K P) ^ Fintype.card κ := by
  have e : {H : Matrix κ ι K // ∀ r, H r ∈ P} ≃ (κ → P) :=
    Equiv.subtypePiEquivPi (p := fun _ y => y ∈ P)
  rw [← Fintype.card_subtype (p := fun H : Matrix κ ι K => ∀ r, H r ∈ P), Fintype.card_congr e,
    Fintype.card_fun, card_eq_pow_finrank (K := K) (V := P)]

omit [Field K] in
theorem card_matrix [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    Fintype.card (Matrix κ ι K) = Fintype.card K ^ (Fintype.card ι * Fintype.card κ) := by
  rw [Fintype.card_eq_nat_card]
  simp [Matrix, ← pow_mul]

open scoped Classical in
/-- **A random row space rarely meets a fixed space `X` in dimension `j`.** -/
theorem card_le_finrank_inf_ofGenerator_le [Fintype ι] [Fintype κ] (X : Submodule K (ι → K))
    (j : ℕ) :
    #{G : Matrix κ ι K | j ≤ finrank K (X ⊓ ofGenerator G : LinearCode K ι)} ≤
      (Fintype.card K ^ finrank K X) ^ j *
        ((Fintype.card K ^ Fintype.card κ) ^ j *
          Fintype.card K ^ (Fintype.card ι * (Fintype.card κ - j))) := by
  have hsub : ({G : Matrix κ ι K | j ≤ finrank K (X ⊓ ofGenerator G : LinearCode K ι)} :
      Finset _) ⊆ (univ : Finset (Fin j → X)).biUnion fun u =>
        {G : Matrix κ ι K | LinearIndependent K (fun l => (u l : ι → K)) ∧
          ∀ l, (u l : ι → K) ∈ ofGenerator G} := by
    intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    obtain ⟨w, hw, hwU⟩ := exists_linearIndependent_mem hG
    refine mem_biUnion.2 ⟨fun l => ⟨w l, (hwU l).1⟩, mem_univ _, ?_⟩
    exact mem_filter.2 ⟨mem_univ _, hw, fun l => (hwU l).2⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hinner : ∀ u : Fin j → X,
      #{G : Matrix κ ι K | LinearIndependent K (fun l => (u l : ι → K)) ∧
          ∀ l, (u l : ι → K) ∈ ofGenerator G} ≤
        (Fintype.card K ^ Fintype.card κ) ^ j *
          Fintype.card K ^ (Fintype.card ι * (Fintype.card κ - j)) := by
    intro u
    by_cases hli : LinearIndependent K (fun l => (u l : ι → K))
    · refine le_trans (card_le_card fun G hG => ?_) (card_forall_mem_ofGenerator_le hli)
      simp only [mem_filter, mem_univ, true_and] at hG ⊢
      exact hG.2
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun G _ h => hli h.1)]
      exact Nat.zero_le _
  refine (sum_le_sum fun u _ => hinner u).trans (le_of_eq ?_)
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    card_eq_pow_finrank (K := K) (V := X)]

open scoped Classical in
/-- A row space of a `κ`-row matrix has dimension at most `|κ|`. -/
theorem card_le_finrank_inf_ofGenerator_eq_zero [Fintype ι] [Fintype κ]
    (X : Submodule K (ι → K)) {j : ℕ} (hj : Fintype.card κ < j) :
    #{G : Matrix κ ι K | j ≤ finrank K (X ⊓ ofGenerator G : LinearCode K ι)} = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun G _ h => ?_)
  have h1 : finrank K (X ⊓ ofGenerator G : LinearCode K ι) ≤ finrank K (ofGenerator G) :=
    Submodule.finrank_mono inf_le_right
  have h2 : finrank K (ofGenerator G) ≤ Fintype.card κ := by
    rw [finrank_ofGenerator]
    exact Matrix.rank_le_card_height G
  omega

variable [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]

open scoped Classical in
/-- **A fixed word in a random dual tensor code**, through a subspace `X'` of its column space. -/
theorem card_mem_dualTensor_sub_le (x : ι₁ × ι₂ → K) {X' : Submodule K (ι₁ → K)}
    (hX' : X' ≤ colSpace x) {j : ℕ} (hj : 1 ≤ j) :
    #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)} ≤
      #{G : Matrix κ₁ ι₁ K | j ≤ finrank K (X' ⊓ ofGenerator G : LinearCode K ι₁)} *
          Fintype.card K ^ (Fintype.card ι₂ * Fintype.card κ₂) +
        Fintype.card K ^ (Fintype.card ι₁ * Fintype.card κ₁) *
          (Fintype.card K ^ (Fintype.card ι₂ + (j - 1) - finrank K X')) ^ Fintype.card κ₂ := by
  set A := Fintype.card K ^ (Fintype.card ι₂ * Fintype.card κ₂)
  set B := (Fintype.card K ^ (Fintype.card ι₂ + (j - 1) - finrank K X')) ^ Fintype.card κ₂
  set bad : Matrix κ₁ ι₁ K → Prop :=
    fun G => j ≤ finrank K (X' ⊓ ofGenerator G : LinearCode K ι₁)
  have hfib : ∀ G : Matrix κ₁ ι₁ K,
      #{H : Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator G) (ofCheck H)} ≤
        if bad G then A else B := by
    intro G
    split_ifs with hG
    · exact (card_le_univ (α := Matrix κ₂ ι₂ K) _).trans (le_of_eq card_matrix)
    · set P := (ofGenerator G).comap (colComb x)
      have hsub : ({H : Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator G) (ofCheck H)} :
          Finset _) ⊆ ({H : Matrix κ₂ ι₂ K | ∀ r, H r ∈ P} : Finset _) := by
        intro H hH
        simp only [mem_filter, mem_univ, true_and] at hH ⊢
        intro r
        refine colComb_mem_of_mem_dualTensor hH ?_
        rw [dual_ofCheck]
        exact row_mem_ofGenerator H r
      refine (card_le_card hsub).trans ?_
      rw [card_forall_row_mem P]
      refine Nat.pow_le_pow_left (Nat.pow_le_pow_right Fintype.card_pos ?_) _
      have h1 : finrank K P + finrank K X' ≤ Fintype.card ι₂ + (j - 1) := by
        have h2 := finrank_comap_colComb_add_le x (ofGenerator G)
        have h3 := finrank_inf_add_le (U := ofGenerator G) hX'
        simp only [bad, not_le] at hG
        change finrank K P + _ ≤ _ at h2
        omega
      exact Nat.le_sub_of_add_le h1
  have hsplit : #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K |
        x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)} =
      ∑ G : Matrix κ₁ ι₁ K, #{H : Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator G) (ofCheck H)} := by
    rw [card_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun G _ => ?_
    rw [card_filter]
  rw [hsplit]
  refine (sum_le_sum fun G _ => hfib G).trans ?_
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  refine add_le_add (le_of_eq (by congr 1)) ?_
  exact Nat.mul_le_mul_right _ ((card_le_univ (α := Matrix κ₁ ι₁ K) _).trans
    (le_of_eq card_matrix))

open scoped Classical in
/-- **A fixed word in a random dual tensor code**, for any splitting level `j ≥ 1`. -/
theorem card_mem_dualTensor_le (x : ι₁ × ι₂ → K) {j : ℕ} (hj : 1 ≤ j) :
    #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)} ≤
      #{G : Matrix κ₁ ι₁ K | j ≤ finrank K (colSpace x ⊓ ofGenerator G : LinearCode K ι₁)} *
          Fintype.card K ^ (Fintype.card ι₂ * Fintype.card κ₂) +
        Fintype.card K ^ (Fintype.card ι₁ * Fintype.card κ₁) *
          (Fintype.card K ^ (Fintype.card ι₂ + (j - 1) - finrank K (colSpace x))) ^
            Fintype.card κ₂ :=
  card_mem_dualTensor_sub_le x le_rfl hj

open scoped Classical in
/-- **High-rank words are rarely in a random dual tensor code.** With `n`-column, `k`-row
matrices, `4 k ≤ n` and `t < 2 k`, a word of column rank above `t` lies in
`ofGenerator G ⊞ ofCheck H` for at most `2 q^{2 n k - k ⌈(t + 1) / 2⌉}` pairs `(G, H)`. -/
theorem card_mem_dualTensor_mul_le (x : ι₁ × ι₂ → K) {n k t : ℕ}
    (hι₁ : Fintype.card ι₁ = n) (hι₂ : Fintype.card ι₂ = n) (hκ₁ : Fintype.card κ₁ = k)
    (hκ₂ : Fintype.card κ₂ = k) (hn : 4 * k ≤ n) (ht : t + 1 ≤ 2 * k)
    (hm : t < finrank K (colSpace x)) :
    #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)} *
        Fintype.card K ^ (k * ((t + 1) / 2)) ≤ 2 * Fintype.card K ^ (2 * (n * k)) := by
  set q := Fintype.card K
  set m := finrank K (colSpace x)
  have hq : 1 ≤ q := Fintype.card_pos
  have hmn : m ≤ n := by
    have := Submodule.finrank_le (colSpace x)
    rwa [Module.finrank_fintype_fun_eq_card, hι₁] at this
  set j₀ := (t + 1) / 2
  have hj₀ : j₀ ≤ k := by omega
  set N := #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K |
    x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)}
  by_cases hm2 : m ≤ 2 * k
  · set j := (m + 1) / 2
    have hj1 : 1 ≤ j := by omega
    have hjk : j ≤ k := by omega
    have h := card_mem_dualTensor_le (κ₁ := κ₁) (κ₂ := κ₂) x hj1
    have hbad := card_le_finrank_inf_ofGenerator_le (κ := κ₁) (colSpace x) j
    simp only [hι₁, hι₂, hκ₁, hκ₂] at h hbad
    have e1 : (q ^ m) ^ j * ((q ^ k) ^ j * q ^ (n * (k - j))) * q ^ (n * k) * q ^ (k * j₀) ≤
        q ^ (2 * (n * k)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right hq
      have h0 : n * (k - j) + n * j = n * k := by rw [← mul_add, Nat.sub_add_cancel hjk]
      have h1 : k * j₀ ≤ k * j := Nat.mul_le_mul_left _ (by omega)
      have h2 : (m + 2 * k) * j ≤ n * j := Nat.mul_le_mul_right _ (by omega)
      have h3 : (m + 2 * k) * j = m * j + k * j + k * j := by ring
      omega
    have e2 : q ^ (n * k) * (q ^ (n + (j - 1) - m)) ^ k * q ^ (k * j₀) ≤ q ^ (2 * (n * k)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right hq
      have h1 : n + (j - 1) - m + j₀ ≤ n := by omega
      have h2 := Nat.mul_le_mul_left k h1
      rw [mul_add] at h2
      have h3 : (n + (j - 1) - m) * k = k * (n + (j - 1) - m) := mul_comm _ _
      have h4 : n * k = k * n := mul_comm _ _
      omega
    calc N * q ^ (k * j₀)
        ≤ (#{G : Matrix κ₁ ι₁ K | j ≤ finrank K (colSpace x ⊓ ofGenerator G : LinearCode K ι₁)} *
            q ^ (n * k) + q ^ (n * k) * (q ^ (n + (j - 1) - m)) ^ k) * q ^ (k * j₀) :=
          Nat.mul_le_mul_right _ h
      _ ≤ ((q ^ m) ^ j * ((q ^ k) ^ j * q ^ (n * (k - j))) * q ^ (n * k) +
            q ^ (n * k) * (q ^ (n + (j - 1) - m)) ^ k) * q ^ (k * j₀) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hbad) _)
      _ = (q ^ m) ^ j * ((q ^ k) ^ j * q ^ (n * (k - j))) * q ^ (n * k) * q ^ (k * j₀) +
            q ^ (n * k) * (q ^ (n + (j - 1) - m)) ^ k * q ^ (k * j₀) := add_mul _ _ _
      _ ≤ q ^ (2 * (n * k)) + q ^ (2 * (n * k)) := Nat.add_le_add e1 e2
      _ = 2 * q ^ (2 * (n * k)) := (two_mul _).symm
  · have h := card_mem_dualTensor_le (κ₁ := κ₁) (κ₂ := κ₂) x (j := k + 1) (by omega)
    have hbad := card_le_finrank_inf_ofGenerator_eq_zero (κ := κ₁) (colSpace x) (j := k + 1)
      (by omega)
    rw [hbad, zero_mul, zero_add] at h
    simp only [hι₁, hι₂, hκ₁, hκ₂, Nat.add_sub_cancel] at h
    have e2 : q ^ (n * k) * (q ^ (n + k - m)) ^ k * q ^ (k * j₀) ≤ q ^ (2 * (n * k)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right hq
      have h1 : n + k - m + j₀ ≤ n := by omega
      have h2 := Nat.mul_le_mul_left k h1
      rw [mul_add] at h2
      have h3 : (n + k - m) * k = k * (n + k - m) := mul_comm _ _
      have h4 : n * k = k * n := mul_comm _ _
      omega
    calc N * q ^ (k * j₀) ≤ q ^ (n * k) * (q ^ (n + k - m)) ^ k * q ^ (k * j₀) :=
          Nat.mul_le_mul_right _ h
      _ ≤ q ^ (2 * (n * k)) := e2
      _ ≤ 2 * q ^ (2 * (n * k)) := Nat.le_mul_of_pos_left _ two_pos

open scoped Classical in
/-- **Union bound over light high-rank words.** -/
theorem card_exists_highRank_le [DecidableEq K] (w t D E : ℕ)
    (hB : ∀ x : ι₁ × ι₂ → K, t < finrank K (colSpace x) →
      #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)} *
        D ≤ E) :
    #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K | ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
        hammingNorm x ≤ w ∧ t < finrank K (colSpace x)} * D ≤
      hammingBallCard (Fintype.card K) (Fintype.card ι₁ * Fintype.card ι₂) w * E := by
  set light : Finset (ι₁ × ι₂ → K) := {x | hammingNorm x ≤ w ∧ t < finrank K (colSpace x)}
  have hsub : ({p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K |
      ∃ x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2),
        hammingNorm x ≤ w ∧ t < finrank K (colSpace x)} : Finset _) ⊆
      light.biUnion fun x =>
        {p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K | x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)} := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨x, hx, hw, ht⟩ := hp
    exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, hw, ht⟩, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have hlight : light.card ≤ hammingBallCard (Fintype.card K) (Fintype.card ι₁ * Fintype.card ι₂)
      w := by
    rw [← Fintype.card_prod, ← card_hammingNorm_le w]
    exact card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.1⟩
  calc _ ≤ (∑ x ∈ light, #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K |
          x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)}) * D :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ x ∈ light, #{p : Matrix κ₁ ι₁ K × Matrix κ₂ ι₂ K |
          x ∈ dualTensor (ofGenerator p.1) (ofCheck p.2)} * D := sum_mul _ _ _
    _ ≤ ∑ _x ∈ light, E := sum_le_sum fun x hx => hB x (mem_filter.1 hx).2.2
    _ = light.card * E := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hlight

end Count

end LinearCode
