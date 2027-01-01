/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Bounds.Singleton
import Mathlib.Data.Nat.Choose.Sum

/-!
# The weight distribution of MDS codes

The number of codewords of each weight in a linear MDS code is determined by `n`, `k` and `q`
alone (`LinearCode.card_weight_eq`):

`A_w = (n choose w) ∑_{u ≤ w} (-1)^{w - u} (w choose u) q^{u + k - n}`,

with `u + k - n` truncated at `0`.

**Supported subcodes.** The codewords vanishing outside a set `T` of coordinates form a
subspace of dimension `#T + k - n` (`LinearCode.finrank_inf_vanishOff`): if `#T + k < n` a nonzero
such codeword would have weight below `n - k + 1`; otherwise the codewords restrict onto the
complement of `T`, because restriction to any `k` coordinates is a bijection.

**Möbius inversion.** Counting words by their exact support from the counts by support
containment uses `∑_{S ⊆ U ⊆ T} (-1)^{#T - #U} = [S = T]` (`LinearCode.card_support_eq`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 11, §3,
  Theorem 6.
-/

open Finset Module

namespace LinearCode

variable {K ι : Type*} [Field K]

/-- The words vanishing outside `T`. -/
def vanishOff (T : Finset ι) : Submodule K (ι → K) where
  carrier := {c | ∀ i ∉ T, c i = 0}
  add_mem' {a b} ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' a c hc i hi := by simp [hc i hi]

theorem mem_vanishOff {T : Finset ι} {c : ι → K} : c ∈ vanishOff T ↔ ∀ i ∉ T, c i = 0 :=
  Iff.rfl

/-- The words vanishing outside `T` form a space of dimension `#T`. -/
theorem finrank_vanishOff (T : Finset ι) : finrank K (vanishOff (K := K) T) = #T := by
  classical
  let e : vanishOff (K := K) T ≃ₗ[K] (T → K) :=
    { toFun := fun w i => w.val i
      invFun := fun f => ⟨fun i => if h : i ∈ T then f ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => by
        ext i
        by_cases hi : i ∈ T
        · simp [hi]
        · simp [hi, w.property i hi]
      right_inv := fun f => by
        funext i
        simp }
  rw [e.finrank_eq, finrank_coord]

variable [Fintype ι] [DecidableEq K]

/-- **Supported subcodes of MDS codes.** If every nonzero codeword of `C` has weight at least
`n + 1 - k`, the codewords vanishing outside `T` form a space of dimension `#T + k - n`. -/
theorem finrank_inf_vanishOff (C : LinearCode K ι)
    (hd : ∀ c ∈ C, c ≠ 0 → Fintype.card ι + 1 - finrank K C ≤ hammingNorm c) (T : Finset ι) :
    finrank K (C ⊓ vanishOff T : Submodule K (ι → K)) = #T + finrank K C - Fintype.card ι := by
  classical
  set n := Fintype.card ι
  set k := finrank K C
  have hkn : k ≤ n := by simpa using Submodule.finrank_le C
  have hTn : #T ≤ n := card_le_univ T
  by_cases hT : #T + k < n
  · rw [Nat.sub_eq_zero_of_le hT.le, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro c ⟨hc, hcT⟩
    by_contra hne
    have h1 := hd c hc hne
    have h2 : hammingNorm c ≤ n - #Tᶜ :=
      hammingNorm_le_card_sub fun i hi => hcT i (mem_compl.1 hi)
    rw [card_compl] at h2
    omega
  · push Not at hT
    have hsup : C ⊔ vanishOff T = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨S, hTS, -, hS⟩ := exists_subsuperset_card_eq (subset_univ Tᶜ)
        (n := k) (by rw [card_compl]; omega) (by rw [card_univ]; exact hkn)
      have hinj : Function.Injective (restrictTo C S) := by
        refine restrictTo_injective ?_
        refine lt_of_lt_of_le ?_ ((natCast_le_minDist_iff C).2 hd)
        rw [hS]
        exact_mod_cast (by omega)
      have hsurj : Function.Surjective (restrictTo C S) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [finrank_coord, hS])).1 hinj
      obtain ⟨c, hc⟩ := hsurj fun i => y i
      have hy : y = c.val + (y - c.val) := by abel
      rw [hy]
      refine Submodule.add_mem_sup c.property fun i hi => ?_
      have hiS : i ∈ S := hTS (mem_compl.2 hi)
      have := congrFun hc ⟨i, hiS⟩
      simp only [restrictTo_apply] at this
      simp [this]
    have h := Submodule.finrank_sup_add_finrank_inf_eq C (vanishOff (K := K) T)
    rw [hsup, finrank_top, finrank_vanishOff, Module.finrank_fintype_fun_eq_card] at h
    omega

/-- The support of a word. -/
def wordSupp (c : ι → K) : Finset ι := {i | c i ≠ 0}

theorem wordSupp_subset_iff {c : ι → K} {U : Finset ι} : wordSupp c ⊆ U ↔ ∀ i ∉ U, c i = 0 := by
  constructor
  · intro h i hi
    by_contra hne
    exact hi (h (by simp [wordSupp, hne]))
  · intro h i hi
    by_contra hiU
    simp only [wordSupp, mem_filter, mem_univ, true_and] at hi
    exact hi (h i hiU)

omit [Fintype ι] [DecidableEq K] in
/-- `∑_{U ⊆ T, S ⊆ U} (-1)^{#T - #U} = [S = T]`. -/
theorem sum_powerset_neg_one_pow [DecidableEq ι] (S T : Finset ι) :
    ∑ U ∈ T.powerset, (-1 : ℤ) ^ (#T - #U) * (if S ⊆ U then 1 else 0) =
      if S = T then 1 else 0 := by
  by_cases hST : S ⊆ T
  · simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    have h := sum_powerset_neg_one_pow_card (x := T \ S)
    have hbij : ∑ U ∈ T.powerset with S ⊆ U, (-1 : ℤ) ^ (#T - #U) =
        ∑ W ∈ (T \ S).powerset, (-1 : ℤ) ^ #W := by
      refine sum_nbij' (fun U => T \ U) (fun W => T \ W) ?_ ?_ ?_ ?_ ?_
      · intro U hU
        simp only [mem_filter, mem_powerset] at hU
        simp only [mem_powerset]
        exact sdiff_subset_sdiff (le_refl T) hU.2
      · intro W hW
        simp only [mem_powerset] at hW
        simp only [mem_filter, mem_powerset]
        refine ⟨sdiff_subset, fun i hi => ?_⟩
        rw [mem_sdiff]
        exact ⟨hST hi, fun h' => (mem_sdiff.1 (hW h')).2 hi⟩
      · intro U hU
        simp only [mem_filter, mem_powerset] at hU
        exact Finset.sdiff_sdiff_eq_self hU.1
      · intro W hW
        simp only [mem_powerset] at hW
        exact Finset.sdiff_sdiff_eq_self (hW.trans sdiff_subset)
      · intro U hU
        simp only [mem_filter, mem_powerset] at hU
        rw [card_sdiff_of_subset hU.1]
    rw [hbij, h]
    congr 1
    exact propext ⟨fun h' => le_antisymm hST (sdiff_eq_empty_iff_subset.1 h'),
      fun h' => by simp [h']⟩
  · rw [ite_eq_right (fun h => hST (by rw [h]))]
    refine sum_eq_zero fun U hU => ?_
    rw [ite_eq_right (fun h => hST (h.trans (mem_powerset.1 hU))), mul_zero]

/-- **Möbius inversion.** The words of a set `X` with support exactly `T` are counted by the
words with support inside the subsets of `T`. -/
theorem card_support_eq [DecidableEq ι] (X : Finset (ι → K)) (T : Finset ι) :
    (#{x ∈ X | wordSupp x = T} : ℤ) =
      ∑ U ∈ T.powerset, (-1 : ℤ) ^ (#T - #U) * #{x ∈ X | wordSupp x ⊆ U} := by
  simp_rw [card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← sum_powerset_neg_one_pow (wordSupp x) T]
  refine sum_congr rfl fun U _ => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

variable [Fintype K]

open scoped Classical in
/-- **The weight distribution of an MDS code.** If every nonzero codeword of `C` has weight at
least `n + 1 - k`, the number of codewords of weight `w` is
`(n choose w) ∑_{u ≤ w} (-1)^{w - u} (w choose u) q^{u + k - n}`. -/
theorem card_weight_eq (C : LinearCode K ι)
    (hd : ∀ c ∈ C, c ≠ 0 → Fintype.card ι + 1 - finrank K C ≤ hammingNorm c) (w : ℕ) :
    (#{c : ι → K | c ∈ C ∧ hammingNorm c = w} : ℤ) =
      (Fintype.card ι).choose w * ∑ u ∈ range (w + 1), (w.choose u : ℤ) * (-1) ^ (w - u) *
        (Fintype.card K : ℤ) ^ (u + finrank K C - Fintype.card ι) := by
  classical
  set X : Finset (ι → K) := {c | c ∈ C}
  have hsub : ∀ U : Finset ι, (#{x ∈ X | wordSupp x ⊆ U} : ℤ) =
      (Fintype.card K : ℤ) ^ (#U + finrank K C - Fintype.card ι) := by
    intro U
    have h1 : #{x ∈ X | wordSupp x ⊆ U} = Fintype.card (C ⊓ vanishOff U : Submodule K (ι → K)) := by
      rw [Fintype.card_subtype]
      apply congrArg Finset.card
      ext x
      simp [X, wordSupp_subset_iff, mem_vanishOff, Submodule.mem_inf]
    rw [h1, Module.card_eq_pow_finrank (K := K), finrank_inf_vanishOff C hd]
    push_cast
    rfl
  have hw : (#{c : ι → K | c ∈ C ∧ hammingNorm c = w} : ℤ) =
      ∑ T ∈ powersetCard w (univ : Finset ι), (#{x ∈ X | wordSupp x = T} : ℤ) := by
    rw [← Nat.cast_sum, ← card_biUnion]
    · apply congrArg (fun s : Finset (ι → K) => ((#s : ℕ) : ℤ))
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ,
        X]
      constructor
      · rintro ⟨hc, rfl⟩
        exact ⟨wordSupp c, ⟨rfl, hc, rfl⟩⟩
      · rintro ⟨T, hT, hc, rfl⟩
        exact ⟨hc, hT⟩
    · intro T _ T' _ hTT'
      simp only [Function.onFun]
      rw [disjoint_filter]
      intro x _ h h'
      exact hTT' (h.symm.trans h')
  rw [hw]
  have hT : ∀ T ∈ powersetCard w (univ : Finset ι), (#{x ∈ X | wordSupp x = T} : ℤ) =
      ∑ u ∈ range (w + 1), (w.choose u : ℤ) * (-1) ^ (w - u) *
        (Fintype.card K : ℤ) ^ (u + finrank K C - Fintype.card ι) := by
    intro T hT
    rw [mem_powersetCard] at hT
    rw [card_support_eq, sum_congr rfl fun U _ => by rw [hsub U, hT.2]]
    rw [sum_powerset_apply_card (fun u => (-1 : ℤ) ^ (w - u) *
      (Fintype.card K : ℤ) ^ (u + finrank K C - Fintype.card ι)), hT.2]
    refine sum_congr rfl fun u _ => ?_
    rw [nsmul_eq_mul, mul_assoc]
  rw [sum_congr rfl hT, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

end LinearCode
