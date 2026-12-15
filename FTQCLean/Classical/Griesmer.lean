/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import Mathlib.Algebra.Order.Floor.Div
/-!
# The Griesmer bound

The Griesmer bound for linear codes over a finite field `𝔽_q`: an `[n, k]` code of distance at
least `d` has

`∑_{i < k} ⌈d / q^i⌉ ≤ n`.

The proof is the residual-code argument. For a codeword `x` of minimal weight `w`, the code read
on the coordinates where `x` vanishes (the residual code) has length `n - w`, dimension at least
`k - 1` and distance at least `⌈w / q⌉`: a codeword `y` that is not a multiple of `x` has, for
every `a ∈ 𝔽_q`, weight of `y - a x` at least `w`, and averaging over `a` shows that `y` has at
least `w / q` nonzero entries off the support of `x`.

Source: F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
Chapter 17, Section 6 (Theorem 24 and Lemma 26, residual codes); J. H. Griesmer, *A bound for
error-correcting codes*, IBM J. Res. Develop. 4 (1960), 532-542; G. Solomon and J. J. Stiffler,
*Algebraically punctured cyclic codes*, Inform. and Control 8 (1965), 170-179 (the `q`-ary form).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/griesmer>

## Main statements

* `LinearCode.le_mul_card_residual`: a codeword that is not a multiple of a minimal-weight
  codeword `x` has at least `w / q` nonzero entries where `x` vanishes.
* `LinearCode.griesmer_bound`: the Griesmer bound.
-/

open Finset Module

universe u

namespace Nat

/-- Ceiling division twice is ceiling division by the product. -/
theorem ceilDiv_ceilDiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    d ⌈/⌉ a ⌈/⌉ b = d ⌈/⌉ (a * b) := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [ceilDiv_le_iff_le_mul hb, ceilDiv_le_iff_le_mul ha, ceilDiv_le_iff_le_mul (by positivity),
    mul_assoc]

/-- Ceiling division is monotone in the numerator. -/
theorem ceilDiv_le_ceilDiv {a d w : ℕ} (ha : 0 < a) (h : d ≤ w) : d ⌈/⌉ a ≤ w ⌈/⌉ a := by
  rw [ceilDiv_le_iff_le_mul ha]
  exact h.trans (by simpa using le_smul_ceilDiv (b := w) ha)

theorem ceilDiv_one (d : ℕ) : d ⌈/⌉ 1 = d := by
  simp

end Nat

namespace LinearCode

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

section Residual

variable {ι : Type*} [Fintype ι]

omit [Fintype K] in
/-- The weight of `y - a x` splits into the entries off the support of `x` and those on it. -/
theorem hammingNorm_sub_smul (x y : ι → K) (a : K) :
    hammingNorm (y - a • x) =
      #{i | x i = 0 ∧ y i ≠ 0} + #{i | x i ≠ 0 ∧ y i ≠ a * x i} := by
  classical
  rw [hammingNorm, ← card_union_of_disjoint (disjoint_filter.2 fun i _ h1 h2 => h2.1 h1.1)]
  congr 1
  ext i
  by_cases hxi : x i = 0 <;> simp [hxi, sub_eq_zero]

/-- Averaging over the scalars: `∑_a #{i | x i ≠ 0 ∧ y i ≠ a x i} = (q - 1) wt(x)`. -/
theorem sum_card_ne_smul (x y : ι → K) :
    ∑ a : K, #{i | x i ≠ 0 ∧ y i ≠ a * x i} = (Fintype.card K - 1) * hammingNorm x := by
  have hswap : ∑ a : K, #{i | x i ≠ 0 ∧ y i ≠ a * x i} =
      ∑ i : ι, #{a : K | x i ≠ 0 ∧ y i ≠ a * x i} := by
    simp only [card_filter]
    exact sum_comm
  have hpt : ∀ i : ι, #{a : K | x i ≠ 0 ∧ y i ≠ a * x i} =
      if x i ≠ 0 then Fintype.card K - 1 else 0 := by
    intro i
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hset : ({a : K | x i ≠ 0 ∧ y i ≠ a * x i} : Finset K) =
          univ.filter fun a => a ≠ y i / x i := by
        ext a
        simp only [mem_filter, mem_univ, true_and, ne_eq, hxi, not_false_eq_true,
          eq_div_iff hxi]
        exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
      rw [hset, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
      simp [hxi]
  rw [hswap, sum_congr rfl fun i _ => hpt i, ← sum_filter, sum_const, smul_eq_mul, mul_comm,
    hammingNorm]

/-- **The residual-code estimate** (MacWilliams-Sloane, Ch. 17, Lemma 26): let every nonzero
codeword of `C` have weight at least `w`, and let `x ∈ C` have weight `w`. A codeword `y` that
is not a multiple of `x` has at least `w / q` nonzero entries where `x` vanishes. -/
theorem le_mul_card_residual {C : LinearCode K ι} {x y : ι → K} {w : ℕ}
    (hmin : ∀ z ∈ C, z ≠ 0 → w ≤ hammingNorm z) (hx : x ∈ C) (hxw : hammingNorm x = w)
    (hy : y ∈ C) (hyx : ∀ a : K, y ≠ a • x) :
    w ≤ Fintype.card K * #{i | x i = 0 ∧ y i ≠ 0} := by
  set r := #{i | x i = 0 ∧ y i ≠ 0}
  have h1 : ∀ a : K, w ≤ r + #{i | x i ≠ 0 ∧ y i ≠ a * x i} := fun a => by
    rw [← hammingNorm_sub_smul]
    exact hmin _ (C.sub_mem hy (C.smul_mem a hx)) (sub_ne_zero.2 (hyx a))
  have h2 : ∑ _a : K, w ≤ ∑ a : K, (r + #{i | x i ≠ 0 ∧ y i ≠ a * x i}) :=
    sum_le_sum fun a _ => h1 a
  rw [sum_add_distrib, sum_card_ne_smul, hxw, sum_const, sum_const, card_univ,
    smul_eq_mul, smul_eq_mul] at h2
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have h3 : (Fintype.card K - 1) * w = Fintype.card K * w - w := by rw [Nat.sub_mul, one_mul]
  have h4 : w ≤ Fintype.card K * w := Nat.le_mul_of_pos_left w hq
  omega

omit [Fintype K] in
/-- The weight of a word read on the coordinates where `x` vanishes. -/
theorem hammingNorm_comp_val (x y : ι → K) :
    hammingNorm (fun i : {i // x i = 0} => y i) = #{i | x i = 0 ∧ y i ≠ 0} := by
  rw [hammingNorm, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun i => x i = 0)
    (fun i => y i ≠ 0))

omit [Fintype K] in
/-- The number of coordinates where `x` vanishes is `n - wt(x)`. -/
theorem card_zero_coords (x : ι → K) :
    Fintype.card {i // x i = 0} + hammingNorm x = Fintype.card ι := by
  rw [Fintype.card_subtype, hammingNorm, card_filter_add_card_filter_not, card_univ]

end Residual

/-- The Griesmer sum `∑_{i < k} ⌈d / q^i⌉`. -/
def griesmerSum (q k d : ℕ) : ℕ :=
  ∑ i ∈ range k, d ⌈/⌉ q ^ i

theorem griesmerSum_succ {q : ℕ} (hq : 0 < q) (k d : ℕ) :
    griesmerSum q (k + 1) d = d + griesmerSum q k (d ⌈/⌉ q) := by
  rw [griesmerSum, sum_range_succ', pow_zero, Nat.ceilDiv_one, add_comm, griesmerSum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.ceilDiv_ceilDiv hq (by positivity), pow_succ']

theorem griesmerSum_mono {q : ℕ} (hq : 0 < q) (k : ℕ) {d w : ℕ} (h : d ≤ w) :
    griesmerSum q k d ≤ griesmerSum q k w :=
  sum_le_sum fun _ _ => Nat.ceilDiv_le_ceilDiv (by positivity) h

theorem griesmerSum_mono_left (q d : ℕ) {k k' : ℕ} (h : k ≤ k') :
    griesmerSum q k d ≤ griesmerSum q k' d :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-- The induction behind the Griesmer bound, over all lengths at once. -/
theorem griesmer_aux (k : ℕ) :
    ∀ {ι : Type u} [Fintype ι] (C : LinearCode K ι) (d : ℕ),
      k ≤ finrank K C → (d : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K)) →
        griesmerSum (Fintype.card K) k d ≤ Fintype.card ι := by
  have hq : 0 < Fintype.card K := Fintype.card_pos
  induction k with
  | zero => intros; simp [griesmerSum]
  | succ k ih =>
    intro ι _ C d hk hd
    have hC : C ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hk
      omega
    obtain ⟨x, hx, hx0, hxw⟩ := exists_hammingNorm_eq_minDist C hC
    set w := hammingNorm x
    have hmin : ∀ z ∈ C, z ≠ 0 → w ≤ hammingNorm z :=
      (natCast_le_minDist_iff C).1 (le_of_eq hxw.symm)
    have hdw : d ≤ w := by exact_mod_cast hd.trans (le_of_eq hxw)
    have hw0 : 0 < w := hammingNorm_pos_iff.2 hx0
    -- the residual code
    let f : (ι → K) →ₗ[K] ({i // x i = 0} → K) := LinearMap.funLeft K K Subtype.val
    set C' : LinearCode K {i // x i = 0} := restrict Subtype.val C
    have hker : LinearMap.ker (f.domRestrict C) ≤ K ∙ (⟨x, hx⟩ : C) := by
      rintro ⟨y, hy⟩ hyk
      have hy0 : ∀ i, x i = 0 → y i = 0 := fun i hi =>
        congrFun (LinearMap.mem_ker.1 hyk) ⟨i, hi⟩
      by_contra hyx
      have hnot : ∀ a : K, y ≠ a • x := fun a hya => hyx
        (Submodule.mem_span_singleton.2 ⟨a, Subtype.ext (by simp [hya])⟩)
      have h := le_mul_card_residual hmin hx rfl hy hnot
      rw [filter_false_of_mem fun i _ h => h.2 (hy0 i h.1), card_empty, mul_zero] at h
      omega
    have hkC' : k ≤ finrank K C' := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict C)
      rw [LinearMap.range_domRestrict] at h1
      have h2 : finrank K (LinearMap.ker (f.domRestrict C)) ≤ 1 :=
        (Submodule.finrank_mono hker).trans
          ((finrank_span_le_card _).trans (by simp))
      change k ≤ finrank K (C.map f)
      omega
    have hdC' : ((w ⌈/⌉ Fintype.card K : ℕ) : ℕ∞) ≤
        ClassicalCode.minDist (C' : Set ({i // x i = 0} → K)) := by
      refine (natCast_le_minDist_iff C').2 fun z hz hz0 => ?_
      obtain ⟨y, hy, rfl⟩ := mem_restrict.1 hz
      have hnot : ∀ a : K, y ≠ a • x := by
        rintro a rfl
        exact hz0 (funext fun i => by simp [i.property])
      rw [ceilDiv_le_iff_le_mul hq]
      have := le_mul_card_residual hmin hx rfl hy hnot
      rwa [← hammingNorm_comp_val] at this
    have h := ih C' (w ⌈/⌉ Fintype.card K) hkC' hdC'
    have hcard := card_zero_coords x
    rw [griesmerSum_succ hq]
    have := griesmerSum_mono hq k (Nat.ceilDiv_le_ceilDiv hq hdw)
    omega

/-- **The Griesmer bound** (MacWilliams-Sloane, Ch. 17, §6, Theorem 24; Griesmer 1960, and
Solomon-Stiffler 1965 for `q`-ary codes): a linear code of length `n` and dimension `k` over a
field with `q` elements and of distance at least `d` satisfies `∑_{i < k} ⌈d / q^i⌉ ≤ n`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/griesmer> -/
theorem griesmer_bound {ι : Type u} [Fintype ι] (C : LinearCode K ι) {d : ℕ}
    (hd : (d : ℕ∞) ≤ ClassicalCode.minDist (C : Set (ι → K))) :
    ∑ i ∈ range (finrank K C), d ⌈/⌉ Fintype.card K ^ i ≤ Fintype.card ι :=
  griesmer_aux (finrank K C) C d le_rfl hd

end LinearCode
