/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Linear
import FTQCLean.Binary.F2
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
* `Griesmer.sum_le_card`: the binary case, `∑_{i < k} ⌈d / 2^i⌉ ≤ n`, by its own
  residual-code induction (zeroing the support of a minimum-weight codeword, `Griesmer.mask`).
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

/-! ### The binary case -/

namespace Griesmer

/-- The Griesmer function, `g 0 d = 0` and `g (k + 1) d = d + g k ⌈d / 2⌉`. -/
def g : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d => d + g k ((d + 1) / 2)

theorem g_mono : ∀ k, Monotone (g k)
  | 0 => fun _ _ _ => le_rfl
  | k + 1 => fun a b h => by
    simp only [g]
    exact add_le_add h (g_mono k (Nat.div_le_div_right (by omega)))

/-- `⌈⌈d / 2⌉ / 2^i⌉ = ⌈d / 2^{i+1}⌉`. -/
theorem ceil_half (d i : ℕ) :
    ((d + 1) / 2 + 2 ^ i - 1) / 2 ^ i = (d + 2 ^ (i + 1) - 1) / 2 ^ (i + 1) := by
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h : (d + 1) / 2 + 2 ^ i - 1 = (d + 2 ^ (i + 1) - 1) / 2 := by
    rw [pow_succ]; omega
  rw [h, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- `g k d = ∑_{i < k} ⌈d / 2^i⌉`. -/
theorem g_eq_sum : ∀ k d, g k d = ∑ i ∈ range k, (d + 2 ^ i - 1) / 2 ^ i
  | 0, d => by simp [g]
  | k + 1, d => by
    rw [g, g_eq_sum k, Finset.sum_range_succ', add_comm]
    simp only [pow_zero, Nat.div_one, Nat.add_sub_cancel]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ceil_half d i

variable {ι : Type*} [Fintype ι]

/-- Zero the coordinates in `D`. -/
def mask [DecidableEq ι] (D : Finset ι) : (ι → F2) →ₗ[F2] (ι → F2) where
  toFun x i := if i ∈ D then 0 else x i
  map_add' x y := by ext i; by_cases h : i ∈ D <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ D <;> simp [h]

omit [Fintype ι] in
theorem mask_apply [DecidableEq ι] (D : Finset ι) (x : ι → F2) (i : ι) :
    mask D x i = if i ∈ D then 0 else x i := rfl

omit [Fintype ι] in
theorem ne_zero_iff_eq_one (u : F2) : u ≠ 0 ↔ u = 1 := by revert u; decide

/-- Split the weight into the part inside `D` and the part outside. -/
theorem hammingNorm_split [DecidableEq ι] (D : Finset ι) (z : ι → F2) :
    hammingNorm z = #{i ∈ D | z i ≠ 0} + #{i | i ∉ D ∧ z i ≠ 0} := by
  rw [hammingNorm, ← Finset.card_filter_add_card_filter_not (s := {i | z i ≠ 0}) (· ∈ D)]
  congr 1
  · congr 1; ext i; simp [and_comm]
  · congr 1; ext i; simp [and_comm]

/-- Residues of codewords other than `0, c` have weight at least `⌈w / 2⌉`. -/
theorem le_two_mul_hammingNorm_mask [DecidableEq ι] {c x : ι → F2} {w : ℕ} (D : Finset ι)
    (hDc : ∀ i, i ∈ D ↔ c i ≠ 0) (hD : #D = w)
    (hx : w ≤ hammingNorm x) (hxc : w ≤ hammingNorm (x + c)) :
    w ≤ 2 * hammingNorm (mask D x) := by
  have hy := hammingNorm_split D (mask D x)
  have hyD : #{i ∈ D | mask D x i ≠ 0} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    simp [mask_apply, hi]
  have hout : ∀ z : ι → F2, (∀ i, i ∉ D → z i = x i) →
      #{i | i ∉ D ∧ z i ≠ 0} = hammingNorm (mask D x) := by
    intro z hz
    rw [hy, hyD, zero_add]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, h⟩; exact ⟨hi, by simpa [hi, hz i hi, mask_apply] using h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, by simpa [hi, hz i hi, mask_apply] using h⟩
  have hc0 : ∀ i, i ∉ D → c i = 0 := by
    intro i hi; by_contra h; exact hi ((hDc i).2 h)
  have h1 := hammingNorm_split D x
  have h2 := hammingNorm_split D (x + c)
  rw [hout x fun _ _ => rfl] at h1
  rw [hout (x + c) fun i hi => by simp [hc0 i hi]] at h2
  have hin : #{i ∈ D | x i ≠ 0} + #{i ∈ D | (x + c) i ≠ 0} = w := by
    rw [← hD, ← Finset.card_filter_add_card_filter_not (s := D) (fun i => x i ≠ 0)]
    congr 1
    congr 1; ext i
    simp only [Finset.mem_filter, Pi.add_apply, not_not]
    constructor
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      have hi := (hDc i).1 hi
      rw [ne_zero_iff_eq_one] at hi
      rw [hi] at h
      revert h; generalize x i = u; revert u; decide
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      have hi := (hDc i).1 hi
      rw [ne_zero_iff_eq_one] at hi
      rw [hi, h]; decide
  omega

/-- The Griesmer bound for codes supported on `S`. -/
theorem le_card_aux : ∀ (k : ℕ) (C : LinearCode F2 ι) (S : Finset ι) (d : ℕ),
    k ≤ finrank F2 C → (∀ x ∈ C, ∀ i ∉ S, x i = 0) → (∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) →
      g k d ≤ #S
  | 0, _, _, _, _, _, _ => by simp [g]
  | k + 1, C, S, d, hk, hS, hd => by
    classical
    have hne : C ≠ ⊥ := by
      rintro rfl
      simp at hk
    obtain ⟨x₀, hx₀C, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨c, hcmem, hmin⟩ := Finset.exists_min_image
      ({x | x ∈ C ∧ x ≠ 0} : Finset (ι → F2)) hammingNorm ⟨x₀, by simp [hx₀C, hx₀]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcmem hmin
    obtain ⟨hcC, hc0⟩ := hcmem
    set w := hammingNorm c
    set D : Finset ι := {i | c i ≠ 0}
    have hDw : #D = w := rfl
    have hDS : D ⊆ S := by
      intro i hi
      by_contra h
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi (hS c hcC i h)
    set C' := C.map (mask D)
    -- the residual code lives on `S \ D`
    have hS' : ∀ y ∈ C', ∀ i ∉ S \ D, y i = 0 := by
      rintro y ⟨x, hx, rfl⟩ i hi
      simp only [mask_apply]
      split_ifs with hiD
      · rfl
      · exact hS x hx i (fun h => hi (Finset.mem_sdiff.2 ⟨h, hiD⟩))
    -- its distance is at least `⌈d / 2⌉`
    have hd' : ∀ y ∈ C', y ≠ 0 → (d + 1) / 2 ≤ hammingNorm y := by
      rintro y ⟨x, hx, rfl⟩ hy
      have hx0 : x ≠ 0 := by rintro rfl; exact hy (map_zero _)
      have hxc : x + c ≠ 0 := by
        intro h
        have : x = c := by
          ext i
          have := congrFun h i
          simp only [Pi.add_apply, Pi.zero_apply] at this
          revert this; generalize x i = u; generalize c i = v; revert u v; decide
        apply hy
        rw [this]
        ext i
        simp only [mask_apply, Pi.zero_apply]
        split_ifs with hi
        · rfl
        · simpa [D] using hi
      have h1 := hmin x ⟨hx, hx0⟩
      have h2 := hmin (x + c) ⟨C.add_mem hx hcC, hxc⟩
      have := le_two_mul_hammingNorm_mask D (fun i => by simp [D]) hDw h1 h2
      have := hd c hcC hc0
      omega
    -- its dimension is at least `k`
    have hk' : k ≤ finrank F2 C' := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ((mask D).domRestrict C)
      rw [LinearMap.range_domRestrict] at hrn
      change finrank F2 C' + _ = _ at hrn
      have hker : LinearMap.ker ((mask D).domRestrict C) ≤ Submodule.span F2 {⟨c, hcC⟩} := by
        rintro ⟨x, hx⟩ hxk
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hxk
        by_cases hx0 : x = 0
        · subst hx0; exact Submodule.zero_mem _
        · have hsupp : ∀ i, x i ≠ 0 → i ∈ D := by
            intro i hi
            by_contra h
            have := congrFun hxk i
            simp only [mask_apply, h, ite_false, Pi.zero_apply] at this
            exact hi this
          have hwx := hmin x ⟨hx, hx0⟩
          have hsub : ({i | x i ≠ 0} : Finset ι) ⊆ D := fun i hi => hsupp i (by simpa using hi)
          have heq : ({i | x i ≠ 0} : Finset ι) = D :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hDw]; exact hwx)
          have : x = c := by
            ext i
            have := congrArg (i ∈ ·) heq
            simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
            rw [ne_zero_iff_eq_one, ne_zero_iff_eq_one] at this
            revert this; generalize x i = u; generalize c i = v; revert u v; decide
          subst this
          exact Submodule.mem_span_singleton_self _
      have h1 := Submodule.finrank_mono hker
      have h2 := finrank_span_le_card (R := F2) ({⟨c, hcC⟩} : Set C)
      simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
      omega
    have ih := le_card_aux k C' (S \ D) ((d + 1) / 2) hk' hS' hd'
    rw [Finset.card_sdiff_of_subset hDS] at ih
    have hdw : d ≤ w := hd c hcC hc0
    have := Finset.card_le_card hDS
    simp only [g]
    omega

/-- **Griesmer bound.** A binary linear code of dimension `k` whose nonzero codewords have weight
at least `d` has length at least `∑_{i < k} ⌈d / 2^i⌉`. -/
theorem sum_le_card (C : LinearCode F2 ι) {d : ℕ} (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    ∑ i ∈ range (finrank F2 C), (d + 2 ^ i - 1) / 2 ^ i ≤ Fintype.card ι := by
  rw [← g_eq_sum]
  exact le_card_aux _ C univ d le_rfl (fun _ _ i hi => absurd (Finset.mem_univ i) hi) hd

end Griesmer
