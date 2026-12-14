/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
/-!
# The Singleton bound and maximum distance separable codes

The Singleton bound for codes over an arbitrary finite alphabet and for linear codes over any
field, maximum distance separable (MDS) codes, and the theorem that the dual of a linear MDS
code is MDS.

Source: Gottesman, Sections 4.5.3 and 4.5.4 (Theorems 4.19 and 4.20, Definition 4.15).

## Main definitions

* `ClassicalCode.IsMDS C`, `LinearCode.IsMDS C`: equality in the Singleton bound
  (Definition 4.15).
* `LinearCode.restrictTo C R`: the entries of the codewords in a set `R` of coordinates.
* `LinearCode.repetitionCode K ι`: the repetition code.

## Main statements

* `ClassicalCode.singleton_bound`, `LinearCode.singleton_bound`: Theorem 4.19.
* `LinearCode.IsMDS.minDist_dual`, `LinearCode.IsMDS.dual`: Theorem 4.20.
* `LinearCode.isMDS_repetitionCode`, `LinearCode.not_isMDS_of_hasParams`: the examples after
  Definition 4.15 (repetition codes are MDS, Hamming codes with `r ≥ 3` are not).
-/

open Finset Function Module

namespace ClassicalCode

variable {α ι : Type*} [Fintype ι] [Fintype α] [DecidableEq α]

/-! ### The Singleton bound -/

/-- The Singleton bound: a code of distance at least `d + 1` with `K` words of length `n ≥ d`
over `q` letters satisfies `K * q ^ d ≤ q ^ n`
(Gottesman, Theorem 4.19, p. 74, in the general form its proof gives). -/
theorem singleton_bound {C : ClassicalCode α ι} {d : ℕ} (hd : d ≤ Fintype.card ι)
    (hC : ((d + 1 : ℕ) : ℕ∞) ≤ minDist C) :
    C.ncard * Fintype.card α ^ d ≤ Fintype.card α ^ Fintype.card ι := by
  classical
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (n := Fintype.card ι - d) (by simp)
  have hinj : Set.InjOn (fun x : ι → α => fun i : T => x i) C := by
    intro x hx y hy hxy
    by_contra hne
    have h1 := natCast_le_minDist_iff.1 hC x hx y hy hne
    have h2 : hammingDist x y ≤ #Tᶜ := hammingDist_le_card_of_forall_notMem fun i hi =>
      congrFun hxy ⟨i, by simpa using hi⟩
    rw [card_compl, hT] at h2
    omega
  have h := Set.ncard_le_ncard_of_injOn _ (fun x _ => Set.mem_univ _) hinj Set.finite_univ
  rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, hT] at h
  calc C.ncard * Fintype.card α ^ d
      ≤ Fintype.card α ^ (Fintype.card ι - d) * Fintype.card α ^ d := Nat.mul_le_mul_right _ h
    _ = Fintype.card α ^ Fintype.card ι := by rw [← pow_add, Nat.sub_add_cancel hd]

/-- The Singleton bound for a code with `q ^ k` words and at least two words:
`d + k ≤ n + 1`, that is, `n - k ≥ d - 1` (Gottesman, Theorem 4.19, equation (4.32), p. 74).

**Book erratum:** the proof writes the parameters of the code as `(n, q ^ K, d)`; it is
`(n, q ^ k, d)`. The hypothesis that the code has at least two words is implicit in the book,
which does not define the distance otherwise. -/
theorem minDist_add_le_of_ncard_eq_pow {C : ClassicalCode α ι} {k : ℕ}
    (hK : C.ncard = Fintype.card α ^ k) (hC : C.Nontrivial) :
    minDist C + k ≤ Fintype.card ι + 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := id hC
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  have hq : 1 < Fintype.card α := Fintype.one_lt_card_iff.2 ⟨x i, y i, hi⟩
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1
    (fun h => hC.not_subsingleton (minDist_eq_top_iff.1 h))
  have hd1 : 1 ≤ d := by
    have := one_le_minDist C
    rw [← hd] at this
    exact_mod_cast this
  have hdn : d ≤ Fintype.card ι := by
    have := minDist_le_card hC
    rw [← hd] at this
    exact_mod_cast this
  have h := singleton_bound (C := C) (d := d - 1) (by omega)
    (by rw [← hd]; exact_mod_cast (by omega : d - 1 + 1 ≤ d))
  rw [hK, ← pow_add] at h
  have := (Nat.pow_le_pow_iff_right hq).1 h
  rw [← hd]
  exact_mod_cast (by omega : d + k ≤ Fintype.card ι + 1)

/-- A code with `q ^ k` words is maximum distance separable (MDS) if it meets the Singleton
bound with equality: `d + k = n + 1` (Gottesman, Definition 4.15, p. 75). -/
def IsMDS (C : ClassicalCode α ι) : Prop :=
  ∃ k : ℕ, C.ncard = Fintype.card α ^ k ∧ minDist C + k = Fintype.card ι + 1

end ClassicalCode

namespace LinearCode

variable {K ι : Type*} [Field K]

/-! ### Restriction to a set of coordinates -/

/-- The linear map sending a codeword of `C` to its entries in the set `R` of coordinates. -/
def restrictTo (C : LinearCode K ι) (R : Finset ι) : C →ₗ[K] (R → K) :=
  LinearMap.funLeft K K ((↑) : R → ι) ∘ₗ C.subtype

/-- The entry of the restriction at a coordinate of `R` is the entry of the codeword. -/
@[simp]
theorem restrictTo_apply (C : LinearCode K ι) (R : Finset ι) (x : C) (i : R) :
    restrictTo C R x i = x.val i :=
  rfl

/-- The space of words on a set `R` of coordinates has dimension `#R`. -/
theorem finrank_coord (R : Finset ι) : finrank K (R → K) = #R := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

variable [DecidableEq K] [Fintype ι]

/-- A word vanishing on a set `S` of coordinates has weight at most `n - #S`. -/
theorem hammingNorm_le_card_sub {x : ι → K} {S : Finset ι} (h : ∀ i ∈ S, x i = 0) :
    hammingNorm x ≤ Fintype.card ι - #S := by
  classical
  rw [← card_compl]
  refine card_le_card fun i hi => mem_compl.2 fun hiS => ?_
  exact (mem_filter.1 hi).2 (h i hiS)

/-- A codeword vanishing on a set `S` of coordinates with `n - #S < d` is zero. -/
theorem eq_zero_of_forall_mem_eq_zero {C : LinearCode K ι} {S : Finset ι}
    (hS : ((Fintype.card ι - #S : ℕ) : ℕ∞) < ClassicalCode.minDist (C : Set (ι → K)))
    {x : ι → K} (hx : x ∈ C) (h : ∀ i ∈ S, x i = 0) : x = 0 := by
  by_contra hx0
  have h1 := minDist_le_hammingNorm C hx hx0
  have h2 : (hammingNorm x : ℕ∞) ≤ (Fintype.card ι - #S : ℕ) := by
    exact_mod_cast hammingNorm_le_card_sub h
  exact absurd (h1.trans h2) (not_le.2 hS)

/-- The restriction of `C` to a set `S` of coordinates with `n - #S < d` is injective. -/
theorem restrictTo_injective {C : LinearCode K ι} {S : Finset ι}
    (hS : ((Fintype.card ι - #S : ℕ) : ℕ∞) < ClassicalCode.minDist (C : Set (ι → K))) :
    Injective (restrictTo C S) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  refine Subtype.ext (eq_zero_of_forall_mem_eq_zero hS x.property fun i hi => ?_)
  exact congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩

/-! ### The Singleton bound for linear codes -/

/-- The Singleton bound for a nonzero linear code: `d + k ≤ n + 1`
(Gottesman, Theorem 4.19, p. 74). It holds over every field. -/
theorem singleton_bound (C : LinearCode K ι) (hC : C ≠ ⊥) :
    ClassicalCode.minDist (C : Set (ι → K)) + finrank K C ≤ Fintype.card ι + 1 := by
  have hk0 : finrank K C ≠ 0 := fun h => hC (Submodule.finrank_eq_zero.1 h)
  have hkn : finrank K C ≤ Fintype.card ι := by simpa using Submodule.finrank_le C
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (n := finrank K C - 1) (by simp; omega)
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := restrictTo C S)
    (by rw [finrank_coord, hS]; omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw := hammingNorm_le_card_sub (x := x.val) (S := S) fun i hi =>
    congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩
  have h1 := minDist_le_hammingNorm C x.property (fun h => hx0 (Subtype.ext h))
  calc ClassicalCode.minDist (C : Set (ι → K)) + finrank K C
      ≤ (hammingNorm x.val : ℕ∞) + finrank K C := add_le_add_left h1 _
    _ ≤ Fintype.card ι + 1 := by rw [hS] at hw; exact_mod_cast (by omega)

/-- A linear code is MDS if `d + k = n + 1` (Gottesman, Definition 4.15, p. 75). -/
def IsMDS (C : LinearCode K ι) : Prop :=
  ClassicalCode.minDist (C : Set (ι → K)) + finrank K C = Fintype.card ι + 1

/-- A linear code is MDS if and only if its set of codewords is MDS
(Gottesman, Definition 4.15, p. 75). -/
theorem isMDS_iff [Fintype K] (C : LinearCode K ι) :
    IsMDS C ↔ ClassicalCode.IsMDS (C : Set (ι → K)) := by
  have hcard : (C : Set (ι → K)).ncard = Fintype.card K ^ finrank K C := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Module.natCard_eq_pow_finrank (K := K) (V := C)
  refine ⟨fun h => ⟨_, hcard, h⟩, ?_⟩
  rintro ⟨k, hk, h⟩
  rw [hcard] at hk
  rwa [IsMDS, Nat.pow_right_injective Fintype.one_lt_card hk]

/-- The dual of a linear MDS code of dimension `k < n` has distance `k + 1`
(Gottesman, Theorem 4.20, p. 75).

**Book ambiguity:** the theorem is stated for MDS codes in general, but the dual exists only
for linear codes, and the range of `k` is not given. The code must be linear, and `k < n`: for
`k = n` the code is everything and its dual is zero. (`0 < k` holds for every MDS code with the
conventions of this library.) -/
theorem IsMDS.minDist_dual {C : LinearCode K ι} (hC : IsMDS C)
    (hk : finrank K C < Fintype.card ι) :
    ClassicalCode.minDist (C.dual : Set (ι → K)) = (finrank K C + 1 : ℕ) := by
  classical
  set k := finrank K C
  have hdk := finrank_dual_add_finrank C
  have hC0 : ClassicalCode.minDist (C : Set (ι → K)) ≠ ⊤ := fun h => by
    have := hC
    rw [IsMDS, h, top_add] at this
    exact ENat.top_ne_natCast _ (by exact_mod_cast this)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 hC0
  have hdk' : d + k = Fintype.card ι + 1 := by
    have := hC
    rw [IsMDS, ← hd] at this
    exact_mod_cast this
  -- every codeword of the dual of weight at most `k` is zero
  have hlow : ((k + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C.dual : Set (ι → K)) := by
    refine (natCast_le_minDist_iff _).2 fun y hy hy0 => ?_
    by_contra hwy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
    obtain ⟨R, hTR, hR⟩ := exists_superset_card_eq (s := ({j | y j ≠ 0} : Finset ι))
      (n := k) (by change hammingNorm y ≤ k; omega) hk.le
    have hiR : i ∈ R := hTR (by simpa using hi)
    have hinj := restrictTo_injective (C := C) (S := R)
      (by rw [hR, ← hd]; exact_mod_cast (by omega : Fintype.card ι - k < d))
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_coord, hR])).1 hinj
    obtain ⟨c, hc⟩ := hsurj (Pi.single ⟨i, hiR⟩ 1)
    have hcR : ∀ j (hj : j ∈ R), c.val j = (Pi.single ⟨i, hiR⟩ 1 : R → K) ⟨j, hj⟩ :=
      fun j hj => by rw [← hc, restrictTo_apply]
    have hsum : c.val ⬝ᵥ y = y i := by
      rw [dotProduct, Fintype.sum_eq_single i fun j hji => ?_, hcR i hiR, Pi.single_eq_same,
        one_mul]
      by_cases hj : j ∈ R
      · rw [hcR j hj, Pi.single_eq_of_ne (fun h => hji (congrArg Subtype.val h)), zero_mul]
      · rw [show y j = 0 by by_contra h; exact hj (hTR (by simpa using h)), mul_zero]
    exact hi (hsum ▸ mem_dual.1 hy c.val c.property)
  have hD : C.dual ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdk
    omega
  have hup := singleton_bound C.dual hD
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
      (show ClassicalCode.minDist (C.dual : Set (ι → K)) ≠ ⊤ from fun h => by
    rw [h, top_add, top_le_iff] at hup
    exact ENat.natCast_ne_top _ (by exact_mod_cast hup))
  rw [← hm] at hup hlow ⊢
  have h1 : m + finrank K C.dual ≤ Fintype.card ι + 1 := by exact_mod_cast hup
  have h2 : k + 1 ≤ m := by exact_mod_cast hlow
  exact_mod_cast (by omega : m = k + 1)

/-- The dual of a linear MDS code of dimension `k < n` is MDS
(Gottesman, Theorem 4.20, p. 75). -/
theorem IsMDS.dual {C : LinearCode K ι} (hC : IsMDS C) (hk : finrank K C < Fintype.card ι) :
    IsMDS C.dual := by
  have h1 := finrank_dual_add_finrank C
  rw [IsMDS, hC.minDist_dual hk]
  have h2 : finrank K C + 1 + finrank K C.dual = Fintype.card ι + 1 := by omega
  exact_mod_cast h2

/-! ### Examples -/

variable (K ι) in
/-- The repetition code: the constant words, spanned by the all-ones word.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/q-ary_repetition> -/
def repetitionCode : LinearCode K ι :=
  K ∙ (1 : ι → K)

omit [DecidableEq K] [Fintype ι] in
/-- The codewords of the repetition code are the multiples of the all-ones word. -/
theorem mem_repetitionCode {x : ι → K} : x ∈ repetitionCode K ι ↔ ∃ a : K, a • 1 = x :=
  Submodule.mem_span_singleton

omit [DecidableEq K] [Fintype ι] in
/-- The repetition code of positive length has dimension 1. -/
theorem finrank_repetitionCode [Nonempty ι] : finrank K (repetitionCode K ι) = 1 :=
  finrank_span_singleton (one_ne_zero : (1 : ι → K) ≠ 0)

/-- The repetition code of length `n` has distance `n`. -/
theorem minDist_repetitionCode [Nonempty ι] :
    ClassicalCode.minDist (repetitionCode K ι : Set (ι → K)) = Fintype.card ι := by
  have hle : ((Fintype.card ι : ℕ) : ℕ∞) ≤ ClassicalCode.minDist
      (repetitionCode K ι : Set (ι → K)) := by
    refine (natCast_le_minDist_iff _).2 fun x hx hx0 => ?_
    obtain ⟨a, rfl⟩ := mem_repetitionCode.1 hx
    have ha : a ≠ 0 := fun h => hx0 (by rw [h, zero_smul])
    rw [hammingNorm, filter_true_of_mem fun i _ => by simpa using ha, card_univ]
  refine le_antisymm ?_ hle
  have h := minDist_le_hammingNorm (repetitionCode K ι) (mem_repetitionCode.2 ⟨1, one_smul _ _⟩)
    one_ne_zero
  exact h.trans (by exact_mod_cast hammingNorm_le_card_fintype)

/-- The repetition codes `[n, 1, n]` are MDS (Gottesman, text after Definition 4.15, p. 75). -/
theorem isMDS_repetitionCode [Nonempty ι] : IsMDS (repetitionCode K ι) := by
  rw [IsMDS, minDist_repetitionCode, finrank_repetitionCode]
  rfl

/-- A linear code with parameters `[n, n - r, 3]` and `r ≠ 2` is not MDS. In particular the
Hamming codes with `r ≥ 3` checks are not MDS (Gottesman, text after Definition 4.15, p. 75). -/
theorem not_isMDS_of_hasParams {C : LinearCode K ι} {n k r : ℕ} (h : C.HasParams n k 3)
    (hk : k + r = n) (hr : r ≠ 2) : ¬ IsMDS C := by
  intro hC
  rw [IsMDS, h.minDist_eq, h.finrank_eq, h.card_index] at hC
  have : 3 + k = n + 1 := by exact_mod_cast hC
  omega

end LinearCode
