/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.PlessMoments
import FTQCLean.Classical.Cyclic.BinaryGolay

/-!
# The weight distribution of the extended Golay code and the Steiner system `S(5, 8, 24)`

Let `C` be a binary `[24, 12, 8]` self-dual code whose weights are all divisible by `4`, such as
the extended binary Golay code (`CyclicCode.QR.exists_extendedGolay`).

* `GolayDesign.weight_mem`: every weight lies in `{0, 8, 12, 16, 24}`;
* `GolayDesign.card_octads`: there are `759` codewords of weight `8` (the octads), and
  `GolayDesign.card_dodecads`: `2576` of weight `12`;
* `GolayDesign.steiner`: every `5`-subset of the coordinates lies in exactly one octad, so the
  octads form a Steiner system `S(5, 8, 24)`;
* `GolayDesign.exists_steiner_system_5_8_24`: a Steiner system `S(5, 8, 24)` exists.

The weight counts follow from the first two Pless power moments (`LinearCode.PlessMoments`) and
complementation: the all-ones word lies in `C` because `C` is self-dual and all weights are even.
Uniqueness of the octad through a `5`-set holds since two such octads would add up to a nonzero
codeword of weight `≤ 6`. Existence then follows by counting, as
`759 · C(8, 5) = C(24, 5) = 42504`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §6 and
  Ch. 20.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Ch. 10.
-/

open Finset Module

namespace GolayDesign

open LinearCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_words (C : LinearCode (ZMod 2) ι) : #(words C) = 2 ^ finrank (ZMod 2) C := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
  rw [ZMod.card] at h
  rw [← h, Fintype.card_subtype]
  simp [words]

/-- The support of a binary word. -/
def supp (c : ι → ZMod 2) : Finset ι := univ.filter fun i => c i ≠ 0

omit [DecidableEq ι] in
theorem card_supp (c : ι → ZMod 2) : #(supp c) = hammingNorm c := rfl

omit [DecidableEq ι] in
theorem hammingNorm_add_one (c : ι → ZMod 2) :
    hammingNorm (c + 1) = Fintype.card ι - hammingNorm c := by
  have h := card_filter_add_card_filter_not (s := univ) fun i => c i ≠ 0
  have heq : (univ.filter fun i => (c + 1) i ≠ 0) = univ.filter fun i => ¬ c i ≠ 0 := by
    refine filter_congr fun i _ => ?_
    simp only [Pi.add_apply, Pi.one_apply]
    generalize c i = a
    revert a
    decide
  rw [hammingNorm, heq, hammingNorm]
  rw [card_univ] at h
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem add_one_add_one (c : ι → ZMod 2) : c + 1 + 1 = c := by
  ext k
  simp only [Pi.add_apply, Pi.one_apply]
  generalize c k = a
  revert a
  decide

section

variable {C : LinearCode (ZMod 2) ι} (h24 : Fintype.card ι = 24) (hk : finrank (ZMod 2) C = 12)
  (hsd : C.IsSelfDual) (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
  (h8 : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x)

omit [DecidableEq ι] in
include hsd h4 in
/-- The all-ones word lies in `C`. -/
theorem one_mem : (1 : ι → ZMod 2) ∈ C := by
  rw [← hsd]
  refine mem_dual.2 fun x hx => ?_
  have hsum : x ⬝ᵥ (1 : ι → ZMod 2) = ∑ i, x i := by simp [dotProduct]
  rw [hsum]
  have h2 : (2 : ℕ) ∣ hammingNorm x := (dvd_trans (by norm_num) (h4 x hx))
  have : ∑ i, x i = (hammingNorm x : ZMod 2) := by
    rw [hammingNorm, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    generalize x i = a
    revert a
    decide
  rw [this]
  obtain ⟨k, hk⟩ := h2
  rw [hk, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]

include hsd h8 in
theorem noSmallDual : NoSmallDual C := by
  refine noSmallDual_of_le_hammingNorm fun x hx hne => ?_
  rw [hsd] at hx
  have := h8 x hx hne
  omega

omit [DecidableEq ι] in
include h24 hsd h4 h8 in
/-- The weights of `C` lie in `{0, 8, 12, 16, 24}`. -/
theorem weight_mem {x : ι → ZMod 2} (hx : x ∈ C) :
    hammingNorm x ∈ ({0, 8, 12, 16, 24} : Finset ℕ) := by
  classical
  have hle : hammingNorm x ≤ 24 := h24 ▸ hammingNorm_le_card_fintype
  have hdvd := h4 x hx
  have hlow : hammingNorm x = 0 ∨ 8 ≤ hammingNorm x := by
    by_cases h : x = 0
    · simp [h]
    · exact Or.inr (h8 x hx h)
  have hhigh : hammingNorm x = 24 ∨ hammingNorm x ≤ 16 := by
    have hc := C.add_mem hx (one_mem hsd h4)
    have hw := hammingNorm_add_one x
    rw [h24] at hw
    by_cases h : x + 1 = 0
    · rw [h, hammingNorm_zero] at hw
      omega
    · have := h8 _ hc h
      omega
  simp only [mem_insert, mem_singleton]
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- The number of codewords of weight `w`. -/
noncomputable def A (C : LinearCode (ZMod 2) ι) (w : ℕ) : ℕ :=
  #((words C).filter fun c => hammingNorm c = w)

theorem A_zero : A C 0 = 1 := by
  rw [A, card_eq_one]
  refine ⟨0, ?_⟩
  ext c
  simp only [mem_filter, mem_words, mem_singleton, hammingNorm_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ C.zero_mem, h⟩⟩

include h24 hsd h4 in
theorem A_card : A C 24 = 1 := by
  rw [A, card_eq_one]
  refine ⟨1, ?_⟩
  ext c
  simp only [mem_filter, mem_words, mem_singleton]
  constructor
  · rintro ⟨_, hc⟩
    have hw := hammingNorm_add_one c
    rw [h24, hc, Nat.sub_self, hammingNorm_eq_zero] at hw
    rw [← add_one_add_one c, hw, zero_add]
  · rintro rfl
    refine ⟨one_mem hsd h4, ?_⟩
    have hw := hammingNorm_add_one (0 : ι → ZMod 2)
    rw [zero_add, hammingNorm_zero, h24] at hw
    exact hw

include h24 hsd h4 in
theorem A_sixteen : A C 16 = A C 8 := by
  unfold A
  refine card_nbij' (· + 1) (· + 1) (fun c hc => ?_) (fun c hc => ?_)
    (fun c _ => add_one_add_one c) (fun c _ => add_one_add_one c)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hc ⊢
    refine ⟨C.add_mem hc.1 (one_mem hsd h4), ?_⟩
    rw [hammingNorm_add_one, h24, hc.2]
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hc ⊢
    refine ⟨C.add_mem hc.1 (one_mem hsd h4), ?_⟩
    rw [hammingNorm_add_one, h24, hc.2]

include h24 hsd h4 h8 in
theorem sum_eq (f : ℕ → ℕ) :
    ∑ c ∈ words C, f (hammingNorm c) =
      f 0 * A C 0 + f 8 * A C 8 + f 12 * A C 12 + f 16 * A C 16 + f 24 * A C 24 := by
  rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := {0, 8, 12, 16, 24})
    fun c hc => weight_mem h24 hsd h4 h8 (mem_words.1 hc)]
  have : ∀ w, ∑ c ∈ (words C).filter (fun c => hammingNorm c = w), f (hammingNorm c) =
      f w * A C w := by
    intro w
    rw [sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, smul_eq_mul, A,
      mul_comm]
  simp only [this]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ring

include h24 hk hsd h4 h8 in
/-- **There are `759` octads.** -/
theorem card_octads : A C 8 = 759 := by
  have hW := card_words C
  rw [hk] at hW
  have h0 := sum_eq h24 hsd h4 h8 fun _ => 1
  have h2 := sum_eq h24 hsd h4 h8 fun w => w ^ 2
  have hm2 := four_mul_sum_hammingNorm_sq (noSmallDual hsd h8)
  simp only [sum_const, smul_eq_mul, mul_one, one_mul] at h0
  rw [h2, hW, h24, A_zero, A_card h24 hsd h4, A_sixteen h24 hsd h4] at hm2
  rw [hW, A_zero, A_card h24 hsd h4, A_sixteen h24 hsd h4] at h0
  norm_num at h0 hm2
  omega

include h24 hk hsd h4 h8 in
/-- There are `2576` dodecads. -/
theorem card_dodecads : A C 12 = 2576 := by
  have hW := card_words C
  rw [hk] at hW
  have h0 := sum_eq h24 hsd h4 h8 fun _ => 1
  simp only [sum_const, smul_eq_mul, mul_one, one_mul] at h0
  rw [hW, A_zero, A_card h24 hsd h4, A_sixteen h24 hsd h4,
    card_octads h24 hk hsd h4 h8] at h0
  norm_num at h0
  omega

/-- The octads, as subsets of the coordinates. -/
noncomputable def octads (C : LinearCode (ZMod 2) ι) : Finset (Finset ι) :=
  ((words C).filter fun c => hammingNorm c = 8).image supp

omit [DecidableEq ι] in
theorem supp_injective : Function.Injective (supp : (ι → ZMod 2) → Finset ι) := by
  intro c c' h
  ext i
  have := congrArg (i ∈ ·) h
  simp only [supp, mem_filter, mem_univ, true_and, eq_iff_iff] at this
  rcases LinearCode.zmod2_cases (c i) with h1 | h1 <;>
    rcases LinearCode.zmod2_cases (c' i) with h2 | h2 <;> simp_all

theorem card_octads' : #(octads C) = A C 8 := by
  rw [octads, A]
  exact card_image_of_injective _ supp_injective

omit [DecidableEq ι] in
/-- A `t`-set can lie in at most one support of a weight-`w` codeword when `2 (w - t) < d`. -/
theorem _root_.BinaryDesign.eq_of_subset {C : LinearCode (ZMod 2) ι} {d w t : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hlt : 2 * (w - t) < d)
    {c c' : ι → ZMod 2} (hc : c ∈ C) (hc' : c' ∈ C) (hw : hammingNorm c = w)
    (hw' : hammingNorm c' = w) {T : Finset ι} (hT : #T = t) (hTc : T ⊆ supp c)
    (hTc' : T ⊆ supp c') : c = c' := by
  classical
  by_contra hne
  have hsub : c + c' ≠ 0 := by
    intro h
    exact hne (by rw [← LinearCode.add_add_cancel c c', h, zero_add])
  have hlow := hd _ (C.add_mem hc hc') hsub
  have hss : supp (c + c') ⊆ (supp c \ T) ∪ (supp c' \ T) := by
    intro i hi
    simp only [supp, mem_filter, mem_univ, true_and, Pi.add_apply] at hi
    simp only [mem_union, mem_sdiff]
    by_cases hiT : i ∈ T
    · exfalso
      have h1 := hTc hiT
      have h2 := hTc' hiT
      simp only [supp, mem_filter, mem_univ, true_and] at h1 h2
      rw [F2.eq_one_of_ne_zero h1, F2.eq_one_of_ne_zero h2] at hi
      exact hi (by decide)
    · by_cases h1 : c i = 0
      · right
        refine ⟨?_, hiT⟩
        simp only [supp, mem_filter, mem_univ, true_and]
        rw [h1, zero_add] at hi
        exact hi
      · left
        exact ⟨by simp [supp, h1], hiT⟩
  have := (card_le_card hss).trans (card_union_le _ _)
  rw [card_supp, card_sdiff_of_subset hTc, card_sdiff_of_subset hTc', card_supp, card_supp,
    hw, hw', hT] at this
  omega

/-- **Steiner systems by counting.** A family of `k`-sets in which every `t`-set lies in at most
one block, with `|B| C(k, t) ≥ C(N, t)`, covers every `t`-set exactly once. -/
theorem _root_.BinaryDesign.steiner_of_count {X : Type*} [Fintype X] (B : Finset (Finset X))
    {t k : ℕ} (hk : ∀ b ∈ B, #b = k)
    (huniq : ∀ b ∈ B, ∀ b' ∈ B, ∀ T : Finset X, #T = t → T ⊆ b → T ⊆ b' → b = b')
    (hcount : (Fintype.card X).choose t ≤ #B * k.choose t) (T : Finset X) (hT : #T = t) :
    ∃! b ∈ B, T ⊆ b := by
  classical
  set U := B.biUnion fun b => b.powersetCard t with hU
  have hdisj : (B : Set (Finset X)).PairwiseDisjoint fun b => b.powersetCard t := by
    intro b hb b' hb' hne
    rw [Function.onFun, disjoint_left]
    intro S hS hS'
    rw [mem_powersetCard] at hS hS'
    exact hne (huniq b hb b' hb' S hS.2 hS.1 hS'.1)
  have hcard : #U = #B * k.choose t := by
    rw [hU, card_biUnion hdisj, sum_congr rfl fun b hb => by rw [card_powersetCard, hk b hb],
      sum_const, smul_eq_mul]
  have hsub : U ⊆ (univ : Finset X).powersetCard t := by
    intro S hS
    simp only [hU, mem_biUnion, mem_powersetCard] at hS
    obtain ⟨_, _, _, hS⟩ := hS
    exact mem_powersetCard.2 ⟨subset_univ _, hS⟩
  have heq : U = (univ : Finset X).powersetCard t := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [hcard, card_powersetCard, card_univ]
    exact hcount
  have hT' : T ∈ U := heq ▸ mem_powersetCard.2 ⟨subset_univ _, hT⟩
  simp only [hU, mem_biUnion, mem_powersetCard] at hT'
  obtain ⟨b, hb, hTb, _⟩ := hT'
  exact ⟨b, ⟨hb, hTb⟩, fun b' hb' => huniq b' hb'.1 b hb T hT hb'.2 hTb⟩

include h24 hk hsd h4 h8 in
/-- **The octads form a Steiner system `S(5, 8, 24)`**: every `5`-set of coordinates lies in
exactly one octad. -/
theorem steiner (T : Finset ι) (hT : #T = 5) : ∃! B ∈ octads C, T ⊆ B := by
  refine BinaryDesign.steiner_of_count (k := 8) _ (fun B hB => ?_) (fun B hB B' hB' S hS h h' => ?_)
    ?_ T hT
  · simp only [octads, mem_image, mem_filter, mem_words] at hB
    obtain ⟨c, ⟨_, hw⟩, rfl⟩ := hB
    rw [card_supp, hw]
  · simp only [octads, mem_image, mem_filter, mem_words] at hB hB'
    obtain ⟨c, ⟨hc, hw⟩, rfl⟩ := hB
    obtain ⟨c', ⟨hc', hw'⟩, rfl⟩ := hB'
    exact congrArg supp (BinaryDesign.eq_of_subset h8 (by norm_num) hc hc' hw hw' hS h h')
  · rw [h24, card_octads', card_octads h24 hk hsd h4 h8]
    decide

end

/-- **A Steiner system `S(5, 8, 24)` exists**: a family of `759` subsets of size `8` of a
`24`-set such that every `5`-subset lies in exactly one of them. -/
theorem exists_steiner_system_5_8_24 :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (B : Finset (Finset X)),
      Fintype.card X = 24 ∧ #B = 759 ∧ (∀ b ∈ B, #b = 8) ∧
        ∀ T : Finset X, #T = 5 → ∃! b ∈ B, T ⊆ b := by
  obtain ⟨C, hk, hsd, h4, h8⟩ := CyclicCode.QR.exists_extendedGolay
  have h24 : Fintype.card (Option (ZMod 23)) = 24 := by simp
  refine ⟨Option (ZMod 23), inferInstance, inferInstance, octads C, h24, ?_, ?_,
    steiner h24 hk hsd h4 h8⟩
  · rw [card_octads', card_octads h24 hk hsd h4 h8]
  · intro b hb
    simp only [octads, mem_image, mem_filter, mem_words] at hb
    obtain ⟨c, ⟨_, hw⟩, rfl⟩ := hb
    rw [card_supp, hw]

end GolayDesign
