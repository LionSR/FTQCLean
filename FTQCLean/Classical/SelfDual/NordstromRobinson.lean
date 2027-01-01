/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.AssmusMattson
import FTQCLean.Classical.Weights.PerfectCodeDesign
import FTQCLean.Classical.Cyclic.BinaryGolay
import FTQCLean.Classical.Weights.Delsarte

/-!
# The Nordstrom–Robinson code

The Nordstrom–Robinson code is a nonlinear binary code of length `16` with `256` words and minimum
distance `6` (`NordstromRobinson.exists_nordstromRobinson`). It is cut out of the extended Golay
code.

**Construction.** Let `C` be a doubly-even self-dual `[24, 12, 8]` code, `O` the support of an
octad and `o ∈ O`. Take the eight patterns on `O`: the zero word and the words `1_{o, i}` for
`i ∈ O \ {o}`. Keep the codewords whose restriction to `O` is one of these patterns, and delete the
coordinates in `O`.

**Size.** Since `C^⊥ = C` has minimum weight `8`, the restriction of `C` to the seven positions
`O \ {o}` takes each pattern equally often (`AssmusMattson.two_pow_mul_card_filter`): `2^{12} / 2^7
= 32` times. The value at `o` is then forced, because the octad word lies in `C^⊥` and so every
codeword has even weight on `O`. Eight patterns give `8 · 32 = 256` codewords
(`NordstromRobinson.card_selected`).

**Distance.** Two distinct selected codewords are at distance `≥ 8` and their patterns differ in at
most two positions of `O`, so after deleting `O` they are at distance `≥ 6`
(`NordstromRobinson.six_le_hammingDist`). In particular deleting `O` is injective on them.

**Optimality** (`NordstromRobinson.card_le`). No binary code of length `16` and minimum distance
`6` has more than `256` words: the Delsarte linear programming bound (`Delsarte.card_mul_le`)
with `F = 2800 K₀ + 2205 K₁ + 840 K₂ + 320 K₃ + 78 K₄ + 7 K₉ + 62 K₁₂ + 114 K₁₃` gives
`2800 |C| ≤ F(0) = 256 · 2800`, since `F(i) ≤ 0` for `6 ≤ i ≤ 16`. So `A(16, 6) = 256`
(`NordstromRobinson.A_16_6`). For comparison, a linear binary code of length `16` and minimum
distance `6` has at most `2^7 = 128` words.

## References

* A. W. Nordstrom and J. P. Robinson, *An optimum nonlinear code*, Inform. and Control 11 (1967).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §8 and
  Ch. 15, §5.
-/

open Finset Module GolayDesign

namespace LinearCode.NordstromRobinson

open AssmusMattson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The eight patterns on the octad: `0` and `1_{o, i}` for `i ∈ O \ {o}`. -/
def patterns (O : Finset ι) (o : ι) : Finset (ι → ZMod 2) :=
  insert 0 ((O.erase o).image fun i => F2.indicator {o, i})

omit [Fintype ι] in
theorem ind_pair_apply_self (o i : ι) : F2.indicator {o, i} o = (1 : ZMod 2) := by
  simp [F2.indicator]

theorem card_patterns {O : Finset ι} {o : ι} (ho : o ∈ O) :
    #(patterns O o) = #O := by
  rw [patterns, card_insert_of_notMem, card_image_of_injOn, card_erase_of_mem ho]
  · have : 0 < #O := card_pos.2 ⟨o, ho⟩
    omega
  · intro i hi j hj hij
    have := congrFun hij i
    have hio : i ≠ o := (mem_erase.1 hi).1
    simp only [F2.indicator, mem_insert, mem_singleton, or_true, ite_true] at this
    by_contra hne
    simp [hio, hne] at this
  · simp only [mem_image, not_exists, not_and]
    intro i _ h
    have := congrFun h o
    rw [ind_pair_apply_self] at this
    exact one_ne_zero this

/-- Patterns have even weight on `O`: the value at `o` is the sum over `O \ {o}`. -/
theorem pattern_apply_self {O : Finset ι} {o : ι} {p : ι → ZMod 2} (hp : p ∈ patterns O o) :
    p o = ∑ i ∈ O.erase o, p i := by
  rcases mem_insert.1 hp with rfl | hp
  · simp
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
    have hjo : j ≠ o := (mem_erase.1 hj).1
    rw [ind_pair_apply_self, sum_eq_single j]
    · simp [F2.indicator]
    · intro i hi hij
      have hio : i ≠ o := (mem_erase.1 hi).1
      simp [F2.indicator, hio, hij]
    · intro h
      exact absurd hj h

/-- Two patterns differ in at most two positions. -/
theorem card_filter_ne_le {O : Finset ι} {o : ι} {p q : ι → ZMod 2} (hp : p ∈ patterns O o)
    (hq : q ∈ patterns O o) : #(O.filter fun i => p i ≠ q i) ≤ 2 := by
  have key : ∀ a b : ι, ∀ f g : ι → ZMod 2, (∀ i, i ≠ a → i ≠ b → f i = g i) →
      #(O.filter fun i => f i ≠ g i) ≤ 2 := by
    intro a b f g h
    refine (card_le_card (t := {a, b}) fun i hi => ?_).trans card_le_two
    simp only [mem_filter] at hi
    simp only [mem_insert, mem_singleton]
    by_contra hab
    push Not at hab
    exact hi.2 (h i hab.1 hab.2)
  rcases mem_insert.1 hp with rfl | hp <;> rcases mem_insert.1 hq with rfl | hq
  · simp
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hq
    exact key o j _ _ fun i h1 h2 => by simp [F2.indicator, h1, h2]
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
    exact key o j _ _ fun i h1 h2 => by simp [F2.indicator, h1, h2]
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hp
    obtain ⟨k, -, rfl⟩ := mem_image.1 hq
    exact key j k _ _ fun i h1 h2 => by simp [F2.indicator, h1, h2]

/-- Delete the coordinates in `O` (set them to `0`). -/
def puncture (O : Finset ι) (c : ι → ZMod 2) : ι → ZMod 2 := fun i => if i ∈ O then 0 else c i

/-- Distance after deleting `O`. -/
theorem hammingDist_puncture (O : Finset ι) (c c' : ι → ZMod 2) :
    hammingDist (puncture O c) (puncture O c') + #(O.filter fun i => c i ≠ c' i) =
      hammingDist c c' := by
  unfold hammingDist
  have h := card_filter_add_card_filter_not (s := univ.filter fun i => c i ≠ c' i)
    (fun i => i ∉ O)
  rw [← h, filter_filter, filter_filter]
  congr 2
  · ext i
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, puncture]
    by_cases hi : i ∈ O <;> simp [hi]
  · ext i
    simp only [mem_filter, mem_univ, true_and, not_not]
    exact and_comm

section Golay

variable {C : LinearCode (ZMod 2) ι} (h24 : Fintype.card ι = 24)
  (hk : finrank (ZMod 2) C = 12) (hsd : C.IsSelfDual) (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
  (h8 : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x)

/-- The selected codewords: those whose restriction to `O` is a pattern. -/
noncomputable def selected (C : LinearCode (ZMod 2) ι) (O : Finset ι) (o : ι) :
    Finset (ι → ZMod 2) :=
  (patterns O o).biUnion fun p => (words C).filter fun c => ∀ i ∈ O, c i = p i

omit [DecidableEq ι] in
include hsd in
/-- Codewords have even weight on the support of an octad word. -/
theorem sum_eq_zero_of_octad {c₀ : ι → ZMod 2} (hc₀ : c₀ ∈ C) {c : ι → ZMod 2} (hc : c ∈ C) :
    ∑ i ∈ F2.support c₀, c i = 0 := by
  have h := mem_dual.1 (show c₀ ∈ C.dual by rw [hsd]; exact hc₀) c hc
  rw [← h, dotProduct]
  rw [← sum_subset (subset_univ (F2.support c₀)) fun i _ hi => by
    simp only [F2.support, mem_filter, mem_univ, true_and, not_not] at hi
    simp [hi]]
  refine sum_congr rfl fun i hi => ?_
  simp only [F2.support, mem_filter, mem_univ, true_and] at hi
  rw [F2.eq_one_of_ne_zero hi, mul_one]

include hk hsd h8 in
/-- Each pattern is taken by exactly `32` codewords. -/
theorem card_fiber_pattern {c₀ : ι → ZMod 2} (hc₀ : c₀ ∈ C) (hw : hammingNorm c₀ = 8)
    {o : ι} (ho : o ∈ F2.support c₀) {p : ι → ZMod 2} (hp : p ∈ patterns (F2.support c₀) o) :
    #((words C).filter fun c => ∀ i ∈ F2.support c₀, c i = p i) = 32 := by
  set O := F2.support c₀
  have hR : #(O.erase o) = 7 := by rw [card_erase_of_mem ho, F2.card_support, hw]
  have hdual : ∀ x ∈ C.dual, x ≠ 0 → #(O.erase o) < hammingNorm x := by
    intro x hx hne
    rw [hsd] at hx
    have := h8 x hx hne
    omega
  have h := two_pow_mul_card_filter hdual p
  rw [hR, card_words, hk] at h
  have heq : ((words C).filter fun c => ∀ i ∈ O, c i = p i) =
      (words C).filter fun c => ∀ i ∈ O.erase o, c i = p i := by
    refine filter_congr fun c hc => ?_
    constructor
    · exact fun h i hi => h i (mem_of_mem_erase hi)
    · intro h i hi
      by_cases hio : i = o
      · subst hio
        have hsum := sum_eq_zero_of_octad hsd hc₀ (mem_words.1 hc)
        rw [← add_sum_erase _ _ ho, sum_congr rfl h, ← pattern_apply_self hp] at hsum
        have : c i = -p i := eq_neg_of_add_eq_zero_left hsum
        rw [this]
        generalize p i = a
        revert a
        decide
      · exact h i (mem_erase.2 ⟨hio, hi⟩)
  rw [heq]
  omega

include hk hsd h8 in
/-- **There are `256` selected codewords.** -/
theorem card_selected {c₀ : ι → ZMod 2} (hc₀ : c₀ ∈ C) (hw : hammingNorm c₀ = 8)
    {o : ι} (ho : o ∈ F2.support c₀) : #(selected C (F2.support c₀) o) = 256 := by
  rw [selected, card_biUnion]
  · rw [sum_congr rfl fun p hp => card_fiber_pattern hk hsd h8 hc₀ hw ho hp, sum_const,
      card_patterns ho, F2.card_support, hw]
    rfl
  · intro p hp q hq hpq
    rw [Function.onFun, disjoint_left]
    intro c hcp hcq
    apply hpq
    have h1 := (mem_filter.1 hcp).2
    have h2 := (mem_filter.1 hcq).2
    have hpo := pattern_apply_self hp
    have hqo := pattern_apply_self hq
    funext i
    by_cases hi : i ∈ F2.support c₀
    · rw [← h1 i hi, h2 i hi]
    · rcases mem_insert.1 hp with rfl | hp' <;> rcases mem_insert.1 hq with rfl | hq'
      · rfl
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hq'
        have : i ≠ o := fun h => hi (h ▸ ho)
        have : i ≠ j := fun h => hi (h ▸ mem_of_mem_erase hj)
        simp [F2.indicator, *]
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hp'
        have : i ≠ o := fun h => hi (h ▸ ho)
        have : i ≠ j := fun h => hi (h ▸ mem_of_mem_erase hj)
        simp [F2.indicator, *]
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hp'
        obtain ⟨k, hk', rfl⟩ := mem_image.1 hq'
        have : i ≠ o := fun h => hi (h ▸ ho)
        have : i ≠ j := fun h => hi (h ▸ mem_of_mem_erase hj)
        have : i ≠ k := fun h => hi (h ▸ mem_of_mem_erase hk')
        simp [F2.indicator, *]

include h8 in
/-- **Distinct selected codewords are at distance `≥ 6` after deleting `O`.** -/
theorem six_le_hammingDist {O : Finset ι} {o : ι} {c c' : ι → ZMod 2}
    (hc : c ∈ selected C O o) (hc' : c' ∈ selected C O o) (hne : c ≠ c') :
    6 ≤ hammingDist (puncture O c) (puncture O c') := by
  simp only [selected, mem_biUnion, mem_filter, mem_words] at hc hc'
  obtain ⟨p, hp, hcC, hcp⟩ := hc
  obtain ⟨q, hq, hcC', hcq⟩ := hc'
  have hsplit := hammingDist_puncture O c c'
  have hO : (O.filter fun i => c i ≠ c' i) = O.filter fun i => p i ≠ q i :=
    filter_congr fun i hi => by rw [hcp i hi, hcq i hi]
  rw [hO] at hsplit
  have h2 := card_filter_ne_le hp hq
  have hd : 8 ≤ hammingDist c c' := by
    rw [hammingDist_eq_hammingNorm]
    refine h8 _ (C.add_mem (C.neg_mem hcC) hcC') fun h => hne ?_
    rw [neg_add_eq_zero] at h
    exact h
  omega

include hk hsd h8 in
/-- The punctured selected words: `256` words of length `16` at pairwise distance `≥ 6`. -/
theorem card_image_puncture {c₀ : ι → ZMod 2} (hc₀ : c₀ ∈ C) (hw : hammingNorm c₀ = 8)
    {o : ι} (ho : o ∈ F2.support c₀) :
    #((selected C (F2.support c₀) o).image (puncture (F2.support c₀))) = 256 := by
  rw [card_image_of_injOn, card_selected hk hsd h8 hc₀ hw ho]
  intro c hc c' hc' h
  by_contra hne
  have := six_le_hammingDist h8 hc hc' hne
  rw [show puncture (F2.support c₀) c = puncture (F2.support c₀) c' from h,
    hammingDist_self] at this
  omega

end Golay

/-- **The Nordstrom–Robinson code**: a binary code of length `16` with `256` words and minimum
distance `6`. -/
theorem exists_nordstromRobinson :
    ∃ N : Finset (Fin 16 → ZMod 2), #N = 256 ∧
      ∀ x ∈ N, ∀ y ∈ N, x ≠ y → 6 ≤ hammingDist x y := by
  obtain ⟨C, hk, hsd, h4, h8⟩ := CyclicCode.QR.exists_extendedGolay
  have h24 : Fintype.card (Option (ZMod 23)) = 24 := by simp
  have hA := card_octads h24 hk hsd h4 h8
  obtain ⟨c₀, hc₀⟩ : ((words C).filter fun c => hammingNorm c = 8).Nonempty := by
    rw [← card_pos]
    rw [weightDistribution] at hA
    omega
  obtain ⟨hc₀C, hw⟩ := mem_filter.1 hc₀
  rw [mem_words] at hc₀C
  set O := F2.support c₀
  obtain ⟨o, ho⟩ : O.Nonempty := by
    rw [← card_pos, F2.card_support, hw]
    omega
  have hcompl : Fintype.card {i // i ∉ O} = 16 := by
    rw [Fintype.card_subtype_compl, h24, Fintype.card_coe, F2.card_support, hw]
  let e : Fin 16 ≃ {i // i ∉ O} := (Fintype.equivFinOfCardEq hcompl).symm
  let f : (Option (ZMod 23) → ZMod 2) → (Fin 16 → ZMod 2) := fun c k => c (e k)
  have hf : ∀ c c' : Option (ZMod 23) → ZMod 2, hammingDist (f (puncture O c))
      (f (puncture O c')) = hammingDist (puncture O c) (puncture O c') := by
    intro c c'
    unfold hammingDist
    refine card_bij (fun k _ => (e k).val) (fun k hk => ?_) (fun k _ k' _ h => ?_)
      (fun i hi => ?_)
    · simp only [mem_filter, mem_univ, true_and, f] at hk ⊢
      exact hk
    · exact e.injective (Subtype.ext h)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      have hiO : i ∉ O := by
        intro hiO
        simp [puncture, hiO] at hi
      refine ⟨e.symm ⟨i, hiO⟩, ?_, by simp⟩
      simp only [f, Equiv.apply_symm_apply]
      exact hi
  refine ⟨((selected C O o).image (puncture O)).image f, ?_, ?_⟩
  · rw [card_image_of_injOn, card_image_puncture hk hsd h8 hc₀C hw ho]
    intro x hx y hy hxy
    simp only [coe_image, Set.mem_image, mem_coe] at hx hy
    obtain ⟨c, _, rfl⟩ := hx
    obtain ⟨c', _, rfl⟩ := hy
    by_contra hne
    have h0 : hammingDist (puncture O c) (puncture O c') = 0 := by
      rw [← hf, show f (puncture O c) = f (puncture O c') from hxy, hammingDist_self]
    exact hne (hammingDist_eq_zero.1 h0)
  · intro x hx y hy hxy
    simp only [mem_image] at hx hy
    obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨c', hc', rfl⟩, rfl⟩ := hy
    rw [hf]
    refine six_le_hammingDist h8 hc hc' fun h => hxy (by rw [h])

/-! ### Optimality -/

/-- The coefficients of the linear programming certificate. -/
def lpCoeff : ℕ → ℤ := fun k => [2800, 2205, 840, 320, 78, 0, 0, 0, 0, 7, 0, 0, 62, 114].getD k 0

theorem lpCoeff_nonneg : ∀ k ∈ range 14, 0 ≤ lpCoeff k := by decide

theorem lp_nonpos : ∀ i ∈ Icc 6 16, ∑ k ∈ range 14, lpCoeff k * krawtchouk 1 16 k i ≤ 0 := by
  decide

theorem lp_zero : ∑ k ∈ range 14, lpCoeff k * krawtchouk 1 16 k 0 = 256 * 2800 := by decide

omit [DecidableEq ι] in
/-- **The Nordstrom–Robinson code is optimal**: a binary code of length `16` and minimum distance
`6` has at most `256` words. -/
theorem card_le (h16 : Fintype.card ι = 16) (C : Finset (ι → ZMod 2))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ hammingDist x y) : #C ≤ 256 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  have h := Delsarte.card_mul_le C hC hd 13 (fun k => (lpCoeff k : ℝ))
    (fun k hk _ => by exact_mod_cast lpCoeff_nonneg k hk)
    (fun i hi hin => by
      rw [h16] at hin ⊢
      have := lp_nonpos i (mem_Icc.2 ⟨hi, hin⟩)
      exact_mod_cast this)
  rw [h16] at h
  have h0 : ∑ k ∈ range (13 + 1), (lpCoeff k : ℝ) * (krawtchouk 1 16 k 0 : ℝ) = 256 * 2800 := by
    exact_mod_cast lp_zero
  rw [h0, show lpCoeff 0 = 2800 from rfl] at h
  push_cast at h
  have : (#C : ℝ) ≤ 256 := by linarith
  exact_mod_cast this

/-- **`A(16, 6) = 256`**: the largest binary code of length `16` and minimum distance `6` has
`256` words. -/
theorem A_16_6 :
    (∃ N : Finset (Fin 16 → ZMod 2), #N = 256 ∧
      ∀ x ∈ N, ∀ y ∈ N, x ≠ y → 6 ≤ hammingDist x y) ∧
    ∀ N : Finset (Fin 16 → ZMod 2), (∀ x ∈ N, ∀ y ∈ N, x ≠ y → 6 ≤ hammingDist x y) →
      #N ≤ 256 :=
  ⟨exists_nordstromRobinson, fun N hN => card_le (by simp) N hN⟩

end LinearCode.NordstromRobinson
