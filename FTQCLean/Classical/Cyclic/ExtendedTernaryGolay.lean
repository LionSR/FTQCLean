/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumTernaryGolay
import FTQCLean.Classical.Weights.QaryPless
import FTQCLean.Classical.SelfDual.Ternary
import FTQCLean.Classical.ReedMuller.ExtendedHammingDesign

/-!
# The extended ternary Golay code and the Steiner system `S(5, 6, 12)`

Extending the ternary Golay code `G` (`CyclicCode.TernaryQR.exists_golay`) by the coordinate sum
gives the **extended ternary Golay code** `Ĝ`, a self-dual `[12, 6, 6]_3` code
(`ExtendedTernaryGolay.exists_extendedTernaryGolay`).

* Self-orthogonality: for `c ∈ G` with coordinate sum `s`, `c · c ≡ wt(c) ≡ s² / 11 = 2 s²`
  (`CyclicCode.TernaryQR.natCast_hammingNorm_eq`), so the extended word has
  `c · c + s² = 3 s² = 0`. A code all of whose words are isotropic is self-orthogonal in odd
  characteristic, and `Ĝ` has dimension `6 = 12 / 2`.
* Weights: divisible by `3` and at least `6`, so in `{0, 6, 9, 12}`. The first two Pless
  moments (`LinearCode.Qary.p_mul_sum_hammingNorm`) give `A₆ = 264`, `A₉ = 440`, `A₁₂ = 24`
  (`ExtendedTernaryGolay.A_six`).
* Steiner system: two weight-`6` words whose supports share `5` points agree up to sign on
  `3` of them, so `c - λ c'` has weight `≤ 4` and `c = λ c'`. So every `5`-set lies in at most
  one support of a weight-`6` word, each support carries exactly the two words `±c`, and there
  are `264 / 2 = 132` supports. As `132 · C(6, 5) = C(12, 5)`, they form a Steiner system
  `S(5, 6, 12)` (`ExtendedTernaryGolay.exists_steiner_system_5_6_12`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 20, §2.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Ch. 10, §1.
-/

open Polynomial Finset Module

namespace ExtendedTernaryGolay

open CyclicCode CyclicCode.TernaryQR CyclicCode.QuditQR LinearCode.Qary

attribute [local instance] CyclicCode.TernaryQR.fact_prime_eleven

/-- Extension by the coordinate sum. -/
def extend : (ZMod 11 → ZMod 3) →ₗ[ZMod 3] (Option (ZMod 11) → ZMod 3) where
  toFun c i := i.elim (∑ j, c j) c
  map_add' c d := by
    funext i
    cases i <;> simp [sum_add_distrib]
  map_smul' a c := by
    funext i
    cases i <;> simp [mul_sum]

theorem extend_injective : Function.Injective extend := by
  intro c d h
  funext i
  exact congrFun h (some i)

theorem hammingNorm_extend (c : ZMod 11 → ZMod 3) :
    hammingNorm (extend c) = hammingNorm c + if ∑ i, c i = 0 then 0 else 1 := by
  simp only [hammingNorm, card_filter, Fintype.sum_option]
  change (if ∑ j, c j ≠ 0 then 1 else 0) + ∑ i, (if c i ≠ 0 then 1 else 0) = _
  by_cases h : ∑ j, c j = 0 <;> simp [h, add_comm]

variable {L : Type*} [Field L] [Algebra (ZMod 3) L] {α : L} {g : (ZMod 3)[X]}

/-- The extended ternary Golay code. -/
noncomputable def code (g : (ZMod 3)[X]) : LinearCode (ZMod 3) (Option (ZMod 11)) :=
  (gen 11 g).map extend

theorem finrank_code (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) : finrank (ZMod 3) (code g) = 6 := by
  rw [code, ← finrank_golay hα hg]
  exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ extend_injective _).symm

/-- Every extended word is isotropic. -/
theorem dotProduct_self (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) {c : ZMod 11 → ZMod 3}
    (hc : c ∈ gen 11 g) : extend c ⬝ᵥ extend c = 0 := by
  have h := natCast_hammingNorm_eq hα (by norm_num) hg (by norm_num) hc
  rw [natCast_hammingNorm] at h
  have e : (extend c ⬝ᵥ extend c) = c ⬝ᵥ c + (∑ i, c i) * (∑ i, c i) := by
    simp only [dotProduct, Fintype.sum_option]
    change (∑ j, c j) * (∑ j, c j) + ∑ i, c i * c i = _
    ring
  rw [e, h]
  have h11 : ((11 : ℕ) : ZMod 3)⁻¹ = 2 := by
    rw [show ((11 : ℕ) : ZMod 3) = 2 by decide]
    exact inv_eq_of_mul_eq_one_right (by decide)
  rw [h11]
  generalize ∑ i, c i = s
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination s ^ 2 * h3

/-- **The extended ternary Golay code is self-orthogonal.** -/
theorem code_le_dual (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) : code g ≤ (code g).dual := by
  intro y hy
  rw [LinearCode.mem_dual]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hy
  have h1 := dotProduct_self hα hg ha
  have h2 := dotProduct_self hα hg hb
  have h3 := dotProduct_self hα hg (add_mem ha hb)
  rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2,
    dotProduct_comm (extend b)] at h3
  have h2' : (2 : ZMod 3) * (extend a ⬝ᵥ extend b) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h2' with h | h
  · exact absurd h (by decide)
  · exact h

/-- **The extended ternary Golay code is self-dual.** -/
theorem isSelfDual (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) : (code g).IsSelfDual := by
  have hle := code_le_dual hα hg
  have hd := LinearCode.finrank_dual_add_finrank (code g)
  rw [finrank_code hα hg, Fintype.card_option, ZMod.card] at hd
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_code hα hg]
  omega

/-- **Minimum weight `6`.** -/
theorem six_le (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) {x : Option (ZMod 11) → ZMod 3}
    (hx : x ∈ code g) (hne : x ≠ 0) : 6 ≤ hammingNorm x := by
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
  have hc0 : c ≠ 0 := fun h => hne (by rw [h, map_zero])
  have h5 := golay_le_hammingNorm hα hg hc hc0
  rw [hammingNorm_extend]
  by_cases hs : ∑ i, c i = 0
  · have := three_dvd_hammingNorm hα (by norm_num) hg (by norm_num) hc hs
    rw [ite_eq_left hs]
    omega
  · rw [ite_eq_right hs]
    omega

/-- **The extended ternary Golay code** `[12, 6, 6]_3`, self-dual. -/
theorem exists_extendedTernaryGolay :
    ∃ C : LinearCode (ZMod 3) (Option (ZMod 11)), finrank (ZMod 3) C = 6 ∧ C.IsSelfDual ∧
      ∀ x ∈ C, x ≠ 0 → 6 ≤ hammingNorm x := by
  obtain ⟨α, hα⟩ := exists_primitive_root (ℓ := 3) (p := 11) (by norm_num)
  obtain ⟨g, hg⟩ := exists_lift (ℓ := 3) hα.pow_eq_one (by norm_num) ⟨5, rfl⟩
  exact ⟨code g, finrank_code hα hg, isSelfDual hα hg, fun x hx hne => six_le hα hg hx hne⟩

/-! ### Weight distribution of a self-dual `[12, 6, 6]_3` code -/

section Weights

variable {C : LinearCode (ZMod 3) (Option (ZMod 11))} (hk : finrank (ZMod 3) C = 6)
  (hsd : C.IsSelfDual) (h6 : ∀ x ∈ C, x ≠ 0 → 6 ≤ hammingNorm x)

/-- The number of codewords of weight `w`. -/
noncomputable def A (C : LinearCode (ZMod 3) (Option (ZMod 11))) (w : ℕ) : ℕ :=
  #((words C).filter fun c => hammingNorm c = w)

include hsd h6 in
theorem weight_mem {x : Option (ZMod 11) → ZMod 3} (hx : x ∈ C) :
    hammingNorm x ∈ ({0, 6, 9, 12} : Finset ℕ) := by
  have hle : hammingNorm x ≤ 12 := by
    have := hammingNorm_le_card_fintype (x := x)
    simpa using this
  obtain ⟨k, hk⟩ := LinearCode.Ternary.three_dvd_hammingNorm hsd.ge hx
  have hlow : hammingNorm x = 0 ∨ 6 ≤ hammingNorm x := by
    by_cases h : x = 0
    · simp [h]
    · exact Or.inr (h6 x hx h)
  simp only [mem_insert, mem_singleton]
  omega

theorem A_zero : A C 0 = 1 := by
  rw [A, card_eq_one]
  refine ⟨0, ?_⟩
  ext c
  simp only [mem_filter, mem_words, mem_singleton, hammingNorm_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ C.zero_mem, h⟩⟩

include hsd h6 in
theorem sum_eq (f : ℕ → ℕ) :
    ∑ c ∈ words C, f (hammingNorm c) =
      f 0 * A C 0 + f 6 * A C 6 + f 9 * A C 9 + f 12 * A C 12 := by
  rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := {0, 6, 9, 12})
    fun c hc => weight_mem hsd h6 (mem_words.1 hc)]
  have : ∀ w, ∑ c ∈ (words C).filter (fun c => hammingNorm c = w), f (hammingNorm c) =
      f w * A C w := by
    intro w
    rw [sum_congr rfl fun c hc => by rw [(mem_filter.1 hc).2], sum_const, smul_eq_mul, A,
      mul_comm]
  simp only [this]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

include hk hsd h6 in
/-- **Weight distribution of the extended ternary Golay code**: `A₆ = 264`, `A₉ = 440`,
`A₁₂ = 24`. -/
theorem weights : A C 6 = 264 ∧ A C 9 = 440 ∧ A C 12 = 24 := by
  have hW := card_words C
  rw [hk] at hW
  have hdual : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x := fun x hx hne => by
    rw [hsd] at hx
    have := h6 x hx hne
    omega
  have h0 := sum_eq hsd h6 fun _ => 1
  have h1 := sum_eq hsd h6 fun w => w
  have h2 := sum_eq hsd h6 fun w => w ^ 2
  have hm1 := p_mul_sum_hammingNorm hdual
  have hm2 := p_sq_mul_sum_hammingNorm_sq hdual
  simp only [sum_const, smul_eq_mul, mul_one, one_mul] at h0
  simp only [Fintype.card_option, ZMod.card] at hm1 hm2
  rw [h1, hW, A_zero] at hm1
  rw [h2, hW, A_zero] at hm2
  rw [hW, A_zero] at h0
  norm_num at h0 hm1 hm2
  omega

end Weights

/-! ### The Steiner system `S(5, 6, 12)` -/

section Steiner

/-- The support of a ternary word. -/
def supp (c : Option (ZMod 11) → ZMod 3) : Finset (Option (ZMod 11)) :=
  univ.filter fun i => c i ≠ 0

theorem card_supp (c : Option (ZMod 11) → ZMod 3) : #(supp c) = hammingNorm c := rfl

theorem ratio_cases {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) : a = b ∨ a = 2 * b := by
  revert a b
  decide

/-- **Two weight-`6` words whose supports share `5` points agree up to sign.** -/
theorem eq_or_eq_two_smul {C : LinearCode (ZMod 3) (Option (ZMod 11))}
    (h6 : ∀ x ∈ C, x ≠ 0 → 6 ≤ hammingNorm x) {c c' : Option (ZMod 11) → ZMod 3}
    (hc : c ∈ C) (hc' : c' ∈ C) (hw : hammingNorm c = 6) (hw' : hammingNorm c' = 6)
    {T : Finset (Option (ZMod 11))} (hT : 5 ≤ #T) (hTc : T ⊆ supp c) (hTc' : T ⊆ supp c') :
    c = c' ∨ c = (2 : ZMod 3) • c' := by
  -- some sign occurs on at least three points of `T`
  have hcases : ∀ i ∈ T, c i = c' i ∨ c i = 2 * c' i := fun i hi => by
    have h1 := hTc hi
    have h2 := hTc' hi
    simp only [supp, mem_filter, mem_univ, true_and] at h1 h2
    exact ratio_cases h1 h2
  obtain ⟨l, hl, hS⟩ : ∃ l : ZMod 3, (l = 1 ∨ l = 2) ∧ 3 ≤ #(T.filter fun i => c i = l * c' i) := by
    have hcov : T ⊆ (T.filter fun i => c i = 1 * c' i) ∪ (T.filter fun i => c i = 2 * c' i) := by
      intro i hi
      rcases hcases i hi with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hi, by rw [one_mul]; exact h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hi, h⟩)
    have := (card_le_card hcov).trans (card_union_le _ _)
    by_cases h3 : 3 ≤ #(T.filter fun i => c i = 1 * c' i)
    · exact ⟨1, Or.inl rfl, h3⟩
    · exact ⟨2, Or.inr rfl, by omega⟩
  set S := T.filter fun i => c i = l * c' i
  have hx : c - l • c' ∈ C := C.sub_mem hc (C.smul_mem _ hc')
  by_contra hne
  have hx0 : c - l • c' ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    rcases hl with rfl | rfl
    · exact hne (Or.inl (by rw [h0, one_smul]))
    · exact hne (Or.inr h0)
  have hlow := h6 _ hx hx0
  have hss : supp (c - l • c') ⊆ (supp c ∪ supp c') \ S := by
    intro i hi
    simp only [supp, mem_filter, mem_univ, true_and, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    simp only [mem_sdiff, mem_union, supp, mem_filter, mem_univ, true_and, S]
    refine ⟨?_, fun h => hi (by rw [h.2]; ring)⟩
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2]; ring)
  have hSsub : S ⊆ supp c ∪ supp c' := fun i hi => mem_union_left _ (hTc (mem_filter.1 hi).1)
  have hTint : T ⊆ supp c ∩ supp c' := fun i hi => mem_inter.2 ⟨hTc hi, hTc' hi⟩
  have hU := card_union_add_card_inter (supp c) (supp c')
  have hI := card_le_card hTint
  have h1 := card_le_card hss
  rw [card_sdiff_of_subset hSsub, card_supp] at h1
  rw [card_supp, card_supp, hw, hw'] at hU
  omega

/-- The supports of the weight-`6` words. -/
noncomputable def hexads (C : LinearCode (ZMod 3) (Option (ZMod 11))) :
    Finset (Finset (Option (ZMod 11))) :=
  ((words C).filter fun c => hammingNorm c = 6).image supp

variable {C : LinearCode (ZMod 3) (Option (ZMod 11))} (hk : finrank (ZMod 3) C = 6)
  (hsd : C.IsSelfDual) (h6 : ∀ x ∈ C, x ≠ 0 → 6 ≤ hammingNorm x)

theorem card_of_mem_hexads {b : Finset (Option (ZMod 11))} (hb : b ∈ hexads C) : #b = 6 := by
  simp only [hexads, mem_image, mem_filter, mem_words] at hb
  obtain ⟨c, ⟨_, hw⟩, rfl⟩ := hb
  rw [card_supp, hw]

include h6 in
theorem hexads_uniq : ∀ b ∈ hexads C, ∀ b' ∈ hexads C, ∀ T : Finset (Option (ZMod 11)),
    #T = 5 → T ⊆ b → T ⊆ b' → b = b' := by
  intro b hb b' hb' T hT hTb hTb'
  simp only [hexads, mem_image, mem_filter, mem_words] at hb hb'
  obtain ⟨c, ⟨hc, hw⟩, rfl⟩ := hb
  obtain ⟨c', ⟨hc', hw'⟩, rfl⟩ := hb'
  rcases eq_or_eq_two_smul h6 hc hc' hw hw' hT.ge hTb hTb' with h | h
  · rw [h]
  · rw [h]
    ext i
    simp only [supp, mem_filter, mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun h1 h2 => h1 (by rw [h2, mul_zero]), fun h1 h2 => h1 (by
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 (by decide)
      · exact h3)⟩

include h6 in
/-- Each hexad carries at most two weight-`6` words. -/
theorem A_six_le : A C 6 ≤ 2 * #(hexads C) := by
  rw [A, hexads]
  refine card_le_mul_card_image _ 2 fun b hb => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
  obtain ⟨hcC, hcw⟩ := mem_filter.1 hc
  refine (card_le_card (t := {c, (2 : ZMod 3) • c}) fun c' hc' => ?_).trans card_le_two
  obtain ⟨hc'1, hc'2⟩ := mem_filter.1 hc'
  obtain ⟨hc'C, hc'w⟩ := mem_filter.1 hc'1
  rw [mem_insert, mem_singleton]
  have h5 : 5 ≤ #(supp c) := by rw [card_supp, hcw]; omega
  rcases eq_or_eq_two_smul h6 (mem_words.1 hc'C) (mem_words.1 hcC) hc'w hcw h5
    (by rw [hc'2]) subset_rfl with h | h
  · exact Or.inl h
  · exact Or.inr h

include h6 in
theorem card_hexads_mul_le : #(hexads C) * 6 ≤ 792 := by
  classical
  set U := (hexads C).biUnion fun b => b.powersetCard 5 with hU
  have hdisj : (hexads C : Set (Finset (Option (ZMod 11)))).PairwiseDisjoint
      fun b => b.powersetCard 5 := by
    intro b hb b' hb' hne
    rw [Function.onFun, disjoint_left]
    intro S hS hS'
    rw [mem_powersetCard] at hS hS'
    exact hne (hexads_uniq h6 b hb b' hb' S hS.2 hS.1 hS'.1)
  have hcard : #U = #(hexads C) * 6 := by
    rw [hU, card_biUnion hdisj, sum_congr rfl fun b hb => by
      rw [card_powersetCard, card_of_mem_hexads hb], sum_const, smul_eq_mul]
    rfl
  have hsub : U ⊆ (univ : Finset (Option (ZMod 11))).powersetCard 5 := by
    intro S hS
    simp only [hU, mem_biUnion, mem_powersetCard] at hS
    obtain ⟨_, _, _, hS⟩ := hS
    exact mem_powersetCard.2 ⟨subset_univ _, hS⟩
  have := card_le_card hsub
  rw [hcard, card_powersetCard, card_univ, Fintype.card_option, ZMod.card] at this
  exact this

include hk hsd h6 in
/-- **There are `132` hexads.** -/
theorem card_hexads : #(hexads C) = 132 := by
  have h1 := A_six_le h6
  have h2 := card_hexads_mul_le h6
  rw [(weights hk hsd h6).1] at h1
  omega

include hk hsd h6 in
/-- **The hexads form a Steiner system `S(5, 6, 12)`.** -/
theorem steiner (T : Finset (Option (ZMod 11))) (hT : #T = 5) : ∃! b ∈ hexads C, T ⊆ b :=
  BinaryDesign.steiner_of_count _ (fun b hb => card_of_mem_hexads hb) (hexads_uniq h6)
    (by rw [card_hexads hk hsd h6, Fintype.card_option, ZMod.card]; decide) T hT

end Steiner

/-- **A Steiner system `S(5, 6, 12)` exists.** -/
theorem exists_steiner_system_5_6_12 :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (B : Finset (Finset X)),
      Fintype.card X = 12 ∧ #B = 132 ∧ (∀ b ∈ B, #b = 6) ∧
        ∀ T : Finset X, #T = 5 → ∃! b ∈ B, T ⊆ b := by
  obtain ⟨C, hk, hsd, h6⟩ := exists_extendedTernaryGolay
  exact ⟨Option (ZMod 11), inferInstance, inferInstance, hexads C, by simp,
    card_hexads hk hsd h6, fun _ hb => card_of_mem_hexads hb, steiner hk hsd h6⟩

end ExtendedTernaryGolay
