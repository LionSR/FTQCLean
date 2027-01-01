/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.PerfectParameters

/-!
# Vasil'ev codes: nonlinear perfect codes

**Theorem** (`LinearCode.Vasilev.isPerfect_code`). Let `C` be a binary perfect
single-error-correcting code of length `n` and `f : 𝔽₂ⁿ → 𝔽₂` any function. Then

`V = {(u, u + c, |u| + f(c)) : u ∈ 𝔽₂ⁿ, c ∈ C}`

is a perfect single-error-correcting code of length `2n + 1`. Here `|u| = ∑ uᵢ` is the parity.

**Proof.** Two words with the same `c` and `u ≠ u'` differ in `2 d(u, u')` of the first `2n`
places, and in the last one if `d(u, u') = 1`, since then the parities differ. Two words with
`c ≠ c'` differ in at least `d(u, u') + d(u + c, u' + c') ≥ d(c, c') ≥ 3` places
(`LinearCode.Vasilev.three_le_hammingDist`). So the minimum distance is `3`, and
`|V| (2n + 2) = 2 · 2ⁿ · |C| (n + 1) = 2^{2n+1}`: the balls of radius `1` fill the space.

**Nonlinearity** (`LinearCode.Vasilev.add_notMem`). The sum of the words for `(0, c)` and
`(0, c')` agrees with the word for `(0, c + c')` except in the last place, where it is
`f(c) + f(c')` instead of `f(c + c')`. So if `f` is not additive on `C`, `V` is not closed under
addition. Starting from the zero code of length `1` and taking `f = 0` gives linear perfect codes
of every length `2^r - 1` (`LinearCode.Vasilev.exists_linear`); one more step with `f` the
indicator of one nonzero codeword gives **a perfect code of every length `2^r - 1 ≥ 15` that
contains `0` and is not linear** (`LinearCode.Vasilev.exists_nonlinear`). So perfect codes are
not determined by their parameters, in contrast with the Golay codes.

## References

* J. L. Vasil'ev, *On nongroup close-packed codes*, Problemy Kibernet. 8 (1962).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 2, §7,
  Theorem 9.
-/

open Finset

namespace LinearCode.Vasilev

/-- A binary perfect single-error-correcting code. -/
def IsPerfect {ι : Type*} [Fintype ι] (C : Finset (ι → ZMod 2)) : Prop :=
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y) ∧ ∀ x, ∃ c ∈ C, hammingDist x c ≤ 1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The parity `|u| = ∑ uᵢ`. -/
def par (u : ι → ZMod 2) : ZMod 2 := ∑ i, u i

omit [DecidableEq ι] in
theorem par_add (u v : ι → ZMod 2) : par (u + v) = par u + par v := by
  simp [par, sum_add_distrib]

omit [DecidableEq ι] in
@[simp] theorem par_zero : par (0 : ι → ZMod 2) = 0 := by simp [par]

omit [DecidableEq ι] in
/-- The parities of two words differ by their distance. -/
theorem par_add_par (u v : ι → ZMod 2) : par u + par v = (hammingDist u v : ZMod 2) := by
  have key : ∀ a b : ZMod 2, a + b = if a = b then 0 else 1 := by decide
  rw [par, par, ← sum_add_distrib, hammingDist, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [key]
  by_cases h : u i = v i <;> simp [h]

/-- The Vasil'ev word `(u, u + c, |u| + f(c))`. -/
def vas (f : (ι → ZMod 2) → ZMod 2) (u c : ι → ZMod 2) : Option (ι ⊕ ι) → ZMod 2
  | none => par u + f c
  | some (Sum.inl i) => u i
  | some (Sum.inr i) => u i + c i

/-- The Vasil'ev code. -/
noncomputable def code (f : (ι → ZMod 2) → ZMod 2) (C : Finset (ι → ZMod 2)) :
    Finset (Option (ι ⊕ ι) → ZMod 2) :=
  (univ ×ˢ C).image fun p => vas f p.1 p.2

variable {f : (ι → ZMod 2) → ZMod 2} {C : Finset (ι → ZMod 2)}

theorem vas_mem_code (u : ι → ZMod 2) {c : ι → ZMod 2} (hc : c ∈ C) : vas f u c ∈ code f C :=
  mem_image.2 ⟨(u, c), mem_product.2 ⟨mem_univ _, hc⟩, rfl⟩

omit [DecidableEq ι] in
theorem vas_injective {u c u' c' : ι → ZMod 2} (h : vas f u c = vas f u' c') :
    u = u' ∧ c = c' := by
  have hu : u = u' := funext fun i => congrFun h (some (Sum.inl i))
  subst hu
  refine ⟨rfl, funext fun i => ?_⟩
  have := congrFun h (some (Sum.inr i))
  simpa [vas] using this

theorem card_code : #(code f C) = 2 ^ Fintype.card ι * #C := by
  rw [code, card_image_of_injOn, card_product, card_univ, Fintype.card_fun, ZMod.card]
  rintro ⟨u, c⟩ - ⟨u', c'⟩ - h
  obtain ⟨rfl, rfl⟩ := vas_injective h
  rfl

omit [DecidableEq ι] in
theorem hammingDist_eq_sum {κ : Type*} [Fintype κ] (x y : κ → ZMod 2) :
    hammingDist x y = ∑ i, if x i = y i then 0 else 1 := by
  simp only [hammingDist, card_filter, ne_eq, ite_not]

omit [DecidableEq ι] in
/-- **The distance between two Vasil'ev words.** -/
theorem hammingDist_vas (u c u' c' : ι → ZMod 2) :
    hammingDist (vas f u c) (vas f u' c') =
      (if par u + f c = par u' + f c' then 0 else 1) + hammingDist u u' +
        hammingDist (u + c) (u' + c') := by
  rw [hammingDist_eq_sum, Fintype.sum_option, Fintype.sum_sum_type, hammingDist_eq_sum,
    hammingDist_eq_sum]
  simp only [vas, Pi.add_apply, add_assoc]
  congr 2

omit [DecidableEq ι] in
theorem hammingDist_le_add (u c u' c' : ι → ZMod 2) :
    hammingDist c c' ≤ hammingDist u u' + hammingDist (u + c) (u' + c') := by
  classical
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at hi ⊢
  by_contra h
  push Not at h
  exact hi (add_left_cancel (h.1 ▸ h.2))

omit [DecidableEq ι] in
/-- **Distinct Vasil'ev words are at distance at least `3`.** -/
theorem three_le_hammingDist (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y)
    {u c u' c' : ι → ZMod 2} (hc : c ∈ C) (hc' : c' ∈ C) (hne : (u, c) ≠ (u', c')) :
    3 ≤ hammingDist (vas f u c) (vas f u' c') := by
  rw [hammingDist_vas]
  by_cases hcc : c = c'
  · subst hcc
    have huu : u ≠ u' := fun h => hne (by rw [h])
    have h1 : hammingDist (u + c) (u' + c) = hammingDist u u' := by
      simp only [hammingDist, Pi.add_apply, ne_eq, add_left_inj]
    rw [h1]
    have hpos := hammingDist_pos.2 huu
    by_cases h2 : hammingDist u u' = 1
    · have hp := par_add_par u u'
      rw [h2, Nat.cast_one] at hp
      have : ¬ par u + f c = par u' + f c := by
        intro h
        rw [add_left_inj] at h
        rw [h, CharTwo.add_self_eq_zero] at hp
        exact zero_ne_one hp
      simp only [this, ite_false]
      omega
    · omega
  · have := hd c hc c' hc' hcc
    have := hammingDist_le_add u c u' c'
    omega

/-- The ball of radius `1` in a space of dimension `n` has `n + 1` points. -/
theorem hammingBallCard_one (n : ℕ) : hammingBallCard 2 n 1 = n + 1 := by
  simp [hammingBallCard, sum_range_succ, add_comm]

/-- **Vasil'ev's theorem:** the Vasil'ev code of a perfect code is perfect. -/
theorem isPerfect_code (hC : IsPerfect C) : IsPerfect (code f C) := by
  obtain ⟨hd, hcov⟩ := hC
  have hd' : ∀ x ∈ code f C, ∀ y ∈ code f C, x ≠ y → 3 ≤ hammingDist x y := by
    intro x hx y hy hxy
    obtain ⟨⟨u, c⟩, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨⟨u', c'⟩, hp', rfl⟩ := mem_image.1 hy
    refine three_le_hammingDist hd (mem_product.1 hp).2 (mem_product.1 hp').2 fun h => hxy ?_
    rw [h]
  refine ⟨hd', fun x => ?_⟩
  have htile := PerfectParameters.card_mul_ball (e := 1) hd hcov
  rw [hammingBallCard_one] at htile
  have hcount := ClassicalCode.card_biUnion_hammingBall (α := ZMod 2) (t := 1) hd'
  rw [ZMod.card, Fintype.card_option, Fintype.card_sum, hammingBallCard_one, card_code] at hcount
  have huniv : ((code f C).biUnion fun x => univ.filter fun y => hammingDist x y ≤ 1) = univ := by
    refine eq_univ_of_card _ ?_
    rw [hcount, Fintype.card_fun, ZMod.card, Fintype.card_option, Fintype.card_sum]
    set n := Fintype.card ι
    calc 2 ^ n * #C * (n + n + 1 + 1) = 2 * 2 ^ n * (#C * (n + 1)) := by ring
      _ = 2 ^ (n + n + 1) := by rw [htile]; ring
  have hx : x ∈ (code f C).biUnion fun x => univ.filter fun y => hammingDist x y ≤ 1 := by
    rw [huniv]
    exact mem_univ x
  obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
  refine ⟨c, hc, ?_⟩
  rw [hammingDist_comm]
  exact (mem_filter.1 hxc).2

/-! ### Linearity -/

theorem zero_mem_code (h0 : (0 : ι → ZMod 2) ∈ C) (hf : f 0 = 0) : 0 ∈ code f C := by
  have : vas f 0 0 = 0 := by
    funext o
    rcases o with _ | i | i <;> simp [vas, hf]
  rw [← this]
  exact vas_mem_code 0 h0

omit [DecidableEq ι] in
/-- With `f = 0`, the construction is additive. -/
theorem vas_zero_add (u c u' c' : ι → ZMod 2) :
    vas 0 u c + vas 0 u' c' = vas 0 (u + u') (c + c') := by
  funext o
  rcases o with _ | i | i <;> simp [vas, par_add]
  ring

theorem add_mem_code_zero (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) :
    ∀ x ∈ code 0 C, ∀ y ∈ code 0 C, x + y ∈ code 0 C := by
  intro x hx y hy
  obtain ⟨⟨u, c⟩, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨⟨u', c'⟩, hp', rfl⟩ := mem_image.1 hy
  simp only
  rw [vas_zero_add]
  exact vas_mem_code _ (hadd c (mem_product.1 hp).2 c' (mem_product.1 hp').2)

/-- **Non-additive `f` give non-additive codes.** -/
theorem add_notMem {c c' : ι → ZMod 2} (h : f (c + c') ≠ f c + f c') :
    vas f 0 c + vas f 0 c' ∉ code f C := by
  intro hmem
  obtain ⟨⟨u, d⟩, -, he⟩ := mem_image.1 hmem
  simp only at he
  have hu : u = 0 := funext fun i => by
    have := congrFun he (some (Sum.inl i))
    simpa [vas] using this
  subst hu
  have hd : d = c + c' := funext fun i => by
    have := congrFun he (some (Sum.inr i))
    simpa [vas] using this
  subst hd
  have := congrFun he none
  simp only [vas, par_zero, zero_add, Pi.add_apply] at this
  exact h this

/-! ### Existence -/

/-- **Linear perfect codes of every length `2^r - 1`**, obtained by iterating the construction
with `f = 0` from the zero code of length `1`. -/
theorem exists_linear (r : ℕ) (hr : 1 ≤ r) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (V : Finset (κ → ZMod 2)),
      Fintype.card κ + 1 = 2 ^ r ∧ IsPerfect V ∧ (0 : κ → ZMod 2) ∈ V ∧
        ∀ x ∈ V, ∀ y ∈ V, x + y ∈ V := by
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨Unit, inferInstance, inferInstance, {0}, by simp, ⟨?_, fun x => ⟨0, by simp, ?_⟩⟩,
      by simp, by simp⟩
    · intro x hx y hy hxy
      simp only [mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · exact (hammingDist_le_card_fintype).trans_eq (by simp)
  | succ r hr ih =>
    obtain ⟨κ, _, _, V, hcard, hV, h0, hadd⟩ := ih
    refine ⟨Option (κ ⊕ κ), inferInstance, inferInstance, code 0 V, ?_, isPerfect_code hV,
      zero_mem_code h0 rfl, add_mem_code_zero hadd⟩
    rw [Fintype.card_option, Fintype.card_sum, pow_succ]
    omega

theorem two_mul_add_lt (m : ℕ) : 2 * (m + 4 + 1) < 2 ^ (m + 4) := by
  have := Nat.lt_two_pow_self (n := m)
  rw [pow_add]
  omega

/-- **Vasil'ev: nonlinear perfect codes.** For every `r ≥ 4` there is a perfect
single-error-correcting binary code of length `2^r - 1` that contains `0` but is not closed
under addition, hence is not linear (nor a translate of a linear code). -/
theorem exists_nonlinear (r : ℕ) (hr : 4 ≤ r) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (V : Finset (κ → ZMod 2)),
      Fintype.card κ + 1 = 2 ^ r ∧ IsPerfect V ∧ (0 : κ → ZMod 2) ∈ V ∧
        ∃ x ∈ V, ∃ y ∈ V, x + y ∉ V := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨κ, _, _, V, hcard, hV, h0, hadd⟩ := exists_linear s (by omega)
  -- `V` has at least two nonzero words
  have htile := PerfectParameters.card_mul_ball (e := 1) hV.1 hV.2
  rw [hammingBallCard_one, hcard] at htile
  have hthree : 2 < #V := by
    by_contra h
    push Not at h
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card κ = m + 4 := by
      refine ⟨Fintype.card κ - 4, ?_⟩
      have : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h1 : 2 ^ (m + 4) ≤ 2 * (m + 4 + 1) := by
      rw [← hm, ← htile, hcard]
      exact Nat.mul_le_mul_right _ h
    have := two_mul_add_lt m
    omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := one_lt_card.1 (show 1 < #(V.erase 0) by
    rw [card_erase_of_mem h0]
    omega)
  have hc₁0 := ne_of_mem_erase hc₁
  have hc₂0 := ne_of_mem_erase hc₂
  have hc₁V := mem_of_mem_erase hc₁
  have hc₂V := mem_of_mem_erase hc₂
  classical
  set f : (κ → ZMod 2) → ZMod 2 := fun c => if c = c₁ then 1 else 0
  have hf : f (c₁ + c₂) ≠ f c₁ + f c₂ := by
    have h1 : c₁ + c₂ ≠ c₁ := fun h => hc₂0 (by simpa using h)
    simp [f, h1, Ne.symm hne]
  refine ⟨Option (κ ⊕ κ), inferInstance, inferInstance, code f V, ?_, isPerfect_code hV,
    zero_mem_code h0 (by simp [f, Ne.symm hc₁0]), vas f 0 c₁, vas_mem_code 0 hc₁V,
    vas f 0 c₂, vas_mem_code 0 hc₂V, add_notMem hf⟩
  rw [Fintype.card_option, Fintype.card_sum, pow_succ]
  omega

end LinearCode.Vasilev
