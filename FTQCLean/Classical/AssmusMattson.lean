/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.GolayDesign
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The Assmus–Mattson theorem

Let `C` be a binary linear code of length `n` and minimum weight `≥ d`, and fix `t < d`. Suppose
the dual code has at most `d - t` distinct nonzero weights `≤ n - t`. Then for every weight `w`,
the supports of the dual codewords of weight `w` form a `t`-design: the number of such words whose
support contains a `t`-set `T` does not depend on `T` (`AssmusMattson.assmusMattson`).

**Orthogonal arrays** (`AssmusMattson.two_pow_mul_card_fiber`). If every nonzero word of `D^⊥`
has weight `> |R|`, the restriction `D → 𝔽₂^R` is onto: a vector of `𝔽₂^R` orthogonal to its
image extends by zero to a word of `D^⊥` of weight `≤ |R|`. So each pattern on `R` is taken by
exactly `|D| / 2^{|R|}` words of `D`.

**Binomial moments** (`AssmusMattson.two_pow_mul_sum_choose`). Apply this to `D = C^⊥` and
`R = T ∪ S` with `S` disjoint from `T`, `|T| + |S| < d`. Counting the pairs `(u, S)` with
`u ∈ C^⊥`, `u|_T = 0`, `S ⊆ supp u`, `|S| = j`:

`2^{t + j} ∑_{u ∈ C^⊥, u|_T = 0} C(wt u, j) = C(n - t, j) |C^⊥|`,

which does not depend on `T`.

**Uniqueness** (`AssmusMattson.eq_zero_of_sum_choose`). A function on a set `W` of `s` natural
numbers whose binomial moments `∑_w z_w C(w, i)` vanish for `i < s` is zero. Multiply by
`w - w₀` and use `w C(w, i) = (i + 1) C(w, i + 1) + i C(w, i)` to induct on `s`.

**The theorem.** The words of `C^⊥` vanishing on `T` have weight `0` (only the zero word) or one of
the at most `d - t` nonzero weights `≤ n - t`. Their binomial moments of order `< d - t` do not
depend on `T`, so their weight distribution `N_T(w)` does not either
(`AssmusMattson.N_eq`). The same holds for all smaller `|T|`. By inclusion–exclusion, the number
of weight-`w` words whose support contains `T` is `∑_{R ⊆ T} (-1)^{|R|} N_R(w)`, which depends
only on `|T|`.

**The extended Golay code** (`AssmusMattson.golay_design`). For a doubly-even self-dual
`[24, 12, 8]` code, the nonzero weights `≤ 19` are `8, 12, 16`, and `3 ≤ 8 - 5`, so the words of
every weight form `5`-designs. Double counting (`AssmusMattson.mul_choose_eq`) gives the
parameters: the dodecads form a `5-(24, 12, 48)` design (`AssmusMattson.golay_dodecads`) and the
weight-`16` words a `5-(24, 16, 78)` design (`AssmusMattson.golay_sixteen`).

## References

* E. F. Assmus and H. F. Mattson, *New 5-designs*, J. Combin. Theory 6 (1969).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 6, §8,
  Theorem 9.
-/

open Finset Module GolayDesign

namespace LinearCode.AssmusMattson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Orthogonal arrays -/

/-- Restriction of a word to a set of positions. -/
def restrict (R : Finset ι) (c : ι → ZMod 2) : R → ZMod 2 := fun x => c x

omit [DecidableEq ι] in
/-- **Restriction is onto** when the dual has no nonzero word of weight `≤ |R|`. -/
theorem restrict_surjective {D : LinearCode (ZMod 2) ι} {R : Finset ι}
    (hR : ∀ x ∈ D.dual, x ≠ 0 → #R < hammingNorm x) (a : R → ZMod 2) :
    ∃ c ∈ D, restrict R c = a := by
  classical
  set E : LinearCode (ZMod 2) R := D.map (LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val)
  have hbot : E.dual = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro b hb
    set u : ι → ZMod 2 := fun i => if h : i ∈ R then b ⟨i, h⟩ else 0 with hu
    have hsum : ∀ c : ι → ZMod 2, c ⬝ᵥ u = (fun x : R => c x) ⬝ᵥ b := by
      intro c
      simp only [dotProduct, hu]
      rw [← sum_subset (subset_univ R) fun i _ hi => by simp [hi], ← sum_attach R,
        univ_eq_attach]
      exact sum_congr rfl fun x _ => by simp [x.property]
    have humem : u ∈ D.dual := by
      rw [mem_dual]
      intro c hc
      rw [hsum]
      exact mem_dual.1 hb _ ⟨c, hc, rfl⟩
    have hu0 : u = 0 := by
      by_contra hne
      have h1 := hR u humem hne
      have h2 : hammingNorm u ≤ #R := by
        refine card_le_card fun i hi => ?_
        simp only [mem_filter, mem_univ, true_and] at hi
        by_contra hiR
        exact hi (by simp [hu, hiR])
      omega
    funext x
    have := congrFun hu0 x
    simpa [hu, x.property] using this
  have hfin := finrank_dual_add_finrank E
  rw [hbot, finrank_bot, zero_add] at hfin
  have htop : E = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [hfin, Module.finrank_fintype_fun_eq_card])
  have ha : a ∈ E := htop ▸ Submodule.mem_top
  obtain ⟨c, hc, hca⟩ := ha
  exact ⟨c, hc, hca⟩

/-- The words of `D` with a given restriction to `R`. -/
noncomputable def fiber (D : LinearCode (ZMod 2) ι) (R : Finset ι) (a : R → ZMod 2) :
    Finset (ι → ZMod 2) :=
  (words D).filter fun c => restrict R c = a

theorem card_fiber {D : LinearCode (ZMod 2) ι} {R : Finset ι}
    (hR : ∀ x ∈ D.dual, x ≠ 0 → #R < hammingNorm x) (a : R → ZMod 2) :
    #(fiber D R a) = #(fiber D R 0) := by
  obtain ⟨v, hv, hva⟩ := restrict_surjective hR a
  rw [fiber, card_filter_translate hv, fiber]
  congr 1
  refine filter_congr fun c _ => ?_
  rw [← hva]
  constructor
  · intro h
    funext x
    have := congrFun h x
    simp only [restrict, Pi.add_apply, add_eq_right] at this
    exact this
  · intro h
    funext x
    have := congrFun h x
    simp only [restrict, Pi.zero_apply] at this
    simp [restrict, this]

/-- **Orthogonal arrays.** If `D^⊥` has no nonzero word of weight `≤ |R|`, each pattern on `R`
is taken by exactly `|D| / 2^{|R|}` codewords. -/
theorem two_pow_mul_card_fiber {D : LinearCode (ZMod 2) ι} {R : Finset ι}
    (hR : ∀ x ∈ D.dual, x ≠ 0 → #R < hammingNorm x) (a : R → ZMod 2) :
    2 ^ #R * #(fiber D R a) = #(words D) := by
  have h := card_eq_sum_card_fiberwise (f := restrict R) (s := words D)
    (t := (univ : Finset (R → ZMod 2))) fun _ _ => mem_coe.2 (mem_univ _)
  have hb : ∀ b ∈ (univ : Finset (R → ZMod 2)),
      #((words D).filter fun c => restrict R c = b) = #(fiber D R a) :=
    fun b _ => (card_fiber hR b).trans (card_fiber hR a).symm
  rw [h, sum_congr rfl hb, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe,
    smul_eq_mul]

/-- The same, with the pattern given by a word. -/
theorem two_pow_mul_card_filter {D : LinearCode (ZMod 2) ι} {R : Finset ι}
    (hR : ∀ x ∈ D.dual, x ≠ 0 → #R < hammingNorm x) (a : ι → ZMod 2) :
    2 ^ #R * #((words D).filter fun c => ∀ i ∈ R, c i = a i) = #(words D) := by
  rw [← two_pow_mul_card_fiber hR (restrict R a), fiber]
  congr 2
  refine filter_congr fun c _ => ?_
  constructor
  · intro h
    funext x
    exact h x x.property
  · intro h i hi
    exact congrFun h ⟨i, hi⟩

/-! ### Binomial moments -/

/-- The words of `D` vanishing on `T`. -/
noncomputable def vanishing (D : LinearCode (ZMod 2) ι) (T : Finset ι) : Finset (ι → ZMod 2) :=
  (words D).filter fun u => ∀ i ∈ T, u i = 0

theorem mem_vanishing {D : LinearCode (ZMod 2) ι} {T : Finset ι} {u : ι → ZMod 2} :
    u ∈ vanishing D T ↔ u ∈ D ∧ ∀ i ∈ T, u i = 0 := by
  rw [vanishing, mem_filter, mem_words]

theorem supp_subset_compl {T : Finset ι} {u : ι → ZMod 2} (hu : ∀ i ∈ T, u i = 0) :
    supp u ⊆ univ \ T := by
  intro i hi
  simp only [supp, mem_filter, mem_univ, true_and] at hi
  simp only [mem_sdiff, mem_univ, true_and]
  exact fun hiT => hi (hu i hiT)

/-- **Binomial moments of a shortened dual.** If `D^⊥` has no nonzero word of weight
`≤ |T| + j`, then `2^{|T| + j} ∑_{u ∈ D, u|_T = 0} C(wt u, j) = C(n - |T|, j) |D|`. -/
theorem two_pow_mul_sum_choose {D : LinearCode (ZMod 2) ι} {T : Finset ι} {j : ℕ}
    (hR : ∀ x ∈ D.dual, x ≠ 0 → #T + j < hammingNorm x) :
    2 ^ (#T + j) * ∑ u ∈ vanishing D T, (hammingNorm u).choose j =
      (Fintype.card ι - #T).choose j * #(words D) := by
  set P := (univ \ T).powersetCard j with hP
  have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := vanishing D T) (t := P)
    (r := fun u S => S ⊆ supp u)
  simp only [bipartiteAbove, bipartiteBelow] at key
  have h1 : ∀ u ∈ vanishing D T, #(P.filter fun S => S ⊆ supp u) = (hammingNorm u).choose j := by
    intro u hu
    have hsub := supp_subset_compl (mem_vanishing.1 hu).2
    have : (P.filter fun S => S ⊆ supp u) = (supp u).powersetCard j := by
      ext S
      simp only [hP, mem_filter, mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hS⟩, hSu⟩
        exact ⟨hSu, hS⟩
      · rintro ⟨hSu, hS⟩
        exact ⟨⟨hSu.trans hsub, hS⟩, hSu⟩
    rw [this, card_powersetCard, card_supp]
  have h2 : ∀ S ∈ P, 2 ^ (#T + j) * #((vanishing D T).filter fun u => S ⊆ supp u) =
      #(words D) := by
    intro S hS
    rw [hP, mem_powersetCard, subset_sdiff] at hS
    have hcard : #(T ∪ S) = #T + j := by
      rw [card_union_of_disjoint hS.1.2.symm, hS.2]
    rw [← hcard]
    rw [← two_pow_mul_card_filter (R := T ∪ S) (by rwa [hcard])
      (fun i => if i ∈ S then 1 else 0)]
    congr 2
    ext u
    simp only [vanishing, mem_filter, mem_union]
    constructor
    · rintro ⟨⟨hu, hT⟩, hSu⟩
      refine ⟨hu, fun i hi => ?_⟩
      rcases hi with hi | hi
      · have : i ∉ S := fun h => disjoint_left.1 hS.1.2 h hi
        simp [this, hT i hi]
      · have := hSu hi
        simp only [supp, mem_filter, mem_univ, true_and] at this
        simp [hi, F2.eq_one_of_ne_zero this]
    · rintro ⟨hu, h⟩
      refine ⟨⟨hu, fun i hi => ?_⟩, fun i hi => ?_⟩
      · have : i ∉ S := fun h => disjoint_left.1 hS.1.2 h hi
        simpa [this] using h i (Or.inl hi)
      · have := h i (Or.inr hi)
        simp only [hi, ite_true] at this
        simp [supp, this]
  rw [sum_congr rfl fun u hu => (h1 u hu).symm, key, mul_sum,
    sum_congr rfl h2, sum_const, hP, card_powersetCard, card_sdiff_of_subset (subset_univ _),
    card_univ, smul_eq_mul]

/-! ### Uniqueness from binomial moments -/

/-- A function on a set `W` of `s` naturals whose binomial moments of order `< s` vanish is
zero on `W`. -/
theorem eq_zero_of_sum_choose {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (W : Finset ℕ) :
    ∀ z : ℕ → R, (∀ i < #W, ∑ w ∈ W, z w * (w.choose i : R) = 0) → ∀ w ∈ W, z w = 0 := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert a W haW ih =>
    intro z hz
    have hz' : ∀ i < #W, ∑ w ∈ W, (z w * ((w : R) - a)) * (w.choose i : R) = 0 := by
      intro i hi
      have hrec : ∀ w : ℕ, ((w : R) - a) * (w.choose i : R) =
          (i + 1) * (w.choose (i + 1) : R) + ((i : R) - a) * (w.choose i : R) := by
        intro w
        have h := Nat.choose_succ_right_eq w i
        rcases le_or_gt i w with hiw | hiw
        · have : ((w - i : ℕ) : R) = w - i := Nat.cast_sub hiw
          have h' : ((w.choose (i + 1) * (i + 1) : ℕ) : R) = ((w.choose i * (w - i) : ℕ) : R) :=
            congrArg _ h
          push_cast [this] at h'
          linear_combination (-1 : R) * h'
        · rw [Nat.choose_eq_zero_of_lt hiw, Nat.choose_eq_zero_of_lt (by omega)]
          simp
      have h1 := hz (i + 1) (by rw [card_insert_of_notMem haW]; omega)
      have h0 := hz i (by rw [card_insert_of_notMem haW]; omega)
      rw [sum_insert haW] at h1 h0
      have : ∑ w ∈ insert a W, (z w * ((w : R) - a)) * (w.choose i : R) = 0 := by
        simp_rw [mul_assoc, hrec, mul_add, sum_add_distrib]
        rw [sum_insert haW, sum_insert haW]
        have e1 : ∑ w ∈ W, z w * ((i + 1) * (w.choose (i + 1) : R)) =
            (i + 1) * ∑ w ∈ W, z w * (w.choose (i + 1) : R) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        have e2 : ∑ w ∈ W, z w * (((i : R) - a) * (w.choose i : R)) =
            ((i : R) - a) * ∑ w ∈ W, z w * (w.choose i : R) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [e1, e2]
        linear_combination (↑i + 1) * h1 + ((i : R) - a) * h0
      rwa [sum_insert haW, sub_self, mul_zero, zero_mul, zero_add] at this
    have hW := ih _ hz'
    have hzW : ∀ w ∈ W, z w = 0 := by
      intro w hw
      have h := hW w hw
      have hne : (w : R) - a ≠ 0 := by
        rw [sub_ne_zero, Ne, Nat.cast_inj]
        rintro rfl
        exact haW hw
      exact (mul_eq_zero.1 h).resolve_right hne
    intro w hw
    rcases mem_insert.1 hw with rfl | hw
    · have h0 := hz 0 (by rw [card_insert_of_notMem haW]; omega)
      rw [sum_insert haW, sum_eq_zero fun w hw => by rw [hzW w hw, zero_mul]] at h0
      simpa using h0
    · exact hzW w hw

/-- **Delsarte's moment argument.** Let `c` be a function on a finite set with a weight `N` that
vanishes only at `u₀`. If `c` is supported on `u₀` and on the points with weight in `W`, and its
binomial moments of order at most `|W|` vanish, then `c u₀ = 0`. -/
theorem eq_zero_of_sum_mul_choose {R U : Type*} [CommRing R] [IsDomain R] [CharZero R] [Fintype U]
    {N : U → ℕ} {u₀ : U} (h₀ : ∀ u, N u = 0 ↔ u = u₀) (c : U → R) {W : Finset ℕ} (hW : 0 ∉ W)
    (hc : ∀ u, u ≠ u₀ → c u ≠ 0 → N u ∈ W)
    (h : ∀ i ≤ #W, ∑ u, c u * ((N u).choose i : R) = 0) : c u₀ = 0 := by
  classical
  have := eq_zero_of_sum_choose (insert 0 W) (fun w => ∑ u with N u = w, c u) (fun i hi => ?_) 0
    (mem_insert_self _ _)
  · rwa [show (univ.filter fun u => N u = 0) = {u₀} by ext; simp [h₀], sum_singleton] at this
  · rw [card_insert_of_notMem hW] at hi
    rw [← h i (Nat.lt_succ_iff.1 hi)]
    simp only [sum_filter, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_ite_eq]
    split_ifs with hu
    · rfl
    · rw [mem_insert, not_or, h₀] at hu
      rw [not_not.1 fun h => hu.2 (hc u hu.1 h), zero_mul]

/-! ### The Assmus–Mattson theorem -/

/-- The weight distribution of the words of `D` vanishing on `T`. -/
noncomputable def N (D : LinearCode (ZMod 2) ι) (T : Finset ι) (w : ℕ) : ℕ :=
  #((vanishing D T).filter fun u => hammingNorm u = w)

/-- The nonzero weights `≤ n - m` of `D`. -/
noncomputable def lowWeights (D : LinearCode (ZMod 2) ι) (m : ℕ) : Finset ℕ :=
  ((words D).filter fun u => u ≠ 0 ∧ hammingNorm u ≤ Fintype.card ι - m).image hammingNorm

theorem N_zero (D : LinearCode (ZMod 2) ι) (T : Finset ι) : N D T 0 = 1 := by
  rw [N, card_eq_one]
  refine ⟨0, ?_⟩
  ext u
  simp only [mem_filter, mem_vanishing, mem_singleton, hammingNorm_eq_zero]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨⟨D.zero_mem, fun _ _ => rfl⟩, rfl⟩

theorem N_eq_zero {D : LinearCode (ZMod 2) ι} {T : Finset ι} {w : ℕ} (hw0 : w ≠ 0)
    (hw : w ∉ lowWeights D #T) : N D T w = 0 := by
  rw [N, card_eq_zero, filter_eq_empty_iff]
  intro u hu huw
  apply hw
  rw [lowWeights, mem_image]
  refine ⟨u, ?_, huw⟩
  have hu' := mem_vanishing.1 hu
  rw [mem_filter, mem_words]
  refine ⟨hu'.1, fun h => hw0 (by rw [← huw, h, hammingNorm_zero]), ?_⟩
  have := card_le_card (supp_subset_compl hu'.2)
  rwa [card_supp, card_sdiff_of_subset (subset_univ _), card_univ] at this

theorem sum_N (D : LinearCode (ZMod 2) ι) (T : Finset ι) (f : ℕ → ℕ) :
    ∑ u ∈ vanishing D T, f (hammingNorm u) =
      ∑ w ∈ range (Fintype.card ι + 1), N D T w * f w := by
  rw [← sum_fiberwise_of_maps_to (g := hammingNorm) (t := range (Fintype.card ι + 1))
    fun u _ => mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)]
  refine sum_congr rfl fun w _ => ?_
  rw [N, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]

/-- **The weight distribution of the shortened dual does not depend on `T`.** -/
theorem N_eq {C : LinearCode (ZMod 2) ι} {d : ℕ} (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    {T T' : Finset ι} (hTT' : #T = #T') (hW : #(lowWeights C.dual #T) + #T ≤ d) (w : ℕ) :
    N C.dual T w = N C.dual T' w := by
  set W := lowWeights C.dual #T
  have hd' : ∀ j, j < #W → ∀ x ∈ C.dual.dual, x ≠ 0 → #T + j < hammingNorm x := by
    intro j hj x hx hne
    rw [dual_dual] at hx
    have := hd x hx hne
    omega
  set z : ℕ → ℤ := fun w => (N C.dual T w : ℤ) - N C.dual T' w with hz
  have hzout : ∀ w ∉ W, z w = 0 := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp [hz, N_zero]
    · rw [hz]
      simp only
      rw [N_eq_zero hw0 hw, N_eq_zero hw0 (hTT' ▸ hw), sub_self]
  have hmom : ∀ i < #W, ∑ w ∈ W, z w * (w.choose i : ℤ) = 0 := by
    intro i hi
    have h1 := two_pow_mul_sum_choose (D := C.dual) (T := T) (hd' i hi)
    have h2 := two_pow_mul_sum_choose (D := C.dual) (T := T') (hTT' ▸ hd' i hi)
    rw [sum_N C.dual T (fun w => w.choose i)] at h1
    rw [sum_N C.dual T' (fun w => w.choose i)] at h2
    rw [← hTT'] at h2
    have hWsub : W ⊆ range (Fintype.card ι + 1) := by
      intro w hw
      simp only [W, lowWeights, mem_image, mem_filter] at hw
      obtain ⟨u, _, rfl⟩ := hw
      exact mem_range.2 (Nat.lt_succ_of_le hammingNorm_le_card_fintype)
    rw [sum_subset hWsub fun w _ hw => by rw [hzout w hw, zero_mul]]
    have h3 : (2 : ℤ) ^ (#T + i) * ∑ w ∈ range (Fintype.card ι + 1),
        z w * (w.choose i : ℤ) = 0 := by
      have e1 := congrArg (Nat.cast : ℕ → ℤ) h1
      have e2 := congrArg (Nat.cast : ℕ → ℤ) h2
      push_cast at e1 e2
      simp only [hz, sub_mul, sum_sub_distrib, mul_sub]
      linear_combination e1 - e2
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ two_ne_zero)
  have := eq_zero_of_sum_choose W z hmom
  have hzw : z w = 0 := by
    by_cases hw : w ∈ W
    · exact this w hw
    · exact hzout w hw
  simp only [hz, sub_eq_zero, Nat.cast_inj] at hzw
  exact hzw

/-- The number of nonzero weights grows by at most one when `m` drops by one. -/
theorem card_lowWeights_le (D : LinearCode (ZMod 2) ι) {m t : ℕ} (hmt : m ≤ t) :
    #(lowWeights D m) ≤ #(lowWeights D t) + (t - m) := by
  have hsub : lowWeights D m ⊆ lowWeights D t ∪
      Ioc (Fintype.card ι - t) (Fintype.card ι - m) := by
    intro w hw
    simp only [lowWeights, mem_image, mem_filter] at hw
    obtain ⟨u, ⟨hu, hne, hle⟩, rfl⟩ := hw
    rw [mem_union]
    by_cases h : hammingNorm u ≤ Fintype.card ι - t
    · left
      simp only [lowWeights, mem_image, mem_filter]
      exact ⟨u, ⟨hu, hne, h⟩, rfl⟩
    · right
      rw [mem_Ioc]
      omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ioc]
  omega

/-- The words of `D` of weight `w` whose support contains `T`. -/
noncomputable def through (D : LinearCode (ZMod 2) ι) (w : ℕ) (T : Finset ι) : ℕ :=
  #((words D).filter fun u => hammingNorm u = w ∧ T ⊆ supp u)

/-- **Inclusion–exclusion.** -/
theorem through_eq_sum (D : LinearCode (ZMod 2) ι) (w : ℕ) (T : Finset ι) :
    (through D w T : ℤ) = ∑ R ∈ T.powerset, (-1) ^ #R * (N D R w : ℤ) := by
  have hN : ∀ R : Finset ι, (N D R w : ℤ) = ∑ u ∈ (words D).filter (hammingNorm · = w),
      if ∀ i ∈ R, u i = 0 then 1 else 0 := by
    intro R
    rw [sum_boole, N, vanishing, filter_filter, filter_filter]
    congr 2
    exact filter_congr fun u _ => and_comm
  simp_rw [hN, mul_sum]
  rw [sum_comm, through, ← filter_filter, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hpow : (T.powerset.filter fun R => ∀ i ∈ R, u i = 0) =
      (T.filter fun i => u i = 0).powerset := by
    ext R
    simp only [mem_filter, mem_powerset, subset_iff]
    constructor
    · rintro ⟨hRT, hR⟩ i hi
      exact ⟨hRT hi, hR i hi⟩
    · intro h
      exact ⟨fun i hi => (h hi).1, fun i hi => (h hi).2⟩
  rw [hpow, sum_powerset_neg_one_pow_card]
  have : (T.filter fun i => u i = 0) = ∅ ↔ T ⊆ supp u := by
    rw [filter_eq_empty_iff]
    simp [subset_iff, supp]
  by_cases h : T ⊆ supp u
  · simp [this.2 h, h]
  · have h2 : ¬ (T.filter fun i => u i = 0) = ∅ := fun h' => h (this.1 h')
    simp [h2, h]

/-- **The Assmus–Mattson theorem.** Let `C` have minimum weight `≥ d`, and suppose `C^⊥` has at
most `d - t` nonzero weights `≤ n - t`. Then for every `w`, the number of weight-`w` words of
`C^⊥` whose support contains a `t`-set `T` does not depend on `T`: their supports form a
`t`-design. -/
theorem assmusMattson {C : LinearCode (ZMod 2) ι} {d t : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hW : #(lowWeights C.dual t) + t ≤ d) (w : ℕ)
    {T T' : Finset ι} (hT : #T = t) (hT' : #T' = t) :
    through C.dual w T = through C.dual w T' := by
  have hNeq : ∀ R R' : Finset ι, #R = #R' → #R ≤ t → N C.dual R w = N C.dual R' w := by
    intro R R' hRR' hRt
    refine N_eq hd hRR' ?_ w
    have := card_lowWeights_le C.dual hRt
    omega
  have hrep : ∀ k ≤ t, ∃ R : Finset ι, #R = k := by
    intro k hk
    obtain ⟨R, -, hR⟩ := exists_subset_card_eq (n := k) (s := (univ : Finset ι))
      (by rw [card_univ]; exact hk.trans (hT ▸ card_le_univ T))
    exact ⟨R, hR⟩
  classical
  let g : ℕ → ℤ := fun k => if h : k ≤ t then (-1) ^ k * (N C.dual (hrep k h).choose w : ℤ)
    else 0
  have hg : ∀ S : Finset ι, #S = t → ∀ R ∈ S.powerset,
      (-1) ^ #R * (N C.dual R w : ℤ) = g #R := by
    intro S hS R hR
    have hRt : #R ≤ t := hS ▸ card_le_card (mem_powerset.1 hR)
    simp only [g, hRt, ↓reduceDIte]
    rw [hNeq R _ (hrep #R hRt).choose_spec.symm hRt]
  have e : ∀ S : Finset ι, #S = t → (through C.dual w S : ℤ) =
      ∑ m ∈ range (t + 1), t.choose m • g m := by
    intro S hS
    rw [through_eq_sum, sum_congr rfl (hg S hS), sum_powerset_apply_card, hS]
  have := (e T hT).trans (e T' hT').symm
  exact_mod_cast this

/-- **Double counting the design.** If every `t`-set lies in `λ` supports of weight-`w` words,
then `λ C(n, t) = A_w C(w, t)`. -/
theorem mul_choose_eq {D : LinearCode (ZMod 2) ι} {w t lam : ℕ}
    (h : ∀ T : Finset ι, #T = t → through D w T = lam) :
    lam * (Fintype.card ι).choose t = A D w * w.choose t := by
  have key := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (words D).filter fun u => hammingNorm u = w) (t := (univ : Finset ι).powersetCard t)
    (r := fun u T => T ⊆ supp u)
  simp only [bipartiteAbove, bipartiteBelow] at key
  have h1 : ∀ u ∈ (words D).filter (fun u => hammingNorm u = w),
      #(((univ : Finset ι).powersetCard t).filter fun T => T ⊆ supp u) = w.choose t := by
    intro u hu
    have : (((univ : Finset ι).powersetCard t).filter fun T => T ⊆ supp u) =
        (supp u).powersetCard t := by
      ext T
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    rw [this, card_powersetCard, card_supp, (mem_filter.1 hu).2]
  have h2 : ∀ T ∈ (univ : Finset ι).powersetCard t,
      #(((words D).filter fun u => hammingNorm u = w).filter fun u => T ⊆ supp u) = lam := by
    intro T hT
    rw [← h T (mem_powersetCard.1 hT).2, through, filter_filter]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, card_powersetCard, card_univ,
    smul_eq_mul, smul_eq_mul] at key
  rw [A, mul_comm lam, key]

/-! ### The extended Golay code -/

section Golay

variable {C : LinearCode (ZMod 2) ι} (h24 : Fintype.card ι = 24)
  (hk : finrank (ZMod 2) C = 12) (hsd : C.IsSelfDual) (h4 : ∀ x ∈ C, 4 ∣ hammingNorm x)
  (h8 : ∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x)

include h24 hsd h4 h8 in
/-- **The words of each weight of the extended Golay code form a `5`-design.** -/
theorem golay_design (w : ℕ) {T T' : Finset ι} (hT : #T = 5) (hT' : #T' = 5) :
    through C w T = through C w T' := by
  have hdual : C.dual = C := hsd
  have hW : lowWeights C.dual 5 ⊆ {8, 12, 16} := by
    intro v hv
    simp only [lowWeights, mem_image, mem_filter, mem_words, hdual] at hv
    obtain ⟨u, ⟨hu, hne, hle⟩, rfl⟩ := hv
    have := weight_mem h24 hsd h4 h8 hu
    simp only [mem_insert, mem_singleton]
    rw [h24] at hle
    have h0 : hammingNorm u ≠ 0 := by rwa [Ne, hammingNorm_eq_zero]
    simp only [mem_insert, mem_singleton] at this
    omega
  have hcard : #(lowWeights C.dual 5) + 5 ≤ 8 := by
    have := card_le_card hW
    have h3 : #({8, 12, 16} : Finset ℕ) = 3 := by decide
    omega
  have := assmusMattson h8 hcard w hT hT'
  rwa [hdual] at this

include h24 hk hsd h4 h8 in
/-- The dodecads of the extended Golay code form a `5-(24, 12, 48)` design. -/
theorem golay_dodecads (T : Finset ι) (hT : #T = 5) : through C 12 T = 48 := by
  obtain ⟨T₀, -, hT₀⟩ := exists_subset_card_eq (n := 5) (s := (univ : Finset ι))
    (by rw [card_univ, h24]; omega)
  have hall : ∀ S : Finset ι, #S = 5 → through C 12 S = through C 12 T₀ :=
    fun S hS => golay_design h24 hsd h4 h8 12 hS hT₀
  have := mul_choose_eq hall
  rw [card_dodecads h24 hk hsd h4 h8, h24] at this
  have hc1 : (24 : ℕ).choose 5 = 42504 := by decide
  have hc2 : (12 : ℕ).choose 5 = 792 := by decide
  rw [hc1, hc2] at this
  rw [hall T hT]
  omega

include h24 hk hsd h4 h8 in
/-- The weight-`16` words of the extended Golay code form a `5-(24, 16, 78)` design. -/
theorem golay_sixteen (T : Finset ι) (hT : #T = 5) : through C 16 T = 78 := by
  obtain ⟨T₀, -, hT₀⟩ := exists_subset_card_eq (n := 5) (s := (univ : Finset ι))
    (by rw [card_univ, h24]; omega)
  have hall : ∀ S : Finset ι, #S = 5 → through C 16 S = through C 16 T₀ :=
    fun S hS => golay_design h24 hsd h4 h8 16 hS hT₀
  have := mul_choose_eq hall
  rw [A_sixteen h24 hsd h4, card_octads h24 hk hsd h4 h8, h24] at this
  have hc1 : (24 : ℕ).choose 5 = 42504 := by decide
  have hc2 : (16 : ℕ).choose 5 = 4368 := by decide
  rw [hc1, hc2] at this
  rw [hall T hT]
  omega

end Golay

end LinearCode.AssmusMattson
