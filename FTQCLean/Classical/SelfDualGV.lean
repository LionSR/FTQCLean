/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.MassFormula
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy

/-!
# Self-dual codes meet the Gilbert–Varshamov bound

Let `n = 2m` with `m ≥ 2`. Every word `v ∉ {0, 𝟙}` of even weight lies in exactly
`∏_{i=1}^{m-2} (2^i + 1)` binary self-dual codes of length `n`
(`LinearCode.MassFormula.card_selfDual_mem`). This is the fraction `1 / (2^{m-1} + 1)` of all
of them (`LinearCode.MassFormula.card_selfDual_eq_mul`). Words of odd weight lie in none.

Averaging over all self-dual codes then gives the **Gilbert–Varshamov bound for self-dual codes**
(`LinearCode.MassFormula.exists_selfDual_le_hammingNorm`): if there are at most `2^{m-1}` nonzero
words of even weight `< d`, with `d ≤ n`, some self-dual code has minimum distance at least `d`.
In entropy form
(`LinearCode.MassFormula.exists_selfDual_of_entropy`): if `2t ≤ n` and
`exp (n H(t / n)) ≤ 2^{m-1}` (natural-unit binary entropy `H`), some self-dual code has minimum
distance greater than `t`; so self-dual codes of relative distance `δ` exist for all large
`n` whenever `H(δ) < (log 2) / 2`, matching the Gilbert–Varshamov bound at rate `1/2`.

The count of codes containing `v` uses the sequences of `LinearCode.MassFormula` that start
with `v`: they extend `𝟙, v` instead of `𝟙`.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 19, §6,
  Theorem 21 and Corollary 22.
* V. Pless and N. J. A. Sloane, *On the classification and enumeration of self-dual codes*,
  J. Combin. Theory Ser. A 18 (1975).
-/

open Finset Module

namespace LinearCode.MassFormula

variable {ι : Type*} [Fintype ι]

/-- Over `𝔽₂`, `𝟙 · x` is the parity of the weight of `x`. -/
theorem one_dotProduct (x : ι → ZMod 2) : (1 : ι → ZMod 2) ⬝ᵥ x = (hammingNorm x : ZMod 2) := by
  classical
  simp only [dotProduct, Pi.one_apply, one_mul, hammingNorm, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have key : ∀ a : ZMod 2, a = ((if a ≠ 0 then 1 else 0 : ℕ) : ZMod 2) := by decide
  exact key _

theorem one_dotProduct_eq_zero_iff (x : ι → ZMod 2) :
    (1 : ι → ZMod 2) ⬝ᵥ x = 0 ↔ Even (hammingNorm x) := by
  rw [one_dotProduct, ZMod.natCast_eq_zero_iff_even]

theorem hammingNorm_one : hammingNorm (1 : ι → ZMod 2) = Fintype.card ι := by
  classical
  simp [hammingNorm]

theorem eq_one_of_hammingNorm_eq {v : ι → ZMod 2} (h : hammingNorm v = Fintype.card ι) :
    v = 1 := by
  classical
  rw [hammingNorm, ← card_univ, card_filter_eq_iff] at h
  funext i
  have := h i (mem_univ i)
  have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact key _ this

/-- The sequence `v` of length one is good iff `v` is an even word of `U` other than `0, 𝟙`. -/
theorem good_cons_zero (U : LinearCode (ZMod 2) ι) (hU : (1 : ι → ZMod 2) ∈ U)
    (hn : Even (Fintype.card ι)) [Nonempty ι] {v : ι → ZMod 2} (hvU : v ∈ U)
    (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hve : (1 : ι → ZMod 2) ⬝ᵥ v = 0) (t : Fin 0 → ι → ZMod 2) :
    Good U (Fin.cons v t : Fin 1 → ι → ZMod 2) := by
  have hst : (Fin.cons v t : Fin 1 → ι → ZMod 2) = Fin.snoc t v := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have hr : Set.range (Fin.cons 1 t : Fin 1 → ι → ZMod 2) = {1} := by
    rw [Fin.range_cons, Set.range_eq_empty, insert_empty_eq]
  rw [hst, good_snoc_iff]
  refine ⟨good_zero U hU hn t, hvU, ?_, ?_⟩
  · rw [span1, hr, mem_dual_span]
    simpa using hve
  · rw [span1, hr, Submodule.mem_span_singleton]
    rintro ⟨a, rfl⟩
    have key : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    obtain rfl | rfl := key a
    · exact hv0 (zero_smul _ _)
    · exact hv1 (one_smul _ _)

open scoped Classical in
/-- Sequences starting with `v`, in the whole space. -/
theorem card_cons_top {m : ℕ} [Nonempty ι] (hn : Fintype.card ι = 2 * m) {v : ι → ZMod 2}
    (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hve : (1 : ι → ZMod 2) ⬝ᵥ v = 0) (r : ℕ) :
    #(univ.filter fun t : Fin r → ι → ZMod 2 => Good ⊤ (Fin.cons v t)) =
      ∏ j ∈ range r, (2 ^ (2 * m - (j + 2)) - 2 ^ (j + 2)) := by
  induction r with
  | zero =>
    rw [filter_true_of_mem fun t _ => good_cons_zero ⊤ Submodule.mem_top ⟨m, by omega⟩
      Submodule.mem_top hv0 hv1 hve t, card_univ, Fintype.card_unique, prod_range_zero]
  | succ r ih =>
    rw [card_succ_of_snoc _ _ (fun t w => w ∈ (⊤ : LinearCode (ZMod 2) ι) ∧
        w ∈ (span1 (Fin.cons v t)).dual ∧ w ∉ span1 (Fin.cons v t))
      (fun t w => by rw [Fin.cons_snoc_eq_snoc_cons, good_snoc_iff]) _ fun t ht => ?_, ih,
      prod_range_succ]
    have h := card_ext (W := (span1 (Fin.cons v t)).dual) ht (fun w => by simp) ht.2.2
    have hf : finrank (ZMod 2) (span1 (Fin.cons v t)).dual = 2 * m - (r + 2) := by
      have := finrank_dual_add_finrank (span1 (Fin.cons v t))
      rw [finrank_span1 ht, hn] at this
      omega
    rw [hf, show r + 1 + 1 = r + 2 from rfl] at h
    convert h

open scoped Classical in
/-- Sequences starting with `v`, inside a self-dual code containing `v`. -/
theorem card_cons_selfDual {m : ℕ} [Nonempty ι] (hn : Fintype.card ι = 2 * m)
    {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) {v : ι → ZMod 2} (hvC : v ∈ C)
    (hv0 : v ≠ 0) (hv1 : v ≠ 1) (r : ℕ) :
    #(univ.filter fun t : Fin r → ι → ZMod 2 => Good C (Fin.cons v t)) =
      ∏ j ∈ range r, (2 ^ m - 2 ^ (j + 2)) := by
  have hve : (1 : ι → ZMod 2) ⬝ᵥ v = 0 := by
    rw [← hC] at hvC
    exact mem_dual.1 hvC 1 (one_mem_of_isSelfDual hC)
  induction r with
  | zero =>
    rw [filter_true_of_mem fun t _ => good_cons_zero C (one_mem_of_isSelfDual hC) ⟨m, by omega⟩
      hvC hv0 hv1 hve t, card_univ, Fintype.card_unique, prod_range_zero]
  | succ r ih =>
    rw [card_succ_of_snoc _ _ (fun t w => w ∈ C ∧
        w ∈ (span1 (Fin.cons v t)).dual ∧ w ∉ span1 (Fin.cons v t))
      (fun t w => by rw [Fin.cons_snoc_eq_snoc_cons, good_snoc_iff]) _ fun t ht => ?_, ih,
      prod_range_succ]
    have hle : C ≤ (span1 (Fin.cons v t)).dual := by
      have := dual_anti ht.2.1
      rwa [hC] at this
    have h := card_ext (W := C) ht (fun w => ⟨fun h => h.1, fun h => ⟨h, hle h⟩⟩) ht.2.1
    rw [finrank_of_isSelfDual hn hC, show r + 1 + 1 = r + 2 from rfl] at h
    convert h

omit [Fintype ι] in
/-- The word `v` lies in the span of any good sequence starting with `v`. -/
theorem mem_span1_cons {j : ℕ} (v : ι → ZMod 2) (t : Fin j → ι → ZMod 2) :
    v ∈ span1 (Fin.cons v t) :=
  Submodule.subset_span ⟨1, rfl⟩

theorem factor_eq' {m j : ℕ} (hj : j + 2 < m) :
    (2 ^ m - 2 ^ (j + 2)) * (2 ^ (m - 2 - j) + 1) = 2 ^ (2 * m - (j + 2)) - 2 ^ (j + 2) := by
  obtain ⟨b, rfl⟩ : ∃ b, m = j + 2 + b := ⟨m - (j + 2), by omega⟩
  have e1 : j + 2 + b - 2 - j = b := by omega
  have e2 : 2 * (j + 2 + b) - (j + 2) = j + 2 + 2 * b := by omega
  rw [e1, e2]
  have h1 : 2 ^ (j + 2) ≤ 2 ^ (j + 2 + b) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ (j + 2) ≤ 2 ^ (j + 2 + 2 * b) := Nat.pow_le_pow_right two_pos (by omega)
  zify [h1, h2]
  ring

/-- **Self-dual codes through a given word.** An even word `v ∉ {0, 𝟙}` lies in exactly
`∏_{i=1}^{m-2} (2^i + 1)` binary self-dual codes of length `2m`. -/
theorem card_selfDual_mem {m : ℕ} (hn : Fintype.card ι = 2 * m) {v : ι → ZMod 2}
    (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hve : (1 : ι → ZMod 2) ⬝ᵥ v = 0) :
    Nat.card {C : LinearCode (ZMod 2) ι // C.IsSelfDual ∧ v ∈ C} =
      ∏ i ∈ range (m - 2), (2 ^ (i + 1) + 1) := by
  classical
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv0 (Subsingleton.elim _ _)
  have hm : 2 ≤ m := by
    have h1 : 0 < hammingNorm v := hammingNorm_pos_iff.2 hv0
    have h2 : hammingNorm v ≠ Fintype.card ι := fun h => hv1 (eq_one_of_hammingNorm_eq h)
    have h4 : hammingNorm v ≤ Fintype.card ι := hammingNorm_le_card_fintype
    obtain ⟨k, hk⟩ := (one_dotProduct_eq_zero_iff v).1 hve
    omega
  have : Finite (LinearCode (ZMod 2) ι) :=
    Finite.of_injective (fun C : LinearCode (ZMod 2) ι => (C : Set (ι → ZMod 2)))
      SetLike.coe_injective
  let := Fintype.ofFinite {C : LinearCode (ZMod 2) ι // C.IsSelfDual}
  let := Fintype.ofFinite {C : LinearCode (ZMod 2) ι // C.IsSelfDual ∧ v ∈ C}
  -- double count the sequences starting with `v` of length `m - 1`
  have hsum : #(univ.filter fun t : Fin (m - 2) → ι → ZMod 2 => Good ⊤ (Fin.cons v t)) =
      ∑ C : {C : LinearCode (ZMod 2) ι // C.IsSelfDual},
        #(univ.filter fun t : Fin (m - 2) → ι → ZMod 2 => Good C.val (Fin.cons v t)) := by
    rw [← card_sigma]
    symm
    have hspan : ∀ t : Fin (m - 2) → ι → ZMod 2, Good ⊤ (Fin.cons v t) →
        (span1 (Fin.cons v t)).IsSelfDual := by
      intro t ht
      refine isSelfDual_of_le_dual ht.2.2 ?_
      rw [finrank_span1 ht, hn]
      omega
    refine card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨C, t⟩ hp
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp ⊢
      exact ⟨hp.1, le_top, hp.2.2⟩
    · rintro ⟨C, t⟩ hp ⟨C', t'⟩ hp' (h : t = t')
      subst h
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp hp'
      have key : ∀ D : {C : LinearCode (ZMod 2) ι // C.IsSelfDual}, Good D.val (Fin.cons v t) →
          span1 (Fin.cons v t) = D.val :=
        fun D hD => Submodule.eq_of_le_of_finrank_eq hD.2.1 (by
          rw [finrank_span1 hD, finrank_of_isSelfDual hn D.property]
          omega)
      have : C = C' := Subtype.ext ((key C hp).symm.trans (key C' hp'))
      subst this
      rfl
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      exact ⟨⟨⟨span1 (Fin.cons v t), hspan t ht⟩, t⟩, by
        simp only [mem_sigma, mem_univ, mem_filter, true_and]
        exact ⟨ht.1, le_rfl, ht.2.2⟩, rfl⟩
  -- the codes not containing `v` contribute nothing
  have hterm : ∀ C : {C : LinearCode (ZMod 2) ι // C.IsSelfDual},
      #(univ.filter fun t : Fin (m - 2) → ι → ZMod 2 => Good C.val (Fin.cons v t)) =
        if v ∈ C.val then ∏ j ∈ range (m - 2), (2 ^ m - 2 ^ (j + 2)) else 0 := by
    intro C
    split_ifs with hvC
    · exact card_cons_selfDual hn C.property hvC hv0 hv1 (m - 2)
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro t _ ht
      exact hvC (ht.2.1 (mem_span1_cons v t))
  rw [sum_congr rfl fun C _ => hterm C, ← sum_filter, sum_const, smul_eq_mul,
    card_cons_top hn hv0 hv1 hve] at hsum
  have hcard : Nat.card {C : LinearCode (ZMod 2) ι // C.IsSelfDual ∧ v ∈ C} =
      #(univ.filter fun C : {C : LinearCode (ZMod 2) ι // C.IsSelfDual} => v ∈ C.val) := by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcard]
  have hfac : ∏ j ∈ range (m - 2), (2 ^ (2 * m - (j + 2)) - 2 ^ (j + 2)) =
      (∏ j ∈ range (m - 2), (2 ^ m - 2 ^ (j + 2))) *
        ∏ j ∈ range (m - 2), (2 ^ (m - 2 - j) + 1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => (factor_eq' ?_).symm
    rw [mem_range] at hj
    omega
  have hpos : 0 < ∏ j ∈ range (m - 2), (2 ^ m - 2 ^ (j + 2)) := by
    refine prod_pos fun j hj => ?_
    rw [mem_range] at hj
    have : 2 ^ (j + 2) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  rw [hfac, mul_comm] at hsum
  have := Nat.eq_of_mul_eq_mul_right hpos hsum
  rw [← this, ← prod_range_reflect (fun i => 2 ^ (i + 1) + 1) (m - 2)]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  congr 2
  omega

/-- Self-dual codes through a fixed word are the fraction `1 / (2^{m-1} + 1)` of all. -/
theorem card_selfDual_eq_mul {m : ℕ} (hn : Fintype.card ι = 2 * m) {v : ι → ZMod 2}
    (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hve : (1 : ι → ZMod 2) ⬝ᵥ v = 0) :
    Nat.card {C : LinearCode (ZMod 2) ι // C.IsSelfDual} =
      Nat.card {C : LinearCode (ZMod 2) ι // C.IsSelfDual ∧ v ∈ C} * (2 ^ (m - 1) + 1) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv0 (Subsingleton.elim _ _)
  have hm : 2 ≤ m := by
    have h1 : 0 < hammingNorm v := hammingNorm_pos_iff.2 hv0
    have h2 : hammingNorm v ≠ Fintype.card ι := fun h => hv1 (eq_one_of_hammingNorm_eq h)
    have h4 : hammingNorm v ≤ Fintype.card ι := hammingNorm_le_card_fintype
    obtain ⟨k, hk⟩ := (one_dotProduct_eq_zero_iff v).1 hve
    omega
  rw [card_selfDual hn, card_selfDual_mem hn hv0 hv1 hve,
    show m - 1 = m - 2 + 1 by omega, prod_range_succ]

/-- **The Gilbert–Varshamov bound for self-dual codes.** If, in length `n = 2m`, at most
`2^{m-1}` nonzero words have even weight below `d ≤ n`, then some binary self-dual code has
minimum distance at least `d`. -/
theorem exists_selfDual_le_hammingNorm [DecidableEq ι] {m d : ℕ} (hn : Fintype.card ι = 2 * m)
    (hm : 2 ≤ m) (hd : d ≤ 2 * m)
    (hcount : #(univ.filter fun x : ι → ZMod 2 =>
      0 < hammingNorm x ∧ hammingNorm x < d ∧ Even (hammingNorm x)) ≤ 2 ^ (m - 1)) :
    ∃ C : LinearCode (ZMod 2) ι, C.IsSelfDual ∧ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  classical
  have : Nonempty ι := by
    rw [← Fintype.card_pos_iff]
    omega
  by_contra hne
  push Not at hne
  have : Finite (LinearCode (ZMod 2) ι) :=
    Finite.of_injective (fun C : LinearCode (ZMod 2) ι => (C : Set (ι → ZMod 2)))
      SetLike.coe_injective
  let := Fintype.ofFinite {C : LinearCode (ZMod 2) ι // C.IsSelfDual}
  set Nv := ∏ i ∈ range (m - 2), (2 ^ (i + 1) + 1) with hNv
  have hN : Fintype.card {C : LinearCode (ZMod 2) ι // C.IsSelfDual} = Nv * (2 ^ (m - 1) + 1) := by
    rw [← Nat.card_eq_fintype_card, card_selfDual hn, hNv, show m - 1 = m - 2 + 1 by omega,
      prod_range_succ]
  set bad := univ.filter fun x : ι → ZMod 2 => 0 < hammingNorm x ∧ hammingNorm x < d
  -- every self-dual code contains a bad word
  have h1 : Fintype.card {C : LinearCode (ZMod 2) ι // C.IsSelfDual} ≤
      ∑ C : {C : LinearCode (ZMod 2) ι // C.IsSelfDual}, #(bad.filter (· ∈ C.val)) := by
    rw [← card_univ, card_eq_sum_ones]
    refine sum_le_sum fun C _ => ?_
    obtain ⟨x, hxC, hx0, hxd⟩ := hne C.val C.property
    exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ x,
      hammingNorm_pos_iff.2 hx0, hxd⟩, hxC⟩⟩
  have h2 : ∑ C : {C : LinearCode (ZMod 2) ι // C.IsSelfDual}, #(bad.filter (· ∈ C.val)) =
      ∑ x ∈ bad,
        #(univ.filter fun C : {C : LinearCode (ZMod 2) ι // C.IsSelfDual} => x ∈ C.val) := by
    simp only [card_filter]
    exact sum_comm
  have h3 : ∀ x ∈ bad,
      #(univ.filter fun C : {C : LinearCode (ZMod 2) ι // C.IsSelfDual} => x ∈ C.val) =
        if Even (hammingNorm x) then Nv else 0 := by
    intro x hx
    rw [mem_filter] at hx
    split_ifs with he
    · have hx0 : x ≠ 0 := hammingNorm_pos_iff.1 hx.2.1
      have hx1 : x ≠ 1 := by
        rintro rfl
        rw [hammingNorm_one] at hx
        omega
      rw [hNv, ← card_selfDual_mem hn hx0 hx1 ((one_dotProduct_eq_zero_iff x).2 he),
        ← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro C _ hxC
      apply he
      rw [← one_dotProduct_eq_zero_iff]
      have := C.property
      rw [← this] at hxC
      exact mem_dual.1 hxC 1 (one_mem_of_isSelfDual C.property)
  rw [sum_congr rfl h3, ← sum_filter, sum_const, smul_eq_mul, filter_filter] at h2
  have h4 : #(univ.filter fun x : ι → ZMod 2 =>
      (0 < hammingNorm x ∧ hammingNorm x < d) ∧ Even (hammingNorm x)) ≤ 2 ^ (m - 1) := by
    simpa only [and_assoc] using hcount
  have hNv : 0 < Nv := prod_pos fun i _ => by positivity
  have := h1.trans_eq h2
  rw [hN] at this
  have := this.trans (Nat.mul_le_mul_right Nv h4)
  nlinarith

/-- **The Gilbert–Varshamov bound for self-dual codes, entropy form.** -/
theorem exists_selfDual_of_entropy {m t : ℕ} (hn : Fintype.card ι = 2 * m)
    (hm : 2 ≤ m) (ht : 2 * t ≤ 2 * m)
    (hH : Real.exp ((2 * m : ℕ) * Real.qaryEntropy 2 (t / (2 * m : ℕ))) ≤ 2 ^ (m - 1)) :
    ∃ C : LinearCode (ZMod 2) ι, C.IsSelfDual ∧ ∀ x ∈ C, x ≠ 0 → t + 1 ≤ hammingNorm x := by
  classical
  refine exists_selfDual_le_hammingNorm hn hm (by omega) ?_
  have hball : #(univ.filter fun y : ι → ZMod 2 => hammingNorm y ≤ t) =
      hammingBallCard 2 (2 * m) t := by
    have := card_hammingDist_le (0 : ι → ZMod 2) t
    rw [ZMod.card, hn] at this
    rw [← this]
    congr 1
    ext y
    simp [hammingDist_zero_left]
  have hle : #(univ.filter fun x : ι → ZMod 2 =>
      0 < hammingNorm x ∧ hammingNorm x < t + 1 ∧ Even (hammingNorm x)) ≤
        hammingBallCard 2 (2 * m) t := by
    rw [← hball]
    exact card_le_card fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      omega
  have hR := hammingBallCard_le_exp_qaryEntropy (q := 2) (n := 2 * m) (t := t) le_rfl
    (by omega)
  have : (hammingBallCard 2 (2 * m) t : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
    push_cast
    exact hR.trans hH
  exact hle.trans (by exact_mod_cast this)

end LinearCode.MassFormula
