/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Weights.QaryMacWilliams

/-!
# The first two Pless power moments over `𝔽_p`

Let `C` be a linear code of length `n` over `𝔽_p` whose dual has minimum weight at least `3`.
Then (`LinearCode.Qary.p_mul_sum_hammingNorm`, `LinearCode.Qary.p_sq_mul_sum_hammingNorm_sq`)

* `p ∑_{c ∈ C} wt(c) = n (p - 1) |C|`,
* `p² ∑_{c ∈ C} wt(c)² = n (p - 1) (p + (n - 1)(p - 1)) |C|`.

The proof counts. For a coordinate `i` the map `c ↦ c_i` is onto `𝔽_p`, since the unit vector
`e_i` is not a dual word, and its fibres are translates of each other, so a fraction `1/p` of
the codewords have `c_i = 0` (`LinearCode.Qary.p_mul_card_eq_zero`). For `i ≠ j` the map
`c ↦ (c_i, c_j)` is onto `𝔽_p²`: otherwise some `α e_i + β e_j ≠ 0` would be a dual word. So a
fraction `1/p²` have `c_i = c_j = 0` (`LinearCode.Qary.p_sq_mul_card_eq_zero₂`), and by
inclusion-exclusion a fraction `(p - 1)²/p²` have `c_i ≠ 0 ≠ c_j`.

## References

* V. Pless, *Power moment identities on weight distributions in error correcting codes*,
  Information and Control 6 (1963).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 5, §6.
-/

open Finset Module

namespace LinearCode.Qary

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {C : LinearCode (ZMod p) ι}

omit [DecidableEq ι] in
/-- Some codeword is nonzero at `i`. -/
theorem exists_mem_ne_zero (hC : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) (i : ι) :
    ∃ w ∈ C, w i ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hd : (Pi.single i 1 : ι → ZMod p) ∈ C.dual :=
    mem_dual.2 fun x hx => by simp [dotProduct_single, h x hx]
  have := hC _ hd (by simp)
  have h1 : hammingNorm (Pi.single i 1 : ι → ZMod p) ≤ 1 := by
    refine (card_le_card (t := {i}) fun k hk => ?_).trans (card_singleton i).le
    simp only [mem_filter, mem_univ, true_and] at hk
    rw [mem_singleton]
    by_contra hki
    exact hk (by simp [hki])
  omega

omit [DecidableEq ι] in
/-- Some codeword is nonzero at `i` and zero at `j`, for `i ≠ j`. -/
theorem exists_mem_ne_zero_eq_zero (hC : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) {i j : ι}
    (hij : i ≠ j) : ∃ u ∈ C, u i ≠ 0 ∧ u j = 0 := by
  classical
  obtain ⟨w, hw, hwj⟩ := exists_mem_ne_zero hC j
  by_contra h
  push Not at h
  set d : ι → ZMod p := w j • Pi.single i 1 - w i • Pi.single j 1 with hd
  have hdual : d ∈ C.dual := by
    refine mem_dual.2 fun c hc => ?_
    rw [hd, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single,
      dotProduct_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    by_contra hne
    have hu : w j • c - c j • w ∈ C := sub_mem (C.smul_mem _ hc) (C.smul_mem _ hw)
    have hui : (w j • c - c j • w) i ≠ 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      intro h0
      exact hne (by linear_combination h0)
    have huj : (w j • c - c j • w) j = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact h _ hu hui huj
  have hne : d ≠ 0 := by
    intro h0
    have := congrFun h0 i
    exact hwj (by simpa [hd, hij] using this)
  have h3 := hC _ hdual hne
  have h2 : hammingNorm d ≤ 2 := by
    refine (card_le_card (t := {i, j}) fun k hk => ?_).trans card_le_two
    simp only [mem_filter, mem_univ, true_and] at hk
    simp only [mem_insert, mem_singleton]
    by_contra hk'
    push Not at hk'
    simp [hd, hk'.1, hk'.2] at hk
  omega

/-- Translation by a codeword `v` maps the codewords with `P (c + v)` onto those with `P`. -/
theorem card_filter_translate {v : ι → ZMod p} (hv : v ∈ C) (P : (ι → ZMod p) → Prop)
    [DecidablePred P] :
    #((words C).filter P) = #((words C).filter fun c => P (c + v)) := by
  refine card_nbij' (fun c => c - v) (fun c => c + v) (fun c hc => ?_) (fun c hc => ?_)
    (fun c _ => sub_add_cancel c v) (fun c _ => add_sub_cancel_right c v)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hc ⊢
    exact ⟨C.sub_mem hc.1 hv, by rw [sub_add_cancel]; exact hc.2⟩
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hc ⊢
    exact ⟨C.add_mem hc.1 hv, hc.2⟩

/-- **A fraction `1/p` of the codewords vanish at `i`.** -/
theorem p_mul_card_eq_zero (hC : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) (i : ι) :
    p * #((words C).filter fun c => c i = 0) = #(words C) := by
  obtain ⟨w, hw, hwi⟩ := exists_mem_ne_zero hC i
  have hfib : ∀ a : ZMod p, #((words C).filter fun c => c i = a) =
      #((words C).filter fun c => c i = 0) := by
    intro a
    have hv : (a / w i) • w ∈ C := C.smul_mem _ hw
    rw [card_filter_translate hv]
    congr 1
    refine filter_congr fun c _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hwi]
    constructor <;> intro h <;> linear_combination h
  conv_rhs => rw [card_eq_sum_card_fiberwise (f := fun c => c i) (t := univ)
    fun _ _ => mem_univ _]
  rw [sum_congr rfl fun a _ => hfib a, sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- **A fraction `1/p²` of the codewords vanish at both `i` and `j`.** -/
theorem p_sq_mul_card_eq_zero₂ (hC : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) {i j : ι}
    (hij : i ≠ j) :
    p ^ 2 * #((words C).filter fun c => c i = 0 ∧ c j = 0) = #(words C) := by
  obtain ⟨u, hu, hui, huj⟩ := exists_mem_ne_zero_eq_zero hC hij
  obtain ⟨v, hv, hvj, hvi⟩ := exists_mem_ne_zero_eq_zero hC (Ne.symm hij)
  have hfib : ∀ ab : ZMod p × ZMod p, #((words C).filter fun c => (c i, c j) = ab) =
      #((words C).filter fun c => c i = 0 ∧ c j = 0) := by
    rintro ⟨a, b⟩
    have hw : (a / u i) • u + (b / v j) • v ∈ C :=
      C.add_mem (C.smul_mem _ hu) (C.smul_mem _ hv)
    rw [card_filter_translate hw]
    congr 1
    refine filter_congr fun c _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, huj, hvi, mul_zero, add_zero,
      zero_add, div_mul_cancel₀ _ hui, div_mul_cancel₀ _ hvj, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h1, by linear_combination h2⟩
  conv_rhs => rw [card_eq_sum_card_fiberwise (f := fun c => (c i, c j)) (t := univ)
    fun _ _ => mem_univ _]
  rw [sum_congr rfl fun ab _ => hfib ab, sum_const, card_univ, Fintype.card_prod, ZMod.card,
    smul_eq_mul, sq]

/-- A fraction `(p - 1)/p` of the codewords are nonzero at `i`. -/
theorem p_mul_card_ne_zero (hC : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) (i : ι) :
    p * #((words C).filter fun c => c i ≠ 0) = (p - 1) * #(words C) := by
  have h1 := p_mul_card_eq_zero hC i
  have h2 := card_filter_add_card_filter_not (s := words C) fun c => c i = 0
  have h3 : ((words C).filter fun c => ¬ c i = 0) = (words C).filter fun c => c i ≠ 0 := rfl
  rw [h3] at h2
  have hp := (Fact.out : p.Prime).one_lt
  zify [hp.le] at h1 h2 ⊢
  linear_combination (p : ℤ) * h2 - h1

/-- A fraction `(p - 1)²/p²` of the codewords are nonzero at both `i` and `j`. -/
theorem p_sq_mul_card_ne_zero₂ (hC : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) {i j : ι}
    (hij : i ≠ j) :
    p ^ 2 * #((words C).filter fun c => c i ≠ 0 ∧ c j ≠ 0) = (p - 1) ^ 2 * #(words C) := by
  have hp := (Fact.out : p.Prime).one_lt
  set N := #(words C)
  set X := #((words C).filter fun c => c i ≠ 0 ∧ c j ≠ 0)
  set A := #((words C).filter fun c => c i ≠ 0 ∧ c j = 0)
  set I := #((words C).filter fun c => c i ≠ 0)
  set Z1 := #((words C).filter fun c => c i = 0)
  set Z2 := #((words C).filter fun c => c j = 0)
  set Z12 := #((words C).filter fun c => c i = 0 ∧ c j = 0)
  have hX : X + A = I := by
    have := card_filter_add_card_filter_not (s := (words C).filter fun c => c i ≠ 0)
      fun c => c j ≠ 0
    rw [filter_filter, filter_filter] at this
    simpa only [not_not] using this
  have hA : A + Z12 = Z2 := by
    have := card_filter_add_card_filter_not (s := (words C).filter fun c => c j = 0)
      fun c => c i ≠ 0
    rw [filter_filter, filter_filter] at this
    simp only [not_not] at this
    have e1 : A = #((words C).filter fun c => c j = 0 ∧ c i ≠ 0) := by
      simp only [A]
      congr 1
      exact filter_congr fun c _ => and_comm
    have e2 : Z12 = #((words C).filter fun c => c j = 0 ∧ c i = 0) := by
      simp only [Z12]
      congr 1
      exact filter_congr fun c _ => and_comm
    rw [e1, e2]
    exact this
  have hI : I + Z1 = N := by
    have := card_filter_add_card_filter_not (s := words C) fun c => c i ≠ 0
    simpa only [not_not] using this
  have h1 := p_mul_card_eq_zero hC i
  have h2 := p_mul_card_eq_zero hC j
  have h12 := p_sq_mul_card_eq_zero₂ hC hij
  zify [hp.le] at hX hA hI h1 h2 h12 ⊢
  linear_combination (p : ℤ) ^ 2 * hX - (p : ℤ) ^ 2 * hA + (p : ℤ) ^ 2 * hI - (p : ℤ) * h1 -
    (p : ℤ) * h2 + h12

omit [DecidableEq ι] in
theorem hammingNorm_eq_sum (c : ι → ZMod p) :
    hammingNorm c = ∑ i, if c i ≠ 0 then 1 else 0 := by
  rw [hammingNorm, card_filter]

/-- **First Pless power moment over `𝔽_p`**: `p ∑_{c ∈ C} wt(c) = n (p - 1) |C|`. -/
theorem p_mul_sum_hammingNorm (hC : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) :
    p * ∑ c ∈ words C, hammingNorm c = Fintype.card ι * (p - 1) * #(words C) := by
  simp only [hammingNorm_eq_sum]
  rw [sum_comm, mul_sum]
  simp only [← card_filter, p_mul_card_ne_zero hC, sum_const, card_univ, smul_eq_mul]
  ring

/-- **Second Pless power moment over `𝔽_p`**:
`p² ∑_{c ∈ C} wt(c)² = n (p - 1) (p + (n - 1)(p - 1)) |C|`. -/
theorem p_sq_mul_sum_hammingNorm_sq (hC : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) :
    p ^ 2 * ∑ c ∈ words C, hammingNorm c ^ 2 =
      Fintype.card ι * (p - 1) * (p + (Fintype.card ι - 1) * (p - 1)) * #(words C) := by
  have hsq : ∀ c : ι → ZMod p, hammingNorm c ^ 2 =
      ∑ i, ∑ j, if c i ≠ 0 ∧ c j ≠ 0 then 1 else 0 := by
    intro c
    rw [hammingNorm_eq_sum, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ite_zero_mul_ite_zero, mul_one]
  simp only [hsq]
  rw [sum_comm]
  have hinner : ∀ i, ∑ c ∈ words C, ∑ j, (if c i ≠ 0 ∧ c j ≠ 0 then 1 else 0) =
      #((words C).filter fun c => c i ≠ 0) +
        ∑ j ∈ univ.erase i, #((words C).filter fun c => c i ≠ 0 ∧ c j ≠ 0) := by
    intro i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    simp only [← card_filter, and_self]
  simp only [hinner, mul_sum, mul_add]
  have h1 : ∀ i, p ^ 2 * #((words C).filter fun c => c i ≠ 0) = p * (p - 1) * #(words C) := by
    intro i
    rw [sq, mul_assoc, p_mul_card_ne_zero hC i, mul_assoc]
  have h2 : ∀ i, ∀ j ∈ univ.erase i,
      p ^ 2 * #((words C).filter fun c => c i ≠ 0 ∧ c j ≠ 0) = (p - 1) ^ 2 * #(words C) :=
    fun i j hj => p_sq_mul_card_ne_zero₂ hC (Ne.symm (ne_of_mem_erase hj))
  rw [sum_congr rfl fun i _ => by rw [h1 i, sum_congr rfl (h2 i)]]
  simp only [sum_const, card_univ, card_erase_of_mem (mem_univ _), smul_eq_mul]
  ring

end LinearCode.Qary
