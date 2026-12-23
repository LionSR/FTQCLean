/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuadraticResidue
import FTQCLean.Classical.Cyclic.BCHBound

/-!
# Doubly-even quadratic residue codes and the binary Golay code

Let `p` be a prime with `p ≡ 7 (mod 8)`, so that `2` is a square and `-1` is not. Let `C` be the
binary quadratic residue code of length `p`.

**Theorem** (`CyclicCode.QR.four_dvd_hammingNorm`). Every even-weight word of `C` has weight
divisible by `4`.

*Proof.* Let `c` have support `S` of size `w` and coordinate sum `0`. For a non-square `u` the
cyclic product of `c(x)` and `c(x⁻¹)` vanishes at every `α^s`, including `s = 0`, so it is zero
(`CyclicCode.QR.fold_mul_comp_eq_zero`). Its coefficient at `k` is the parity of
`N_k = #{(i, j) ∈ S² : i - j = k}`, so every `N_k` is even. Among the `w² - w` off-diagonal pairs,
the swap `(i, j) ↦ (j, i)` exchanges those with a residue difference and those with a non-residue
difference, because `-1` is a non-square. Hence `w² - w = 2 ∑_{k ∈ Q} N_k ≡ 0 (mod 4)`, and since
`w` is even, `4 ∣ w`.

**The binary Golay code** (`CyclicCode.QR.exists_golay`). For `p = 23` the residues contain
`1, 2, 3, 4`, so the BCH bound gives weight `≥ 5`. Even weights are multiples of `4`, hence `≥ 8`.
Odd weights `w` satisfy `w² - w + 1 ≥ 23` (`CyclicCode.QR.add_le_sq`), hence `w ≥ 7`. So the code
is `[23, 12, 7]`. It is perfect: the radius-3 balls around its `2^12` codewords fill `𝔽₂^{23}`.

**Extended codes** (`CyclicCode.QR.isSelfDual_extCode`). Odd weights are `≡ 3 (mod 4)`, since
`1 + c` has even weight `p - wt(c)`. Hence appending a parity check gives a doubly-even, and so
self-orthogonal, code of dimension `(p + 1)/2`: a self-dual code. For `p = 23` this is the
extended Golay code `[24, 12, 8]` (`CyclicCode.QR.exists_extendedGolay`).

## References

* M. J. E. Golay, *Notes on digital coding*, Proc. IRE 37 (1949).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 16, §3,
  Theorem 1 and Ch. 20.
-/

open Polynomial Finset Module

namespace CyclicCode.QR

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] {α : L} [Algebra F2 L] {g : F2[X]}

/-- For an even-weight word `c` of the quadratic residue code and a non-square `u`, the cyclic
product of `c` and its permutation `i ↦ c(u⁻¹ i)` vanishes. -/
theorem fold_mul_comp_eq_zero (hα : IsPrimitiveRoot α p)
    (hg : g.map (algebraMap F2 L) = qrPoly p α) {c : ZMod p → F2} (hc : c ∈ gen p g)
    (hsum : ∑ i, c i = 0) {u : ZMod p} (hu : ¬IsSquare u) :
    fold F2 p (toPoly F2 c * toPoly F2 fun i => c (u⁻¹ * i)) = 0 := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ IsSquare.zero)
  set c' : ZMod p → F2 := fun i => c (u⁻¹ * i) with hc'
  have hαp : α ^ p = 1 := hα.pow_eq_one
  have hval : ∀ s : ZMod p,
      aeval (α ^ s.val) (toPoly F2 (fold F2 p (toPoly F2 c * toPoly F2 c'))) = 0 := by
    intro s
    rw [← aeval_eq_aeval_toPoly_fold (pow_val_pow hα s), map_mul]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [ZMod.val_zero, pow_zero]
      rw [aeval_one_toPoly, hsum, map_zero, zero_mul]
    · by_cases hsq : IsSquare s
      · rw [(mem_gen_iff hα hg).1 hc s (mem_Q.2 ⟨hs0, hsq⟩), zero_mul]
      · rw [hc', aeval_toPoly_comp c hu0 (pow_val_pow hα s), ← pow_mul,
          CyclicCode.pow_eq_pow_of_cast_eq hαp (a := s.val * u.val) (b := (s * u).val) (by simp),
          (mem_gen_iff hα hg).1 hc _ (mul_mem_Q_of_not hs0 hsq hu), mul_zero]
  have hpoly : toPoly F2 (fold F2 p (toPoly F2 c * toPoly F2 c')) =
      toPoly F2 (0 : ZMod p → F2) := by
    apply map_injective (algebraMap F2 L) (algebraMap F2 L).injective
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun s : ZMod p => α ^ s.val)
      (fun a b h => ZMod.val_injective p (hα.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h))
      (fun s => ?_) ?_
    · rw [eval_map_algebraMap, eval_map_algebraMap, hval s]
      simp [toPoly]
    · rw [natDegree_map, natDegree_map, ZMod.card]
      exact max_lt (natDegree_toPoly_lt _) (natDegree_toPoly_lt _)
  rw [← fold_toPoly (fold F2 p (toPoly F2 c * toPoly F2 c')), hpoly, fold_toPoly]

/-- The coefficients of a cyclic product. -/
theorem fold_mul_apply (a b : ZMod p → F2) (k : ZMod p) :
    fold F2 p (toPoly F2 a * toPoly F2 b) k = ∑ i, a i * b (k - i) := by
  have hexp : fold F2 p (toPoly F2 a * toPoly F2 b) =
      ∑ i, ∑ j, Pi.single (i + j) (a i * b j) := by
    simp only [toPoly, sum_mul, mul_sum, monomial_mul_monomial, map_sum, fold_monomial,
      Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq]
    exact sum_comm
  rw [hexp]
  simp only [Finset.sum_apply, Pi.single_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (k - i)]
  · exact ite_eq_left (by abel)
  · intro j _ hj
    exact ite_eq_right fun h => hj (by rw [h]; abel)
  · simp

omit [Fact p.Prime] in
theorem eq_one_of_ne_zero' {x : F2} (hx : x ≠ 0) : x = 1 := by
  revert x
  decide

/-- The coordinate sum of a binary word is the parity of its weight. -/
theorem sum_eq_natCast_hammingNorm (c : ZMod p → F2) :
    ∑ i, c i = (hammingNorm c : F2) := by
  rw [← sum_filter_ne_zero, sum_congr rfl fun i hi => eq_one_of_ne_zero' (mem_filter.1 hi).2,
    sum_const, nsmul_eq_mul, mul_one]
  rfl

omit [Fact p.Prime] in
theorem sum_eq_natCast_hammingNorm' {ι : Type*} [Fintype ι] (c : ι → F2) :
    ∑ i, c i = (hammingNorm c : F2) := by
  rw [← sum_filter_ne_zero, sum_congr rfl fun i hi => eq_one_of_ne_zero' (mem_filter.1 hi).2,
    sum_const, nsmul_eq_mul, mul_one]
  rfl

/-- **Even-weight words of a quadratic residue code with `-1` a non-square are doubly even.** -/
theorem four_dvd_hammingNorm (hα : IsPrimitiveRoot α p) (hneg : ¬IsSquare (-1 : ZMod p))
    (hg : g.map (algebraMap F2 L) = qrPoly p α) {c : ZMod p → F2} (hc : c ∈ gen p g)
    (hsum : ∑ i, c i = 0) : 4 ∣ hammingNorm c := by
  classical
  set S : Finset (ZMod p) := {i | c i ≠ 0}
  have hw : hammingNorm c = #S := rfl
  -- the product with the reversed word vanishes
  have hprod : fold F2 p (toPoly F2 c * toPoly F2 fun i => c (-i)) = 0 := by
    have e : (fun i => c (-i)) = fun i => c ((-1)⁻¹ * i) := by
      ext i
      simp
    rw [e]
    exact fold_mul_comp_eq_zero hα hg hc hsum hneg
  have hc1 : ∀ i, c i ≠ 0 ↔ c i = 1 := fun i => ⟨eq_one_of_ne_zero', fun h => by simp [h]⟩
  -- `N_k` is even
  have hN : ∀ k : ZMod p, Even #({i ∈ S | i - k ∈ S} : Finset (ZMod p)) := by
    intro k
    have h := congrFun hprod k
    rw [fold_mul_apply, Pi.zero_apply] at h
    have hfilt : (univ.filter fun i => i ∈ S ∧ i - k ∈ S) = ({i ∈ S | i - k ∈ S} : Finset _) := by
      ext i
      simp
    have h2 : ∑ i, c i * c (-(k - i)) = ((#({i ∈ S | i - k ∈ S} : Finset (ZMod p)) : ℕ) : F2) := by
      rw [← hfilt, ← sum_boole]
      refine sum_congr rfl fun i _ => ?_
      simp only [S, mem_filter, mem_univ, true_and, neg_sub]
      by_cases hi : c i = 0
      · simp [hi]
      · by_cases hj : c (i - k) = 0
        · simp [hj]
        · rw [eq_one_of_ne_zero' hi, eq_one_of_ne_zero' hj]
          simp
    rw [h2, ZMod.natCast_eq_zero_iff] at h
    exact even_iff_two_dvd.2 h
  -- off-diagonal pairs
  set T := (S ×ˢ S).filter fun x => x.1 ≠ x.2
  have hT : #T + #S = #S * #S := by
    have hdiag : #((S ×ˢ S).filter fun x => ¬ x.1 ≠ x.2) = #S := by
      refine card_nbij' (fun x => x.1) (fun i => (i, i)) (fun x hx => ?_) (fun i hi => ?_)
        (fun x hx => ?_) (fun _ _ => rfl)
      · exact (mem_product.1 (mem_filter.1 hx).1).1
      · simpa using hi
      · have h := (mem_filter.1 hx).2
        rw [not_not] at h
        exact Prod.ext rfl h
    have := card_filter_add_card_filter_not (s := S ×ˢ S) fun x => x.1 ≠ x.2
    rw [hdiag, card_product] at this
    exact this
  set A := T.filter fun x => x.1 - x.2 ∈ Q p
  have hA : #A = #(T.filter fun x => ¬ (x.1 - x.2 ∈ Q p)) := by
    refine card_nbij' (fun x => (x.2, x.1)) (fun x => (x.2, x.1)) (fun x hx => ?_)
      (fun x hx => ?_) (fun _ _ => rfl) (fun _ _ => rfl)
    · simp only [A, T, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product] at hx ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
      refine ⟨⟨⟨h2, h1⟩, Ne.symm h3⟩, fun h5 => hneg ?_⟩
      obtain ⟨-, a, ha⟩ := mem_Q.1 h4
      obtain ⟨-, b, hb⟩ := mem_Q.1 h5
      have hd : x.1 - x.2 ≠ 0 := sub_ne_zero.2 h3
      refine ⟨b / a, ?_⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact hd (by rw [ha, mul_zero])
      rw [div_mul_div_comm, ← hb, ← ha]
      field_simp
      ring
    · simp only [A, T, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product] at hx ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
      refine ⟨⟨⟨h2, h1⟩, Ne.symm h3⟩, ?_⟩
      have hd : x.1 - x.2 ≠ 0 := sub_ne_zero.2 h3
      have hns : ¬IsSquare (x.1 - x.2) := fun h => h4 (mem_Q.2 ⟨hd, h⟩)
      have := mul_mem_Q_of_not hd hns hneg
      rwa [mul_neg_one, neg_sub] at this
  have hTA : #T = 2 * #A := by
    have h2 : #A + #(T.filter fun x => ¬ (x.1 - x.2 ∈ Q p)) = #T :=
      card_filter_add_card_filter_not (s := T) fun x => x.1 - x.2 ∈ Q p
    omega
  -- `#A = ∑_{k ∈ Q} N_k` is even
  have hAeven : Even #A := by
    rw [card_eq_sum_card_fiberwise (s := A) (t := Q p)
      (f := fun x : ZMod p × ZMod p => x.1 - x.2) (fun x hx => (mem_filter.1 hx).2)]
    refine even_iff_two_dvd.2 (Finset.dvd_sum fun k hk => even_iff_two_dvd.1 ?_)
    have hk0 : k ≠ 0 := (mem_Q.1 hk).1
    have : #(A.filter fun x => x.1 - x.2 = k) = #({i ∈ S | i - k ∈ S} : Finset (ZMod p)) := by
      refine card_nbij' (fun x => x.1) (fun i => (i, i - k)) (fun x hx => ?_) (fun i hi => ?_)
        (fun x hx => ?_) (fun _ _ => rfl)
      · simp only [A, T, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product] at hx ⊢
        obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h5⟩ := hx
        refine ⟨h1, ?_⟩
        rw [← h5, sub_sub_cancel]
        exact h2
      · simp only [A, T, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product,
          sub_sub_cancel] at hi ⊢
        refine ⟨⟨⟨⟨hi.1, hi.2⟩, ?_⟩, hk⟩, trivial⟩
        intro h
        apply hk0
        have : i - (i - k) = 0 := by rw [← h, sub_self]
        rwa [sub_sub_cancel] at this
      · simp only [A, T, coe_filter, Set.mem_ofPred_eq, mem_filter] at hx
        exact Prod.ext rfl (by simp [← hx.2])
    rw [this]
    exact hN k
  -- conclude
  have hweven : Even #S := by
    have h := sum_eq_natCast_hammingNorm c
    rw [hsum, eq_comm, ZMod.natCast_eq_zero_iff, hw] at h
    exact even_iff_two_dvd.2 h
  obtain ⟨a, ha⟩ := hweven
  obtain ⟨b, hb⟩ := hAeven
  rw [hw, ha]
  have hsq : (a + a) * (a + a) = 4 * (a * a) := by ring
  have hle : a ≤ a * a := Nat.le_mul_self a
  rw [ha, hsq, hTA, hb] at hT
  omega

/-! ### The binary Golay code -/

instance fact_prime_23 : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- **The binary Golay code** has minimum weight `7`. -/
theorem golay_le_hammingNorm {α : L} (hα : IsPrimitiveRoot α 23)
    (hg : g.map (algebraMap F2 L) = qrPoly 23 α) {c : ZMod 23 → F2} (hc : c ∈ gen 23 g)
    (hne : c ≠ 0) : 7 ≤ hammingNorm c := by
  have h5 : 5 ≤ hammingNorm c := by
    refine CyclicCode.bch_bound hα 1 5 (fun j hj => ?_) hc hne
    have hQ : ((1 + j : ℕ) : ZMod 23) ∈ Q 23 := by
      rw [mem_Q]
      interval_cases j
      · exact ⟨by decide, 1, by decide⟩
      · exact ⟨by decide, 5, by decide⟩
      · exact ⟨by decide, 7, by decide⟩
      · exact ⟨by decide, 2, by decide⟩
    have := aeval_eq_zero hg hQ
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
  have hneg : ¬IsSquare (-1 : ZMod 23) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    norm_num
  by_cases hs : ∑ i, c i = 0
  · have := four_dvd_hammingNorm hα hneg hg hc hs
    omega
  · have h1 := add_le_sq hα (by norm_num) hneg hg hc hs
    have hodd := odd_of_sum_ne_zero hs
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := hodd
    have : hammingNorm c = 5 := by omega
    rw [this] at h1
    norm_num at h1

/-- **The binary Golay code** `[23, 12, 7]`, a perfect code: the Hamming balls of radius `3`
around its `2^12` codewords exactly fill `𝔽₂^{23}`. -/
theorem exists_golay :
    ∃ C : LinearCode F2 (ZMod 23), finrank F2 C = 12 ∧
      (∀ c ∈ C, c ≠ 0 → 7 ≤ hammingNorm c) ∧
      2 ^ finrank F2 C * ∑ j ∈ range 4, (23).choose j = 2 ^ 23 := by
  obtain ⟨α, hα⟩ := exists_primitive_root (p := 23) (by norm_num)
  have h2 : IsSquare (2 : ZMod 23) :=
    (ZMod.exists_sq_eq_two_iff (by norm_num)).2 (Or.inr (by norm_num))
  obtain ⟨g, hg⟩ := exists_lift hα.pow_eq_one (by norm_num) h2
  have hdim : finrank F2 (gen 23 g) = 12 := by
    rw [finrank_gen hα hg]
    have := two_mul_card_Q (p := 23) (by norm_num)
    omega
  refine ⟨gen 23 g, hdim, fun c hc hne => golay_le_hammingNorm hα hg hc hne, ?_⟩
  rw [hdim]
  decide

/-! ### Odd weights and the extended code -/

/-- For `p ≡ 7 (mod 8)`, odd-weight words of the quadratic residue code have weight
`≡ 3 (mod 4)`: their complement `1 + c` is an even-weight codeword. -/
theorem hammingNorm_mod_four_of_odd (hα : IsPrimitiveRoot α p) (hp8 : p % 8 = 7)
    (hg : g.map (algebraMap F2 L) = qrPoly p α) {c : ZMod p → F2} (hc : c ∈ gen p g)
    (hsum : ∑ i, c i ≠ 0) : hammingNorm c % 4 = 3 := by
  have hneg : ¬IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have h1 : (1 : ZMod p → F2) + c ∈ gen p g := Submodule.add_mem _ (one_mem hα hg) hc
  have hs1 : ∑ i, ((1 : ZMod p → F2) + c) i = 0 := by
    simp only [Pi.add_apply]
    rw [sum_add_distrib, sum_one (by omega), eq_one_of_ne_zero' hsum]
    decide
  have h4 := four_dvd_hammingNorm hα hneg hg h1 hs1
  have hcompl : hammingNorm ((1 : ZMod p → F2) + c) + hammingNorm c = p := by
    have : (({i | ((1 : ZMod p → F2) + c) i ≠ 0} : Finset (ZMod p))) =
        ({i | ¬ c i ≠ 0} : Finset (ZMod p)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.one_apply]
      generalize c i = a
      revert a
      decide
    unfold hammingNorm
    rw [this, add_comm, card_filter_add_card_filter_not, card_univ, ZMod.card]
  omega

variable (p) in
/-- Extension by an overall parity check, on the coordinates `Option (ZMod p)`. -/
def extend : (ZMod p → F2) →ₗ[F2] (Option (ZMod p) → F2) where
  toFun c i := i.elim (∑ j, c j) c
  map_add' c d := by
    funext i
    cases i <;> simp [sum_add_distrib]
  map_smul' a c := by
    funext i
    cases i <;> simp [mul_sum]

theorem extend_injective : Function.Injective (extend p) := by
  intro c d h
  funext i
  exact congrFun h (some i)

theorem hammingNorm_extend (c : ZMod p → F2) :
    hammingNorm (extend p c) = hammingNorm c + if ∑ i, c i = 0 then 0 else 1 := by
  simp only [hammingNorm, card_filter, Fintype.sum_option]
  change (if ∑ j, c j ≠ 0 then 1 else 0) + ∑ i, (if c i ≠ 0 then 1 else 0) = _
  by_cases h : ∑ j, c j = 0 <;> simp [h, add_comm]

/-- **Extended quadratic residue codes are doubly even** for `p ≡ 7 (mod 8)`. -/
theorem four_dvd_hammingNorm_extend (hα : IsPrimitiveRoot α p) (hp8 : p % 8 = 7)
    (hg : g.map (algebraMap F2 L) = qrPoly p α) {c : ZMod p → F2} (hc : c ∈ gen p g) :
    4 ∣ hammingNorm (extend p c) := by
  rw [hammingNorm_extend]
  by_cases hs : ∑ i, c i = 0
  · rw [ite_eq_left hs, add_zero]
    exact four_dvd_hammingNorm hα (by rw [ZMod.exists_sq_eq_neg_one_iff]; omega) hg hc hs
  · rw [ite_eq_right hs]
    have := hammingNorm_mod_four_of_odd hα hp8 hg hc hs
    omega

/-- The binary weight law `wt(x + y) + 2 wt(x ∗ y) = wt(x) + wt(y)`. -/
theorem hammingNorm_add_add_two_mul' {ι : Type*} [Fintype ι] (x y : ι → F2) :
    hammingNorm (x + y) + 2 * hammingNorm (fun i => x i * y i) =
      hammingNorm x + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if x i + y i ≠ 0 then 1 else 0) + 2 * (if x i * y i ≠ 0 then 1 else 0) =
    (if x i ≠ 0 then 1 else 0) + (if y i ≠ 0 then 1 else 0)
  generalize x i = a
  generalize y i = b
  revert a b
  decide

/-- A doubly-even binary code is self-orthogonal. -/
theorem le_dual_of_four_dvd {ι : Type*} [Fintype ι] {C : LinearCode F2 ι}
    (h : ∀ x ∈ C, 4 ∣ hammingNorm x) : C ≤ C.dual := by
  intro y hy
  rw [LinearCode.mem_dual]
  intro x hx
  have hsum := hammingNorm_add_add_two_mul' x y
  have h1 := h x hx
  have h2 := h y hy
  have h3 := h _ (C.add_mem hx hy)
  have heven : 2 ∣ hammingNorm (fun i => x i * y i) := by omega
  have : x ⬝ᵥ y = (hammingNorm (fun i => x i * y i) : F2) := by
    rw [dotProduct, ← sum_eq_natCast_hammingNorm' (fun i => x i * y i)]
  rw [this, ZMod.natCast_eq_zero_iff]
  exact heven

variable (p) in
/-- The extended quadratic residue code. -/
noncomputable def extCode (g : F2[X]) : LinearCode F2 (Option (ZMod p)) :=
  (gen p g).map (extend p)

theorem finrank_extCode (g : F2[X]) : finrank F2 (extCode p g) = finrank F2 (gen p g) :=
  LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ extend_injective _).symm

/-- **Extended quadratic residue codes are self-dual** for `p ≡ 7 (mod 8)`: doubly even, hence
self-orthogonal, of dimension `(p + 1) / 2`. -/
theorem isSelfDual_extCode (hα : IsPrimitiveRoot α p) (hp8 : p % 8 = 7)
    (hg : g.map (algebraMap F2 L) = qrPoly p α) : (extCode p g).IsSelfDual := by
  have hle : extCode p g ≤ (extCode p g).dual := le_dual_of_four_dvd fun x hx => by
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
    exact four_dvd_hammingNorm_extend hα hp8 hg hc
  have hd := LinearCode.finrank_dual_add_finrank (extCode p g)
  have hk : finrank F2 (extCode p g) = p - #(Q p) := by
    rw [finrank_extCode, finrank_gen hα hg]
  have hQ := two_mul_card_Q (p := p) (by omega)
  rw [hk, Fintype.card_option, ZMod.card] at hd
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hk]
  omega

/-- The extended binary Golay code `extCode 23 g` is a doubly-even self-dual `[24, 12, 8]` code. -/
theorem extendedGolay_spec {α : L} (hα : IsPrimitiveRoot α 23)
    (hg : g.map (algebraMap F2 L) = qrPoly 23 α) :
    finrank F2 (extCode 23 g) = 12 ∧ (extCode 23 g).IsSelfDual ∧
      (∀ x ∈ extCode 23 g, 4 ∣ hammingNorm x) ∧
        (∀ x ∈ extCode 23 g, x ≠ 0 → 8 ≤ hammingNorm x) := by
  refine ⟨?_, isSelfDual_extCode hα (by norm_num) hg, fun x hx => ?_, fun x hx hne => ?_⟩
  · rw [finrank_extCode, finrank_gen hα hg]
    have := two_mul_card_Q (p := 23) (by norm_num)
    omega
  · obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
    exact four_dvd_hammingNorm_extend hα (by norm_num) hg hc
  · obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
    have hc0 : c ≠ 0 := fun h => hne (by rw [h, map_zero])
    have h7 := golay_le_hammingNorm hα hg hc hc0
    have h4 := four_dvd_hammingNorm_extend hα (by norm_num) hg hc
    have h7' : 7 ≤ hammingNorm (extend 23 c) := by
      rw [hammingNorm_extend]
      omega
    omega

/-- **The extended binary Golay code** `[24, 12, 8]`: self-dual and doubly even. -/
theorem exists_extendedGolay :
    ∃ C : LinearCode F2 (Option (ZMod 23)), finrank F2 C = 12 ∧ C.IsSelfDual ∧
      (∀ x ∈ C, 4 ∣ hammingNorm x) ∧ (∀ x ∈ C, x ≠ 0 → 8 ≤ hammingNorm x) := by
  obtain ⟨α, hα⟩ := exists_primitive_root (p := 23) (by norm_num)
  have h2 : IsSquare (2 : ZMod 23) :=
    (ZMod.exists_sq_eq_two_iff (by norm_num)).2 (Or.inr (by norm_num))
  obtain ⟨g, hg⟩ := exists_lift hα.pow_eq_one (by norm_num) h2
  exact ⟨extCode 23 g, extendedGolay_spec hα hg⟩

end CyclicCode.QR
