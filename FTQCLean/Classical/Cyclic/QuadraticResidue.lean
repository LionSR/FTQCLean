/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuantumHamming
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime

/-!
# Quadratic residue codes and the square root bound

Let `p` be an odd prime such that `2` is a square modulo `p` (that is, `p ≡ ±1 mod 8`), and let
`α` be a primitive `p`-th root of unity in a field `L ⊇ 𝔽₂`. Write `Q ⊆ 𝔽_p^×` for the nonzero
squares. Since `2 Q = Q`, the polynomial `∏_{r ∈ Q} (X - α^r)` is fixed by the Frobenius, so it
has coefficients in `𝔽₂` (`QR.exists_lift`). The binary cyclic code `C` it generates is the
*quadratic residue code*: a word lies in `C` iff its polynomial vanishes at `α^r` for every
`r ∈ Q` (`QR.mem_gen_iff`), and `dim C = p - |Q| = (p + 1) / 2`.

**The square root bound** (`QR.sq_le_hammingNorm`). Every codeword `c ∈ C` of odd weight has
`wt(c)² ≥ p`. Permuting the positions by a non-square `u` gives `c'` with `c'(α^s) = c(α^{su})`,
which vanishes at the non-squares `s`. The cyclic product `c c'` then vanishes at every `α^s`,
`s ≠ 0`, and takes the value `1` at `1`, so it is the all-ones word. Its weight `p` is at most
`wt(c) wt(c') = wt(c)²`. If `-1` is a non-square one can take `u = -1`; then the `wt(c)`
diagonal terms of `c(x) c(x⁻¹)` all land at position `0`, giving `wt(c)² - wt(c) + 1 ≥ p`
(`QR.add_le_sq`).

**Quantum QR codes** (`QR.exists_quantumQR`). For `p ≡ 7 mod 8`, `-1` is a non-square, so no two
elements of `Q` sum to zero and `C` contains its dual. The dual is exactly the even-weight
subcode of `C`, so the qubit CSS code built from `C^⊥` has one logical qubit and every nontrivial
logical operator is an odd-weight codeword of `C`. This gives `[[p, 1, d]]` codes with `d² ≥ p`
for every prime `p ≡ 7 mod 8` (`QR.exists_quantumQR`), and the refined bound gives the quantum
Golay code `[[23, 1, 7]]` (`QR.exists_quantumGolay`).

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 16.
* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, *Quantum error correction via
  codes over GF(4)*, IEEE Trans. Inf. Theory 44 (1998), §V.
-/

open Polynomial Finset Module

namespace CyclicCode

section Weight

variable {K : Type*} [Field K] [DecidableEq K] {n : ℕ} [NeZero n]

omit [DecidableEq K] in
/-- A nonzero position `k` of the cyclic product of `a` and `b` is `i + j` with `a i ≠ 0` and
`b j ≠ 0`. -/
theorem exists_of_fold_mul_ne_zero {a b : ZMod n → K} {k : ZMod n}
    (hk : fold K n (toPoly K a * toPoly K b) k ≠ 0) : ∃ i j, a i ≠ 0 ∧ b j ≠ 0 ∧ i + j = k := by
  have hexp : fold K n (toPoly K a * toPoly K b) =
      ∑ i, ∑ j, Pi.single (i + j) (a i * b j) := by
    simp only [toPoly, sum_mul, mul_sum, monomial_mul_monomial, map_sum, fold_monomial,
      Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq]
    exact sum_comm
  rw [hexp] at hk
  by_contra hne
  apply hk
  rw [Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [Pi.single_apply]
  split_ifs with hij
  · by_contra hab
    exact hne ⟨i, j, left_ne_zero_of_mul hab, right_ne_zero_of_mul hab, hij.symm⟩
  · rfl

/-- The cyclic product of two words has weight at most the product of their weights. -/
theorem hammingNorm_fold_mul_le (a b : ZMod n → K) :
    hammingNorm (fold K n (toPoly K a * toPoly K b)) ≤ hammingNorm a * hammingNorm b := by
  have hsub : ({k | fold K n (toPoly K a * toPoly K b) k ≠ 0} : Finset (ZMod n)) ⊆
      (({i | a i ≠ 0} : Finset (ZMod n)) ×ˢ ({j | b j ≠ 0} : Finset (ZMod n))).image
        fun x => x.1 + x.2 := by
    intro k hk
    obtain ⟨i, j, hi, hj, rfl⟩ := exists_of_fold_mul_ne_zero (mem_filter.1 hk).2
    exact mem_image.2 ⟨(i, j), by simp [hi, hj]⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product]
  rfl

/-- The cyclic product of `a(x)` and `a(x⁻¹)`: its `wt(a)` diagonal terms all land at position
`0`, so its weight is at most `wt(a)² - wt(a) + 1`. -/
theorem hammingNorm_fold_mul_neg_add_le (a : ZMod n → K) :
    hammingNorm (fold K n (toPoly K a * toPoly K fun i => a (-i))) + hammingNorm a ≤
      hammingNorm a ^ 2 + 1 := by
  set A : Finset (ZMod n) := {i | a i ≠ 0}
  set B : Finset (ZMod n) := {j | a (-j) ≠ 0}
  set S := (A ×ˢ B).filter fun x => x.1 + x.2 ≠ 0
  have hsub : ({k | fold K n (toPoly K a * toPoly K fun i => a (-i)) k ≠ 0} :
      Finset (ZMod n)) ⊆ insert 0 (S.image fun x => x.1 + x.2) := by
    intro k hk
    obtain ⟨i, j, hi, hj, rfl⟩ := exists_of_fold_mul_ne_zero (mem_filter.1 hk).2
    by_cases h0 : i + j = 0
    · rw [h0]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image.2 ⟨(i, j), by simp [S, A, B, hi, hj, h0]⟩)
  have hB : #B = #A := card_equiv (Equiv.neg _) (by simp [A, B])
  have hdiag : #((A ×ˢ B).filter fun x => ¬(x.1 + x.2 ≠ 0)) = #A := by
    refine card_nbij' (fun x => x.1) (fun i => (i, -i)) (fun x hx => ?_) (fun i hi => ?_)
      (fun x hx => ?_) (fun _ _ => rfl)
    · exact (mem_product.1 (mem_filter.1 hx).1).1
    · have hi' : a i ≠ 0 := (mem_filter.1 hi).2
      simp [A, B, hi']
    · have h := (mem_filter.1 hx).2
      rw [not_not] at h
      exact Prod.ext rfl (eq_neg_of_add_eq_zero_right h).symm
  have hS := card_filter_add_card_filter_not (s := A ×ˢ B) fun x => x.1 + x.2 ≠ 0
  rw [hdiag, card_product, hB] at hS
  change #S + #A = #A * #A at hS
  have h1 := (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1))
  have e1 : hammingNorm a = #A := rfl
  have e2 : hammingNorm (fold K n (toPoly K a * toPoly K fun i => a (-i))) =
      #({k | fold K n (toPoly K a * toPoly K fun i => a (-i)) k ≠ 0} : Finset (ZMod n)) := rfl
  rw [e1, e2, sq]
  omega

omit [DecidableEq K] in
/-- The polynomial of a word has degree below `n`. -/
theorem natDegree_toPoly_lt (c : ZMod n → K) : (toPoly K c).natDegree < n := by
  have h : (toPoly K c).natDegree ≤ n - 1 :=
    natDegree_le_iff_coeff_eq_zero.2 fun N hN => by simp [coeff_toPoly, show ¬ N < n by omega]
  have := NeZero.ne n
  omega

end Weight

namespace QR

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The nonzero quadratic residues modulo `p`. -/
def Q : Finset (ZMod p) := {r | r ≠ 0 ∧ IsSquare r}

theorem mem_Q {r : ZMod p} : r ∈ Q p ↔ r ≠ 0 ∧ IsSquare r := by simp [Q]

theorem ringChar_ne_two (hp2 : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by
  rwa [ZMod.ringChar_zmod_n]

/-- Exactly half of the nonzero residues are squares. -/
theorem two_mul_card_Q (hp2 : p ≠ 2) : 2 * #(Q p) = p - 1 := by
  have h := quadraticChar_sum_zero (ringChar_ne_two hp2)
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod p)), quadraticChar_zero, zero_add] at h
  have hχ : ∀ a ∈ univ.erase (0 : ZMod p),
      quadraticChar (ZMod p) a = 2 * (if a ∈ Q p then 1 else 0) - 1 := by
    intro a ha
    have ha0 := ne_of_mem_erase ha
    by_cases hs : IsSquare a
    · rw [(quadraticChar_one_iff_isSquare ha0).2 hs]
      simp [mem_Q, ha0, hs]
    · rw [quadraticChar_neg_one_iff_not_isSquare.2 hs]
      simp [mem_Q, hs]
  have hf : (univ.erase (0 : ZMod p)).filter (· ∈ Q p) = Q p := by
    ext a
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Q]
    tauto
  rw [sum_congr rfl hχ, sum_sub_distrib, ← mul_sum, sum_boole, hf, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have : ((2 * #(Q p) : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by push_cast [hp1] at h ⊢; linarith
  exact_mod_cast this

theorem two_ne_zero' (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)

/-- The product of two non-squares is a nonzero square. -/
theorem mul_mem_Q_of_not {s u : ZMod p} (hs : s ≠ 0) (hns : ¬IsSquare s) (hu : ¬IsSquare u) :
    s * u ∈ Q p := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ IsSquare.zero)
  refine mem_Q.2 ⟨mul_ne_zero hs hu0, ?_⟩
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hs hu0), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.2 hns, quadraticChar_neg_one_iff_not_isSquare.2 hu]
  norm_num

/-- `∑_{i ∈ ℤ/p} β^{val i} = ∑_{k < p} β^k`. -/
theorem sum_pow_val {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : ZMod p, f i.val = ∑ k ∈ range p, f k :=
  sum_nbij' ZMod.val (fun k => (k : ZMod p)) (fun a _ => mem_range.2 (ZMod.val_lt a))
    (fun _ _ => mem_univ _) (fun a _ => ZMod.natCast_zmod_val a)
    (fun _ hk => ZMod.val_cast_of_lt (mem_range.1 hk)) fun _ _ => rfl

variable {L : Type*} [Field L] {α : L}

variable (p) in
/-- The polynomial `∏_{r ∈ Q} (X - α^r)` over `L`. -/
noncomputable def qrPoly (α : L) : L[X] := ∏ r ∈ Q p, (X - C (α ^ r.val))

theorem qrPoly_monic : (qrPoly p α).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem natDegree_qrPoly : (qrPoly p α).natDegree = #(Q p) := by
  rw [qrPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
    sum_congr rfl fun j _ => natDegree_X_sub_C _]
  simp

theorem eval_qrPoly {r : ZMod p} (hr : r ∈ Q p) : (qrPoly p α).eval (α ^ r.val) = 0 := by
  rw [qrPoly, eval_prod]
  exact prod_eq_zero hr (by simp)

theorem qrPoly_dvd_of (hα : IsPrimitiveRoot α p) {F : L[X]}
    (h : ∀ r ∈ Q p, F.eval (α ^ r.val) = 0) : qrPoly p α ∣ F := by
  refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => ?_) fun r hr => dvd_iff_isRoot.2 (h r hr)
  refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h' => hij ?_).isUnit
  exact ZMod.val_injective p (hα.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h')

/-- `(α^r)^2 = α^{2r}`. -/
theorem sq_pow_val (hα : α ^ p = 1) (r : ZMod p) : (α ^ r.val) ^ 2 = α ^ (2 * r).val := by
  rw [← pow_mul]
  exact CyclicCode.pow_eq_pow_of_cast_eq hα (by simp [mul_comm])

omit [Fact p.Prime] in
theorem pow_val_pow (hα : IsPrimitiveRoot α p) (s : ZMod p) : (α ^ s.val) ^ p = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]

/-- The Frobenius permutes the roots `α^r`, `r ∈ Q`, since `2 Q = Q`. -/
theorem map_frobenius_qrPoly [CharP L 2] (hα : α ^ p = 1) (hp2 : p ≠ 2)
    (h2 : IsSquare (2 : ZMod p)) : (qrPoly p α).map (frobenius L 2) = qrPoly p α := by
  rw [qrPoly, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, frobenius_def, sq_pow_val hα]
  refine prod_nbij' (fun r => 2 * r) (fun r => r / 2) (fun r hr => ?_) (fun r hr => ?_)
    (fun r _ => ?_) (fun r _ => ?_) fun r _ => rfl
  · obtain ⟨h0, hs⟩ := mem_Q.1 hr
    exact mem_Q.2 ⟨mul_ne_zero (two_ne_zero' hp2) h0, h2.mul hs⟩
  · obtain ⟨h0, hs⟩ := mem_Q.1 hr
    exact mem_Q.2 ⟨div_ne_zero h0 (two_ne_zero' hp2), hs.div h2⟩
  · exact mul_div_cancel_left₀ r (two_ne_zero' hp2)
  · exact mul_div_cancel₀ r (two_ne_zero' hp2)

variable [Algebra F2 L]

/-- `∏_{r ∈ Q} (X - α^r)` has coefficients in `𝔽₂`. -/
theorem exists_lift [CharP L 2] (hα : α ^ p = 1) (hp2 : p ≠ 2) (h2 : IsSquare (2 : ZMod p)) :
    ∃ g : F2[X], g.map (algebraMap F2 L) = qrPoly p α := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)
  set x := (qrPoly p α).coeff n
  have hx : x ^ 2 = x := by
    have := congrArg (fun p => AddMonoidAlgebra.coeff p n) (map_frobenius_qrPoly hα hp2 h2)
    simpa [coeff_map, frobenius_def] using this
  have hx' : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, hx, sub_self]
  rcases mul_eq_zero.1 hx' with h | h
  · exact ⟨0, by rw [map_zero, h]⟩
  · exact ⟨1, by rw [map_one, sub_eq_zero.1 h]⟩

variable {g : F2[X]}

theorem monic_of (hg : g.map (algebraMap F2 L) = qrPoly p α) : g.Monic :=
  monic_of_injective (algebraMap F2 L).injective (hg ▸ qrPoly_monic)

theorem natDegree_of (hg : g.map (algebraMap F2 L) = qrPoly p α) : g.natDegree = #(Q p) := by
  rw [← natDegree_map (algebraMap F2 L), hg, natDegree_qrPoly]

theorem dvd_of (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α) :
    g ∣ X ^ p - 1 := by
  rw [← map_dvd_map (algebraMap F2 L) (algebraMap F2 L).injective (monic_of hg), hg]
  refine qrPoly_dvd_of hα fun r _ => ?_
  simp [pow_val_pow hα]

theorem aeval_eq_zero (hg : g.map (algebraMap F2 L) = qrPoly p α) {r : ZMod p}
    (hr : r ∈ Q p) : aeval (α ^ r.val) g = 0 := by
  rw [aeval_def, ← eval_map, hg, eval_qrPoly hr]

instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A word lies in the quadratic residue code iff its polynomial vanishes at `α^r`, `r ∈ Q`. -/
theorem mem_gen_iff (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α)
    {c : ZMod p → F2} : c ∈ gen p g ↔ ∀ r ∈ Q p, aeval (α ^ r.val) (toPoly F2 c) = 0 := by
  refine ⟨fun hc r hr => aeval_toPoly_eq_zero hc (pow_val_pow hα r) (aeval_eq_zero hg hr),
    fun h => ?_⟩
  have hdvd : g ∣ toPoly F2 c := by
    rw [← map_dvd_map (algebraMap F2 L) (algebraMap F2 L).injective (monic_of hg), hg]
    exact qrPoly_dvd_of hα fun r hr => by rw [eval_map_algebraMap]; exact h r hr
  obtain ⟨f, hf⟩ := hdvd
  exact mem_gen.2 ⟨f, by rw [← hf, fold_toPoly]⟩

theorem finrank_gen (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α) :
    finrank F2 (gen p g) = p - #(Q p) := by
  rw [CyclicCode.finrank_gen (monic_of hg) (dvd_of hα hg), natDegree_of hg]

theorem aeval_toPoly_one (hα : IsPrimitiveRoot α p) {s : ZMod p} (hs : s ≠ 0) :
    aeval (α ^ s.val) (toPoly F2 (1 : ZMod p → F2)) = 0 := by
  rw [aeval_toPoly]
  simp only [Pi.one_apply, map_one, one_mul]
  rw [sum_pow_val (p := p) (M := L) fun k => (α ^ s.val) ^ k]
  have hcop : s.val.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.2
    (Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.2 hs) (ZMod.val_lt s))).symm
  exact (hα.pow_of_coprime _ hcop).geom_sum_eq_zero (Fact.out : p.Prime).one_lt

/-- The all-ones word lies in the quadratic residue code. -/
theorem one_mem (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α) :
    (1 : ZMod p → F2) ∈ gen p g :=
  (mem_gen_iff hα hg).2 fun _ hr => aeval_toPoly_one hα (mem_Q.1 hr).1

theorem sum_one (hp2 : p ≠ 2) : ∑ i, (1 : ZMod p → F2) i = 1 := by
  simp only [Pi.one_apply, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  exact ZMod.natCast_eq_one_iff_odd.2 ((Fact.out : p.Prime).odd_of_ne_two hp2)

theorem aeval_one_toPoly (c : ZMod p → F2) :
    aeval (1 : L) (toPoly F2 c) = algebraMap F2 L (∑ i, c i) := by
  rw [aeval_toPoly, map_sum]
  simp

theorem eq_one_of_ne_zero {x : F2} (hx : x ≠ 0) : x = 1 := by
  revert x
  decide

/-- Permuting the positions by `i ↦ u i` does not change the weight. -/
theorem hammingNorm_comp_mul (c : ZMod p → F2) {u : ZMod p} (hu : u ≠ 0) :
    hammingNorm (fun i => c (u⁻¹ * i)) = hammingNorm c :=
  card_equiv (Equiv.mulLeft₀ u⁻¹ (inv_ne_zero hu)) (by simp)

theorem sum_comp_mul (c : ZMod p → F2) {u : ZMod p} (hu : u ≠ 0) :
    ∑ i, c (u⁻¹ * i) = ∑ i, c i :=
  Equiv.sum_comp (Equiv.mulLeft₀ u⁻¹ (inv_ne_zero hu)) c

/-- `c'(β) = c(β^u)` for the permuted word `c'(i) = c(u⁻¹ i)`. -/
theorem aeval_toPoly_comp (c : ZMod p → F2) {u : ZMod p} (hu : u ≠ 0) {β : L}
    (hβ : β ^ p = 1) :
    aeval β (toPoly F2 fun i => c (u⁻¹ * i)) = aeval (β ^ u.val) (toPoly F2 c) := by
  rw [aeval_toPoly, aeval_toPoly]
  have h : ∀ i : ZMod p, algebraMap F2 L (c (u⁻¹ * i)) * β ^ i.val =
      (fun j => algebraMap F2 L (c j) * (β ^ u.val) ^ j.val) (u⁻¹ * i) := by
    intro i
    simp only
    rw [← pow_mul]
    congr 1
    exact CyclicCode.pow_eq_pow_of_cast_eq hβ (by simp [hu])
  rw [sum_congr rfl fun i _ => h i]
  exact Equiv.sum_comp (Equiv.mulLeft₀ u⁻¹ (inv_ne_zero hu))
    (fun j => algebraMap F2 L (c j) * (β ^ u.val) ^ j.val)

/-- **The key identity.** For an odd-weight word `c` of the quadratic residue code and a
non-square `u`, the cyclic product of `c` and its permutation `i ↦ c(u⁻¹ i)` is the all-ones
word: it vanishes at every `α^s`, `s ≠ 0`, and equals `1` at `1`. -/
theorem fold_mul_comp_eq_one (hα : IsPrimitiveRoot α p) (hp2 : p ≠ 2)
    (hg : g.map (algebraMap F2 L) = qrPoly p α) {c : ZMod p → F2} (hc : c ∈ gen p g)
    (hsum : ∑ i, c i ≠ 0) {u : ZMod p} (hu : ¬IsSquare u) :
    fold F2 p (toPoly F2 c * toPoly F2 fun i => c (u⁻¹ * i)) = 1 := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ IsSquare.zero)
  set c' : ZMod p → F2 := fun i => c (u⁻¹ * i) with hc'
  have hαp : α ^ p = 1 := hα.pow_eq_one
  have h1 : ∀ v : ZMod p → F2, ∑ i, v i ≠ 0 → aeval (1 : L) (toPoly F2 v) = 1 := by
    intro v hv
    rw [aeval_one_toPoly, eq_one_of_ne_zero hv, map_one]
  have hval : ∀ s : ZMod p, aeval (α ^ s.val) (toPoly F2 (fold F2 p (toPoly F2 c * toPoly F2 c')))
      = aeval (α ^ s.val) (toPoly F2 (1 : ZMod p → F2)) := by
    intro s
    rw [← aeval_eq_aeval_toPoly_fold (pow_val_pow hα s), map_mul]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [ZMod.val_zero, pow_zero]
      rw [h1 c hsum, h1 c' (by rwa [hc', sum_comp_mul c hu0]),
        h1 1 (by rw [sum_one hp2]; exact one_ne_zero), mul_one]
    · rw [aeval_toPoly_one hα hs0]
      by_cases hsq : IsSquare s
      · rw [(mem_gen_iff hα hg).1 hc s (mem_Q.2 ⟨hs0, hsq⟩), zero_mul]
      · rw [hc', aeval_toPoly_comp c hu0 (pow_val_pow hα s), ← pow_mul,
          CyclicCode.pow_eq_pow_of_cast_eq hαp (a := s.val * u.val) (b := (s * u).val) (by simp),
          (mem_gen_iff hα hg).1 hc _ (mul_mem_Q_of_not hs0 hsq hu), mul_zero]
  have hpoly : toPoly F2 (fold F2 p (toPoly F2 c * toPoly F2 c')) =
      toPoly F2 (1 : ZMod p → F2) := by
    apply map_injective (algebraMap F2 L) (algebraMap F2 L).injective
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun s : ZMod p => α ^ s.val)
      (fun a b h => ZMod.val_injective p (hα.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h))
      (fun s => by rw [eval_map_algebraMap, eval_map_algebraMap]; exact hval s) ?_
    rw [natDegree_map, natDegree_map, ZMod.card]
    exact max_lt (natDegree_toPoly_lt _) (natDegree_toPoly_lt _)
  rw [← fold_toPoly (fold F2 p (toPoly F2 c * toPoly F2 c')), hpoly, fold_toPoly]

omit [Fact p.Prime] in
theorem hammingNorm_one [NeZero p] : hammingNorm (1 : ZMod p → F2) = p := by
  simp [hammingNorm]

/-- **The square root bound.** Every odd-weight word `c` of the quadratic residue code has
`wt(c)² ≥ p`. -/
theorem sq_le_hammingNorm (hα : IsPrimitiveRoot α p) (hp2 : p ≠ 2)
    (hg : g.map (algebraMap F2 L) = qrPoly p α) {c : ZMod p → F2} (hc : c ∈ gen p g)
    (hsum : ∑ i, c i ≠ 0) : p ≤ hammingNorm c ^ 2 := by
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (ringChar_ne_two hp2)
  have hu0 : u ≠ 0 := fun h => hu (h ▸ IsSquare.zero)
  have hw := hammingNorm_fold_mul_le c fun i => c (u⁻¹ * i)
  rw [fold_mul_comp_eq_one hα hp2 hg hc hsum hu, hammingNorm_comp_mul c hu0,
    hammingNorm_one] at hw
  rw [sq]
  exact hw

/-- **The refined square root bound.** If `-1` is a non-square (`p ≡ 3 mod 4`), every
odd-weight word `c` of the quadratic residue code has `wt(c)² - wt(c) + 1 ≥ p`. -/
theorem add_le_sq (hα : IsPrimitiveRoot α p) (hp2 : p ≠ 2) (hneg : ¬IsSquare (-1 : ZMod p))
    (hg : g.map (algebraMap F2 L) = qrPoly p α) {c : ZMod p → F2} (hc : c ∈ gen p g)
    (hsum : ∑ i, c i ≠ 0) : p + hammingNorm c ≤ hammingNorm c ^ 2 + 1 := by
  have hw := hammingNorm_fold_mul_neg_add_le c
  have e : (fun i => c (-i)) = fun i => c ((-1)⁻¹ * i) := by
    ext i
    simp
  rw [e, fold_mul_comp_eq_one hα hp2 hg hc hsum hneg, hammingNorm_one] at hw
  exact hw

omit [Fact p.Prime] in
/-- A binary word with nonzero coordinate sum has odd weight. -/
theorem odd_of_sum_ne_zero [NeZero p] {c : ZMod p → F2} (h : ∑ i, c i ≠ 0) :
    Odd (hammingNorm c) := by
  have hs : ∑ i, c i = (hammingNorm c : F2) := by
    rw [← sum_filter_ne_zero, sum_congr rfl fun i hi => eq_one_of_ne_zero (mem_filter.1 hi).2,
      sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hs] at h
  exact ZMod.natCast_eq_one_iff_odd.1 (eq_one_of_ne_zero h)

/-- For `p ≡ 7 mod 8` the quadratic residue code contains its dual: `-1` is a non-square, so no
two quadratic residues sum to zero. -/
theorem dual_le (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α)
    (hp8 : p % 8 = 7) : (gen p g).dual ≤ gen p g := by
  have hneg : ¬IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  obtain ⟨h, hh⟩ := dvd_of hα hg
  refine dual_le_of_roots hα hh.symm (monic_of hg) ((Q p).image ZMod.val)
    (fun j hj => ?_) ?_ ?_
  · obtain ⟨r, -, rfl⟩ := mem_image.1 hj
    exact ZMod.val_lt r
  · rw [hg, qrPoly, prod_image fun a _ b _ h => ZMod.val_injective p h]
  · intro i hi j hj hdvd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hj
    obtain ⟨-, has⟩ := mem_Q.1 ha
    obtain ⟨hb0, hbs⟩ := mem_Q.1 hb
    have hab : a + b = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      simpa using this
    apply hneg
    have : (-1 : ZMod p) = a / b := by
      rw [eq_div_iff hb0]
      linear_combination (-1 : ZMod p) * hab
    rw [this]
    exact has.div hbs

/-- For `p ≡ 7 mod 8`, the dual of the quadratic residue code is its even-weight subcode. -/
theorem mem_dual_of_sum_eq_zero (hα : IsPrimitiveRoot α p)
    (hg : g.map (algebraMap F2 L) = qrPoly p α) (hp8 : p % 8 = 7) {x : ZMod p → F2}
    (hx : x ∈ gen p g) (hsum : ∑ i, x i = 0) : x ∈ (gen p g).dual := by
  have hp2 : p ≠ 2 := by omega
  have hC := finrank_gen hα hg
  have hQ := two_mul_card_Q hp2
  set C := gen p g
  let σ : (ZMod p → F2) →ₗ[F2] F2 := ∑ i, LinearMap.proj i
  have hσ : ∀ v, σ v = ∑ i, v i := fun v => by simp [σ]
  set E := C ⊓ LinearMap.ker σ
  have hdE : C.dual ≤ E := by
    intro y hy
    refine Submodule.mem_inf.2 ⟨dual_le hα hg hp8 hy, ?_⟩
    rw [LinearMap.mem_ker, hσ, ← one_dotProduct]
    exact (LinearCode.mem_dual.1 hy) 1 (one_mem hα hg)
  have hEC : E < C := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have h1 : (1 : ZMod p → F2) ∈ E := h ▸ one_mem hα hg
    have := (Submodule.mem_inf.1 h1).2
    rw [LinearMap.mem_ker, hσ, sum_one hp2] at this
    exact one_ne_zero this
  have hfin := Submodule.finrank_lt_finrank_of_lt hEC
  have hdim := LinearCode.finrank_dual_add_finrank C
  rw [ZMod.card] at hdim
  have hEq : C.dual = E := Submodule.eq_of_le_of_finrank_le hdE (by omega)
  rw [hEq]
  exact Submodule.mem_inf.2 ⟨hx, by rw [LinearMap.mem_ker, hσ, hsum]⟩

theorem dual_le_dual_dual (hα : IsPrimitiveRoot α p)
    (hg : g.map (algebraMap F2 L) = qrPoly p α) (hp8 : p % 8 = 7) :
    (gen p g).dual ≤ (gen p g).dual.dual := by
  rw [LinearCode.dual_dual]
  exact dual_le hα hg hp8

open QuditStabCode

/-- The quantum quadratic residue code encodes one qubit. -/
theorem numLogical_eq (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α)
    (hp8 : p % 8 = 7) : (ofCSS (dual_le_dual_dual hα hg hp8)).numLogical = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hq := (quantum_params (p := 2) (dual_le hα hg hp8) (d := 0)
    fun _ _ _ => Nat.zero_le _).1
  have hC : finrank (ZMod 2) (gen p g) = p - #(Q p) := finrank_gen hα hg
  erw [hC] at hq
  have hQ := two_mul_card_Q hp2
  omega

/-- **Distance of quantum QR codes.** Every nontrivial logical operator is an odd-weight word
`c` of the quadratic residue code, so `wt(c)² - wt(c) + 1 ≥ p`. Hence the distance is at least
any `d` such that no odd `w < d` satisfies this. -/
theorem le_distance (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α)
    (hp8 : p % 8 = 7) {d : ℕ} (hd : ∀ w < d, Odd w → w ^ 2 + 1 < p + w) :
    (d : ℕ∞) ≤ (ofCSS (dual_le_dual_dual hα hg hp8)).distance := by
  have hp2 : p ≠ 2 := by omega
  have hneg : ¬IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  rw [le_distance_iff, distGE_ofCSS_iff, LinearCode.dual_dual]
  have key : ∀ x ∈ gen p g, hammingNorm x < d → x ∈ (gen p g).dual := by
    intro x hx hw
    by_contra hn
    have hs : ∑ i, x i ≠ 0 := fun hs => hn (mem_dual_of_sum_eq_zero hα hg hp8 hx hs)
    have h1 := add_le_sq hα hp2 hneg hg hx hs
    have h2 := hd _ hw (odd_of_sum_ne_zero hs)
    omega
  exact ⟨key, key⟩

/-- **Quantum quadratic residue codes.** For `p ≡ 7 mod 8`, the qubit CSS code with both check
codes the dual of the quadratic residue code has one logical qubit and distance `d` with
`d² ≥ p`. -/
theorem exists_quantum (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap F2 L) = qrPoly p α)
    (hp8 : p % 8 = 7) :
    ∃ S : QuditStabCode 2 (ZMod p), S.numLogical = 1 ∧ (p : ℕ∞) ≤ S.distance ^ 2 := by
  refine ⟨_, numLogical_eq hα hg hp8, ?_⟩
  have hd : ∀ D : ℕ, D ^ 2 < p →
      ((D + 1 : ℕ) : ℕ∞) ≤ (ofCSS (dual_le_dual_dual hα hg hp8)).distance := by
    intro D hD
    refine le_distance hα hg hp8 fun w hw hodd => ?_
    have h1 : w ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 1 ≤ w := hodd.pos
    omega
  generalize (ofCSS (dual_le_dual_dual hα hg hp8)).distance = D at hd
  induction D using ENat.recTopCoe with
  | top => simp
  | coe D =>
    by_contra hlt
    have hD : D ^ 2 < p := by
      by_contra h'
      exact hlt (by exact_mod_cast not_lt.1 h')
    have := hd D hD
    have : D + 1 ≤ D := by exact_mod_cast this
    omega

/-- `𝔽_{2^{p-1}}` contains a primitive `p`-th root of unity, since `p ∣ 2^{p-1} - 1`. -/
theorem exists_primitive_root (hp2 : p ≠ 2) :
    ∃ α : GaloisField 2 (p - 1), IsPrimitiveRoot α p := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨ζ, hζ⟩ := QuantumHamming.exists_primitive (p - 1) (by omega)
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, ZMod.pow_card_sub_one_eq_one (two_ne_zero' hp2), sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have h2 : 2 ≤ 2 ^ (p - 1) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨ζ ^ k, hζ.pow (by omega) (by rw [hk, mul_comm])⟩

/-- **Quantum quadratic residue codes** `[[p, 1, d]]` with `d² ≥ p` exist for every prime
`p ≡ 7 mod 8` (`p = 7, 23, 31, 47, 71, …`). -/
theorem exists_quantumQR (hp8 : p % 8 = 7) :
    ∃ S : QuditStabCode 2 (ZMod p), S.numLogical = 1 ∧ (p : ℕ∞) ≤ S.distance ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨α, hα⟩ := exists_primitive_root hp2
  have h2 : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inr hp8)
  obtain ⟨g, hg⟩ := exists_lift hα.pow_eq_one hp2 h2
  exact exists_quantum hα hg hp8

/-- **The quantum Golay code** `[[23, 1, 7]]`: the quantum quadratic residue code for `p = 23`.
Its logical operators have odd weight `w` with `w² - w + 1 ≥ 23`, so `w ≥ 7`. -/
theorem exists_quantumGolay :
    ∃ S : QuditStabCode 2 (ZMod 23), S.numLogical = 1 ∧ 7 ≤ S.distance := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨α, hα⟩ := exists_primitive_root (p := 23) (by norm_num)
  have h2 : IsSquare (2 : ZMod 23) :=
    (ZMod.exists_sq_eq_two_iff (by norm_num)).2 (Or.inr (by norm_num))
  obtain ⟨g, hg⟩ := exists_lift hα.pow_eq_one (by norm_num) h2
  refine ⟨_, numLogical_eq hα hg (by norm_num), ?_⟩
  exact_mod_cast le_distance hα hg (by norm_num) (d := 7) (by decide)

end QR

end CyclicCode
