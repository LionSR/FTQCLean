/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.QuditBCH
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime

/-!
# Quadratic residue codes over `𝔽_ℓ` and quantum QR codes for qudits

Let `ℓ ≠ p` be primes with `p` odd and `ℓ` a square modulo `p`, let `α` be a primitive `p`-th root
of unity in a field `L ⊇ 𝔽_ℓ`, and let `Q ⊆ 𝔽_p^×` be the set of nonzero squares. Since `ℓ Q = Q`,
the polynomial `∏_{r ∈ Q} (X - α^r)` is fixed by `x ↦ x^ℓ` and has coefficients in `𝔽_ℓ`
(`QuditQR.exists_lift`). It generates the quadratic residue code `C` over `𝔽_ℓ`, of dimension
`(p + 1) / 2`: a word lies in `C` iff its polynomial vanishes at `α^r` for every `r ∈ Q`
(`QuditQR.mem_gen_iff`).

**Square root bound** (`QuditQR.sq_le_hammingNorm`, `QuditQR.add_le_sq`). If `c ∈ C` has
`∑ c_i ≠ 0`, the cyclic product of `c` with its permutation by a non-square `u` vanishes at every
`α^s`, `s ≠ 0`, so it is a nonzero multiple of the all-ones word, and `wt(c)² ≥ p`. With
`u = -1` (when `p ≡ 3 mod 4`) this improves to `wt(c)² - wt(c) + 1 ≥ p`.

**Quantum QR codes** (`QuditQR.exists_quditQR`). For `p ≡ 3 mod 4`, `C` contains its dual, the
dual is the subcode `{∑ c_i = 0}`, and the qudit CSS code built from `C^⊥` is a `[[p, 1, d]]_ℓ`
code with `d² - d + 1 ≥ p`. For example `ℓ = 3`, `p = 11` gives a ternary `[[11, 1, ≥ 4]]_3`
code, and `ℓ = 5`, `p = 11` a `[[11, 1, ≥ 4]]_5` code.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 16, §6.
* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inf. Theory 52 (2006).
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

instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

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

omit [Fact p.Prime] in
theorem pow_val_pow (hα : IsPrimitiveRoot α p) (s : ZMod p) : (α ^ s.val) ^ p = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]

end QR

end CyclicCode

namespace CyclicCode.QuditQR

variable {ℓ : ℕ} [Fact ℓ.Prime] {p : ℕ} [Fact p.Prime]

/-- `ℓ` is nonzero modulo `p` when `ℓ ≠ p`. -/
theorem natCast_ne_zero (hℓp : ℓ ≠ p) : (ℓ : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact hℓp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 h).symm

/-- `p` is nonzero in `𝔽_ℓ` when `ℓ ≠ p`. -/
theorem natCast_ne_zero' (hℓp : ℓ ≠ p) : (p : ZMod ℓ) ≠ 0 := natCast_ne_zero hℓp.symm

variable {L : Type*} [Field L] {α : L}

omit [Fact ℓ.Prime] in
/-- `(α^r)^ℓ = α^{ℓ r}`. -/
theorem pow_val_pow_ℓ (hα : α ^ p = 1) (r : ZMod p) :
    (α ^ r.val) ^ ℓ = α ^ ((ℓ : ZMod p) * r).val := by
  rw [← pow_mul]
  exact CyclicCode.pow_eq_pow_of_cast_eq hα (by simp [mul_comm])

/-- The Frobenius `x ↦ x^ℓ` permutes the roots `α^r`, `r ∈ Q`, since `ℓ Q = Q`. -/
theorem map_frobenius_qrPoly [CharP L ℓ] (hα : α ^ p = 1) (hℓp : ℓ ≠ p)
    (hℓ : IsSquare (ℓ : ZMod p)) : (QR.qrPoly p α).map (frobenius L ℓ) = QR.qrPoly p α := by
  rw [QR.qrPoly, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, frobenius_def, pow_val_pow_ℓ hα]
  have h0 := natCast_ne_zero hℓp
  refine prod_nbij' (fun r => (ℓ : ZMod p) * r) (fun r => r / ℓ) (fun r hr => ?_) (fun r hr => ?_)
    (fun r _ => ?_) (fun r _ => ?_) fun r _ => rfl
  · obtain ⟨hr0, hs⟩ := QR.mem_Q.1 hr
    exact QR.mem_Q.2 ⟨mul_ne_zero h0 hr0, hℓ.mul hs⟩
  · obtain ⟨hr0, hs⟩ := QR.mem_Q.1 hr
    exact QR.mem_Q.2 ⟨div_ne_zero hr0 h0, hs.div hℓ⟩
  · exact mul_div_cancel_left₀ r h0
  · exact mul_div_cancel₀ r h0

variable [Algebra (ZMod ℓ) L]

/-- `∏_{r ∈ Q} (X - α^r)` has coefficients in `𝔽_ℓ`. -/
theorem exists_lift [CharP L ℓ] (hα : α ^ p = 1) (hℓp : ℓ ≠ p) (hℓ : IsSquare (ℓ : ZMod p)) :
    ∃ g : (ZMod ℓ)[X], g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α := by
  refine (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => ?_)
  have hx : ((QR.qrPoly p α).coeff n) ^ ℓ = (QR.qrPoly p α).coeff n := by
    have := congrArg (fun q => q.coeff n) (map_frobenius_qrPoly hα hℓp hℓ)
    simpa [coeff_map, frobenius_def] using this
  exact QuditBCH.exists_algebraMap_eq_of_pow_eq hx

variable {g : (ZMod ℓ)[X]}

theorem monic_of (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) : g.Monic :=
  monic_of_injective (algebraMap (ZMod ℓ) L).injective (hg ▸ QR.qrPoly_monic)

theorem natDegree_of (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) :
    g.natDegree = #(QR.Q p) := by
  rw [← natDegree_map (algebraMap (ZMod ℓ) L), hg, QR.natDegree_qrPoly]

theorem dvd_of (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) :
    g ∣ X ^ p - 1 := by
  rw [← map_dvd_map (algebraMap (ZMod ℓ) L) (algebraMap (ZMod ℓ) L).injective (monic_of hg), hg]
  refine QR.qrPoly_dvd_of hα fun r _ => ?_
  simp [QR.pow_val_pow hα]

theorem aeval_eq_zero (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) {r : ZMod p}
    (hr : r ∈ QR.Q p) : aeval (α ^ r.val) g = 0 := by
  rw [aeval_def, ← eval_map, hg, QR.eval_qrPoly hr]

/-- A word lies in the quadratic residue code iff its polynomial vanishes at `α^r`, `r ∈ Q`. -/
theorem mem_gen_iff (hα : IsPrimitiveRoot α p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) {c : ZMod p → ZMod ℓ} :
    c ∈ gen p g ↔ ∀ r ∈ QR.Q p, aeval (α ^ r.val) (toPoly (ZMod ℓ) c) = 0 := by
  refine ⟨fun hc r hr => aeval_toPoly_eq_zero hc (QR.pow_val_pow hα r) (aeval_eq_zero hg hr),
    fun h => ?_⟩
  have hdvd : g ∣ toPoly (ZMod ℓ) c := by
    rw [← map_dvd_map (algebraMap (ZMod ℓ) L) (algebraMap (ZMod ℓ) L).injective (monic_of hg),
      hg]
    exact QR.qrPoly_dvd_of hα fun r hr => by rw [eval_map_algebraMap]; exact h r hr
  obtain ⟨f, hf⟩ := hdvd
  exact mem_gen.2 ⟨f, by rw [← hf, fold_toPoly]⟩

theorem finrank_gen (hα : IsPrimitiveRoot α p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) :
    finrank (ZMod ℓ) (gen p g) = p - #(QR.Q p) := by
  rw [CyclicCode.finrank_gen (monic_of hg) (dvd_of hα hg), natDegree_of hg]

theorem aeval_toPoly_smul_one (hα : IsPrimitiveRoot α p) (κ : ZMod ℓ) {s : ZMod p}
    (hs : s ≠ 0) : aeval (α ^ s.val) (toPoly (ZMod ℓ) (κ • (1 : ZMod p → ZMod ℓ))) = 0 := by
  rw [aeval_toPoly]
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← mul_sum, sum_pow_val_eq hα hs, mul_zero]
where
  sum_pow_val_eq (hα : IsPrimitiveRoot α p) {s : ZMod p} (hs : s ≠ 0) :
      ∑ i : ZMod p, (α ^ s.val) ^ i.val = 0 := by
    rw [QR.sum_pow_val (p := p) (M := L) fun k => (α ^ s.val) ^ k]
    have hcop : s.val.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.2
      (Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.2 hs) (ZMod.val_lt s))).symm
    exact (hα.pow_of_coprime _ hcop).geom_sum_eq_zero (Fact.out : p.Prime).one_lt

/-- The all-ones word lies in the quadratic residue code. -/
theorem one_mem (hα : IsPrimitiveRoot α p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) :
    (1 : ZMod p → ZMod ℓ) ∈ gen p g := by
  refine (mem_gen_iff hα hg).2 fun _ hr => ?_
  have := aeval_toPoly_smul_one hα (1 : ZMod ℓ) (QR.mem_Q.1 hr).1
  rwa [one_smul] at this

theorem sum_one : ∑ i, (1 : ZMod p → ZMod ℓ) i = p := by
  simp only [Pi.one_apply, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]

theorem aeval_one_toPoly (c : ZMod p → ZMod ℓ) :
    aeval (1 : L) (toPoly (ZMod ℓ) c) = algebraMap (ZMod ℓ) L (∑ i, c i) := by
  rw [aeval_toPoly, map_sum]
  simp

theorem hammingNorm_comp_mul (c : ZMod p → ZMod ℓ) {u : ZMod p} (hu : u ≠ 0) :
    hammingNorm (fun i => c (u⁻¹ * i)) = hammingNorm c :=
  card_equiv (Equiv.mulLeft₀ u⁻¹ (inv_ne_zero hu)) (by simp)

theorem sum_comp_mul (c : ZMod p → ZMod ℓ) {u : ZMod p} (hu : u ≠ 0) :
    ∑ i, c (u⁻¹ * i) = ∑ i, c i :=
  Equiv.sum_comp (Equiv.mulLeft₀ u⁻¹ (inv_ne_zero hu)) c

/-- `c'(β) = c(β^u)` for the permuted word `c'(i) = c(u⁻¹ i)`. -/
theorem aeval_toPoly_comp (c : ZMod p → ZMod ℓ) {u : ZMod p} (hu : u ≠ 0) {β : L}
    (hβ : β ^ p = 1) :
    aeval β (toPoly (ZMod ℓ) fun i => c (u⁻¹ * i)) = aeval (β ^ u.val) (toPoly (ZMod ℓ) c) := by
  rw [aeval_toPoly, aeval_toPoly]
  have h : ∀ i : ZMod p, algebraMap (ZMod ℓ) L (c (u⁻¹ * i)) * β ^ i.val =
      (fun j => algebraMap (ZMod ℓ) L (c j) * (β ^ u.val) ^ j.val) (u⁻¹ * i) := by
    intro i
    simp only
    rw [← pow_mul]
    congr 1
    exact CyclicCode.pow_eq_pow_of_cast_eq hβ (by simp [hu])
  rw [sum_congr rfl fun i _ => h i]
  exact Equiv.sum_comp (Equiv.mulLeft₀ u⁻¹ (inv_ne_zero hu))
    (fun j => algebraMap (ZMod ℓ) L (c j) * (β ^ u.val) ^ j.val)

/-- **The key identity.** For a word `c` of the quadratic residue code with `∑ c_i ≠ 0` and a
non-square `u`, the cyclic product of `c` and `i ↦ c(u⁻¹ i)` is the constant word
`(∑ c_i)² / p`. -/
theorem fold_mul_comp_eq (hα : IsPrimitiveRoot α p) (hℓp : ℓ ≠ p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) {c : ZMod p → ZMod ℓ}
    (hc : c ∈ gen p g) {u : ZMod p} (hu : ¬IsSquare u) :
    fold (ZMod ℓ) p (toPoly (ZMod ℓ) c * toPoly (ZMod ℓ) fun i => c (u⁻¹ * i)) =
      ((∑ i, c i) ^ 2 * (p : ZMod ℓ)⁻¹) • (1 : ZMod p → ZMod ℓ) := by
  have hu0 : u ≠ 0 := fun h => hu (h ▸ IsSquare.zero)
  set c' : ZMod p → ZMod ℓ := fun i => c (u⁻¹ * i) with hc'
  set κ := (∑ i, c i) ^ 2 * (p : ZMod ℓ)⁻¹
  have hαp : α ^ p = 1 := hα.pow_eq_one
  have hp0 := natCast_ne_zero' hℓp
  have hval : ∀ s : ZMod p,
      aeval (α ^ s.val) (toPoly (ZMod ℓ) (fold (ZMod ℓ) p (toPoly (ZMod ℓ) c * toPoly (ZMod ℓ) c')))
      = aeval (α ^ s.val) (toPoly (ZMod ℓ) (κ • (1 : ZMod p → ZMod ℓ))) := by
    intro s
    rw [← aeval_eq_aeval_toPoly_fold (QR.pow_val_pow hα s), map_mul]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [ZMod.val_zero, pow_zero]
      rw [aeval_one_toPoly, aeval_one_toPoly, aeval_one_toPoly, hc', sum_comp_mul c hu0,
        ← map_mul]
      congr 1
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, sum_const, card_univ,
        ZMod.card, nsmul_eq_mul, κ]
      field_simp
    · rw [aeval_toPoly_smul_one hα κ hs0]
      by_cases hsq : IsSquare s
      · rw [(mem_gen_iff hα hg).1 hc s (QR.mem_Q.2 ⟨hs0, hsq⟩), zero_mul]
      · rw [hc', aeval_toPoly_comp c hu0 (QR.pow_val_pow hα s), ← pow_mul,
          CyclicCode.pow_eq_pow_of_cast_eq hαp (a := s.val * u.val) (b := (s * u).val) (by simp),
          (mem_gen_iff hα hg).1 hc _ (QR.mul_mem_Q_of_not hs0 hsq hu), mul_zero]
  have hpoly : toPoly (ZMod ℓ) (fold (ZMod ℓ) p (toPoly (ZMod ℓ) c * toPoly (ZMod ℓ) c')) =
      toPoly (ZMod ℓ) (κ • (1 : ZMod p → ZMod ℓ)) := by
    apply map_injective (algebraMap (ZMod ℓ) L) (algebraMap (ZMod ℓ) L).injective
    refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun s : ZMod p => α ^ s.val)
      (fun a b h => ZMod.val_injective p (hα.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h))
      (fun s => by rw [eval_map_algebraMap, eval_map_algebraMap]; exact hval s) ?_
    rw [natDegree_map, natDegree_map, ZMod.card]
    exact max_lt (natDegree_toPoly_lt _) (natDegree_toPoly_lt _)
  rw [← fold_toPoly (fold (ZMod ℓ) p (toPoly (ZMod ℓ) c * toPoly (ZMod ℓ) c')), hpoly,
    fold_toPoly]

theorem hammingNorm_smul_one {κ : ZMod ℓ} (hκ : κ ≠ 0) :
    hammingNorm (κ • (1 : ZMod p → ZMod ℓ)) = p := by
  simp [hammingNorm, hκ]

theorem const_ne_zero (hℓp : ℓ ≠ p) {c : ZMod p → ZMod ℓ} (hsum : ∑ i, c i ≠ 0) :
    (∑ i, c i) ^ 2 * (p : ZMod ℓ)⁻¹ ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 hsum) (inv_ne_zero (natCast_ne_zero' hℓp))

/-- **The square root bound over `𝔽_ℓ`.** Every word `c` of the quadratic residue code with
`∑ c_i ≠ 0` has `wt(c)² ≥ p`. -/
theorem sq_le_hammingNorm (hα : IsPrimitiveRoot α p) (hp2 : p ≠ 2) (hℓp : ℓ ≠ p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) {c : ZMod p → ZMod ℓ}
    (hc : c ∈ gen p g) (hsum : ∑ i, c i ≠ 0) : p ≤ hammingNorm c ^ 2 := by
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (QR.ringChar_ne_two hp2)
  have hu0 : u ≠ 0 := fun h => hu (h ▸ IsSquare.zero)
  have hw := hammingNorm_fold_mul_le c fun i => c (u⁻¹ * i)
  rw [fold_mul_comp_eq hα hℓp hg hc hu, hammingNorm_comp_mul c hu0,
    hammingNorm_smul_one (const_ne_zero hℓp hsum)] at hw
  rw [sq]
  exact hw

/-- **The refined square root bound over `𝔽_ℓ`.** If `-1` is a non-square modulo `p`, every word
`c` of the quadratic residue code with `∑ c_i ≠ 0` has `wt(c)² - wt(c) + 1 ≥ p`. -/
theorem add_le_sq (hα : IsPrimitiveRoot α p) (hℓp : ℓ ≠ p) (hneg : ¬IsSquare (-1 : ZMod p))
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) {c : ZMod p → ZMod ℓ}
    (hc : c ∈ gen p g) (hsum : ∑ i, c i ≠ 0) : p + hammingNorm c ≤ hammingNorm c ^ 2 + 1 := by
  have hw := hammingNorm_fold_mul_neg_add_le c
  have e : (fun i => c (-i)) = fun i => c ((-1)⁻¹ * i) := by
    ext i
    simp
  rw [e, fold_mul_comp_eq hα hℓp hg hc hneg,
    hammingNorm_smul_one (const_ne_zero hℓp hsum)] at hw
  exact hw

/-- For `p ≡ 3 mod 4` the quadratic residue code over `𝔽_ℓ` contains its dual. -/
theorem dual_le (hα : IsPrimitiveRoot α p) (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α)
    (hp4 : p % 4 = 3) : (gen p g).dual ≤ gen p g := by
  have hneg : ¬IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  obtain ⟨h, hh⟩ := dvd_of hα hg
  refine dual_le_of_roots hα hh.symm (monic_of hg) ((QR.Q p).image ZMod.val)
    (fun j hj => ?_) ?_ ?_
  · obtain ⟨r, -, rfl⟩ := mem_image.1 hj
    exact ZMod.val_lt r
  · rw [hg, QR.qrPoly, prod_image fun a _ b _ h => ZMod.val_injective p h]
  · intro i hi j hj hdvd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hj
    obtain ⟨-, has⟩ := QR.mem_Q.1 ha
    obtain ⟨hb0, hbs⟩ := QR.mem_Q.1 hb
    have hab : a + b = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      simpa using this
    apply hneg
    have : (-1 : ZMod p) = a / b := by
      rw [eq_div_iff hb0]
      linear_combination (-1 : ZMod p) * hab
    rw [this]
    exact has.div hbs

/-- For `p ≡ 3 mod 4`, the dual of the quadratic residue code over `𝔽_ℓ` is its subcode
`{∑ c_i = 0}`. -/
theorem mem_dual_of_sum_eq_zero (hα : IsPrimitiveRoot α p) (hℓp : ℓ ≠ p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) (hp4 : p % 4 = 3)
    {x : ZMod p → ZMod ℓ} (hx : x ∈ gen p g) (hsum : ∑ i, x i = 0) : x ∈ (gen p g).dual := by
  have hp2 : p ≠ 2 := by omega
  have hC := finrank_gen hα hg
  have hQ := QR.two_mul_card_Q hp2
  set C := gen p g
  let σ : (ZMod p → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ := ∑ i, LinearMap.proj i
  have hσ : ∀ v, σ v = ∑ i, v i := fun v => by simp [σ]
  set E := C ⊓ LinearMap.ker σ
  have hdE : C.dual ≤ E := by
    intro y hy
    refine Submodule.mem_inf.2 ⟨dual_le hα hg hp4 hy, ?_⟩
    rw [LinearMap.mem_ker, hσ, ← one_dotProduct]
    exact (LinearCode.mem_dual.1 hy) 1 (one_mem hα hg)
  have hEC : E < C := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have h1 : (1 : ZMod p → ZMod ℓ) ∈ E := h ▸ one_mem hα hg
    have := (Submodule.mem_inf.1 h1).2
    rw [LinearMap.mem_ker, hσ, sum_one] at this
    exact natCast_ne_zero' hℓp this
  have hfin := Submodule.finrank_lt_finrank_of_lt hEC
  have hdim := LinearCode.finrank_dual_add_finrank C
  rw [ZMod.card] at hdim
  have hEq : C.dual = E := Submodule.eq_of_le_of_finrank_le hdE (by omega)
  rw [hEq]
  exact Submodule.mem_inf.2 ⟨hx, by rw [LinearMap.mem_ker, hσ, hsum]⟩

theorem dual_le_dual_dual (hα : IsPrimitiveRoot α p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) (hp4 : p % 4 = 3) :
    (gen p g).dual ≤ (gen p g).dual.dual := by
  rw [LinearCode.dual_dual]
  exact dual_le hα hg hp4

open QuditStabCode

/-- The quantum quadratic residue code over `𝔽_ℓ` encodes one qudit. -/
theorem numLogical_eq (hα : IsPrimitiveRoot α p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) (hp4 : p % 4 = 3) :
    (ofCSS (dual_le_dual_dual hα hg hp4)).numLogical = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hq := (quantum_params (p := ℓ) (dual_le hα hg hp4) (d := 0)
    fun _ _ _ => Nat.zero_le _).1
  have hC : finrank (ZMod ℓ) (gen p g) = p - #(QR.Q p) := finrank_gen hα hg
  erw [hC] at hq
  have hQ := QR.two_mul_card_Q hp2
  omega

/-- Every nontrivial logical operator of the quantum QR code is a word `c` of the quadratic
residue code with `∑ c_i ≠ 0`. -/
theorem le_distance_of_le_hammingNorm (hα : IsPrimitiveRoot α p) (hℓp : ℓ ≠ p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) (hp4 : p % 4 = 3) {d : ℕ}
    (hd : ∀ c ∈ gen p g, ∑ i, c i ≠ 0 → d ≤ hammingNorm c) :
    (d : ℕ∞) ≤ (ofCSS (dual_le_dual_dual hα hg hp4)).distance := by
  rw [le_distance_iff, distGE_ofCSS_iff, LinearCode.dual_dual]
  have key : ∀ x ∈ gen p g, hammingNorm x < d → x ∈ (gen p g).dual := fun x hx hw =>
    mem_dual_of_sum_eq_zero hα hℓp hg hp4 hx <| by_contra fun hs => (hd x hx hs).not_gt hw
  exact ⟨key, key⟩

/-- **Distance of quantum QR codes over `𝔽_ℓ`.** Every nontrivial logical operator is a word
`c` of the quadratic residue code with `∑ c_i ≠ 0`, so `wt(c)² - wt(c) + 1 ≥ p`. -/
theorem le_distance (hα : IsPrimitiveRoot α p) (hℓp : ℓ ≠ p)
    (hg : g.map (algebraMap (ZMod ℓ) L) = QR.qrPoly p α) (hp4 : p % 4 = 3) {d : ℕ}
    (hd : ∀ w < d, w ^ 2 + 1 < p + w) :
    (d : ℕ∞) ≤ (ofCSS (dual_le_dual_dual hα hg hp4)).distance := by
  have hneg : ¬IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  refine le_distance_of_le_hammingNorm hα hℓp hg hp4 fun c hc hs => ?_
  by_contra hw
  exact (hd _ (not_le.1 hw)).not_ge (add_le_sq hα hℓp hneg hg hc hs)

/-- `𝔽_{ℓ^{p-1}}` contains a primitive `p`-th root of unity, since `p ∣ ℓ^{p-1} - 1`. -/
theorem exists_primitive_root (hℓp : ℓ ≠ p) :
    ∃ α : GaloisField ℓ (p - 1), IsPrimitiveRoot α p := by
  have hp := (Fact.out : p.Prime).two_le
  have hℓ := (Fact.out : ℓ.Prime).two_le
  obtain ⟨ζ, hζ⟩ := QuditBCH.exists_primitive (q := ℓ) (m := p - 1) (by omega)
  have h1 : 1 ≤ ℓ ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have hdvd : p ∣ ℓ ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one (natCast_ne_zero hℓp), sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have h2 : ℓ ≤ ℓ ^ (p - 1) :=
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨ζ ^ k, hζ.pow (by omega) (by rw [hk, mul_comm])⟩

/-- **Quantum quadratic residue codes for qudits.** Let `ℓ ≠ p` be primes with `p ≡ 3 mod 4` and
`ℓ` a square modulo `p`. There is a qudit stabilizer code over `𝔽_ℓ` on `p` qudits encoding one
qudit whose distance is at least every `d` such that `w² - w + 1 < p` for all `w < d`; in
particular its distance `d` satisfies `d² - d + 1 ≥ p`. -/
theorem exists_quditQR (hℓp : ℓ ≠ p) (hp4 : p % 4 = 3) (hℓ : IsSquare (ℓ : ZMod p)) :
    ∃ S : QuditStabCode ℓ (ZMod p), S.numLogical = 1 ∧
      ∀ d : ℕ, (∀ w < d, w ^ 2 + 1 < p + w) → (d : ℕ∞) ≤ S.distance := by
  obtain ⟨α, hα⟩ := exists_primitive_root hℓp
  obtain ⟨g, hg⟩ := exists_lift hα.pow_eq_one hℓp hℓ
  exact ⟨_, numLogical_eq hα hg hp4, fun d hd => le_distance hα hℓp hg hp4 hd⟩

/-- A ternary quantum quadratic residue code `[[11, 1, ≥ 4]]_3`. -/
theorem exists_ternary_11 :
    ∃ S : QuditStabCode 3 (ZMod 11), S.numLogical = 1 ∧ 4 ≤ S.distance := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hsq : IsSquare ((3 : ℕ) : ZMod 11) := ⟨5, rfl⟩
  obtain ⟨S, h1, h2⟩ := exists_quditQR (ℓ := 3) (p := 11) (by norm_num) (by norm_num) hsq
  exact ⟨S, h1, by exact_mod_cast h2 4 (by decide)⟩

end CyclicCode.QuditQR
