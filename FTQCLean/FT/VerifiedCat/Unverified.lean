/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.Explicit

/-!
# Without verification, two faults can be enough at every distance

The check of `FTQCLean.FT.VerifiedCat.Explicit` verifies each pair of cat qubits in a common face
once. Here we take the same circuit, with real `T` gates, without any verified parity. One `X` fault
on the root of the cat, in the middle of its growth, leaves `X` before the last layer of `T` gates
on a set `P` of data qubits. If `P` is a nonempty proper part of the support `L` of a logical
operator of least weight, `|L| - |P|` further `X` faults on data qubits complete the logical
operator, and the wrong state passes the ideal decoder (`VerifiedCat.unverified_harmful`). With
`|P| = |L| - 1`, two faults are enough, at every distance (`VerifiedCat.unverified_two_faults`).

This is the circuit form of Lemma 5 (coherent completion) of arXiv:2611.24852, for a cat grown from
its root, and of the example after its Proposition 11, for self-dual doubly even codes. The order in
which the cat grows is chosen for the attack; the theorem does not say that every order fails with
two faults.

## Main statements

* `VerifiedCat.sum_code_prod`: a sum over a code of functions of few positions.
* `VerifiedCat.not_proportional`: the state after coherent completion is not the magic state.
* `VerifiedCat.unverified_harmful`, `VerifiedCat.unverified_two_faults`.
-/

open Matrix Cultivation

namespace VerifiedCat

section Code

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(-1)^b`. -/
def sgn (b : F2) : ℂ := if b = 0 then 1 else -1

theorem sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [sgn, show (1 : F2) + 1 = 0 from rfl]

omit [Fintype ι] [DecidableEq ι] in
theorem sgn_sum (s : Finset ι) (f : ι → F2) : sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

open scoped Classical in
/-- Characters outside the dual code sum to zero. -/
theorem sum_code_sgn (C : LinearCode F2 ι) {t : Finset ι} (ht : F2.indicator t ∉ C.dual) :
    ∑ σ : ι → F2, (if σ ∈ C then sgn (∑ i ∈ t, σ i) else 0) = 0 := by
  obtain ⟨c, hc, hct⟩ : ∃ c ∈ C, ∑ i ∈ t, c i = 1 := by
    by_contra h
    push Not at h
    refine ht (LinearCode.mem_dual.2 fun c hc => ?_)
    have h1 := (F2.eq_zero_or_eq_one _).resolve_right (h c hc)
    simpa [dotProduct, F2.indicator_apply] using h1
  have h2 : ∑ σ : ι → F2, (if σ ∈ C then sgn (∑ i ∈ t, σ i) else 0) =
      -∑ σ : ι → F2, (if σ ∈ C then sgn (∑ i ∈ t, σ i) else 0) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight c)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h3 : σ + c ∈ C ↔ σ ∈ C :=
      ⟨fun h => by simpa using C.sub_mem h hc, fun h => C.add_mem h hc⟩
    simp only [Equiv.coe_addRight, h3, Pi.add_apply, Finset.sum_add_distrib, hct, sgn_add]
    split_ifs <;> simp [sgn]
  linear_combination h2 / 2

open scoped Classical in
/-- **A sum over a code of a product of functions of the positions in `P`**, when no nonzero vector
supported on `P` is in the dual code: the positions in `P` are independent and uniform. -/
theorem sum_code_prod (C : LinearCode F2 ι) {P : Finset ι}
    (hP : ∀ t ⊆ P, F2.indicator t ∈ C.dual → t = ∅) (a b : ℂ) :
    ∑ σ : ι → F2, (if σ ∈ C then ∏ i ∈ P, (b * sgn (σ i) + a) else 0) =
      a ^ P.card * ∑ σ : ι → F2, (if σ ∈ C then (1 : ℂ) else 0) := by
  have h1 : ∀ σ : ι → F2, (if σ ∈ C then ∏ i ∈ P, (b * sgn (σ i) + a) else 0) =
      ∑ t ∈ P.powerset, b ^ t.card * a ^ (P \ t).card *
        (if σ ∈ C then sgn (∑ i ∈ t, σ i) else 0) := by
    intro σ
    by_cases h : σ ∈ C
    · simp only [h, ↓reduceIte, Finset.prod_add, Finset.prod_mul_distrib, Finset.prod_const,
        sgn_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · simp [h]
  simp only [h1]
  rw [Finset.sum_comm, Finset.sum_eq_single ∅]
  · rw [← Finset.mul_sum]
    simp [sgn]
  · intro t ht hne
    rw [← Finset.mul_sum, sum_code_sgn C fun h => hne (hP t (Finset.mem_powerset.1 ht) h), mul_zero]
  · simp

/-! ### Coherent completion -/

/-- The operator on the data after coherent completion: `H_XY` on `P` and `X` on `L \ P`. -/
noncomputable def completion (P L : Finset ι) : Matrix (ι → F2) (ι → F2) ℂ :=
  piKron fun q => if q ∈ P then hxy else if q ∈ L then xpow 1 else 1

theorem completion_mulVec {P L : Finset ι} (hPL : P ⊆ L) (v : (ι → F2) → ℂ) (σ : ι → F2) :
    (completion P L *ᵥ v) σ = omega⁻¹ ^ P.card *
      (∏ i ∈ P, ((1 - Complex.I) / 2 * sgn (σ i) + (1 + Complex.I) / 2)) * v (σ + F2.indicator L) :=
        by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (σ + F2.indicator L)]
  · congr 1
    rw [completion, piKron_apply, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_subset (Finset.subset_univ P)]
    · refine Finset.prod_congr rfl fun q hq => ?_
      rw [ite_eq_left hq, Pi.add_apply, F2.indicator_apply, ite_eq_left (hPL hq), hxy_apply_add_one]
      congr 1
      rcases F2.eq_zero_or_eq_one (σ q) with h | h <;> simp [h, sgn] <;> ring
    · intro q _ hq
      by_cases hqL : q ∈ L
      · simp [hq, hqL, F2.indicator_apply, xpow]
      · rw [ite_eq_right hq, ite_eq_right hqL, Pi.add_apply, F2.indicator_apply, ite_eq_right hqL,
          add_zero,
          Matrix.one_apply_eq]
  · intro τ _ hτ
    obtain ⟨q, hq⟩ : ∃ q, τ q ≠ σ q + F2.indicator L q := by
      by_contra h
      push Not at h
      exact hτ (funext h)
    rw [completion, piKron_apply, Finset.prod_eq_zero (Finset.mem_univ q), zero_mul]
    by_cases hqP : q ∈ P
    · have hq' : τ q ≠ σ q + 1 := by simpa [F2.indicator_apply, hPL hqP] using hq
      simp [hqP, hxy, hq']
    · by_cases hqL : q ∈ L
      · have hq' : τ q ≠ σ q + 1 := by simpa [F2.indicator_apply, hqL] using hq
        simp [hqP, hqL, xpow, hq']
      · have hq' : σ q ≠ τ q := by simpa [F2.indicator_apply, hqL, eq_comm] using hq
        simp [hqP, hqL, hq']
  · exact fun h => absurd (Finset.mem_univ _) h

theorem hammingNorm_ind (s : Finset ι) : hammingNorm (F2.indicator s) = s.card := by
  rw [hammingNorm]
  congr 1
  ext i
  simp [F2.indicator_apply]

omit [Fintype ι] in
theorem ind_sub {t L : Finset ι} (h : t ⊆ L) : F2.indicator L - F2.indicator t =
    F2.indicator (L \ t) := by
  funext i
  by_cases h1 : i ∈ t
  · simp [F2.indicator_apply, h1, h h1]
  · by_cases h2 : i ∈ L <;> simp [F2.indicator_apply, h1, h2]

variable (C : CSSCode ι)

/-- **After coherent completion the state in the code is not the magic state.** Let `C` be a
self-dual doubly even code with one logical qubit on an odd number of qubits, `L` the support of a
logical operator of least weight, and `P` a proper subset of `L`. -/
theorem not_proportional (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven) (hn : Odd (Fintype.card ι))
    (hk : C.toStabCode.numLogical = 1) {P L : Finset ι} (hL : F2.indicator L ∈ C.C_Z.dual)
    (hLC : F2.indicator L ∉ C.C_X) (hd : C.XDistGE L.card) (hPL : P ⊂ L) {b : ℂ} (hb : b ≠ 0) :
    ¬ ∃ z : ℂ, ∀ φ ∈ C.toStabCode.codeSpace,
      star φ ⬝ᵥ (b • (completion P L *ᵥ magic C)) = z * (star φ ⬝ᵥ magic C) := by
  classical
  rintro ⟨z, hz⟩
  have hone := one_mem_dual_C_Z C hSD hDE
  have hone' := one_notMem_C_X C hDE hn
  have hdual : C.C_X.dual = C.C_Z.dual := congrArg LinearCode.dual hSD
  have h11 : (1 : ι → F2) + 1 = 0 := funext fun _ => rfl
  have hL1 : F2.indicator L + 1 ∈ C.C_X := (mem_C_X_or_of_mem_dual C hSD hDE hn hk hL).resolve_left
      hLC
  have hPc : P.card < L.card := Finset.card_lt_card hPL
  -- the positions of `P` are independent
  have hP : ∀ t ⊆ P, F2.indicator t ∈ C.C_X.dual → t = ∅ := by
    intro t ht htC
    rw [hdual] at htC
    have h1 : F2.indicator t ∈ C.C_X := hd _ htC (by
      rw [hammingNorm_ind]
      exact (Finset.card_le_card ht).trans_lt hPc)
    by_contra hne
    have htL := ht.trans hPL.subset
    refine hLC ?_
    have h2 : F2.indicator (L \ t) ∈ C.C_X := by
      refine hd _ ?_ ?_
      · rw [← ind_sub htL]
        exact Submodule.sub_mem _ hL htC
      · rw [hammingNorm_ind]
        exact Finset.card_lt_card (Finset.sdiff_ssubset htL (Finset.ne_empty_iff_nonempty.1 hne))
    rw [← ind_sub htL] at h2
    simpa using C.C_X.add_mem h2 h1
  -- the values of the magic state
  have hmem1 : ∀ σ, σ + 1 ∈ C.C_X → σ ∉ C.C_X := fun σ h h' =>
    hone' (by simpa using C.C_X.sub_mem h h')
  have hmag : ∀ σ, magic C σ = (if σ ∈ C.C_X then 1 else 0) +
      omega ^ Fintype.card ι * (if σ + 1 ∈ C.C_X then 1 else 0) := by
    intro σ
    simp only [magic, Pi.add_apply, Pi.smul_apply, smul_eq_mul, CSSCode.cosetState, sub_zero,
      sub_one_eq_add_one]
  have hmag0 : ∀ σ ∈ C.C_X, magic C σ = 1 := fun σ h => by
    have : σ + 1 ∉ C.C_X := fun h' => hmem1 σ h' h
    simp [hmag, h, this]
  have hmag1 : ∀ σ, σ + 1 ∈ C.C_X → magic C σ = omega ^ Fintype.card ι := fun σ h => by
    simp [hmag, h, hmem1 σ h]
  -- shifts by `L`
  have hs0 : ∀ σ ∈ C.C_X, σ + F2.indicator L + 1 ∈ C.C_X := fun σ h => by
    rw [add_assoc]
    exact C.C_X.add_mem h hL1
  have hs1 : ∀ σ, σ ∈ C.C_X → σ + 1 + F2.indicator L ∈ C.C_X := fun σ h => by
    rw [add_assoc, add_comm 1]
    exact C.C_X.add_mem h hL1
  set N : ℂ := ∑ σ : ι → F2, (if σ ∈ C.C_X then (1 : ℂ) else 0) with hN
  have hN0 : N ≠ 0 := by
    rw [hN, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    exact ⟨0, by simp⟩
  set α : ℂ := (1 + Complex.I) / 2 with hα
  set γ : ℂ := (1 - Complex.I) / 2 with hγ
  have hα0 : α ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [hα] at this
  have hstar : ∀ u : ι → F2, star (C.cosetState u) = C.cosetState u := by
    intro u
    funext σ
    simp only [Pi.star_apply, CSSCode.cosetState]
    split_ifs <;> simp
  -- the four overlaps
  have e00 : star (C.cosetState 0) ⬝ᵥ magic C = N := by
    rw [hstar, dotProduct, hN]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ ∈ C.C_X <;> simp [CSSCode.cosetState, h, hmag0]
  have shift : ∀ f : (ι → F2) → ℂ, ∑ σ, f σ = ∑ σ, f (σ + 1) := fun f =>
    (Equiv.sum_comp (Equiv.addRight (1 : ι → F2)) f).symm
  have e10 : star (C.cosetState 1) ⬝ᵥ magic C = omega ^ Fintype.card ι * N := by
    rw [hstar, dotProduct, hN, shift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ ∈ C.C_X
    · have h1 : magic C (σ + 1) = omega ^ Fintype.card ι :=
        hmag1 _ (by rwa [add_assoc, h11, add_zero])
      simp [CSSCode.cosetState, h, h1]
    · simp [CSSCode.cosetState, h]
  have e0 : star (C.cosetState 0) ⬝ᵥ (completion P L *ᵥ magic C) =
      omega⁻¹ ^ P.card * omega ^ Fintype.card ι * (α ^ P.card * N) := by
    rw [hstar, dotProduct, hN, ← sum_code_prod C.C_X hP α γ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [completion_mulVec hPL.subset]
    by_cases h : σ ∈ C.C_X
    · simp only [CSSCode.cosetState, sub_zero, h, ↓reduceIte, hmag1 _ (hs0 σ h)]
      ring
    · simp [CSSCode.cosetState, h]
  have e1 : star (C.cosetState 1) ⬝ᵥ (completion P L *ᵥ magic C) =
      omega⁻¹ ^ P.card * (α ^ P.card * N) := by
    rw [hstar, dotProduct, hN, ← sum_code_prod C.C_X hP α (-γ), Finset.mul_sum, shift]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [completion_mulVec hPL.subset]
    by_cases h : σ ∈ C.C_X
    · have h2 : ∀ i, sgn ((σ + 1) i) = -sgn (σ i) := fun i => by
        rw [Pi.add_apply, Pi.one_apply, sgn_add]
        simp [sgn]
      simp only [CSSCode.cosetState, add_sub_cancel_right, h, ↓reduceIte, hmag0 _ (hs1 σ h), h2,
        mul_neg, neg_mul]
      ring
    · simp [CSSCode.cosetState, h]
  have h0 := hz _ (CSSCode.cosetState_mem_codeSpace (C := C) (Submodule.zero_mem _))
  have h1 := hz _ (CSSCode.cosetState_mem_codeSpace (C := C) hone)
  rw [dotProduct_smul, smul_eq_mul, e0, e00] at h0
  rw [dotProduct_smul, smul_eq_mul, e1, e10] at h1
  have hω := omega_ne_zero
  have hc : b * omega⁻¹ ^ P.card * α ^ P.card * N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hb (pow_ne_zero _ (inv_ne_zero hω)))
      (pow_ne_zero _ hα0)) hN0
  have h2 : (omega ^ 2) ^ Fintype.card ι = 1 := by
    refine mul_left_cancel₀ hc ?_
    rw [← pow_mul, mul_comm 2, pow_mul]
    linear_combination omega ^ Fintype.card ι * h0 - h1
  rw [omega_sq] at h2
  obtain ⟨k, hk'⟩ := hn
  have h3 : (Complex.I ^ Fintype.card ι) ^ 2 = -1 := by
    rw [hk', ← pow_mul, mul_comm, pow_mul, Complex.I_sq, pow_succ, pow_mul]
    norm_num
  rw [h2] at h3
  norm_num at h3

end Code

/-! ### Runs with given faults -/

section Runs

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-- The product of the operators `f ℓ` of the locations `l`, the first one acting first. -/
noncomputable def seqOp (f : Loc ι E → Matrix (Site ι E → F2) (Site ι E → F2) ℂ) :
    List (Loc ι E) → Matrix (Site ι E → F2) (Site ι E → F2) ℂ
  | [] => 1
  | ℓ :: l => seqOp f l * f ℓ

variable {f : Loc ι E → Matrix (Site ι E → F2) (Site ι E → F2) ℂ}

theorem seqOp_append (l l' : List (Loc ι E)) : seqOp f (l ++ l') = seqOp f l' * seqOp f l := by
  induction l with
  | nil => exact (Matrix.mul_one _).symm
  | cons ℓ l ih => rw [List.cons_append, seqOp, ih, seqOp, Matrix.mul_assoc]

theorem seqOp_eq_ideal (c : Check ι E) (l : List (Loc ι E)) (h : ∀ ℓ ∈ l, f ℓ = c.op ℓ) :
    seqOp f l = c.ideal l := by
  induction l with
  | nil => rfl
  | cons ℓ l ih =>
    rw [seqOp, Check.ideal, ih fun ℓ' h' => h ℓ' (List.mem_cons_of_mem _ h'),
      h ℓ List.mem_cons_self]

theorem run_seqOp (c : Check ι E) (bad : Loc ι E → Bool) (h : ∀ ℓ, bad ℓ = false → f ℓ = c.op ℓ)
    (h' : ∀ ℓ, (f ℓ).IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ))
    (l : List (Loc ι E)) : c.Run l (l.countP bad) (seqOp f l) := by
  induction l with
  | nil => exact .nil
  | cons ℓ l ih =>
    cases hb : bad ℓ with
    | true =>
      rw [List.countP_cons_of_pos hb]
      exact .fault ℓ _ (h' ℓ) ih
    | false =>
      rw [List.countP_cons_of_neg (by simp [hb]), seqOp, h ℓ hb]
      exact .ok ℓ ih

theorem flip_ket (j : ι ⊕ E) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) :
    single (Sum.inr j) (xpow 1) *ᵥ ket m₀ v = ket (Function.update m₀ j (m₀ j + 1)) v := by
  rw [single_other_ket]
  rcases F2.eq_zero_or_eq_one (m₀ j) with h | h <;>
    simp [h, xpow, show (1 : F2) + 1 = 0 from rfl]

omit [Fintype ι] [Fintype E] in
theorem update_elim_left (x : ι → F2) (q : ι) (b : F2) :
    Function.update (Sum.elim x 0 : ι ⊕ E → F2) (Sum.inl q) b =
      Sum.elim (Function.update x q b) 0 := by
  funext k
  rcases k with k | e
  · by_cases hk : k = q
    · subst hk; simp
    · simp [hk]
  · simp

theorem Check.root_ket (c : Check ι E) (r : ι) (v : (ι → F2) → ℂ) :
    c.op (.root r) *ᵥ ket 0 v =
      (√2 : ℂ)⁻¹ • ket (Sum.elim (Function.update 0 r 0) 0) v +
        (√2 : ℂ)⁻¹ • ket (Sum.elim (Function.update 0 r 1) 0) v := by
  have h0 : (0 : ι ⊕ E → F2) = Sum.elim (0 : ι → F2) (0 : E → F2) := by
    funext k
    rcases k with k | e <;> rfl
  rw [Check.op, single_other_ket, h0, update_elim_left, update_elim_left]
  simp [hadamard]

/-- A growth step followed by an `X` error on the root. -/
theorem grow_flip_ket {r q : ι} (hrq : r ≠ q) (x : ι → F2) (v : (ι → F2) → ℂ) :
    (single (cat r) (xpow 1) * cnot (cat r) (cat q) :
        Matrix (Site ι E → F2) (Site ι E → F2) ℂ) *ᵥ ket (Sum.elim x 0) v =
      ket (Sum.elim (Function.update (Function.update x q (x q + x r)) r (x r + 1)) 0) v := by
  rw [← Matrix.mulVec_mulVec, cnot_other_ket (by simpa using hrq), Sum.elim_inl, Sum.elim_inl,
    update_elim_left, flip_ket, Sum.elim_inl, Function.update_of_ne hrq, update_elim_left]

/-- Growth of the cat from arbitrary values. -/
theorem Check.ideal_grow_gen (c : Check ι E) (r : ι) (v : (ι → F2) → ℂ) (l : List ι) :
    ∀ x : ι → F2, l.Nodup → r ∉ l → (∀ q ∈ l, x q = 0) →
      c.ideal (l.map (.grow r)) *ᵥ ket (Sum.elim x 0) v =
        ket (Sum.elim (fun q => if q ∈ l then x r else x q) 0) v := by
  induction l with
  | nil => intro x _ _ _; simp [Check.ideal]
  | cons q l ih =>
    intro x hnd hr hx
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons, not_or] at hr
    have h1 : c.op (.grow r q) *ᵥ ket (Sum.elim x 0) v =
        ket (Sum.elim (Function.update x q (x r)) 0) v := by
      rw [Check.op, cnot_other_ket (by simpa using hr.1)]
      congr 1
      funext k
      rcases k with k | e
      · by_cases hk : k = q
        · subst hk; simp [hx k List.mem_cons_self]
        · simp [hk]
      · simp
    rw [List.map_cons, Check.ideal, ← Matrix.mulVec_mulVec, h1, ih _ hnd.2 hr.2]
    · congr 2
      funext k
      by_cases hk : k = q
      · subst hk; simp [hnd.1]
      · simp [hk, Function.update_of_ne hr.1]
    · intro q' hq'
      have : q' ≠ q := by rintro rfl; exact hnd.1 hq'
      rw [Function.update_of_ne this, hx q' (List.mem_cons_of_mem _ hq')]

end Runs

/-! ### The attack on a check without verification -/

section Attack

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The values of the cat qubits after the growth, with an `X` error on the root in the middle. -/
theorem growth_values {r q₀ : ι} {l₁ l₂ : List ι} (hr₁ : r ∉ l₁) (hrq : r ≠ q₀) (hr₂ : r ∉ l₂)
    (hq₁ : q₀ ∉ l₁) (hq₂ : q₀ ∉ l₂) (h₁₂ : ∀ q ∈ l₂, q ∉ l₁)
    (hall : ∀ q, q ∈ r :: (l₁ ++ q₀ :: l₂)) (β : F2) (y : ι → F2)
    (hy : y = fun q => if q ∈ l₁ then (Function.update 0 r β : ι → F2) r
      else (Function.update 0 r β : ι → F2) q) :
    Function.update (Function.update y q₀ (y q₀ + y r)) r (y r + 1) =
      fun q => if q = r then β + 1 else if q ∈ l₂ then 0 else β := by
  have hyr : y r = β := by simp [hy, hr₁]
  have hyq : y q₀ = 0 := by simp [hy, hq₁, hrq.symm]
  rw [hyr, hyq, zero_add]
  funext q
  by_cases h : q = r
  · subst h; simp
  · by_cases h' : q = q₀
    · subst h'; simp [h, hq₂]
    · by_cases h₁ : q ∈ l₁
      · have h₂ : q ∉ l₂ := fun h₂ => h₁₂ q h₂ h₁
        simp [h, h', h₁, h₂, hy]
      · have h₂ : q ∈ l₂ := by simpa [h, h', h₁] using hall q
        simp [h, h', h₁, h₂, hy]

/-- The factors of the data operator when the cat has the value `β` off `P` and `β + 1` on `P`. -/
theorem prod_eq_completion {P L : Finset ι} (β : F2) :
    prodOn Finset.univ (fun q => (if q ∈ L \ P then xpow 1 else 1) *
      (tGate * xpow (β + F2.indicator P q) * tGateᴴ)) =
        if β = 0 then completion P L else completion P L * hxyN ι := by
  have h11 : (1 : F2) + 1 = 0 := rfl
  have h0 : tGate * xpow 0 * tGateᴴ = 1 := by rw [xpow_zero, Matrix.mul_one, tGate_unitary]
  rcases F2.eq_zero_or_eq_one β with rfl | rfl
  · rw [ite_eq_left rfl, prodOn, completion]
    congr 1
    funext q
    rw [ite_eq_left (Finset.mem_univ q)]
    by_cases hq : q ∈ P
    · have hi : F2.indicator P q = 1 := ite_eq_left hq
      rw [hi, zero_add, tGate_conj]
      simp [hq]
    · have hi : F2.indicator P q = 0 := ite_eq_right hq
      rw [hi, zero_add, h0]
      simp [hq]
  · rw [ite_eq_right one_ne_zero, prodOn, completion, hxyN, piKron_mul]
    congr 1
    funext q
    rw [ite_eq_left (Finset.mem_univ q)]
    by_cases hq : q ∈ P
    · have hi : F2.indicator P q = 1 := ite_eq_left hq
      rw [hi, h11, h0]
      simp [hq, hxy_mul_self]
    · have hi : F2.indicator P q = 0 := ite_eq_right hq
      rw [hi, add_zero, tGate_conj]
      simp [hq]

/-- The check of `H_XY^{⊗ n}` with real `T` gates, a cat grown from `r` to the qubits `l` in this
order, and no verified parity. -/
noncomputable def unverified (r : ι) (l : List ι) (hl : (r :: l).Nodup) (hall : ∀ q, q ∈ r :: l) :
    Check ι Empty :=
  Check.std (fun _ => tGate) (fun _ => tGate_unitary) Empty.elim 0 r l hl Finset.univ
    (fun q _ => hall q) [] List.nodup_nil fun e => e.elim

/-- The faults: an `X` error on the root just after the growth reaches `q₀`, and `X` errors on the
data qubits of `B` just after their last `T` gate. -/
noncomputable def attack (c : Check ι Empty) (q₀ : ι) (B : Finset ι) :
    Loc ι Empty → Matrix (Site ι Empty → F2) (Site ι Empty → F2) ℂ
  | .grow p q => if q = q₀ then single (cat p) (xpow 1) * cnot (cat p) (cat q)
      else c.op (.grow p q)
  | .closing q => if q ∈ B then single (data q) (xpow 1) * single (data q) (c.U q)
      else c.op (.closing q)
  | ℓ => c.op ℓ

/-- The faulty locations of `VerifiedCat.attack`. -/
def attacked (q₀ : ι) (B : Finset ι) : Loc ι Empty → Bool
  | .grow _ q => q = q₀
  | .closing q => q ∈ B
  | _ => false

theorem attack_supported (c : Check ι Empty) (q₀ : ι) (B : Finset ι) (ℓ : Loc ι Empty) :
    (attack c q₀ B ℓ).IsSupportedOn (X := fun _ : Site ι Empty => F2) (c.support ℓ) := by
  cases ℓ with
  | grow p q =>
    rw [attack]
    split_ifs
    · exact ((isSupportedOn_single _ _).mono (by simp [Check.support])).mul
        (isSupportedOn_cnot _ _)
    · exact c.isSupportedOn_op _
  | closing q =>
    rw [attack]
    split_ifs
    · exact (isSupportedOn_single _ _).mul (isSupportedOn_single _ _)
    · exact c.isSupportedOn_op _
  | _ => exact c.isSupportedOn_op _

theorem attack_eq_op (c : Check ι Empty) (q₀ : ι) (B : Finset ι) (ℓ : Loc ι Empty)
    (h : attacked q₀ B ℓ = false) : attack c q₀ B ℓ = c.op ℓ := by
  cases ℓ <;> simp_all [attack, attacked]

/-- The coupling under attack, for arbitrary values of the cat qubits. -/
theorem attack_couple (c : Check ι Empty) (q₀ : ι) (B : Finset ι) (x : ι → F2) (l : List ι)
    (v : (ι → F2) → ℂ) :
    seqOp (attack c q₀ B) (l.flatMap coupleLocs) *ᵥ ket (Sum.elim x 0) v =
      ket (Sum.elim x 0) (l.foldl (fun w q => single q ((if q ∈ B then xpow 1 else 1) *
        (c.U q * xpow (x q) * (c.U q)ᴴ)) *ᵥ w) v) := by
  induction l generalizing v with
  | nil => simp [seqOp]
  | cons q l ih =>
    have hsm : ∀ u u' : Matrix F2 F2 ℂ, single q u * single q u' = single q (u * u') := by
      intro u u'
      rw [single, single, single, piKron_mul]
      congr 1
      funext q'
      by_cases h : q' = q <;> simp [h]
    have h1 : seqOp (attack c q₀ B) (coupleLocs q) *ᵥ ket (Sum.elim x 0) v =
        ket (Sum.elim x 0) (single q ((if q ∈ B then xpow 1 else 1) *
          (c.U q * xpow (x q) * (c.U q)ᴴ)) *ᵥ v) := by
      by_cases hq : q ∈ B
      · simp only [coupleLocs, seqOp, attack, hq, ↓reduceIte, Check.op, Matrix.one_mul,
          ← Matrix.mulVec_mulVec]
        rw [single_data_ket, cnot_data_ket, single_data_ket, single_data_ket]
        simp only [Matrix.mulVec_mulVec, hsm, Sum.elim_inl, Matrix.mul_assoc]
      · simp only [coupleLocs, seqOp, attack, hq, ↓reduceIte, Check.op, Matrix.one_mul,
          ← Matrix.mulVec_mulVec]
        rw [single_data_ket, cnot_data_ket, single_data_ket]
        simp only [Matrix.mulVec_mulVec, hsm, Sum.elim_inl, Matrix.mul_assoc]
    rw [List.flatMap_cons, seqOp_append, ← Matrix.mulVec_mulVec, h1, ih, List.foldl_cons]

/-- **Coherent completion in a check without verification.** Let the cat grow from `r` first to `l₁`
and `q₀` and then to `l₂`, and let `P = {r} ∪ l₂` be a proper subset of the support `L` of a logical
operator of least weight. Then `1 + |L \ P|` faults let a wrong state pass the ideal decoder. -/
theorem unverified_harmful (C : CSSCode ι) (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {r q₀ : ι} {l₁ l₂ : List ι}
    (hl : (r :: (l₁ ++ q₀ :: l₂)).Nodup) (hall : ∀ q, q ∈ r :: (l₁ ++ q₀ :: l₂)) {L : Finset ι}
    (hL : F2.indicator L ∈ C.C_Z.dual) (hLC : F2.indicator L ∉ C.C_X) (hd : C.XDistGE L.card)
    (hPL : insert r l₂.toFinset ⊂ L) :
    ∃ K m, (unverified r _ hl hall).Run (unverified r _ hl hall).circuit
        (1 + (L \ insert r l₂.toFinset).card) K ∧
      ¬ ∃ z : ℂ, ∀ φ ∈ C.toStabCode.codeSpace,
        star φ ⬝ᵥ slice (K *ᵥ input (magic C)) m = z * (star φ ⬝ᵥ magic C) := by
  set c := unverified r _ hl hall with hc
  set P : Finset ι := insert r l₂.toFinset with hP
  set B : Finset ι := L \ P with hB
  set l := r :: (l₁ ++ q₀ :: l₂) with hldef
  have hprep : c.prep = .root r :: (l₁ ++ q₀ :: l₂).map (.grow r) := rfl
  have hmain : c.main = l.flatMap coupleLocs := by
    have : l.filter (· ∈ (Finset.univ : Finset ι)) = l :=
      List.filter_eq_self.2 fun q _ => by simp
    change ([] : List Empty).flatMap verifyLocs ++
      (l.filter (· ∈ (Finset.univ : Finset ι))).flatMap coupleLocs = _
    rw [this]
    rfl
  have hread : c.readout = l.map .read := rfl
  have hU : ∀ q, c.U q = tGate := fun _ => rfl
  have hsign : ∀ q, c.sign q = 0 := fun _ => rfl
  obtain ⟨hrl, hnd⟩ := List.nodup_cons.1 hl
  obtain ⟨hnd₁, hnd₂, hdis⟩ := List.nodup_append.1 hnd
  obtain ⟨hq₀, hnd₂'⟩ := List.nodup_cons.1 hnd₂
  have hr₁ : r ∉ l₁ := fun h => hrl (List.mem_append_left _ h)
  have hrq : r ≠ q₀ := fun h => hrl (h ▸ List.mem_append_right _ List.mem_cons_self)
  have hr₂ : r ∉ l₂ := fun h => hrl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hq₁ : q₀ ∉ l₁ := fun h => hdis _ h _ List.mem_cons_self rfl
  have h₁₂ : ∀ q ∈ l₂, q ∉ l₁ := fun q h h' => hdis _ h' _ (List.mem_cons_of_mem _ h) rfl
  -- the number of faults
  have hcount : c.circuit.countP (attacked q₀ B) = 1 + B.card := by
    have hlf : l.toFinset = Finset.univ := by
      ext q
      simpa using hall q
    have h1 : (l₁ ++ q₀ :: l₂).countP (fun q => decide (q = q₀)) = 1 := by
      have := List.count_eq_one_of_mem hnd (a := q₀) (by simp)
      rw [← this, List.count]
      exact List.countP_congr fun q _ => by simp
    have h2 : ∀ l : List ι, (l.flatMap coupleLocs).countP (attacked q₀ B) =
        l.countP (fun q => decide (q ∈ B)) := by
      intro l
      induction l with
      | nil => rfl
      | cons q l ih =>
        rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons]
        by_cases hq : q ∈ B <;> simp [coupleLocs, attacked, hq, add_comm]
    have h3 : l.countP (fun q => decide (q ∈ B)) = B.card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _),
        List.toFinset_filter, hlf]
      congr 1
      ext q
      simp
    have h4 : ((l₁ ++ q₀ :: l₂).map (Loc.grow r : ι → Loc ι Empty)).countP (attacked q₀ B) = 1 := by
      rw [List.countP_map]
      exact h1
    have h5 : (l.map (Loc.read : ι → Loc ι Empty)).countP (attacked q₀ B) = 0 := by
      rw [List.countP_map, List.countP_eq_zero]
      intro q _
      simp [attacked]
    rw [Check.circuit, List.countP_append, List.countP_append, hprep, hmain, hread, h2, h3, h5,
      List.countP_cons_of_neg (by simp [attacked]), h4, add_zero]
  refine ⟨seqOp (attack c q₀ B) c.circuit, 0, ?_, ?_⟩
  · rw [← hcount]
    exact run_seqOp c (attacked q₀ B) (attack_eq_op c q₀ B) (attack_supported c q₀ B) _
  -- the values of the cat qubits after the growth
  let x : F2 → ι → F2 := fun β q => β + F2.indicator P q
  have hroot := c.root_ket r (magic C)
  have hgrow : ∀ β, seqOp (attack c q₀ B) ((l₁ ++ q₀ :: l₂).map (.grow r)) *ᵥ
      ket (Sum.elim (Function.update 0 r β) 0) (magic C) = ket (Sum.elim (x β) 0) (magic C) := by
    intro β
    have hid : ∀ l' : List ι, q₀ ∉ l' → seqOp (attack c q₀ B) (l'.map (.grow r)) =
        c.ideal (l'.map (.grow r)) := fun l' h => seqOp_eq_ideal c _ fun ℓ hℓ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hℓ
      exact attack_eq_op c q₀ B _ (by
        have hne : q ≠ q₀ := by rintro rfl; exact h hq
        simpa [attacked] using hne)
    rw [List.map_append, List.map_cons, seqOp_append, seqOp, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hid l₁ hq₁, hid l₂ hq₀,
      c.ideal_grow_gen r (magic C) l₁ _ hnd₁ hr₁ fun q hq => by
        rw [Function.update_of_ne (by rintro rfl; exact hr₁ hq)]; rfl]
    rw [attack, ite_eq_left rfl, grow_flip_ket hrq,
      growth_values hr₁ hrq hr₂ hq₁ hq₀ h₁₂ hall β _ rfl,
      c.ideal_grow_gen r (magic C) l₂ _ hnd₂' hr₂ fun q hq => by
        have : q ≠ r := by rintro rfl; exact hr₂ hq
        rw [ite_eq_right this, ite_eq_left hq]]
    congr 2
    funext q
    have hmem : q ∈ P ↔ q = r ∨ q ∈ l₂ := by rw [hP, Finset.mem_insert, List.mem_toFinset]
    change _ = β + if q ∈ P then 1 else 0
    simp only [hmem, ↓reduceIte]
    by_cases hq : q ∈ l₂
    · rw [ite_eq_left hq, ite_eq_left (Or.inr hq)]
    · by_cases hqr : q = r
      · rw [ite_eq_right hq, ite_eq_left hqr, ite_eq_left (Or.inl hqr)]
      · rw [ite_eq_right hq, ite_eq_right hqr, ite_eq_right hq,
          ite_eq_right (by tauto), add_zero]
  -- the data after the coupling
  have hcoup : ∀ β, seqOp (attack c q₀ B) c.main *ᵥ ket (Sum.elim (x β) 0) (magic C) =
      ket (Sum.elim (x β) 0) (completion P L *ᵥ magic C) := by
    intro β
    have hlf : l.toFinset = Finset.univ := by
      ext q
      simpa using hall q
    rw [hmain, attack_couple, prod_single_factor l hl, hlf]
    congr 1
    have h := prod_eq_completion (P := P) (L := L) β
    change prodOn Finset.univ (fun q => (if q ∈ L \ P then xpow 1 else 1) *
      (tGate * xpow (β + F2.indicator P q) * tGateᴴ)) *ᵥ magic C = _
    rw [h]
    split_ifs
    · rfl
    · rw [← Matrix.mulVec_mulVec]
      have hmag : hxyN ι *ᵥ magic C = magic C := by
        rw [magic, Matrix.mulVec_add, Matrix.mulVec_smul,
          hxyN_mulVec_cosetState_zero C hDE,
          hxyN_mulVec_cosetState_one C hDE, smul_smul, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ omega_ne_zero), one_smul, add_comm]
      rw [hmag]
  have hfin : ∀ β w, slice (seqOp (attack c q₀ B) c.readout *ᵥ ket (Sum.elim (x β) 0) w) 0 =
      ((2 : ℂ)⁻¹ ^ Fintype.card ι) • w := by
    intro β w
    rw [seqOp_eq_ideal c _ fun ℓ hℓ => by
      rw [hread] at hℓ
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hℓ
      rfl, hread, c.ideal_read _ hl, ite_eq_left]
    · have hlf : l.toFinset = Finset.univ := by
        ext q
        simpa using hall q
      rw [hlf]
      congr 1
      rw [← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun q _ => by simp [hsign, projX]
    · rintro (q | e) hj
      · exact absurd rfl (hj q (hall q))
      · exact e.elim
  have hrootf : attack c q₀ B (.root r) = c.op (.root r) := rfl
  have hstate : slice (seqOp (attack c q₀ B) c.circuit *ᵥ input (magic C)) 0 =
      (2 * ((√2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ Fintype.card ι)) • (completion P L *ᵥ magic C) := by
    rw [Check.circuit, seqOp_append, seqOp_append, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hprep, seqOp, ← Matrix.mulVec_mulVec, input_eq_ket, hrootf, hroot]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hgrow, hcoup, slice_add, slice_smul, hfin,
      smul_smul]
    rw [← add_smul, two_mul]
  rw [hstate]
  refine not_proportional C hSD hDE hn hk hL hLC hd hPL ?_
  have : (√2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    positivity
  positivity

/-- **Without verification, two faults are enough at every distance.** On every self-dual doubly
even code with one logical qubit, an odd number of qubits and a logical operator of least weight at
least two (so for every distance `d ≥ 2`), some order of growth of the unverified cat gives a check
with real `T` gates in which two faults let a wrong state pass the ideal decoder. With one
verification of the pairs in common generators the same code needs `d` faults
(`VerifiedCat.full_distance`). -/
theorem unverified_two_faults (C : CSSCode ι) (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {L : Finset ι}
    (hL : F2.indicator L ∈ C.C_Z.dual) (hLC : F2.indicator L ∉ C.C_X) (hd : C.XDistGE L.card) (h2
        : 2 ≤ L.card) :
    ∃ (r : ι) (l : List ι) (hl : (r :: l).Nodup) (hall : ∀ q, q ∈ r :: l), ∃ K m,
      (unverified r l hl hall).Run (unverified r l hl hall).circuit 2 K ∧
      ¬ ∃ z : ℂ, ∀ φ ∈ C.toStabCode.codeSpace,
        star φ ⬝ᵥ slice (K *ᵥ input (magic C)) m = z * (star φ ⬝ᵥ magic C) := by
  obtain ⟨r, hr, q₀, hq₀, hne⟩ := Finset.one_lt_card.1 h2
  set l₂ := ((L.erase r).erase q₀).toList with hl₂
  set l₁ := (Finset.univ \ L).toList with hl₁
  have hl : (r :: (l₁ ++ q₀ :: l₂)).Nodup := by
    rw [List.nodup_cons, List.nodup_append, List.nodup_cons]
    refine ⟨?_, Finset.nodup_toList _, ⟨by simp [hl₂], Finset.nodup_toList _⟩, ?_⟩
    · simp [hl₁, hl₂, hr, hne]
    · rintro a ha b hb rfl
      have ha' : a ∉ L := by simpa [hl₁] using ha
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha' hq₀
      · refine ha' ?_
        simp only [hl₂, Finset.mem_toList, Finset.mem_erase] at hb
        exact hb.2.2
  have hall : ∀ q, q ∈ r :: (l₁ ++ q₀ :: l₂) := by
    intro q
    by_cases h1 : q = r <;> by_cases h2 : q = q₀ <;> by_cases h3 : q ∈ L <;>
      simp [hl₁, hl₂, h1, h2, h3]
  have hP : insert r l₂.toFinset = L.erase q₀ := by
    rw [hl₂, Finset.toList_toFinset, Finset.erase_right_comm,
      Finset.insert_erase (Finset.mem_erase.2 ⟨hne, hr⟩)]
  obtain ⟨K, m, hK, hw⟩ := unverified_harmful C hSD hDE hn hk hl hall hL hLC hd
    (by rw [hP]; exact Finset.erase_ssubset hq₀)
  refine ⟨r, _, hl, hall, K, m, ?_, hw⟩
  have hcard : (L \ insert r l₂.toFinset).card = 1 := by
    rw [hP, Finset.sdiff_erase_self hq₀, Finset.card_singleton]
  rwa [hcard] at hK

end Attack

end VerifiedCat
