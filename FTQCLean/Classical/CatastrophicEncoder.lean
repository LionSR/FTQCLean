/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Viterbi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Non-catastrophic encoders are exactly those with a polynomial right inverse

An encoder `G(D)` (a `k × n` matrix over `F2[D, D⁻¹]`) is *catastrophic* when some input with
infinitely many nonzero bits is encoded into an output with finitely many nonzero bits
(`Convolutional.IsCatastrophic`, the classical form of Gottesman's Definition 9.4). The library
proves that an encoder with a right inverse `G(D) R(D) = I` over the Laurent polynomials is not
catastrophic (`Convolutional.not_isCatastrophic_of_rightInverse`). This file proves the
converse, so that

  `G(D)` is non-catastrophic  ⟺  `G(D) R(D) = I` for some Laurent polynomial matrix `R(D)`
                              ⟺  `G(D) R(D) = D^s I` for some polynomial matrix `R(D)`.

For polynomial (causal) `G(D)` this is the classical characterization of Massey and Sain:
the encoder is non-catastrophic exactly when it has a polynomial right inverse up to a delay.

**Proof of the converse.** Write `L = F2[D, D⁻¹]` and let `C ⊆ Lᵏ` be the `L`-span of the
columns of `G`. If `C = Lᵏ`, the preimages of the unit vectors form a right inverse. Otherwise,
since `Lᵏ` is finitely generated, `C` lies in a maximal proper submodule `M`. Some unit vector
`e_j` is not in `M`, and maximality gives a nonzero `p ∈ L` with `p e_j ∈ M` (either
`(1 + D) e_j ∈ M`, or `e_j = m + c (1 + D) e_j` and `p = 1 + c (1 + D)` is nonzero because it
does not vanish at `D = 1`). Choose an `F2`-linear functional `φ` on `Lᵏ / M` that does not
vanish on `e_j`, and feed the encoder the input sequences `u_l(t) = φ(D^{-t} e_l)`. Each output
bit is `φ` of a shift of a column of `G`, which lies in `M`, so the output is zero. If the input
had finite weight, `u_j` would be the coefficient sequence of a Laurent polynomial `w`, and
`φ(c e_j) = ∑_t c_t u_j(-t)` for every `c ∈ L`; since `φ(b p e_j) = 0` for every `b`, this says
`p · w = 0`, so `w = 0` and `φ(e_j) = u_j(0) = 0`, a contradiction. No Smith normal form is
needed: the argument only uses that `L` is a domain which is not a field.

The case `k = 1` reads: a single-row encoder `(g_1(D), …, g_n(D))` is non-catastrophic exactly
when its entries generate the unit ideal of `F2[D, D⁻¹]`, i.e. when the greatest common divisor
of the polynomial entries is a power of `D`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.2.2, Definition 9.4 and the discussion of catastrophic decoders (p. 152); the
characterization is J. L. Massey and M. K. Sain, *Inverses of linear sequential circuits*,
IEEE Trans. Comput. C-17 (1968), 330–337.

## Main definitions

* `Convolutional.IsCausal`: a Laurent polynomial with no negative powers of `D` (a polynomial).
* `Convolutional.seqOf`: the bit sequence `t ↦ φ(D^{-t} a)` read off an `F2`-linear functional.

## Main statements

* `Convolutional.exists_mul_eq_one_of_not_isCatastrophic`: a non-catastrophic encoder has a
  right inverse over `F2[D, D⁻¹]`.
* `Convolutional.not_isCatastrophic_iff_exists_mul_eq_one`: **non-catastrophic ⟺ right inverse
  over the Laurent polynomials**.
* `Convolutional.not_isCatastrophic_iff_exists_causal`: **non-catastrophic ⟺ polynomial right
  inverse up to a delay**, `G(D) R(D) = D^s I` (Massey–Sain).
* `Convolutional.isCatastrophic_iff`: an encoder is catastrophic exactly when it has no right
  inverse over `F2[D, D⁻¹]`.
* `Convolutional.not_isCatastrophic_row_iff`: for `k = 1`, non-catastrophic ⟺ the entries
  generate the unit ideal; `Convolutional.not_isCatastrophic_row_iff_gcd`: for `k = 1` and
  polynomial entries, non-catastrophic ⟺ the greatest common divisor of the entries is a power
  of `D`.
* `Convolutional.not_isCatastrophic_example`: the encoder `(1 + D + D², 1 + D²)` is not
  catastrophic, with right inverse `(1, 1)ᵀ` up to the delay `D`.
-/

open Finset Matrix Module
open scoped AddMonoidAlgebra

noncomputable section

namespace Convolutional

/-! ### Two facts about `F2[D, D⁻¹]` -/

section Laurent

theorem one_add_delay_ne_zero : (1 : F2[ℤ]) + delay 1 ≠ 0 := by
  classical
  intro h
  have := congrArg (fun f : F2[ℤ] => f.coeff 0) h
  simp only [← delay_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_delay] at this
  simp at this

/-- `1 + c (1 + D)` does not vanish at `D = 1`, so it is nonzero. -/
theorem one_add_mul_ne_zero (c : F2[ℤ]) : 1 + c * (1 + delay 1) ≠ 0 := by
  intro h
  have h1 : fold 1 (1 + delay 1) = 0 := by
    rw [map_add, map_one, fold_delay, Subsingleton.elim ((1 : ℤ) : ZMod 1) 0, delay_zero]
    exact add_self 1
  have := congrArg (fold 1) h
  rw [map_add, map_one, map_mul, h1, mul_zero, add_zero, map_zero] at this
  exact one_ne_zero this

end Laurent

/-! ### A nonzero annihilator modulo a maximal submodule -/

section Coatom

variable {κ : Type*}

theorem add_self_vec (v : κ → F2[ℤ]) : v + v = 0 := funext fun s => add_self (v s)

/-- If `M` is a maximal proper submodule of `Lᵏ`, every vector `x` has a nonzero multiple
`p x` in `M`: either `(1 + D) x ∈ M`, or `x = m + c (1 + D) x` and `(1 + c (1 + D)) x ∈ M`. -/
theorem exists_ne_zero_smul_mem_of_isCoatom {M : Submodule F2[ℤ] (κ → F2[ℤ])} (hM : IsCoatom M)
    (x : κ → F2[ℤ]) : ∃ p : F2[ℤ], p ≠ 0 ∧ p • x ∈ M := by
  by_cases h : (1 + delay 1 : F2[ℤ]) • x ∈ M
  · exact ⟨_, one_add_delay_ne_zero, h⟩
  · have hlt : M < M ⊔ Submodule.span F2[ℤ] {(1 + delay 1 : F2[ℤ]) • x} :=
      lt_of_le_of_ne le_sup_left fun heq =>
        h (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl))
    have hx : x ∈ M ⊔ Submodule.span F2[ℤ] {(1 + delay 1 : F2[ℤ]) • x} :=
      hM.2 _ hlt ▸ Submodule.mem_top
    obtain ⟨m, hm, y, hy, hxy⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨1 + c * (1 + delay 1), one_add_mul_ne_zero c, ?_⟩
    have : (1 + c * (1 + delay 1)) • x = m := by
      rw [add_smul, one_smul, mul_smul]
      nth_rw 1 [← hxy]
      rw [add_assoc, add_self_vec, add_zero]
    rw [this]
    exact hm

end Coatom

/-! ### Input sequences read off a linear functional -/

section SeqOf

variable {ι κ : Type*}

/-- The bit sequence `t ↦ φ(D^{-t} a)` read off an `F2`-linear functional `φ` along the shifts
of a vector `a` of Laurent polynomials. -/
def seqOf (φ : (κ → F2[ℤ]) →ₗ[F2] F2) (a : κ → F2[ℤ]) : ℤ → F2 :=
  fun t => φ (delay (-t) • a)

/-- `(f u)_k = φ(D^{-k} f a)` for the sequence `u = seqOf φ a`. -/
theorem conv_seqOf (φ : (κ → F2[ℤ]) →ₗ[F2] F2) (a : κ → F2[ℤ]) (f : F2[ℤ]) (k : ℤ) :
    conv f (seqOf φ a) k = φ ((delay (-k) * f) • a) := by
  conv_rhs => rw [eq_sum_delay f]
  rw [Finset.mul_sum, Finset.sum_smul, map_sum, conv]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_assoc, map_smul, smul_eq_mul, seqOf, ← delay_add]
  congr 4
  ring

variable [Fintype κ] [DecidableEq κ]

/-- Encoding the sequences `u_l = seqOf φ e_l` gives, at time `k` on output `s`, the value of `φ`
on the shift `D^{-k}` of the `s`-th column of `G`. -/
theorem encodeSeq_seqOf (G : Matrix κ ι F2[ℤ]) (φ : (κ → F2[ℤ]) →ₗ[F2] F2) (s : ι) (k : ℤ) :
    encodeSeq G (fun l => seqOf φ (Pi.single l 1)) s k =
      φ (delay (-k) • fun l => G l s) := by
  simp only [encodeSeq, Finset.sum_apply, conv_seqOf, ← map_sum]
  congr 1
  funext l
  simp [Finset.sum_apply, Pi.single_apply]

/-- Over a finite-weight sequence, `conv` is multiplication of Laurent polynomials. -/
theorem conv_coeff (f w : F2[ℤ]) : conv f (fun k => w.coeff k) = fun k => (f * w).coeff k := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => funext k; simp
  | add f f' hf hf' =>
    rw [conv_add_left, hf, hf', add_mul]
    funext k
    simp [AddMonoidAlgebra.coeff_add]
  | single a b =>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · funext k; simp
    · funext k
      change conv (delay a) _ k = (delay a * w).coeff k
      rw [conv_delay, coeff_delay_mul]

end SeqOf

/-! ### The converse: non-catastrophic encoders have a right inverse -/

section Converse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] in
/-- If the columns of `G(D)` span `Lᵏ`, their combinations giving the unit vectors form a right
inverse. -/
theorem exists_mul_eq_one_of_range_eq_top {G : Matrix κ ι F2[ℤ]}
    (h : LinearMap.range G.mulVecLin = ⊤) : ∃ R : Matrix ι κ F2[ℤ], G * R = 1 := by
  have hx : ∀ j : κ, ∃ x : ι → F2[ℤ], G *ᵥ x = Pi.single j 1 := fun j =>
    LinearMap.mem_range.1 (h ▸ Submodule.mem_top (x := Pi.single j 1))
  choose x hx using hx
  refine ⟨Matrix.of fun i j => x j i, Matrix.ext fun l j => ?_⟩
  have := congrFun (hx j) l
  simp only [Matrix.mulVec, dotProduct] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [this, Pi.single_apply]

/-- **A non-catastrophic encoder has a right inverse over `F2[D, D⁻¹]`** (the converse of
`Convolutional.not_isCatastrophic_of_rightInverse`). If the columns of `G(D)` do not span
`Lᵏ`, a maximal submodule `M` containing them, a nonzero `p` with `p e_j ∈ M`, and a linear
functional `φ` on `Lᵏ / M` with `φ(e_j) ≠ 0` produce the input `u_l(t) = φ(D^{-t} e_l)`: it is
encoded into the zero sequence, and it has infinite weight, since otherwise `p` would annihilate
the nonzero Laurent polynomial with coefficients `u_j`. -/
theorem exists_mul_eq_one_of_not_isCatastrophic {G : Matrix κ ι F2[ℤ]}
    (hG : ¬IsCatastrophic G) : ∃ R : Matrix ι κ F2[ℤ], G * R = 1 := by
  classical
  rcases eq_top_or_exists_le_coatom (LinearMap.range G.mulVecLin) with hC | ⟨M, hM, hCM⟩
  · exact exists_mul_eq_one_of_range_eq_top hC
  exfalso
  -- a unit vector outside `M`
  obtain ⟨j, hj⟩ : ∃ j, Pi.single j (1 : F2[ℤ]) ∉ M := by
    by_contra h
    push Not at h
    refine hM.1 (eq_top_iff.2 fun a _ => ?_)
    have ha : a = ∑ l, a l • Pi.single l (1 : F2[ℤ]) := by
      funext s
      simp [Finset.sum_apply, Pi.single_apply]
    rw [ha]
    exact Submodule.sum_mem _ fun l _ => M.smul_mem _ (h l)
  obtain ⟨p, hp, hpM⟩ := exists_ne_zero_smul_mem_of_isCoatom hM (Pi.single j 1)
  -- a functional on the quotient not vanishing on `e_j`
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual F2 ((κ → F2[ℤ]) ⧸ M), ψ (M.mkQ (Pi.single j 1)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Submodule.Quotient.mk_eq_zero M).1
      ((Module.forall_dual_apply_eq_zero_iff F2 _).1 h))
  set φ : (κ → F2[ℤ]) →ₗ[F2] F2 := ψ ∘ₗ (M.mkQ.restrictScalars F2) with hφdef
  have hφ : ∀ v ∈ M, φ v = 0 := fun v hv => by
    simp [hφdef, (Submodule.Quotient.mk_eq_zero M).2 hv]
  apply hG
  refine ⟨fun l => seqOf φ (Pi.single l 1), fun hfin => ?_, fun s => ?_⟩
  · -- the input has infinite weight
    set u := seqOf φ (Pi.single j (1 : F2[ℤ])) with hu
    let w : F2[ℤ] := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite u (hfin j))
    have hw : (fun k => w.coeff k) = u := by
      funext k
      simp [w, Finsupp.ofSupportFinite_coe]
    -- `p u = 0`: every shift of `p e_j` lies in `M`
    have hpu : ∀ k, conv p u k = 0 := fun k => by
      have h1 := conv_seqOf φ (Pi.single j 1) (delay (-k) * p) 0
      rw [conv_mul, conv_delay, neg_zero, delay_zero, one_mul, zero_sub, neg_neg, mul_smul]
        at h1
      rw [h1]
      exact hφ _ (M.smul_mem _ hpM)
    have hpw : p * w = 0 := ext_coeff fun k => by
      have := congrFun (conv_coeff p w) k
      rw [hw] at this
      rw [← this, hpu]
      rfl
    have hw0 : w = 0 := (mul_eq_zero.1 hpw).resolve_left hp
    have hu0 : u 0 = 0 := by rw [← hw, hw0]; rfl
    apply hψ
    have : u 0 = φ (Pi.single j 1) := by simp [hu, seqOf]
    rw [← hu0, this]
    rfl
  · -- the output is zero
    have h0 : encodeSeq G (fun l => seqOf φ (Pi.single l 1)) s = 0 := funext fun k => by
      rw [encodeSeq_seqOf]
      refine hφ _ (M.smul_mem _ (hCM ⟨Pi.single s 1, ?_⟩))
      exact Matrix.mulVec_single_one G s
    rw [h0]
    simp

/-- **Non-catastrophic encoders are exactly those with a right inverse over `F2[D, D⁻¹]`.** -/
theorem not_isCatastrophic_iff_exists_mul_eq_one {G : Matrix κ ι F2[ℤ]} :
    ¬IsCatastrophic G ↔ ∃ R : Matrix ι κ F2[ℤ], G * R = 1 :=
  ⟨exists_mul_eq_one_of_not_isCatastrophic, fun ⟨_, hR⟩ => not_isCatastrophic_of_rightInverse hR⟩

theorem isCatastrophic_iff {G : Matrix κ ι F2[ℤ]} :
    IsCatastrophic G ↔ ∀ R : Matrix ι κ F2[ℤ], G * R ≠ 1 := by
  rw [← not_iff_not, not_isCatastrophic_iff_exists_mul_eq_one]
  simp

end Converse

/-! ### Polynomial right inverses up to a delay -/

section Causal

/-- A Laurent polynomial is *causal* (a polynomial in `D`) when it has no negative powers. -/
def IsCausal (f : F2[ℤ]) : Prop := ∀ k, f.coeff k ≠ 0 → 0 ≤ k

theorem isCausal_one : IsCausal 1 := fun k hk => by
  classical
  rw [← delay_zero, coeff_delay] at hk
  split_ifs at hk with h
  · exact h.le
  · exact absurd rfl hk

theorem isCausal_delay_mul {f : F2[ℤ]} {s : ℕ} (h : ∀ k ∈ f.coeff.support, k.natAbs ≤ s) :
    IsCausal (delay (s : ℤ) * f) := fun k hk => by
  rw [coeff_delay_mul] at hk
  have := h _ (Finsupp.mem_support_iff.2 hk)
  omega

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **Massey–Sain: an encoder is non-catastrophic exactly when it has a polynomial right inverse
up to a delay**, `G(D) R(D) = D^s I` with `R(D)` a matrix of polynomials. -/
theorem not_isCatastrophic_iff_exists_causal {G : Matrix κ ι F2[ℤ]} :
    ¬IsCatastrophic G ↔
      ∃ (R : Matrix ι κ F2[ℤ]) (s : ℕ), (∀ i j, IsCausal (R i j)) ∧
        G * R = delay (s : ℤ) • (1 : Matrix κ κ F2[ℤ]) := by
  classical
  constructor
  · intro hG
    obtain ⟨R, hR⟩ := exists_mul_eq_one_of_not_isCatastrophic hG
    set s : ℕ := Finset.univ.sup fun p : ι × κ => (R p.1 p.2).coeff.support.sup Int.natAbs
    refine ⟨delay (s : ℤ) • R, s, fun i j => isCausal_delay_mul fun k hk => ?_, ?_⟩
    · exact (Finset.le_sup (f := Int.natAbs) hk).trans
        (Finset.le_sup (f := fun p : ι × κ => (R p.1 p.2).coeff.support.sup Int.natAbs)
          (Finset.mem_univ (i, j)))
    · rw [Matrix.mul_smul, hR]
  · rintro ⟨R, s, -, hR⟩
    refine not_isCatastrophic_of_rightInverse (R := delay (-(s : ℤ)) • R) ?_
    rw [Matrix.mul_smul, hR, smul_smul, ← delay_add, neg_add_cancel, delay_zero, one_smul]

end Causal

/-! ### Single-row encoders (`k = 1`) -/

section Row

variable {ι : Type*} [Finite ι]

/-- **The case `k = 1`**: a single-row encoder `(g_1(D), …, g_n(D))` is non-catastrophic
exactly when its entries generate the unit ideal of `F2[D, D⁻¹]`, i.e. when some polynomial
combination of them is a power of `D`. -/
theorem not_isCatastrophic_row_iff (g : ι → F2[ℤ]) :
    ¬IsCatastrophic (Matrix.of fun (_ : Fin 1) s => g s) ↔ Ideal.span (Set.range g) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  rw [not_isCatastrophic_iff_exists_mul_eq_one, Ideal.eq_top_iff_one,
    Ideal.span, Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨Finsupp.equivFunOnFinite.symm fun s => R s 0, ?_⟩
    have := congrFun (congrFun hR 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this, Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_comm]
  · rintro ⟨c, hc⟩
    refine ⟨Matrix.of fun s _ => c s, Matrix.ext fun a b => ?_⟩
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.mul_apply, Matrix.one_apply_eq,
      ← hc, Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_comm]

/-- **The case `k = 1`, with polynomial entries** (Massey–Sain): the encoder
`(g_1(D), …, g_n(D))` with polynomial entries is non-catastrophic exactly when the greatest
common divisor of its entries is a power of `D`. -/
theorem not_isCatastrophic_row_iff_gcd {ι : Type*} [Fintype ι] (g : ι → Polynomial F2) :
    ¬IsCatastrophic (Matrix.of fun (_ : Fin 1) s => Polynomial.toLaurent (g s)) ↔
      ∃ n : ℕ, Finset.univ.gcd g = Polynomial.X ^ n := by
  classical
  constructor
  · intro hG
    obtain ⟨R, hR⟩ := exists_mul_eq_one_of_not_isCatastrophic hG
    have h1 : ∑ s, Polynomial.toLaurent (g s) * R s 0 = 1 := by
      have := congrFun (congrFun hR 0) 0
      rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
    choose m f hf using fun s => LaurentPolynomial.exists_T_pow (R s 0)
    set N := ∑ s, m s
    have hmN : ∀ s, m s ≤ N := fun s =>
      Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have hsum : ∑ s, g s * (f s * Polynomial.X ^ (N - m s)) = Polynomial.X ^ N := by
      apply Polynomial.toLaurent_injective
      simp only [map_sum, map_mul, Polynomial.toLaurent_X_pow, hf, LaurentPolynomial.mul_T_assoc]
      have hc : ∀ s, ((m s : ℕ) : ℤ) + ((N - m s : ℕ) : ℤ) = N := fun s => by
        rw [Nat.cast_sub (hmN s)]; ring
      simp only [hc, ← mul_assoc, ← Finset.sum_mul, h1, one_mul]
    have hdvd : Finset.univ.gcd g ∣ Polynomial.X ^ N := by
      rw [← hsum]
      exact Finset.dvd_sum fun s _ => (Finset.gcd_dvd (Finset.mem_univ s)).mul_right _
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X N).1 hdvd
    exact ⟨i, hi.eq_of_normalized Finset.normalize_gcd
      ((Polynomial.monic_X_pow i).normalize_eq_self)⟩
  · rintro ⟨n, hn⟩
    obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul Finset.univ g
    refine not_isCatastrophic_of_rightInverse
      (R := Matrix.of fun s (_ : Fin 1) => LaurentPolynomial.T (-(n : ℤ)) *
        Polynomial.toLaurent (c s)) (Matrix.ext fun a b => ?_)
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.mul_apply, Matrix.one_apply_eq]
    have := congrArg Polynomial.toLaurent hc
    rw [hn, Polynomial.toLaurent_X_pow, map_sum] at this
    simp only [map_mul] at this
    simp only [Matrix.of_apply, mul_left_comm _ (LaurentPolynomial.T _), ← Finset.mul_sum, ← this,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- The standard non-catastrophic encoder `G(D) = (1 + D + D², 1 + D²)`: the sum of its two
outputs is `D` times the input, so `(1, 1)ᵀ` is a polynomial right inverse up to the delay `D`;
compare `Convolutional.isCatastrophic_example`. -/
theorem not_isCatastrophic_example :
    ¬IsCatastrophic
      (!![1 + delay 1 + delay 2, 1 + delay 2] : Matrix (Fin 1) (Fin 2) F2[ℤ]) := by
  refine not_isCatastrophic_iff_exists_causal.2 ⟨!![1; 1], 1, fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> exact isCausal_one
  · refine Matrix.ext fun a b => ?_
    fin_cases a; fin_cases b
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      mul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, Fin.zero_eta, Fin.isValue,
      Nat.cast_one]
    linear_combination add_self (1 + delay 2 : F2[ℤ])

end Row

end Convolutional
