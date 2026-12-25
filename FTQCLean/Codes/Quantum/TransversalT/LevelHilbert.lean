/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.Hilbert
import FTQCLean.Codes.Quantum.TransversalT.Level

/-!
# CSS codes with a transversal gate of level `l`: the Hilbert-space statement

The gate `R_{π/2^l} = diag(e^{-iπ/2^l}, e^{iπ/2^l})` is, up to a phase, `diag(1, e^{2πi/2^l})`,
the gate of level `l` of the diagonal Clifford hierarchy (`l = 2`: `S`, `l = 3`: `T`).

**Theorem** (`two_pow_succ_le_of_transversalRot`). Let `C` be a CSS code on `n` qubits whose
code space is mapped to itself by `(R_{π/2^l})^{⊗n}` (`transversalRot`), `1 ≤ l`, such that the
`2^(l-1)`-th power of this gate is not a scalar on the code space, and whose Z distance is at
least 3. Then `n ≥ 2^(l+1) - 1`.

The proof derives the hypotheses of `Level.two_pow_succ_le` from the code space, as in
`Hilbert.lean`: the gate multiplies `|s⟩` by a phase times `e^{2πi wt s / 2^l}`, so it preserves
the constancy of code vectors on cosets of `C_X` only if `wt (u + a) ≡ wt u (mod 2^l)` for
`u ∈ C_Z^⊥`, `a ∈ C_X` (`weight_mod_two_pow`); and its `2^(l-1)`-th power multiplies `|s⟩` by a
phase times `(-1)^{wt s}`, so it is a scalar on the code space unless some `x ∈ C_Z^⊥` has odd
weight.

Not covered: non-CSS codes, and transversal gates that apply different powers on different
qubits.
-/

open Finset

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open CSSCode

/-- The transversal rotation `(R_θ)^{⊗n}`, with `R_θ = diag(e^{-iθ}, e^{iθ})`. -/
noncomputable def transversalRot (θ : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron fun _ => Qubit.rot θ

omit [DecidableEq ι] in
theorem hammingNorm_eq_sum_val' (x : ι → F2) : hammingNorm x = ∑ i : ι, (x i).val := by
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (x i) with h | h
  · simp [h]
  · simp [h, show (1 : F2).val = 1 from rfl]

/-- `(R_θ)^{⊗n}` multiplies `|s⟩` by `e^{-i n θ} e^{2 i θ wt s}`. -/
theorem transversalRot_eq_diagonal (θ : ℝ) :
    transversalRot θ ι = Matrix.diagonal fun s =>
      Complex.exp (-(Fintype.card ι : ℂ) * θ * Complex.I) *
        Complex.exp ((hammingNorm s : ℂ) * (2 * θ) * Complex.I) := by
  ext t s
  rw [transversalRot, Matrix.piKron_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte, Qubit.rot, Matrix.diagonal_apply_eq]
    have hfac : ∀ i : ι,
        Complex.exp ((-1 : ℂ) ^ ((t i).val + 1) * (θ : ℝ) * Complex.I) =
          Complex.exp (-(θ : ℂ) * Complex.I +
            ((t i).val : ℂ) * (2 * (θ : ℂ)) * Complex.I) := by
      intro i
      congr 1
      rcases F2.eq_zero_or_eq_one (t i) with h | h <;> rw [h]
      · simp only [show (0 : F2).val = 0 from rfl, zero_add, pow_one, Nat.cast_zero, zero_mul]
        ring
      · simp only [show (1 : F2).val = 1 from rfl, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num,
          Nat.cast_one, one_mul]
        ring
    simp_rw [hfac, ← Complex.exp_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Complex.exp_add]
    congr 1
    rw [hammingNorm_eq_sum_val', Nat.cast_sum]
    ring
  · simp only [hts, ↓reduceIte]
    have hex : ∃ i : ι, t i ≠ s i := by
      by_contra h
      push Not at h
      exact hts (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Qubit.rot, hi])

/-- `e^{2πi m/2^l} = e^{2πi m'/2^l}` forces `m ≡ m' (mod 2^l)`. -/
theorem mod_two_pow_of_exp_eq {m m' l : ℕ}
    (h : Complex.exp ((m : ℂ) * (2 * (Real.pi / 2 ^ l : ℝ)) * Complex.I) =
      Complex.exp ((m' : ℂ) * (2 * (Real.pi / 2 ^ l : ℝ)) * Complex.I)) :
    m % 2 ^ l = m' % 2 ^ l := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2l : (2 : ℂ) ^ l ≠ 0 := pow_ne_zero _ two_ne_zero
  have : (m : ℂ) = m' + 2 ^ l * k := by
    push_cast at hk
    have h2 : ((m : ℂ) - m' - 2 ^ l * k) * (2 * Real.pi * Complex.I / 2 ^ l) = 0 := by
      rw [show ((m : ℂ) - m' - 2 ^ l * k) * (2 * Real.pi * Complex.I / 2 ^ l) =
        (m : ℂ) * (2 * (Real.pi / 2 ^ l)) * Complex.I -
          (m' * (2 * (Real.pi / 2 ^ l)) * Complex.I + k * (2 * Real.pi * Complex.I)) by
        field_simp
        ring]
      rw [hk]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linear_combination h3
    · exfalso
      simp [Complex.I_ne_zero, hpi] at h3
  have hz : (m : ℤ) = m' + 2 ^ l * k := by exact_mod_cast this
  have := congrArg (· % (2 ^ l : ℤ)) hz
  simp only [Int.add_mul_emod_self_left] at this
  exact_mod_cast this

/-- The diagonal entries of `(R_θ)^{⊗n}`. -/
noncomputable def rotEntry (θ : ℝ) (ι : Type*) [Fintype ι] (s : ι → F2) : ℂ :=
  Complex.exp (-(Fintype.card ι : ℂ) * θ * Complex.I) *
    Complex.exp ((hammingNorm s : ℂ) * (2 * θ) * Complex.I)

theorem transversalRot_pow_mulVec (θ : ℝ) (k : ℕ) (ψ : (ι → F2) → ℂ) (s : ι → F2) :
    ((transversalRot θ ι) ^ k).mulVec ψ s = rotEntry θ ι s ^ k * ψ s := by
  rw [transversalRot_eq_diagonal, Matrix.diagonal_pow, Matrix.mulVec_diagonal]
  rfl

/-- **Weights from the code space, level `l`.** If `(R_{π/2^l})^{⊗n}` maps the code space to
itself, then `wt (u + a) ≡ wt u (mod 2^l)` for `u ∈ C_Z^⊥` and `a ∈ C_X`. -/
theorem weight_mod_two_pow {C : CSSCode ι} {l : ℕ}
    (hR : ∀ ψ ∈ C.toStabCode.codeSpace, (transversalRot (Real.pi / 2 ^ l) ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    {u : ι → F2} (hu : u ∈ C.C_Z.dual) {a : ι → F2} (ha : a ∈ C.C_X) :
    hammingNorm (u + a) % 2 ^ l = hammingNorm u % 2 ^ l := by
  classical
  have hψ := cosetState_mem_codeSpace (C := C) hu
  have h := (codeSpace_invariant (hR _ hψ)).1 u a ha
  have e := transversalRot_pow_mulVec (Real.pi / 2 ^ l) 1 (C.cosetState u)
  simp only [pow_one] at e
  rw [e, e] at h
  have h1 : C.cosetState u (u + a) = 1 := by simp [cosetState, ha]
  have h0 : C.cosetState u u = 1 := by simp [cosetState, C.C_X.zero_mem]
  rw [h1, h0, mul_one, mul_one, rotEntry, rotEntry] at h
  exact mod_two_pow_of_exp_eq (mul_left_cancel₀ (Complex.exp_ne_zero _) h)

omit [Fintype ι] [DecidableEq ι] in
theorem exp_pow_of_even {m l : ℕ} (hl : 1 ≤ l) (hm : Even m) :
    (Complex.exp ((m : ℂ) * (2 * (Real.pi / 2 ^ l : ℝ)) * Complex.I)) ^ (2 ^ (l - 1)) = 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [← Complex.exp_natCast_mul]
  have h2 : (2 : ℂ) ^ l = 2 * 2 ^ (l - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h2' : (2 : ℂ) ^ (l - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have : (((2 ^ (l - 1) : ℕ) : ℂ)) * (((k + k : ℕ) : ℂ) * (2 * (Real.pi / 2 ^ l : ℝ)) *
      Complex.I) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    rw [h2]
    field_simp
    ring
  rw [this, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- **A CSS code with a transversal gate of level `l` and Z distance 3 has at least
`2^(l+1) - 1` qubits.** Let `C` be a CSS code on `n` qubits, with any number of logical qubits,
whose code space is mapped to itself by `(R_{π/2^l})^{⊗n}`, `R_θ = diag(e^{-iθ}, e^{iθ})`, where
`1 ≤ l`. Suppose the `2^(l-1)`-th power of this gate, which is `Z^{⊗n}` up to a phase, is not a
scalar on the code space, and that the Z distance is at least 3. Then `n ≥ 2^(l+1) - 1`.

For `l = 3` (`T`) this is `n ≥ 15`, for `l = 2` (`S`) `n ≥ 7`, attained by the punctured
Reed–Muller codes `[[2^(l+1) - 1, 1, 3]]`. This is the lower bound in the claim of Koutsioumpas,
Banfield and Kay (arXiv:2210.14066) for CSS codes; the X distance is not used. -/
theorem two_pow_succ_le_of_transversalRot {C : CSSCode ι} {l : ℕ} (hl : 1 ≤ l)
    (hR : ∀ ψ ∈ C.toStabCode.codeSpace, (transversalRot (Real.pi / 2 ^ l) ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((transversalRot (Real.pi / 2 ^ l) ι) ^ (2 ^ (l - 1))).mulVec ψ = c • ψ)
    (hZ : C.ZDistGE 3) : 2 ^ (l + 1) ≤ Fintype.card ι + 1 := by
  obtain ⟨x, hx, hodd⟩ : ∃ x ∈ C.C_Z.dual, hammingNorm x % 2 = 1 := by
    by_contra hall
    push Not at hall
    apply hNC
    refine ⟨Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 2 ^ l : ℝ) * Complex.I) ^
      (2 ^ (l - 1)), fun ψ hψ => funext fun s => ?_⟩
    rw [transversalRot_pow_mulVec, Pi.smul_apply, smul_eq_mul, rotEntry, mul_pow]
    by_cases hs : s ∈ C.C_Z.dual
    · rw [exp_pow_of_even hl (Nat.even_iff.2 (by have := hall s hs; omega)), mul_one]
    · rw [(codeSpace_invariant hψ).2 s hs, mul_zero, mul_zero]
  refine Level.two_pow_succ_le (D := C.C_X) (x := x) (fun a ha => ?_) (Nat.odd_iff.2 hodd)
    (fun u hu hxu => ?_)
  · have := weight_mod_two_pow hR C.C_Z.dual.zero_mem ha
    simp only [zero_add, hammingNorm_zero, Nat.zero_mod] at this
    exact Nat.dvd_of_mod_eq_zero this
  · by_contra hlt
    have huZ := hZ u hu (by omega)
    apply hxu
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hx u huZ

end TransversalT
