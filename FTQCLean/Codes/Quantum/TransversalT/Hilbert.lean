/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalT.Length
import FTQCLean.FT.Transversal.CSSGates

/-!
# Length bounds for CSS codes on which transversal `T` acts as a non-Clifford gate

Let `C` be a CSS code on `n` qubits (any number of logical qubits) whose code space is mapped to
itself by the transversal gate `T^{⊗n}` (`Clifford.transversalT`), and on which `T^{⊗n}` does not
act as a Clifford gate, in the sense that its fourth power is not a scalar on the code space. If
the X and Z distances are at least 3, 5 or 7, then `n ≥ 15`, `29` or `39`
(`fifteen_le_card_of_transversalT`, `twentyNine_le_card_of_transversalT`,
`thirtyNine_le_card_of_transversalT`).

## Proof

Every vector of the code space is a combination of coset states `|u + C_X⟩`, `u ∈ C_Z^⊥`
(`CSSCode.span_cosetState_eq_codeSpace`), so it is constant on each coset of `C_X` and vanishes
outside `C_Z^⊥`. `T^{⊗n}` multiplies `|s⟩` by a global phase times `ω^{wt s}`, `ω = e^{iπ/4}`.
Applied to `|u + C_X⟩` and required to stay constant on `u + C_X`, this gives
`wt(u + a) ≡ wt u (mod 8)` for all `a ∈ C_X`; in particular every weight in `C_X` is divisible by 8.
If every `u ∈ C_Z^⊥` had even weight, `(T^{⊗n})^4`, which multiplies `|s⟩` by a phase times
`(-1)^{wt s}`, would be a scalar on the code space. So some logical X operator `x` has odd weight,
and `C_X`, `x` satisfy `IsTransversalTCode` (`isTransversalTCode_of_transversalT`).

The fourth power is used for "non-Clifford" because a diagonal one-qubit gate `diag(1, ω^r)` is
Clifford exactly when `ω^{4r} = 1`.
-/

open Finset

namespace TransversalT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open CSSCode

/-- Code space vectors are constant on cosets of `C_X` and vanish outside `C_Z^⊥`. -/
theorem codeSpace_invariant {C : CSSCode ι} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) :
    (∀ y, ∀ a ∈ C.C_X, ψ (y + a) = ψ y) ∧ ∀ y, y ∉ C.C_Z.dual → ψ y = 0 := by
  classical
  rw [← span_cosetState_eq_codeSpace] at hψ
  induction hψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    refine ⟨fun y a ha => ?_, fun y hy => ?_⟩
    · simp only [cosetState]
      have : y + a - u ∈ C.C_X ↔ y - u ∈ C.C_X := by
        rw [show y + a - u = (y - u) + a by abel]
        exact ⟨fun h => by simpa using C.C_X.sub_mem h ha, fun h => C.C_X.add_mem h ha⟩
      simp only [this]
    · simp only [cosetState]
      split_ifs with h
      · exfalso
        apply hy
        have := C.orth h
        simpa using C.C_Z.dual.add_mem this hu
      · rfl
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  | add v w _ _ hv hw =>
    exact ⟨fun y a ha => by simp [hv.1 y a ha, hw.1 y a ha],
      fun y hy => by simp [hv.2 y hy, hw.2 y hy]⟩
  | smul c v _ hv =>
    exact ⟨fun y a ha => by simp [hv.1 y a ha], fun y hy => by simp [hv.2 y hy]⟩

/-- The global phase of `T^{⊗n}`. -/
noncomputable def tPhase (ι : Type*) [Fintype ι] : ℂ :=
  Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I)

theorem transversalT_mulVec (ψ : (ι → F2) → ℂ) (s : ι → F2) :
    (Clifford.transversalT ι).mulVec ψ s =
      tPhase ι * Complex.exp ((hammingNorm s : ℂ) * (Real.pi / 4) * Complex.I) * ψ s := by
  rw [Clifford.transversalT_eq_diagonal, Matrix.mulVec_diagonal, tPhase]

omit [DecidableEq ι] in
theorem tPhase_ne_zero : tPhase ι ≠ 0 := Complex.exp_ne_zero _

/-- `e^{iπ m/4} = e^{iπ m'/4}` forces `m ≡ m' (mod 8)`. -/
theorem mod_eight_of_exp_eq {m m' : ℕ}
    (h : Complex.exp ((m : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp ((m' : ℂ) * (Real.pi / 4) * Complex.I)) : m % 8 = m' % 8 := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have : (m : ℂ) = m' + 8 * k := by
    have h2 : ((m : ℂ) - m' - 8 * k) * ((Real.pi : ℂ) / 4 * Complex.I) = 0 := by
      linear_combination hk
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linear_combination h3
    · exfalso
      simp [Complex.I_ne_zero, hpi] at h3
  have hz : (m : ℤ) = m' + 8 * k := by exact_mod_cast this
  omega

/-- **Weights from the code space.** If `T^{⊗n}` maps the code space to itself, then for
`u ∈ C_Z^⊥` and `a ∈ C_X`, `wt (u + a) ≡ wt u (mod 8)`. -/
theorem weight_mod_eight {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    {u : ι → F2} (hu : u ∈ C.C_Z.dual) {a : ι → F2} (ha : a ∈ C.C_X) :
    hammingNorm (u + a) % 8 = hammingNorm u % 8 := by
  classical
  have hψ := cosetState_mem_codeSpace (C := C) hu
  have h := (codeSpace_invariant (hT _ hψ)).1 u a ha
  rw [transversalT_mulVec, transversalT_mulVec] at h
  have h1 : C.cosetState u (u + a) = 1 := by simp [cosetState, ha]
  have h0 : C.cosetState u u = 1 := by simp [cosetState, C.C_X.zero_mem]
  rw [h1, h0, mul_one, mul_one] at h
  exact mod_eight_of_exp_eq (mul_left_cancel₀ tPhase_ne_zero h)

theorem transversalT_pow_four_mulVec (ψ : (ι → F2) → ℂ) (s : ι → F2) :
    ((Clifford.transversalT ι) ^ 4).mulVec ψ s =
      tPhase ι ^ 4 * (Complex.exp ((hammingNorm s : ℂ) * (Real.pi / 4) * Complex.I)) ^ 4 *
        ψ s := by
  simp only [pow_succ, pow_zero, one_mul, ← Matrix.mulVec_mulVec, transversalT_mulVec]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem exp_pow_four_of_even {m : ℕ} (hm : Even m) :
    (Complex.exp ((m : ℂ) * (Real.pi / 4) * Complex.I)) ^ 4 = 1 := by
  obtain ⟨k, rfl⟩ := hm
  rw [← Complex.exp_natCast_mul]
  have : ((4 : ℕ) : ℂ) * (((k + k : ℕ) : ℂ) * (Real.pi / 4) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- If `T^{⊗n}` preserves the code space and its fourth power is not a scalar there, then the
X stabilizers and some logical X operator satisfy `IsTransversalTCode`. -/
theorem isTransversalTCode_of_transversalT {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ)
    {d : ℕ} (hX : C.XDistGE d) (hZ : C.ZDistGE d) :
    ∃ x r, IsTransversalTCode C.C_X x r d := by
  obtain ⟨x, hx, hodd⟩ : ∃ x ∈ C.C_Z.dual, hammingNorm x % 2 = 1 := by
    by_contra hall
    push Not at hall
    apply hNC
    refine ⟨tPhase ι ^ 4, fun ψ hψ => funext fun s => ?_⟩
    rw [transversalT_pow_four_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hs : s ∈ C.C_Z.dual
    · rw [exp_pow_four_of_even (Nat.even_iff.2 (by have := hall s hs; omega)), mul_one]
    · rw [(codeSpace_invariant hψ).2 s hs, mul_zero, mul_zero]
  have h8 : ∀ a ∈ C.C_X, hammingNorm a % 8 = 0 := fun a ha => by
    have := weight_mod_eight hT C.C_Z.dual.zero_mem ha
    simpa using this
  refine ⟨x, hammingNorm x % 8, ⟨h8, fun a ha => weight_mod_eight hT hx ha, by omega,
    fun a ha => ?_, fun u hu hxu => ?_⟩⟩
  · by_contra hlt
    have hmem := hX (x + a) (C.C_Z.dual.add_mem hx (C.orth ha)) (by omega)
    have hxX : x ∈ C.C_X := by simpa using C.C_X.sub_mem hmem ha
    have := h8 x hxX
    omega
  · by_contra hlt
    have huZ := hZ u hu (by omega)
    apply hxu
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hx u huZ

/-- **A CSS code with transversal `T` acting as a non-Clifford gate and distance 3 has at least
15 qubits.** -/
theorem fifteen_le_card_of_transversalT {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ)
    (hX : C.XDistGE 3) (hZ : C.ZDistGE 3) : 15 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_of_transversalT hT hNC hX hZ
  exact fifteen_le_card h le_rfl

/-- **Distance 5: at least 29 qubits.** -/
theorem twentyNine_le_card_of_transversalT {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ)
    (hX : C.XDistGE 5) (hZ : C.ZDistGE 5) : 29 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_of_transversalT hT hNC hX hZ
  exact twentyNine_le_card h le_rfl

/-- **Distance 7: at least 39 qubits.** -/
theorem thirtyNine_le_card_of_transversalT {C : CSSCode ι}
    (hT : ∀ ψ ∈ C.toStabCode.codeSpace, (Clifford.transversalT ι).mulVec ψ ∈
      C.toStabCode.codeSpace)
    (hNC : ¬ ∃ c : ℂ, ∀ ψ ∈ C.toStabCode.codeSpace,
      ((Clifford.transversalT ι) ^ 4).mulVec ψ = c • ψ)
    (hX : C.XDistGE 7) (hZ : C.ZDistGE 7) : 39 ≤ Fintype.card ι := by
  obtain ⟨x, r, h⟩ := isTransversalTCode_of_transversalT hT hNC hX hZ
  exact thirtyNine_le_card h le_rfl

end TransversalT
