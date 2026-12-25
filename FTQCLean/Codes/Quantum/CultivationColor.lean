/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CultivationCheck
import FTQCLean.Codes.Quantum.DistillationHilbert
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Stabilizer.Hilbert.Detection

/-!
# Cultivating a `T` state in a color code

The magic state `|T⟩ ∝ |0⟩ + ω |1⟩`, `ω = e^{iπ/4}`, is the `+1` eigenstate of the Hermitian
Clifford involution `H_XY = (X + Y)/√2` (`Cultivation.hxy`). On a self-dual, doubly even CSS
code with one logical qubit and an odd number `n` of qubits (the triangular color codes), the
transversal operator `H_XY^{⊗ n}` preserves the code space and acts on the coset states
`|0̄⟩, |1̄⟩` as `|0̄⟩ ↦ ω^n |1̄⟩`, `|1̄⟩ ↦ ω^{-n} |0̄⟩` (`Cultivation.hxyN_mulVec_cosetState_zero`,
`Cultivation.hxyN_mulVec_cosetState_one`). Its `+1` eigenvector in the code is the encoded magic
state `|0̄⟩ + ω^n |1̄⟩` (`Cultivation.magic`), the logical `T^{±1} |+⟩`.

Measuring `H_XY^{⊗ n}` is a transversal check in the sense of `FTQCLean.FT.CultivationCheck`
(`Cultivation.isTransversalCheck_hxyN`), so the fault-distance theorem applies: for every run of
checks and faults on fewer than `d` sites ending with a check of outcome `+1`, the projection of
the final state onto the code space is a multiple of the encoded magic state
(`Cultivation.colorCode_run_postselect`). The instances are the `[[7, 1, 3]]` color code
(`Cultivation.tri7_run_postselect`, which checks `T† |+⟩`) and the `[[17, 1, 5]]` color code
(`Cultivation.tri17_run_postselect`, which checks `T |+⟩`), the two codes of the injection and
growth stages of cultivation.

Source: C. Gidney, N. Shutty and C. Jones, *Magic state cultivation: growing T states as cheap
as CNOT gates*, arXiv:2409.17595 (2024); D. Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Section 13.

## Main definitions

* `Cultivation.hxy`: the single-qubit `H_XY = (X + Y)/√2`.
* `Cultivation.hxyN`: the transversal `H_XY^{⊗ n}`.
* `Cultivation.magic`: the encoded magic state `|0̄⟩ + ω^n |1̄⟩`.

## Main statements

* `Cultivation.isTransversalCheck_piKron`: products of single-site Hermitian involutions are
  transversal checks.
* `Cultivation.eq_cosetState_of_mem_codeSpace`: the code space is spanned by the coset states.
* `Cultivation.proj_mulVec_eq_smul_magic`: the check projector maps the code onto the magic
  state.
* `Cultivation.colorCode_run_postselect`, `Cultivation.tri7_run_postselect`,
  `Cultivation.tri17_run_postselect`: cultivation checks leave the encoded magic state.
-/

open Matrix

namespace Cultivation

/-! ### Transversal checks from single-site involutions -/

section PiKron

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **A product of single-site Hermitian involutions is a transversal check.** -/
theorem isTransversalCheck_piKron (h : ∀ i, Matrix (X i) (X i) ℂ) (hh : ∀ i, (h i)ᴴ = h i)
    (hsq : ∀ i, h i * h i = 1) : IsTransversalCheck (piKron h) where
  herm := by
    rw [piKron_conjTranspose]
    exact congrArg piKron (funext hh)
  sq := by
    rw [piKron_mul, show (fun i => h i * h i) = fun i => (1 : Matrix (X i) (X i) ℂ) from
      funext hsq, piKron_one]
  conj_supp S A hA := by
    have hmem : A ∈ Subalgebra.toSubmodule (supportedOperators X S).toSubalgebra := hA
    rw [supportedOperators_eq_span_piKron] at hmem
    clear hA
    induction hmem using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨K, rfl⟩ := hB
      rw [piKron_mul, piKron_mul]
      have : (fun i => h i * (if i ∈ S then K i else 1) * h i) =
          fun i => if i ∈ S then h i * K i * h i else 1 := by
        funext i
        split_ifs
        · rfl
        · rw [Matrix.mul_one, hsq]
      rw [this]
      exact Matrix.isSupportedOn_piKron_ite S _
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact Matrix.IsSupportedOn.zero S
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact hx.add hy
    | smul c x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact hx.smul c

/-- **Hook faults**: applying the factors of a transversal check on a set `A` only is an
operator on the complement of `A` times the check. -/
theorem piKron_ite_mem_checkSpan (h : ∀ i, Matrix (X i) (X i) ℂ) (hsq : ∀ i, h i * h i = 1)
    (A : Finset ι) :
    piKron (fun i => if i ∈ A then h i else 1) ∈ checkSpan (piKron h) Aᶜ := by
  have : piKron (fun i => if i ∈ A then h i else 1) =
      piKron (fun i => if i ∈ Aᶜ then h i else 1) * piKron h := by
    rw [piKron_mul]
    congr 1
    funext i
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, ite_eq_right (Finset.notMem_compl.2 hi), Matrix.one_mul]
    · rw [ite_eq_right hi, ite_eq_left (Finset.mem_compl.2 hi), hsq]
  rw [this]
  exact mul_mem_checkSpan_of_isSupportedOn (Matrix.isSupportedOn_piKron_ite _ _)

end PiKron

/-! ### The single-qubit check `H_XY` -/

/-- `ω = e^{iπ/4}`. -/
noncomputable def omega : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

theorem omega_ne_zero : omega ≠ 0 := Complex.exp_ne_zero _

theorem omega_sq : omega ^ 2 = Complex.I := by
  rw [omega, ← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) =
    Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]

theorem star_omega : star omega = omega⁻¹ := by
  rw [omega, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  rw [map_mul, Complex.conj_I, map_div₀, Complex.conj_ofReal, map_ofNat]
  ring

/-- `H_XY = (X + Y)/√2 = [[0, ω⁻¹], [ω, 0]]`. -/
noncomputable def hxy : Matrix F2 F2 ℂ :=
  Matrix.of fun a b => if b = a + 1 then (if a = 0 then omega⁻¹ else omega) else 0

theorem hxy_conjTranspose : hxyᴴ = hxy := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [hxy, conjTranspose_apply, star_omega, show (1 : F2) + 1 = 0 from rfl]

theorem hxy_mul_self : hxy * hxy = 1 := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [hxy, Matrix.mul_apply, MagicTwirl.sum_F2, omega_ne_zero,
      show (1 : F2) + 1 = 0 from rfl]

/-- The magic state `|0⟩ + ω |1⟩` is the `+1` eigenvector of `H_XY`. -/
theorem hxy_mulVec_magic : hxy *ᵥ ![1, omega] = ![1, omega] := by
  funext a
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [hxy, Matrix.mulVec, dotProduct, omega_ne_zero, show (1 : F2) + 1 = 0 from rfl]

theorem hxy_apply_add_one (a : F2) :
    hxy a (a + 1) = omega⁻¹ * (if a ≠ 0 then Complex.I else 1) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [hxy]
  · simp only [hxy, Matrix.of_apply, show (1 : F2) + 1 = 0 from rfl, ↓reduceIte, ne_eq,
      one_ne_zero, not_false_eq_true]
    rw [← omega_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ omega_ne_zero, one_mul]

/-! ### Transversal `H_XY` on coset states -/

section Coset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transversal check `H_XY^{⊗ n}`. -/
noncomputable def hxyN (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (ι → F2) (ι → F2) ℂ :=
  piKron fun _ : ι => hxy

theorem isTransversalCheck_hxyN : IsTransversalCheck (X := fun _ : ι => F2) (hxyN ι) :=
  isTransversalCheck_piKron _ (fun _ => hxy_conjTranspose) fun _ => hxy_mul_self

/-- `H_XY^{⊗ n}` flips every qubit with the phase `ω^{-n} i^{|σ|}`. -/
theorem hxyN_mulVec_apply (v : (ι → F2) → ℂ) (σ : ι → F2) :
    (hxyN ι *ᵥ v) σ = omega⁻¹ ^ Fintype.card ι * Complex.I ^ hammingNorm σ * v (σ + 1) := by
  simp only [Matrix.mulVec, dotProduct, hxyN, piKron_apply]
  rw [Finset.sum_eq_single (σ + 1)]
  · congr 1
    have h : ∀ i, hxy (σ i) ((σ + 1) i) =
        omega⁻¹ * (if σ i ≠ 0 then Complex.I else 1) := fun i => by
      rw [Pi.add_apply, Pi.one_apply]
      exact hxy_apply_add_one (σ i)
    simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_ite, one_pow, mul_one]
    rfl
  · intro τ _ hτ
    rw [Finset.prod_eq_zero_iff.2, zero_mul]
    obtain ⟨i, hi⟩ : ∃ i, τ i ≠ σ i + 1 := by
      by_contra h
      push Not at h
      exact hτ (funext h)
    exact ⟨i, Finset.mem_univ _, by simp [hxy, hi]⟩
  · exact fun h => absurd (Finset.mem_univ _) h

omit [DecidableEq ι] in
theorem hammingNorm_add_one (x : ι → F2) :
    hammingNorm (x + 1) + hammingNorm x = Fintype.card ι := by
  classical
  have h : ∀ i, (x + 1) i ≠ 0 ↔ ¬ (x i ≠ 0) := fun i => by
    rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [h, show (1 : F2) + 1 = 0 from rfl]
  simp only [hammingNorm, h]
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

omit [Fintype ι] [DecidableEq ι] in
theorem sub_one_eq_add_one (y : ι → F2) : y - 1 = y + 1 := by
  funext i
  rcases F2.eq_zero_or_eq_one (y i) with h | h <;> simp [h, show (1 : F2) + 1 = 0 from rfl]

theorem I_pow_of_four_dvd {k : ℕ} (hk : 4 ∣ k) : Complex.I ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_mul, Complex.I_pow_four, one_pow]

variable (C : CSSCode ι)

theorem hxyN_mulVec_cosetState_zero (hDE : C.IsDoublyEven) :
    hxyN ι *ᵥ C.cosetState 0 = omega ^ Fintype.card ι • C.cosetState 1 := by
  funext σ
  rw [hxyN_mulVec_apply, Pi.smul_apply, smul_eq_mul, CSSCode.cosetState, CSSCode.cosetState,
    sub_zero, sub_one_eq_add_one]
  by_cases hσ : σ + 1 ∈ C.C_X
  · rw [ite_eq_left hσ]
    have hI : Complex.I ^ hammingNorm σ = Complex.I ^ Fintype.card ι := by
      have h := hammingNorm_add_one (σ + 1)
      rw [add_assoc, show (1 : ι → F2) + 1 = 0 from funext fun _ => rfl, add_zero] at h
      rw [← h, pow_add, I_pow_of_four_dvd (hDE _ hσ), mul_one]
    rw [hI, mul_one, mul_one, ← omega_sq, ← pow_mul, inv_pow, two_mul, pow_add, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ omega_ne_zero), one_mul]
  · rw [ite_eq_right hσ, mul_zero, mul_zero]

theorem hxyN_mulVec_cosetState_one (hDE : C.IsDoublyEven) :
    hxyN ι *ᵥ C.cosetState 1 = omega⁻¹ ^ Fintype.card ι • C.cosetState 0 := by
  funext σ
  rw [hxyN_mulVec_apply, Pi.smul_apply, smul_eq_mul, CSSCode.cosetState, CSSCode.cosetState,
    add_sub_cancel_right, sub_zero]
  by_cases hσ : σ ∈ C.C_X
  · rw [ite_eq_left hσ, I_pow_of_four_dvd (hDE _ hσ), mul_one]
  · rw [ite_eq_right hσ, mul_zero, mul_zero]

/-- A hook fault of the check: `H_XY` applied on the qubits of `A` only. -/
theorem hxyN_partial_mem_checkSpan (A : Finset ι) :
    piKron (fun i : ι => if i ∈ A then hxy else 1) ∈ checkSpan (hxyN ι) Aᶜ :=
  piKron_ite_mem_checkSpan (X := fun _ : ι => F2) (fun _ => hxy) (fun _ => hxy_mul_self) A

/-- The encoded magic state `|0̄⟩ + ω^n |1̄⟩`. -/
noncomputable def magic : (ι → F2) → ℂ := C.cosetState 0 + omega ^ Fintype.card ι • C.cosetState 1

theorem hxyN_mulVec_magic (hDE : C.IsDoublyEven) : hxyN ι *ᵥ magic C = magic C := by
  rw [magic, mulVec_add, mulVec_smul, hxyN_mulVec_cosetState_zero C hDE,
    hxyN_mulVec_cosetState_one C hDE, smul_smul, inv_pow, mul_inv_cancel₀
      (pow_ne_zero _ omega_ne_zero), one_smul, add_comm]

/-! ### The code space of a self-dual doubly even code with one logical qubit -/

omit [DecidableEq ι] in
theorem one_mem_dual_C_Z (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven) :
    (1 : ι → F2) ∈ C.C_Z.dual := by
  rw [LinearCode.mem_dual]
  intro z hz
  rw [← hSD] at hz
  obtain ⟨m, hm⟩ := hDE z hz
  rw [dotProduct_one, sum_zmod_two_eq_hammingNorm, hm, Nat.cast_mul]
  rw [show ((4 : ℕ) : F2) = 0 from rfl, zero_mul]

omit [DecidableEq ι] in
theorem one_notMem_C_X (hDE : C.IsDoublyEven) (hn : Odd (Fintype.card ι)) :
    (1 : ι → F2) ∉ C.C_X := by
  intro h
  have h4 := hDE 1 h
  have h1 : hammingNorm (1 : ι → F2) = Fintype.card ι := by
    simp [hammingNorm, Finset.card_univ]
  rw [h1] at h4
  obtain ⟨k, hk⟩ := hn
  omega

omit [DecidableEq ι] in
/-- With one logical qubit, `C_Z⊥ = C_X ∪ (1 + C_X)`. -/
theorem mem_C_X_or_of_mem_dual (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {y : ι → F2}
    (hy : y ∈ C.C_Z.dual) : y ∈ C.C_X ∨ y + 1 ∈ C.C_X := by
  have hu := one_mem_dual_C_Z C hSD hDE
  have hu_not := one_notMem_C_X C hDE hn
  have hu_ne : (1 : ι → F2) ≠ 0 := fun h => hu_not (h ▸ C.C_X.zero_mem)
  have hle : C.C_X ⊔ Submodule.span F2 {(1 : ι → F2)} ≤ C.C_Z.dual :=
    sup_le C.orth ((Submodule.span_singleton_le_iff_mem _ _).2 hu)
  have hinf : C.C_X ⊓ Submodule.span F2 {(1 : ι → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 hu_not
  have hfr_dual : Module.finrank F2 C.C_Z.dual = Module.finrank F2 C.C_X + 1 := by
    have hadd1 := C.numLogical_toStabCode_add
    have hadd2 := LinearCode.finrank_dual_add_finrank C.C_Z
    omega
  have hfr_sup : Module.finrank F2 ↥(C.C_X ⊔ Submodule.span F2 {(1 : ι → F2)}) =
      Module.finrank F2 C.C_Z.dual := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq C.C_X (Submodule.span F2 {(1 : ι → F2)})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu_ne] at h
    omega
  rw [← Submodule.eq_of_le_of_finrank_eq hle hfr_sup, Submodule.mem_sup] at hy
  obtain ⟨x, hx, z, hz, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · left
    simpa using hx
  · right
    rw [one_smul, add_assoc, show (1 : ι → F2) + 1 = 0 from funext fun _ => rfl, add_zero]
    exact hx

/-- **The code space is spanned by the coset states**: a code vector `w` is
`w(0) |0̄⟩ + w(1) |1̄⟩`. -/
theorem eq_cosetState_of_mem_codeSpace (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {w : (ι → F2) → ℂ}
    (hw : w ∈ C.toStabCode.codeSpace) :
    w = w 0 • C.cosetState 0 + w 1 • C.cosetState 1 := by
  have hu := one_mem_dual_C_Z C hSD hDE
  have hu_not := one_notMem_C_X C hDE hn
  funext y
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, CSSCode.cosetState,
    CSSCode.cosetState, sub_zero, sub_one_eq_add_one]
  by_cases hy : y ∈ C.C_Z.dual
  · rcases mem_C_X_or_of_mem_dual C hSD hDE hn hk hy with h | h
    · have h1 : y + 1 ∉ C.C_X := fun h' => hu_not (by simpa using C.C_X.sub_mem h' h)
      have hw0 := C.apply_add_of_mem_codeSpace hw h 0
      rw [zero_add] at hw0
      rw [ite_eq_left h, ite_eq_right h1, hw0]
      ring
    · have h0 : y ∉ C.C_X := fun h' => hu_not (by simpa using C.C_X.sub_mem h h')
      have hw1 := C.apply_add_of_mem_codeSpace hw h 1
      rw [show (1 : ι → F2) + (y + 1) = y by
        rw [add_comm, add_assoc, show (1 : ι → F2) + 1 = 0 from funext fun _ => rfl,
          add_zero]] at hw1
      rw [ite_eq_right h0, ite_eq_left h, hw1]
      ring
  · have h0 : y ∉ C.C_X := fun h => hy (C.orth h)
    have h1 : y + 1 ∉ C.C_X := fun h => hy (by
      simpa [add_assoc, show (1 : ι → F2) + 1 = 0 from funext fun _ => rfl] using
        C.C_Z.dual.add_mem (C.orth h) hu)
    rw [ite_eq_right h0, ite_eq_right h1, C.apply_eq_zero_of_mem_codeSpace hw hy]
    ring

theorem hxyN_mulVec_mem (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {w : (ι → F2) → ℂ}
    (hw : w ∈ C.toStabCode.codeSpace) : hxyN ι *ᵥ w ∈ C.toStabCode.codeSpace := by
  rw [eq_cosetState_of_mem_codeSpace C hSD hDE hn hk hw, mulVec_add, mulVec_smul, mulVec_smul,
    hxyN_mulVec_cosetState_zero C hDE, hxyN_mulVec_cosetState_one C hDE, smul_smul, smul_smul]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace (one_mem_dual_C_Z C hSD hDE)))
    (Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace C.C_Z.dual.zero_mem))

/-- **The check projector maps the code onto the encoded magic state.** -/
theorem proj_mulVec_eq_smul_magic (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1) {w : (ι → F2) → ℂ}
    (hw : w ∈ C.toStabCode.codeSpace) :
    GaugeFixing.proj (hxyN ι) *ᵥ w =
      ((w 0 + omega⁻¹ ^ Fintype.card ι * w 1) / 2) • magic C := by
  have hω : omega ^ Fintype.card ι ≠ 0 := pow_ne_zero _ omega_ne_zero
  conv_lhs => rw [eq_cosetState_of_mem_codeSpace C hSD hDE hn hk hw]
  rw [GaugeFixing.proj, smul_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_smul,
    mulVec_smul, hxyN_mulVec_cosetState_zero C hDE, hxyN_mulVec_cosetState_one C hDE, magic]
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, inv_pow]
  field_simp
  ring

/-- **Cultivation in a color code.** On a self-dual doubly even CSS code with one logical qubit,
an odd number of qubits and distance at least `d`, run any sequence of `H_XY^{⊗ n}` checks and
faults in the check span of a set of fewer than `d` qubits on a code state (operators on the set,
and hook faults `Cultivation.hxyN_partial_mem_checkSpan`). If the last check has outcome `+1`,
the projection of the final state onto the code space is a multiple of the encoded magic state
`|0̄⟩ + ω^n |1̄⟩`. -/
theorem colorCode_run_postselect {d : ℕ} (hSD : C.IsSelfDual) (hDE : C.IsDoublyEven)
    (hn : Odd (Fintype.card ι)) (hk : C.toStabCode.numLogical = 1)
    (hd : C.toStabCode.DistGE d) {S : Finset ι} (hS : S.card < d)
    {l : List (Step (fun _ : ι => F2))} (hl : FaultsIn (hxyN ι) S l) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) :
    ∃ c : ℂ, ∀ φ ∈ C.toStabCode.codeSpace,
      star φ ⬝ᵥ (run (hxyN ι) (l ++ [.check true]) *ᵥ ψ) = c * (star φ ⬝ᵥ magic C) := by
  obtain ⟨c, hc⟩ := run_postselect (Q := C.toStabCode.codeSpace) isTransversalCheck_hxyN
    (fun w hw => hxyN_mulVec_mem C hSD hDE hn hk hw)
    (StabCode.distGE_codeSpace_iff.2 hd) hS hl hψ
  refine ⟨c * ((ψ 0 + omega⁻¹ ^ Fintype.card ι * ψ 1) / 2), fun φ hφ => ?_⟩
  rw [hc φ hφ, proj_mulVec_eq_smul_magic C hSD hDE hn hk hψ, dotProduct_smul, smul_eq_mul,
    mul_assoc]

end Coset

/-! ### The `[[7, 1, 3]]` and `[[17, 1, 5]]` color codes -/

open ColorCode2D

/-- **Cultivating `T† |+⟩` in the `[[7, 1, 3]]` color code**: with faults on at most two qubits,
a run ending with an `H_XY^{⊗ 7}` check of outcome `+1` leaves the encoded `|0̄⟩ + ω^7 |1̄⟩` on
the code space. -/
theorem tri7_run_postselect {S : Finset (Fin 7)} (hS : S.card < 3)
    {l : List (Step (fun _ : Fin 7 => F2))} (hl : FaultsOn S l) {ψ : (Fin 7 → F2) → ℂ}
    (hψ : ψ ∈ tri7.toStabCode.codeSpace) :
    ∃ c : ℂ, ∀ φ ∈ tri7.toStabCode.codeSpace,
      star φ ⬝ᵥ (run (hxyN (Fin 7)) (l ++ [.check true]) *ᵥ ψ) =
        c * (star φ ⬝ᵥ magic tri7.toCSSCode) :=
  colorCode_run_postselect tri7.toCSSCode tri7.isSelfDual tri7_isDoublyEven
    (by rw [Fintype.card_fin]; decide) tri7_numLogical
    (StabCode.le_distance_iff.1 (by rw [← ColorComplex2D.toStabCode, tri7_distance]; rfl))
    hS hl.faultsIn hψ

/-- **Cultivating `T |+⟩` in the `[[17, 1, 5]]` color code**: with faults on at most four
qubits, a run ending with an `H_XY^{⊗ 17}` check of outcome `+1` leaves the encoded
`|0̄⟩ + ω^{17} |1̄⟩` on the code space. -/
theorem tri17_run_postselect {S : Finset (Fin 17)} (hS : S.card < 5)
    {l : List (Step (fun _ : Fin 17 => F2))} (hl : FaultsOn S l) {ψ : (Fin 17 → F2) → ℂ}
    (hψ : ψ ∈ tri17.toStabCode.codeSpace) :
    ∃ c : ℂ, ∀ φ ∈ tri17.toStabCode.codeSpace,
      star φ ⬝ᵥ (run (hxyN (Fin 17)) (l ++ [.check true]) *ᵥ ψ) =
        c * (star φ ⬝ᵥ magic tri17.toCSSCode) :=
  colorCode_run_postselect tri17.toCSSCode tri17.isSelfDual tri17_isDoublyEven
    (by rw [Fintype.card_fin]; decide) tri17_numLogical
    (StabCode.le_distance_iff.1 (by rw [← ColorComplex2D.toStabCode, tri17_distance]; rfl))
    hS hl.faultsIn hψ

end Cultivation
