/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.CSSGates
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# Transversal `π/8` gate on CSS codes from a pair of classical codes

Gottesman's book (*Surviving as a Quantum Computer in a Classical World*, Section 11.5.1,
eqs. (11.36)–(11.38)) gives a sufficient condition for the transversal `π/8` gate
`R_{π/8}^{⊗ n}` to be a valid gadget for a CSS code built from classical codes `C₁ ⊇ C₂⊥`:
every word of `C₂⊥` has weight `0 mod 8`, and `wt (u · v) = 0 mod 4` for all `u ∈ C₁`,
`v ∈ C₂⊥`. Then for `u ∈ C₁`,
`R_{π/8}^{⊗ n} |u + C₂⊥⟩ = e^{i(φ + π wt u/4)} |u + C₂⊥⟩` with `φ = -n π/8` (eq. (11.38)).
In the library `C₂⊥` is `C.C_X` and `C₁` is `C.C_Z.dual`.

## Main results

* `CSSCode.hammingNorm_add_mod_eight_iff`: for `wt v = 0 mod 8`, `wt (u + v) = wt u mod 8`
  iff `wt (u · v) = 0 mod 4` (the computation before eq. (11.38)).
* `CSSCode.transversalT_mulVec_cosetState_of_four_dvd`: eq. (11.38).
* `CSSCode.map_codeSpace_transversalT_of_four_dvd`: transversal `π/8` preserves the code space
  of every CSS code formed from such a pair.
* `CSSCode.encoderOne`, `CSSCode.transversalT_mul_encoderOne`: on one encoded qubit with logical
  representative `u`, the gadget is the logical `R_{wt u · π/8}` times the global phase
  `e^{i (wt u - n) π/8}`.
* `CSSCode.transversalT_mul_encoderOne_one`,
  `CSSCode.transversalT_mul_encoderOne_one_of_mod_sixteen_eq_fifteen`,
  `CSSCode.map_codeSpace_transversalT_of_dual_le_sup_one`: the all-ones logical representative,
  as for the 15-qubit code, where the gadget is the logical `R_{-π/8}` with no global phase.
* `ColorComplex3D.transversalT_mul_encoderOne_one`,
  `ColorComplex3D.map_codeSpace_transversalT_of_odd`: the 3D colour-code instances.
-/

open Matrix

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The eighth root of unity `e^{i k π/4}` depends only on `k mod 8`. -/
theorem exp_nat_mul_pi_div_four_I_mod (k : ℕ) :
    Complex.exp (((k % 8 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp ((k : ℂ) * (Real.pi / 4) * Complex.I) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hnat : (k : ℂ) = 8 * ((k / 8 : ℕ) : ℂ) + ((k % 8 : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod k 8).symm
  generalize k / 8 = q at hnat
  refine ⟨-(q : ℤ), ?_⟩
  rw [hnat]
  push_cast
  ring

omit [DecidableEq ι] in
/-- The weight computation before Gottesman's eq. (11.38): if `wt v = 0 mod 8`, then
`wt (u + v) = wt u mod 8` exactly when `wt (u · v) = 0 mod 4`, since
`wt (u + v) = wt u + wt v - 2 wt (u · v)`. -/
theorem hammingNorm_add_mod_eight_iff {u v : ι → F2} (hv : 8 ∣ hammingNorm v) :
    hammingNorm (u + v) % 8 = hammingNorm u % 8 ↔ 4 ∣ hammingNorm (fun i => u i * v i) := by
  have hsum := hammingNorm_add_add_two_mul u v
  obtain ⟨a, ha⟩ := hv
  constructor <;> intro h <;> omega

/-- **Transversal `π/8` on a coset state** (Gottesman, eq. (11.38)): if every word of `C_X`
has weight `0 mod 8` and `wt (u · v) = 0 mod 4` for every `v ∈ C_X`, then
`R_{π/8}^{⊗ n} |u + C_X⟩ = e^{i(φ + π wt u/4)} |u + C_X⟩` with `φ = -n π/8`. -/
theorem transversalT_mulVec_cosetState_of_four_dvd (C : CSSCode ι) (u : ι → F2)
    (h8 : ∀ v ∈ C.C_X, 8 ∣ hammingNorm v)
    (h4 : ∀ v ∈ C.C_X, 4 ∣ hammingNorm (fun i => u i * v i)) :
    Clifford.transversalT ι *ᵥ C.cosetState u =
      (Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp ((hammingNorm u : ℂ) * (Real.pi / 4) * Complex.I)) • C.cosetState u := by
  rw [C.transversalT_mulVec_cosetState u fun v hv =>
    (hammingNorm_add_mod_eight_iff (h8 v hv)).2 (h4 v hv), exp_nat_mul_pi_div_four_I_mod]

/-- **Transversal `π/8` is a valid gadget** (Gottesman, Section 11.5.1, after eq. (11.38)):
if every word of `C₂⊥ = C_X` has weight `0 mod 8` and `wt (u · v) = 0 mod 4` for all
`u ∈ C₁ = C_Z⊥` and `v ∈ C₂⊥`, then `R_{π/8}^{⊗ n}` preserves the code space. -/
theorem map_codeSpace_transversalT_of_four_dvd (C : CSSCode ι)
    (h8 : ∀ v ∈ C.C_X, 8 ∣ hammingNorm v)
    (h4 : ∀ u ∈ C.C_Z.dual, ∀ v ∈ C.C_X, 4 ∣ hammingNorm (fun i => u i * v i)) :
    C.toStabCode.codeSpace.map (Clifford.transversalT ι).mulVecLin = C.toStabCode.codeSpace :=
  C.map_codeSpace_transversalT fun u hu v hv =>
    (hammingNorm_add_mod_eight_iff (h8 v hv)).2 (h4 u hu v hv)

/-- The encoder of one logical qubit with logical representative `u`: its column `a` is the
normalized coset state `|C_X|^{-1/2} |a u + C_X⟩`. It is an isometry when `u ∉ C_X`
(`conjTranspose_encoderOne_mul_encoderOne`) with range in the code space when `u ∈ C_Z⊥`
(`encoderOne_mulVec_mem_codeSpace`). -/
noncomputable def encoderOne (C : CSSCode ι) (u : ι → F2) : Matrix (ι → F2) F2 ℂ :=
  Matrix.of fun y a => ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ * C.cosetState (a • u) y

/-- Columns of a product with `encoderOne`. -/
private theorem mul_encoderOne_apply {κ : Type*} (C : CSSCode ι) (u : ι → F2)
    (M : Matrix κ (ι → F2) ℂ) (y : κ) (a : F2) :
    (M * C.encoderOne u) y a =
      ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ * (M *ᵥ C.cosetState (a • u)) y := by
  simp only [Matrix.mul_apply, encoderOne, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The columns of `encoderOne` are orthonormal when `u ∉ C_X`. -/
theorem conjTranspose_encoderOne_mul_encoderOne (C : CSSCode ι) {u : ι → F2} (hu : u ∉ C.C_X) :
    (C.encoderOne u)ᴴ * C.encoderOne u = 1 := by
  ext a b
  have hsum : ((C.encoderOne u)ᴴ * C.encoderOne u) a b =
      ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹ *
        (star (C.cosetState (a • u)) ⬝ᵥ C.cosetState (b • u)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, encoderOne, Matrix.of_apply,
      dotProduct, Pi.star_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum, Matrix.one_apply]
  split_ifs with hab
  · subst hab
    rw [star_cosetState_dotProduct_self, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  · have hne : a • u - b • u ∉ C.C_X := by
      rw [← sub_smul]
      rcases F2.eq_zero_or_eq_one (a - b) with h | h
      · exact absurd (sub_eq_zero.1 h) hab
      · rwa [h, one_smul]
    rw [star_cosetState_dotProduct_eq_zero hne, mul_zero]

/-- The range of `encoderOne` lies in the code space when `u ∈ C_Z⊥`. -/
theorem encoderOne_mulVec_mem_codeSpace (C : CSSCode ι) {u : ι → F2} (hu : u ∈ C.C_Z.dual)
    (w : F2 → ℂ) : C.encoderOne u *ᵥ w ∈ C.toStabCode.codeSpace := by
  have hcol : C.encoderOne u *ᵥ w = ∑ a : F2,
      (w a * ((Real.sqrt (Nat.card C.C_X) : ℝ) : ℂ)⁻¹) • C.cosetState (a • u) := by
    funext y
    simp only [Matrix.mulVec, dotProduct, encoderOne, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcol]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (cosetState_mem_codeSpace (C.C_Z.dual.smul_mem a hu))

/-- **The logical gate of transversal `π/8` on one encoded qubit** (Gottesman, Section 11.5.1,
after eq. (11.38): "the resulting logical gate is a diagonal gate", with phase
`e^{i(φ + π wt u/4)}` on the logical basis state of `u`): under the hypotheses of eq. (11.38),
`R_{π/8}^{⊗ n} E = e^{i (wt u - n) π/8} E R_{wt u · π/8}` for the encoder `E` of
`encoderOne`, where `R_θ = diag (e^{-iθ}, e^{iθ})`. -/
theorem transversalT_mul_encoderOne (C : CSSCode ι) (u : ι → F2)
    (h8 : ∀ v ∈ C.C_X, 8 ∣ hammingNorm v)
    (h4 : ∀ v ∈ C.C_X, 4 ∣ hammingNorm (fun i => u i * v i)) :
    Clifford.transversalT ι * C.encoderOne u =
      Complex.exp (((hammingNorm u : ℂ) - Fintype.card ι) * (Real.pi / 8) * Complex.I) •
        (C.encoderOne u * Qubit.rot ((hammingNorm u : ℝ) * (Real.pi / 8))) := by
  ext y a
  rw [mul_encoderOne_apply, Matrix.smul_apply, Qubit.rot, Matrix.mul_diagonal, encoderOne,
    Matrix.of_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · have h0 := C.transversalT_mulVec_cosetState_of_four_dvd 0 h8 fun v _ => by
      rw [show (fun i => (0 : ι → F2) i * v i) = 0 from funext fun i => zero_mul _,
        hammingNorm_zero]
      exact dvd_zero 4
    rw [zero_smul, h0, Pi.smul_apply, smul_eq_mul, hammingNorm_zero]
    have hp : Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp (((0 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I) =
        Complex.exp (((hammingNorm u : ℂ) - Fintype.card ι) * (Real.pi / 8) * Complex.I) *
          Complex.exp ((-1 : ℂ) ^ ((0 : F2).val + 1) *
            ((((hammingNorm u : ℝ) * (Real.pi / 8) : ℝ)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [show (0 : F2).val = 0 from rfl]
      push_cast
      ring
    rw [hp]
    ring
  · rw [one_smul, C.transversalT_mulVec_cosetState_of_four_dvd u h8 h4, Pi.smul_apply,
      smul_eq_mul]
    have hp : Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp ((hammingNorm u : ℂ) * (Real.pi / 4) * Complex.I) =
        Complex.exp (((hammingNorm u : ℂ) - Fintype.card ι) * (Real.pi / 8) * Complex.I) *
          Complex.exp ((-1 : ℂ) ^ ((1 : F2).val + 1) *
            ((((hammingNorm u : ℝ) * (Real.pi / 8) : ℝ)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [show (1 : F2).val = 1 from rfl]
      push_cast
      ring
    rw [hp]
    ring

omit [DecidableEq ι] in
/-- For codes whose words all have weight `0 mod 8`, any two words `x, y` of `C_X` satisfy
`wt (x · y) = 0 mod 4`, from `wt (x + y) = wt x + wt y - 2 wt (x · y)`. -/
private theorem four_dvd_hammingNorm_mul_of_mem (C : CSSCode ι)
    (h8 : ∀ v ∈ C.C_X, 8 ∣ hammingNorm v) {x y : ι → F2} (hx : x ∈ C.C_X) (hy : y ∈ C.C_X) :
    4 ∣ hammingNorm (fun i => x i * y i) := by
  have hsum := hammingNorm_add_add_two_mul x y
  obtain ⟨a, ha⟩ := h8 x hx
  obtain ⟨b, hb⟩ := h8 y hy
  obtain ⟨c, hc⟩ := h8 (x + y) (C.C_X.add_mem hx hy)
  omega

/-- **The all-ones logical representative** (Gottesman, Section 11.5.1, the 15-qubit example):
if `C_Z⊥ ⊆ C_X + span {1}` and every word of `C_X` has weight `0 mod 8`, the hypothesis
`wt (u · v) = 0 mod 4` of eq. (11.38) holds for all `u ∈ C_Z⊥`, so transversal `π/8`
preserves the code space. -/
theorem map_codeSpace_transversalT_of_dual_le_sup_one (C : CSSCode ι)
    (h8 : ∀ v ∈ C.C_X, 8 ∣ hammingNorm v)
    (hdual : C.C_Z.dual ≤ C.C_X ⊔ Submodule.span F2 {(1 : ι → F2)}) :
    C.toStabCode.codeSpace.map (Clifford.transversalT ι).mulVecLin = C.toStabCode.codeSpace := by
  refine C.map_codeSpace_transversalT_of_four_dvd h8 fun u hu v hv => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hdual hu)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simpa using C.four_dvd_hammingNorm_mul_of_mem h8 hy hv
  · have hsum := hammingNorm_add_add_two_mul (fun i => y i * v i) v
    have h1 : (fun i => y i * v i) + v = fun i => (y + (1 : F2) • 1) i * v i := by
      funext i
      simp only [Pi.add_apply, one_smul, Pi.one_apply]
      ring
    have h2 : (fun i => y i * v i * v i) = fun i => y i * v i := by
      funext i
      rcases F2.eq_zero_or_eq_one (v i) with h | h <;> simp [h]
    rw [h1, h2] at hsum
    have hyv := C.four_dvd_hammingNorm_mul_of_mem h8 hy hv
    obtain ⟨b, hb⟩ := h8 v hv
    omega

/-- **The all-ones logical representative, logical gate** (Gottesman, Section 11.5.1): if every
word of `C_X` has weight `0 mod 8`, then `R_{π/8}^{⊗ n} E = E R_{n π/8}` for the encoder `E`
with logical representative `1`, with no global phase. -/
theorem transversalT_mul_encoderOne_one (C : CSSCode ι) (h8 : ∀ v ∈ C.C_X, 8 ∣ hammingNorm v) :
    Clifford.transversalT ι * C.encoderOne 1 =
      C.encoderOne 1 * Qubit.rot ((Fintype.card ι : ℝ) * (Real.pi / 8)) := by
  have hone : hammingNorm (1 : ι → F2) = Fintype.card ι := by
    rw [hammingNorm]
    simp
  have h := C.transversalT_mul_encoderOne 1 h8 fun v hv => by
    simpa using dvd_trans (by norm_num : (4 : ℕ) ∣ 8) (h8 v hv)
  rwa [hone, sub_self, zero_mul, zero_mul, Complex.exp_zero, one_smul] at h

/-- **Logical `R_{-π/8}`** (Gottesman, Section 11.5.1, the 15-qubit example: "the transversal
`π/8` gate applied to `|a⟩` gives a phase `e^{iπ(1/8 - a/4)}`, which is the logical `-π/8` gate"):
if every word of `C_X` has weight `0 mod 8` and `n = 15 mod 16`, then
`R_{π/8}^{⊗ n} E = E R_{-π/8}` for the encoder `E` with logical representative `1`. -/
theorem transversalT_mul_encoderOne_one_of_mod_sixteen_eq_fifteen (C : CSSCode ι)
    (h8 : ∀ v ∈ C.C_X, 8 ∣ hammingNorm v) (hn : Fintype.card ι % 16 = 15) :
    Clifford.transversalT ι * C.encoderOne 1 =
      C.encoderOne 1 * Qubit.rot (-(Real.pi / 8)) := by
  have hrot : Qubit.rot ((Fintype.card ι : ℝ) * (Real.pi / 8)) = Qubit.rot (-(Real.pi / 8)) := by
    unfold Qubit.rot
    apply congrArg Matrix.diagonal
    funext a
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hnat : (Fintype.card ι : ℂ) = 16 * ((Fintype.card ι / 16 : ℕ) : ℂ) + 15 := by
      have := Nat.div_add_mod (Fintype.card ι) 16
      rw [hn] at this
      exact_mod_cast this.symm
    generalize Fintype.card ι / 16 = q at hnat
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · refine ⟨-(q : ℤ) - 1, ?_⟩
      simp only [show (0 : F2).val = 0 from rfl]
      push_cast
      rw [hnat]
      ring
    · refine ⟨(q : ℤ) + 1, ?_⟩
      simp only [show (1 : F2).val = 1 from rfl]
      push_cast
      rw [hnat]
      ring
  rw [C.transversalT_mul_encoderOne_one h8, hrot]

end CSSCode

namespace ColorComplex3D

variable {V C F : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype F]
  [DecidableEq F]

/-- **Transversal `π/8` on a 3D colour code** (Gottesman, Section 11.5.1, with the colour-code
divisibility `K.eight_dvd_hammingNorm_C_X`): `R_{π/8}^{⊗ |V|} E = E R_{|V| π/8}` for the encoder
`E` with logical representative `1`. -/
theorem transversalT_mul_encoderOne_one (K : ColorComplex3D V C F) :
    Clifford.transversalT V * K.toCSSCode.encoderOne 1 =
      K.toCSSCode.encoderOne 1 * Qubit.rot ((Fintype.card V : ℝ) * (Real.pi / 8)) :=
  K.toCSSCode.transversalT_mul_encoderOne_one fun _ hv => K.eight_dvd_hammingNorm_C_X hv

/-- **Transversal `π/8` preserves the code space of a `k = 1` 3D colour code** (Gottesman,
Section 11.5.1): when every face has even size and the number of qubits is odd,
`C_Z⊥ = C_X + span {1}`, so the hypotheses of eq. (11.38) hold. -/
theorem map_codeSpace_transversalT_of_odd (K : ColorComplex3D V C F)
    (hface : ∀ f, 2 ∣ (K.face f).card) (hodd : Odd (Fintype.card V))
    (hk : K.toStabCode.numLogical = 1) :
    K.toStabCode.codeSpace.map (Clifford.transversalT V).mulVecLin = K.toStabCode.codeSpace :=
  K.toCSSCode.map_codeSpace_transversalT_of_dual_le_sup_one
    (fun _ hv => K.eight_dvd_hammingNorm_C_X hv) (K.C_Z_dual_eq_sup_one hface hodd hk).le

end ColorComplex3D
