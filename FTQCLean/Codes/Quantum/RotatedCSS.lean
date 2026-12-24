/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ReedMuller
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import FTQCLean.Pauli.Matrix.Qubit
import FTQCLean.Stabilizer.Hilbert.CodeSpace
import QICLean.Algebra.Kronecker.PiKronecker
import FTQCLean.Codes.Quantum.MagicTwirl
import FTQCLean.Quantum.Channel.Twirling

/-!
# Rotated CSS codes and Lemma CSS=CSS

Bravyi–Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*,
quant-ph/0403025, §6. For one-qubit operators `A, B` and binary codes `L_A, L_B`, the code
`CSS(A, L_A; B, L_B)` is the decomposition of `(ℂ²)^{⊗n}` into the joint eigenspaces `H(μ, η)` of
`A(u) = ⊗ A^{u_i}` (`u ∈ L_A`) and `B(v)` (`v ∈ L_B`).

* `RotatedCSS.inSyndrome_conj_iff`, `inSyndrome_iff_of_conj`: a bitwise rotation `V^{⊗n}` maps the
  syndrome spaces of `CSS(A, L_A; B, L_B)` onto those of `CSS(V A V†, L_A; V B V†, L_B)`.
* `RotatedCSS.inSyndrome_shift_iff`: for an involution `A` anticommuting with `B`, `A(μ)` moves
  `H(μ, η)` onto `H(0, η)`.
* `RotatedCSS.inSyndrome_zero_iff_mem_codeSpace`: for Pauli `σ^z, σ^x` the code subspace is the
  code space of the stabilizer code.
* `RotatedCSS.qrm15_inSyndrome_zero_iff`, `qrm15_inSyndrome_iff`: Lemma CSS=CSS for the 15-qubit
  code `QRM15` with `A = [[0, ω^7], [ω, 0]]` and any `ω` with `ω^8 = 1` (the paper's `A` is
  `ω = e^{iπ/4}`, `omega8`).

Syndromes `μ ∈ L_A^*` are written as dot products with vectors `μ ∈ F_2^n`; every functional on
`L_A` arises this way, so nothing is lost.
-/

open Matrix MagicTwirl

namespace RotatedCSS

private theorem sigmaX_apply (a b : F2) : sigmaX a b = if a = b + 1 then 1 else 0 := by
  simp [sigmaX, xzMat_apply]

private theorem sigmaZ_apply (a b : F2) : sigmaZ a b = if a = b then (-1) ^ b.val else 0 := by
  simp [sigmaZ, xzMat_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `A(u) = ⊗_i A^{u_i}` for a one-qubit operator `A` and `u ∈ F_2^n` (Bravyi–Kitaev,
quant-ph/0403025, §6). -/
noncomputable def rotOp (A : Matrix F2 F2 ℂ) (u : ι → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron fun i => if u i = 0 then 1 else A

/-- `ψ` lies in the syndrome space `H(μ, η)` of `CSS(A, L_A; B, L_B)`: `A(u) ψ = (-1)^{μ(u)} ψ` for
`u ∈ L_A` and `B(v) ψ = (-1)^{η(v)} ψ` for `v ∈ L_B` (Bravyi–Kitaev, quant-ph/0403025, §6,
definition of `CSS(A, L_A; B, L_B)`). The functionals `μ, η` are written as dot products with
vectors. -/
def InSyndrome (A : Matrix F2 F2 ℂ) (LA : Submodule F2 (ι → F2)) (μ : ι → F2)
    (B : Matrix F2 F2 ℂ) (LB : Submodule F2 (ι → F2)) (η : ι → F2)
    (ψ : (ι → F2) → ℂ) : Prop :=
  (∀ u ∈ LA, rotOp A u *ᵥ ψ = ((-1 : ℂ) ^ (μ ⬝ᵥ u).val) • ψ) ∧
    ∀ v ∈ LB, rotOp B v *ᵥ ψ = ((-1 : ℂ) ^ (η ⬝ᵥ v).val) • ψ

omit [DecidableEq ι] in
/-- `A(0) = I` (Bravyi–Kitaev, quant-ph/0403025, §6, definition of `A(u)`). -/
theorem rotOp_zero (A : Matrix F2 F2 ℂ) : rotOp A (0 : ι → F2) = 1 := by
  simp [rotOp]

/-- For an involution `A`, `A(u) A(w) = A(u + w)` (Bravyi–Kitaev, quant-ph/0403025, §6). -/
theorem rotOp_mul {A : Matrix F2 F2 ℂ} (hA : A * A = 1) (u w : ι → F2) :
    rotOp A u * rotOp A w = rotOp A (u + w) := by
  rw [rotOp, rotOp, rotOp, piKron_mul]
  congr 1; funext i
  rcases F2.eq_zero_or_eq_one (u i) with hu | hu <;>
    rcases F2.eq_zero_or_eq_one (w i) with hw | hw <;>
    simp [hu, hw, hA, show (1 : F2) + 1 = 0 from rfl]

omit [Fintype ι] [DecidableEq ι] in
/-- A product of binary signs is the sign of the sum of the exponents. -/
theorem prod_neg_one_pow_val (s : Finset ι) (f : ι → F2) :
    ∏ i ∈ s, (-1 : ℂ) ^ (f i).val = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      F2.neg_one_pow_val_add]

/-- For anticommuting `A, B`, `A(u) B(v) = (-1)^{(u,v)} B(v) A(u)` (Bravyi–Kitaev, quant-ph/0403025,
§6, the commutation relation after the definition of `CSS(A, L_A; B, L_B)`). -/
theorem rotOp_mul_rotOp_of_anticomm {A B : Matrix F2 F2 ℂ} (hAB : A * B = -(B * A))
    (u v : ι → F2) :
    rotOp A u * rotOp B v = ((-1 : ℂ) ^ (u ⬝ᵥ v).val) • (rotOp B v * rotOp A u) := by
  rw [rotOp, rotOp, piKron_mul, piKron_mul, dotProduct, ← prod_neg_one_pow_val,
    ← HermitianErrorBasis.piKron_smul']
  congr 1; funext i
  rcases F2.eq_zero_or_eq_one (u i) with hu | hu <;>
    rcases F2.eq_zero_or_eq_one (v i) with hw | hw <;>
    simp [hu, hw, hAB, show (1 : F2).val = 1 from rfl]

/-- Bitwise rotation: `V^{⊗n} A(u) V^{†⊗n} = (V A V†)(u)` (Bravyi–Kitaev, quant-ph/0403025, §6). -/
theorem rotOp_conj {V : Matrix F2 F2 ℂ} (hV : V * Vᴴ = 1) (A : Matrix F2 F2 ℂ) (u : ι → F2) :
    piKron (fun _ : ι => V) * rotOp A u * (piKron fun _ : ι => V)ᴴ =
      rotOp (V * A * Vᴴ) u := by
  rw [rotOp, rotOp, piKron_conjTranspose, piKron_mul, piKron_mul]
  congr 1; funext i
  split_ifs <;> simp [hV]


/-- A vector is an eigenvector of `W R W†` for a unitary `W` iff `W† ψ` is one of `R`, with the same
eigenvalue (used for the bitwise rotation of Bravyi–Kitaev, quant-ph/0403025, §6). -/
theorem conj_mulVec_eq_smul_iff {n : Type*} [Fintype n] [DecidableEq n]
    {W R : Matrix n n ℂ} (h₁ : Wᴴ * W = 1) (h₂ : W * Wᴴ = 1) (c : ℂ) (ψ : n → ℂ) :
    (W * R * Wᴴ) *ᵥ ψ = c • ψ ↔ R *ᵥ (Wᴴ *ᵥ ψ) = c • (Wᴴ *ᵥ ψ) := by
  constructor
  · intro h
    calc R *ᵥ (Wᴴ *ᵥ ψ) = Wᴴ *ᵥ ((W * R * Wᴴ) *ᵥ ψ) := by
          simp only [mulVec_mulVec, ← Matrix.mul_assoc, h₁, Matrix.one_mul]
      _ = c • (Wᴴ *ᵥ ψ) := by rw [h, mulVec_smul]
  · intro h
    rw [← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_smul, mulVec_mulVec, h₂, one_mulVec]

/-- `V^{†⊗n} V^{⊗n} = I` for a unitary `V` (Bravyi–Kitaev, quant-ph/0403025, §6). -/
theorem piKron_conjTranspose_mul {V : Matrix F2 F2 ℂ} (hV : Vᴴ * V = 1) :
    (piKron fun _ : ι => V)ᴴ * piKron (fun _ : ι => V) = 1 := by
  rw [piKron_conjTranspose, piKron_mul]; simp [hV]

/-- `V^{⊗n} V^{†⊗n} = I` for a unitary `V` (Bravyi–Kitaev, quant-ph/0403025, §6). -/
theorem piKron_mul_conjTranspose {V : Matrix F2 F2 ℂ} (hV : V * Vᴴ = 1) :
    piKron (fun _ : ι => V) * (piKron fun _ : ι => V)ᴴ = 1 := by
  rw [piKron_conjTranspose, piKron_mul]; simp [hV]

/-- The syndrome spaces of `CSS(V A V†, L_A; V B V†, L_B)` are the images under `V^{⊗n}` of those of
`CSS(A, L_A; B, L_B)` (Bravyi–Kitaev, quant-ph/0403025, §6, "an arbitrary CSS code can be mapped to
a standard one by a suitable bitwise rotation"). -/
theorem inSyndrome_conj_iff {V : Matrix F2 F2 ℂ} (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1)
    (A B : Matrix F2 F2 ℂ) (LA LB : Submodule F2 (ι → F2)) (μ η : ι → F2)
    (ψ : (ι → F2) → ℂ) :
    InSyndrome (V * A * Vᴴ) LA μ (V * B * Vᴴ) LB η ψ ↔
      InSyndrome A LA μ B LB η ((piKron fun _ : ι => V)ᴴ *ᵥ ψ) := by
  simp only [InSyndrome, ← rotOp_conj hV,
    conj_mulVec_eq_smul_iff (piKron_conjTranspose_mul hV') (piKron_mul_conjTranspose hV)]

/-- If `V σ^x V† = A` and `V σ^z V† = B`, the syndrome spaces of `CSS(A, L_A; B, L_B)` are the
images under `V^{⊗n}` of those of the standard code `CSS(σ^x, L_A; σ^z, L_B)` (Bravyi–Kitaev,
quant-ph/0403025, §6). -/
theorem inSyndrome_iff_of_conj {V A B : Matrix F2 F2 ℂ} (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1)
    (hA : V * sigmaX * Vᴴ = A) (hB : V * sigmaZ * Vᴴ = B)
    (LA LB : Submodule F2 (ι → F2)) (μ η : ι → F2) (ψ : (ι → F2) → ℂ) :
    InSyndrome A LA μ B LB η ψ ↔
      InSyndrome sigmaX LA μ sigmaZ LB η ((piKron fun _ : ι => V)ᴴ *ᵥ ψ) := by
  rw [← hA, ← hB, inSyndrome_conj_iff hV hV']

/-- Shifting the first syndrome: for an involution `A` anticommuting with `B`, `ψ` has syndrome `(μ,
η)` for `CSS(B, L_B; A, L_A)` iff `A(μ) ψ` has syndrome `(0, η)` (Bravyi–Kitaev, quant-ph/0403025,
§6, proof of Lemma CSS=CSS, eq. `rotated_code` with `w = μ`). -/
theorem inSyndrome_shift_iff {A B : Matrix F2 F2 ℂ} (hA : A * A = 1)
    (hAB : A * B = -(B * A)) (LB LA : Submodule F2 (ι → F2)) (μ η : ι → F2)
    (ψ : (ι → F2) → ℂ) :
    InSyndrome B LB μ A LA η ψ ↔ InSyndrome B LB 0 A LA η (rotOp A μ *ᵥ ψ) := by
  have hinv (φ : (ι → F2) → ℂ) : rotOp A μ *ᵥ (rotOp A μ *ᵥ φ) = φ := by
    rw [mulVec_mulVec, rotOp_mul hA, show μ + μ = 0 by ext i; exact CharTwo.add_self_eq_zero _,
      rotOp_zero, one_mulVec]
  have hBA (v : ι → F2) (φ : (ι → F2) → ℂ) : rotOp B v *ᵥ (rotOp A μ *ᵥ φ) =
      ((-1 : ℂ) ^ (μ ⬝ᵥ v).val) • (rotOp A μ *ᵥ (rotOp B v *ᵥ φ)) := by
    rw [mulVec_mulVec, mulVec_mulVec, rotOp_mul_rotOp_of_anticomm
      (by rw [hAB, neg_neg] : B * A = -(A * B)), smul_mulVec, dotProduct_comm]
  have hAA (u : ι → F2) (φ : (ι → F2) → ℂ) :
      rotOp A u *ᵥ (rotOp A μ *ᵥ φ) = rotOp A μ *ᵥ (rotOp A u *ᵥ φ) := by
    rw [mulVec_mulVec, mulVec_mulVec, rotOp_mul hA, rotOp_mul hA, add_comm]
  simp only [InSyndrome, zero_dotProduct, ZMod.val_zero, pow_zero, one_smul]
  constructor
  · rintro ⟨hB, hA'⟩
    refine ⟨fun v hv => ?_, fun u hu => ?_⟩
    · rw [hBA, hB v hv, mulVec_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    · rw [hAA, hA' u hu, mulVec_smul]
  · rintro ⟨hB, hA'⟩
    refine ⟨fun v hv => ?_, fun u hu => ?_⟩
    · conv_lhs => rw [← hinv ψ, hBA, hB v hv, hinv]
    · conv_lhs => rw [← hinv ψ, hAA, hA' u hu, mulVec_smul, hinv]

/-- `σ^x(u)` is the Pauli operator `X(u)` (Bravyi–Kitaev, quant-ph/0403025, §6, standard CSS codes).
-/
theorem rotOp_sigmaX (u : ι → F2) : rotOp sigmaX u = Pauli.toMatrix (Pauli.ofX u) := by
  ext t s
  rw [rotOp, piKron_apply, Pauli.toMatrix_apply]
  simp only [GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, zero_dotProduct]
  by_cases h : t = s + u
  · subst h
    simp only [↓reduceIte, show (0 : ZMod 4).val = 0 from rfl,
      show (0 : F2).val = 0 from rfl, pow_zero, mul_one]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hu
    · simp [Matrix.one_apply, hu]
    · simp [sigmaX_apply, (F2.eq_zero_or_eq_one _).resolve_left hu]
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ s i + u i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs with hu
    · rw [hu, add_zero] at hi; simp [hi]
    · rw [(F2.eq_zero_or_eq_one _).resolve_left hu] at hi; simp [sigmaX_apply, hi]


/-- `σ^z(v)` is the Pauli operator `Z(v)` (Bravyi–Kitaev, quant-ph/0403025, §6, standard CSS codes).
-/
theorem rotOp_sigmaZ (v : ι → F2) : rotOp sigmaZ v = Pauli.toMatrix (Pauli.ofZ v) := by
  ext t s
  rw [rotOp, piKron_apply, Pauli.toMatrix_apply]
  simp only [GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, add_zero,
    show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul]
  by_cases h : t = s
  · subst h
    simp only [↓reduceIte, dotProduct, ← prod_neg_one_pow_val]
    refine Finset.prod_congr rfl fun i _ => ?_
    rcases F2.eq_zero_or_eq_one (v i) with hv | hv <;> simp [hv, sigmaZ_apply]
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ s i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    split_ifs <;> simp [sigmaZ_apply, hi]

/-- `σ^z(v)` acts diagonally by the sign `(-1)^{(v, y)}` (Bravyi–Kitaev, quant-ph/0403025, §6). -/
theorem rotOp_sigmaZ_mulVec_apply (v : ι → F2) (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (rotOp sigmaZ v *ᵥ ψ) y = (-1 : ℂ) ^ (v ⬝ᵥ y).val * ψ y := by
  simp only [rotOp_sigmaZ, mulVec, dotProduct, Pauli.toMatrix_apply, GenPauli.ofZ_x,
    GenPauli.ofZ_z, GenPauli.ofZ_phase, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul]

/-- The code subspace `H(0, 0)` of `CSS(σ^z, C_Z; σ^x, C_X)` is the code space of the stabilizer
code of the CSS code `C` (Bravyi–Kitaev, quant-ph/0403025, §6, "in the case where `A` and `B` are
Pauli operators, we get a standard CSS code"). -/
theorem inSyndrome_zero_iff_mem_codeSpace (C : CSSCode ι) (ψ : (ι → F2) → ℂ) :
    InSyndrome sigmaZ C.C_Z 0 sigmaX C.C_X 0 ψ ↔ ψ ∈ C.toStabCode.codeSpace := by
  simp only [InSyndrome, zero_dotProduct, ZMod.val_zero, pow_zero, one_smul, rotOp_sigmaZ,
    rotOp_sigmaX, StabCode.mem_codeSpace, CSSCode.mem_toStabCode]
  constructor
  · rintro ⟨hZ, hX⟩ P ⟨hPx, hPz, hPp⟩
    rw [GenPauli.eq_scalar_mul_ofX_mul_ofZ P, hPp, GenPauli.scalar_zero, one_mul, map_mul,
      ← mulVec_mulVec, hZ _ hPz, hX _ hPx]
  · intro h
    exact ⟨fun v hv => h _ ⟨by simp, by simpa using hv, by simp⟩,
      fun u hu => h _ ⟨by simpa using hu, by simp, by simp⟩⟩

/-- A vector with trivial `σ^z`-syndrome for `L` is supported on `L^⊥` (Bravyi–Kitaev,
quant-ph/0403025, §6, proof of Lemma CSS=CSS). -/
theorem mem_dual_of_rotOp_sigmaZ {L : Submodule F2 (ι → F2)} {ψ : (ι → F2) → ℂ}
    (h : ∀ v ∈ L, rotOp sigmaZ v *ᵥ ψ = ψ) {y : ι → F2} (hy : ψ y ≠ 0) :
    y ∈ LinearCode.dual L := by
  refine LinearCode.mem_dual.2 fun v hv => ?_
  have := congrFun (h v hv) y
  rw [rotOp_sigmaZ_mulVec_apply] at this
  rcases F2.eq_zero_or_eq_one (v ⬝ᵥ y) with h0 | h1
  · exact h0
  · rw [h1, show (1 : F2).val = 1 from rfl, pow_one, neg_one_mul, neg_eq_iff_add_eq_zero,
      ← two_mul, mul_eq_zero] at this
    exact absurd (this.resolve_left two_ne_zero) hy


/-- A sum over `F_2` has two terms. -/
theorem sum_F2 (f : F2 → ℂ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

/-- The one-qubit operator `A = σ^x diag(ω, ω^7)`, that is `[[0, ω^7], [ω, 0]]`; for `ω = e^{iπ/4}`
it is the operator `A = (σ^x + σ^y)/√2` of Bravyi–Kitaev, quant-ph/0403025, §6. -/
noncomputable def aMat (ω : ℂ) : Matrix F2 F2 ℂ :=
  sigmaX * diagonal fun b => if b = 0 then ω else ω ^ 7

/-- The diagonal phase `D_u(y) = ∏_{u_i = 1} (y_i = 0 ? ω : ω^7)`, with `A(u) = X(u) D_u`
(Bravyi–Kitaev, quant-ph/0403025, §6, proof of Lemma CSS=CSS). -/
noncomputable def aPhase (ω : ℂ) (u y : ι → F2) : ℂ :=
  ∏ i, if u i = 0 then 1 else if y i = 0 then ω else ω ^ 7

/-- `A(u) = X(u) D_u`, where `D_u` is the diagonal phase `aPhase ω u` (Bravyi–Kitaev,
quant-ph/0403025, §6, proof of Lemma CSS=CSS). -/
theorem rotOp_aMat (ω : ℂ) (u : ι → F2) :
    rotOp (aMat ω) u = rotOp sigmaX u * diagonal (aPhase ω u) := by
  have : diagonal (aPhase ω u) = piKron fun i =>
      diagonal fun b => if u i = 0 then 1 else if b = 0 then ω else ω ^ 7 := by
    ext y z
    simp only [piKron_apply, diagonal_apply, aPhase, Finset.prod_ite_zero, Finset.mem_univ,
      true_imp_iff, funext_iff]
  rw [this, rotOp, rotOp, piKron_mul]
  congr 1; funext i
  split_ifs <;> simp [aMat, diagonal_one]

/-- `A^2 = I` when `ω^8 = 1` (Bravyi–Kitaev, quant-ph/0403025, §6, "one can easily check that `A^2 =
I`"). -/
theorem aMat_mul_self {ω : ℂ} (hω : ω ^ 8 = 1) : aMat ω * aMat ω = 1 := by
  ext a b
  have h2 : (1 : F2) + 1 = 0 := rfl
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [aMat, sigmaX_apply, Matrix.mul_apply, sum_F2, h2, ← pow_succ, ← pow_succ', hω]

/-- `A σ^z = -σ^z A` (Bravyi–Kitaev, quant-ph/0403025, §6, "one can easily check that ... `A σ^z =
-σ^z A`"). -/
theorem aMat_mul_sigmaZ (ω : ℂ) : aMat ω * sigmaZ = -(sigmaZ * aMat ω) := by
  ext a b
  have h2 : (1 : F2) + 1 = 0 := rfl
  have h1 : (1 : F2).val = 1 := rfl
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [aMat, sigmaX_apply, sigmaZ_apply, Matrix.mul_apply, sum_F2, h2, h1]


/-- The entries of `A`: `A = [[0, ω^7], [ω, 0]]` (Bravyi–Kitaev, quant-ph/0403025, §6, definition of
`A`). -/
theorem aMat_apply (ω : ℂ) :
    aMat ω 0 0 = 0 ∧ aMat ω 0 1 = ω ^ 7 ∧ aMat ω 1 0 = ω ∧ aMat ω 1 1 = 0 := by
  have h2 : (1 : F2) + 1 = 0 := rfl
  simp [aMat, sigmaX_apply, Matrix.mul_apply, sum_F2, h2]

/-- `ω₈ = e^{iπ/4}` (Bravyi–Kitaev, quant-ph/0403025, §6, definition of `A`). -/
noncomputable def omega8 : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

/-- `(e^{iπ/4})^8 = 1` (Bravyi–Kitaev, quant-ph/0403025, §6, definition of `A`). -/
theorem omega8_pow_eight : omega8 ^ 8 = 1 := by
  rw [omega8, ← Complex.exp_natCast_mul, show ((8 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) =
    2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]

/-- `(e^{iπ/4})^7 = e^{-iπ/4}`, so `aMat omega8` is the matrix `A` of Bravyi–Kitaev,
quant-ph/0403025, §6. -/
theorem omega8_pow_seven : omega8 ^ 7 = Complex.exp (-(Real.pi / 4 * Complex.I)) := by
  rw [Complex.exp_neg, ← omega8]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, omega8_pow_eight])

omit [DecidableEq ι] in
/-- The Hamming weight as a sum of indicators. -/
theorem hammingNorm_eq_sum (x : ι → F2) :
    hammingNorm x = ∑ i, if x i = 0 then 0 else 1 := by
  rw [hammingNorm, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp_all

/-- The exponent of `ω` in one factor of `aPhase` (Bravyi–Kitaev, quant-ph/0403025, §6, proof of
Lemma CSS=CSS). -/
def aExp (a b : F2) : ℕ := if a = 0 then 0 else if b = 0 then 1 else 7

omit [DecidableEq ι] in
/-- `D_u(y) = ω^{∑_i e(u_i, y_i)}` (Bravyi–Kitaev, quant-ph/0403025, §6, proof of Lemma CSS=CSS). -/
theorem aPhase_eq_pow (ω : ℂ) (u y : ι → F2) :
    aPhase ω u y = ω ^ ∑ i, aExp (u i) (y i) := by
  rw [aPhase, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ => by unfold aExp; split_ifs <;> simp

omit [DecidableEq ι] in
/-- The exponent of `D_u(y)` is `|u| + 6 |u · y|` (Bravyi–Kitaev, quant-ph/0403025, §6, proof of
Lemma CSS=CSS). -/
theorem sum_aExp (u y : ι → F2) :
    ∑ i, aExp (u i) (y i) = hammingNorm u + 6 * hammingNorm (fun i => u i * y i) := by
  rw [hammingNorm_eq_sum, hammingNorm_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (u i) with h | h <;>
    rcases F2.eq_zero_or_eq_one (y i) with h' | h' <;>
    simp [aExp, h, h']

omit [DecidableEq ι] in
/-- The exponent of `D_u(1 + x)` satisfies `e + 6 |u · x| = 7 |u|` (Bravyi–Kitaev, quant-ph/0403025,
§6, proof of Lemma CSS=CSS, the case `y ∈ 1 + L_1`). -/
theorem sum_aExp_one_add (u x : ι → F2) :
    ∑ i, aExp (u i) ((1 + x) i) + 6 * hammingNorm (fun i => u i * x i) = 7 * hammingNorm u := by
  rw [hammingNorm_eq_sum, hammingNorm_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (1 : F2) + 1 = 0 := rfl
  rcases F2.eq_zero_or_eq_one (u i) with h | h <;>
    rcases F2.eq_zero_or_eq_one (x i) with h' | h' <;>
    simp [aExp, h, h', h2]

/-- For `u ∈ L_1` and `y ∈ L_2^⊥`, `D_u(y) = 1`: it uses `|u| ≡ 0 (mod 8)` and `|u · y| ≡ 0 (mod 4)`
(Bravyi–Kitaev, quant-ph/0403025, §6, proof of Lemma CSS=CSS, properties 1–4 of `L_1`). -/
theorem aPhase_eq_one {ω : ℂ} (hω : ω ^ 8 = 1) {u y : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2}
    (hu : u ∈ QRM15.C_X) (hy : y ∈ QRM15.C_Z.dual) : aPhase ω u y = 1 := by
  have h8 := QRM15.eight_dvd_hammingNorm_C_X u hu
  obtain ⟨k, hk⟩ : 8 ∣ ∑ i, aExp (u i) (y i) := by
    rw [QRM15.dual_C_Z_eq_puncturedReedMuller_one] at hy
    rcases mem_puncturedReedMuller_iff_mem_even_or_one_add.1 hy with hy | ⟨x, hx, rfl⟩
    · have h4 := QRM15.four_dvd_hammingNorm_mul_C_X u hu y hy
      rw [sum_aExp]; omega
    · have h4 := QRM15.four_dvd_hammingNorm_mul_C_X u hu x hx
      have := sum_aExp_one_add u x
      omega
  rw [aPhase_eq_pow, hk, pow_mul, hω, one_pow]

/-- **Lemma CSS=CSS, first part** (Bravyi–Kitaev, quant-ph/0403025, §6): for the 15-qubit code and
every `η`, `H(0, η) = G(0, η)`, where `H` are the syndrome spaces of `CSS(σ^z, L_2; A, L_1)` and `G`
those of `CSS(σ^z, L_2; σ^x, L_1)`. -/
theorem qrm15_inSyndrome_zero_iff {ω : ℂ} (hω : ω ^ 8 = 1)
    (η : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) (ψ : ({x : Fin 4 → ZMod 2 // x ≠ 0} → F2) → ℂ) :
    InSyndrome sigmaZ QRM15.C_Z 0 (aMat ω) QRM15.C_X η ψ ↔
      InSyndrome sigmaZ QRM15.C_Z 0 sigmaX QRM15.C_X η ψ := by
  unfold InSyndrome
  refine and_congr_right fun hZ => forall₂_congr fun u hu => ?_
  simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_smul] at hZ
  have hD : diagonal (aPhase ω u) *ᵥ ψ = ψ := by
    funext y
    rw [mulVec_diagonal]
    by_cases hy : ψ y = 0
    · rw [hy, mul_zero]
    · rw [aPhase_eq_one hω hu (mem_dual_of_rotOp_sigmaZ hZ hy), one_mul]
  rw [rotOp_aMat, ← mulVec_mulVec, hD]

/-- **Lemma CSS=CSS, second part** (Bravyi–Kitaev, quant-ph/0403025, §6, eq. `rotated_code` with `w
= μ`): `ψ ∈ H(μ, η)` iff `A(μ) ψ ∈ G(0, η)`; since `A(μ)` is an involution, `H(μ, η) = A(μ) G(0,
η)`. -/
theorem qrm15_inSyndrome_iff {ω : ℂ} (hω : ω ^ 8 = 1)
    (μ η : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2) (ψ : ({x : Fin 4 → ZMod 2 // x ≠ 0} → F2) → ℂ) :
    InSyndrome sigmaZ QRM15.C_Z μ (aMat ω) QRM15.C_X η ψ ↔
      InSyndrome sigmaZ QRM15.C_Z 0 sigmaX QRM15.C_X η (rotOp (aMat ω) μ *ᵥ ψ) := by
  rw [inSyndrome_shift_iff (aMat_mul_self hω) (aMat_mul_sigmaZ ω), qrm15_inSyndrome_zero_iff hω]

/-- The code subspace of `CSS(σ^z, L_2; A, L_1)` is the code space of `QRM15` (Bravyi–Kitaev,
quant-ph/0403025, §6, Lemma CSS=CSS with `μ = η = 0`). -/
theorem qrm15_rotated_codeSpace {ω : ℂ} (hω : ω ^ 8 = 1)
    (ψ : ({x : Fin 4 → ZMod 2 // x ≠ 0} → F2) → ℂ) :
    InSyndrome sigmaZ QRM15.C_Z 0 (aMat ω) QRM15.C_X 0 ψ ↔ ψ ∈ QRM15.toStabCode.codeSpace := by
  rw [qrm15_inSyndrome_zero_iff hω, inSyndrome_zero_iff_mem_codeSpace]

end RotatedCSS
