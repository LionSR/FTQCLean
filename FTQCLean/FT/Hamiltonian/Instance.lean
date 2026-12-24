/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.FT.Tower.CoherentCliffordLiftStep
import FTQCLean.FT.Hamiltonian.Model

/-!
# Hamiltonian models exist: the sequential schedule

The Hamiltonian model `QHam.HamModel` of Definition 15.2 asks for a system Hamiltonian that
performs the ideal circuit, measurements included, by a unitary evolution of the qubits and the
cells of the record. This file shows that the model has instances on every circuit of the tower,
with any bath: every ideal location is the evolution over one time step of a constant Hermitian
matrix on its cell and its qubits, and with one location per time step any bounded Hamiltonian
of the bath and any coupling of the qubits to the bath, switched on at the qubits of the current
location, give a model with at most two coupling terms at each location. So the hypotheses of
`QHam.exists_level_polylog_of_hamModel` are satisfied with `m = 2`.

## Main statements

* `QHam.stepExp_smul_of_isIdempotentElem`, `QHam.stepExp_of_mul_self_eq_one`: the exponential of
  a multiple of an idempotent, and the generator `(π / 2) (1 - V)` of an involution `V`.
* `QHam.stepExp_cellMat_of_involution`: an involution on a cell and the qubits whose column at
  the clear cell is a family of Kraus operators performs the location with these operators.
* `QHam.exists_ideal_generator`: every ideal location has a Hermitian generator.
* `QHam.exists_ideal_terms`: the generators of all locations of a circuit, in terms of entries.
* `QHam.exists_hamModel`: the sequential Hamiltonian model with a given bath Hamiltonian and
  given couplings of the qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [NormOneClass A] in
/-- The exponential of a multiple of an idempotent: `exp (z P) = 1 + (e ^ z - 1) P`. -/
theorem exp_smul_of_isIdempotentElem {P : A} (hP : IsIdempotentElem P) (z : ℂ) :
    NormedSpace.exp (z • P) = 1 + (Complex.exp z - 1) • P := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • P)
  have h2 : HasSum (fun n : ℕ => ((n.factorial⁻¹ : ℂ) * z ^ n) • P +
      (if n = 0 then 1 - P else 0)) (Complex.exp z • P + (1 - P)) := by
    refine HasSum.add ?_ (hasSum_ite_eq 0 (1 - P))
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
    simp only [smul_eq_mul] at h
    rw [Complex.exp_eq_exp_ℂ]
    exact h.smul_const P
  have heq : (fun n : ℕ => (n.factorial⁻¹ : ℂ) • (z • P) ^ n) = fun n : ℕ =>
      ((n.factorial⁻¹ : ℂ) * z ^ n) • P + (if n = 0 then 1 - P else 0) := by
    funext n
    rcases n with _ | n
    · simp
    · simp [smul_pow, hP.pow_succ_eq, smul_smul]
  rw [heq] at h1
  rw [h1.unique h2, sub_smul, one_smul]
  abel

omit [NormOneClass A] in
/-- The evolution over one time step of the generator `(π / 2) (1 - V)` of an involution `V` is
`V`. -/
theorem stepExp_halfPi_of_mul_self_eq_one {V : A} (hV : V * V = 1) :
    stepExp (((Real.pi / 2 : ℝ) : ℂ) • (1 - V)) 1 = V := by
  have hP : IsIdempotentElem ((1 / 2 : ℂ) • (1 - V)) := by
    simp only [IsIdempotentElem, smul_mul_smul_comm, sub_mul, mul_sub, hV, one_mul, mul_one]
    module
  rw [stepExp, smul_smul, show -((1 : ℝ) : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      (-(Real.pi * Complex.I)) * (1 / 2 : ℂ) by push_cast; ring, ← smul_smul,
    exp_smul_of_isIdempotentElem hP, Complex.exp_neg, Complex.exp_pi_mul_I, smul_smul]
  norm_num

omit [NormOneClass A] in
/-- The evolution over one time step of `θ Z` for an involution `Z`:
`e ^ (-i θ) (1 + Z) / 2 + e ^ (i θ) (1 - Z) / 2`. -/
theorem stepExp_smul_of_mul_self_eq_one {Z : A} (hZ : Z * Z = 1) (θ : ℝ) :
    stepExp ((θ : ℂ) • Z) 1 = Complex.exp (-(θ * Complex.I)) • ((1 / 2 : ℂ) • (1 + Z)) +
      Complex.exp (θ * Complex.I) • ((1 / 2 : ℂ) • (1 - Z)) := by
  set P := (1 / 2 : ℂ) • (1 + Z)
  set R := (1 / 2 : ℂ) • (1 - Z)
  have hPR : P * R = 0 := by
    simp only [P, R, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hZ]
    module
  have hRP : R * P = 0 := by
    simp only [P, R, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hZ]
    module
  have hP : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    simp only [P, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hZ]
    module
  have hR : IsIdempotentElem R := by
    rw [IsIdempotentElem]
    simp only [R, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hZ]
    module
  have hZPR : (-((1 : ℝ) : ℂ) * Complex.I) • ((θ : ℂ) • Z) =
      (-(θ * Complex.I)) • P + (θ * Complex.I) • R := by
    simp only [P, R]
    push_cast
    module
  have hc : Commute P R := by rw [Commute, SemiconjBy, hPR, hRP]
  have h1 : (1 : A) = P + R := by simp only [P, R]; module
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  clear_value P R
  rw [stepExp, hZPR, NormedSpace.exp_add_of_commute ((hc.smul_right _).smul_left _),
    exp_smul_of_isIdempotentElem hP, exp_smul_of_isIdempotentElem hR]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, hPR, smul_zero, add_zero]
  rw [h1]
  module

set_option linter.unusedSectionVars false in
/-- **The exponential of a multiple of an idempotent**:
`exp (-i Δ c P) = 1 + (e ^ (-i Δ c) - 1) P`. -/
theorem stepExp_smul_of_isIdempotentElem {P : A} (hP : IsIdempotentElem P) (c Δ : ℝ) :
    stepExp ((c : ℂ) • P) Δ = 1 + (Complex.exp (-(Δ * c) * Complex.I) - 1) • P := by
  rw [stepExp, smul_smul, exp_smul_of_isIdempotentElem hP]
  ring_nf

set_option linter.unusedSectionVars false in
/-- **An involution is the evolution over one time step of the generator**
`(π / 2) (1 - V)`. -/
theorem stepExp_of_mul_self_eq_one {V : A} (hV : V * V = 1) :
    stepExp (((Real.pi / 2 : ℝ) : ℂ) • (1 - V)) 1 = V :=
  stepExp_halfPi_of_mul_self_eq_one hV

end Banach

section Blocks

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix on a cell and the qubits with the blocks `B b b'` between the cell values. -/
def cellOf (B : Bool → Bool → Matrix n n ℂ) : Matrix (Bool × n) (Bool × n) ℂ :=
  Matrix.of fun c c' => B c.1 c'.1 c.2 c'.2

omit [DecidableEq n] in
/-- The product of two matrices given by blocks. -/
theorem cellOf_mul (B C : Bool → Bool → Matrix n n ℂ) :
    cellOf B * cellOf C = cellOf fun b b'' => B b false * C false b'' + B b true * C true b'' := by
  ext ⟨b, x⟩ ⟨b'', z⟩
  simp [cellOf, Matrix.mul_apply, Fintype.sum_prod_type, add_comm]

omit [Fintype n] in
/-- The identity matrix by blocks. -/
theorem cellOf_one : cellOf (fun b b' => if b = b' then (1 : Matrix n n ℂ) else 0) = 1 := by
  ext ⟨b, x⟩ ⟨b', y⟩
  simp only [cellOf, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs with h1 h2 h2
  · rw [h2.2, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne fun h => h2 ⟨h1, h⟩]
  · exact absurd h2.1 h1
  · rfl

omit [Fintype n] [DecidableEq n] in
/-- The adjoint of a matrix given by blocks. -/
theorem cellOf_conjTranspose (B : Bool → Bool → Matrix n n ℂ) :
    (cellOf B)ᴴ = cellOf fun b b' => (B b' b)ᴴ := by
  ext ⟨b, x⟩ ⟨b', y⟩
  simp [cellOf, conjTranspose_apply]

end Blocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Cell

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

omit [CompleteSpace H] in
/-- `cellMat l` commutes with differences. -/
theorem cellMat_sub (l : L) (k k' : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l (k - k') = cellMat l k - cellMat l k' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ k', cellMat_add, cellMat_smul]
  module

omit [CompleteSpace H] in
/-- **The operator of a matrix on the states whose cell is clear**: if the column of `W` at the
clear cell is the family `K`, then `cellMat l W` acts on these states as the location operator of
`K`. -/
theorem cellMat_apply_of_clear (l : L) {W : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∀ b x y, W (b, x) (false, y) = K b x y)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    cellMat l W Ψ = slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  ext p
  rw [cellMat_apply, slotOp_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_eq_zero fun y _ => by rw [hΨ _ (Function.update_self _ _ _), smul_zero], zero_add]
  simp [hK]

/-- **An involution on a cell and the qubits performs a location**: if the column of the
involution `V` at the clear cell is the family `K` of Kraus operators, the evolution over one
time step of `(π / 2) (1 - V)` is, on the states whose cell is clear, the location operator of
`K`. -/
theorem stepExp_cellMat_of_involution (l : L)
    {V : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ} (hV : V * V = 1)
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∀ b x y, V (b, x) (false, y) = K b x y)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    stepExp (cellMat l (((Real.pi / 2 : ℝ) : ℂ) • (1 - V)) : CoherentTower.Op (Cfg L Q) H) 1 Ψ =
      slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  have hVV : (cellMat l V : CoherentTower.Op (Cfg L Q) H) * cellMat l V = 1 := by
    rw [← cellMat_mul, hV, cellMat_one]
  rw [cellMat_smul, cellMat_sub, cellMat_one, stepExp_halfPi_of_mul_self_eq_one hVV]
  exact cellMat_apply_of_clear l K hK hΨ

/-- **A generator from a block involution**: if the blocks `B` form a Hermitian involution on
a cell and the qubits, local on `S`, whose column at the clear cell is `K`, then `(π / 2) (1 - V)`
is a Hermitian generator of the location operator of `K`. -/
theorem exists_generator_of_cellOf (l : L) (S : Finset Q)
    (B : Bool → Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hB2 : ∀ b b'', B b false * B false b'' + B b true * B true b'' = if b = b'' then 1 else 0)
    (hBH : ∀ b b', (B b' b)ᴴ = B b b') (hloc : ∀ b b', IsLocalMat S (B b b'))
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∀ b, B b false = K b) :
    ∃ k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ, k.IsHermitian ∧
      (∀ b b', IsLocalMat S (cellBlock k b b')) ∧
      ∀ Ψ : StateSp (Cfg L Q) H, (∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) →
        stepExp (cellMat l k : CoherentTower.Op (Cfg L Q) H) 1 Ψ =
          slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  have hV : cellOf B * cellOf B = 1 := by
    rw [cellOf_mul, ← cellOf_one]
    exact congrArg cellOf (funext fun b => funext fun b'' => hB2 b b'')
  refine ⟨((Real.pi / 2 : ℝ) : ℂ) • (1 - cellOf B), ?_, fun b b' => ?_, fun Ψ hΨ =>
    stepExp_cellMat_of_involution l hV K (fun b x y => by rw [← hK]; rfl) hΨ⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      cellOf_conjTranspose, Complex.star_def, Complex.conj_ofReal]
    exact congrArg _ (congrArg _ (congrArg cellOf (funext fun b => funext fun b' => hBH b b')))
  · have h : cellBlock (((Real.pi / 2 : ℝ) : ℂ) • (1 - cellOf B)) b b' =
        ((Real.pi / 2 : ℝ) : ℂ) • ((if b = b' then 1 else 0) - B b b') := by
      ext x y
      by_cases hb : b = b'
      · subst hb
        simp [cellBlock, cellOf, Matrix.one_apply]
      · simp [cellBlock, cellOf, hb]
    rw [h]
    refine (IsLocalMat.sub ?_ (hloc b b')).smul _
    split_ifs
    · exact isLocalMat_one S
    · exact isLocalMat_zero S



/-- A generator of a unitary location: `V` is the Hermitian involution `U` at both cell values. -/
theorem exists_generator_unitary (l : L) (S : Finset Q) {U : Matrix (Q → F2) (Q → F2) ℂ}
    (hU : U * U = 1) (hUH : Uᴴ = U) (hloc : IsLocalMat S U)
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∀ b, K b = if b then 0 else U) :
    ∃ k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ, k.IsHermitian ∧
      (∀ b b', IsLocalMat S (cellBlock k b b')) ∧
      ∀ Ψ : StateSp (Cfg L Q) H, (∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) →
        stepExp (cellMat l k : CoherentTower.Op (Cfg L Q) H) 1 Ψ =
          slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  refine exists_generator_of_cellOf l S (fun b b' => if b = b' then U else 0) (fun b b'' => ?_)
    (fun b b' => ?_) (fun b b' => ?_) K (fun b => ?_)
  · cases b <;> cases b'' <;> simp [hU]
  · cases b <;> cases b' <;> simp [hUH]
  · split_ifs
    · exact hloc
    · exact isLocalMat_zero S
  · cases b <;> simp [hK]

section Proj

omit [DecidableEq Q] in
/-- The measurement projections of a Hermitian operator are Hermitian. -/
theorem prj_conjTranspose {G : Matrix (Q → F2) (Q → F2) ℂ} (hGH : Gᴴ = G) (c : F2) :
    (prj G c)ᴴ = prj G c := by
  rw [prj, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hGH,
    star_sg]
  norm_num

/-- The two measurement projections of an involution are orthogonal. -/
theorem prj_zero_mul_prj_one {G : Matrix (Q → F2) (Q → F2) ℂ} (hG : G * G = 1) :
    prj G 0 * prj G 1 = 0 :=
  prj_mul_prj_add_one hG 1

/-- The two measurement projections of an involution are orthogonal. -/
theorem prj_one_mul_prj_zero {G : Matrix (Q → F2) (Q → F2) ℂ} (hG : G * G = 1) :
    prj G 1 * prj G 0 = 0 := by
  simpa using prj_mul_prj_add_one hG 0

omit [DecidableEq Q] in
/-- The measurement projections of a local operator are local. -/
theorem isLocalMat_prj {S : Finset Q} {G : Matrix (Q → F2) (Q → F2) ℂ} (hloc : IsLocalMat S G)
    (c : F2) : IsLocalMat S (prj G c) :=
  ((isLocalMat_one S).add (hloc.smul _)).smul _

end Proj

/-- A generator of a measurement of the Hermitian involution `G`: `V` writes the outcome into the
cell, `V = [[P₀, P₁], [P₁, P₀]]`. -/
theorem exists_generator_meas (l : L) (S : Finset Q) {G : Matrix (Q → F2) (Q → F2) ℂ}
    (hG : G * G = 1) (hGH : Gᴴ = G) (hloc : IsLocalMat S G)
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∀ b, K b = prj G (bf b)) :
    ∃ k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ, k.IsHermitian ∧
      (∀ b b', IsLocalMat S (cellBlock k b b')) ∧
      ∀ Ψ : StateSp (Cfg L Q) H, (∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) →
        stepExp (cellMat l k : CoherentTower.Op (Cfg L Q) H) 1 Ψ =
          slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  have h00 := prj_mul_prj_self hG 0
  have h11 := prj_mul_prj_self hG 1
  have h01 := prj_zero_mul_prj_one hG
  have h10 := prj_one_mul_prj_zero hG
  have hs := prj_add_prj G
  refine exists_generator_of_cellOf l S (fun b b' => prj G (bf (b ^^ b'))) (fun b b'' => ?_)
    (fun b b' => ?_) (fun b b' => isLocalMat_prj hloc _) K (fun b => ?_)
  · cases b <;> cases b'' <;> simp [h00, h11, h01, h10, hs, add_comm]
  · rw [prj_conjTranspose hGH, Bool.xor_comm]
  · rw [hK, Bool.xor_false]

/-- A generator of a preparation: `V = [[P₀, P₁ F], [F P₁, P₁]]` exchanges the cell and the
measured qubit, for a Hermitian involution `F` anticommuting with the measured `G`. -/
theorem exists_generator_prep (l : L) (S : Finset Q) {F G : Matrix (Q → F2) (Q → F2) ℂ}
    (hF : F * F = 1) (hFH : Fᴴ = F) (hG : G * G = 1) (hGH : Gᴴ = G) (hFG : F * G = -(G * F))
    (hFl : IsLocalMat S F) (hGl : IsLocalMat S G)
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∀ b, K b = if b then F * prj G 1 else prj G 0) :
    ∃ k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ, k.IsHermitian ∧
      (∀ b b', IsLocalMat S (cellBlock k b b')) ∧
      ∀ Ψ : StateSp (Cfg L Q) H, (∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) →
        stepExp (cellMat l k : CoherentTower.Op (Cfg L Q) H) 1 Ψ =
          slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  set P₀ := prj G 0
  set P₁ := prj G 1
  have h00 : P₀ * P₀ = P₀ := prj_mul_prj_self hG 0
  have h11 : P₁ * P₁ = P₁ := prj_mul_prj_self hG 1
  have h01 : P₀ * P₁ = 0 := prj_zero_mul_prj_one hG
  have h10 : P₁ * P₀ = 0 := prj_one_mul_prj_zero hG
  have hs : P₀ + P₁ = 1 := prj_add_prj G
  have hF0 : P₀ * F = F * P₁ := prj_mul_anti hFG 0
  have hF1 : P₁ * F = F * P₀ := prj_mul_anti hFG 1
  let B : Bool → Bool → Matrix (Q → F2) (Q → F2) ℂ := fun b b' =>
    match b, b' with
    | false, false => P₀
    | false, true => P₁ * F
    | true, false => F * P₁
    | true, true => P₁
  refine exists_generator_of_cellOf l S B (fun b b'' => ?_) (fun b b' => ?_) (fun b b' => ?_) K
    (fun b => ?_)
  · cases b <;> cases b'' <;> simp only [B, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    · rw [h00, Matrix.mul_assoc, ← Matrix.mul_assoc F, hF, Matrix.one_mul, h11, hs]
    · rw [← Matrix.mul_assoc, h01, Matrix.zero_mul, Matrix.mul_assoc, ← hF0, ← Matrix.mul_assoc,
        h10, Matrix.zero_mul, add_zero]
    · rw [Matrix.mul_assoc, h10, Matrix.mul_zero, ← Matrix.mul_assoc, hF1, Matrix.mul_assoc, h01,
        Matrix.mul_zero, add_zero]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P₁, h11, hF1, ← Matrix.mul_assoc, hF,
        Matrix.one_mul, hs]
  · have hP0 : P₀ᴴ = P₀ := prj_conjTranspose hGH 0
    have hP1 : P₁ᴴ = P₁ := prj_conjTranspose hGH 1
    cases b <;> cases b' <;> simp only [B, conjTranspose_mul, hP0, hP1, hFH]
  · have hP0 : IsLocalMat S P₀ := isLocalMat_prj hGl 0
    have hP1 : IsLocalMat S P₁ := isLocalMat_prj hGl 1
    cases b <;> cases b'
    · exact hP0
    · exact hP1.mul hFl
    · exact hFl.mul hP1
    · exact hP1
  · cases b <;> simp [B, hK]

/-- A generator of a diagonal phase: `k = θ Z` at both cell values for a Hermitian involution `Z`
performs `e ^ (-i θ) (1 + Z) / 2 + e ^ (i θ) (1 - Z) / 2`. -/
theorem exists_generator_phase (l : L) (S : Finset Q) {G : Matrix (Q → F2) (Q → F2) ℂ}
    (hG : G * G = 1) (hGH : Gᴴ = G) (hloc : IsLocalMat S G) (θ : ℝ)
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hK : ∀ b, K b = if b then 0 else Complex.exp (-(θ * Complex.I)) • ((1 / 2 : ℂ) • (1 + G)) +
      Complex.exp (θ * Complex.I) • ((1 / 2 : ℂ) • (1 - G))) :
    ∃ k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ, k.IsHermitian ∧
      (∀ b b', IsLocalMat S (cellBlock k b b')) ∧
      ∀ Ψ : StateSp (Cfg L Q) H, (∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) →
        stepExp (cellMat l k : CoherentTower.Op (Cfg L Q) H) 1 Ψ =
          slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  set Z := cellOf fun b b' => if b = b' then G else 0
  have hZ : Z * Z = 1 := by
    rw [cellOf_mul, ← cellOf_one]
    exact congrArg cellOf (funext fun b => funext fun b'' => by
      cases b <;> cases b'' <;> simp [hG])
  have hZH : Zᴴ = Z := by
    rw [cellOf_conjTranspose]
    exact congrArg cellOf (funext fun b => funext fun b' => by cases b <;> cases b' <;> simp [hGH])
  have hZZ : (cellMat l Z : CoherentTower.Op (Cfg L Q) H) * cellMat l Z = 1 := by
    rw [← cellMat_mul, hZ, cellMat_one]
  refine ⟨(θ : ℂ) • Z, ?_, fun b b' => ?_, fun Ψ hΨ => ?_⟩
  · rw [IsHermitian, conjTranspose_smul, hZH, Complex.star_def, Complex.conj_ofReal]
  · have h : cellBlock ((θ : ℂ) • Z) b b' = (θ : ℂ) • (if b = b' then G else 0) := by
      ext x y
      by_cases hb : b = b'
      · subst hb
        simp [Z, cellBlock, cellOf]
      · simp [Z, cellBlock, cellOf, hb]
    rw [h]
    refine IsLocalMat.smul ?_ _
    split_ifs
    · exact hloc
    · exact isLocalMat_zero S
  · set W := Complex.exp (-(θ * Complex.I)) • ((1 / 2 : ℂ) • (1 + Z)) +
      Complex.exp (θ * Complex.I) • ((1 / 2 : ℂ) • (1 - Z))
    have hW : (cellMat l W : CoherentTower.Op (Cfg L Q) H) =
        Complex.exp (-(θ * Complex.I)) • ((1 / 2 : ℂ) • (1 + cellMat l Z)) +
          Complex.exp (θ * Complex.I) • ((1 / 2 : ℂ) • (1 - cellMat l Z)) := by
      simp only [W, cellMat_add, cellMat_sub, cellMat_smul, cellMat_one]
    rw [cellMat_smul, stepExp_smul_of_mul_self_eq_one hZZ, ← hW]
    refine cellMat_apply_of_clear l K (fun b x y => ?_) hΨ
    rw [hK]
    cases b <;> simp [W, Z, cellOf, Matrix.one_apply]

/-- The rotation `R_θ = diag (e ^ (-i θ), e ^ (i θ))` of a qubit in terms of its `Z` operator. -/
theorem rot_eq_exp_smul (θ : ℝ) (q : Q) :
    Clifford.rot θ q = Complex.exp (-(θ * Complex.I)) • ((1 / 2 : ℂ) • (1 + zq q)) +
      Complex.exp (θ * Complex.I) • ((1 / 2 : ℂ) • (1 - zq q)) := by
  ext x y
  rw [Clifford.rot_eq_diagonal, Matrix.diagonal_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, pmat_apply, Matrix.one_apply,
    add_zero, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    rcases F2.eq_zero_or_eq_one (x q) with h | h <;>
      simp [h, sg, single_dotProduct, show (1 : F2).val = 1 from rfl] <;> ring_nf
  · simp [hxy]

/-- The controlled-NOT is Hermitian. -/
theorem cnot_conjTranspose_of_ne {a c : Q} (h : a ≠ c) :
    (Clifford.cnot a c)ᴴ = Clifford.cnot a c := by
  set f : (Q → F2) → Q → F2 := fun s => Function.update s c (s c + s a) with hfdef
  have hf : ∀ s, f (f s) = s := by
    intro s
    funext i
    by_cases hi : i = c
    · subst hi
      simp [f, Function.update_of_ne h, add_assoc, F2.add_self]
    · simp [f, hi]
  ext x y
  simp only [conjTranspose_apply, Clifford.cnot, Matrix.of_apply]
  have hiff : y = f x ↔ x = f y := ⟨fun e => by rw [e, hf], fun e => by rw [e, hf]⟩
  change star (if y = f x then (1 : ℂ) else 0) = if x = f y then 1 else 0
  simp only [hiff]
  split_ifs <;> simp

/-- The controlled-NOT is an involution. -/
theorem cnot_mul_self_of_ne {a c : Q} (h : a ≠ c) :
    Clifford.cnot a c * Clifford.cnot a c = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (Clifford.cnot_mem_unitaryGroup h)
  rwa [Matrix.star_eq_conjTranspose, cnot_conjTranspose_of_ne h] at hu

end Cell

variable {Out : Type}

/-- **Every ideal location has a Hermitian generator**: a constant Hermitian matrix on the cell
and the qubits of the location whose evolution over one time step is, on the states whose cell is
clear, the ideal location written coherently into the cell. -/
theorem exists_ideal_generator (D : STower.Circuit Out) (x : D.L × CSSTower.Op D.Q) :
    ∃ k : Matrix (Bool × (D.Q → F2)) (Bool × (D.Q → F2)) ℂ, k.IsHermitian ∧
      (∀ b b', IsLocalMat (opSupp x.2) (cellBlock k b b')) ∧
      ∀ Ψ : StateSp (Cfg D.L D.Q) H, (∀ p : Cfg D.L D.Q, p.1 x.1 = true → Ψ p = 0) →
        stepExp (cellMat x.1 k : CoherentTower.Op (Cfg D.L D.Q) H) 1 Ψ =
          slotOp x.1 (idealK D x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  obtain ⟨l, op⟩ := x
  have hX : ∀ q : D.Q, IsLocalMat {q} (xq q) := fun q =>
    isLocalMat_pmat (single_mem_supF q 1 (mem_singleton_self q)) (zero_mem_supF _)
  have hZ : ∀ q : D.Q, IsLocalMat {q} (zq q) := fun q =>
    isLocalMat_pmat (zero_mem_supF _) (single_mem_supF q 1 (mem_singleton_self q))
  cases op with
  | prep q =>
    cases hβ : D.basis l
    · refine exists_generator_prep l _ (pmatX_mul_self q) (pmat_single_conjTranspose q)
        (pmatZ_mul_self q) (pmat_single_conjTranspose' q) (xq_mul_zq q) (hX q) (hZ q) _
        fun b => ?_
      cases b <;> simp [idealK, skraus, hkraus, baseH, baseKraus, STower.faultX_zero,
        STower.faultZ_zero, pmat_zero_zero, hβ, measProj_Z_eq_prj, toF_single]
    · refine exists_generator_prep l _ (pmatZ_mul_self q) (pmat_single_conjTranspose' q)
        (pmatX_mul_self q) (pmat_single_conjTranspose q) (zq_mul_xq q) (hZ q) (hX q) _
        fun b => ?_
      cases b <;> simp [idealK, skraus, hkraus, baseH, baseKraus, STower.faultX_zero,
        STower.faultZ_zero, pmat_zero_zero, hβ, measProj_X_eq_prj, toF_single]
  | cnot a c hac =>
    cases hβ : D.basis l
    · refine exists_generator_unitary l _ (cnot_mul_self_of_ne hac) (cnot_conjTranspose_of_ne hac)
        (isLocalMat_cnot a c) _ fun b => ?_
      cases b <;> simp [idealK, skraus, hkraus, baseH, baseKraus, STower.faultX_zero,
        STower.faultZ_zero, pmat_zero_zero, hβ]
    · refine exists_generator_unitary l _ (cnot_mul_self_of_ne hac.symm)
        (cnot_conjTranspose_of_ne hac.symm) (by
          rw [show opSupp (CSSTower.Op.cnot a c hac) = {c, a} from pair_comm a c]
          exact isLocalMat_cnot c a) _ fun b => ?_
      cases b <;> simp [idealK, skraus, hkraus, baseH, baseKraus, STower.faultX_zero,
        STower.faultZ_zero, pmat_zero_zero, hβ]
  | meas q =>
    cases hβ : D.basis l
    · refine exists_generator_meas l _ (pmatZ_mul_self q) (pmat_single_conjTranspose' q) (hZ q) _
        fun b => ?_
      simp [idealK, skraus, hkraus, baseH, baseKraus, STower.faultX_zero,
        STower.faultZ_zero, pmat_zero_zero, hβ, measProj_Z_eq_prj]
    · refine exists_generator_meas l _ (pmatX_mul_self q) (pmat_single_conjTranspose q) (hX q) _
        fun b => ?_
      simp [idealK, skraus, hkraus, baseH, baseKraus, STower.faultX_zero,
        STower.faultZ_zero, pmat_zero_zero, hβ, measProj_X_eq_prj]
  | wait q =>
    cases hp : D.ph l
    · cases hh : D.had l
      · refine exists_generator_unitary l _ (Matrix.one_mul 1) conjTranspose_one
          (isLocalMat_one _) _ fun b => ?_
        cases b <;> simp [idealK, skraus, hkraus, baseH, baseKraus, STower.faultX_zero,
          STower.faultZ_zero, pmat_zero_zero, hp, hh]
      · refine exists_generator_unitary l _ (Clifford.hadamard_mul_self q)
          (Clifford.hadamard_conjTranspose q) (isLocalMat_onSite q _) _ fun b => ?_
        cases b <;> simp [idealK, skraus, hkraus, baseH, STower.faultX_zero,
          STower.faultZ_zero, pmat_zero_zero, hp, hh]
    · refine exists_generator_phase l _ (pmatZ_mul_self q) (pmat_single_conjTranspose' q) (hZ q)
        (if D.dg l then -(Real.pi / 4) else Real.pi / 4) _ fun b => ?_
      have hs : sgate (D.dg l) q =
          Clifford.rot (if D.dg l then -(Real.pi / 4) else Real.pi / 4) q := by
        cases D.dg l
        · rfl
        · exact Clifford.rot_conjTranspose _ q
      cases b <;> simp [idealK, skraus, STower.faultX_zero, STower.faultZ_zero, pmat_zero_zero,
        hp, hs, rot_eq_exp_smul]

/-- **The ideal locations of a circuit have constant Hermitian generators**
(`QHam.exists_ideal_generator`): matrices on the cell and the qubits of the locations, acting on the
qubits of the location only, whose evolutions over one time step have, from the clear cell, the
entries of the Kraus operators. -/
theorem exists_ideal_terms (D : STower.Circuit Out) :
    ∃ k : D.L → Matrix (Bool × (D.Q → F2)) (Bool × (D.Q → F2)) ℂ, (∀ l, (k l).IsHermitian) ∧
      (∀ l b b', IsLocalMat (opSupp (opOf D l)) (cellBlock (k l) b b')) ∧
      ∀ l a x y, cellDyson (fun _ => k l) (a, x) (false, y) =
        idealK D (l, opOf D l) a x y := by
  have h : ∀ l, ∃ k : Matrix (Bool × (D.Q → F2)) (Bool × (D.Q → F2)) ℂ, k.IsHermitian ∧
      (∀ b b', IsLocalMat (opSupp (opOf D l)) (cellBlock k b b')) ∧
      ∀ a x y, cellDyson (fun _ => k) (a, x) (false, y) = idealK D (l, opOf D l) a x y := by
    intro l
    obtain ⟨k, hkH, hkloc, hkid⟩ := exists_ideal_generator (H := ℂ) D (l, opOf D l)
    have h0 : timeOrderedExp (fun _ => (cellMat l k : CoherentTower.Op (Cfg D.L D.Q) ℂ)) 1 =
        stepExp (cellMat l k : CoherentTower.Op (Cfg D.L D.Q) ℂ) 1 :=
      timeOrderedExp_const _ zero_le_one
    have h1 := (HamNoise.timeOrderedExp_cellMat (H := ℂ) l (K := fun _ => k)
      continuousOn_const).symm.trans h0
    refine ⟨k, hkH, hkloc, (HamNoise.ideal_iff (H := ℂ) l (K := fun _ => k)
      (fun _ _ => continuousOn_const.integrableOn_Icc) (idealK D (l, opOf D l))).1
        fun Ψ hΨ => ?_⟩
    rw [h1]
    exact hkid Ψ hΨ
  choose k hkH hkloc hkid using h
  exact ⟨k, hkH, hkloc, hkid⟩

section Schedule

/-- The qubits of a location, one per coupling slot: one qubit for a preparation, a measurement
or a wait, the control and the target for a `CNOT`. -/
def opQubit {Q : Type} : CSSTower.Op Q → Fin 2 → Option Q
  | .prep q => ![some q, none]
  | .cnot a c _ => ![some a, some c]
  | .meas q => ![some q, none]
  | .wait q => ![some q, none]

/-- The qubit of a coupling slot is a qubit of the location. -/
theorem mem_opSupp_of_opQubit {Q : Type} [DecidableEq Q] {op : CSSTower.Op Q} {a : Fin 2} {q : Q}
    (h : opQubit op a = some q) : q ∈ opSupp op := by
  cases op <;> fin_cases a <;> simp_all [opQubit, opSupp]

/-- Summing over the coupling slots of a location is summing over its qubits. -/
theorem sum_opQubit_elim {Q : Type} {M : Type*} [DecidableEq Q] [AddCommMonoid M]
    (op : CSSTower.Op Q) (f : Q → M) :
    ∑ a : Fin 2, (opQubit op a).elim 0 f = ∑ q ∈ opSupp op, f q := by
  cases op with
  | cnot a c hac => simp [opQubit, opSupp, Fin.sum_univ_two, sum_pair hac]
  | _ => simp [opQubit, opSupp, Fin.sum_univ_two]

variable (D : STower.Circuit Out)

/-- **The sequential schedule**: the time step of a location is its index in the program. -/
def seqTime (l : D.L) : ℕ :=
  (D.prog.map Prod.fst).idxOf l

/-- Every location is performed during the computation. -/
theorem seqTime_lt (l : D.L) : seqTime D l < D.prog.length := by
  rw [seqTime, ← List.length_map (f := Prod.fst)]
  exact List.idxOf_lt_length_iff.2 (D.complete l)

/-- The location at the index `i` of the program is performed at the time step `i`. -/
theorem seqTime_getElem (i : ℕ) (hi : i < D.prog.length) : seqTime D (D.prog[i]).1 = i := by
  rw [seqTime, ← List.getElem_map Prod.fst]
  exact D.nodup.idxOf_getElem i (by simpa using hi)

/-- The location of the program performed at the time step of `x` is `x`. -/
theorem getElem_seqTime {x : D.L × CSSTower.Op D.Q} (hx : x ∈ D.prog) :
    D.prog[seqTime D x.1]'(seqTime_lt D x.1) = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  simp only [seqTime_getElem]

/-- The coupling slot `a` during the time step `j`: the coupling of the `a`-th qubit of the
location of the step, if any. -/
noncomputable def seqCoupling (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (j : ℕ) (a : Fin 2)
    (t : ℝ) : CoherentTower.Op (Cfg D.L D.Q) H :=
  if h : j < D.prog.length then (opQubit (D.prog[j]).2 a).elim 0 fun q => g q t else 0

/-- The location of the coupling slot `a` during the time step `j`. -/
def seqCloc (j : ℕ) (a : Fin 2) : Option D.L :=
  if h : j < D.prog.length then (opQubit (D.prog[j]).2 a).map fun _ => (D.prog[j]).1 else none

end Schedule

/-- The time step of a time in the step `j`. -/
theorem floor_natCast_add {j : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) : ⌊(j : ℝ) + s⌋₊ = j := by
  rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
  constructor <;> linarith [hs.1, hs.2]

/-- The zero operator is self-adjoint. -/
theorem isSelfAdjoint_zero_op {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q]
    [DecidableEq Q] :
    IsSelfAdjoint (0 : CoherentTower.Op (Cfg L Q) H) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  exact map_zero _

/-- **The Hamiltonian model with one location per time step.** For every nonempty circuit,
every bounded self-adjoint continuous Hamiltonian of the bath and every family of couplings of
the qubits to the bath of norm at most `η`, there is a Hamiltonian model with one location per
time step (`QHam.seqTime`), this bath Hamiltonian, two coupling terms of norm at most `η`, at
most two of them at each location, in which during the step of a location the coupling is the sum
of the couplings of the qubits of this location. -/
theorem exists_hamModel_seqTime (D : STower.Circuit Out) (hD : D.prog ≠ [])
    (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) (hBc : Continuous HB)
    (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hg : ∀ q s, IsSelfAdjoint (g q s))
    (hgm : ∀ q s, g q s ∈ qloc D.L H {q}) (hgc : ∀ q, Continuous (g q))
    {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel D H 1, M.steps = D.prog.length ∧ M.time = seqTime D ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ (j : ℕ) (hj : j < D.prog.length), ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∑ a, M.hSB a (j + s) = ∑ q ∈ opSupp (D.prog[j]).2, g q (j + s) := by
  obtain ⟨k, hkH, hkloc, hkid⟩ := exists_ideal_terms D
  have hcl : ∀ j (hj : j < D.prog.length) a l, seqCloc D j a = some l →
      ∃ q, opQubit (D.prog[j]).2 a = some q ∧ (D.prog[j]).1 = l := by
    intro j hj a l h
    simp only [seqCloc, hj, ↓reduceDIte, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h
    exact ⟨q, hq, rfl⟩
  have hSBeq : ∀ j (hj : j < D.prog.length) a, ∀ s ∈ Set.Ico (0 : ℝ) 1,
      seqCoupling D g ⌊(j : ℝ) + s⌋₊ a (j + s) =
        (opQubit (D.prog[j]).2 a).elim 0 fun q => g q (j + s) := by
    intro j hj a s hs
    rw [floor_natCast_add hs]
    simp only [seqCoupling, hj, ↓reduceDIte]
  refine ⟨⟨{
    steps := D.prog.length
    one_le_steps := List.length_pos_iff.2 hD
    time := seqTime D
    time_lt := seqTime_lt D
    time_sorted := List.pairwise_map.2 <| List.pairwise_iff_getElem.2 fun i j hi hj hij => by
      rw [seqTime_getElem, seqTime_getElem]
      exact hij.le
    disjoint := HamNoise.pairwise_disjoint_iff.1 <|
      List.pairwise_iff_getElem.2 fun i j hi hj hij h => by
      rw [seqTime_getElem, seqTime_getElem] at h
      exact absurd h hij.ne
    causal := fun _ => trivial
    k := fun l _ _ => k l
    k_isHermitian := fun l _ _ => hkH l
    k_isTerm := fun l _ _ => hkloc l
    k_ideal := fun l _ => hkid l
    HB := fun s => entW D.L (HB s) 0 0
    HB_isSelfAdjoint := fun s => HamNoise.isSelfAdjoint_entW (hB s) 0
    hSB := fun a t => seqCoupling D g ⌊t⌋₊ a t
    hSB_isSelfAdjoint := fun a t => by
      unfold seqCoupling
      split_ifs
      · cases opQubit _ a with
        | none => exact isSelfAdjoint_zero_op (L := D.L) (Q := D.Q)
        | some q => exact hg q t
      · exact isSelfAdjoint_zero_op (L := D.L) (Q := D.Q)
    cloc := seqCloc D
    cloc_some := fun j hj a l h => (HamNoise.coupling_iff
        (f := fun t => seqCoupling D g ⌊t⌋₊ a t)).1 <| by
      obtain ⟨q, hq, rfl⟩ := hcl j hj a l h
      refine ⟨D.prog[j], List.getElem_mem hj, rfl, seqTime_getElem D j hj, fun s hs => ?_⟩
      rw [hSBeq j hj a s hs, hq]
      exact qloc_mono (singleton_subset_iff.2 (mem_opSupp_of_opQubit hq)) (hgm q _)
    cloc_none := fun j hj a h s hs => by
      simp only [seqCloc, hj, ↓reduceDIte, Option.map_eq_none_iff] at h
      rw [hSBeq j hj a s hs, h]
      rfl },
  { k_continuousOn := fun _ _ => continuousOn_const
    HB_stepwise := HamNoise.isStepwiseContinuous_entW (.of_continuousOn hBc.continuousOn) 0
    hSB_stepwise := fun a j hj => by
      refine ⟨fun s => (opQubit (D.prog[j]).2 a).elim 0 fun q => g q (j + s), ?_,
        fun s hs => hSBeq j hj a s hs⟩
      cases opQubit (D.prog[j]).2 a with
      | none => exact continuousOn_const
      | some q => exact ((hgc q).comp (continuous_const.add continuous_id)).continuousOn }⟩, rfl,
    rfl, funext fun s => HamNoise.matB_one_entW (hBm s), ?_, ?_, ?_⟩
  · intro a s _
    change ‖seqCoupling D g ⌊s⌋₊ a s‖ ≤ η
    unfold seqCoupling
    split_ifs
    · cases opQubit _ a with
      | none => simpa using hη
      | some q => exact hgη q _
    · simpa using hη
  · intro l
    refine (card_le_card (t := {seqTime D l} ×ˢ univ) fun p hp => ?_).trans (by simp)
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨q, _, hl⟩ := hcl p.1 hp1 p.2 l hp2
    rw [mem_product, mem_singleton, ← hl, seqTime_getElem]
    exact ⟨rfl, mem_univ _⟩
  · intro j hj s hs
    exact (Finset.sum_congr rfl fun a _ => hSBeq j hj a s hs).trans (sum_opQubit_elim _ _)

/-- **Hamiltonian models exist** (non-vacuity of `QHam.HamModel`). For every nonempty circuit,
every bounded self-adjoint continuous Hamiltonian of the bath and every family of couplings of
the qubits to the bath of norm at most `η`, there is a Hamiltonian model with one location per
time step, this bath Hamiltonian, two coupling terms of norm at most `η`, at most two of them at
each location, in which during the step of a location the coupling is the sum of the couplings
of the qubits of this location. -/
theorem exists_hamModel (D : STower.Circuit Out) (hD : D.prog ≠ [])
    (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) (hBc : Continuous HB)
    (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hg : ∀ q s, IsSelfAdjoint (g q s))
    (hgm : ∀ q s, g q s ∈ qloc D.L H {q}) (hgc : ∀ q, Continuous (g q))
    {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel D H 1, M.steps = D.prog.length ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ (j : ℕ) (hj : j < D.prog.length), ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∑ a, M.hSB a (j + s) = ∑ q ∈ opSupp (D.prog[j]).2, g q (j + s) := by
  obtain ⟨M, h1, -, h⟩ := exists_hamModel_seqTime D hD HB hB hBm hBc g hg hgm hgc hη hgη
  exact ⟨M, h1, h⟩

end QHam
