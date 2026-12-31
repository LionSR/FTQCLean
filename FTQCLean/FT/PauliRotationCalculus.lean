/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.UniversalityPauliRotation
import FTQCLean.FT.Universality

/-!
# The calculus of Pauli product rotations

Litinski writes every gate of a Clifford+T circuit as a Pauli product rotation
`P_φ = exp(−iφP)`, for a Hermitian Pauli product `P`: π/2 rotations are Pauli operators up to
phase, π/4 rotations are Clifford gates, and π/8 rotations are the non-Clifford `T`-type gates.
Circuits are then manipulated with a small number of rules: rotations about the same axis add,
a π/4 rotation commutes past a rotation about a commuting axis and turns a rotation about an
anticommuting axis `P'` into one about `iPP'`, and a Pauli operator conjugates `P_φ` into
`P_{±φ}`. Multi-controlled Pauli gates are products of commuting rotations by `π/2^m`.

Since `exp(−iφP) = cos φ − i sin φ P` whenever `P² = 1`, all of these are statements about an
element `P` of a complex algebra with `P² = 1`; they are proved here in that generality
(`rot φ P`), and specialized to Pauli matrices at the end. In the library's other convention,
`UniversalityPauliRotation.pauliRot θ P = exp(+iθP)`, so `P_φ = pauliRot (−φ) P`
(`rot_toMatrix_eq_pauliRot`).

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3,
§2 (Figs. 1, 2, 4), §6.1 (Figs. 27–28).

**Correction (Litinski §6.1, multi-controlled Pauli gates):** the paper says that a Pauli gate
with `n` controls is a product of `2^n − 1` rotations `P_{π/2^n}`, and the caption of Fig. 28
speaks of "15 `π/15` rotations". With `n` controls the gate involves `m = n + 1` Pauli factors,
and it is a product of `2^{n+1} − 1` rotations by `±π/2^{n+1}` (the caption should read
`π/16`). This is `multiControlled_eq_prod_rot` with `m = card κ`.

## Main definitions

* `PauliRotationCalculus.rot φ P`: `cos φ − i sin φ P`, which is `exp(−iφP)` when `P² = 1`.
* `PauliRotationCalculus.multiControlled P`: `C(P_1, …, P_m) = 1 − 2 ∏_j (1 − P_j)/2`.

## Main statements

* `rot_mul_rot`: `P_φ P_ψ = P_{φ+ψ}`; `rot_pi_div_two`: `P_{π/2} = −i P`.
* `commute_rot_rot`: rotations about commuting axes commute.
* `rot_mul_rot_pi_div_four_of_anticommute`: `P'_φ P_{π/4} = P_{π/4} (iPP')_φ` for
  anticommuting `P`, `P'` (Litinski, Fig. 4).
* `conj_rot_of_commute`, `conj_rot_of_anticommute`: `Q P_φ Q = P_{±φ}` for an involution `Q`.
* `multiControlled_eq_prod_rot`: `C(P_1, …, P_m) = e^{iπ/2^m} ∏_{∅ ≠ S} (P_S)_{(−1)^{|S|+1}π/2^m}`
  (Litinski, §6.1, corrected), with `card_rotations` counting `2^m − 1` factors.
* `rot_pi_div_four_mem_clifford`: π/4 Pauli product rotations are Clifford gates;
  `rot_pi_div_eight_notMem_clifford`: π/8 rotations are not.
* `rot_pi_div_four_pauliY`: `Y_{π/4} = Z_{π/4} X_{π/4} Z_{−π/4}` (Litinski, §2).
-/

open Matrix

namespace PauliRotationCalculus

theorem ofReal_sqrt_two_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Closes an identity of complex scalars polynomial in `i` and `√2`. -/
local macro "iring" : tactic => `(tactic| (ring_nf; (try simp only [Complex.I_sq,
    Complex.I_pow_three, Complex.I_pow_four, ofReal_sqrt_two_sq]); (try ring_nf)))

section Ring

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The rotation `P_φ = cos φ − i sin φ P` about `P`. When `P² = 1` it is `exp(−iφP)`, the Pauli
product rotation of Litinski (arXiv:1808.02892v3, §2, eq. (1)). -/
noncomputable def rot (φ : ℝ) (P : A) : A :=
  (Real.cos φ : ℂ) • (1 : A) - (Complex.I * Real.sin φ) • P

@[simp]
theorem rot_zero (P : A) : rot 0 P = 1 := by
  simp [rot]

/-- Rotations about the same axis add: `P_φ P_ψ = P_{φ+ψ}`. Two π/8 rotations make a π/4
rotation (Litinski, §2). -/
theorem rot_mul_rot {P : A} (hP : P * P = 1) (φ ψ : ℝ) :
    rot φ P * rot ψ P = rot (φ + ψ) P := by
  simp only [rot, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP]
  rw [Real.cos_add, Real.sin_add]
  push_cast
  match_scalars <;> iring

/-- `P_{−φ}` is the inverse of `P_φ`. -/
theorem rot_neg_mul_rot {P : A} (hP : P * P = 1) (φ : ℝ) : rot (-φ) P * rot φ P = 1 := by
  rw [rot_mul_rot hP, neg_add_cancel, rot_zero]

theorem rot_mul_rot_neg {P : A} (hP : P * P = 1) (φ : ℝ) : rot φ P * rot (-φ) P = 1 := by
  rw [rot_mul_rot hP, add_neg_cancel, rot_zero]

/-- A π/2 rotation is the Pauli operator itself up to the phase `−i` (Litinski, §2). -/
theorem rot_pi_div_two (P : A) : rot (Real.pi / 2) P = (-Complex.I) • P := by
  simp [rot]

/-- A π rotation is `−1`. -/
theorem rot_pi (P : A) : rot Real.pi P = -1 := by
  simp [rot]

/-- A π/4 rotation is `(1 − iP)/√2`. -/
theorem rot_pi_div_four (P : A) :
    rot (Real.pi / 4) P = ((√2 / 2 : ℝ) : ℂ) • (1 - Complex.I • P) := by
  simp only [rot, Real.cos_pi_div_four, Real.sin_pi_div_four, smul_sub, smul_smul]
  congr 1
  rw [mul_comm]

/-- Rotations about commuting axes commute (Litinski, §2, Fig. 4, first rule). -/
theorem commute_rot_rot {P Q : A} (h : Commute P Q) (φ ψ : ℝ) :
    Commute (rot φ P) (rot ψ Q) := by
  have hP : Commute (rot φ P) Q := ((Commute.one_left Q).smul_left _).sub_left (h.smul_left _)
  exact ((Commute.one_right _).smul_right _).sub_right (hP.smul_right _)

/-- `iPP'` squares to `1` when `P`, `P'` are anticommuting involutions. -/
theorem smul_mul_mul_self {P Q : A} (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : Q * P = -(P * Q)) :
    (Complex.I • (P * Q)) * (Complex.I • (P * Q)) = 1 := by
  have : P * Q * (P * Q) = -1 := by
    rw [← mul_assoc, mul_assoc P Q P, hPQ, mul_neg, neg_mul, ← mul_assoc, hP, one_mul, hQ]
  rw [smul_mul_smul_comm, this, Complex.I_mul_I, neg_one_smul, neg_neg]

/-- **Moving a π/4 rotation past an anticommuting rotation** (Litinski, arXiv:1808.02892v3, §2,
Fig. 4): if `P` and `P'` anticommute, `P'_φ P_{π/4} = P_{π/4} (iPP')_φ`. -/
theorem rot_mul_rot_pi_div_four_of_anticommute {P Q : A} (hP : P * P = 1)
    (hPQ : Q * P = -(P * Q)) (φ : ℝ) :
    rot φ Q * rot (Real.pi / 4) P = rot (Real.pi / 4) P * rot φ (Complex.I • (P * Q)) := by
  simp only [rot, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul, ← mul_assoc, hP, hPQ, smul_neg]
  match_scalars <;> iring

/-- Conjugating a rotation about an anticommuting axis by a π/4 rotation:
`P_{π/4} P'_φ P_{−π/4} = (−iPP')_φ` (Litinski, §2). -/
theorem conj_rot_pi_div_four_of_anticommute {P Q : A} (hP : P * P = 1)
    (hPQ : Q * P = -(P * Q)) (φ : ℝ) :
    rot (Real.pi / 4) P * rot φ Q * rot (-(Real.pi / 4)) P =
      rot φ ((-Complex.I) • (P * Q)) := by
  have hPQP : P * Q * P = -Q := by rw [mul_assoc, hPQ, mul_neg, ← mul_assoc, hP, one_mul]
  simp only [rot, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
    sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hP, hPQ, hPQP, smul_neg,
    smul_sub]
  match_scalars <;> iring

/-- A π/4 rotation conjugates an anticommuting operator `P'` to `−iPP'` (Litinski, §2: the
check `P_{π/4} P' P_{π/4}^† = −iPP'`). -/
theorem conj_pi_div_four_of_anticommute {P Q : A} (hP : P * P = 1)
    (hPQ : Q * P = -(P * Q)) :
    rot (Real.pi / 4) P * Q * rot (-(Real.pi / 4)) P = (-Complex.I) • (P * Q) := by
  have hPQP : P * Q * P = -Q := by rw [mul_assoc, hPQ, mul_neg, ← mul_assoc, hP, one_mul]
  simp only [rot, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
    sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hPQ, hPQP, smul_neg,
    smul_sub]
  match_scalars <;> iring

/-- A π/4 rotation commutes with an operator commuting with its axis. -/
theorem conj_pi_div_four_of_commute {P Q : A} (hP : P * P = 1) (h : Commute P Q) :
    rot (Real.pi / 4) P * Q * rot (-(Real.pi / 4)) P = Q := by
  have hc : Commute (rot (Real.pi / 4) P) Q := by
    unfold rot
    exact ((Commute.one_left Q).smul_left _).sub_left (h.smul_left _)
  rw [hc.eq, mul_assoc, rot_mul_rot_neg hP, mul_one]

/-- Conjugation by a unitary carries rotations to rotations: `U P_φ U† = (U P U†)_φ`
(Clifford gates act on Pauli product rotations by acting on the axis; Litinski, §2). -/
theorem conj_rot {U V : A} (hUV : U * V = 1) (φ : ℝ) (P : A) :
    U * rot φ P * V = rot φ (U * P * V) := by
  simp only [rot, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hUV]

/-- **Pauli frame, commuting case.** An involution `Q` commuting with `P` fixes `P_φ`. -/
theorem conj_rot_of_commute {P Q : A} (hQ : Q * Q = 1) (h : Commute P Q) (φ : ℝ) :
    Q * rot φ P * Q = rot φ P := by
  rw [conj_rot hQ, ← h.eq, mul_assoc, hQ, mul_one]

/-- **Pauli frame, anticommuting case.** An involution `Q` anticommuting with `P` conjugates
`P_φ` into `P_{−φ}` (Litinski, §5: teleportation through a π/8 layer turns `P_{π/8}` into
`P_{±π/8}`). -/
theorem conj_rot_of_anticommute {P Q : A} (hQ : Q * Q = 1) (h : Q * P = -(P * Q)) (φ : ℝ) :
    Q * rot φ P * Q = rot (-φ) P := by
  rw [conj_rot hQ, h, neg_mul, mul_assoc, hQ, mul_one]
  simp [rot]

end Ring

/-! ### Multi-controlled Pauli gates -/

section MultiControlled

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {κ : Type*} [Fintype κ]

/-- The multi-controlled Pauli gate `C(P_1, …, P_m) = 1 − 2 ∏_j (1 − P_j)/2`: it applies `−1`
on the joint `−1` eigenspace of all `P_j` and the identity elsewhere. For `m = 2` and
`P_1 = Z_c` this is the gate controlled by qubit `c` applying `P_2` (Litinski,
arXiv:1808.02892v3, §2 Fig. 1 and §6.1). -/
noncomputable def multiControlled (P : κ → A) : A :=
  1 - (2 : ℂ) • ∏ j, ((1 / 2 : ℂ) • (1 - P j))

private theorem sgn_mul_self (b : Bool) : F2.boolSpin ℂ b * F2.boolSpin ℂ b = 1 := by
  cases b <;> simp [F2.boolSpin]

/-- The joint eigenprojector `∏_j (1 + ε_j P_j)/2`. -/
private noncomputable def eproj (P : κ → A) (ε : κ → Bool) : A :=
  ∏ j, ((1 / 2 : ℂ) • (1 + F2.boolSpin ℂ (ε j) • P j))

private theorem sum_eproj [DecidableEq κ] (P : κ → A) : ∑ ε : κ → Bool, eproj P ε = 1 := by
  unfold eproj
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦ (1 / 2 : ℂ) • (1 + F2.boolSpin ℂ b • P j))]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [F2.boolSpin, ite_true, Bool.false_eq_true, ite_false, one_smul, neg_smul, ← smul_add]
  rw [show (1 : A) + P j + (1 + -P j) = (2 : ℂ) • 1 by rw [two_smul]; abel, smul_smul]
  norm_num

private theorem mul_eproj {P : κ → A} (hP : ∀ j, P j * P j = 1) (ε : κ → Bool) (j : κ) :
    P j * eproj P ε = F2.boolSpin ℂ (ε j) • eproj P ε := by
  classical
  unfold eproj
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc, ← smul_mul_assoc]
  congr 1
  have hj := hP j
  cases ε j <;> simp only [F2.boolSpin, ite_true, ite_false, Bool.false_eq_true, neg_smul, one_smul,
    mul_smul_comm, mul_add, mul_one, mul_neg, hj, smul_add, smul_neg] <;> module

private theorem prod_mul_eq_smul {ι : Type*} (s : Finset ι) (x : ι → A) (c : ι → ℂ) (E : A)
    (h : ∀ i ∈ s, x i * E = c i • E) : (∏ i ∈ s, x i) * E = (∏ i ∈ s, c i) • E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_assoc,
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi), mul_smul_comm,
      h a (Finset.mem_insert_self a s), smul_smul, mul_comm]

private theorem rot_mul_eproj {P : κ → A} (hP : ∀ j, P j * P j = 1) (ε : κ → Bool)
    (S : Finset κ) (φ : ℝ) :
    rot φ (∏ j ∈ S, P j) * eproj P ε =
      ((Real.cos φ : ℂ) - Complex.I * Real.sin φ * ∏ j ∈ S, F2.boolSpin ℂ (ε j)) • eproj P ε := by
  rw [rot, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
    prod_mul_eq_smul S P (fun j ↦ F2.boolSpin ℂ (ε j)) _ fun j _ ↦ mul_eproj hP ε j, smul_smul,
      sub_smul,
    mul_assoc]

/-- `cos φ − i sin φ χ = exp(−iφχ)` for a sign `χ = ±1`. -/
private theorem cos_sub_sin_mul_eq_exp {χ : ℂ} (hχ : χ = 1 ∨ χ = -1) (φ : ℝ) :
    (Real.cos φ : ℂ) - Complex.I * Real.sin φ * χ = Complex.exp (-(Complex.I * φ * χ)) := by
  rcases hχ with rfl | rfl
  · rw [show -(Complex.I * φ * 1) = (-(φ : ℂ)) * Complex.I by ring, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
    ring
  · rw [show -(Complex.I * φ * -1) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
    push_cast
    ring

omit [Fintype κ] in
private theorem prod_sgn_eq (ε : κ → Bool) (S : Finset κ) :
    ∏ j ∈ S, F2.boolSpin ℂ (ε j) = 1 ∨ ∏ j ∈ S, F2.boolSpin ℂ (ε j) = -1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rcases ih with ih | ih <;> rw [Finset.prod_insert ha, ih] <;> cases ε a <;> simp [F2.boolSpin]

/-- The scalar identity behind `multiControlled_eq_prod_rot`, on one joint eigenspace. -/
private theorem scalar_identity [DecidableEq κ] (ε : κ → Bool) :
    Complex.exp (Complex.I * (Real.pi / 2 ^ Fintype.card κ : ℝ)) *
        ∏ S ∈ (Finset.univ : Finset κ).powerset.erase ∅,
          ((Real.cos ((-1) ^ (S.card + 1) * (Real.pi / 2 ^ Fintype.card κ)) : ℂ) -
            Complex.I * Real.sin ((-1) ^ (S.card + 1) * (Real.pi / 2 ^ Fintype.card κ)) *
              ∏ j ∈ S, F2.boolSpin ℂ (ε j)) =
      1 - 2 * ∏ j, ((1 / 2 : ℂ) * (1 - F2.boolSpin ℂ (ε j))) := by
  set ω : ℝ := Real.pi / 2 ^ Fintype.card κ with hω
  -- each factor is an exponential
  rw [Finset.prod_congr rfl fun S _ ↦ cos_sub_sin_mul_eq_exp (prod_sgn_eq ε S) _,
    ← Complex.exp_sum, ← Complex.exp_add]
  -- the exponent
  have hsum : ∑ S ∈ (Finset.univ : Finset κ).powerset.erase ∅,
      -(Complex.I * ((((-1) ^ (S.card + 1) * ω : ℝ)) : ℂ) * ∏ j ∈ S, F2.boolSpin ℂ (ε j)) =
        Complex.I * ω * (∏ j, (1 - F2.boolSpin ℂ (ε j)) - 1) := by
    have h1 : ∀ S : Finset κ, -(Complex.I * ((((-1) ^ (S.card + 1) * ω : ℝ)) : ℂ) *
        ∏ j ∈ S, F2.boolSpin ℂ (ε j)) = Complex.I * ω * ∏ j ∈ S, (-F2.boolSpin ℂ (ε j)) :=
          fun S ↦ by
      rw [Finset.prod_neg]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun S _ ↦ h1 S, ← Finset.mul_sum]
    congr 1
    have h2 := Finset.prod_one_add (f := fun j ↦ -F2.boolSpin ℂ (ε j)) (Finset.univ : Finset κ)
    rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset _), Finset.prod_empty] at h2
    simp only [← sub_eq_add_neg] at h2
    rw [h2]
    ring
  rw [hsum]
  -- the product `∏ (1 - sgn)` is `0` or `2^m`
  by_cases hall : ∀ j, ε j = false
  · have hp : ∏ j, (1 - F2.boolSpin ℂ (ε j)) = (2 : ℂ) ^ Fintype.card κ := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ (2 : ℂ)) fun j _ ↦ by rw [hall j,
        F2.boolSpin]; norm_num,
        Finset.prod_const, Finset.card_univ]
    have hq : ∏ j, ((1 / 2 : ℂ) * (1 - F2.boolSpin ℂ (ε j))) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by rw [hall j, F2.boolSpin]; norm_num
    rw [hp, hq, hω]
    have h2 : (2 : ℂ) ^ Fintype.card κ ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [show Complex.I * ((Real.pi / 2 ^ Fintype.card κ : ℝ) : ℂ) + Complex.I *
        ((Real.pi / 2 ^ Fintype.card κ : ℝ) : ℂ) * (2 ^ Fintype.card κ - 1) =
        Real.pi * Complex.I by push_cast; field_simp; ring, Complex.exp_pi_mul_I]
    norm_num
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have hj : ε j₀ = true := by simpa using hj₀
    have hp : ∏ j, (1 - F2.boolSpin ℂ (ε j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj, F2.boolSpin]; norm_num)
    have hq : ∏ j, ((1 / 2 : ℂ) * (1 - F2.boolSpin ℂ (ε j))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [hj, F2.boolSpin]; norm_num)
    rw [hp, hq]
    rw [show Complex.I * (ω : ℂ) + Complex.I * ω * (0 - 1) = 0 by ring, Complex.exp_zero]
    norm_num

/-- **Multi-controlled Pauli gates as Pauli product rotations** (Litinski, arXiv:1808.02892v3,
§6.1, Figs. 27–28, corrected). For commuting involutions `P_1, …, P_m` (here: elements of a
commutative algebra with `P_j² = 1`; commuting matrices generate such an algebra),
`C(P_1, …, P_m) = e^{iπ/2^m} ∏_{∅ ≠ S ⊆ [m]} (P_S)_{(−1)^{|S|+1} π/2^m}`
with `P_S = ∏_{j ∈ S} P_j`. The proof evaluates both sides on the joint eigenprojectors
`∏_j (1 ± P_j)/2`, which sum to `1`.

**Correction (Litinski §6.1):** with `n` controls there are `m = n + 1` factors, so the gate takes
`2^{n+1} − 1` rotations by `π/2^{n+1}`, not `2^n − 1` rotations by `π/2^n`. -/
theorem multiControlled_eq_prod_rot [DecidableEq κ] (P : κ → A) (hP : ∀ j, P j * P j = 1) :
    multiControlled P =
      Complex.exp (Complex.I * (Real.pi / 2 ^ Fintype.card κ : ℝ)) •
        ∏ S ∈ (Finset.univ : Finset κ).powerset.erase ∅,
          rot ((-1) ^ (S.card + 1) * (Real.pi / 2 ^ Fintype.card κ)) (∏ j ∈ S, P j) := by
  have key : ∀ ε : κ → Bool, multiControlled P * eproj P ε =
      (Complex.exp (Complex.I * (Real.pi / 2 ^ Fintype.card κ : ℝ)) •
        ∏ S ∈ (Finset.univ : Finset κ).powerset.erase ∅,
          rot ((-1) ^ (S.card + 1) * (Real.pi / 2 ^ Fintype.card κ)) (∏ j ∈ S, P j)) *
        eproj P ε := by
    intro ε
    have hL : multiControlled P * eproj P ε =
        (1 - 2 * ∏ j, ((1 / 2 : ℂ) * (1 - F2.boolSpin ℂ (ε j)))) • eproj P ε := by
      rw [multiControlled, sub_mul, one_mul, smul_mul_assoc,
        prod_mul_eq_smul _ _ (fun j ↦ (1 / 2 : ℂ) * (1 - F2.boolSpin ℂ (ε j))) _ fun j _ ↦ by
          rw [smul_mul_assoc, sub_mul, one_mul, mul_eproj hP]; module,
        smul_smul, sub_smul, one_smul]
    rw [hL, smul_mul_assoc,
      prod_mul_eq_smul _ _ _ _ fun S _ ↦ rot_mul_eproj hP ε S _, smul_smul,
      scalar_identity ε]
  calc multiControlled P = multiControlled P * ∑ ε, eproj P ε := by rw [sum_eproj, mul_one]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun ε _ ↦ key ε, ← Finset.mul_sum, sum_eproj,
        mul_one]

/-- The number of rotations in `multiControlled_eq_prod_rot` is `2^m − 1`. -/
theorem card_rotations [DecidableEq κ] : ((Finset.univ : Finset κ).powerset.erase ∅).card =
    2 ^ Fintype.card κ - 1 := by
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    Finset.card_univ]

end MultiControlled

/-! ### Pauli matrices -/

section Pauli

open Pauli UniversalityPauliRotation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Litinski's rotation `P_φ = exp(−iφP)` is the library's `pauliRot (−φ) P = exp(i(−φ)P)`. -/
theorem rot_toMatrix_eq_pauliRot (φ : ℝ) (P : Pauli ι) :
    rot φ (toMatrix P) = pauliRot (-φ) P := by
  simp only [rot, pauliRot, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg,
    sub_eq_add_neg, Algebra.smul_def]
  simp [Algebra.algebraMap_eq_smul_one]

/-- A Hermitian Pauli matrix is an involution. -/
theorem toMatrix_mul_self {P : Pauli ι} (hP : P.IsHermitian) : toMatrix P * toMatrix P = 1 :=
  toMatrix_mul_self_of_isHermitian hP

/-- **π/4 rotations are Clifford gates** (Litinski, §2): `P_{π/4}` conjugates every Pauli
operator to a Pauli operator, by `conj_pi_div_four_of_commute` and
`conj_pi_div_four_of_anticommute`. -/
theorem rot_pi_div_four_mem_clifford {P : Pauli ι} (hP : P.IsHermitian) :
    (⟨rot (Real.pi / 4) (toMatrix P), by
        rw [rot_toMatrix_eq_pauliRot]; exact pauliRot_mem_unitaryGroup hP _⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
  have hP2 := toMatrix_mul_self hP
  have hstar : (rot (Real.pi / 4) (toMatrix P))ᴴ = rot (-(Real.pi / 4)) (toMatrix P) := by
    have hh : (toMatrix P)ᴴ = toMatrix P := (isHermitian_toMatrix_iff.mpr hP).eq
    simp [rot, conjTranspose_sub, conjTranspose_smul, hh, Real.sin_neg, Real.cos_neg]
  rw [Clifford.mem_iff]
  intro Q
  simp only
  rw [hstar]
  rcases commute_or_mul_eq_neg_mul P Q with h | h
  · exact ⟨Q, conj_pi_div_four_of_commute hP2 (h.map toMatrix)⟩
  · refine ⟨scalar 3 * (P * Q), ?_⟩
    have hQP : Q * P = -(P * Q) := by rw [h, neg_neg]
    have h' : toMatrix Q * toMatrix P = -(toMatrix P * toMatrix Q) := by
      rw [← map_mul, ← map_mul, ← toMatrix_neg, hQP]
    rw [conj_pi_div_four_of_anticommute hP2 h', map_mul, map_mul, toMatrix_scalar,
      smul_mul_assoc, one_mul]
    congr 1
    rw [show (3 : ZMod 4).val = 3 from rfl, Complex.I_pow_three]

/-- **π/8 rotations are not Clifford gates** (Litinski, §2): for a Hermitian Pauli operator `P`
that is not a phase, `P_{π/8}` is not in the Clifford group. -/
theorem rot_pi_div_eight_notMem_clifford {P : Pauli ι} (hP : P.IsHermitian)
    (hP0 : P.toSymp ≠ 0) :
    (⟨rot (Real.pi / 8) (toMatrix P), by
        rw [rot_toMatrix_eq_pauliRot]; exact pauliRot_mem_unitaryGroup hP _⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∉ Clifford ι := by
  have h := pauliRot_notMem_clifford hP hP0 (θ := -(Real.pi / 8)) fun k hk ↦ by
    have : (8 : ℝ) * (-(Real.pi / 8)) = 8 * (k * (Real.pi / 4)) := by rw [hk]
    have hk2 : (2 * k + 1 : ℝ) * Real.pi = 0 := by linarith
    have hk3 : (2 * k + 1 : ℝ) = 0 := by
      rcases mul_eq_zero.mp hk2 with h | h
      · exact h
      · exact absurd h Real.pi_ne_zero
    have : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast hk3
    omega
  convert h using 2
  exact Subtype.ext (rot_toMatrix_eq_pauliRot _ _)

private theorem F2_facts : (1 : F2) + 1 = 0 ∧ ZMod.val (1 : F2) = 1 ∧ ZMod.val (0 : F2) = 0 ∧
    (0 : F2) + 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩

/-- `Z X = i Y` for the one-qubit Pauli matrices. -/
theorem pauliZ_mul_pauliX : Universality.pauliZ * Universality.pauliX =
    Complex.I • Universality.pauliY := by
  ext a b
  rw [Matrix.mul_apply, F2.sum_eq, Matrix.smul_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Universality.pauliZ, Universality.pauliX, Universality.pauliY, F2_facts]

/-- `X` and `Z` anticommute. -/
theorem pauliX_mul_pauliZ : Universality.pauliX * Universality.pauliZ =
    -(Universality.pauliZ * Universality.pauliX) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.mul_apply, F2.sum_eq, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Universality.pauliZ, Universality.pauliX, F2_facts]

theorem pauliZ_mul_pauliZ : Universality.pauliZ * Universality.pauliZ = 1 := by
  ext a b
  rw [Matrix.mul_apply, F2.sum_eq]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [Universality.pauliZ, F2_facts]

/-- **`Y_{π/4} = Z_{π/4} X_{π/4} Z_{−π/4}`** (Litinski, arXiv:1808.02892v3, §2: a `Y` rotation is
an `X` rotation conjugated by a `Z` rotation). -/
theorem rot_pi_div_four_pauliY :
    rot (Real.pi / 4) Universality.pauliY =
      rot (Real.pi / 4) Universality.pauliZ * rot (Real.pi / 4) Universality.pauliX *
        rot (-(Real.pi / 4)) Universality.pauliZ := by
  rw [conj_rot_pi_div_four_of_anticommute pauliZ_mul_pauliZ pauliX_mul_pauliZ, pauliZ_mul_pauliX,
    smul_smul]
  simp

end Pauli

end PauliRotationCalculus
