/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Teleportation.PauliProductInjection
import FTQCLean.FT.Synthesis.Universality.CliffordT

/-!
# Litinski's normal form of Clifford+T circuits

Litinski compiles every circuit of Clifford gates and `T` gates followed by single-qubit `Z`
measurements into a sequence of `t` π/8 Pauli product rotations (`t` the number of `T` gates)
followed by measurements of Pauli products: every Clifford gate is commuted past the later
rotations, which turns a rotation `P_{π/8}` into `(C† P C)_{π/8}`, and the Clifford gates
collected at the end are absorbed into the final measurements, turning the measurement of `Z_i`
into the measurement of `C† Z_i C`.

The commutation step is a statement about any ring with an involution: a circuit is a list of
gates, each either a unitary `U` ("Clifford gate") or a rotation `P_φ = cos φ − i sin φ P`, and
the circuit equals `C · ∏_j (C_j^† P_j C_j)_{φ_j}`, where `C` is the product of all the
unitaries and `C_j` the product of the unitaries applied before the `j`-th rotation
(`eval_eq_cliffordPart_mul_rotProd`). It is then specialized to Pauli matrices and the
Clifford group: every rotation axis stays a Hermitian Pauli operator, the measured operators
`C† Z_i C` are commuting Hermitian Pauli operators, and the post-measurement vectors and their
probabilities agree (`litinski_normal_form`). Every Clifford unitary is itself a product of π/4
Pauli product rotations up to a phase (`FTQCLean.FT.Gadget.Teleportation.CliffordPauliRotations`).

Measurements: a sequential measurement of the operators `M i`, `i ∈ l`, with outcomes
`(−1)^{x_i}`, applies the product of the projectors `(1 + (−1)^{x_i} M_i)/2`
(`PauliProductInjection.eigProj`), the first element of `l` measured last. The probability of
the outcomes is the squared norm of the resulting vector.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3, §2
("Pauli product rotations", Fig. 2 and the paragraph on commuting Clifford gates to the end
of the circuit). Convention: Litinski's `P_φ = exp(−iφP) = PauliRotationCalculus.rot φ P`;
`T = Z_{π/8}` (`rot_toMatrix_Z`).

## Main definitions

* `LitinskiNormalForm.gateOp`: the operator of a gate, an element of `A ⊕ ℝ × A`: a unitary, or
  the angle and axis of a rotation `P_φ` in a ring `A`.
* `LitinskiNormalForm.eval`: the product of the gates of a circuit, in time order.
* `LitinskiNormalForm.cliffordPart`, `LitinskiNormalForm.axesFrom`, `LitinskiNormalForm.rotProd`:
  the Clifford part, the conjugated rotations, and their product.
* `LitinskiNormalForm.measProj`: the operator of a sequence of measurements.

## Main statements

* `eval_eq_cliffordPart_mul_rotProd`: a circuit equals its Clifford part times the product of
  its conjugated rotations, which have the same angles (`map_fst_axesFrom`).
* `measProj_mul_unitary`: absorbing a unitary into the final measurements.
* `litinski_normal_form`: the normal form for circuits of Clifford gates and rotations about
  Hermitian Pauli axes, with `Z` measurements.
* `litinski_normal_form_cliffordT`: for Clifford+T circuits, `t` π/8 rotations.
* `litinski_normal_form_cliffordTGate`: for a list of the gates `H`, `T`, `CNOT`
  (`CliffordTGate`).
-/

open Matrix

namespace LitinskiNormalForm

open PauliRotationCalculus PauliProductInjection

/-! ### Circuits in a ring with an involution -/

section Generic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The operator of a gate: a gate is either a unitary `U` (a Clifford gate) or a rotation
`P_φ`, given by the pair `(φ, P)`. -/
noncomputable def gateOp : A ⊕ ℝ × A → A
  | .inl U => U
  | .inr p => rot p.1 p.2

/-- The operator of a circuit, the gates listed in time order: the first gate acts first. -/
noncomputable def eval : List (A ⊕ ℝ × A) → A
  | [] => 1
  | g :: c => eval c * gateOp g

/-- The product of the Clifford gates of a circuit, in time order. -/
def cliffordPart : List (A ⊕ ℝ × A) → A
  | [] => 1
  | .inl U :: c => cliffordPart c * U
  | .inr _ :: c => cliffordPart c

/-- The rotations of a circuit with their axes conjugated by the Clifford gates applied before
them, starting from the frame `C`: the rotation `P_φ` after the Clifford gates `C'` becomes
`(C'^† P C')_φ`. -/
def axesFrom : A → List (A ⊕ ℝ × A) → List (ℝ × A)
  | _, [] => []
  | C, .inl U :: c => axesFrom (U * C) c
  | C, .inr p :: c => (p.1, star C * p.2 * C) :: axesFrom C c

/-- The angles of the rotations of a circuit, in time order. -/
def angles : List (A ⊕ ℝ × A) → List ℝ
  | [] => []
  | .inl _ :: c => angles c
  | .inr p :: c => p.1 :: angles c

omit [Ring A] [StarRing A] [Algebra ℂ A] in
theorem exists_of_mem_angles {c : List (A ⊕ ℝ × A)} {φ : ℝ} (h : φ ∈ angles c) :
    ∃ P, Sum.inr (φ, P) ∈ c := by
  induction c with
  | nil => simp [angles] at h
  | cons g c ih =>
    cases g with
    | inl U =>
      obtain ⟨P, hP⟩ := ih h
      exact ⟨P, List.mem_cons_of_mem _ hP⟩
    | inr p =>
      obtain ⟨ψ, P⟩ := p
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨P, List.mem_cons_self⟩
      · obtain ⟨P', hP⟩ := ih h
        exact ⟨P', List.mem_cons_of_mem _ hP⟩

/-- The product of a list of rotations, the first acting first. -/
noncomputable def rotProd : List (ℝ × A) → A
  | [] => 1
  | p :: l => rotProd l * rot p.1 p.2

omit [Algebra ℂ A] in
theorem map_fst_axesFrom (C : A) (c : List (A ⊕ ℝ × A)) :
    (axesFrom C c).map Prod.fst = angles c := by
  induction c generalizing C with
  | nil => rfl
  | cons g c ih =>
    cases g with
    | inl U => exact ih _
    | inr p => simp [axesFrom, angles, ih]

omit [Algebra ℂ A] in
theorem length_axesFrom (C : A) (c : List (A ⊕ ℝ × A)) :
    (axesFrom C c).length = (angles c).length := by
  rw [← map_fst_axesFrom C c, List.length_map]

omit [Algebra ℂ A] in
theorem cliffordPart_mem_unitary {c : List (A ⊕ ℝ × A)}
    (hc : ∀ U, Sum.inl U ∈ c → U ∈ unitary A) : cliffordPart c ∈ unitary A := by
  induction c with
  | nil => exact one_mem _
  | cons g c ih =>
    have ih' := ih fun U hU ↦ hc U (List.mem_cons_of_mem _ hU)
    cases g with
    | inl U => exact mul_mem ih' (hc U List.mem_cons_self)
    | inr p => exact ih'

/-- **Commuting the Clifford gates to the end** (Litinski, arXiv:1808.02892v3, §2), with an
initial frame: for a unitary `C`, `U_circ · C = C_part · C · ∏_j (C_j^† P_j C_j)_{φ_j}`. -/
theorem eval_mul_eq {c : List (A ⊕ ℝ × A)} (hc : ∀ U, Sum.inl U ∈ c → U ∈ unitary A)
    {C : A} (hC : C ∈ unitary A) :
    eval c * C = cliffordPart c * C * rotProd (axesFrom C c) := by
  induction c generalizing C with
  | nil => simp [eval, cliffordPart, axesFrom, rotProd]
  | cons g c ih =>
    have hc' : ∀ U, Sum.inl U ∈ c → U ∈ unitary A := fun U hU ↦
      hc U (List.mem_cons_of_mem _ hU)
    cases g with
    | inl U =>
      have hU := hc U List.mem_cons_self
      simp only [eval, cliffordPart, axesFrom, gateOp]
      rw [mul_assoc, ih hc' (mul_mem hU hC), mul_assoc (cliffordPart c) U C]
    | inr p =>
      obtain ⟨φ, P⟩ := p
      simp only [eval, cliffordPart, axesFrom, gateOp, rotProd]
      have h1 : rot φ P * C = C * rot φ (star C * P * C) := by
        rw [← conj_rot (Unitary.star_mul_self_of_mem hC), ← mul_assoc, ← mul_assoc,
          Unitary.mul_star_self_of_mem hC, one_mul]
      rw [mul_assoc, h1, ← mul_assoc, ih hc' hC, mul_assoc]

/-- **Litinski's normal form, algebraic part** (arXiv:1808.02892v3, §2): a circuit of unitaries
and rotations equals the product of its unitaries times the product of its rotations with the
axes conjugated by the unitaries applied before them. The angles are unchanged
(`map_fst_axesFrom`). -/
theorem eval_eq_cliffordPart_mul_rotProd {c : List (A ⊕ ℝ × A)}
    (hc : ∀ U, Sum.inl U ∈ c → U ∈ unitary A) :
    eval c = cliffordPart c * rotProd (axesFrom 1 c) := by
  simpa using eval_mul_eq hc (one_mem (unitary A))

omit [Algebra ℂ A] in
/-- Every conjugated axis is `D^† P D` for a rotation axis `P` of the circuit and an element `D`
of any submonoid containing the frame and the Clifford gates. -/
theorem exists_of_mem_axesFrom (G : Submonoid A) {c : List (A ⊕ ℝ × A)}
    (hc : ∀ U, Sum.inl U ∈ c → U ∈ G) {C : A} (hC : C ∈ G) {p : ℝ × A}
    (hp : p ∈ axesFrom C c) :
    ∃ D ∈ G, ∃ P, Sum.inr (p.1, P) ∈ c ∧ p.2 = star D * P * D := by
  induction c generalizing C with
  | nil => simp [axesFrom] at hp
  | cons g c ih =>
    have hc' : ∀ U, Sum.inl U ∈ c → U ∈ G := fun U hU ↦ hc U (List.mem_cons_of_mem _ hU)
    cases g with
    | inl U =>
      obtain ⟨D, hD, P, hP, h⟩ := ih hc' (mul_mem (hc U List.mem_cons_self) hC) hp
      exact ⟨D, hD, P, List.mem_cons_of_mem _ hP, h⟩
    | inr p =>
      obtain ⟨φ, P⟩ := p
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨C, hC, P, List.mem_cons_self, rfl⟩
      · obtain ⟨D, hD, P', hP', h⟩ := ih hc' hC hp
        exact ⟨D, hD, P', List.mem_cons_of_mem _ hP', h⟩

end Generic

/-! ### Absorbing a unitary into the measurements -/

section Measurement

variable {n : Type} [Fintype n] [DecidableEq n] {κ : Type*}

/-- The operator of a sequence of measurements of the operators `M i`, `i ∈ l`, with outcomes
`(−1)^{x_i}`: the product of the projectors `(1 + (−1)^{x_i} M_i)/2`, the first element of `l`
measured last. -/
noncomputable def measProj (M : κ → Matrix n n ℂ) (l : List κ) (x : κ → F2) : Matrix n n ℂ :=
  (l.map fun i ↦ eigProj (M i) (x i)).prod

theorem eigProj_mul_of_mul_conjTranspose {C : Matrix n n ℂ} (hC : C * Cᴴ = 1)
    (M : Matrix n n ℂ) (a : F2) : eigProj M a * C = C * eigProj (Cᴴ * M * C) a := by
  simp only [eigProj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one,
    ← mul_assoc, hC]

/-- **Absorbing a unitary into the final measurements** (Litinski, arXiv:1808.02892v3, §2):
measuring `M_i` after `C` is `C` after measuring `C† M_i C`. -/
theorem measProj_mul_unitary {C : Matrix n n ℂ} (hC : C * Cᴴ = 1) (M : κ → Matrix n n ℂ)
    (l : List κ) (x : κ → F2) :
    measProj M l x * C = C * measProj (fun i ↦ Cᴴ * M i * C) l x := by
  induction l with
  | nil => simp [measProj]
  | cons i l ih =>
    simp only [measProj, List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_assoc, ih, ← mul_assoc, eigProj_mul_of_mul_conjTranspose hC, mul_assoc]

theorem star_mulVec_dotProduct_of_unitary {C : Matrix n n ℂ} (hC : Cᴴ * C = 1) (v : n → ℂ) :
    star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hC, vecMul_one]

end Measurement

/-! ### Pauli rotations and the Clifford group -/

section Pauli

open Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (ι → F2) (ι → F2) ℂ

variable (ι) in
/-- The Clifford group as a submonoid of the matrices. -/
noncomputable def cliffordSubmonoid : Submonoid Mat :=
  (Clifford ι).toSubmonoid.map (unitary Mat).subtype

theorem mem_cliffordSubmonoid {D : Mat} :
    D ∈ cliffordSubmonoid ι ↔ ∃ U ∈ Clifford ι, (U : Mat) = D := by
  simp [cliffordSubmonoid]

/-- Conjugation by the inverse of a Clifford unitary maps Pauli matrices to Pauli matrices. -/
theorem exists_conjTranspose_mul_toMatrix_mul {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford ι) (P : Pauli ι) :
    ∃ Q : Pauli ι, (U : Mat)ᴴ * toMatrix P * (U : Mat) = toMatrix Q := by
  obtain ⟨Q, hQ⟩ := Clifford.mem_iff.mp (inv_mem hU) P
  refine ⟨Q, ?_⟩
  rw [← hQ]
  have h1 : ((U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Mat) = (U : Mat)ᴴ := rfl
  rw [h1, conjTranspose_conjTranspose]

/-- Conjugation by a unitary keeps involutions involutions. -/
theorem conj_mul_self {D P : Mat} (hD : D * Dᴴ = 1) (hP : P * P = 1) :
    (Dᴴ * P * D) * (Dᴴ * P * D) = 1 := by
  have hD' : Dᴴ * D = 1 := mul_eq_one_comm.mp hD
  calc Dᴴ * P * D * (Dᴴ * P * D) = Dᴴ * P * (D * Dᴴ) * P * D := by simp only [mul_assoc]
    _ = 1 := by rw [hD, mul_one, mul_assoc Dᴴ P P, hP, mul_one, hD']

/-- The conjugate of a Hermitian Pauli matrix by a Clifford unitary is a Hermitian Pauli
matrix. -/
theorem exists_isHermitian_conj {D : Mat} (hD : D ∈ cliffordSubmonoid ι) {P : Pauli ι}
    (hP : P.IsHermitian) :
    ∃ Q : Pauli ι, Q.IsHermitian ∧ star D * toMatrix P * D = toMatrix Q := by
  obtain ⟨U, hU, rfl⟩ := mem_cliffordSubmonoid.mp hD
  obtain ⟨Q, hQ⟩ := exists_conjTranspose_mul_toMatrix_mul hU P
  refine ⟨Q, ?_, hQ⟩
  rw [GenPauli.isHermitian_iff_mul_self]
  apply toMatrix_injective
  rw [map_mul, map_one, ← hQ]
  exact conj_mul_self (Clifford.mul_conjTranspose_self U) (toMatrix_mul_self_of_isHermitian hP)

/-- Litinski's `Z_θ = exp(−iθZ)` on qubit `q` is the library's `R_θ` on qubit `q`; in
particular `Z_{π/8}` is the `T` gate (`Clifford.rot (π/8) q`). -/
theorem rot_toMatrix_Z (θ : ℝ) (q : ι) : rot θ (toMatrix (Z q)) = Clifford.rot θ q := by
  ext t s
  rw [Clifford.rot, Qubit.onSite_apply, rot, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.one_apply,
    toMatrix_Z_apply, Qubit.rot, diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte, implies_true, smul_eq_mul, mul_one]
    rcases F2.eq_zero_or_eq_one (t q) with h | h <;> rw [h]
    · rw [show ((-1 : ℂ) ^ ((0 : F2).val + 1) * θ * Complex.I) = (-θ : ℝ) * Complex.I by
        push_cast; simp, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    · rw [show ((-1 : ℂ) ^ ((1 : F2).val + 1) * θ * Complex.I) = (θ : ℝ) * Complex.I by
        rw [show (1 : F2).val = 1 from rfl]; push_cast; ring, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, show (1 : F2).val = 1 from rfl]
      ring
  · have hjs : t q ≠ s q ∨ ¬ ∀ i ≠ q, t i = s i := by
      by_contra h
      push Not at h
      exact hts (funext fun i ↦ by by_cases hi : i = q; · rw [hi]; exact h.1
                                   exact h.2 i hi)
    simp only [hts, ↓reduceIte, smul_eq_mul, mul_zero, sub_zero]
    rcases hjs with h | h
    · simp [h]
    · simp [h]

/-- **Litinski's normal form** (arXiv:1808.02892v3, §2). Let `c` be a circuit of Clifford
unitaries and rotations `P_φ` about Hermitian Pauli axes on the qubits `ι`, followed by
measurements of `Z_i` for `i` in a list `l` (for instance every qubit once). Then there are a
Clifford unitary `C`, a list `R` of rotations `(Q_j)_{φ_j}` about Hermitian Pauli axes with the
same angles in the same order, and commuting Hermitian Pauli operators `Q'_i = C† Z_i C` such
that the circuit is `C · ∏_j (Q_j)_{φ_j}`, and for every input `ψ` and outcomes `x` the
post-measurement vector of the circuit is `C` times the post-measurement vector of the
rotations followed by measurements of the `Q'_i`; in particular the outcome probabilities
agree. -/
theorem litinski_normal_form (c : List (Mat ⊕ ℝ × Mat))
    (hcl : ∀ U, Sum.inl U ∈ c → U ∈ cliffordSubmonoid ι)
    (hrot : ∀ φ P, Sum.inr (φ, P) ∈ c → ∃ Q : Pauli ι, Q.IsHermitian ∧ toMatrix Q = P) :
    ∃ (C : Matrix.unitaryGroup (ι → F2) ℂ) (R : List (ℝ × Pauli ι)) (Q' : ι → Pauli ι),
      C ∈ Clifford ι ∧ R.map Prod.fst = angles c ∧ (∀ p ∈ R, p.2.IsHermitian) ∧
      (∀ i, (Q' i).IsHermitian) ∧ (∀ i j, Commute (Q' i) (Q' j)) ∧
      (∀ i, toMatrix (Q' i) = (C : Mat)ᴴ * toMatrix (Z i) * (C : Mat)) ∧
      eval c = (C : Mat) * rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) ∧
      ∀ (l : List ι) (x : ι → F2) (ψ : (ι → F2) → ℂ),
        measProj (fun i ↦ toMatrix (Z i)) l x *ᵥ (eval c *ᵥ ψ) =
            (C : Mat) *ᵥ (measProj (fun i ↦ toMatrix (Q' i)) l x *ᵥ
              (rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) *ᵥ ψ)) ∧
          star (measProj (fun i ↦ toMatrix (Z i)) l x *ᵥ (eval c *ᵥ ψ)) ⬝ᵥ
              (measProj (fun i ↦ toMatrix (Z i)) l x *ᵥ (eval c *ᵥ ψ)) =
            star (measProj (fun i ↦ toMatrix (Q' i)) l x *ᵥ
                (rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) *ᵥ ψ)) ⬝ᵥ
              (measProj (fun i ↦ toMatrix (Q' i)) l x *ᵥ
                (rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) *ᵥ ψ)) := by
  classical
  have hcu : ∀ U, Sum.inl U ∈ c → U ∈ unitary Mat := fun U hU ↦ by
    obtain ⟨V, -, rfl⟩ := mem_cliffordSubmonoid.mp (hcl U hU)
    exact V.property
  -- the Clifford part
  obtain ⟨C, hC, hCeq⟩ := mem_cliffordSubmonoid.mp
    (show cliffordPart c ∈ cliffordSubmonoid ι by
      induction c with
      | nil => exact one_mem _
      | cons g c ih =>
        have ih' := ih (fun U hU ↦ hcl U (List.mem_cons_of_mem _ hU))
          (fun φ P h ↦ hrot φ P (List.mem_cons_of_mem _ h))
          (fun U hU ↦ hcu U (List.mem_cons_of_mem _ hU))
        cases g with
        | inl U => exact mul_mem ih' (hcl U List.mem_cons_self)
        | inr p => exact ih')
  -- the rotation axes are Hermitian Pauli matrices
  have hax : ∀ p ∈ axesFrom (1 : Mat) c, ∃ Q : Pauli ι, Q.IsHermitian ∧ p.2 = toMatrix Q := by
    intro p hp
    obtain ⟨D, hD, P, hP, h⟩ := exists_of_mem_axesFrom (cliffordSubmonoid ι) hcl (one_mem _) hp
    obtain ⟨Q₀, hQ₀, rfl⟩ := hrot _ P hP
    obtain ⟨Q, hQ, hQe⟩ := exists_isHermitian_conj hD hQ₀
    exact ⟨Q, hQ, h.trans hQe⟩
  choose! f hf hfe using hax
  set R : List (ℝ × Pauli ι) := (axesFrom (1 : Mat) c).attach.map fun p ↦ (p.val.1, f p.val)
    with hR
  have hRmap : R.map (fun p ↦ (p.1, toMatrix p.2)) = axesFrom (1 : Mat) c := by
    rw [hR, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val (axesFrom (1 : Mat) c)]
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [Function.comp_apply]
    rw [← hfe p.val p.property]
  -- the measured operators
  have hQ' : ∀ i, ∃ Q : Pauli ι, Q.IsHermitian ∧
      star (C : Mat) * toMatrix (Z i) * (C : Mat) = toMatrix Q := fun i ↦
    exists_isHermitian_conj (mem_cliffordSubmonoid.mpr ⟨C, hC, rfl⟩) (isHermitian_Z i)
  choose Q' hQ'h hQ'e using hQ'
  have hCC : (C : Mat) * (C : Mat)ᴴ = 1 := Clifford.mul_conjTranspose_self C
  have hCC' : (C : Mat)ᴴ * (C : Mat) = 1 := Clifford.conjTranspose_mul_self C
  have heval : eval c = (C : Mat) * rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) := by
    rw [hRmap, eval_eq_cliffordPart_mul_rotProd hcu, hCeq]
  refine ⟨C, R, Q', hC, ?_, fun p hp ↦ ?_, hQ'h, fun i j ↦ ?_, fun i ↦ (hQ'e i).symm, heval,
    fun l x ψ ↦ ?_⟩
  · have hfst : R.map Prod.fst = (R.map fun p ↦ (p.1, toMatrix p.2)).map Prod.fst := by
      simp [List.map_map, Function.comp_def]
    rw [hfst, hRmap, map_fst_axesFrom]
  · rw [hR, List.mem_map] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact hf q.val q.property
  · have hZ : toMatrix (Z i : Pauli ι) * toMatrix (Z j) = toMatrix (Z j) * toMatrix (Z i) := by
      rw [← map_mul, ← map_mul, GenPauli.Z_def, GenPauli.Z_def, ← GenPauli.ofZ_add,
        ← GenPauli.ofZ_add, add_comm]
    change Q' i * Q' j = Q' j * Q' i
    apply toMatrix_injective
    rw [map_mul, map_mul, ← hQ'e, ← hQ'e]
    calc star (C : Mat) * toMatrix (Z i) * C * (star (C : Mat) * toMatrix (Z j) * C) =
        star (C : Mat) * (toMatrix (Z i) * toMatrix (Z j)) * C := by
          simp only [mul_assoc]; rw [← mul_assoc (C : Mat), star_eq_conjTranspose, hCC, one_mul]
      _ = star (C : Mat) * toMatrix (Z j) * C * (star (C : Mat) * toMatrix (Z i) * C) := by
          rw [hZ]; simp only [mul_assoc]
          rw [← mul_assoc (C : Mat), star_eq_conjTranspose, hCC, one_mul]
  · have hM : measProj (fun i ↦ toMatrix (Z i)) l x * (C : Mat) =
        (C : Mat) * measProj (fun i ↦ toMatrix (Q' i)) l x := by
      rw [measProj_mul_unitary hCC]
      congr 2
      funext i
      exact hQ'e i
    have hv : measProj (fun i ↦ toMatrix (Z i)) l x *ᵥ (eval c *ᵥ ψ) =
        (C : Mat) *ᵥ (measProj (fun i ↦ toMatrix (Q' i)) l x *ᵥ
          (rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) *ᵥ ψ)) := by
      rw [heval, mulVec_mulVec, ← mul_assoc, hM, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    exact ⟨hv, by rw [hv, star_mulVec_dotProduct_of_unitary hCC']⟩

/-- **Litinski's normal form for Clifford+T circuits** (arXiv:1808.02892v3, §2). A circuit of
Clifford unitaries and `t` gates `T = Z_{π/8}` on single qubits (`rot_toMatrix_Z`), followed by
measurements of `Z_i`, equals a Clifford unitary `C` times `t` π/8 rotations about Hermitian
Pauli axes, and its post-measurement vectors and outcome probabilities are those of the `t`
rotations followed by measurements of the commuting Hermitian Pauli operators `C† Z_i C`, up to
the final unitary `C`. -/
theorem litinski_normal_form_cliffordT (c : List (Mat ⊕ ℝ × Mat))
    (hcl : ∀ U, Sum.inl U ∈ c → U ∈ cliffordSubmonoid ι)
    (hT : ∀ φ P, Sum.inr (φ, P) ∈ c → φ = Real.pi / 8 ∧ ∃ q, P = toMatrix (Z q)) :
    ∃ (C : Matrix.unitaryGroup (ι → F2) ℂ) (R : List (ℝ × Pauli ι)) (Q' : ι → Pauli ι),
      C ∈ Clifford ι ∧ R.length = (angles c).length ∧
      (∀ p ∈ R, p.1 = Real.pi / 8 ∧ p.2.IsHermitian) ∧
      (∀ i, (Q' i).IsHermitian) ∧ (∀ i j, Commute (Q' i) (Q' j)) ∧
      (∀ i, toMatrix (Q' i) = (C : Mat)ᴴ * toMatrix (Z i) * (C : Mat)) ∧
      eval c = (C : Mat) * rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) ∧
      ∀ (l : List ι) (x : ι → F2) (ψ : (ι → F2) → ℂ),
        measProj (fun i ↦ toMatrix (Z i)) l x *ᵥ (eval c *ᵥ ψ) =
            (C : Mat) *ᵥ (measProj (fun i ↦ toMatrix (Q' i)) l x *ᵥ
              (rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) *ᵥ ψ)) ∧
          star (measProj (fun i ↦ toMatrix (Z i)) l x *ᵥ (eval c *ᵥ ψ)) ⬝ᵥ
              (measProj (fun i ↦ toMatrix (Z i)) l x *ᵥ (eval c *ᵥ ψ)) =
            star (measProj (fun i ↦ toMatrix (Q' i)) l x *ᵥ
                (rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) *ᵥ ψ)) ⬝ᵥ
              (measProj (fun i ↦ toMatrix (Q' i)) l x *ᵥ
                (rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) *ᵥ ψ)) := by
  obtain ⟨C, R, Q', hC, hang, hR, hQh, hQc, hQe, heval, hmeas⟩ :=
    litinski_normal_form c hcl fun φ P h ↦ by
      obtain ⟨-, q, rfl⟩ := hT φ P h
      exact ⟨Z q, isHermitian_Z q, rfl⟩
  refine ⟨C, R, Q', hC, by rw [← hang, List.length_map], fun p hp ↦ ⟨?_, hR p hp⟩, hQh, hQc,
    hQe, heval, hmeas⟩
  have h1 : p.1 ∈ angles c := hang ▸ List.mem_map_of_mem hp
  obtain ⟨P, hP⟩ := exists_of_mem_angles h1
  exact (hT _ P hP).1

/-- The gates `H`, `T`, `CNOT` as unitaries and rotations: `T = Z_{π/8}`, the other two are
Clifford unitaries. -/
noncomputable def ofCliffordT : Universality.CliffordTGate ι → Mat ⊕ ℝ × Mat
  | .H j => .inl (Clifford.hadamard j)
  | .T j => .inr (Real.pi / 8, toMatrix (Z j))
  | .CNOT c t _ => .inl (Clifford.cnot c t)

/-- `ofCliffordT` does not change the matrix of a gate. -/
theorem gateOp_ofCliffordT (g : Universality.CliffordTGate ι) :
    gateOp (ofCliffordT g) = g.toMatrix := by
  cases g with
  | H j => rfl
  | T j => exact rot_toMatrix_Z _ j
  | CNOT c t h => rfl

/-- **Litinski's normal form for circuits of the gates `H`, `T`, `CNOT`** (arXiv:1808.02892v3,
§2): the circuit equals a Clifford unitary times as many `π/8` rotations about Hermitian Pauli
axes as it has `T` gates, and measuring every `Z_i` after the circuit is, up to the Clifford
unitary, measuring commuting Hermitian Pauli operators after the rotations. -/
theorem litinski_normal_form_cliffordTGate (c : List (Universality.CliffordTGate ι)) :
    ∃ (C : Matrix.unitaryGroup (ι → F2) ℂ) (R : List (ℝ × Pauli ι)) (Q' : ι → Pauli ι),
      C ∈ Clifford ι ∧ R.length = (angles (c.map ofCliffordT)).length ∧
      (∀ p ∈ R, p.1 = Real.pi / 8 ∧ p.2.IsHermitian) ∧
      (∀ i, (Q' i).IsHermitian) ∧ (∀ i j, Commute (Q' i) (Q' j)) ∧
      (∀ i, toMatrix (Q' i) = (C : Mat)ᴴ * toMatrix (Z i) * (C : Mat)) ∧
      eval (c.map ofCliffordT) = (C : Mat) * rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) ∧
      ∀ (l : List ι) (x : ι → F2) (ψ : (ι → F2) → ℂ),
        measProj (fun i ↦ toMatrix (Z i)) l x *ᵥ (eval (c.map ofCliffordT) *ᵥ ψ) =
          (C : Mat) *ᵥ (measProj (fun i ↦ toMatrix (Q' i)) l x *ᵥ
            (rotProd (R.map fun p ↦ (p.1, toMatrix p.2)) *ᵥ ψ)) := by
  obtain ⟨C, R, Q', hC, hang, hR, hQh, hQc, hQe, heval, hmeas⟩ :=
    litinski_normal_form_cliffordT (c.map ofCliffordT) (fun U hU ↦ by
      obtain ⟨g, -, hg⟩ := List.mem_map.mp hU
      cases g with
      | H j =>
        obtain rfl := Sum.inl.inj hg
        exact mem_cliffordSubmonoid.mpr ⟨_, Clifford.hadamard_mem_clifford j, rfl⟩
      | T j => exact absurd hg Sum.inr_ne_inl
      | CNOT a b h =>
        obtain rfl := Sum.inl.inj hg
        exact mem_cliffordSubmonoid.mpr ⟨⟨_, Clifford.cnot_mem_unitaryGroup h⟩,
          (Clifford.exists_conjAut_eq_of_forall_mul_eq (Clifford.cnot_mem_unitaryGroup h)
            (PauliAut.cnot a b h) (Clifford.cnot_mul_toMatrix a b h)).1, rfl⟩)
      (fun φ P hP ↦ by
        obtain ⟨g, -, hg⟩ := List.mem_map.mp hP
        cases g with
        | H j => exact absurd hg Sum.inl_ne_inr
        | T j =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj hg)
          exact ⟨rfl, j, rfl⟩
        | CNOT a b h => exact absurd hg Sum.inl_ne_inr)
  exact ⟨C, R, Q', hC, hang, hR, hQh, hQc, hQe, heval, fun l x ψ ↦ (hmeas l x ψ).1⟩

end Pauli

end LitinskiNormalForm
