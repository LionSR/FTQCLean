/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PauliProductInjection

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
Pauli product rotations up to a phase; that is not needed for the normal form and is not
proved here.

Measurements: a sequential measurement of the operators `M i`, `i ∈ l`, with outcomes
`(−1)^{x_i}`, applies the product of the projectors `(1 + (−1)^{x_i} M_i)/2`
(`PauliProductInjection.eigProj`), the first element of `l` measured last. The probability of
the outcomes is the squared norm of the resulting vector.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892v3, §2
("Pauli product rotations", Fig. 2 and the paragraph on commuting Clifford gates to the end
of the circuit). Convention: Litinski's `P_φ = exp(−iφP) = PauliRotationCalculus.rot φ P`;
`T = Z_{π/8}` (`rot_toMatrix_Z`).

## Main definitions

* `LitinskiNormalForm.Gate A`: a unitary or a rotation `P_φ` in a ring `A`.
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
-/

open Matrix

namespace LitinskiNormalForm

open PauliRotationCalculus PauliProductInjection

/-! ### Circuits in a ring with an involution -/

/-- A gate: a unitary `U` (a Clifford gate) or a rotation `P_φ` about `P`. -/
inductive Gate (A : Type*) where
  | clifford (U : A)
  | rotation (φ : ℝ) (P : A)

section Generic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The operator of a gate. -/
noncomputable def Gate.toElem : Gate A → A
  | .clifford U => U
  | .rotation φ P => rot φ P

/-- The operator of a circuit, the gates listed in time order: the first gate acts first. -/
noncomputable def eval : List (Gate A) → A
  | [] => 1
  | g :: c => eval c * g.toElem

/-- The product of the Clifford gates of a circuit, in time order. -/
def cliffordPart : List (Gate A) → A
  | [] => 1
  | .clifford U :: c => cliffordPart c * U
  | .rotation _ _ :: c => cliffordPart c

/-- The rotations of a circuit with their axes conjugated by the Clifford gates applied before
them, starting from the frame `C`: the rotation `P_φ` after the Clifford gates `C'` becomes
`(C'^† P C')_φ`. -/
def axesFrom : A → List (Gate A) → List (ℝ × A)
  | _, [] => []
  | C, .clifford U :: c => axesFrom (U * C) c
  | C, .rotation φ P :: c => (φ, star C * P * C) :: axesFrom C c

/-- The angles of the rotations of a circuit, in time order. -/
def angles : List (Gate A) → List ℝ
  | [] => []
  | .clifford _ :: c => angles c
  | .rotation φ _ :: c => φ :: angles c

omit [Ring A] [StarRing A] [Algebra ℂ A] in
theorem exists_of_mem_angles {c : List (Gate A)} {φ : ℝ} (h : φ ∈ angles c) :
    ∃ P, Gate.rotation φ P ∈ c := by
  induction c with
  | nil => simp [angles] at h
  | cons g c ih =>
    cases g with
    | clifford U =>
      obtain ⟨P, hP⟩ := ih h
      exact ⟨P, List.mem_cons_of_mem _ hP⟩
    | rotation ψ P =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨P, List.mem_cons_self⟩
      · obtain ⟨P', hP⟩ := ih h
        exact ⟨P', List.mem_cons_of_mem _ hP⟩

/-- The product of a list of rotations, the first acting first. -/
noncomputable def rotProd : List (ℝ × A) → A
  | [] => 1
  | p :: l => rotProd l * rot p.1 p.2

omit [Algebra ℂ A] in
theorem map_fst_axesFrom (C : A) (c : List (Gate A)) :
    (axesFrom C c).map Prod.fst = angles c := by
  induction c generalizing C with
  | nil => rfl
  | cons g c ih =>
    cases g with
    | clifford U => exact ih _
    | rotation φ P => simp [axesFrom, angles, ih]

omit [Algebra ℂ A] in
theorem length_axesFrom (C : A) (c : List (Gate A)) :
    (axesFrom C c).length = (angles c).length := by
  rw [← map_fst_axesFrom C c, List.length_map]

omit [Algebra ℂ A] in
theorem cliffordPart_mem_unitary {c : List (Gate A)}
    (hc : ∀ U, Gate.clifford U ∈ c → U ∈ unitary A) : cliffordPart c ∈ unitary A := by
  induction c with
  | nil => exact one_mem _
  | cons g c ih =>
    have ih' := ih fun U hU ↦ hc U (List.mem_cons_of_mem _ hU)
    cases g with
    | clifford U => exact mul_mem ih' (hc U List.mem_cons_self)
    | rotation φ P => exact ih'

/-- **Commuting the Clifford gates to the end** (Litinski, arXiv:1808.02892v3, §2), with an
initial frame: for a unitary `C`, `U_circ · C = C_part · C · ∏_j (C_j^† P_j C_j)_{φ_j}`. -/
theorem eval_mul_eq {c : List (Gate A)} (hc : ∀ U, Gate.clifford U ∈ c → U ∈ unitary A)
    {C : A} (hC : C ∈ unitary A) :
    eval c * C = cliffordPart c * C * rotProd (axesFrom C c) := by
  induction c generalizing C with
  | nil => simp [eval, cliffordPart, axesFrom, rotProd]
  | cons g c ih =>
    have hc' : ∀ U, Gate.clifford U ∈ c → U ∈ unitary A := fun U hU ↦
      hc U (List.mem_cons_of_mem _ hU)
    cases g with
    | clifford U =>
      have hU := hc U List.mem_cons_self
      simp only [eval, cliffordPart, axesFrom, Gate.toElem]
      rw [mul_assoc, ih hc' (mul_mem hU hC), mul_assoc (cliffordPart c) U C]
    | rotation φ P =>
      simp only [eval, cliffordPart, axesFrom, Gate.toElem, rotProd]
      have h1 : rot φ P * C = C * rot φ (star C * P * C) := by
        rw [← conj_rot (Unitary.star_mul_self_of_mem hC), ← mul_assoc, ← mul_assoc,
          Unitary.mul_star_self_of_mem hC, one_mul]
      rw [mul_assoc, h1, ← mul_assoc, ih hc' hC, mul_assoc]

/-- **Litinski's normal form, algebraic part** (arXiv:1808.02892v3, §2): a circuit of unitaries
and rotations equals the product of its unitaries times the product of its rotations with the
axes conjugated by the unitaries applied before them. The angles are unchanged
(`map_fst_axesFrom`). -/
theorem eval_eq_cliffordPart_mul_rotProd {c : List (Gate A)}
    (hc : ∀ U, Gate.clifford U ∈ c → U ∈ unitary A) :
    eval c = cliffordPart c * rotProd (axesFrom 1 c) := by
  simpa using eval_mul_eq hc (one_mem (unitary A))

omit [Algebra ℂ A] in
/-- Every conjugated axis is `D^† P D` for a rotation axis `P` of the circuit and an element `D`
of any submonoid containing the frame and the Clifford gates. -/
theorem exists_of_mem_axesFrom (G : Submonoid A) {c : List (Gate A)}
    (hc : ∀ U, Gate.clifford U ∈ c → U ∈ G) {C : A} (hC : C ∈ G) {p : ℝ × A}
    (hp : p ∈ axesFrom C c) :
    ∃ D ∈ G, ∃ P, Gate.rotation p.1 P ∈ c ∧ p.2 = star D * P * D := by
  induction c generalizing C with
  | nil => simp [axesFrom] at hp
  | cons g c ih =>
    have hc' : ∀ U, Gate.clifford U ∈ c → U ∈ G := fun U hU ↦ hc U (List.mem_cons_of_mem _ hU)
    cases g with
    | clifford U =>
      obtain ⟨D, hD, P, hP, h⟩ := ih hc' (mul_mem (hc U List.mem_cons_self) hC) hp
      exact ⟨D, hD, P, List.mem_cons_of_mem _ hP, h⟩
    | rotation φ P =>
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
theorem litinski_normal_form (c : List (Gate Mat))
    (hcl : ∀ U, Gate.clifford U ∈ c → U ∈ cliffordSubmonoid ι)
    (hrot : ∀ φ P, Gate.rotation φ P ∈ c → ∃ Q : Pauli ι, Q.IsHermitian ∧ toMatrix Q = P) :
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
  have hcu : ∀ U, Gate.clifford U ∈ c → U ∈ unitary Mat := fun U hU ↦ by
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
        | clifford U => exact mul_mem ih' (hcl U List.mem_cons_self)
        | rotation φ P => exact ih')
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
theorem litinski_normal_form_cliffordT (c : List (Gate Mat))
    (hcl : ∀ U, Gate.clifford U ∈ c → U ∈ cliffordSubmonoid ι)
    (hT : ∀ φ P, Gate.rotation φ P ∈ c → φ = Real.pi / 8 ∧ ∃ q, P = toMatrix (Z q)) :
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

end Pauli

/-! ### Clifford unitaries as products of π/4 rotations -/

section CliffordRotations

theorem ofReal_sqrt_two_pow_three : ((√2 : ℝ) : ℂ) ^ 3 = 2 * ((√2 : ℝ) : ℂ) := by
  rw [pow_succ, ofReal_sqrt_two_sq]

theorem ofReal_sqrt_two_pow_four : ((√2 : ℝ) : ℂ) ^ 4 = 4 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, ofReal_sqrt_two_sq]
  norm_num

/-- Closes an identity of complex scalars polynomial in `i` and `√2`. -/
local macro "iring" : tactic =>
  `(tactic| (ring_nf; (try simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four,
    ofReal_sqrt_two_sq, ofReal_sqrt_two_pow_three, ofReal_sqrt_two_pow_four]); (try ring_nf)))

variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem rot_neg_eq (φ : ℝ) (P : A) : rot (-φ) P = rot φ (-P) := by
  simp [rot, Real.sin_neg, Real.cos_neg]

/-- **The Hadamard gate as π/4 rotations** (Litinski, arXiv:1808.02892v3, §2):
`(X + Z)/√2 = i Z_{π/4} X_{π/4} Z_{π/4}` for anticommuting involutions `X`, `Z`. -/
theorem smul_rot_mul_rot_mul_rot {X Z : A} (hZ : Z * Z = 1)
    (hXZ : X * Z = -(Z * X)) :
    Complex.I • (rot (Real.pi / 4) Z * rot (Real.pi / 4) X * rot (Real.pi / 4) Z) =
      ((√2 / 2 : ℝ) : ℂ) • (X + Z) := by
  have hZXZ : Z * X * Z = -X := by
    rw [mul_assoc, hXZ, mul_neg, ← mul_assoc, hZ, one_mul]
  simp only [rot, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul, hZ, hZXZ, smul_sub, smul_neg, ← mul_assoc, hXZ,
    smul_add]
  match_scalars <;> iring

/-- **The controlled Pauli gate as π/4 rotations** (Litinski, arXiv:1808.02892v3, §2, Fig. 1):
for commuting involutions `P`, `Q`, `(1 + P + Q − PQ)/2 = e^{iπ/4} P_{π/4} Q_{π/4} (−PQ)_{π/4}`.
For `P = Z_c`, `Q = X_t` the left side is the controlled-NOT. -/
theorem half_eq_exp_smul_rot {P Q : A} (hP : P * P = 1) (hQ : Q * Q = 1) (hPQ : Q * P = P * Q) :
    (1 / 2 : ℂ) • (1 + P + Q - P * Q) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) •
        (rot (Real.pi / 4) P * rot (Real.pi / 4) Q * rot (Real.pi / 4) (-(P * Q))) := by
  have h1 : Q * (P * Q) = P := by rw [← mul_assoc, hPQ, mul_assoc, hQ, mul_one]
  have h2 : P * (P * Q) = Q := by rw [← mul_assoc, hP, one_mul]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  simp only [rot, Real.cos_pi_div_four, Real.sin_pi_div_four, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul, smul_neg, sub_neg_eq_add,
    mul_add, add_mul, mul_assoc, h1, h2, hP, smul_add, smul_sub]
  match_scalars <;> iring

end CliffordRotations

section PauliCliffordRotations

open Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix (ι → F2) (ι → F2) ℂ

omit [Fintype ι] in
private theorem eq_add_single_iff' (j : ι) (t s : ι → F2) :
    t = s + Pi.single j 1 ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j + 1 := by
  constructor
  · intro ht
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simpa [Pi.single_eq_of_ne hi] using congrFun ht i
    · simpa using congrFun ht j
  · rintro ⟨hne, hj⟩
    ext i
    by_cases hi : i = j
    · subst hi; simpa using hj
    · simp [Pi.single_eq_of_ne hi, hne i hi]

omit [Fintype ι] [DecidableEq ι] in
private theorem eq_iff' (j : ι) (t s : ι → F2) :
    t = s ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j := by
  constructor
  · intro ht; exact ⟨fun i _ ↦ congrFun ht i, congrFun ht j⟩
  · rintro ⟨hne, hj⟩; ext i; by_cases hi : i = j <;> simp_all

private theorem inv_sqrt_two : ((√2 : ℝ) : ℂ)⁻¹ = ((√2 / 2 : ℝ) : ℂ) := by
  have h : ((√2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 := by
    push_cast
    linear_combination ofReal_sqrt_two_sq / 2
  exact inv_eq_of_mul_eq_one_right h

theorem commute_Z_X {a b : ι} (hab : a ≠ b) : Commute (Z a : Pauli ι) (X b) := by
  change Z a * X b = X b * Z a
  ext <;> simp [Pi.single_apply, hab, add_comm]

/-- The Hadamard gate is `(X + Z)/√2`. -/
theorem hadamard_eq (j : ι) :
    Clifford.hadamard j = ((√2 / 2 : ℝ) : ℂ) • (toMatrix (X j) + toMatrix (Z j)) := by
  ext t s
  rw [Clifford.hadamard, Qubit.onSite_apply, Matrix.smul_apply, Matrix.add_apply,
    toMatrix_X_apply, toMatrix_Z_apply]
  simp only [eq_add_single_iff' j, eq_iff' j, _root_.Qubit.hadamard,
    Matrix.smul_apply, Matrix.of_apply, inv_sqrt_two]
  by_cases hoff : ∀ i ≠ j, t i = s i
  · simp only [iff_true_intro hoff, true_and, ↓reduceIte]
    rcases F2.eq_zero_or_eq_one (s j) with hs | hs <;>
      rcases F2.eq_zero_or_eq_one (t j) with ht | ht <;>
      simp [hs, ht, show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 from rfl]
  · simp [hoff]

/-- The controlled-NOT is `(1 + Z_c + X_t − Z_c X_t)/2`. -/
theorem cnot_eq {c t : ι} (hct : c ≠ t) :
    Clifford.cnot c t = (1 / 2 : ℂ) • (1 + toMatrix (Z c) + toMatrix (X t) -
      toMatrix (Z c) * toMatrix (X t)) := by
  ext t' s
  have hZX : (toMatrix (Z c) * toMatrix (X t)) t' s =
      (-1 : ℂ) ^ (t' c).val * (if t' = s + Pi.single t 1 then 1 else 0) := by
    rw [Matrix.mul_apply]
    simp only [toMatrix_Z_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, toMatrix_X_apply]
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, hZX,
    toMatrix_X_apply, toMatrix_Z_apply, Matrix.one_apply, Clifford.cnot, Matrix.of_apply]
  have hupd : Function.update s t (s t + s c) = s + Pi.single t (s c) := by
    ext i; by_cases hi : i = t
    · subst hi; simp
    · simp [hi]
  rw [hupd]
  have hne : s ≠ s + Pi.single t 1 := fun h ↦ by
    have := congrFun h t
    simp at this
  rcases F2.eq_zero_or_eq_one (s c) with hs | hs
  · rw [hs, Pi.single_zero, add_zero]
    by_cases h1 : t' = s
    · subst h1
      simp [hne, hs]
      norm_num
    · by_cases h2 : t' = s + Pi.single t 1
      · subst h2
        simp [h1, Pi.single_eq_of_ne hct, hs]
      · simp [h1, h2]
  · rw [hs]
    by_cases h1 : t' = s
    · subst h1
      simp [hne, hs, show (1 : F2).val = 1 from rfl]
    · by_cases h2 : t' = s + Pi.single t 1
      · subst h2
        simp [h1, Pi.single_eq_of_ne hct, hs, show (1 : F2).val = 1 from rfl]
        norm_num
      · simp [h1, h2]

/-- The phase-and-π/4-rotation form of a unitary: `c · ∏_j (P_j)_{π/4}` for Hermitian Pauli
operators `P_j`. -/
def IsPhaseRotProd (V : Mat) : Prop :=
  ∃ (c : ℂ) (l : List (Pauli ι)), (∀ P ∈ l, P.IsHermitian) ∧
    V = c • (l.map fun P ↦ rot (Real.pi / 4) (toMatrix P)).prod

theorem isPhaseRotProd_mul {V W : Mat} (hV : IsPhaseRotProd V) (hW : IsPhaseRotProd W) :
    IsPhaseRotProd (V * W) := by
  obtain ⟨c, l, hl, rfl⟩ := hV
  obtain ⟨c', l', hl', rfl⟩ := hW
  refine ⟨c * c', l ++ l', fun P hP ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hP with h | h
    · exact hl P h
    · exact hl' P h
  · rw [List.map_append, List.prod_append, smul_mul_smul_comm]

omit [DecidableEq ι] in
theorem isHermitian_neg {P : Pauli ι} (hP : P.IsHermitian) : (-P).IsHermitian := by
  classical
  rw [GenPauli.isHermitian_iff_mul_self] at hP ⊢
  apply toMatrix_injective
  rw [map_mul, toMatrix_neg, neg_mul_neg, ← map_mul, hP]

theorem star_rot_toMatrix {P : Pauli ι} (hP : P.IsHermitian) (φ : ℝ) :
    star (rot φ (toMatrix P)) = rot φ (toMatrix (-P)) := by
  have hh : (toMatrix P)ᴴ = toMatrix P := (isHermitian_toMatrix_iff.mpr hP).eq
  rw [toMatrix_neg, ← rot_neg_eq, star_eq_conjTranspose]
  simp only [rot, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hh, Real.sin_neg,
    Real.cos_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

theorem isPhaseRotProd_star {V : Mat} (hV : IsPhaseRotProd V) : IsPhaseRotProd (star V) := by
  obtain ⟨c, l, hl, rfl⟩ := hV
  induction l generalizing c with
  | nil => exact ⟨star c, [], by simp, by simp⟩
  | cons P l ih =>
    obtain ⟨c', l', hl', h⟩ := ih 1 fun Q hQ ↦ hl Q (List.mem_cons_of_mem _ hQ)
    refine ⟨star c * c', l' ++ [-P], fun Q hQ ↦ ?_, ?_⟩
    · rcases List.mem_append.mp hQ with h | h
      · exact hl' Q h
      · rw [List.mem_singleton.mp h]; exact isHermitian_neg (hl P List.mem_cons_self)
    · rw [List.map_cons, List.prod_cons, star_smul, star_mul, ← one_smul ℂ (List.prod _), h,
        star_rot_toMatrix (hl P List.mem_cons_self), List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, smul_mul_assoc, smul_smul]

/-- **Every Clifford unitary is a product of π/4 Pauli product rotations up to a phase**
(Litinski, arXiv:1808.02892v3, §2: "Clifford gates are π/4 rotations"). The proof writes the
generators as rotations: `R_{π/4} = Z_{π/4}`, `H = i Z_{π/4} X_{π/4} Z_{π/4}`
(`smul_rot_mul_rot_mul_rot`) and `CNOT = e^{iπ/4} (Z_c)_{π/4} (X_t)_{π/4} (−Z_c X_t)_{π/4}`
(`half_eq_exp_smul_rot`), and uses Theorem 6.8 of Gottesman
(`Clifford.exists_smul_mem_closure_gateSet`). -/
theorem exists_eq_smul_prod_rot (U : Clifford ι) :
    ∃ (c : ℂ) (l : List (Pauli ι)), (∀ P ∈ l, P.IsHermitian) ∧
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Mat) =
        c • (l.map fun P ↦ rot (Real.pi / 4) (toMatrix P)).prod := by
  have key : ∀ W ∈ Subgroup.closure (Clifford.gateSet ι), IsPhaseRotProd (W : Mat) := by
    intro W hW
    induction hW using Subgroup.closure_induction with
    | mem W hW =>
      rcases hW with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨a, b, hab, hj⟩
      · refine ⟨Complex.I, [Z j, X j, Z j], by simp [isHermitian_Z, isHermitian_X], ?_⟩
        rw [hj, hadamard_eq, ← smul_rot_mul_rot_mul_rot (toMatrix_mul_self_of_isHermitian
          (isHermitian_Z j)) ?_]
        · simp [mul_assoc]
        · rw [← map_mul, ← map_mul, ← toMatrix_neg, X_mul_Z]
      · exact ⟨1, [Z j], by simp [isHermitian_Z], by
          rw [hj, Clifford.phaseGate, ← rot_toMatrix_Z]; simp⟩
      · refine ⟨Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I),
          [Z a, X b, -(Z a * X b)], ?_, ?_⟩
        · intro P hP
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl
          · exact isHermitian_Z a
          · exact isHermitian_X b
          · exact isHermitian_neg ((isHermitian_Z a).mul (isHermitian_X b) (commute_Z_X hab))
        · rw [hj, cnot_eq hab, half_eq_exp_smul_rot (toMatrix_mul_self_of_isHermitian
            (isHermitian_Z a)) (toMatrix_mul_self_of_isHermitian (isHermitian_X b))
            ((commute_Z_X hab).map toMatrix).eq.symm]
          simp [toMatrix_neg, mul_assoc]
    | one => exact ⟨1, [], by simp, by simp⟩
    | mul W W' _ _ hW hW' => exact isPhaseRotProd_mul hW hW'
    | inv W _ hW => exact isPhaseRotProd_star hW
  obtain ⟨c, V, hV, hU⟩ := Clifford.exists_smul_mem_closure_gateSet U
  obtain ⟨c', l, hl, h⟩ := key V hV
  exact ⟨c * c', l, hl, by rw [hU, h, smul_smul]⟩

end PauliCliffordRotations

end LitinskiNormalForm
