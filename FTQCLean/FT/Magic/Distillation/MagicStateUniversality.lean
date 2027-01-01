/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.RecursiveDistillation
import FTQCLean.FT.Synthesis.Universality.CliffordT

/-!
# Universality from distilled `H`-type magic states

Bravyi–Kitaev (quant-ph/0403025v2, Theorem 2 and §3) conclude from the convergence of the
distilled states that Clifford operations together with copies of a noisy `H`-type state `ρ`
simulate universal quantum computation: each non-Clifford gate is teleported with a distilled
magic state, and the Clifford group with the `π/8` gate is dense. This file composes these steps,
with the error of the approximate magic states carried through the teleportation.

* `MagicUniversality.gadget j σ`: teleportation of the `T` gate `R_{π/8}` on qubit `j` of a
  register `ι` with an ancilla `σ` (any `2 × 2` matrix), as the circuit on the data register and
  one ancilla: `CNOT` from qubit `j` to the ancilla (`couple`), the `Z` measurement of the
  ancilla with outcome `b` (`ancProjZ`), the Clifford correction `R_{bπ/4}` on qubit `j`
  (`corr`, the phase gate for `b = 1`), the partial trace over the ancilla (`trAnc`), summed over
  `b` (Gottesman, Sections 13.1–13.2). `gadget_eq`: its closed form; `gadget_magicStateT`: with
  the magic state `|T⟩ = R_{π/8}|+⟩` it is exactly `ρ ↦ T_j ρ T_j†`.
* `MagicUniversality.run σ gs`: a list `gs` of `H`, `T`, `CNOT` gates, with each `T` gate
  teleported with an ancilla `σ` (`H` and `CNOT` are ideal Clifford unitaries);
  `run_magicStateT`: with ideal ancillas it is conjugation by the unitary of the list;
  `continuous_run`: as an operator on matrices it depends continuously on `σ`.
* `MagicUniversality.exists_run_approx`: if the ancillas `σ_r` tend to `|T⟩⟨T|`, then for every
  unitary `U` and `δ > 0` some `Clifford + T` list `gs` satisfies
  `‖run (σ_r) gs X - U X U†‖ ≤ δ ‖X‖` for every `X` and all large `r` (operator norm of
  matrices), from the density of `Clifford + T`
  (`Universality.exists_qicCircuit_cliffordT_channel_approx`).
* `MagicUniversality.bk_theorem2_universal`: **Bravyi–Kitaev Theorem 2**: below the threshold
  `bk15Threshold`, every level of the fifteen-to-one protocol on `ρ^{⊗15^r}` accepts with
  positive probability, and the channel implemented with its normalized accepted outputs
  (`distilledH ρ r`) approximates every unitary to any accuracy for `r` large.

Source: S. Bravyi, A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy
ancillas*, quant-ph/0403025v2, Theorem 2, §3 (the `H`-type state realizes the non-Clifford
phase gate) and §4 (error analysis); D. Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Sections 13.1–13.2 (teleportation of the `π/8` gate).
-/

open Matrix Filter Topology
open scoped Kronecker

namespace MagicUniversality

open GateTeleportation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `CNOT` from data qubit `j` to the ancilla: `|x, a⟩ ↦ |x, a + x_j⟩`. -/
def couple (j : ι) : Matrix ((ι → F2) × F2) ((ι → F2) × F2) ℂ :=
  Matrix.of fun p q ↦ if p = (q.1, q.2 + q.1 j) then 1 else 0

/-- The projector onto the outcome `b` of the `Z` measurement of the ancilla. -/
def ancProjZ (b : F2) : Matrix ((ι → F2) × F2) ((ι → F2) × F2) ℂ :=
  Matrix.diagonal fun p ↦ if p.2 = b then 1 else 0

/-- A matrix of the data register acting on the joint register, the identity on the ancilla. -/
def onDataJ (A : Matrix (ι → F2) (ι → F2) ℂ) : Matrix ((ι → F2) × F2) ((ι → F2) × F2) ℂ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then A p.1 q.1 else 0

/-- The partial trace over the ancilla. -/
def trAnc (M : Matrix ((ι → F2) × F2) ((ι → F2) × F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun x y ↦ ∑ a, M (x, a) (y, a)

/-- The correction `R_{b π/4}` on qubit `j`: the identity for `b = 0`, the phase gate for
`b = 1`. -/
noncomputable def corr (j : ι) (b : F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  Clifford.rot ((b.val : ℝ) * (Real.pi / 4)) j

theorem corr_eq (j : ι) (b : F2) :
    corr j b = if b = 1 then Clifford.phaseGate j else 1 := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [corr, show (0 : F2) ≠ 1 by decide, ↓reduceIte, Clifford.rot_eq_diagonal]
    simp [show (0 : F2).val = 0 from rfl]
  · simp [corr, Clifford.phaseGate, show (1 : F2).val = 1 from rfl]

/-- The branch of outcome `b`: couple, project the ancilla onto `b`, correct. -/
noncomputable def branch (j : ι) (b : F2) : Matrix ((ι → F2) × F2) ((ι → F2) × F2) ℂ :=
  onDataJ (corr j b) * ancProjZ b * couple j

/-- The teleportation of the `T` gate on qubit `j` with ancilla `σ`. -/
noncomputable def gadget (j : ι) (σ : Matrix F2 F2 ℂ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  ∑ b, trAnc (branch j b * (ρ ⊗ₖ σ) * (branch j b)ᴴ)

/-- The data operator of the branch `b` with ancilla entries `σ`. -/
def twist (j : ι) (b : F2) (σ : Matrix F2 F2 ℂ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun x y ↦ ρ x y * σ (b + x j) (b + y j)

theorem couple_conj (j : ι) (M : Matrix ((ι → F2) × F2) ((ι → F2) × F2) ℂ) :
    couple j * M * (couple j)ᴴ =
      Matrix.of fun p q ↦ M (p.1, p.2 + p.1 j) (q.1, q.2 + q.1 j) := by
  have hinv : ∀ p q : (ι → F2) × F2, p = (q.1, q.2 + q.1 j) ↔ q = (p.1, p.2 + p.1 j) := by
    rintro ⟨x, a⟩ ⟨y, e⟩
    constructor <;> rintro h <;> simp only [Prod.mk.injEq] at h ⊢ <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [add_assoc, F2.add_self]
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, couple, Matrix.of_apply, hinv]
  simp


theorem onDataJ_conj (A : Matrix (ι → F2) (ι → F2) ℂ)
    (M : Matrix ((ι → F2) × F2) ((ι → F2) × F2) ℂ) :
    trAnc (onDataJ A * M * (onDataJ A)ᴴ) = A * trAnc M * Aᴴ := by
  ext x y
  simp only [trAnc, onDataJ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  simp only [apply_ite, star_zero, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_comm]

theorem ancProjZ_conj (b : F2) (M : Matrix ((ι → F2) × F2) ((ι → F2) × F2) ℂ) :
    trAnc (ancProjZ b * M * (ancProjZ b)ᴴ) = Matrix.of fun x y ↦ M (x, b) (y, b) := by
  ext x y
  simp only [trAnc, ancProjZ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.of_apply, Pi.star_apply]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    simp [hab]
  · simp

/-- **The teleportation gadget in closed form**: the branch `b` sends `ρ` to
`R_{bπ/4} (ρ ∘ σ_b) R_{bπ/4}†` with `(ρ ∘ σ_b)_{xy} = ρ_{xy} σ_{b + x_j, b + y_j}`. -/
theorem gadget_eq (j : ι) (σ : Matrix F2 F2 ℂ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    gadget j σ ρ = ∑ b, corr j b * twist j b σ ρ * (corr j b)ᴴ := by
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h : branch j b * (ρ ⊗ₖ σ) * (branch j b)ᴴ =
      onDataJ (corr j b) * (ancProjZ b * (couple j * (ρ ⊗ₖ σ) * (couple j)ᴴ) *
        (ancProjZ b)ᴴ) * (onDataJ (corr j b))ᴴ := by
    simp only [branch, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h, onDataJ_conj, ancProjZ_conj, couple_conj]
  congr 2

/-- **The uncorrected branch**: `CNOT` from qubit `j` to the ancilla, then the outcome `b` of
the `Z` measurement of the ancilla, then discarding the ancilla, sends `ρ ⊗ σ` to
`(ρ ∘ σ_b)_{xy} = ρ_{xy} σ_{b + x_j, b + y_j}`. -/
theorem trAnc_meas (j : ι) (b : F2) (σ : Matrix F2 F2 ℂ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    trAnc (ancProjZ b * couple j * (ρ ⊗ₖ σ) * (ancProjZ b * couple j)ᴴ) = twist j b σ ρ := by
  have h : ancProjZ b * couple j * (ρ ⊗ₖ σ) * (ancProjZ b * couple j)ᴴ =
      ancProjZ b * (couple j * (ρ ⊗ₖ σ) * (couple j)ᴴ) * (ancProjZ b)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h, ancProjZ_conj, couple_conj]
  rfl

theorem twist_ketBra (j : ι) (b : F2) (m : F2 → ℂ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    twist j b (Matrix.pureProj m) ρ =
      Matrix.diagonal (fun x ↦ m (b + x j)) * ρ * (Matrix.diagonal fun x ↦ m (b + x j))ᴴ := by
  ext x y
  simp [twist, Matrix.pureProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.vecMulVec_apply]
  ring

private theorem corr_mul_diagonal (j : ι) (b : F2) :
    corr j b * Matrix.diagonal (fun x ↦ magicStateT (b + x j)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • Clifford.tGate j := by
  rw [corr, Clifford.tGate, Clifford.rot_eq_diagonal, Clifford.rot_eq_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext x
  simp only [magicStateT_apply, Pi.smul_apply, smul_eq_mul]
  have key : ∀ b u : F2, Complex.exp ((-1 : ℂ) ^ (u.val + 1) * ((b.val : ℝ) * (Real.pi / 4) : ℝ) *
      Complex.I) * Complex.exp ((-1 : ℂ) ^ ((b + u).val + 1) * (Real.pi / 8 : ℝ) * Complex.I) =
      Complex.exp ((-1 : ℂ) ^ (u.val + 1) * (Real.pi / 8 : ℝ) * Complex.I) := by
    intro b u
    rw [← Complex.exp_add]
    congr 1
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rcases F2.eq_zero_or_eq_one u with rfl | rfl
    all_goals
      simp only [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl,
        show (1 : F2) + 1 = 0 by decide, add_zero, zero_add]
      push_cast
      ring
  rw [← mul_assoc, key]
  ring

/-- **`T`-gate teleportation with the ideal magic state** `|T⟩ = R_{π/8}|+⟩`, as a channel:
summing the two corrected branches gives `T_j ρ T_j†` (Gottesman, Sections 13.1–13.2). -/
theorem gadget_magicStateT (j : ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    gadget j (Matrix.pureProj magicStateT) ρ = Clifford.tGate j * ρ * (Clifford.tGate j)ᴴ := by
  rw [gadget_eq]
  have h : ∀ b : F2, corr j b * twist j b (Matrix.pureProj magicStateT) ρ * (corr j b)ᴴ =
      (1 / 2 : ℂ) • (Clifford.tGate j * ρ * (Clifford.tGate j)ᴴ) := by
    intro b
    rw [twist_ketBra, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (corr j b)ᴴ,
      ← Matrix.conjTranspose_mul, corr_mul_diagonal, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h2]
    norm_num
  simp only [h, Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [two_nsmul, ← add_smul]
  norm_num


omit [Fintype ι] [DecidableEq ι] in
theorem twist_add_left (j : ι) (b : F2) (σ τ : Matrix F2 F2 ℂ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    twist j b (σ + τ) ρ = twist j b σ ρ + twist j b τ ρ := by
  ext x y; simp [twist, mul_add]

omit [Fintype ι] [DecidableEq ι] in
theorem twist_smul_left (j : ι) (b : F2) (c : ℂ) (σ : Matrix F2 F2 ℂ)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) : twist j b (c • σ) ρ = c • twist j b σ ρ := by
  ext x y; simp [twist]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem twist_add_right (j : ι) (b : F2) (σ : Matrix F2 F2 ℂ) (ρ ρ' : Matrix (ι → F2) (ι → F2) ℂ) :
    twist j b σ (ρ + ρ') = twist j b σ ρ + twist j b σ ρ' := by
  ext x y; simp [twist, add_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem twist_smul_right (j : ι) (b : F2) (c : ℂ) (σ : Matrix F2 F2 ℂ)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) : twist j b σ (c • ρ) = c • twist j b σ ρ := by
  ext x y; simp [twist]; ring

/-- The gadget as a bilinear map of the ancilla `σ` and the data `ρ`. -/
noncomputable def gadgetLM (j : ι) :
    Matrix F2 F2 ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (gadget j)
    (fun σ τ ρ ↦ by
      simp only [gadget_eq, twist_add_left, Matrix.mul_add, Matrix.add_mul,
        Finset.sum_add_distrib])
    (fun c σ ρ ↦ by
      simp only [gadget_eq, twist_smul_left, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum])
    (fun σ ρ ρ' ↦ by
      simp only [gadget_eq, twist_add_right, Matrix.mul_add, Matrix.add_mul,
        Finset.sum_add_distrib])
    (fun c σ ρ ↦ by
      simp only [gadget_eq, twist_smul_right, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum])

theorem gadgetLM_apply (j : ι) (σ : Matrix F2 F2 ℂ) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    gadgetLM j σ ρ = gadget j σ ρ := rfl

/-- Conjugation `ρ ↦ U ρ U†` as a linear map. -/
noncomputable def conjLM {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := U * ρ * Uᴴ
  map_add' ρ ρ' := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c ρ := by simp

open Universality

/-- One gate of a `Clifford + T` circuit: `H` and `CNOT` are applied as unitaries, `T` by the
teleportation gadget consuming an ancilla `σ`. -/
noncomputable def step (σ : Matrix F2 F2 ℂ) :
    CliffordTGate ι → Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ
  | .H j => conjLM (Clifford.hadamard j)
  | .T j => gadgetLM j σ
  | .CNOT c t _ => conjLM (Clifford.cnot c t)

/-- A `Clifford + T` circuit (gates applied from head to tail) with every `T` gate teleported
with a fresh ancilla `σ`. -/
noncomputable def run (σ : Matrix F2 F2 ℂ) :
    List (CliffordTGate ι) → Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ
  | [] => LinearMap.id
  | g :: gs => run σ gs ∘ₗ step σ g

/-- The unitary of a gate list (gates applied from head to tail). -/
noncomputable def opList : List (CliffordTGate ι) → Matrix (ι → F2) (ι → F2) ℂ
  | [] => 1
  | g :: gs => opList gs * g.toMatrix

theorem step_magicStateT (g : CliffordTGate ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    step (Matrix.pureProj magicStateT) g ρ = g.toMatrix * ρ * g.toMatrixᴴ := by
  cases g with
  | H j => rfl
  | T j => exact gadget_magicStateT j ρ
  | CNOT c t h => rfl

/-- With ideal magic states, the circuit implements its unitary. -/
theorem run_magicStateT (gs : List (CliffordTGate ι)) (ρ : Matrix (ι → F2) (ι → F2) ℂ) :
    run (Matrix.pureProj magicStateT) gs ρ = opList gs * ρ * (opList gs)ᴴ := by
  induction gs generalizing ρ with
  | nil => simp [run, opList]
  | cons g gs ih =>
    simp only [run, LinearMap.comp_apply, step_magicStateT, ih, opList, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]

theorem opList_eq_op {ι : Type} [Fintype ι] [DecidableEq ι] (gs : List (CliffordTGate ι)) :
    (CliffordTCircuit.toUnitaryCircuit gs).op = opList gs := by
  induction gs with
  | nil => simp [CliffordTCircuit.toUnitaryCircuit, opList]
  | cons g gs ih =>
    rw [CliffordTCircuit.toUnitaryCircuit, QuantumCircuit.UnitaryCircuit.op_comp, ih,
      CliffordTGate.op_toUnitaryCircuit, opList]

open scoped Matrix.Norms.L2Operator

theorem continuous_step (g : CliffordTGate ι) :
    Continuous fun σ : Matrix F2 F2 ℂ ↦ LinearMap.toContinuousLinearMap (step σ g) := by
  cases g with
  | H j => exact continuous_const (y := LinearMap.toContinuousLinearMap
      (conjLM (Clifford.hadamard j)))
  | CNOT c t h => exact continuous_const (y := LinearMap.toContinuousLinearMap
      (conjLM (Clifford.cnot c t)))
  | T j =>
    exact LinearMap.continuous_of_finiteDimensional
      ((LinearMap.toContinuousLinearMap : _ ≃ₗ[ℂ] _).toLinearMap ∘ₗ gadgetLM j)

/-- The implemented channel depends continuously on the ancilla. -/
theorem continuous_run (gs : List (CliffordTGate ι)) :
    Continuous fun σ : Matrix F2 F2 ℂ ↦ LinearMap.toContinuousLinearMap (run σ gs) := by
  induction gs with
  | nil => exact continuous_const (y := LinearMap.toContinuousLinearMap LinearMap.id)
  | cons g gs ih =>
    have h : ∀ σ : Matrix F2 F2 ℂ, LinearMap.toContinuousLinearMap (run σ (g :: gs)) =
        (LinearMap.toContinuousLinearMap (run σ gs)).comp
          (LinearMap.toContinuousLinearMap (step σ g)) := fun σ ↦ rfl
    simp only [h]
    exact ih.clm_comp (continuous_step g)


/-- **Universality with approximate magic states.** If the ancillas `σ_r` tend to the magic state
`|T⟩⟨T|`, then for every unitary `U` on the register `ι` and every `δ > 0` there is a
`Clifford + T` circuit such that, for all large `r`, the channel obtained by teleporting each of
its `T` gates with an ancilla `σ_r` is within `δ` of `ρ ↦ U ρ U†`:
`‖Φ_r(X) - U X U†‖ ≤ δ ‖X‖` for every `X`, in the operator norm. -/
theorem exists_run_approx {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℕ → Matrix F2 F2 ℂ}
    (hσ : Tendsto σ atTop (𝓝 (Matrix.pureProj magicStateT)))
    (U : Matrix.unitaryGroup (ι → F2) ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (gs : List (CliffordTGate ι)) (R : ℕ), ∀ r ≥ R, ∀ X : Matrix (ι → F2) (ι → F2) ℂ,
      ‖run (σ r) gs X - U.val * X * U.valᴴ‖ ≤ δ * ‖X‖ := by
  obtain ⟨gs, hgs⟩ := exists_qicCircuit_cliffordT_channel_approx U (ε := δ / 4) (by positivity)
  have hideal : ∀ X : Matrix (ι → F2) (ι → F2) ℂ,
      ‖run (Matrix.pureProj magicStateT) gs X - U.val * X * U.valᴴ‖ ≤ δ / 2 * ‖X‖ := by
    intro X
    set c := CliffordTCircuit.toUnitaryCircuit gs
    have hmap : c.toCircuit.map QuantumCircuit.KrausGate.ev X = c.op * X * c.opᴴ := by
      simp only [QuantumCircuit.Circuit.map, QuantumCircuit.Circuit.krausFamily,
        KrausFamily.map_apply]
      rw [Fintype.sum_unique]
      have hkraus : c.toCircuit.kraus QuantumCircuit.KrausGate.ev default = c.op := by
        simp [QuantumCircuit.UnitaryCircuit.op, CliffordTCircuit.phase_toUnitaryCircuit, c]
      rw [hkraus]
    have h := hgs X
    rw [hmap, opList_eq_op] at h
    rw [run_magicStateT]
    linarith
  have ht := ((continuous_run gs).tendsto _).comp hσ
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 ht (δ / 2) (by positivity)
  refine ⟨gs, R, fun r hr X ↦ ?_⟩
  have hd := hR r hr
  rw [Function.comp_apply, dist_eq_norm] at hd
  have h1 : ‖run (σ r) gs X - run (Matrix.pureProj magicStateT) gs X‖ ≤ δ / 2 * ‖X‖ := by
    have h := (LinearMap.toContinuousLinearMap (run (σ r) gs) -
      LinearMap.toContinuousLinearMap (run (Matrix.pureProj magicStateT) gs)).le_opNorm X
    refine h.trans ?_
    gcongr
  calc ‖run (σ r) gs X - U.val * X * U.valᴴ‖
      ≤ ‖run (σ r) gs X - run (Matrix.pureProj magicStateT) gs X‖ +
        ‖run (Matrix.pureProj magicStateT) gs X - U.val * X * U.valᴴ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ / 2 * ‖X‖ + δ / 2 * ‖X‖ := add_le_add h1 (hideal X)
    _ = δ * ‖X‖ := by ring


section HType

open RecursiveDistillation MagicTwirl DistillationHilbert BravyiKitaevThresholds

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- The normalized accepted output of `r` levels of the fifteen-to-one protocol on
`ρ^{⊗15^r}`. -/
noncomputable def distilledH (ρ : Matrix F2 F2 ℂ) (r : ℕ) : Matrix F2 F2 ℂ :=
  (protocol roundH r (inputPow (ν := Q15) ρ r)).trace⁻¹ • protocol roundH r (inputPow ρ r)

/-- **Bravyi–Kitaev Theorem 2 (`H`-type), with the universality conclusion**
(quant-ph/0403025v2, Theorem 2 and §§3–4). Let `ρ` be a one-qubit state of trace `1` whose
fidelity with the `H`-type magic state `|T⟩ = R_{π/8}|+⟩` is `1 - ε` with `0 ≤ ε < ε_H`
(`bk15Threshold`, so `F_H(ρ) > √(1 - ε_H) ≈ 0.927`). For every unitary `U` on a register `ι` and
every `δ > 0` there are a `Clifford + T` circuit `gs` and a depth `R` such that for every
`r ≥ R`: the `r`-level fifteen-to-one protocol on `ρ^{⊗15^r}` accepts with positive probability,
and teleporting each `T` gate of `gs` with its normalized accepted output gives a channel `Φ_r`
with `‖Φ_r(X) - U X U†‖ ≤ δ ‖X‖` for every `X`. -/
theorem bk_theorem2_universal {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε)
    (h0 : 0 ≤ ε) (hth : ε < bk15Threshold) (U : Matrix.unitaryGroup (ι → F2) ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (gs : List (CliffordTGate ι)) (R : ℕ), ∀ r ≥ R,
      (∃ a : ℝ, 0 < a ∧ (protocol roundH r (inputPow (ν := Q15) ρ r)).trace = a) ∧
      ∀ X : Matrix (ι → F2) (ι → F2) ℂ,
        ‖run (distilledH ρ r) gs X - U.val * X * U.valᴴ‖ ≤ δ * ‖X‖ := by
  obtain ⟨hacc, hlim⟩ := bk_theorem2_protocol hρ hε h0 hth
  obtain ⟨gs, R, hR⟩ := exists_run_approx hlim U hδ
  exact ⟨gs, R, fun r hr ↦ ⟨hacc r, hR r hr⟩⟩

end HType

end MagicUniversality
