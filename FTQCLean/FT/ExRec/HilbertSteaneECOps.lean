/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertChannelLevel

/-!
# The operators of the Steane EC gadget written as channel locations

This file sets up the register and the ideal operators of the Steane error-correction gadget
(Gottesman, Section 12.3.1, Figures 12.8–12.9, Theorem 12.5) written as a circuit of channel
locations of the level below: preparations of the encoded ancillas, transversal `CNOT`s one qubit
pair at a time, single-qubit measurements writing their outcomes into dephased classical
registers, and classically controlled single-qubit Pauli corrections.
`FTQCLean.FT.ExRec.HilbertSteaneECChannel` assembles them into the gadget and proves that the
environment slices of its Kraus operators under block-local faults are combinations of Kraus
operators of `PauliFrame.TInjection.steaneEC`.

## The register

* The quantum part `V = Fin 3 × Fin 7 → F2`: the data block `0` and the ancilla blocks `1`
  (prepared in `|0̄⟩`, measured in the `X` basis) and `2` (prepared in `|+̄⟩`, measured in the `Z`
  basis), exactly the register of `PauliFrame.ECCircuit.steaneCircuit`.
* The classical registers `Rg = Fin 2 × Fin 7 × Fin 7 → F2`: the register `(κ, j, i)` holds the
  copy, read by the correction of the data qubit `i`, of the outcome of the measurement of the
  qubit `j` of the ancilla `κ + 1`. Every correction reads its **private** copies: a faulty
  correction location can corrupt only registers that no other location reads. (With shared
  registers, one faulty correction location could corrupt the record read by the other six
  corrections, and the gadget would not be fault tolerant.)
* The qubits of the level below are `ECQ = (Fin 3 × Fin 7) ⊕ RIdx`; the register is
  `ECQ → F2 ≃ V × Rg`.

## Main definitions

* `kr A B`: the operator `A ⊗ B` on `ECQ → F2`; `ctrl P`: the operator `P r` on `V` controlled by
  the classical value `r` of the registers; `rslR r r' M`: the slice of `M` between register
  values.
* `keep0`, `lift0`, `sel`, `inj`, `vsl`: operators keeping the data block and reading or preparing
  the ancilla blocks; `vsl a b a' b' W` is the slice of `W` between ancilla values.
* `cx1 c g k`, `hX`, `hZ`, `measK`, `resetV`, `cpS`: the single-pair `CNOT`, the single-qubit
  measurement Kraus operators, the ancilla preparation and the Pauli corrections read from the
  private copies of the records.
* `prodUpTo`: products of operators in time order.

## Main results

* `keep0_mul_lift0`: operators on the data block pass through the readout of the ancillas.
* `contract_eq_keep0`, `sel_mul_measAll`: the transversal measurement of the ancillas as a slice.
* `toMatrix_blockPauli_zero`: Pauli operators of the data block as `lift0`.
* `sel_mul_measK_update_one`, `sel_mul_measK_update_two` (**an arbitrary operator on the measured
  qubit before its measurement**): a combination of the two ideal outcomes.
* `prodUpTo_cx1`, `prodUpTo_corr`, `resetV_mul_inj`: the transversal `CNOT` one pair at a time, the
  corrections one qubit at a time, the two ancilla preparations.
* `decoder_eq_zero_off`: the minimum-weight decoder of the Hamming code returns words of weight at
  most one.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (locations: preparations, gates, measurements, classical
computation), Section 12.3.1 (Figures 12.8–12.9), Theorem 12.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace SteaneCh

open PauliFrame.ECCircuit

/-! ### The register -/

/-- The quantum part of the register: the data block `0` and the ancilla blocks `1`, `2`. -/
abbrev V : Type := Fin 3 × Fin 7 → F2

/-- The classical registers: `(κ, j, i)` is the copy, read by the correction of the data qubit
`i`, of the outcome of the measurement of the qubit `j` of the ancilla `κ + 1`. -/
abbrev RIdx : Type := Fin 2 × Fin 7 × Fin 7

/-- The values of the classical registers. -/
abbrev Rg : Type := RIdx → F2

/-- The qubits of the level below making up one block with its EC gadget. -/
abbrev ECQ : Type := (Fin 3 × Fin 7) ⊕ RIdx

/-- The register of the level below: `ECQ → F2 ≃ V × Rg`. -/
abbrev Reg : Type := ECQ → F2

/-- The splitting of the register into the quantum part and the classical registers. -/
abbrev regE : Reg ≃ V × Rg := Equiv.sumArrowEquivProdArrow _ _ _

/-! ### Operators on the quantum part times the registers -/

/-- The operator `A ⊗ B` on the register. -/
noncomputable def kr (A : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) : Matrix Reg Reg ℂ :=
  (A ⊗ₖ B).submatrix regE regE

theorem kr_apply (A : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) (σ τ : Reg) :
    kr A B σ τ = A (σ ∘ Sum.inl) (τ ∘ Sum.inl) * B (σ ∘ Sum.inr) (τ ∘ Sum.inr) :=
  rfl

theorem kr_mul (A A' : Matrix V V ℂ) (B B' : Matrix Rg Rg ℂ) :
    kr A B * kr A' B' = kr (A * A') (B * B') := by
  rw [kr, kr, submatrix_mul_equiv, ← mul_kronecker_mul]
  rfl

theorem kr_one : kr 1 1 = 1 := by
  rw [kr, one_kronecker_one, submatrix_one_equiv]

theorem kr_conjTranspose (A : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) : (kr A B)ᴴ = kr Aᴴ Bᴴ := by
  rw [kr, kr, conjTranspose_submatrix, conjTranspose_kronecker]

/-- **The slice of an operator between two values of the classical registers**, an operator on
the quantum part. -/
def rslR (r r' : Rg) (M : Matrix Reg Reg ℂ) : Matrix V V ℂ :=
  Matrix.of fun v v' => M (Sum.elim v r) (Sum.elim v' r')

theorem rslR_apply (r r' : Rg) (M : Matrix Reg Reg ℂ) (v v' : V) :
    rslR r r' M v v' = M (Sum.elim v r) (Sum.elim v' r') :=
  rfl

theorem rslR_ext {M N : Matrix Reg Reg ℂ} (h : ∀ r r', rslR r r' M = rslR r r' N) : M = N := by
  ext σ τ
  have h1 := congrFun (congrFun (h (σ ∘ Sum.inr) (τ ∘ Sum.inr)) (σ ∘ Sum.inl)) (τ ∘ Sum.inl)
  simpa only [rslR_apply, Sum.elim_comp_inl_inr] using h1

theorem rslR_add (r r' : Rg) (M N : Matrix Reg Reg ℂ) :
    rslR r r' (M + N) = rslR r r' M + rslR r r' N := by
  ext
  rfl

theorem rslR_smul (r r' : Rg) (c : ℂ) (M : Matrix Reg Reg ℂ) :
    rslR r r' (c • M) = c • rslR r r' M := by
  ext
  rfl

theorem sum_reg (f : Reg → ℂ) : ∑ σ, f σ = ∑ r : Rg, ∑ v : V, f (Sum.elim v r) := by
  rw [Fintype.sum_equiv regE f (fun p => f (Sum.elim p.1 p.2))
    (fun σ => congrArg f (Sum.elim_comp_inl_inr σ).symm),
    Fintype.sum_prod_type, Finset.sum_comm]

theorem mul_apply_elim (r r' : Rg) (M N : Matrix Reg Reg ℂ) (v v' : V) :
    (M * N) (Sum.elim v r) (Sum.elim v' r') =
      ∑ σ, M (Sum.elim v r) σ * N σ (Sum.elim v' r') := by
  rw [Matrix.mul_apply]

theorem sum_rslR_mul_apply (r r' : Rg) (M N : Matrix Reg Reg ℂ) (v v' : V) :
    (∑ r'', rslR r r'' M * rslR r'' r' N) v v' =
      ∑ r'', ∑ w, M (Sum.elim v r) (Sum.elim w r'') * N (Sum.elim w r'') (Sum.elim v' r') := by
  rw [Matrix.sum_apply]
  rfl

/-- **Slices of a product**: a sum over the intermediate values of the registers. -/
theorem rslR_mul (r r' : Rg) (M N : Matrix Reg Reg ℂ) :
    rslR r r' (M * N) = ∑ r'', rslR r r'' M * rslR r'' r' N := by
  ext v v'
  rw [sum_rslR_mul_apply, rslR, Matrix.of_apply, mul_apply_elim, sum_reg]

theorem rslR_kr (r r' : Rg) (A : Matrix V V ℂ) (B : Matrix Rg Rg ℂ) :
    rslR r r' (kr A B) = B r r' • A := by
  ext v v'
  simp only [rslR_apply, kr_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

/-- **An operator on the quantum part controlled by the classical registers**: `P r` when the
registers hold `r`, which they keep. -/
def ctrl (P : Rg → Matrix V V ℂ) : Matrix Reg Reg ℂ :=
  Matrix.of fun σ τ => if σ ∘ Sum.inr = τ ∘ Sum.inr then P (τ ∘ Sum.inr) (σ ∘ Sum.inl)
    (τ ∘ Sum.inl) else 0

theorem rslR_ctrl (r r' : Rg) (P : Rg → Matrix V V ℂ) :
    rslR r r' (ctrl P) = if r = r' then P r else 0 := by
  ext v v'
  by_cases h : r = r'
  · subst h
    simp [rslR_apply, ctrl]
  · simp [rslR_apply, ctrl, h]

theorem ctrl_mul (P P' : Rg → Matrix V V ℂ) : ctrl P * ctrl P' = ctrl fun r => P r * P' r := by
  refine rslR_ext fun r r' => ?_
  rw [rslR_mul, rslR_ctrl, Finset.sum_eq_single r]
  · rw [rslR_ctrl, rslR_ctrl]
    split_ifs <;> simp_all
  · intro b _ hb
    rw [rslR_ctrl, ite_eq_right (Ne.symm hb), Matrix.zero_mul]
  · intro h
    exact absurd (mem_univ r) h

theorem ctrl_conjTranspose (P : Rg → Matrix V V ℂ) : (ctrl P)ᴴ = ctrl fun r => (P r)ᴴ := by
  ext σ τ
  simp only [ctrl, conjTranspose_apply, Matrix.of_apply]
  by_cases h : σ ∘ Sum.inr = τ ∘ Sum.inr
  · rw [ite_eq_left h.symm, ite_eq_left h, h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

theorem ctrl_one : ctrl (fun _ => 1) = 1 := by
  refine rslR_ext fun r r' => ?_
  rw [rslR_ctrl, ← kr_one, rslR_kr]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-! ### Reading the ancilla blocks -/

/-- The data block of a basis state of `V`. -/
def b0 (v : V) : Fin 7 → F2 := fun i => v (0, i)

/-- The `|0̄⟩` ancilla block of a basis state of `V`. -/
def b1 (v : V) : Fin 7 → F2 := fun i => v (1, i)

/-- The `|+̄⟩` ancilla block of a basis state of `V`. -/
def b2 (v : V) : Fin 7 → F2 := fun i => v (2, i)

/-- The basis state of `V` with the blocks `d`, `a`, `b`. -/
def gl (d a b : Fin 7 → F2) : V := fun q => if q.1 = 0 then d q.2 else if q.1 = 1 then a q.2
  else b q.2

@[simp] theorem b0_gl (d a b : Fin 7 → F2) : b0 (gl d a b) = d := rfl
@[simp] theorem b1_gl (d a b : Fin 7 → F2) : b1 (gl d a b) = a := rfl
@[simp] theorem b2_gl (d a b : Fin 7 → F2) : b2 (gl d a b) = b := rfl

@[simp] theorem gl_zero (d a b : Fin 7 → F2) (i : Fin 7) : gl d a b (0, i) = d i := rfl
@[simp] theorem gl_one (d a b : Fin 7 → F2) (i : Fin 7) : gl d a b (1, i) = a i := rfl
@[simp] theorem gl_two (d a b : Fin 7 → F2) (i : Fin 7) : gl d a b (2, i) = b i := rfl

theorem gl_b (v : V) : gl (b0 v) (b1 v) (b2 v) = v := by
  funext ⟨c, i⟩
  fin_cases c <;> rfl

theorem eq_gl_iff (v : V) (d a b : Fin 7 → F2) : v = gl d a b ↔ b0 v = d ∧ b1 v = a ∧ b2 v = b := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact (gl_b v).symm

theorem gl_eq_glue (d a b : Fin 7 → F2) : gl d a b = glue (steaneEquiv (Fin 7)) d a b := by
  funext ⟨c, i⟩
  fin_cases c <;> rfl

/-- An operator from `V` to the data block reading the ancilla blocks: the data block is kept,
the ancilla blocks contribute `κ`. -/
def keep0 (κ : (Fin 7 → F2) → (Fin 7 → F2) → ℂ) : Matrix (Fin 7 → F2) V ℂ :=
  Matrix.of fun d v => if b0 v = d then κ (b1 v) (b2 v) else 0

/-- An operator on `V` acting on the data block only. -/
def lift0 (g : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) : Matrix V V ℂ :=
  Matrix.of fun w v => if b1 w = b1 v ∧ b2 w = b2 v then g (b0 w) (b0 v) else 0

theorem sum_V (f : V → ℂ) : ∑ v, f v = ∑ d, ∑ a, ∑ b, f (gl d a b) := by
  let e : V ≃ (Fin 7 → F2) × (Fin 7 → F2) × (Fin 7 → F2) :=
    { toFun := fun v => (b0 v, b1 v, b2 v)
      invFun := fun p => gl p.1 p.2.1 p.2.2
      left_inv := gl_b
      right_inv := fun _ => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- **Operators on the data block pass through the readout of the ancillas.** -/
theorem keep0_mul_lift0 (κ : (Fin 7 → F2) → (Fin 7 → F2) → ℂ)
    (g : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) : keep0 κ * lift0 g = g * keep0 κ := by
  ext d v
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_V, Finset.sum_eq_single d,
    Finset.sum_eq_single (b1 v), Finset.sum_eq_single (b2 v)]
  · simp only [keep0, lift0, Matrix.of_apply, b0_gl, b1_gl, b2_gl, ite_true, and_self]
    rw [Finset.sum_eq_single (b0 v)]
    · simp only [ite_true]
      ring
    · intro d' _ hd'
      rw [ite_eq_right (Ne.symm hd'), mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  · intro b _ hb
    simp [keep0, lift0, hb]
  · intro h
    exact absurd (mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [keep0, lift0, ha]
  · intro h
    exact absurd (mem_univ _) h
  · intro d' _ hd'
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp [keep0, hd']
  · intro h
    exact absurd (mem_univ _) h

theorem lift0_mul (g g' : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    lift0 g * lift0 g' = lift0 (g * g') := by
  ext w v
  rw [Matrix.mul_apply, sum_V]
  simp only [lift0, Matrix.of_apply, b0_gl, b1_gl, b2_gl, Matrix.mul_apply]
  by_cases h : b1 w = b1 v ∧ b2 w = b2 v
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single (b1 v), Finset.sum_eq_single (b2 v)]
    · simp [h.1, h.2]
    · intro b _ hb
      simp [hb]
    · intro h'
      exact absurd (mem_univ _) h'
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · intro h'
      exact absurd (mem_univ _) h'
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero
      fun b _ => ?_
    by_cases h1 : b1 w = a ∧ b2 w = b
    · have h2 : ¬(a = b1 v ∧ b = b2 v) := fun h2 => h ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
      simp [h2]
    · simp [h1]

/-- The readout of the ancilla blocks in the basis states `a`, `b`. -/
def sel (a b : Fin 7 → F2) : Matrix (Fin 7 → F2) V ℂ :=
  keep0 fun a' b' => if a' = a ∧ b' = b then 1 else 0

/-- The data block with the ancilla blocks in the basis states `a`, `b`. -/
def inj (a b : Fin 7 → F2) : Matrix V (Fin 7 → F2) ℂ :=
  Matrix.of fun v d => if v = gl d a b then 1 else 0

/-- **The slice of an operator on `V` between basis states of the ancilla blocks**, an operator on
the data block. -/
def vsl (a b a' b' : Fin 7 → F2) (W : Matrix V V ℂ) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of fun d d' => W (gl d a b) (gl d' a' b')

theorem sel_apply (a b d : Fin 7 → F2) (v : V) :
    sel a b d v = if v = gl d a b then 1 else 0 := by
  simp only [sel, keep0, Matrix.of_apply, eq_gl_iff]
  by_cases h0 : b0 v = d
  · simp [h0]
  · simp [h0]

theorem vsl_eq (a b a' b' : Fin 7 → F2) (W : Matrix V V ℂ) :
    vsl a b a' b' W = sel a b * W * inj a' b' := by
  ext d d'
  rw [Matrix.mul_apply, Finset.sum_eq_single (gl d' a' b')]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (gl d a b)]
    · simp [vsl, sel_apply, inj]
    · intro w _ hw
      rw [sel_apply, ite_eq_right hw, zero_mul]
    · intro h
      exact absurd (mem_univ _) h
  · intro w _ hw
    simp [inj, hw]
  · intro h
    exact absurd (mem_univ _) h

theorem vsl_add (a b a' b' : Fin 7 → F2) (W W' : Matrix V V ℂ) :
    vsl a b a' b' (W + W') = vsl a b a' b' W + vsl a b a' b' W' := by
  ext
  rfl

theorem vsl_smul (a b a' b' : Fin 7 → F2) (c : ℂ) (W : Matrix V V ℂ) :
    vsl a b a' b' (c • W) = c • vsl a b a' b' W := by
  ext
  rfl

theorem gl_eq_iff (d a b : Fin 7 → F2) (v : V) : gl d a b = v ↔ b0 v = d ∧ b1 v = a ∧ b2 v = b := by
  rw [eq_comm, eq_gl_iff]

/-! ### The transversal measurement and Pauli operators of the data block -/

theorem contract_apply' (mX mZ d : Fin 7 → F2) (v : V) :
    contract (steaneEquiv (Fin 7)) mX mZ d v =
      ∑ a, hadRow mX a * if gl d a mZ = v then 1 else 0 := by
  simp only [contract, LinearMap.toMatrix'_apply, contractLin, LinearMap.coe_mk, AddHom.coe_mk,
    ← gl_eq_glue, Pi.single_apply]

/-- **The transversal measurement of the ancillas** (`X` basis on block `1` with the record `mX`,
`Z` basis on block `2` with the record `mZ`) keeps the data block. -/
theorem contract_eq_keep0 (mX mZ : Fin 7 → F2) :
    contract (steaneEquiv (Fin 7)) mX mZ =
      keep0 fun a b => hadRow mX a * if b = mZ then 1 else 0 := by
  ext d v
  rw [contract_apply', Finset.sum_eq_single (b1 v)]
  · simp only [keep0, Matrix.of_apply, gl_eq_iff]
    by_cases h0 : b0 v = d
    · by_cases h2 : b2 v = mZ
      · simp [h0, h2]
      · simp [h0, h2]
    · simp [h0]
  · intro a _ ha
    rw [ite_eq_right (fun h => ha ((gl_eq_iff _ _ _ _).1 h).2.1.symm), mul_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem toMatrix_blockPauli_zero_x (x z : Fin 7 → F2) (w v : V) :
    w = v + (blockPauli 0 (Symp.mk x z)).x ↔ (b1 w = b1 v ∧ b2 w = b2 v) ∧ b0 w = b0 v + x := by
  simp only [funext_iff, b0, b1, b2, Pi.add_apply, blockPauli, Prod.forall, Symp.x_mk]
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
    · simpa using h 1 i
    · simpa using h 2 i
    · simpa using h 0 i
  · rintro ⟨⟨h1, h2⟩, h0⟩ c i
    fin_cases c
    · simpa using h0 i
    · simpa using h1 i
    · simpa using h2 i

theorem toMatrix_blockPauli_zero_dot (x z : Fin 7 → F2) (v : V) :
    (blockPauli 0 (Symp.mk x z)).z ⬝ᵥ v = z ⬝ᵥ b0 v := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, blockPauli, Symp.z_mk, b0]
  simp

/-- **A Pauli operator of the data block acts on the data block only.** -/
theorem toMatrix_blockPauli_zero (x z : Fin 7 → F2) :
    Pauli.toMatrix (blockPauli 0 (Symp.mk x z)) =
      lift0 (Pauli.toMatrix (⟨x, z, 0⟩ : Pauli (Fin 7))) := by
  ext w v
  simp only [lift0, Matrix.of_apply]
  rw [Pauli.toMatrix_apply]
  by_cases h : b1 w = b1 v ∧ b2 w = b2 v
  · rw [ite_eq_left h, Pauli.toMatrix_apply]
    have e : (w = v + (blockPauli 0 (Symp.mk x z)).x) ↔ (b0 w = b0 v + x) := by
      rw [toMatrix_blockPauli_zero_x]
      exact and_iff_right h
    simp only [e, toMatrix_blockPauli_zero_dot]
    rfl
  · rw [ite_eq_right h]
    exact ite_eq_right (fun h' => h ((toMatrix_blockPauli_zero_x x z w v).1 h').1)

theorem lift0_mul_lift0_toMatrix (P P' : Pauli (Fin 7)) :
    lift0 (Pauli.toMatrix P) * lift0 (Pauli.toMatrix P') = lift0 (Pauli.toMatrix (P * P')) := by
  rw [lift0_mul, map_mul]

/-! ### The measurements of the ancilla qubits -/

/-- The amplitude `⟨m| H |a⟩ = 2^{-1/2} (-1)^{m a}`. -/
noncomputable def hb (m a : F2) : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (m * a)

theorem sgn_sum {ι : Type*} (s : Finset ι) (f : ι → F2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sgn_add, ih]

theorem hadRow_eq_prod (m a : Fin 7 → F2) : hadRow m a = ∏ i, hb (m i) (a i) := by
  simp only [hadRow, hb, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    dotProduct, sgn_sum]

theorem sum_F2 (g : F2 → ℂ) : ∑ v, g v = g 0 + g 1 := F2.sum_eq g

theorem sqrt2_inv_mul_self : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem f2_cases (y : F2) : y = 0 ∨ y = 1 := by
  revert y
  decide

theorem f2_zero_ne_one : (0 : F2) ≠ 1 := by decide

theorem sum_hb_mul_hb (y y' : F2) : ∑ v, hb v y * hb v y' = if y = y' then 1 else 0 := by
  have h2 := sqrt2_inv_mul_self
  rw [F2.sum_eq]
  simp only [hb, zero_mul, sgn_zero, one_mul, mul_one]
  rcases f2_cases y with rfl | rfl <;> rcases f2_cases y' with rfl | rfl
  · simp only [sgn_zero, mul_one, ite_true]
    linear_combination 2 * h2
  · simp only [sgn_zero, mul_one, sgn_one, f2_zero_ne_one, ite_false]
    ring
  · simp only [sgn_zero, mul_one, sgn_one, f2_zero_ne_one.symm, ite_false]
    ring
  · simp only [sgn_one, ite_true]
    linear_combination 2 * h2

/-- The measurement of a qubit in the `X` basis reporting `m`: `|m⟩⟨m| H`. -/
noncomputable def hX (m : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun a' a => if a' = m then hb m a else 0

/-- The measurement of a qubit in the `Z` basis reporting `m`: `|m⟩⟨m|`. -/
def hZ (m : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun a' a => if a' = a ∧ a = m then 1 else 0

/-- The single-qubit factors of the measurements of the ancillas with the records `m` (block
`1`, `X` basis) and `m'` (block `2`, `Z` basis). -/
noncomputable def measK (m m' : Fin 7 → F2) (q : Fin 3 × Fin 7) : Matrix F2 F2 ℂ :=
  if q.1 = 1 then hX (m q.2) else if q.1 = 2 then hZ (m' q.2) else 1

/-- **Reading the ancillas after an operator acting site by site on them.** -/
theorem sel_mul_piKron (a b : Fin 7 → F2) (K : Fin 3 × Fin 7 → Matrix F2 F2 ℂ)
    (hK : ∀ i, K (0, i) = 1) (d : Fin 7 → F2) (v : V) :
    (sel a b * piKron K) d v = (if b0 v = d then 1 else 0) *
      ((∏ i, K (1, i) (a i) (b1 v i)) * ∏ i, K (2, i) (b i) (b2 v i)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (gl d a b)]
  · rw [sel_apply, ite_eq_left rfl, one_mul, piKron_apply, Fintype.prod_prod_type,
      Fin.prod_univ_three]
    simp only [hK, Matrix.one_apply, gl_zero, gl_one, gl_two]
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, forall_const]
    have e : (∀ i, d i = v (0, i)) ↔ b0 v = d := by
      simp only [funext_iff, b0]
      exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
    simp only [e]
    rw [mul_assoc]
    rfl
  · intro w _ hw
    rw [sel_apply, ite_eq_right hw, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem prod_hX (m a y : Fin 7 → F2) :
    ∏ i, hX (m i) (a i) (y i) = if a = m then hadRow m y else 0 := by
  simp only [hX, Matrix.of_apply]
  rw [Finset.prod_ite_zero, hadRow_eq_prod]
  simp [funext_iff]

theorem prod_hZ (m' b y : Fin 7 → F2) :
    ∏ i, hZ (m' i) (b i) (y i) = if b = m' ∧ y = m' then 1 else 0 := by
  simp only [hZ, Matrix.of_apply]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, forall_const, funext_iff]
  congr 1
  exact propext ⟨fun h => ⟨fun i => (h i).1.trans (h i).2, fun i => (h i).2⟩,
    fun h i => ⟨(h.1 i).trans (h.2 i).symm, h.2 i⟩⟩

/-- **The ideal measurements of the ancillas, read out**, are the transversal measurement
`PauliFrame.ECCircuit.contract` of the records, if the readout agrees with them. -/
theorem sel_mul_measAll (a b m m' : Fin 7 → F2) :
    sel a b * piKron (measK m m') =
      (if a = m ∧ b = m' then (1 : ℂ) else 0) • contract (steaneEquiv (Fin 7)) m m' := by
  ext d v
  rw [sel_mul_piKron _ _ _ (fun i => by simp [measK])]
  simp only [measK, ite_true, Fin.reduceEq, ite_false]
  rw [prod_hX, prod_hZ, contract_eq_keep0]
  simp only [keep0, Matrix.of_apply, Matrix.smul_apply]
  by_cases h1 : a = m <;> by_cases h2 : b = m' <;> by_cases h0 : b0 v = d <;>
    by_cases h3 : b2 v = m' <;> simp [h1, h2, h0, h3]

theorem prod_erase_ite_zero {p : Fin 7 → Prop} [DecidablePred p] (j : Fin 7) (g : Fin 7 → ℂ) :
    ∏ i ∈ univ.erase j, (if p i then g i else 0) =
      if (∀ i, i ≠ j → p i) then ∏ i ∈ univ.erase j, g i else 0 := by
  rw [Finset.prod_ite_zero]
  congr 1
  simp [Finset.mem_erase]

/-- **An arbitrary operator on the qubit `j` of the `|0̄⟩` ancilla before its measurement**, read
out: a combination of the two ideal outcomes of its `X` measurement. -/
theorem sel_mul_measK_update_one (a b m m' : Fin 7 → F2) (j : Fin 7) (f : Matrix F2 F2 ℂ) :
    sel a b * piKron (Function.update (measK m m') (1, j) f) =
      (if (∀ i, i ≠ j → a i = m i) ∧ b = m' then (1 : ℂ) else 0) • ∑ w : F2,
        (∑ y, f (a j) y * hb w y) • contract (steaneEquiv (Fin 7)) (Function.update m j w) m' := by
  ext d v
  rw [sel_mul_piKron _ _ _ (fun i => by simp [Function.update, measK])]
  have hupd : ∀ i x y, Function.update (measK m m') (1, j) f (1, i) x y =
      if i = j then f x y else hX (m i) x y := fun i x y => by
    by_cases hi : i = j
    · subst hi
      simp
    · rw [Function.update_of_ne (by simp [hi])]
      simp [measK, hi]
  have hupd2 : ∀ i, Function.update (measK m m') (1, j) f (2, i) = hZ (m' i) := fun i => by
    rw [Function.update_of_ne (by simp)]
    simp [measK]
  simp only [hupd, hupd2, prod_hZ]
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl]
  set P := ∏ i ∈ univ.erase j, hb (m i) (b1 v i) with hP
  have hrest : ∏ i ∈ univ.erase j, (if i = j then f (a i) (b1 v i) else hX (m i) (a i) (b1 v i))
      = if ∀ i, i ≠ j → a i = m i then P else 0 := by
    rw [← prod_erase_ite_zero]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    rfl
  have hcon : ∀ w, contract (steaneEquiv (Fin 7)) (Function.update m j w) m' d v =
      hb w (b1 v j) * ((if b0 v = d then 1 else 0) * (P * if b2 v = m' then 1 else 0)) := by
    intro w
    rw [contract_eq_keep0]
    simp only [keep0, Matrix.of_apply]
    rw [hadRow_eq_prod, ← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self]
    have hP' : ∏ i ∈ univ.erase j, hb (Function.update m j w i) (b1 v i) = P := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hP']
    split_ifs <;> ring
  have hinv : ∑ w : F2, (∑ y, f (a j) y * hb w y) * hb w (b1 v j) = f (a j) (b1 v j) := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_hb_mul_hb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hcon]
  have hsum : ∑ w : F2, (∑ y, f (a j) y * hb w y) * (hb w (b1 v j) *
      ((if b0 v = d then 1 else 0) * (P * if b2 v = m' then 1 else 0))) =
      f (a j) (b1 v j) * ((if b0 v = d then 1 else 0) * (P * if b2 v = m' then 1 else 0)) := by
    rw [← hinv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hsum, hrest]
  split_ifs <;> first | ring1 | (exfalso; tauto)

/-- **An arbitrary operator on the qubit `j` of the `|+̄⟩` ancilla before its measurement**, read
out: a combination of the two ideal outcomes of its `Z` measurement. -/
theorem sel_mul_measK_update_two (a b m m' : Fin 7 → F2) (j : Fin 7) (f : Matrix F2 F2 ℂ) :
    sel a b * piKron (Function.update (measK m m') (2, j) f) =
      (if a = m ∧ ∀ i, i ≠ j → b i = m' i then (1 : ℂ) else 0) • ∑ w : F2,
        f (b j) w • contract (steaneEquiv (Fin 7)) m (Function.update m' j w) := by
  ext d v
  rw [sel_mul_piKron _ _ _ (fun i => by simp [Function.update, measK])]
  have hupd : ∀ i x y, Function.update (measK m m') (2, j) f (2, i) x y =
      if i = j then f x y else hZ (m' i) x y := fun i x y => by
    by_cases hi : i = j
    · subst hi
      simp
    · rw [Function.update_of_ne (by simp [hi])]
      simp [measK, hi]
  have hupd1 : ∀ i, Function.update (measK m m') (2, j) f (1, i) = hX (m i) := fun i => by
    rw [Function.update_of_ne (by simp)]
    simp [measK]
  simp only [hupd, hupd1, prod_hX]
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl]
  have hrest : ∏ i ∈ univ.erase j, (if i = j then f (b i) (b2 v i) else hZ (m' i) (b i) (b2 v i))
      = if (∀ i, i ≠ j → b i = m' i) ∧ (∀ i, i ≠ j → b2 v i = m' i) then 1 else 0 := by
    have hC : (∀ i, i ≠ j → b i = m' i ∧ b2 v i = m' i) ↔
        (∀ i, i ≠ j → b i = m' i) ∧ (∀ i, i ≠ j → b2 v i = m' i) :=
      ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
        fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
    have e : (if (∀ i, i ≠ j → b i = m' i) ∧ (∀ i, i ≠ j → b2 v i = m' i) then (1 : ℂ) else 0) =
        if (∀ i, i ≠ j → b i = m' i ∧ b2 v i = m' i) then 1 else 0 := by
      by_cases h : (∀ i, i ≠ j → b i = m' i) ∧ (∀ i, i ≠ j → b2 v i = m' i)
      · rw [ite_eq_left h, ite_eq_left (hC.2 h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hC.1 h'))]
    rw [e, ← Finset.prod_const_one (s := univ.erase j), ← prod_erase_ite_zero]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    simp only [hZ, Matrix.of_apply]
    by_cases h : b i = m' i ∧ b2 v i = m' i
    · rw [ite_eq_left ⟨h.1.trans h.2.symm, h.2⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ⟨h'.1.trans h'.2, h'.2⟩), ite_eq_right h]
  have hw : ∀ w : F2, (b2 v = Function.update m' j w ↔
      b2 v j = w ∧ ∀ i, i ≠ j → b2 v i = m' i) := fun w => by
    simp only [funext_iff]
    constructor
    · intro h
      refine ⟨by simpa using h j, fun i hi => by simpa [Function.update_of_ne hi] using h i⟩
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = j
      · subst hi
        simpa using h1
      · simpa [Function.update_of_ne hi] using h2 i hi
  have hcon : ∀ w, contract (steaneEquiv (Fin 7)) m (Function.update m' j w) d v =
      (if b2 v j = w then 1 else 0) * ((if b0 v = d then 1 else 0) *
        (hadRow m (b1 v) * if ∀ i, i ≠ j → b2 v i = m' i then 1 else 0)) := by
    intro w
    rw [contract_eq_keep0]
    simp only [keep0, Matrix.of_apply, hw]
    by_cases h0 : b0 v = d <;> by_cases h4 : b2 v j = w <;>
      by_cases h5 : ∀ i, i ≠ j → b2 v i = m' i <;> simp [h0, h4, h5]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hcon]
  have hsum : ∑ w : F2, f (b j) w * ((if b2 v j = w then 1 else 0) * ((if b0 v = d then 1 else 0) *
      (hadRow m (b1 v) * if ∀ i, i ≠ j → b2 v i = m' i then 1 else 0))) =
      f (b j) (b2 v j) * ((if b0 v = d then 1 else 0) *
        (hadRow m (b1 v) * if ∀ i, i ≠ j → b2 v i = m' i then 1 else 0)) := by
    rw [Finset.sum_eq_single (b2 v j)]
    · rw [ite_eq_left rfl, one_mul]
    · intro w _ hw'
      rw [ite_eq_right (Ne.symm hw'), zero_mul, mul_zero]
    · intro h
      exact absurd (mem_univ _) h
  rw [hsum, hrest]
  split_ifs <;> first | ring1 | (exfalso; tauto)

/-! ### Operators on one site -/

/-- **An operator supported on one site is a product operator.** -/
theorem eq_piKron_update_of_isSupportedOn {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Matrix (ι → F2) (ι → F2) ℂ} {s0 : ι}
    (hF : Matrix.IsSupportedOn (X := fun _ : ι => F2) F {s0}) :
    F = piKron (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) s0
      (Matrix.of fun x y => F (Function.update 0 s0 x) (Function.update 0 s0 y))) := by
  ext w v
  rw [piKron_update_apply]
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases h : ∀ q, q ≠ s0 → w q = v q
  · rw [Finset.prod_eq_one (fun q hq => ite_eq_left (h q (by simpa using hq))), mul_one]
    refine hF.apply_eq (by simp) (by simp) (fun q hq => ?_)
    have hq' : q ≠ s0 := by simpa using hq
    simp [Function.update_of_ne hq', h q hq']
  · push Not at h
    obtain ⟨q, hq, hne⟩ := h
    rw [hF.apply_eq_zero (by simpa using hq) hne,
      Finset.prod_eq_zero (i := q) (by simpa using hq) (by simp [hne]), mul_zero]

/-- A permutation of basis states changing only the sites of `S`, as a function of their values,
is supported on `S`. -/
theorem isSupportedOn_permM {ι : Type} [Fintype ι] (f : (ι → F2) → ι → F2)
    (S : Finset ι) (h1 : ∀ τ q, q ∉ S → f τ q = τ q)
    (h2 : ∀ τ τ', (∀ q ∈ S, τ q = τ' q) → ∀ q ∈ S, f τ q = f τ' q) :
    Matrix.IsSupportedOn (X := fun _ : ι => F2) (DepthOne.permM f) S := by
  classical
  refine ⟨fun σ τ ⟨q, hq, hne⟩ => ?_, fun σ τ σ' τ' e1 e2 e3 e4 => ?_⟩
  · rw [DepthOne.permM_apply, ite_eq_right]
    intro he
    exact hne (by rw [he, h1 τ q hq])
  · rw [DepthOne.permM_apply, DepthOne.permM_apply]
    have key : ∀ (σ τ : ι → F2), (∀ q, q ∉ S → σ q = τ q) →
        (σ = f τ ↔ ∀ q ∈ S, σ q = f τ q) := fun σ τ hστ => by
      refine ⟨fun h q _ => by rw [h], fun h => funext fun q => ?_⟩
      by_cases hq : q ∈ S
      · exact h q hq
      · rw [hστ q hq, h1 τ q hq]
    have e : (σ = f τ) ↔ (σ' = f τ') := by
      rw [key σ τ e3, key σ' τ' e4]
      constructor
      · intro h q hq
        rw [← e1 q hq, h q hq, h2 τ τ' e2 q hq]
      · intro h q hq
        rw [e1 q hq, h q hq, h2 τ τ' e2 q hq]
    by_cases h : σ = f τ
    · rw [ite_eq_left h, ite_eq_left (e.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.2 h'))]

theorem permM_mul {α : Type} [Fintype α] [DecidableEq α] (f g : α → α) :
    DepthOne.permM f * DepthOne.permM g = DepthOne.permM (f ∘ g) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (g y)]
  · simp [DepthOne.permM_apply]
  · intro z _ hz
    simp [DepthOne.permM_apply, hz]
  · intro h
    exact absurd (mem_univ _) h

/-! ### Products in time order -/

section Prod

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The product `Y (n - 1) ⋯ Y 1 Y 0` (first `Y 0`). -/
noncomputable def prodUpTo (Y : ℕ → Matrix X X ℂ) : ℕ → Matrix X X ℂ
  | 0 => 1
  | n + 1 => Y n * prodUpTo Y n

theorem prodUpTo_zero (Y : ℕ → Matrix X X ℂ) : prodUpTo Y 0 = 1 := rfl

/-- A product of operators supported on `T` is supported on `T`. -/
theorem isSupportedOn_prodUpTo {ι : Type} [Fintype ι] [DecidableEq ι] {T : Finset ι}
    {Y : ℕ → Matrix (ι → F2) (ι → F2) ℂ} :
    ∀ {n : ℕ}, (∀ t < n, (Y t).IsSupportedOn T) → (prodUpTo Y n).IsSupportedOn T
  | 0, _ => Matrix.isSupportedOn_one T
  | n + 1, h => (h n (by omega)).mul (isSupportedOn_prodUpTo fun t ht => h t (by omega))

theorem prodUpTo_succ (Y : ℕ → Matrix X X ℂ) (n : ℕ) :
    prodUpTo Y (n + 1) = Y n * prodUpTo Y n := rfl

theorem prodUpTo_congr {Y Y' : ℕ → Matrix X X ℂ} : ∀ {n : ℕ}, (∀ t < n, Y t = Y' t) →
    prodUpTo Y n = prodUpTo Y' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [prodUpTo_succ, prodUpTo_succ, h n (by omega), prodUpTo_congr fun t ht => h t (by omega)]

theorem prodUpTo_add (Y : ℕ → Matrix X X ℂ) (m : ℕ) :
    ∀ n, prodUpTo Y (m + n) = prodUpTo (fun t => Y (m + t)) n * prodUpTo Y m
  | 0 => by rw [Nat.add_zero, prodUpTo_zero, Matrix.one_mul]
  | n + 1 => by
    rw [← Nat.add_assoc, prodUpTo_succ, prodUpTo_add Y m n, prodUpTo_succ, Matrix.mul_assoc]

theorem prodUpTo_ite_one (t0 : ℕ) (A : Matrix X X ℂ) :
    ∀ n, prodUpTo (fun t => if t = t0 then A else 1) n = if t0 < n then A else 1
  | 0 => by simp [prodUpTo_zero]
  | n + 1 => by
    rw [prodUpTo_succ, prodUpTo_ite_one t0 A n]
    by_cases h : n = t0
    · subst h
      simp
    · by_cases h' : t0 < n
      · simp [h, h', show t0 < n + 1 by omega]
      · simp [h, h', show ¬t0 < n + 1 by omega]

/-- **One factor of a product replaced by a fault followed by the ideal factor**: the fault
commutes to the end. -/
theorem prodUpTo_update_mul (U : ℕ → Matrix X X ℂ) (k : ℕ) (W : Matrix X X ℂ)
    (hW : ∀ t, t ≠ k → W * U t = U t * W) :
    ∀ n, prodUpTo (Function.update U k (W * U k)) n = (if k < n then W else 1) * prodUpTo U n
  | 0 => by simp [prodUpTo_zero]
  | n + 1 => by
    rw [prodUpTo_succ, prodUpTo_update_mul U k W hW n, prodUpTo_succ]
    by_cases h : n = k
    · subst h
      simp [Matrix.mul_assoc]
    · rw [Function.update_of_ne h]
      by_cases h' : k < n
      · rw [ite_eq_left h', ite_eq_left (by omega), ← Matrix.mul_assoc, ← hW n h,
          Matrix.mul_assoc]
      · rw [ite_eq_right h', ite_eq_right (by omega), Matrix.one_mul, Matrix.one_mul]

end Prod

theorem prodUpTo_kr (A : ℕ → Matrix V V ℂ) (B : ℕ → Matrix Rg Rg ℂ) :
    ∀ n, prodUpTo (fun t => kr (A t) (B t)) n = kr (prodUpTo A n) (prodUpTo B n)
  | 0 => kr_one.symm
  | n + 1 => by rw [prodUpTo_succ, prodUpTo_kr A B n, kr_mul]; rfl

theorem prodUpTo_ctrl (P : ℕ → Rg → Matrix V V ℂ) :
    ∀ n, prodUpTo (fun t => ctrl (P t)) n = ctrl fun r => prodUpTo (fun t => P t r) n
  | 0 => ctrl_one.symm
  | n + 1 => by rw [prodUpTo_succ, prodUpTo_ctrl P n, ctrl_mul]; rfl

theorem prodUpTo_lift0 (g : ℕ → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    ∀ n, prodUpTo (fun t => lift0 (g t)) n = lift0 (prodUpTo g n)
  | 0 => by
    rw [prodUpTo_zero, prodUpTo_zero]
    ext w v
    simp only [lift0, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : b1 w = b1 v ∧ b2 w = b2 v
    · rw [ite_eq_left h1]
      by_cases h0 : b0 w = b0 v
      · rw [ite_eq_left h0, ite_eq_left]
        rw [← gl_b w, ← gl_b v, h0, h1.1, h1.2]
      · rw [ite_eq_right h0, ite_eq_right]
        rintro rfl
        exact h0 rfl
    · rw [ite_eq_right h1, ite_eq_right]
      rintro rfl
      exact h1 ⟨rfl, rfl⟩
  | n + 1 => by rw [prodUpTo_succ, prodUpTo_lift0 g n, lift0_mul]; rfl

theorem prodUpTo_piKron {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ → ι → Matrix F2 F2 ℂ) :
    ∀ n, prodUpTo (fun t => piKron (K t)) n = piKron fun q => prodUpTo (fun t => K t q) n
  | 0 => by
    rw [prodUpTo_zero]
    exact piKron_one.symm
  | n + 1 => by rw [prodUpTo_succ, prodUpTo_piKron K n, piKron_mul]; rfl

theorem prodUpTo_permM {α : Type} [Fintype α] [DecidableEq α] (f : ℕ → α → α) (g : ℕ → α → α)
    (hg0 : g 0 = id) (hg : ∀ t, f t ∘ g t = g (t + 1)) :
    ∀ n, prodUpTo (fun t => DepthOne.permM (f t)) n = DepthOne.permM (g n)
  | 0 => by rw [prodUpTo_zero, hg0, DepthOne.permM_id]
  | n + 1 => by rw [prodUpTo_succ, prodUpTo_permM f g hg0 hg n, permM_mul, hg]

/-! ### Transversal `CNOT`s one qubit pair at a time -/

/-- The index `t mod 7` in `Fin 7`. -/
def fin7 (t : ℕ) : Fin 7 := ⟨t % 7, Nat.mod_lt _ (by norm_num)⟩

theorem fin7_val_of_lt {t : ℕ} (h : t < 7) : (fin7 t).val = t := Nat.mod_eq_of_lt h

/-- The basis-state map of the `CNOT` from the qubit `(c, k)` to the qubit `(g, k)`. -/
def cnot1Map (c g : Fin 3) (k : Fin 7) (v : V) : V :=
  fun q => v q + if q = (g, k) then v (c, k) else 0

/-- **The `CNOT` from the qubit `(c, k)` to the qubit `(g, k)`.** -/
noncomputable def cx1 (c g : Fin 3) (k : Fin 7) : Matrix V V ℂ := DepthOne.permM (cnot1Map c g k)

/-- The basis-state map of the `CNOT`s of the first `n` qubit pairs. -/
def cnotUpTo (c g : Fin 3) (n : ℕ) (v : V) : V :=
  fun q => v q + if q.1 = g ∧ q.2.val < n then v (c, q.2) else 0

theorem cnot1Map_comp_cnotUpTo {c g : Fin 3} (h : c ≠ g) (n : ℕ) :
    cnot1Map c g (fin7 n) ∘ cnotUpTo c g n =
      if n < 7 then cnotUpTo c g (n + 1) else cnot1Map c g (fin7 n) ∘ cnotUpTo c g n := by
  split_ifs with hn
  · funext v q
    have hc : cnotUpTo c g n v (c, fin7 n) = v (c, fin7 n) := by simp [cnotUpTo, h]
    simp only [Function.comp_apply, cnot1Map, hc]
    obtain ⟨q1, q2⟩ := q
    simp only [cnotUpTo, Prod.mk.injEq]
    have hf : (fin7 n).val = n := fin7_val_of_lt hn
    by_cases h1 : q1 = g
    · subst h1
      by_cases h2 : q2 = fin7 n
      · subst h2
        simp [hf]
      · have h2' : q2.val ≠ n := fun h' => h2 (Fin.ext (h'.trans hf.symm))
        by_cases h3 : q2.val < n
        · simp [h2, h3, show q2.val < n + 1 by omega]
        · simp [h2, h3, show ¬q2.val < n + 1 by omega]
    · simp [h1]
  · rfl

theorem cnotUpTo_zero (c g : Fin 3) : cnotUpTo c g 0 = id := by
  funext v q
  simp [cnotUpTo]

theorem cnotUpTo_seven (c g : Fin 3) : cnotUpTo c g 7 = cnotMap c g := by
  funext v q
  simp [cnotUpTo, cnotMap, q.2.isLt]

theorem cnotMat_eq_permM {c g : Fin 3} (h : c ≠ g) :
    cnotMat (ι := Fin 7) c g = DepthOne.permM (cnotMap c g) := by
  ext x y
  simp only [cnotMat, LinearMap.toMatrix'_apply, LinearMap.funLeft_apply, DepthOne.permM_apply]
  have e : cnotMap c g x = y ↔ x = cnotMap c g y := by
    constructor
    · rintro rfl
      rw [cnotMap_cnotMap h]
    · rintro rfl
      rw [cnotMap_cnotMap h]
  by_cases h' : x = cnotMap c g y
  · rw [Pi.single_apply, ite_eq_left (e.2 h'), ite_eq_left h']
  · rw [Pi.single_apply, ite_eq_right (fun h'' => h' (e.1 h'')), ite_eq_right h']

theorem prodUpTo_cx1_le {c g : Fin 3} (h : c ≠ g) : ∀ n, n ≤ 7 →
    prodUpTo (fun t => cx1 c g (fin7 t)) n = DepthOne.permM (cnotUpTo c g n)
  | 0, _ => by rw [prodUpTo_zero, cnotUpTo_zero, DepthOne.permM_id]
  | n + 1, hn => by
    rw [prodUpTo_succ, prodUpTo_cx1_le h n (by omega), cx1, permM_mul,
      cnot1Map_comp_cnotUpTo h n, ite_eq_left (by omega)]

/-- **The `CNOT`s of the seven qubit pairs, one at a time, are the transversal `CNOT`.** -/
theorem prodUpTo_cx1 {c g : Fin 3} (h : c ≠ g) :
    prodUpTo (fun t => cx1 c g (fin7 t)) 7 = cnotMat c g := by
  rw [cnotMat_eq_permM h, ← cnotUpTo_seven, prodUpTo_cx1_le h 7 le_rfl]

theorem isSupportedOn_cx1 {c g : Fin 3} (k : Fin 7) :
    Matrix.IsSupportedOn (X := fun _ : Fin 3 × Fin 7 => F2) (cx1 c g k) {(c, k), (g, k)} := by
  refine isSupportedOn_permM _ _ (fun τ q hq => ?_) (fun τ τ' he q hq => ?_)
  · have : q ≠ (g, k) := fun h' => hq (by simp [h'])
    simp [cnot1Map, this]
  · simp only [cnot1Map]
    rw [he q hq, he (c, k) (by simp)]

theorem cx1_mul_self {c g : Fin 3} (h : c ≠ g) (k : Fin 7) : cx1 c g k * cx1 c g k = 1 := by
  rw [cx1, permM_mul]
  convert DepthOne.permM_id
  funext v q
  simp only [Function.comp_apply, cnot1Map, id]
  by_cases hq : q = (g, k)
  · subst hq
    have : ((c, k) : Fin 3 × Fin 7) ≠ (g, k) := by simp [h]
    simp [this, add_assoc, PauliFrame.f2_add_self]
  · simp [hq]

theorem cnot1Map_cnot1Map {c g : Fin 3} (h : c ≠ g) (k : Fin 7) (v : V) :
    cnot1Map c g k (cnot1Map c g k v) = v := by
  funext q
  simp only [cnot1Map]
  by_cases hq : q = (g, k)
  · subst hq
    have : ((c, k) : Fin 3 × Fin 7) ≠ (g, k) := by simp [h]
    simp [this, add_assoc, PauliFrame.f2_add_self]
  · simp [hq]

theorem cx1_conjTranspose {c g : Fin 3} (h : c ≠ g) (k : Fin 7) : (cx1 c g k)ᴴ = cx1 c g k := by
  ext x y
  simp only [cx1, conjTranspose_apply, DepthOne.permM_apply]
  have e : y = cnot1Map c g k x ↔ x = cnot1Map c g k y := by
    constructor
    · rintro rfl
      rw [cnot1Map_cnot1Map h]
    · rintro rfl
      rw [cnot1Map_cnot1Map h]
  by_cases h' : x = cnot1Map c g k y
  · rw [ite_eq_left (e.2 h'), ite_eq_left h', star_one]
  · rw [ite_eq_right (fun h'' => h' (e.1 h'')), ite_eq_right h', star_zero]

/-! ### The preparation of the ancillas -/

/-- **The preparation of the ancilla block `c` in the state `ζ`**, the Kraus operator for the
basis state `x` found on the block: `|ζ⟩⟨x|` on the block, the identity on the other blocks. -/
def resetV (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) : Matrix V V ℂ :=
  Matrix.of fun w v => if (fun i => v (c, i)) = x ∧ (∀ q : Fin 3 × Fin 7, q.1 ≠ c → w q = v q)
    then ζ (fun i => w (c, i)) else 0

theorem gl_eq_off_one (d a b d' a' b' : Fin 7 → F2) :
    (∀ q : Fin 3 × Fin 7, q.1 ≠ 1 → gl d a b q = gl d' a' b' q) ↔ d = d' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨funext fun i => h (0, i) (by simp), funext fun i => h (2, i) (by simp)⟩
  · rintro ⟨rfl, rfl⟩ ⟨c, i⟩ hc
    fin_cases c
    · rfl
    · exact absurd rfl hc
    · rfl

theorem gl_eq_off_two (d a b d' a' b' : Fin 7 → F2) :
    (∀ q : Fin 3 × Fin 7, q.1 ≠ 2 → gl d a b q = gl d' a' b' q) ↔ d = d' ∧ a = a' := by
  constructor
  · intro h
    exact ⟨funext fun i => h (0, i) (by simp), funext fun i => h (1, i) (by simp)⟩
  · rintro ⟨rfl, rfl⟩ ⟨c, i⟩ hc
    fin_cases c
    · rfl
    · rfl
    · exact absurd rfl hc

theorem resetV_one_gl (ζ : (Fin 7 → F2) → ℂ) (x d a b d' a' b' : Fin 7 → F2) :
    resetV 1 ζ x (gl d a b) (gl d' a' b') = if a' = x ∧ d = d' ∧ b = b' then ζ a else 0 := by
  simp only [resetV, Matrix.of_apply, gl_one, gl_eq_off_one]

theorem resetV_two_gl (ζ : (Fin 7 → F2) → ℂ) (y d a b d' a' b' : Fin 7 → F2) :
    resetV 2 ζ y (gl d a b) (gl d' a' b') = if b' = y ∧ d = d' ∧ a = a' then ζ b else 0 := by
  simp only [resetV, Matrix.of_apply, gl_two, gl_eq_off_two]

theorem resetV_mul_resetV_gl (ζz ζp : (Fin 7 → F2) → ℂ) (x y d0 a0 c0 d a' b' : Fin 7 → F2) :
    (resetV 2 ζp y * resetV 1 ζz x) (gl d0 a0 c0) (gl d a' b') =
      if a' = x ∧ b' = y ∧ d0 = d then ζz a0 * ζp c0 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (gl d0 a0 b')]
  · rw [resetV_two_gl, resetV_one_gl]
    by_cases h1 : a' = x <;> by_cases h2 : b' = y <;> by_cases h3 : d0 = d <;> simp [h1, h2, h3]
    ring
  · intro w _ hw
    rw [← gl_b w] at hw ⊢
    rw [resetV_two_gl, resetV_one_gl]
    by_cases h1 : b2 w = y ∧ d0 = b0 w ∧ a0 = b1 w
    · by_cases h2 : a' = x ∧ b0 w = d ∧ b2 w = b'
      · exfalso
        apply hw
        rw [h1.2.1, h1.2.2, h2.2.2]
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem embedLin_tensor_gl (ζz ζp : (Fin 7 → F2) → ℂ) (d0 a0 c0 d : Fin 7 → F2) :
    embedLin (tensor (pairEquiv (Fin 7)) ζz ζp) (gl d0 a0 c0) d =
      if d0 = d then ζz a0 * ζp c0 else 0 := by
  simp only [PauliFrame.ECCircuit.attach, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, tensor]
  rfl

/-- **The two ancilla preparations on the ancilla blocks found in `x`, `y`**, sliced at the input
values `a'`, `b'` of the ancilla blocks: the data with the ancilla state `ζz ⊗ ζp` attached. -/
theorem resetV_mul_inj (ζz ζp : (Fin 7 → F2) → ℂ) (x y a' b' : Fin 7 → F2) :
    resetV 2 ζp y * resetV 1 ζz x * inj a' b' =
      (if a' = x ∧ b' = y then (1 : ℂ) else 0) • embedLin (tensor (pairEquiv (Fin 7)) ζz ζp) := by
  ext v d
  obtain ⟨d0, a0, c0, rfl⟩ : ∃ d0 a0 c0, v = gl d0 a0 c0 := ⟨_, _, _, (gl_b v).symm⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (gl d a' b')]
  · rw [show inj a' b' (gl d a' b') d = 1 by simp [inj], mul_one, resetV_mul_resetV_gl,
      Matrix.smul_apply, embedLin_tensor_gl]
    by_cases h1 : a' = x <;> by_cases h2 : b' = y <;> by_cases h3 : d0 = d <;> simp [h1, h2, h3]
  · intro w _ hw
    simp [inj, hw]
  · intro h
    exact absurd (mem_univ _) h

/-! ### The classically controlled corrections -/

open Hamming743 in
/-- The `X` correction of the data qubit `k` from its copies `(1, ·, k)` of the record of the
`|+̄⟩` ancilla: the `k`-th bit of the minimum-weight decoding of their syndrome. -/
noncomputable def corrX (ρ : Rg) (k : Fin 7) : F2 :=
  LinearCode.minWeightDecoder checkMatrix (checkMatrix *ᵥ fun j => ρ (1, j, k)) k

open Hamming743 in
/-- The `Z` correction of the data qubit `k` from its copies `(0, ·, k)` of the record of the
`|0̄⟩` ancilla. -/
noncomputable def corrZ (ρ : Rg) (k : Fin 7) : F2 :=
  LinearCode.minWeightDecoder checkMatrix (checkMatrix *ᵥ fun j => ρ (0, j, k)) k

/-- The corrections of the data qubits satisfying `S`, as a Pauli operator on the data block. -/
noncomputable def cpS (ρ : Rg) (S : Fin 7 → Prop) [DecidablePred S] : Pauli (Fin 7) :=
  ⟨fun k => if S k then corrX ρ k else 0, fun k => if S k then corrZ ρ k else 0, 0⟩

theorem cpS_congr (ρ : Rg) {S S' : Fin 7 → Prop} [DecidablePred S] [DecidablePred S']
    (h : ∀ k, S k ↔ S' k) : cpS ρ S = cpS ρ S' := by
  have e : S = S' := funext fun k => propext (h k)
  subst e
  congr

theorem cpS_mul (ρ : Rg) (S S' : Fin 7 → Prop) [DecidablePred S] [DecidablePred S']
    (h : ∀ k, S k → ¬S' k) : cpS ρ S * cpS ρ S' = cpS ρ fun k => S k ∨ S' k := by
  refine GenPauli.ext (funext fun k => ?_) (funext fun k => ?_) ?_
  · simp only [GenPauli.mul_x, Pi.add_apply, cpS]
    by_cases h1 : S k
    · simp [h1, h k h1]
    · by_cases h2 : S' k <;> simp [h1, h2]
  · simp only [GenPauli.mul_z, Pi.add_apply, cpS]
    by_cases h1 : S k
    · simp [h1, h k h1]
    · by_cases h2 : S' k <;> simp [h1, h2]
  · simp only [GenPauli.mul_phase, cpS, add_zero]
    rw [show (fun k => if S k then corrZ ρ k else 0) ⬝ᵥ (fun k => if S' k then corrX ρ k else 0)
      = 0 from Finset.sum_eq_zero fun k _ => by
        by_cases h1 : S k
        · simp [h1, h k h1]
        · simp [h1]]
    simp

theorem cpS_false (ρ : Rg) : cpS ρ (fun _ => False) = 1 := by
  refine GenPauli.ext (funext fun k => ?_) (funext fun k => ?_) rfl <;> rfl

theorem lift0_one : lift0 1 = 1 := by
  have h := prodUpTo_lift0 (fun _ => 1) 0
  simpa [prodUpTo_zero] using h.symm

/-- **The corrections of the data qubits `a, …, a + n - 1`, one at a time**, controlled by their
private copies of the records. -/
theorem prodUpTo_corr (ρ : Rg) (a : ℕ) : ∀ n, a + n ≤ 7 →
    prodUpTo (fun t => lift0 (Pauli.toMatrix (cpS ρ fun k => k = fin7 (a + t)))) n =
      lift0 (Pauli.toMatrix (cpS ρ fun k => a ≤ k.val ∧ k.val < a + n))
  | 0, _ => by
    rw [prodUpTo_zero, cpS_congr ρ (S' := fun _ => False) (fun k => by simp), cpS_false,
      map_one, lift0_one]
  | n + 1, h => by
    rw [prodUpTo_succ, prodUpTo_corr ρ a n (by omega), lift0_mul, ← map_mul, cpS_mul]
    · refine congrArg _ (congrArg _ ?_)
      refine cpS_congr ρ fun k => ?_
      have hf : (fin7 (a + n)).val = a + n := fin7_val_of_lt (by omega)
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · omega
        · omega
      · rintro ⟨h1, h2⟩
        by_cases hk : k.val = a + n
        · exact Or.inl (Fin.ext (hk.trans hf.symm))
        · exact Or.inr ⟨h1, by omega⟩
    · rintro k rfl ⟨_, h2⟩
      have hf : (fin7 (a + n)).val = a + n := fin7_val_of_lt (by omega)
      omega

/-! ### Product operators on the register -/

theorem piKron_ECQ (K : ECQ → Matrix F2 F2 ℂ) :
    piKron K = kr (piKron (K ∘ Sum.inl)) (piKron (K ∘ Sum.inr)) := by
  ext σ τ
  simp only [piKron_apply, kr_apply, Fintype.prod_sum_type, Function.comp_apply]

theorem piKron_block0 (F : Fin 7 → Matrix F2 F2 ℂ) :
    piKron (fun q : Fin 3 × Fin 7 => if q.1 = 0 then F q.2 else 1) = lift0 (piKron F) := by
  ext w v
  simp only [piKron_apply, lift0, Matrix.of_apply, Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false, Matrix.one_apply]
  rw [Finset.prod_ite_zero, Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, forall_const]
  have e1 : (∀ i, w (1, i) = v (1, i)) ↔ b1 w = b1 v := by simp [funext_iff, b1]
  have e2 : (∀ i, w (2, i) = v (2, i)) ↔ b2 w = b2 v := by simp [funext_iff, b2]
  simp only [e1, e2]
  by_cases h1 : b1 w = b1 v <;> by_cases h2 : b2 w = b2 v <;> simp [h1, h2, b0]

/-! ### The minimum-weight decoder of the Hamming code -/

open Hamming743 in
theorem exists_weight_le_one (s : Fin 3 → F2) :
    ∃ k : Option (Fin 7), checkMatrix *ᵥ (match k with
      | none => 0
      | some k => Pi.single k 1) = s := by
  revert s
  decide

theorem hammingNorm_single_le' (k : Fin 7) :
    hammingNorm (Pi.single (M := fun _ : Fin 7 => F2) k 1) ≤ 1 := by
  unfold hammingNorm
  calc _ ≤ ({k} : Finset (Fin 7)).card := Finset.card_le_card fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_singleton]
          by_contra h
          exact hi (Pi.single_eq_of_ne h _)
    _ = 1 := Finset.card_singleton k

open Hamming743 in
/-- **The minimum-weight decoder of the Hamming code returns words of weight at most one**: every
syndrome is that of an error of weight at most one (the code is perfect). -/
theorem decoder_eq_zero_off (s : Fin 3 → F2) :
    ∃ k1 : Fin 7, ∀ k, k ≠ k1 → LinearCode.minWeightDecoder checkMatrix s k = 0 := by
  obtain ⟨k, hk⟩ := exists_weight_le_one s
  have hw : hammingNorm (LinearCode.minWeightDecoder checkMatrix s) ≤ 1 := by
    refine (LinearCode.hammingNorm_minWeightDecoder_le hk).trans ?_
    rcases k with _ | k
    · simp
    · exact hammingNorm_single_le' k
  by_cases h0 : ∃ k1, LinearCode.minWeightDecoder checkMatrix s k1 ≠ 0
  · obtain ⟨k1, hk1⟩ := h0
    refine ⟨k1, fun k hk => ?_⟩
    by_contra hne
    have hsub : ({k, k1} : Finset (Fin 7)) ⊆
        Finset.univ.filter (fun i => LinearCode.minWeightDecoder checkMatrix s i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simpa
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hk] at h2
    have e : hammingNorm (LinearCode.minWeightDecoder checkMatrix s) =
        (Finset.univ.filter (fun i => LinearCode.minWeightDecoder checkMatrix s i ≠ 0)).card :=
      rfl
    omega
  · push Not at h0
    exact ⟨0, fun k _ => h0 k⟩

end SteaneCh

end HilbertMB
