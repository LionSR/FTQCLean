/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordLaw
import FTQCLean.Clifford.Matrix.Gates

/-!
# The logical law of a Clifford circuit on blocks of logical qubits

Gottesman (arXiv:1310.2984, Section 6, l.441–445) performs a logical Clifford gate `U` by
teleporting a block through the state `(I ⊗ U)|Φ⟩`. The phase-point calculus of such a
teleportation with the Bell outcome forgotten (`SingleShotBlocks.TeleChain.sum_ppCoef_idealState`)
asks for a Pauli normaliser: `U X^a Z^b = c X^{a'} Z^{b'} U` with `(a' | b') = Γ (a | b)` for a
frame map `Γ` and `|c| = 1`. This file supplies that hypothesis for every circuit of elementary
Clifford gates, defines the
target law of a logical Clifford circuit on blocks of logical qubits, and identifies the ideal
state of a chain of teleported gates that teleports each gate out to a spare block and back.

## Main definitions

* `CliffordCircuit.frameLin`: the frame map of a circuit, a linear map of the phase space.
* `CliffordWord.CliffStep`: a step of a logical Clifford circuit on `Bd` blocks of `K` logical
  qubits (a CNOT, a Hadamard or a phase gate); `CliffordWord.cliffWord`: its unitary.
* `CliffordWord.inputVec`: the product of `|0⟩` and `|+⟩` states; `CliffordWord.cliffLaw`: the
  Born law of the word on that input, every block read in the `Z` or the `X` basis;
  `CliffordWord.cliffLawOn`: the Born law of the word on any input matrix
  (`CliffordWord.cliffLaw_eq_cliffLawOn`).
* `CliffordWord.clearState`: the state with the blocks of a set replaced by `A(0, 0)`.

## Main statements

* `CliffordCircuit.toMatrix_mul_pmat`: the matrix of a circuit normalizes the Pauli operators
  with the frame map `frameLin`, with a phase of norm one.
* `CliffordWord.mixedBorn_vecMulVec`: the Born law of a pure state in the mixed basis.
* `CliffordWord.moveState_moveState`: teleporting a block out and back clears the two ancillas.
* `CliffordWord.idealState_outBack`: a chain that teleports every gate out to a spare block and
  back has, after every pair of steps, the ideal state of the word of its gates and links with
  the spare blocks cleared; `CliffordWord.mixedBorn_idealState_outBack` is its output law.
* `CliffordWord.blockGate_hadamard`, `CliffordWord.blockGate_phaseGate`,
  `CliffordWord.blockGate_cnot`: the elementary gates on one block are the elementary gates on
  the corresponding qubits of the register.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport

/-! ### The frame map of a Clifford circuit -/

namespace CliffordCircuit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The frame map of a Clifford circuit** (Gottesman arXiv:1310.2984, Section 6, l.441–445):
the binary symplectic matrix of the automorphism of the Pauli group that the circuit induces,
as a linear map of the phase space `Symp ι F2`. -/
def frameLin (C : CliffordCircuit ι) : Symp ι F2 →ₗ[F2] Symp ι F2 :=
  Matrix.mulVecLin (toPauliAut C).symplecticMatrix

/-- The frame map sends the point of a Pauli operator to the point of its image. -/
theorem frameLin_apply (C : CliffordCircuit ι) (p : Symp ι F2) :
    C.frameLin p = (C.apply (GenPauli.ofSymp p)).toSymp := by
  rw [frameLin, Matrix.mulVecLin_apply, PauliAut.symplecticMatrix_mulVec, toPauliAut_apply]

/-- **The matrix of a Clifford circuit is a Pauli normaliser** with the frame map `frameLin`:
`U X^a Z^b = c X^{a'} Z^{b'} U` with `(a' | b') = frameLin (a | b)` and `|c| = 1`
(Gottesman arXiv:1310.2984, Section 6, l.441–445). -/
theorem toMatrix_mul_pmat (C : CliffordCircuit ι) (p : Symp ι F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ toMatrix C * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (C.frameLin p)) (Symp.z (C.frameLin p)) * toMatrix C) := by
  refine ⟨Complex.I ^ (C.apply (GenPauli.ofSymp p)).phase.val, by simp, ?_⟩
  have h1 : ∀ q : Symp ι F2, pmat (Symp.x q) (Symp.z q) = Pauli.toMatrix (GenPauli.ofSymp q) :=
    fun _ => rfl
  rw [h1, h1, toMatrix_mul_toMatrix, frameLin_apply]
  conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp (C.apply (GenPauli.ofSymp p))]
  rw [map_mul, Pauli.toMatrix_scalar, smul_mul, one_mul, smul_mul]

/-- The frame map of the Hadamard gate on qubit `j` exchanges the two coordinates of `j`. -/
theorem frameLin_H (j : ι) (p : Symp ι F2) :
    frameLin [CliffordGate.H j] p = Symp.mk (Function.update (Symp.x p) j (Symp.z p j))
      (Function.update (Symp.z p) j (Symp.x p j)) := by
  rw [frameLin_apply]
  rfl

/-- The frame map of the phase gate on qubit `j` adds the `X` coordinate of `j` to its `Z`
coordinate. -/
theorem frameLin_S (j : ι) (p : Symp ι F2) :
    frameLin [CliffordGate.S j] p =
      Symp.mk (Symp.x p) (Function.update (Symp.z p) j (Symp.z p j + Symp.x p j)) := by
  rw [frameLin_apply]
  rfl

/-- The frame map of the CNOT from `c` to `t` adds the `X` coordinate of `c` to that of `t` and
the `Z` coordinate of `t` to that of `c`. -/
theorem frameLin_CNOT {c t : ι} (h : c ≠ t) (p : Symp ι F2) :
    frameLin [CliffordGate.CNOT c t h] p =
      Symp.mk (Function.update (Symp.x p) t (Symp.x p t + Symp.x p c))
        (Function.update (Symp.z p) c (Symp.z p c + Symp.z p t)) := by
  rw [frameLin_apply]
  rfl

/-- The frame map of the empty circuit is the identity. -/
theorem frameLin_nil (p : Symp ι F2) : frameLin ([] : CliffordCircuit ι) p = p := by
  rw [frameLin_apply]
  exact GenPauli.toSymp_ofSymp p

/-- The frame map of a concatenation is the composite of the frame maps. -/
theorem frameLin_append (C C' : CliffordCircuit ι) (p : Symp ι F2) :
    frameLin (C ++ C') p = frameLin C' (frameLin C p) := by
  simp only [frameLin, Matrix.mulVecLin_apply, toPauliAut_append, PauliAut.symplecticMatrix_mul,
    Matrix.mulVec_mulVec]

end CliffordCircuit

namespace CliffordWord

/-! ### Logical Clifford circuits on blocks -/

section Word

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **A step of a logical Clifford circuit** on `Bd` blocks of logical qubits `K`
(Gottesman arXiv:1310.2984, Theorem 1 and Section 6, l.441–445): a CNOT between two distinct
logical qubits, a Hadamard gate or a phase gate on one logical qubit. -/
inductive CliffStep (Bd : ℕ) (K : Type) where
  /-- The CNOT from the logical qubit `c` to the logical qubit `t`. -/
  | cnot (c t : Fin Bd × K) (h : c ≠ t)
  /-- The Hadamard gate on the logical qubit `q`. -/
  | had (q : Fin Bd × K)
  /-- The phase gate on the logical qubit `q`. -/
  | phase (q : Fin Bd × K)

/-- The elementary Clifford gate of a step on the logical qubits `Fin Bd × K`. -/
def CliffStep.gate : CliffStep Bd K → CliffordGate (Fin Bd × K)
  | .cnot c t h => .CNOT c t h
  | .had q => .H q
  | .phase q => .S q

/-- **The unitary of a logical Clifford circuit**: the product of the matrices of its steps, the
first step rightmost (Gottesman arXiv:1310.2984, Section 6, l.441–445). -/
noncomputable def cliffWord (C : List (CliffStep Bd K)) :
    Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ :=
  CliffordCircuit.toMatrix (C.map CliffStep.gate)

/-- **The unitary of a logical Clifford circuit is a Pauli normaliser**, with the frame map of
its circuit of elementary gates. -/
theorem cliffWord_mul_pmat (C : List (CliffStep Bd K)) (p : Symp (Fin Bd × K) F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ cliffWord C * pmat (Symp.x p) (Symp.z p) =
      c • (pmat (Symp.x (CliffordCircuit.frameLin (C.map CliffStep.gate) p))
        (Symp.z (CliffordCircuit.frameLin (C.map CliffStep.gate) p)) * cliffWord C) :=
  CliffordCircuit.toMatrix_mul_pmat _ p

/-- The unitary of a concatenation of circuits: the second after the first. -/
theorem cliffWord_append (C C' : List (CliffStep Bd K)) :
    cliffWord (C ++ C') = cliffWord C' * cliffWord C := by
  induction C with
  | nil => simp [cliffWord, CliffordCircuit.toMatrix]
  | cons s C ih =>
    simp only [List.cons_append, cliffWord, List.map_cons, CliffordCircuit.toMatrix] at ih ⊢
    rw [ih, Matrix.mul_assoc]

/-- **The logical input state** `⊗ |0⟩ ⊗ |+⟩`: the logical qubit `(i, k)` is prepared in `|0⟩`
if `inp i k = false` and in `|+⟩` if `inp i k = true` (the input of Gottesman
arXiv:1310.2984, Theorem 1). Its amplitude at `u` is `2^{-n/2}` if `u` vanishes on the qubits
prepared in `|0⟩`, `n` the number of qubits prepared in `|+⟩`, and `0` otherwise. -/
noncomputable def inputVec (inp : Fin Bd → K → Bool) : (Fin Bd × K → F2) → ℂ :=
  fun u => if ∀ p : Fin Bd × K, inp p.1 p.2 = false → u p = 0 then
    (((Real.sqrt ((2 : ℝ) ^ #(univ.filter fun p : Fin Bd × K => inp p.1 p.2 = true)))⁻¹ : ℝ) : ℂ)
    else 0

/-- **The output law of a logical Clifford circuit** (Gottesman arXiv:1310.2984, Theorem 1 and
Section 6, l.441–445): the Born law of the circuit `cliffWord C` applied to the input state
`inputVec inp`, every block `i` read in the logical `Z` basis (`bas i = false`, the outcome in
the first component) or the logical `X` basis (`bas i = true`, the outcome in the second
component), as `PhaseTeleport.mixedBorn` of the pure output state. -/
noncomputable def cliffLaw (inp : Fin Bd → K → Bool) (bas : Fin Bd → Bool)
    (C : List (CliffStep Bd K)) : (Fin Bd → (K → F2) × (K → F2)) → ℝ :=
  mixedBorn (vecMulVec (cliffWord C *ᵥ inputVec inp) (star (cliffWord C *ᵥ inputVec inp))) bas

/-- **The output law of a logical Clifford circuit on an input matrix** `σ` (Gottesman
arXiv:1310.2984, Section 6, l.441–445): the Born law `PhaseTeleport.mixedBorn` of
`U_C σ U_C†`, `U_C = cliffWord C`, every block `i` read in the logical `Z` basis
(`bas i = false`) or the logical `X` basis (`bas i = true`). -/
noncomputable def cliffLawOn (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (bas : Fin Bd → Bool) (C : List (CliffStep Bd K)) : (Fin Bd → (K → F2) × (K → F2)) → ℝ :=
  mixedBorn (cliffWord C * σ * (cliffWord C)ᴴ) bas

/-- The output law of a logical Clifford circuit on the input `inputVec inp` is its law on the
input matrix `|in⟩⟨in|`. -/
theorem cliffLaw_eq_cliffLawOn (inp : Fin Bd → K → Bool) (bas : Fin Bd → Bool)
    (C : List (CliffStep Bd K)) :
    cliffLaw inp bas C = cliffLawOn (vecMulVec (inputVec inp) (star (inputVec inp))) bas C := by
  rw [cliffLawOn, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  rfl

end Word

/-! ### Born probabilities of pure states -/

section Pure

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The mixed-basis Born law of a pure state** `|ψ⟩⟨ψ|` is the squared norm of the amplitude
`⟨b_y|ψ⟩` of the outcome `y` in the mixed basis (`PhaseTeleport.mixedVec`), for the outcomes
with no component that the bases do not read, and `0` for the others. -/
theorem mixedBorn_vecMulVec (ψ : (Fin B × K → F2) → ℂ) (bas : Fin B → Bool)
    (y : Fin B → (K → F2) × (K → F2)) :
    mixedBorn (vecMulVec ψ (star ψ)) bas y =
      if ∀ i, LogicalCSS.selPair (bas i) (y i) = y i then
        ‖star (mixedVec bas y) ⬝ᵥ ψ‖ ^ 2 else 0 := by
  unfold mixedBorn
  split_ifs
  · rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
      star_dotProduct, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  · rfl

end Pure

/-! ### Clearing blocks -/

section Clear

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K] (sp : Fin B → Prop) [DecidablePred sp]

/-- The points of the blocks with the blocks of `sp` set to `0`. -/
def clearPt (F : Fin B → Symp K F2) : Fin B → Symp K F2 :=
  fun i => if sp i then 0 else F i

/-- The bits with the blocks of `sp` cleared. -/
def clearBits (x : Fin B × K → Bool) : Fin B × K → Bool :=
  fun p => if sp p.1 then false else x p

/-- **Clearing the blocks of `sp`** (Gottesman arXiv:1310.2984, Section 6, l.441–445: the
measured and the vacated blocks of a teleported gate): the linear map sending the phase-point
operator `A(x, z)` to `A(x', z')`, `(x', z')` the point with the blocks of `sp` set to `0`. As every
phase-point operator has trace one, it traces out the blocks of `sp` and leaves the operator
`A(0, 0)` on them. -/
noncomputable def clearState (τ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ :=
  ∑ x, ∑ z, ppCoef τ x z • ppoB (clearBits sp x) (clearBits sp z)

omit [Fintype K] [DecidableEq K] in
theorem blkOf_bpt_clearBits (x z : Fin B × K → Bool) :
    FTQCLean.Tower.blockFrame (bpt (clearBits sp x) (clearBits sp z)) =
      clearPt sp (FTQCLean.Tower.blockFrame (bpt x z)) := by
  funext i o
  rcases o with q | q <;> by_cases h : sp i <;> simp [FTQCLean.Tower.blockFrame, bpt, clearBits,
      clearPt, h]

/-- **Clearing blocks clears the points**: the coefficients of the cleared state, weighted by `G`
at the points of the blocks, are those of `τ` weighted by `G` at the cleared points. -/
theorem sum_ppCoef_clearState_mul (τ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (G : (Fin B → Symp K F2) → ℂ) :
    ∑ x, ∑ z, ppCoef (clearState sp τ) x z * G (FTQCLean.Tower.blockFrame (bpt x z)) =
      ∑ x, ∑ z, ppCoef τ x z * G (clearPt sp (FTQCLean.Tower.blockFrame (bpt x z))) := by
  have h4 : ∀ f : (Fin B × K → Bool) → (Fin B × K → Bool) → (Fin B × K → Bool) →
      (Fin B × K → Bool) → ℂ, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
    intro f
    calc _ = ∑ a, ∑ c, ∑ b, ∑ e, f a b c e :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, ∑ e, f a b c e := Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [clearState, ppCoef_sum, ppCoef_smul, ppCoef_ppoB, mul_ite, mul_one, mul_zero,
    Finset.sum_mul, ite_mul, zero_mul]
  rw [h4]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  simp [ite_and, blkOf_bpt_clearBits]

omit [Fintype K] [DecidableEq K] in
/-- The points of the blocks determine the bits. -/
theorem blkOf_bpt_injective {x z x' z' : Fin B × K → Bool}
    (h : FTQCLean.Tower.blockFrame (bpt x z) = FTQCLean.Tower.blockFrame (bpt x' z')) : x = x' ∧ z =
      z' := by
  have hx : ∀ p : Fin B × K, x p = x' p := fun p => by
    have := congrArg (fun F => F p.1 (Sum.inl p.2)) h
    exact F2.ofBool_injective (by simpa [FTQCLean.Tower.blockFrame, bpt] using this)
  have hz : ∀ p : Fin B × K, z p = z' p := fun p => by
    have := congrArg (fun F => F p.1 (Sum.inr p.2)) h
    exact F2.ofBool_injective (by simpa [FTQCLean.Tower.blockFrame, bpt] using this)
  exact ⟨funext hx, funext hz⟩

omit sp in
/-- **Two matrices on the blocks are equal** once their coefficients have the same weighted sums
for every weight of the points of the blocks. -/
theorem eq_of_sum_ppCoef_mul {σ τ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ}
    (h : ∀ G : (Fin B → Symp K F2) → ℂ, ∑ x, ∑ z, ppCoef σ x z * G
      (FTQCLean.Tower.blockFrame (bpt x z)) =
      ∑ x, ∑ z, ppCoef τ x z * G (FTQCLean.Tower.blockFrame (bpt x z))) : σ = τ := by
  have hc : ∀ x z, ppCoef σ x z = ppCoef τ x z := by
    intro x z
    have hG : ∀ ρ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ, ∑ x', ∑ z', ppCoef ρ x' z' *
        (if FTQCLean.Tower.blockFrame (bpt x' z') = FTQCLean.Tower.blockFrame (bpt x z) then 1 else
          0) = ppCoef ρ x z := by
      intro ρ
      have he : ∀ x' z' : Fin B × K → Bool, (FTQCLean.Tower.blockFrame (bpt x' z') =
          FTQCLean.Tower.blockFrame (bpt x z)) ↔
          (x' = x ∧ z' = z) := fun x' z' =>
        ⟨blkOf_bpt_injective, fun h => by rw [h.1, h.2]⟩
      simp only [he, mul_ite, mul_one, mul_zero, ite_and]
      simp
    rw [← hG σ, ← hG τ]
    exact h fun F => if F = FTQCLean.Tower.blockFrame (bpt x z) then 1 else 0
  rw [← sum_ppCoef_smul σ, ← sum_ppCoef_smul τ]
  simp only [hc]

/-- Clearing the blocks of `q` after those of `p` clears nothing more when `q ⊆ p`. -/
theorem clearState_clearState_of_imp {p q : Fin B → Prop} [DecidablePred p] [DecidablePred q]
    (hqp : ∀ i, q i → p i) (τ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    clearState q (clearState p τ) = clearState p τ := by
  refine eq_of_sum_ppCoef_mul fun G => ?_
  rw [sum_ppCoef_clearState_mul q _ G, sum_ppCoef_clearState_mul p τ (fun F => G (clearPt q F)),
    sum_ppCoef_clearState_mul p τ G]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => congrArg _ ?_
  congr 1
  funext i
  by_cases hp : p i
  · by_cases hq : q i <;> simp [clearPt, hp, hq]
  · have hq : ¬ q i := fun h => hp (hqp i h)
    simp [clearPt, hp, hq]

/-- **Teleporting a block out and back clears the ancilla blocks**: moving block `d` onto `a₂`
(clearing `d` and `a₁`) and then `a₂` back onto `d` (clearing `a₂` and `a₁`) clears `a₁` and
`a₂` and keeps `d` (Gottesman arXiv:1310.2984, Section 6, l.441–445). -/
theorem moveState_moveState {d a₁ a₂ : Fin B} (h₁ : d ≠ a₁) (h₂ : d ≠ a₂)
    (τ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    moveState a₂ a₁ d (moveState d a₁ a₂ τ) = clearState (fun i => i = a₁ ∨ i = a₂) τ := by
  refine eq_of_sum_ppCoef_mul fun G => ?_
  rw [sum_ppCoef_moveState_mul a₂ a₁ d _ G, sum_ppCoef_moveState_mul d a₁ a₂ τ fun F =>
    G fun i => if i = d then F a₂ else if i = a₂ ∨ i = a₁ then 0 else F i,
    sum_ppCoef_clearState_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => congrArg _ ?_
  congr 1
  funext i
  by_cases hd : i = d
  · subst hd
    simp [clearPt, h₁, h₂]
  · by_cases h₁' : i = a₁
    · subst h₁'
      simp [clearPt, Ne.symm h₁]
    · by_cases h₂' : i = a₂
      · subst h₂'
        simp [clearPt, Ne.symm h₂]
      · simp [clearPt, h₁', h₂', hd]

/-- The gate `1` on a block is the identity. -/
theorem blockGate_one (d : Fin B) :
    blockGate d (1 : Matrix (K → F2) (K → F2) ℂ) = 1 := by
  have h : sumTensor (1 : Matrix (K → F2) (K → F2) ℂ)
      (1 : Matrix ({i : Fin B // i ≠ d} × K → F2) ({i : Fin B // i ≠ d} × K → F2) ℂ) = 1 := by
    ext u v
    simp only [sumTensor, of_apply, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp
    · have hs : ¬ ((fun q => u (Sum.inl q)) = fun q => v (Sum.inl q)) ∨
          ¬ ((fun q => u (Sum.inr q)) = fun q => v (Sum.inr q)) := by
        by_contra hc
        push Not at hc
        exact huv (funext fun s => by
          rcases s with q | q
          exacts [congrFun hc.1 q, congrFun hc.2 q])
      rcases hs with hs | hs <;> simp [hs, huv]
  rw [blockGate, h, submatrix_one_equiv]

/-- **Clearing blocks commutes with a gate on another block**: for any matrix `U` on a block `d`
outside `sp`, clearing the blocks of `sp` after the gate is the gate after clearing. -/
theorem clearState_blockGate_conj {d : Fin B} (hd : ¬ sp d) (U : Matrix (K → F2) (K → F2) ℂ)
    (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    clearState sp (blockGate d U * σ * (blockGate d U)ᴴ) =
      blockGate d U * clearState sp σ * (blockGate d U)ᴴ := by
  have hb : ∀ x z : Fin B × K → Bool, ppoB (fun q => x (d, q)) (fun q => z (d, q)) =
      ppoB (ofF (Symp.x (FTQCLean.Tower.blockFrame (bpt x z) d)))
        (ofF (Symp.z (FTQCLean.Tower.blockFrame (bpt x z) d))) :=
    fun x z => by rw [blkOf_bpt_apply, bpt, Symp.x_mk, Symp.z_mk, ofF_toF, ofF_toF]
  refine eq_of_sum_ppCoef_mul fun G => ?_
  rw [sum_ppCoef_clearState_mul sp _ G,
    sum_ppCoef_blockGate_conj_mul_eq d U σ fun F => G (clearPt sp F),
    sum_ppCoef_blockGate_conj_mul_eq d U (clearState sp σ) G]
  simp only [hb]
  rw [sum_ppCoef_clearState_mul sp σ fun F => ∑ x' : K → Bool, ∑ z' : K → Bool,
      ppCoef (U * ppoB (ofF (Symp.x (F d))) (ofF (Symp.z (F d))) * Uᴴ) x' z' *
        G (Function.update F d (bpt x' z'))]
  have hdd : ∀ F : Fin B → Symp K F2, clearPt sp F d = F d := fun F => by simp [clearPt, hd]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => congrArg _
    (Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z' _ => ?_)
  rw [hdd]
  congr 2
  funext i
  by_cases hi : i = d
  · subst hi
    simp [clearPt, hd]
  · by_cases hs : sp i <;> simp [clearPt, hi, hs]

omit [Fintype K] [DecidableEq K] in
/-- **Clearing blocks commutes with a transversal CNOT between two other blocks** on the points
of the blocks. -/
theorem linkSymp_clearPt {e : Fin B × Fin B} (h₁ : ¬ sp e.1) (h₂ : ¬ sp e.2)
    (F : Fin B → Symp K F2) :
    SingleShotBlocks.TeleChain.linkSymp e (clearPt sp F) =
      clearPt sp (SingleShotBlocks.TeleChain.linkSymp e F) := by
  funext i o
  rcases o with q | q <;> by_cases hi : sp i
  · have h2 : i ≠ e.2 := fun h => h₂ (h ▸ hi)
    simp [SingleShotBlocks.TeleChain.linkSymp, SingleShotBlocks.TeleChain.linkAdd,
      SingleShotBlocks.TeleChain.linkPair, clearPt, hi, h2]
  · simp [SingleShotBlocks.TeleChain.linkSymp, SingleShotBlocks.TeleChain.linkAdd,
      SingleShotBlocks.TeleChain.linkPair, clearPt, hi, h₁]
  · have h1 : i ≠ e.1 := fun h => h₁ (h ▸ hi)
    simp [SingleShotBlocks.TeleChain.linkSymp, SingleShotBlocks.TeleChain.linkAdd,
      SingleShotBlocks.TeleChain.linkPair, clearPt, hi, h1]
  · simp [SingleShotBlocks.TeleChain.linkSymp, SingleShotBlocks.TeleChain.linkAdd,
      SingleShotBlocks.TeleChain.linkPair, clearPt, hi, h₂]

omit [Fintype K] [DecidableEq K] in
/-- The read-out of the cleared points: the blocks of `sp` read `0`. -/
theorem readOut_clearPt (bas : Fin B → Bool) (F : Fin B → Symp K F2) :
    readOut bas (clearPt sp F) =
      fun i => if sp i then 0 else readOut bas F i := by
  funext i
  by_cases hi : sp i
  · simp only [readOut, clearPt, hi, ite_true, LogicalCSS.selPair]
    split_ifs <;> rfl
  · simp [readOut, clearPt, hi]

/-- **The Born law of a cleared state** (Gottesman arXiv:1310.2984, Section 6, l.441–445: the
measured blocks of the teleported gates carry no outcome): the blocks of `sp` read `0`, and the
law of the other blocks is the marginal of the Born law of `ρ`. -/
theorem mixedBorn_clearState (ρ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (bas : Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) :
    mixedBorn (clearState sp ρ) bas y =
      ∑ y', if (fun i => if sp i then 0 else y' i) = y then mixedBorn ρ bas y' else 0 := by
  have hpush : ∀ ρ' : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ,
      ∀ y', mixedBorn ρ' bas y' = (∑ x, ∑ z, ppCoef ρ' x z *
        (if readOut bas (FTQCLean.Tower.blockFrame (bpt x z)) = y' then 1 else 0)).re := by
    intro ρ' y'
    rw [← ppPush_readOut]
    unfold ppPush
    simp only [mul_ite, mul_one, mul_zero]
  rw [hpush, sum_ppCoef_clearState_mul sp ρ fun F => if readOut bas F = y then 1 else 0]
  simp only [hpush, readOut_clearPt]
  have hind : ∀ F : Fin B → Symp K F2,
      (if (fun i => if sp i then 0 else readOut bas F i) = y then (1 : ℂ) else 0) =
        ∑ y' : Fin B → (K → F2) × (K → F2), (if readOut bas F = y' then 1 else 0) *
          (if (fun i => if sp i then 0 else y' i) = y then 1 else 0) := by
    intro F
    rw [Finset.sum_eq_single (readOut bas F) (fun y' _ h => by
      rw [ite_eq_right (Ne.symm h), zero_mul]) (by simp)]
    simp
  have hre : ∀ (P : Prop) [Decidable P] (a : ℂ),
      (if P then a.re else 0) = (if P then a else 0).re := fun P _ a => by split_ifs <;> rfl
  have hR : ∀ y' : Fin B → (K → F2) × (K → F2), (if (fun i => if sp i then 0 else y' i) = y then
      ∑ x, ∑ z, ppCoef ρ x z * (if readOut bas (FTQCLean.Tower.blockFrame (bpt x z)) =
        y' then 1 else 0) else 0) =
      ∑ x, ∑ z, ppCoef ρ x z * ((if readOut bas (FTQCLean.Tower.blockFrame (bpt x z)) =
          y' then 1 else 0) *
        (if (fun i => if sp i then 0 else y' i) = y then 1 else 0)) := by
    intro y'
    split_ifs with h <;> simp
  simp only [hind, Finset.mul_sum, hre, ← Complex.re_sum, hR]
  congr 1
  rw [eq_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

end Clear

/-! ### Chains that teleport every gate out to a spare block and back -/

section OutBack

open SingleShotBlocks SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt) {K : Type} [Fintype K] [DecidableEq K]

/-- **The unitary of the link of step `k`**: the permutation matrix of `Lm e` if the step has the
link `e`, the identity otherwise. -/
noncomputable def linkUni (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2))
    (k : Fin Nt) : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ :=
  (C.link k).elim 1 fun e => LogicalTeleport.permMat (Lm e)

/-- The link of a step is the conjugation by its unitary. -/
theorem linkState_eq (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2))
    (k : Fin Nt) (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    C.linkState Lm k σ = linkUni C Lm k * σ * (linkUni C Lm k)ᴴ := by
  rcases h : C.link k with _ | e
  · simp [linkState, linkUni, h]
  · simp [linkState, linkUni, h]

/-- **Clearing blocks commutes with a link** whose action on the points of the blocks (`hlk`)
commutes with clearing (`hcl`). -/
theorem clearState_linkState (sp : Fin B → Prop) [DecidablePred sp]
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2} {k : Fin Nt}
    (hlk : ∀ e, C.link k = some e → ∀ p,
      FTQCLean.Tower.blockFrame (LogicalTeleport.permFrame (Lm e) p) =
        lk e (FTQCLean.Tower.blockFrame p))
    (hcl : ∀ e, C.link k = some e → ∀ F, lk e (clearPt sp F) = clearPt sp (lk e F))
    (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    clearState sp (C.linkState Lm k σ) = C.linkState Lm k (clearState sp σ) := by
  rcases h : C.link k with _ | e
  · simp [linkState, h]
  · simp only [linkState, h, Option.elim_some]
    refine eq_of_sum_ppCoef_mul fun G => ?_
    rw [sum_ppCoef_clearState_mul sp _ G,
      sum_ppCoef_permMat_conj_mul (Lm e) σ fun p => G (clearPt sp (FTQCLean.Tower.blockFrame p)),
      sum_ppCoef_permMat_conj_mul (Lm e) (clearState sp σ) fun p => G (FTQCLean.Tower.blockFrame p)]
    simp only [hlk e h]
    rw [sum_ppCoef_clearState_mul sp σ fun F => G (lk e F)]
    simp only [hcl e h]

/-- **A chain that teleports every gate out to a spare block and back** (the compile pattern of
Gottesman arXiv:1310.2984, Section 6, l.441–445): step `2 m` teleports its data block through
the gate `U (2 m)` onto the spare block `s₂`, measuring it with the spare block `s₁`, and has no
link; step `2 m + 1` teleports `s₂` back onto the data block through the gate `1`, measuring it
with `s₁`. -/
structure OutBack (U : Fin Nt → Matrix (K → F2) (K → F2) ℂ) (s₁ s₂ : Fin B) : Prop where
  out_anc₁ : ∀ m (h : 2 * m + 1 < Nt), (C.gate ⟨2 * m, by omega⟩).anc₁ = s₁
  out_anc₂ : ∀ m (h : 2 * m + 1 < Nt), (C.gate ⟨2 * m, by omega⟩).anc₂ = s₂
  out_link : ∀ m (h : 2 * m + 1 < Nt), C.link ⟨2 * m, by omega⟩ = none
  back_data : ∀ m (h : 2 * m + 1 < Nt), (C.gate ⟨2 * m + 1, h⟩).data = s₂
  back_anc₁ : ∀ m (h : 2 * m + 1 < Nt), (C.gate ⟨2 * m + 1, h⟩).anc₁ = s₁
  back_anc₂ : ∀ m (h : 2 * m + 1 < Nt),
    (C.gate ⟨2 * m + 1, h⟩).anc₂ = (C.gate ⟨2 * m, by omega⟩).data
  back_gate : ∀ m (h : 2 * m + 1 < Nt), U ⟨2 * m + 1, h⟩ = 1

/-- **One gate out and back**: under `OutBack`, two steps of the chain apply the gate `U (2 m)`
to its data block, clear the spare blocks and apply the link of step `2 m + 1`. -/
theorem idealState_two_mul_add_two {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ} {s₁ s₂ : Fin B}
    (hob : OutBack C U s₁ s₂) (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) {m : ℕ} (h : 2 * m + 1 < Nt) :
    C.idealState U Lm ρ₀ (2 * m + 2) = C.linkState Lm ⟨2 * m + 1, h⟩
      (clearState (fun i => i = s₁ ∨ i = s₂)
        (blockGate (C.gate ⟨2 * m, by omega⟩).data (U ⟨2 * m, by omega⟩) *
          C.idealState U Lm ρ₀ (2 * m) *
          (blockGate (C.gate ⟨2 * m, by omega⟩).data (U ⟨2 * m, by omega⟩))ᴴ)) := by
  have hd₁ : (C.gate ⟨2 * m, by omega⟩).data ≠ s₁ :=
    hob.out_anc₁ m h ▸ (C.gate ⟨2 * m, by omega⟩).data_ne_anc₁
  have hd₂ : (C.gate ⟨2 * m, by omega⟩).data ≠ s₂ :=
    hob.out_anc₂ m h ▸ (C.gate ⟨2 * m, by omega⟩).data_ne_anc₂
  have hl0 : ∀ σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ,
      C.linkState Lm ⟨2 * m, by omega⟩ σ = σ := fun σ => by
    simp [linkState, hob.out_link m h]
  change C.idealState U Lm ρ₀ (2 * m + 1 + 1) = _
  rw [idealState, dite_eq_left h, idealState, dite_eq_left (by omega), stepState, stepState,
    hob.back_gate m h, blockGate_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
    hob.back_data m h, hob.back_anc₁ m h, hob.back_anc₂ m h, hl0, hob.out_anc₁ m h,
    hob.out_anc₂ m h, moveState_moveState hd₁ hd₂]

/-- **The word of a chain that teleports every gate out and back** after `m` pairs of steps: the
product, the first pair rightmost, of the gate `U (2 j)` on the data block of step `2 j` followed
by the unitary of the link of step `2 j + 1`. -/
noncomputable def outBackWord (U : Fin Nt → Matrix (K → F2) (K → F2) ℂ)
    (Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)) :
    ℕ → Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ
  | 0 => 1
  | m + 1 => if h : 2 * m + 1 < Nt then
      linkUni C Lm ⟨2 * m + 1, h⟩ *
        blockGate (C.gate ⟨2 * m, by omega⟩).data (U ⟨2 * m, by omega⟩) * outBackWord U Lm m
    else outBackWord U Lm m

/-- **The ideal state of a chain that teleports every gate out and back** (Gottesman
arXiv:1310.2984, Section 6, l.441–445). Let `U k` be any gates and let the link `e` of every
step act on the state of the blocks by the permutation matrix of `Lm e` and on the points of the
blocks as `lk e` (`hlk`), commuting with clearing the spare blocks `s₁`, `s₂` (`hcl`). Then after
`m + 1` pairs of steps the ideal state of the chain is the initial state conjugated by the word of
the gates and links (`CliffordWord.outBackWord`), with the spare blocks cleared to `A(0, 0)`. -/
theorem idealState_outBack {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ k e, C.link k = some e → ∀ p,
      FTQCLean.Tower.blockFrame (LogicalTeleport.permFrame (Lm e) p) =
        lk e (FTQCLean.Tower.blockFrame p))
    {s₁ s₂ : Fin B} (hob : OutBack C U s₁ s₂)
    (hcl : ∀ k e, C.link k = some e → ∀ F,
      lk e (clearPt (fun i => i = s₁ ∨ i = s₂) F) = clearPt (fun i => i = s₁ ∨ i = s₂) (lk e F))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) :
    ∀ m, 2 * m + 2 ≤ Nt → C.idealState U Lm ρ₀ (2 * m + 2) =
      clearState (fun i => i = s₁ ∨ i = s₂)
        (outBackWord C U Lm (m + 1) * ρ₀ * (outBackWord C U Lm (m + 1))ᴴ) := by
  set sp : Fin B → Prop := fun i => i = s₁ ∨ i = s₂
  have hd : ∀ m (h : 2 * m + 1 < Nt), ¬ sp (C.gate ⟨2 * m, by omega⟩).data := by
    rintro m h (h₁ | h₂)
    · exact (C.gate ⟨2 * m, by omega⟩).data_ne_anc₁ (h₁.trans (hob.out_anc₁ m h).symm)
    · exact (C.gate ⟨2 * m, by omega⟩).data_ne_anc₂ (h₂.trans (hob.out_anc₂ m h).symm)
  have hpair : ∀ m (h : 2 * m + 1 < Nt) (σ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ),
      C.linkState Lm ⟨2 * m + 1, h⟩ (clearState sp
        (blockGate (C.gate ⟨2 * m, by omega⟩).data (U ⟨2 * m, by omega⟩) * σ *
          (blockGate (C.gate ⟨2 * m, by omega⟩).data (U ⟨2 * m, by omega⟩))ᴴ)) =
      clearState sp (linkUni C Lm ⟨2 * m + 1, h⟩ *
        blockGate (C.gate ⟨2 * m, by omega⟩).data (U ⟨2 * m, by omega⟩) * σ *
        (linkUni C Lm ⟨2 * m + 1, h⟩ *
          blockGate (C.gate ⟨2 * m, by omega⟩).data (U ⟨2 * m, by omega⟩))ᴴ) := by
    intro m h σ
    rw [← clearState_linkState C sp (hlk _) (hcl _), linkState_eq]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  intro m
  induction m with
  | zero =>
    intro hN
    rw [idealState_two_mul_add_two C hob Lm ρ₀ (by omega), hpair 0 (by omega)]
    simp only [outBackWord, dite_eq_left (show 2 * 0 + 1 < Nt by omega), Matrix.mul_one]
    rfl
  | succ m ih =>
    intro hN
    have h : 2 * (m + 1) + 1 < Nt := by omega
    rw [idealState_two_mul_add_two C hob Lm ρ₀ h,
      show C.idealState U Lm ρ₀ (2 * (m + 1)) = C.idealState U Lm ρ₀ (2 * m + 2) from rfl,
      ih (by omega), ← clearState_blockGate_conj sp (hd _ h),
      clearState_clearState_of_imp (fun _ h => h), hpair _ h]
    rw [outBackWord.eq_2 C U Lm (m + 1), dite_eq_left h]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rfl

/-- **The output law of a chain that teleports every gate out and back** (Gottesman
arXiv:1310.2984, Section 6, l.441–445): under the hypotheses of
`CliffordWord.idealState_outBack`, the Born law of the ideal state after `m + 1` pairs of steps
reads `0` on the spare blocks `s₁`, `s₂`, and on the other blocks it is the marginal of the Born
law of the initial state conjugated by the word of the gates and links. -/
theorem mixedBorn_idealState_outBack {U : Fin Nt → Matrix (K → F2) (K → F2) ℂ}
    {Lm : Fin B × Fin B → (Fin B × K → F2) ≃ₗ[F2] (Fin B × K → F2)}
    {lk : Fin B × Fin B → (Fin B → Symp K F2) → Fin B → Symp K F2}
    (hlk : ∀ k e, C.link k = some e → ∀ p,
      FTQCLean.Tower.blockFrame (LogicalTeleport.permFrame (Lm e) p) =
        lk e (FTQCLean.Tower.blockFrame p))
    {s₁ s₂ : Fin B} (hob : OutBack C U s₁ s₂)
    (hcl : ∀ k e, C.link k = some e → ∀ F,
      lk e (clearPt (fun i => i = s₁ ∨ i = s₂) F) = clearPt (fun i => i = s₁ ∨ i = s₂) (lk e F))
    (ρ₀ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ) {m : ℕ} (hm : 2 * m + 2 ≤ Nt)
    (bas : Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) :
    mixedBorn (C.idealState U Lm ρ₀ (2 * m + 2)) bas y =
      ∑ y', if (fun i => if i = s₁ ∨ i = s₂ then 0 else y' i) = y then
        mixedBorn (outBackWord C U Lm (m + 1) * ρ₀ * (outBackWord C U Lm (m + 1))ᴴ) bas y'
      else 0 := by
  rw [idealState_outBack C hlk hob hcl ρ₀ m hm, mixedBorn_clearState]

end OutBack

end CliffordWord

namespace CliffordWord

/-! ### Gates on one block as gates on the register -/

section BlockGate

variable {B : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **The entries of a gate on one block**: the entry of `M` at the restrictions to block `d`,
if the two vectors agree off block `d`, and `0` otherwise. -/
theorem blockGate_apply (d : Fin B) (M : Matrix (K → F2) (K → F2) ℂ) (u v : Fin B × K → F2) :
    blockGate d M u v = if ∀ p : Fin B × K, p.1 ≠ d → u p = v p then
      M (fun q => u (d, q)) (fun q => v (d, q)) else 0 := by
  simp only [blockGate, submatrix_apply, sumTensor, of_apply, Matrix.one_apply]
  have hl : ∀ w : Fin B × K → F2, (fun q => ((blockSplit d).arrowCongr (Equiv.refl F2) w)
      (Sum.inl q)) = fun q => w (d, q) := fun w => rfl
  have hr : ∀ w w' : Fin B × K → F2, ((fun q => ((blockSplit d).arrowCongr (Equiv.refl F2) w)
      (Sum.inr q)) = fun q => ((blockSplit d).arrowCongr (Equiv.refl F2) w') (Sum.inr q)) ↔
      ∀ p : Fin B × K, p.1 ≠ d → w p = w' p := by
    intro w w'
    constructor
    · intro h p hp
      exact congrFun h (⟨p.1, hp⟩, p.2)
    · intro h
      funext r
      exact h (r.1.val, r.2) r.1.property
  rw [hl, hl]
  by_cases h : ∀ p : Fin B × K, p.1 ≠ d → u p = v p
  · rw [ite_eq_left ((hr u v).2 h), ite_eq_left h, mul_one]
  · rw [ite_eq_right fun h' => h ((hr u v).1 h'), ite_eq_right h, mul_zero]

/-- A product of gates on one block is the product of the gates on the register. -/
theorem blockGate_mul (d : Fin B) (M N : Matrix (K → F2) (K → F2) ℂ) :
    blockGate d (M * N) = blockGate d M * blockGate d N := by
  rw [blockGate, blockGate, blockGate, submatrix_mul_equiv, sumTensor_mul, Matrix.mul_one]

/-- **A one-qubit gate on qubit `j` of block `d`** is the one-qubit gate on the qubit `(d, j)`
of the register. -/
theorem blockGate_onSite (d : Fin B) (j : K) (M : Matrix F2 F2 ℂ) :
    blockGate d (Qubit.onSite j M) = Qubit.onSite (d, j) M := by
  ext u v
  rw [blockGate_apply, Qubit.onSite_apply, Qubit.onSite_apply]
  by_cases h : ∀ p : Fin B × K, p ≠ (d, j) → u p = v p
  · have h1 : ∀ p : Fin B × K, p.1 ≠ d → u p = v p := fun p hp =>
      h p fun e => hp (by rw [e])
    have h2 : ∀ i ≠ j, u (d, i) = v (d, i) := fun i hi =>
      h (d, i) fun e => hi (Prod.ext_iff.1 e).2
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨p, hp, huv⟩ := h
    by_cases hd : p.1 = d
    · have hpj : p.2 ≠ j := fun e => hp (Prod.ext hd e)
      by_cases h1 : ∀ p : Fin B × K, p.1 ≠ d → u p = v p
      · rw [ite_eq_left h1, ite_eq_right]
        intro h2
        obtain ⟨i, q⟩ := p
        simp only at hd hpj
        subst hd
        exact huv (h2 q hpj)
      · rw [ite_eq_right h1]
    · rw [ite_eq_right fun h1 => huv (h1 p hd)]

/-- **The Hadamard gate on qubit `j` of block `d`** is the Hadamard gate on the qubit `(d, j)`. -/
theorem blockGate_hadamard (d : Fin B) (j : K) :
    blockGate d (Clifford.hadamard j) = Clifford.hadamard (d, j) :=
  blockGate_onSite d j _

/-- **The phase gate on qubit `j` of block `d`** is the phase gate on the qubit `(d, j)`. -/
theorem blockGate_phaseGate (d : Fin B) (j : K) :
    blockGate d (Clifford.phaseGate j) = Clifford.phaseGate (d, j) :=
  blockGate_onSite d j _

/-- **The CNOT between two qubits of block `d`** is the CNOT between the corresponding qubits of
the register. -/
theorem blockGate_cnot (d : Fin B) (c t : K) :
    blockGate d (Clifford.cnot c t) = Clifford.cnot (d, c) (d, t) := by
  ext u v
  rw [blockGate_apply]
  simp only [Clifford.cnot, of_apply]
  by_cases h : u = Function.update v (d, t) (v (d, t) + v (d, c))
  · subst h
    rw [ite_eq_left rfl, ite_eq_left, ite_eq_left]
    · funext q
      by_cases hq : q = t
      · subst hq
        simp
      · simp [hq]
    · intro p hp
      rw [Function.update_of_ne fun e => hp (by rw [e])]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ p : Fin B × K, p.1 ≠ d → u p = v p
    · rw [ite_eq_left h1, ite_eq_right]
      intro h2
      refine h (funext fun p => ?_)
      by_cases hd : p.1 = d
      · have := congrFun h2 p.2
        obtain ⟨i, q⟩ := p
        simp only at hd
        subst hd
        by_cases hq : q = t
        · subst hq
          simpa using this
        · rw [Function.update_of_ne (fun e => hq (Prod.ext_iff.1 e).2)]
          simpa [hq] using this
      · rw [Function.update_of_ne fun e => hd (by rw [e]), h1 p hd]
    · rw [ite_eq_right h1]

end BlockGate

end CliffordWord
