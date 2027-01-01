/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.CausalWord

/-!
# The output state of a factory

`CDist.Branch` describes the output of a factory on a record by the values on the Pauli operators.
Here the output is described as a state of the qubits of the factory. On every record it is the
weight times a pure state, and it is not correlated with the other qubits of the factory. So another
circuit can continue with the outputs, and the other qubits of the factory can be discarded.

## Main statements

* `MTower.trace_recState_mul_liftM`: the values on the Pauli operators determine the expectation
  values of all operators on the outputs.
* `MTower.trace_mul_liftM_mul`: qubits in a pure state are not correlated with the other qubits.
* `CDist.Branch.trace_physState`: the output state of a factory on a record.
* `CDist.Branch.trace_physState_mul`: it is not correlated with the other qubits.

`Matrix.eq_kronecker_of_partialTraceRight` is the second statement for a register that is a product
of two sets.
-/

open Matrix Finset
open scoped ComplexOrder

namespace MTower

open CSSTower HTower STower ATower DistillTower OutCircuit

section Output

variable {Out : Type} (C : STower.Circuit Out) {I : Type} [Fintype I] [DecidableEq I] {o : I → C.Q}

/-- **The values on the Pauli operators determine all expectation values.** If they are those of
`w |φ⟩⟨φ|` with a Pauli error `e`, then every operator `M` on the outputs has the expectation value
of `w |ψ⟩⟨ψ|`, for `ψ = P_e φ`. -/
theorem trace_recState_mul_liftM (ho : Function.Injective o)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : ρ.PosSemidef) (F : C.L → Fault) (r : C.L → Bool)
    {w : ℂ} (e : (I → Bool) × (I → Bool)) (φ : (I → F2) → ℂ)
    (h : ∀ a a' : I → Bool, C.outValI ρ F (opI o a a') r =
      w * (F2.sign ℂ (F2.ofBool (sgnI e a a')) * (star φ ⬝ᵥ (pmat (toF a) (toF a') *ᵥ φ))))
    (M : Matrix (I → F2) (I → F2) ℂ) :
    trace (recState C ρ F r * DistillTower.liftM o M) =
      w * (star (pmat (toF e.1) (toF e.2) *ᵥ φ) ⬝ᵥ (M *ᵥ (pmat (toF e.1) (toF e.2) *ᵥ φ))) := by
  set P := pmat (toF e.1) (toF e.2)
  have h0 : ∀ N : Matrix (I → F2) (I → F2) ℂ,
      star (P *ᵥ φ) ⬝ᵥ (N *ᵥ (P *ᵥ φ)) = star φ ⬝ᵥ ((Pᴴ * N * P) *ᵥ φ) := fun N => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  obtain ⟨A, -, hA⟩ := exists_reduced ho (recState_posSemidef C hρ F r)
  have h1 : A = w • vecMulVec (P *ᵥ φ) (star (P *ᵥ φ)) := eq_of_trace_pmat fun a a' => by
    have h2 := pmat_conj (toF e.1) (toF e.2) (toF a) (toF a') 0
    rw [F2.sign_zero, one_smul, zero_add] at h2
    rw [← hA, ← outValI_eq_trace_recState C ho, h, Matrix.smul_mul, trace_smul, trace_pure_pmat,
      smul_eq_mul, h0, h2, smul_mulVec, dotProduct_smul, smul_eq_mul, sgnI, bf_add, bf_dot, bf_dot,
      add_comm, dotProduct_comm (toF a')]
  rw [hA, h1, Matrix.smul_mul, trace_smul, smul_eq_mul, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm, ← dotProduct_mulVec]

end Output

section Uncorrelated

variable {Q I : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] {o : I → Q}

/-- **A pure output is not correlated with the other qubits.** Let the qubits `o i` of the
positive matrix `ρ` be in the state `w |ψ⟩⟨ψ|`, for a unit vector `ψ`. Let `N` commute with all
operators on these qubits, as an operator on the other qubits does. Then the expectation value of
`M ⊗ N` is the product of `⟨ψ|M|ψ⟩` and that of `N`. -/
theorem trace_mul_liftM_mul (ho : Function.Injective o) {ρ : Matrix (Q → F2) (Q → F2) ℂ}
    (hρ : ρ.PosSemidef) {ψ : (I → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {w : ℂ}
    (h : ∀ M, trace (ρ * DistillTower.liftM o M) = w * (star ψ ⬝ᵥ (M *ᵥ ψ)))
    {N : Matrix (Q → F2) (Q → F2) ℂ} (hN : ∀ M, Commute N (DistillTower.liftM o M))
    (M : Matrix (I → F2) (I → F2) ℂ) :
    trace (ρ * (DistillTower.liftM o M * N)) = (star ψ ⬝ᵥ (M *ᵥ ψ)) * trace (ρ * N) := by
  set P := vecMulVec ψ (star ψ) with hP
  have hPP : P * P = P := by rw [hP, vecMulVec_mul_vecMulVec, hψ, one_smul]
  have hPh : Pᴴ = P := by rw [hP, conjTranspose_vecMulVec, star_star]
  have hPM : P * M * P = (star ψ ⬝ᵥ (M *ᵥ ψ)) • P := by
    rw [hP, Matrix.mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have h1 : ρ * DistillTower.liftM o (1 - P) = 0 := by
    have hR : (1 - P) * (1 - P)ᴴ = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hPh, mul_sub, sub_mul, sub_mul, hPP]
      simp
    have h2 : trace ((DistillTower.liftM o (1 - P))ᴴ * ρ * DistillTower.liftM o (1 - P)) = 0 := by
      rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, conjTranspose_liftM, ← liftM_mul ho,
        hR, h, sub_mulVec, one_mulVec, hP, vecMulVec_mulVec, hψ]
      simp
    have h3 := (hρ.conjTranspose_mul_mul_same _).trace_eq_zero_iff.1 h2
    ext x y
    have h4 := congrFun (congrFun h3 y) y
    have h5 := (hρ.dotProduct_mulVec_zero_iff (x := fun x => DistillTower.liftM o (1 - P) x y)).1
      (by
        rw [Matrix.mul_assoc, Matrix.mul_apply] at h4
        exact h4)
    exact congrFun h5 x
  have h2 : ρ * DistillTower.liftM o P = ρ := by
    have h3 : DistillTower.liftM o (1 - P) + DistillTower.liftM o P = 1 := by
      rw [← liftM_add, sub_add_cancel, liftM_one ho]
    rw [← zero_add (ρ * _), ← h1, ← mul_add, h3, mul_one]
  have h3 : DistillTower.liftM o P * ρ = ρ := by
    have := congrArg conjTranspose h2
    rwa [conjTranspose_mul, conjTranspose_liftM, hPh, hρ.isHermitian.eq] at this
  calc trace (ρ * (DistillTower.liftM o M * N))
      = trace (DistillTower.liftM o P * ρ * DistillTower.liftM o P *
          (DistillTower.liftM o M * N)) := by rw [h3, h2]
    _ = trace (ρ * (DistillTower.liftM o (P * M * P) * N)) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, liftM_mul ho, liftM_mul ho]
      simp only [Matrix.mul_assoc]
      rw [(hN P).eq]
    _ = _ := by
      rw [hPM, liftM_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, ← Matrix.mul_assoc, h2,
        smul_eq_mul]

end Uncorrelated

end MTower

namespace STower.InjCircuit

open CSSTower HTower STower ATower MTower MInj DistillTower OutCircuit

variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] [Finite J]
  {rJ : J → ℕ} (X : InjCircuit R I rJ) {σ : Matrix (R → F2) (R → F2) ℂ}

/-- **The unnormalized state of all qubits on the record `s`**, for the input `σ`, the faults `F`
and the gates that the controller chooses. -/
noncomputable def physState (σ : Matrix (R → F2) (R → F2) ℂ) (F : X.C.L → Fault)
    (s : X.C.L → Bool) : Matrix (X.C.Q → F2) (X.C.Q → F2) ℂ :=
  recState (X.slice (X.dec s)) (embed X.ι σ) F s

omit [Fintype I] [DecidableEq I] in
theorem physState_posSemidef (hσ : (embed X.ι σ).PosSemidef) (F : X.C.L → Fault)
    (s : X.C.L → Bool) : (X.physState σ F s).PosSemidef :=
  recState_posSemidef (X.slice (X.dec s)) hσ F s

/-- **The output state on a record.** If the corrected output has the values of `w |φ⟩⟨φ|` with a
Pauli error `e` on the Pauli operators, then every operator `M` on the outputs has the expectation
value of `w |ψ⟩⟨ψ|`, where `ψ` is `φ` with the error `e` and the known correction. -/
theorem trace_physState_mul_liftM (hσ : (embed X.ι σ).PosSemidef) (F : X.C.L → Fault)
    (s : X.C.L → Bool) {w : ℂ} (e : (I → Bool) × (I → Bool)) (φ : (I → F2) → ℂ)
    (h : ∀ a a' : I → Bool, X.physVal σ F a a' s =
      w * (F2.sign ℂ (F2.ofBool (sgnI e a a')) * (star φ ⬝ᵥ (pmat (toF a) (toF a') *ᵥ φ))))
    (M : Matrix (I → F2) (I → F2) ℂ) (E : (I → Bool) × (I → Bool))
    (hE : E = X.cor (X.dec s) s + e) :
    trace (X.physState σ F s * DistillTower.liftM X.o M) =
      w * (star (pmat (toF E.1) (toF E.2) *ᵥ φ) ⬝ᵥ (M *ᵥ (pmat (toF E.1) (toF E.2) *ᵥ φ))) := by
  refine trace_recState_mul_liftM (X.slice (X.dec s)) (o := X.o) X.oinj (ρ := embed X.ι σ) hσ F s
    (w := w) E φ (fun a a' => ?_) M
  have h1 : F2.sign ℂ (F2.ofBool (sgnI (X.cor (X.dec s) s) a a')) *
      (X.slice (X.dec s)).outValI (embed X.ι σ) F (opI X.o a a') s = _ := h a a'
  have h2 := congrArg (F2.sign ℂ (F2.ofBool (sgnI (X.cor (X.dec s) s) a a')) * ·) h1
  simp only [← mul_assoc, F2.sign_mul_self, one_mul] at h2
  rw [hE, sgnI_add, bf_add, F2.sign_add]
  refine h2.trans ?_
  ring

end STower.InjCircuit

namespace CDist

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize
  OutCircuit OutCircuit.Flags DecodingNoise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {g : Fin k → RGate ι} {r n : ℕ}
  {Φ : Finset (wordTower g r n).X.C.L}

/-- The Pauli operator on the outputs of the factory on the record `s`: the error, and the
correction that is known from the record. -/
noncomputable def Branch.pauli (B : Branch g r n Φ) (F : (wordTower g r n).X.C.L → Fault)
    (s : (wordTower g r n).X.C.L → Bool) : (ι → Bool) × (ι → Bool) :=
  (wordTower g r n).X.cor ((wordTower g r n).X.dec s) s + B.err F s

/-- **The output state of a factory on a record** is the weight times the pure state `P U |0…0⟩`,
with `P` the product of the error and the known correction. -/
theorem Branch.trace_physState (B : Branch g r n Φ) {F : (wordTower g r n).X.C.L → Fault}
    (s : (wordTower g r n).X.C.L → Bool) (hF : ∀ l, l ∉ Φ → F l = 0)
    (M : Matrix (ι → F2) (ι → F2) ℂ) :
    trace ((wordTower g r n).X.physState sigmaT F s *
        DistillTower.liftM (wordTower g r n).X.o M) =
      B.weight F s * (star (pmat (toF (B.pauli F s).1) (toF (B.pauli F s).2) *ᵥ wordState g) ⬝ᵥ
        (M *ᵥ (pmat (toF (B.pauli F s).1) (toF (B.pauli F s).2) *ᵥ wordState g))) :=
  (wordTower g r n).X.trace_physState_mul_liftM
    (isDensity_embed (wordTower g r n).X.inj isDensity_sigmaT).psd F s (B.err F s) (wordState g)
    (fun a a' => (B.physVal_eq F s hF a a').trans (mul_assoc _ _ _)) M _ rfl

/-- **The output of a factory is not correlated with its other qubits**, on every record: the
expectation value of an operator `M` on the outputs and an operator `N` on the other qubits is the
product of `⟨ψ|M|ψ⟩` and the expectation value of `N`, with `ψ = P U |0…0⟩` as in
`CDist.Branch.trace_physState`. -/
theorem Branch.trace_physState_mul (B : Branch g r n Φ) (hm : ¬ Fails g r n Φ)
    {F : (wordTower g r n).X.C.L → Fault} (s : (wordTower g r n).X.C.L → Bool)
    (hF : ∀ l, l ∉ Φ → F l = 0) (M : Matrix (ι → F2) (ι → F2) ℂ)
    {N : Matrix ((wordTower g r n).X.C.Q → F2) ((wordTower g r n).X.C.Q → F2) ℂ}
    (hN : ∀ M, Commute N (DistillTower.liftM (wordTower g r n).X.o M)) :
    trace ((wordTower g r n).X.physState sigmaT F s *
        (DistillTower.liftM (wordTower g r n).X.o M * N)) =
      (star (pmat (toF (B.pauli F s).1) (toF (B.pauli F s).2) *ᵥ wordState g) ⬝ᵥ
        (M *ᵥ (pmat (toF (B.pauli F s).1) (toF (B.pauli F s).2) *ᵥ wordState g))) *
      trace ((wordTower g r n).X.physState sigmaT F s * N) := by
  have h2 : ((wordTower g r n).X.physState sigmaT F s).PosSemidef :=
    (wordTower g r n).X.physState_posSemidef
      (isDensity_embed (wordTower g r n).X.inj isDensity_sigmaT).psd F s
  refine trace_mul_liftM_mul (wordTower g r n).X.oinj h2 ?_
    (fun M => B.trace_physState s hF M) hN M
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have h := pmat_conj (toF (B.pauli F s).1) (toF (B.pauli F s).2) (toF (0 : ι → Bool)) (toF 0) 0
  have h1 : pmat (toF (0 : ι → Bool)) (toF 0) = 1 := by
    ext s t
    simp [pmat_apply, Matrix.one_apply]
  rw [h1, F2.sign_zero, one_smul, zero_add, Matrix.mul_one, toF_zero, dotProduct_zero,
    zero_dotProduct,
    add_zero, F2.sign_zero, one_smul] at h
  rw [h, one_mulVec, star_wordState_dotProduct hm]

end CDist
