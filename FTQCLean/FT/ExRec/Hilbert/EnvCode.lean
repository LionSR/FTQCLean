/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Steane.Readout
import FTQCLean.FT.ExRec.SharedEnvironment.HilbertSharedEnv

/-!
# Block codes whose syndrome register carries the environments of the qubits

When the physical qubits of a code block carry persistent environments (the faulty locations of
the next level act on the qubits and on their environments, Definitions 10.2, 10.3), the block
of the code is the register `Y × E` of the qubits `Y` and their environments `E`. The block code
`Q.envExt E e₀` decodes `Y` with the \*-decoder of `Q` and carries `E` along in the syndrome
register: its \*-decoder is `D ⊗ 1_E` and its filters are `filt r ⊗ 1_E`.

## Main definitions

* `HilbertMB.BlockCode.envExt`: the block code with the environments carried in the syndrome
  register.
* `HilbertMB.BlockCode.pairEquiv`, `HilbertMB.EnvCode.eD`: the regroupings of the physical and of
the
  decoded registers of several blocks as a register without environments times the register
  `B → E` of all environments.

## Main results

* `HilbertMB.BlockCode.gDec_envExt`, `conj_gDec_envExt`: the product \*-decoder of `Q.envExt` is
  that of `Q` times the identity on the environments.
* `HilbertMB.BlockCode.isGaMB_envExt` (**Theorem 10.1 for gadgets acting on the environments**):
  an operator on the blocks and their environments, supported on the blocks `S`, all of whose
  environment slices `⟨e| op |e'⟩` satisfy the multi-block GPP and GCP of `Q`, satisfies them for
  `Q.envExt`. The operator `A` of the GCP acts on the syndromes and on the environments.
* `HilbertMB.BlockCode.sum_conj_gDec_envExt_apply`: the logical readout of a decoded state of
  `Q.envExt`, with the syndromes and the environments discarded, is the sum over the diagonal
  environment slices of the logical readout for `Q`.
* `HilbertMB.BlockCode.conjTranspose_gDec_envExt_mul`: the encoded initial state of `Q.envExt`
  with an initial environment state `ε` is the encoded state of `Q` times `ε`.
* `HilbertMB.BlockCode.isECb_envExt` (**Theorem 10.1 for EC gadgets acting on the
  environments**): an operator on a block and its environments whose environment slices satisfy
  the decoded ECRP and ECCP of `Q` satisfies them for `Q.envExt`.
* `HilbertMB.Stab.steaneEC_envExt_isECb`: the Steane EC gadget (Theorem 12.5, with its ancilla
  measurements and classically controlled corrections as Kraus operators indexed by the outcomes)
  with environments attached to its qubits: every operator whose environment slices are
  combinations of its Kraus operators with at most `s` faulty locations satisfies the ECRP and
  ECCP of the Steane code with environments.

## Restrictions

* `steaneEC_envExt_isECb` assumes the decomposition of the environment slices into Kraus operators
  of the gadget with faults; it does not derive it from block-local faults on the locations of
  the EC circuit (the analogue of `HilbertMB.DepthOne.tsl_chain_mem` for the measurement circuit
  of Theorem 12.5 is not done).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3 (noise with a persistent environment), Theorem 10.1,
Definitions 10.10, 10.11 and Section 14.4.2 (the \*-decoder of several blocks).
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open EnvSlice

namespace EnvCode

variable (B Y E : Type)

/-- The decoded register of the blocks `B` with environments carried in the syndromes, regrouped
as the decoded register without environments times the environments of all blocks. -/
abbrev eD (Lb Rb : Type) : (B → Lb) × (B → Rb × E) ≃ ((B → Lb) × (B → Rb)) × (B → E) :=
  (Equiv.prodCongr (Equiv.refl _) (BlockCode.pairEquiv B Rb E)).trans (Equiv.prodAssoc _ _ _).symm

variable {B Y E}

theorem submatrix_equiv_inj {α β : Type} {M N : Matrix α α ℂ} (e : β ≃ α)
    (h : M.submatrix e e = N.submatrix e e) : M = N := by
  have h' := congrArg (fun Z => Z.submatrix e.symm e.symm) h
  simpa [submatrix_submatrix] using h'

theorem one_apply_pi [Fintype B] [DecidableEq E] (u v : B → E) :
    (1 : Matrix (B → E) (B → E) ℂ) u v = ∏ b, (1 : Matrix E E ℂ) (u b) (v b) := by
  rw [← piKron_one (X := fun _ : B => E)]
  rfl

end EnvCode

namespace BlockCode

open EnvCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb) (E : Type) [Fintype E] [DecidableEq E]

/-- **The block code with the environments of the qubits carried in the syndrome register**: the
\*-decoder `D ⊗ 1_E` and the filters `filt r ⊗ 1_E`. -/
noncomputable def envExt (e₀ : E) : BlockCode (Y × E) Lb (Rb × E) where
  D := (Q.D ⊗ₖ (1 : Matrix E E ℂ)).submatrix (Equiv.prodAssoc Lb Rb E).symm (Equiv.refl _)
  D_isometry := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
      ← mul_kronecker_mul, Q.D_isometry, conjTranspose_one, Matrix.one_mul, one_kronecker_one,
      submatrix_one_equiv]
  D_unitary := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
      ← mul_kronecker_mul, Q.D_unitary, conjTranspose_one, Matrix.one_mul, one_kronecker_one,
      submatrix_one_equiv]
  filt r := Q.filt r ⊗ₖ (1 : Matrix E E ℂ)
  filt_isHermitian r := by
    change (Q.filt r ⊗ₖ (1 : Matrix E E ℂ))ᴴ = _
    rw [conjTranspose_kronecker, (Q.filt_isHermitian r).eq, conjTranspose_one]
  filt_mono r r' h := by
    rw [← mul_kronecker_mul, Q.filt_mono r r' h, Matrix.one_mul]
  zero := (Q.zero, e₀)
  filt_zero r := by
    funext ⟨a, e⟩
    have h := congrFun (Q.filt_zero r) a
    rw [mulVec, dotProduct, Finset.sum_eq_single Q.zero
      (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (by simp)] at h
    rw [mulVec, dotProduct, Finset.sum_eq_single (Q.zero, e₀)
      (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (by simp)]
    rw [Pi.single_eq_same, mul_one] at h ⊢
    rw [kroneckerMap_apply, h, Matrix.one_apply]
    by_cases ha : a = Q.zero <;> by_cases he : e = e₀ <;> simp [ha, he]

variable {E} {e₀ : E}

theorem envExt_filt (e₀ : E) (r : ℕ) :
    (Q.envExt E e₀).filt r = Q.filt r ⊗ₖ (1 : Matrix E E ℂ) :=
  rfl

variable {B : Type} [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
/-- **The product \*-decoder of the code with environments** is that of the code without
environments times the identity on the environments of all blocks. -/
theorem gDec_envExt (e₀ : E) :
    (Q.envExt E e₀).gDec B = (Q.gDec B ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)).submatrix
      (eD B E Lb Rb) (BlockCode.pairEquiv B Y E) := by
  ext ⟨x, q⟩ f
  change ∏ b, (Q.D ⊗ₖ (1 : Matrix E E ℂ)) ((x b, (q b).1), (q b).2) (f b) = _
  simp only [submatrix_apply, kroneckerMap_apply, one_apply_pi, Finset.prod_mul_distrib]
  rfl

/-- The filters of several blocks of the code with environments. -/
theorem one_kronecker_gFilt_envExt (e₀ : E) (S : Finset B) (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (Q.envExt E e₀).gFilt S r =
      (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) ⊗ₖ
        (1 : Matrix (B → E) (B → E) ℂ)).submatrix (eD B E Lb Rb) (eD B E Lb Rb) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  have hf : ∀ b, (if b ∈ S then (Q.envExt E e₀).filt (r b) else 1) =
      (if b ∈ S then Q.filt (r b) else 1) ⊗ₖ (1 : Matrix E E ℂ) := by
    intro b
    split_ifs
    · rfl
    · rw [one_kronecker_one]
  simp only [gFilt, submatrix_apply, kroneckerMap_apply, piKron_apply, hf, one_apply_pi,
    Finset.prod_mul_distrib]
  simp only [Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply]
  rw [mul_assoc]
  rfl

/-- **Conjugation by the product \*-decoder of the code with environments**, in the regrouped
coordinates. -/
theorem conj_gDec_envExt (e₀ : E) (op : Matrix (B → Y × E) (B → Y × E) ℂ) :
    (Q.envExt E e₀).gDec B * op * ((Q.envExt E e₀).gDec B)ᴴ =
      ((Q.gDec B ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) *
          op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y E).symm *
          ((Q.gDec B)ᴴ ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ))).submatrix
        (eD B E Lb Rb) (eD B E Lb Rb) := by
  have hop : op = (op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y
    E).symm).submatrix (BlockCode.pairEquiv B Y E)
      (BlockCode.pairEquiv B Y E) := by
    simp [submatrix_submatrix]
  rw [gDec_envExt, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  conv_lhs => rw [hop]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

/-- **Theorem 10.1 for gadgets acting on the environments**: an operator on blocks with
environments, supported on `S`, whose environment slices all satisfy the multi-block GPP and
GCP of `Q`, satisfies them for the code with environments. -/
theorem isGaMB_envExt {t : ℕ} (e₀ : E) {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y × E) (B → Y × E) ℂ} {s : ℕ}
    (hsupp : Matrix.IsSupportedOn (X := fun _ : B => Y × E) op S)
    (h : ∀ u u' : B → E,
      Q.IsGaMB t S U (esl u u' (op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv
        B Y E).symm)) s) :
    (Q.envExt E e₀).IsGaMB t S U op s := by
  have hX : ∀ (u u' : B → E) (C : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ),
      esl u u' ((Q.gDec B ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) *
        op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y E).symm *
        ((Q.gDec B)ᴴ ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) * (C ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ))) =
        Q.gDec B * esl u u' (op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y
          E).symm) * (Q.gDec B)ᴴ * C := by
    intro u u' C
    simp only [esl_mul_kron_one, esl_kron_one_mul]
  refine ⟨hsupp, fun r hr => ?_, fun r hr => ?_⟩
  · rw [conj_gDec_envExt, one_kronecker_gFilt_envExt, one_kronecker_gFilt_envExt,
      submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
    congr 1
    refine esl_ext fun u u' => ?_
    rw [hX]
    simp only [esl_mul_kron_one, esl_kron_one_mul]
    exact (h u u').gpp r hr
  · have hA : ∀ u u' : B → E, ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
        Q.gDec B * esl u u' (op.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y
          E).symm) * (Q.gDec B)ᴴ *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) = U ⊗ₖ A :=
      fun u u' => (h u u').gcp r hr
    choose A hA using hA
    refine ⟨Matrix.of fun q q' => A (fun b => (q b).2) (fun b => (q' b).2) (fun b => (q b).1)
      (fun b => (q' b).1), ?_⟩
    rw [conj_gDec_envExt, one_kronecker_gFilt_envExt, submatrix_mul_equiv]
    ext ⟨x, q⟩ ⟨x', q'⟩
    have h1 := congrFun (congrFun (hA (fun b => (q b).2) (fun b => (q' b).2))
      (x, fun b => (q b).1)) (x', fun b => (q' b).1)
    rw [← hX] at h1
    exact h1

/-- **The logical readout of a decoded state of the code with environments**: summing the
diagonal over the syndromes and the environments is summing, over the diagonal environment
slices, the logical readout for the code without environments. -/
theorem sum_conj_gDec_envExt_apply (e₀ : E) (Z : Matrix (B → Y × E) (B → Y × E) ℂ)
    (x : B → Lb) :
    ∑ q : B → Rb × E, ((Q.envExt E e₀).gDec B * Z * ((Q.envExt E e₀).gDec B)ᴴ) (x, q) (x, q) =
      ∑ u : B → E, ∑ ρ : B → Rb,
        (Q.gDec B * esl u u (Z.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y
          E).symm) *
          (Q.gDec B)ᴴ) (x, ρ) (x, ρ) := by
  rw [conj_gDec_envExt]
  rw [← (BlockCode.pairEquiv B Rb E).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ρ _ => ?_
  have h : esl u u ((Q.gDec B ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) *
      Z.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y E).symm *
      ((Q.gDec B)ᴴ ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ))) =
      Q.gDec B * esl u u (Z.submatrix (BlockCode.pairEquiv B Y E).symm (BlockCode.pairEquiv B Y
        E).symm) * (Q.gDec B)ᴴ := by
    simp only [esl_mul_kron_one, esl_kron_one_mul]
  rw [← h]
  rfl

/-- **The encoded initial state of the code with environments**: the decoded state `Ψ` of the
logical and syndrome registers, with the environments in the state `ε`, is encoded as the encoded
state of the code without environments times `ε`. -/
theorem conjTranspose_gDec_envExt_mul (e₀ : E)
    (Ψ : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ)
    (ε : Matrix (B → E) (B → E) ℂ) :
    ((Q.envExt E e₀).gDec B)ᴴ * (Ψ ⊗ₖ ε).submatrix (eD B E Lb Rb) (eD B E Lb Rb) *
        (Q.envExt E e₀).gDec B =
      (((Q.gDec B)ᴴ * Ψ * Q.gDec B) ⊗ₖ ε).submatrix (BlockCode.pairEquiv B Y E)
        (BlockCode.pairEquiv B Y E) := by
  rw [gDec_envExt, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-! ### EC gadgets with the environments of the qubits -/

section EC

variable {t : ℕ}

theorem isECb_zero (s : ℕ) : Q.IsECb t (0 : Matrix Y Y ℂ) s :=
  ⟨fun _ => by simp, fun _ _ => ⟨0, by simp⟩⟩

variable {Q} in
theorem IsECb.add {N N' : Matrix Y Y ℂ} {s : ℕ} (h : Q.IsECb t N s) (h' : Q.IsECb t N' s) :
    Q.IsECb t (N + N') s := by
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · simp only [Matrix.mul_add, Matrix.add_mul]
    rw [h.ecrp hs, h'.ecrp hs]
  · obtain ⟨A, hA⟩ := h.eccp r hr
    obtain ⟨A', hA'⟩ := h'.eccp r hr
    refine ⟨A + A', ?_⟩
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [hA, hA', kronecker_add]

/-- The decoded operator of the code with environments. -/
theorem conj_D_envExt (e₀ : E) (N : Matrix (Y × E) (Y × E) ℂ) :
    (Q.envExt E e₀).D * N * ((Q.envExt E e₀).D)ᴴ =
      ((Q.D ⊗ₖ (1 : Matrix E E ℂ)) * N * ((Q.D)ᴴ ⊗ₖ (1 : Matrix E E ℂ))).submatrix
        (Equiv.prodAssoc Lb Rb E).symm (Equiv.prodAssoc Lb Rb E).symm := by
  ext p p'
  simp only [envExt, conjTranspose_submatrix, Matrix.mul_apply, submatrix_apply,
    conjTranspose_kronecker, conjTranspose_one, Equiv.refl_apply]

theorem one_kronecker_filt_envExt (e₀ : E) (r : ℕ) :
    (1 : Matrix Lb Lb ℂ) ⊗ₖ (Q.envExt E e₀).filt r =
      (((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) ⊗ₖ (1 : Matrix E E ℂ)).submatrix
        (Equiv.prodAssoc Lb Rb E).symm (Equiv.prodAssoc Lb Rb E).symm := by
  ext ⟨x, ρ, u⟩ ⟨x', ρ', u'⟩
  simp only [envExt_filt, kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_symm_apply]
  ring

/-- **Theorem 10.1 for EC gadgets acting on the environments of the qubits**: an operator on a
block with the environments of its qubits whose environment slices all satisfy the decoded ECRP
and ECCP of `Q` satisfies them for the code with environments. -/
theorem isECb_envExt (e₀ : E) {N : Matrix (Y × E) (Y × E) ℂ} {s : ℕ}
    (h : ∀ u u' : E, Q.IsECb t (esl u u' N) s) : (Q.envExt E e₀).IsECb t N s := by
  have hX : ∀ (u u' : E) (C : Matrix (Lb × Rb) (Lb × Rb) ℂ),
      esl u u' ((Q.D ⊗ₖ (1 : Matrix E E ℂ)) * N * ((Q.D)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) *
        (C ⊗ₖ (1 : Matrix E E ℂ))) = Q.D * esl u u' N * (Q.D)ᴴ * C := by
    intro u u' C
    simp only [esl_mul_kron_one, esl_kron_one_mul]
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [conj_D_envExt, one_kronecker_filt_envExt, submatrix_mul_equiv]
    congr 1
    refine esl_ext fun u u' => ?_
    rw [esl_kron_one_mul]
    simp only [esl_mul_kron_one, esl_kron_one_mul]
    exact (h u u').ecrp hs
  · have hA : ∀ u u' : E, ∃ A : Matrix Rb Rb ℂ,
        Q.D * esl u u' N * (Q.D)ᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = 1 ⊗ₖ A :=
      fun u u' => (h u u').eccp r hr
    choose A hA using hA
    refine ⟨Matrix.of fun q q' => A q.2 q'.2 q.1 q'.1, ?_⟩
    rw [conj_D_envExt, one_kronecker_filt_envExt, submatrix_mul_equiv]
    ext ⟨x, ρ, u⟩ ⟨x', ρ', u'⟩
    have h1 := congrFun (congrFun (hA u u') (x, ρ)) (x', ρ')
    rw [← hX] at h1
    exact h1

end EC

end BlockCode

/-! ### The Steane EC gadget with the environments of its qubits -/

namespace Stab

open Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState} {E : Type} [Fintype E] [DecidableEq E]

/-- The Kraus operators of the Steane EC gadget (Theorem 12.5, with the measurement outcomes
`mA`, `mB` and the classically controlled corrections) with arbitrary CP faults on at most `s`
locations. -/
def steaneECOps (s : ℕ) : Set (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :=
  {N | ∃ (mA mB : Fin 7 → F2) (Φ : Finset (SteaneLoc (Fin 7) (Fin 7) (Fin 7)))
    (A : SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Type)
    (Kr : ∀ l, A l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ) (a : ∀ l, A l),
    (steaneEC mA mB).IsKrausFault Φ Kr ∧ Φ.card ≤ s ∧ N = (steaneEC mA mB).krausOp Kr a}

/-- **The Steane EC gadget with environments attached to its qubits** (Theorem 12.5 with
Definitions 10.2, 10.3, `t = 1`): an operator on a Steane block and the environments of its qubits
whose environment slices are combinations of Kraus operators of the Steane EC gadget (with its
measurements and classically controlled corrections) with at most `s` faulty locations satisfies
the decoded ECRP and ECCP of the Steane code with the environments in its syndrome register. -/
theorem steaneEC_envExt_isECb (hMin : F.IsMinWeight) (e₀ : E) {s : ℕ}
    {N : Matrix ((Fin 7 → F2) × E) ((Fin 7 → F2) × E) ℂ}
    (h : ∀ u u' : E, esl u u' N ∈ Submodule.span ℂ (steaneECOps s)) :
    ((blockCode F z).envExt E e₀).IsECb 1 N s := by
  refine isECb_envExt _ e₀ fun u u' => ?_
  have hm := h u u'
  generalize esl u u' N = M at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨mA, mB, Φ, A, Kr, a, hKr, hΦ, rfl⟩ := hx
    exact (steaneEC_isECb hMin mA mB hKr a).mono hΦ
  | zero => exact isECb_zero _ _
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

end Stab

end HilbertMB
