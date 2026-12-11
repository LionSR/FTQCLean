/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FTQCSkel.FT.Universal.Program

/-!
# The program of a circuit with feed-forward has its outcome distribution

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.3.2 and 13.4: the
`π/8` gadget and the distillation rounds use measurements and Clifford gates chosen on earlier
outcomes, which the memory model provides as phase gates controlled by the classical memory.

The ideal run of the body of the program of a circuit with feed-forward (`FProg.bodyKs`), read
through the record in the memory, has the outcome distribution of the circuit
(`MTower.FCircuit.adaptLaw`). The proof follows the program location by location on vectors of
the form `FProg.liftR c ψ`: the record qubits in the configuration `c`, the qubits of the circuit
in `ψ`.

## Main statements

* `FProg.runK_trOp_prep`, `runK_trOp_cnot`, `runK_trOp_meas`, `runK_trOp_wait_had`,
  `runK_trOp_wait_ph`: one location.
* `FProg.lawK_runK_bodyKs`: the outcome distribution of the body.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

section Linear

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The action of a memory-controlled instrument is additive. -/
theorem CKFam.step_add (F : CKFam (Q → F2) (Q → F2)) (ρ σ : (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) :
    F.step (ρ + σ) = F.step ρ + F.step σ := by
  funext m'
  simp only [CKFam.step, Pi.add_apply, Matrix.mul_add, Matrix.add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- The ideal run of a list of locations is additive. -/
theorem runK_sum {ι : Type*} (ks : List (QK Q)) (s : Finset ι)
    (ρ : ι → (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) :
    runK ks (∑ i ∈ s, ρ i) = ∑ i ∈ s, runK ks (ρ i) := by
  induction ks generalizing ρ with
  | nil => rfl
  | cons a ks ih =>
    simp only [runK_cons]
    rw [← ih]
    exact congrArg _ (map_sum (AddMonoidHom.mk' a.ck.step (CKFam.step_add _)) ρ s)

/-- A memory-controlled instrument on a state with the definite memory `m`: one branch for every
Kraus operator. -/
theorem step_single (F : CKFam (Q → F2) (Q → F2)) (m : Q → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    F.step (Pi.single m ρ) =
      ∑ k, Pi.single (F.nxt m k) ((F.fam m).op k * ρ * ((F.fam m).op k)ᴴ) := by
  funext m'
  simp only [CKFam.step, Finset.sum_apply]
  rw [Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.single_eq_same, Pi.single_apply]
    split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1.symm h2) | (exact absurd h2.symm h1)
  · intro b _ hb
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hb]
  · simp

/-- One location on a state with the definite memory `m`. -/
theorem runK_single (a : QK Q) (m : Q → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    runK [a] (Pi.single m ρ) =
      ∑ k, Pi.single (a.op.upd m k) (a.op.gate m k * ρ * (a.op.gate m k)ᴴ) :=
  step_single a.ck m ρ

/-- Conjugating the density matrix of a vector is applying the operator to the vector. -/
theorem conj_vecMulVec {X : Type} [Fintype X] (M : Matrix X X ℂ) (φ : X → ℂ) :
    M * vecMulVec φ (star φ) * Mᴴ = vecMulVec (M *ᵥ φ) (star (M *ᵥ φ)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- An operator on one site applied to a vector. -/
theorem place1_mulVec_apply {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
    (b : B) (N : Matrix Y Y ℂ) (v : (B → Y) → ℂ) (τ : B → Y) :
    (place1 b N *ᵥ v) τ = ∑ z, N (τ b) z * v (Function.update τ b z) := by
  simp only [mulVec, dotProduct, CompiledEC.place1_apply]
  have h : ∀ z, N (τ b) z * v (Function.update τ b z) = ∑ σ, if σ = Function.update τ b z
      then N (τ b) (σ b) * v σ else 0 := fun z => by
    rw [Finset.sum_ite_eq']
    simp
  rw [Finset.sum_congr rfl fun z _ => h z, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hd : ∀ c, c ≠ b → τ c = σ c
  · rw [ite_eq_left hd, Finset.sum_eq_single (σ b)]
    · rw [ite_eq_left]
      funext c
      by_cases hc : c = b
      · subst hc; simp
      · rw [Function.update_of_ne hc, hd c hc]
    · intro z _ hz
      rw [ite_eq_right]
      rintro rfl
      exact hz (by simp)
    · simp
  · rw [ite_eq_right hd, zero_mul]
    refine (Finset.sum_eq_zero fun z _ => ite_eq_right ?_).symm
    rintro rfl
    exact hd fun c hc => (Function.update_of_ne hc _ _).symm

end Linear

section Gates

open SteaneCh

/-- The Hadamard matrix of the memory model is that of the circuits. -/
theorem hadM_eq : hadM = Qubit.hadamard := by
  ext a b
  simp only [hadM, hb, Qubit.hadamard, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [PauliFrame.ECCircuit.sgn_one, show (1 : F2).val = 1 from rfl]

/-- A permutation matrix of an involution applied to a vector. -/
theorem permM_mulVec_apply {α : Type} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Involutive f) (v : α → ℂ) (x : α) :
    (DepthOne.permM f *ᵥ v) x = v (f x) := by
  simp only [mulVec, dotProduct, DepthOne.permM_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (f x)]
  · rw [ite_eq_left (hf x).symm]
  · intro y _ hy
    rw [ite_eq_right]
    rintro rfl
    exact hy (hf y).symm
  · simp

/-- The projection of the `Z` measurement of `q` with outcome `o` applied to a vector. -/
theorem measProj_Z_mulVec_apply {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) (o : F2)
    (ψ : (Q → F2) → ℂ) (s : Q → F2) :
    (Pauli.measProj (Pauli.Z q) o *ᵥ ψ) s = if s q = o then ψ s else 0 := by
  rw [CSSTower.measProj_Z]
  simp only [mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
    CSSTower.pmat_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s (fun x _ hx => by simp [one_apply_ne' hx, Ne.symm hx])
    (fun h => absurd (mem_univ s) h)]
  simp only [one_apply_eq]
  have : ∑ i, (Pi.single q (1 : F2) : Q → F2) i * s i = s q := by simp [Pi.single_apply]
  rw [this]
  generalize s q = a
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one o with rfl | rfl <;>
    simp <;> norm_num

/-- The phase rotation `R_{π/4}` is `S` up to the phase `e^{-iπ/4}`. -/
theorem rot_pi_div_four_eq :
    Qubit.rot (Real.pi / 4) = Complex.exp (-(Real.pi / 4 * Complex.I)) • phaseM 1 := by
  rw [Qubit.rot, phaseM, ← diagonal_smul]
  congr 1
  funext a
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp [show ((0 : F2).val) = 0 from rfl]
  · have h1 : ((1 : F2).val) = 1 := rfl
    have h2 : ((1 : ZMod 4).val) = 1 := rfl
    simp only [h1, h2, Pi.smul_apply, smul_eq_mul, show (1 : F2) ≠ 0 by decide, ↓reduceIte,
      pow_one]
    have key : Complex.exp (-(Real.pi / 4 * Complex.I)) * Complex.exp (Real.pi / 2 * Complex.I) =
        Complex.exp (Real.pi / 4 * Complex.I) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [Complex.exp_pi_div_two_mul_I] at key
    rw [key]
    push_cast
    ring_nf

/-- The adjoint of `S` is `S†`. -/
theorem phaseM_one_conjTranspose : (phaseM 1)ᴴ = phaseM 3 := by
  rw [phaseM, phaseM, diagonal_conjTranspose]
  congr 1
  funext a
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp
  · have h2 : ((1 : ZMod 4).val) = 1 := rfl
    have h3 : ((3 : ZMod 4).val) = 3 := rfl
    simp only [h2, h3, Pi.star_apply, show (1 : F2) ≠ 0 by decide, ↓reduceIte, pow_one]
    rw [Complex.star_def, Complex.conj_I, pow_three, Complex.I_mul_I]
    ring

/-- A Pauli `X^a` applied to a vector. -/
theorem pmat_zero_mulVec_apply {Q : Type} [Fintype Q] [DecidableEq Q] (a : Q → F2)
    (v : (Q → F2) → ℂ) (t : Q → F2) : (CSSTower.pmat a 0 *ᵥ v) t = v (t + a) := by
  have haa : ∀ u : Q → F2, u + a + a = u := fun u => by
    funext i
    simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp only [mulVec, dotProduct, CSSTower.pmat_apply, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, CSSTower.sg_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (t + a)]
  · rw [ite_eq_left (haa t).symm]
  · intro s _ hs
    rw [ite_eq_right]
    rintro rfl
    exact hs (haa s).symm
  · simp

/-- The Kraus operator of the preparation of `|0⟩` with outcome `b` is `|0⟩⟨b|` on `q`. -/
theorem baseKraus_prep_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) (b : Bool)
    (ψ : (Q → F2) → ℂ) :
    CSSTower.baseKraus false (.prep q) b *ᵥ ψ = place1 q (ket0bra (CSSTower.bf b)) *ᵥ ψ := by
  funext t
  simp only [CSSTower.baseKraus, Bool.false_eq_true, ↓reduceIte, ← mulVec_mulVec,
    pmat_zero_mulVec_apply, measProj_Z_mulVec_apply, place1_mulVec_apply, ket0bra, of_apply]
  have ha : ∀ i, (t + CSSTower.toF (Pi.single q b)) i =
      if i = q then t q + CSSTower.bf b else t i := fun i => by
    by_cases hi : i = q
    · subst hi; simp [CSSTower.toF]
    · simp [CSSTower.toF, hi]
  by_cases h : t q = 0
  · rw [Finset.sum_eq_single (CSSTower.bf b) (fun z _ hz => by simp [hz])
      (fun h' => absurd (mem_univ _) h')]
    have he : t + CSSTower.toF (Pi.single q b) = Function.update t q (CSSTower.bf b) := by
      funext i
      rw [ha]
      by_cases hi : i = q
      · subst hi; simp [h]
      · simp [hi]
    simp [ha, h, he]
  · have hne : ¬ t q + CSSTower.bf b = CSSTower.bf b := fun e => h (by simpa using e)
    simp [ha, h, hne]

end Gates

namespace FProg

open CSSTower MTower SteaneCh

variable {Out : Type} (A : FCircuit Out)

/-- **A vector of the circuit on the qubits of the program**, the record qubits and the spare
qubit in the configuration `c`. -/
def liftR (c : Option A.C.L → F2) (ψ : (A.C.Q → F2) → ℂ) (τ : UQ A → F2) : ℂ :=
  if τ ∘ Sum.inr = c then ψ (τ ∘ Sum.inl) else 0

theorem liftQ_eq_liftR (ψ : (A.C.Q → F2) → ℂ) : liftQ A ψ = liftR A 0 ψ := rfl

/-- The density matrix of a vector. -/
noncomputable abbrev pureM {X : Type} (φ : X → ℂ) : Matrix X X ℂ :=
  vecMulVec φ (star φ)

variable (l : A.C.L) (q : A.C.Q) (m : UQ A → F2) (c : Option A.C.L → F2)
  (ψ : (A.C.Q → F2) → ℂ)

/-- Changing a qubit of the circuit leaves the record qubits. -/
theorem update_inl_comp_inr (τ : UQ A → F2) (q : A.C.Q) (z : F2) :
    Function.update τ (Sum.inl q) z ∘ Sum.inr = τ ∘ Sum.inr :=
  Function.update_comp_eq_of_forall_ne _ _ fun _ => Sum.inr_ne_inl

/-- Changing a qubit of the circuit, read on the qubits of the circuit. -/
theorem update_inl_comp_inl (τ : UQ A → F2) (q : A.C.Q) (z : F2) :
    Function.update τ (Sum.inl q) z ∘ Sum.inl = Function.update (τ ∘ Sum.inl) q z :=
  Function.update_comp_eq_of_injective _ Sum.inl_injective _ _

/-- An operator on a qubit of the circuit acts on the vector of the circuit. -/
theorem place1_inl_mulVec_liftR (q : A.C.Q) (N : Matrix F2 F2 ℂ) :
    place1 (Sum.inl q : UQ A) N *ᵥ liftR A c ψ = liftR A c (place1 q N *ᵥ ψ) := by
  funext τ
  simp only [liftR, place1_mulVec_apply, update_inl_comp_inr, update_inl_comp_inl]
  split_ifs
  · rfl
  · simp

/-- A `CNOT` between qubits of the circuit acts on the vector of the circuit. -/
theorem cxQ_inl_mulVec_liftR (a b : A.C.Q) (h : a ≠ b) :
    cxQ (Sum.inl a : UQ A) (Sum.inl b) *ᵥ liftR A c ψ = liftR A c (Clifford.cnot a b *ᵥ ψ) := by
  funext τ
  rw [cxQ, permM_mulVec_apply (cxMap_cxMap (fun e => h (Sum.inl_injective e)))]
  simp only [liftR, MagicRealize.cnot_mulVec h, cxMap, update_inl_comp_inr, update_inl_comp_inl]
  rfl

/-- A sum of two bits vanishes when they agree. -/
theorem f2_add_eq_zero_iff (o t : F2) : o + t = 0 ↔ t = o := by
  rcases F2.eq_zero_or_eq_one o with rfl | rfl <;> rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
    decide

/-- The copy of the qubit `q` onto the record qubit of `l`, in `|0⟩`, followed by the `Z`
measurement of the record qubit with outcome `o`: the outcome is written in the record qubit and
`q` is projected. -/
theorem measZ_mulVec_cx_liftR (l : A.C.L) (q : A.C.Q) (o : F2) (hc : c (some l) = 0) :
    place1 (Sum.inr (some l) : UQ A) (hZ o) *ᵥ
        (cxQ (Sum.inl q : UQ A) (Sum.inr (some l)) *ᵥ liftR A c ψ) =
      liftR A (Function.update c (some l) o) (Pauli.measProj (Pauli.Z q) o *ᵥ ψ) := by
  funext τ
  rw [place1_mulVec_apply, Finset.sum_eq_single (τ (Sum.inr (some l))) (fun z _ hz => by
    simp [hZ, Ne.symm hz]) (fun h => absurd (mem_univ _) h), Function.update_eq_self,
    cxQ, permM_mulVec_apply (cxMap_cxMap Sum.inl_ne_inr)]
  have h1 : cxMap (Sum.inl q : UQ A) (Sum.inr (some l)) τ ∘ Sum.inl = τ ∘ Sum.inl :=
    Function.update_comp_eq_of_forall_ne _ _ fun _ => Sum.inl_ne_inr
  have h2 : cxMap (Sum.inl q : UQ A) (Sum.inr (some l)) τ ∘ Sum.inr =
      Function.update (τ ∘ Sum.inr) (some l) (τ (Sum.inr (some l)) + τ (Sum.inl q)) :=
    Function.update_comp_eq_of_injective _ Sum.inr_injective _ _
  simp only [liftR, h1, h2, measProj_Z_mulVec_apply, hZ, Matrix.of_apply, Function.comp_apply]
  by_cases ho : τ (Sum.inr (some l)) = o
  · subst ho
    simp only [and_self, ↓reduceIte, one_mul]
    have e1 : Function.update (τ ∘ Sum.inr) (some l) (τ (Sum.inr (some l)) + τ (Sum.inl q)) = c ↔
        τ (Sum.inl q) = τ (Sum.inr (some l)) ∧ ∀ x ≠ some l, τ (Sum.inr x) = c x := by
      rw [Function.update_eq_iff, hc, f2_add_eq_zero_iff]
      rfl
    have e2 : τ ∘ Sum.inr = Function.update c (some l) (τ (Sum.inr (some l))) ↔
        ∀ x ≠ some l, τ (Sum.inr x) = c x := by
      rw [Function.eq_update_iff]
      simp
    simp only [e1, e2]
    by_cases h3 : ∀ x ≠ some l, τ (Sum.inr x) = c x <;>
      by_cases h4 : τ (Sum.inl q) = τ (Sum.inr (some l)) <;> simp [h3, h4]
  · have e2 : ¬ τ ∘ Sum.inr = Function.update c (some l) o := fun e => ho (by
      simpa using congrFun e (some l))
    simp [ho, e2]

/-- A phase of modulus one disappears in the density matrix. -/
theorem pureM_smul {X : Type} (k : ℂ) (hk : ‖k‖ = 1) (φ : X → ℂ) : pureM (k • φ) = pureM φ := by
  have : k * star k = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hk]; simp
  ext i j
  simp only [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  linear_combination (φ i * star (φ j)) * this

/-- The lift of a vector is linear in the vector. -/
theorem liftR_smul (k : ℂ) : liftR A c (k • ψ) = k • liftR A c ψ := by
  funext τ
  simp only [liftR, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- A preparation of the circuit is the preparation of the program: the two Kraus operators
`|0⟩⟨b|`. -/
theorem runK_trOp_prep :
    runK (trOp A (l, .prep q)) (Pi.single m (pureM (liftR A c ψ))) =
      Pi.single m (∑ b : Bool, pureM (liftR A c (baseKraus false (.prep q) b *ᵥ ψ))) := by
  rw [show trOp A (l, .prep q) = [.prep (.inl q)] from rfl, runK_single]
  change ∑ x : F2, Pi.single (M := fun _ => _) m
    (place1 (Sum.inl q : UQ A) (ket0bra x) * pureM (liftR A c ψ) *
      (place1 (Sum.inl q : UQ A) (ket0bra x))ᴴ) = _
  simp only [conj_vecMulVec, place1_inl_mulVec_liftR, baseKraus_prep_mulVec]
  refine (Fin.sum_univ_two _).trans ?_
  rw [Fintype.sum_bool, ← Pi.single_add, add_comm]
  rfl

/-- A `CNOT` of the circuit is the `CNOT` of the program. -/
theorem runK_trOp_cnot (a b : A.C.Q) (h : a ≠ b) :
    runK (trOp A (l, .cnot a b h)) (Pi.single m (pureM (liftR A c ψ))) =
      Pi.single m (pureM (liftR A c (Clifford.cnot a b *ᵥ ψ))) := by
  rw [show trOp A (l, .cnot a b h) = [.cx (.inl a) (.inl b)] from rfl, runK_single]
  change ∑ _x : Unit, Pi.single (M := fun _ => _) m
    (cxQ (Sum.inl a : UQ A) (Sum.inl b) * pureM (liftR A c ψ) *
      (cxQ (Sum.inl a : UQ A) (Sum.inl b))ᴴ) = _
  rw [Fintype.sum_unique, conj_vecMulVec, cxQ_inl_mulVec_liftR A c ψ a b h]

/-- A measurement of the circuit, copied onto its record qubit in `|0⟩`: the outcome `o` is
written in the memory and in the record qubit, and the qubit is projected. -/
theorem runK_trOp_meas (hc : c (some l) = 0) :
    runK (trOp A (l, .meas q)) (Pi.single m (pureM (liftR A c ψ))) =
      ∑ o : F2, Pi.single (Function.update m (.inr (some l)) o)
        (pureM (liftR A (Function.update c (some l) o)
          (Pauli.measProj (Pauli.Z q) o *ᵥ ψ))) := by
  rw [show trOp A (l, .meas q) = [.cx (.inl q) (.inr (some l))] ++ [.measZ (.inr (some l))]
    from rfl, runK_append, runK_single]
  change runK _ (∑ _x : Unit, Pi.single (M := fun _ => _) m
    (cxQ (Sum.inl q : UQ A) (Sum.inr (some l)) * pureM (liftR A c ψ) *
      (cxQ (Sum.inl q : UQ A) (Sum.inr (some l)))ᴴ)) = _
  rw [Fintype.sum_unique, conj_vecMulVec, runK_single]
  change ∑ o : F2, Pi.single (M := fun _ => _) (Function.update m (.inr (some l)) o)
    (place1 (Sum.inr (some l) : UQ A) (hZ o) * _ * (place1 (Sum.inr (some l) : UQ A) (hZ o))ᴴ) = _
  simp only [conj_vecMulVec, measZ_mulVec_cx_liftR A c ψ l q _ hc]

/-- A wait with the Hadamard flag is the Hadamard gate of the program. -/
theorem runK_trOp_wait_had (h : A.had (fun _ => false) l = true) :
    runK (trOp A (l, .wait q)) (Pi.single m (pureM (liftR A c ψ))) =
      Pi.single m (pureM (liftR A c (Clifford.hadamard q *ᵥ ψ))) := by
  rw [show trOp A (l, .wait q) = [.had (.inl q)] by simp [trOp, h], runK_single]
  change ∑ _x : Unit, Pi.single (M := fun _ => _) m
    (place1 (Sum.inl q : UQ A) hadM * pureM (liftR A c ψ) * (place1 (Sum.inl q : UQ A) hadM)ᴴ) = _
  rw [Fintype.sum_unique, conj_vecMulVec, place1_inl_mulVec_liftR, hadM_eq]
  rfl

/-- A wait without the Hadamard flag is the phase gate of the program, chosen on the record in
the memory: `S` or `S†` if the phase flag holds, the identity otherwise. The global phase of
`Clifford.phaseGate` disappears in the density matrix. -/
theorem runK_trOp_wait_ph (h : A.had (fun _ => false) l = false) :
    runK (trOp A (l, .wait q)) (Pi.single m (pureM (liftR A c ψ))) =
      Pi.single m (pureM (liftR A c
        ((if A.ph (recOf A m) l then STower.sgate (A.C.dg l) q else 1) *ᵥ ψ))) := by
  rw [show trOp A (l, .wait q) = [.phase (.inl q) fun m =>
      if A.ph (recOf A m) l then (if A.C.dg l then 3 else 1) else 0] by simp [trOp, h],
    runK_single]
  change ∑ _x : Unit, Pi.single (M := fun _ => _) m
    (place1 (Sum.inl q : UQ A) (phaseM _) * pureM (liftR A c ψ) *
      (place1 (Sum.inl q : UQ A) (phaseM _))ᴴ) = _
  rw [Fintype.sum_unique, conj_vecMulVec, place1_inl_mulVec_liftR]
  congr 1
  change pureM _ = pureM _
  set k := Complex.exp (-(Real.pi / 4 * Complex.I))
  have hk : ‖k‖ = 1 := by
    rw [Complex.norm_exp]; simp
  by_cases hp : A.ph (recOf A m) l
  · cases hd : A.C.dg l
    · have e : STower.sgate false q = k • place1 q (phaseM 1) := by
        rw [STower.sgate, ite_eq_right Bool.false_ne_true, Clifford.phaseGate, Clifford.rot,
          rot_pi_div_four_eq, ← place1_smul]
        rfl
      simp only [hp, ↓reduceIte, Bool.false_eq_true, e, smul_mulVec, liftR_smul, pureM_smul _ hk]
    · have e : STower.sgate true q = star k • place1 q (phaseM 3) := by
        rw [STower.sgate, ite_eq_left rfl, Clifford.phaseGate, Clifford.rot, rot_pi_div_four_eq]
        change (place1 q _)ᴴ = _
        rw [place1_conjTranspose, conjTranspose_smul, phaseM_one_conjTranspose, place1_smul]
      have hk' : ‖star k‖ = 1 := by rw [norm_star, hk]
      simp only [hp, ↓reduceIte, e, smul_mulVec, liftR_smul,
        pureM_smul _ hk']
  · have h0 : phaseM 0 = 1 := by
      rw [phaseM, ← diagonal_one]
      congr 1
      funext b
      simp
    simp only [hp, Bool.false_eq_true, ↓reduceIte, one_mulVec, h0, place1_one]

-- SKEL unit=g10.cp_fcircuit_qspec size=L route=induction on a prefix of prog; adaptLaw_brK
/-- **The body of the program has the outcome distribution of the circuit** (Gottesman,
Sections 13.3.2, 13.4): started with the memory `0`, the record qubits in `|0⟩` and the qubits
of the circuit in `ψ`, the ideal run of the body, read through the record in the memory, has the
law `A.adaptLaw` of the circuit on `ψ`. The vector `ψ` need not be normalized. -/
theorem lawK_runK_bodyKs [DecidableEq Out] (hA : Plain A) (ψ : (A.C.Q → F2) → ℂ) :
    lawK (fun m _ => A.C.readout (recOf A m))
        (runK (bodyKs A) (Pi.single 0 (pureM (liftQ A ψ)))) =
      A.adaptLaw (pureM ψ) := by
  sorry

end FProg

end MemTower

end HilbertMB
