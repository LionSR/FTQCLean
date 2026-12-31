/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program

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

/-- The outcome distribution of a sum of states with definite memories. -/
theorem lawK_sum_single {Q Out : Type} [Fintype Q] [DecidableEq Q] [DecidableEq Out]
    (read : (Q → F2) → (Q → F2) → Out) {ι : Type*} (s : Finset ι) (a : ι → Q → F2)
    (M : ι → Matrix (Q → F2) (Q → F2) ℂ) (x : Out) :
    lawK read (∑ i ∈ s, Pi.single (a i) (M i)) x =
      ∑ i ∈ s, ∑ τ with read (a i) τ = x, (M i τ τ).re := by
  have h : ∀ i mem τ,
      (Pi.single (M := fun _ => Matrix (Q → F2) (Q → F2) ℂ) (a i) (M i) mem τ τ).re =
        if mem = a i then (M i τ τ).re else 0 := fun i mem τ => by
    by_cases e : mem = a i
    · subst e; simp
    · simp [e]
  simp only [lawK, Finset.sum_apply, Matrix.sum_apply, Complex.re_sum, h]
  refine (Finset.sum_congr rfl fun mem _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_eq_single (a i) (fun mem _ hm => by simp [hm])
    (fun h' => absurd (mem_univ _) h')]
  simp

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
    Finset.sum_const_zero, F2.sign_zero, ite_mul, one_mul, zero_mul]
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
    CSSTower.baseKraus false (.prep q) b *ᵥ ψ = place1 q (ket0bra (F2.ofBool b)) *ᵥ ψ := by
  funext t
  simp only [CSSTower.baseKraus, Bool.false_eq_true, ↓reduceIte, ← mulVec_mulVec,
    pmat_zero_mulVec_apply, measProj_Z_mulVec_apply, place1_mulVec_apply, ket0bra, of_apply]
  have ha : ∀ i, (t + CSSTower.toF (Pi.single q b)) i =
      if i = q then t q + F2.ofBool b else t i := fun i => by
    by_cases hi : i = q
    · subst hi; simp [CSSTower.toF]
    · simp [CSSTower.toF, hi]
  by_cases h : t q = 0
  · rw [Finset.sum_eq_single (F2.ofBool b) (fun z _ hz => by simp [hz])
      (fun h' => absurd (mem_univ _) h')]
    have he : t + CSSTower.toF (Pi.single q b) = Function.update t q (F2.ofBool b) := by
      funext i
      rw [ha]
      by_cases hi : i = q
      · subst hi; simp [h]
      · simp [hi]
    simp [ha, h, he]
  · have hne : ¬ t q + F2.ofBool b = F2.ofBool b := fun e => h (by simpa using e)
    simp [ha, h, hne]

end Gates

section Records

open CSSTower

/-- A location changes the record only at its own label. -/
theorem qupd_of_ne {Q L : Type} [DecidableEq L] {j l : L} (h : j ≠ l) (op : Op Q) (c : Bool)
    (r : L → Bool) : qupd l op c r j = r j := by
  cases op <;> simp [qupd, Function.update_of_ne h]

/-- Locations appended to a program leave the record at the other labels. -/
theorem qrec_append_of_notMem {Q L : Type} [DecidableEq L] (β : L → Bool) (F : L → Fault)
    (P S : List (L × Op Q)) (m : L → Bool) {j : L} (hj : j ∉ S.map Prod.fst) :
    qrec β F (P ++ S) m j = qrec β F P m j := by
  induction S using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton S x ih =>
    have hS : j ∉ S.map Prod.fst := fun h => hj (by
      simp only [List.map_append]; exact List.mem_append_left _ h)
    have hx : j ≠ x.1 := fun h => hj (by simp [h])
    rw [← List.append_assoc, qrec_snoc, qupd_of_ne hx, ih hS]

/-- The Kraus operator of a location without fault. -/
theorem hkraus_zero {Q : Type} [Fintype Q] [DecidableEq Q] (β h : Bool) (op : Op Q) (b : Bool) :
    HTower.hkraus β h op 0 b = HTower.baseH β h op b := by
  rw [HTower.hkraus, STower.faultX_zero, STower.faultZ_zero, toF_zero,
    MagicRealize.pmat_zero_zero', Matrix.one_mul]

end Records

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

section OneLocation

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

end OneLocation

/-! ### The body of the program -/

/-- The configuration of the record qubits holding the record `ρ`. -/
def cfgOf (ρ : A.C.L → Bool) : Option A.C.L → F2 := fun o => o.elim 0 fun l => F2.ofBool (ρ l)

/-- The memory holding the record `ρ` in the slots of the record qubits. -/
def memOf (ρ : A.C.L → Bool) : UQ A → F2 := Sum.elim 0 (cfgOf A ρ)

/-- The record read in the memory holding the record `ρ` is `ρ`. -/
theorem recOf_memOf (ρ : A.C.L → Bool) : recOf A (memOf A ρ) = ρ := by
  funext l
  have h : memOf A ρ (.inr (some l)) = F2.ofBool (ρ l) := rfl
  rw [recOf, h]
  cases ρ l <;> rfl

/-- Recording the outcome `b` at `l` writes the record qubit of `l`. -/
theorem cfgOf_update (ρ : A.C.L → Bool) (l : A.C.L) (b : Bool) :
    cfgOf A (Function.update ρ l b) = Function.update (cfgOf A ρ) (some l) (F2.ofBool b) := by
  funext o
  cases o with
  | none => simp [cfgOf]
  | some j =>
    by_cases h : j = l
    · subst h; simp [cfgOf]
    · simp [cfgOf, h]

/-- Recording the outcome `b` at `l` writes the slot of the record qubit of `l`. -/
theorem memOf_update (ρ : A.C.L → Bool) (l : A.C.L) (b : Bool) :
    memOf A (Function.update ρ l b) = Function.update (memOf A ρ) (.inr (some l)) (F2.ofBool b) :=
      by
  funext u
  cases u with
  | inl q => simp [memOf]
  | inr o =>
    by_cases h : o = some l
    · subst h; simp [memOf, cfgOf_update]
    · simp [memOf, cfgOf_update, h]

/-- The empty record is the memory `0`. -/
theorem memOf_zero : memOf A 0 = 0 := by
  funext u
  cases u with
  | inl q => rfl
  | inr o => cases o <;> rfl

/-- The empty record is the configuration `0`. -/
theorem cfgOf_zero : cfgOf A 0 = 0 := by
  funext o
  cases o <;> rfl

/-- The Kraus operator of the branch `m` of a prefix `P` of the program, with the flags read on the
record of the whole program. -/
noncomputable def brKP (P : List (A.C.L × Op A.C.Q)) (m : A.C.L → Bool) :
    Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ :=
  STower.skprod A.C.basis (A.had (qrec A.C.basis 0 A.C.prog m)) (A.ph (qrec A.C.basis 0 A.C.prog m))
    A.C.dg 0 P m

/-- The branches of a prefix `P` of the program: the outcome `false` outside the labels of `P`. -/
noncomputable def branches (P : List (A.C.L × Op A.C.Q)) : Finset (A.C.L → Bool) :=
  univ.filter fun m => ∀ l, l ∉ P.map Prod.fst → m l = false

/-- The term of the branch `m` of a prefix `P` in the state of the program. -/
noncomputable def brTerm (ψ : (A.C.Q → F2) → ℂ) (P : List (A.C.L × Op A.C.Q)) (m : A.C.L → Bool) :
    (UQ A → F2) → Matrix (UQ A → F2) (UQ A → F2) ℂ :=
  Pi.single (memOf A (qrec A.C.basis 0 P m))
    (pureM (liftR A (cfgOf A (qrec A.C.basis 0 P m)) (brKP A P m *ᵥ ψ)))

/-- The branches of `P` followed by `x` are the branches of `P` with an outcome at `x`. -/
theorem sum_branches_snoc {M : Type*} [AddCommMonoid M] (P : List (A.C.L × Op A.C.Q))
    (x : A.C.L × Op A.C.Q) (hx : x.1 ∉ P.map Prod.fst) (f : (A.C.L → Bool) → M) :
    ∑ m ∈ branches A (P ++ [x]), f m =
      ∑ m ∈ branches A P, ∑ b : Bool, f (Function.update m x.1 b) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Function.update p.1 x.1 p.2)
    (fun m => (Function.update m x.1 false, m x.1)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨m, b⟩ h
    simp only [branches, mem_product, mem_filter, mem_univ, true_and] at h ⊢
    intro j hj
    have hj' : j ≠ x.1 := fun e => hj (by simp [e])
    rw [Function.update_of_ne hj']
    exact h.1 j fun e => hj (by simp [e])
  · intro m h
    simp only [branches, mem_product, mem_filter, mem_univ, true_and, and_true] at h ⊢
    intro j hj
    by_cases e : j = x.1
    · subst e; simp
    · rw [Function.update_of_ne e]
      exact h j (by simp [hj, e])
  · rintro ⟨m, b⟩ h
    simp only [branches, mem_product, mem_filter, mem_univ, true_and] at h
    simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, and_true]
    exact Function.update_eq_self_iff.mpr (h.1 _ hx).symm
  · intro m _
    simp

section Step

variable {A} {P R : List (A.C.L × Op A.C.Q)} {l : A.C.L} {op : Op A.C.Q}

/-- The label of a location is not a label of the locations before it. -/
theorem notMem_of_prog (hprog : A.C.prog = P ++ (l, op) :: R) : l ∉ P.map Prod.fst := by
  have h := A.C.nodup
  rw [hprog, List.map_append, List.nodup_append] at h
  exact fun hl => h.2.2 _ hl _ List.mem_cons_self rfl

/-- The locations before `l` have a rank at most that of `l`. -/
theorem rk_le_of_mem_left (hprog : A.C.prog = P ++ (l, op) :: R) {y : A.C.L × Op A.C.Q}
    (hy : y ∈ P) : A.rk y.1 ≤ A.rk l := by
  have h := A.causal.sorted
  rw [hprog, List.pairwise_append] at h
  exact h.2.2 y hy (l, op) List.mem_cons_self

/-- The locations after `l` have a rank at least that of `l`. -/
theorem rk_le_of_mem_right (hprog : A.C.prog = P ++ (l, op) :: R) {z : A.C.L × Op A.C.Q}
    (hz : z ∈ R) : A.rk l ≤ A.rk z.1 := by
  have h := A.causal.sorted
  rw [hprog, List.pairwise_append, List.pairwise_cons] at h
  exact h.2.1.1 z hz

/-- Below the rank of `l`, the record of the whole program on the branch `m` with any outcome at
`l` is the record of the prefix before `l`. -/
theorem qrec_prog_eq_of_rk_lt (hprog : A.C.prog = P ++ (l, op) :: R) (m : A.C.L → Bool) (b : Bool)
    {j : A.C.L} (hj : A.rk j < A.rk l) :
    qrec A.C.basis 0 A.C.prog (Function.update m l b) j = qrec A.C.basis 0 P m j := by
  have hjl : j ≠ l := fun e => (lt_irrefl _) (e ▸ hj)
  rw [ATower.qrec_congr A.C.basis 0 A.C.prog (m' := m) (Function.update_of_ne hjl _ _), hprog,
    qrec_append_of_notMem]
  simp only [List.map_cons, List.mem_cons, List.mem_map, not_or]
  refine ⟨hjl, ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact absurd (rk_le_of_mem_right hprog hz) (not_le.mpr hj)

/-- The Kraus operator of a branch of `P` followed by the location `(l, op)`. -/
theorem brKP_snoc (hprog : A.C.prog = P ++ (l, op) :: R) (m : A.C.L → Bool) (b : Bool) :
    brKP A (P ++ [(l, op)]) (Function.update m l b) =
      STower.skraus (A.C.basis l) (A.had (qrec A.C.basis 0 A.C.prog (Function.update m l b)) l)
        (A.ph (qrec A.C.basis 0 A.C.prog (Function.update m l b)) l) (A.C.dg l) op 0 b *
        brKP A P m := by
  rw [brKP, STower.skprod_snoc, Function.update_self, brKP,
    STower.skprod_update _ _ _ _ _ (notMem_of_prog hprog)]
  congr 1
  refine ATower.skprod_congr_flags _ _ _ _ _ fun y hy => A.causal.flags _ _ _ fun j hj => ?_
  have hjl : j ≠ l := fun e => (not_le.mpr hj) (e ▸ rk_le_of_mem_left hprog hy)
  exact ATower.qrec_congr _ _ _ (Function.update_of_ne hjl _ _)

/-- The density matrix of the zero vector. -/
theorem pureM_liftR_zero (c : Option A.C.L → F2) : pureM (liftR A c 0) = 0 := by
  have : liftR A c 0 = 0 := by funext τ; simp [liftR]
  rw [this]
  simp

/-- A sum over the two outcomes of states with the same memory. -/
theorem single_sum_bool {M : Type*} [AddCommMonoid M] (i : UQ A → F2) (f : Bool → M) :
    ∑ b : Bool, (Pi.single i (f b) : (UQ A → F2) → M) = Pi.single i (∑ b, f b) := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Pi.single_add]

/-- **One location on a branch of the program.** -/
theorem runK_trOp_brTerm (hA : Plain A) (hprog : A.C.prog = P ++ (l, op) :: R)
    (ψ : (A.C.Q → F2) → ℂ) (m : A.C.L → Bool) :
    runK (trOp A (l, op)) (brTerm A ψ P m) =
      ∑ b : Bool, brTerm A ψ (P ++ [(l, op)]) (Function.update m l b) := by
  have hl := notMem_of_prog hprog
  have hrec : ∀ b, qrec A.C.basis 0 P (Function.update m l b) = qrec A.C.basis 0 P m :=
    fun b => qrec_update _ _ hl _ _
  have hhad : ∀ b, A.had (qrec A.C.basis 0 A.C.prog (Function.update m l b)) l =
      A.had (fun _ => false) l := fun b => hA.had _ _
  have hph : ∀ b, A.ph (qrec A.C.basis 0 A.C.prog (Function.update m l b)) l =
      A.ph (qrec A.C.basis 0 P m) l := fun b =>
    (A.causal.flags _ _ _ fun j hj => qrec_prog_eq_of_rk_lt hprog m b hj).2
  simp only [brTerm, qrec_snoc, brKP_snoc hprog, hrec, hhad, hph, hA.basis, Function.update_self,
    ← mulVec_mulVec]
  cases op with
  | prep q =>
    simp only [qupd, STower.skraus, hkraus_zero, HTower.baseH]
    rw [runK_trOp_prep, single_sum_bool]
  | cnot a c hac =>
    simp only [qupd, STower.skraus, hkraus_zero, HTower.baseH]
    rw [runK_trOp_cnot, Fintype.sum_bool]
    simp [baseKraus, pureM_liftR_zero]
  | meas q =>
    simp only [qupd, STower.skraus, hkraus_zero, HTower.baseH]
    have hc : cfgOf A (qrec A.C.basis 0 P m) (some l) = 0 := by
      simp [cfgOf, HTower.qrec_notMem _ _ hl]
    rw [runK_trOp_meas A l q _ _ _ hc]
    have hf : ∀ b : Bool, b + flipOf false ((0 : A.C.L → Fault) l) = b := fun b => by
      cases b <;> rfl
    simp only [hf, memOf_update, cfgOf_update, baseKraus, Bool.false_eq_true, ↓reduceIte]
    refine (Fin.sum_univ_two _).trans ?_
    rw [Fintype.sum_bool, add_comm]
    rfl
  | wait q =>
    simp only [qupd, STower.skraus, hkraus_zero, HTower.baseH]
    by_cases hh : A.had (fun _ => false) l
    · rw [runK_trOp_wait_had A l q _ _ _ hh, Fintype.sum_bool]
      simp [hA.excl _ _ hh, hh, pureM_liftR_zero]
    · have hh' : A.had (fun _ => false) l = false := by simpa using hh
      rw [runK_trOp_wait_ph A l q _ _ _ hh', Fintype.sum_bool, recOf_memOf]
      by_cases hp : A.ph (qrec A.C.basis 0 P m) l <;>
        simp [hp, hh', baseKraus, pureM_liftR_zero, STower.faultX_zero, STower.faultZ_zero,
          MagicRealize.pmat_zero_zero']

end Step

/-- **The run of a prefix of the body**: the sum over the branches of the prefix. -/
theorem runK_prefix (hA : Plain A) (ψ : (A.C.Q → F2) → ℂ) (P : List (A.C.L × Op A.C.Q)) :
    ∀ R, A.C.prog = P ++ R →
      runK (P.flatMap (trOp A)) (Pi.single 0 (pureM (liftQ A ψ))) =
        ∑ m ∈ branches A P, brTerm A ψ P m := by
  induction P using List.reverseRecOn with
  | nil =>
    intro R _
    have hB : branches A [] = {0} := by
      ext m
      simp only [branches, List.map_nil, List.not_mem_nil, not_false_eq_true, forall_const,
        mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => funext h, fun h l => by rw [h]; rfl⟩
    rw [hB, sum_singleton, brTerm]
    change _ = Pi.single (M := fun _ => _) (memOf A 0) (pureM (liftR A (cfgOf A 0) (1 *ᵥ ψ)))
    rw [memOf_zero, cfgOf_zero, one_mulVec, liftQ_eq_liftR]
    rfl
  | append_singleton P x ih =>
    intro R hR
    obtain ⟨l, op⟩ := x
    have hprog : A.C.prog = P ++ (l, op) :: R := by rw [hR, List.append_assoc]; rfl
    rw [List.flatMap_append, List.flatMap_singleton, runK_append, ih _ hprog, runK_sum,
      sum_branches_snoc A P (l, op) (notMem_of_prog hprog)]
    exact Finset.sum_congr rfl fun m _ => runK_trOp_brTerm hA hprog ψ m

/-- The diagonal of the density matrix of a vector. -/
theorem re_pureM_apply {X : Type} (v : X → ℂ) (τ : X) : (pureM v τ τ).re = ‖v τ‖ ^ 2 := by
  change (v τ * star (v τ)).re = _
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The lift of a vector has the norm of the vector. -/
theorem sum_norm_liftR (c : Option A.C.L → F2) (φ : (A.C.Q → F2) → ℂ) :
    ∑ τ, ‖liftR A c φ τ‖ ^ 2 = ∑ σ, ‖φ σ‖ ^ 2 := by
  rw [← (Equiv.sumArrowEquivProdArrow A.C.Q (Option A.C.L) F2).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single c]
  · simp [liftR, Equiv.sumArrowEquivProdArrow]
  · intro κ _ hκ
    simp [liftR, Equiv.sumArrowEquivProdArrow, hκ]
  · simp

/-- **The body of the program has the outcome distribution of the circuit** (Gottesman,
Sections 13.3.2, 13.4): started with the memory `0`, the record qubits in `|0⟩` and the qubits
of the circuit in `ψ`, the ideal run of the body, read through the record in the memory, has the
law `A.adaptLaw` of the circuit on `ψ`. The vector `ψ` need not be normalized. -/
theorem lawK_runK_bodyKs [DecidableEq Out] (hA : Plain A) (ψ : (A.C.Q → F2) → ℂ) :
    lawK (fun m _ => A.C.readout (recOf A m))
        (runK (bodyKs A) (Pi.single 0 (pureM (liftQ A ψ)))) =
      A.adaptLaw (pureM ψ) := by
  funext x
  rw [bodyKs, runK_prefix A hA ψ A.C.prog [] (List.append_nil _).symm, QDistill.adaptLaw_brK]
  have hB : branches A A.C.prog = univ := by
    ext m
    simp [branches, A.C.complete]
  simp only [hB, brTerm]
  rw [lawK_sum_single]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [recOf_memOf]
  by_cases h : A.C.readout (qrec A.C.basis 0 A.C.prog m) = x
  · simp only [h, ↓reduceIte, re_pureM_apply]
    rw [Finset.filter_true_of_mem (fun _ _ => trivial), sum_norm_liftR]
    rfl
  · simp [h]

end FProg

end MemTower

end HilbertMB
