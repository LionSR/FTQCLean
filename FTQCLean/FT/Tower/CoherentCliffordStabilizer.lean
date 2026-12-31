/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordPush
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# The stabilizer formalism at level `0`: every period of a Clifford circuit is a stabilizer flip

`FTQCLean.FT.Tower.CoherentCliffordPush` reduces Lemma 15.7 in translation form
(`QCoh.GramPeriodic`), and hence Theorem 15.5 as a statistical distance for coherent noise, to a
base (`QCoh.BaseStab`: every period of the ideal record distribution of a Clifford circuit is the
record flip of a spacetime stabilizer) and a lifting step through the Steane simulation
(`QCoh.LiftStab`). This file proves the base for **every** Clifford circuit, by the stabilizer
formalism: the forward frame push through every location, its pairing with the backward
Heisenberg evolution of the library (`STower.sback`), and a duality for groups of records.

## Main statements

* `QCoh.canPush_skraus` (**the forward frame push through every ideal location**): preparations of
  `|0⟩` and `|+⟩` (the part of the Pauli operator conjugate to the basis flips the cell, the other
  part becomes the sign of the cell, the rest passes), `CNOT`s, `Z` and `X` measurements (the
  outcome is flipped if the operator anticommutes with the measured one), waits, Hadamard, `S`
  and `S†` (conjugation).
* `QCoh.conj_heis_step`, `QCoh.chain_pairing` (**the pairing of a forward frame with the backward
  Heisenberg evolution of a character `a`**): conjugating the Heisenberg evolution by the first
  frame of a chain is conjugating it by the last one, with the sign `χ_a` of the record flips of
  the chain.
* `QCoh.sstep_eq_none`: the Heisenberg evolution of a character dies only at a preparation or a
  measurement whose qubit carries the operator conjugate to its basis; `QCoh.insert_step`: the
  measured operator inserted right after such a location is a frame step.
* `QCoh.exists_stab_of_fhat_eq_zero` (**the hard direction**): a character of the records with
  Fourier coefficient `0` is flipped by a spacetime stabilizer, found where its Heisenberg
  evolution dies (or at the start).
* `QCoh.exists_char_of_notMem`: a record outside a group of records is detected by a character
  trivial on the group; `QCoh.PFrame.comp`, `QCoh.chain_comp`: the record flips of the spacetime
  stabilizers form a group.
* `QCoh.baseStab` (**the stabilizer formalism for the records**): for every Clifford circuit, every
  period of the ideal record distribution is the record flip of a spacetime stabilizer.
* `QCoh.gramPeriodic_of_liftStab`, `QCoh.statDist_tower_le_of_liftStab`,
  `QCoh.exists_level_statDist_le_of_liftStab` (**Theorem 15.5 as a statistical distance for every
  Clifford circuit, random outcomes included, from the lifting step alone**): coherent isometric
  noise with outcome-independent ideal bath dynamics, of amplitude below `1 / 10484640`, on the
  concatenated Steane tower.

## What remains

`QCoh.LiftStab (towerS C k)` at every level (see `FTQCLean.FT.Tower.CoherentCliffordPush`): the
lifting of spacetime stabilizers through one level of the Steane simulation, avoiding the faults
of two good fault paths, with the decoder `STower.decRecS` turning the lifted record flip into the
original one. Every other ingredient of Lemma 15.7 (amplitudes, bath, Gram forms, the symmetry
argument, the base of the induction) is proved.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7), Section 2.3 (the Born rule), Sections 6.1 and 6.2
(Clifford gates and Pauli measurements in the stabilizer formalism), Section 3.1.
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower

/-! ### Projections and flips on one qubit -/

section Proj

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The projection `(1 + (-1)^c G) / 2`. -/
noncomputable def prj (G : Matrix n n ℂ) (c : F2) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (1 + F2.sign ℂ c • G)

/-- `F^b` for a bit `b`. -/
noncomputable def mpow (F : Matrix n n ℂ) (b : Bool) : Matrix n n ℂ :=
  if b then F else 1

/-- The Kraus operator `F^b (1 + (-1)^b G) / 2` of a preparation: measure `G` and flip back. -/
noncomputable def pkr (F G : Matrix n n ℂ) (b : Bool) : Matrix n n ℂ :=
  mpow F b * prj G (F2.ofBool b)

theorem sg_add_one (c : F2) : F2.sign ℂ (c + 1) = -F2.sign ℂ c := by
  rw [F2.sign_add, F2.sign_one, mul_neg_one]

theorem bf_not (b : Bool) : F2.ofBool (!b) = F2.ofBool b + 1 := by
  cases b <;> decide

variable {F G : Matrix n n ℂ}

theorem prj_mul_anti (hFG : F * G = -(G * F)) (c : F2) : prj G c * F = F * prj G (c + 1) := by
  have hGF : G * F = -(F * G) := by rw [hFG, neg_neg]
  unfold prj
  rw [sg_add_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, hGF, smul_neg, neg_smul, Matrix.mul_neg]

theorem prj_mul_self (hG : G * G = 1) (c : F2) : prj G c * G = F2.sign ℂ c • prj G c := by
  unfold prj
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, hG, smul_add, smul_smul]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [F2.sign_zero]
    module
  · simp only [F2.sign_one]
    module

theorem mul_prj_self (hG : G * G = 1) (c : F2) : G * prj G c = F2.sign ℂ c • prj G c := by
  unfold prj
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, hG, smul_add, smul_smul]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [F2.sign_zero]
    module
  · simp only [F2.sign_one]
    module

theorem mpow_mul_self (hF : F * F = 1) (b : Bool) : mpow F b * F = mpow F (!b) := by
  cases b <;> simp [mpow, hF]

/-- **Flipping a preparation**: `K_b F = K_{b + 1}`. -/
theorem pkr_mul_flip (hF : F * F = 1) (hFG : F * G = -(G * F)) (b : Bool) :
    pkr F G b * F = pkr F G (b + true) := by
  unfold pkr
  rw [Matrix.mul_assoc, prj_mul_anti hFG, ← Matrix.mul_assoc, mpow_mul_self hF, ← bf_not]
  cases b <;> rfl

/-- **The measured operator on a preparation**: `K_b G = (-1)^b K_b`. -/
theorem pkr_mul_meas (hG : G * G = 1) (b : Bool) : pkr F G b * G =
  F2.sign ℂ (F2.ofBool b) • pkr F G b := by
  unfold pkr
  rw [Matrix.mul_assoc, prj_mul_self hG, Matrix.mul_smul]

/-- **The measured operator after a preparation**: `G K_b = K_b`. -/
theorem meas_mul_pkr (hG : G * G = 1) (hFG : F * G = -(G * F)) (b : Bool) :
    G * pkr F G b = pkr F G b := by
  unfold pkr
  cases b
  · simp only [mpow, Bool.false_eq_true, ↓reduceIte, Matrix.one_mul, bf_false]
    rw [mul_prj_self hG, F2.sign_zero, one_smul]
  · simp only [mpow, ↓reduceIte, bf_true]
    rw [← Matrix.mul_assoc, show G * F = -(F * G) by rw [hFG, neg_neg], Matrix.neg_mul,
      Matrix.mul_assoc, mul_prj_self hG, F2.sign_one, Matrix.mul_smul, neg_smul, one_smul, neg_neg]

theorem pkr_mul_mpow_flip (hF : F * F = 1) (hFG : F * G = -(G * F)) (b α : Bool) :
    pkr F G b * mpow F α = pkr F G (b + α) := by
  cases α
  · simp [mpow]
  · simp only [mpow, ↓reduceIte]
    exact pkr_mul_flip hF hFG b

theorem pkr_mul_mpow_meas (hG : G * G = 1) (b γ : Bool) :
    pkr F G b * mpow G γ = F2.sign ℂ (F2.ofBool (γ && b)) • pkr F G b := by
  cases γ
  · simp [mpow]
  · simp only [mpow, ↓reduceIte, Bool.true_and]
    exact pkr_mul_meas hG b

/-- A measurement projection commutes with an operator up to the flip of the outcome. -/
theorem prj_mul_of_comm {P : Matrix n n ℂ} {e : F2} (h : G * P = F2.sign ℂ e • (P * G)) (c : F2) :
    prj G c * P = P * prj G (c + e) := by
  unfold prj
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, h, smul_smul, F2.sign_add]

end Proj

/-! ### The frame push through every location -/

section Push

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- `X` on the qubit `q`. -/
noncomputable abbrev xq (q : Q) : Matrix (Q → F2) (Q → F2) ℂ := pmat (Pi.single q 1) 0

/-- `Z` on the qubit `q`. -/
noncomputable abbrev zq (q : Q) : Matrix (Q → F2) (Q → F2) ℂ := pmat 0 (Pi.single q 1)

theorem xq_mul_zq (q : Q) : xq q * zq q = -(zq q * xq q) := by
  have h := pmat_conj (Pi.single q 1) 0 0 (Pi.single q 1) 0
  rw [pmat_single_conjTranspose, F2.sign_zero, one_smul, zero_add, dotProduct_zero, zero_add,
    single_dotProduct, Pi.single_eq_same, one_mul, F2.sign_one, neg_one_smul] at h
  calc xq q * zq q = xq q * zq q * (xq q * xq q) := by rw [pmatX_mul_self, Matrix.mul_one]
    _ = (xq q * zq q * xq q) * xq q := by simp only [Matrix.mul_assoc]
    _ = -(zq q * xq q) := by rw [h, Matrix.neg_mul]

/-- The matrix of a Pauli operator is its phase times `X^x Z^z`. -/
theorem toMatrix_eq_pmat (π : Pauli Q) :
    Pauli.toMatrix π = (Complex.I ^ π.phase.val) • pmat π.x π.z := by
  ext t s
  rw [Pauli.toMatrix_apply, Matrix.smul_apply, pmat_apply, smul_eq_mul, F2.sign]
  split_ifs <;> simp

theorem toMatrix_mul_conjTranspose (π : Pauli Q) :
    Pauli.toMatrix π * (Pauli.toMatrix π)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Pauli.toMatrix_mem_unitaryGroup π)

/-- Conjugating by a Pauli operator ignores its phase. -/
theorem conj_toMatrix (π : Pauli Q) (G : Matrix (Q → F2) (Q → F2) ℂ) :
    (Pauli.toMatrix π)ᴴ * G * Pauli.toMatrix π = (pmat π.x π.z)ᴴ * G * pmat π.x π.z := by
  rw [toMatrix_eq_pmat, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_I_pow_mul_self, one_smul]

theorem conj_zq (π : Pauli Q) (q : Q) :
    (Pauli.toMatrix π)ᴴ * zq q * Pauli.toMatrix π = F2.sign ℂ (π.x q) • zq q := by
  rw [conj_toMatrix]
  have h := pmat_conj π.x π.z 0 (Pi.single q 1) 0
  rwa [F2.sign_zero, one_smul, zero_add, dotProduct_zero, zero_add, single_dotProduct, one_mul] at h

theorem conj_xq (π : Pauli Q) (q : Q) :
    (Pauli.toMatrix π)ᴴ * xq q * Pauli.toMatrix π = F2.sign ℂ (π.z q) • xq q := by
  rw [conj_toMatrix]
  have h := pmat_conj π.x π.z (Pi.single q 1) 0 0
  rwa [F2.sign_zero, one_smul, zero_add, zero_dotProduct, add_zero, dotProduct_single, mul_one] at h

/-- From a conjugation to a commutation. -/
theorem mul_toMatrix_of_conj {π : Pauli Q} {G : Matrix (Q → F2) (Q → F2) ℂ} {ε : ℂ}
    (h : (Pauli.toMatrix π)ᴴ * G * Pauli.toMatrix π = ε • G) :
    G * Pauli.toMatrix π = ε • (Pauli.toMatrix π * G) := by
  calc G * Pauli.toMatrix π =
        Pauli.toMatrix π * ((Pauli.toMatrix π)ᴴ * G * Pauli.toMatrix π) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, toMatrix_mul_conjTranspose, Matrix.one_mul]
    _ = ε • (Pauli.toMatrix π * G) := by rw [h, Matrix.mul_smul]

/-- **The frame relation of the operators `K` of a location**: every Pauli operator can be pushed
through it. -/
def CanPush (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) : Prop :=
  ∀ π : Pauli Q, ∃ (a : Bool) (ν : Bool → ℂ) (π' : Pauli Q), (∀ b, star (ν b) * ν b = 1) ∧
    ∀ b, K b * Pauli.toMatrix π = ν b • (Pauli.toMatrix π' * K (b + a))

/-- A unitary location (outcome `0` only) through which Pauli operators are pushed by
conjugation. -/
theorem canPush_unit {U : Matrix (Q → F2) (Q → F2) ℂ}
    (hU : ∀ π : Pauli Q, ∃ π', U * Pauli.toMatrix π = Pauli.toMatrix π' * U) :
    CanPush fun b => if b then 0 else U := by
  intro π
  obtain ⟨π', h⟩ := hU π
  refine ⟨false, fun _ => 1, π', fun _ => by simp, fun b => ?_⟩
  cases b <;> simp [h]

theorem canPush_one : CanPush fun b => if b then (0 : Matrix (Q → F2) (Q → F2) ℂ) else 1 :=
  canPush_unit fun π => ⟨π, by rw [Matrix.one_mul, Matrix.mul_one]⟩

theorem canPush_hadamard (q : Q) : CanPush fun b => if b then 0 else Clifford.hadamard q :=
  canPush_unit fun π => ⟨_, Clifford.hadamard_mul_toMatrix q π⟩

theorem canPush_cnot {c t : Q} (h : c ≠ t) : CanPush fun b => if b then 0 else Clifford.cnot c t :=
  canPush_unit fun π => ⟨_, Clifford.cnot_mul_toMatrix c t h π⟩

theorem canPush_sgate (d : Bool) (q : Q) : CanPush fun b => if b then 0 else sgate d q := by
  refine canPush_unit fun π => ?_
  cases d
  · exact ⟨_, Clifford.phaseGate_mul_toMatrix q π⟩
  · have hu := Clifford.rot_mem_unitaryGroup (Real.pi / 4) q
    have h1 : Clifford.phaseGate q * (Clifford.phaseGate q)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp hu
    have h2 : (Clifford.phaseGate q)ᴴ * Clifford.phaseGate q = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hu
    have key := Clifford.phaseGate_mul_toMatrix q (Pauli.phaseInvFun q π)
    rw [PauliAut.phaseGate_apply, Pauli.phaseFun_phaseInvFun] at key
    refine ⟨Pauli.phaseInvFun q π, ?_⟩
    simp only [sgate, ↓reduceIte]
    calc (Clifford.phaseGate q)ᴴ * Pauli.toMatrix π =
          (Clifford.phaseGate q)ᴴ * (Pauli.toMatrix π * Clifford.phaseGate q) *
            (Clifford.phaseGate q)ᴴ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = Pauli.toMatrix (Pauli.phaseInvFun q π) * (Clifford.phaseGate q)ᴴ := by
            rw [← key, ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- **A measurement**: the Pauli operator passes, the outcome is flipped if it anticommutes with
the measured operator. -/
theorem canPush_prj {G : Matrix (Q → F2) (Q → F2) ℂ} (e : Pauli Q → F2)
    (hG : ∀ π, (Pauli.toMatrix π)ᴴ * G * Pauli.toMatrix π = F2.sign ℂ (e π) • G) :
    CanPush fun b => prj G (F2.ofBool b) := by
  intro π
  refine ⟨boolOf (e π), fun _ => 1, π, fun _ => by simp, fun b => ?_⟩
  dsimp only
  rw [prj_mul_of_comm (mul_toMatrix_of_conj (hG π)), one_smul, bf_add, bf_boolOf]

theorem pmat_x_mul_pmat_z (a b : Q → F2) : pmat a 0 * pmat 0 b = pmat a b := by
  ext t s
  rw [pmat_mul_apply, zero_dotProduct, F2.sign_zero, one_mul, pmat_apply, pmat_apply, add_zero]
  have e : t + a = s ↔ t = s + a := by
    constructor
    · rintro rfl
      rw [F2.vec_add_add_cancel]
    · rintro rfl
      rw [F2.vec_add_add_cancel]
  simp only [e]

theorem mpow_xq (q : Q) (α : Bool) : mpow (xq q) α = pmat (Pi.single q (F2.ofBool α)) 0 := by
  cases α <;> simp [mpow, pmat_zero_zero]

theorem mpow_zq (q : Q) (γ : Bool) : mpow (zq q) γ = pmat 0 (Pi.single q (F2.ofBool γ)) := by
  cases γ <;> simp [mpow, pmat_zero_zero]

/-- The `X^α Z^γ` part of a Pauli operator on the qubit `q`, split off. -/
theorem exists_split (π : Pauli Q) (q : Q) : ∃ (π' : Pauli Q) (α γ : Bool), PTriv π' {q} ∧
    Pauli.toMatrix π = Pauli.toMatrix π' * (mpow (xq q) α * mpow (zq q) γ) := by
  set α := boolOf (π.x q)
  set γ := boolOf (π.z q)
  set σ : Pauli Q := ⟨Pi.single q (F2.ofBool α), Pi.single q (F2.ofBool γ), 0⟩ with hσ
  refine ⟨π * σ⁻¹, α, γ, fun q' hq' => ?_, ?_⟩
  · rw [mem_singleton] at hq'
    subst hq'
    simp only [GenPauli.mul_x, GenPauli.mul_z, Pauli.inv_x, Pauli.inv_z, Pi.add_apply, hσ,
      Pi.single_eq_same, bf_boolOf, α, γ]
    exact ⟨F2.add_self _, F2.add_self _⟩
  · have e1 : Pauli.toMatrix π = Pauli.toMatrix (π * σ⁻¹) * Pauli.toMatrix σ := by
      rw [← map_mul, inv_mul_cancel_right]
    rw [e1]
    congr 1
    change pmat (Pi.single q (F2.ofBool α)) (Pi.single q (F2.ofBool γ)) = _
    rw [mpow_xq, mpow_zq, pmat_x_mul_pmat_z]

theorem zq_mul_xq (q : Q) : zq q * xq q = -(xq q * zq q) := by
  rw [xq_mul_zq, neg_neg]

theorem measProj_Z_eq_prj (q : Q) (c : F2) : Pauli.measProj (Pauli.Z q) c = prj (zq q) c :=
  measProj_Z q c

theorem measProj_X_eq_prj (q : Q) (c : F2) : Pauli.measProj (Pauli.X q) c = prj (xq q) c :=
  measProj_X q c

theorem pkr_xz_eq (q : Q) (b : Bool) :
    pkr (xq q) (zq q) b = pmat (toF (Pi.single q b)) 0 * Pauli.measProj (Pauli.Z q) (F2.ofBool b) :=
      by
  rw [pkr, mpow_xq, measProj_Z_eq_prj, toF_single]

theorem pkr_zx_eq (q : Q) (b : Bool) :
    pkr (zq q) (xq q) b = pmat 0 (toF (Pi.single q b)) * Pauli.measProj (Pauli.X q) (F2.ofBool b) :=
      by
  rw [pkr, mpow_zq, measProj_X_eq_prj, toF_single]

theorem star_mul_self_sg (c : F2) : star (F2.sign ℂ c) * F2.sign ℂ c = 1 := by
  rw [star_sg, F2.sign_mul_self]

/-- **A preparation of `|0⟩`**: the `X` part on its qubit flips its cell, the `Z` part becomes
the sign of the cell, the rest passes. -/
theorem canPush_pkr_xz (q : Q) : CanPush (pkr (xq q) (zq q)) := by
  intro π
  obtain ⟨π', α, γ, htr, hπ⟩ := exists_split π q
  have hloc : ∀ b, IsLocalMat {q} (pkr (xq q) (zq q) b) := fun b => by
    rw [pkr_xz_eq]
    exact (isLocalMat_pmat (by rw [toF_single]; exact single_mem_supF q _ (mem_singleton_self q))
      (zero_mem_supF _)).mul (isLocalMat_measProjZ q _)
  refine ⟨α, fun b => F2.sign ℂ (F2.ofBool (γ && (b + α))), π', fun _ => star_mul_self_sg _,
    fun b => ?_⟩
  rw [hπ, ← Matrix.mul_assoc, isLocalMat_mul_toMatrix (hloc b) htr, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pkr _ _ b), pkr_mul_mpow_flip (pmatX_mul_self q) (xq_mul_zq q),
    pkr_mul_mpow_meas (pmatZ_mul_self q), Matrix.mul_smul]

/-- **A preparation of `|+⟩`**: the `Z` part on its qubit flips its cell, the `X` part becomes
the sign of the cell, the rest passes. -/
theorem canPush_pkr_zx (q : Q) : CanPush (pkr (zq q) (xq q)) := by
  intro π
  obtain ⟨π', α, γ, htr, hπ⟩ := exists_split π q
  have hloc : ∀ b, IsLocalMat {q} (pkr (zq q) (xq q) b) := fun b => by
    rw [pkr_zx_eq]
    have hz : toF (Pi.single q b) ∈ supF {q} := by
      rw [toF_single]
      exact single_mem_supF q _ (mem_singleton_self q)
    exact (isLocalMat_pmat (zero_mem_supF _) hz).mul (isLocalMat_measProjX q _)
  refine ⟨γ, fun b => F2.sign ℂ (F2.ofBool (α && b)), π', fun _ => star_mul_self_sg _, fun b => ?_⟩
  rw [hπ, ← Matrix.mul_assoc, isLocalMat_mul_toMatrix (hloc b) htr, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pkr _ _ b), pkr_mul_mpow_meas (pmatX_mul_self q), Matrix.smul_mul,
    pkr_mul_mpow_flip (pmatZ_mul_self q) (zq_mul_xq q), Matrix.mul_smul]

/-- **Every ideal location lets every Pauli operator through** (the forward frame push of the
Clifford calculus): preparations, `CNOT`s, measurements, waits, Hadamard and phase gates. -/
theorem canPush_skraus (β h p d : Bool) (op : Op Q) :
    CanPush fun b => skraus β h p d op 0 b := by
  cases op with
  | prep q =>
    cases β
    · have e : (fun b => skraus false h p d (.prep q) 0 b) = pkr (xq q) (zq q) := by
        funext b
        rw [pkr_xz_eq]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact canPush_pkr_xz q
    · have e : (fun b => skraus true h p d (.prep q) 0 b) = pkr (zq q) (xq q) := by
        funext b
        rw [pkr_zx_eq]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact canPush_pkr_zx q
  | cnot a c hac =>
    cases β
    · have e : (fun b => skraus false h p d (.cnot a c hac) 0 b) =
          fun b => if b then 0 else Clifford.cnot a c := by
        funext b
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact canPush_cnot hac
    · have e : (fun b => skraus true h p d (.cnot a c hac) 0 b) =
          fun b => if b then 0 else Clifford.cnot c a := by
        funext b
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact canPush_cnot (Ne.symm hac)
  | meas q =>
    cases β
    · have e : (fun b => skraus false h p d (.meas q) 0 b) = fun b => prj (zq q) (F2.ofBool b) := by
        funext b
        rw [← measProj_Z_eq_prj]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact canPush_prj (fun π => π.x q) fun π => conj_zq π q
    · have e : (fun b => skraus true h p d (.meas q) 0 b) = fun b => prj (xq q) (F2.ofBool b) := by
        funext b
        rw [← measProj_X_eq_prj]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact canPush_prj (fun π => π.z q) fun π => conj_xq π q
  | wait q =>
    cases p
    · cases h
      · have e : (fun b => skraus β false false d (.wait q) 0 b) =
            fun b => if b then 0 else 1 := by
          funext b
          simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
        rw [e]
        exact canPush_one
      · have e : (fun b => skraus β true false d (.wait q) 0 b) =
            fun b => if b then 0 else Clifford.hadamard q := by
          funext b
          simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH]
        rw [e]
        exact canPush_hadamard q
    · have e : (fun b => skraus β h true d (.wait q) 0 b) =
          fun b => if b then 0 else sgate d q := by
        funext b
        simp [skraus, faultX_zero, faultZ_zero, pmat_zero_zero]
      rw [e]
      exact canPush_sgate d q

end Push

/-! ### Chains of frames through a circuit -/

section Chains

variable {Out : Type}

open PFrame

theorem idealM_apply (D : STower.Circuit Out) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    idealM D x.1 = fun b => skraus (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) x.2 0 b :=
  idealM_eq D hx

/-- **The forward frame push along a program**: a frame clean at the cells of the program can be
pushed through it. -/
theorem exists_chain (D : STower.Circuit Out) :
    ∀ (P : List (D.L × Op D.Q)) (U : PFrame D.L D.Q), (∀ x ∈ P, x ∈ D.prog) →
      (P.map Prod.fst).Nodup → (∀ x ∈ P, U.Clean x.1) → ∃ V, Chain (idealM D) P U V
  | [], U, _, _, _ => ⟨U, rfl⟩
  | x :: P, U, hsub, hnd, hcl => by
    have hx : x ∈ D.prog := hsub x List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨a, ν, π', hν, hK⟩ := canPush_skraus (D.basis x.1) (D.had x.1) (D.ph x.1)
      (D.dg x.1) x.2 U.pauli
    obtain ⟨V, hV⟩ := exists_chain D P (U.next x.1 a ν π')
      (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd.2 fun y hy => by
        have hne : y.1 ≠ x.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hy)
        obtain ⟨h1, h2⟩ := hcl y (List.mem_cons_of_mem _ hy)
        exact ⟨by simp [next, Function.update_of_ne hne, h1],
          by simp [next, Function.update_of_ne hne, h2]⟩
    refine ⟨V, U.next x.1 a ν π', ⟨a, ν, π', hcl x List.mem_cons_self, hν, ?_, rfl⟩, hV⟩
    rw [idealM_apply D hx]
    exact hK

/-- A chain of the ideal circuit is a chain avoiding the empty set. -/
theorem achain_empty_of_chain (D : STower.Circuit Out) :
    ∀ {P : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, (∀ x ∈ P, x ∈ D.prog) →
      Chain (idealM D) P U V → AChain D ∅ P U V
  | [], _, _, _, h => h
  | x :: _, _, _, hsub, ⟨W, hW, hP⟩ => by
    refine ⟨W, ⟨fun h => absurd h (notMem_empty _), fun _ => ?_⟩,
      achain_empty_of_chain D (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hP⟩
    rw [← idealM_eq D (hsub x List.mem_cons_self)]
    exact hW

/-- Chains compose along concatenated programs. -/
theorem chain_append {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ {P P' : List (L × Op Q)} {U W V : PFrame L Q}, Chain M P U W → Chain M P' W V →
      Chain M (P ++ P') U V
  | [], _, _, _, _, h, h' => by
    change _ = _ at h
    subst h
    exact h'
  | _ :: _, _, _, _, _, ⟨W', hW', hP⟩, h' => ⟨W', hW', chain_append M hP h'⟩

end Chains

/-! ### The pairing of a frame with the Heisenberg evolution of a character -/

section Pairing

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The sign of a bit with weight `c`. -/
noncomputable def csg (c m : Bool) : ℂ := ((if c && m then -1 else 1 : ℝ) : ℂ)

theorem csg_add (c m a : Bool) : csg c (m + a) = csg c a * csg c m := by
  cases c <;> cases m <;> cases a <;> norm_num [csg]

theorem csg_mul_self (c a : Bool) : csg c a * csg c a = 1 := by
  cases c <;> cases a <;> norm_num [csg]

/-- **The pairing through one location**: conjugating the Heisenberg sum of a location by the
frame before it is conjugating by the frame after it, with the sign of the flip of the cell. -/
theorem conj_heis_step (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (c : Bool) {π π' : Pauli Q}
    {a : Bool} {ν : Bool → ℂ} (hν : ∀ b, star (ν b) * ν b = 1)
    (hK : ∀ b, K b * Pauli.toMatrix π = ν b • (Pauli.toMatrix π' * K (b + a)))
    (W : Matrix (Q → F2) (Q → F2) ℂ) :
    (Pauli.toMatrix π)ᴴ * (∑ m : Bool, csg c m • ((K m)ᴴ * W * K m)) * Pauli.toMatrix π =
      csg c a • ∑ m : Bool, csg c m •
        ((K m)ᴴ * ((Pauli.toMatrix π')ᴴ * W * Pauli.toMatrix π') * K m) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  have e : ∀ m, (Pauli.toMatrix π)ᴴ * (csg c m • ((K m)ᴴ * W * K m)) * Pauli.toMatrix π =
      csg c m • ((K (m + a))ᴴ * ((Pauli.toMatrix π')ᴴ * W * Pauli.toMatrix π') * K (m + a)) := by
    intro m
    have h1 : (Pauli.toMatrix π)ᴴ * ((K m)ᴴ * W * K m) * Pauli.toMatrix π =
        (K m * Pauli.toMatrix π)ᴴ * W * (K m * Pauli.toMatrix π) := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have h2 : (K m * Pauli.toMatrix π)ᴴ * W * (K m * Pauli.toMatrix π) =
        (K (m + a))ᴴ * ((Pauli.toMatrix π')ᴴ * W * Pauli.toMatrix π') * K (m + a) := by
      rw [hK m, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hν, one_smul]
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.mul_smul, Matrix.smul_mul, h1, h2]
  simp only [e]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun m => ?_
  simp only [Equiv.coe_addRight, smul_smul, csg_add]
  rw [← mul_assoc (csg c a), csg_mul_self, one_mul]

variable {Out : Type}

open PFrame

/-- The record of a program with a first location `x` not repeated later. -/
theorem regRec_cons {L Q : Type} [DecidableEq L] (x : L × Op Q) (P : List (L × Op Q))
    (hx : x.1 ∉ P.map Prod.fst) (f : L → Bool) :
    regRec (x :: P) f = qupd x.1 x.2 (f x.1) 0 + regRec P f := by
  have h0 : ∀ (P : List (L × Op Q)) (r : L → Bool), (∀ y ∈ P, r y.1 = false) →
      P.foldl (fun r y => qupd y.1 y.2 ((0 : L → Bool) y.1) r) r = r := by
    intro P
    induction P with
    | nil => intro r _; rfl
    | cons y P ih =>
      intro r hr
      simp only [List.foldl_cons]
      have : qupd y.1 y.2 ((0 : L → Bool) y.1) r = r := by
        obtain ⟨l, op⟩ := y
        cases op with
        | meas q =>
          change Function.update r l false = r
          rw [← hr (l, .meas q) List.mem_cons_self, Function.update_eq_self]
        | _ => rfl
      rw [this]
      exact ih r fun z hz => hr z (List.mem_cons_of_mem _ hz)
  have hr : ∀ y ∈ P, qupd x.1 x.2 (f x.1) 0 y.1 = false := by
    intro y hy
    have hne : y.1 ≠ x.1 := fun h => hx (h ▸ List.mem_map_of_mem hy)
    obtain ⟨l, op⟩ := x
    cases op with
    | meas q =>
      change Function.update (0 : L → Bool) l (f l) y.1 = false
      rw [Function.update_of_ne hne]
      rfl
    | _ => rfl
  unfold regRec
  simp only [List.foldl_cons]
  calc P.foldl (fun r x => qupd x.1 x.2 (f x.1) r) (qupd x.1 x.2 (f x.1) 0) =
        P.foldl (fun r x => qupd x.1 x.2 ((0 + f) x.1) r) (qupd x.1 x.2 (f x.1) 0 + 0) := by
          rw [zero_add, add_zero]
    _ = P.foldl (fun r y => qupd y.1 y.2 ((0 : L → Bool) y.1) r) (qupd x.1 x.2 (f x.1) 0) +
          P.foldl (fun r x => qupd x.1 x.2 (f x.1) r) 0 := (foldl_qupd_add 0 f P _ 0).symm
    _ = _ := by rw [h0 P _ hr]

theorem chiR_qupd_zero {L Q : Type} [Fintype L] [DecidableEq L] (a : L → Bool) (l : L)
    (op : Op Q) (c : Bool) :
    (chiR a (qupd l op c (0 : L → Bool)) : ℂ) = csg (a l && isMeas op) c := by
  cases op with
  | meas q =>
    rw [show qupd l (.meas q) c (0 : L → Bool) = Function.update (0 : L → Bool) l c from rfl,
      chiR_update rfl, chiR_zero]
    simp [csg, isMeas]
  | _ => simp [qupd, chiR_zero, csg, isMeas]

/-- **The pairing along a chain** (the forward frame and the backward Heisenberg evolution of
the character `a`): conjugating the Heisenberg evolution by the first frame of a chain of the
ideal circuit is conjugating by the last frame, with the sign `χ_a` of the record flips of the
chain. -/
theorem chain_pairing (D : STower.Circuit Out) (a : D.L → Bool) :
    ∀ (P : List (D.L × Op D.Q)) (U V : PFrame D.L D.Q), (∀ x ∈ P, x ∈ D.prog) →
      (P.map Prod.fst).Nodup → Chain (idealM D) P U V → ∀ (W : PW D.Q) (ε : ℂ),
        (Pauli.toMatrix V.pauli)ᴴ * pmatO W * Pauli.toMatrix V.pauli = ε • pmatO W →
          (Pauli.toMatrix U.pauli)ᴴ * pmatO (sback D.basis D.had D.ph D.dg a 0 P W) *
              Pauli.toMatrix U.pauli =
            (ε * chiR a (regRec P V.flip)) • pmatO (sback D.basis D.had D.ph D.dg a 0 P W)
  | [], U, V, _, _, h, W, ε, hW => by
    change U = V at h
    subst h
    simp only [sback_nil]
    rw [hW, show regRec ([] : List (D.L × Op D.Q)) U.flip = 0 from rfl, chiR_zero,
      Complex.ofReal_one, mul_one]
  | x :: P, U, V, hsub, hnd, ⟨W', ⟨ax, ν, π', hc, hν, hK, hW'⟩, hP⟩, W, ε, hW => by
    have hx : x ∈ D.prog := hsub x List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hnd
    have hflip : V.flip x.1 = ax := by
      rw [chain_flip_of_notMem hP x.1 hnd.1, hW']
      simp [next]
    rw [idealM_apply D hx] at hK
    subst hW'
    have ih : (Pauli.toMatrix π')ᴴ * pmatO (sback D.basis D.had D.ph D.dg a 0 P W) *
        Pauli.toMatrix π' = (ε * chiR a (regRec P V.flip)) •
          pmatO (sback D.basis D.had D.ph D.dg a 0 P W) :=
      chain_pairing D a P _ V (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hnd.2 hP W ε hW
    have hheis := skraus_heisO (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) (a x.1) x.2 0
      (sback D.basis D.had D.ph D.dg a 0 P W)
    rw [CSSTower.flipOf_zero] at hheis
    have hcs : ∀ m : Bool, (((if a x.1 && isMeas x.2 && (m + false) then -1 else 1 : ℝ)) : ℂ) =
        csg (a x.1 && isMeas x.2) m := fun m => by
      rw [Bool.add_false]
      rfl
    simp only [hcs] at hheis
    rw [sback_cons, Pi.zero_apply, ← hheis, conj_heis_step _ _ hν hK, ih]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, smul_smul]
    rw [regRec_cons x P hnd.1, chiR_add, Complex.ofReal_mul, chiR_qupd_zero, hflip]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    ring

end Pairing

/-! ### Where the Heisenberg evolution of a character dies -/

section Kill

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The Heisenberg evolution of a character dies only at a preparation or a measurement**
whose qubit carries the operator conjugate to its basis (`X` for the `Z` basis, `Z` for the `X`
basis). -/
theorem sstep_eq_none {β h p d c : Bool} {op : Op Q} {w : PV Q}
    (hn : sstep β h p d c op 0 w = none) :
    ∃ q, (op = .prep q ∨ op = .meas q) ∧ (if β then w.2.2 q else w.2.1 q) = true := by
  cases op with
  | prep q =>
    refine ⟨q, Or.inl rfl, ?_⟩
    cases β <;> by_contra hb <;>
      simp_all [sstep, hstep, hbase, liftW, fsgn_zero]
  | meas q =>
    refine ⟨q, Or.inr rfl, ?_⟩
    cases β <;> by_contra hb <;>
      simp_all [sstep, hstep, hbase, liftW, fsgn_zero]
  | cnot a b hab =>
    cases β <;> simp [sstep, hstep, hbase, liftW, fsgn_zero] at hn
  | wait q =>
    cases p <;> cases h <;> simp [sstep, hstep, hbase, liftW, fsgn_zero] at hn

/-- Conjugating an operator with phase by a Pauli operator multiplies it by the sign of their
symplectic product. -/
theorem conj_pmat4 (π : Pauli Q) (w : PV Q) :
    (Pauli.toMatrix π)ᴴ * pmat4 w * Pauli.toMatrix π =
      F2.sign ℂ (π.z ⬝ᵥ toF w.2.1 + toF w.2.2 ⬝ᵥ π.x) • pmat4 w := by
  rw [conj_toMatrix, pmat4, Matrix.mul_smul, Matrix.smul_mul, smul_comm]
  have h := pmat_conj π.x π.z (toF w.2.1) (toF w.2.2) 0
  rw [F2.sign_zero, one_smul, zero_add] at h
  rw [h]

theorem conj_Z_pmat4 (q : Q) (w : PV Q) :
    (Pauli.toMatrix (Pauli.Z q : Pauli Q))ᴴ * pmat4 w * Pauli.toMatrix (Pauli.Z q) =
      F2.sign ℂ (F2.ofBool (w.2.1 q)) • pmat4 w := by
  rw [conj_pmat4]
  congr 2
  change Pi.single q 1 ⬝ᵥ toF w.2.1 + toF w.2.2 ⬝ᵥ 0 = _
  rw [single_dotProduct, one_mul, dotProduct_zero, add_zero, toF_apply]

theorem conj_X_pmat4 (q : Q) (w : PV Q) :
    (Pauli.toMatrix (Pauli.X q : Pauli Q))ᴴ * pmat4 w * Pauli.toMatrix (Pauli.X q) =
      F2.sign ℂ (F2.ofBool (w.2.2 q)) • pmat4 w := by
  rw [conj_pmat4]
  congr 2
  change (0 : Q → F2) ⬝ᵥ toF w.2.1 + toF w.2.2 ⬝ᵥ Pi.single q 1 = _
  rw [zero_dotProduct, zero_add, dotProduct_single, mul_one, toF_apply]

theorem pmat4_ne_zero (w : PV Q) : pmat4 w ≠ 0 := by
  intro h
  have h2 := congrArg (fun M => (Pauli.toMatrix (⟨toF w.2.1, toF w.2.2, w.1⟩ : Pauli Q))ᴴ * M) h
  have e : pmat4 w = Pauli.toMatrix (⟨toF w.2.1, toF w.2.2, w.1⟩ : Pauli Q) := by
    rw [toMatrix_eq_pmat, pmat4, Pauli.phaseChar_apply]
  simp only [Matrix.mul_zero] at h2
  rw [e, (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))] at h2
  exact one_ne_zero h2

omit [Fintype Q] [DecidableEq Q] in
/-- **The sign of a conjugation of a nonzero operator.** -/
theorem eq_neg_one_of_smul {W : Matrix (Q → F2) (Q → F2) ℂ} (hW : W ≠ 0) {c : ℝ}
    (hc : c = 1 ∨ c = -1) (h : -W = (c : ℂ) • W) : c = -1 := by
  rcases hc with rfl | rfl
  · exfalso
    rw [Complex.ofReal_one, one_smul] at h
    exact hW (by
      have : (2 : ℂ) • W = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel W
      exact (smul_eq_zero.mp this).resolve_left two_ne_zero)
  · rfl

/-- The insertion of the measured operator right after a preparation or a measurement: it
stabilizes the output of the location. -/
theorem insert_step (β h p d : Bool) {op : Op Q} {q : Q} (hop : op = .prep q ∨ op = .meas q) :
    ∃ ν : Bool → ℂ, (∀ b, star (ν b) * ν b = 1) ∧ ∀ b,
      skraus β h p d op 0 b * Pauli.toMatrix (1 : Pauli Q) =
        ν b • (Pauli.toMatrix (if β then Pauli.X q else Pauli.Z q) *
          skraus β h p d op 0 (b + false)) := by
  rw [map_one]
  simp only [Matrix.mul_one, Bool.add_false]
  rcases hop with rfl | rfl
  · refine ⟨fun _ => 1, fun _ => by simp, fun b => ?_⟩
    rw [one_smul]
    cases β
    · have e : skraus false h p d (.prep q) 0 b = pkr (xq q) (zq q) b := by
        rw [pkr_xz_eq]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact (meas_mul_pkr (pmatZ_mul_self q) (xq_mul_zq q) b).symm
    · have e : skraus true h p d (.prep q) 0 b = pkr (zq q) (xq q) b := by
        rw [pkr_zx_eq]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact (meas_mul_pkr (pmatX_mul_self q) (zq_mul_xq q) b).symm
  · refine ⟨fun b => F2.sign ℂ (F2.ofBool b), fun _ => star_mul_self_sg _, fun b => ?_⟩
    cases β
    · have e : skraus false h p d (.meas q) 0 b = prj (zq q) (F2.ofBool b) := by
        rw [← measProj_Z_eq_prj]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      change _ = _ • (zq q * _)
      rw [mul_prj_self (pmatZ_mul_self q), smul_smul, F2.sign_mul_self, one_smul]
    · have e : skraus true h p d (.meas q) 0 b = prj (xq q) (F2.ofBool b) := by
        rw [← measProj_X_eq_prj]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      change _ = _ • (xq q * _)
      rw [mul_prj_self (pmatX_mul_self q), smul_smul, F2.sign_mul_self, one_smul]

end Kill

/-! ### Composition of frames and the group of stabilizer flips -/

section Comp

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

namespace PFrame

/-- **The composition of two frames**: `(U ∘ U') ξ = U (U' ξ)`. -/
def comp (U U' : PFrame L Q) : PFrame L Q :=
  ⟨U.flip + U'.flip, fun l b => U.cph l b * U'.cph l (b + U.flip l), U.pauli * U'.pauli⟩

/-- The identity frame. -/
def idF : PFrame L Q :=
  ⟨0, fun _ _ => 1, 1⟩

omit [DecidableEq L] [DecidableEq Q] in
theorem ph_comp (U U' : PFrame L Q) (s : L → Bool) :
    (U.comp U').ph s = U.ph s * U'.ph (s + U.flip) := by
  unfold ph comp
  rw [← prod_mul_distrib]
  rfl

omit [DecidableEq L] in
theorem act_comp (U U' : PFrame L Q) (ξ : Cfg L Q → ℂ) :
    (U.comp U').act ξ = U.act (U'.act ξ) := by
  funext p
  obtain ⟨s, x⟩ := p
  change (U.comp U').ph s * (Pauli.toMatrix (U.pauli * U'.pauli) *ᵥ
      fun y => ξ (s + (U.flip + U'.flip), y)) x = U.ph s * (Pauli.toMatrix U.pauli *ᵥ
      fun y => U'.ph (s + U.flip) * (Pauli.toMatrix U'.pauli *ᵥ
        fun y' => ξ (s + U.flip + U'.flip, y')) y) x
  rw [ph_comp]
  have e : (fun y => U'.ph (s + U.flip) * (Pauli.toMatrix U'.pauli *ᵥ
      fun y' => ξ (s + U.flip + U'.flip, y')) y) = U'.ph (s + U.flip) •
      (Pauli.toMatrix U'.pauli *ᵥ fun y' => ξ (s + U.flip + U'.flip, y')) := rfl
  rw [e, mulVec_smul, mulVec_mulVec, Pi.smul_apply, smul_eq_mul, ← map_mul, add_assoc]
  ring

omit [Fintype L] in
theorem fstep_comp {l : L} {K : Bool → Matrix (Q → F2) (Q → F2) ℂ} {U V U' V' : PFrame L Q}
    (h : FStep l K U V) (h' : FStep l K U' V') : FStep l K (U.comp U') (V.comp V') := by
  obtain ⟨a, ν, π, ⟨hf, hc⟩, hν, hK, rfl⟩ := h
  obtain ⟨a', ν', π', ⟨hf', hc'⟩, hν', hK', rfl⟩ := h'
  refine ⟨a + a', fun b => ν b * ν' (b + a), π * π', ⟨?_, ?_⟩, fun b => ?_, fun b => ?_, ?_⟩
  · simp [comp, hf, hf']
  · funext b
    simp [comp, hc, hc']
  · rw [star_mul', mul_mul_mul_comm, hν, hν', one_mul]
  · rw [comp, map_mul, ← Matrix.mul_assoc, hK, Matrix.smul_mul, Matrix.mul_assoc, hK',
      Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← map_mul, add_assoc]
  · simp only [comp, next]
    congr 1
    · funext l'
      by_cases hl : l' = l
      · subst hl
        simp
      · simp [Function.update_of_ne hl]
    · funext l' b
      by_cases hl : l' = l
      · subst hl
        simp
      · simp [Function.update_of_ne hl]

end PFrame

open PFrame

omit [Fintype L] in
theorem chain_comp {M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ} :
    ∀ {P : List (L × Op Q)} {U V U' V' : PFrame L Q}, Chain M P U V → Chain M P U' V' →
      Chain M P (U.comp U') (V.comp V')
  | [], _, _, _, _, h, h' => by
    change _ = _ at h h'
    rw [h, h']
    rfl
  | _ :: _, _, _, _, _, ⟨W, hW, hP⟩, ⟨W', hW', hP'⟩ =>
    ⟨W.comp W', fstep_comp hW hW', chain_comp hP hP'⟩

omit [Fintype L] in
/-- The identity frame passes every location. -/
theorem chain_idF (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ P : List (L × Op Q), Chain M P idF idF
  | [] => rfl
  | x :: P => by
    refine ⟨idF, ⟨false, fun _ => 1, 1, ⟨rfl, rfl⟩, fun _ => by simp, fun b => ?_, ?_⟩,
      chain_idF M P⟩
    · rw [one_smul, Bool.add_false]
      change M x.1 b * Pauli.toMatrix (1 : Pauli Q) = Pauli.toMatrix (1 : Pauli Q) * M x.1 b
      rw [map_one, Matrix.mul_one, Matrix.one_mul]
    · simp only [idF, next]
      congr 1
      · funext l
        by_cases hl : l = x.1
        · subst hl
          rw [Function.update_self]
          rfl
        · simp [Function.update_of_ne hl]
      · funext l b
        by_cases hl : l = x.1
        · subst hl
          simp
        · simp [Function.update_of_ne hl]

omit [DecidableEq L] in
theorem idF_act (ξ : Cfg L Q → ℂ) : (idF : PFrame L Q).act ξ = ξ := by
  funext p
  simp [act, idF, ph]

end Comp

/-! ### Duality for groups of records -/

section Dual

variable {L : Type} [Fintype L]

/-- **The annihilator separates**: a record outside a group of records is detected by a character
trivial on the group. -/
theorem exists_char_of_notMem (T : Set (L → Bool)) (h0 : (0 : L → Bool) ∈ T)
    (hadd : ∀ r ∈ T, ∀ r' ∈ T, r + r' ∈ T) {t : L → Bool} (ht : t ∉ T) :
    ∃ a, (∀ r ∈ T, chiR a r = 1) ∧ chiR a t = -1 := by
  classical
  set g : (L → Bool) → ℝ := fun r => if r ∈ T then 1 else 0 with hg
  have hshift : ∀ s ∈ T, ∀ r, g (r + s) = g r := by
    intro s hs r
    have : r + s ∈ T ↔ r ∈ T := ⟨fun h => by
      have := hadd _ h s hs
      rwa [add_assoc, bvec_add_self, add_zero] at this, fun h => hadd r h s hs⟩
    simp only [hg, this]
  have hA : ∀ a, (∃ s ∈ T, chiR a s = -1) → fhat g a = 0 := by
    rintro a ⟨s, hs, has⟩
    have e : fhat g a = -fhat g a := by
      calc fhat g a = ∑ r, g (r + s) * chiR a (r + s) :=
            (Fintype.sum_equiv (Equiv.addRight s) _ _ fun r => by
              simp only [Equiv.coe_addRight, add_assoc, bvec_add_self, add_zero])
        _ = -fhat g a := by
            rw [fhat, ← sum_neg_distrib]
            refine sum_congr rfl fun r _ => ?_
            rw [hshift s hs, chiR_add, has]
            ring
    linarith
  have hB : ∀ a, (∀ r ∈ T, chiR a r = 1) → fhat g a = ∑ r, g r := by
    intro a ha
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ T
    · rw [ha r hr, mul_one]
    · simp [hg, hr]
  have hN : 1 ≤ ∑ r, g r := by
    have : g 0 = 1 := by simp [hg, h0]
    rw [← this]
    exact single_le_sum (f := g) (fun r _ => by simp only [hg]; split_ifs <;> norm_num)
      (mem_univ 0)
  by_contra hno
  push Not at hno
  have hterm : ∀ a, 0 ≤ chiR a t * fhat g a := by
    intro a
    by_cases ha : ∀ r ∈ T, chiR a r = 1
    · have h1 : chiR a t = 1 := (chiR_pm a t).resolve_right (hno a ha)
      rw [h1, one_mul, hB a ha]
      linarith
    · push Not at ha
      obtain ⟨s, hs, hs1⟩ := ha
      have hs' : chiR a s = -1 := (chiR_pm a s).resolve_left hs1
      rw [hA a ⟨s, hs, hs'⟩, mul_zero]
  have hpos : 0 < ∑ a, chiR a t * fhat g a := by
    have h0' : chiR 0 t * fhat g 0 = ∑ r, g r := by
      rw [chiR_comm, chiR_zero, one_mul, hB 0 fun r _ => by rw [chiR_comm, chiR_zero]]
    calc (0 : ℝ) < chiR 0 t * fhat g 0 := by linarith
      _ ≤ ∑ a, chiR a t * fhat g a :=
          single_le_sum (f := fun a => chiR a t * fhat g a) (fun a _ => hterm a) (mem_univ 0)
  rw [sum_chiR_mul_fhat] at hpos
  simp [hg, ht] at hpos

end Dual

/-! ### The stabilizer formalism at level `0` -/

section Base

variable {Out : Type}

open PFrame

theorem exists_split_none {L Q : Type} [Fintype Q] [DecidableEq Q] (β had ph dg a : L → Bool)
    (F : L → Fault) :
    ∀ (P : List (L × Op Q)) (W : PW Q), sback β had ph dg a F P W = none → W ≠ none →
      ∃ (P₁ : List (L × Op Q)) (x : L × Op Q) (P₂ : List (L × Op Q)) (w : PV Q),
        P = P₁ ++ x :: P₂ ∧ sback β had ph dg a F P₂ W = some w ∧
          sstep (β x.1) (had x.1) (ph x.1) (dg x.1) (a x.1) x.2 (F x.1) w = none
  | [], W, h, hW => absurd h hW
  | y :: P, W, h, hW => by
    rw [sback_cons] at h
    rcases hP : sback β had ph dg a F P W with _ | w
    · obtain ⟨P₁, x, P₂, w, rfl, h2, h3⟩ := exists_split_none β had ph dg a F P W hP hW
      exact ⟨y :: P₁, x, P₂, w, rfl, h2, h3⟩
    · rw [hP, Option.bind_some] at h
      exact ⟨[], y, P, w, rfl, hP, h⟩

theorem foldl_qupd_zero_of {L Q : Type} [DecidableEq L] (f : L → Bool) :
    ∀ P : List (L × Op Q), (∀ y ∈ P, f y.1 = false) →
      P.foldl (fun r x => qupd x.1 x.2 (f x.1) r) 0 = 0
  | [], _ => rfl
  | y :: P, h => by
    simp only [List.foldl_cons]
    have e : qupd y.1 y.2 (f y.1) (0 : L → Bool) = 0 := by
      obtain ⟨l, op⟩ := y
      cases op with
      | meas q =>
        change Function.update (0 : L → Bool) l (f l) = 0
        rw [h (l, .meas q) List.mem_cons_self]
        exact Function.update_eq_self l 0
      | _ => rfl
    rw [e]
    exact foldl_qupd_zero_of f P fun z hz => h z (List.mem_cons_of_mem _ hz)

theorem regRec_append_of_zero {L Q : Type} [DecidableEq L] (P P' : List (L × Op Q))
    (f : L → Bool) (h : ∀ y ∈ P, f y.1 = false) : regRec (P ++ P') f = regRec P' f := by
  unfold regRec
  rw [List.foldl_append, foldl_qupd_zero_of f P h]

theorem pmatO_some_zero {Q : Type} [Fintype Q] [DecidableEq Q] :
    pmatO (some ((0 : ZMod 4), (0 : Q → Bool), (0 : Q → Bool))) = 1 := by
  simp [pmatO, pmat4, toF_zero, pmat_zero_zero]

theorem conj_end {Q : Type} [Fintype Q] [DecidableEq Q] (π : Pauli Q) :
    (Pauli.toMatrix π)ᴴ * pmatO (some ((0 : ZMod 4), (0 : Q → Bool), (0 : Q → Bool))) *
      Pauli.toMatrix π = (1 : ℂ) • pmatO (some ((0 : ZMod 4), (0 : Q → Bool), (0 : Q → Bool))) := by
  rw [pmatO_some_zero, Matrix.mul_one, (Matrix.conjTranspose_mul_of_mem_unitaryGroup
    (Pauli.toMatrix_mem_unitaryGroup _)), one_smul]

theorem act_Z_cfg0 {L Q : Type} [Fintype L] [Fintype Q] [DecidableEq Q]
    (q : Q) : (⟨0, fun _ _ => 1, Pauli.Z q⟩ : PFrame L Q).act cfg0 = cfg0 := by
  funext p
  obtain ⟨s, x⟩ := p
  simp only [act, ph, prod_const_one, one_mul, add_zero, mulVec, dotProduct,
    Pauli.toMatrix_Z_apply, cfg0, ite_mul, zero_mul, Prod.mk.injEq]
  rw [sum_eq_single x]
  · by_cases hs : s = 0 <;> by_cases hx : x = 0 <;> simp [hs, hx]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- **A dead character is flipped by a chain from the trivial frame**: if the Heisenberg evolution
of `χ_a` dies, the operator conjugate to it is inserted where it dies and pushed to the end. -/
theorem exists_chain_of_heis_eq_none (C : STower.Circuit Out) (a : C.L → Bool)
    (hW : C.heis 0 a = none) :
    ∃ V, Chain (idealM C) C.prog idF V ∧ chiR a (regRec C.prog V.flip) = -1 := by
  have hheis : C.heis 0 a =
      sback C.basis C.had C.ph C.dg a 0 C.prog (some ((0 : ZMod 4), 0, 0)) := rfl
  rw [hheis] at hW
  obtain ⟨P₁, x, P₂, w, hP, hP₂, hx⟩ :=
    exists_split_none C.basis C.had C.ph C.dg a 0 C.prog _ hW (by simp)
  rw [Pi.zero_apply] at hx
  obtain ⟨q, hop, hbit⟩ := sstep_eq_none hx
  have hnd := C.nodup
  rw [hP, List.map_append, List.map_cons, List.nodup_append] at hnd
  have hxmem : x ∈ C.prog := by rw [hP]; simp
  have hsub₂ : ∀ y ∈ P₂, y ∈ C.prog := fun y hy => by rw [hP]; simp [hy]
  have hnd₂ : (P₂.map Prod.fst).Nodup := (List.nodup_cons.mp hnd.2.1).2
  have hx₂ : x.1 ∉ P₂.map Prod.fst := (List.nodup_cons.mp hnd.2.1).1
  obtain ⟨ν, hν, hK⟩ := insert_step (C.basis x.1) (C.had x.1) (C.ph x.1) (C.dg x.1) hop
  set σ : Pauli C.Q := if C.basis x.1 then Pauli.X q else Pauli.Z q with hσ
  set J : PFrame C.L C.Q := (idF : PFrame C.L C.Q).next x.1 false ν σ with hJ
  have hstep : FStep x.1 (idealM C x.1) idF J := by
    refine ⟨false, ν, σ, ⟨rfl, rfl⟩, hν, ?_, rfl⟩
    rw [idealM_apply C hxmem]
    exact hK
  have hclean : ∀ y ∈ P₂, J.Clean y.1 := by
    intro y hy
    have hne : y.1 ≠ x.1 := fun h => hx₂ (h ▸ List.mem_map_of_mem hy)
    refine ⟨?_, by simp [hJ, next, Function.update_of_ne hne, idF]⟩
    simp only [hJ, next, Function.update_of_ne hne, idF]
    rfl
  obtain ⟨V, hV⟩ := exists_chain C P₂ J hsub₂ hnd₂ hclean
  have hfull : Chain (idealM C) C.prog idF V := by
    rw [hP]
    exact chain_append _ (chain_idF _ P₁) ⟨J, hstep, hV⟩
  refine ⟨V, hfull, ?_⟩
  have hpair := chain_pairing C a P₂ J V hsub₂ hnd₂ hV _ 1 (conj_end V.pauli)
  rw [hP₂] at hpair
  have hconj : (Pauli.toMatrix J.pauli)ᴴ * pmatO (some w) * Pauli.toMatrix J.pauli =
      -pmatO (some w) := by
    change (Pauli.toMatrix σ)ᴴ * pmat4 w * Pauli.toMatrix σ = -pmat4 w
    rw [hσ]
    cases hb : C.basis x.1
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbit
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [conj_Z_pmat4, hbit, bf_true, F2.sign_one, neg_one_smul]
    · simp only [hb, ↓reduceIte] at hbit
      simp only [↓reduceIte]
      rw [conj_X_pmat4, hbit, bf_true, F2.sign_one, neg_one_smul]
  rw [hconj, one_mul] at hpair
  have h2 := eq_neg_one_of_smul (pmat4_ne_zero w) (chiR_pm a _) hpair
  have hzero : ∀ y ∈ P₁ ++ [x], V.flip y.1 = false := by
    intro y hy
    have hy₂ : y.1 ∉ P₂.map Prod.fst := by
      rcases List.mem_append.mp hy with hy | hy
      · exact fun h => hnd.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_cons_of_mem _ h) rfl
      · rw [List.mem_singleton] at hy
        rw [hy]
        exact hx₂
    rw [chain_flip_of_notMem hV _ hy₂]
    by_cases hyx : y.1 = x.1
    · rw [hyx]
      simp [hJ, next]
    · simp only [hJ, next, Function.update_of_ne hyx, idF]
      rfl
  rw [hP, show P₁ ++ x :: P₂ = (P₁ ++ [x]) ++ P₂ by simp, regRec_append_of_zero _ _ _ hzero]
  exact h2

/-- **The hard direction of the stabilizer formalism** (Gottesman–Knill for the records): a
character of the records with Fourier coefficient `0` is flipped by a spacetime stabilizer of the
ideal circuit. The stabilizer is found where the Heisenberg evolution of the character dies (or at
the start, if it survives with an `X` part): the operator conjugate to the Heisenberg one is
inserted there and pushed to the end. -/
theorem exists_stab_of_fhat_eq_zero (C : STower.Circuit Out) (a : C.L → Bool)
    (ha : fhat (C.recDist 0) a = 0) :
    ∃ V, Stab C ∅ V ∧ chiR a (regRec C.prog V.flip) = -1 := by
  have hf := C.fourier_recDist 0 a
  rw [ha, Complex.ofReal_zero] at hf
  have hsub : ∀ x ∈ C.prog, x ∈ C.prog := fun _ h => h
  have hheis : C.heis 0 a =
      sback C.basis C.had C.ph C.dg a 0 C.prog (some ((0 : ZMod 4), 0, 0)) := rfl
  rcases hW : C.heis 0 a with _ | w
  · obtain ⟨V, hV, h⟩ := exists_chain_of_heis_eq_none C a hW
    exact ⟨V, ⟨idF, idF_act _, fun _ _ => by simp [idF], achain_empty_of_chain C hsub hV⟩, h⟩
  · rw [C.pmatO_apply_zero, hW] at hf
    simp only at hf
    have hu : w.2.1 ≠ 0 := by
      intro hu
      rw [ite_eq_left hu] at hf
      exact (pow_ne_zero _ Complex.I_ne_zero) (by rw [← Pauli.phaseChar_apply]; exact hf.symm)
    obtain ⟨q, hq⟩ : ∃ q, w.2.1 q = true := by
      by_contra hno
      push Not at hno
      exact hu (funext fun q => Bool.eq_false_iff.mpr (hno q))
    set U : PFrame C.L C.Q := ⟨0, fun _ _ => 1, Pauli.Z q⟩ with hU
    obtain ⟨V, hV⟩ := exists_chain C C.prog U hsub C.nodup fun _ _ => ⟨rfl, rfl⟩
    refine ⟨V, ⟨U, act_Z_cfg0 q, fun _ _ => by simp [hU], achain_empty_of_chain C hsub hV⟩, ?_⟩
    have hpair := chain_pairing C a C.prog U V hsub C.nodup hV _ 1 (conj_end V.pauli)
    rw [← hheis, hW] at hpair
    have hconj : (Pauli.toMatrix U.pauli)ᴴ * pmatO (some w) * Pauli.toMatrix U.pauli =
        -pmatO (some w) := by
      change (Pauli.toMatrix (Pauli.Z q : Pauli C.Q))ᴴ * pmat4 w * Pauli.toMatrix (Pauli.Z q) =
        -pmat4 w
      rw [conj_Z_pmat4, hq, bf_true, F2.sign_one, neg_one_smul]
    rw [hconj, one_mul] at hpair
    exact eq_neg_one_of_smul (pmat4_ne_zero w) (chiR_pm a _) hpair

theorem regRec_zero {L Q : Type} [DecidableEq L] (P : List (L × Op Q)) :
    regRec P (0 : L → Bool) = 0 :=
  foldl_qupd_zero_of 0 P fun _ _ => rfl

theorem comp_cph_unit {L Q : Type} [Fintype Q] {U U' : PFrame L Q}
    (hU : ∀ l b, star (U.cph l b) * U.cph l b = 1)
    (hU' : ∀ l b, star (U'.cph l b) * U'.cph l b = 1) :
    ∀ l b, star ((U.comp U').cph l b) * (U.comp U').cph l b = 1 := by
  intro l b
  change star (U.cph l b * U'.cph l (b + U.flip l)) * (U.cph l b * U'.cph l (b + U.flip l)) = 1
  rw [star_mul', mul_mul_mul_comm, hU, hU', one_mul]

/-- **The stabilizer formalism at level `0`** (the base of the induction, proved for every
Clifford circuit): every period of the ideal record distribution of `C` is the record flip of a
spacetime stabilizer of `C`. The record flips of the stabilizers form a group `T`; a period
outside `T` would be detected by a character trivial on `T` (`QCoh.exists_char_of_notMem`),
whose Fourier coefficient then vanishes, and the hard direction
(`QCoh.exists_stab_of_fhat_eq_zero`) gives a stabilizer that this character detects. -/
theorem baseStab (C : STower.Circuit Out) : BaseStab C := by
  intro t ht
  classical
  by_contra hno
  push Not at hno
  have hsub : ∀ x ∈ C.prog, x ∈ C.prog := fun _ h => h
  set T : Set (C.L → Bool) := {r | ∃ V, Stab C ∅ V ∧ regRec C.prog V.flip = r} with hT
  have h0 : (0 : C.L → Bool) ∈ T :=
    ⟨idF, ⟨idF, idF_act _, fun _ _ => by simp [idF],
      achain_empty_of_chain C hsub (chain_idF _ _)⟩, regRec_zero _⟩
  have hadd : ∀ r ∈ T, ∀ r' ∈ T, r + r' ∈ T := by
    rintro _ ⟨V, ⟨U, hU0, hUu, hch⟩, rfl⟩ _ ⟨V', ⟨U', hU0', hUu', hch'⟩, rfl⟩
    have c1 := chain_of_achain C (idealM_mem_frames C ∅) (empty_subset _) hch hsub
    have c2 := chain_of_achain C (idealM_mem_frames C ∅) (empty_subset _) hch' hsub
    refine ⟨V.comp V', ⟨U.comp U', by rw [act_comp, hU0', hU0], comp_cph_unit hUu hUu',
      achain_empty_of_chain C hsub (chain_comp c1 c2)⟩, ?_⟩
    exact regRec_add C.prog V.flip V'.flip
  have ht' : t ∉ T := fun ⟨V, hV, hr⟩ => hno V hV hr
  obtain ⟨a, haT, hat⟩ := exists_char_of_notMem T h0 hadd ht'
  have hfhat : fhat (C.recDist 0) a = 0 := by
    have e : fhat (C.recDist 0) a = -fhat (C.recDist 0) a := by
      calc fhat (C.recDist 0) a = ∑ r, C.recDist 0 (r + t) * chiR a (r + t) :=
            Fintype.sum_equiv (Equiv.addRight t) _ _ fun r => by
              simp only [Equiv.coe_addRight, add_assoc, bvec_add_self, add_zero]
        _ = -fhat (C.recDist 0) a := by
            rw [fhat, ← sum_neg_distrib]
            refine sum_congr rfl fun r _ => ?_
            rw [ht r, chiR_add, hat]
            ring
    linarith
  obtain ⟨V, hV, hV1⟩ := exists_stab_of_fhat_eq_zero C a hfhat
  have h1 := haT _ ⟨V, hV, rfl⟩
  rw [hV1] at h1
  norm_num at h1

/-- **Lemma 15.7 (translation form) from the lifting step alone**: the base of the induction is
`QCoh.baseStab`. -/
theorem gramPeriodic_of_liftStab (C : STower.Circuit Out) (hL : ∀ k, LiftStab (towerS C k))
    (L : ℕ) : GramPeriodic C L :=
  gramPeriodic_of_lift C (baseStab C) hL L

/-- **Theorem 15.5 as a statistical distance, for every Clifford circuit (random outcomes
included), from the lifting step of spacetime stabilizers through the Steane gadgets.** -/
theorem statDist_tower_le_of_liftStab {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype Out] [DecidableEq Out] [Nontrivial H] (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (hL : ∀ k, LiftStab (towerS C k)) (L : ℕ) {q₀ : ℝ}
    (hq₀ : 0 ≤ q₀) (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : QNoise (towerS C L) H q₀) (hN : N.IsIsometric) (hB : N.BathIndep) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card C.L - 1)) :=
  statDist_tower_le_of_periodic C hC L (gramPeriodic_of_liftStab C hL L) hq₀ hsmall hth N hN hB
    h₀ hn₀

/-- **Theorem 15.5 as a statistical distance, the threshold, for every Clifford circuit, from the
lifting step.** -/
theorem exists_level_statDist_le_of_liftStab {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype Out] [DecidableEq Out] [Nontrivial H]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (hL : ∀ k, LiftStab (towerS C k)) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → N.BathIndep →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ ε :=
  exists_level_statDist_le_of_periodic (L₁ := 0) C hC
    (fun L _ => gramPeriodic_of_liftStab C hL L) hq₀ hlt hε

/-- The Steane simulation of the empty program is empty. -/
theorem sft_fixC_prog_eq_nil {D : STower.Circuit Out} (hD : D.prog = []) :
    (sft D.fixC).prog = [] := by
  have hfix : D.fixC.prog = [] := by
    rw [STower.Circuit.fixC_prog, hD]
    rfl
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  change x ∈ List.flatMap _ _ at hx
  obtain ⟨y, hy, _⟩ := List.mem_flatMap.mp hx
  rw [hfix] at hy
  exact List.not_mem_nil hy

/-- **The lifting step is satisfiable**: it holds (trivially) for a circuit without locations. -/
theorem liftStab_of_prog_eq_nil {D : STower.Circuit Out} (hD : D.prog = []) : LiftStab D := by
  intro Ψ V _ Φ Φ' _
  have hD' := sft_fixC_prog_eq_nil hD
  refine ⟨idF, ⟨idF, idF_act _, fun _ _ => by simp [idF], ?_⟩, fun r => ?_⟩
  · rw [hD']
    rfl
  · have h1 : regRec (sft D.fixC).prog (idF : PFrame (sft D.fixC).L (sft D.fixC).Q).flip = 0 :=
      regRec_zero _
    have h2 : regRec D.prog V.flip = 0 := by
      rw [hD]
      rfl
    simp only [h1, h2, add_zero]
    rfl

theorem towerS_prog_eq_nil {C : STower.Circuit Out} (hC : C.prog = []) :
    ∀ k, (towerS C k).prog = []
  | 0 => hC
  | k + 1 => sft_fixC_prog_eq_nil (towerS_prog_eq_nil hC k)

/-- The hypotheses of `QCoh.statDist_tower_le_of_liftStab` are satisfiable. -/
theorem liftStab_towerS_of_prog_eq_nil {C : STower.Circuit Out} (hC : C.prog = []) (k : ℕ) :
    LiftStab (towerS C k) :=
  liftStab_of_prog_eq_nil (towerS_prog_eq_nil hC k)

end Base

end QCoh
