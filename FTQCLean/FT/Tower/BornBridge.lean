/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhasePoint

/-!
# The two-bit model of CSS circuits is the Born rule

The semantics of the CSS circuits of `FTQCLean.FT.Tower.PauliCircuit` is a two-bit sampling
model, taken there as a definition. This file proves that it is quantum mechanics: for every
circuit and every Pauli fault pattern, the outcome distribution of the sampling model is the
Born-rule outcome distribution of the corresponding quantum circuit, acting on the register
`Q → F2` with the library's matrices.

## The quantum circuit

A location with basis `β`, fault `f` and outcome bit `m` acts by the Kraus operator
(`CSSTower.kraus`) `P_f K_β(m)`, where `P_f = X^a Z^b` is its Pauli fault (`Pauli.toMatrix`) and

* preparation of `|0⟩` on `q`: `K(m) = X_q^m Π^Z_q(m)` (measure `Z_q`, then flip to `0`),
  preparation of `|+⟩`: `K(m) = Z_q^m Π^X_q(m)`; the outcome `m` is not recorded;
* `CNOT`: `K(0) = CNOT` (`Clifford.cnot`), `K(1) = 0`; wait: `K(0) = 1`, `K(1) = 0`;
* `Z` (`X`) measurement: `K(m) = Π^Z_q(m)` (`Π^X_q(m)`), the projections `Pauli.measProj` of
  Gottesman's eq. (6.61); the recorded bit is `m` plus the record flip of the fault.

A branch is an outcome bit `m l` for every location; its Kraus operator is the product along the
program (`CSSTower.kprod`), its probability on `|0…0⟩` is `‖K_m |0…0⟩‖²`
(`CSSTower.Circuit.branchProb`), and the Born-rule outcome distribution
(`CSSTower.Circuit.bornLaw`) is the law of the readout of the recorded bits of the branch. The
Kraus operators of every location form an instrument (`CSSTower.sum_kraus_conjTranspose_mul`:
`∑_m K(m)ᴴ K(m) = 1`), and `bornLaw` is a probability distribution
(`CSSTower.Circuit.isProbDist_bornLaw`).

## The theorem

The sampling model starts every qubit at the phase-space point `(x, z) = (0, 0)`, which is the
phase-point operator `A(0, 0)` (`FTQCLean.FT.Tower.PhasePoint`), not the state `|0⟩`; the state
`|0…0⟩` is the average of `A(0, z₀)` over the initial `Z` frames `z₀`. The exact statement is
therefore:

* `CSSTower.Circuit.bornLaw_eq_avg`: **the Born-rule outcome distribution of the quantum circuit
  with Pauli faults `F`, on `|0…0⟩`, is the average over the initial `Z` frames `z₀` of the
  outcome distributions of the sampling model started at `(0, z₀)`**. It is proved by tracking,
  location by location, the identity of operators
  `2^k ∑_m g(rec m) K_m ρ₀ K_mᴴ = ∑_ω g(rec ω) A(x(ω), z(ω))` (`CSSTower.inv_prog`), every
  location acting on phase-point operators as the two-bit model acts on points.
* `CSSTower.Circuit.bornLaw_eq_lawOf`: when every `CNOT` and every measurement acts on qubits
  prepared before (`CSSTower.PrepFirst`), the initial frame is erased before it is seen, and the
  sampling semantics `lawOf (C.outcome F)` is exactly the Born rule. In particular the ideal
  outcome distribution of such a circuit (`CSSTower.Circuit.bornLaw_zero`) is the Born rule of
  the ideal quantum circuit.

## Main statements

* `CSSTower.li`: the local identity — a location, summed over its outcome, acts on phase-point
  operators as the two-bit model acts on points, averaged over the fresh bit.
* `CSSTower.inv_prog`: the operator identity along a program.
* `CSSTower.sum_kraus_conjTranspose_mul`: the Kraus operators of a location form an instrument.
* `CSSTower.Circuit.bornLaw_eq_avg`, `CSSTower.Circuit.isProbDist_bornLaw`.
* `CSSTower.run_r_eq_zero_of_prepFirst`, `CSSTower.Circuit.bornLaw_eq_lawOf`,
  `CSSTower.Circuit.bornLaw_zero`.

## Restrictions

* The circuit class of `FTQCLean.FT.Tower.PauliCircuit` (CSS: no Hadamard, no phase gate), with
  Pauli faults fixed in advance (not depending on the outcomes).
* The initial state is `|0…0⟩`; the identification with the sampling semantics needs
  `CSSTower.PrepFirst` (a qubit measured or acted on by a `CNOT` before its first preparation
  would be seen by the sampling model in the non-physical state `A(0, 0)`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3 (the Born rule, Kraus operators), 6.2 (eq. (6.61)), 10.1 (the model
of locations), 12.3 (CSS circuits).
-/

open Matrix Finset

namespace CSSTower

/-! ### Matrix helpers -/

section Helpers

variable {n : Type} [Fintype n]

theorem conj_mul (M N A : Matrix n n ℂ) : M * N * A * (M * N)ᴴ = M * (N * A * Nᴴ) * Mᴴ := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem conj_smul_add (M A B : Matrix n n ℂ) (c : ℂ) :
    M * (c • (A + B)) * Mᴴ = c • (M * A * Mᴴ + M * B * Mᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

theorem conj_zero (M : Matrix n n ℂ) : M * 0 * Mᴴ = 0 := by
  rw [Matrix.mul_zero, Matrix.zero_mul]

theorem conj_smul (M A : Matrix n n ℂ) (c : ℂ) : M * (c • A) * Mᴴ = c • (M * A * Mᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem conj_sum_smul {ι : Type} (s : Finset ι) (M : Matrix n n ℂ) (c : ι → ℂ)
    (A : ι → Matrix n n ℂ) : M * (∑ i ∈ s, c i • A i) * Mᴴ = ∑ i ∈ s, c i • (M * A i * Mᴴ) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

end Helpers

/-! ### The Kraus operators of a location -/

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The `X` part of the Pauli fault of a location: the `X` flips of its qubits. -/
def faultX : Op Q → Fault → Q → Bool
  | .prep q, f => Pi.single q f.1.1.1
  | .cnot a c _, f => Pi.single a f.1.1.1 + Pi.single c f.1.1.2
  | .meas q, f => Pi.single q f.1.1.1
  | .wait q, f => Pi.single q f.1.1.1

/-- The `Z` part of the Pauli fault of a location: the `Z` flips of its qubits. -/
def faultZ : Op Q → Fault → Q → Bool
  | .prep q, f => Pi.single q f.2.1.1
  | .cnot a c _, f => Pi.single a f.2.1.1 + Pi.single c f.2.1.2
  | .meas q, f => Pi.single q f.2.1.1
  | .wait q, f => Pi.single q f.2.1.1

/-- **The ideal Kraus operator of a location** with basis `β` and outcome bit `m`: a preparation
measures (`Z` for `|0⟩`, `X` for `|+⟩`) and flips the outcome back, a `CNOT` and a wait are
unitary (the outcome `1` has the operator `0`), a measurement projects. -/
noncomputable def baseKraus (β : Bool) : Op Q → Bool → Matrix (Q → F2) (Q → F2) ℂ
  | .prep q, m =>
    if β then pmat 0 (toF (Pi.single q m)) * Pauli.measProj (Pauli.X q) (bf m)
    else pmat (toF (Pi.single q m)) 0 * Pauli.measProj (Pauli.Z q) (bf m)
  | .cnot a c _, m => if m then 0 else if β then Clifford.cnot c a else Clifford.cnot a c
  | .meas q, m =>
    if β then Pauli.measProj (Pauli.X q) (bf m) else Pauli.measProj (Pauli.Z q) (bf m)
  | .wait _, m => if m then 0 else 1

/-- **The Kraus operator of a location** with basis `β`, Pauli fault `f` and outcome bit `m`:
the ideal operator followed by the Pauli operator of the fault. -/
noncomputable def kraus (β : Bool) (op : Op Q) (f : Fault) (m : Bool) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  pmat (toF (faultX op f)) (toF (faultZ op f)) * baseKraus β op m

/-- The flip of the recorded bit of a measurement with basis `β`. -/
def flipOf (β : Bool) (f : Fault) : Bool :=
  if β then f.2.2 else f.1.2

theorem measProjZ_conj_ppoB (q : Q) (b : Bool) (x z : Q → Bool) :
    Pauli.measProj (Pauli.Z q) (bf b) * ppoB x z * Pauli.measProj (Pauli.Z q) (bf b) =
      if x q = b then (1 / 2 : ℂ) • (ppoB x z + ppoB x (z + Pi.single q true)) else 0 := by
  unfold ppoB
  rw [measProjZ_conj_ppo, toF_add, toF_single, bf_true, toF_apply]
  simp only [bf_injective.eq_iff]

theorem measProjX_conj_ppoB (q : Q) (b : Bool) (x z : Q → Bool) :
    Pauli.measProj (Pauli.X q) (bf b) * ppoB x z * Pauli.measProj (Pauli.X q) (bf b) =
      if z q = b then (1 / 2 : ℂ) • (ppoB x z + ppoB (x + Pi.single q true) z) else 0 := by
  unfold ppoB
  rw [measProjX_conj_ppo, toF_add, toF_single, bf_true, toF_apply]
  simp only [bf_injective.eq_iff]

theorem pmatX_conj_ppoB (a x z : Q → Bool) :
    pmat (toF a) 0 * ppoB x z * (pmat (toF a) 0)ᴴ = ppoB (x + a) z := by
  have h := pmat_conj_ppoB a 0 x z
  rwa [toF_zero, add_zero] at h

theorem pmatZ_conj_ppoB (b x z : Q → Bool) :
    pmat 0 (toF b) * ppoB x z * (pmat 0 (toF b))ᴴ = ppoB x (z + b) := by
  have h := pmat_conj_ppoB 0 b x z
  rwa [toF_zero, add_zero] at h

theorem pmat_conjTranspose_mul_self (a b : Q → F2) : (pmat a b)ᴴ * pmat a b = 1 := by
  have h := Pauli.toMatrix_mem_unitaryGroup (⟨a, b, 0⟩ : Pauli Q)
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
  exact h

theorem proj_pair_sum {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : Mᴴ = M) (hMM : M * M = 1) :
    ∑ m : Bool, ((1 / 2 : ℂ) • (1 + sg (bf m) • M))ᴴ * ((1 / 2 : ℂ) • (1 + sg (bf m) • M)) = 1 := by
  rw [Fintype.sum_bool]
  simp only [bf_true, bf_false, sg_one, sg_zero, conjTranspose_smul, conjTranspose_add,
    conjTranspose_one, hM, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hMM, smul_add, smul_smul]
  norm_num
  module

theorem pmatX_mul_self (q : Q) : pmat (Pi.single q 1) 0 * pmat (Pi.single q 1) 0 = 1 := by
  rw [← pmat_conjTranspose_mul_self (Pi.single q 1) 0, pmat_single_conjTranspose]

theorem pmatZ_mul_self (q : Q) : pmat 0 (Pi.single q 1) * pmat 0 (Pi.single q 1) = 1 := by
  rw [← pmat_conjTranspose_mul_self 0 (Pi.single q 1), pmat_single_conjTranspose']

theorem sum_measProjX (q : Q) :
    ∑ m : Bool, (Pauli.measProj (Pauli.X q) (bf m))ᴴ * Pauli.measProj (Pauli.X q) (bf m) = 1 := by
  simp only [measProj_X]
  exact proj_pair_sum (pmat_single_conjTranspose q) (pmatX_mul_self q)

theorem sum_measProjZ (q : Q) :
    ∑ m : Bool, (Pauli.measProj (Pauli.Z q) (bf m))ᴴ * Pauli.measProj (Pauli.Z q) (bf m) = 1 := by
  simp only [measProj_Z]
  exact proj_pair_sum (pmat_single_conjTranspose' q) (pmatZ_mul_self q)

/-- **The Kraus operators of a location form an instrument**: `∑_m K(m)ᴴ K(m) = 1`, so that the
quantum circuit is a trace-preserving sequence of instruments. -/
theorem sum_kraus_conjTranspose_mul (β : Bool) (op : Op Q) (f : Fault) :
    ∑ m, (kraus β op f m)ᴴ * kraus β op f m = 1 := by
  have hP : ∀ m, (kraus β op f m)ᴴ * kraus β op f m = (baseKraus β op m)ᴴ * baseKraus β op m := by
    intro m
    rw [kraus, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pmat _ _)ᴴ,
      pmat_conjTranspose_mul_self, Matrix.one_mul]
  simp only [hP]
  cases op with
  | prep q =>
    have hc : ∀ (M N : Matrix (Q → F2) (Q → F2) ℂ), Mᴴ * M = 1 → (M * N)ᴴ * (M * N) = Nᴴ * N := by
      intro M N hM
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul]
    cases β
    · simp only [baseKraus, Bool.false_eq_true, ↓reduceIte,
        hc _ _ (pmat_conjTranspose_mul_self _ _)]
      exact sum_measProjZ q
    · simp only [baseKraus, ↓reduceIte, hc _ _ (pmat_conjTranspose_mul_self _ _)]
      exact sum_measProjX q
  | cnot a c h =>
    rw [Fintype.sum_bool]
    cases β
    · simp only [baseKraus, ↓reduceIte, Bool.false_eq_true, conjTranspose_zero, Matrix.zero_mul,
        zero_add]
      have h' := Clifford.cnot_mem_unitaryGroup h
      rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h'
    · simp only [baseKraus, ↓reduceIte, Bool.false_eq_true, conjTranspose_zero, Matrix.zero_mul,
        zero_add]
      have h' := Clifford.cnot_mem_unitaryGroup (Ne.symm h)
      rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h'
  | meas q =>
    cases β
    · exact sum_measProjZ q
    · exact sum_measProjX q
  | wait q =>
    simp [baseKraus]

end Kraus

/-! ### The local identities: a location acts on phase-point operators as on points -/

section Local

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

/-- The phase-point operator of the pair of pictures `(X picture, Z picture)`. -/
noncomputable abbrev ppS (s : PSt Q L × PSt Q L) : Matrix (Q → F2) (Q → F2) ℂ :=
  ppoB s.1.v s.2.v

/-- One location acting on the pair of pictures, with the fresh bit `w`: the X picture with the
basis `β` and the X part of the fault, the Z picture with the opposite basis and the Z part. -/
def pstep (β : Bool) (l : L) (op : Op Q) (f : Fault) (w : Bool) (s : PSt Q L × PSt Q L) :
    PSt Q L × PSt Q L :=
  (step β l op f.1 w s.1, step (!β) l op f.2 w s.2)

/-- The value seen by a measurement in the two-bit model (before the record flip). -/
def pbit (β : Bool) : Op Q → PSt Q L × PSt Q L → Bool
  | .meas q, s => if β then s.2.v q else s.1.v q
  | _, _ => false

/-- The update of a record by a location: a measurement writes its cell. -/
def qupd (l : L) : Op Q → Bool → (L → Bool) → L → Bool
  | .meas _, c, r => Function.update r l c
  | _, _, r => r

omit [Fintype Q] [DecidableEq Q] in
/-- A location changes no other cell of the record. -/
theorem qupd_of_ne {l j : L} (hj : j ≠ l) (op : Op Q) (c : Bool) (r : L → Bool) :
    qupd l op c r j = r j := by
  cases op <;> simp [qupd, Function.update_of_ne hj]

omit [Fintype Q] [DecidableEq Q] in
theorem bvec_upd (x : Q → Bool) (q : Q) (c : Bool) [DecidableEq Q] :
    Function.update x q c = x + Pi.single q (x q + c) := by
  funext i
  by_cases h : i = q
  · subst h; simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same]; grind
  · simp [h]

theorem bool_add_add_self (a b : Bool) : a + (a + b) = b := by
  cases a <;> cases b <;> rfl

theorem bool_false_add (b : Bool) : false + b = b := by
  cases b <;> rfl

theorem bool_add_false (b : Bool) : b + false = b := by
  cases b <;> rfl

theorem bool_add_self (b : Bool) : b + b = false := by
  cases b <;> rfl

theorem bool_add_add_self' (a b c : Bool) : a + (a + b + c) = b + c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bool_true_add_true_add (b : Bool) : true + (true + b) = b := by
  cases b <;> rfl

omit [Fintype Q] in
theorem add_single_single (x : Q → Bool) (q : Q) (a b : Bool) :
    x + Pi.single q a + Pi.single q b = x + Pi.single q (a + b) := by
  rw [add_assoc, ← Pi.single_add]

theorem li_wait (β : Bool) (l : L) (q : Q) (f : Fault) (s : PSt Q L × PSt Q L) :
    (2 : ℂ) • ∑ b, kraus β (.wait q) f b * ppS s * (kraus β (.wait q) f b)ᴴ =
      ∑ w, ppS (pstep β l (.wait q) f w s) := by
  have hv : ∀ w, ppS (pstep β l (.wait q) f w s) =
      ppoB (s.1.v + Pi.single q f.1.1.1) (s.2.v + Pi.single q f.2.1.1) := by
    intro w
    cases β <;> simp [pstep, step, bvec_upd, bool_add_add_self]
  simp only [hv, Fintype.sum_bool, kraus, baseKraus, ↓reduceIte, Bool.false_eq_true,
    Matrix.mul_zero, Matrix.zero_mul, conjTranspose_zero, Matrix.mul_one, faultX, faultZ,
    pmat_conj_ppoB, zero_add, two_smul]

theorem li_cnot (β : Bool) (l : L) {a c : Q} (h : a ≠ c) (f : Fault) (s : PSt Q L × PSt Q L) :
    (2 : ℂ) • ∑ b, kraus β (.cnot a c h) f b * ppS s * (kraus β (.cnot a c h) f b)ᴴ =
      ∑ w, ppS (pstep β l (.cnot a c h) f w s) := by
  have hv : ∀ w, ppS (pstep β l (.cnot a c h) f w s) =
      if β then
        ppoB (Function.update s.1.v a (s.1.v a + s.1.v c) +
            (Pi.single a f.1.1.1 + Pi.single c f.1.1.2))
          (Function.update s.2.v c (s.2.v c + s.2.v a) +
            (Pi.single a f.2.1.1 + Pi.single c f.2.1.2))
      else
        ppoB (Function.update s.1.v c (s.1.v c + s.1.v a) +
            (Pi.single a f.1.1.1 + Pi.single c f.1.1.2))
          (Function.update s.2.v a (s.2.v a + s.2.v c) +
            (Pi.single a f.2.1.1 + Pi.single c f.2.1.2)) := by
    intro w
    cases β <;> simp only [ppS, pstep, step, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true] <;> congr 1 <;> funext i <;>
      simp only [Function.update_apply, Pi.add_apply, Pi.single_apply] <;>
      split_ifs <;> simp_all
  simp only [hv, Fintype.sum_bool, kraus, baseKraus, ↓reduceIte, Bool.false_eq_true,
    Matrix.mul_zero, Matrix.zero_mul, conjTranspose_zero, zero_add, two_smul, faultX, faultZ]
  cases β
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [conj_mul, cnot_conj_ppoB h, pmat_conj_ppoB]
  · simp only [↓reduceIte]
    rw [conj_mul, cnot_conj_ppoB (Ne.symm h), pmat_conj_ppoB]

theorem li_meas (β : Bool) (l : L) (q : Q) (f : Fault) (s : PSt Q L × PSt Q L) (b : Bool) :
    kraus β (.meas q) f b * ppS s * (kraus β (.meas q) f b)ᴴ =
      if b = pbit β (.meas q) s then (1 / 2 : ℂ) • ∑ w, ppS (pstep β l (.meas q) f w s) else 0 := by
  cases β
  · have hw : ∀ w, ppS (pstep false l (.meas q) f w s) =
        ppoB (s.1.v + Pi.single q f.1.1.1) (s.2.v + Pi.single q (w + f.2.1.1)) := by
      intro w
      simp [pstep, step, bvec_upd, bool_add_add_self, bool_add_add_self']
    simp only [kraus, baseKraus, Bool.false_eq_true, ↓reduceIte, pbit, faultX, faultZ]
    rw [conj_mul, measProj_Z_conjTranspose, measProjZ_conj_ppoB]
    by_cases hb : s.1.v q = b
    · rw [ite_eq_left hb, ite_eq_left hb.symm, conj_smul_add, pmat_conj_ppoB, pmat_conj_ppoB,
        Fintype.sum_bool, hw, hw, add_comm (ppoB _ _), add_single_single, bool_false_add]
    · rw [ite_eq_right hb, ite_eq_right (Ne.symm hb), conj_zero]
  · have hw : ∀ w, ppS (pstep true l (.meas q) f w s) =
        ppoB (s.1.v + Pi.single q (w + f.1.1.1)) (s.2.v + Pi.single q f.2.1.1) := by
      intro w
      simp [pstep, step, bvec_upd, bool_add_add_self, bool_add_add_self']
    simp only [kraus, baseKraus, ↓reduceIte, pbit, faultX, faultZ]
    rw [conj_mul, measProj_X_conjTranspose, measProjX_conj_ppoB]
    by_cases hb : s.2.v q = b
    · rw [ite_eq_left hb, ite_eq_left hb.symm, conj_smul_add, pmat_conj_ppoB, pmat_conj_ppoB,
        Fintype.sum_bool, hw, hw, add_comm (ppoB _ _), add_single_single, bool_false_add]
    · rw [ite_eq_right hb, ite_eq_right (Ne.symm hb), conj_zero]

theorem li_prep (β : Bool) (l : L) (q : Q) (f : Fault) (s : PSt Q L × PSt Q L) :
    (2 : ℂ) • ∑ b, kraus β (.prep q) f b * ppS s * (kraus β (.prep q) f b)ᴴ =
      ∑ w, ppS (pstep β l (.prep q) f w s) := by
  cases β
  · have hw : ∀ w, ppS (pstep false l (.prep q) f w s) =
        ppoB (s.1.v + Pi.single q (s.1.v q + f.1.1.1))
          (s.2.v + Pi.single q (s.2.v q + (w + f.2.1.1))) := by
      intro w
      simp [pstep, step, bvec_upd, bool_zero_eq, bool_false_add]
    rw [Finset.sum_eq_single (s.1.v q)]
    · simp only [kraus, baseKraus, Bool.false_eq_true, ↓reduceIte, faultX, faultZ]
      rw [conj_mul, conj_mul, measProj_Z_conjTranspose, measProjZ_conj_ppoB,
        ite_eq_left rfl, conj_smul_add, pmatX_conj_ppoB, pmatX_conj_ppoB, conj_smul_add,
        pmat_conj_ppoB, pmat_conj_ppoB, smul_smul, Fintype.sum_bool, hw, hw,
        add_single_single, add_single_single, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
      cases s.2.v q
      · simp only [bool_false_add]
        exact add_comm _ _
      · simp only [bool_false_add, bool_true_add_true_add]
    · intro b _ hb
      simp only [kraus, baseKraus, Bool.false_eq_true, ↓reduceIte, faultX, faultZ]
      rw [conj_mul, conj_mul, measProj_Z_conjTranspose, measProjZ_conj_ppoB,
        ite_eq_right (Ne.symm hb), conj_zero, conj_zero]
    · simp
  · have hw : ∀ w, ppS (pstep true l (.prep q) f w s) =
        ppoB (s.1.v + Pi.single q (s.1.v q + (w + f.1.1.1)))
          (s.2.v + Pi.single q (s.2.v q + f.2.1.1)) := by
      intro w
      simp [pstep, step, bvec_upd, bool_zero_eq, bool_false_add]
    rw [Finset.sum_eq_single (s.2.v q)]
    · simp only [kraus, baseKraus, ↓reduceIte, faultX, faultZ]
      rw [conj_mul, conj_mul, measProj_X_conjTranspose, measProjX_conj_ppoB,
        ite_eq_left rfl, conj_smul_add, pmatZ_conj_ppoB, pmatZ_conj_ppoB, conj_smul_add,
        pmat_conj_ppoB, pmat_conj_ppoB, smul_smul, Fintype.sum_bool, hw, hw,
        add_single_single, add_single_single, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
      cases s.1.v q
      · simp only [bool_false_add]
        exact add_comm _ _
      · simp only [bool_false_add, bool_true_add_true_add]
    · intro b _ hb
      simp only [kraus, baseKraus, ↓reduceIte, faultX, faultZ]
      rw [conj_mul, conj_mul, measProj_X_conjTranspose, measProjX_conj_ppoB,
        ite_eq_right (Ne.symm hb), conj_zero, conj_zero]
    · simp

/-- **The local identity**: for every weight `g` of the records, a location acts on the
phase-point operator of a pair of pictures, summed over its outcome with the weight of the
recorded bit, as the two-bit model acts on the pair, averaged over the fresh bit. -/
theorem li (β : Bool) (l : L) (op : Op Q) (f : Fault) (g : (L → Bool) → ℂ) (R : L → Bool)
    (s : PSt Q L × PSt Q L) :
    (2 : ℂ) • ∑ b, g (qupd l op (b + flipOf β f) R) • (kraus β op f b * ppS s * (kraus β op f b)ᴴ) =
      ∑ w, g (qupd l op (pbit β op s + flipOf β f) R) • ppS (pstep β l op f w s) := by
  cases op with
  | meas q =>
    simp_rw [li_meas β l q f s]
    rw [Finset.sum_eq_single (pbit β (.meas q) s), ite_eq_left rfl, ← Finset.smul_sum, smul_smul,
      smul_comm, smul_smul]
    · congr 1
      ring
    · intro b _ hb
      rw [ite_eq_right hb, smul_zero]
    · simp
  | prep q =>
    simp only [qupd]
    rw [← Finset.smul_sum, ← Finset.smul_sum, smul_comm, li_prep]
  | cnot a c h =>
    simp only [qupd]
    rw [← Finset.smul_sum, ← Finset.smul_sum, smul_comm, li_cnot]
  | wait q =>
    simp only [qupd]
    rw [← Finset.smul_sum, ← Finset.smul_sum, smul_comm, li_wait]

end Local

/-! ### The run of a program in both pictures, and its Kraus operators -/

section Global

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (β : L → Bool) (F : L → Fault)

omit [DecidableEq Q] [DecidableEq L] in
theorem ne_of_not_mem_fst {P : List (L × Op Q)} {l : L} (hl : l ∉ P.map Prod.fst)
    {x : L × Op Q} (hx : x ∈ P) : x.1 ≠ l :=
  fun he => hl (by rw [← he]; exact List.mem_map_of_mem hx)

/-- The run of a program in the pair of pictures, with the tape `ω`, from the point `(0, z₀)`. -/
def prun (P : List (L × Op Q)) (ω : L → Bool) (z₀ : Q → Bool) : PSt Q L × PSt Q L :=
  (run β P (fun l => (F l).1) ω 0, run (fun l => !β l) P (fun l => (F l).2) ω ⟨z₀, 0⟩)

/-- The record of the run: the `Z` measurements from the X picture, the `X` measurements from
the Z picture. -/
def prec (P : List (L × Op Q)) (ω : L → Bool) (z₀ : Q → Bool) (l : L) : Bool :=
  if β l then (prun β F P ω z₀).2.r l else (prun β F P ω z₀).1.r l

/-- The record of a branch `m`: the outcome of every measurement plus its record flip. -/
def qrec (P : List (L × Op Q)) (m : L → Bool) : L → Bool :=
  P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) (F x.1)) r) 0

theorem prun_snoc (P : List (L × Op Q)) (x : L × Op Q) (ω : L → Bool) (z₀ : Q → Bool) :
    prun β F (P ++ [x]) ω z₀ = pstep (β x.1) x.1 x.2 (F x.1) (ω x.1) (prun β F P ω z₀) := by
  simp [prun, pstep, run_append]

theorem step_r (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L) :
    (step b l op f w s).r = match op with
      | .meas q => if b then s.r else Function.update s.r l (s.v q + f.2)
      | _ => s.r := by
  cases op <;> cases b <;> rfl

theorem prec_snoc (P : List (L × Op Q)) (x : L × Op Q) (ω : L → Bool) (z₀ : Q → Bool) :
    prec β F (P ++ [x]) ω z₀ = qupd x.1 x.2
      (pbit (β x.1) x.2 (prun β F P ω z₀) + flipOf (β x.1) (F x.1)) (prec β F P ω z₀) := by
  obtain ⟨l, op⟩ := x
  funext l'
  unfold prec
  cases op with
  | meas q =>
    simp only [prun_snoc, pstep, step_r, qupd, pbit, flipOf]
    by_cases hl : l' = l
    · subst hl
      cases β l' <;> simp
    · cases β l <;> simp [Function.update_of_ne hl]
  | _ => simp only [prun_snoc, pstep, step_r, qupd]

omit [DecidableEq Q] in
theorem qrec_snoc (P : List (L × Op Q)) (x : L × Op Q) (m : L → Bool) :
    qrec β F (P ++ [x]) m = qupd x.1 x.2 (m x.1 + flipOf (β x.1) (F x.1)) (qrec β F P m) := by
  simp [qrec, List.foldl_append]

omit [DecidableEq Q] [DecidableEq L] in
theorem foldl_congr_mem {α γ : Type} {f f' : γ → α → γ} {P : List α}
    (h : ∀ x ∈ P, ∀ a, f a x = f' a x) (a : γ) : P.foldl f a = P.foldl f' a := by
  induction P generalizing a with
  | nil => rfl
  | cons x P ih =>
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self a]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem prun_update {P : List (L × Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (ω : L → Bool)
    (c : Bool) (z₀ : Q → Bool) : prun β F P (Function.update ω l c) z₀ = prun β F P ω z₀ := by
  have h : ∀ x ∈ P, Function.update ω l c x.1 = ω x.1 := fun x hx =>
    Function.update_of_ne (ne_of_not_mem_fst hl hx) _ _
  simp only [prun]
  rw [run_congr (fun x hx => ⟨rfl, rfl, h x hx⟩), run_congr (fun x hx => ⟨rfl, rfl, h x hx⟩)]

theorem prec_update {P : List (L × Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (ω : L → Bool)
    (c : Bool) (z₀ : Q → Bool) : prec β F P (Function.update ω l c) z₀ = prec β F P ω z₀ := by
  unfold prec
  rw [prun_update β F hl]

omit [DecidableEq Q] in
theorem qrec_update {P : List (L × Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (m : L → Bool)
    (c : Bool) : qrec β F P (Function.update m l c) = qrec β F P m :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 0

variable [Fintype Q]

/-- **The Kraus operator of a branch** `m` of a program: the product of the Kraus operators of
its locations, the first on the right. -/
noncomputable def kprod (P : List (L × Op Q)) (m : L → Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  P.foldl (fun M x => kraus (β x.1) x.2 (F x.1) (m x.1) * M) 1

omit [DecidableEq L] in
theorem kprod_snoc (P : List (L × Op Q)) (x : L × Op Q) (m : L → Bool) :
    kprod β F (P ++ [x]) m = kraus (β x.1) x.2 (F x.1) (m x.1) * kprod β F P m := by
  simp [kprod, List.foldl_append]

omit [DecidableEq L] in
/-- The Kraus operator of a branch depends only on the bases of the locations of the program. -/
theorem kprod_congr_basis {β β' : L → Bool} (F : L → Fault) {P : List (L × Op Q)}
    (h : ∀ x ∈ P, β x.1 = β' x.1) (m : L → Bool) :
    kprod β F P m = kprod β' F P m :=
  foldl_congr_mem (fun x hx M => by rw [h x hx]) 1

theorem kprod_update {P : List (L × Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (m : L → Bool)
    (c : Bool) : kprod β F P (Function.update m l c) = kprod β F P m :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 1

variable [Fintype L]

/-- **Averaging out a fresh bit**: if `G ω b` does not depend on the bit `ω l`, the sum of
`G ω (ω l)` is half the sum over both values of `b`. -/
theorem sum_flip {M : Type*} [AddCommMonoid M] [Module ℂ M] (l : L) (G : (L → Bool) → Bool → M)
    (hG : ∀ ω c b, G (Function.update ω l c) b = G ω b) :
    (2 : ℂ) • ∑ ω, G ω (ω l) = ∑ ω, ∑ b, G ω b := by
  let τ : (L → Bool) ≃ (L → Bool) :=
    { toFun := fun ω => Function.update ω l (!ω l)
      invFun := fun ω => Function.update ω l (!ω l)
      left_inv := fun ω => by simp
      right_inv := fun ω => by simp }
  have hτ : ∑ ω, G ω (!ω l) = ∑ ω, G ω (ω l) := by
    rw [← Equiv.sum_comp τ (fun ω => G ω (ω l))]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [τ, Equiv.coe_fn_mk, Function.update_self, hG]
  have hsplit : ∀ ω, ∑ b, G ω b = G ω (ω l) + G ω (!ω l) := by
    intro ω
    rw [Fintype.sum_bool]
    cases ω l <;> simp [add_comm]
  rw [Finset.sum_congr rfl fun ω _ => hsplit ω, Finset.sum_add_distrib, hτ, two_smul]

/-- **The invariant of the run** (the heart of the identification of the two-bit model with the
Born rule). For every program `P` with distinct labels and every weight `g` of the records,
`2^|P| ∑_m g(rec m) K_m A(0, z₀) K_mᴴ = ∑_ω g(rec ω) A(x(ω), z(ω))`: the Kraus evolution of the
phase-point operator of the initial point, summed over the branches, is the mixture of the
phase-point operators of the points of the two-bit run, over the tapes. -/
theorem inv_prog (z₀ : Q → Bool) (P : List (L × Op Q)) (hP : (P.map Prod.fst).Nodup)
    (g : (L → Bool) → ℂ) :
    (2 : ℂ) ^ P.length • ∑ m, g (qrec β F P m) •
        (kprod β F P m * ppoB 0 z₀ * (kprod β F P m)ᴴ) =
      ∑ ω, g (prec β F P ω z₀) • ppS (prun β F P ω z₀) := by
  induction P using List.reverseRecOn generalizing g with
  | nil =>
    have hr : ∀ ω, prec β F ([] : List (L × Op Q)) ω z₀ = 0 := fun ω => by
      funext l
      simp only [prec, prun, run_nil]
      split_ifs <;> rfl
    simp only [List.length_nil, pow_zero, one_smul, qrec, List.foldl_nil, kprod, Matrix.one_mul,
      conjTranspose_one, Matrix.mul_one, hr, prun, run_nil]
    rfl
  | append_singleton P x ih =>
    obtain ⟨l, op⟩ := x
    rw [List.map_append, List.nodup_append] at hP
    have hl : l ∉ P.map Prod.fst := fun h => hP.2.2 l h l List.mem_cons_self rfl
    have ih := ih hP.1
    refine (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)) ?_
    simp only
    -- the quantum side
    have hq : (2 : ℂ) • ((2 : ℂ) ^ (P ++ [(l, op)]).length • ∑ m,
        g (qrec β F (P ++ [(l, op)]) m) •
          (kprod β F (P ++ [(l, op)]) m * ppoB 0 z₀ * (kprod β F (P ++ [(l, op)]) m)ᴴ)) =
        ∑ ω, (2 : ℂ) • ∑ b, g (qupd l op (b + flipOf (β l) (F l)) (prec β F P ω z₀)) •
          (kraus (β l) op (F l) b * ppS (prun β F P ω z₀) * (kraus (β l) op (F l) b)ᴴ) := by
      simp only [List.length_append, List.length_singleton, pow_succ, qrec_snoc, kprod_snoc,
        conj_mul]
      rw [mul_smul, sum_flip l (fun m b =>
          g (qupd l op (b + flipOf (β l) (F l)) (qrec β F P m)) •
            (kraus (β l) op (F l) b * (kprod β F P m * ppoB 0 z₀ * (kprod β F P m)ᴴ) *
              (kraus (β l) op (F l) b)ᴴ))
          (fun m c b => by simp only [qrec_update β F hl, kprod_update β F hl]),
        Finset.sum_comm, Finset.smul_sum]
      have hb : ∀ b, (2 : ℂ) ^ P.length • ∑ m,
          g (qupd l op (b + flipOf (β l) (F l)) (qrec β F P m)) •
            (kraus (β l) op (F l) b * (kprod β F P m * ppoB 0 z₀ * (kprod β F P m)ᴴ) *
              (kraus (β l) op (F l) b)ᴴ) =
          ∑ ω, g (qupd l op (b + flipOf (β l) (F l)) (prec β F P ω z₀)) •
            (kraus (β l) op (F l) b * ppS (prun β F P ω z₀) * (kraus (β l) op (F l) b)ᴴ) := by
        intro b
        rw [← conj_sum_smul, ← conj_smul,
          ih (fun R => g (qupd l op (b + flipOf (β l) (F l)) R)), conj_sum_smul]
      simp only [hb]
      rw [Finset.sum_comm, Finset.smul_sum]
    rw [hq]
    simp only [li, prec_snoc, prun_snoc]
    rw [sum_flip l (fun ω w =>
        g (qupd l op (pbit (β l) op (prun β F P ω z₀) + flipOf (β l) (F l)) (prec β F P ω z₀)) •
          ppS (pstep (β l) l op (F l) w (prun β F P ω z₀)))
        (fun ω c w => by simp only [prec_update β F hl, prun_update β F hl])]

end Global

/-! ### Circuits: the Born rule -/

section PrepFirst

variable {Q L : Type}

/-- **Every `CNOT` and every measurement acts on prepared qubits**: `PrepFirst S P` says that in
the program `P`, run after the qubits of `S` are prepared, every `CNOT` and every measurement
acts on qubits that are in `S` or were prepared earlier in `P` (waits are unrestricted). -/
def PrepFirst (S : Set Q) : List (L × Op Q) → Prop
  | [] => True
  | x :: P =>
    match x.2 with
    | .prep q => PrepFirst (insert q S) P
    | .cnot a b _ => a ∈ S ∧ b ∈ S ∧ PrepFirst S P
    | .meas q => q ∈ S ∧ PrepFirst S P
    | .wait _ => PrepFirst S P

variable [DecidableEq Q] [DecidableEq L]

/-- **An initial frame on unprepared qubits is never seen**: without faults and tape, a run of a
`PrepFirst` program from a state vanishing on the prepared qubits writes no record. -/
theorem run_r_eq_zero_of_prepFirst (β : L → Bool) {S : Set Q} {P : List (L × Op Q)}
    (hP : PrepFirst S P) (s : PSt Q L) (hr : s.r = 0) (hv : ∀ q ∈ S, s.v q = false) :
    (run β P 0 0 s).r = 0 := by
  induction P generalizing S s with
  | nil => exact hr
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    rw [run_cons]
    cases op with
    | prep q =>
      refine ih hP _ hr fun q' hq' => ?_
      simp only [step, Pi.zero_apply]
      by_cases h : q' = q
      · subst h
        rw [Function.update_self]
        cases β l <;> rfl
      · rw [Function.update_of_ne h]
        exact hv q' (Set.mem_of_mem_insert_of_ne hq' h)
    | cnot a c h =>
      obtain ⟨ha, hc, hP⟩ := hP
      refine ih hP _ ?_ fun q' hq' => ?_
      · simp only [step, Pi.zero_apply]
        split_ifs <;> exact hr
      · have ha' := hv a ha
        have hc' := hv c hc
        simp only [step, Pi.zero_apply]
        split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;>
          simp_all <;> rfl
    | meas q =>
      obtain ⟨hq, hP⟩ := hP
      have hq' := hv q hq
      refine ih hP _ ?_ fun q' hq'' => ?_
      · simp only [step, Pi.zero_apply]
        split_ifs
        · exact hr
        · rw [hr, hq']
          funext l'
          simp only [Function.update_apply]
          split_ifs <;> rfl
      · simp only [step, Pi.zero_apply]
        split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all
    | wait q =>
      refine ih hP _ hr fun q' hq' => ?_
      simp only [step, Pi.zero_apply, Function.update_apply]
      split_ifs with h
      · subst h
        rw [hv q' hq']
        rfl
      · exact hv q' hq'

/-- Under `PrepFirst`, the record of the two-bit run does not depend on the initial `Z` frame. -/
theorem prec_eq_of_prepFirst (β : L → Bool) (F : L → Fault) {P : List (L × Op Q)}
    (hP : PrepFirst ∅ P) (ω : L → Bool) (z₀ : Q → Bool) :
    prec β F P ω z₀ = prec β F P ω 0 := by
  have h : run (fun l => !β l) P (fun l => (F l).2) ω ⟨z₀, 0⟩ =
      run (fun l => !β l) P (fun l => (F l).2) ω 0 + run (fun l => !β l) P 0 0 ⟨z₀, 0⟩ := by
    rw [← run_add]
    congr 1 <;> ext <;> simp
  have h0 := run_r_eq_zero_of_prepFirst (fun l => !β l) hP ⟨z₀, 0⟩ rfl (by simp)
  funext l
  simp only [prec, prun, h, PSt.add_r, h0, add_zero]
  rfl

end PrepFirst

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The Kraus operator of the branch `m`** of the quantum circuit `C` with the Pauli faults
`F`: the product of the Kraus operators of the locations along the program. -/
noncomputable def krausOf (F : C.L → Fault) (m : C.L → Bool) : Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  kprod C.basis F C.prog m

/-- The record of the branch `m`: the outcome of every measurement plus its record flip. -/
def qrecord (F : C.L → Fault) (m : C.L → Bool) : C.L → Bool :=
  qrec C.basis F C.prog m

/-- **The Born probability of the branch `m`** on the initial state `|0…0⟩`: the squared norm of
`K_m |0…0⟩`. -/
noncomputable def branchProb (F : C.L → Fault) (m : C.L → Bool) : ℝ :=
  ∑ u, Complex.normSq (C.krausOf F m u 0)

/-- **The Born-rule outcome distribution** of the quantum circuit `C` with the Pauli faults `F`,
started in `|0…0⟩`: the probability of the outcome `x` is the total Born probability of the
branches whose record is read out as `x`. -/
noncomputable def bornLaw [DecidableEq Out] (F : C.L → Fault) (x : Out) : ℝ :=
  ∑ m with C.readout (C.qrecord F m) = x, C.branchProb F m

/-- The record of the two-bit run started at the point `(0, z₀)`. -/
def recordFrom (z₀ : C.Q → Bool) (F : C.L → Fault) (ω : C.L → Bool) : C.L → Bool :=
  prec C.basis F C.prog ω z₀

theorem record_eq_recordFrom (F : C.L → Fault) (ω : C.L → Bool) :
    C.record F ω = C.recordFrom 0 F ω := rfl

theorem length_prog : C.prog.length = Fintype.card C.L := by
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup C.nodup]
  congr 1
  exact Finset.eq_univ_of_forall fun l => List.mem_toFinset.mpr (C.complete l)

theorem trace_conj_single (K : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    (K * Matrix.single 0 0 1 * Kᴴ).trace = ((∑ u, Complex.normSq (K u 0) : ℝ) : ℂ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.single_apply_same, mul_one, conjTranspose_apply, Complex.star_def,
        Complex.mul_conj]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb],
      zero_mul]
  · simp

/-- **The Born rule is the two-bit model with a random initial `Z` frame**: for every weight `g`
of the records, the Born-weighted sum over the branches of `C` (on `|0…0⟩`) is the average, over
the initial frames `z₀` and the tapes `ω`, of the weight of the record of the two-bit run. -/
theorem sum_branchProb (F : C.L → Fault) (g : (C.L → Bool) → ℂ) :
    ∑ m, g (C.qrecord F m) * (C.branchProb F m : ℂ) =
      ((2 : ℂ) ^ Fintype.card C.Q)⁻¹ * ∑ z₀ : C.Q → Bool,
        ((2 : ℂ) ^ Fintype.card C.L)⁻¹ * ∑ ω, g (C.recordFrom z₀ F ω) := by
  have hz : ∀ z₀ : C.Q → Bool, (2 : ℂ) ^ Fintype.card C.L * ∑ m, g (C.qrecord F m) *
      (C.krausOf F m * ppoB 0 z₀ * (C.krausOf F m)ᴴ).trace = ∑ ω, g (C.recordFrom z₀ F ω) := by
    intro z₀
    have h := congrArg Matrix.trace (inv_prog C.basis F z₀ C.prog C.nodup g)
    rw [Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sum, C.length_prog] at h
    simp only [Matrix.trace_smul, trace_ppo, smul_eq_mul, mul_one] at h
    exact h
  have h0 : (Matrix.single 0 0 1 : Matrix (C.Q → F2) (C.Q → F2) ℂ) =
      ((2 : ℂ) ^ Fintype.card C.Q)⁻¹ • ∑ z₀ : C.Q → Bool, ppoB 0 z₀ := by
    rw [sum_ppoB_zero, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  have hb : ∀ m, (C.branchProb F m : ℂ) = ((2 : ℂ) ^ Fintype.card C.Q)⁻¹ *
      ∑ z₀ : C.Q → Bool, (C.krausOf F m * ppoB 0 z₀ * (C.krausOf F m)ᴴ).trace := by
    intro m
    rw [branchProb, ← trace_conj_single, h0, conj_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  simp only [hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₀ _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← hz z₀, ← mul_assoc ((2 : ℂ) ^ Fintype.card C.L)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

variable [DecidableEq Out]

/-- **The Born-rule outcome distribution of a CSS circuit with Pauli faults** (on `|0…0⟩`) **is
the average over the initial `Z` frames of the outcome distributions of the two-bit model.** -/
theorem bornLaw_eq_avg (F : C.L → Fault) (x : Out) :
    C.bornLaw F x = ((2 : ℝ) ^ Fintype.card C.Q)⁻¹ *
      ∑ z₀ : C.Q → Bool, lawOf (fun ω => C.readout (C.recordFrom z₀ F ω)) x := by
  have h := C.sum_branchProb F fun r => if C.readout r = x then 1 else 0
  have hl : ∀ z₀ : C.Q → Bool, ((lawOf (fun ω => C.readout (C.recordFrom z₀ F ω)) x : ℝ) : ℂ) =
      ((2 : ℂ) ^ Fintype.card C.L)⁻¹ *
        ∑ ω, (if C.readout (C.recordFrom z₀ F ω) = x then 1 else 0 : ℂ) := by
    intro z₀
    rw [lawOf, Finset.sum_boole]
    push_cast
    ring
  have hb : ((C.bornLaw F x : ℝ) : ℂ) =
      ∑ m, (if C.readout (C.qrecord F m) = x then 1 else 0 : ℂ) * (C.branchProb F m : ℂ) := by
    rw [bornLaw, Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  apply Complex.ofReal_injective
  rw [hb, h]
  push_cast
  simp only [hl]

/-- The Born-rule outcome distribution is a probability distribution. -/
theorem isProbDist_bornLaw [Fintype Out] (F : C.L → Fault) : IsProbDist (C.bornLaw F) where
  nonneg x := by
    rw [bornLaw_eq_avg]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two _))
      (Finset.sum_nonneg fun z₀ _ => (isProbDist_lawOf _).nonneg x)
  sum_eq_one := by
    simp only [bornLaw_eq_avg]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [(isProbDist_lawOf _).sum_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- **The two-bit semantics is the Born rule** for every circuit whose `CNOT`s and measurements
act on prepared qubits: with every Pauli fault pattern `F`, the outcome distribution
`lawOf (C.outcome F)` of the sampling model of `FTQCLean.FT.Tower.PauliCircuit` is the
Born-rule outcome distribution of the quantum circuit with the faults `F`, on `|0…0⟩`. -/
theorem bornLaw_eq_lawOf (hC : PrepFirst ∅ C.prog) (F : C.L → Fault) :
    C.bornLaw F = lawOf (C.outcome F) := by
  funext x
  rw [bornLaw_eq_avg]
  have h : ∀ z₀ : C.Q → Bool, lawOf (fun ω => C.readout (C.recordFrom z₀ F ω)) x =
      lawOf (C.outcome F) x := by
    intro z₀
    congr 1
    funext ω
    rw [Circuit.outcome, record_eq_recordFrom, recordFrom, recordFrom,
      prec_eq_of_prepFirst C.basis F hC ω z₀]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- **The ideal outcome distribution is the Born rule of the ideal quantum circuit** (for a
circuit whose `CNOT`s and measurements act on prepared qubits). -/
theorem bornLaw_zero [Fintype Out] (hC : PrepFirst ∅ C.prog) : C.bornLaw 0 = (noisy C).ideal := by
  rw [bornLaw_eq_lawOf C hC, noisy_ideal]

end Circuit

end CSSTower
