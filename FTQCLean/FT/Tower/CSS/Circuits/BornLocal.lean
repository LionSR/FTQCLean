/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.PhasePoint

/-!
# The local identities of the two-bit model

The Kraus operators of the locations of the CSS circuits of
`FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit`, and the local identities: a location acts on
phase-point operators as the two-bit model acts on points (`CSSTower.li`). The run of a program in
both pictures, its record and its Kraus operators are here too;
`FTQCLean.FT.Tower.CSS.Circuits.BornBridge` proves that the two-bit model is the Born rule.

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
    if β then pmat 0 (toF (Pi.single q m)) * Pauli.measProj (Pauli.X q) (F2.ofBool m)
    else pmat (toF (Pi.single q m)) 0 * Pauli.measProj (Pauli.Z q) (F2.ofBool m)
  | .cnot a c _, m => if m then 0 else if β then Clifford.cnot c a else Clifford.cnot a c
  | .meas q, m =>
    if β then Pauli.measProj (Pauli.X q) (F2.ofBool m) else Pauli.measProj (Pauli.Z q) (F2.ofBool m)
  | .wait _, m => if m then 0 else 1

/-- **The Kraus operator of a location** with basis `β`, Pauli fault `f` and outcome bit `m`:
the ideal operator followed by the Pauli operator of the fault. -/
noncomputable def kraus (β : Bool) (op : Op Q) (f : Fault) (m : Bool) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  pmat (toF (faultX op f)) (toF (faultZ op f)) * baseKraus β op m

/-- The flip of the recorded bit of a measurement with basis `β`. -/
def flipOf (β : Bool) (f : Fault) : Bool :=
  if β then f.2.2 else f.1.2

omit [Fintype Q] [DecidableEq Q] in
/-- The empty fault flips no recorded bit. -/
theorem flipOf_zero (β : Bool) : flipOf β (0 : Fault) = false := by cases β <;> rfl

theorem measProjZ_conj_ppoB (q : Q) (b : Bool) (x z : Q → Bool) :
    Pauli.measProj (Pauli.Z q) (F2.ofBool b) * ppoB x z * Pauli.measProj (Pauli.Z q) (F2.ofBool b) =
      if x q = b then (1 / 2 : ℂ) • (ppoB x z + ppoB x (z + Pi.single q true)) else 0 := by
  unfold ppoB
  rw [measProjZ_conj_ppo, toF_add, toF_single, F2.ofBool_true, toF_apply]
  simp only [F2.ofBool_injective.eq_iff]

theorem measProjX_conj_ppoB (q : Q) (b : Bool) (x z : Q → Bool) :
    Pauli.measProj (Pauli.X q) (F2.ofBool b) * ppoB x z * Pauli.measProj (Pauli.X q) (F2.ofBool b) =
      if z q = b then (1 / 2 : ℂ) • (ppoB x z + ppoB (x + Pi.single q true) z) else 0 := by
  unfold ppoB
  rw [measProjX_conj_ppo, toF_add, toF_single, F2.ofBool_true, toF_apply]
  simp only [F2.ofBool_injective.eq_iff]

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
    ∑ m : Bool, ((1 / 2 : ℂ) • (1 + F2.sign ℂ (F2.ofBool m) • M))ᴴ * ((1 / 2 : ℂ) • (1 + F2.sign ℂ
      (F2.ofBool m) • M)) = 1 := by
  rw [Fintype.sum_bool]
  simp only [F2.ofBool_true, F2.ofBool_false, F2.sign_one, F2.sign_zero, conjTranspose_smul,
      conjTranspose_add,
    conjTranspose_one, hM, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hMM, smul_add, smul_smul]
  norm_num
  module

theorem pmatX_mul_self (q : Q) : pmat (Pi.single q 1) 0 * pmat (Pi.single q 1) 0 = 1 := by
  rw [← pmat_conjTranspose_mul_self (Pi.single q 1) 0, pmat_single_conjTranspose]

theorem pmatZ_mul_self (q : Q) : pmat 0 (Pi.single q 1) * pmat 0 (Pi.single q 1) = 1 := by
  rw [← pmat_conjTranspose_mul_self 0 (Pi.single q 1), pmat_single_conjTranspose']

theorem sum_measProjX (q : Q) :
    ∑ m : Bool, (Pauli.measProj (Pauli.X q) (F2.ofBool m))ᴴ * Pauli.measProj (Pauli.X q) (F2.ofBool
      m) = 1 := by
  simp only [measProj_X]
  exact proj_pair_sum (pmat_single_conjTranspose q) (pmatX_mul_self q)

theorem sum_measProjZ (q : Q) :
    ∑ m : Bool, (Pauli.measProj (Pauli.Z q) (F2.ofBool m))ᴴ * Pauli.measProj (Pauli.Z q) (F2.ofBool
      m) = 1 := by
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
theorem bvec_upd (x : Q → Bool) (q : Q) (c : Bool) [DecidableEq Q] :
    Function.update x q c = x + Pi.single q (x q + c) := by
  funext i
  by_cases h : i = q
  · subst h; simp only [Function.update_self, Pi.add_apply, Pi.single_eq_same]; grind
  · simp [h]

theorem bool_add_add_self (a b : Bool) : a + (a + b) = b := by
  cases a <;> cases b <;> rfl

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
      simp [pstep, step, bvec_upd, Bool.zero_eq_false, bool_false_add]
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
      simp [pstep, step, bvec_upd, Bool.zero_eq_false, bool_false_add]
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
/-- The branch operator depends on the bases of the locations of the program only. -/
theorem kprod_congr_bas {β₁ β₂ : L → Bool} (F : L → Fault) {P : List (L × Op Q)}
    (h : ∀ x ∈ P, β₁ x.1 = β₂ x.1) (m : L → Bool) : kprod β₁ F P m = kprod β₂ F P m := by
  unfold kprod
  exact foldl_congr_mem (fun x hx M => by rw [h x hx]) 1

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

end Global

end CSSTower
