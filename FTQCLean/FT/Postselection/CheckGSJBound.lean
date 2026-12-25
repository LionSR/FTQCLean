/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckGSJ

/-!
# The GSJ `d = 3` check circuit with coherent faults: the `O(q²)` bound

The check circuit of `CheckGSJ` with any set `S` of the 606 fault terms of `faults` inserted
(`full S`), and its normalized accepted data output `out S`. Coherent faults of size at most `q`
at every location expand as `∑ S, c S • out S` with `‖c S‖ ≤ q ^ #S` (for independent faults
`c S` is the product of the coefficients of the terms in `S`).

**`gsj_bound`**: one round, `d = 3`, exact magic input, coherent faults of size `≤ q` at every
location: the accepted code component orthogonal to the magic state is at most `e (606 q)²`
times the norms. The exponent 2 is tight: two faults suffice (Chan, Strikis, Sun, Cai,
arXiv:2609.17706); not proved here. Faults on the `T` gates are covered only as faults just
after `T†` or just before `T`. Departures from GSJ: the last layer is the first reversed gate by
gate (the same operator), and `MX 5`, `RX 5` are one postselected reset `(1 + X₅)/2`.
-/

open Matrix Finset Pauli Cultivation ColorCode2D GSJCertificate CheckCircuit CheckGSJ

namespace CheckGSJBound

/-- A gate list with an insertion before the first gate and after every gate. -/
noncomputable def run :
    CliffordCircuit (Fin 13) → (ℕ → Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ) →
      Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ
  | [], ins => ins 0
  | g :: L, ins => run L (fun n => ins (n + 1)) * g.toMatrix * ins 0

theorem run_one (L : CliffordCircuit (Fin 13)) :
    run L (fun _ => 1) = CliffordCircuit.toMatrix L := by
  induction L with
  | nil => rfl
  | cons g L ih => simp [run, ih, CliffordCircuit.toMatrix]

theorem run_single (L : CliffordCircuit (Fin 13)) (E : Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ) :
    ∀ i ≤ L.length, run L (fun n => if n = i then E else 1) =
      CliffordCircuit.toMatrix (L.drop i) * E * CliffordCircuit.toMatrix (L.take i) := by
  induction L with
  | nil => intro i hi; obtain rfl : i = 0 := by simpa using hi
           simp [run, CliffordCircuit.toMatrix]
  | cons g L ih =>
    rintro (_ | i) hi
    · simp [run, run_one, CliffordCircuit.toMatrix]
    · simp only [run, Nat.add_right_cancel_iff, ih i (by simpa using hi), List.drop_succ_cons,
        List.take_succ_cons, CliffordCircuit.toMatrix]
      simp [Matrix.mul_assoc]

theorem faults_length : faults.length = 606 := by decide +kernel

/-- The number of fault terms. -/
abbrev N : ℕ := 606

/-- The fault term `k`. -/
def fault (k : Fin N) : (Bool × ℕ) × Pauli (Fin 13) := faults.get (Fin.cast faults_length.symm k)

theorem fault_mem (k : Fin N) : fault k ∈ faults := List.get_mem _ _

/-- The faults of `S` at the position `(b, n)`, multiplied. -/
noncomputable def ins (S : Finset (Fin N)) (b : Bool) (n : ℕ) :
    Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ :=
  (((List.finRange N).filter fun k => k ∈ S ∧ (fault k).1 = (b, n)).map
    fun k => toMatrix (fault k).2).prod

/-- **The check circuit with the faults `S`.** -/
noncomputable def full (S : Finset (Fin N)) : Matrix (Fin 13 → F2) (Fin 13 → F2) ℂ :=
  run gB (ins S false) * p5 1 * run gA (ins S true)

/-- **The accepted data output**, normalized by the partner postselection. -/
noncomputable def out (S : Finset (Fin N)) : (Fin 7 → F2) → ℂ :=
  (1 / 64 : ℂ) • (tN *ᵥ readout (full S *ᵥ lift (tNᴴ *ᵥ mag)))

theorem ins_single (k : Fin N) (b : Bool) (n : ℕ) :
    ins {k} b n = if n = (fault k).1.2 ∧ b = (fault k).1.1 then toMatrix (fault k).2 else 1 := by
  have : ∀ j : Fin N, (j ∈ ({k} : Finset (Fin N)) ∧ (fault j).1 = (b, n)) ↔
      (j = k ∧ (n = (fault k).1.2 ∧ b = (fault k).1.1)) := fun j => by
    constructor
    · rintro ⟨h1, h2⟩; rw [mem_singleton] at h1; subst h1; rw [h2]; simp
    · rintro ⟨rfl, h1, h2⟩; exact ⟨mem_singleton_self _, by rw [h1, h2]⟩
  simp only [ins, this]
  split_ifs with h
  · simp only [h, and_self, and_true]
    rw [List.filter_eq, List.count_eq_one_of_mem (List.nodup_finRange N) (List.mem_finRange k)]
    simp
  · simp [h]

theorem full_single (k : Fin N) : full {k} = kOp (fault k).1 (fault k).2 := by
  have hl : (fault k).1.2 ≤ 12 := by
    have : ∀ f ∈ faults, f.1.2 ≤ 12 := by decide +kernel
    exact this _ (fault_mem k)
  have hi := fun b n => ins_single k b n
  rcases hk : fault k with ⟨⟨b, i⟩, E⟩
  rw [hk] at hl hi
  simp only [full, show ins {k} = fun b' n => if n = i ∧ b' = b then toMatrix E else 1 from
    funext₂ hi]
  cases b
  · simp only [Bool.true_eq_false, and_false, ↓reduceIte, and_true, run_one]
    rw [run_single gB _ i (by rw [gB, List.length_reverse, show gA.length = 12 from rfl]; exact hl)]
    simp [kOp, Matrix.mul_assoc]
  · simp only [Bool.false_eq_true, and_false, ↓reduceIte, and_true, run_one]
    rw [run_single gA _ i (by rw [show gA.length = 12 from rfl]; exact hl)]
    simp [kOp, Matrix.mul_assoc]

theorem tN_mul_conjTranspose : tN * tNᴴ = 1 := by
  rw [tN, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext x
  simp only [Pi.star_apply, star_prod, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by rw [mul_comm]; exact star_tb_mul _

/-- **No fault: the output is the magic state.** -/
theorem out_empty : out ∅ = mag := by
  have h0 : ins ∅ = fun _ _ => 1 := by funext b n; simp [ins]
  have h1 := ideal_lift 1
  norm_num at h1
  rw [out, full, h0, run_one, run_one, h1, readout_lift, mulVec_smul, smul_smul, mulVec_mulVec,
    tN_mul_conjTranspose, one_mulVec]
  norm_num

/-- **One fault: no wrong magic component.** -/
theorem out_single (k : Fin N) {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace)
    (hφm : star φ ⬝ᵥ mag = 0) : star φ ⬝ᵥ out {k} = 0 := by
  rw [out, dotProduct_smul, full_single, single_fault (fault_mem k) hφ hφm, smul_zero]

end CheckGSJBound
