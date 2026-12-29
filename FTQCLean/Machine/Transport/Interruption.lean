/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.PhaseCut
import FTQCLean.Machine.Transport.Frame

/-!
# Inserting hidden phase words in a recorded execution

A classical algorithm receives the same ordered list of measurement bits
regardless of the unknown word. Reindex the paths by the prefix record,
suffix record and final discarded bits. This makes their factorization
through the storage register independent of the word.
-/

open Matrix Finset Pauli FlatCircuit FTQCLean.Semantics KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {M : B → Pauli δ} {C : StabCode δ}

local notation "D" => δ → F2
local notation "H" => A → F2

/-- A tensor product of phase flips, with no new measurement outcome. -/
def kick (x : H) : CircuitInstr A := .gate (.pauli (ofZ x))

private theorem pull_kick (x : H) (P : Matrix H H ℂ) :
    pull [kick x] P = (toMatrix (ofZ x))ᴴ * P * toMatrix (ofZ x) := by
  rw [pull_apply]
  change (∑ _ : Fin 0 → F2, (1 * toMatrix (ofZ x))ᴴ * P * (1 * toMatrix (ofZ x))) = _
  rw [Fintype.sum_unique, Matrix.one_mul]

private theorem pull_kick_apply (x : H) (P : Matrix H H ℂ) (u v : H) :
    pull [kick x] P u v = (-1 : ℂ) ^ (x ⬝ᵥ (u + v)).val * P u v := by
  rw [pull_kick, Matrix.mul_apply, dotProduct_add, F2.neg_one_pow_val_add]
  simp [toMatrix_apply, Matrix.mul_apply, conjTranspose_apply, apply_ite, mul_assoc, mul_comm,
    mul_left_comm]

/-- A hidden word multiplies a Pauli transfer by its binary character. -/
theorem pull_kick_pauli (x : H) (P : Pauli A) :
    pull [kick x] (toMatrix P) = (-1 : ℝ) ^ (x ⬝ᵥ P.x).val • toMatrix P := by
  ext u v
  rw [pull_kick_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  by_cases h : u = v + P.x
  · rw [h, add_right_comm v P.x, F2.vec_add_self, zero_add]
  rw [toMatrix_apply, ite_eq_right h, mul_zero, mul_zero]

/-- A hidden, even spatially correlated phase pattern costs zero
propagation radius in every individual noise realization. -/
theorem Causal.phase (p : A → Point) (x : H) : Causal [kick x] p p 0 where
  travel i := (span_refl _).le
  hermitian := by trivial
  support U P hp := by
    have h : (pull [kick x] P).IsSupportedOn U := by
      constructor
      · intro u v hv
        rw [pull_kick_apply, hp.1 u v hv, mul_zero]
      intro u v s t h₁ h₂ h₃ h₄
      have he : u + v = s + t := by
        funext i
        by_cases hi : i ∈ U
        · rw [Pi.add_apply, Pi.add_apply, h₁ i hi, h₂ i hi]
        rw [Pi.add_apply, Pi.add_apply, h₃ i hi, h₄ i hi, F2.add_self, F2.add_self]
      rw [pull_kick_apply, pull_kick_apply, he, hp.2 u v s t h₁ h₂ h₃ h₄]
    exact h.mono fun i hi => mem_cone.mpr ⟨i, hi, (span_refl _).le⟩
  product U V he P Q hp hq := by
    have hu : toMatrix (ofZ x) * (toMatrix (ofZ x))ᴴ = 1 :=
      mem_unitaryGroup_iff.mp (toMatrix_mem_unitaryGroup (ofZ x))
    rw [pull_kick, pull_kick, pull_kick]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (toMatrix (ofZ x)) (toMatrix (ofZ x))ᴴ, hu, Matrix.one_mul]

/-- Reports and frames can depend on every terminal bit. The extra
discarded bits may also be used here for a stronger impossibility bound. -/
noncomputable def wordScore (M : B → Pauli δ) (g f : δ ↪ A) (a : H)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    (m : FlatCircuit A) : ℝ :=
  (dataFamily m g f a univ).frameScore M (fun i => s (List.ofFn i.1.val) i.2)
    (fun i => F (List.ofFn i.1.val) i.2)

omit [Fintype A] [DecidableEq A] in
private theorem split_word (m n : FlatCircuit A) (r : Fin m.numMeas → F2)
    (s : Fin n.numMeas → F2) :
    List.ofFn ((splitRecord m n).symm (r, s)) = List.ofFn r ++ List.ofFn s := by
  rw [← List.ofFn_fin_append]
  exact (List.ofFn_congr (numMeas_append m n).symm (Fin.append r s)).symm

private abbrev Parts (m n : FlatCircuit A) (f : δ ↪ A) :=
  ((Fin m.numMeas → F2) × (Fin n.numMeas → F2)) × Outside f

private def partsEquiv (m n : FlatCircuit A) (g f : δ ↪ A) (a x : H) :
    Parts m n f ≃ (dataFamily (m ++ kick x :: n) g f a univ).Index :=
  Equiv.prodCongr ((splitRecord m (kick x :: n)).symm.trans
    (Equiv.subtypeUnivEquiv (fun r => mem_univ r)).symm) (Equiv.refl _)

omit [DecidableEq δ] in
private theorem parts_op (m n : FlatCircuit A) (g f : δ ↪ A) (a x : H) (i : Parts m n f) :
    (dataFamily (m ++ kick x :: n) g f a univ).op (partsEquiv m n g f a x i) =
      (n.branchOp i.1.2).submatrix (fill f (pad f i.2)) id * toMatrix (ofZ x) *
        (m.branchOp i.1.1).submatrix id (fill g a) := by
  change dataOp (branchOp _ ((splitRecord m (kick x :: n)).symm (i.1.1, i.1.2)))
    g f a (pad f i.2) = _
  rw [branchOp_splitRecord_symm m (kick x :: n) i.1.1 i.1.2, dataOp,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  have hk : branchOp (kick x :: n) i.1.2 = n.branchOp i.1.2 * toMatrix (ofZ x) := rfl
  rw [hk, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
  rfl

/-- The word test at an actual split of a flat extraction circuit.
The set of measurement branches is unrestricted. In particular, the report
may use noisy measurement results affected by the unknown word. -/
theorem phase_interruption {m n : FlatCircuit A} (hm : m.MeasHermitian) (hn : n.MeasHermitian)
    (hM : C.IsGeneratedBy M) (g f : δ ↪ A) (a : H)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    HasTestBudget (2 ^ C.numLogical) (2 ^ Fintype.card A)
      (fun x => wordScore M g f a s F (m ++ kick x :: n)) := by
  let I := Parts m n f
  let K := fun x => dataFamily (m ++ kick x :: n) g f a univ
  let e := partsEquiv m n g f a
  let L := fun x i => (K x).op (e x i)
  let w (i : I) := List.ofFn i.1.1 ++ List.ofFn i.1.2
  have ht (x : H) : (⟨I, L x⟩ : KrausFamily D D).IsTP := by
    have hh : MeasHermitian (m ++ kick x :: n) := (measHermitian_append_iff _ _).mpr ⟨hm, hn⟩
    have h : (K x).effect = 1 := isTP_iff_effect_eq_one.mp (dataFamily_isTP hh g f a)
    rw [isTP_iff_effect_eq_one, ← h]
    exact (e x).sum_comp (fun i => ((K x).op i)ᴴ * (K x).op i)
  have hcut (i : I) : ∃ (P : Matrix D H ℂ) (Q : Matrix H D ℂ),
      ∀ x, L x i = P * toMatrix (ofZ x) * Q :=
    ⟨_, _, fun x => parts_op m n g f a x i⟩
  have hb := phase_cut hM L ht hcut (fun i => s (w i) i.2) (fun i => F (w i) i.2)
  refine (congrArg (HasTestBudget _ _) (show
    (fun x => (⟨I, L x⟩ : KrausFamily D D).frameScore M (fun i => s (w i) i.2)
      (fun i => F (w i) i.2)) = _ from ?_)).mp hb
  funext x
  simp only [wordScore, frameScore_eq, instrumentScore]
  congr 1
  rw [← (e x).sum_comp]
  refine sum_congr rfl fun i _ => ?_
  have hw : List.ofFn (e x i).1.val = w i := split_word m (kick x :: n) i.1.1 i.1.2
  rw [hw]
  rfl

end AtomArray.Transport
