/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Inputs.TowerOutState
import FTQCLean.FT.Tower.Gadgets.Noiseless.LocOp

/-!
# The preparation property on branch vectors

A tracking rule `fr` of a circuit with designated output qubits prepares the state `ρ`
(`OutCirc.Prepares`) when, at every record `s`, the state left by `s` corrected by the frame
`fr s`, traced onto the output qubits, is the probability of `s` times `ρ` (Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 449–502; Fawzi–Grospellier–Leverrier, `arXiv:1808.03821`,
Lemma 5). This file restates the property on vectors. The state left by a record per location is
the pure state of its branch operator applied to `|0…0⟩` (`Frag.recState_eq_vecMulVec`): every
location records at most one outcome, so exactly one record of the flat circuit is coarse-grained
to it when its branch operator is not zero (`Noiseless.sum_branchOp_conj`, the matrix form of
`Noiseless.sum_vecNormSq_branchOp`). The preparation property is then a statement about the reduced
states of the corrected branch vectors (`OutCirc.prepares_iff`), the form in which the reduced
states of encoded states (`Noiseless.EncState.outTrace_eq`) apply.

## Main statements

* `FTQCLean.Tower.Noiseless.sum_branchOp_conj`: the branches of a flat circuit with given
  outcomes per position.
* `FTQCLean.Tower.Frag.recState_eq_vecMulVec`: the state of a record per location is a pure
  state.
* `FTQCLean.Tower.OutCirc.prepares_iff`: the preparation property on branch vectors.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower

namespace Noiseless

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The branches of a flat circuit with given outcomes per position**: the conjugates of a
matrix `ρ` by the branch operators of the records whose outcomes per position are `u` add up to
its conjugate by the branch operator per position (the matrix form of `sum_vecNormSq_branchOp`). -/
theorem sum_branchOp_conj (c : _root_.FlatCircuit Q) (u : ℕ → F2)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ r with ∀ n < c.length, posRecord c r n = u n,
        _root_.FlatCircuit.branchOp c r * ρ * (_root_.FlatCircuit.branchOp c r)ᴴ =
      posOp c u * ρ * (posOp c u)ᴴ := by
  induction c generalizing u ρ with
  | nil =>
    have : IsEmpty (Fin (_root_.FlatCircuit.numMeas ([] : _root_.FlatCircuit Q))) :=
      Fin.isEmpty'
    rw [Finset.filter_true_of_mem fun _ _ n hn => absurd hn (Nat.not_lt_zero n),
      Fintype.sum_unique]
    rfl
  | cons i c ih =>
    cases i with
    | gate g =>
      have hcond : ∀ r : Fin (_root_.FlatCircuit.numMeas c) → F2,
          (∀ n < (CircuitInstr.gate g :: c).length, posRecord (.gate g :: c) r n = u n) ↔
            u 0 = 0 ∧ ∀ n < c.length, posRecord c r n = u (n + 1) := by
        intro r
        constructor
        · intro h
          refine ⟨(h 0 (by simp)).symm.trans (posRecord_gate_zero g c r), fun n hn => ?_⟩
          rw [← posRecord_gate_succ g c r n]
          exact h (n + 1) (by simpa using hn)
        · rintro ⟨h0, h⟩ n hn
          rcases n with _ | n
          · rw [posRecord_gate_zero, h0]
          · rw [posRecord_gate_succ]
            exact h n (by simpa using hn)
      rw [sum_filter]
      trans ∑ r : Fin (_root_.FlatCircuit.numMeas c) → F2, if (u 0 = 0 ∧
          ∀ n < c.length, posRecord c r n = u (n + 1)) then
            _root_.FlatCircuit.branchOp c r * (g.toMatrix * ρ * g.toMatrixᴴ) *
              (_root_.FlatCircuit.branchOp c r)ᴴ else 0
      · refine sum_congr rfl fun r _ => if_congr (hcond r) ?_ rfl
        change _root_.FlatCircuit.branchOp c r * g.toMatrix * ρ *
          (_root_.FlatCircuit.branchOp c r * g.toMatrix)ᴴ = _
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      by_cases h0 : u 0 = 0
      · simp only [h0, true_and]
        rw [← sum_filter, ih]
        simp [posOp, instrMat, h0, Matrix.mul_assoc]
      · simp [h0, posOp, instrMat]
    | mpp P =>
      have hcond : ∀ r : Fin (_root_.FlatCircuit.numMeas (.mpp P :: c)) → F2,
          (∀ n < (CircuitInstr.mpp P :: c).length, posRecord (.mpp P :: c) r n = u n) ↔
            r (0 : Fin (_root_.FlatCircuit.numMeas c + 1)) = u 0 ∧
              ∀ n < c.length, posRecord c (fun m : Fin (_root_.FlatCircuit.numMeas c) =>
                r m.succ) n = u (n + 1) := by
        intro r
        constructor
        · intro h
          refine ⟨?_, fun n hn => ?_⟩
          · have := h 0 (by simp)
            rwa [posRecord_mpp_zero] at this
          · have := h (n + 1) (by simpa using hn)
            rwa [posRecord_mpp_succ] at this
        · rintro ⟨h0, h⟩ n hn
          rcases n with _ | n
          · rw [posRecord_mpp_zero]
            exact h0
          · rw [posRecord_mpp_succ]
            exact h n (by simpa using hn)
      let e : (Fin (_root_.FlatCircuit.numMeas (.mpp P :: c)) → F2) ≃
          F2 × (Fin (_root_.FlatCircuit.numMeas c) → F2) :=
        (Fin.consEquiv fun _ : Fin (_root_.FlatCircuit.numMeas c + 1) => F2).symm
      rw [sum_filter, Fintype.sum_equiv e _ (fun p => if p.1 = u 0 ∧
          ∀ n < c.length, posRecord c p.2 n = u (n + 1) then
            _root_.FlatCircuit.branchOp c p.2 * (Pauli.measProj P p.1 * ρ *
              (Pauli.measProj P p.1)ᴴ) * (_root_.FlatCircuit.branchOp c p.2)ᴴ else 0)
          fun r => ?_, Fintype.sum_prod_type, Fintype.sum_eq_single (u 0)]
      · simp only [true_and, ← sum_filter]
        rw [ih]
        simp only [posOp, instrMat, conjTranspose_mul, Matrix.mul_assoc]
      · intro b hb
        exact sum_eq_zero fun r _ => ite_eq_right_iff.2 fun h => absurd h.1 hb
      · refine if_congr (hcond r) ?_ rfl
        change _root_.FlatCircuit.branchOp c _ * Pauli.measProj P _ * ρ *
          (_root_.FlatCircuit.branchOp c _ * Pauli.measProj P _)ᴴ = _
        simp only [conjTranspose_mul, Matrix.mul_assoc]
        rfl

end Noiseless

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- **The state of a record per location is a pure state**: the branch operator of the record
applied to `|0…0⟩`. -/
theorem recState_eq_vecMulVec (s : P.Loc → F2) :
    P.recState s =
      vecMulVec (P.locOp s *ᵥ Pi.single 0 1) (star (P.locOp s *ᵥ Pi.single 0 1)) := by
  rw [recState, filter_congr fun r _ => P.locRecord_eq_iff r s, Noiseless.sum_branchOp_conj,
    ← locOp_eq_posOp, Matrix.pureProj, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.star_mulVec]

end Frag

namespace OutCirc

variable {Out O : Type} [Fintype O] (X : OutCirc Out O)

/-- **The preparation property on branch vectors** (Gottesman `1310.2984v3`, Section 6,
lines 449–502): a tracking rule `fr` prepares `ρ` exactly when, at every record `s`, the branch
vector of `s` corrected by the Pauli operator of the frame `fr s` has the reduced state on the
output qubits the probability of `s` times `ρ`. -/
theorem prepares_iff {fr : (X.circ.Loc → F2) → Symp O F2} {ρ : Matrix (O → F2) (O → F2) ℂ} :
    X.Prepares fr ρ ↔ ∀ s, outTrace X.out
      (vecMulVec (Pauli.toMatrix (GenPauli.ofSymp (X.extendOut (fr s))) *ᵥ
          (X.circ.frag.locOp s *ᵥ Pi.single 0 1))
        (star (Pauli.toMatrix (GenPauli.ofSymp (X.extendOut (fr s))) *ᵥ
          (X.circ.frag.locOp s *ᵥ Pi.single 0 1)))) = (X.circ.frag.recLaw s : ℂ) • ρ := by
  refine forall_congr' fun s => ?_
  rw [outState, Frag.corrState, Frag.recState_eq_vecMulVec, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul]
  simp only [Matrix.star_mulVec]

end OutCirc

end FTQCLean.Tower
