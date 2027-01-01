/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.PauliLift

/-!
# The Pauli frame of a branch

Gottesman, Section 14.3.3, reduces the correctness of an extended rectangle under general faults
to its correctness under Pauli faults
(`HilbertStrip.CMCircuit.ViewRealization.exists_kron_of_branch`).
For a circuit whose ideal instruments are Pauli covariant, as the preparations, measurements and
Clifford gates of a stabilizer circuit are, a Pauli fault can be moved past the later locations,
changing only their outcomes and the Pauli operator itself (Gottesman, Section 6.4 and the
argument of Theorem 12.3). So every Pauli branch of a list of locations is a **Pauli frame** at
its end times the ideal operator of the list, the memory following the reported outcomes and the
instruments giving some outcomes, in general others (`CMCircuit.branch_eq_frame`). This is the
operator form of the Pauli frames that the classical models of the threshold proofs track.

## Main definitions

* `CMCircuit.gatePath C l m o q`: the ideal operator of the list `l` of locations from the memory
  `m`, the memory being updated by the reported outcomes `o` and the instruments giving `q`.
* `CMCircuit.PauliCovariant`: a Pauli operator after an ideal Kraus operator is, after moving it
  before the Kraus operator, a Pauli operator before the Kraus operator of some outcome.

## Main statements

* `CMCircuit.gatePath_mul_toMatrix`: a Pauli operator moves past the ideal operator of a list.
* `CMCircuit.branch_eq_frame`: **every Pauli branch is a Pauli frame times an ideal operator.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 6.4 and 14.3.3, Definitions 10.1, 14.1; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §5.
-/

open Finset Matrix

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {M Out B : Type} [Fintype B] [DecidableEq B] (C : CMCircuit n (B → F2) M Out)

/-- **The ideal operator of a list of locations with given outcomes**: from the memory `m`, the
memory being updated by the reported outcomes `o` and the instrument of each location giving the
outcome `q`, in time order (the first location acts first). -/
def gatePath : ∀ l : List (Fin (n + 2)), M → C.OPath l → C.OPath l → Matrix (B → F2) (B → F2) ℂ
  | [], _, _, _ => 1
  | x :: l, m, o, q => gatePath l (C.upd x m o.1) o.2 q.2 * C.gate x m q.1

/-- **Pauli covariance of the ideal instruments** (Gottesman, Section 6.4): a Kraus operator of
every ideal instrument, followed by nothing and preceded by a Pauli operator, is a Pauli operator
after the Kraus operator of some outcome of the same instrument. -/
def PauliCovariant : Prop :=
  ∀ j m (P : Pauli B) (q : C.O j), ∃ (P' : Pauli B) (q' : C.O j),
    C.gate j m q * Pauli.toMatrix P = Pauli.toMatrix P' * C.gate j m q'

variable {C}

/-- **A Pauli operator moves past the ideal operator of a list of locations**, changing the
outcomes of the instruments, not the memory. -/
theorem gatePath_mul_toMatrix (hC : C.PauliCovariant) :
    ∀ (l : List (Fin (n + 2))) (m : M) (o q : C.OPath l) (P : Pauli B),
      ∃ (P' : Pauli B) (q' : C.OPath l),
        C.gatePath l m o q * Pauli.toMatrix P = Pauli.toMatrix P' * C.gatePath l m o q'
  | [], _, _, _, P => ⟨P, (), by change 1 * _ = _ * 1; rw [Matrix.one_mul, Matrix.mul_one]⟩
  | x :: l, m, o, q, P => by
    obtain ⟨P₁, q₁, h₁⟩ := hC x m P q.1
    obtain ⟨P₂, q₂, h₂⟩ := gatePath_mul_toMatrix hC l (C.upd x m o.1) o.2 q.2 P₁
    refine ⟨P₂, (q₁, q₂), ?_⟩
    change C.gatePath l _ o.2 q.2 * C.gate x m q.1 * _ =
      _ * (C.gatePath l _ o.2 q₂ * C.gate x m q₁)
    rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]

/-- **Every Pauli branch is a Pauli frame times an ideal operator** (Gottesman, Sections 6.4
and 14.3.3): if the ideal instruments are Pauli covariant and the operators allowed at the
faulty locations are Pauli operators, every branch through `l` reporting `o` is a Pauli operator
after the ideal operator of `l` with the memory following `o` and the instruments giving some
outcomes `q`. -/
theorem branch_eq_frame (hC : C.PauliCovariant) {F : Finset (Fin (n + 2))}
    {T : Fin (n + 2) → M → Set (Matrix (B → F2) (B → F2) ℂ)}
    (hT : ∀ x m, ∀ Y ∈ T x m, ∃ P : Pauli B, Y = Pauli.toMatrix P) :
    ∀ (l : List (Fin (n + 2))) (m : M) (o : C.OPath l), ∀ t ∈ C.branchSet F T l m o,
      ∃ (P : Pauli B) (q : C.OPath l), t = Pauli.toMatrix P * C.gatePath l m o q
  | [], _, _, t, ht => ⟨1, (), by
      change t = _ * 1
      rw [ht, map_one, Matrix.one_mul]⟩
  | x :: l, m, o, _, ⟨t, ht, h⟩ => by
    obtain ⟨P, q, rfl⟩ := branch_eq_frame hC hT l (C.upd x m o.1) o.2 t ht
    rcases h with ⟨-, Y, hY, q₀, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨PY, rfl⟩ := hT x m Y hY
      obtain ⟨P', q', h'⟩ := gatePath_mul_toMatrix hC l (C.upd x m o.1) o.2 q PY
      refine ⟨P * P', (q₀, q'), ?_⟩
      change _ = _ * (C.gatePath l _ o.2 q' * C.gate x m q₀)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (Pauli.toMatrix PY), h', map_mul]
      simp only [Matrix.mul_assoc]
    · exact ⟨P, (o.1, q), by
        change _ = _ * (C.gatePath l _ o.2 q * C.gate x m o.1)
        rw [Matrix.mul_assoc]⟩

/-- **Every Pauli branch of qubits is a Pauli frame times an ideal operator**, for the Pauli
operators of the qubits of the locations (`PauliLift.pauliMats`). -/
theorem pauliBranch_eq_frame (hC : C.PauliCovariant) {F : Finset (Fin (n + 2))}
    {blk : Fin (n + 2) → M → Finset B} (l : List (Fin (n + 2))) (m : M) (o : C.OPath l)
    {t : Matrix (B → F2) (B → F2) ℂ}
    (ht : t ∈ C.branchSet F (fun x m => PauliLift.pauliMats (blk x m)) l m o) :
    ∃ (P : Pauli B) (q : C.OPath l), t = Pauli.toMatrix P * C.gatePath l m o q :=
  branch_eq_frame (T := fun x m => PauliLift.pauliMats (blk x m)) hC
    (fun _ _ _ hY => by obtain ⟨P, -, hP⟩ := hY; exact ⟨P, hP.symm⟩) l m o t ht

end CMCircuit

end HilbertStrip
