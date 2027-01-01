/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.PauliLift

/-!
# Faults on qubits that are no longer used

A fault acts on the qubits of its location (Gottesman, Definition 14.1). When a location `x` is
given larger blocks `U x m` than the blocks `blk x m` it acts on, the Pauli operators of a fault at
`x` act in addition on the qubits of `U x m` outside `blk x m`. If these qubits are **dead after
`x`** — every Pauli operator on them commutes with the ideal instruments of the later locations —
such a Pauli operator passes every later location, faulty or not (a Pauli fault there commutes
with it up to a phase). So every Pauli branch of a list of locations with the faults on the larger
blocks is a Pauli operator on the dead qubits times a Pauli branch with the faults on the blocks
the locations act on (`CMCircuit.unionBranch_eq`), and Kraus-form correctness for the latter,
up to a Pauli operator on the dead qubits, gives it for every realization with the larger blocks
(`CMCircuit.ViewRealization.exists_kron_of_deadBranch`).

This is how a fault on the qubits of the attempts at a switch, which the location does not act
on, reduces to a fault on the qubits it acts on: after their switch the qubits of the attempts are
not used again (Aliferis, Gottesman and Preskill, arXiv:quant-ph/0504218, §8.3).

## Main definitions

* `CMCircuit.PauliCommutes S l`: the Pauli operators of the qubits of `S` commute with the ideal
  instruments of the locations of `l`.
* `CMCircuit.DeadAfter K l`: the qubits `K x m` are dead after every location `x` of `l`.

## Main statements

* `CMCircuit.branch_mul_toMatrix`: a Pauli operator commuting with the instruments of `l`
  passes every Pauli branch of `l`.
* `CMCircuit.deadAfter_of_pairwise`: dead qubits of the later locations, for a list in increasing
  order.
* `CMCircuit.unionBranch_eq`: **a Pauli branch with faults on the larger blocks is a Pauli
  operator on the dead qubits times a Pauli branch with faults on the blocks.**
* `CMCircuit.ViewRealization.exists_kron_of_deadBranch`,
  `CMCircuit.ViewRealization.map_pOp_eq_zero_of_deadBranch`: **Kraus-form correctness for the
  larger blocks from that of the Pauli branches on the blocks, up to the dead qubits.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 14.1, Section 14.3.3; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §8.3.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

namespace CMCircuit

open PauliLift

variable {n : ℕ} {M Out B : Type} [Fintype B] [DecidableEq B] (C : CMCircuit n (B → F2) M Out)

/-- **The Pauli operators of the qubits of `S` commute with the instruments of the locations of
`l`**, at every memory and for every outcome. -/
def PauliCommutes (S : Set B) (l : List (Fin (n + 2))) : Prop :=
  ∀ y ∈ l, ∀ (m : M) (q : C.O y), ∀ Q ∈ (GenPauli.supportedOn S : Subgroup (Pauli B)),
    Commute (C.gate y m q) (Pauli.toMatrix Q)

/-- **The qubits `K x m` are dead after every location `x` of `l`**: at every memory `m`, the
Pauli operators of the qubits `K x m` commute with the instruments of the locations after `x`. -/
def DeadAfter (K : Fin (n + 2) → M → Set B) : List (Fin (n + 2)) → Prop
  | [] => True
  | x :: l => (∀ m, C.PauliCommutes (K x m) l) ∧ DeadAfter K l

variable {C}

omit [DecidableEq B] in
/-- A Pauli operator conjugated by another one acts on the same qubits. -/
theorem conj_mem_supportedOn {S : Set B} {Q : Pauli B}
    (hQ : Q ∈ (GenPauli.supportedOn S : Subgroup (Pauli B))) (P : Pauli B) :
    P * Q * P⁻¹ ∈ (GenPauli.supportedOn S : Subgroup (Pauli B)) := by
  rw [GenPauli.mem_supportedOn] at hQ ⊢
  intro i hi
  obtain ⟨hx, hz⟩ := hQ i hi
  simp only [GenPauli.mul_x, GenPauli.mul_z, GenPauli.inv_x, GenPauli.inv_z, Pi.add_apply,
    Pi.neg_apply, hx, hz, add_zero, add_neg_cancel, and_self]

omit [DecidableEq B] in
/-- **A Pauli operator of qubits of `U` splits along `V`**: if every qubit of `U` outside `V` is
in `K`, it is a Pauli operator of the qubits of `K` times one of the qubits of `V`. -/
theorem exists_split_supportedOn {U V : Finset B} {K : Set B} (hUK : ∀ i ∈ U, i ∉ V → i ∈ K)
    {P : Pauli B} (hP : P.support ⊆ U) :
    ∃ Pk ∈ (GenPauli.supportedOn K : Subgroup (Pauli B)), (Pk⁻¹ * P).support ⊆ V := by
  classical
  refine ⟨⟨fun i => if i ∈ V then 0 else P.x i, fun i => if i ∈ V then 0 else P.z i, 0⟩,
    ?_, fun i hi => ?_⟩
  · rw [GenPauli.mem_supportedOn]
    intro i hi
    by_cases hV : i ∈ V
    · simp only [hV, ↓reduceIte, and_self]
    · have hU : i ∉ U := fun h => hi (hUK i h hV)
      have h0 : i ∉ P.support := fun h => hU (hP h)
      rw [GenPauli.mem_support, not_or, not_not, not_not] at h0
      simp only [hV, ↓reduceIte, h0.1, h0.2, and_self]
  · by_contra hV
    rw [GenPauli.mem_support] at hi
    simp only [GenPauli.mul_x, GenPauli.mul_z, GenPauli.inv_x, GenPauli.inv_z, Pi.add_apply,
      Pi.neg_apply, hV, ↓reduceIte, neg_add_cancel, ne_eq, not_true_eq_false, or_self] at hi

/-- **A Pauli operator commuting with the instruments of `l` passes every Pauli branch of `l`**,
changed by a phase: the faults of the branch are Pauli operators, which commute with it up to a
phase. -/
theorem branch_mul_toMatrix {F : Finset (Fin (n + 2))}
    {T : Fin (n + 2) → M → Set (Matrix (B → F2) (B → F2) ℂ)}
    (hT : ∀ x m, ∀ Y ∈ T x m, ∃ P : Pauli B, Y = Pauli.toMatrix P) {S : Set B} :
    ∀ (l : List (Fin (n + 2))) (m : M) (o : C.OPath l), C.PauliCommutes S l →
      ∀ t ∈ C.branchSet F T l m o, ∀ Q ∈ (GenPauli.supportedOn S : Subgroup (Pauli B)),
        ∃ Q' ∈ (GenPauli.supportedOn S : Subgroup (Pauli B)),
          t * Pauli.toMatrix Q = Pauli.toMatrix Q' * t
  | [], _, _, _, t, ht, Q, hQ => ⟨Q, hQ, by
      rw [show t = 1 from ht, Matrix.one_mul, Matrix.mul_one]⟩
  | x :: l, m, o, hc, _, ⟨t, ht, h⟩, Q, hQ => by
    have hc' : C.PauliCommutes S l := fun y hy => hc y (List.mem_cons_of_mem x hy)
    have hx := hc x List.mem_cons_self
    rcases h with ⟨-, Y, hY, q, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨Py, rfl⟩ := hT x m Y hY
      obtain ⟨Q', hQ', h'⟩ := branch_mul_toMatrix hT l _ o.2 hc' t ht _
        (conj_mem_supportedOn hQ Py)
      refine ⟨Q', hQ', ?_⟩
      have e1 : Pauli.toMatrix Py * Pauli.toMatrix Q =
          Pauli.toMatrix (Py * Q * Py⁻¹) * Pauli.toMatrix Py := by
        rw [← map_mul, ← map_mul, inv_mul_cancel_right]
      calc t * (Pauli.toMatrix Py * C.gate x m q) * Pauli.toMatrix Q
          = t * (Pauli.toMatrix Py * Pauli.toMatrix Q) * C.gate x m q := by
            simp only [Matrix.mul_assoc]
            rw [(hx m q Q hQ).eq]
        _ = t * Pauli.toMatrix (Py * Q * Py⁻¹) * (Pauli.toMatrix Py * C.gate x m q) := by
            rw [e1]
            simp only [Matrix.mul_assoc]
        _ = Pauli.toMatrix Q' * (t * (Pauli.toMatrix Py * C.gate x m q)) := by
            rw [h']
            simp only [Matrix.mul_assoc]
    · obtain ⟨Q', hQ', h'⟩ := branch_mul_toMatrix hT l _ o.2 hc' t ht Q hQ
      refine ⟨Q', hQ', ?_⟩
      rw [Matrix.mul_assoc, (hx m o.1 Q hQ).eq, ← Matrix.mul_assoc, h', Matrix.mul_assoc]

/-- An operator on qubits outside the support of a Pauli operator commutes with it. -/
theorem commute_toMatrix_of_disjoint {A : Matrix (B → F2) (B → F2) ℂ} {S : Finset B}
    (hA : Matrix.IsSupportedOn (X := fun _ : B => F2) A S) {Q : Pauli B}
    (h : Disjoint S Q.support) : Commute A (Pauli.toMatrix Q) :=
  hA.commute_of_disjoint (Pauli.isSupportedOn_toMatrix Q) h

/-- **Dead qubits of an ordered list of locations**: if the Pauli operators of the qubits
`K x m` commute with the instruments of every later location, at every memory, the qubits are
dead after every location of a list in increasing order. -/
theorem deadAfter_of_pairwise {K : Fin (n + 2) → M → Set B}
    (hK : ∀ x y, x < y → ∀ m m' (q : C.O y), ∀ Q ∈ (GenPauli.supportedOn (K x m) :
      Subgroup (Pauli B)), Commute (C.gate y m' q) (Pauli.toMatrix Q))
    {l : List (Fin (n + 2))} (hl : l.Pairwise (· < ·)) : C.DeadAfter K l := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    exact ⟨fun m y hy m' q Q hQ => hK x y (List.rel_of_pairwise_cons hl hy) m m' q Q hQ,
      ih (List.Pairwise.of_cons hl)⟩

/-- **A Pauli branch with faults on larger blocks** (Gottesman, Definition 14.1, Section
14.3.3): if every qubit of `U x m` outside `blk x m` is in `K x m ⊆ D`, and the qubits `K x m`
are dead after every location `x` of `l`, every Pauli branch of `l` with the faults on the qubits
`U x m` is a Pauli operator on the qubits of `D` times a Pauli branch with the faults on the
qubits `blk x m`, reporting the same outcomes. -/
theorem unionBranch_eq {F : Finset (Fin (n + 2))} {blk U : Fin (n + 2) → M → Finset B}
    {K : Fin (n + 2) → M → Set B} {D : Set B}
    (hU : ∀ x m, ∀ i ∈ U x m, i ∉ blk x m → i ∈ K x m) (hK : ∀ x m, K x m ⊆ D) :
    ∀ (l : List (Fin (n + 2))) (m : M) (o : C.OPath l), C.DeadAfter K l →
      ∀ t ∈ C.branchSet F (fun x m => pauliMats (U x m)) l m o,
        ∃ P ∈ (GenPauli.supportedOn D : Subgroup (Pauli B)),
          ∃ t' ∈ C.branchSet F (fun x m => pauliMats (blk x m)) l m o,
            t = Pauli.toMatrix P * t'
  | [], _, _, _, t, ht => ⟨1, one_mem _, t, ht, by rw [map_one, Matrix.one_mul]⟩
  | x :: l, m, o, hd, _, ⟨t, ht, h⟩ => by
    obtain ⟨P, hP, t', ht', rfl⟩ := unionBranch_eq hU hK l _ o.2 hd.2 t ht
    have hT : ∀ x m, ∀ Y ∈ pauliMats (blk x m), ∃ P : Pauli B, Y = Pauli.toMatrix P :=
      fun _ _ _ hY => by
        obtain ⟨P, -, hP⟩ := hY
        exact ⟨P, hP.symm⟩
    rcases h with ⟨hx, Y, hY, q, rfl⟩ | ⟨hx, rfl⟩
    · obtain ⟨Py, hPy, rfl⟩ := hY
      obtain ⟨Pk, hPk, hPb⟩ := exists_split_supportedOn (hU x m) hPy
      obtain ⟨Q', hQ', h'⟩ := branch_mul_toMatrix hT l _ o.2 (hd.1 m) t' ht' Pk hPk
      refine ⟨P * Q', mul_mem hP (GenPauli.supportedOn_mono (hK x m) hQ'),
        t' * (Pauli.toMatrix (Pk⁻¹ * Py) * C.gate x m q),
        ⟨t', ht', Or.inl ⟨hx, _, ⟨Pk⁻¹ * Py, hPb, rfl⟩, q, rfl⟩⟩, ?_⟩
      have hY : Pauli.toMatrix Py = Pauli.toMatrix Pk * Pauli.toMatrix (Pk⁻¹ * Py) := by
        rw [← map_mul, mul_inv_cancel_left]
      rw [hY, map_mul Pauli.toMatrix P Q']
      calc Pauli.toMatrix P * t' *
            (Pauli.toMatrix Pk * Pauli.toMatrix (Pk⁻¹ * Py) * C.gate x m q)
          = Pauli.toMatrix P * (t' * Pauli.toMatrix Pk) *
              (Pauli.toMatrix (Pk⁻¹ * Py) * C.gate x m q) := by
            simp only [Matrix.mul_assoc]
        _ = Pauli.toMatrix P * Pauli.toMatrix Q' *
              (t' * (Pauli.toMatrix (Pk⁻¹ * Py) * C.gate x m q)) := by
            rw [h']
            simp only [Matrix.mul_assoc]
    · exact ⟨P, hP, t' * C.gate x m o.1, ⟨t', ht', Or.inr ⟨hx, rfl⟩⟩, by
        rw [Matrix.mul_assoc]⟩

namespace ViewRealization

variable {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  {blk U : Fin (n + 2) → M → Finset B} {K : Fin (n + 2) → M → Set B} {D : Set B}

/-- **Kraus-form correctness with faults on larger blocks** (Gottesman, Section 14.3.3,
Definition 14.1): for a realization of Definition 14.1 whose locations act on the qubits
`U x m`, confined to `F`, if a linear map `f` sends `(P t) ⊗ E` to `g o ⊗ Z` for every Pauli
branch `t` with the faults on the qubits `blk x m` reporting `o` and every Pauli operator `P` on
the dead qubits `D`, it sends the operator of every path to `g` of its outcomes times some `Z`. -/
theorem exists_kron_of_deadBranch (r : C.ViewRealization R univ)
    (hr : r.Meets F (C.idealCond R) (C.regCondM U R)) (hgate : C.GateLocalM U)
    (hU : ∀ x m, ∀ i ∈ U x m, i ∉ blk x m → i ∈ K x m) (hK : ∀ x m, K x m ⊆ D)
    {l : List (Fin (n + 2))} {m : M} (hd : C.DeadAfter K l) {A S : Type}
    (f : Matrix ((B → F2) × R) ((B → F2) × R) ℂ →ₗ[ℂ] Matrix (A × S) (A × S) ℂ)
    (g : C.OPath l → Matrix A A ℂ)
    (h : ∀ o, ∀ t ∈ C.branchSet F (fun x m => pauliMats (blk x m)) l m o,
      ∀ P ∈ (GenPauli.supportedOn D : Subgroup (Pauli B)), ∀ E : Matrix R R ℂ,
        ∃ Z, f ((Pauli.toMatrix P * t) ⊗ₖ E) = g o ⊗ₖ Z)
    (p : r.PIdx l) : ∃ Z, f (r.pOp l m p) = g (r.pOut l m p) ⊗ₖ Z :=
  r.exists_kron_of_pauliBranch hr hgate f g (fun o t ht E => by
    obtain ⟨P, hP, t', ht', rfl⟩ := unionBranch_eq hU hK l m o hd t ht
    exact h o t' ht' P hP E) p

/-- **A linear identity with faults on larger blocks** (Gottesman, Section 14.3.3): if a linear
map vanishes on `(P t) ⊗ E` for every Pauli branch `t` with the faults on the qubits `blk x m`
and every Pauli operator `P` on the dead qubits, it vanishes on the operator of every path of
every realization of Definition 14.1 whose locations act on the qubits `U x m`, confined to
`F`. -/
theorem map_pOp_eq_zero_of_deadBranch (r : C.ViewRealization R univ)
    (hr : r.Meets F (C.idealCond R) (C.regCondM U R)) (hgate : C.GateLocalM U)
    (hU : ∀ x m, ∀ i ∈ U x m, i ∉ blk x m → i ∈ K x m) (hK : ∀ x m, K x m ⊆ D)
    {l : List (Fin (n + 2))} {m : M} (hd : C.DeadAfter K l) {V : Type} [AddCommGroup V]
    [Module ℂ V] (f : Matrix ((B → F2) × R) ((B → F2) × R) ℂ →ₗ[ℂ] V)
    (h : ∀ o, ∀ t ∈ C.branchSet F (fun x m => pauliMats (blk x m)) l m o,
      ∀ P ∈ (GenPauli.supportedOn D : Subgroup (Pauli B)), ∀ E : Matrix R R ℂ,
        f ((Pauli.toMatrix P * t) ⊗ₖ E) = 0)
    (p : r.PIdx l) : f (r.pOp l m p) = 0 :=
  r.map_pOp_eq_zero_of_pauliBranch hr hgate f (fun o t ht E => by
    obtain ⟨P, hP, t', ht', rfl⟩ := unionBranch_eq hU hK l m o hd t ht
    exact h o t' ht' P hP E) p

end ViewRealization

end CMCircuit

end HilbertStrip
