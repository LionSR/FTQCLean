/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.PreThreshold
import FTQCSkel.FT.Hamiltonian.PreWordShift

/-!
# The Gram form of fault runs with prewaits

In the Hamiltonian model of Definition 15.2 (p. 308) a qubit is coupled to the bath from time
`0`. In the circuit with its prewaits `QHam.pfill D σ T` the coupling of a qubit before its first
location is carried by plain waits, the prewaits, whose faulty operators are arbitrary operators
on the qubit. This file shows that such operators do not change the Gram form of two fault runs
on the records of `D` (Lemma 15.7, p. 312, uses only this form): the Gram form of two fault runs
of the circuit with its prewaits is a finite combination of Gram forms of fault runs of `D` with
faulty operators at the same locations of `D`.

Along a schedule, the operators of the prewaits commute with the earlier locations, so a run of
the circuit with its prewaits is a run of `D` from the input moved by them (`QHam.runF_pfill`).
On an input that is `|0⟩` on the qubits with prewaits, the moved input is a combination of bit
flips of the input on these qubits, which the Gram form absorbs (`QHam.exists_gram_shift`).

## Main definitions

* `QHam.preOp`: the operator of the prewaits of a fault run at a record.

## Main statements

* `QHam.frames_pfill_inl`: the operators at the locations of `D`.
* `QHam.runF_pfill`: a run with prewaits is a run of `D` from the input moved by the prewaits.
* `QHam.exists_gram_pfill`: the Gram form with prewaits is a combination of Gram forms of `D`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  DistillTower

variable {Out : Type}

/-- **The operator of the prewaits** of a fault run of the circuit with its prewaits at the
record `s`: the product of the operators `N c (s c)` of the prewaits `c`, in the order of the
program, the last one first. -/
noncomputable def preOp (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (N : (pfill D σ T).L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (s : (pfill D σ T).L → Bool) : Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  nprod N (pall D.prog σ T) s

/-- **The operators of a fault run with prewaits at the locations of `D`** are those of a fault
run of `D` on the part of the fault path in `D`. -/
theorem frames_pfill_inl (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    {Φ : Finset (pfill D σ T).L}
    {N : (pfill D σ T).L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames (pfill D σ T) Φ) : (fun l => N (Sum.inl l)) ∈ Frames D Φ.toLeft := by
  intro x hx
  have h := hN (Sum.inl x.1, x.2) (mem_pprog.mpr (Or.inl ⟨x, hx, rfl⟩))
  exact ⟨fun hx' => h.1 fun h' => hx' (mem_toLeft.mpr h'), fun hx' => h.2 (mem_toLeft.mp hx')⟩

-- SKEL unit=g15.pw_gram size=M route=runF_cfgOf_apply; nprod along sortP of a scheduled program
/-- **A fault run with prewaits is a fault run of `D` from the input moved by the prewaits.**
Let `σ` be a schedule of the program of `D`. At the configuration `p`, the fault run of the
circuit with its prewaits from the input `φ` is the fault run of `D`, with the operators of the
locations of `D`, from the input `preOp D σ T N p.1 *ᵥ φ`, at the record of the cells of `D`. -/
theorem runF_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) (φ : (D.Q → F2) → ℂ) {Φ : Finset (pfill D σ T).L}
    {N : (pfill D σ T).L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames (pfill D σ T) Φ) (p : Cfg (pfill D σ T).L D.Q) :
    runF (cfgOf φ) (pfill D σ T).prog N p =
      runF (cfgOf (preOp D σ T N p.1 *ᵥ φ)) D.prog (fun l => N (Sum.inl l))
        (fun l => p.1 (Sum.inl l), p.2) := by
  sorry

-- SKEL unit=g15.pw_gram size=M route=runF_pfill, expand the moved inputs, exists_gram_shift
/-- **The Gram form of two fault runs with prewaits is a combination of Gram forms of `D`**
(the prewaits in Lemma 15.7). Let `σ` be a schedule of the program of `D`, let the locations
of `D` act on prepared qubits, the qubits `S` prepared initially having no prewait (`S ⊆ T`),
and let the input `φ` be `|0⟩` on every qubit outside `T`. For two fault runs of the circuit with its prewaits from `φ`, on the fault paths
`Φ` and `Φ'`, there are finitely many constants `c i` and fault runs of `D` on the parts
`Φ.toLeft`, `Φ'.toLeft` of the fault paths in `D` such that the Gram form of the two runs on
the records of `D` is `∑ i, c i` times the Gram form of the `i`-th runs of `D` from `φ`. -/
theorem exists_gram_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (hσ : IsSched D.prog σ) {S : Set D.Q} (hST : S ⊆ T) (hD : PrepFirstH D.gates S D.prog)
    (φ : (D.Q → F2) → ℂ) (hφ : ∀ q ∉ T, ZeroAt φ q) {Φ Φ' : Finset (pfill D σ T).L}
    {N N' : (pfill D σ T).L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames (pfill D σ T) Φ) (hN' : N' ∈ Frames (pfill D σ T) Φ') :
    ∃ (m : ℕ) (c : Fin m → ℂ)
      (N₁ N₂ : Fin m → D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      (∀ i, N₁ i ∈ Frames D Φ.toLeft) ∧ (∀ i, N₂ i ∈ Frames D Φ'.toLeft) ∧
      ∀ r : D.L → Bool,
        gramQ (fun p : Cfg (pfill D σ T).L D.Q => regRec D.prog fun l => p.1 (Sum.inl l))
            (runF (cfgOf φ) (pfill D σ T).prog N) (runF (cfgOf φ) (pfill D σ T).prog N') r =
          ∑ i, c i * gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf φ) D.prog (N₁ i)) (runF (cfgOf φ) D.prog (N₂ i)) r := by
  sorry

end QHam
