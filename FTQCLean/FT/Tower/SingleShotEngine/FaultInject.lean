/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Fault
import FTQCLean.FT.Tower.Unencode.Supply
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Prep

/-!
# The injected errors of a fault pattern

For the physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`), the
injected flips `Spec.injE` of a fault pattern are the injected errors (`CircuitMemory.pairInjX`,
`CircuitMemory.pairInjZ`) of the faults of the injection waits of the pairs, placed along the
placements of the engine (`TeleChain.pl` for the ancilla pairs of the gates, `initPl` at the
rounds `TeleChain.initRound` for the initial pairs; Gottesman `arXiv:1310.2984v3`, §§6–7).

## Main statements

* `SingleShotBlocks.Phys.Spec.injPl`: the placement of pair `c`, with `injPl_castAdd` and
  `injPl_natAdd` identifying it with the placements of the engine.
* `SingleShotBlocks.Phys.Spec.injE_false_eq`, `injE_true_eq`: the injected flips of the two
  pictures.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §6 (gates).
-/

open Finset CSSTower ConstantOverheadCircuit CircuitMemory

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ) (F : E.Lab → Fault)

theorem pairRound_lt (c : Fin (Nt + Ni)) : E.pairRound c < T := by
  rcases E.pairRound_cases c with ⟨k, -, h, -⟩ | ⟨j, -, h, -⟩
  · rw [h]
    exact (E.chain.round k).isLt
  · rw [h]
    exact (E.chain.initRound E.init_le j).isLt

/-- **The placement of pair `c`**: its two halves on the qubits of its two blocks, at the engine
index `0` of its round. -/
def injPl {C : Type} (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T :=
  .inl ((Sum.elim (fun _ => E.pairFst c) (fun _ => E.pairSnd c) o, Sum.elim id id o), 0,
    ⟨E.pairRound c, E.pairRound_lt c⟩)

theorem injPl_castAdd {C : Type} (k : Fin Nt) :
    E.injPl (C := C) (Fin.castAdd Ni k) = E.chain.pl k := by
  funext o
  simp [injPl, TeleChain.pl, pairFst, pairSnd, pairRound, TeleChain.round]

theorem injPl_natAdd {C : Type} (j : Fin Ni) :
    E.injPl (C := C) (Fin.natAdd Nt j) =
      initPl (E.chain.initRound E.init_le) E.init₁ E.init₂ j := by
  funext o
  simp [injPl, initPl, pairFst, pairSnd, pairRound, TeleChain.initRound]

/-- **The placements of the pairs are those of the engine.** -/
theorem injPl_eq_append {C : Type} :
    E.injPl (C := C) = Fin.append (fun k => E.chain.pl k)
      (initPl (E.chain.initRound E.init_le) E.init₁ E.init₂) := by
  funext c
  induction c using Fin.addCases with
  | left k => rw [injPl_castAdd, Fin.append_left]
  | right j => rw [injPl_natAdd, Fin.append_right]

/-- **The Pauli error of the injection of pair `c`**, in the coordinates of `pairSymp`: the
first-qubit parts of the faults of its injection waits, `X` and `Z`. -/
def injVec (c : Fin (Nt + Ni)) : (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2 :=
  fun y => Sum.elim (fun o => F2.ofBool (F (E.lI c o)).1.1.1) (fun o => F2.ofBool (F (E.lI c
    o)).2.1.1)
    ((Equiv.sumSumSumComm Q Q Q Q).symm y)

theorem injVec_xCoord (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    E.injVec F c (xCoord o) = F2.ofBool (F (E.lI c o)).1.1.1 := by
  rw [injVec, xCoord, Equiv.symm_apply_apply]
  rfl

theorem injVec_zCoord (c : Fin (Nt + Ni)) (o : Q ⊕ Q) :
    E.injVec F c (zCoord o) = F2.ofBool (F (E.lI c o)).2.1.1 := by
  rw [injVec, zCoord, Equiv.symm_apply_apply]
  rfl

/-- A function of the qubits of a pair summed over the qubits placed at one engine location. -/
theorem sum_injPl {C : Type} [DecidableEq C] (c : Fin (Nt + Ni)) (g : Q ⊕ Q → F2)
    (e : ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T) :
    ∑ o with E.injPl c o = e, g o =
      match e with
      | .inl ((i, q), k, t) => if (k : ℕ) = 0 then
          (if E.pairRound c = t then (if E.pairFst c = i then g (.inl q) else 0) +
            (if E.pairSnd c = i then g (.inr q) else 0) else 0) else 0
      | .inr _ => 0 := by
  rcases e with ⟨⟨i, q⟩, k, t⟩ | e
  · rw [sum_filter, Fintype.sum_sum_type]
    simp only [injPl, Sum.elim_inl, Sum.elim_inr, id, Sum.inl.injEq, Prod.mk.injEq]
    by_cases hk : (k : ℕ) = 0
    · obtain rfl : k = 0 := Fin.ext hk
      rw [ite_eq_left hk]
      by_cases ht : E.pairRound c = t
      · rw [ite_eq_left ht]
        have ht' : (⟨E.pairRound c, E.pairRound_lt c⟩ : Fin T) = t := Fin.ext ht
        simp only [ht', and_true]
        congr 1 <;> split_ifs with h <;> simp [h, eq_comm]
      · rw [ite_eq_right ht, sum_eq_zero, sum_eq_zero, add_zero] <;>
          exact fun o _ => ite_eq_right fun h => ht (congrArg Fin.val h.2.2)
    · rw [ite_eq_right hk, sum_eq_zero, sum_eq_zero, add_zero] <;>
        exact fun o _ => ite_eq_right fun h => hk (by rw [← h.2.1]; rfl)
  · simp [injPl]

/-- **The injected `X` flips are the injected `X` errors of the pairs** along their placements
(Gottesman `arXiv:1310.2984v3`, §6). -/
theorem injE_false_eq {C : Type} [DecidableEq C] :
    E.injE (C := C) false F = ∑ c, pairInjX (E.injPl c) (E.injVec F c) := by
  funext e
  rw [Finset.sum_apply]
  simp only [pairInjX, injVec_xCoord, E.sum_injPl]
  rcases e with ⟨⟨i, q⟩, k, t⟩ | e
  · simp only [injE, injFlip, pfl, Bool.cond_false]
    split_ifs with hk
    · rfl
    · simp
  · simp [injE]

/-- **The injected `Z` flips are the injected `Z` errors of the pairs** along their placements
(Gottesman `arXiv:1310.2984v3`, §6). -/
theorem injE_true_eq {C : Type} [DecidableEq C] :
    E.injE (C := C) true F = ∑ c, pairInjZ (E.injPl c) (E.injVec F c) := by
  funext e
  rw [Finset.sum_apply]
  simp only [pairInjZ, injVec_zCoord, E.sum_injPl]
  rcases e with ⟨⟨i, q⟩, k, t⟩ | e
  · simp only [injE, injFlip, pfl, Bool.cond_true]
    split_ifs with hk
    · rfl
    · simp
  · simp [injE]

end SingleShotBlocks.Phys.Spec
