/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedDead

/-!
# The qubits that a switch may act on, over all the attempts

In the circuit with classical control of a circuit with selected attempts
(`CSSTower.SelectCircuit.routedCM`), a switch acts on its slot qubit `s` and on the qubit at the
position of `s` in the chosen attempt (`CSSTower.SelectCircuit.routedBlk`). This file takes the
qubits of a location over **every attempt of every choice made before it**, whatever the
records (`CSSTower.SelectCircuit.candBlk`): the qubits of the location of `D`, and at a switch
its slot qubit and the qubits at the position of the slot qubit in every attempt. This set is
read off the program and the choices alone, so a later level sees every attempt of a switch as
one of its qubits, whether or not some record chooses it. It contains the qubits over all the
records (`CSSTower.SelectCircuit.unionBlk`), so the noise of Definition 14.1 on the circuit is
realized in the noise of these constant blocks
(`CSSTower.SelectCircuit.noisyEnvAnyM_realizedIn_cand`). The class is larger; it is used only
inside the proof of the threshold.

## Main definitions

* `CSSTower.SelectCircuit.candMoves`: the pairs of a slot qubit and a qubit at its position in
  an attempt, over all the attempts, moved into a location.
* `CSSTower.SelectCircuit.candBlk`: the qubits of a location over all the attempts.

## Main statements

* `CSSTower.SelectCircuit.routedBlk_subset_candBlk`, `CSSTower.SelectCircuit.gateLocal_candBlk`.
* `CSSTower.SelectCircuit.noisyEnvAnyM_realizedIn_cand`: **the noise of Definition 14.1 on the
  circuit with classical control is realized in the noise of the constant blocks `candBlk`.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 14.1; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset

namespace CSSTower

namespace SelectCircuit

open BitTower HilbertStrip HilbertStrip.CMCircuit

variable {Out : Type} (D : SelectCircuit Out) (h2 : 2 ≤ D.prog.length)

/-- The pairs of a slot qubit of a choice made after a location and the qubit at its position,
over all the attempts of the choices made after the location. -/
def allMovesAt (x : D.L × Op D.Q) : List (D.Q × D.Q) :=
  (D.sel x.1).flatMap fun g => (List.finRange (g.N + 1)).flatMap fun i => g.slot.zip (g.blk i)

/-- **The moves into the location `j` over all the attempts**: the pairs of a slot qubit of a
choice whose next use after the choice is `j`, and the qubit at its position in some attempt. -/
def candMoves (j : D.L) : List (D.Q × D.Q) :=
  D.prog.flatMap fun x =>
    (D.allMovesAt x).filter fun p => nextUse (skel D.prog) x.1 p.1 = some j

theorem mem_allMovesAt {x : D.L × Op D.Q} {p : D.Q × D.Q} :
    p ∈ D.allMovesAt x ↔ ∃ g ∈ D.sel x.1, ∃ i, p ∈ g.slot.zip (g.blk i) := by
  simp [allMovesAt]

theorem mem_candMoves {j : D.L} {p : D.Q × D.Q} :
    p ∈ D.candMoves j ↔
      ∃ x ∈ D.prog, p ∈ D.allMovesAt x ∧ nextUse (skel D.prog) x.1 p.1 = some j := by
  simp only [candMoves, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]

/-- The moves at fixed choices are among the moves over all the attempts. -/
theorem movesAt_subset_allMovesAt (c : Choice D.Q D.L) (x : D.L × Op D.Q) :
    D.movesAt c x ⊆ D.allMovesAt x := by
  intro p hp
  obtain ⟨g, hg, hpg⟩ := List.mem_flatMap.mp hp
  exact (D.mem_allMovesAt).2 ⟨g, hg, c g, hpg⟩

/-- The moves into a location at fixed choices are among its moves over all the attempts. -/
theorem movesInto_subset_candMoves (c : Choice D.Q D.L) (j : D.L) :
    D.movesInto c j ⊆ D.candMoves j := by
  intro p hp
  obtain ⟨x, hx, hpm, hn⟩ := mem_movesInto.mp hp
  exact (D.mem_candMoves).2 ⟨x, hx, D.movesAt_subset_allMovesAt c x hpm, hn⟩

/-- **The qubits of a location over all the attempts**: the qubits of the location of `D`, and
the two qubits of every move into it over all the attempts. -/
def candBlk (j : Fin (D.prog.length - 2 + 2)) : Finset D.Q :=
  (D.locAt h2 j).2.supp.toFinset ∪
    ((D.candMoves (D.locAt h2 j).1).flatMap fun p => [p.1, p.2]).toFinset

theorem mem_candBlk {j : Fin (D.prog.length - 2 + 2)} {q : D.Q} :
    q ∈ D.candBlk h2 j ↔ q ∈ (D.locAt h2 j).2.supp ∨
      ∃ p ∈ D.candMoves (D.locAt h2 j).1, q = p.1 ∨ q = p.2 := by
  simp [candBlk]

/-- The qubits of the exchange of a switch at fixed choices are among the qubits of the location
over all the attempts. -/
theorem switchBlk_subset_candBlk (c : Choice D.Q D.L) (j : Fin (D.prog.length - 2 + 2)) :
    D.switchBlk c (D.locAt h2 j).1 ⊆ D.candBlk h2 j := by
  unfold switchBlk
  split
  · rename_i p hp
    have hm : p ∈ D.candMoves (D.locAt h2 j).1 :=
      D.movesInto_subset_candMoves c _ (List.mem_of_head? hp)
    intro q hq
    rw [mem_insert, mem_singleton] at hq
    exact (D.mem_candBlk h2).2 (Or.inr ⟨p, hm, hq⟩)
  · exact empty_subset _

/-- **The qubits of a location at a record are among its qubits over all the attempts.** -/
theorem routedBlk_subset_candBlk (j : Fin (D.prog.length - 2 + 2)) (m : D.L → Bool) :
    D.routedBlk h2 j m ⊆ D.candBlk h2 j := by
  refine union_subset (fun q hq => (D.mem_candBlk h2).2 (Or.inl (List.mem_toFinset.1 hq))) ?_
  exact D.switchBlk_subset_candBlk h2 _ j

/-- The qubits of a location over all the records are among its qubits over all the attempts. -/
theorem unionBlk_subset_candBlk (j : Fin (D.prog.length - 2 + 2)) :
    D.unionBlk h2 j ⊆ D.candBlk h2 j :=
  biUnion_subset.2 fun m _ => D.routedBlk_subset_candBlk h2 j m

/-- **The locations act on their qubits over all the attempts.** -/
theorem gateLocal_candBlk : (D.routedCM h2).GateLocal (D.candBlk h2) :=
  (D.gateLocalM_routedCM h2).gateLocal (D.routedBlk_subset_candBlk h2)

variable [Fintype Out] [DecidableEq Out]

/-- **The noise of Definition 14.1 with environment blocks `En` on the circuit with classical
control is realized in the noise of the constant blocks `candBlk`** with the same environment
blocks. The class of `candBlk` is larger; it is used only inside proofs. -/
theorem noisyEnvAnyM_realizedIn_cand (En : Finset D.Q) :
    ((D.routedCM h2).noisyEnvAnyM (D.routedBlk h2) En).RealizedIn
      ((D.routedCM h2).noisyEnvAny (D.candBlk h2) En) :=
  noisyEnvAnyM_realizedIn_noisyEnvAny (D.routedBlk_subset_candBlk h2) En

end SelectCircuit

end CSSTower
