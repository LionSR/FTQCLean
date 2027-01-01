/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.CSSInputRelabel
import FTQCLean.FT.Tower.SingleShotEngine.Clock.Complete
import FTQCLean.FT.Tower.SingleShotEngine.Clock.InPlace

/-!
# The engine folded onto the qubits of the clock

The names of the engine with the pairs as inputs (`Spec.progJ`) are lifetimes of physical qubits
(`Spec.Name`); `Spec.placeQ outQ` places them on the qubits of the clock, qubit `o` of pair `c` on
the output qubit `outQ c o` of a tower (Gottesman `arXiv:1310.2984v3`, lines 441–449: the data
ends up in the second block of the ancilla), every other name on the qubit of its cell. The map is
not injective on all names, since a cell qubit carries several lifetimes, but it is injective on
the names that the operations of `Spec.progJ` act on (`Spec.injOn_placeQ`), for `outQ` injective:
the names of the pairs go to distinct output qubits, a syndrome ancilla has one lifetime
(`Spec.eq_ancName_of_mem_supp_progJ`), and a qubit of the block register carries only the
lifetime of its initial preparation (`Spec.name_cases_of_mem_progJ`). So every operation of any
order of the program acts on the occupants of its qubits of the clock (`Spec.exists_occOK_placeQ`),
which is what folding the engine onto the clock needs (`CSSInput.recDistI_fold`), and every
folded operation acts on the placed qubits of its names (`Spec.supp_mapOp_placeQ`).

## Main statements

* `SingleShotBlocks.Phys.Spec.injOn_placeQ`
* `SingleShotBlocks.Phys.Spec.exists_occOK_placeQ`
* `SingleShotBlocks.Phys.Spec.supp_mapOp_placeQ`

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, line 113 and lines 441–449.
-/

open Finset CSSTower SingleShotCirc SingleShotSpace

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  (E : Spec B T Nt Ni Q CX CZ) {ιT Out' : Type} {X : ιT → FTQCLean.Tower.Circ Out'}
  (outQ : Fin (Nt + Ni) → Q ⊕ Q → Σ k, (X k).Q)

/-- **The names that the engine acts on have distinct qubits of the clock** (Gottesman
`arXiv:1310.2984v3`, line 113: a fresh qubit is introduced by a preparation): for `outQ`
injective, `Spec.placeQ outQ` is injective on the names that the operations of `Spec.progJ` act
on. -/
theorem injOn_placeQ
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2) :
    Set.InjOn (E.placeQ outQ) {n | ∃ x ∈ E.progJ, n ∈ x.2.supp} := by
  -- a name that is not a name of a pair is fixed by its physical qubit
  have key : ∀ {n n' : E.Name}, (∃ x ∈ E.progJ, n ∈ x.2.supp) → (∃ x ∈ E.progJ, n' ∈ x.2.supp) →
      (∀ c o, n ≠ E.pairName c o) → (∀ c o, n' ≠ E.pairName c o) → n.1 = n'.1 → n = n' := by
    rintro n n' ⟨x, hx, hn⟩ ⟨y, hy, hn'⟩ hnp hnp' he
    rcases E.name_cases_of_mem_progJ hx hn with ⟨c, o, hc⟩ | ⟨⟨t, i, a⟩, ha⟩ | ⟨iq₁, -, rfl⟩
    · exact absurd hc (hnp c o)
    · rw [E.eq_ancName_of_mem_supp_progJ hx hn ha,
        E.eq_ancName_of_mem_supp_progJ hy hn' (he ▸ ha)]
    · rcases E.name_cases_of_mem_progJ hy hn' with ⟨c, o, hc⟩ | ⟨a, ha⟩ | ⟨iq₂, -, rfl⟩
      · exact absurd hc (hnp' c o)
      · rw [ha] at he
        simp at he
      · simp only [Sum.inl.injEq] at he
        rw [he]
  intro n hn n' hn' h
  by_cases hp : ∃ c o, n = E.pairName c o
  · obtain ⟨c, o, rfl⟩ := hp
    exact (E.eq_pairName_of_placeQ_eq outQ hout h.symm).symm
  by_cases hp' : ∃ c o, n' = E.pairName c o
  · obtain ⟨c, o, rfl⟩ := hp'
    exact E.eq_pairName_of_placeQ_eq outQ hout h
  push Not at hp hp'
  exact key hn hn' hp hp' (E.fst_eq_of_placeQ_eq outQ hout h)

-- The qubits of the clock are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **The folded operations act on the placed qubits**: for `outQ` injective, an operation of
`Spec.progJ` folded onto the clock (`QLocal.mapOp (Spec.placeQ outQ)`) acts on the placed qubits
of its names, the qubits on which `Spec.disjoint_placeQ_of_clockTime_eq` and the timeline in
place are stated. -/
theorem supp_mapOp_placeQ [DecidableEq ιT]
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2)
    {x : E.Lab × Op E.Name} (hx : x ∈ E.progJ) :
    (QLocal.mapOp (E.placeQ outQ) x.2).supp = x.2.supp.map (E.placeQ outQ) := by
  rcases x with ⟨l, op⟩
  cases op with
  | cnot a b hab =>
    have hne : E.placeQ outQ a ≠ E.placeQ outQ b := fun h =>
      hab (E.injOn_placeQ outQ hout ⟨_, hx, by simp [Op.supp]⟩ ⟨_, hx, by simp [Op.supp]⟩ h)
    simp [QLocal.mapOp, hne, Op.supp]
  | _ => rfl

-- The qubits of the clock are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Every order of the engine acts on occupants of the clock**: for `outQ` injective and any
order `P` of the program of the engine with the pairs as inputs, there is an occupancy of the
qubits of the clock from which every operation of `P` other than a preparation acts on the
occupants of its qubits (`QLocal.OccOK`) along `Spec.placeQ outQ`. -/
theorem exists_occOK_placeQ [DecidableEq ιT]
    (hout : Function.Injective fun p : Σ _ : Fin (Nt + Ni), Q ⊕ Q => outQ p.1 p.2)
    {P : List (E.labsJ × Op E.Name)} (hP : E.circProgJ.Perm P) :
    ∃ o, QLocal.OccOK (E.placeQ outQ) o P := by
  refine QLocal.occOK_of_injOn ((E.injOn_placeQ outQ hout).mono ?_)
  rintro n ⟨x, hx, hn⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 (hP.mem_iff.2 hx)
  exact ⟨y, hy, hn⟩

end SingleShotBlocks.Phys.Spec
