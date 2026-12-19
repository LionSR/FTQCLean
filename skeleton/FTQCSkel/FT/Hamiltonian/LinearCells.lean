/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivThreshold

/-!
# The number of locations of the circuit of a word arranged in time steps

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (a circuit is
arranged in time steps and its waits are locations), Theorem 10.4 and Theorem 15.5 (p. 309):
the overhead of a fault-tolerant simulation is measured against the number `T` of locations of
the simulated circuit.

The circuit of a word of `k` gates on `m` qubits is the level `0` of its scheduled tower with no
round of distillation (`QHam.wlev gl 0 0`): the Clifford circuit with feed-forward of the word on
its register, one ancilla per gate and the magic states of its `T` gates, one location per time
step, with a wait on every qubit at every step between its first and its last location. This
file counts its waits from below: the ancilla of a gate waits during the gadgets of the gates
before it, and a qubit of the register waits during the final measurements before its own. So
the circuit has at least `(k + 2 m)² / 12` locations.

## Main definitions

* `QHam.wcirc gl`: the circuit of a word before its waits are added.
* `QHam.IsWaitAt D y q`: the location `y` leaves the qubit `q` waiting.

## Main statements

* `QHam.card_le_card_wcell_seqTime`: a family of waiting cells of a circuit with one location
  per time step.
* `QHam.isWaitAt_gadLoc_ancQ`, `QHam.isWaitAt_measLoc_regQ`: the waits of the ancillas and of the
  register.
* `QHam.card_wcell_wlev_zero_ge`: the waiting cells of the circuit of a word.
* `QHam.sq_le_card_wlev_zero`: `(k + 2 m)² ≤ 12 |L|` for the circuit of a word.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower ATower MTower MInj DistillTower CDist MagicRealize

/-- The sequential schedule is injective. -/
theorem seqTime_injective {Out : Type} (D : STower.Circuit Out) :
    Function.Injective (seqTime D) := fun l _ h =>
  (List.idxOf_inj (D.complete l)).mp h

/-- **The location `y` leaves the qubit `q` waiting** in a circuit with one location per time
step: `y` does not act on `q`, a location acting on `q` is performed before `y` and another
after it. -/
def IsWaitAt {Out : Type} (D : STower.Circuit Out) (y : D.L) (q : D.Q) : Prop :=
  (∃ x ∈ D.prog, q ∈ opSupp x.2 ∧ seqTime D x.1 < seqTime D y) ∧
    (∃ z ∈ D.prog, q ∈ opSupp z.2 ∧ seqTime D y < seqTime D z.1) ∧
    ∀ w ∈ D.prog, w.1 = y → q ∉ opSupp w.2

/-- **A family of waiting cells of a circuit with one location per time step.** If the location
`y i` leaves the qubit `q i` waiting for every `i` and the pairs `(y i, q i)` are distinct, the
circuit has at least as many waiting cells as there are indices. -/
theorem card_le_card_wcell_seqTime {Out : Type} (D : STower.Circuit Out) {I : Type} [Fintype I]
    (y : I → D.L) (q : I → D.Q) (hinj : Function.Injective fun i => (y i, q i))
    (h : ∀ i, IsWaitAt D (y i) (q i)) :
    Fintype.card I ≤ Fintype.card (WCell D.prog (seqTime D)) := by
  refine Fintype.card_le_of_injective (fun i => ⟨(⟨seqTime D (y i), lt_wsteps _ _⟩, q i), ?_, ?_⟩)
    fun i i' hii => hinj ?_
  · obtain ⟨⟨x, hx, hq, hlt⟩, ⟨z, hz, hq', hlt'⟩, -⟩ := h i
    exact ⟨⟨x, hx, hq, hlt.le⟩, z, hz, hq', hlt'.le⟩
  · rintro ⟨w, hw, hτ, hq⟩
    exact (h i).2.2 w hw (seqTime_injective D hτ) hq
  · have h1 := congrArg (fun c : WCell D.prog (seqTime D) => (c.val.1 : ℕ)) hii
    have h2 := congrArg (fun c : WCell D.prog (seqTime D) => c.val.2) hii
    exact Prod.ext (seqTime_injective D h1) h2

section Words

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The circuit of a word before its waits are added**: the Clifford circuit with
feed-forward of the word on its register, one ancilla per gate and one magic state per `T` gate,
with no round of distillation. -/
noncomputable abbrev wcirc (gl : List (RGate ι)) :
    STower.Circuit ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth 0)).C.L → Bool) :=
  (jlevel0 (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth 0))).B

/-- The location `j` of the gadget of the gate `i` of a word. -/
def gadLoc (gl : List (RGate ι)) (i : Fin gl.length) (j : Fin 3) : (wcirc gl).L :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))

/-- The final measurement of the qubit `q` of the register. -/
def measLoc (gl : List (RGate ι)) (q : ι) : (wcirc gl).L :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))

/-- The ancilla of the gate `i` of a word: the magic state of a `T` gate, an idle qubit
otherwise. -/
def ancQ (gl : List (RGate ι)) (i : Fin gl.length) : (wcirc gl).Q :=
  Sum.inl (Sum.inr i)

/-- The qubit `q` of the register. -/
def regQ (gl : List (RGate ι)) (q : ι) : (wcirc gl).Q :=
  Sum.inl (Sum.inl q)

-- SKEL unit=g15.lo_cells size=M route=before: wait or preparation of ancQ; after: gadLoc gl i 1
/-- **The ancilla of a gate waits during the gadgets of the gates before it**: it is prepared,
or present as a magic state, before the first gadget, and the second location of its own gadget
acts on it. -/
theorem isWaitAt_gadLoc_ancQ (gl : List (RGate ι)) {i' i : Fin gl.length} (h : i' < i)
    (j : Fin 3) : IsWaitAt (wcirc gl) (gadLoc gl i' j) (ancQ gl i) := by
  sorry

-- SKEL unit=g15.lo_cells size=M route=before: the preparation of q; after: measLoc gl q
/-- **A qubit of the register waits during the final measurements performed before its own.** -/
theorem isWaitAt_measLoc_regQ (gl : List (RGate ι)) {q' q : ι}
    (h : seqTime (wcirc gl) (measLoc gl q') < seqTime (wcirc gl) (measLoc gl q)) :
    IsWaitAt (wcirc gl) (measLoc gl q') (regQ gl q) := by
  sorry

-- SKEL unit=g15.lo_cells size=M route=card_le_card_wcell_seqTime on the ordered pairs, see unit
/-- **The waits of the circuit of a word**: the circuit of a word of `k` gates on `m` qubits,
one location per time step, has at least `(k (k - 1) + m (m - 1)) / 2` waiting cells. -/
theorem card_wcell_wlev_zero_ge (gl : List (RGate ι)) :
    gl.length * (gl.length - 1) + Fintype.card ι * (Fintype.card ι - 1) ≤
      2 * Fintype.card (WCell (wcirc gl).prog (seqTime (wcirc gl))) := by
  sorry

/-- The circuit of a word of `k` gates on `m` qubits has its `4 k + 2 m` locations of the
consumer, a wait on every magic state, and its waiting cells. -/
theorem card_wlev_zero (gl : List (RGate ι)) :
    Fintype.card (wlev gl 0 0).B.L = 4 * gl.length + 2 * Fintype.card ι +
      Fintype.card (TIdx gl.get) +
      Fintype.card (WCell (wcirc gl).prog (seqTime (wcirc gl))) := by
  have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth 0)).C.L =
      4 * gl.length + 2 * Fintype.card ι + Fintype.card (TIdx gl.get) := by
    have hL0 : Fintype.card (Fac.depth 0).L = 0 := Fintype.card_eq_zero_iff.mpr ⟨Empty.elim⟩
    rw [card_compW, card_ccirc_L, card_Lv_depth, hL0]
    ring
  rw [← h]
  exact Fintype.card_sum

/-- **The circuit of a word has at least `(k + 2 m)² / 12` locations**, `k` the number of gates
and `m` the number of qubits: with one location per time step, the ancillas of the gates and the
qubits of the register wait. -/
theorem sq_le_card_wlev_zero (gl : List (RGate ι)) :
    (gl.length + 2 * Fintype.card ι) ^ 2 ≤ 12 * Fintype.card (wlev gl 0 0).B.L := by
  have h1 := card_wcell_wlev_zero_ge gl
  rw [card_wlev_zero]
  set k := gl.length
  set m := Fintype.card ι
  have hsq : ∀ n : ℕ, n * n ≤ n * (n - 1) + n := fun n => by
    cases n with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel]; nlinarith
  have hk := hsq k
  have hm := hsq m
  nlinarith [sq_nonneg (k : ℤ), Nat.zero_le (k * m)]

/-- The circuit of a word of `k` gates on `m` qubits has at least `k + 2 m` locations. -/
theorem le_card_wlev_zero (gl : List (RGate ι)) :
    gl.length + 2 * Fintype.card ι ≤ Fintype.card (wlev gl 0 0).B.L := by
  rw [card_wlev_zero]
  omega

end Words

end QHam
