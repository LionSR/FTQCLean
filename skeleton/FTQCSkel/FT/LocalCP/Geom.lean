/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LocalCP.Sched

/-!
# Every level of the tower on two lines has nearest-neighbour gates

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): with qubits on two lines and gates between nearest neighbours
only, concatenated protocols still work, the blocks of a level sitting side by side and the
transversal gates done by moving qubits next to each other.

A scheduled circuit with sites is **placed on two lines** (`LSpec.Placed`) when

1. every `CNOT` acts on neighbours of two lines (`LadderAdj`), and
2. two distinct qubits are never at the same site while both are in use (`QSpec.Live`): a site
   holds one qubit at a time; after the last location of a qubit, or before a preparation that
   resets it, the site may be used by another qubit.

Every level of the tower on two lines is placed if the level `0` is (`placed_ltower`), and the
level `0` of a circuit whose qubits are at distinct columns, with lanes long enough for its
`CNOT`s, is placed (`placed_lbase`).

The second condition is what makes the qubits of a level physical qubits at fixed sites: a qubit
of the circuit is a physical qubit between a preparation and the last location before the next
preparation; the lane ancillas of a walk are prepared at its start and are free after it.

## Main definitions

* `QSpec.Live`: the steps at which a qubit is in use.
* `LSpec.Placed`: nearest-neighbour `CNOT`s and one qubit in use per site.

## Main statements

* `mqIdx_lt`, `mqIdx_injective`, `sIdx_injective`: the columns of a level are distinct.
* `QSpec.ladderAdj_lconv`: the `CNOT`s of the conversion act on neighbours when the lanes are
  long enough.
* `QSpec.live_of_live_wfill`: wait locations do not extend the steps a qubit is in use.
* `placed_lbase`, `LSpec.placed_next`, `placed_ltower`: every level is placed on two lines.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

/-- `mqIdx` takes the values `0, …, 48`. -/
theorem mqIdx_lt (x : MQ) : mqIdx x < 49 := by
  rcases x with ⟨a, b⟩ | ⟨c, d, e⟩
  · have := a.isLt
    have := b.isLt
    simp only [mqIdx]
    omega
  · have := c.isLt
    have := d.isLt
    have := e.isLt
    simp only [mqIdx]
    omega

/-- The qubits of a block have distinct indices. -/
theorem mqIdx_injective : Function.Injective mqIdx := by
  rintro (⟨a, b⟩ | ⟨c, d, e⟩) (⟨a', b'⟩ | ⟨c', d', e'⟩) h <;> simp only [mqIdx] at h
  · have := a.isLt; have := b.isLt; have := a'.isLt; have := b'.isLt
    rw [show a = a' from Fin.ext (by omega), show b = b' from Fin.ext (by omega)]
  · have := a.isLt; have := b.isLt
    omega
  · have := a'.isLt; have := b'.isLt
    omega
  · have := c.isLt; have := d.isLt; have := e.isLt
    have := c'.isLt; have := d'.isLt; have := e'.isLt
    rw [show c = c' from Fin.ext (by omega), show d = d' from Fin.ext (by omega),
      show e = e' from Fin.ext (by omega)]

/-- Distinct sites have distinct numbers. -/
theorem sIdx_injective : Function.Injective sIdx := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  unfold sIdx at h
  cases b <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
  · rw [show a = c by omega]
  · omega
  · omega
  · rw [show a = c by omega]

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The qubit `q` is in use at the step `t`**: `t` lies between the steps of two locations on
`q`, no location between them (the second included) resetting `q`. -/
def Live (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (q : Q) (t : ℕ) : Prop :=
  ∃ i j, i ≤ j ∧ q ∈ A.blk i ∧ q ∈ A.blk j ∧ τ i ≤ t ∧ t ≤ τ j ∧
    ∀ k, i < k → k ≤ j → q ∈ A.blk k → ¬ (A.kind k).IsReset

-- SKEL unit=g15.lcp_geom size=M route=cases on the location; walk: consecutive path sites
/-- **The `CNOT`s of the conversion act on neighbours of two lines** when every lane is long
enough for the walk it carries: the `SWAP`s join a data qubit to the first ancilla of its lane
(same column) and consecutive ancillas (neighbouring columns of the top line); the `CNOT` of a
walk joins the last ancilla, above `a`, to `a`. -/
theorem ladderAdj_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    (hR : ∀ j a b, A.kind j = .cx a b → walkDist col a b + 1 ≤ R) (y : Fin (A.ln col R + 2))
    (x x' : LQ Q R) (hy : (A.lconv col R).kind y = .cx x x') :
    LadderAdj (lsite col x) (lsite col x') := by
  sorry

-- SKEL unit=g15.lcp_geom size=M route=waits sit between prev and their location, not after a reset
/-- **Wait locations do not extend the use of a qubit**: a qubit in use at a step of the filled
circuit is in use at that step of the circuit. -/
theorem live_of_live_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) {q : Q}
    {t : ℕ} (hl : (A.wfill τ).Live (A.wtime τ) q t) : A.Live τ q t := by
  sorry

end QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **A scheduled circuit placed on two lines** (Section 15.2.2): every `CNOT` acts on
neighbours, and two distinct qubits in use at the same step are at distinct sites. -/
def LSpec.Placed (T : LSpec Q Out) : Prop :=
  (∀ j q q', T.spec.kind j = .cx q q' → LadderAdj (T.site q) (T.site q')) ∧
    ∀ q q' t, q ≠ q' → T.spec.Live T.time q t → T.spec.Live T.time q' t → T.site q ≠ T.site q'

-- SKEL unit=g15.lcp_geom size=M route=ladderAdj_lconv; distinct columns; one block per step
/-- **The level `0` is placed on two lines**: the qubits of `A` at distinct columns, lanes long
enough for its `CNOT`s, one location of `A` at a time. -/
theorem placed_lbase {n : ℕ} (A : QSpec Q n Out) (col : Q → ℕ) (hcol : Function.Injective col)
    (R : ℕ) (hR : ∀ j a b, A.kind j = .cx a b → walkDist col a b + 1 ≤ R) :
    (lbase A col R).Placed := by
  sorry

-- SKEL unit=g15.lcp_geom size=L route=(i) dist ≤ 146; (ii) phases and live projection
/-- **One level keeps the circuit placed on two lines.** `CNOT`s: the qubits of a segment are
blocks of neighbouring sites, so the columns of a compiled `CNOT` differ by at most `146` and the
lanes of `147` ancillas suffice. Sites: a compiled data qubit in use is in a block of a qubit in
use at the level below (resets of the level below reset the whole block); a lane ancilla is in
use within one walk only; walks run at the same time belong to segments of the same phase, whose
sites are three apart at the level below, so that their columns do not meet. -/
theorem LSpec.placed_next {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) (hP : T.Placed) : T.next.Placed := by
  sorry

/-- **Every level of the tower on two lines is placed on two lines**, if the level `0` is. -/
theorem placed_ltower {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) (hP : T.Placed) : ∀ k, (ltower T k).Placed
  | 0 => hP
  | k + 1 => LSpec.placed_next (isSched_ltower hS k) (isFull_ltower hS hF k)
      (placed_ltower hS hF hP k)

end MemTower

end HilbertMB
