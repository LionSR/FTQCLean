/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParSched
import FTQCLean.FT.Assumptions.Architecture

/-!
# Circuits on two lines: moving a qubit along a lane of ancillas

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): a fault-tolerant protocol on qubits arranged on two lines, with
gates between nearest neighbours only. A `CNOT` between two distant data qubits is done by moving
one of them, by `SWAP` gates, next to the other, and back.

This file defines the conversion `QSpec.lconv` of a circuit of the memory model to a circuit in
which every `CNOT` acts on neighbours of two lines (`LadderAdj`):

* the data qubit `q` becomes `(q, none)`, placed at the column `col q` of the bottom line;
* the qubit `q` owns two lanes of `R` ancillas, `(q, some (d, i))`, placed on the top line at the
  column `col q + i` (`d = true`) or `col q - i` (`d = false`);
* a `CNOT` from `a` to `b` becomes the walk `walkKs`: the lane of `b` towards `a` is prepared in
  `|0⟩`, `b` is moved along it by `SWAP`s (three `CNOT`s each) until it sits above `a`, the `CNOT`
  is applied, and `b` is moved back; every other location acts on `(q, none)` as before;
* the circuit starts with a preparation of every lane qubit (`lanePrefix`), so that every qubit is
  reset before it is used (`QSpec.ResetFirst`).

The ancillas belong to the target qubit: the walk for a `CNOT` on `a, b` acts on `a`, `b` and the
lanes of `b` only. This is what makes the conversion a refinement of block-local noise
(`FTQCSkel.FT.LocalCP.WalkReal`): the environment of a lane is part of the environment of its
owner. Ancillas shared between data qubits would let a fault carry quantum information from one
block to another, which no block-local fault of the original circuit can do (compare
`FTQCLean.FT.ExRec.HilbertSharedEnv`).

## Main definitions

* `Lane`, `LQ`, `lres`: the lanes, the qubits of the converted circuit, the restriction of a
  memory to the data slots.
* `QK.lift`, `walkKs`, `lblock`: the block of locations replacing one location.
* `lanePrefix`, `QSpec.lconv`, `QSpec.lpar`, `QSpec.lbad`: the converted circuit, the location of
  the original circuit a location comes from (`none` for the preparations of the prefix), and the
  locations of the original circuit hit by a fault path.
* `lsite`, `LadderAdj`: the sites of the qubits on the two lines, and nearest neighbours.

## Main statements

* `QSpec.valid_lblockI`, `lInput_norm`: the converted circuit is a circuit of the family.
* `QSpec.resetFirst_lconv`: the converted circuit resets every qubit before using it.
* `QSpec.card_lpar_le`, `QSpec.lpar_of_isInj`: a location stands for at most `7 R + 1` locations,
  an injection for itself only.
* `LadderAdj.stripAdj`, `LadderAdj.gridAdj`: the neighbours are those of
  `Geometry.StripAdj` and of the square lattice.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip

/-! ### The qubits and the blocks -/

/-- **A lane of `R` ancillas**: its direction (`true` to the right) and its position. -/
abbrev Lane (R : ℕ) : Type := Bool × Fin R

/-- **The qubits of the converted circuit**: `(q, none)` is the data qubit `q`, `(q, some l)` the
ancilla `l` of the lanes of `q`. -/
abbrev LQ (Q : Type) (R : ℕ) : Type := Q × Option (Lane R)

instance LQ.instDecidableEq (Q : Type) [DecidableEq Q] (R : ℕ) : DecidableEq (LQ Q R) :=
  inferInstanceAs (DecidableEq (Q × Option (Lane R)))

instance LQ.instFintype (Q : Type) [Fintype Q] (R : ℕ) : Fintype (LQ Q R) :=
  inferInstanceAs (Fintype (Q × Option (Lane R)))

instance LQ.instNonempty (Q : Type) [Nonempty Q] (R : ℕ) : Nonempty (LQ Q R) :=
  inferInstanceAs (Nonempty (Q × Option (Lane R)))

instance LQ.instFintypeFun (Q : Type) [Fintype Q] [DecidableEq Q] (R : ℕ) (X : Type)
    [Fintype X] : Fintype (LQ Q R → X) :=
  inferInstanceAs (Fintype (Q × Option (Lane R) → X))

variable {Q : Type} {R : ℕ}

/-- The memory of the original circuit: the slots of the data qubits. -/
def lres (m : LQ Q R → F2) : Q → F2 := fun q => m (q, none)

/-- **A location acting on the data qubits**: the same location on `(q, none)`, its classical
control reading the slots of the data qubits. -/
def QK.lift (R : ℕ) : QK Q → QK (LQ Q R)
  | .prep q => .prep (q, none)
  | .had q => .had (q, none)
  | .cx q q' => .cx (q, none) (q', none)
  | .measZ q => .measZ (q, none)
  | .measX q => .measX (q, none)
  | .pauli q f => .pauli (q, none) fun m => f (lres m)
  | .phase q f => .phase (q, none) fun m => f (lres m)
  | .inj q => .inj (q, none)

/-- The `SWAP` of two qubits as three `CNOT`s. -/
def swapKs {α : Type} (x y : α) : List (QK α) :=
  [.cx x y, .cx y x, .cx x y]

/-- The positions of the lane used by a walk of `k` steps: the first `min k R`. -/
def walkLanes (R k : ℕ) : List (Fin R) :=
  (List.finRange R).filter fun i => i.val < k

/-- **The path of a walk**: the data qubit `b`, then the ancillas of its lane of direction `d`. -/
def walkPath (R : ℕ) (d : Bool) (k : ℕ) (b : Q) : List (LQ Q R) :=
  (b, none) :: (walkLanes R k).map fun i => (b, some (d, i))

/-- The distance between the columns of two qubits. -/
def walkDist (col : Q → ℕ) (a b : Q) : ℕ :=
  if col b < col a then col a - col b else col b - col a

/-- **The walk for a `CNOT` from `a` to `b`** (Section 15.2.2): the lane of `b` towards `a`, of
`walkDist col a b + 1` ancillas (at most `R`), is prepared in `|0⟩`; `b` is moved along it by
`SWAP`s to its last ancilla; the `CNOT` is applied from `(a, none)` to that ancilla; `b` is moved
back by the same `SWAP`s in the reverse order. `7 min (walkDist col a b + 1) R + 1`
locations. -/
def walkKs (col : Q → ℕ) (R : ℕ) (a b : Q) : List (QK (LQ Q R)) :=
  let p := walkPath R (decide (col b < col a)) (walkDist col a b + 1) b
  p.tail.map QK.prep ++ (p.zip p.tail).flatMap (fun x => swapKs x.1 x.2) ++
    [.cx (a, none) (p.getLast?.getD (b, none))] ++
      (p.zip p.tail).reverse.flatMap fun x => swapKs x.1 x.2

/-- **The block of a location**: the walk for a `CNOT`, the lifted location otherwise. -/
def lblock (col : Q → ℕ) (R : ℕ) : QK Q → List (QK (LQ Q R))
  | .prep q => [QK.lift R (.prep q)]
  | .had q => [QK.lift R (.had q)]
  | .cx a b => walkKs col R a b
  | .measZ q => [QK.lift R (.measZ q)]
  | .measX q => [QK.lift R (.measX q)]
  | .pauli q f => [QK.lift R (.pauli q f)]
  | .phase q f => [QK.lift R (.phase q f)]
  | .inj q => [QK.lift R (.inj q)]

/-- **The preparation of every lane qubit**, at the start of the converted circuit. -/
noncomputable def lanePrefix (Q : Type) [Fintype Q] (R : ℕ) : List (QK (LQ Q R)) :=
  (Finset.univ : Finset (Q × Lane R)).toList.map fun x => .prep (x.1, some x.2)

/-- The input of the converted circuit: the input of the original circuit on the data qubits,
the lane qubits in `|0⟩`. -/
noncomputable def lInput [Fintype Q] (ψ : (Q → F2) → ℂ) : (LQ Q R → F2) → ℂ :=
  fun x => if ∀ q (l : Lane R), x (q, some l) = 0 then ψ (lres x) else 0

/-! ### Sites on two lines -/

/-- **Neighbours on two lines**: the two qubits of a column (bottom `false`, top `true`), or
neighbouring columns of the top line. -/
def LadderAdj (u v : ℕ × Bool) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = true ∧ v.2 = true ∧ Geometry.LineAdj u.1 v.1)

/-- **The sites of the qubits of the converted circuit**: the data qubit `q` at the column
`col q` of the bottom line, the ancilla `i` of its lane of direction `d` on the top line, `i`
columns to the right (`d = true`) or to the left of `q`. -/
def lsite (col : Q → ℕ) : LQ Q R → ℕ × Bool
  | (q, none) => (col q, false)
  | (q, some (true, i)) => (col q + i.val, true)
  | (q, some (false, i)) => (col q - i.val, true)

/-- The numbering of the sites of two lines in which neighbours are at distance one or two. -/
def sIdx (u : ℕ × Bool) : ℕ := 2 * u.1 + if u.2 then 1 else 0

/-- **Neighbours on two lines are neighbours of `Geometry.StripAdj`**, in the numbering
`sIdx`. -/
theorem LadderAdj.stripAdj {u v : ℕ × Bool} (h : LadderAdj u v) :
    Geometry.StripAdj (sIdx u) (sIdx v) := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  unfold LadderAdj at h
  unfold Geometry.StripAdj Geometry.LineAdj sIdx
  simp only at h ⊢
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
  · cases u2 <;> cases v2 <;> simp_all
  · unfold Geometry.LineAdj at h
    simp only [↓reduceIte]
    omega

/-- **Neighbours on two lines are neighbours on the square lattice** (a `2 × N` patch, the line
`true` the row `1`). -/
theorem LadderAdj.gridAdj {u v : ℕ × Bool} (h : LadderAdj u v) :
    Geometry.GridAdj (u.1, if u.2 then 1 else 0) (v.1, if v.2 then 1 else 0) := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  unfold LadderAdj at h
  unfold Geometry.GridAdj
  simp only at h ⊢
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
  · cases u2 <;> cases v2 <;> simp_all
  · simp only [↓reduceIte]
    exact Or.inr ⟨trivial, h⟩

/-- Neighbours on two lines are at distance at most two in the numbering `sIdx`. -/
theorem LadderAdj.sIdx_le {u v : ℕ × Bool} (h : LadderAdj u v) :
    sIdx u ≤ sIdx v + 2 ∧ sIdx v ≤ sIdx u + 2 := by
  have := h.stripAdj
  unfold Geometry.StripAdj Geometry.LineAdj at this
  omega

/-! ### The converted circuit -/

namespace QSpec

variable [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The blocks of the converted circuit**, indexed by `Fin (n + 3)`: the prefix `0`, then the
block of the location `j` at `j.succ`. -/
noncomputable def lblockI (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (i : Fin (n + 3)) :
    List (QK (LQ Q R)) :=
  Fin.cases (lanePrefix Q R) (fun j => lblock col R (A.kind j)) i

omit [Fintype Q] [DecidableEq Q] in
/-- A block is not empty. -/
theorem length_lblock_pos (col : Q → ℕ) (R : ℕ) (a : QK Q) : 0 < (lblock col R a).length := by
  cases a <;> simp [lblock, walkKs]

/-- The number of locations of the converted circuit. -/
noncomputable def ltot (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) : ℕ :=
  ∑ i, (A.lblockI col R i).length

theorem two_le_ltot (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) : 2 ≤ A.ltot col R := by
  unfold ltot
  rw [Fin.sum_univ_succ]
  have h : ∑ _j : Fin (n + 2), 1 ≤ ∑ j : Fin (n + 2), (A.lblockI col R j.succ).length :=
    Finset.sum_le_sum fun j _ => length_lblock_pos col R (A.kind j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

/-- The converted circuit has the locations `0, …, ln + 1`. -/
noncomputable def ln (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) : ℕ :=
  A.ltot col R - 2

/-- **The locations of the converted circuit**: the prefix, then the blocks in the order of
the original circuit. -/
noncomputable def lEq (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    (Σ i : Fin (n + 3), Fin (A.lblockI col R i).length) ≃ Fin (A.ln col R + 2) :=
  finSigmaFinEquiv.trans (finCongr (by have := A.two_le_ltot col R; unfold ln ltot at *; omega))

-- SKEL unit=g15.lcp_walk size=S route=cases; lift keeps cx on distinct qubits; walk path Nodup
/-- **The locations of the blocks are valid**: their `CNOT`s act on distinct qubits. -/
theorem valid_lblockI (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (i : Fin (n + 3)) :
    ∀ a ∈ A.lblockI col R i, a.Valid := by
  sorry

-- SKEL unit=g15.lcp_walk size=S route=sum over x with zero lanes, bijection with Q → F2
/-- The input of the converted circuit is a unit vector. -/
theorem lInput_norm {ψ : (Q → F2) → ℂ} (h : star ψ ⬝ᵥ ψ = 1) :
    star (lInput (R := R) ψ) ⬝ᵥ lInput (R := R) ψ = 1 := by
  sorry

/-- **The circuit on two lines** (Section 15.2.2): the preparation of every lane qubit, then for
every location of `A` in order its block (`lblock`). The input of `A` on the data qubits, the
lanes in `|0⟩`; the classical post-processing of `A` on the slots of the data qubits. -/
noncomputable def lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    QSpec (LQ Q R) (A.ln col R) Out where
  kind y := (A.lblockI col R ((A.lEq col R).symm y).1)[((A.lEq col R).symm y).2.val]'
    ((A.lEq col R).symm y).2.isLt
  valid _ := A.valid_lblockI col R _ _ (List.getElem_mem _)
  input := lInput A.input
  input_norm := lInput_norm A.input_norm
  read m σ := A.read (lres m) (lres σ)

/-- **The location of `A` a location of the converted circuit comes from**: `none` for the
preparations of the prefix. -/
noncomputable def lpar (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (y : Fin (A.ln col R + 2)) :
    Option (Fin (n + 2)) :=
  Fin.cases (motive := fun _ => Option (Fin (n + 2))) none some ((A.lEq col R).symm y).1

/-- **The locations of `A` hit by a fault path of the converted circuit.** The faults of the
prefix hit none. -/
noncomputable def lbad (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    (F' : Finset (Fin (A.ln col R + 2))) : Finset (Fin (n + 2)) :=
  univ.filter fun j => ∃ y ∈ F', A.lpar col R y = some j

theorem lconv_kind (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (i : Fin (n + 3))
    (t : Fin (A.lblockI col R i).length) :
    (A.lconv col R).kind (A.lEq col R ⟨i, t⟩) = (A.lblockI col R i)[t.val] := by
  change (A.lblockI col R ((A.lEq col R).symm (A.lEq col R ⟨i, t⟩)).1)[_]'_ = _
  have key : ∀ p : (Σ i : Fin (n + 3), Fin (A.lblockI col R i).length), p = ⟨i, t⟩ →
      (A.lblockI col R p.1)[p.2.val]'p.2.isLt = (A.lblockI col R i)[t.val] := by
    rintro p rfl
    rfl
  exact key _ (Equiv.symm_apply_apply _ _)

-- SKEL unit=g15.lcp_walk size=M route=lanes: prefix preparation; (q,none): lifted first reset
/-- **The converted circuit resets every qubit before using it**, if `A` does: every lane qubit
is prepared in the prefix, and the first block acting on `(q, none)` is the lifted first reset of
`q`. -/
theorem resetFirst_lconv {A : QSpec Q n Out} (h : A.ResetFirst) (col : Q → ℕ) (R : ℕ) :
    (A.lconv col R).ResetFirst := by
  sorry

-- SKEL unit=g15.lcp_walk size=S route=fibre = block j.succ; walk length 7 min k R + 1
/-- **A location of `A` stands for at most `7 R + 1` locations** of the converted circuit. -/
theorem card_lpar_le (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (j : Fin (n + 2)) :
    (univ.filter fun y => A.lpar col R y = some j).card ≤ 7 * R + 1 := by
  sorry

-- SKEL unit=g15.lcp_walk size=S route=an injection lies in a block [lift (inj q)], alone
/-- **The injections of the converted circuit are those of `A`**, each the only location of its
block. -/
theorem lpar_of_isInj (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (y : Fin (A.ln col R + 2))
    (hy : ((A.lconv col R).kind y).IsInj) :
    ∃ j, A.lpar col R y = some j ∧ (A.kind j).IsInj ∧
      ∀ y', A.lpar col R y' = some j → y' = y := by
  sorry

-- SKEL unit=g15.lcp_walk size=S route=the block of an injection is the lifted injection
/-- **The block of an injection of `A` is an injection.** -/
theorem isInj_of_lpar (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (y : Fin (A.ln col R + 2))
    {j : Fin (n + 2)} (hy : A.lpar col R y = some j) (hj : (A.kind j).IsInj) :
    ((A.lconv col R).kind y).IsInj := by
  sorry

-- SKEL unit=g15.lcp_walk size=S route=cases on the block; walk: path of b and (a, none)
/-- **The qubits of a block** are the data qubits of the location and the lanes of its
qubits; those of a preparation of the prefix are one lane qubit. -/
theorem fst_mem_blk_of_lpar (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    {y : Fin (A.ln col R + 2)} {j : Fin (n + 2)} (hy : A.lpar col R y = some j) {x : LQ Q R}
    (hx : x ∈ (A.lconv col R).blk y) : x.1 ∈ A.blk j := by
  sorry

-- SKEL unit=g15.lcp_walk size=S route=lift: itself; walk: core cx has (a,none), first SWAP (b,none)
/-- **Every block acts on the data qubits of its location.** -/
theorem exists_lpar_mem_blk (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {j : Fin (n + 2)}
    {q : Q} (hq : q ∈ A.blk j) :
    ∃ y, A.lpar col R y = some j ∧ (q, none) ∈ (A.lconv col R).blk y := by
  sorry

end QSpec

end MemTower

end HilbertMB
