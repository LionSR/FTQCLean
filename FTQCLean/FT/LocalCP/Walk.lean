/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.Architecture
import FTQCLean.FT.RoutedCP.Realize

/-!
# Two lines: moving a qubit along a lane of ancillas

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): a fault-tolerant protocol on qubits arranged on two lines, with
gates between nearest neighbours only. A `CNOT` between two distant data qubits is done by moving
one of them, by `SWAP` gates, next to the other, and back.

This is the routed circuit `QSpec.rconv` of `FTQCLean.FT.RoutedCP.Route` for the paths
`Routes.lane`:

* the data qubit `q` is `(q, none)`, placed at the column `col q` of the bottom line;
* the qubit `q` owns two lanes of `R` ancillas, `(q, some (d, i))`, placed on the top line at the
  column `col q + i` (`d = true`) or `col q - i` (`d = false`);
* for a `CNOT` from `a` to `b`, the qubit `b` moves along its lane towards `a` until it sits above
  `a`, and back.

The ancillas belong to the target qubit, so that the environment of a lane is part of the
environment of its owner and the conversion is a refinement of block-local noise
(`QSpec.exists_real_lconv`). Ancillas shared between data qubits would let a fault carry quantum
information from one block to another, which no block-local fault of the original circuit can do
(compare `FTQCLean.FT.ExRec.HilbertSharedEnv`).

**Scope restriction (class of noise):** block-local CP faults seeing the selected gate, every qubit
with its own environment, the lanes of a data qubit its own.

## Main definitions

* `lsite`, `LadderAdj`: the sites of the qubits on the two lines, and nearest neighbours.
* `Routes.lane`: the paths along the lanes.
* `QSpec.lconv`, `QSpec.lbad`: the conversion of a circuit to two lines, and the locations of the
  original circuit hit by a fault path.

## Main statements

* `LadderAdj.stripAdj`, `LadderAdj.gridAdj`: the neighbours are those of `Geometry.StripAdj` and of
  the square lattice.
* `QSpec.exists_real_lconv`: faults on the converted circuit are faults on the original circuit.
* `onSites_lane`, `isWalk_lane`: the paths are on distinct sites of the top line, and walks between
  neighbours if the lanes are long enough.
-/

namespace HilbertMB

namespace MemTower

/-! ### Sites on two lines -/

/-- **Neighbours on two lines**: the two qubits of a column (bottom `false`, top `true`), or
neighbouring columns of the top line. -/
def LadderAdj (u v : ℕ × Bool) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = true ∧ v.2 = true ∧ Geometry.LineAdj u.1 v.1)

/-- Neighbours on two lines are a symmetric relation. -/
theorem LadderAdj.symm {u v : ℕ × Bool} (h : LadderAdj u v) : LadderAdj v u := by
  unfold LadderAdj Geometry.LineAdj at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2, h1, h3.symm⟩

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

/-- Distinct sites have distinct numbers. -/
theorem sIdx_injective : Function.Injective sIdx := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  unfold sIdx at h
  cases b <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
  · rw [show a = c by omega]
  · omega
  · omega
  · rw [show a = c by omega]

/-! ### The paths along the lanes -/

variable {Q : Type} {R : ℕ}

/-- **The sites of the qubits of the converted circuit**: the data qubit `q` at the column
`col q` of the bottom line, the ancilla `i` of its lane of direction `d` on the top line, `i`
columns to the right (`d = true`) or to the left of `q`. -/
def lsite (col : Q → ℕ) : LQ Q R → ℕ × Bool
  | (q, none) => (col q, false)
  | (q, some (true, i)) => (col q + i.val, true)
  | (q, some (false, i)) => (col q - i.val, true)

/-- The site of the ancilla `i` of a lane of direction `d`. -/
theorem lsite_some (col : Q → ℕ) (q : Q) (d : Bool) (i : Fin R) :
    lsite col (q, some (d, i)) = (if d then col q + i.val else col q - i.val, true) := by
  cases d <;> rfl

/-- The positions of the lane used by a walk of `k` steps: the first `min k R`. -/
def walkLanes (R k : ℕ) : List (Fin R) :=
  (List.finRange R).filter fun i => i.val < k

/-- The distance between the columns of two qubits. -/
def walkDist (col : Q → ℕ) (a b : Q) : ℕ :=
  (col a - col b) + (col b - col a)

/-- **The paths on two lines** (Section 15.2.2): for a `CNOT` from `a` to `b`, the qubit `b` moves
along the first `walkDist col a b + 1` ancillas (at most `R`) of its lane towards `a`. -/
def Routes.lane (Q : Type) (col : Q → ℕ) (R : ℕ) : Routes Q R R where
  path a b := (walkLanes R (walkDist col a b + 1)).map fun i => (decide (col b < col a), i)
  nodup _ _ := ((List.nodup_finRange R).filter _).map fun _ _ h => (Prod.mk.inj h).2
  length_le _ _ := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans List.length_finRange.le

/-- The positions of the lane used by a walk of `k` steps are `0, …, min k R - 1`, in order. -/
theorem map_val_walkLanes (R k : ℕ) : (walkLanes R k).map Fin.val = List.range (min k R) := by
  induction R with
  | zero => simp [walkLanes]
  | succ R ih =>
    have h : (walkLanes (R + 1) k).map Fin.val = (walkLanes R k).map Fin.val ++
        if R < k then [R] else [] := by
      simp only [walkLanes, List.finRange_succ_last, List.filter_append, List.filter_map,
        List.map_append, List.map_map]
      split_ifs <;> simp_all [Function.comp_def]
    rw [h, ih]
    split_ifs with hR
    · rw [show min k (R + 1) = R + 1 by omega, show min k R = R by omega, List.range_succ]
    · rw [show min k (R + 1) = min k R by omega, List.append_nil]

/-- A walk of `k` steps uses `min k R` positions of its lane. -/
theorem length_walkLanes (R k : ℕ) : (walkLanes R k).length = min k R := by
  rw [← List.length_map (f := Fin.val), map_val_walkLanes, List.length_range]

/-- The position `m` of the lane used by a walk is the ancilla `m`. -/
theorem val_getElem_walkLanes {k m : ℕ} (hm : m < (walkLanes R k).length) :
    ((walkLanes R k)[m]).val = m := by
  have h := congrArg (fun l => l[m]?) (map_val_walkLanes R k)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hm, List.getElem?_range
    (show m < min k R by rwa [← length_walkLanes]), Option.map_some, Option.some.injEq] at h
  exact h

/-- The path of a `CNOT` has `min (walkDist col a b + 1) R + 1` qubits. -/
theorem length_routePath_lane (col : Q → ℕ) (a b : Q) :
    (routePath (Routes.lane Q col R) a b).length = min (walkDist col a b + 1) R + 1 := by
  simp [routePath, Routes.lane, length_walkLanes]

/-- The qubit `m + 1` of a path is the ancilla `m` of the lane. -/
theorem getElem_routePath_lane_succ {col : Q → ℕ} {a b : Q} {p : List (LQ Q R)}
    (hp : routePath (Routes.lane Q col R) a b = p) {m : ℕ} (hm : m + 1 < p.length) :
    ∃ i : Fin R, i.val = m ∧ p[m + 1] = (b, some (decide (col b < col a), i)) := by
  subst hp
  have hm' : m < (walkLanes R (walkDist col a b + 1)).length := by
    simpa [routePath, Routes.lane] using hm
  exact ⟨_, val_getElem_walkLanes hm', by simp [routePath, Routes.lane]⟩

/-- **The qubits of a path**: the data qubit `b` and the first ancillas of its lane towards `a`. -/
theorem mem_routePath_lane {col : Q → ℕ} {a b : Q} {x : LQ Q R} :
    x ∈ routePath (Routes.lane Q col R) a b ↔ x = (b, none) ∨
      ∃ i : Fin R, i.val < walkDist col a b + 1 ∧ x = (b, some (decide (col b < col a), i)) := by
  simp [routePath, Routes.lane, walkLanes, eq_comm]

/-- **The paths are on distinct sites of the top line.** -/
theorem onSites_lane (col : Q → ℕ) : (Routes.lane Q col R).OnSites (lsite col) where
  ne_data := by
    rintro a ⟨q, _ | ⟨d, i⟩⟩ - h q'
    · exact absurd rfl h
    · rw [lsite_some]
      simp [lsite]
  inj := by
    intro a x x' hx hx' h h' he
    rcases mem_routePath_lane.1 hx with hx | ⟨i, hi, hx⟩
    · exact absurd (congrArg Prod.snd hx) h
    rcases mem_routePath_lane.1 hx' with hx' | ⟨i', hi', hx'⟩
    · exact absurd (congrArg Prod.snd hx') h'
    rw [hx, hx', lsite_some, lsite_some, Prod.mk.injEq] at he
    rw [hx, hx']
    have : i = i' := by
      unfold walkDist at hi hi'
      apply Fin.ext
      by_cases hab : col x.1 < col a <;> simp only [hab, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true] at he <;> omega
    rw [this]

/-- **The path of a `CNOT` is a walk between neighbours** ending above the control, if the lane is
long enough. -/
theorem isWalk_lane (col : Q → ℕ) {a b : Q} (h : walkDist col a b + 1 ≤ R) :
    (Routes.lane Q col R).IsWalk (lsite col) LadderAdj a b := by
  have hlen := length_routePath_lane (R := R) col a b
  unfold Routes.IsWalk
  generalize hp : routePath (Routes.lane Q col R) a b = p at hlen
  unfold walkDist at h hlen
  constructor
  · intro e he
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 he
    have hm' : m + 1 < p.length := by
      simp only [List.length_zip, List.length_tail] at hm
      omega
    simp only [List.getElem_zip, List.getElem_tail]
    obtain ⟨i, hi, hpi⟩ := getElem_routePath_lane_succ hp hm'
    rw [hpi, lsite_some]
    cases m with
    | zero =>
      have h0 : p[0] = (b, none) := by subst hp; rfl
      rw [h0]
      left
      refine ⟨?_, by simp [lsite]⟩
      split_ifs <;> simp [lsite, hi]
    | succ m =>
      obtain ⟨i', hi', hpi'⟩ := getElem_routePath_lane_succ hp (m := m) (by omega)
      rw [hpi', lsite_some]
      right
      unfold Geometry.LineAdj
      by_cases hab : col b < col a <;> simp only [hab, decide_true, decide_false,
        ↓reduceIte, Bool.false_eq_true, true_and] <;> omega
  · rw [List.getLast?_eq_getElem?]
    obtain ⟨i, hi, hpi⟩ := getElem_routePath_lane_succ hp
      (m := (col a - col b) + (col b - col a)) (by omega)
    rw [show p.length - 1 = (col a - col b) + (col b - col a) + 1 by omega,
      List.getElem?_eq_getElem (by omega), Option.getD_some, hpi, lsite_some]
    left
    refine ⟨?_, by simp [lsite]⟩
    by_cases hab : col b < col a <;> simp only [hab, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true, lsite] <;> omega

/-- **The qubits of a path sit between the columns of `a` and `b`.** -/
theorem lsite_mem_routePath_le (col : Q → ℕ) {a b : Q} {x : LQ Q R}
    (hx : x ∈ routePath (Routes.lane Q col R) a b) :
    min (col a) (col b) ≤ (lsite col x).1 ∧ (lsite col x).1 ≤ max (col a) (col b) := by
  rcases mem_routePath_lane.1 hx with rfl | ⟨i, hi, rfl⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · unfold walkDist at hi
    rw [lsite_some]
    by_cases hab : col b < col a <;> simp only [hab, decide_true, decide_false, ↓reduceIte,
      Bool.false_eq_true] <;> omega

/-! ### The converted circuit -/

namespace QSpec

variable [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- The converted circuit has the locations `0, …, ln + 1`. -/
noncomputable abbrev ln (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) : ℕ :=
  A.rn (Routes.lane Q col R)

/-- **The conversion of a circuit to two lines** (Section 15.2.2): its `CNOT`s are routed along the
lanes, the qubits at the sites `lsite col`. -/
noncomputable abbrev lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    QSpec (LQ Q R) (A.ln col R) Out :=
  A.rconv (Routes.lane Q col R)

/-- **The locations of the original circuit hit by a fault path** of the converted circuit. -/
noncomputable abbrev lbad (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    (F' : Finset (Fin (A.ln col R + 2))) : Finset (Fin (n + 2)) :=
  A.rbad (Routes.lane Q col R) F'

variable [DecidableEq Out] in
/-- **A realization of the circuit on two lines is a realization of the original circuit**
(Section 15.2.2 as a refinement of block-local noise): the location `j` is the composite of its
block, regrouped by `lregEquiv`; the environment of a block is `LEb R Eb`; its initial state is
the effect of the prefix on the lanes in `|0⟩` and the initial environment. A location of the
original circuit is faulty only if a location of its block is (`lbad`); the faults of the prefix
are absorbed into the initial state.

**Scope restriction (class of noise):** as the module docstring. -/
theorem exists_real_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    {F' : Finset (Fin (A.ln col R + 2))}
    (r : (A.lconv col R).circuit.AnyViewRealization (A.lconv col R).blk F') :
    ∃ r0 : A.circuit.AnyViewRealization A.blk (A.lbad col R F'),
      r0.real.toViewRealization.out = r.real.toViewRealization.out :=
  A.exists_real_rconv _ r

end QSpec

end MemTower

end HilbertMB
