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

/-! ### The locations of a block -/

/-- Consecutive entries of a list without repetition are distinct. -/
theorem ne_of_mem_zip_tail {α : Type*} {l : List α} (hl : l.Nodup) {x : α × α}
    (hx : x ∈ l.zip l.tail) : x.1 ≠ x.2 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    cases l with
    | nil => simp at hx
    | cons b l =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rintro (h : a = b)
        exact (List.nodup_cons.1 hl).1 (h ▸ List.mem_cons_self)
      · exact ih hl.of_cons hx

/-- The qubits of the path of a walk belong to its data qubit `b`. -/
theorem fst_of_mem_walkPath {d : Bool} {k : ℕ} {b : Q} {x : LQ Q R}
    (hx : x ∈ walkPath R d k b) : x.1 = b := by
  simp only [walkPath, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨i, -, rfl⟩ <;> rfl

/-- The path of a walk passes through no qubit twice. -/
theorem nodup_walkPath (d : Bool) (k : ℕ) (b : Q) : (walkPath R d k b).Nodup := by
  refine List.nodup_cons.2 ⟨by simp, List.Nodup.map (fun i j h => ?_)
    ((List.nodup_finRange R).filter _)⟩
  simpa using h

/-- **The locations of a walk** from `a` to `b`: preparations of qubits of `b`, `CNOT`s between
two distinct qubits of `b`, and the `CNOT` from `(a, none)` to a qubit of `b`. -/
theorem walkKs_cases {col : Q → ℕ} {a b : Q} {x : QK (LQ Q R)} (hx : x ∈ walkKs col R a b) :
    (∃ y : LQ Q R, y.1 = b ∧ x = .prep y) ∨
      (∃ y y' : LQ Q R, y.1 = b ∧ y'.1 = b ∧ y ≠ y' ∧ x = .cx y y') ∨
      ∃ y : LQ Q R, y.1 = b ∧ x = .cx (a, none) y := by
  unfold walkKs at hx
  generalize hp : walkPath R (decide (col b < col a)) (walkDist col a b + 1) b = p at hx
  have hb : ∀ y ∈ p, y.1 = b := fun y hy => fst_of_mem_walkPath (hp ▸ hy)
  have hswap : ∀ e ∈ p.zip p.tail, x ∈ swapKs e.1 e.2 →
      ∃ y y' : LQ Q R, y.1 = b ∧ y'.1 = b ∧ y ≠ y' ∧ x = .cx y y' := by
    rintro ⟨e₁, e₂⟩ he hxe
    have h1 := hb _ (List.of_mem_zip he).1
    have h2 := hb _ (List.mem_of_mem_tail (List.of_mem_zip he).2)
    have hne := ne_of_mem_zip_tail (hp ▸ nodup_walkPath _ _ _) he
    simp only [swapKs, List.mem_cons, List.not_mem_nil, or_false] at hxe
    rcases hxe with rfl | rfl | rfl
    · exact ⟨_, _, h1, h2, hne, rfl⟩
    · exact ⟨_, _, h2, h1, Ne.symm hne, rfl⟩
    · exact ⟨_, _, h1, h2, hne, rfl⟩
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_reverse,
    List.mem_singleton] at hx
  rcases hx with ((⟨y, hy, rfl⟩ | ⟨e, he, hxe⟩) | rfl) | ⟨e, he, hxe⟩
  · exact Or.inl ⟨y, hb y (List.mem_of_mem_tail hy), rfl⟩
  · exact Or.inr (Or.inl (hswap e he hxe))
  · refine Or.inr (Or.inr ⟨_, ?_, rfl⟩)
    cases h : p.getLast? with
    | none => rfl
    | some y => exact hb y (List.mem_of_getLast? h)
  · exact Or.inr (Or.inl (hswap e he hxe))

/-- **A walk has `7 min (walkDist col a b + 1) R + 1 ≤ 7 R + 1` locations.** -/
theorem length_walkKs_le (col : Q → ℕ) (R : ℕ) (a b : Q) :
    (walkKs col R a b).length ≤ 7 * R + 1 := by
  have h : (walkLanes R (walkDist col a b + 1)).length ≤ R :=
    (List.length_filter_le _ _).trans (List.length_finRange).le
  simp only [walkKs, walkPath, swapKs, List.length_append, List.length_map, List.tail_cons,
    List.length_flatMap, List.length_zip, List.length_cons, List.length_reverse,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- **The locations of a block are valid** if the location is. -/
theorem valid_of_mem_lblock {col : Q → ℕ} {a : QK Q} (ha : a.Valid) {x : QK (LQ Q R)}
    (hx : x ∈ lblock col R a) : x.Valid := by
  cases a with
  | cx a b =>
    rcases walkKs_cases hx with ⟨y, -, rfl⟩ | ⟨y, y', -, -, hne, rfl⟩ | ⟨y, hy, rfl⟩
    · exact QK.valid_prep _
    · exact QK.valid_cx hne
    · refine QK.valid_cx fun h => ha.ne ?_
      subst hy
      exact congrArg Prod.fst h
  | _ =>
    obtain rfl := List.mem_singleton.1 hx
    intro _ _ e
    cases e

/-- **A location of a block is an injection exactly when the location is one.** -/
theorem isInj_iff_of_mem_lblock {col : Q → ℕ} {a : QK Q} {x : QK (LQ Q R)}
    (hx : x ∈ lblock col R a) : x.IsInj ↔ a.IsInj := by
  cases a with
  | cx a b =>
    refine iff_of_false ?_ id
    rcases walkKs_cases hx with ⟨y, -, rfl⟩ | ⟨y, y', -, -, -, rfl⟩ | ⟨y, -, rfl⟩ <;> exact id
  | _ =>
    obtain rfl := List.mem_singleton.1 hx
    exact Iff.rfl

/-- The block of an injection is the lifted injection alone. -/
theorem length_lblock_of_isInj (col : Q → ℕ) {a : QK Q} (ha : a.IsInj) :
    (lblock col R a).length = 1 := by
  cases a <;> first | rfl | exact ha.elim

/-- **A block has at most `7 R + 1` locations.** -/
theorem length_lblock_le (col : Q → ℕ) (R : ℕ) (a : QK Q) :
    (lblock col R a).length ≤ 7 * R + 1 := by
  cases a with
  | cx a b => exact length_walkKs_le col R a b
  | _ => exact Nat.le_add_left 1 (7 * R)

/-- The qubits of a lifted location, in order: the data qubits of the location. -/
theorem qs_lift (a : QK Q) : (QK.lift R a).qs = a.qs.map fun q => (q, none) := by
  cases a <;> rfl

/-- The locations of the prefix are preparations of lane qubits. -/
theorem exists_of_mem_lanePrefix [Fintype Q] {x : QK (LQ Q R)} (hx : x ∈ lanePrefix Q R) :
    ∃ q l, x = .prep (q, some l) := by
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  exact ⟨z.1, z.2, rfl⟩

/-- Every lane qubit is prepared in the prefix. -/
theorem prep_mem_lanePrefix [Fintype Q] (q : Q) (l : Lane R) :
    QK.prep (q, some l) ∈ lanePrefix Q R :=
  List.mem_map.2 ⟨(q, l), Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩

/-- The prefix prepares every lane qubit once. -/
theorem nodup_lanePrefix [Fintype Q] : (lanePrefix Q R).Nodup :=
  (Finset.nodup_toList _).map fun z z' h => by
    simp only [QK.prep.injEq, Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2

section Supp

variable [DecidableEq Q]

/-- **A walk from `a` to `b` acts on `(b, none)`**: in its first `SWAP`, or in its `CNOT` when the
lane is empty. -/
theorem exists_mem_walkKs_right (col : Q → ℕ) (R : ℕ) (a b : Q) :
    ∃ x ∈ walkKs col R a b, (b, none) ∈ x.supp := by
  unfold walkKs walkPath
  generalize (walkLanes R (walkDist col a b + 1)).map _ = L
  cases L with
  | nil => exact ⟨.cx (a, none) (b, none), by simp, by simp [QK.supp, QK.op, MemEC.QOp.supp]⟩
  | cons y L =>
    exact ⟨.cx (b, none) y, by simp [swapKs], by simp [QK.supp, QK.op, MemEC.QOp.supp]⟩

/-- **A walk from `a` to `b` acts on `(a, none)`**, in its `CNOT`. -/
theorem exists_mem_walkKs_left (col : Q → ℕ) (R : ℕ) (a b : Q) :
    ∃ x ∈ walkKs col R a b, (a, none) ∈ x.supp :=
  ⟨.cx (a, none) ((walkPath R (decide (col b < col a)) (walkDist col a b + 1) b).getLast?.getD
    (b, none)), by simp [walkKs], by simp [QK.supp, QK.op, MemEC.QOp.supp]⟩

/-- **The qubits of a block** belong to the data qubits of its location. -/
theorem fst_mem_supp_of_mem_lblock {col : Q → ℕ} {a : QK Q} {x : QK (LQ Q R)}
    (hx : x ∈ lblock col R a) {z : LQ Q R} (hz : z ∈ x.supp) : z.1 ∈ a.supp := by
  rw [← QK.mem_qs] at hz ⊢
  cases a with
  | cx a b =>
    simp only [QK.qs, List.mem_cons, List.not_mem_nil, or_false]
    rcases walkKs_cases hx with ⟨y, hy, rfl⟩ | ⟨y, y', hy, hy', -, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      simp only [QK.qs, List.mem_cons, List.not_mem_nil, or_false] at hz
    · exact Or.inr (hz ▸ hy)
    · rcases hz with rfl | rfl
      · exact Or.inr hy
      · exact Or.inr hy'
    · rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hy
  | _ =>
    obtain rfl := List.mem_singleton.1 hx
    rw [qs_lift] at hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    exact hq

/-- **Every qubit of a location is acted on by its block**, as a data qubit. -/
theorem exists_mem_lblock_supp (col : Q → ℕ) (R : ℕ) {a : QK Q} {q : Q} (hq : q ∈ a.supp) :
    ∃ x ∈ lblock col R a, (q, none) ∈ x.supp := by
  cases a with
  | cx a b =>
    rw [← QK.mem_qs] at hq
    simp only [QK.qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact exists_mem_walkKs_left col R q b
    · exact exists_mem_walkKs_right col R a q
  | _ =>
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [← QK.mem_qs, qs_lift]
    exact List.mem_map_of_mem (QK.mem_qs.2 hq)

end Supp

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

/-- **The concatenation of blocks is ordered lexicographically**: by block, then within the
block. -/
theorem finSigmaFinEquiv_lt_iff {m : ℕ} {f : Fin m → ℕ} {p p' : Σ i : Fin m, Fin (f i)} :
    finSigmaFinEquiv p < finSigmaFinEquiv p' ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2.val < p'.2.val := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ k (h : k < m), g k = f ⟨k, h⟩ :=
    ⟨fun k => if h : k < m then f ⟨k, h⟩ else 0, fun k h => by simp [h]⟩
  have hval : ∀ q : Σ i : Fin m, Fin (f i),
      (finSigmaFinEquiv q : ℕ) = ∑ k ∈ range q.1.val, g k + q.2.val := by
    intro q
    rw [finSigmaFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (hg k (k.isLt.trans q.1.isLt)).symm
  have hle : ∀ {j j' : Fin m}, j < j' → ∑ k ∈ range j.val, g k + f j ≤ ∑ k ∈ range j'.val, g k := by
    intro j j' h
    rw [← hg j j.isLt, ← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (range_subset_range.2 h)
  rw [Fin.lt_def, hval, hval]
  obtain ⟨j, t⟩ := p
  obtain ⟨j', t'⟩ := p'
  simp only
  have ht := t.isLt
  have ht' := t'.isLt
  rcases lt_trichotomy j j' with h | rfl | h
  · have := hle h
    simp only [h, true_or, iff_true]
    omega
  · simp
  · have := hle h
    simp only [h.ne', false_and, or_false]
    exact ⟨by omega, fun h' => absurd h' (lt_asymm h)⟩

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

/-- **The locations of the blocks are valid**: their `CNOT`s act on distinct qubits. -/
theorem valid_lblockI (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (i : Fin (n + 3)) :
    ∀ a ∈ A.lblockI col R i, a.Valid := by
  intro a ha
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, rfl⟩ := exists_of_mem_lanePrefix ha
    exact QK.valid_prep _
  | succ j => exact valid_of_mem_lblock (A.valid j) ha

/-- The input of the converted circuit is a unit vector. -/
theorem lInput_norm {ψ : (Q → F2) → ℂ} (h : star ψ ⬝ᵥ ψ = 1) :
    star (lInput (R := R) ψ) ⬝ᵥ lInput (R := R) ψ = 1 := by
  have hx : ∀ x : LQ Q R → F2, star (lInput (R := R) ψ x) * lInput ψ x =
      if ∀ q (l : Lane R), x (q, some l) = 0 then star (ψ (lres x)) * ψ (lres x) else 0 := by
    intro x
    unfold lInput
    split_ifs <;> simp
  rw [← h]
  simp only [dotProduct, Pi.star_apply, hx]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' lres (fun m x => x.2.elim (m x.1) fun _ => 0) (by simp)
    (fun m _ => by simp) (fun x hx => ?_) (fun m _ => rfl) (fun _ _ => rfl)
  funext ⟨q, o⟩
  cases o with
  | none => rfl
  | some l => exact ((Finset.mem_filter.1 hx).2 q l).symm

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

/-- **The order of the converted circuit**: the prefix, then the blocks in order, each block in
its own order. -/
theorem lEq_lt_iff (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    {p p' : Σ i : Fin (n + 3), Fin (A.lblockI col R i).length} :
    A.lEq col R p < A.lEq col R p' ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2.val < p'.2.val := by
  rw [← finSigmaFinEquiv_lt_iff, Fin.lt_def, Fin.lt_def]
  simp only [lEq, Equiv.trans_apply, finCongr_apply, Fin.val_cast]

/-- A location of the block `i` of the converted circuit is a location of that block. -/
theorem lconv_kind_mem (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    (p : Σ i : Fin (n + 3), Fin (A.lblockI col R i).length) :
    (A.lconv col R).kind (A.lEq col R p) ∈ A.lblockI col R p.1 := by
  obtain ⟨i, t⟩ := p
  rw [lconv_kind]
  exact List.getElem_mem _

/-- A location of the block of `j` is a location of `lblock col R (A.kind j)`. -/
theorem lconv_kind_mem_succ (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (j : Fin (n + 2))
    (t : Fin (A.lblockI col R j.succ).length) :
    (A.lconv col R).kind (A.lEq col R ⟨j.succ, t⟩) ∈ lblock col R (A.kind j) :=
  A.lconv_kind_mem col R ⟨j.succ, t⟩

/-- A location of the prefix prepares a lane qubit. -/
theorem lconv_kind_zero (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    (t : Fin (A.lblockI col R 0).length) :
    ∃ q l, (A.lconv col R).kind (A.lEq col R ⟨0, t⟩) = .prep (q, some l) :=
  exists_of_mem_lanePrefix (A.lconv_kind_mem col R ⟨0, t⟩)

/-- **The locations of the block `i`** come from the location `j` of `A` exactly when
`i = j.succ`. -/
theorem lpar_lEq_eq_some_iff (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {i : Fin (n + 3)}
    {t : Fin (A.lblockI col R i).length} {j : Fin (n + 2)} :
    A.lpar col R (A.lEq col R ⟨i, t⟩) = some j ↔ i = j.succ := by
  simp only [lpar, Equiv.symm_apply_apply]
  cases i using Fin.cases with
  | zero => simp [Fin.succ_ne_zero j |>.symm]
  | succ i => simp

/-- The locations of the block of `j` come from `j`. -/
theorem lpar_lEq_succ (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (j : Fin (n + 2))
    (t : Fin (A.lblockI col R j.succ).length) : A.lpar col R (A.lEq col R ⟨j.succ, t⟩) = some j :=
  (A.lpar_lEq_eq_some_iff col R).2 rfl

/-- **The qubits of a block** are the data qubits of the location and the lanes of its
qubits; those of a preparation of the prefix are one lane qubit. -/
theorem fst_mem_blk_of_lpar (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    {y : Fin (A.ln col R + 2)} {j : Fin (n + 2)} (hy : A.lpar col R y = some j) {x : LQ Q R}
    (hx : x ∈ (A.lconv col R).blk y) : x.1 ∈ A.blk j := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.lEq col R).surjective y
  obtain rfl := (A.lpar_lEq_eq_some_iff col R).1 hy
  exact fst_mem_supp_of_mem_lblock (A.lconv_kind_mem_succ col R j t) hx

/-- **The converted circuit resets every qubit before using it**, if `A` does: every lane qubit
is prepared in the prefix, and the first block acting on `(q, none)` is the lifted first reset of
`q`. -/
theorem resetFirst_lconv {A : QSpec Q n Out} (h : A.ResetFirst) (col : Q → ℕ) (R : ℕ) :
    (A.lconv col R).ResetFirst := by
  rintro ⟨q, _ | l⟩
  · obtain ⟨j, hj, hpre⟩ := h q
    have hlen : 0 < (A.lblockI col R j.succ).length := length_lblock_pos col R (A.kind j)
    refine ⟨A.lEq col R ⟨j.succ, ⟨0, hlen⟩⟩, ?_, fun y hy hq => ?_⟩
    · have hm := A.lconv_kind_mem_succ col R j ⟨0, hlen⟩
      rcases hj with hj | hj <;> rw [hj] at hm <;> rw [List.mem_singleton.1 hm]
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨⟨i, t⟩, rfl⟩ := (A.lEq col R).surjective y
    rcases (A.lEq_lt_iff col R).1 hy with hi | ⟨-, ht⟩
    · cases i using Fin.cases with
      | zero =>
        obtain ⟨q', l', he⟩ := A.lconv_kind_zero col R t
        change (q, none) ∈ ((A.lconv col R).kind _).supp at hq
        rw [he] at hq
        simp [QK.supp, QK.op, MemEC.QOp.supp] at hq
      | succ i =>
        exact hpre i (Fin.succ_lt_succ_iff.1 hi)
          (fst_mem_supp_of_mem_lblock (A.lconv_kind_mem_succ col R i t) hq)
    · exact absurd ht (Nat.not_lt_zero _)
  · have hm : QK.prep (q, some l) ∈ A.lblockI col R 0 := prep_mem_lanePrefix q l
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.1 hm
    refine ⟨A.lEq col R ⟨0, ⟨t, ht⟩⟩, Or.inl (by rw [lconv_kind]; exact he), fun y hy hq => ?_⟩
    obtain ⟨⟨i, t'⟩, rfl⟩ := (A.lEq col R).surjective y
    rcases (A.lEq_lt_iff col R).1 hy with hi | ⟨rfl, ht'⟩
    · exact absurd hi (Fin.not_lt_zero _)
    · obtain ⟨q', l', he'⟩ := A.lconv_kind_zero col R t'
      change (q, some l) ∈ ((A.lconv col R).kind _).supp at hq
      rw [he'] at hq
      simp only [QK.supp, QK.op, MemEC.QOp.supp, Finset.mem_singleton] at hq
      rw [lconv_kind, ← hq, ← he] at he'
      have := ((show (A.lblockI col R 0).Nodup from nodup_lanePrefix).getElem_inj_iff).1 he'
      simp only at ht'
      omega

/-- **A location of `A` stands for at most `7 R + 1` locations** of the converted circuit. -/
theorem card_lpar_le (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (j : Fin (n + 2)) :
    (univ.filter fun y => A.lpar col R y = some j).card ≤ 7 * R + 1 := by
  have hinj : Function.Injective fun t : Fin (A.lblockI col R j.succ).length =>
      A.lEq col R ⟨j.succ, t⟩ := fun _ _ h => by simpa using (A.lEq col R).injective h
  calc #(univ.filter fun y => A.lpar col R y = some j) ≤ #(univ.map ⟨_, hinj⟩) := by
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨⟨i, t⟩, rfl⟩ := (A.lEq col R).surjective y
        obtain rfl := (A.lpar_lEq_eq_some_iff col R).1 (Finset.mem_filter.1 hy).2
        exact Finset.mem_map_of_mem _ (Finset.mem_univ t)
    _ = (lblock col R (A.kind j)).length := by rw [card_map, card_univ, Fintype.card_fin]; rfl
    _ ≤ 7 * R + 1 := length_lblock_le col R _

/-- **The injections of the converted circuit are those of `A`**, each the only location of its
block. -/
theorem lpar_of_isInj (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (y : Fin (A.ln col R + 2))
    (hy : ((A.lconv col R).kind y).IsInj) :
    ∃ j, A.lpar col R y = some j ∧ (A.kind j).IsInj ∧
      ∀ y', A.lpar col R y' = some j → y' = y := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.lEq col R).surjective y
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, he⟩ := A.lconv_kind_zero col R t
    rw [he] at hy
    exact hy.elim
  | succ j =>
    have hj := (isInj_iff_of_mem_lblock (A.lconv_kind_mem_succ col R j t)).1 hy
    refine ⟨j, A.lpar_lEq_succ col R j t, hj, fun y' hy' => ?_⟩
    obtain ⟨⟨i', t'⟩, rfl⟩ := (A.lEq col R).surjective y'
    obtain rfl := (A.lpar_lEq_eq_some_iff col R).1 hy'
    have h1 : (A.lblockI col R j.succ).length = 1 := length_lblock_of_isInj col hj
    rw [show t' = t from Fin.ext (by have := t.isLt; have := t'.isLt; omega)]

/-- **The block of an injection of `A` is an injection.** -/
theorem isInj_of_lpar (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (y : Fin (A.ln col R + 2))
    {j : Fin (n + 2)} (hy : A.lpar col R y = some j) (hj : (A.kind j).IsInj) :
    ((A.lconv col R).kind y).IsInj := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.lEq col R).surjective y
  obtain rfl := (A.lpar_lEq_eq_some_iff col R).1 hy
  exact (isInj_iff_of_mem_lblock (A.lconv_kind_mem_succ col R j t)).2 hj

/-- **Every block acts on the data qubits of its location.** -/
theorem exists_lpar_mem_blk (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {j : Fin (n + 2)}
    {q : Q} (hq : q ∈ A.blk j) :
    ∃ y, A.lpar col R y = some j ∧ (q, none) ∈ (A.lconv col R).blk y := by
  obtain ⟨x, hx, hqx⟩ := exists_mem_lblock_supp col R hq
  change x ∈ A.lblockI col R j.succ at hx
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hx
  refine ⟨A.lEq col R ⟨j.succ, ⟨t, ht⟩⟩, A.lpar_lEq_succ col R j _, ?_⟩
  change (q, none) ∈ ((A.lconv col R).kind _).supp
  rw [lconv_kind]
  exact hqx

end QSpec

end MemTower

end HilbertMB
