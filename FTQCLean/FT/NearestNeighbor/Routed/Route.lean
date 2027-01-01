/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Schedule.ParSched

/-!
# Circuits with routed gates: moving a qubit along a path of ancillas

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): a fault-tolerant protocol with gates between nearest neighbours
only. A `CNOT` between two distant data qubits is done by moving one of them, by `SWAP` gates, next
to the other, and back. This file defines the conversion `QSpec.rconv` of a circuit of the memory
model for any choice of paths, without a geometry:

* the data qubit `q` becomes `(q, none)` and owns the ancillas `(q, some l)`, `l` in `Lane R`;
* a choice of paths `Routes Q R K` gives for a `CNOT` from `a` to `b` a list of at most `K` distinct
  ancillas of `b`;
* the `CNOT` becomes the block `routeKs`: the ancillas of the path are prepared in `|0⟩`, `b` is
  moved along the path by `SWAP`s (three `CNOT`s each), the `CNOT` is applied from `a` to the end
  of the path, and `b` is moved back; every other location acts on the data qubits as before;
* the circuit starts with a preparation of every ancilla (`lanePrefix`), so that every qubit is
  reset before it is used (`QSpec.ResetFirst`).

The ancillas of a path belong to the target qubit: the block of a `CNOT` on `a, b` acts on `a`, `b`
and the ancillas of `b` only. This is what makes the conversion a refinement of block-local noise
(`FTQCLean.FT.NearestNeighbor.Routed.Realize`): the environment of an ancilla is part of the
environment of its owner. Ancillas shared between data qubits would let a fault carry quantum
information from one block to another, which no block-local fault of the original circuit can do
(compare `FTQCLean.FT.ExRec.SharedEnvironment.HilbertSharedEnv`).

The two geometries are choices of paths: lanes along two lines
(`FTQCLean.FT.NearestNeighbor.TwoLines.Walk`), and paths on the square grid
(`FTQCLean.FT.NearestNeighbor.Routed.GridPaths`).

## Main definitions

* `Lane`, `LQ`, `lres`: the ancillas of a qubit, the qubits of the routed circuit, the restriction
  of a memory to the data slots.
* `Routes`: a choice of paths.
* `Routes.OnSites`, `Routes.IsWalk`: paths on sites, and between neighbouring sites.
* `QK.lift`, `routePath`, `routeKs`, `rblock`: a location on the data qubits, the path of a `CNOT`,
  its block, the block of a location.
* `QSpec.rconv`, `QSpec.rpar`, `QSpec.rbad`: the routed circuit, the location of the original
  circuit a location comes from, and the locations of the original circuit hit by a fault path.

## Main statements

* `QSpec.resetFirst_rconv`: the routed circuit resets every qubit before using it.
* `QSpec.card_rpar_le`, `QSpec.rpar_of_isInj`: a location stands for at most `7 K + 1` locations,
  an injection for itself only.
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

/-- **A choice of paths**: for a `CNOT` from `a` to `b`, the ancillas of `b` along which `b` is
moved, at most `K` distinct ones among the `2 R` ancillas of `b`. -/
structure Routes (Q : Type) (R K : ℕ) where
  /-- The path of the target `b` of a `CNOT` with the control `a`. -/
  path : Q → Q → List (Lane R)
  /-- No ancilla is visited twice. -/
  nodup : ∀ a b, (path a b).Nodup
  /-- A path has at most `K` ancillas. -/
  length_le : ∀ a b, (path a b).length ≤ K

variable {Q : Type} {R K : ℕ}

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

/-- **The path of a `CNOT` from `a` to `b`**: the data qubit `b`, then the ancillas of its path. -/
def routePath (rt : Routes Q R K) (a b : Q) : List (LQ Q R) :=
  (b, none) :: (rt.path a b).map fun l => (b, some l)

/-- **Paths on sites**: an ancilla of a path is not at the site of a data qubit, and distinct
ancillas of a path are at distinct sites. -/
structure Routes.OnSites {S : Type*} (rt : Routes Q R K) (site : LQ Q R → S) : Prop where
  /-- An ancilla of a path is away from the data. -/
  ne_data : ∀ {a : Q} {x : LQ Q R}, x ∈ routePath rt a x.1 → x.2 ≠ none →
    ∀ q, site x ≠ site (q, none)
  /-- Distinct ancillas of a path are at distinct sites. -/
  inj : ∀ {a : Q} {x x' : LQ Q R}, x ∈ routePath rt a x.1 → x' ∈ routePath rt a x.1 →
    x.2 ≠ none → x'.2 ≠ none → site x = site x' → x = x'

/-- **The path of a `CNOT` is a walk**: consecutive qubits of the path are neighbours, and the last
one is a neighbour of the control. -/
def Routes.IsWalk {S : Type*} (rt : Routes Q R K) (site : LQ Q R → S) (Adj : S → S → Prop)
    (a b : Q) : Prop :=
  (∀ e ∈ (routePath rt a b).zip (routePath rt a b).tail, Adj (site e.1) (site e.2)) ∧
    Adj (site (a, none)) (site ((routePath rt a b).getLast?.getD (b, none)))

/-- **The block of a `CNOT` from `a` to `b`** (Section 15.2.2): the path of `b` is prepared in
`|0⟩`; `b` is moved along it by `SWAP`s to its last ancilla; the `CNOT` is applied from
`(a, none)` to that ancilla; `b` is moved back by the same `SWAP`s in the reverse order. -/
def routeKs (rt : Routes Q R K) (a b : Q) : List (QK (LQ Q R)) :=
  let p := routePath rt a b
  p.tail.map QK.prep ++ (p.zip p.tail).flatMap (fun x => swapKs x.1 x.2) ++
    [.cx (a, none) (p.getLast?.getD (b, none))] ++
      (p.zip p.tail).reverse.flatMap fun x => swapKs x.1 x.2

/-- **The block of a location**: the routed gate for a `CNOT`, the lifted location otherwise. -/
def rblock (rt : Routes Q R K) : QK Q → List (QK (LQ Q R))
  | .prep q => [QK.lift R (.prep q)]
  | .had q => [QK.lift R (.had q)]
  | .cx a b => routeKs rt a b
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

/-- The qubits of the path of a `CNOT` belong to its target. -/
theorem fst_of_mem_routePath {rt : Routes Q R K} {a b : Q} {x : LQ Q R}
    (hx : x ∈ routePath rt a b) : x.1 = b := by
  simp only [routePath, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨i, -, rfl⟩ <;> rfl

/-- The path of a `CNOT` passes through no qubit twice. -/
theorem nodup_routePath (rt : Routes Q R K) (a b : Q) : (routePath rt a b).Nodup := by
  refine List.nodup_cons.2 ⟨by simp, (rt.nodup a b).map fun i j h => ?_⟩
  simpa using h

/-- **The locations of a routed gate** from `a` to `b`: preparations of qubits of `b`, `CNOT`s
between two distinct qubits of `b`, and the `CNOT` from `(a, none)` to a qubit of `b`. -/
theorem routeKs_cases {rt : Routes Q R K} {a b : Q} {x : QK (LQ Q R)} (hx : x ∈ routeKs rt a b) :
    (∃ y : LQ Q R, y.1 = b ∧ x = .prep y) ∨
      (∃ y y' : LQ Q R, y.1 = b ∧ y'.1 = b ∧ y ≠ y' ∧ x = .cx y y') ∨
      ∃ y : LQ Q R, y.1 = b ∧ x = .cx (a, none) y := by
  unfold routeKs at hx
  generalize hp : routePath rt a b = p at hx
  have hb : ∀ y ∈ p, y.1 = b := fun y hy => fst_of_mem_routePath (hp ▸ hy)
  have hswap : ∀ e ∈ p.zip p.tail, x ∈ swapKs e.1 e.2 →
      ∃ y y' : LQ Q R, y.1 = b ∧ y'.1 = b ∧ y ≠ y' ∧ x = .cx y y' := by
    rintro ⟨e₁, e₂⟩ he hxe
    have h1 := hb _ (List.of_mem_zip he).1
    have h2 := hb _ (List.mem_of_mem_tail (List.of_mem_zip he).2)
    have hne := ne_of_mem_zip_tail (hp ▸ nodup_routePath _ _ _) he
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

/-- **The block of a `CNOT` has at most `7 K + 1` locations.** -/
theorem length_routeKs_le (rt : Routes Q R K) (a b : Q) :
    (routeKs rt a b).length ≤ 7 * K + 1 := by
  have h := rt.length_le a b
  simp only [routeKs, routePath, swapKs, List.length_append, List.length_map, List.tail_cons,
    List.length_flatMap, List.length_zip, List.length_cons, List.length_reverse,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- **The locations of a block are valid** if the location is. -/
theorem valid_of_mem_rblock {rt : Routes Q R K} {a : QK Q} (ha : a.Valid) {x : QK (LQ Q R)}
    (hx : x ∈ rblock rt a) : x.Valid := by
  cases a with
  | cx a b =>
    rcases routeKs_cases hx with ⟨y, -, rfl⟩ | ⟨y, y', -, -, hne, rfl⟩ | ⟨y, hy, rfl⟩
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
theorem isInj_iff_of_mem_rblock {rt : Routes Q R K} {a : QK Q} {x : QK (LQ Q R)}
    (hx : x ∈ rblock rt a) : x.IsInj ↔ a.IsInj := by
  cases a with
  | cx a b =>
    refine iff_of_false ?_ id
    rcases routeKs_cases hx with ⟨y, -, rfl⟩ | ⟨y, y', -, -, -, rfl⟩ | ⟨y, -, rfl⟩ <;> exact id
  | _ =>
    obtain rfl := List.mem_singleton.1 hx
    exact Iff.rfl

/-- The block of an injection is the lifted injection alone. -/
theorem length_rblock_of_isInj (rt : Routes Q R K) {a : QK Q} (ha : a.IsInj) :
    (rblock rt a).length = 1 := by
  cases a <;> first | rfl | exact ha.elim

/-- **A block has at most `7 K + 1` locations.** -/
theorem length_rblock_le (rt : Routes Q R K) (a : QK Q) :
    (rblock rt a).length ≤ 7 * K + 1 := by
  cases a with
  | cx a b => exact length_routeKs_le rt a b
  | _ => exact Nat.le_add_left 1 (7 * K)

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

/-- **The routed gate from `a` to `b` acts on `(b, none)`**: in its first `SWAP`, or in
its `CNOT` when the path is empty. -/
theorem exists_mem_routeKs_right (rt : Routes Q R K) (a b : Q) :
    ∃ x ∈ routeKs rt a b, (b, none) ∈ x.supp := by
  unfold routeKs routePath
  generalize (rt.path a b).map _ = L
  cases L with
  | nil => exact ⟨.cx (a, none) (b, none), by simp, by simp [QK.supp, QK.op, MemEC.QOp.supp]⟩
  | cons y L =>
    exact ⟨.cx (b, none) y, by simp [swapKs], by simp [QK.supp, QK.op, MemEC.QOp.supp]⟩

/-- **The routed gate from `a` to `b` acts on `(a, none)`**, in its `CNOT`. -/
theorem exists_mem_routeKs_left (rt : Routes Q R K) (a b : Q) :
    ∃ x ∈ routeKs rt a b, (a, none) ∈ x.supp :=
  ⟨.cx (a, none) ((routePath rt a b).getLast?.getD
    (b, none)), by simp [routeKs], by simp [QK.supp, QK.op, MemEC.QOp.supp]⟩

/-- **The qubits of a block** belong to the data qubits of its location. -/
theorem fst_mem_supp_of_mem_rblock {rt : Routes Q R K} {a : QK Q} {x : QK (LQ Q R)}
    (hx : x ∈ rblock rt a) {z : LQ Q R} (hz : z ∈ x.supp) : z.1 ∈ a.supp := by
  rw [← QK.mem_qs] at hz ⊢
  cases a with
  | cx a b =>
    simp only [QK.qs, List.mem_cons, List.not_mem_nil, or_false]
    rcases routeKs_cases hx with ⟨y, hy, rfl⟩ | ⟨y, y', hy, hy', -, rfl⟩ | ⟨y, hy, rfl⟩ <;>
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
theorem exists_mem_rblock_supp (rt : Routes Q R K) {a : QK Q} {q : Q} (hq : q ∈ a.supp) :
    ∃ x ∈ rblock rt a, (q, none) ∈ x.supp := by
  cases a with
  | cx a b =>
    rw [← QK.mem_qs] at hq
    simp only [QK.qs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact exists_mem_routeKs_left rt q b
    · exact exists_mem_routeKs_right rt a q
  | _ =>
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [← QK.mem_qs, qs_lift]
    exact List.mem_map_of_mem (QK.mem_qs.2 hq)

end Supp

/-! ### The routed circuit -/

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

/-- **The blocks of the routed circuit**, indexed by `Fin (n + 3)`: the prefix `0`, then the
block of the location `j` at `j.succ`. -/
noncomputable def rblockI (A : QSpec Q n Out) (rt : Routes Q R K) (i : Fin (n + 3)) :
    List (QK (LQ Q R)) :=
  Fin.cases (lanePrefix Q R) (fun j => rblock rt (A.kind j)) i

omit [Fintype Q] [DecidableEq Q] in
/-- A block is not empty. -/
theorem length_rblock_pos (rt : Routes Q R K) (a : QK Q) : 0 < (rblock rt a).length := by
  cases a <;> simp [rblock, routeKs]

/-- The number of locations of the routed circuit. -/
noncomputable def rtot (A : QSpec Q n Out) (rt : Routes Q R K) : ℕ :=
  ∑ i, (A.rblockI rt i).length

theorem two_le_rtot (A : QSpec Q n Out) (rt : Routes Q R K) : 2 ≤ A.rtot rt := by
  unfold rtot
  rw [Fin.sum_univ_succ]
  have h : ∑ _j : Fin (n + 2), 1 ≤ ∑ j : Fin (n + 2), (A.rblockI rt j.succ).length :=
    Finset.sum_le_sum fun j _ => length_rblock_pos rt (A.kind j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

/-- The routed circuit has the locations `0, …, rn + 1`. -/
noncomputable def rn (A : QSpec Q n Out) (rt : Routes Q R K) : ℕ :=
  A.rtot rt - 2

/-- **The locations of the routed circuit**: the prefix, then the blocks in the order of
the original circuit. -/
noncomputable def rEq (A : QSpec Q n Out) (rt : Routes Q R K) :
    (Σ i : Fin (n + 3), Fin (A.rblockI rt i).length) ≃ Fin (A.rn rt + 2) :=
  finSigmaFinEquiv.trans (finCongr (by have := A.two_le_rtot rt; unfold rn rtot at *; omega))

/-- **The locations of the blocks are valid**: their `CNOT`s act on distinct qubits. -/
theorem valid_rblockI (A : QSpec Q n Out) (rt : Routes Q R K) (i : Fin (n + 3)) :
    ∀ a ∈ A.rblockI rt i, a.Valid := by
  intro a ha
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, rfl⟩ := exists_of_mem_lanePrefix ha
    exact QK.valid_prep _
  | succ j => exact valid_of_mem_rblock (A.valid j) ha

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

/-- **The routed circuit** (Section 15.2.2): the preparation of every ancilla, then for
every location of `A` in order its block (`rblock`). The input of `A` on the data qubits, the
ancillas in `|0⟩`; the classical post-processing of `A` on the slots of the data qubits. -/
noncomputable def rconv (A : QSpec Q n Out) (rt : Routes Q R K) :
    QSpec (LQ Q R) (A.rn rt) Out where
  kind y := (A.rblockI rt ((A.rEq rt).symm y).1)[((A.rEq rt).symm y).2.val]'
    ((A.rEq rt).symm y).2.isLt
  valid _ := A.valid_rblockI rt _ _ (List.getElem_mem _)
  input := lInput A.input
  input_norm := lInput_norm A.input_norm
  read m σ := A.read (lres m) (lres σ)

/-- **The location of `A` a location of the routed circuit comes from**: `none` for the
preparations of the prefix. -/
noncomputable def rpar (A : QSpec Q n Out) (rt : Routes Q R K) (y : Fin (A.rn rt + 2)) :
    Option (Fin (n + 2)) :=
  Fin.cases (motive := fun _ => Option (Fin (n + 2))) none some ((A.rEq rt).symm y).1

/-- **The locations of `A` hit by a fault path of the routed circuit.** The faults of the
prefix hit none. -/
noncomputable def rbad (A : QSpec Q n Out) (rt : Routes Q R K)
    (F' : Finset (Fin (A.rn rt + 2))) : Finset (Fin (n + 2)) :=
  univ.filter fun j => ∃ y ∈ F', A.rpar rt y = some j

theorem rconv_kind (A : QSpec Q n Out) (rt : Routes Q R K) (i : Fin (n + 3))
    (t : Fin (A.rblockI rt i).length) :
    (A.rconv rt).kind (A.rEq rt ⟨i, t⟩) = (A.rblockI rt i)[t.val] := by
  change (A.rblockI rt ((A.rEq rt).symm (A.rEq rt ⟨i, t⟩)).1)[_]'_ = _
  have key : ∀ p : (Σ i : Fin (n + 3), Fin (A.rblockI rt i).length), p = ⟨i, t⟩ →
      (A.rblockI rt p.1)[p.2.val]'p.2.isLt = (A.rblockI rt i)[t.val] := by
    rintro p rfl
    rfl
  exact key _ (Equiv.symm_apply_apply _ _)

/-- **The order of the routed circuit**: the prefix, then the blocks in order, each block in
its own order. -/
theorem rEq_lt_iff (A : QSpec Q n Out) (rt : Routes Q R K)
    {p p' : Σ i : Fin (n + 3), Fin (A.rblockI rt i).length} :
    A.rEq rt p < A.rEq rt p' ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2.val < p'.2.val := by
  rw [← finSigmaFinEquiv_lt_iff, Fin.lt_def, Fin.lt_def]
  simp only [rEq, Equiv.trans_apply, finCongr_apply, Fin.val_cast]

/-- A location of the block `i` of the routed circuit is a location of that block. -/
theorem rconv_kind_mem (A : QSpec Q n Out) (rt : Routes Q R K)
    (p : Σ i : Fin (n + 3), Fin (A.rblockI rt i).length) :
    (A.rconv rt).kind (A.rEq rt p) ∈ A.rblockI rt p.1 := by
  obtain ⟨i, t⟩ := p
  rw [rconv_kind]
  exact List.getElem_mem _

/-- A location of the block of `j` is a location of `rblock rt (A.kind j)`. -/
theorem rconv_kind_mem_succ (A : QSpec Q n Out) (rt : Routes Q R K) (j : Fin (n + 2))
    (t : Fin (A.rblockI rt j.succ).length) :
    (A.rconv rt).kind (A.rEq rt ⟨j.succ, t⟩) ∈ rblock rt (A.kind j) :=
  A.rconv_kind_mem rt ⟨j.succ, t⟩

/-- A location of the prefix prepares an ancilla. -/
theorem rconv_kind_zero (A : QSpec Q n Out) (rt : Routes Q R K)
    (t : Fin (A.rblockI rt 0).length) :
    ∃ q l, (A.rconv rt).kind (A.rEq rt ⟨0, t⟩) = .prep (q, some l) :=
  exists_of_mem_lanePrefix (A.rconv_kind_mem rt ⟨0, t⟩)

/-- **The locations of the block `i`** come from the location `j` of `A` exactly when
`i = j.succ`. -/
theorem rpar_rEq_eq_some_iff (A : QSpec Q n Out) (rt : Routes Q R K) {i : Fin (n + 3)}
    {t : Fin (A.rblockI rt i).length} {j : Fin (n + 2)} :
    A.rpar rt (A.rEq rt ⟨i, t⟩) = some j ↔ i = j.succ := by
  simp only [rpar, Equiv.symm_apply_apply]
  cases i using Fin.cases with
  | zero => simp [Fin.succ_ne_zero j |>.symm]
  | succ i => simp

/-- The locations of the block of `j` come from `j`. -/
theorem rpar_rEq_succ (A : QSpec Q n Out) (rt : Routes Q R K) (j : Fin (n + 2))
    (t : Fin (A.rblockI rt j.succ).length) : A.rpar rt (A.rEq rt ⟨j.succ, t⟩) = some j :=
  (A.rpar_rEq_eq_some_iff rt).2 rfl

/-- **The qubits of a block** are the data qubits of the location and the ancillas of its
qubits; those of a preparation of the prefix are one ancilla. -/
theorem fst_mem_blk_of_rpar (A : QSpec Q n Out) (rt : Routes Q R K)
    {y : Fin (A.rn rt + 2)} {j : Fin (n + 2)} (hy : A.rpar rt y = some j) {x : LQ Q R}
    (hx : x ∈ (A.rconv rt).blk y) : x.1 ∈ A.blk j := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.rEq rt).surjective y
  obtain rfl := (A.rpar_rEq_eq_some_iff rt).1 hy
  exact fst_mem_supp_of_mem_rblock (A.rconv_kind_mem_succ rt j t) hx

/-- **The routed circuit resets every qubit before using it**, if `A` does: every ancilla
is prepared in the prefix, and the first block acting on `(q, none)` is the lifted first reset of
`q`. -/
theorem resetFirst_rconv {A : QSpec Q n Out} (h : A.ResetFirst) (rt : Routes Q R K) :
    (A.rconv rt).ResetFirst := by
  rintro ⟨q, _ | l⟩
  · obtain ⟨j, hj, hpre⟩ := h q
    have hlen : 0 < (A.rblockI rt j.succ).length := length_rblock_pos rt (A.kind j)
    refine ⟨A.rEq rt ⟨j.succ, ⟨0, hlen⟩⟩, ?_, fun y hy hq => ?_⟩
    · have hm := A.rconv_kind_mem_succ rt j ⟨0, hlen⟩
      rcases hj with hj | hj <;> rw [hj] at hm <;> rw [List.mem_singleton.1 hm]
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨⟨i, t⟩, rfl⟩ := (A.rEq rt).surjective y
    rcases (A.rEq_lt_iff rt).1 hy with hi | ⟨-, ht⟩
    · cases i using Fin.cases with
      | zero =>
        obtain ⟨q', l', he⟩ := A.rconv_kind_zero rt t
        change (q, none) ∈ ((A.rconv rt).kind _).supp at hq
        rw [he] at hq
        simp [QK.supp, QK.op, MemEC.QOp.supp] at hq
      | succ i =>
        exact hpre i (Fin.succ_lt_succ_iff.1 hi)
          (fst_mem_supp_of_mem_rblock (A.rconv_kind_mem_succ rt i t) hq)
    · exact absurd ht (Nat.not_lt_zero _)
  · have hm : QK.prep (q, some l) ∈ A.rblockI rt 0 := prep_mem_lanePrefix q l
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.1 hm
    refine ⟨A.rEq rt ⟨0, ⟨t, ht⟩⟩, Or.inl (by rw [rconv_kind]; exact he), fun y hy hq => ?_⟩
    obtain ⟨⟨i, t'⟩, rfl⟩ := (A.rEq rt).surjective y
    rcases (A.rEq_lt_iff rt).1 hy with hi | ⟨rfl, ht'⟩
    · exact absurd hi (Fin.not_lt_zero _)
    · obtain ⟨q', l', he'⟩ := A.rconv_kind_zero rt t'
      change (q, some l) ∈ ((A.rconv rt).kind _).supp at hq
      rw [he'] at hq
      simp only [QK.supp, QK.op, MemEC.QOp.supp, Finset.mem_singleton] at hq
      rw [rconv_kind, ← hq, ← he] at he'
      have := ((show (A.rblockI rt 0).Nodup from nodup_lanePrefix).getElem_inj_iff).1 he'
      simp only at ht'
      omega

/-- **A location of `A` stands for at most `7 K + 1` locations** of the routed circuit. -/
theorem card_rpar_le (A : QSpec Q n Out) (rt : Routes Q R K) (j : Fin (n + 2)) :
    (univ.filter fun y => A.rpar rt y = some j).card ≤ 7 * K + 1 := by
  have hinj : Function.Injective fun t : Fin (A.rblockI rt j.succ).length =>
      A.rEq rt ⟨j.succ, t⟩ := fun _ _ h => by simpa using (A.rEq rt).injective h
  calc #(univ.filter fun y => A.rpar rt y = some j) ≤ #(univ.map ⟨_, hinj⟩) := by
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨⟨i, t⟩, rfl⟩ := (A.rEq rt).surjective y
        obtain rfl := (A.rpar_rEq_eq_some_iff rt).1 (Finset.mem_filter.1 hy).2
        exact Finset.mem_map_of_mem _ (Finset.mem_univ t)
    _ = (rblock rt (A.kind j)).length := by rw [card_map, card_univ, Fintype.card_fin]; rfl
    _ ≤ 7 * K + 1 := length_rblock_le rt _

/-- **The injections of the routed circuit are those of `A`**, each the only location of its
block. -/
theorem rpar_of_isInj (A : QSpec Q n Out) (rt : Routes Q R K) (y : Fin (A.rn rt + 2))
    (hy : ((A.rconv rt).kind y).IsInj) :
    ∃ j, A.rpar rt y = some j ∧ (A.kind j).IsInj ∧
      ∀ y', A.rpar rt y' = some j → y' = y := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.rEq rt).surjective y
  cases i using Fin.cases with
  | zero =>
    obtain ⟨q, l, he⟩ := A.rconv_kind_zero rt t
    rw [he] at hy
    exact hy.elim
  | succ j =>
    have hj := (isInj_iff_of_mem_rblock (A.rconv_kind_mem_succ rt j t)).1 hy
    refine ⟨j, A.rpar_rEq_succ rt j t, hj, fun y' hy' => ?_⟩
    obtain ⟨⟨i', t'⟩, rfl⟩ := (A.rEq rt).surjective y'
    obtain rfl := (A.rpar_rEq_eq_some_iff rt).1 hy'
    have h1 : (A.rblockI rt j.succ).length = 1 := length_rblock_of_isInj rt hj
    rw [show t' = t from Fin.ext (by have := t.isLt; have := t'.isLt; omega)]

/-- **The block of an injection of `A` is an injection.** -/
theorem isInj_of_rpar (A : QSpec Q n Out) (rt : Routes Q R K) (y : Fin (A.rn rt + 2))
    {j : Fin (n + 2)} (hy : A.rpar rt y = some j) (hj : (A.kind j).IsInj) :
    ((A.rconv rt).kind y).IsInj := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.rEq rt).surjective y
  obtain rfl := (A.rpar_rEq_eq_some_iff rt).1 hy
  exact (isInj_iff_of_mem_rblock (A.rconv_kind_mem_succ rt j t)).2 hj

/-- **Every block acts on the data qubits of its location.** -/
theorem exists_rpar_mem_blk (A : QSpec Q n Out) (rt : Routes Q R K) {j : Fin (n + 2)}
    {q : Q} (hq : q ∈ A.blk j) :
    ∃ y, A.rpar rt y = some j ∧ (q, none) ∈ (A.rconv rt).blk y := by
  obtain ⟨x, hx, hqx⟩ := exists_mem_rblock_supp rt hq
  change x ∈ A.rblockI rt j.succ at hx
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hx
  refine ⟨A.rEq rt ⟨j.succ, ⟨t, ht⟩⟩, A.rpar_rEq_succ rt j _, ?_⟩
  change (q, none) ∈ ((A.rconv rt).kind _).supp
  rw [rconv_kind]
  exact hqx

end QSpec

end MemTower

end HilbertMB
