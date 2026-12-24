/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryInjLevel
import FTQCLean.FT.ExRec.HilbertMemoryReorder
import FTQCLean.FT.Universal.ResetFirst

/-!
# Circuits in time steps, and the filling of their idle steps with wait locations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (a circuit
is a sequence of time steps, each qubit in at most one location per step; item 3: a qubit idle
at a step carries a wait location), Definition 10.3 (the storage error rate), Section 15.5.1
(less parallelism means more wait locations).

The circuits of the memory model (`QSpec`) list their locations in an order. A **schedule**
assigns a time step to every location; it is valid (`QSpec.IsSched`) when the order of the list
is one of the orders in which the steps can be run: two locations whose order in the list
disagrees with their steps, or that share a step, act on disjoint qubits and neither reads a
memory slot the other writes. The circuit is **full** (`QSpec.IsFull`) when every qubit is acted
on at every step between two consecutive locations on it, the second not being a preparation.

`QSpec.wfill` inserts the missing wait locations (`QK.idle`, the identity gate, noisy like any
other location): before the location `j`, for every qubit of `j`, one wait for every step since
the previous location on that qubit. The waits are attributed to the location they precede
(`QSpec.wattr`); a preparation is preceded by none.

**Convention:** a qubit carries no wait location before its first location, after its last
one, or between a location and the preparation that resets it (the qubit is a fresh one from
the preparation on, Section 15.4).

## Main definitions

* `QK.IsReset`, `QK.qs`: the preparations; the qubits of a location as a list.
* `QSpec.IsSched`, `QSpec.IsFull`: valid schedules; circuits without idle steps.
* `QSpec.prev`, `QSpec.gap`: the previous location on a qubit, the number of idle steps.
* `QSpec.wfill`, `QSpec.wtime`, `QSpec.wattr`: the filled circuit, its schedule, and the
  location of the original circuit each of its locations belongs to.

## Main statements

* `QSpec.isSched_wfill`, `QSpec.isFull_wfill`: the filled circuit of a scheduled circuit is
  scheduled and full.
* `QSpec.resetFirst_wfill`, `QSpec.injKind_wfill`, `QSpec.card_fibre_wattr`.
* `QSpec.wlen_le`, `QSpec.wn_val_le`: the number of waits; one location per step gives at most
  `(n + 2) ^ 2` locations.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip

/-- **The resets**: the preparations of `|0⟩` and of the magic state `|A⟩`. -/
def QK.IsReset {Q : Type} : QK Q → Prop
  | .prep _ => True
  | .inj _ => True
  | _ => False

instance {Q : Type} (a : QK Q) : Decidable a.IsReset := by
  cases a <;> simp only [QK.IsReset] <;> infer_instance

/-- The qubits of a location, in order. -/
def QK.qs {Q : Type} : QK Q → List Q
  | .prep q => [q]
  | .had q => [q]
  | .cx q q' => [q, q']
  | .measZ q => [q]
  | .measX q => [q]
  | .pauli q _ => [q]
  | .phase q _ => [q]
  | .inj q => [q]

/-- A location acts on at most two qubits. -/
theorem QK.length_qs_le {Q : Type} (a : QK Q) : a.qs.length ≤ 2 := by
  cases a <;> simp [QK.qs]

/-- An injection is a reset. -/
theorem QK.IsInj.isReset {Q : Type} {a : QK Q} (h : a.IsInj) : a.IsReset := by
  cases a <;> simp_all [QK.IsInj, QK.IsReset]

section QKFacts

variable {Q : Type} [DecidableEq Q]

/-- The qubits of the list `qs` are those of the support. -/
theorem QK.mem_qs {a : QK Q} {q : Q} : q ∈ a.qs ↔ q ∈ a.supp := by
  cases a <;> simp [QK.qs, QK.supp, QK.op, MemEC.QOp.supp]

omit [DecidableEq Q] in
/-- The qubits of a valid location are distinct. -/
theorem QK.nodup_qs {a : QK Q} (h : a.Valid) : a.qs.Nodup := by
  cases a with
  | cx q q' => simpa [QK.qs] using h q q' rfl
  | _ => simp [QK.qs]

/-- A wait location acts on its qubit only. -/
theorem QK.supp_idle (q : Q) : (QK.idle q).supp = {q} := rfl

omit [DecidableEq Q] in
/-- A wait location writes no memory slot. -/
theorem QK.wr_idle (q : Q) : (QK.idle q).wr = ∅ := rfl

omit [DecidableEq Q] in
/-- A wait location is not a reset. -/
theorem QK.not_isReset_idle (q : Q) : ¬ (QK.idle q).IsReset := fun h => h

omit [DecidableEq Q] in
/-- A wait location is not an injection. -/
theorem QK.not_isInj_idle (q : Q) : ¬ (QK.idle q).IsInj := fun h => h

variable [Fintype Q]

/-- A wait location reads no memory slot. -/
theorem QK.readsOn_idle (q : Q) (S : Set Q) : (QK.idle q).ReadsOn S :=
  QK.readsOn_phase q fun _ _ _ => rfl

/-- Every location reads the memory on a set containing every slot. -/
theorem QK.readsOn_of_forall_mem (a : QK Q) {S : Set Q} (hS : ∀ x, x ∈ S) : a.ReadsOn S :=
  fun m m' hm => by rw [show m = m' from funext fun x => hm x (hS x)]

end QKFacts

/-- The last element of a strictly increasing list is its largest element. -/
theorem getLast?_eq_some_iff_of_pairwise {m : ℕ} {l : List (Fin m)}
    (hl : l.Pairwise (· < ·)) {a : Fin m} : l.getLast? = some a ↔ a ∈ l ∧ ∀ k ∈ l, k ≤ a := by
  have key : ∀ b, l.getLast? = some b → b ∈ l ∧ ∀ k ∈ l, k ≤ b := by
    intro b hb
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hb
    refine ⟨by simp, fun k hk => ?_⟩
    rcases List.mem_append.1 hk with hk | hk
    · exact (List.pairwise_append.1 hl).2.2 k hk b (by simp) |>.le
    · exact (List.mem_singleton.1 hk).le
  refine ⟨key a, fun ⟨ha, hmax⟩ => ?_⟩
  cases h : l.getLast? with
  | none => simp [List.getLast?_eq_none_iff.1 h] at ha
  | some b =>
    obtain ⟨hb, hbmax⟩ := key b h
    exact congrArg some (le_antisymm (hmax b hb) (hbmax a ha))

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-! ### Schedules -/

/-- **A valid schedule** (Definition 10.1): `τ j` is the time step of the location `j`, and the
order of the list is an order in which the steps can be run: if `i` precedes `j` in the list
but not in time, the two locations act on disjoint qubits and neither reads a memory slot the
other writes. In particular the locations of one step act on disjoint qubits. -/
def IsSched (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) : Prop :=
  ∀ i j, i < j → τ j ≤ τ i → Disjoint (A.blk i) (A.blk j) ∧
    (A.kind i).ReadsOn {x | x ∉ (A.kind j).wr} ∧ (A.kind j).ReadsOn {x | x ∉ (A.kind i).wr}

/-- **One location per time step** is a valid schedule. -/
theorem isSched_val (A : QSpec Q n Out) : A.IsSched fun j => j.val :=
  fun _ _ hij hji => absurd hij (not_lt.mpr hji)

/-- **The previous location on a qubit**: the last location before `j` acting on `q`. -/
def prev (A : QSpec Q n Out) (j : Fin (n + 2)) (q : Q) : Option (Fin (n + 2)) :=
  ((List.finRange (n + 2)).filter fun i => i < j ∧ q ∈ A.blk i).getLast?

/-- **The idle steps of the qubit `q` before the location `j`**: the steps strictly between the
previous location on `q` and `j`; none before a reset or a first location. -/
def gap (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (q : Q) : ℕ :=
  if (A.kind j).IsReset then 0 else (A.prev j q).elim 0 fun i => τ j - (τ i + 1)

/-- **A circuit without idle steps** (Definition 10.1, item 3): every location other than a
reset comes one step after the previous location on each of its qubits. -/
def IsFull (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) : Prop :=
  ∀ j q, q ∈ A.blk j → ¬ (A.kind j).IsReset → ∀ i, A.prev j q = some i → τ j = τ i + 1

/-! ### The filled circuit -/

/-- **The wait locations inserted before the location `j`**: for each qubit `q` of `j` in order,
one wait on `q` at each of the `gap` steps before `τ j`, in increasing time. -/
def wcells (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) : List (Q × ℕ) :=
  (A.kind j).qs.flatMap fun q =>
    (List.range (A.gap τ j q)).map fun s => (q, τ j - A.gap τ j q + s)

/-- The number of locations of the filled circuit attributed to `j`: its waits and itself. -/
def wlen (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) : ℕ :=
  (A.wcells τ j).length + 1

/-- The number of locations of the filled circuit. -/
def wtot (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) : ℕ :=
  ∑ j, A.wlen τ j

theorem two_le_wtot (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) : 2 ≤ A.wtot τ := by
  have h : ∑ _j : Fin (n + 2), 1 ≤ A.wtot τ :=
    Finset.sum_le_sum fun j _ => Nat.succ_le_succ (Nat.zero_le _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  omega

/-- The filled circuit has the locations `0, …, wn + 1`. -/
def wn (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) : ℕ :=
  A.wtot τ - 2

/-- The number of locations of the filled circuit. -/
theorem wn_add_two (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) :
    A.wn τ + 2 = ∑ j, A.wlen τ j := by
  have := A.two_le_wtot τ
  unfold wn wtot at *
  omega

/-- **The locations of the filled circuit**: the waits before `j` and then `j`, for
`j = 0, …, n + 1` in order. -/
def wEq (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) :
    (Σ j : Fin (n + 2), Fin (A.wlen τ j)) ≃ Fin (A.wn τ + 2) :=
  finSigmaFinEquiv.trans (finCongr (A.wn_add_two τ).symm)

/-- The location `t` of the group of `j`: a wait on the qubit of the cell `t`, or `j` itself. -/
def wkind (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (t : ℕ) : QK Q :=
  ((A.wcells τ j)[t]?).elim (A.kind j) fun c => QK.idle c.1

/-- The time step of the location `t` of the group of `j`. -/
def wstep (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (t : ℕ) : ℕ :=
  ((A.wcells τ j)[t]?).elim (τ j) fun c => c.2

theorem valid_wkind (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (t : ℕ) :
    (A.wkind τ j t).Valid := by
  unfold wkind
  cases (A.wcells τ j)[t]? with
  | none => exact A.valid j
  | some c => exact QK.valid_phase _ _

/-- **The circuit filled with wait locations** (Definition 10.1, item 3): before every location
`j`, a wait location on each of its qubits for each step since the previous location on that
qubit. Same input, same classical post-processing. -/
def wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) : QSpec Q (A.wn τ) Out where
  kind y := A.wkind τ ((A.wEq τ).symm y).1 ((A.wEq τ).symm y).2
  valid _ := A.valid_wkind τ _ _
  input := A.input
  input_norm := A.input_norm
  read := A.read

/-- **The schedule of the filled circuit.** -/
def wtime (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (y : Fin (A.wn τ + 2)) : ℕ :=
  A.wstep τ ((A.wEq τ).symm y).1 ((A.wEq τ).symm y).2

/-- **The location a location of the filled circuit is attributed to**: itself, or for a wait
the next location on its qubit. -/
def wattr (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (y : Fin (A.wn τ + 2)) : Fin (n + 2) :=
  ((A.wEq τ).symm y).1

theorem wfill_kind (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2))
    (t : Fin (A.wlen τ j)) : (A.wfill τ).kind (A.wEq τ ⟨j, t⟩) = A.wkind τ j t := by
  change A.wkind τ ((A.wEq τ).symm (A.wEq τ ⟨j, t⟩)).1 ((A.wEq τ).symm (A.wEq τ ⟨j, t⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- The last index of the group of `j`: the location `j` itself. -/
def wlast (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) : Fin (A.wlen τ j) :=
  ⟨(A.wcells τ j).length, Nat.lt_succ_self _⟩

/-- The last location of the group of `j` is `j`. -/
theorem wfill_kind_last (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    (A.wfill τ).kind (A.wEq τ ⟨j, A.wlast τ j⟩) = A.kind j := by
  rw [wfill_kind]
  simp [wkind, wlast]

/-- The other locations of the group of `j` are wait locations. -/
theorem wfill_kind_wait (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2))
    (t : Fin (A.wlen τ j)) (h : t.val < (A.wcells τ j).length) :
    (A.wfill τ).kind (A.wEq τ ⟨j, t⟩) = QK.idle (A.wcells τ j)[t.val].1 := by
  rw [wfill_kind]
  simp [wkind, h]

theorem wattr_wEq (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2))
    (t : Fin (A.wlen τ j)) : A.wattr τ (A.wEq τ ⟨j, t⟩) = j := by
  unfold wattr
  rw [Equiv.symm_apply_apply]

/-- A reset is preceded by no wait location. -/
theorem wlen_of_isReset (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {j : Fin (n + 2)}
    (h : (A.kind j).IsReset) : A.wlen τ j = 1 := by
  simp [wlen, wcells, gap, h]

/-! ### The previous location, the idle steps and the cells -/

section Aux

variable (A : QSpec Q n Out)

/-- **The previous location on `q`** is the last location before `j` acting on `q`. -/
theorem prev_eq_some_iff {j i : Fin (n + 2)} {q : Q} :
    A.prev j q = some i ↔ i < j ∧ q ∈ A.blk i ∧ ∀ k < j, q ∈ A.blk k → k ≤ i := by
  rw [prev, getLast?_eq_some_iff_of_pairwise ((List.pairwise_lt_finRange _).filter _)]
  simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and, and_imp]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- **No previous location on `q`**: no location before `j` acts on `q`. -/
theorem prev_eq_none_iff {j : Fin (n + 2)} {q : Q} :
    A.prev j q = none ↔ ∀ k < j, q ∉ A.blk k := by
  rw [prev, List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  simp

/-- The number of idle steps before `j` is at most its time. -/
theorem gap_le (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (q : Q) : A.gap τ j q ≤ τ j := by
  unfold gap
  split_ifs
  · exact Nat.zero_le _
  · cases A.prev j q <;> simp only [Option.elim] <;> omega

/-- **Idle steps** come after a previous location `i`, not before a reset, and the first of
them is the step after `τ i`. -/
theorem exists_prev_of_gap_pos {τ : Fin (n + 2) → ℕ} {j : Fin (n + 2)} {q : Q}
    (h : 0 < A.gap τ j q) : ¬ (A.kind j).IsReset ∧ ∃ i, A.prev j q = some i ∧
      τ i + 1 < τ j ∧ τ j - A.gap τ j q = τ i + 1 := by
  unfold gap at h ⊢
  split_ifs at h ⊢ with hr
  · exact absurd h (lt_irrefl 0)
  · refine ⟨hr, ?_⟩
    cases hp : A.prev j q with
    | none => simp [hp] at h
    | some i =>
      simp only [hp, Option.elim] at h ⊢
      exact ⟨i, rfl, by omega, by omega⟩

/-- **The cells before `j`**: a cell is a qubit `q` of `j` and a step in the last
`gap τ j q` steps before `τ j`. -/
theorem mem_wcells {τ : Fin (n + 2) → ℕ} {j : Fin (n + 2)} {c : Q × ℕ} :
    c ∈ A.wcells τ j ↔ c.1 ∈ A.blk j ∧ τ j - A.gap τ j c.1 ≤ c.2 ∧ c.2 < τ j := by
  obtain ⟨q, s⟩ := c
  have hg := A.gap_le τ j q
  simp only [wcells, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq, blk,
    ← QK.mem_qs]
  constructor
  · rintro ⟨q', hq', s', hs', rfl, rfl⟩
    exact ⟨hq', by omega, by omega⟩
  · rintro ⟨hq, h1, h2⟩
    exact ⟨q, hq, s - (τ j - A.gap τ j q), by omega, rfl, by omega⟩

/-- **The cells of one qubit increase in time.** -/
theorem pairwise_wcells (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    (A.wcells τ j).Pairwise fun c c' => c.1 = c'.1 → c.2 < c'.2 := by
  unfold wcells
  refine List.pairwise_flatMap.2 ⟨fun q _ => ?_, ?_⟩
  · refine List.pairwise_map.2 ((List.pairwise_lt_range).imp fun h _ => ?_)
    simp only
    omega
  · refine (QK.nodup_qs (A.valid j)).imp fun hne c hc c' hc' he => absurd ?_ hne
    simp only [List.mem_map] at hc hc'
    obtain ⟨_, _, rfl⟩ := hc
    obtain ⟨_, _, rfl⟩ := hc'
    exact he

/-! ### The order of the filled circuit -/

/-- The number of locations of the filled circuit attributed to `i`, `0` past the last one. -/
def wlenN (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (i : ℕ) : ℕ :=
  if h : i < n + 2 then A.wlen τ ⟨i, h⟩ else 0

/-- The position of the location `t` of the group of `j` in the filled circuit. -/
theorem wEq_val (τ : Fin (n + 2) → ℕ) (p : Σ j : Fin (n + 2), Fin (A.wlen τ j)) :
    (A.wEq τ p).val = ∑ i ∈ range p.1.val, A.wlenN τ i + p.2.val := by
  rw [wEq, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wlenN, dite_eq_left (by omega)]
  rfl

/-- The group of `j` ends before the group of any later location begins. -/
theorem wEq_val_add_le (τ : Fin (n + 2) → ℕ) {j j' : Fin (n + 2)} (h : j < j') :
    ∑ i ∈ range j.val, A.wlenN τ i + A.wlen τ j ≤ ∑ i ∈ range j'.val, A.wlenN τ i := by
  have h1 : A.wlenN τ j.val = A.wlen τ j := by rw [wlenN, dite_eq_left j.isLt]
  rw [← h1, ← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (range_subset_range.2 (Nat.succ_le_of_lt h))

/-- **The order of the filled circuit is the lexicographic one**: by group, then within. -/
theorem wEq_lt_iff (τ : Fin (n + 2) → ℕ) {p p' : Σ j : Fin (n + 2), Fin (A.wlen τ j)} :
    A.wEq τ p < A.wEq τ p' ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2.val < p'.2.val := by
  rw [Fin.lt_def, wEq_val, wEq_val]
  obtain ⟨j, t⟩ := p
  obtain ⟨j', t'⟩ := p'
  simp only
  have ht := t.isLt
  have ht' := t'.isLt
  rcases lt_trichotomy j j' with h | rfl | h
  · have := A.wEq_val_add_le τ h
    simp only [h, true_or, iff_true]
    omega
  · simp
  · have := A.wEq_val_add_le τ h
    simp only [h.ne', false_and, or_false]
    exact ⟨by omega, fun h' => absurd h' (lt_asymm h)⟩

/-- A location of the group of `j` that is not one of its waits is `j` itself. -/
theorem eq_wlast_of_not_lt (τ : Fin (n + 2) → ℕ) {j : Fin (n + 2)} {t : Fin (A.wlen τ j)}
    (h : ¬ t.val < (A.wcells τ j).length) : t = A.wlast τ j := by
  have := t.isLt
  unfold wlen at this
  exact Fin.ext (by simp only [wlast]; omega)

/-- The time step of a location of the filled circuit is that of its place in its group. -/
theorem wtime_wEq (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (t : Fin (A.wlen τ j)) :
    A.wtime τ (A.wEq τ ⟨j, t⟩) = A.wstep τ j t := by
  change A.wstep τ ((A.wEq τ).symm (A.wEq τ ⟨j, t⟩)).1 ((A.wEq τ).symm (A.wEq τ ⟨j, t⟩)).2 = _
  rw [Equiv.symm_apply_apply]

/-- The location `j` keeps its time step. -/
theorem wstep_last (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) : A.wstep τ j (A.wlast τ j) = τ j := by
  simp [wstep, wlast]

/-- A wait location is at the time step of its cell. -/
theorem wstep_wait {τ : Fin (n + 2) → ℕ} {j : Fin (n + 2)} {t : ℕ}
    (h : t < (A.wcells τ j).length) : A.wstep τ j t = (A.wcells τ j)[t].2 := by
  simp [wstep, h]

/-- The locations of the group of `j` are not after the time step of `j`. -/
theorem wstep_le (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (t : Fin (A.wlen τ j)) :
    A.wstep τ j t ≤ τ j := by
  by_cases ht : t.val < (A.wcells τ j).length
  · rw [A.wstep_wait ht]
    exact (A.mem_wcells.1 (List.getElem_mem ht)).2.2.le
  · rw [A.eq_wlast_of_not_lt τ ht, wstep_last]

/-- The locations of the group of `j` act on qubits of `j`. -/
theorem blk_wfill_subset (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) (t : Fin (A.wlen τ j)) :
    (A.wfill τ).blk (A.wEq τ ⟨j, t⟩) ⊆ A.blk j := by
  by_cases ht : t.val < (A.wcells τ j).length
  · rw [blk, A.wfill_kind_wait τ j t ht, QK.supp_idle, singleton_subset_iff]
    exact (A.mem_wcells.1 (List.getElem_mem ht)).1
  · rw [A.eq_wlast_of_not_lt τ ht, blk, wfill_kind_last]
    rfl

omit [Fintype Q] in
/-- Two locations one of which is a wait read no memory slot the other writes. -/
theorem readsOn_pair_of_idle [Fintype Q] {a b : QK Q} {q : Q}
    (hab : a = QK.idle q ∨ b = QK.idle q) :
    a.ReadsOn {x | x ∉ b.wr} ∧ b.ReadsOn {x | x ∉ a.wr} := by
  rcases hab with rfl | rfl
  · exact ⟨QK.readsOn_idle q _, b.readsOn_of_forall_mem fun x => by simp [QK.wr_idle]⟩
  · exact ⟨a.readsOn_of_forall_mem fun x => by simp [QK.wr_idle], QK.readsOn_idle q _⟩

/-- **A wait comes after every earlier location on its qubit**: a wait on `c.1` before `j₂`
is at a later step than every location of an earlier group acting on `c.1`. -/
theorem wstep_lt_of_wait {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) {j₁ j₂ : Fin (n + 2)}
    (t₁ : Fin (A.wlen τ j₁)) (hj : j₁ < j₂) {c : Q × ℕ} (hc : c ∈ A.wcells τ j₂)
    (hq : c.1 ∈ (A.wfill τ).blk (A.wEq τ ⟨j₁, t₁⟩)) : A.wstep τ j₁ t₁ < c.2 := by
  obtain ⟨-, hc1, hc2⟩ := A.mem_wcells.1 hc
  have hpos : 0 < A.gap τ j₂ c.1 := by omega
  obtain ⟨-, i, hi, -, hgi⟩ := A.exists_prev_of_gap_pos hpos
  obtain ⟨-, hqi, hmax⟩ := A.prev_eq_some_iff.1 hi
  have hq1 := A.blk_wfill_subset τ j₁ t₁ hq
  have hτ : τ j₁ ≤ τ i := by
    rcases (hmax j₁ hj hq1).lt_or_eq with hlt | rfl
    · by_contra hc'
      exact disjoint_left.1 (h j₁ i hlt (by omega)).1 hq1 hqi
    · exact le_rfl
  have := A.wstep_le τ j₁ t₁
  omega

end Aux

/-! ### Targets -/

/-- **The waits before a location**: at most `2 G` if its qubits are idle for at most `G` steps. -/
theorem wlen_le_of_gap_le (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {j : Fin (n + 2)} {G : ℕ}
    (hG : ∀ q ∈ A.blk j, A.gap τ j q ≤ G) : A.wlen τ j ≤ 2 * G + 1 := by
  have hlen : (A.wcells τ j).length = ((A.kind j).qs.map (A.gap τ j)).sum := by
    simp [wcells, List.length_flatMap]
  have h1 := List.sum_le_length_nsmul ((A.kind j).qs.map (A.gap τ j)) G (by
    simp only [List.mem_map]
    rintro _ ⟨q, hq, rfl⟩
    exact hG q (QK.mem_qs.1 hq))
  rw [List.length_map, smul_eq_mul] at h1
  have h2 := Nat.mul_le_mul_right G (A.kind j).length_qs_le
  rw [wlen, hlen]
  omega

/-- **At most `2 τ j` waits before the location `j`.** -/
theorem wlen_le (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    A.wlen τ j ≤ 2 * τ j + 1 :=
  A.wlen_le_of_gap_le τ fun q _ => A.gap_le τ j q

/-- **One location per time step**: the filled circuit has at most `(n + 2) ^ 2` locations. -/
theorem wn_val_le (A : QSpec Q n Out) : A.wn (fun j => j.val) + 2 ≤ (n + 2) ^ 2 := by
  rw [wn_add_two]
  calc ∑ j, A.wlen (fun j => j.val) j ≤ ∑ j : Fin (n + 2), (2 * j.val + 1) :=
        sum_le_sum fun j _ => A.wlen_le _ j
    _ = (n + 2) ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 * i + 1)]
      generalize n + 2 = N
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, ih]; ring

/-- The locations of the filled circuit attributed to `j` are the `wlen τ j` of its group. -/
theorem card_fibre_wattr (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    #(univ.filter fun y => A.wattr τ y = j) = A.wlen τ j := by
  have hinj : Function.Injective fun t : Fin (A.wlen τ j) => A.wEq τ ⟨j, t⟩ :=
    fun _ _ h => by simpa using (A.wEq τ).injective h
  have : univ.filter (fun y => A.wattr τ y = j) = univ.map ⟨_, hinj⟩ := by
    ext y
    obtain ⟨⟨j', t⟩, rfl⟩ := (A.wEq τ).surjective y
    simp only [mem_filter, mem_univ, true_and, wattr_wEq, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl
      exact ⟨t, rfl⟩
    · rintro ⟨t', h⟩
      exact (congrArg Sigma.fst ((A.wEq τ).injective h)).symm
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- **The injections of the filled circuit are those of the circuit**: a location of the filled
circuit is an injection exactly when the location it is attributed to is one (an injection is
preceded by no wait location). -/
theorem injKind_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (y : Fin (A.wn τ + 2)) :
    (A.wfill τ).injKind y = A.injKind (A.wattr τ y) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
  rw [wattr_wEq]
  simp only [injKind]
  by_cases ht : t.val < (A.wcells τ j).length
  · rw [A.wfill_kind_wait τ j t ht]
    have hj : ¬ (A.kind j).IsInj := fun hi => by
      have := A.wlen_of_isReset τ hi.isReset
      unfold wlen at this
      omega
    simp [QK.not_isInj_idle, hj]
  · rw [A.eq_wlast_of_not_lt τ ht, wfill_kind_last]

/-- **The filled circuit of a circuit that resets first resets first**, whatever the
schedule. -/
theorem resetFirst_wfill {A : QSpec Q n Out} (h : A.ResetFirst) (τ : Fin (n + 2) → ℕ) :
    (A.wfill τ).ResetFirst := by
  intro q
  obtain ⟨j, hj, hpre⟩ := h q
  have hr : (A.kind j).IsReset := by rcases hj with hj | hj <;> rw [hj] <;> trivial
  refine ⟨A.wEq τ ⟨j, A.wlast τ j⟩, by rw [wfill_kind_last]; exact hj, fun y hy => ?_⟩
  obtain ⟨⟨i, t⟩, rfl⟩ := (A.wEq τ).surjective y
  rcases (A.wEq_lt_iff τ).1 hy with hij | ⟨he, ht⟩
  · exact fun hq => hpre i hij (A.blk_wfill_subset τ i t hq)
  · exfalso
    simp only at he ht
    subst he
    have := A.wlen_of_isReset τ hr
    simp only [wlast] at ht
    unfold wlen at this
    omega

/-- **The filled circuit of a scheduled circuit is scheduled** by `wtime`. -/
theorem isSched_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    (A.wfill τ).IsSched (A.wtime τ) := by
  intro y₁ y₂ hlt hle
  obtain ⟨⟨j₁, t₁⟩, rfl⟩ := (A.wEq τ).surjective y₁
  obtain ⟨⟨j₂, t₂⟩, rfl⟩ := (A.wEq τ).surjective y₂
  rw [wtime_wEq, wtime_wEq] at hle
  have hord := (A.wEq_lt_iff τ).1 hlt
  simp only at hord
  by_cases h₂ : t₂.val < (A.wcells τ j₂).length
  · have hc₂ := List.getElem_mem h₂
    rw [A.wstep_wait h₂] at hle
    refine ⟨?_, readsOn_pair_of_idle (Or.inr (A.wfill_kind_wait τ j₂ t₂ h₂))⟩
    rw [blk, blk, A.wfill_kind_wait τ j₂ t₂ h₂, QK.supp_idle, disjoint_singleton_right]
    intro hq
    rcases hord with hj | ⟨rfl, ht⟩
    · exact absurd hle (not_le.2 (A.wstep_lt_of_wait h t₁ hj hc₂ hq))
    · have h₁ : t₁.val < (A.wcells τ j₁).length := ht.trans h₂
      rw [A.wfill_kind_wait τ j₁ t₁ h₁, QK.supp_idle, mem_singleton] at hq
      rw [A.wstep_wait h₁] at hle
      have := List.pairwise_iff_getElem.1 (A.pairwise_wcells τ j₁) _ _ h₁ h₂ ht hq.symm
      omega
  · obtain rfl := A.eq_wlast_of_not_lt τ h₂
    rw [wstep_last] at hle
    by_cases h₁ : t₁.val < (A.wcells τ j₁).length
    · rw [A.wstep_wait h₁] at hle
      have hc₁ := A.mem_wcells.1 (List.getElem_mem h₁)
      refine ⟨?_, readsOn_pair_of_idle (Or.inl (A.wfill_kind_wait τ j₁ t₁ h₁))⟩
      rw [blk, blk, A.wfill_kind_wait τ j₁ t₁ h₁, wfill_kind_last, QK.supp_idle,
        disjoint_singleton_left]
      intro hq
      rcases hord with hj | ⟨rfl, -⟩
      · exact disjoint_left.1 (h j₁ j₂ hj (by omega)).1 hc₁.1 hq
      · omega
    · obtain rfl := A.eq_wlast_of_not_lt τ h₁
      rcases hord with hj | ⟨rfl, ht⟩
      · rw [wstep_last] at hle
        rw [blk, blk, wfill_kind_last, wfill_kind_last]
        exact h j₁ j₂ hj hle
      · exact absurd ht (lt_irrefl _)

/-- **Along a qubit, the time steps of the filled circuit increase.** -/
theorem wtime_lt_of_lt {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    {y y' : Fin (A.wn τ + 2)} (hlt : y < y') {q : Q} (hq : q ∈ (A.wfill τ).blk y)
    (hq' : q ∈ (A.wfill τ).blk y') : A.wtime τ y < A.wtime τ y' :=
  lt_of_not_ge fun hle => disjoint_left.1 (isSched_wfill h y y' hlt hle).1 hq hq'

/-- **The filled circuit has no idle step** (Definition 10.1, item 3). -/
theorem isFull_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    (A.wfill τ).IsFull (A.wtime τ) := by
  intro y q hq hr y' hy'
  obtain ⟨hlt', hq', hmax⟩ := (A.wfill τ).prev_eq_some_iff.1 hy'
  suffices ∃ z, z < y ∧ q ∈ (A.wfill τ).blk z ∧ A.wtime τ y = A.wtime τ z + 1 by
    obtain ⟨z, hz, hqz, hzt⟩ := this
    have h1 := wtime_lt_of_lt h hlt' hq' hq
    rcases (hmax z hz hqz).lt_or_eq with hlt | rfl
    · have := wtime_lt_of_lt h hlt hqz hq'
      omega
    · omega
  obtain ⟨⟨j, t⟩, rfl⟩ := (A.wEq τ).surjective y
  rw [wtime_wEq]
  by_cases ht : t.val < (A.wcells τ j).length
  · obtain ⟨c, hc⟩ : ∃ c, (A.wcells τ j)[t.val] = c := ⟨_, rfl⟩
    have hcm := A.mem_wcells.1 (hc ▸ List.getElem_mem ht)
    rw [blk, A.wfill_kind_wait τ j t ht, hc, QK.supp_idle, mem_singleton] at hq
    subst hq
    rw [A.wstep_wait ht, hc]
    obtain ⟨-, i, hi, -, hgi⟩ := A.exists_prev_of_gap_pos (by omega : 0 < A.gap τ j c.1)
    rcases hcm.2.1.lt_or_eq with hgt | heq
    · have hmem : (c.1, c.2 - 1) ∈ A.wcells τ j :=
        A.mem_wcells.2 ⟨hcm.1, by simp only; omega, by simp only; omega⟩
      obtain ⟨t₀, ht₀, he⟩ := List.getElem_of_mem hmem
      have ht₀t : t₀ < t.val := by
        rcases lt_trichotomy t₀ t.val with h' | h' | h'
        · exact h'
        · subst h'
          rw [hc] at he
          have := congrArg Prod.snd he
          simp only at this
          omega
        · have := List.pairwise_iff_getElem.1 (A.pairwise_wcells τ j) _ _ ht ht₀ h'
          rw [he, hc] at this
          have := this rfl
          omega
      refine ⟨A.wEq τ ⟨j, ⟨t₀, by unfold wlen; omega⟩⟩,
        (A.wEq_lt_iff τ).2 (Or.inr ⟨rfl, ht₀t⟩), ?_, ?_⟩
      · rw [blk, A.wfill_kind_wait τ j _ ht₀, QK.supp_idle]
        simp [he]
      · rw [wtime_wEq, A.wstep_wait ht₀]
        simp only [he]
        omega
    · obtain ⟨hij, hqi, -⟩ := A.prev_eq_some_iff.1 hi
      refine ⟨A.wEq τ ⟨i, A.wlast τ i⟩, (A.wEq_lt_iff τ).2 (Or.inl hij), ?_, ?_⟩
      · rw [blk, wfill_kind_last]
        exact hqi
      · rw [wtime_wEq, wstep_last]
        omega
  · obtain rfl := A.eq_wlast_of_not_lt τ ht
    rw [blk, wfill_kind_last] at hq
    rw [wfill_kind_last] at hr
    rw [wstep_last]
    by_cases hg : 0 < A.gap τ j q
    · have hgle := A.gap_le τ j q
      have hmem : (q, τ j - 1) ∈ A.wcells τ j :=
        A.mem_wcells.2 ⟨hq, by simp only; omega, by simp only; omega⟩
      obtain ⟨t₀, ht₀, he⟩ := List.getElem_of_mem hmem
      refine ⟨A.wEq τ ⟨j, ⟨t₀, by unfold wlen; omega⟩⟩,
        (A.wEq_lt_iff τ).2 (Or.inr ⟨rfl, by simpa [wlast] using ht₀⟩), ?_, ?_⟩
      · rw [blk, A.wfill_kind_wait τ j _ ht₀, QK.supp_idle]
        simp [he]
      · rw [wtime_wEq, A.wstep_wait ht₀]
        simp only [he]
        omega
    · cases hp : A.prev j q with
      | none =>
        exfalso
        obtain ⟨⟨k, t'⟩, rfl⟩ := (A.wEq τ).surjective y'
        rcases (A.wEq_lt_iff τ).1 hlt' with hk | ⟨hkj, ht'⟩
        · exact A.prev_eq_none_iff.1 hp k hk (A.blk_wfill_subset τ k t' hq')
        · simp only at hkj ht'
          subst hkj
          simp only [wlast] at ht'
          rw [blk, A.wfill_kind_wait τ _ t' ht', QK.supp_idle, mem_singleton] at hq'
          have := A.mem_wcells.1 (List.getElem_mem ht')
          rw [← hq'] at this
          omega
      | some i =>
        obtain ⟨hij, hqi, -⟩ := A.prev_eq_some_iff.1 hp
        have h0 : τ j - (τ i + 1) = 0 := by
          have : A.gap τ j q = 0 := by omega
          simpa [gap, hr, hp] using this
        have hτ : τ i < τ j := lt_of_not_ge fun hle => disjoint_left.1 (h i j hij hle).1 hqi hq
        refine ⟨A.wEq τ ⟨i, A.wlast τ i⟩, (A.wEq_lt_iff τ).2 (Or.inl hij), ?_, ?_⟩
        · rw [blk, wfill_kind_last]
          exact hqi
        · rw [wtime_wEq, wstep_last]
          omega

end QSpec

end MemTower

end HilbertMB
