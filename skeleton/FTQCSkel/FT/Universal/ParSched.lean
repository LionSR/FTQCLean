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

/-! ### Targets -/

-- SKEL unit=g10.par_fill size=S route=gap ≤ τ j (ℕ subtraction), qs.length ≤ 2, length_flatMap
/-- **At most `2 τ j` waits before the location `j`.** -/
theorem wlen_le (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    A.wlen τ j ≤ 2 * τ j + 1 := by
  sorry

-- SKEL unit=g10.par_fill size=S route=wn_add_two, wlen_le, ∑_{j<N} (2j+1) = N²
/-- **One location per time step**: the filled circuit has at most `(n + 2) ^ 2` locations. -/
theorem wn_val_le (A : QSpec Q n Out) : A.wn (fun j => j.val) + 2 ≤ (n + 2) ^ 2 := by
  sorry

-- SKEL unit=g10.par_fill size=S route=wEq is a bijection; the fibre is the group of j
/-- The locations of the filled circuit attributed to `j` are the `wlen τ j` of its group. -/
theorem card_fibre_wattr (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2)) :
    #(univ.filter fun y => A.wattr τ y = j) = A.wlen τ j := by
  sorry

-- SKEL unit=g10.par_fill size=S route=y = wEq ⟨j, t⟩; t last or a wait; wlen_of_isReset
/-- **The injections of the filled circuit are those of the circuit**: a location of the filled
circuit is an injection exactly when the location it is attributed to is one (an injection is
preceded by no wait location). -/
theorem injKind_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (y : Fin (A.wn τ + 2)) :
    (A.wfill τ).injKind y = A.injKind (A.wattr τ y) := by
  sorry

-- SKEL unit=g10.par_fill size=M route=before the reset j only groups of i < j; a reset has no wait
/-- **The filled circuit of a circuit that resets first resets first**, whatever the
schedule. -/
theorem resetFirst_wfill {A : QSpec Q n Out} (h : A.ResetFirst) (τ : Fin (n + 2) → ℕ) :
    (A.wfill τ).ResetFirst := by
  sorry

-- SKEL unit=g10.par_fill size=M route=times increase along a qubit; waits read, write nothing
/-- **The filled circuit of a scheduled circuit is scheduled** by `wtime`. -/
theorem isSched_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    (A.wfill τ).IsSched (A.wtime τ) := by
  sorry

-- SKEL unit=g10.par_fill size=M route=prev in the fill: the cell before, or prev in A if gap = 0
/-- **The filled circuit has no idle step** (Definition 10.1, item 3). -/
theorem isFull_wfill {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    (A.wfill τ).IsFull (A.wtime τ) := by
  sorry

end QSpec

end MemTower

end HilbertMB
