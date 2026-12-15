/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParTower
import FTQCSkel.FT.LocalCP.Walk

/-!
# The tower on two lines: schedules, levels and sizes

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): concatenation on two lines, each level placed so that the blocks of
the next level sit side by side, with the parallelism of Definition 10.1 (Section 15.5.1).

One level of the tower on two lines (`LSpec.next`) is

1. the Steane compilation `compile` of the scheduled circuit of the level below, scheduled by
   windows of `3 · 459` steps (`QSpec.pctime`): the segment of a location `j` runs in the third
   `lphase j` of the window of its step, `lphase j` being the smallest site of its qubits
   modulo `3`, so that segments run at the same time are three sites apart;
2. the conversion to two lines `lconv` (`FTQCSkel.FT.LocalCP.Walk`), the qubit `(q, x)` of a
   block at the column `49 sIdx (site q) + mqIdx x` and lanes of `147` ancillas, every block of
   `1030` steps run in the time of one step of the compiled circuit (`QSpec.ltime`);
3. the filling of the idle steps with wait locations (`wfill`).

The level `0` (`lbase`) is the conversion of a circuit with its qubits at arbitrary columns, one
location at a time, filled with wait locations.

## Main definitions

* `QSpec.pctime`, `QSpec.ltime`: the schedules of the compiled and converted circuits.
* `LSpec`, `mqIdx`, `ncol`, `lphase`, `LSpec.next`, `lbase`, `ltowerQ`, `ltower`: the scheduled
  circuits with sites, one level, the level `0`, the tower.
* `lD`, `lF`: the largest number of locations one location of the converted circuit stands for
  (waits and itself), and the factor of the size per level.

## Main statements

* `QSpec.isSched_pctime`, `QSpec.gap_pctime_le`, `QSpec.isSched_ltime`,
  `QSpec.wlen_ltime_le`, `QSpec.ln_add_two_le`: validity of the schedules, idle steps, sizes.
* `isSched_ltower`, `isFull_ltower`, `resetFirst_ltower`: every level is a circuit in time steps
  without idle steps, resetting every qubit before using it.
* `LSpec.wlen_next_le`, `ltower_card_le`: the bounds used by the level reduction and the size.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-! ### The schedule of the compiled circuit, in three phases -/

/-- **The phased schedule of the compiled circuit**: the location `t` of the segment of `j` at
the step `1377 τ j + 459 ph j + t`. -/
def pctime (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (ph : Fin (n + 2) → Fin 3)
    (y : Fin (A.nc + 2)) : ℕ :=
  1377 * τ (A.locEq.symm y).1 + 459 * (ph (A.locEq.symm y).1).val + (A.locEq.symm y).2.val

-- SKEL unit=g15.lcp_sched size=S route=as isSched_compile: 459 ph + t < 1377 forces τ j₂ ≤ τ j₁
/-- **The phased schedule is valid** for every choice of the phases. -/
theorem isSched_pctime {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    (ph : Fin (n + 2) → Fin 3) : A.compile.IsSched (A.pctime τ ph) := by
  sorry

-- SKEL unit=g15.lcp_sched size=M route=as gap_compile_le: 1377 + 2·459 + 458 - 1 = 2752
/-- **A qubit of the phased compiled circuit is idle at most `2754` steps** between two of its
locations, if the circuit is a valid schedule without idle steps. -/
theorem gap_pctime_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) (ph : Fin (n + 2) → Fin 3) (y : Fin (A.nc + 2)) {x : Q × MQ}
    (hx : x ∈ A.compile.blk y) : A.compile.gap (A.pctime τ ph) y x ≤ 2754 := by
  sorry

/-! ### The schedule of the converted circuit -/

/-- **The schedule of the converted circuit**: the preparation `t` of the prefix at the step
`t`; the location `t` of the block of `j` at the step `P + (7 R + 1) τ j + t`, `P` the length of
the prefix. Every block has at most `7 R + 1` locations. -/
noncomputable def ltime (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (τ : Fin (n + 2) → ℕ)
    (y : Fin (A.ln col R + 2)) : ℕ :=
  if h : ((A.lEq col R).symm y).1 = 0 then ((A.lEq col R).symm y).2.val
  else (lanePrefix Q R).length + (7 * R + 1) * τ (((A.lEq col R).symm y).1.pred h) +
    ((A.lEq col R).symm y).2.val

-- SKEL unit=g15.lcp_sched size=M route=blocks of steps τ₁ ≥ τ₂ are disjoint in A; lres reads
/-- **The schedule of the converted circuit is valid** if that of `A` is: blocks run at the same
time come from locations of `A` on disjoint qubits, and act on these qubits and their lanes. -/
theorem isSched_ltime {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ)
    (col : Q → ℕ) (R : ℕ) : (A.lconv col R).IsSched (A.ltime col R τ) := by
  sorry

-- SKEL unit=g15.lcp_sched size=M route=prev of (q,none) is in the block of A.prev j q or the same
/-- **The waits before a location of the converted circuit**: if no qubit of `A` is idle more
than `G` steps, a location of the converted circuit has at most `2 (7 R + 1) (G + 2)` waits. -/
theorem wlen_ltime_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ) {G : ℕ}
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G) (col : Q → ℕ) (R : ℕ)
    (y : Fin (A.ln col R + 2)) :
    (A.lconv col R).wlen (A.ltime col R τ) y ≤ 2 * (7 * R + 1) * (G + 2) + 1 := by
  sorry

-- SKEL unit=g15.lcp_sched size=S route=prefix: card (Q × Lane R) = 2 R card Q; blocks ≤ 7R+1
/-- **The size of the converted circuit.** -/
theorem ln_add_two_le (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    A.ln col R + 2 ≤ 2 * R * Fintype.card Q + (7 * R + 1) * (n + 2) := by
  sorry

end QSpec

/-! ### The levels -/

/-- **A scheduled circuit on two lines**: a scheduled circuit with a site for every qubit. -/
structure LSpec (Q : Type) [Fintype Q] [DecidableEq Q] (Out : Type) extends TSpec Q Out where
  /-- The column and the line (`true` the top line) of each qubit. -/
  site : Q → ℕ × Bool

/-- The index of a qubit of a block: `0, …, 48`. -/
def mqIdx : MQ → ℕ
  | .inl p => 7 * p.1.val + p.2.val
  | .inr p => 21 + 14 * p.1.val + 7 * p.2.1.val + p.2.2.val

/-- **The columns of the compiled qubits**: the block of a qubit at the site `s` occupies the
columns `49 sIdx s, …, 49 sIdx s + 48` of the bottom line. -/
def ncol {Q : Type} (site : Q → ℕ × Bool) (x : Q × MQ) : ℕ :=
  49 * sIdx (site x.1) + mqIdx x.2

/-- **The phase of a location**: its smallest site in the numbering `sIdx`, modulo `3`. -/
def lphase {Q : Type} (site : Q → ℕ × Bool) (a : QK Q) : Fin 3 :=
  ⟨((a.qs.map fun q => sIdx (site q)).min?.getD 0) % 3, Nat.mod_lt _ (by norm_num)⟩

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- The steps of the phased compiled circuit of a level. -/
def LSpec.ptime (T : LSpec Q Out) : Fin (T.spec.nc + 2) → ℕ :=
  T.spec.pctime T.time fun j => lphase T.site (T.spec.kind j)

/-- **One level of the tower on two lines**: the Steane compilation in phased windows, converted
to two lines with lanes of `147` ancillas, filled with wait locations. -/
noncomputable def LSpec.next (T : LSpec Q Out) : LSpec (LQ (Q × MQ) 147) Out where
  n := (T.spec.compile.lconv (ncol T.site) 147).wn (T.spec.compile.ltime (ncol T.site) 147 T.ptime)
  spec := (T.spec.compile.lconv (ncol T.site) 147).wfill
    (T.spec.compile.ltime (ncol T.site) 147 T.ptime)
  time := (T.spec.compile.lconv (ncol T.site) 147).wtime
    (T.spec.compile.ltime (ncol T.site) 147 T.ptime)
  site := lsite (ncol T.site)

/-- **The level `0`**: the conversion of `A`, its qubits at the columns `col`, with lanes of `R`
ancillas, one location at a time, filled with wait locations. -/
noncomputable def lbase {n : ℕ} (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) :
    LSpec (LQ Q R) Out where
  n := (A.lconv col R).wn (A.ltime col R fun j => j.val)
  spec := (A.lconv col R).wfill (A.ltime col R fun j => j.val)
  time := (A.lconv col R).wtime (A.ltime col R fun j => j.val)
  site := lsite col

/-- The qubits of the level `k` of the tower on two lines. -/
def ltowerQ (Q : Type) : ℕ → Type
  | 0 => Q
  | k + 1 => LQ (ltowerQ Q k × MQ) 147

instance ltowerQ.instFintype (Q : Type) [Fintype Q] : ∀ k, Fintype (ltowerQ Q k)
  | 0 => inferInstanceAs (Fintype Q)
  | k + 1 =>
    letI := ltowerQ.instFintype Q k
    inferInstanceAs (Fintype (LQ (ltowerQ Q k × MQ) 147))

instance ltowerQ.instDecidableEq (Q : Type) [DecidableEq Q] : ∀ k, DecidableEq (ltowerQ Q k)
  | 0 => inferInstanceAs (DecidableEq Q)
  | k + 1 =>
    letI := ltowerQ.instDecidableEq Q k
    inferInstanceAs (DecidableEq (LQ (ltowerQ Q k × MQ) 147))

instance ltowerQ.instNonempty (Q : Type) [Nonempty Q] : ∀ k, Nonempty (ltowerQ Q k)
  | 0 => inferInstanceAs (Nonempty Q)
  | k + 1 =>
    letI := ltowerQ.instNonempty Q k
    inferInstanceAs (Nonempty (LQ (ltowerQ Q k × MQ) 147))

/-- **The tower on two lines**: the scheduled circuit with sites after `k` levels. -/
noncomputable def ltower (T : LSpec Q Out) : ∀ k, LSpec (ltowerQ Q k) Out
  | 0 => T
  | k + 1 => (ltower T k).next

theorem LSpec.isSched_next {T : LSpec Q Out} (h : T.spec.IsSched T.time) :
    T.next.spec.IsSched T.next.time := by
  dsimp only [LSpec.next]
  exact QSpec.isSched_wfill (QSpec.isSched_ltime (τ := T.ptime)
    (QSpec.isSched_pctime h fun j => lphase T.site (T.spec.kind j)) (ncol T.site) 147)

theorem LSpec.isFull_next {T : LSpec Q Out} (h : T.spec.IsSched T.time) :
    T.next.spec.IsFull T.next.time := by
  dsimp only [LSpec.next]
  exact QSpec.isFull_wfill (QSpec.isSched_ltime (τ := T.ptime)
    (QSpec.isSched_pctime h fun j => lphase T.site (T.spec.kind j)) (ncol T.site) 147)

theorem LSpec.resetFirst_next {T : LSpec Q Out} (h : T.spec.ResetFirst) :
    T.next.spec.ResetFirst :=
  QSpec.resetFirst_wfill (QSpec.resetFirst_lconv h.compile (ncol T.site) 147)
    (T.spec.compile.ltime (ncol T.site) 147 T.ptime)

/-- **Every level of the tower on two lines is a valid schedule.** -/
theorem isSched_ltower {T : LSpec Q Out} (h : T.spec.IsSched T.time) :
    ∀ k, (ltower T k).spec.IsSched (ltower T k).time
  | 0 => h
  | k + 1 => LSpec.isSched_next (isSched_ltower h k)

/-- **No qubit of a level above the level `0` is idle.** -/
theorem isFull_ltower {T : LSpec Q Out} (h : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) : ∀ k, (ltower T k).spec.IsFull (ltower T k).time
  | 0 => hF
  | k + 1 => LSpec.isFull_next (isSched_ltower h k)

/-- **Every level resets every qubit before using it**, if the level `0` does. -/
theorem resetFirst_ltower {T : LSpec Q Out} (h : T.spec.ResetFirst) :
    ∀ k, (ltower T k).spec.ResetFirst
  | 0 => h
  | k + 1 => LSpec.resetFirst_next (resetFirst_ltower h k)

/-- **The number of locations a location of the converted circuit of a level stands for**:
`2 (7 · 147 + 1) (2754 + 2) + 1`, its waits and itself. -/
def lD : ℕ := 2 * 1030 * 2756 + 1

/-- **The factor of the size per level**: the number of locations and the number of qubits are
together multiplied by at most `lF`. -/
def lF : ℕ := 472770 * lD + 14455

/-- **The waits of one level**: a location of the converted circuit of a level stands for at
most `lD` locations of the filled circuit. -/
theorem LSpec.wlen_next_le {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) (y : Fin (T.spec.compile.ln (ncol T.site) 147 + 2)) :
    (T.spec.compile.lconv (ncol T.site) 147).wlen
      (T.spec.compile.ltime (ncol T.site) 147 T.ptime) y ≤ lD :=
  QSpec.wlen_ltime_le (τ := T.ptime)
    (QSpec.isSched_pctime hS fun j => lphase T.site (T.spec.kind j))
    (fun y _ hx => QSpec.gap_pctime_le hS hF (fun j => lphase T.site (T.spec.kind j)) y hx)
    (ncol T.site) 147 y

-- SKEL unit=g15.lcp_sched size=S route=wn_add_two, wlen_next_le, ln_add_two_le, nc_add_two_le
/-- **One level multiplies the number of locations plus the number of qubits by at most
`lF`.** -/
theorem LSpec.next_card_le {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) :
    T.next.n + 2 + Fintype.card (LQ (Q × MQ) 147) ≤ lF * (T.n + 2 + Fintype.card Q) := by
  sorry

/-- **The size of the level `l` of the tower on two lines.** -/
theorem ltower_card_le {T : LSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) :
    ∀ l, (ltower T l).n + 2 + Fintype.card (ltowerQ Q l) ≤ lF ^ l * (T.n + 2 + Fintype.card Q)
  | 0 => le_of_eq (by rw [pow_zero, one_mul]; rfl)
  | l + 1 => by
    have h := LSpec.next_card_le (isSched_ltower hS l) (isFull_ltower hS hF l)
    have ih := ltower_card_le hS hF l
    calc (ltower T (l + 1)).n + 2 + Fintype.card (ltowerQ Q (l + 1))
        ≤ lF * ((ltower T l).n + 2 + Fintype.card (ltowerQ Q l)) := h
      _ ≤ lF * (lF ^ l * (T.n + 2 + Fintype.card Q)) := Nat.mul_le_mul_left _ ih
      _ = lF ^ (l + 1) * (T.n + 2 + Fintype.card Q) := by ring

end MemTower

end HilbertMB
