/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicRates
import FTQCLean.FT.Hamiltonian.WaitTower
import FTQCLean.FT.Hamiltonian.WaitModel

/-!
# The tower with injected magic states, scheduled, with its waiting steps as locations

The tower `MInj.jlevel` injects a register of raw magic states at every level and has no
schedule: a qubit that waits is coupled to the bath only where the circuit has a wait location.
This file builds the same tower with a schedule constructed at every level and with a wait
location on every qubit at every step between its first and its last location, as
`QHam.towerW` does for Clifford circuits.

* The level `0` is the circuit with one location per time step, filled with waits.
* The next level of a scheduled level is the encoders of the register followed by the
  fault-tolerant simulation of the level; the simulation of the step `j` occupies the steps
  `450 (j + 1)`, …, `450 (j + 1) + 449`, and the encoder of a register qubit the last `18` steps
  of the window before that of its first location. It is then filled with waits.

A wait is owned by the logical location owning a location of the latest step at or before its
own that has a location, so that the rank of the owner is a monotone function of the time step,
as a Hamiltonian model with feed-forward (`QHam.FFHamModel`) requires.

## Main definitions

* `MInj.JLevel.fillW`, `MInj.JLevel.nextW`: a level filled with waits, the next level.
* `QHam.jlevelW M n`, `QHam.jtimeW M n`: the level `n` and its schedule.
* `QHam.jbadToW M n Φ`: the bad locations of the circuit for the faults `Φ` of the level `n`.
* `QHam.jpushW`: the fault-path operators of a level grouped by their bad set.

## Main statements

* `QHam.jgood_levelW`, `QHam.isSched_injTime`, `QHam.isSched_jtimeW`, `QHam.isFull_jtimeW`,
  `QHam.rank_jtimeW`: the invariants of the levels.
* `QHam.card_fibre_nextW_le`: at most `QHam.fillJ` locations are attributed to one location.
* `QHam.card_jlevelW_le`: the size of the level `n`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (magic-state injection), Section 14.3 (concatenation), Definition 15.2 (p. 308) and
Theorem 15.5 (p. 309): every qubit of the computer is in a location at every time step.
-/

open Matrix Finset

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **A location of the latest step at or before `j` that has a location**, `d` if there is
none. -/
noncomputable def lastLoc {L : Type} (τ : L → ℕ) (j : ℕ) (d : L) : L :=
  open Classical in
  if h : ∃ l, τ l ≤ j ∧ ∀ l', τ l' ≤ j → τ l' ≤ τ l then h.choose else d

end QHam

namespace MInj.JLevel

open CSSTower HTower STower ATower MTower MInj QCoh QHam

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **A level filled with waits** along a schedule `τ`: a wait on every alive qubit at every
step without a location on it. The waits carry no flag and are ignored by the decoder; a wait is
owned by the owner of a location of the latest step at or before its own that has a location. -/
noncomputable def fillW (lv : JLevel A R) (τ : lv.B.L → ℕ) : JLevel A R where
  B := wfill lv.B τ
  hadK κ := Sum.elim (lv.hadK κ) fun _ => false
  phK κ := Sum.elim (lv.phK κ) fun _ => false
  roK κ ρ := lv.roK κ fun l => ρ (Sum.inl l)
  own := Sum.elim lv.own fun c : WCell lv.B.prog τ =>
    lv.own (lastLoc τ c.val.1 (wprev lv.B.prog τ c))
  ι := lv.ι
  wl r := Sum.inl (lv.wl r)

/-- **The schedule of the next level**: the simulation of the step `j` in the window of the
steps `450 (j + 1)`, …, `450 (j + 1) + 449`; the `18` locations of the encoder of a register
qubit in the last `18` steps of the window before that of its first location. -/
def injTime (lv : JLevel A R) (τ : lv.B.L → ℕ) : lv.next.B.L → ℕ :=
  Sum.elim (fun x : R × Fin 18 => τ (lv.wl x.1) * 450 + 432 + x.2.val)
    fun s : (sft (fixT lv.B lv.regT)).L => sftTime (fixT lv.B lv.regT) τ s + 450

/-- **The next level with its waiting steps as locations.** -/
noncomputable def nextW (lv : JLevel A R) (τ : lv.B.L → ℕ) : JLevel A R :=
  lv.next.fillW (lv.injTime τ)

/-- The circuit of a logical record of a level filled with waits is the circuit of the record
filled with waits. -/
theorem slice_fillW (lv : JLevel A R) (τ : lv.B.L → ℕ) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ : A.C.L → Bool) :
    ((lv.fillW τ).toI σ).slice κ = wfill ((lv.toI σ).slice κ) τ :=
  rfl

end MInj.JLevel

namespace QHam

open CSSTower HTower STower ATower MTower MInj QCoh

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

variable (A R) in
/-- A level with a time step for every location. -/
structure TLev where
  /-- The level. -/
  lv : JLevel A R
  /-- The time step of every location. -/
  time : lv.B.L → ℕ

/-- The tower with its schedules. -/
noncomputable def jtowerW (M : MagicIn A R) : ℕ → TLev A R
  | 0 => ⟨(jlevel0 M).fillW (seqTime (jlevel0 M).B),
      wtime (jlevel0 M).B.prog (seqTime (jlevel0 M).B)⟩
  | k + 1 => ⟨(jtowerW M k).lv.nextW (jtowerW M k).time,
      wtime (jtowerW M k).lv.next.B.prog ((jtowerW M k).lv.injTime (jtowerW M k).time)⟩

/-- **The tower with injected magic states, scheduled and filled with waits**: its level `n`. -/
noncomputable def jlevelW (M : MagicIn A R) (n : ℕ) : JLevel A R :=
  (jtowerW M n).lv

/-- The schedule of the level `n`. -/
noncomputable def jtimeW (M : MagicIn A R) (n : ℕ) : (jlevelW M n).B.L → ℕ :=
  (jtowerW M n).time

/-- The level `0` is the circuit with one location per time step, filled with waits. -/
theorem jlevelW_zero (M : MagicIn A R) :
    jlevelW M 0 = (jlevel0 M).fillW (seqTime (jlevel0 M).B) :=
  rfl

/-- A level is the next level of the level below, with its waits. -/
theorem jlevelW_succ (M : MagicIn A R) (n : ℕ) :
    jlevelW M (n + 1) = (jlevelW M n).nextW (jtimeW M n) :=
  rfl

/-- The schedule of a level is the schedule of the next level of the level below. -/
theorem jtimeW_succ (M : MagicIn A R) (n : ℕ) :
    jtimeW M (n + 1) = wtime (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) :=
  rfl

/-- **The bad locations of a level** for a set `Φ` of faulty locations of the next level with
its waits: the bad locations (`QHam.jbad`) of the set of the locations to which `Φ` is
attributed, a wait being attributed to the last location before it on its qubit. -/
noncomputable def jbadW (lv : JLevel A R) (τ : lv.B.L → ℕ) (Φ : Finset (lv.nextW τ).B.L) :
    Finset lv.B.L :=
  jbad lv (Φ.image (wattr lv.next.B.prog (lv.injTime τ)))

/-- **The bad locations of the circuit** for a set of faulty locations of the level `n`: the
reduction `QHam.jbadW`, iterated, and the attribution of the waits of the level `0`. -/
noncomputable def jbadToW (M : MagicIn A R) :
    (n : ℕ) → Finset (jlevelW M n).B.L → Finset (jlevel M 0).B.L
  | 0, Φ => Φ.image (wattr (jlevel0 M).B.prog (seqTime (jlevel0 M).B))
  | n + 1, Φ => jbadToW M n (jbadW (jlevelW M n) (jtimeW M n) Φ)

variable {E : Type*} [AddCommMonoid E]

/-- **The fault-path operators of the level `n`, grouped by their bad set in the circuit.** -/
noncomputable def jpushW (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E)
    (Ω : Finset (jlevel M 0).B.L) : E :=
  ∑ Φ with jbadToW M n Φ = Ω, Wt Φ

/-- A sum over the fault paths of the level `n` whose bad set satisfies `P` is the sum of the
grouped operators over the sets satisfying `P`. -/
theorem sum_jpushW (M : MagicIn A R) (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E)
    (P : Finset (jlevel M 0).B.L → Prop) [DecidablePred P] :
    ∑ Ω with P Ω, jpushW M n Wt Ω = ∑ Φ with P (jbadToW M n Φ), Wt Φ := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => P (jbadToW M n Φ))
    (t := univ.filter P) (g := jbadToW M n) (fun Φ hΦ => by simpa using hΦ)]
  refine sum_congr rfl fun Ω hΩ => ?_
  rw [jpushW, filter_filter]
  refine sum_congr (ext fun Φ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.mp hΩ).2, h⟩, fun h => h.2⟩

/-- The number of locations attributed to one location of a level with its waits is at most
this. -/
def fillJ : ℕ := 3600

-- SKEL unit=g15.univ_tower size=L route=induction; JGood of a filled level, JGood.next
/-- **The levels are good**: the invariants `MInj.JGood` hold at every level of the tower with
its waits. -/
theorem jgood_levelW (M : MagicIn A R) (n : ℕ) : JGood A (jlevelW M n) := by
  sorry

-- SKEL unit=g15.univ_tower size=L route=encoders in label order; isSched_sftTime shifted; first
/-- **The next level is scheduled before its waits are added**: two locations of the encoders
and the simulation of a level on a common qubit are performed at different steps, in the order
of the program. -/
theorem isSched_injTime (M : MagicIn A R) (n : ℕ) :
    IsSched (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) := by
  sorry

/-- **The levels are scheduled**: two locations of a level on a common qubit are performed at
different steps, in the order of the program. -/
theorem isSched_jtimeW (M : MagicIn A R) (n : ℕ) :
    IsSched (jlevelW M n).B.prog (jtimeW M n) := by
  cases n
  · exact isSched_wprog (isSched_seqTime _)
  · exact isSched_wprog (isSched_injTime M _)

/-- **Every waiting step is a location**: at every level a location acts on every alive qubit
at every step. -/
theorem isFull_jtimeW (M : MagicIn A R) (n : ℕ) : IsFull (jlevelW M n).B.prog (jtimeW M n) := by
  cases n
  · exact isFull_wprog _ _
  · exact isFull_wprog _ _

-- SKEL unit=g15.univ_tower size=L route=induction; windows of injTime, lastLoc for waits
/-- **A location is scheduled after the locations of smaller rank**: the rank of the logical
location owning a location is a monotone function of its time step. -/
theorem rank_jtimeW (M : MagicIn A R) (n : ℕ) (l l' : (jlevelW M n).B.L)
    (h : A.rk ((jlevelW M n).own l) < A.rk ((jlevelW M n).own l')) :
    jtimeW M n l < jtimeW M n l' := by
  sorry

-- SKEL unit=g15.univ_tower size=L route=card_wattr_fibre_le; encoder gaps below 468 steps
open scoped Classical in
/-- **No qubit waits long**: at most `QHam.fillJ` locations of the next level with its waits
are attributed to one location of the next level. -/
theorem card_fibre_nextW_le (M : MagicIn A R) (n : ℕ) (s : (jlevelW M n).next.B.L) :
    #{x : (jlevelW M (n + 1)).B.L |
      wattr (jlevelW M n).next.B.prog ((jlevelW M n).injTime (jtimeW M n)) x = s} ≤ fillJ := by
  sorry

-- SKEL unit=g15.univ_tower size=L route=two qubits per location at level 0; 468 fillJ a level
/-- **The size of the levels**: the level `n` has at most `(468 · fillJ) ^ n · 3 N²` locations,
`N` the number of locations of the circuit. -/
theorem card_jlevelW_le (M : MagicIn A R) (n : ℕ) :
    Fintype.card (jlevelW M n).B.L ≤ (468 * fillJ) ^ n * (3 * Fintype.card A.C.L ^ 2) := by
  sorry

end QHam
