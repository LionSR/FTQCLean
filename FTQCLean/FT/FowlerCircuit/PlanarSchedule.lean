/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredCircuit
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
# The parallel syndrome-extraction schedule of the planar surface code

This file fixes the coordinates of the planar surface code of Fowler (`1206.0800`, Fig. 1) with
`m + 1` rows and `C` columns of `Z`-checks, and the order north, west, east, south in which every
check, of either type, interacts with its data qubits (`1206.0800`, Fig. 3).

The qubits sit on a square grid. The `Z`-check `(r, c)` is at the grid point `(2 r, 2 c + 1)` and
the `X`-check `(r, c)` at `(2 r + 1, 2 c)`. The data qubits are the *horizontal* ones `(r, c)` at
`(2 r, 2 c)`, between the `Z`-checks `(r, c - 1)` and `(r, c)`, and the *vertical* ones `(r, c)` at
`(2 r + 1, 2 c + 1)`, between the `Z`-checks `(r, c)` and `(r + 1, c)`. The first grid coordinate
increases to the south and the second one to the east. Chains of `X` errors that no `Z`-check
detects run from the left to the right boundary and contain at least `C + 1` data qubits. The code
drawn in the source is `m + 1 = C`.

## Main definitions

* `PlanarCode.Data`, `PlanarCode.XCheck`, `PlanarCode.ZCheck`: qubits and checks.
* `PlanarCode.sched m C`: the schedule.
* `PlanarCode.Gate`, `PlanarCode.Rest`: the `CNOT` gates, and the qubits without a gate in one of
  the four layers, which exist only at the boundary.

## Main results

* `PlanarCode.sched_sX_anc`, `PlanarCode.sched_sZ_anc`: every `Gate` is a gate of the schedule.
* `PlanarCode.exists_gate_of_data`, `PlanarCode.exists_gate_of_anc`: in every layer, every qubit is
  acted on by a gate or listed as resting.
-/

namespace PlanarCode

variable {m C : ℕ}

/-- The data qubits: horizontal ones `Sum.inl (r, c)` at the grid point `(2 r, 2 c)` and vertical
ones `Sum.inr (r, c)` at `(2 r + 1, 2 c + 1)`. -/
abbrev Data (m C : ℕ) : Type := (Fin (m + 1) × Fin (C + 1)) ⊕ (Fin m × Fin C)

/-- The `X`-checks `(r, c)`, at the grid points `(2 r + 1, 2 c)`. -/
abbrev XCheck (m C : ℕ) : Type := Fin m × Fin (C + 1)

/-- The `Z`-checks `(r, c)`, at the grid points `(2 r, 2 c + 1)`. -/
abbrev ZCheck (m C : ℕ) : Type := Fin (m + 1) × Fin C

/-- The ancillas: one for every check. -/
abbrev Anc (m C : ℕ) : Type := XCheck m C ⊕ ZCheck m C

/-- The data qubit on which an `X`-check acts in the layers north, west, east, south. The checks on
the left boundary have no western and those on the right boundary no eastern qubit. -/
def xData (a : XCheck m C) : Fin 4 → Option (Data m C) :=
  ![some (Sum.inl (a.1.castSucc, a.2)),
    Fin.cases none (fun c => some (Sum.inr (a.1, c))) a.2,
    Fin.lastCases none (fun c => some (Sum.inr (a.1, c))) a.2,
    some (Sum.inl (a.1.succ, a.2))]

/-- The data qubit on which a `Z`-check acts in the layers north, west, east, south. The checks in
the first row have no northern and those in the last row no southern qubit. -/
def zData (b : ZCheck m C) : Fin 4 → Option (Data m C) :=
  ![Fin.cases none (fun r => some (Sum.inr (r, b.2))) b.1,
    some (Sum.inl (b.1, b.2.castSucc)),
    some (Sum.inl (b.1, b.2.succ)),
    Fin.lastCases none (fun r => some (Sum.inr (r, b.2))) b.1]

theorem xData_north (r : Fin m) (c : Fin (C + 1)) :
    xData (r, c) 0 = some (Sum.inl (r.castSucc, c)) := rfl

theorem xData_west_zero (r : Fin m) : xData (r, (0 : Fin (C + 1))) 1 = none := rfl

theorem xData_west_succ (r : Fin m) (c : Fin C) : xData (r, c.succ) 1 = some (Sum.inr (r, c)) := rfl

theorem xData_east_last (r : Fin m) : xData (r, Fin.last C) 2 = none := by
  change Fin.lastCases (motive := fun _ => Option (Data m C)) none
    (fun c => some (Sum.inr (r, c))) (Fin.last C) = _
  rw [Fin.lastCases_last]

theorem xData_east_castSucc (r : Fin m) (c : Fin C) :
    xData (r, c.castSucc) 2 = some (Sum.inr (r, c)) := by
  change Fin.lastCases (motive := fun _ => Option (Data m C)) none
    (fun c => some (Sum.inr (r, c))) c.castSucc = _
  rw [Fin.lastCases_castSucc]

theorem xData_south (r : Fin m) (c : Fin (C + 1)) :
    xData (r, c) 3 = some (Sum.inl (r.succ, c)) := rfl

theorem zData_north_zero (c : Fin C) : zData ((0 : Fin (m + 1)), c) 0 = none := rfl

theorem zData_north_succ (r : Fin m) (c : Fin C) :
    zData (r.succ, c) 0 = some (Sum.inr (r, c)) := rfl

theorem zData_west (r : Fin (m + 1)) (c : Fin C) :
    zData (r, c) 1 = some (Sum.inl (r, c.castSucc)) := rfl

theorem zData_east (r : Fin (m + 1)) (c : Fin C) :
    zData (r, c) 2 = some (Sum.inl (r, c.succ)) := rfl

theorem zData_south_last (c : Fin C) : zData (Fin.last m, c) 3 = none := by
  change Fin.lastCases (motive := fun _ => Option (Data m C)) none
    (fun r => some (Sum.inr (r, c))) (Fin.last m) = _
  rw [Fin.lastCases_last]

theorem zData_south_castSucc (r : Fin m) (c : Fin C) :
    zData (r.castSucc, c) 3 = some (Sum.inr (r, c)) := by
  change Fin.lastCases (motive := fun _ => Option (Data m C)) none
    (fun r => some (Sum.inr (r, c))) r.castSucc = _
  rw [Fin.lastCases_castSucc]

/-- The data qubit of a gate of an `X`-check: which check it is, given the layer. -/
theorem xData_eq_some_iff (a : XCheck m C) (k : Fin 4) (q : Data m C) :
    xData a k = some q ↔
      (k = 0 ∧ q = Sum.inl (a.1.castSucc, a.2)) ∨
      (k = 1 ∧ ∃ c, a.2 = Fin.succ c ∧ q = Sum.inr (a.1, c)) ∨
      (k = 2 ∧ ∃ c, a.2 = Fin.castSucc c ∧ q = Sum.inr (a.1, c)) ∨
      (k = 3 ∧ q = Sum.inl (a.1.succ, a.2)) := by
  obtain ⟨r, c⟩ := a
  match k with
  | 0 => simp [xData_north, eq_comm]
  | 1 =>
    refine Fin.cases ?_ (fun c' => ?_) c
    · simp [xData_west_zero, Fin.ext_iff]
    · simp [xData_west_succ, eq_comm]
  | 2 =>
    refine Fin.lastCases ?_ (fun c' => ?_) c
    · simp only [xData_east_last]
      simp [Fin.ext_iff]
      omega
    · simp [xData_east_castSucc, eq_comm]
  | 3 => simp [xData_south, eq_comm]

/-- The data qubit of a gate of a `Z`-check: which check it is, given the layer. -/
theorem zData_eq_some_iff (b : ZCheck m C) (k : Fin 4) (q : Data m C) :
    zData b k = some q ↔
      (k = 0 ∧ ∃ r, b.1 = Fin.succ r ∧ q = Sum.inr (r, b.2)) ∨
      (k = 1 ∧ q = Sum.inl (b.1, b.2.castSucc)) ∨
      (k = 2 ∧ q = Sum.inl (b.1, b.2.succ)) ∨
      (k = 3 ∧ ∃ r, b.1 = Fin.castSucc r ∧ q = Sum.inr (r, b.2)) := by
  obtain ⟨r, c⟩ := b
  match k with
  | 0 =>
    refine Fin.cases ?_ (fun r' => ?_) r
    · simp [zData_north_zero, Fin.ext_iff]
    · simp [zData_north_succ, eq_comm]
  | 1 => simp [zData_west, eq_comm]
  | 2 => simp [zData_east, eq_comm]
  | 3 =>
    refine Fin.lastCases ?_ (fun r' => ?_) r
    · simp only [zData_south_last]
      simp [Fin.ext_iff]
      omega
    · simp [zData_south_castSucc, eq_comm]

variable (m C) in
/-- **The schedule of the planar code**: every check interacts with its data qubits in the order
north, west, east, south, all checks at the same time (Fowler `1206.0800`, Fig. 3). -/
def sched : ParallelSched (Data m C) (XCheck m C) (ZCheck m C) where
  sX := xData
  sZ := zData
  eq_of_sX := by
    rintro ⟨r, c⟩ ⟨r', c'⟩ k q h h'
    rw [xData_eq_some_iff] at h h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, d, hd, rfl⟩ | ⟨rfl, d, hd, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all
  eq_of_sZ := by
    rintro ⟨r, c⟩ ⟨r', c'⟩ k q h h'
    rw [zData_eq_some_iff] at h h'
    rcases h with ⟨rfl, d, hd, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, d, hd, rfl⟩ <;>
      simp_all
  sX_ne_sZ := by
    rintro ⟨r, c⟩ ⟨r', c'⟩ k q h h'
    rw [xData_eq_some_iff] at h
    rw [zData_eq_some_iff] at h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, d, hd, rfl⟩ | ⟨rfl, d, hd, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all

/-! ### Gates and resting qubits -/

/-- The `CNOT` gates of one round, by the type of their check and their direction. The index is the
position of the data qubit in the northern, southern (vertical position for `Z`-checks) and in the
western, eastern directions, so that every index belongs to a gate. -/
inductive Gate (m C : ℕ) : Type
  /-- `X`-check `(r, c)`, northern qubit. -/
  | xN (r : Fin m) (c : Fin (C + 1))
  /-- `X`-check `(r, c + 1)`, western qubit. -/
  | xW (r : Fin m) (c : Fin C)
  /-- `X`-check `(r, c)`, eastern qubit. -/
  | xE (r : Fin m) (c : Fin C)
  /-- `X`-check `(r, c)`, southern qubit. -/
  | xS (r : Fin m) (c : Fin (C + 1))
  /-- `Z`-check `(r + 1, c)`, northern qubit. -/
  | zN (r : Fin m) (c : Fin C)
  /-- `Z`-check `(r, c)`, western qubit. -/
  | zW (r : Fin (m + 1)) (c : Fin C)
  /-- `Z`-check `(r, c)`, eastern qubit. -/
  | zE (r : Fin (m + 1)) (c : Fin C)
  /-- `Z`-check `(r, c)`, southern qubit. -/
  | zS (r : Fin m) (c : Fin C)
  deriving DecidableEq, Fintype

/-- The layer of a gate. -/
def Gate.layer : Gate m C → Fin 4
  | .xN _ _ => 0
  | .xW _ _ => 1
  | .xE _ _ => 2
  | .xS _ _ => 3
  | .zN _ _ => 0
  | .zW _ _ => 1
  | .zE _ _ => 2
  | .zS _ _ => 3

/-- The ancilla of a gate. -/
def Gate.anc : Gate m C → Anc m C
  | .xN r c => Sum.inl (r, c)
  | .xW r c => Sum.inl (r, c.succ)
  | .xE r c => Sum.inl (r, c.castSucc)
  | .xS r c => Sum.inl (r, c)
  | .zN r c => Sum.inr (r.succ, c)
  | .zW r c => Sum.inr (r, c)
  | .zE r c => Sum.inr (r, c)
  | .zS r c => Sum.inr (r.castSucc, c)

/-- The data qubit of a gate. -/
def Gate.data : Gate m C → Data m C
  | .xN r c => Sum.inl (r.castSucc, c)
  | .xW r c => Sum.inr (r, c)
  | .xE r c => Sum.inr (r, c)
  | .xS r c => Sum.inl (r.succ, c)
  | .zN r c => Sum.inr (r, c)
  | .zW r c => Sum.inl (r, c.castSucc)
  | .zE r c => Sum.inl (r, c.succ)
  | .zS r c => Sum.inr (r, c)

/-- The qubits at the boundary that have no gate in one of the four `CNOT` layers. -/
inductive Rest (m C : ℕ) : Type
  /-- The ancilla of the `X`-check `(r, 0)` in the western layer. -/
  | xW (r : Fin m)
  /-- The ancilla of the `X`-check `(r, C)` in the eastern layer. -/
  | xE (r : Fin m)
  /-- The ancilla of the `Z`-check `(0, c)` in the northern layer. -/
  | zN (c : Fin C)
  /-- The ancilla of the `Z`-check `(m, c)` in the southern layer. -/
  | zS (c : Fin C)
  /-- The horizontal data qubit `(m, c)`, which has no `X`-check to its south, in the northern
  layer. -/
  | dN (c : Fin (C + 1))
  /-- The horizontal data qubit `(r, C)`, which has no `Z`-check to its east, in the western
  layer. -/
  | dW (r : Fin (m + 1))
  /-- The horizontal data qubit `(r, 0)`, which has no `Z`-check to its west, in the eastern
  layer. -/
  | dE (r : Fin (m + 1))
  /-- The horizontal data qubit `(0, c)`, which has no `X`-check to its north, in the southern
  layer. -/
  | dS (c : Fin (C + 1))
  deriving DecidableEq, Fintype

/-- The layer in which a boundary qubit rests. -/
def Rest.layer : Rest m C → Fin 4
  | .xW _ => 1
  | .xE _ => 2
  | .zN _ => 0
  | .zS _ => 3
  | .dN _ => 0
  | .dW _ => 1
  | .dE _ => 2
  | .dS _ => 3

/-- The resting qubit. -/
def Rest.qubit : Rest m C → Data m C ⊕ Anc m C
  | .xW r => Sum.inr (Sum.inl (r, 0))
  | .xE r => Sum.inr (Sum.inl (r, Fin.last C))
  | .zN c => Sum.inr (Sum.inr (0, c))
  | .zS c => Sum.inr (Sum.inr (Fin.last m, c))
  | .dN c => Sum.inl (Sum.inl (Fin.last m, c))
  | .dW r => Sum.inl (Sum.inl (r, Fin.last C))
  | .dE r => Sum.inl (Sum.inl (r, 0))
  | .dS c => Sum.inl (Sum.inl (0, c))

/-- The gates listed for `X`-checks are gates of the schedule. -/
theorem sched_sX_anc (g : Gate m C) (a : XCheck m C) (h : g.anc = Sum.inl a) :
    (sched m C).sX a g.layer = some g.data := by
  rcases g with ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ <;>
    simp only [Gate.anc, Sum.inl.injEq, reduceCtorEq] at h <;> subst h
  · rfl
  · rfl
  · exact xData_east_castSucc r c
  · rfl

/-- The gates listed for `Z`-checks are gates of the schedule. -/
theorem sched_sZ_anc (g : Gate m C) (b : ZCheck m C) (h : g.anc = Sum.inr b) :
    (sched m C).sZ b g.layer = some g.data := by
  rcases g with ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ | ⟨r, c⟩ <;>
    simp only [Gate.anc, Sum.inr.injEq, reduceCtorEq] at h <;> subst h
  · rfl
  · rfl
  · rfl
  · exact zData_south_castSucc r c

/-- In every layer, every data qubit is acted on by a gate or is resting. -/
theorem exists_gate_of_data (k : Fin 4) (q : Data m C) :
    (∃ g : Gate m C, g.layer = k ∧ g.data = q) ∨
      ∃ ρ : Rest m C, ρ.layer = k ∧ ρ.qubit = Sum.inl q := by
  rcases q with ⟨r, c⟩ | ⟨r, c⟩
  · match k with
    | 0 =>
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · exact Or.inr ⟨.dN c, rfl, rfl⟩
      · exact Or.inl ⟨.xN r' c, rfl, rfl⟩
    | 1 =>
      refine Fin.lastCases ?_ (fun c' => ?_) c
      · exact Or.inr ⟨.dW r, rfl, rfl⟩
      · exact Or.inl ⟨.zW r c', rfl, rfl⟩
    | 2 =>
      refine Fin.cases ?_ (fun c' => ?_) c
      · exact Or.inr ⟨.dE r, rfl, rfl⟩
      · exact Or.inl ⟨.zE r c', rfl, rfl⟩
    | 3 =>
      refine Fin.cases ?_ (fun r' => ?_) r
      · exact Or.inr ⟨.dS c, rfl, rfl⟩
      · exact Or.inl ⟨.xS r' c, rfl, rfl⟩
  · match k with
    | 0 => exact Or.inl ⟨.zN r c, rfl, rfl⟩
    | 1 => exact Or.inl ⟨.xW r c, rfl, rfl⟩
    | 2 => exact Or.inl ⟨.xE r c, rfl, rfl⟩
    | 3 => exact Or.inl ⟨.zS r c, rfl, rfl⟩

/-- In every layer, every ancilla is acted on by a gate or is resting. -/
theorem exists_gate_of_anc (k : Fin 4) (a : Anc m C) :
    (∃ g : Gate m C, g.layer = k ∧ g.anc = a) ∨
      ∃ ρ : Rest m C, ρ.layer = k ∧ ρ.qubit = Sum.inr a := by
  rcases a with ⟨r, c⟩ | ⟨r, c⟩
  · match k with
    | 0 => exact Or.inl ⟨.xN r c, rfl, rfl⟩
    | 1 =>
      refine Fin.cases ?_ (fun c' => ?_) c
      · exact Or.inr ⟨.xW r, rfl, rfl⟩
      · exact Or.inl ⟨.xW r c', rfl, rfl⟩
    | 2 =>
      refine Fin.lastCases ?_ (fun c' => ?_) c
      · exact Or.inr ⟨.xE r, rfl, rfl⟩
      · exact Or.inl ⟨.xE r c', rfl, rfl⟩
    | 3 => exact Or.inl ⟨.xS r c, rfl, rfl⟩
  · match k with
    | 0 =>
      refine Fin.cases ?_ (fun r' => ?_) r
      · exact Or.inr ⟨.zN c, rfl, rfl⟩
      · exact Or.inl ⟨.zN r' c, rfl, rfl⟩
    | 1 => exact Or.inl ⟨.zW r c, rfl, rfl⟩
    | 2 => exact Or.inl ⟨.zE r c, rfl, rfl⟩
    | 3 =>
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · exact Or.inr ⟨.zS c, rfl, rfl⟩
      · exact Or.inl ⟨.zS r' c, rfl, rfl⟩

end PlanarCode
