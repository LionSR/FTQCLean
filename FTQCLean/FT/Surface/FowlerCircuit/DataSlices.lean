/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.OutputLaw
import FTQCLean.FT.Counting.Peierls.ExclusiveConverse

/-!
# Disjoint logical strings in the reset circuit

In each round, the data on the square sublattice have one operation
at each of steps 0, 1, 6 and 7. These are preparations, waits or
measurements. In the basis of the experiment each operation can act
on one horizontal link or have no effect. Every row in each such
time slice is an entire boundary crossing. This includes the first
preparations, last measurements and both side rows.
-/

open Finset

namespace FowlerCircuit.DataSlices

variable {m T : ℕ} {b : CheckBasis}

/-- Round, late/early in that round, and whether this is one of the
two steps with a Hadamard on the X ancillas. -/
abbrev Slice (T : ℕ) := Fin (T + 1) × Bool × Bool

abbrev Site (m T : ℕ) := Fin (8 * T + 8) × TimedOp (Qubit m T)
abbrev Error := (F2 × F2) × F2 × F2

def siteOf (μ : (circuit b m T).Mech) : Site m T := (μ.1, μ.2.1)

def step (r : Slice T) : Fin (8 * T + 8) :=
  ⟨8 * r.1 + (if r.2.1 then if r.2.2 then 6 else 7 else if r.2.2 then 1 else 0),
    by split_ifs <;> omega⟩

theorem step_injective : Function.Injective (step (T := T)) := by
  rintro ⟨r,x,y⟩ ⟨s,z,w⟩ h
  have hv := congrArg Fin.val h
  cases x <;> cases y <;> cases z <;> cases w <;>
    simp [step,Fin.ext_iff] at hv ⊢ <;> omega

/-- An error acts before a measurement and after a preparation or idle. -/
def time (r : Slice T) : ℕ :=
  if (step r).val = 8 * T + 7 then (step r).val else (step r).val + 1

def layer (r : Slice T) : ℕ := r.1 + if r.2.1 then 1 else 0

def data (b : CheckBasis) (T : ℕ) (x y : Fin (m + 1)) : Qubit m T :=
  (Qubit.h x y).role b

def op (b : CheckBasis) (r : Slice T) (x y : Fin (m + 1)) : TimedOp (Qubit m T) :=
  if (step r).val = 0 then .prep b (data b T x y)
  else if (step r).val = 8 * T + 7 then .meas b (data b T x y)
  else .idle (data b T x y)

def site (b : CheckBasis) (r : Slice T × Fin (m + 1)) (x : Fin (m + 1)) : Site m T :=
  (step r.1, op b r.1 x r.2)

def vertex (r : Slice T × Fin (m + 1)) (x : ℕ) : ℤ × ℤ × ℤ :=
  (layer r.1, x, (r.2 : ℕ))

theorem site_injective (b : CheckBasis) :
    Function.Injective (Function.uncurry (site (m := m) (T := T) b)) := by
  rintro ⟨⟨r,y⟩,x⟩ ⟨⟨s,w⟩,z⟩ h
  obtain ⟨hr,he⟩ : step r = step s ∧ op b r x y = op b s z w := Prod.mk.inj h
  obtain rfl := step_injective hr
  have hd : data b T x y = data b T z w := by
    unfold op at he
    split_ifs at he <;> first | exact (TimedOp.prep.inj he).2 |
      exact (TimedOp.meas.inj he).2 | exact TimedOp.idle.inj he
  have heq := congrArg (Qubit.role b) hd
  simp only [data,Qubit.role_role,Qubit.h.injEq] at heq
  rw [heq.1,heq.2]

theorem mem_ops (b : CheckBasis) (r : Slice T) (x y : Fin (m + 1)) :
    op b r x y ∈ (circuit b m T).ops (step r) := by
  rw [FowlerCircuit.mem_ops]
  have hm : (step r).val % 8 = 0 ∨ (step r).val % 8 = 1 ∨ (step r).val % 8 = 6 ∨
      (step r).val % 8 = 7 := by
    unfold step
    split_ifs <;> simp only <;> omega
  unfold op
  split_ifs <;> cases b <;>
    simp only [data,Qubit.role,Qubit.transpose,HasOp,IsMeasured,Waits] <;> grind

theorem time_bounds (r : Slice T) :
    time r ≤ 8 * T + 7 ∧ (time r + lag b) / 8 = layer r ∧
      (time r + (7 - lag b)) / 8 = layer r := by
  have hl := lag_mem b
  rcases r with ⟨r,x,y⟩
  cases x <;> cases y <;> simp [time,step,layer] <;> split_ifs <;> omega

theorem link_data (r : Slice T) (x y : Fin (m + 1)) :
    link b (time r) ((data b T x y).role b) =
      some s(vertex (r,y) x, vertex (r,y) (x + 1 : ℕ)) := by
  obtain ⟨ht,h1,h2⟩ := time_bounds (b := b) r
  rw [data,Qubit.role_role,link,ite_eq_left ht,h1,h2]
  simp [vertex]

theorem frame_data (n : ℕ) (x y : Fin (m + 1)) : frame b n (data b T x y) = b := by
  cases b <;> rfl

/-- An exact evaluation of the circuit-derived link label, for all
sixteen Pauli indices of a selected operation. -/
theorem label (b : CheckBasis) (r : Slice T) (x y : Fin (m + 1)) (P : Error) :
    (matchingGraph b m T).lab (step r, op b r x y, P) =
      if b.flips P.1 = 1 then some s(vertex (r,y) x, vertex (r,y) (x + 1 : ℕ))
      else none := by
  have hw : (op b r x y).wire (frame b (step r)) (frame b ((step r).val + 1)) (step r) P =
      if b.flips P.1 = 1 then some (time r, data b T x y) else none := by
    unfold op time
    split_ifs <;> simp_all [TimedOp.wire,frame_data]
  simp only [matchingGraph,TimedCircuit.wire,mem_ops,ite_true,hw]
  split <;> simp [link_data]

end FowlerCircuit.DataSlices
