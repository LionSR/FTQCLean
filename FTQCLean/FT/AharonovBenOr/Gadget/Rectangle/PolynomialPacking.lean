/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialLanes

/-!
# One recovery circuit suffices for the field banks

Four disjoint copies are available for a two-letter gate, with a
separate set of addresses for the physical gate tick. A one-letter
gate leaves two copies unused and never samples those locations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open FieldGate

variable {n m : ℕ}

abbrev Packing (I : Type) (n m : ℕ) := ((Bool × Bool × Fin n) ⊕ I) ↪ Fin m

def packing (h : 4 * n + Fintype.card I ≤ m) : Packing I n m :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega))

def repairSlot (e : Packing I n m) (pass row : Bool) : Fin n ↪ Fin m :=
  ⟨fun j => e (.inl (pass, row, j)), fun _ _ h =>
    congrArg Prod.snd (congrArg Prod.snd (Sum.inl.inj (e.injective h)))⟩

def gateSlot (e : Packing I n m) : Γi ↪ Fin m :=
  ⟨fun i => e (.inr i), fun _ _ h => Sum.inr.inj (e.injective h)⟩

def asTwo : two ≃ side one one where
  toFun
    | none => .inl ()
    | some _ => .inr ()
  invFun
    | .inl _ => none
    | .inr _ => some ()
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

variable [Nonempty I] (hp : 0 < f.degree) (G : Alphabet (fieldPorts p))

structure RecoveryCircuit (n : ℕ) where
  net : Stage (extend G) n Γi one one
  wired : f.RoutedRepair hp net
  once : net.events.Nodup
  timed : net.Timed

namespace RecoveryCircuit

variable {f hp G} (u : f.RecoveryCircuit hp G n) (e : Packing I n m)

def copyBank (pass : Bool) : ∀ b, Stage (extend G) m Γi (width b) (width b)
  | false => u.net.index (repairSlot e pass false)
  | true => moveStage asTwo (pairStages (u.net.index (repairSlot e pass false))
      (u.net.index (repairSlot e pass true)))

theorem copy_wired (pass b : Bool) : f.RoutedRepair hp (u.copyBank e pass b) := by
  cases b
  · exact .index _ u.wired
  exact .move asTwo (.pair (.index _ u.wired) (.index _ u.wired))

def banks : f.FieldBanks hp G m where
  first := u.copyBank e false
  second := u.copyBank e true
  slot _ := gateSlot e
  front := u.copy_wired e false
  back := u.copy_wired e true

theorem copy_mem (pass b : Bool) {x : Fin m} (h : x ∈ (u.copyBank e pass b).events) :
    ∃ row i, e (.inl (pass, row, i)) = x := by
  cases b
  · change x ∈ (u.net.index (repairSlot e pass false)).events at h
    rw [Net.events_index] at h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    exact ⟨false, i, hi⟩
  simp only [copyBank, moveStage, pairStages, Net.events, Net.events_index,
    List.mem_append, List.mem_map] at h
  rcases h with ⟨i, _, hi⟩ | ⟨i, _, hi⟩
  · exact ⟨false, i, hi⟩
  exact ⟨true, i, hi⟩

theorem copy_once (pass b : Bool) : (u.copyBank e pass b).events.Nodup := by
  cases b
  · change (u.net.index (repairSlot e pass false)).events.Nodup
    rw [Net.events_index]
    exact u.once.map (repairSlot e pass false).injective
  simp only [copyBank, moveStage, pairStages, Net.events, Net.events_index]
  refine List.nodup_append.mpr ⟨u.once.map (repairSlot e pass false).injective,
    u.once.map (repairSlot e pass true).injective, ?_⟩
  intro x h y k hxy
  subst y
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  obtain ⟨j, _, hj⟩ := List.mem_map.mp k
  have ht : Sum.inl (pass, true, j) = (Sum.inl (pass, false, i) : _ ⊕ I) := e.injective hj
  cases ht

theorem copy_cost (pass b : Bool) :
    (u.copyBank e pass b).Timed ∧
    (u.copyBank e pass b).ticks = u.net.ticks ∧
    (u.copyBank e pass b).space = Fintype.card (width b) * u.net.space ∧
    (u.copyBank e pass b).events.length =
      Fintype.card (width b) * u.net.events.length := by
  have h1 : Fintype.card (width false) = 1 := Fintype.card_unit
  have h2 : Fintype.card (width true) = 2 := by
    change Fintype.card (Option Unit) = 2
    rw [Fintype.card_option, Fintype.card_unit]
  cases b
  · let v := u.net.index (repairSlot e pass false)
    rw [h1, one_mul, one_mul]
    change v.Timed ∧ v.ticks = _ ∧ v.space = _ ∧ v.events.length = _
    exact ⟨(Net.timed_index _ _).mpr u.timed, Net.ticks_index _ _,
      Net.space_index _ _, by rw [show v.events = _ from Net.events_index _ _, List.length_map]⟩
  simp only [copyBank, moveStage, pairStages, Net.Timed, Net.ticks,
    Net.space, Net.events, Net.events_index, Net.timed_index, Net.ticks_index,
    Net.space_index, List.length_append, List.length_map, h2, u.timed,
    two_mul, max_self, and_self]

end RecoveryCircuit

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
