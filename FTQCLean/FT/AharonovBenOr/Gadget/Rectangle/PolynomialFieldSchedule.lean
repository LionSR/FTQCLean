/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialPacking

/-!
# Exact times and resource bounds for all field symbols

Each level expansion reuses an address space across distinct parents.
Within a recipe only the actual locations count. Neither unused
addresses nor an unused row of a one-letter gate enter its volume.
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

namespace RecoveryCircuit

variable [Nonempty I] {f} {hp : 0 < f.degree} {G : Alphabet (fieldPorts p)}
    {n m : ℕ} {b : Bool} (u : f.RecoveryCircuit hp G n) (e : Packing I n m)

theorem tick_once {C : Ports} {v : Stage (extend G) m Γi (width b) C}
    (hs : Tick (gateSlot e) v) :
    ((u.copyBank e false b).thenDo ((u.copyBank e true b).thenDo v)).events.Nodup := by
  have cut (pass : Bool) : List.Disjoint (u.copyBank e pass b).events
      v.events := by
    intro x hx hy
    obtain ⟨r, i, hi⟩ := u.copy_mem e pass b hx
    obtain ⟨j, hj⟩ := (hs.used _).mp hy
    exact Sum.inl_ne_inr (e.injective (hi.trans hj.symm))
  refine List.nodup_append'.mpr ⟨u.copy_once e false b,
    List.nodup_append'.mpr ⟨u.copy_once e true b, hs.once, cut true⟩, ?_⟩
  intro x hx hy
  rcases List.mem_append.mp hy with hr | hr
  · obtain ⟨r, i, hi⟩ := u.copy_mem e false b hx
    obtain ⟨s, j, hj⟩ := u.copy_mem e true b hr
    cases e.injective (hi.trans hj.symm)
  exact cut false hx hr

theorem field_once (g : FieldGate p b) : ((u.banks e).protect g).events.Nodup :=
  u.tick_once e (f.lane_spec G (gateSlot e) g).toTick

theorem field_timed (g : FieldGate p b) : ((u.banks e).protect g).Timed :=
  ⟨(u.copy_cost e false b).1, (u.copy_cost e true b).1, (f.lane_spec G (gateSlot e) g).timed⟩

theorem field_ticks (g : FieldGate p b) :
    ((u.banks e).protect g).ticks = u.net.ticks + (u.net.ticks + 1) := by
  rw [FieldBanks.duration]
  exact congrArg₂ Nat.add (u.copy_cost e false b).2.1
    (congrArg (· + 1) (u.copy_cost e true b).2.1)

theorem field_space (g : FieldGate p b) :
    ((u.banks e).protect g).space =
      Fintype.card (width b) * max u.net.space (Fintype.card I) := by
  change max (u.copyBank e false b).space (max (u.copyBank e true b).space
    (f.lane G (gateSlot e) g).space) = _
  rw [(u.copy_cost e false b).2.2.1, (u.copy_cost e true b).2.2.1,
    (f.lane_spec G (gateSlot e) g).space, max_self, ← max_assoc,
    max_self, mul_max_of_nonneg _ _ (Nat.zero_le _),
    Nat.mul_comm (Fintype.card (positionsOf I).Carrier)]
  rfl

theorem field_volume (g : FieldGate p b) :
    ((u.banks e).protect g).events.length =
      2 * Fintype.card (width b) * u.net.events.length + Fintype.card I := by
  rw [FieldBanks.volume]
  change (u.copyBank e false b).events.length +
    ((u.copyBank e true b).events.length + Fintype.card I) = _
  rw [(u.copy_cost e false b).2.2.2, (u.copy_cost e true b).2.2.2, mul_assoc, two_mul,
    add_assoc]

end RecoveryCircuit

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
