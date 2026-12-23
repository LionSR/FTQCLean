/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Machine
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Program

/-!
# Retaining an effective alphabet when explicit one-site waits are added
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Selector

def onClock : {A B : Ports} → Net G J A B → Net G.clocked J A B
  | _, _, .gate j g => Net.gate (G := G.clocked) j (some g)
  | _, _, .thenDo u v => .thenDo (onClock u) (onClock v)
  | _, _, .both u v => .both (onClock u) (onClock v)
  | _, _, .wires u i o => .wires (onClock u) i o

theorem onClock_clock (u : Net G J A B) : SameClock u (onClock u) := by
  induction u with
  | gate => exact ⟨rfl, rfl, rfl, id⟩
  | thenDo _ _ hu hv | both _ _ hu hv =>
    constructor <;> simp only [onClock, Net.events, Net.ticks, Net.space, Net.Timed,
      hu.events, hv.events, hu.ticks, hv.ticks, hu.space, hv.space]
    have := hu.timed
    have := hv.timed
    tauto
  | wires _ _ _ hu => exact ⟨hu.events, hu.ticks, hu.space, hu.timed⟩

theorem onClock_ideal (u : Net G J A B) : (onClock u).ideal = u.ideal := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv =>
    change (onClock v).ideal.comp (onClock u).ideal = v.ideal.comp u.ideal
    rw [hu, hv]
  | both u v hu hv =>
    change tensorDevice (onClock u).ideal (onClock v).ideal =
      tensorDevice u.ideal v.ideal
    rw [hu, hv]
  | wires u i o hu =>
    change (onClock u).ideal.reindex (move Q i) (move Q o) =
      u.ideal.reindex (move Q i) (move Q o)
    rw [hu]


def tick (H : Alphabet Q) : Token H.Symbol → Token H.clocked.Symbol
  | .inl g => .inl (some g)
  | .inr p => .inr p

theorem onClock_encode (u : Net H J A B) :
    encode (onClock u) = (encode u).map (tick H) := by
  induction u <;> simp_all only [onClock, encode, List.map_append] <;> rfl

theorem onClock_bits (b : H.clocked.Symbol → Bits) (u : Net H J A B) :
    file (fun g : H.Symbol => b (some g)) (encode u) = file b (encode (onClock u)) := by
  rw [onClock_encode]
  generalize encode u = l
  unfold file
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, lists, lists, ih]
    cases g <;> rfl

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
