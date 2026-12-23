/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Subalphabet

/-!
# Replacing an instruction by a fixed number of clock ticks

Every replacement has the same width as the instruction, including
when a wire is created or dropped. At a parallel node the equality
of durations is preserved by a common time multiplier.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Alphabet

def Realizes (H : Alphabet Q) (M : Device Q A B) (m k : ℕ) :=
  ∃ v : Script H A B, v.Timed ∧ v.ticks = m ∧ v.events.length ≤ k ∧
    v.space = arity A B ∧ v.ideal.map = M.map

def Replaces (H G : Alphabet Q) (m k : ℕ) :=
  ∀ g : G.Symbol, H.Realizes (G.gate g) m k

theorem Replaces.script (h : H.Replaces G m k) (u : Script G A B) (ht : u.Timed) :
    ∃ v : Script H A B, v.Timed ∧ v.ticks = m * u.ticks ∧
      v.events.length ≤ k * u.events.length ∧ v.space = u.space ∧
      v.ideal.map = u.ideal.map := by
  induction u with
  | gate j g =>
    obtain ⟨v, hv, hit, he, hs, ha⟩ := h g
    refine ⟨v, hv, ?_, ?_, hs, ha⟩
    · rw [Net.ticks, mul_one, hit]
    simpa only [Net.events, List.length_singleton, mul_one] using he
  | thenDo u v hu hv =>
    obtain ⟨a, ha, ta, ea, sa, ma⟩ := hu ht.1
    obtain ⟨b, hb, tb, eb, sb, mb⟩ := hv ht.2
    refine ⟨a.thenDo b, ⟨ha, hb⟩, ?_, ?_, ?_, ?_⟩
    · rw [Net.ticks, Net.ticks, ta, tb, Nat.mul_add]
    · rw [Net.events, Net.events, List.length_append, List.length_append, Nat.mul_add]
      exact Nat.add_le_add ea eb
    · rw [Net.space, Net.space, sa, sb]
    rw [Script.ideal_then, Script.ideal_then, ma, mb]
  | both u v hu hv =>
    obtain ⟨a, ha, ta, ea, sa, ma⟩ := hu ht.1
    obtain ⟨b, hb, tb, eb, sb, mb⟩ := hv ht.2.1
    have ht' : a.ticks = b.ticks := by rw [ta, tb, ht.2.2]
    refine ⟨a.both b, ⟨ha, hb, ht'⟩, ?_, ?_, ?_, ?_⟩
    · rw [Net.ticks, Net.ticks, ht', ht.2.2, max_self, max_self, tb]
    · rw [Net.events, Net.events, List.length_append, List.length_append, Nat.mul_add]
      exact Nat.add_le_add ea eb
    · rw [Net.space, Net.space, sa, sb]
    change (tensorDevice a.ideal b.ideal).map = (tensorDevice u.ideal v.ideal).map
    rw [← forward_product, ← forward_product, ma, mb]
  | wires u i o hu =>
    obtain ⟨a, ha, ta, ea, sa, ma⟩ := hu ht
    refine ⟨a.wires i o, ha, ta, ea, sa, ?_⟩
    change (a.ideal.reindex (move Q i) (move Q o)).map =
      (u.ideal.reindex (move Q i) (move Q o)).map
    rw [← forward_route, ← forward_route, ma]

end Alphabet

end

end FTQCLean.AharonovBenOr.LevelReduction
