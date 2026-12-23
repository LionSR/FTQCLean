/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerUniform

/-!
# A universal subalphabet inside a larger gate family

The membership witness gives one actual gate with the same channel
up to a port numbering. This also handles physical global phases.
No approximation procedure is assumed for the larger family.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Alphabet

def Has (H : Alphabet Q) (M : Device Q A B) :=
  ∃ g : H.Symbol, ∃ (i : A ≃ H.input g) (o : B ≃ H.output g),
    ((H.gate g).reindex (move Q i) (move Q o)).map = M.map

def Contains (H G : Alphabet Q) := ∀ g : G.Symbol, H.Has (G.gate g)

theorem contains_self (G : Alphabet Q) : G.Contains G := by
  intro g
  refine ⟨g, Equiv.refl _, Equiv.refl _, ?_⟩
  rw [← forward_route]
  rfl

theorem Contains.script (h : H.Contains G) (u : Script G A B) (ht : u.Timed) :
    ∃ v : Script H A B, v.Timed ∧ v.events = u.events ∧ v.ticks = u.ticks ∧
      v.space = u.space ∧ v.ideal.map = u.ideal.map := by
  induction u with
  | gate j g =>
    obtain ⟨a, i, o, he⟩ := h g
    refine ⟨(Net.gate (G := H) j a).wires i o, True.intro, rfl, rfl, ?_, he⟩
    rw [Net.space, Net.space, Net.space, Fintype.card_congr i, Fintype.card_congr o]
  | thenDo u v hu hv =>
    obtain ⟨a, ha, ea, ta, sa, ma⟩ := hu ht.1
    obtain ⟨b, hb, eb, tb, sb, mb⟩ := hv ht.2
    refine ⟨a.thenDo b, ⟨ha, hb⟩, ?_, ?_, ?_, ?_⟩
    · rw [Net.events, Net.events, ea, eb]
    · rw [Net.ticks, Net.ticks, ta, tb]
    · rw [Net.space, Net.space, sa, sb]
    rw [Script.ideal_then, Script.ideal_then, ma, mb]
  | both u v hu hv =>
    obtain ⟨a, ha, ea, ta, sa, ma⟩ := hu ht.1
    obtain ⟨b, hb, eb, tb, sb, mb⟩ := hv ht.2.1
    refine ⟨a.both b, ⟨ha, hb, ta.trans (ht.2.2.trans tb.symm)⟩, ?_, ?_, ?_, ?_⟩
    · rw [Net.events, Net.events, ea, eb]
    · rw [Net.ticks, Net.ticks, ta, tb]
    · rw [Net.space, Net.space, sa, sb]
    change (tensorDevice a.ideal b.ideal).map = (tensorDevice u.ideal v.ideal).map
    rw [← forward_product, ← forward_product, ma, mb]
  | wires u i o hu =>
    obtain ⟨a, ha, ea, ta, sa, ma⟩ := hu ht
    refine ⟨a.wires i o, ha, ea, ta, sa, ?_⟩
    change (a.ideal.reindex (move Q i) (move Q o)).map =
      (u.ideal.reindex (move Q i) (move Q o)).map
    rw [← forward_route, ← forward_route, ma]

theorem Contains.charge (h : H.Contains G) {u : Script G A B} (hu : u.Charge w t) :
    ∃ v : Script H A B, v.Charge w t ∧ v.ticks = u.ticks ∧ v.ideal.map = u.ideal.map := by
  obtain ⟨v, hv, he, ht, hs, hm⟩ := h.script u hu.timed
  exact ⟨v, ⟨hv, hs.trans_le hu.space, ht.trans_le hu.time, he ▸ hu.size⟩, ht, hm⟩

theorem Contains.pulse (h : H.Contains G) (hp : Script.Pulse G A w) : Script.Pulse H A w := by
  obtain ⟨u, hu, ht, he⟩ := hp
  obtain ⟨v, hv, h1, h2⟩ := h.charge hu
  exact ⟨v, hv, h1.trans ht, h2.trans he⟩

theorem Contains.complete (h : H.Contains G) (hg : Script.Complete G) : Script.Complete H := by
  intro A B
  obtain ⟨w, d, hG⟩ := hg A B
  refine ⟨w, d, hG.work, ?_, fun hp => (hG.rest hp).imp h.pulse h.pulse⟩
  intro M hm ε he hl
  obtain ⟨u, hu, ht⟩ := hG.gates M hm ε he hl
  obtain ⟨v, hv, _, eq⟩ := h.charge hu
  exact ⟨v, hv, by rw [eq]; exact ht⟩

end Alphabet

end

end FTQCLean.AharonovBenOr.LevelReduction
