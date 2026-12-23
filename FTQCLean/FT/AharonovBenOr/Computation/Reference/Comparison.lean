/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Channel
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Identity

/-!
# Exact agreement for each amplified subdraw including inactive slots
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] {E : Device Q A C} {D : Device Q F B}
    {u : Net G J A B} {b : Net G (sites m r J) C F} {η : ℝ}
    {t : Chain m w r (univ : Finset J)}

def Agrees (E : Device Q A C) (D : Device Q F B)
    (u : Net G J A B) (b : Net G (sites m r J) C F)
    (t : Chain m w r (univ : Finset J)) :=
  ∀ s, t.project s = ∅ → ∀ M : Device Q C F, M.IsTP →
    Admitted b (flatten m r (marks s)) M → through E D M = u.ideal.map

theorem Agrees.local_bound (h : Agrees E D u b t) (he : E.IsTP) (hd : D.IsTP)
    (ht : b.Timed) (ho : b.events.Nodup) {d : Hardware G (sites m r J)}
    (hq : d.Close (strength m w)) :
    Diamond (through E D ((b.timeline ht).net.run (fun _ => true) d) - u.ideal.map)
      (2 * amount m w r (Fintype.card J)) := by
  classical
  let _ := Fintype.ofEquiv (J × Address m r) (address m r J).symm
  let T := guarded b d E D
  have hc : Complete T (strength m w) := guarded_complete ho hq (strength_pos _ _).le he hd
  have hp : ∀ s, t.coarse (slotsWire m r J) s = ∅ →
      ∀ a ⊆ s, T (mask (active _) a) = u.ideal.map := by
    intro s hs a ha
    unfold T
    rw [guarded, enlarge (inside_slots ha)]
    exact h (pull (slotsWire m r J) s) hs _ (b.run_tp _ _) (.inr ⟨_, rfl⟩)
  have ht' := t.comparison _ (slots_once m r J) T hc (Diamond.tp u.ideal_tp) hp
  have ha : enabled (active (sites m r J)) = fun _ => true := by
    funext i
    simp [enabled, active]
  unfold T guarded at ht'
  rw [ha] at ht'
  rw [through, (b.timeline_spec ht).run d]
  exact ht'

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
