/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Blocks

/-!
# A gate inventory for the procedures supplied in Definition 20
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

open Target

theorem nonempty_sites (h : Definition20 G W S q ℓ) : Nonempty S :=
  Fintype.card_pos_iff.mp (Nat.one_pos.trans h.code.longer)

/-- Availability in another menu is a local check on the symbols of
the four supplied procedures. An unused symbol needs no representation. -/
structure Inventory (h : Definition20 G W S q ℓ) (H : Alphabet Q) : Prop where
  recovery : Available H.clocked h.recovery
  prepare : Available H.clocked h.prepare
  decode : Available H.clocked h.decode
  procedure : ∀ g, Available H.clocked (h.procedure g)

/-- Identity of the encoded subspace and exact site correspondence.
No spread or threshold premise is part of this relation. -/
structure Follows (h : Definition20 G W S q ℓ) (t : Definition20 H W S q ℓ) : Prop where
  code : h.code = t.code
  recovery : SameSites h.recovery t.recovery
  prepare : SameSites h.prepare t.prepare
  decode : SameSites h.decode t.decode
  procedure : ∀ g, SameSites (h.procedure g) (t.procedure g)

theorem Inventory.of_contains (h : Definition20 G W S q ℓ) (hk : H.Contains G) :
    Inventory h H := by
  have he : H.clocked.Contains G.clocked := by
    intro g
    rcases g with _ | g
    · exact H.clocked_idle
    exact (hk g).clocked
  exact ⟨available_of_contains he _, available_of_contains he _, available_of_contains he _,
    fun _ => available_of_contains he _⟩

theorem SameSites.corrects {u : Script G S S} {v : Script H S S}
    (h : SameSites u v) {c : Code Q S} (hc : Corrects c q u) :
    Corrects c q v := by
  unfold Corrects
  rw [← h.ideal]
  exact hc

theorem SameSites.range {u : Script G S S} {v : Script H S S}
    (h : SameSites u v) {c : Code Q S} (hc : RecoveryRange c u) :
    RecoveryRange c v := by
  unfold RecoveryRange
  rw [← h.ideal]
  exact hc

theorem SameSites.performs {u : Script G A B} {v : Script H A B}
    (h : SameSites u v) {E : Act Q A X} {M : Act Q B X} (hc : Performs u E M) :
    Performs v E M := by
  unfold Performs
  rw [← h.ideal]
  exact hc

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
