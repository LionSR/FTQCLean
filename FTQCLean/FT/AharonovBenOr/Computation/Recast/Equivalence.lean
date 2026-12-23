/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Growth
import FTQCLean.FT.AharonovBenOr.Network.Basis.Canonical

/-!
# A bijection of physical paths and equivalence of the two spread tests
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

variable {u : Script G A B} {v : Script H A B}

theorem sites_count (hu : u.Timed) :
    Fintype.card (schedule u hu).net.Live = u.events.length := by
  have he : Reorders (Script.place u le_rfl) (schedule u hu).net := Net.timeline_spec _ _
  refine (Fintype.card_coe (schedule u hu).net.events.toFinset).trans ?_
  rw [List.toFinset_card_of_nodup (schedule_once u hu),
    ← he.events.length_eq, ← Entrance.forget_length, Script.place_forget]

theorem SameSites.timed_iff {x : Net G J A B} {y : Net H J A B} (h : SameSites x y) :
    x.Timed ↔ y.Timed := by
  induction h with
  | gate => exact Iff.rfl
  | seq _ _ h k => exact and_congr h k
  | par p q h k => simp only [Net.Timed, h, k, p.ticks, q.ticks]
  | ports _ _ _ h => exact h

theorem SameSites.identify [Nonempty Q] (h : SameSites u v) (hu : u.Timed) :
    let a := schedule u hu
    let b := schedule v (h.timed hu)
    ∃ r : b.net.Live ≃ a.net.Live, ∀ F L,
      Permitted a (a.flags (F.map r.toEmbedding)) L ↔ Permitted b (b.flags F) L := by
  obtain ⟨r, hr⟩ := h.schedule_match hu
  have hc : Fintype.card (schedule v (h.timed hu)).net.Live =
      Fintype.card (schedule u hu).net.Live := by
    rw [sites_count, sites_count, h.events]
  exact ⟨Equiv.ofBijective r
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨r.injective, hc⟩), hr⟩

theorem SameSites.spread_iff [Nonempty Q] (h : SameSites u v)
    {p : A → J} {s : B → O} {E : Act Q A X} :
    Spread q ℓ p s E u ↔ Spread q ℓ p s E v := by
  refine ⟨h.growth, transfer_growth h.ideal.symm h.timed_iff.mpr ?_⟩
  intro hv
  obtain ⟨r, hr⟩ := h.identify (h.timed_iff.mpr hv)
  refine ⟨r.symm.toEmbedding, fun F L => ?_⟩
  have he := hr (F.map r.symm.toEmbedding) L
  have hF : (F.map r.symm.toEmbedding).map r.toEmbedding = F := by
    ext j
    simp
  rw [hF] at he
  exact he.symm

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
