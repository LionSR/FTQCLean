/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Ledger

/-!
# Path growth for the translated procedure on the actual schedule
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

variable {p : A → J} {s : B → O} {E₀ : Act Q A X} {u : Script G A B} {v : Script H A B}

theorem reference {D : Device Q A B} {D' : Device Q A B}
    (h : D.map = D'.map) (σ : Act Q (side A R) (side A R)) :
    withReference D σ = withReference D' σ := by
  rw [withReference, withReference, ← forward_product, ← forward_product, h]

/-- The old uniform quantifier travels back through the schedule,
whereas the new adversarial choice travels in the opposite direction. -/
theorem transfer_growth (he : u.ideal.map = v.ideal.map) (hk : u.Timed → v.Timed)
    (hrun : ∀ ht : u.Timed,
      let a := schedule u ht
      let b := schedule v (hk ht)
      ∃ r : b.net.Live ↪ a.net.Live, ∀ F L,
        Permitted a (a.flags (F.map r)) L ↔ Permitted b (b.flags F) L)
    (hs : Spread q ℓ p s E₀ u) :
    Spread q ℓ p s E₀ v := by
  obtain ⟨ht, hs⟩ := hs
  obtain ⟨r, hr⟩ := hrun ht
  let a := schedule u ht
  refine ⟨hk ht, ?_⟩
  intro b R ρ hρ hρ' σ hσ hσ' base f hf F j hj hq bounds hold d
  have hx : r j ∉ F.map r := by simpa using hj
  have hc : (f + (F.map r).card) * ℓ ≤ q - ℓ := by rwa [Finset.card_map]
  have hw := hs R ρ hρ hρ' σ hσ hσ' f hf (F.map r) (r j) hx hc
  have hd := (hr (insert j F) (b.operate (b.flags (insert j F)) d).map).mpr ⟨d, rfl⟩
  rw [Finset.map_insert] at hd
  obtain ⟨z, hz⟩ := hd
  change Deviation s (fun b => bounds b + ℓ)
    (withReference (b.operate (b.flags (insert j F)) d) σ) (withReference v.ideal base)
  rw [← reference hz σ, ← reference he base]
  refine hw bounds ?_ z
  intro i
  obtain ⟨y, hy⟩ := (hr F (a.operate (a.flags (F.map r)) i).map).mp ⟨i, rfl⟩
  change Deviation s bounds (withReference (a.operate (a.flags (F.map r)) i) σ)
    (withReference u.ideal base)
  rw [← reference hy σ, reference he base]
  exact hold y

theorem SameSites.growth [Nonempty Q] (h : SameSites u v) (hs : Spread q ℓ p s E₀ u) :
    Spread q ℓ p s E₀ v :=
  transfer_growth h.ideal h.timed h.schedule_match hs

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
