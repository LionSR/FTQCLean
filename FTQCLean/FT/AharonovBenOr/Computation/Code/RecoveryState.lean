/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.RectangleState

/-!
# A single correction on a deviated state
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.marginal [Nonempty Q] (hc : Corrects c q u) (hk : k ≤ q)
    {ρ : Act Q (side one R) (side one R)} {σ : Act Q (side S R) (side S R)}
    (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (oneBlock S) (fun _ => k) σ
      (withReference (KrausFamily.single c.embed) ρ)) :
    withReference u.ideal σ = withReference (KrausFamily.single c.embed) ρ := by
  obtain ⟨s, hx, he⟩ := hin
  have hx' : s.card ≤ q := (Limited.card (n := k) hx).trans hk
  have hc' : CorrectsOn (siteSplit Q s) c.embed c.embed u.ideal :=
    patches_of_channels fun a =>
      hc.exact s hx' (overwrite s a) (overwrite_tp s a) (overwrite_supported s a)
  exact hc'.recover u.ideal_tp c.gram c.gram hs hp he

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem recovery_state {ρ : Act Q (side one R) (side one R)}
    {σ : Act Q (side S R) (side S R)}
    (hp : ρ.PosSemidef) (htp : ρ.trace = 1) (hs : σ.PosSemidef) (hts : σ.trace = 1)
    (hin : Deviation (oneBlock S) (fun _ => k) σ
      (withReference (KrausFamily.single h.code.embed) ρ)) :
    let z := schedule h.recovery h.repairTime
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ d : z.Fault F, Deviation (oneBlock S) (fun _ => F.card)
      (withReference (z.operate (z.flags F) d) σ)
      (withReference (KrausFamily.single h.code.embed) ρ) := by
  let _ := h.universal.alphabet_size
  intro z F hn d
  have he := ref_congr h.corrects.clean ρ
  rw [ref_comp] at he
  have hclean := (h.corrects.marginal (Nat.le_of_add_right_le hn) hp hs hin).trans he.symm
  have hy := (h.repairSpread rfl).accumulate_state h.repairTime hp htp hs hts hin hclean F
    (by simpa only [mul_one] using hn) d
  dsimp only at hy
  rwa [mul_one, he] at hy

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
