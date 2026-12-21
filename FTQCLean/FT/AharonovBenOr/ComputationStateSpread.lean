/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ComputationOnePassState

/-!
# Counting fresh faults on a correlated input, with no channel description of that input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem ref_congr {D K : Device Q A B} (he : D.map = K.map)
    (σ : Act Q (side A R) (side A R)) :
    withReference D σ = withReference K σ := by
  rw [withReference, withReference, ← forward_product, ← forward_product, he]

theorem ref_comp (K : Device Q B C) (D : Device Q A B)
    (σ : Act Q (side A R) (side A R)) :
    withReference (K.comp D) σ = withReference K (withReference D σ) := by
  rw [withReference, withReference, withReference,
    ← forward_product, ← forward_product, ← forward_product, ← LinearMap.comp_apply]
  apply LinearMap.congr_fun
  apply pull_ext
  intro M N
  simp only [LinearMap.comp_apply, pullPair_apply, KrausFamily.map_comp,
    KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

variable {u : Script G A B} {p : A → J} {a : B → O} {E : Act Q A X}

theorem Spread.accumulate_state [Nonempty Q] (h : Spread q ℓ p a E u)
    (ht : u.Timed) {ρ : Act Q (side X R) (side X R)} {σ : Act Q (side A R) (side A R)}
    (hp : ρ.PosSemidef) (htp : ρ.trace = 1) (hs : σ.PosSemidef) (hts : σ.trace = 1)
    (hin : Deviation p (fun _ => s) σ (withReference (KrausFamily.single E) ρ))
    (hclean : withReference u.ideal σ =
      withReference u.ideal (withReference (KrausFamily.single E) ρ))
    (F : Finset (schedule u ht).net.Live) (hb : (s + F.card) * ℓ ≤ q)
    (e : (schedule u ht).Fault F) :
    let z := schedule u ht
    Deviation a (fun _ => F.card * ℓ) (withReference (z.operate (z.flags F) e) σ)
      (withReference u.ideal (withReference (KrausFamily.single E) ρ)) := by
  let z := schedule u ht
  obtain ⟨_, hc⟩ := h
  dsimp only
  induction F using Finset.induction_on with
  | empty =>
    rw [ref_congr (unmarked ht e), hclean]
    exact .refl _ _ _
  | @insert j F hj ih =>
    rw [card_insert_of_notMem hj, ← Nat.add_assoc, Nat.add_mul, one_mul] at hb
    obtain ⟨d⟩ := noise_exists z (z.flags F)
    have hi := ih (by omega) d
    have hstep := hc R ρ hp htp σ hs hts s hin F j hj (by omega) d e (fun _ => F.card * ℓ) hi
    simpa only [card_insert_of_notMem hj, Nat.add_mul, one_mul] using hstep

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
