/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ComputationQuiet
import FTQCLean.FT.AharonovBenOr.ComputationReferenceInput

/-!
# Adding faults on one physical ledger under Definition 17

The numerical test uses the published product (f + k)ℓ. The clean
channel for the chosen input has to be proved separately.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem Deviation.refl (p : A → J) (b : J → ℕ) (ρ : Act Q (side A R) (side A R)) :
    Deviation p b ρ ρ := by
  refine ⟨∅, fun j => ?_, rfl⟩
  simp

variable {u : Script G A B} {p : A → J} {a : B → O} {E : Act Q A X}
    {D : Device Q X A}

theorem Spread.accumulate [Nonempty Q] (h : Spread q ℓ p a E u)
    (ht : u.Timed) (hD : D.IsTP)
    (hin : Deviation p (fun _ => s) (probe D) (probe (KrausFamily.single E)))
    (hclean : (u.ideal.comp D).map = (u.ideal.comp (KrausFamily.single E)).map)
    (F : Finset (schedule u ht).net.Live) (hb : (s + F.card) * ℓ ≤ q)
    (e : (schedule u ht).Fault F) :
    let z := schedule u ht
    Deviation a (fun _ => F.card * ℓ)
      (probe ((z.operate (z.flags F) e).comp D))
      (probe (u.ideal.comp (KrausFamily.single E))) := by
  let z := schedule u ht
  obtain ⟨_, hc⟩ := h
  dsimp only
  induction F using Finset.induction_on with
  | empty =>
    have he : ((z.operate (z.flags ∅) e).comp D).map = (u.ideal.comp D).map := by
      apply LinearMap.ext
      intro M
      rw [KrausFamily.map_comp, KrausFamily.map_comp, unmarked ht]
    rw [probe_congr (he.trans hclean)]
    exact .refl _ _ _
  | @insert j F hj ih =>
    rw [card_insert_of_notMem hj, ← Nat.add_assoc, Nat.add_mul, one_mul] at hb
    obtain ⟨d⟩ := noise_exists z (z.flags F)
    have hi := ih (by omega) d
    have h' := hc X (source Q X) (source_pos Q X) (source_trace Q X)
      (probe D) (probe_positive D) (probe_trace hD)
    simp only [source_probe, probe_forward] at h'
    have hstep := h' s hin F j hj (by omega) d e (fun _ => F.card * ℓ) hi
    simpa only [card_insert_of_notMem hj, Nat.add_mul, one_mul] using hstep

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
