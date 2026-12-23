/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ChoiWitness

/-!
# The clean correction is exact on all encoded matrix units
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem Code.channel (c : Code Q S) : (KrausFamily.single c.embed).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, c.gram]

theorem Corrects.exact (h : Corrects c q u) (s : Finset S) (hs : s.card ≤ q)
    (N : Device Q S S) (ht : N.IsTP)
    (hl : ∀ i, Matrix.IsSupportedOn (X := fun _ : S => Q) (N.op i) s) :
    (u.ideal.comp (N.comp (KrausFamily.single c.embed))).map =
      (KrausFamily.single c.embed).map := by
  apply Calibrate.table_injective
  ext ⟨a, i⟩ ⟨b, j⟩
  change (u.ideal.comp (N.comp (KrausFamily.single c.embed))).map
    (Matrix.single i j 1) a b =
      (KrausFamily.single c.embed).map (Matrix.single i j 1) a b
  rw [KrausFamily.map_comp, KrausFamily.map_comp, KrausFamily.map_single, h s hs N ht hl i j]

theorem Corrects.clean (h : Corrects c q u) :
    (u.ideal.comp (KrausFamily.single c.embed)).map =
      (KrausFamily.single c.embed).map := by
  have hp : Matrix.IsSupportedOn (X := fun _ : S => Q) (1 : Act Q S S) ∅ := by
    have e := product_support (s := (∅ : Finset S)) (R := fun _ => (1 : Mat Q Q))
      (fun _ _ => rfl)
    rwa [bank_one] at e
  have he := h.exact ∅ (by simp) (KrausFamily.single 1) (Coding.identity_tp Q S)
    (fun _ => hp)
  refine Eq.trans ?_ he
  apply LinearMap.ext
  intro M
  simp only [KrausFamily.map_comp, KrausFamily.map_single, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem Performs.channel {E : Act Q A X} {V : Act Q B X} {v : Script G A B}
    (h : Performs v E V) :
    (v.ideal.comp (KrausFamily.single E)).map = (KrausFamily.single V).map := by
  apply LinearMap.ext
  intro M
  rw [KrausFamily.map_comp, KrausFamily.map_single, KrausFamily.map_single, h]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
