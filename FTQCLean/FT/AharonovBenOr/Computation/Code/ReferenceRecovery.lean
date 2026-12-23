/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReferencePatches

/-!
# The complementary-marginal lemma with a reference
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem extend_gram (R : Ports) {E : Act Q A X} (hg : Eᴴ * E = 1) :
    (extend R E)ᴴ * extend R E = 1 := by
  have he : (KrausFamily.single E).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hg]
  have ht : (tensorDevice (KrausFamily.single E) (KrausFamily.single (1 : Act Q R R))).IsTP :=
    (he.prod (Coding.identity_tp _ _)).reindex _ _
  rw [KrausFamily.isTP_iff_effect_eq_one] at ht
  change (∑ _ : Unit × Unit, (extend R E)ᴴ * extend R E) = 1 at ht
  simpa only [Fintype.sum_prod_type, Fintype.sum_unique] using ht

variable {D : Device Q A B} {E : Act Q A X} {V : Act Q B X} {s : Finset A}

theorem CorrectsOn.with_reference (hc : CorrectsOn (siteSplit Q s) E V D) (R : Ports) :
    CorrectsOn (isolate Q R s) (extend R E) (extend R V)
      (tensorDevice D (KrausFamily.single (1 : Act Q R R))) := by
  intro d b i
  obtain ⟨a, ha⟩ := hc d b i.1
  refine ⟨a, ?_⟩
  change extend R (D.op i.1) * patch (isolate Q R s) d b (extend R E) = _
  rw [extend_patch, extend_mul, ha, extend_smul]

theorem CorrectsOn.recover [Nonempty Q] (hc : CorrectsOn (siteSplit Q s) E V D)
    (hd : D.IsTP) (hg : Eᴴ * E = 1) (hv : Vᴴ * V = 1)
    {σ : Act Q (side A R) (side A R)} {ρ : Act Q (side X R) (side X R)}
    (hs : σ.PosSemidef) (hp : ρ.PosSemidef)
    (he : outside s σ = outside s (withReference (KrausFamily.single E) ρ)) :
    withReference D σ = withReference (KrausFamily.single V) ρ := by
  rw [extend_single]
  rw [extend_single, outside_eq, outside_eq] at he
  exact (hc.with_reference R).arbitrary ((hd.prod (Coding.identity_tp _ _)).reindex _ _)
    (extend_gram R hg) (extend_gram R hv) (fun _ => Classical.arbitrary Q) hs hp he

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
