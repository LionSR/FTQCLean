/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Toggle

/-!
# An exact decoded channel on every passing record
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

variable {c : Code Q S} {v : Script H S S} {P : Book G S m}
    {u : Net G J A B} [DecidableEq J] [Fintype J] {η : ℝ}

theorem guarded_complete (hu : u.events.Nodup)
    {d : Hardware G J} (hd : d.Close η) (hη : 0 ≤ η) {E : Device Q C A} (he : E.IsTP)
    {D : Device Q B F} (hD : D.IsTP) : Complete (guarded u d E D) η := by
  intro s
  by_cases ho : ∀ i ∈ s, i ∈ u.events
  · rw [included_maps u hu d E D (active J) s ho (fun _ _ => rfl)]
    have hh := (Net.paid_bound hd hη (active J) s u hu ho).comp (Diamond.tp he) (pow_nonneg hη _)
    simpa only [one_mul, mul_one] using (Diamond.tp hD).comp hh zero_le_one
  push Not at ho
  obtain ⟨i, hi, hv⟩ := ho
  rw [unused_maps u d E D _ _ hi hv]
  simpa only [sub_self] using (Diamond.refl (D.map.comp (u.ideal.map.comp E.map))).mono
    (pow_nonneg hη s.card)

variable {t : Chain m w r (univ : Finset J)} {F : Finset (J × Address m r)}

theorem Logical.exact_map (h : Logical c v P u t) (ht : t.project F = ∅)
    {K : Device Q (region S r A) (region S r B)} (hk : K.IsTP)
    (ha : Admitted (P.compile r u) (flatten m r (marks F)) K) :
    (repeatedRead c v r B).map.comp (K.map.comp (repeatedEncode c r A).map) =
      u.ideal.map := by
  have he : ((repeatedRead c v r B).comp
      (K.comp (repeatedEncode c r A))).adjoint.map = u.ideal.adjoint.map := by
    refine LinearMap.ext fun M => ?_
    rw [pull_comp, pull_comp, h F ht K hk ha]
  exact LinearMap.ext fun M => by
    rw [← map_of_pull he]
    simp only [LinearMap.comp_apply, KrausFamily.map_comp]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
