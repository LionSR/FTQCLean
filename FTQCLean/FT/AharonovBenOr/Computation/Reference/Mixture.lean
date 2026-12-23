/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Comparison

/-!
# Joint and signed bounds on the same recorded schedule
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
    [DecidableEq (sites m r J)]

theorem Agrees.joint_bound (h : Agrees E D u b t) (he : E.IsTP) (hd : D.IsTP)
    (ht : b.Timed) {Ω : Type} [Fintype Ω] :
    let z := b.timeline ht
    ∀ p : FaultRecordLaw z.net.Live Ω, (∀ i, p.rates i ≤ strength m w) →
      ∀ d, Diamond (averageMap E D z p d - u.ideal.map)
        (2 * amount m w r (Fintype.card J)) := by
  intro z p hq d
  let L := fun y : Finset z.net.Live × Ω =>
    through E D (z.operate (z.flags y.1) (d y.1 y.2))
  have hl (y) : Diamond (L y) 1 := through_bound he hd (z.operate_tp _ _)
  have hv (y : Finset z.net.Live × Ω)
      (hy : ¬(t.coarse (rowLocation z) y.1).Nonempty) : L y = u.ideal.map := by
    suffices ∀ T : z.Noise (z.flags y.1),
        through E D (z.operate (z.flags y.1) T) = u.ideal.map from this (d y.1 y.2)
    rw [row_marked z y.1]
    intro T
    exact h (pull (rowLocation z) y.1) (not_nonempty_iff_eq_empty.mp hy) _
      (z.operate_tp _ T) (.inl (b.adversarial_mem ht _ T))
  have hh := except_diamond (p := fun y : Finset z.net.Live × Ω => p.joint y.1 y.2)
    (fun _ => p.joint_nonneg _ _) (by rw [Fintype.sum_prod_type]; exact p.stochastic.sum_eq_one)
    hl (Diamond.tp u.ideal_tp) (fun y => (t.coarse (rowLocation z) y.1).Nonempty) hv
  exact hh.mono (mul_le_mul_of_nonneg_left
    (t.failure _ (rowLocation_once z) p hq) (by norm_num))

theorem Agrees.channel (h : Agrees E D u b t) (he : E.IsTP) (hd : D.IsTP)
    (ht : b.Timed) (ho : b.events.Nodup) :
    Channel E D (b.timeline ht) u (strength m w) (2 * amount m w r (Fintype.card J)) := by
  have hs := b.timeline_spec ht
  exact ⟨hs.timed ht, hs.events.nodup_iff.mp ho, fun _ _ => h.joint_bound he hd ht,
    fun _ => h.local_bound he hd ht ho⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
