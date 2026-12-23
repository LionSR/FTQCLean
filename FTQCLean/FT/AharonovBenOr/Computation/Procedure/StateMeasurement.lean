/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.ReferenceOutcomes

/-!
# Exact readout for any incoming state with the paper's marginal guarantee
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open SupportedChannel

theorem ref_identity (ρ : Act Q (side A R) (side A R)) :
    withReference (KrausFamily.single (1 : Act Q A A)) ρ = ρ := by
  rw [withReference, ← forward_product]
  have he : pullPair (KrausFamily.single (1 : Act Q A A)).map
      (KrausFamily.single (1 : Act Q R R)).map = LinearMap.id := by
    apply pull_ext
    intro M N
    simp only [pullPair_apply, KrausFamily.map_single, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, LinearMap.id_apply]
  rw [he, LinearMap.id_apply]

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

theorem state_readout {ρ : Act Q (side one R) (side one R)}
    {σ : Act Q (side S R) (side S R)} (hp : ρ.PosSemidef) (hs : σ.PosSemidef)
    (hin : Deviation (oneBlock S) (fun _ => k) σ
      (withReference (KrausFamily.single h.code.embed) ρ)) :
    let z := h.finishRows
    ∀ (F : Finset z.net.Live), k + F.card ≤ q →
    ∀ (d : z.Fault F) (report : Wire S Q → Wire S Q),
    (∀ x, ∃ t : Finset S, F.card + t.card ≤ q ∧ ∀ i ∉ t, x i = report x i) →
    cq (Reader.voteRow S W.blank ∘ report)
      (view (withReference (z.operate (z.flags F) d) σ)) = cq (oneBasis Q) (view ρ) := by
  let _ := h.universal.alphabet_size
  intro z F hk d report hr
  obtain ⟨s, hx, he⟩ := hin
  have hx' := Limited.card (n := k) hx
  have ha : k ≤ q := Nat.le_of_add_right_le hk
  let D := logical h.code h.recovery
  have hc : CorrectsOn (siteSplit Q s) h.code.embed (1 : Act Q one one) D :=
    fun a b i => h.corrects.logical_reads ha i _ (patch_mem h.code hx' a b)
  have hl := hc.recover h.range.logical_tp h.code.gram (by simp) hs hp he
  rw [ref_identity] at hl
  refine (instrument_agree _ D _ (oneBasis Q) σ ?_).trans (by rw [hl])
  intro o
  refine on_marginal ?_ hs hp he
  intro a b
  have ht := patch_mem h.code hx' a b
  rw [h.corrects.logical_outcome h.range ha ht]
  refine outcome_mul (z.operate_tp _ d) _ _ _ ?_ o
  intro i v x hy
  obtain ⟨t, ht', hu⟩ := hr x
  exact h.finish_vote k F hk d i _ ht x v hy t ht' (report x) hu

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
