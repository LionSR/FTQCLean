/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.LeaderStep

/-!
# Logical action of walks with few local syndrome changes

Compare the cumulative error with a minimum-weight correction
relative to the starting sector. At every step, their difference
is a sum of normalizer elements of weight at most `r`. For a closed
walk the correction is zero.

This is a local-density version of a syndrome-path obstruction
(compare arXiv:2609.40220, Lemma 20). No small bound on total
syndrome weight or total correction weight is required.
-/

open Finset Symp Pauli SimpleGraph

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι}
    {G : κ → Pauli ι} {A : Finset (κ → F2)} {s t : κ → F2} {r m q : ℕ} {α : ℝ}
    {P : Pauli ι} {v : Symp ι F2}

omit [Fintype κ] in
/-- A normalizer element on a union of small components lies in the
span of small normalizer elements. -/
theorem IsGeneratedBy.mem_shortNormalizer_of_components [Finite κ] (hG : S.IsGeneratedBy G)
    (hc : (checkInteraction G).ComponentsLE r (support v)) (hs : sympSyndromeHom G v = 0) :
    v ∈ S.shortNormalizer r := by
  let := Fintype.ofFinite κ
  refine components_induction hc
    (fun x => sympSyndromeHom G x = 0 → x ∈ S.shortNormalizer r)
    (fun _ => Submodule.zero_mem _) ?_ ?_ hs
  · intro x _ hw hx
    have hh := (hG.sympSyndrome_eq_iff x 0).1 (hx.trans (map_zero (sympSyndromeHom G)).symm)
    rw [sub_zero] at hh
    exact mem_shortNormalizer hh hw
  · intro x y _ he hx hy hh
    rw [hh, hammingNorm_zero, eq_comm, Nat.add_eq_zero_iff, hammingNorm_eq_zero,
      hammingNorm_eq_zero] at he
    exact Submodule.add_mem _ (hx he.1) (hy he.2)

variable [DecidableEq ι]

/-- The estimate only has to hold relative to one fixed reference
sector `s`. The reference may have extensive energy. -/
def SparseChanges (G : κ → Pauli ι) (A : Finset (κ → F2)) (s : κ → F2)
    (r q : ℕ) (α : ℝ) : Prop :=
  ∀ t ∈ A, ∀ C, (checkInteraction G).IsConnectedFinset C → r < #C →
    2 * (localDisagreement G s t C : ℝ) < α * (#C - 2 * (q : ℝ))

/-- Every minimum-weight correction for the net syndrome remains
on small components, and agrees with the walk up to the short
normalizer span. This holds even for an open walk. -/
theorem IsGeneratedBy.track_leader (hG : S.IsGeneratedBy G)
    (h : ConfinesComponents G r m α) (hα : 0 ≤ α) (hm : 2 * (m + q) ≤ r)
    (hd : SparseChanges G A s r q α) (hp : SyndromeWalk G A q s P t)
    (hv : IsSyndromeLeader G v) (hs : sympSyndromeHom G v = syndrome G P) :
    (checkInteraction G).ComponentsLE r (support v) ∧ P.toSymp - v ∈ S.shortNormalizer r := by
  induction hp generalizing v with
  | refl =>
    have h0 := hv 0 (by rw [hs, syndrome_one, map_zero])
    rw [weight_zero, Nat.le_zero, weight_eq_zero] at h0
    subst v
    refine ⟨fun C hc _ => (card_le_card hc).trans (by simp), ?_⟩
    simp
  | @step F u hw hu E he _ ih =>
    obtain ⟨x, hx, hsx⟩ := exists_syndromeLeader G F.toSymp
    have hf : sympSyndromeHom G x = syndrome G F := hsx.trans (sympSyndrome_toSymp G F)
    obtain ⟨hc, hn⟩ := ih hx hf
    have hy : sympSyndromeHom G v = sympSyndromeHom G (x + E.toSymp) := by
      rw [hs, syndrome_mul, map_add, hf, add_comm]
      exact congrArg (syndrome G F + ·) (sympSyndrome_toSymp G E).symm
    have ht : s + sympSyndromeHom G x = u := by rw [hf, hw.endpoint]
    have hD := h.step hα hm (e := E.toSymp) he hx hc hv hy ht (hd _ hu)
    refine ⟨hD.mono subset_union_right, ?_⟩
    have hv' : support (x + E.toSymp - v) ⊆ stepSupport x E.toSymp v := by
      rw [sub_eq_add_neg]
      refine (support_add_subset _ _).trans ?_
      rw [support_neg]
      exact union_subset_union (support_add_subset _ _) (Subset.refl _)
    have hu' := hG.mem_shortNormalizer_of_components (hD.mono hv')
      (by rw [map_sub, hy, sub_self])
    rw [GenPauli.toSymp_mul,
      show E.toSymp + F.toSymp - v = (x + E.toSymp - v) + (F.toSymp - x) by abel]
    exact Submodule.add_mem _ hu' hn

/-- A local density constraint suffices for a bound on the space
of all closed walks. -/
theorem IsGeneratedBy.loopSpace_le_of_sparseChanges (hG : S.IsGeneratedBy G)
    (h : ConfinesComponents G r m α) (hα : 0 ≤ α) (hm : 2 * (m + q) ≤ r)
    (hd : SparseChanges G A s r q α) : loopSpace G A q s ≤ S.shortNormalizer r := by
  rintro _ ⟨P, hp, rfl⟩
  have hv : IsSyndromeLeader G 0 := fun _ _ => by simp
  have hn := (hG.track_leader h hα hm hd hp hv (by rw [hp.syndrome_eq_zero, map_zero])).2
  rwa [sub_zero] at hn

end StabCode
