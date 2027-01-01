/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Greedy
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalDistance
import FTQCLean.Stabilizer.Decoding.MLDecoding

/-!
# A single reduced-weight shell controls a logical barrier

Use reduced weight modulo any chosen binary subspace of the normalizer.
If weight `r+1` costs more than `b`, every single-site path of height
at most `b` stays at reduced weight at most `r`. Its logical class, if
it closes, is constrained both by the chosen quotient and by the span
of normalizer elements of weight at most `2*r+1`.

For confinement and expansion arguments with the full logical space,
compare arXiv:2506.19219, Lemma 9, and arXiv:2609.40220, Proposition 17.
We use the reduced weight of arXiv:2308.08648, Supplementary Information,
Definition of Reduced Weight. Here one shell suffices and some logical
classes may be sacrificed in advance.
-/

open Pauli Symp Finset FTQC.Greedy

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {G : κ → Pauli ι}
    {A : Finset (κ → F2)} {L : Submodule F2 (Symp ι F2)}
    {q r b : ℕ} {P : Pauli ι} {s t : κ → F2}

namespace Pauli.SyndromeWalk

/-- Restrict a walk to a set containing every reachable endpoint. -/
theorem restrict (h : SyndromeWalk G A q s P t) {B : Finset (κ → F2)}
    (hb : ∀ u E, SyndromeWalk G A q s E u → u ∈ B) : SyndromeWalk G B q s P t := by
  induction h with
  | refl => exact .refl
  | step h ht E he hu ih => exact ih.step (hb _ _ h) E he (hb _ _ (h.step ht E he hu))

/-- A jump of weight at most `q` cannot cross a missing interval of
`q` consecutive reduced weights. The quotient is arbitrary. -/
theorem reducedWeight_le_of_shell (h : SyndromeWalk G A q 0 P t)
    (hs : ∀ E : Pauli ι, syndrome G E ∈ A →
      let d := reducedWeight L.toAddSubgroup weight E.toSymp
      r < d → r + q < d) :
    reducedWeight L.toAddSubgroup weight P.toSymp ≤ r := by
  induction h with
  | refl => exact (reducedWeight_le_self _ _ _).trans (by simp)
  | @step F u h _ E he hu ih =>
    have hw : reducedWeight L.toAddSubgroup weight (E * F).toSymp ≤ r + q := by
      obtain ⟨v, hv, hv'⟩ := exists_reducedWeight_eq L.toAddSubgroup weight F.toSymp
      refine (reducedWeight_le _ _ _ hv).trans ?_
      rw [GenPauli.toSymp_mul, add_assoc]
      refine (weight_add_le _ _).trans ?_
      rw [hv', add_comm]
      exact Nat.add_le_add ih he
    have hm : syndrome G (E * F) ∈ A := by
      rw [syndrome_mul, add_comm, ← zero_add (syndrome G F), h.endpoint]
      exact hu
    exact le_of_not_gt (fun hf => (hs _ hm hf).not_ge hw)

end Pauli.SyndromeWalk

namespace StabCode

/-- Phase-free syndrome map in the form required by linear confinement. -/
def sympSyndromeHom (G : κ → Pauli ι) : Symp ι F2 →+ (κ → F2) where
  toFun := sympSyndrome G
  map_zero' := by ext i; simp [sympSyndrome, syndrome]
  map_add' v w := by ext i; simp [sympSyndrome, syndrome]

private theorem of_coset (hG : S.IsGeneratedBy G) (hl : L ≤ dual S.hat)
    (P : Pauli ι) (h : reducedWeight L.toAddSubgroup weight P.toSymp ≤ r) :
    ∃ F : Pauli ι, F.weight ≤ r ∧ syndrome G F = syndrome G P ∧
      P.toSymp - F.toSymp ∈ L := by
  obtain ⟨v, hv, he⟩ := exists_reducedWeight_eq L.toAddSubgroup weight P.toSymp
  obtain ⟨F, hf⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) (P.toSymp + v)
  refine ⟨F, by rw [GenPauli.weight_def, hf, he]; exact h, ?_, ?_⟩
  · rw [← sympSyndrome_toSymp, ← sympSyndrome_toSymp, hG.sympSyndrome_eq_iff, hf,
      add_sub_cancel_left]
    exact hl hv
  · rw [hf, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact L.neg_mem hv

/-- Every closed walk lies in both spaces. The first restriction is
useful for reduction by stabilizers. The second is useful for reduction
by the full normalizer, even if no low-energy decoder is given. -/
theorem IsGeneratedBy.loopSpace_le_of_shell (hG : S.IsGeneratedBy G)
    (hl : L ≤ dual S.hat) (hs : ∀ E : Pauli ι, syndrome G E ∈ A →
      let d := reducedWeight L.toAddSubgroup weight E.toSymp
      r < d → r + q < d) :
    loopSpace G A q 0 ≤ (L ⊔ S.shortNormalizer r) ⊓ S.shortNormalizer (2 * r + q) := by
  rintro _ ⟨P, hp, rfl⟩
  constructor
  · obtain ⟨F, hf, hf', hv⟩ := of_coset hG hl P (hp.reducedWeight_le_of_shell hs)
    have hn := hG.syndrome_eq_zero_iff.1 (hf'.trans hp.syndrome_eq_zero)
    exact Submodule.mem_sup.2 ⟨_, hv, _, Submodule.subset_span ⟨F, hn, hf, rfl⟩,
      sub_add_cancel _ _⟩
  · classical
    let B := (insert 0 A).filter fun u => ∃ E, SyndromeWalk G A q 0 E u
    have hb (u E) (he : SyndromeWalk G A q 0 E u) : u ∈ B := by
      refine mem_filter.2 ⟨?_, E, he⟩
      cases he with
      | refl => exact mem_insert_self _ _
      | step _ _ _ _ hu => exact mem_insert_of_mem hu
    refine hG.loopSpace_le_of_weight ?_ (hb 0 1 .refl) (hp.restrict hb).mem_loopSpace
    intro u hu
    obtain ⟨E, he⟩ := (mem_filter.1 hu).2
    obtain ⟨F, hf, hf', _⟩ := of_coset hG hl E (he.reducedWeight_le_of_shell hs)
    exact ⟨F, hf, hf'.trans ((zero_add _).symm.trans he.endpoint)⟩

variable [Fintype κ] [DecidableEq κ]

/-- Only the syndrome cost on one reduced-weight shell must be known. -/
theorem IsGeneratedBy.loopSpace_le_of_energy_shell (hG : S.IsGeneratedBy G)
    (hl : L ≤ dual S.hat) (hs : ∀ v, reducedWeight L.toAddSubgroup weight v = r + 1 →
      b < hammingNorm (sympSyndrome G v)) :
    loopSpace G (energyWindow 0 b) 1 0 ≤
      (L ⊔ S.shortNormalizer r) ⊓ S.shortNormalizer (2 * r + 1) := by
  refine hG.loopSpace_le_of_shell hl fun E he hd => ?_
  have hn := mem_energyWindow_zero.1 he
  have hh : reducedWeight L.toAddSubgroup weight E.toSymp ≠ r + 1 := by
    intro hv
    have ht := hs _ hv
    rw [sympSyndrome_toSymp] at ht
    exact ht.not_ge hn
  omega

/-- **Exact count at a separated shell.** If all errors of weight at
most `r` are allowed and the next shell is forbidden, the barrier
profile equals the distance profile at `2*r+1`. This holds for every
quotient by a binary subspace of the normalizer. -/
theorem IsGeneratedBy.barrierQubits_eq_of_shell (hG : S.IsGeneratedBy G)
    (hl : L ≤ dual S.hat) (hr : ContainsBall G (energyWindow 0 b) 0 r)
    (hs : ∀ v, reducedWeight L.toAddSubgroup weight v = r + 1 →
      b < hammingNorm (sympSyndrome G v)) :
    S.barrierQubits G b = S.distanceQubits (2 * r + 1) := by
  have he := le_antisymm ((hG.loopSpace_le_of_energy_shell hl hs).trans inf_le_right)
    (hG.shortNormalizer_le_loopSpace Nat.one_pos hr)
  rw [barrierQubits, distanceQubits, he]

/-- **Partial logical protection from confinement.** Use the
stabilizer quotient and allow logical errors of weight at most `r`.
No lower bound on the ordinary distance is required. -/
theorem IsGeneratedBy.distanceQubits_le_of_shell (hG : S.IsGeneratedBy G)
    (hs : ∀ v, reducedWeight S.hat.toAddSubgroup weight v = r + 1 →
      b < hammingNorm (sympSyndrome G v)) :
    S.distanceQubits r ≤ S.barrierQubits G b := by
  apply ebitNum_mono
  apply dual_le_dual
  exact sup_le le_sup_left ((hG.loopSpace_le_of_energy_shell S.hat_le_dual hs).trans inf_le_left)

/-- Linear confinement in the sense of Xu et al. (arXiv:2308.08648,
Supplementary Information, Definition of Confinement) implies the
single-shell lower bound at any radius inside the confinement range. -/
theorem IsGeneratedBy.distanceQubits_le_of_confined (hG : S.IsGeneratedBy G)
    {γ : ℕ} {α : ℝ}
    (hc : IsLinearConfined S.hat.toAddSubgroup (sympSyndromeHom G) hammingNorm weight γ α)
    (hr : r < γ) (hb : (b : ℝ) < α * (r + 1 : ℕ)) :
    S.distanceQubits r ≤ S.barrierQubits G b := by
  apply hG.distanceQubits_le_of_shell
  intro v hv
  have he := hc v (hv.trans_le hr)
  rw [hv] at he
  exact Nat.cast_lt.1 (hb.trans_le he)

end StabCode
