/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.MissingChecks
import FTQCLean.Machine.Transport.Network.NetworkChecks

/-!
# Transport demand after pruning interrupted links

Complete the same subspace of surviving checks for the whole partition.
The number of parts a check can touch is bounded both by its weight and
by the size of a coarsening. Either bound can be used without requiring
a sparse parity-check matrix for the actual measurement.
-/

open Finset Symp Module StabCode AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport

variable {A δ B J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {L : List (MaskedLayer A)} {C : StabCode δ} {M : B → Pauli δ} {G : J → Pauli δ}
  {w t d : ℕ} {pos : δ → Point} {E : List Link}

/-- Upper bound on blocks touched by a check after merging. -/
def blockWidth (n d w : ℕ) : ℕ := min w (max 1 (2 * n / d))

/-- For `m = blockWidth n d w > 2` this is `⌈m k / (m - 2)⌉ - m t`,
clamped at zero. A smaller width forces zero encoded qubits. -/
def survivingDemand (n k d w t : ℕ) : ℕ :=
  let m := blockWidth n d w
  (m * k + (m - 2) - 1) / (m - 2) - m * t

theorem common_demand (hd : C.DistGE d) (hd' : 0 < d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    {V : Submodule F2 (Symp δ F2)} (hv : V ≤ C.hat) (ht : C.rank ≤ finrank F2 V + t)
    (hp : ∀ U, pairCount (V.map (Symp.restrict (sites pos U : Set δ))) ≤ crossings E U) :
    CutDemand pos E d (survivingDemand (Fintype.card δ) C.numLogical d w t) := by
  classical
  intro F hf
  obtain ⟨D, hD, hn, he⟩ := hf.coarsen hd' E
  obtain ⟨f, h⟩ := hD.label
  rw [card_univ] at hn
  let m := blockWidth (Fintype.card δ) d w
  have hc (i : ↥D) : C.IsCorrectable (Fintype.fiber f i : Set δ) := by
    rw [h]
    exact isCorrectable_of_card_lt hd _ (hD.small _ i.property)
  have hm (j : J) : ((G j).support.image f).card ≤ m :=
    le_min (card_image_le.trans (hw j)) ((card_le_univ _).trans ((Fintype.card_coe D).trans_le hn))
  have hsum : (∑ i, pairCount (V.map (Symp.restrict (Fintype.fiber f i : Set δ)))) ≤
      ∑ U ∈ F, crossings E U := by
    refine le_trans ?_ he
    rw [← sum_attach D]
    exact sum_le_sum (s := univ) fun i _ => by rw [h]; exact hp i.val
  change (m * C.numLogical + (m - 2) - 1) / (m - 2) - m * t ≤ _
  by_cases hm' : 0 < m - 2
  · have hi := (hG.shared_loss f hc hm hv).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add hsum (Nat.mul_le_mul_left m
        (show C.rank - finrank F2 V ≤ t by omega))))
    rw [mul_comm (m - 2)] at hi
    rw [Nat.sub_le_iff_le_add, Nat.div_le_iff_le_mul hm']
    omega
  rw [Nat.eq_zero_of_not_pos hm', Nat.div_zero, Nat.zero_sub]
  exact Nat.zero_le _

/-- **Conditional transport demand.** A single score controls the
sum of crossings for every partition into regions smaller than distance. -/
theorem mix_demand (hr : Schedule.run (Machine params A) c σ = some tr)
    (ha : Aligned params c σ L) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 0 < d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w)
    (g f : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ)
    (hs : 1 < 2 ^ (t + 1) * mix L (wordScore M g f a s F)) :
    CutDemand (Conf.pos tr.finalConf ∘ f) (wireNetwork params c σ L) d
      (survivingDemand (Fintype.card δ) C.numLogical d w t) :=
  common_demand hd hd' hG hw inf_le_left (mix_rank hM g f a s F hs)
    (network_checks hr ha f C)

end AtomArray.Transport
