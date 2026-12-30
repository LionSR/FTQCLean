/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Imbalance
import FTQCLean.Stabilizer.FourthRoot.Concentration

/-!
# A fourth-root lower bound on the gate premium

An original converse in the direct readout model. The integer
gap above the leading term controls the off-peak parity charge.
At the same time, the signed tests force the square of this
charge to absorb a term of order the peak load. The argument
starts with an optimal basis and allows degenerate codes.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode.Work

variable {n k r e q L z : ℕ}

private theorem from_partition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {g : κ → Symp ι F2} {p : ι}
    (h : CoreProfile k e r q L (∑ i ∈ univ.erase p, excess g i) z)
    (ho : ∀ j l, form (g j) (g l) = 0) (hu : SeparatedOff g (shortSites g))
    (hr : Fintype.card κ ≤ r) (hl : L ≤ siteLoad g p) (hz : z ≤ narrow g p)
    (hd : 2 * r + (∑ i, excess g i) ≤ e + #(light g 2))
    (hw : q + 2 * #(light g 2) + #(stars g) ≤ 2 * Fintype.card κ)
    (hv : q + 2 * #(light g 2) ≤ Fintype.card κ + #(occupied g)) :
    14 * k.sqrt ≤ (slack k e + 154) ^ 2 := by
  let J := ∑ i ∈ univ.erase p, penalty g i
  have hn : 2 * (∑ i ∈ univ.erase p, excess g i) ≤ J := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (penalty_bounds _ _).1
  have hw' : 6 * r + 4 * q + 5 * siteLoad g p + z + J ≤ 6 * (e + 3) := by
    have h₁ := penalty_budget g p ho (fun i _ => hu.positive i)
    unfold J
    omega
  refine h.net_lower hn (by omega) fun hs => ?_
  obtain ⟨_, hb, _, he⟩ := h.rigidity hs
  have hp := h.slack_ge
  have hq := h.load
  have ht := h.slack_eq
  have hc := h.peak_charge hs
  have ha := h.class_charge hs
  have hh := few_short ho p (by omega)
  have hm : siteLoad g p ≤ Fintype.card κ := card_le_univ _
  rw [← add_sum_erase _ _ (mem_univ p), excess] at hd
  obtain ⟨D, T, S, E, f, hD, hS, hE⟩ := partition_sites hu ho
    (show 3 < siteLoad g p by omega)
  have w : ImbalanceData k.sqrt (slack k e) L z (∑ i ∈ univ.erase p, excess g i) J
      (siteLoad g p) (Fintype.card κ) r #D #S (∑ i ∈ E, siteLoad g i) #(shortSites g) :=
    ⟨hp, hs, hc, ha, hl, hr, hm, by omega, hn, hh, by omega, by omega, hE⟩
  have h₁ := w.separated
  have h₂ := f.peak_odd_bound
  have hi := f.imbalance (by omega) (by omega)
  apply w.price
  unfold J
  rcases hi with h' | h' | h'
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  exact Or.inr (Or.inr (by omega))

private theorem reduced_lower {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hw : ∑ j, (M j).weight ≤ n + 2 * k + premium k)
    (hf : ∀ i t, letter (i, t) ∉ S.hat) (hn : 0 < n) :
    14 * k.sqrt ≤ (slack k (premium k) + 154) ^ 2 := by
  let g := fun j => (M j).toSymp
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have ho (j l) : form (g j) (g l) = 0 :=
    isIsotropic_iff.mp S.isIsotropic_hat _ (toSymp_mem_hat (hm.mem j)) _
      (toSymp_mem_hat (hm.mem l))
  have hs : singles M = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨t, ht⟩ := hm.fixed_of_once hd (mem_filter.mp hi).2
    exact hf i t ht
  obtain ⟨p, q, L, z, h, hl, hz, ha, hb⟩ :=
    core_peak_occupied hm hd hk hw (fun i t ht => (hf i t ht).elim) hn
  rw [hs, card_empty, Nat.sub_zero] at h
  have hu := separate_off_short hm hd hk hw hf
  have hi := incidence_identity g (hm.touched hd)
  rw [Fintype.card_fin] at hi
  change 3 * n + (∑ i, excess g i) = (∑ j, (M j).weight) + #(singles M) + #(light g 2) at hi
  rw [hs, card_empty] at hi
  exact from_partition h ho hu (by rw [Fintype.card_fin]; omega) hl hz
    (show 2 * (n - k) + (∑ i, excess g i) ≤ premium k + #(light g 2) by omega)
    (by rw [Fintype.card_fin]; exact ha) (by rw [Fintype.card_fin]; exact hb)

/-- **A fourth-root correction is unavoidable** for the least
premium over `n+2k`, including degenerate stabilizers of any
physical length. Here `slack k e = 3e + 360 − 23⌊√k⌋`. -/
theorem premium_fourth_square (k : ℕ) :
    14 * k.sqrt ≤ (slack k (premium k) + 154) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  obtain ⟨S, M, hb, hd, hl, hg⟩ := optimum k
  obtain ⟨m, Q, N, _, _, ⟨ha, hd, hl, hw, _⟩, hf⟩ :=
    hb.isGeneratedBy.fixed_free hd hl hg (T := S.rank)
      (fun i => (card_le_univ _).trans_eq (Fintype.card_fin _))
  have hr := Q.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  exact reduced_lower ha.isGeneratedBy hd hl hw hf (by omega)

/-- Integer form of the lower bound, rounding the positive
fourth-root term up to the next integer. -/
theorem premium_fourth_lower (k : ℕ) :
    23 * k.sqrt + ((14 * k.sqrt - 1).sqrt + if k.sqrt = 0 then 0 else 1) ≤
      3 * premium k + 514 := by
  have hh := premium_fourth_square k
  have hl := premium_parity_lower k
  by_cases hk : k.sqrt = 0
  · simp [hk]
  rw [ite_eq_right hk]
  have : (14 * k.sqrt - 1).sqrt < slack k (premium k) + 154 :=
    Nat.sqrt_lt'.mpr (by omega)
  unfold slack at this
  omega

end StabCode.Work
