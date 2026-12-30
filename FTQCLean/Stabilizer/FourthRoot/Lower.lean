/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Imbalance

/-!
# A fourth-root lower bound on the gate premium

An original converse in the direct readout model. The integer
gap above the leading term controls the off-peak excess. At
the same time, the two signed tests force the square of this
excess to absorb a term of order the peak load. The argument
starts with an optimal basis and allows degenerate codes.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode.Work

variable {n k r e q L B z : ℕ}

/-- For a gap on the fourth-root scale, the moment and cut
inequalities locate the peak to within an additive constant. -/
theorem CoreProfile.close (h : CoreProfile k e r q L B z)
    (hs : 11 * slack k e ≤ k.sqrt) (ht : 2 * slack k e ^ 2 ≤ k.sqrt) :
    3 * k.sqrt ≤ L + 34 ∧ 4 * k.sqrt ≤ L + z + 103 ∧ B + 62 ≤ slack k e := by
  obtain ⟨_, hb, hl, _⟩ := h.rigidity hs
  have he := (h.concentrated_regime hs).1
  have hc : 2 * B ^ 2 ≤ 9 * k.sqrt := by
    linarith only [Nat.pow_le_pow_left hb 2, ht]
  have hp : 3 * k.sqrt ≤ L + 34 := by
    by_contra! hh
    have ht' : 0 < 3 * k.sqrt + L := by omega
    linarith only [Nat.mul_lt_mul_of_pos_right hh ht', h.moment, hc, he, hs, hl, Nat.sqrt_le' k]
  have hz : 4 * k.sqrt ≤ L + z + 103 := by
    have hn := h.narrow
    have hx : 3 * z * (L - z) + 3 * z * z = 3 * z * L := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    by_contra! hh
    linarith only [Nat.mul_lt_mul_of_pos_left hh (show 0 < L by omega), h.cut, hx, hc, he,
      Nat.sqrt_le' k, hs, hl, sq_nonneg ((L : ℤ) - 3 * z), sq_nonneg ((L : ℤ) - 3 * k.sqrt)]
  have := h.load
  have := h.visible
  have := h.balance
  have := h.slack_eq
  exact ⟨hp, hz, by omega⟩

private theorem from_partition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {g : κ → Symp ι F2} {p : ι}
    (h : CoreProfile k e r q L (∑ i ∈ univ.erase p, excess g i) z)
    (ho : ∀ j l, form (g j) (g l) = 0) (hu : SeparatedOff g (shortSites g))
    (hr : Fintype.card κ ≤ r) (hl : L ≤ siteLoad g p) (hz : z ≤ narrow g p)
    (hd : 2 * r + siteLoad g p + (∑ i ∈ univ.erase p, excess g i) ≤ e + #(light g 2) + 3)
    (hw : q + 2 * #(light g 2) + #(stars g) ≤ 2 * Fintype.card κ)
    (hs : 11 * slack k e ≤ k.sqrt) :
    k.sqrt ≤ 2 * (∑ i ∈ univ.erase p, excess g i) ^ 2 + 400 * slack k e := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.rigidity hs
  have hp := h.slack_ge
  have hq := h.load
  have ht := h.slack_eq
  have hc := h.peak_charge hs
  have hh := few_short ho p (by omega)
  obtain ⟨D, T, S, E, f, hD, hS, hE⟩ := partition_sites hu ho
    (show 3 < siteLoad g p by omega)
  exact f.imbalance hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem reduced_lower {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hw : ∑ j, (M j).weight ≤ n + 2 * k + premium k)
    (hf : ∀ i t, letter (i, t) ∉ S.hat) (hn : 0 < n) :
    k.sqrt ≤ 2 * (slack k (premium k) + 100) ^ 2 := by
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
  obtain ⟨p, q, L, z, h, hl, hz, ha⟩ := core_peak hm hd hk hw (fun i t ht => (hf i t ht).elim) hn
  rw [hs, card_empty, Nat.sub_zero] at h
  have hp := h.slack_ge
  by_cases ht : 2 * slack k (premium k) ^ 2 ≤ k.sqrt
  · have ht' : 11 * slack k (premium k) ≤ k.sqrt := by
      linarith only [ht, Nat.mul_le_mul_right (slack k (premium k)) hp, hp]
    have hb := (h.close ht' ht).2.2
    have hu := separate_off_short hm hd hk hw hf
    have hi := incidence_identity g (hm.touched hd)
    rw [Fintype.card_fin, ← add_sum_erase _ _ (mem_univ p)] at hi
    change 3 * n + (excess g p + _) = (∑ j, (M j).weight) + #(singles M) + #(light g 2) at hi
    rw [hs, card_empty, excess] at hi
    have hd' : 2 * (n - k) + siteLoad g p + (∑ i ∈ univ.erase p, excess g i) ≤
        premium k + #(light g 2) + 3 := by omega
    have h' := from_partition h ho hu (by rw [Fintype.card_fin]; omega) hl hz hd'
      (by rw [Fintype.card_fin]; exact ha) ht'
    exact h'.trans (by
      linarith only [Nat.pow_le_pow_left (le_trans (Nat.le_add_right _ _) hb) 2])
  linarith only [ht, Nat.zero_le (slack k (premium k))]

/-- **A fourth-root correction is unavoidable** for the least
premium over `n+2k`, including degenerate stabilizers of any
physical length. Here `slack k e = 3e + 360 − 23⌊√k⌋`. -/
theorem premium_fourth_square (k : ℕ) :
    k.sqrt ≤ 2 * (slack k (premium k) + 100) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  obtain ⟨S, M, hb, hd, hl, hg⟩ := optimum k
  obtain ⟨m, Q, N, _, _, ⟨ha, hd, hl, hw, _⟩, hf⟩ :=
    hb.isGeneratedBy.fixed_free hd hl hg (T := S.rank)
      (fun i => (card_le_univ _).trans_eq (Fintype.card_fin _))
  have hr := Q.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  exact reduced_lower ha.isGeneratedBy hd hl hw hf (by omega)

/-- Integer form with a square root of twice the integer square root. -/
theorem premium_fourth_lower (k : ℕ) :
    46 * k.sqrt + (2 * k.sqrt).sqrt ≤ 6 * premium k + 920 := by
  have hh : (2 * k.sqrt).sqrt ≤ 2 * (slack k (premium k) + 100) := by
    by_contra! h
    linarith only [Nat.pow_lt_pow_left h (by decide : 2 ≠ 0),
      premium_fourth_square k, Nat.sqrt_le' (2 * k.sqrt)]
  have := premium_parity_lower k
  unfold slack at hh
  omega

end StabCode.Work
