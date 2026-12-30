/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Imbalance
import FTQCLean.Stabilizer.FourthRoot.UnitCut
import FTQCLean.Stabilizer.FourthRoot.Concentration

/-!
# A fourth-root profile respecting the original peak cap

An arbitrary presentation need not minimize the gate count.
We only replace generators with words of weight at most two.
None of these rows can touch the new concentrated peak, so the
full load there respects any upper bound on the original loads.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode.Work

variable {n k r e q L z B l J : ℕ}

/-- `l` is the actual peak load, `L` the load visible on
a projected basis. The charge `J` counts all other heavy
sites with credit for their odd vertices. -/
structure CappedProfile (k e r q L B z l J : ℕ) : Prop extends CoreProfile k e r q L B z where
  high : 11 * slack k e ≤ k.sqrt
  full : L ≤ l
  rows : l ≤ r
  net : 2 * B ≤ J
  charge : 6 * r + 4 * q + 5 * l + z + J ≤ 6 * (e + 3)
  imbalance : 56 * k.sqrt ≤ J ^ 2 + 1200 * slack k e + 220 * J
  one_class : ∀ a, 3 * a ≤ l →
    168 * ((a + 1) * z) + 840 * l ≤ 84 * (z ^ 2 + k + 2 * (a + 1)) + 336 * e +
      J ^ 2 + 528 * B + 1464 * (r - l) + 1008
  census : let X := J + 6 * (r - l)
           252 * k + 1848 * l ≤ 28 * l ^ 2 + X ^ 2 + 36 * X + 672 * e + 8668

private theorem pay_lost (j a : ℕ) :
    j ^ 2 + 36 * j + 1176 * a ≤ (j + 6 * a) ^ 2 + 36 * (j + 6 * a) + 6400 := by
  nlinarith only [sq_nonneg ((3 : ℤ) * a - 40), Nat.zero_le (j * a)]

private theorem from_partition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {g : κ → Symp ι F2} {p : ι}
    (h : CoreProfile k e r q L (∑ i ∈ univ.erase p, excess g i) z)
    (ho : ∀ j l, form (g j) (g l) = 0) (hu : SeparatedOff g (shortSites g))
    (hr : Fintype.card κ ≤ r) (hl : L ≤ siteLoad g p) (hz : z ≤ narrow g p)
    (hd : 2 * r + (∑ i, excess g i) ≤ e + #(light g 2))
    (hw : q + 2 * #(light g 2) + #(stars g) ≤ 2 * Fintype.card κ)
    (hv : q + 2 * #(light g 2) ≤ Fintype.card κ + #(occupied g))
    (hs : 11 * slack k e ≤ k.sqrt) (hi : k + r = Fintype.card ι) :
    CappedProfile k e r q L (∑ i ∈ univ.erase p, excess g i) z (siteLoad g p)
      (∑ i ∈ univ.erase p, penalty g i) ∧
      ∀ j ∈ active g p, 2 < weight (g j) := by
  let J := ∑ i ∈ univ.erase p, penalty g i
  have hn : 2 * (∑ i ∈ univ.erase p, excess g i) ≤ J := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (penalty_bounds _ _).1
  have hw' : 6 * r + 4 * q + 5 * siteLoad g p + z + J ≤ 6 * (e + 3) := by
    have h₁ := penalty_budget g p ho (fun i _ => hu.positive i)
    unfold J
    omega
  obtain ⟨_, hb, _, he⟩ := h.rigidity hs
  have hp := h.slack_ge
  have hq := h.load
  have ht := h.slack_eq
  have hc := h.peak_charge hs
  have ha := h.class_charge hs
  have hu' : (∑ i ∈ univ.erase p, excess g i) + 3 < 2 * narrow g p := by omega
  have hh := few_short ho p hu'
  have hm : siteLoad g p ≤ Fintype.card κ := card_le_univ _
  rw [← add_sum_erase _ _ (mem_univ p), excess] at hd
  obtain ⟨D, T, S, E, f, hD, hS, hE⟩ := partition_sites hu ho
    (show 3 < siteLoad g p by omega)
  have w : ImbalanceData k.sqrt (slack k e) L z (∑ i ∈ univ.erase p, excess g i) J
        (siteLoad g p) (Fintype.card κ) r #D #S (∑ i ∈ E, siteLoad g i) #(shortSites g) :=
      ⟨hp, hs, hc, ha, hl, hr, hm, by omega, hn, hh, by omega, by omega, hE⟩
  have h₁ := w.separated
  have h₂ := f.peak_odd_bound
  have h₃ := Nat.sub_add_cancel (hm.trans hr)
  have h₄ := Nat.sub_add_cancel (show 3 ≤ siteLoad g p by omega)
  refine ⟨⟨h, hs, hl, hm.trans hr, hn, hw', ?_, ?_, ?_⟩, fun j hj =>
    lt_of_not_ge fun hj' => hu'.not_ge (short_row_charge ho p hj hj')⟩
  · have ht' := f.imbalance (by omega) (by omega)
    apply w.price
    unfold J
    rcases ht' with h' | h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    exact Or.inr (Or.inr (by omega))
  · intro a hal
    have hcut := f.large_class hal (by omega) (show 1 ≤ z by omega) hz
    have hsing := f.singletons
    dsimp only at hcut
    linarith only [hi, hcut, hsing, h₃, h₄, hE, hD, hd, hh, hr]
  have ht' := f.census hu.positive
  have h₁ := f.singletons
  have h₂ := pay_lost J (r - siteLoad g p)
  dsimp only at ht' ⊢
  unfold J at h₂
  linarith only [hi, ht', h₁, h₂, h₃, h₄, hE, hD, hd, hh, hr]

private theorem reduced_profile {S : StabCode (Fin n)}
    {M : Fin S.rank → Pauli (Fin n)} {U : ℕ}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hw : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hf : ∀ i t, letter (i, t) ∉ S.hat) (hn : 0 < n)
    (ht : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ U)
    (hs : 11 * slack k e ≤ k.sqrt) :
    ∃ q L B z l J, CappedProfile k e (n - k) q L B z l J ∧ l ≤ U := by
  obtain ⟨N, hg, hc, hp, hv⟩ := close_short hm
  have hw' := hp.trans hw
  let g := fun j => (N j).toSymp
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have ho (j l) : form (g j) (g l) = 0 :=
    isIsotropic_iff.mp S.isIsotropic_hat _ (toSymp_mem_hat (hg.mem j)) _
      (toSymp_mem_hat (hg.mem l))
  have hu := hc.separated hg hd hf
  have he : singles N = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨t, ht⟩ := hg.fixed_of_once hd (mem_filter.mp hi).2
    exact hf i t ht
  obtain ⟨p, q, L, z, h, hl, hz, ha, hb⟩ :=
    core_peak_occupied hg hd hk hw' (fun i t hx => (hf i t hx).elim) hn
  rw [he, card_empty, Nat.sub_zero] at h
  have hi := incidence_identity g (hg.touched hd)
  rw [Fintype.card_fin] at hi
  change 3 * n + (∑ i, excess g i) = (∑ j, (N j).weight) + #(singles N) + #(light g 2) at hi
  rw [he, card_empty] at hi
  obtain ⟨ha', hlong⟩ := from_partition h ho hu (by rw [Fintype.card_fin]; omega) hl hz
    (show 2 * (n - k) + (∑ i, excess g i) ≤ e + #(light g 2) by omega)
    (by rw [Fintype.card_fin]; exact ha) (by rw [Fintype.card_fin]; exact hb)
    hs (by rw [Fintype.card_fin]; omega)
  refine ⟨_, _, _, _, _, _, ha', le_trans (card_le_card ?_) (ht p)⟩
  intro j hj
  have hneq : ¬(N j).weight ≤ 2 := (hlong j hj).not_ge
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change p ∈ support (M j).toSymp
  rw [← (hv j).resolve_left hneq]
  exact (mem_filter.mp hj).2

/-- A cap on the input loads bounds the full peak even after
removing fixed sites and exposing short stabilizers. -/
theorem capped_profile {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} {U : ℕ} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ U)
    (hk' : 0 < k) (hs : 11 * slack k e ≤ k.sqrt) :
    ∃ r q L B z l J, CappedProfile k e r q L B z l J ∧
      l ≤ U ∧ l ≤ S.rank ∧ r ≤ n - k := by
  obtain ⟨m, Q, N, hn, hr, ⟨hb, hd, hl, hg, hu⟩, hf⟩ := hm.fixed_free hd hk hw ht
  have hx := Q.rank_add_numLogical
  rw [Fintype.card_fin] at hx
  have ht' (i) : siteLoad (fun j => (N j).toSymp) i ≤ min U Q.rank :=
    le_min (hu i) ((card_le_univ _).trans_eq (Fintype.card_fin _))
  obtain ⟨_, _, _, _, _, _, p, hu'⟩ :=
    reduced_profile hb.isGeneratedBy hd hl hg hf (by omega) ht' hs
  exact ⟨_, _, _, _, _, _, _, p, by omega, by omega, by omega⟩

end StabCode.Work
