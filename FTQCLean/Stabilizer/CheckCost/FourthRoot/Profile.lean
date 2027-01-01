/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.VisibleRank
import FTQCLean.Stabilizer.CheckCost.FourthRoot.EndpointCut
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Concentration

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
structure PeakProfile (k e r q L B z l J : ℕ) : Prop extends CoreProfile k e r q L B z where
  full : L ≤ l
  rows : l ≤ r
  visible_peak : l ≤ q + 1
  peak_cut : ∃ a, 6 * r + 4 * q + 6 * l + J ≤ 6 * (e + 3) + 2 * a ∧ a + 2 * z ≤ l ∧
    126 * a * l + 840 * l ≤ 21 * (5 * a ^ 2 + l ^ 2) + 84 * (k + 2 * a) + 336 * e +
      J ^ 2 + 528 * B + 1464 * (r - l) + 1008
  net : 2 * B ≤ J
  charge : 6 * r + 4 * q + 5 * l + z + J ≤ 6 * (e + 3)
  census : let X := J + 6 * (r - l)
           252 * k + 1848 * l ≤ 28 * l ^ 2 + X ^ 2 + 36 * X + 672 * e + 8668

/-- At a small premium we also get the odd-class obstruction. -/
structure CappedProfile (k e r q L B z l J : ℕ) : Prop extends PeakProfile k e r q L B z l J where
  high : 11 * slack k e ≤ k.sqrt
  imbalance : 56 * k.sqrt ≤ J ^ 2 + 1200 * slack k e + 220 * J
  one_class : ∀ a, 3 * a ≤ l →
    168 * ((a + 1) * z) + 840 * l ≤ 84 * (z ^ 2 + k + 2 * (a + 1)) + 336 * e +
      J ^ 2 + 528 * B + 1464 * (r - l) + 1008

/-- A full peak can be used either under the small-premium bound
or when a separate argument guarantees the required neighbors. -/
def PeakRoom (k e r L B z : ℕ) : Prop :=
  11 * slack k e ≤ k.sqrt ∨
    (3 < L ∧ B + 3 < 2 * z ∧ 2 * e + 12 + 4 * r + 2 * B < 9 * L + z)

/-- Additional alternatives when the peak reaches `3t+3` rows.
The first keeps the actual size of a largest class. The others
use the endpoint cut for odd classes of size `t+1` or `t+2`. -/
def HighCuts (k e r B z l J : ℕ) : Prop :=
  3 * k.sqrt + 3 ≤ l →
    (∃ a, k.sqrt + 2 ≤ a ∧ (l = 3 * k.sqrt + 3 ∨ k.sqrt + 3 ≤ a) ∧ a + 2 * z ≤ l ∧
      126 * a * l + 840 * l ≤ 21 * (5 * a ^ 2 + l ^ 2) + 84 * (k + 2 * a) + 336 * e +
        J ^ 2 + 528 * B + 1464 * (r - l) + 1008) ∨
    (l = 3 * k.sqrt + 4 ∧ 168 * k.sqrt ≤ 84 * (k - k.sqrt ^ 2) + 336 * slack k e +
      J ^ 2 + 528 * B + 2808 * (r - l)) ∨
    (224 * k.sqrt ≤ 84 * (k - k.sqrt ^ 2) + 560 * slack k e +
      J ^ 2 + 528 * B + 3816 * (r - l))

private def PeakEvidence (k e r q L B z l J : ℕ) : Prop :=
  PeakProfile k e r q L B z l J ∧
    (11 * slack k e ≤ k.sqrt → CappedProfile k e r q L B z l J ∧ HighCuts k e r B z l J)

private theorem pay_lost (j a : ℕ) :
    j ^ 2 + 36 * j + 1176 * a ≤ (j + 6 * a) ^ 2 + 36 * (j + 6 * a) + 6400 := by
  nlinarith only [sq_nonneg ((3 : ℤ) * a - 40), Nat.zero_le (j * a)]

private theorem cut_transfer {m n D S H u a : ℕ}
    (hi : k + r = n) (hr : m ≤ r) (hl : l ≤ m) (hh : u + 2 * l ≤ 2 * m)
    (hd : 2 * r + l + B ≤ e + D + u + 3) (hs : 2 * D + S ≤ m) (he : H ≤ 4 * B + 3 * u)
    (hc : 168 * (a * z) + 168 * D ≤ 84 * (z ^ 2 + n + 2 * a + S) + J ^ 2 + 216 * H) :
    168 * (a * z) + 840 * l ≤ 84 * (z ^ 2 + k + 2 * a) + 336 * e +
      J ^ 2 + 528 * B + 1464 * (r - l) + 1008 := by
  omega

private theorem peak_transfer {m n D S H u a : ℕ}
    (hi : k + r = n) (hr : m ≤ r) (hl : l ≤ m) (hh : u + 2 * l ≤ 2 * m)
    (hd : 2 * r + l + B ≤ e + D + u + 3) (hs : 2 * D + S ≤ m) (he : H ≤ 4 * B + 3 * u)
    (hc : 126 * a * l + 168 * D ≤ 21 * (5 * a ^ 2 + l ^ 2) +
        84 * (n + 2 * a + S) + J ^ 2 + 216 * H) :
    126 * a * l + 840 * l ≤ 21 * (5 * a ^ 2 + l ^ 2) + 84 * (k + 2 * a) + 336 * e +
      J ^ 2 + 528 * B + 1464 * (r - l) + 1008 := by
  omega

private theorem of_counts {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {g : κ → Symp ι F2} {p : ι}
    (h : CoreProfile k e r q L (∑ i ∈ univ.erase p, excess g i) z)
    {D T S E : Finset ι} (f : SitePartition g p D T S E)
    (hw : 6 * r + 4 * q + 5 * siteLoad g p + z +
      (∑ i ∈ univ.erase p, penalty g i) ≤ 6 * (e + 3))
    (hwidest : 6 * r + 4 * q + 6 * siteLoad g p +
      (∑ i ∈ univ.erase p, penalty g i) ≤ 6 * (e + 3) + widest g p)
    (hu : ∀ i t, 1 ≤ #(labels g (i, t))) (hi : k + r = Fintype.card ι)
    (hz : z ≤ narrow g p)
    (hl : L ≤ siteLoad g p) (hr : Fintype.card κ ≤ r)
    (hh : #(shortSites g) + 2 * siteLoad g p ≤ 2 * Fintype.card κ)
    (hE : (∑ i ∈ E, siteLoad g i) ≤ 4 * (∑ i ∈ univ.erase p, excess g i) + 3 * #(shortSites g))
    (hD : 2 * r + siteLoad g p + (∑ i ∈ univ.erase p, excess g i) ≤ e + #D +
      #(shortSites g) + 3)
    (hn : 2 * (∑ i ∈ univ.erase p, excess g i) ≤ ∑ i ∈ univ.erase p, penalty g i)
    (hpos : #S + (∑ i ∈ E, siteLoad g i) + 6 < z)
    (w : 11 * slack k e ≤ k.sqrt →
      ImbalanceData k.sqrt (slack k e) L z (∑ i ∈ univ.erase p, excess g i)
      (∑ i ∈ univ.erase p, penalty g i) (siteLoad g p) (Fintype.card κ) r #D #S
      (∑ i ∈ E, siteLoad g i) #(shortSites g))
    (hdim : q = Module.finrank F2 (Submodule.span F2 (Set.range fun j =>
      comap (fun i : ↥((lowSites g)ᶜ) => i.val) (g j)))) :
    PeakEvidence k e r q L (∑ i ∈ univ.erase p, excess g i) z (siteLoad g p)
      (∑ i ∈ univ.erase p, penalty g i) := by
  let J := ∑ i ∈ univ.erase p, penalty g i
  have hm : siteLoad g p ≤ Fintype.card κ := card_le_univ _
  have h₃ := Nat.sub_add_cancel (hm.trans hr)
  have hvis : siteLoad g p ≤ q + 1 := by
    rw [hdim]
    exact f.visible_rank (by omega)
  have hc : PeakProfile k e r q L (∑ i ∈ univ.erase p, excess g i) z (siteLoad g p) J := by
    refine ⟨h, hl, hm.trans hr, hvis, ?_, hn, hw, ?_⟩
    · obtain ⟨a, hwide, ha, htest⟩ := f.largest_cut hz
      exact ⟨a, hwidest.trans (Nat.add_le_add_left hwide _), ha,
        peak_transfer hi hr hm hh hD f.singletons hE htest⟩
    have ht' := f.census hu
    have h₁ := f.singletons
    have h₂ := pay_lost J (r - siteLoad g p)
    dsimp only at ht' ⊢
    unfold J at h₂ ⊢
    linarith only [hi, ht', h₁, h₂, h₃, hE, hD, hh, hr]
  refine ⟨hc, fun hs => ?_⟩
  specialize w hs
  have h₁ := w.separated
  have h₂ := f.peak_odd_bound
  have hcut (a : ℕ) := cut_transfer (a := a) (z := z) (J := J) hi hr hm hh
    hD f.singletons hE
  refine ⟨⟨hc, hs, ?_, ?_⟩, ?_⟩
  · have ht' := f.imbalance (by omega) (by omega)
    apply w.price
    rcases ht' with h' | h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    exact Or.inr (Or.inr (by omega))
  · intro a hal
    exact hcut _ (f.large_class hal (by omega) (show 1 ≤ z by omega) hz)
  intro hlarge
  have hsingle := f.singletons
  have he := h.slack_eq
  have hu' := Nat.sqrt_le' k
  rcases f.high_cuts hlarge (by omega) (show 1 ≤ z by omega) hz with big | ⟨heq, outer⟩ | split
  · obtain ⟨a, ha, hl, hc, ht⟩ := big
    exact Or.inl ⟨a, ha, hl, hc, peak_transfer hi hr hm hh hD f.singletons hE ht⟩
  · exact Or.inr (Or.inl ⟨heq, by omega⟩)
  · rw [add_sq] at split
    norm_num at split
    exact Or.inr (Or.inr (by omega))

private theorem from_partition {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {g : κ → Symp ι F2} {p : ι}
    (h : CoreProfile k e r q L (∑ i ∈ univ.erase p, excess g i) z)
    (ho : ∀ j l, form (g j) (g l) = 0) (hu : SeparatedOff g (shortSites g))
    (hr : Fintype.card κ ≤ r) (hl : L ≤ siteLoad g p) (hz : z ≤ narrow g p)
    (hd : 2 * r + (∑ i, excess g i) ≤ e + #(light g 2))
    (hw : q + 2 * #(light g 2) + #(stars g) ≤ 2 * Fintype.card κ)
    (hv : q + 2 * #(light g 2) ≤ Fintype.card κ + #(occupied g))
    (hs : PeakRoom k e r L (∑ i ∈ univ.erase p, excess g i) z) (hi : k + r = Fintype.card ι)
    (hdim : q = Module.finrank F2 (Submodule.span F2 (Set.range fun j =>
      comap (fun i : ↥((lowSites g)ᶜ) => i.val) (g j)))) :
    PeakEvidence k e r q L (∑ i ∈ univ.erase p, excess g i) z (siteLoad g p)
      (∑ i ∈ univ.erase p, penalty g i) ∧
      ∀ j ∈ active g p, 2 < weight (g j) := by
  let J := ∑ i ∈ univ.erase p, penalty g i
  have hn : 2 * (∑ i ∈ univ.erase p, excess g i) ≤ J := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (penalty_bounds _ _).1
  have hprice := penalty_budget g p ho (fun i _ => hu.positive i)
  have hcharge : 6 * r + 4 * q + 5 * siteLoad g p + narrow g p + J ≤ 6 * (e + 3) := by
    unfold J
    linarith only [hprice, hd, hw, hv, hr]
  have hw' : 6 * r + 4 * q + 5 * siteLoad g p + z + J ≤ 6 * (e + 3) :=
    (Nat.add_le_add_right (Nat.add_le_add_left hz _) _).trans hcharge
  have hwidest : 6 * r + 4 * q + 6 * siteLoad g p + J ≤
      6 * (e + 3) + widest g p := by
    have he : narrow g p + widest g p = siteLoad g p := Nat.sub_add_cancel (widest_le g p)
    linarith only [hcharge, he]
  have hp := h.slack_ge
  have hq := h.load
  have ht := h.slack_eq
  have hu' : (∑ i ∈ univ.erase p, excess g i) + 3 < 2 * narrow g p := by
    rcases hs with hs | hs
    · obtain ⟨_, hb, _, he⟩ := h.rigidity hs
      omega
    omega
  have hh := few_short ho p hu'
  have hm : siteLoad g p ≤ Fintype.card κ := card_le_univ _
  rw [← add_sum_erase _ _ (mem_univ p), excess] at hd
  obtain ⟨D, T, S, E, f, hD, hS, hE⟩ := partition_sites hu ho
    (show 3 < siteLoad g p by
      rcases hs with hs | hs
      · have := (h.rigidity hs).2.2.1
        omega
      omega)
  have w (hs : 11 * slack k e ≤ k.sqrt) :
      ImbalanceData k.sqrt (slack k e) L z (∑ i ∈ univ.erase p, excess g i) J
        (siteLoad g p) (Fintype.card κ) r #D #S (∑ i ∈ E, siteLoad g i) #(shortSites g) :=
    ⟨hp, hs, h.peak_charge hs, h.class_charge hs, hl, hr, hm,
      by linarith only [ht, hw', hq], hn, hh, by omega, by omega, hE⟩
  have hpos : #S + (∑ i ∈ E, siteLoad g i) + 6 < z := by
    rcases hs with hs | hs
    · exact (w hs).neighbors
    omega
  exact ⟨of_counts h f hw' hwidest hu.positive hi hz hl hr hh hE (by omega) hn hpos w hdim,
    fun j hj => lt_of_not_ge fun hj' => hu'.not_ge (short_row_charge ho p hj hj')⟩

private theorem reduced_profile {S : StabCode (Fin n)}
    {M : Fin S.rank → Pauli (Fin n)} {U : ℕ}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hw : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hf : ∀ i t, letter (i, t) ∉ S.hat) (hn : 0 < n)
    (ht : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ U)
    (hs : ∀ {q L B z b X}, CoreProfile k e (n - k) q L B z → PairProfile k e q L b z X →
      PeakRoom k e (n - k) L B z) :
    ∃ q L B z l J, PeakEvidence k e (n - k) q L B z l J ∧ l ≤ U ∧
      ∃ b X, PairProfile k e q L b z X := by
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
  obtain ⟨p, q, L, z, h, hl, hz, ha, hb, hdim, b, X, f⟩ :=
    core_peak_pairs hg hd hk hw' (fun i t hx => (hf i t hx).elim) hn
  rw [he, card_empty, Nat.sub_zero] at h
  have hi := incidence_identity g (hg.touched hd)
  rw [Fintype.card_fin] at hi
  change 3 * n + (∑ i, excess g i) = (∑ j, (N j).weight) + #(singles N) + #(light g 2) at hi
  rw [he, card_empty] at hi
  obtain ⟨ha', hlong⟩ := from_partition h ho hu (by rw [Fintype.card_fin]; omega) hl hz
    (show 2 * (n - k) + (∑ i, excess g i) ≤ e + #(light g 2) by omega)
    (by rw [Fintype.card_fin]; exact ha) (by rw [Fintype.card_fin]; exact hb)
    (hs h f) (by rw [Fintype.card_fin]; omega) hdim
  refine ⟨_, _, _, _, _, _, ha', le_trans (card_le_card ?_) (ht p), b, X, f⟩
  intro j hj
  have hneq : ¬(N j).weight ≤ 2 := (hlong j hj).not_ge
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  change p ∈ support (M j).toSymp
  rw [← (hv j).resolve_left hneq]
  exact (mem_filter.mp hj).2

private theorem profile_with_cuts {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} {U : ℕ} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ U) (hk' : 0 < k)
    (hs : ∀ {r q L B z b X}, r ≤ n - k → CoreProfile k e r q L B z →
      PairProfile k e q L b z X → PeakRoom k e r L B z) :
    ∃ r q L B z l J, PeakProfile k e r q L B z l J ∧
      (11 * slack k e ≤ k.sqrt → CappedProfile k e r q L B z l J ∧ HighCuts k e r B z l J) ∧
      l ≤ U ∧ l ≤ S.rank ∧ r ≤ n - k ∧ ∃ b X, PairProfile k e q L b z X := by
  obtain ⟨m, Q, N, hn, hr, ⟨hb, hd, hl, hg, hu⟩, hf⟩ := hm.fixed_free hd hk hw ht
  have hx := Q.rank_add_numLogical
  rw [Fintype.card_fin] at hx
  have ht' (i) : siteLoad (fun j => (N j).toSymp) i ≤ min U Q.rank :=
    le_min (hu i) ((card_le_univ _).trans_eq (Fintype.card_fin _))
  obtain ⟨_, _, _, _, _, _, ⟨p, hc⟩, hu', f⟩ :=
    reduced_profile hb.isGeneratedBy hd hl hg hf (by omega) ht' (fun h => hs (by omega) h)
  exact ⟨_, _, _, _, _, _, _, p, hc, by omega, by omega, by omega, f⟩

/-- Apply any two-site estimate giving enough common neighbors
at the peak. The joint count is retained for subsequent cuts. -/
theorem peak_profile_of_room {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} {U : ℕ} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ U) (hk' : 0 < k)
    (hs : ∀ {r q L B z b X}, r ≤ n - k → CoreProfile k e r q L B z →
      PairProfile k e q L b z X → PeakRoom k e r L B z) :
    ∃ r q L B z l J, PeakProfile k e r q L B z l J ∧
      (11 * slack k e ≤ k.sqrt → CappedProfile k e r q L B z l J) ∧
      l ≤ U ∧ l ≤ S.rank ∧ r ≤ n - k ∧ ∃ b X, PairProfile k e q L b z X := by
  obtain ⟨_, _, _, _, _, _, _, p, hc, hu, hr, hl, f⟩ :=
    profile_with_cuts hm hd hk hw ht hk' hs
  exact ⟨_, _, _, _, _, _, _, p, fun h => (hc h).1, hu, hr, hl, f⟩

/-- Keep the endpoint information in addition to the ordinary peak profile. -/
theorem profile_with_endpoints {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hk' : 0 < k) (hs : 11 * slack k e ≤ k.sqrt) :
    ∃ r q L B z l J, CappedProfile k e r q L B z l J ∧ HighCuts k e r B z l J := by
  obtain ⟨_, _, _, _, _, _, _, _, hc, _⟩ :=
    profile_with_cuts hm hd hk hw (U := _) (fun _ => card_le_univ _) hk'
      (fun _ _ _ => Or.inl hs)
  exact ⟨_, _, _, _, _, _, _, hc hs⟩

/-- A cap on the input loads bounds the full peak even after
removing fixed sites and exposing short stabilizers. -/
theorem capped_profile {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} {U : ℕ} (hm : S.IsGeneratedBy M)
    (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (ht : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ U)
    (hk' : 0 < k) (hs : 11 * slack k e ≤ k.sqrt) :
    ∃ r q L B z l J, CappedProfile k e r q L B z l J ∧
      l ≤ U ∧ l ≤ S.rank ∧ r ≤ n - k := by
  obtain ⟨_, _, _, _, _, _, _, _, hc, hu, hr, hl, _⟩ :=
    peak_profile_of_room hm hd hk hw ht hk' (fun _ _ _ => Or.inl hs)
  exact ⟨_, _, _, _, _, _, _, hc hs, hu, hr, hl⟩

end StabCode.Work
