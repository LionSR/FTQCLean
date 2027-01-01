/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Pairs
import FTQCLean.Stabilizer.CheckCost.CornerParity.StarRank
import FTQCLean.Stabilizer.CheckCost.LatinSquare.PayloadPremium

/-!
# Matching the paired Latin premium from below

The rank bound includes both doubly touched sites and stars.
At the peak, row parity and the triangle cut use exactly the
same narrow class. This couples the cost of a small syndrome
to the supply of repeated pairs. The resulting lower bound
permits degenerate codes, arbitrary row weights and any length.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode.Work

variable {n k e : ℕ}

/-- The profile with physical redundancy `r` after deleting
singly touched sites. The dropped rank `r - q` is charged in
addition to what is visible on the remaining register. -/
structure CoreProfile (k e r q L B z : ℕ) : Prop extends CornerProfile k e q L B z where
  visible : q ≤ r
  space : 2 * r + q + 2 * (L + B) ≤ 2 * (e + 3)
  balance : 6 * r + 4 * q + 5 * L + 2 * B + z ≤ 6 * (e + 3)

/-- Keep the two-site count on the projected rows as well as
the profile with the full off-peak charge. -/
theorem core_peak_pairs {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hf : ∀ i t, letter (i, t) ∈ S.hat → i ∈ singles M) (hn : 0 < n) :
    let g := fun j => (M j).toSymp
    ∃ (p : Fin n) (q L z : ℕ),
      CoreProfile k e (n - k - #(singles M)) q L (∑ i ∈ univ.erase p, excess g i) z ∧
      L ≤ siteLoad g p ∧ z ≤ narrow g p ∧
      q + 2 * #(light g 2) + #(stars g) ≤ 2 * S.rank ∧
      q + 2 * #(light g 2) ≤ S.rank + #(occupied g) ∧
      q = Module.finrank F2 (Submodule.span F2 (Set.range fun j =>
        comap (fun i : ↥((lowSites g)ᶜ) => i.val) (g j))) ∧
      ∃ B X, PairProfile k e q L B z X := by
  intro g
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have ho (i j) : form (g i) (g j) = 0 :=
    isIsotropic_iff.mp S.isIsotropic_hat _ (toSymp_mem_hat (hm.mem i)) _
      (toSymp_mem_hat (hm.mem j))
  obtain ⟨q, u, U, hq, hdim, hu, hU⟩ := hm.visible_register hd (lowSites g) (light_low g)
  rw [low_count] at hU
  have hdq : q + 2 * #(light g 2) + #(stars g) ≤
      S.rank + min S.rank (#(occupied g) + #(stars g)) := by
    rw [hdim]
    simpa only [Fintype.card_fin] using hm.star_rank hd hf
  let a := g ∘ u
  change Clean a U at hu
  have ha (j l) : form (a j) (a l) = 0 := ho _ _
  have hlow (d : ℕ) : #(light g d) ≤ #(light a d) :=
    card_le_card (fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (siteLoad_rows g u i).trans (mem_filter.mp hi).2⟩)
  have hsum (D : Finset (Fin n)) : ∑ i ∈ D, excess a i ≤ ∑ i ∈ D, excess g i :=
    sum_le_sum fun i _ => Nat.sub_le_sub_right (siteLoad_rows g u i) 3
  have hw := incidence_identity g (hm.touched hd)
  rw [Fintype.card_fin] at hw
  change 3 * n + ∑ i, excess g i =
    (∑ j, (M j).weight) + #(singles M) + #(light g 2) at hw
  have h₁ : #(singles M) ≤ #(light a 1) := hlow 1
  have h₂ := hlow 2
  have h₃ : #(singles M) ≤ #(light g 2) :=
    card_le_card (fun _ hi =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (by decide : 1 ≤ 2)⟩)
  have h₄ := hsum univ
  have ht := triangles_many hu
  obtain ⟨p, _, hp⟩ := exists_max_image univ (siteLoad a) ⟨⟨0, hn⟩, mem_univ _⟩
  let B := ∑ i ∈ univ.erase p, excess a i
  have he : excess a p + B = ∑ i, excess a i := add_sum_erase _ _ (mem_univ _)
  have hb : excess g p + B ≤ ∑ i, excess g i :=
    (Nat.add_le_add_left (hsum (univ.erase p)) _).trans_eq (add_sum_erase _ _ (mem_univ _))
  have hl : excess a p ≤ excess g p := Nat.sub_le_sub_right (siteLoad_rows g u p) 3
  have hj : siteLoad a p ≤ excess a p + 3 := by unfold excess; omega
  have hz := parity_budget g u p ho (hm.positive_two hd hf)
  change 2 * _ + narrow a p + _ ≤ _ at hz
  have hpay : 3 * q + 2 * (∑ i, excess a i) ≤ 2 * e := by omega
  have htri : k ≤ #(triangles a U) + e := by omega
  have hpar : 10 * q + 5 * excess a p + 2 * B + narrow a p ≤ 6 * e + 3 := by omega
  have hg' : 9 * Fintype.card (Fin n) + 6 * (∑ i, excess a i) ≤
      9 * #(triangles a U) + 3 * #(light a 1) + 6 * #(light a 2) + 15 * e := by
    rw [Fintype.card_fin]
    omega
  have ha' := CornerProfile.of_peak hu ha p (fun i => hp i (mem_univ _)) htri hpay hpar hg'
  have hpair := PairProfile.of_peak hu ha (fun i => hp i (mem_univ _)) htri hg' ha'
  let C := ∑ i ∈ univ.erase p, excess g i
  have hc : excess g p + C = ∑ i, excess g i := add_sum_erase _ _ (mem_univ _)
  have hbc : B ≤ C := hsum _
  have hd' : CornerProfile k e q (siteLoad a p) C (narrow a p) := by
    refine ⟨ha'.load, ha'.narrow, ?_, ?_, ha'.capacity,
      ha'.moment.trans ?_, ha'.capped.trans ?_, ha'.cut.trans ?_⟩
    · omega
    · omega
    · gcongr
    · gcongr
    gcongr
  refine ⟨p, q, siteLoad a p, narrow a p, ⟨hd', ?_, ?_, ?_⟩,
    siteLoad_rows g u p, narrow_rows g u p, ?_, ?_, ?_, B, hpair⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  rw [hdim, hm.hat_eq, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The load and narrow class are lower bounds for a particular
site of the original generator list. The off-site excess is
charged in full, even on rows invisible after projection.
The visible dimension is retained so the action of the
remaining rows can be used to bound the peak. -/
theorem core_peak_visible {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hf : ∀ i t, letter (i, t) ∈ S.hat → i ∈ singles M) (hn : 0 < n) :
    let g := fun j => (M j).toSymp
    ∃ (p : Fin n) (q L z : ℕ),
      CoreProfile k e (n - k - #(singles M)) q L (∑ i ∈ univ.erase p, excess g i) z ∧
      L ≤ siteLoad g p ∧ z ≤ narrow g p ∧
      q + 2 * #(light g 2) + #(stars g) ≤ 2 * S.rank ∧
      q + 2 * #(light g 2) ≤ S.rank + #(occupied g) ∧
      q = Module.finrank F2 (Submodule.span F2 (Set.range fun j =>
        comap (fun i : ↥((lowSites g)ᶜ) => i.val) (g j))) := by
  obtain ⟨p, q, L, z, h, hl, hz, hs, ho, hv, _⟩ := core_peak_pairs hm hd hk hg hf hn
  exact ⟨p, q, L, z, h, hl, hz, hs, ho, hv⟩

/-- The load and narrow class are lower bounds for a particular
site of the original generator list. The off-site excess is
charged in full, even on rows invisible after projection.
The last inequality retains the number of different rows
incident to sites touched at most twice. -/
theorem core_peak_occupied {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hf : ∀ i t, letter (i, t) ∈ S.hat → i ∈ singles M) (hn : 0 < n) :
    let g := fun j => (M j).toSymp
    ∃ (p : Fin n) (q L z : ℕ),
      CoreProfile k e (n - k - #(singles M)) q L (∑ i ∈ univ.erase p, excess g i) z ∧
      L ≤ siteLoad g p ∧ z ≤ narrow g p ∧
      q + 2 * #(light g 2) + #(stars g) ≤ 2 * S.rank ∧
      q + 2 * #(light g 2) ≤ S.rank + #(occupied g) := by
  obtain ⟨p, q, L, z, h, hl, hz, hr, ho, _⟩ := core_peak_visible hm hd hk hg hf hn
  exact ⟨p, q, L, z, h, hl, hz, hr, ho⟩

/-- The load and narrow class are lower bounds for a particular
site of the original generator list. The off-site excess is
charged in full, even on rows invisible after projection. -/
theorem core_peak {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hf : ∀ i t, letter (i, t) ∈ S.hat → i ∈ singles M) (hn : 0 < n) :
    let g := fun j => (M j).toSymp
    ∃ (p : Fin n) (q L z : ℕ),
      CoreProfile k e (n - k - #(singles M)) q L (∑ i ∈ univ.erase p, excess g i) z ∧
      L ≤ siteLoad g p ∧ z ≤ narrow g p ∧
      q + 2 * #(light g 2) + #(stars g) ≤ 2 * S.rank := by
  obtain ⟨p, q, L, z, h, hl, hz, hr, _⟩ := core_peak_occupied hm hd hk hg hf hn
  exact ⟨p, q, L, z, h, hl, hz, hr⟩

/-- A finite converse for a presentation with no wasted work
on fixed sites. This hypothesis holds at the optimum. -/
theorem core_profile {S : StabCode (Fin n)} {M : Fin S.rank → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical)
    (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hf : ∀ i t, letter (i, t) ∈ S.hat → i ∈ singles M) (hn : 0 < n) :
    ∃ q L B z, CoreProfile k e (n - k - #(singles M)) q L B z := by
  obtain ⟨_, _, _, _, h, -⟩ := core_peak hm hd hk hg hf hn
  exact ⟨_, _, _, _, h⟩

/-- **The gate premium is at least `(23/3)√k - 90`.** A
version before completing the square gives a better finite
bound at every payload. -/
theorem premium_parity (k : ℕ) :
    529 * k ≤ 9 * (premium k + 3) ^ 2 + 1564 * premium k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨S, M, hb, hd, hl, hg⟩ := optimum k
  have hm := hb.isGeneratedBy
  have hf := (stability hm hd hl hg).2
  obtain ⟨_, _, _, _, h⟩ := core_profile hm hd hl hg
    (fun i t ht => (hf i).mp ⟨t, ht⟩) (by omega)
  exact h.bound

theorem premium_parity_square (k : ℕ) : 529 * k ≤ 9 * (premium k + 90) ^ 2 := by
  linarith only [premium_parity k, Nat.zero_le (premium k)]

theorem premium_parity_lower (k : ℕ) : 23 * k.sqrt ≤ 3 * premium k + 270 := by
  by_contra! hh
  have h := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
  linarith [premium_parity_square k, Nat.sqrt_le' k]

end StabCode.Work
