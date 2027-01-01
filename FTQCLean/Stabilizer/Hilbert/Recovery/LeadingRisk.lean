/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.CutMinimax
import FTQCLean.FT.Counting.Peierls.LeadingMasks

/-!
# The sharp low-noise coefficient for arbitrary stabilizer codes

For a fixed code of distance at least `2t-1`, the exact minimax
error divided by `p^t` tends to a finite list packing on errors
of weight at most `t`, with budgets only at size `t`. We also
prove the finite two-sided error estimate.
-/

open Finset Matrix KrausFamily Capacity IndependentNoise FinitePacking Filter
open scoped Topology

namespace StabCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι} {t d : ℕ} {p : ℝ}

open scoped Classical in
/-- Normalized worst-case error at uniform local stochastic rate `p`. -/
noncomputable def localRisk (S : StabCode ι) (p : ℝ) : ℝ :=
  optimum (demand (S.Rivals id) (maskCharge GenPauli.support))
    (dilute p (fun _ => 1))

open scoped Classical in
/-- The coefficient LP. At indices smaller than `t` there are no
constraints, at size `t` each set has capacity one and at all
larger sizes the capacity vanishes. -/
noncomputable def leadingRisk (S : StabCode ι) (t : ℕ) : ℝ :=
  optimum (demand (S.Rivals id) (tailCharge GenPauli.support t))
    (layerCap t (fun _ => 1))

/-- Operational meaning, with no hidden asymptotic or efficiency hypothesis. -/
theorem localRisk_spec [Nonempty B] (V : Encoder S.codeSpace B) (hp : 0 ≤ p) :
    ∃ w : Pauli ι → ℝ, ∃ D : KrausFamily (ι → F2) B,
      (∀ P, 0 ≤ w P) ∧ ∑ P, w P = 1 ∧
      (∀ A, ∑ P with A ⊆ P.support, w P ≤ p ^ A.card) ∧ D.IsTP ∧
      Forces V id w (S.localRisk p) ∧ HandlesMasks V id (fun A => p ^ A.card) D
        (S.localRisk p) := by
  classical
  obtain ⟨x, z, w, D, hx, hz, he, hw, ht, hm, hd, hf, hr⟩ :=
    minimax_local V (fun _ => hp)
  simp only [prod_const] at hx he hm hr
  have h : S.localRisk p = ∑ L, x L := by
    unfold localRisk
    rw [show dilute p (fun _ : Finset ι => 1) = (fun A => p ^ A.card) by
      funext A; simp [dilute]]
    exact optimum_eq hx hz he
  rw [h]
  exact ⟨w, D, hw, ht, hm, hd, hf, hr⟩

omit [DecidableEq ι] in
theorem DistGE.touches_layer (h : S.DistGE d) (ht : 2 * t ≤ d + 1)
    (L : Contest (S.Rivals id)) : ∃ P ∈ L.val, t ≤ P.support.card := by
  classical
  obtain ⟨P, hp, Q, hq, hn⟩ := one_lt_card.mp L.property.2
  have hh := (S.rivals_iff_union P.support Q.support).mpr
    ⟨P, Q, le_rfl, le_rfl, L.property.1.sector _ hp _ hq, L.property.1.distinct hp hq hn⟩
  by_contra! he
  apply hh
  apply QCode.detects_iff_avoiding.mp
  exact distGE_codeSpace_iff.mpr h _ ((card_union_le ..).trans_lt (by
    have := he P hp
    have := he Q hq
    omega))

/-- The complete finite error estimate. For fixed `S` the smallness
condition becomes automatic as `p` tends to zero. -/
theorem localRisk_bounds (h : S.DistGE d) (ht : 2 * t ≤ d + 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hs : 2 * p * S.leadingRisk t ≤ 1) :
    p ^ t * S.leadingRisk t ≤ S.localRisk p ∧
    S.localRisk p ≤ p ^ t * S.leadingRisk t +
      p ^ (t + 1) * (Fintype.card ι).choose (t + 1) := by
  constructor
  · refine layer_lower (b := fun _ => 1) (fun _ => zero_le_one)
      (h.touches_layer ht) hp fun A ha => ?_
    change 2 * (p ^ t * S.leadingRisk t) ≤ p ^ A.card * 1
    rw [← Nat.sub_add_cancel (show 1 ≤ t by omega), pow_succ, mul_one]
    calc
      _ = p ^ (t - 1) * (2 * p * S.leadingRisk t) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
        ring
      _ ≤ p ^ (t - 1) := mul_le_of_le_one_right (pow_nonneg hp _) hs
      _ ≤ _ := pow_le_pow_of_le_one hp hp' (by omega)
  · have hu := layer_upper (b := fun _ => 1) (fun _ => zero_le_one)
      (h.touches_layer ht) (fun _ _ hT h => h.mono hT) hp
    rw [sum_const, nsmul_eq_mul, mul_one, card_powersetCard, card_univ] at hu
    exact hu

/-- **Exact leading coefficient.** This is a right limit at zero for
a fixed code. The coefficient can vanish for a loose distance bound. -/
theorem tendsto_localRisk (h : S.DistGE d) (ht : 2 * t ≤ d + 1) :
    Tendsto (fun p => S.localRisk p / p ^ t) (𝓝[>] 0) (𝓝 (S.leadingRisk t)) := by
  let c : ℝ := (Fintype.card ι).choose (t + 1)
  have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun p => S.leadingRisk t + p * c) (𝓝[>] 0) (𝓝 (S.leadingRisk t)) := by
    simpa using (hi.mul_const c).const_add (S.leadingRisk t)
  have hs : Tendsto (fun p => 2 * p * S.leadingRisk t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hi.const_mul 2).mul_const (S.leadingRisk t)
  have bounds : ∀ᶠ p : ℝ in 𝓝[>] 0, S.leadingRisk t ≤ S.localRisk p / p ^ t ∧
      S.localRisk p / p ^ t ≤ S.leadingRisk t + p * c := by
    filter_upwards [self_mem_nhdsWithin, hi.eventually (gt_mem_nhds zero_lt_one),
      hs.eventually (gt_mem_nhds zero_lt_one)] with p hp hp' hs'
    have h₀ : 0 < p := hp
    obtain ⟨hl, hr⟩ := localRisk_bounds h ht h₀.le (le_of_lt hp') (le_of_lt hs')
    rw [le_div_iff₀ (pow_pos h₀ _), div_le_iff₀ (pow_pos h₀ _), mul_comm (S.leadingRisk t)]
    refine ⟨hl, hr.trans_eq ?_⟩
    rw [pow_succ]
    unfold c
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

end StabCode
