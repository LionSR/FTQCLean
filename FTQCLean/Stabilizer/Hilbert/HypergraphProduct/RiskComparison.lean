/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BitFlipLoss
import FTQCLean.Stabilizer.Hilbert.Recovery.IndependentSectors
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.Crossing
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendGraph
import FTQCLean.Binary.Matching.Union

/-!
# Independent X and Z faults versus unknown coherent mask errors

The unrestricted problem counts a maximum matching in the union of
the sector graphs. Independent bit and phase noise counts their two
maxima separately. From distance six, a critical mask cannot belong
to both graphs, so the asymptotic ratio of the two optimal errors is
one at equal rates per sector. At equal nonidentity probability per
qubit, the ratio tends to two to the power of the critical order.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

open Pauli StabCode

variable {R I S J : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {X Y : Finset ((I × J) ⊕ (R × S))}

/-- The two graphs are on the *same* physical masks. -/
theorem bendGraph_union (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1) :
    bendGraph (hgp H K).toStabCode t =
      bitFlipGraph H K d t ∪ phaseFlipGraph H K d t := by
  ext g
  induction g using Sym2.inductionOn with
  | _ A B =>
    rw [edge_iff hd ht, mem_union, bitFlipGraph, phaseFlipGraph, mem_sectorGraph,
      mem_sectorGraph, BendsIn, and_or_left]

/-- Count for independent X and Z locations, including simultaneous faults. -/
noncomputable def independentCount (H : Matrix R I F2) (K : Matrix S J F2) (d t : ℕ) : ℕ :=
  xCount H K d t + xCount K H d t

theorem independentCount_eq (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (ht₀ : 2 ≤ t) :
    independentCount H K d t = lineLoss H K t + (matchingNumber (bitFlipGraph H K d t) +
      matchingNumber (phaseFlipGraph H K d t)) := by
  rw [independentCount, xCount_bitFlipGraph hd ht ht₀, xCount_phaseFlipGraph hd ht ht₀]
  unfold lineLoss xLineLoss
  omega

theorem criticalLoss_bitPhase (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (ht₀ : 2 ≤ t) :
    (hgp H K).toStabCode.CriticalLoss bitPhase t (independentCount H K d t) :=
  CSSCode.criticalLoss_bitPhase (criticalLoss_bitFlip hd ht ht₀)
    (criticalLoss_phaseFlip hd ht ht₀)

theorem leadingRisk_le_independentCount (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (ht₀ : 2 ≤ t) :
    (hgp H K).toStabCode.leadingRisk t ≤ independentCount H K d t := by
  rw [leadingRisk_eq hd ht ht₀, bendGraph_union hd ht,
    independentCount_eq hd ht ht₀, Nat.cast_add]
  exact add_le_add_right (Nat.cast_le.mpr (matchingNumber_union_le ..)) _

/-- Exact criterion even at small distance. -/
theorem leadingRisk_eq_independentCount_iff
    (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (ht₀ : 2 ≤ t) :
    (hgp H K).toStabCode.leadingRisk t = independentCount H K d t ↔
      ∃ A B, IsMatching (bitFlipGraph H K d t) A ∧ IsMatching (phaseFlipGraph H K d t) B ∧
        Disjoint (cover A) (cover B) ∧ A.card = matchingNumber (bitFlipGraph H K d t) ∧
        B.card = matchingNumber (phaseFlipGraph H K d t) := by
  rw [leadingRisk_eq hd ht ht₀, bendGraph_union hd ht,
    independentCount_eq hd ht ht₀, Nat.cast_add,
    add_right_inj, Nat.cast_inj, matchingNumber_union_eq_iff]

/-- **Sector separation.** A disagreement can occur only at distance
three or five. The matrices may be rank-deficient or irregular. -/
theorem leadingRisk_eq_independentCount (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (ht₀ : 2 ≤ t) (hd₃ : d ≠ 3) (hd₅ : d ≠ 5) :
    (hgp H K).toStabCode.leadingRisk t = independentCount H K d t := by
  rw [leadingRisk_eq hd ht ht₀, bendGraph_union hd ht,
    independentCount_eq hd ht ht₀, Nat.cast_add]
  refine congrArg (fun n : ℕ => (lineLoss H K t : ℝ) + n)
    (matchingNumber_union_of_disjoint (disjoint_left.mpr ?_))
  intro X hX hZ
  have ht' := crossing_size ht hX hZ
  obtain ⟨g, hg, hx⟩ := mem_cover.mp hX
  obtain ⟨Y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  have he : s(X, Y) ∈ bendGraph (hgp H K).toStabCode t := by
    rw [bendGraph_union hd ht]
    exact mem_union_left _ hg
  have hh := (bend_of_edge hd ht he).1
  omega

open Filter KrausFamily IndependentNoise Capacity
open scoped Topology

/-- **Rate conversion at true distance at least six.** If the ratio
of the local stochastic rate to the independent per-sector rate tends
to `r > 0`, the ratio of the optimal errors tends to `r^⌈d/2⌉`. -/
theorem tendsto_risk_ratio {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hd : (hgp H K).toStabCode.distance = (d : ℕ∞)) (hd₀ : 6 ≤ d)
    (V : Encoder (hgp H K).toStabCode.codeSpace B)
    (loss : KrausFamily B B → ℝ)
    (hl : ∀ L : KrausFamily B B, L.IsTP → 1 - entFidelity L.map ≤ loss L)
    (hu : ∀ L : KrausFamily B B, L.IsTP → loss L ≤ diamondNorm (LinearMap.id - L.map) / 2)
    {ρ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 r)) :
    Tendsto (fun p => (hgp H K).toStabCode.localRisk (p * ρ p) / iidOptimum V bitPhase loss p)
      (𝓝[>] 0) (𝓝 (r ^ ((d + 1) / 2))) := by
  let t := (d + 1) / 2
  have ht : 2 * t ≤ d + 1 := by unfold t; omega
  have ht₀ : 2 ≤ t := by unfold t; omega
  have hd' := le_distance_iff.mp hd.ge
  have hp : 0 < (hgp H K).toStabCode.leadingRisk t := by
    refine lt_of_lt_of_le ?_ (leadingRisk_ge_choose hd (by omega))
    exact_mod_cast Nat.choose_pos (by omega : t ≤ 2 * t - 1)
  have he := leadingRisk_eq_independentCount hd' ht ht₀ (by omega) (by omega)
  rw [he] at hp
  have hg := (criticalLoss_bitPhase hd' ht ht₀).tendsto_risk_ratio hd' ht (by omega)
    hp V loss hl hu hr hρ
  rw [he, mul_div_cancel_left₀ _ hp.ne'] at hg
  exact hg

/-- **Equal nonidentity probability per qubit.** The independent model
flips each sector with probability `p`, hence the rate `2p-p²` in
the unknown-mask model. The penalty is exponential in distance. -/
theorem tendsto_risk_ratio_equal_site {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (hd : (hgp H K).toStabCode.distance = (d : ℕ∞)) (hd₀ : 6 ≤ d)
    (V : Encoder (hgp H K).toStabCode.codeSpace B)
    (loss : KrausFamily B B → ℝ)
    (hl : ∀ L : KrausFamily B B, L.IsTP → 1 - entFidelity L.map ≤ loss L)
    (hu : ∀ L : KrausFamily B B, L.IsTP → loss L ≤ diamondNorm (LinearMap.id - L.map) / 2) :
    Tendsto (fun p => (hgp H K).toStabCode.localRisk (2 * p - p ^ 2) / iidOptimum V bitPhase loss p)
      (𝓝[>] 0) (𝓝 ((2 : ℝ) ^ ((d + 1) / 2))) := by
  have hi : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto (fun p : ℝ => 2 - p) (𝓝[>] 0) (𝓝 2) := by simpa using hi.const_sub 2
  refine (tendsto_risk_ratio hd hd₀ V loss hl hu (by norm_num) hr).congr' ?_
  exact Eventually.of_forall fun p => by dsimp; rw [show p * (2 - p) = 2 * p - p ^ 2 by ring]

end HGP
