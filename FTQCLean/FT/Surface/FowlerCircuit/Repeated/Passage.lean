/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.BlossomPassage

/-!
# First passage for repeated measurements without reset

New bounds on the output law of the circuit in Wang, Fowler and
Hollenberg (arXiv:1009.3686, Fig. 1). The operation-specific bounds
come from `RepeatedLines` and the decoders from `BlossomDecoder`.
Both noisy and perfect input preparations are treated explicitly.
-/

open Finset ComposableFT

namespace FowlerCircuit

open FowlerCircuit.Directed

variable {b : CheckBasis} {m T : ℕ} {e : OpRates} {S : Finset (RepeatedReport b m T)}

namespace Directed

/-- The rational form of `repeatedRates`. -/
def noResetRates (b : CheckBasis) (g i f s q : ℚ) : LineKind → Bool → ℚ
  | .h, side => match b with
    | .Z => if side then 16 / 15 * g + 2 / 3 * i + max (4 / 15 * g + 2 / 3 * i) f
        else 16 / 15 * g + max (16 / 15 * g + 2 / 3 * i) f
    | .X => 4 / 15 * g + max (4 / 15 * g + 2 / 3 * i) f
  | .v, _ => match b with
    | .Z => 4 / 15 * g + max (4 / 15 * g + 2 / 3 * i) f
    | .X => 16 / 15 * g + max (16 / 15 * g + 2 / 3 * i) f
  | .s, side => if side then 4 / 5 * g + 2 / 3 * i + s else 16 / 15 * g + s
  | .hs, side => match b with
    | .Z => 8 / 15 * g
    | .X => if side then 4 / 5 * g + 2 / 3 * i else 16 / 15 * g
  | .vs, _ => match b with
    | .Z => 16 / 15 * g
    | .X => 8 / 15 * g
  | .ds, _ => 8 / 15 * g
  | .long, _ => q

theorem cast_noResetRates (b : CheckBasis) (g i f s q : ℚ) (k : LineKind) (x : Bool) :
    (noResetRates b g i f s q k x : ℝ) = repeatedRates b g i f s q k x := by
  cases b <;> cases k <;> cases x <;> norm_num [noResetRates,repeatedRates]

/-- A finite, exactly checkable test allowing different bounds on gate
noise, idle noise, final readouts, time-like lines and misreports. -/
def Repeated (b : CheckBasis) (g i f s q α t : ℚ) (n : Exponents) : Prop :=
  0 < α ∧ α < 1 ∧ 1 < t ∧ Test b (noResetRates b g i f s q) (powers α n) t

instance (b : CheckBasis) (g i f s q α t : ℚ) (n : Exponents) :
    Decidable (Repeated b g i f s q α t n) := by
  unfold Repeated
  infer_instance

/-- **Finite-size circuit estimate**, valid for every allowed set of
wrong-report locations, including an empty set. -/
theorem Repeated.bound {g i f s q α t : ℚ} {n : Exponents}
    (cert : Repeated b g i f s q α t n) (he : e.IsValid)
    (hb : e.IsBounded g i f s q) (hm : 1 ≤ m)
    (hn : ∀ k x, k ≠ .long → 0 < n k x)
    (hlong : (∀ x, 0 < n .long x) ∨ ∀ μ u v,
      (repeatedGraph b m T S).lab μ = some s(u, v) → v - u ∈ directions b) :
    tvDist (repeatedLaw e S
        (isPatchGraph_repeatedGraph.weightedBlossomDecoder n hn hlong)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  obtain ⟨hα,hα1,-,ht⟩ := cert
  have h0 : (0 : ℝ) < α := by exact_mod_cast hα
  have h1 : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hd := isPatchGraph_repeatedGraph.isMinCost_weightedBlossomDecoder
    detPos_injective hn hlong h0 h1
  have hs : (0 : ℝ) ≤ s := by
    linarith [he.project_nonneg, he.misread_nonneg, he.prep_nonneg, hb.time_le]
  refine (tvDist_repeatedLaw_le he hd.1).trans ?_
  rw [← hd.1.failProb_eq_failProb]
  exact isPatchGraph_repeatedGraph.weightedBlossom_firstPassage detPos_injective
    (isLocalStochastic_repeatedNoise he)
    (repeatedRates_nonneg (he.gate_nonneg.trans hb.gate_le) (he.idle_nonneg.trans hb.idle_le)
      hs (he.misread_nonneg.trans hb.misread_le)) (repeatedRate_le he hb hm)
    hn hlong h0 h1 (ht.prices (cast_noResetRates _ _ _ _ _ _) (cast_powers _ _))

end Directed

/-- `standardRates` takes the preparations to be noiseless. -/
theorem standard_firstPassage {P α t : ℚ}
    (cert : Repeated b P P P P 0 α t (repeatedStandardExp b))
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hP : p ≤ P) (hm : 1 ≤ m) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedWeightedBlossomDecoder b m T))
        (pointDistOn (some 0)) ≤ 10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  refine cert.bound (isValid_standardRates hp hp1) ?_ hm
    (fun k x hk => by cases k <;> cases b <;> cases x <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)
  simpa using isBounded_standardRates hp hP

/-- Unequal operation rates and noisy preparations. This theorem uses
the fixed integer weights 52–68 of the region decoder. -/
theorem region_firstPassage {g i q α t : ℚ}
    (cert : Repeated b g i q (2 * q) 0 α t (repeatedRegionExp b))
    (he : e.IsValid) (hb : e.IsBounded g i q (2 * q) 0) (hm : 1 ≤ m) :
    tvDist (repeatedLaw e ∅ (repeatedRegionBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  refine cert.bound he ?_ hm
    (fun k x hk => by cases k <;> cases b <;> cases x <;> first | exact absurd rfl hk | decide)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)
  simpa using hb

/-- Both kinds of measurement error are allowed, in any proportions. -/
theorem misreport_firstPassage {P α t : ℚ}
    (cert : Repeated b P P P (2 * P) P α t (repeatedMisreportExp b))
    (hg : e.gate ≤ P) (hi : e.idle ≤ P)
    (hM : e.project + e.misread ≤ P) (hP : e.prep ≤ P) (he : e.IsValid)
    (hm : 1 ≤ m) :
    tvDist (repeatedLaw e S (repeatedMisreportBlossomDecoder b m T S)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  refine cert.bound he ?_ hm (fun k x _ => by cases b <;> cases k <;> cases x <;> decide)
    (Or.inl fun x => by cases b <;> cases x <;> decide)
  refine ⟨hg,hi,hM,hP,?_,by linarith [he.project_nonneg],by linarith [he.gate_nonneg]⟩
  push_cast
  linarith

end FowlerCircuit
