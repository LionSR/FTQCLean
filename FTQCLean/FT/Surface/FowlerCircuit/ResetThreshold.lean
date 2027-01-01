/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.BlossomPassage

/-!
# First passage on the circuit with reset

New finite-size bounds for the output law of Fowler's printed circuit
(arXiv:1206.0800v2, Fig. 2) and the six-step variant. The cap on the
Hadamard error rate can be specified independently. In both cases
the decoder is the same integer-weight Edmonds decoder as in
`BlossomDecoder`.
-/

open ComposableFT

namespace FowlerCircuit

open FowlerCircuit.Directed

variable {b : CheckBasis} {m T : ℕ}

/-- The first-passage estimate for an arbitrary table of positive
integer costs on the six line kinds present in the reset circuit. -/
theorem tvDist_memoryLaw_firstPassage {p h P H α t : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hP : p ≤ P) (hH : h ≤ H) (hm : 1 ≤ m)
    {n : Exponents} (hn : ∀ k s, k ≠ .long → 0 < n k s)
    (hα : 0 < α) (hα1 : α < 1)
    {A E : Table} (test : Prices b (sideRates b P H) (powWeight α n) t A E) :
    tvDist (memoryLaw p h (isPatchGraph_matchingGraph.weightedBlossomDecoder (T := T) n hn
      (Or.inr fun _ _ _ => sub_mem_directions) (b := b) (m := m))) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / t ^ (m + 1) := by
  rw [tvDist_memoryLaw_eq hp hp1 hh hh1,logicalFail]
  exact isPatchGraph_matchingGraph.weightedBlossom_firstPassage detPos_injective
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp hh) fun _ => by
      unfold strength; split_ifs <;> assumption)
    (sideRates_nonneg (hp.trans hP) (hh.trans hH))
    (fun e => (rate_le_sideRates hp hh hm e).trans (mul_le_mul_of_nonneg_left
      (lineVal_mono (sideRates_mono hP hH) e)
      (by unfold MatchingGraph.boundaryFactor; split_ifs <;> norm_num)))
    hn (Or.inr fun _ _ _ => sub_mem_directions) hα hα1 test

namespace Directed

/-- Exact rational evaluation of the line bounds in `RefinedThreshold`. -/
def resetRates (b : CheckBasis) (p h : ℚ) : LineKind → Bool → ℚ
  | .h, _ => match b with
    | .Z => (52 * p + 20 * h) / 15
    | .X => (28 * p + 20 * h) / 15
  | .v, _ => match b with
    | .Z => (28 * p + 20 * h) / 15
    | .X => (52 * p + 20 * h) / 15
  | .s, side => ((if side then 52 else 46) * p + 20 * h) / 15
  | .hs, side => match b with
    | .Z => 8 * p / 15
    | .X => (if side then 22 else 16) * p / 15
  | .vs, _ => match b with
    | .Z => 16 * p / 15
    | .X => 8 * p / 15
  | .ds, _ => 8 * p / 15
  | .long, _ => 0

theorem cast_resetRates (b : CheckBasis) (P H : ℚ) (k : LineKind) (s : Bool) :
    (resetRates b P H k s : ℝ) = sideRates b P H k s := by
  cases b <;> cases k <;> cases s <;> norm_num [resetRates,sideRates]

/-- A rational threshold and decay base for a fixed list of integer
weights. The auxiliary base `α` has no effect on the decoder. -/
def Reset (b : CheckBasis) (P H α t : ℚ) (n : Exponents) : Prop :=
  P ≤ 1 ∧ H ≤ 1 ∧ 0 < α ∧ α < 1 ∧ 1 < t ∧ Test b (resetRates b P H) (powers α n) t

instance (b : CheckBasis) (P H α t : ℚ) (n : Exponents) :
    Decidable (Reset b P H α t n) := by
  unfold Reset
  infer_instance

abbrev Eight (b : CheckBasis) (P α t : ℚ) : Prop :=
  Reset b P P α t (eightStepExp b)

abbrev Six (b : CheckBasis) (P α t : ℚ) : Prop :=
  Reset b P 0 α t (sixStepExp b)

theorem Reset.bound {P H α t : ℚ} {n : Exponents} (cert : Reset b P H α t n)
    {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hP : p ≤ P) (hH : h ≤ H) (hm : 1 ≤ m)
    (hn : ∀ k s, k ≠ .long → 0 < n k s) :
    tvDist (memoryLaw p h (isPatchGraph_matchingGraph.weightedBlossomDecoder (T := T) n hn
      (Or.inr fun _ _ _ => sub_mem_directions) (b := b) (m := m))) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  obtain ⟨hP1,hH1,hα,hα1,-,ht⟩ := cert
  exact tvDist_memoryLaw_firstPassage hp (hP.trans (by exact_mod_cast hP1)) hh
    (hH.trans (by exact_mod_cast hH1)) hP hH hm hn (by exact_mod_cast hα)
    (by exact_mod_cast hα1) (ht.prices (cast_resetRates _ _ _) (cast_powers _ _))

end Directed

/-- Output error from any admitted operating point of the existing
fixed-weight eight-step decoder. -/
theorem eightStep_firstPassage {P α t : ℚ} (cert : Eight b P α t)
    {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ P) (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (eightStepBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) :=
  cert.bound hp hp hP hP hm fun k s hk => by
    cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide

/-- Output error from any admitted operating point of the existing
fixed-weight six-step decoder. -/
theorem sixStep_firstPassage {P α t : ℚ} (cert : Six b P α t)
    {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ P) (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (sixStepBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) :=
  cert.bound hp le_rfl hP (by norm_num) hm fun k s hk => by
    cases k <;> cases b <;> cases s <;> first | exact absurd rfl hk | decide

/-- The eight-step certificate covers `p ≤ 0.001082` in either basis. -/
theorem eightStep_rate (b : CheckBasis) : Eight b (541 / 500000) (401 / 500) (103 / 100) := by
  cases b <;> decide +kernel

/-- The six-step certificate covers `p ≤ 0.00141` in either basis. -/
theorem sixStep_rate (b : CheckBasis) : Six b (141 / 100000) (4 / 5) (103 / 100) := by
  cases b <;> decide +kernel

/-- **Improved threshold for the printed eight-step circuit**
(arXiv:1206.0800v2, Fig. 2). Both bases, including equality at the
rate cap, using weights 12–17. -/
theorem eightStep_tvDist_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 541 / 500000)
    (hm : 1 ≤ m) :
    tvDist (memoryLaw p p (eightStepBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (103 / 100) ^ (m + 1) := by
  have bound := eightStep_firstPassage (T := T) (eightStep_rate b) hp (by simpa using hP) hm
  simpa using bound

/-- **Improved six-step threshold** using the same decoder with weights 12–16. -/
theorem sixStep_tvDist_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 141 / 100000)
    (hm : 1 ≤ m) :
    tvDist (memoryLaw p 0 (sixStepBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (103 / 100) ^ (m + 1) := by
  have bound := sixStep_firstPassage (T := T) (sixStep_rate b) hp (by simpa using hP) hm
  simpa using bound

/-- The eight-step output law converges to the ideal law up to `p = 0.001082`. -/
theorem tendsto_eightStep_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 541 / 500000) :
    Filter.Tendsto
      (fun n => tvDist (memoryLaw p p (eightStepBlossomDecoder b (n + 1) (n + 1))) (pointDistOn
          (some 0)))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => eightStep_tvDist_firstPassage hp hP (Nat.succ_pos n))
    (tendsto_firstPassage (by norm_num : (1 : ℝ) < 103 / 100))

/-- The six-step output law converges to the ideal law up to `p = 0.00141`. -/
theorem tendsto_sixStep_firstPassage {p : ℝ} (hp : 0 ≤ p) (hP : p ≤ 141 / 100000) :
    Filter.Tendsto
      (fun n => tvDist (memoryLaw p 0 (sixStepBlossomDecoder b (n + 1) (n + 1))) (pointDistOn
          (some 0)))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => sixStep_tvDist_firstPassage hp hP (Nat.succ_pos n))
    (tendsto_firstPassage (by norm_num : (1 : ℝ) < 103 / 100))

end FowlerCircuit
