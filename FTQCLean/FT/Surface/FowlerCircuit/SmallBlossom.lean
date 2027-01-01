/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.UnitPassage
import FTQCLean.FT.Surface.FowlerCircuit.ResetThreshold
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Passage

/-!
# Small integer costs for the verified blossom decoder

New decoders using costs 3 and 4 on the reset circuit, and 4 and 5
on the repeated circuit. The reduction in edge subdivision is quantified
in `SubdivisionSize`. The ordinary unit-cost decoder of `BlossomDecoder`
also satisfies the finite first-passage test.
-/

open Finset ComposableFT

namespace FowlerCircuit

open FowlerCircuit.Directed

variable {m T : ℕ} {b : CheckBasis} {p h : ℝ} {P H α t : ℚ}

/-- Exponents for an ordinary matching decoder. -/
def unitExp : Exponents
  | .long, _ => 0
  | _, _ => 1

/-- Give straight lines weight three and diagonal lines weight four. -/
def shortExp : Exponents
  | .long, _ => 0
  | .h, _ | .v, _ | .s, _ => 3
  | _, _ => 4

/-- In the repeated circuit, the high-rate axial line and the
time-like line receive cost four. Other lines receive cost five.
The long line is present only if reports can be wrong. -/
def repeatedShortExp (b : CheckBasis) (reports : Bool) : Exponents
  | .long, _ => if reports then 5 else 0
  | .h, _ => match b with | .Z => 4 | .X => 5
  | .v, _ => match b with | .Z => 5 | .X => 4
  | .s, _ => 4
  | _, _ => 5

noncomputable def shortBlossomDecoder (b : CheckBasis) (m T : ℕ) : Decoder (problem b m T) :=
  isPatchGraph_matchingGraph.weightedBlossomDecoder shortExp
    (fun k x hk => by cases k <;> first | exact absurd rfl hk | exact Nat.succ_pos _)
    (Or.inr fun _ _ _ => sub_mem_directions)

noncomputable def repeatedShortBlossomDecoder (b : CheckBasis) (m T : ℕ) :
    Decoder (repeatedProblem b m T ∅) :=
  isPatchGraph_repeatedGraph.weightedBlossomDecoder (repeatedShortExp b false)
    (fun k x hk => by cases k <;> cases b <;> first | exact absurd rfl hk | exact Nat.succ_pos _)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)

noncomputable def reportShortBlossomDecoder (b : CheckBasis) (m T : ℕ)
    (S : Finset (RepeatedReport b m T)) : Decoder (repeatedProblem b m T S) :=
  isPatchGraph_repeatedGraph.weightedBlossomDecoder (repeatedShortExp b true)
    (fun k x _ => by cases k <;> cases b <;> exact Nat.succ_pos _) (Or.inl fun _ => Nat.succ_pos _)

/-- Ordinary blossom on the original graph. -/
theorem unit_firstPassage (cert : Reset b P H α t unitExp)
    (hp : 0 ≤ p) (hh : 0 ≤ h) (hP : p ≤ P) (hH : h ≤ H) (hm : 1 ≤ m) :
    tvDist (memoryLaw p h (blossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  obtain ⟨hP1,hH1,hα,hα1,-,ht⟩ := cert
  have hp1 := hP.trans (show (P : ℝ) ≤ 1 by exact_mod_cast hP1)
  have hh1 := hH.trans (show (H : ℝ) ≤ 1 by exact_mod_cast hH1)
  have he : (0 : ℝ) < α := by exact_mod_cast hα
  have he1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have hdec := (isUnitMatchingDecoder_blossomDecoder (b := b) (m := m) (T := T)).uniform he.le he1
  have hy (k : LineKind) (x : Bool) : (powers α unitExp k x : ℝ) = equalWeight α k x := by
    cases k <;> simp [equalWeight,powers,unitExp]
  rw [tvDist_memoryLaw_eq hp hp1 hh hh1,logicalFail,hdec.1.failProb_eq_failProb]
  exact isPatchGraph_matchingGraph.failProb_firstPassage
    ((circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp hh) fun _ => by
      unfold strength; split_ifs <;> assumption)
    (sideRates_nonneg (hp.trans hP) (hh.trans hH)) (equalWeight_nonneg he.le)
    (fun k s => by unfold equalWeight; split <;> first | exact he1 | exact zero_le_one)
    (fun k s hk => by simpa [equalWeight,hk] using he)
    (Or.inr fun _ _ _ => sub_mem_directions)
    (fun e => (rate_le_sideRates hp hh hm e).trans (mul_le_mul_of_nonneg_left
      (lineVal_mono (sideRates_mono hP hH) e)
      (by unfold MatchingGraph.boundaryFactor; split_ifs <;> norm_num)))
    (ht.prices (cast_resetRates _ _ _) hy) hdec

/-- Both reset schedules use the same 3–4 decoder. -/
theorem short_firstPassage (cert : Reset b P H α t shortExp)
    (hp : 0 ≤ p) (hh : 0 ≤ h) (hP : p ≤ P) (hH : h ≤ H) (hm : 1 ≤ m) :
    tvDist (memoryLaw p h (shortBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) :=
  cert.bound hp hh hP hH hm fun k s hk => by
    cases k <;> first | exact absurd rfl hk | exact Nat.succ_pos _

/-- 4–5 costs for repeated measurements without wrong reports. -/
theorem repeatedShort_firstPassage {g i f s : ℚ} {e : OpRates}
    (cert : Repeated b g i f s 0 α t (repeatedShortExp b false))
    (he : e.IsValid) (hb : e.IsBounded g i f s 0) (hm : 1 ≤ m) :
    tvDist (repeatedLaw e ∅ (repeatedShortBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) :=
  cert.bound he (by simpa using hb) hm
    (fun k x hk => by cases k <;> cases b <;> first | exact absurd rfl hk | exact Nat.succ_pos _)
    (Or.inr fun _ _ _ => sub_mem_directions_of_repeatedGraph)

/-- 4–5 costs with arbitrary split between wrong reports and projections. -/
theorem reportShort_firstPassage {e : OpRates} {S : Finset (RepeatedReport b m T)}
    (cert : Repeated b P P P (2 * P) P α t (repeatedShortExp b true))
    (hg : e.gate ≤ P) (hi : e.idle ≤ P)
    (hM : e.project + e.misread ≤ P) (hP : e.prep ≤ P) (he : e.IsValid)
    (hm : 1 ≤ m) :
    tvDist (repeatedLaw e S (reportShortBlossomDecoder b m T S)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (t : ℝ) ^ (m + 1) := by
  refine cert.bound he ?_ hm (fun k x _ => by cases b <;> cases k <;> exact Nat.succ_pos _)
    (Or.inl fun _ => Nat.succ_pos _)
  refine ⟨hg,hi,hM,hP,?_,by linarith [he.project_nonneg],by linarith [he.gate_nonneg]⟩
  push_cast
  linarith

end FowlerCircuit
