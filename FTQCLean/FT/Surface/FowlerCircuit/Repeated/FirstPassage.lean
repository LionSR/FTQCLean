/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.OperatingPoints

/-!
# Thresholds for five repeated-measurement noise models

New finite-size and convergence results on the no-reset circuit of
Wang, Fowler and Hollenberg (arXiv:1009.3686, Fig. 1). The inequalities
include the endpoints. All use the existing integer-weight blossom
decoders and hold for either logical basis.
-/

open Finset ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {p : ℝ} {e : OpRates}

/-- **Noiseless preparation**, with common gate, idle and projection
error probability `p ≤ 0.00173`. -/
theorem standard_tvDist_firstPassage (hp : 0 ≤ p) (hP : p ≤ 173 / 100000) (hm : 1 ≤ m) :
    tvDist (repeatedLaw (standardRates p) ∅ (repeatedWeightedBlossomDecoder b m T))
        (pointDistOn (some 0)) ≤ 10 * (T + 2) * (m + 1) / (26 / 25) ^ (m + 1) := by
  simpa using standard_firstPassage (T := T) (standard_rate b) hp
    (by linarith) (by simpa using hP) hm

/-- **Noisy preparation**, with common rate `p ≤ 0.001589`.
An upper bound on each probability suffices. -/
theorem full_tvDist_firstPassage (he : e.IsValid)
    (hg : e.gate ≤ 1589 / 1000000) (hi : e.idle ≤ 1589 / 1000000)
    (hq : e.project ≤ 1589 / 1000000) (hp : e.prep ≤ 1589 / 1000000)
    (h0 : e.misread = 0) (hm : 1 ≤ m) :
    tvDist (repeatedLaw e ∅ (repeatedRegionBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (51 / 50) ^ (m + 1) := by
  simpa using region_firstPassage (T := T) (full_rate b) he
    (by constructor <;> push_cast <;> linarith) hm

/-- **Balanced model** with gate rate at most `0.00178`, idle rate
`4p/5`, projection and preparation rates `8p/15`. -/
theorem balanced_tvDist_firstPassage (hp : 0 ≤ p) (hP : p ≤ 178 / 100000) (hm : 1 ≤ m) :
    tvDist (repeatedLaw ⟨p,4 / 5 * p,8 / 15 * p,0,8 / 15 * p⟩ ∅
        (repeatedRegionBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (21 / 20) ^ (m + 1) := by
  let e : OpRates := ⟨p,4 / 5 * p,8 / 15 * p,0,8 / 15 * p⟩
  have he : e.IsValid := by constructor <;> simp only [e] <;> linarith
  simpa using region_firstPassage (T := T) (balanced_rate b) he
    (by constructor <;> (try simp only [e]) <;> push_cast <;> linarith) hm

/-- **Ion-trap model** with gate rate at most `0.00228`, idle rate
`p/1000`, projection and preparation rates `p/100`. -/
theorem ionTrap_tvDist_firstPassage (hp : 0 ≤ p) (hP : p ≤ 228 / 100000) (hm : 1 ≤ m) :
    tvDist (repeatedLaw ⟨p,p / 1000,p / 100,0,p / 100⟩ ∅
        (repeatedRegionBlossomDecoder b m T)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (51 / 50) ^ (m + 1) := by
  let e : OpRates := ⟨p,p / 1000,p / 100,0,p / 100⟩
  have he : e.IsValid := by constructor <;> simp only [e] <;> linarith
  simpa using region_firstPassage (T := T) (ionTrap_rate b) he
    (by constructor <;> (try simp only [e]) <;> push_cast <;> linarith) hm

/-- **Measurement failures** can be split arbitrarily between wrong
projections and wrong reports, at common cap `0.00117`. -/
theorem misreport_tvDist_firstPassage {S : Finset (RepeatedReport b m T)}
    (hg : e.gate ≤ 117 / 100000) (hi : e.idle ≤ 117 / 100000)
    (hM : e.project + e.misread ≤ 117 / 100000) (hP : e.prep ≤ 117 / 100000)
    (he : e.IsValid) (hm : 1 ≤ m) :
    tvDist (repeatedLaw e S (repeatedMisreportBlossomDecoder b m T S)) (pointDistOn (some 0)) ≤
      10 * (T + 2) * (m + 1) / (27 / 25) ^ (m + 1) := by
  simpa using misreport_firstPassage (S := S) (misreport_rate b)
    (by simpa using hg) (by simpa using hi) (by simpa using hM) (by simpa using hP) he hm

/-- At the standard rate with ideal preparations, equal distance
and duration give convergence to the ideal outcome. -/
theorem tendsto_standard_firstPassage (hp : 0 ≤ p) (hP : p ≤ 173 / 100000) :
    Filter.Tendsto
      (fun n => tvDist (repeatedLaw (standardRates p) ∅
        (repeatedWeightedBlossomDecoder b (n + 1) (n + 1))) (pointDistOn (some 0)))
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ => tvDist_nonneg _ _)
    (fun n => standard_tvDist_firstPassage hp hP (Nat.succ_pos n))
    (tendsto_firstPassage (by norm_num : (1 : ℝ) < 26 / 25))

end FowlerCircuit
