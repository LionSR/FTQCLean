/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.LevelReduction
import FTQCLean.FT.GenericThreshold
import FTQCLean.FT.Threshold.LevelReduction

/-!
# Recursive substitution as a level reduction of the library

The rest of the library obtains thresholds from `LevelReduction`: a noisy circuit simulates another
one, in which the bad locations are the faulty ones (Gottesman, Section 14.3). The recursive
simulation of Aharonov and Ben-Or has this form. `encodedCircuit` is the `r`-fold substitution of a
circuit, on encoded inputs and with an ideal decoder at the end, as a `NoisyCircuit`, and
`sourceCircuit` is the circuit itself. `Corrects.levelReduction` is the `LevelReduction` between
them. The bad locations are the rectangles which are not sparse, and the malignant sets are the
certificates which Section 7.7 of the paper counts. The rate of a location after the reduction is at
most `bound m k q r`, the number of Lemma 11 (`Corrects.levelReduces`). So the threshold of the code
is `thresholdRate (m.choose (k + 1)) k`, the number that the library uses for every family of level
reductions (`threshold_condition_iff`, `Corrects.statDist_encoded_thresholdRate`).

The noise is general. A realization with faults in `Φ` is any trace-preserving map in the span of
the two-sided operator paths which are free at the locations of `Φ`. This contains every joint noise
of the struck gates, also with an environment that persists (`mem_realizations`).

The final decoding is ideal here. The readout with faults is in `Computation/Response`.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

open PhysicalClock SupportedChannel
open scoped ComplexOrder

variable {Q S A B F : Ports} {G H : Alphabet Q} {J O I : Type} {m k q ρ r : ℕ}
  {P : Book G S m} {c : Code Q S} {v : Script H S S} {D : Companion G}
  {u : Net G J A B} {w : Net G J A F} {o : B → F}

/-!
## Realizations with faults at marked locations
-/

/-- The channels of a circuit with faults at the marked locations. The circuit `w` retains the wires
which the circuit itself discards. -/
def Realizations (w : Net G J A F) (o : B → F) (h : J → Bool) : Type 1 :=
  {K : Device Q A B // K.IsTP ∧ K.adjoint.map ∈ visible id o (cross (w.path h))}

/-- Every trace-preserving joint response of a circuit is one of its realizations. -/
theorem mem_realizations (e : Shadow D id o u w) {h : J → Bool} {K : Device Q A B}
    (hk : K.adjoint.map ∈ u.response h) : K.adjoint.map ∈ visible id o (cross (w.path h)) := by
  obtain ⟨N, hn, ht⟩ := e.response _ hk
  exact ⟨N, Net.response_le _ _ hn, ht⟩

/-- A joint response of the substituted circuit is a realization of `encodedCircuit`. -/
theorem compiled_realization (e : Shadow D id o u w) (hd : P.Aligned D) {h : sites m r J → Bool}
    {K : Device Q (region S r A) (region S r B)} (hk : K.adjoint.map ∈ (P.compile r u).response h) :
    K.adjoint.map ∈ visible id (regionMap S r o) (cross ((P.compile r w).path h)) := by
  have hs := e.compile hd r
  rw [regionMap_id] at hs
  exact mem_realizations hs hk

/-- The same channel for equal marks. -/
def Realizations.congr {h h' : J → Bool} (e : h = h') (K : Realizations w o h) :
    Realizations w o h' :=
  ⟨K.val, K.property.1, e ▸ K.property.2⟩

/-- Without faults a realization is the ideal circuit. -/
theorem Realizations.map_eq [Nonempty Q] (e : Shadow D id o u w) (hw : w.Simple) {h : J → Bool}
    (hh : ∀ j, h j = false) (K : Realizations w o h) : K.val.map = u.ideal.map := by
  obtain ⟨K, hk, N, hn, ht⟩ := K
  obtain rfl : h = fun _ => false := funext hh
  obtain ⟨z, rfl⟩ := cross_pure w.ideal w.ideal_tp (Classical.arbitrary Q) w.ideal_mem
    (w.simple_thin hw) hn
  have hm : Link id o u.ideal w.ideal := e.extension.run _ _
  have he (M : Act Q B B) : K.adjoint.map M = z • u.ideal.adjoint.map M := by
    have h := ht M
    rwa [LinearMap.smul_apply, hm, expose_id, expose_id, eq_comm] at h
  have h₁ := he 1
  rw [pull_one _ hk, pull_one _ u.ideal_tp] at h₁
  let x : Wire A Q := fun _ => Classical.arbitrary Q
  have hz := congrFun (congrFun h₁ x) x
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hz
  exact map_of_pull (LinearMap.ext fun M => by rw [he, ← hz, one_smul])

/-- A realization of the substituted circuit, between the encoder and the ideal decoder, is a
realization of the circuit with faults at the bad rectangles. -/
def Corrects.contract [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (e : Shadow D id o u w) (a : J → Labels m r)
    (K : Realizations (P.compile r w) (regionMap S r o) (flatten m r a)) :
    Realizations w o (fun j => Labels.bad k (a j)) :=
  ⟨(repeatedRead c v r B).comp (K.val.comp (repeatedEncode c r A)),
    (hr.repeatedRead_tp _ _).comp (K.property.1.comp (repeatedEncode_tp _ _ _)), by
    obtain ⟨N, hn, ht⟩ := K.property.2
    refine visible_mem (cross_enclose (repeatedEncode c r A) (repeatedRead c v r F)
      (fun M hm i j => hc.recursive hk hp (Classical.arbitrary Q) r w a M hm i j) hn) fun M => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hr.repeated_link r (visible_injection e), ht,
      expose_id, expose_id, pull_comp, pull_comp]⟩

/-!
## Noisy circuits
-/

variable [Fintype O] [DecidableEq O] [DecidableEq J]

theorem output_dist {K : Device Q A B} (hk : K.IsTP) {σ : Act Q A A} (hσ : σ.PosSemidef)
    (ht : σ.trace = 1) (f : Wire B Q → O) : IsProbDist (born f (K.map σ)) := by
  refine born_dist _ (K.map_posSemidef hσ) ?_
  rw [KrausFamily.trace_map hk, ht, Complex.one_re]

/-- A circuit on the input state `σ`, with a function `f` of its measured output, as a noisy
circuit. -/
def sourceCircuit [Nonempty Q] (e : Shadow D id o u w) (hw : w.Simple) {σ : Act Q A A}
    (hσ : σ.PosSemidef) (ht : σ.trace = 1) (f : Wire B Q → O) : NoisyCircuit J O where
  Real Φ := Realizations w o (fun j => decide (j ∈ Φ))
  out K := born f (K.val.map σ)
  ideal := born f (u.ideal.map σ)
  isProbDist_out K := output_dist K.property.1 hσ ht f
  isProbDist_ideal := output_dist u.ideal_tp hσ ht f
  out_empty K := by rw [K.map_eq e hw (by simp)]

variable [Fintype J]

/-- The `r`-fold substitution of a circuit on the encoding of the state `σ`, with ideal decoding
and a function `f` of the measured result, as a noisy circuit. -/
def encodedCircuit [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (e : Shadow D id o u w) (hw : w.Simple) {σ : Act Q A A}
    (hσ : σ.PosSemidef) (ht : σ.trace = 1) (f : Wire B Q → O) (r : ℕ) :
    NoisyCircuit (J × Address m r) O where
  Real Φ := Realizations (P.compile r w) (regionMap S r o) (flatten m r (marks Φ))
  out K := born f ((hc.contract hr hk hp e _ K).val.map σ)
  ideal := born f (u.ideal.map σ)
  isProbDist_out K := output_dist (hc.contract hr hk hp e _ K).property.1 hσ ht f
  isProbDist_ideal := output_dist u.ideal_tp hσ ht f
  out_empty K := by
    rw [(hc.contract hr hk hp e _ K).map_eq e hw fun j => ?_]
    exact (classified _).mp (classify_empty m r k) j

/-- The recursive simulation of Aharonov and Ben-Or is a level reduction in the sense of the
library. A location is bad if its rectangle is not sparse, and its malignant sets are the
certificates for that. -/
def Corrects.levelReduction [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (e : Shadow D id o u w) (hw : w.Simple)
    {σ : Act Q A A} (hσ : σ.PosSemidef) (ht : σ.trace = 1) (f : Wire B Q → O) (r : ℕ) :
    LevelReduction (encodedCircuit hc hr hk hp e hw hσ ht f r)
      (sourceCircuit e hw hσ ht f) where
  bad := classify k
  malignant := family m r k
  sim {Φ} K := by
    have h : (fun j => Labels.bad k (marks Φ j)) = fun j => decide (j ∈ classify k Φ) := by
      funext j
      simp [classify, marks]
    exact ⟨(hc.contract hr hk hp e _ K).congr h, rfl⟩
  exists_disjoint_witness := classify_witness k

variable [Nonempty Q] [Fintype I]

/-- Local stochastic noise of rate `q` on the `r`-fold substitution is simulated by noise on the
circuit whose rate is the number `bound m k q r` of Lemma 11 of Aharonov and Ben-Or. -/
theorem Corrects.levelReduces (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (e : Shadow D id o u w) (hw : w.Simple)
    {σ : Act Q A A} (hσ : σ.PosSemidef) (ht : σ.trace = 1) (f : Wire B Q → O) (r : ℕ)
    {η : ℝ} (hη : 0 ≤ η) :
    LevelReduces I (encodedCircuit hc hr hk hp e hw hσ ht f r) (sourceCircuit e hw hσ ht f)
      η (bound m k η r) :=
  (hc.levelReduction hr hk hp e hw hσ ht f r).levelReduces fun j => family_mass m r k j hη

/-- The output law of the `r`-fold substitution after ideal decoding, under local stochastic noise
of rate `η`, is within `|J| · bound m k η r` of the law of the ideal circuit. -/
theorem Corrects.statDist_encoded (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (e : Shadow D id o u w) (hw : w.Simple)
    {σ : Act Q A A} (hσ : σ.PosSemidef) (ht : σ.trace = 1) (f : Wire B Q → O) (r : ℕ)
    {η : ℝ} (hη : 0 ≤ η)
    (ν : AdvNoise (encodedCircuit hc hr hk hp e hw hσ ht f r) I) (hν : ∀ l, ν.rate l ≤ η) :
    statDist ν.out (born f (u.ideal.map σ)) ≤ Fintype.card J * bound m k η r := by
  obtain ⟨ν', he, h⟩ := hc.levelReduces hr hk hp e hw hσ ht f r hη ν hν
  exact he ▸ ν'.statDist_out_ideal_le_card_mul h

/-!
## The threshold of a code
-/

/-- The condition of Section 7.6 of the paper, `(m choose k + 1) * η ^ (k + 1) < η`, holds exactly
below `thresholdRate (m choose k + 1) k`, which is `(m choose k + 1) ^ (-1 / k)`. -/
theorem threshold_condition_iff {η : ℝ} (hη : 0 < η) (hk₀ : k ≠ 0) (hm : k < m) :
    (m.choose (k + 1) : ℝ) * η ^ (k + 1) < η ↔ η < thresholdRate (m.choose (k + 1) : ℝ) k := by
  rw [lt_thresholdRate_iff (Nat.cast_pos.mpr (Nat.choose_pos hm)) hk₀ hη.le, pow_succ,
    ← mul_assoc]
  exact mul_lt_iff_lt_one_left hη

/-- The threshold printed in the arXiv version, `(m choose k + 1) ^ (-k)`, is at most the rate of
`threshold_condition_iff`, and equal to it for `k = 1`. -/
theorem printed_threshold_le (hk₀ : k ≠ 0) (hm : k < m) :
    ((m.choose (k + 1) : ℝ) ^ k)⁻¹ ≤ thresholdRate (m.choose (k + 1) : ℝ) k := by
  have h : (1 : ℝ) ≤ m.choose (k + 1) := Nat.one_le_cast.mpr (Nat.choose_pos hm)
  have h₀ := zero_lt_one.trans_le h
  rw [le_thresholdRate_iff h₀ hk₀ (by positivity), inv_pow, ← pow_mul, ← div_eq_mul_inv,
    div_le_one (by positivity)]
  exact le_self_pow₀ h (mul_ne_zero hk₀ hk₀)

/-- The threshold of a code with rectangles of at most `m` locations, of which any `k` may be
faulty. Below the rate `p = (m choose k + 1) ^ (-1 / k)` the error of the `r`-fold substitution is
at most `|J| * p * (η / p) ^ ((k + 1) ^ r)`. -/
theorem Corrects.statDist_encoded_thresholdRate (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (e : Shadow D id o u w) (hw : w.Simple)
    {σ : Act Q A A} (hσ : σ.PosSemidef) (ht : σ.trace = 1) (f : Wire B Q → O) (r : ℕ)
    (hk₀ : k ≠ 0) (hm : k < m) {η : ℝ} (hη : 0 ≤ η)
    (ν : AdvNoise (encodedCircuit hc hr hk hp e hw hσ ht f r) I) (hν : ∀ l, ν.rate l ≤ η) :
    let p := thresholdRate (m.choose (k + 1) : ℝ) k
    statDist ν.out (born f (u.ideal.map σ)) ≤ Fintype.card J * (p * (η / p) ^ (k + 1) ^ r) := by
  refine (hc.statDist_encoded hr hk hp e hw hσ ht f r hη ν hν).trans_eq ?_
  rw [bound_eq, mul_pow_sum_eq_thresholdRate (Nat.cast_pos.mpr (Nat.choose_pos hm)) hk₀]

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
