/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal

/-!
# Measurement-free fault tolerance with gates of bounded fan-in: the threshold

Gottesman, Section 15.3.1 (p. 286-289, Figures 15.4 and 15.5). The classical processing of a
fault-tolerant protocol is done by fault-tolerant gadgets acting on bits in a repetition code,
every gate acts on a bounded number of qubits, and a fault may hit every qubit of its gate.

This file states the threshold theorem of that content for the circuits `MFU.Circuit` in which
every gate has at most two control qubits (`Circuit.FanIn 2`) under the noise `Circuit.noisy
true`, and derives it from one named hypothesis, the level reduction of the tower
(`MFU.FanInReduction`).

## The form of the level reduction

A fault in a gate with a classical control is not a Pauli fault of the simulated circuit: with
two faults on the control bits of a transversal AND on the three-bit repetition code the decoded
gate is a constant, and a wrong control of a Hadamard gate is a Hadamard fault. So the level `0`
of the tower is taken to be the composite of the factories and the consumer *with measurements*
(`DistillTower.compW`), and a simulated fault outside the waits of the raw magic states is not
described at all: the noisy circuit `MFU.junk N W` adds to `N`, for every set of locations not
inside `W`, all probability distributions as realizations. A fault path inside the input waits
is a causal Pauli realization of the level `0` of main (`DistillTower.cn`), for which
`DistillTower.level0_good` holds. The hypothesis `FanInReduction c a` gives two rates, as
`HilbertMB.MemTower.exists_advNoise_towerSpec` does: `a p` on the input waits and
`c⁻¹ (c p) ^ 2 ^ k` elsewhere.

## Main statements

* `MFU.junk`, `MFU.statDist_junk_le_of_good`: the completion and its union bound.
* `MFU.statDist_level0_le`: the level `0` with two rates.
* `MFU.FanInReduction`: the named hypothesis.
* `MFU.exists_threshold_fanIn_two_of_reduction`: the threshold theorem.
-/

open Matrix Finset

namespace MFU

open CSSTower HTower STower ATower MTower MInj DistillTower

section Junk

variable {Loc Out : Type} [Fintype Out]

/-- **The completion of a noisy circuit outside a set `W` of locations**: the realizations on a
set of locations `Φ` are those of `N` and, if `Φ` is not inside `W`, every probability
distribution on the outcomes. A fault outside `W` is counted as an arbitrary failure. -/
def junk (N : NoisyCircuit Loc Out) (W : Finset Loc) : NoisyCircuit Loc Out where
  Real Φ := N.Real Φ ⊕ {μ : Out → ℝ // IsProbDist μ ∧ ¬ Φ ⊆ W}
  out r := Sum.elim (fun r => N.out r) (fun μ => μ.val) r
  ideal := N.ideal
  isProbDist_out r := by
    rcases r with r | μ
    · exact N.isProbDist_out r
    · exact μ.property.1
  isProbDist_ideal := N.isProbDist_ideal
  out_empty r := by
    rcases r with r | μ
    · exact N.out_empty r
    · exact absurd (Finset.empty_subset W) μ.property.2

/-- The ideal distribution of the completion is that of the circuit. -/
@[simp]
theorem junk_ideal (N : NoisyCircuit Loc Out) (W : Finset Loc) : (junk N W).ideal = N.ideal :=
  rfl

/-- **The union bound on the completion**: if the family `𝓜` of malignant sets contains every
location outside `W`, and every realization of `N` whose fault path contains no malignant set is
ideal, then noise on the completion is within the weight of `𝓜` of the ideal distribution. -/
theorem statDist_junk_le_of_good [DecidableEq Loc] {N : NoisyCircuit Loc Out} {W : Finset Loc}
    {I : Type} [Fintype I] (ν : AdvNoise (junk N W) I) (𝓜 : Finset (Finset Loc))
    (hW : ∀ l, l ∉ W → {l} ∈ 𝓜)
    (h : ∀ {Φ : Finset Loc} (r : N.Real Φ), (∀ S ∈ 𝓜, ¬ S ⊆ Φ) → N.out r = N.ideal) :
    statDist ν.out N.ideal ≤ ∑ S ∈ 𝓜, ∏ l ∈ S, ν.rate l := by
  refine statDist_le_of_good ν 𝓜 fun i hi => ?_
  rcases hr : ν.real i with r | μ
  · exact h r hi
  · obtain ⟨l, hl, hlW⟩ := Finset.not_subset.mp μ.property.2
    exact absurd (Finset.singleton_subset_iff.mpr hl) (hi _ (hW l hlW))

end Junk

section Base

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)

/-- **The input waits** of the composite of the factories and the consumer: the waits of the raw
magic states, the locations at which a magic state is injected into the tower. -/
noncomputable def inWaits : Finset (compW A M F).C.L :=
  Finset.univ.image fun y : Rm × F.Lv => (Sum.inl y : (compW A M F).C.L)

/-- **The level `0` of the tower with bounded fan-in**: the composite with measurements under
causal Pauli faults (`DistillTower.cn` at the level `0`), completed outside the input waits. -/
noncomputable abbrev level0 : NoisyCircuit (compW A M F).C.L Out :=
  junk (cn (compMagic A M F) (isDensity_sigmaL F (Rm := Rm)) 0) (inWaits A M F)

/-- **The level `0` with two rates** (Gottesman, Sections 13.4 and 15.3.1): noise on the
completed level `0` of rate `q` on the input waits and `δ` elsewhere is within
`|L| δ + |R| 105 ^ (2 ^ r - 1) q ^ (2 ^ r)` of the adaptive Born law of the consumer on perfect
magic states; `r` is the number of rounds of distillation. -/
theorem statDist_level0_le {I : Type} [Fintype I] (ν : AdvNoise (level0 A M F) I) {q δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hν : ∀ l, ν.rate l ≤ if l ∈ inWaits A M F then q else δ) :
    statDist ν.out (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Fintype.card (compW A M F).C.L * δ +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * q ^ (2 ^ F.dep)) := by
  have hσ := isDensity_sigmaL F (Rm := Rm)
  have hideal : (cn (compMagic A M F) hσ 0).ideal = A.adaptLaw (MInj.embed M.ι sigmaT) := by
    change (MInj.jnoisy (compMagic A M F) hσ 0).ideal = _
    rw [MInj.jnoisy_zero_ideal]
    exact comp_ideal A M F
  rw [← hideal]
  refine (statDist_junk_le_of_good ν (malSet A M F) ?_ fun r hr =>
    level0_good A M F r hr).trans ?_
  · intro l hl
    rcases l with y | l
    · exact absurd (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩) hl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
  have hf : ∀ S : Finset (compW A M F).C.L, 0 ≤ ∏ l ∈ S, ν.rate l := fun S =>
    Finset.prod_nonneg fun l _ => ν.rate_nonneg l
  have hin : ∀ y : Rm × F.Lv, (Sum.inl y : (compW A M F).C.L) ∈ inWaits A M F := fun y =>
    Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
  have hout : ∀ l : (comp A M F).C.L, (Sum.inr l : (compW A M F).C.L) ∉ inWaits A M F :=
    fun l h => by
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h
      exact Sum.inl_ne_inr hy
  refine (sum_union_le_of_nonneg hf _ _).trans (add_le_add ?_ ?_)
  · refine (le_of_eq (sum_image_singleton (fun l : (comp A M F).C.L =>
      (Sum.inr l : (compW A M F).C.L)) Sum.inr_injective _)).trans ?_
    calc ∑ l : (comp A M F).C.L, ν.rate (Sum.inr l)
        ≤ ∑ _l : (comp A M F).C.L, δ :=
          Finset.sum_le_sum fun l _ =>
            (hν _).trans (le_of_eq (ite_eq_right_of_eq_false _ _ (eq_false (hout l))))
      _ = Fintype.card (comp A M F).C.L * δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card (compW A M F).C.L * δ := by
          gcongr
          exact Fintype.card_le_of_injective (fun l : (comp A M F).C.L =>
            (Sum.inr l : (compW A M F).C.L)) Sum.inr_injective
  · exact sum_biUnion_mal F (fun r => ⟨fun x => (Sum.inl (r, x) : (compW A M F).C.L),
      fun _ _ h => (Prod.mk.inj (Sum.inl_injective h)).2⟩) ν.rate_nonneg
      (fun r x => (hν _).trans (le_of_eq (ite_eq_left_of_eq_true _ _ (eq_true (hin (r, x)))))) hq

end Base

/-- **The level reduction of the measurement-free tower with gates of bounded fan-in**
(Gottesman, Section 15.3.1, Figures 15.4 and 15.5; the named hypothesis of
`exists_threshold_fanIn_two_of_reduction`). For every consumer `A` with magic states `M`, every
factory `F` and every number of levels `k` there is a measurement-free circuit `C` with distinct
labels and at most two control qubits per gate such that adversarial local stochastic Pauli
noise of rate `p`, `c p ≤ 1 / 2`, on all qubits of the gates of `C` has the outcome distribution
of a noise on the completed level `0` (`level0`) of rate `a p` on the input waits and
`c⁻¹ (c p) ^ 2 ^ k` on the other locations. The hidden variable may change. -/
def FanInReduction (c a : ℝ) : Prop :=
  ∀ (Out Rm : Type) [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
    (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) (k : ℕ),
    ∃ C : Circuit Out, C.Nodup ∧ C.FanIn 2 ∧
      ∀ {I : Type} [Fintype I] (ν : AdvNoise (C.noisy true) I) {p : ℝ}, 0 ≤ p →
        c * p ≤ 1 / 2 → (∀ l, ν.rate l ≤ p) →
        ∃ (I' : Type) (_ : Fintype I') (ν₀ : AdvNoise (level0 A M F) I'), ν₀.out = ν.out ∧
          ∀ l, ν₀.rate l ≤ if l ∈ inWaits A M F then a * p else c⁻¹ * (c * p) ^ 2 ^ k

/-- **Rounds and levels for a target accuracy**: for `c p ≤ 1 / 2` and `105 a p < 1` there are a
number of rounds `r` and a number of levels `k` with
`L_r c⁻¹ (c p) ^ 2 ^ k + n 105 ^ (2 ^ r - 1) (a p) ^ 2 ^ r < ε`, whatever the numbers `L r`. -/
theorem exists_rounds_level (L : ℕ → ℕ) (n : ℕ) {c a p ε : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (hp0 : 0 ≤ p) (hpc : c * p ≤ 1 / 2) (hpa : 105 * (a * p) < 1) (hε : 0 < ε) :
    ∃ r k : ℕ, (L r : ℝ) * (c⁻¹ * (c * p) ^ 2 ^ k) +
      n * (105 ^ (2 ^ r - 1) * (a * p) ^ 2 ^ r) < ε := by
  have hap : 0 ≤ a * p := mul_nonneg ha hp0
  have hcp : 0 ≤ c * p := mul_nonneg hc.le hp0
  obtain ⟨r, hr⟩ := exists_mul_pow_two_pow_lt (Nat.cast_nonneg n)
    (mul_nonneg (by norm_num) hap) hpa (half_pos hε)
  obtain ⟨k, hk⟩ := exists_mul_pow_two_pow_lt (c := (L r : ℝ) * c⁻¹)
    (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hc.le)) hcp (by linarith) (half_pos hε)
  refine ⟨r, k, ?_⟩
  have h105 : (105 : ℝ) ^ (2 ^ r - 1) ≤ 105 ^ 2 ^ r :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have h1 : (n : ℝ) * (105 ^ (2 ^ r - 1) * (a * p) ^ 2 ^ r) ≤ n * (105 * (a * p)) ^ 2 ^ r := by
    rw [mul_pow 105 (a * p)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h105 (pow_nonneg hap _)) (Nat.cast_nonneg n)
  rw [← mul_assoc]
  linarith

/-- **Measurement-free fault tolerance with gates of bounded fan-in, from the level reduction**
(Gottesman, Section 15.3.1, p. 286-289): if the tower has the level reduction `FanInReduction c
a`, there is a threshold `p₀ > 0` such that for every adaptive Clifford circuit `A` on magic
states `M`, every rate `p < p₀` and every `ε > 0` there is a measurement-free circuit with
distinct labels, in which every gate is a `CNOT` or a one-qubit gate among `I, X, Z, H, S, S†`
selected by at most two control qubits, whose outcome distribution under adversarial local
stochastic noise of rate `p` is within `ε` of the adaptive Born law of `A` on perfect magic
states. A fault of a gate is a Pauli operator on all qubits of the gate, controls included.

Restrictions that remain:
* the level reduction `FanInReduction c a` is a hypothesis; the threshold is
  `min (1 / (2 c)) (1 / (105 a))`, not a number;
* the faults are Pauli operators after the gates, chosen by an adversary with a hidden variable;
  the qubits start in `|0⟩` or, the raw magic states, in `|T⟩` without fault, and one
  measurement of all qubits in the `Z` basis without fault ends the circuit;
* the ideal computation is an adaptive Clifford circuit on magic states (`FCircuit`, `MagicIn`),
  not a word in Clifford and `T` gates;
* the size of the circuit is not bounded. -/
theorem exists_threshold_fanIn_two_of_reduction {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (H : FanInReduction c a) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ (Out Rm : Type) [Fintype Out] [DecidableEq Out] [Fintype Rm]
      [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm) {p ε : ℝ}, 0 ≤ p → p < p₀ →
      0 < ε → ∃ C : Circuit Out, C.Nodup ∧ C.FanIn 2 ∧ ∀ {I : Type} [Fintype I]
        (ν : AdvNoise (C.noisy true) I), (∀ l, ν.rate l ≤ p) →
          statDist ν.out (A.adaptLaw (MInj.embed M.ι sigmaT)) < ε := by
  refine ⟨min (1 / (2 * c)) (1 / (105 * a)), lt_min (by positivity) (by positivity), ?_⟩
  intro Out Rm _ _ _ _ A M p ε hp0 hp hε
  have hpc : c * p ≤ 1 / 2 := by
    have h := (hp.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hpa : 105 * (a * p) < 1 := by
    have h := hp.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨r, k, hrk⟩ := exists_rounds_level
    (fun r => Fintype.card (compW A M (Fac.depth r)).C.L) (Fintype.card Rm) hc ha.le hp0 hpc
    hpa hε
  obtain ⟨C, hn, hf, hC⟩ := H Out Rm A M (Fac.depth r) k
  refine ⟨C, hn, hf, fun {I} _ ν hν => ?_⟩
  obtain ⟨I', _, ν₀, hout, hrate⟩ := hC ν hp0 hpc hν
  rw [← hout]
  have hb := statDist_level0_le A M (Fac.depth r) ν₀ (mul_nonneg ha.le hp0)
    (mul_nonneg (inv_nonneg.mpr hc.le) (pow_nonneg (mul_nonneg hc.le hp0) _)) hrate
  rw [Fac.dep_depth] at hb
  exact lt_of_le_of_lt hb hrk

end MFU
