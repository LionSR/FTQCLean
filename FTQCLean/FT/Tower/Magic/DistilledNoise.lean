/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.DistilledOutput
import FTQCLean.FT.Tower.Magic.FactoryNoise
import FTQCLean.FT.Tower.Magic.InjectedNoise

/-!
# The noise of factories with distilled magic states

A protocol uses many factories with distilled magic states, and one noise acts on all of them and on
the rest of the protocol. The output of one factory is described by
`DistillTower.Consumer.distilled_out`.

## Main statements

* `DistillTower.Consumer.mass_common_le`: the faults that can make a factory with `k` levels and `r`
  rounds of distillation fail have weight at most
  `|L| p_th (p / p_th) ^ (2 ^ k) + |R| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)`. Here `|L|` is the number
  of locations of the factory at the level `0`, and `|R|` the number of magic states of the
  consumer.
* `DistillTower.Consumer.isNearLS_distilled`: the places of the protocol with an error are local
  stochastic of rate `(c + 1644 a) p`, if a place holds at most `a` outputs, up to the sum of these
  weights. The factories need not be independent.
* `DistillTower.Consumer.errPlaces`, `DistillTower.Consumer.isNearLS_errPlaces`: the largest set of
  such places, and its law.

By `DistillTower.exists_depth_level` the weight is below any `ε > 0` for some `r` and `k`, if
`p < p_th / 2`.

## Restrictions

The waits that the tower needs are not listed as locations, so they have no faults here. The size of
the factories is bounded in `FTQCLean.FT.Tower.Magic.WordSize`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 5 and 6; *Surviving as a Quantum Computer in a Classical World* (draft
of 31 March 2026), Section 13.4 and Theorems 10.4 and 14.7. The constants are not from the sources.
-/

open Finset ConstantOverheadTeleport DecodingNoise

namespace DistillTower

open STower STower.InjCircuit CSSTower MTower MInj

namespace Consumer

variable {Rm I : Type} [Fintype Rm] [DecidableEq Rm] [Fintype I] [DecidableEq I]
  (D : Consumer Rm I) (F : Fac)

/-- **The sets of faults that can make the tower with distilled magic states fail.** -/
noncomputable def common (k : ℕ) : Finset (Finset ((D.distilled F).tower k).C.L) :=
  (D.distilled F).lift (malSet D.A D.M F) k

/-- **The weight of a failure** of the tower with `k` levels and distilled magic states, for the
rate `p`. The first term is for the locations of the factories and of the consumer, the second is
for the raw magic states. -/
noncomputable def failWeight (k : ℕ) (p : ℝ) : ℝ :=
  Fintype.card (compW D.A D.M F).C.L * (towerThreshold * (p / towerThreshold) ^ 2 ^ k) +
    Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (37 * p) ^ 2 ^ F.dep)

theorem mass_common_le (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2) :
    familyWeight (fun _ => p) (D.common F k) ≤ D.failWeight F k p := by
  have hK : 327645 * p ≤ 1 / 2 := by
    rw [towerThreshold_eq] at hp
    linarith
  obtain ⟨q, h0, hC, hΩ, h⟩ := (D.distilled F).mass_lift_le (malSet D.A D.M F) k
    (p := fun _ => p) (c := p) (ω := p) (fun _ => hp0) hp0 (fun _ _ => le_rfl) fun _ => le_rfl
  rw [cRate_eq_threshold] at hC
  have hT : 0 < towerThreshold := by rw [towerThreshold_eq]; norm_num
  exact h.trans (sum_malSet_le D.A D.M F h0 (by positivity)
    (fun l => hC _ fun r h => Sum.inr_ne_inl h)
    (fun y => (hΩ y).trans (by have := ωRate_le k p hp0 hK; linarith)) (by positivity))

open Classical in
/-- **The noise of factories with distilled magic states.** The noise `μ` is one local stochastic
law of rate `p ≤ p_th / 2`, `p_th = 1 / 327645`, on all locations: those of the factories, with `k`
levels each, and the other locations `X` of a protocol. The errors of the protocol sit at places
`R`. A place `r` has an error only if one of the at most `c` locations `x` with `d x = r` is faulty,
or if there is a fault next to one of the at most `a` outputs `j` with `f j = r` (`InjCircuit.hit`),
unless the failing locations of some factory contain a malignant set. Then the places with an error
are local stochastic of rate `(c + 1644 a) p`, up to the sum of the failure weights. The factories
need not be independent. The hypothesis on `out` is that of `Consumer.distilled_out`. -/
theorem isNearLS_distilled {τ X P : Type} {Rm J : τ → Type} [Fintype τ] [DecidableEq τ]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [∀ t, Fintype (Rm t)]
    [∀ t, DecidableEq (Rm t)] [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)]
    (T : ∀ t, Consumer (Rm t) (J t)) (F : τ → Fac) (k : ℕ)
    {μ : Finset (X ⊕ Σ t, (((T t).distilled (F t)).tower k).C.L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic μ fun _ => p) (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2)
    (d : X → P) {c : ℕ} (hd : ∀ r, #{x | d x = r} ≤ c) {f : (Σ t, J t) → P}
    {a : ℕ} (hf : ∀ r, #{j | f j = r} ≤ a)
    (out : Finset (X ⊕ Σ t, (((T t).distilled (F t)).tower k).C.L) → Finset P)
    (hout : ∀ Φ, (∀ t, ∀ S ∈ malSet (T t).A (T t).M (F t),
        ¬ S ⊆ ((T t).distilled (F t)).fail k (inPart Φ t)) → ∀ r ∈ out Φ,
      (∃ x, d x = r ∧ Sum.inl x ∈ Φ) ∨
        ∃ j, f j = r ∧ ((T j.1).distilled (F j.1)).hit j.2 k (inPart Φ j.1)) :
    IsNearLS (fiberWeight out μ) (fun _ => (c + a * 1644) * p)
      (∑ t, (T t).failWeight (F t) k p) := by
  have hK : 327645 * p ≤ 1 / 2 := by
    rw [towerThreshold_eq] at hp
    linarith
  refine (isNearLS_parts (fun t => (T t).common (F t) k)
    (fun t j => ((T t).distilled (F t)).wit j k)
    (fun t j => (((T t).distilled (F t)).tower k).regs.reg j)
    (fun t => (((T t).distilled (F t)).tower k).regs.disjoint)
    (fun t j => ((T t).distilled (F t)).wit_subset j k) (ρ := 1644 * p) hw hp0 (by positivity)
    (fun t => (T t).mass_common_le (F t) k hp0 hp)
    (fun t j => ((T t).distilled (F t)).mass_wit_le j k hp0 hK) d hd hf out
    fun Φ hΦ r hr => ?_).mono (fun _ => by rw [add_mul, mul_assoc]) le_rfl
  refine (hout Φ (fun t S hS h => ?_) r hr).imp_right fun ⟨j, hj, h⟩ => ⟨j, hj, ?_⟩
  · obtain ⟨N, hN, h1⟩ := ((T t).distilled (F t)).exists_lift hS k h
    exact hΦ t N hN h1
  · exact ((T j.1).distilled (F j.1)).exists_wit_of_hit j.2 k h

open Classical in
/-- **The places that can have an error**, for the faults `Φ`: those charged with a faulty location
outside the factories, and the outputs of a factory next to a fault. If the locations of a factory
that fail contain a malignant set, nothing is known about its outputs, and every place can have an
error. -/
noncomputable def errPlaces {τ X P : Type} {Rm J : τ → Type} [DecidableEq τ] [DecidableEq X]
    [Fintype P] [∀ t, Fintype (Rm t)] [∀ t, DecidableEq (Rm t)] [∀ t, Fintype (J t)]
    [∀ t, DecidableEq (J t)] (T : ∀ t, Consumer (Rm t) (J t)) (F : τ → Fac) (k : ℕ) (d : X → P)
    (f : (Σ t, J t) → P)
    (Φ : Finset (X ⊕ Σ t, (((T t).distilled (F t)).tower k).C.L)) : Finset P :=
  univ.filter fun r => (∃ t, ∃ S ∈ malSet (T t).A (T t).M (F t),
      S ⊆ ((T t).distilled (F t)).fail k (inPart Φ t)) ∨
    (∃ x, d x = r ∧ Sum.inl x ∈ Φ) ∨
      ∃ j, f j = r ∧ ((T j.1).distilled (F j.1)).hit j.2 k (inPart Φ j.1)

/-- The noise of `errPlaces`: see `isNearLS_distilled`. -/
theorem isNearLS_errPlaces {τ X P : Type} {Rm J : τ → Type} [Fintype τ] [DecidableEq τ]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [∀ t, Fintype (Rm t)]
    [∀ t, DecidableEq (Rm t)] [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)]
    (T : ∀ t, Consumer (Rm t) (J t)) (F : τ → Fac) (k : ℕ)
    {μ : Finset (X ⊕ Σ t, (((T t).distilled (F t)).tower k).C.L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic μ fun _ => p) (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2)
    (d : X → P) {c : ℕ} (hd : ∀ r, #{x | d x = r} ≤ c) {f : (Σ t, J t) → P}
    {a : ℕ} (hf : ∀ r, #{j | f j = r} ≤ a) :
    IsNearLS (fiberWeight (errPlaces T F k d f) μ) (fun _ => (c + a * 1644) * p)
      (∑ t, (T t).failWeight (F t) k p) :=
  isNearLS_distilled T F k hw hp0 hp d hd hf _ fun _ hΦ _ hr =>
    (by simpa only [errPlaces, mem_filter, mem_univ, true_and] using hr :
      (∃ t, ∃ S ∈ malSet (T t).A (T t).M (F t), S ⊆ _) ∨ _).resolve_left
        fun ⟨t, S, hS, hs⟩ => hΦ t S hS hs

end Consumer

end DistillTower
