/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Circuit
import FTQCLean.FT.ConstantOverhead.Protocol.TeleportNoise

/-!
# The noise of ancillas from repeat-until-success factories

`FTQCLean.FT.Gadget.AncillaFactory` models a factory attempt by three outcomes: rejected, accepted
and good, accepted and bad (`AncillaFactory.IsFactory`). The theorems on gates by teleportation
(`ConstantOverheadTeleport.teleported_computation_threshold`) assume instead that the errors of a
delivered ancilla have a law which is local stochastic up to total weight `δ`
(`ConstantOverheadTeleport.IsNearLS`). This file connects the two.

* `isNearLS_bind`: a mixture of laws that are local stochastic, except on an event of
  probability at most `δ`, is `IsNearLS` with the same rates and `δ`.
* `isNearLS_factory`: the ancilla delivered by `r` independent attempts, each accepted with
  probability at least `a` and bad with probability at most `ε` when accepted, is `IsNearLS`
  with `δ = (1 - a) ^ r + ε`.

The errors of the good ancillas are assumed to be local stochastic for every history of the
attempts. That a concrete factory circuit delivers such ancillas is not proved here.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 6 (ancilla factories).
-/

open Finset AncillaFactory ConstantOverheadCircuit

namespace ConstantOverheadTeleport

variable {Ω L : Type*} [Fintype Ω] [Fintype L] [DecidableEq L]

/-- A mixture `∑ ω, μ ω * out ω` of error laws is local stochastic up to weight `δ` if `out ω` is
local stochastic with rates `p` for every `ω` outside an event `Bad` of probability at most `δ`.
On `Bad` the law `out ω` is arbitrary. -/
theorem isNearLS_bind {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1)
    (Bad : Ω → Prop) [DecidablePred Bad] {out : Ω → Finset L → ℝ}
    (hout0 : ∀ ω Φ, 0 ≤ out ω Φ) (hout1 : ∀ ω, ∑ Φ, out ω Φ = 1) {p : L → ℝ}
    (hp : ∀ l, 0 ≤ p l) (hgood : ∀ ω, ¬ Bad ω → IsLocalStochastic (out ω) p) {δ : ℝ}
    (hδ : ∑ ω with Bad ω, μ ω ≤ δ) :
    IsNearLS (fun Φ => ∑ ω, μ ω * out ω Φ) p δ := by
  have h0 : IsLocalStochastic (fun Φ : Finset L => if Φ = ∅ then (1 : ℝ) else 0) p := by
    refine ⟨fun Φ => by split_ifs <;> norm_num, by simp, fun S => ?_⟩
    rw [sum_ite_eq' (univ.filter fun Φ => S ⊆ Φ) ∅ fun _ => (1 : ℝ)]
    split_ifs with h
    · have hS : S = ∅ := by simpa using h
      simp [hS]
    · exact prod_nonneg fun l _ => hp l
  have hg : ∀ ω, IsLocalStochastic
      (if Bad ω then fun Φ : Finset L => if Φ = ∅ then (1 : ℝ) else 0 else out ω) p := by
    intro ω
    split_ifs with h
    · exact h0
    · exact hgood ω h
  refine ⟨fun Φ => sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) (hout0 ω Φ), ?_,
    fun Φ => ∑ ω, μ ω *
      (if Bad ω then fun Φ : Finset L => if Φ = ∅ then (1 : ℝ) else 0 else out ω) Φ,
    fun Φ => ∑ ω with Bad ω, μ ω * out ω Φ, ⟨?_, ?_, fun S => ?_⟩, ?_, ?_, fun Φ => ?_⟩
  · rw [sum_comm]
    simp_rw [← mul_sum, hout1, mul_one, hμ1]
  · exact fun Φ => sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) ((hg ω).nonneg Φ)
  · rw [sum_comm]
    simp_rw [← mul_sum, (hg _).sum_eq_one, mul_one, hμ1]
  · rw [sum_comm]
    simp_rw [← mul_sum]
    calc _ ≤ ∑ ω, μ ω * ∏ l ∈ S, p l :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((hg ω).sum_superset_le S) (hμ0 ω)
      _ = ∏ l ∈ S, p l := by rw [← sum_mul, hμ1, one_mul]
  · exact fun Φ => sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) (hout0 ω Φ)
  · rw [sum_comm]
    simp_rw [← mul_sum, hout1, mul_one]
    exact hδ
  · beta_reduce
    rw [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    split_ifs with h
    · exact le_add_of_nonneg_left (mul_nonneg (hμ0 ω) (h0.nonneg Φ))
    · simp

/-- **Ancillas from a repeat-until-success factory satisfy the noise assumption of the gates by
teleportation.** The factory makes `r` independent attempts, each accepted with probability at
least `a` and delivering a bad ancilla with probability at most `ε` when accepted (`IsFactory`).
If the errors `out ω` of the delivered ancilla are local stochastic with rates `p` for every
history `ω` in which a good ancilla is delivered, and arbitrary otherwise, their law is local
stochastic up to weight `(1 - a) ^ r + ε`. -/
theorem isNearLS_factory {r : ℕ} {q : Fin r → Outcome → ℝ} {a ε : ℝ}
    (hq : ∀ i, IsFactory (q i) a ε) (hε : 0 ≤ ε) {out : (Fin r → Outcome) → Finset L → ℝ}
    (hout0 : ∀ ω Φ, 0 ≤ out ω Φ) (hout1 : ∀ ω, ∑ Φ, out ω Φ = 1) {p : L → ℝ}
    (hp : ∀ l, 0 ≤ p l) (hgood : ∀ ω, ¬ ServesBadly ω → IsLocalStochastic (out ω) p) :
    IsNearLS (fun Φ => ∑ ω, runWeight q ω * out ω Φ) p ((1 - a) ^ r + ε) := by
  have h0 := runWeight_nonneg (p := q) fun i => (hq i).nonneg
  refine isNearLS_bind h0 (sum_runWeight fun i => (hq i).sum_eq_one) ServesBadly hout0 hout1 hp
    hgood ?_
  calc ∑ ω with ServesBadly ω, runWeight q ω
      ≤ ∑ ω with ¬ Succeeds ω, runWeight q ω + ∑ ω with DeliversBad ω, runWeight q ω := by
        rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun ω _ => ?_
        have := h0 ω
        by_cases h1 : Succeeds ω <;> by_cases h2 : DeliversBad ω <;>
          simp [ServesBadly, h1, h2, this]
    _ ≤ (1 - a) ^ r + ε := add_le_add (prob_not_succeeds_le hq) (prob_deliversBad_le' hq hε)

end ConstantOverheadTeleport
