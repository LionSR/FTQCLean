/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.AncillaFactoryNoise

/-!
# Teleported logical gates with ancillas from repeat-until-success factories

`ConstantOverheadTeleport.teleported_computation_threshold` bounds the failure of `N` logical
gates teleported on a CSS LDPC block, for ancillas whose errors are local stochastic up to weight
`δ`. Here the ancillas come from repeat-until-success factories, and `δ` is computed from their
number of attempts.

* `teleported_computation_factory`: with `r` attempts of acceptance at least `a` and output error
  at most `ε_f`, the theorem holds with `δ = (1 - a) ^ r + ε_f`.
* `teleported_family_factory`: for a family of CSS LDPC codes of super-logarithmic distance and
  polynomially many gates, `r ≥ log (8 (N + 1) / η) / a` attempts and output error at most
  `η / (8 (N + 1))` make the failure at most `η` on all sufficiently large blocks.

The computation is on one code block. The memory of the other blocks and the circuit of the
factory are not treated here.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 6–7.
-/

open Finset Matrix AncillaFactory ConstantOverheadCircuit ConstantOverhead

namespace ConstantOverheadTeleport

section OneBlock

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Teleported logical gates with factory ancillas** (Gottesman `1310.2984v3`, Sections 6–7).
This is `teleported_computation_threshold` with each ancilla delivered by a repeat-until-success
factory of `r` attempts (`IsFactory`): accepted with probability at least `a`, and bad with
probability at most `ε_f` when accepted. The errors `out ω` of the ancilla are local stochastic
of rate `ε` for every history `ω` that delivers a good ancilla, and arbitrary otherwise. The bad
event of `N` gates has probability at most `N (Peierls_p + Peierls_b + 2 ((1 - a) ^ r + ε_f))`,
and outside of it the computation is exact. -/
theorem teleported_computation_factory (C : CSSCode ι) {Cp Cb : Type*} [Fintype Cp]
    [Fintype Cb] {Hp : Matrix Cp ι F2} {Hb : Matrix Cb ι F2} (hHp : ∀ j, Hp j ∈ C.C_X)
    (hHb : ∀ j, Hb j ∈ C.C_Z) {decP : Decoder (C.zDistProblem Hp)}
    {decB : Decoder (C.xDistProblem Hb)} (hdecP : decP.IsClusterHalving)
    (hdecB : decB.IsClusterHalving) {Δp Δb d : ℕ}
    (hΔp : ∀ v, ((C.zDistProblem Hp).adjGraph.neighborFinset v).card ≤ Δp)
    (hΔb : ∀ v, ((C.xDistProblem Hb).adjGraph.neighborFinset v).card ≤ Δb) (hΔp1 : 1 ≤ Δp)
    (hΔb1 : 1 ≤ Δb) (hd1 : 1 ≤ d) (hdp : (C.zDistProblem Hp).DistGE d)
    (hdb : (C.xDistProblem Hb).DistGE d) {wM wF wK : Finset ι → ℝ} {pM pF pK ε : ℝ}
    (hM : IsLocalStochastic wM (fun _ => pM)) (hF : IsLocalStochastic wF (fun _ => pF))
    (hK : IsLocalStochastic wK (fun _ => pK)) (hε : 0 ≤ ε) (hpK : 0 ≤ pK)
    {r : ℕ} {q : Fin r → Outcome → ℝ} {a ε_f : ℝ} (hq : ∀ i, IsFactory (q i) a ε_f)
    (hε_f : 0 ≤ ε_f) {out : (Fin r → Outcome) → Finset (Fin 2 × ι) → ℝ}
    (hout0 : ∀ ω Φ, 0 ≤ out ω Φ) (hout1 : ∀ ω, ∑ Φ, out ω Φ = 1)
    (hgood : ∀ ω, ¬ ServesBadly ω → IsLocalStochastic (out ω) (fun _ => ε))
    (hrp : peierlsRatio Δp (pM + pF + pK + 2 * ε) < 1)
    (hrb : peierlsRatio Δb (pM + pF + pK + 2 * ε) < 1) (N : ℕ) :
    ∑ ω : Fin N → StepNoise ι with BadRun (C.zDistProblem Hp) (C.xDistProblem Hb) d ω,
        DiscreteEntropy.iid (stepWeight wM (fun Φ => ∑ ω, runWeight q ω * out ω Φ) wF wK) ω ≤
      N * (peierlsBlockFail (Fintype.card ι) Δp d (pM + pF + pK + 2 * ε) +
        peierlsBlockFail (Fintype.card ι) Δb d (pM + pF + pK + 2 * ε) +
          2 * ((1 - a) ^ r + ε_f)) ∧
    ∀ ω : Fin N → StepNoise ι, ¬ BadRun (C.zDistProblem Hp) (C.xDistProblem Hb) d ω →
      ∀ steps : ℕ → Step ι, (∀ t : Fin N, Supported (ω t) (steps t)) →
        (∀ t, (steps t).c = 0) →
        (∀ t, (steps t).est = readoutEst C decP decB (steps t).mx (steps t).mz) →
        (∀ t, ∀ χ ∈ C.toStabCode.codeSpace, (steps t).U *ᵥ χ ∈ C.toStabCode.codeSpace) →
        (∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf) →
        ∀ χ₀ ∈ C.toStabCode.codeSpace, ∃ z : ℂ,
          run C.toStabCode steps χ₀ N =
            z • (Pauli.toMatrix (GenPauli.ofSymp (frameIn steps N)) *ᵥ ideal steps χ₀ N) :=
  teleported_computation_threshold C hHp hHb hdecP hdecB hΔp hΔb hΔp1 hΔb1 hd1 hdp hdb hM
    (isNearLS_factory hq hε_f hout0 hout1 (fun _ => hε) hgood) hF hK hε hpK hrp hrb N

end OneBlock

/-! ## Families of codes -/

/-- Logarithmically many attempts make all `N` ancillas good: if `log (8 (N + 1) / η) ≤ a r` and
`ε_f ≤ η / (8 (N + 1))`, then `N * (2 ((1 - a) ^ r + ε_f)) ≤ η / 2`. -/
theorem attempts_budget {N r : ℕ} {a ε_f η : ℝ} (ha1 : a ≤ 1) (hη : 0 < η)
    (hr : Real.log (8 * (N + 1) / η) ≤ a * r) (hε_f : ε_f ≤ η / (8 * (N + 1))) :
    (N : ℝ) * (2 * ((1 - a) ^ r + ε_f)) ≤ η / 2 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : (1 - a) ^ r ≤ η / (8 * (N + 1)) := by
    calc (1 - a) ^ r ≤ Real.exp (-a) ^ r :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-a)]) r
      _ = Real.exp (-(a * r)) := by rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-Real.log (8 * (N + 1) / η)) := Real.exp_le_exp.2 (neg_le_neg hr)
      _ = η / (8 * (N + 1)) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc (N : ℝ) * (2 * ((1 - a) ^ r + ε_f))
      ≤ N * (2 * (η / (8 * (N + 1)) + η / (8 * (N + 1)))) := by gcongr
    _ = η / 2 * (N / (N + 1)) := by field_simp; ring
    _ ≤ η / 2 := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).2 (by linarith))

/-- **Polynomially many teleported gates on large blocks, with factory ancillas** (Gottesman
`1310.2984v3`, Sections 6–7). Let `C m` be CSS codes on at most `n m` qubits, with checks `Hp m`,
`Hb m` whose decoding problems have degree at most `Δ` and distance at least `d m`, where
`d m / log (n m + 2) → ∞`. Let the noise rate `pM + pF + pK + 2 ε` be below the Peierls threshold
of `Δ`. For every `η > 0` and every polynomial `A n ^ β`, on all sufficiently large blocks the
bad event of `N ≤ A (n m) ^ β` teleported gates has probability at most `η`, if each ancilla has
a factory with `r ≥ log (8 (N + 1) / η) / a` attempts and output error at most
`η / (8 (N + 1))`. Outside the bad event the computation is exact
(`teleported_computation_factory`). -/
theorem teleported_family_factory {Q Cp Cb : ℕ → Type*} [∀ m, Fintype (Q m)]
    [∀ m, DecidableEq (Q m)] [∀ m, Fintype (Cp m)] [∀ m, Fintype (Cb m)]
    (C : ∀ m, CSSCode (Q m)) (Hp : ∀ m, Matrix (Cp m) (Q m) F2)
    (Hb : ∀ m, Matrix (Cb m) (Q m) F2) {n d : ℕ → ℕ} {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hΔp : ∀ m v, (((C m).zDistProblem (Hp m)).adjGraph.neighborFinset v).card ≤ Δ)
    (hΔb : ∀ m v, (((C m).xDistProblem (Hb m)).adjGraph.neighborFinset v).card ≤ Δ)
    (hn : ∀ m, 0 < n m) (hcard : ∀ m, Fintype.card (Q m) ≤ n m) (hd1 : ∀ m, 1 ≤ d m)
    (hd : Filter.Tendsto (fun m : ℕ => (d m : ℝ) / Real.log ((n m : ℝ) + 2))
      Filter.atTop Filter.atTop)
    {pM pF pK ε : ℝ} (hpM : 0 ≤ pM) (hpF : 0 ≤ pF) (hpK : 0 ≤ pK) (hε : 0 ≤ ε)
    (hthr : pM + pF + pK + 2 * ε < peierlsThreshold Δ) {A β η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : ℕ, (N : ℝ) ≤ A * (n m : ℝ) ^ β →
      ∀ {wM wF wK : Finset (Q m) → ℝ}, IsLocalStochastic wM (fun _ => pM) →
        IsLocalStochastic wF (fun _ => pF) → IsLocalStochastic wK (fun _ => pK) →
      ∀ {r : ℕ} {q : Fin r → Outcome → ℝ} {a ε_f : ℝ}, a ≤ 1 →
        (∀ i, IsFactory (q i) a ε_f) → 0 ≤ ε_f → ε_f ≤ η / (8 * (N + 1)) →
        Real.log (8 * (N + 1) / η) ≤ a * r →
      ∀ {out : (Fin r → Outcome) → Finset (Fin 2 × Q m) → ℝ},
        (∀ ω Φ, 0 ≤ out ω Φ) → (∀ ω, ∑ Φ, out ω Φ = 1) →
        (∀ ω, ¬ ServesBadly ω → IsLocalStochastic (out ω) (fun _ => ε)) →
        ∑ ω : Fin N → StepNoise (Q m) with
            BadRun ((C m).zDistProblem (Hp m)) ((C m).xDistProblem (Hb m)) (d m) ω,
          DiscreteEntropy.iid (stepWeight wM (fun Φ => ∑ ω,
              runWeight q ω * out ω Φ) wF wK) ω ≤ η := by
  set p := pM + pF + pK + 2 * ε with hpdef
  have hp0 : 0 ≤ p := by positivity
  set ρ := peierlsRatio Δ p with hρ
  have hρ0 : 0 ≤ ρ := peierlsRatio_nonneg _ _
  have hρ1 : ρ < 1 := (peierlsRatio_lt_one_iff hΔ hp0).2 hthr
  have hρ' : 0 < 1 - ρ := by linarith
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  set K := 1 / (Real.exp 1 * Δ) / (1 - ρ) with hK
  have hK0 : 0 ≤ K := by positivity
  have htend := tendsto_rpow_mul_pow_zero_of_superlog hn hd (C := 2 * A * K) (β := β + 1)
    (by positivity) hρ0 hρ1
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 htend).2 (η / 2) (by positivity))
  refine ⟨m₀, fun m hm N hN wM wF wK hM hF hK' r q a ε_f ha1 hq hε_f hε_f' hr out hout0 hout1
    hgood => ?_⟩
  have hn0 : (0 : ℝ) < n m := by exact_mod_cast hn m
  have hfail : peierlsBlockFail (Fintype.card (Q m)) Δ (d m) p ≤ K * n m * ρ ^ d m := by
    have hc : (Fintype.card (Q m) : ℝ) ≤ n m := by exact_mod_cast hcard m
    calc peierlsBlockFail (Fintype.card (Q m)) Δ (d m) p
        = K * Fintype.card (Q m) * ρ ^ d m := by
          simp only [peierlsBlockFail, hK, hρ]; field_simp
      _ ≤ K * n m * ρ ^ d m := by gcongr
  have hbad := prob_badRun_le _ _ (hΔp m) (hΔb m) hΔ hΔ (hd1 m) hM
    (isNearLS_factory hq hε_f hout0 hout1 (fun _ => hε) hgood) hF hK' hε hpK hρ1 hρ1 N
  refine hbad.trans ?_
  have hanc := attempts_budget (N := N) ha1 hη hr hε_f'
  have hmem : (N : ℝ) * (2 * (K * n m * ρ ^ d m)) ≤ η / 2 := by
    calc (N : ℝ) * (2 * (K * n m * ρ ^ d m))
        ≤ (A * (n m : ℝ) ^ β) * (2 * (K * n m * ρ ^ d m)) := by gcongr
      _ = 2 * A * K * (n m : ℝ) ^ (β + 1) * ρ ^ d m := by
          rw [Real.rpow_add hn0, Real.rpow_one]; ring
      _ ≤ η / 2 := (hm₀ m hm).le
  calc _ ≤ (N : ℝ) * (K * n m * ρ ^ d m + K * n m * ρ ^ d m + 2 * ((1 - a) ^ r + ε_f)) := by
        gcongr
    _ = N * (2 * (K * n m * ρ ^ d m)) + N * (2 * ((1 - a) ^ r + ε_f)) := by ring
    _ ≤ η := by linarith

end ConstantOverheadTeleport
