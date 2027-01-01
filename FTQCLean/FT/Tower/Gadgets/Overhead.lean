/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.GadgetThreshold
import FTQCLean.FT.Gadget.GenericThreshold
import FTQCLean.FT.Threshold.LevelOverhead

/-!
# Threshold and overhead of concatenated gadgets for a code correcting `t` errors

For gadgets fault tolerant for `t` errors (`Gadgets.IsFT t`) of a code of distance at least
`2 t + 1`, the tower `k ↦ pauliModel (G.compile^[k] C₀)` reduces the rate `q` to
`c q ^ (t + 1)` at every level, `c = exRecBound.choose (t + 1)`
(`Gadgets.levelReduces_compile_iterate`). With the threshold `p_th = c ^ (-1 / t)`
(`thresholdRate`, Gottesman eq. (14.50)) this gives, below the threshold:

* the accuracy of the level `l` in the doubly exponential form
  `|C₀| p_th (p / p_th) ^ ((t + 1) ^ l)` (Gottesman, Theorem 14.7 and eq. (14.57));
* a level reaching any accuracy `ε > 0` whose number of locations is at most
  `B x ^ (log_{t+1} B)` times that of `C₀`, where `B = rectBound` is the size of the largest
  rectangle and `x = max 1 (log (|C₀| p_th / ε) / log (p_th / p))`: the overhead is polylogarithmic
  in `|C₀| / ε` with exponent `log B / log (t + 1)`.

This is the form of Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9, Theorem 4 (threshold
`ε₀ = A^{-1/t}` with `A = C(|exRec|, t + 1)`, and overhead exponent `log ℓ / log (t + 1)`), for
the Pauli-frame tower of `FTQCLean.FT.Tower.BitCircuit.Threshold`.

**Scope restriction:** the scope of `FTQCLean.FT.Tower.BitCircuit.Threshold`: non-adaptive Clifford
circuits with Pauli-basis preparations and measurements, adversarial local stochastic Pauli noise in
the frame semantics. The overhead is counted in locations, and AGP's depth overhead
(`log d / log (t + 1)`) is not stated.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4,
Definition 10.6, Section 14.3.2 (p. 272), Section 14.6 (eq. (14.50)), Theorem 14.7;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9 (Theorem 4).

## Main statements

* `FTQCLean.Tower.Gadgets.card_iterate_compile_le`: the level `l` circuit has at most
  `rectBound ^ l` times the locations of `C₀`.
* `FTQCLean.Tower.Gadgets.totalVariationDistance_out_ideal_le_thresholdRate_pow`: the accuracy
  of the level `l` below the threshold.
* `FTQCLean.Tower.Gadgets.exists_level_totalVariationDistance_le_and_card_le`: accuracy `ε` with
  polylogarithmic overhead (AGP Theorem 4).
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Gadgets

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]
  {G : Gadgets} {V : Submodule F2 (Symp G.B F2)}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
  {Rec : Set (G.ec.Loc → F2)}

omit [Fintype Out] [DecidableEq Out] in
/-- **The size of the level `l` circuit**: at most `rectBound ^ l` times the number of locations
of `C₀` (Gottesman, Section 14.3.2, p. 272). -/
theorem card_iterate_compile_le (G : Gadgets) (C₀ : Circ Out) (l : ℕ) :
    Fintype.card (G.compile^[l] C₀).Loc ≤ G.rectBound ^ l * Fintype.card C₀.Loc :=
  card_loc_le_pow_mul (Loc := fun k => (G.compile^[k] C₀).Loc) (fun k => by
    have h := G.card_compile_loc_le (G.compile^[k] C₀)
    rwa [← Function.iterate_succ_apply' G.compile k C₀] at h) l

/-- **The accuracy of the level `l` below the threshold** (Gottesman, Theorem 14.7 and
eq. (14.57); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9). Under the hypotheses of
`Gadgets.toleratesRate_iterate` with `t ≥ 1` and `p ≤ p_th = c ^ (-1 / t)`,
`c = exRecBound.choose (t + 1)`, any adversarial noise of rates at most `p` on the level `l`
circuit gives an output distribution within `|C₀| p_th (p / p_th) ^ ((t + 1) ^ l)` of the ideal
output distribution of `C₀`. -/
theorem totalVariationDistance_out_ideal_le_thresholdRate_pow {t : ℕ} (hG : G.IsWellFormed)
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (H : G.IsLogical)
    (hS : H.SupportedIn R Rec) (ht : t ≠ 0) (hAt : t + 1 ≤ G.exRecBound) (C₀ : Circ Out)
    (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ thresholdRate (G.exRecBound.choose (t + 1)) t) (l : ℕ)
    (ν : AdvNoise (pauliModel (G.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.Loc * (thresholdRate (G.exRecBound.choose (t + 1)) t *
        (p / thresholdRate (G.exRecBound.choose (t + 1)) t) ^ ((t + 1) ^ l)) := by
  have hc : (0 : ℝ) < G.exRecBound.choose (t + 1) := by exact_mod_cast Nat.choose_pos hAt
  exact statDist_le_thresholdRate_pow (Loc := fun k => (G.compile^[k] C₀).Loc)
    (fun k => pauliModel (G.compile^[k] C₀)) hc ht hp0 hp
    (fun k q hq _ => levelReduces_compile_iterate hG hFT hd hlog hT H hS C₀ hC₀ k hq) l ν hν

/-- **Accuracy `ε` with polylogarithmic overhead** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §9, Theorem 4; Gottesman, Theorem 10.4 and Section 14.3.2). Under the
hypotheses of `Gadgets.toleratesRate_iterate` with `t ≥ 1`, let `0 < p < p_th = c ^ (-1 / t)`,
`c = exRecBound.choose (t + 1)`, and let every rectangle have at most `B = rectBound ≥ 1`
locations. Then for every `ε > 0` some level `l` of the tower of the well-formed circuit `C₀` is
within `ε` of the ideal output distribution of `C₀` under every adversarial local stochastic
Pauli noise of rates at most `p`, and has at most `B x ^ (log_{t+1} B)` times the `|C₀|`
locations of `C₀`, where `x = max 1 (log (|C₀| p_th / ε) / log (p_th / p))`.

**Local fix (Trivedi, Part 3, §1.3, overhead):** as for `exists_level_statDist_le_and_card_le_rpow`,
the overhead is the power `log_{t+1} B` of the ratio of logarithms, with the maximum with `1`
covering `ε ≥ |C₀| p_th`; documented in `docs/paper-gaps/trivedi_concatenation_levels.tex`. -/
theorem exists_level_totalVariationDistance_le_and_card_le {t : ℕ} (hG : G.IsWellFormed)
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (H : G.IsLogical)
    (hS : H.SupportedIn R Rec) (ht : 1 ≤ t) (hAt : t + 1 ≤ G.exRecBound)
    (hB : 1 ≤ G.rectBound) (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 < p)
    (hpp : p < thresholdRate (G.exRecBound.choose (t + 1)) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (pauliModel (G.compile^[l] C₀)) I, (∀ L, ν.rate L ≤ p) →
        statDist ν.out (pauliModel C₀).ideal ≤ ε) ∧
      (Fintype.card (G.compile^[l] C₀).Loc : ℝ) ≤ G.rectBound *
        max 1 (Real.log (Fintype.card C₀.Loc * thresholdRate (G.exRecBound.choose (t + 1)) t / ε) /
          Real.log (thresholdRate (G.exRecBound.choose (t + 1)) t / p)) ^
            Real.logb (t + 1) G.rectBound * Fintype.card C₀.Loc := by
  have hc : (0 : ℝ) < G.exRecBound.choose (t + 1) := by exact_mod_cast Nat.choose_pos hAt
  exact exists_level_statDist_le_and_card_le_rpow (Loc := fun k => (G.compile^[k] C₀).Loc)
    (fun k => pauliModel (G.compile^[k] C₀)) hc ht hp hpp
    (fun k q hq _ => levelReduces_compile_iterate hG hFT hd hlog hT H hS C₀ hC₀ k hq) hB
    (fun k => by
      have h := G.card_compile_loc_le (G.compile^[k] C₀)
      rwa [← Function.iterate_succ_apply' G.compile k C₀] at h) hε

end FTQCLean.Tower.Gadgets
