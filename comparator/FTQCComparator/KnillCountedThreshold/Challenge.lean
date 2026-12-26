/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillUniversal
import FTQCLean.FT.KnillCountedRecursionDefs
import FTQCLean.FT.KnillCountedThresholdDefs

/-!
# Challenge: the counted threshold of Knill's `C4/C6` scheme

Knill, *Quantum computing with realistically noisy devices*, quant-ph/0410199, Discussion: "Can
the high thresholds evidenced by our simulations be mathematically proven?" The library proved a
threshold `q ≤ 10 ^ (-42)` per location for the scheme
(`KnillConcat.Top.knill_scheme_threshold_e2`). The first statement below gives, for the same
scheme, the same layout and the same failure events, the threshold `q ≤ 10 ^ (-13)`; the second
says that the argument behind it cannot certify a threshold above `1 / 7776 ≈ 1.29 · 10 ^ (-4)`.

The model (in `FTQCLean.FT.KnillTopComputation` and `FTQCLean.FT.KnillUniversal`; these modules
also hold proofs, which the statements do not use): Knill's scheme with three-step encoders
(`σ.e = 2`) on level-`n` blocks, `n = 2 K + 1`. A schedule `P : Top.Sch T k` of `T` steps on `k`
slots, each step teleported through Bell pairs from the nested verified Bell-pair factories of
all levels; `C : Top.Ada n T k` the adaptive logical Cliffords chosen from the history of decoded
readouts, `rep` the encoding of logical Paulis, `ρ₀`, `π₀` the logical Paulis of the steps (in the
normalizer `KnillConcat.N n`). The locations of the whole layout are `Top.TL σ n T k`. The noise
`w` is local stochastic with rates `p ≤ q` (`IsLocalStochastic w p`: every set of locations is
faulty with probability at most the product of its rates); for a fault set `Ψ`, `real Ψ` gives
the physical errors (supported on `Ψ`) and the adversarial logical errors of failed records and
encoders. `Top.Success P ε adv` says that every physical record decodes correctly;
`Top.run P (Top.εP ε) (Top.dl ε adv) rep ρ₀ π₀ C t` is the state of the blocks and the history of
decoded readouts after `t` steps, `Top.ideal P ρ₀ t` the ideal history, `Top.prevN` the errors of
the last Bell pair of every block.

The numbers (`FTQCLean.FT.KnillCountedThresholdDefs`): `Top.θK c d r = (1 + 3 A) (3 A ^ 2 + d)
(4 r + d r ^ 2)`, `Top.DK c d = (1 + 3 A) (3 A ^ 2 + d)`, `A = 1 + c`. The recursion
(`FTQCLean.FT.KnillCountedRecursionDefs`): `KnillConcat.kbS c d r m` the not-correct and wrong
rates of a level-`m` gadget with at most `c` local gadgets and `d` Bell pairs per node and qubit
rate `r`, built on the rate `KnillConcat.topE` of a top decoding
(`FTQCLean.FT.KnillFlaggedDecoding`).

The proofs are in `FTQCLean.FT.KnillCountedThreshold` and `FTQCLean.FT.KnillCountedRecursion`;
`Solution.lean` points to them.
-/

open Finset KnillHTower PauliFrame

namespace FTQCComparator

open KnillConcat KnillConcat.Nested

open scoped Classical in
/-- **The threshold theorem of Knill's scheme with the counted threshold `q ≤ 10 ^ (-13)`.**
With three-step encoders (`σ.e = 2`), under local stochastic noise of rate at most
`0 ≤ q ≤ 10 ^ (-13)` per location, a run of `T` steps on `k` slots of level-`(2 K + 1)` blocks
fails (some physical record does not decode correctly) with probability at most
`2 T k θ ^ (2 ^ K) / D`, `θ = Top.θK 430 115520 (2347 q) ≤ 1`, `D = Top.DK 430 115520`; on the
complementary event, after every step the state of the blocks and the history of readouts are the
ideal ones (up to the errors of the last Bell pairs), and every adaptive logical Clifford is the
ideal one. -/
theorem knill_counted_threshold {σ : Sched} {n T k : ℕ}
    {real : Finset (Top.TL σ n T k) → (Top.TL σ n T k → V) × (Top.FI T k → Adv σ n)}
    {w : Finset (Top.TL σ n T k) → ℝ} {p : Top.TL σ n T k → ℝ} {q : ℝ}
    (K : ℕ) (hn : n = 2 * K + 1) (he : σ.e = 2)
    (P : Top.Sch T k) (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) (C : Top.Ada n T k)
    {ρ₀ π₀ : Fin T → Fin k → Symp (Pos n) F2} (hρ : ∀ t b, ρ₀ t b ∈ KnillConcat.N n)
    (hπ : ∀ t b, π₀ t b ∈ KnillConcat.N n) (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 10 ^ 13) (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Top.Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
        2 * T * k * (Top.θK 430 115520 (2347 * q) ^ (2 ^ K) / Top.DK 430 115520) ∧
      ∀ Ψ, Top.Success P (real Ψ).1 (real Ψ).2 →
        (∀ t ≤ T, Top.run P (Top.εP (real Ψ).1) (Top.dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t =
          (Top.prevN (Top.dl (real Ψ).1 (real Ψ).2) t, Top.ideal P ρ₀ t)) ∧
        ∀ (t : Fin T) (b : Fin k),
          C t b (Top.run P (Top.εP (real Ψ).1) (Top.dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t).2 =
            C t b (Top.ideal P ρ₀ t) := by
  sorry

/-- **A ceiling of the argument.** For any counts with at least `c ≥ 5` local gadgets per node,
any `d ≥ 0` and a qubit rate `r = ρ q` with `ρ ≥ 1`, the rates `KnillConcat.kbS c d r` of the
recursion behind the threshold above are unbounded for every `q > 1 / 7776`: no layout counted
in this form certifies a threshold above `1.29 · 10 ^ (-4)`. -/
theorem knill_counted_ceiling {c d ρ q : ℝ} (hc : 5 ≤ c) (hd : 0 ≤ d) (hρ : 1 ≤ ρ)
    (hq : 1 / 7776 < q) (M : ℝ) : ∃ j : ℕ, M < (kbS c d (ρ * q) (2 * j + 2)).2 := by
  sorry

end FTQCComparator
