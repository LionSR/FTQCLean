/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.FactoryTolerant
import FTQCSkel.FT.LineCP5.MagicChannel
/-!
# The threshold on a single line with magic states distilled on the line

Gottesman, Section 15.2.2 (the paragraph on magic states on the line) with Section 13.4 and
Theorem 15.5. A Clifford and `T` word is compiled into `CSS` operations on magic states; every
magic state is distilled by `r` rounds of the `7`-to-`1` protocol for `|Y⟩` and of the
`15`-to-`1` protocol for `|A⟩`; the circuit is laid out on a line; the raw magic states are
encoded on the line by unprotected encoders; and the whole is protected by the `[[25, 1, 5]]`
line tower. Below a threshold, for enough rounds and levels, an outcome that the word never
produces is observed with probability at most `ε`. No tolerance hypothesis remains.

## Main statements

* `BS5Fac.exists_rounds_le`: enough rounds make the amplitude of the uncorrected fault paths
  small.
* `BS5Fac.exists_threshold_word_coherent`: the threshold for coherent non-Markovian noise.
* `BS5Fac.exists_threshold_word_kraus`: the same for independent Kraus noise.
* `BS5Fac.exists_threshold_word_diamond`: the same for independent noise close to ideal in
  diamond norm.
* `BS5Fac.exists_threshold_word_statDist`: the same as a statistical distance, for a word with
  a deterministic outcome.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4, Section 15.2.2, Theorem 15.5.
-/

open Finset Matrix QCoh CoherentTower BS5Tower BS5Line CSSLine BS5Inj
open CSSTower (Circuit Op Fault)
open BS5Compile (CTGate word)

set_option synthInstance.maxSize 1024

universe u

namespace BS5Fac

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

-- SKEL unit=g15.lf_thm size=M route=facRate_le; (1 + x) ^ n ≤ exp (n x); (1/2) ^ 2 ^ r → 0
/-- **Enough rounds make the uncorrected fault paths negligible**: for `ω ≤ 1/5400`, a number
`n` of slots and `δ > 0`, some number of rounds gives `(1 + facRate r ω) ^ n ≤ 1 + δ`. -/
theorem exists_rounds_le {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ 1 / 5400) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, (1 + facRate r ω) ^ n ≤ 1 + δ := by
  sorry

-- SKEL unit=g15.lf_thm size=M route=exists_rounds_le, then c₀ with (1 + δ)(1 + c₀) ^ n - 1 ≤ η
/-- **The factories are tolerant up to any amplitude**: for `ω ≤ 1/5400` and `η > 0` there is
a number of rounds such that, on every line, the circuit is tolerant up to `η` for all small
enough amplitudes `c` of the locations other than the first waits. -/
theorem exists_isTolerant_lineU (g : Fin k → CTGate ι) {ω : ℝ} (h0 : 0 ≤ ω)
    (hω : ω ≤ 1 / 5400) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N), ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 ≤ c → c ≤ c₀ →
      (lineU g r e).IsTolerant.{u}
        (regRate ((MagicU.waits ((facU g r).loc e)).R.image
          (MagicU.waits ((facU g r).loc e)).wl) c ω) η := by
  sorry

-- SKEL unit=g15.lf_thm size=M route=exists_level_wrongProbJ, q₀ = min (10⁻⁶⁰) (1/(5400 K)), η² ≤ ε
/-- **The threshold on a single line with magic states distilled on the line, coherent noise**
(Gottesman, Section 15.2.2 with Section 13.4 and Theorem 15.5). There is `q₀ > 0` such that for
every Clifford and `T` word `g`, every amplitude `q ≤ q₀` and every `ε > 0` there is a number
`r` of rounds of distillation such that, on every line, for all large enough levels `m` of the
`[[25, 1, 5]]` line tower with the raw magic states encoded on the line, under coherent
non-Markovian noise of amplitude `q` per location with the bath vector `h₀`, the outcomes that
the word never produces have total weight at most `ε ‖h₀‖²`. -/
theorem exists_threshold_word_coherent : ∃ q₀ : ℝ, 0 < q₀ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι) {q : ℝ}, 0 ≤ q →
      q ≤ q₀ → ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
        ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          [Nontrivial H]
          (Ns : UNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv H q) (h₀ : H),
          ∑ p with word g ket0
              ((jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv.readU p) = 0,
            ‖Ns.evolution (vec 0 (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) h₀)
              p‖ ^ 2 ≤ ε * ‖h₀‖ ^ 2 := by
  sorry

-- SKEL unit=g15.lf_thm size=S route=exists_level_wrongProb_jk, exists_isTolerant_lineU
/-- **The same for independent Kraus noise**: the outcomes that the word never produces have
total probability at most `ε`. -/
theorem exists_threshold_word_kraus : ∃ q₀ : ℝ, 0 < q₀ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι) {q : ℝ}, 0 ≤ q →
      q ≤ q₀ → ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
        ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {Kr : Type} [Fintype Kr]
          (Ns : UKNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv Kr q),
          ∑ o with word g ket0 o = 0,
            Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) o ≤ ε := by
  sorry

-- SKEL unit=g15.lf_thm size=S route=exists_level_wrongProb_jdiam with q = 2 √ε₀, ε₁ = q₀² / 4
/-- **The same for independent noise close to ideal in diamond norm**: there is `ε₁ > 0` such
that for every location error `ε₀ ≤ ε₁` in diamond norm the outcomes that the word never
produces have total probability at most `ε`. -/
theorem exists_threshold_word_diamond : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι) {ε₀ : ℝ}, 0 ≤ ε₀ →
      ε₀ ≤ ε₁ → ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
        ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
          ∀ Ns : UDiamNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv ε₀,
          ∑ o with word g ket0 o = 0,
            Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) o ≤ ε := by
  sorry

-- SKEL unit=g15.lf_thm size=S route=exists_level_statDist_jdiam_det, bornLaw_lineU
/-- **The same as a statistical distance, for a deterministic outcome**: if the word gives the
outcome `o` with certainty, the outcome distribution of the noisy circuit is within `ε` of the
ideal one in statistical distance. -/
theorem exists_threshold_word_statDist : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι) {o : ι → F2},
      (∀ o', o' ≠ o → word g ket0 o' = 0) → ∀ {ε₀ : ℝ}, 0 ≤ ε₀ →
      ε₀ ≤ ε₁ → ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
        ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
          ∀ Ns : UDiamNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv ε₀,
          statDist (Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)))
            (fun o' => ‖word g ket0 o'‖ ^ 2) ≤ ε := by
  sorry

end BS5Fac
