/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryTolerant
import FTQCLean.FT.NearestNeighbor.LineMagic.MagicChannel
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

/-- For every `n` and `δ > 0` some `c₀ > 0` has `(1 + c₀) ^ n ≤ 1 + δ`: the power is continuous
at `0`. -/
theorem exists_pos_one_add_pow_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ (1 + c₀) ^ n ≤ 1 + δ := by
  have h := (show Continuous fun c : ℝ => (1 + c) ^ n by fun_prop).tendsto 0
  simp only [add_zero, one_pow] at h
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp ((tendsto_order.mp h).2 (1 + δ) (by linarith))
  refine ⟨ε / 2, by positivity, (hball ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- **Enough rounds make the uncorrected fault paths negligible**: for `ω ≤ 1/5400`, a number
`n` of slots and `δ > 0`, some number of rounds gives `(1 + facRate r ω) ^ n ≤ 1 + δ`. -/
theorem exists_rounds_le {ω : ℝ} (h0 : 0 ≤ ω) (hω : ω ≤ 1 / 5400) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, (1 + facRate r ω) ^ n ≤ 1 + δ := by
  obtain ⟨c₀, hc₀, hle⟩ := exists_pos_one_add_pow_le n hδ
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 2700 * c₀)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨r, le_trans (pow_le_pow_left₀ (by linarith [facRate_nonneg r h0]) ?_ n) hle⟩
  have h2 : ((1 : ℝ) / 2) ^ 2 ^ r ≤ (1 / 2) ^ r :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) r.lt_two_pow_self.le
  linarith [facRate_le r h0 hω]

/-- **The factories are tolerant up to any amplitude**: for `ω ≤ 1/5400` and `η > 0` there is
a number of rounds such that, on every line, the circuit is tolerant up to `η` for all small
enough amplitudes `c` of the locations other than the first waits. -/
theorem exists_isTolerant_lineU (g : Fin k → CTGate ι) {ω : ℝ} (h0 : 0 ≤ ω)
    (hω : ω ≤ 1 / 5400) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N), ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 ≤ c → c ≤ c₀ →
      (lineU g r e).IsTolerant.{u}
        (regRate ((MagicU.waits ((facU g r).loc e)).R.image
          (MagicU.waits ((facU g r).loc e)).wl) c ω) η := by
  obtain ⟨r, hr⟩ := exists_rounds_le h0 hω (Fintype.card (wordF g).S) (half_pos hη)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, hle⟩ := exists_pos_one_add_pow_le (Fintype.card ((facU g r).loc e).C.L)
    (by positivity : 0 < η / (2 + η))
  refine ⟨c₀, hc₀, fun c hc hcc => (isTolerant_lineU g r e hc h0).mono ?_⟩
  have h1 := (pow_le_pow_left₀ (by linarith) (by linarith : 1 + c ≤ 1 + c₀) _).trans hle
  have h2 : 0 ≤ (1 + facRate r ω) ^ Fintype.card (wordF g).S := by
    have := facRate_nonneg r h0
    positivity
  calc _ ≤ (1 + η / 2) * (1 + η / (2 + η)) - 1 := by gcongr
    _ = η := by field_simp; ring

/-- An amplitude `q ≤ 1 / (5400 K)` gives the rate `K q ≤ 1/5400` on the raw inputs. -/
theorem mul_le_one_div_of_le {K q : ℝ} (hK : 0 < K) (hq : q ≤ 1 / (5400 * K)) :
    K * q ≤ 1 / 5400 :=
  calc K * q ≤ K * (1 / (5400 * K)) := by gcongr
    _ = 1 / 5400 := by field_simp

/-- A location error `ε₀ ≤ 1 / (4 (5400 K)²)` in diamond norm gives the Kraus amplitude
`2 √ε₀ ≤ 1 / (5400 K)`. -/
theorem two_mul_sqrt_le_of_le {K ε₀ : ℝ} (hK : 0 < K) (h : ε₀ ≤ 1 / (4 * (5400 * K) ^ 2)) :
    2 * Real.sqrt ε₀ ≤ 1 / (5400 * K) := by
  have hs : Real.sqrt ε₀ ≤ 1 / (2 * (5400 * K)) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc ε₀ ≤ 1 / (4 * (5400 * K) ^ 2) := h
      _ = (1 / (2 * (5400 * K))) ^ 2 := by ring
  calc 2 * Real.sqrt ε₀ ≤ 2 * (1 / (2 * (5400 * K))) := by gcongr
    _ = 1 / (5400 * K) := by field_simp

/-- The outcomes that the ideal circuit on the line never produces are those of amplitude zero
in the word. -/
theorem bornLaw_lineU_eq_zero_iff (g : Fin k → CTGate ι) (r : ℕ) {N : ℕ}
    (e : (facF g r).Q ≃ Fin N) (y : ι → F2) :
    (lineU g r e).bornLaw y = 0 ↔ word g (Pi.single 0 1) y = 0 := by
  rw [bornLaw_lineU, pow_eq_zero_iff two_ne_zero, norm_eq_zero]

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
          ∑ p with word g (Pi.single 0 1)
              ((jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv.readU p) = 0,
            ‖Ns.evolution (vec 0 (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) h₀)
              p‖ ^ 2 ≤ ε * ‖h₀‖ ^ 2 := by
  obtain ⟨K, hK, h⟩ := BS5Inj.exists_level_wrongProbJ.{u}
  have hK0 : 0 < K := by linarith
  refine ⟨min (1 / 10 ^ 60) (1 / (5400 * K)), by positivity, ?_⟩
  intro ι _ _ k g q hq hq₀ ε hε
  obtain ⟨r, hr⟩ := exists_isTolerant_lineU.{u} g (by positivity)
    (mul_le_one_div_of_le hK0 (hq₀.trans (min_le_right _ _))) (Real.sqrt_pos.mpr hε)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, htol⟩ := hr e
  obtain ⟨m₀, hm₀⟩ := h (MagicU.waits ((facU g r).loc e)) e (lineNN_lineU g r e)
    (lineU_rho g r e) hq (hq₀.trans (min_le_left _ _)) hc₀ htol
  refine ⟨m₀, fun m hm H _ _ _ Ns h₀ => ?_⟩
  have h1 := hm₀ m hm Ns h₀
  rw [mul_pow, Real.sq_sqrt hε.le] at h1
  refine le_of_eq_of_le (sum_congr (filter_congr fun p _ => ?_) fun _ _ => rfl) h1
  exact (bornLaw_lineU_eq_zero_iff g r e _).symm

/-- **The same for independent Kraus noise**: the outcomes that the word never produces have
total probability at most `ε`. -/
theorem exists_threshold_word_kraus : ∃ q₀ : ℝ, 0 < q₀ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι) {q : ℝ}, 0 ≤ q →
      q ≤ q₀ → ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
        ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {Kr : Type} [Fintype Kr]
          (Ns : UKNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv Kr q),
          ∑ o with word g (Pi.single 0 1) o = 0,
            Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) o ≤ ε := by
  obtain ⟨K, hK, h⟩ := BS5Inj.exists_level_wrongProb_jk
  have hK0 : 0 < K := by linarith
  refine ⟨min (1 / 10 ^ 60) (1 / (5400 * K)), by positivity, ?_⟩
  intro ι _ _ k g q hq hq₀ ε hε
  obtain ⟨r, hr⟩ := exists_isTolerant_lineU.{0} g (by positivity)
    (mul_le_one_div_of_le hK0 (hq₀.trans (min_le_right _ _))) (Real.sqrt_pos.mpr hε)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, htol⟩ := hr e
  obtain ⟨m₀, hm₀⟩ := h (MagicU.waits ((facU g r).loc e)) e (lineNN_lineU g r e)
    (lineU_rho g r e) hq (hq₀.trans (min_le_left _ _)) hc₀ htol
  refine ⟨m₀, fun m hm Kr _ Ns => ?_⟩
  have h1 := hm₀ m hm Ns
  rw [Real.sq_sqrt hε.le] at h1
  refine le_of_eq_of_le (sum_congr (filter_congr fun o _ => ?_) fun _ _ => rfl) h1
  exact (bornLaw_lineU_eq_zero_iff g r e o).symm

/-- **The same for independent noise close to ideal in diamond norm**: there is `ε₁ > 0` such
that for every location error `ε₀ ≤ ε₁` in diamond norm the outcomes that the word never
produces have total probability at most `ε`. -/
theorem exists_threshold_word_diamond : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι) {ε₀ : ℝ}, 0 ≤ ε₀ →
      ε₀ ≤ ε₁ → ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
        ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
          ∀ Ns : UDiamNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv ε₀,
          ∑ o with word g (Pi.single 0 1) o = 0,
            Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)) o ≤ ε := by
  obtain ⟨K, hK, h⟩ := BS5Inj.exists_level_wrongProb_jdiam
  have hK0 : 0 < K := by linarith
  refine ⟨min (1 / (4 * 10 ^ 120)) (1 / (4 * (5400 * K) ^ 2)), by positivity, ?_⟩
  intro ι _ _ k g ε₀ hε₀ hε₁ ε hε
  obtain ⟨r, hr⟩ := exists_isTolerant_lineU.{0} g (by positivity)
    (mul_le_one_div_of_le hK0 (two_mul_sqrt_le_of_le hK0 (hε₁.trans (min_le_right _ _))))
    (Real.sqrt_pos.mpr hε)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, htol⟩ := hr e
  obtain ⟨m₀, hm₀⟩ := h (MagicU.waits ((facU g r).loc e)) e (lineNN_lineU g r e)
    (lineU_rho g r e) hε₀ (hε₁.trans (min_le_left _ _)) hc₀ htol
  refine ⟨m₀, fun m hm Ns => ?_⟩
  have h1 := hm₀ m hm Ns
  rw [Real.sq_sqrt hε.le] at h1
  refine le_of_eq_of_le (sum_congr (filter_congr fun o _ => ?_) fun _ _ => rfl) h1
  exact (bornLaw_lineU_eq_zero_iff g r e o).symm

/-- **The same as a statistical distance, for a deterministic outcome**: if the word gives the
outcome `o` with certainty, the outcome distribution of the noisy circuit is within `ε` of the
ideal one in statistical distance. -/
theorem exists_threshold_word_statDist : ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → CTGate ι) {o : ι → F2},
      (∀ o', o' ≠ o → word g (Pi.single 0 1) o' = 0) → ∀ {ε₀ : ℝ}, 0 ≤ ε₀ →
      ε₀ ≤ ε₁ → ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ, ∀ {N : ℕ} (e : (facF g r).Q ≃ Fin N),
        ∃ m₀ : ℕ, ∀ m, m₀ ≤ m →
          ∀ Ns : UDiamNoise (jltower (MagicU.waits ((facU g r).loc e)) e m).X.lv ε₀,
          statDist (Ns.law (jinV (MagicU.waits ((facU g r).loc e)) e m (linePsi g r)))
            (fun o' => ‖word g (Pi.single 0 1) o'‖ ^ 2) ≤ ε := by
  obtain ⟨K, hK, h⟩ := BS5Inj.exists_level_statDist_jdiam_det
  have hK0 : 0 < K := by linarith
  refine ⟨min (1 / (4 * 10 ^ 120)) (1 / (4 * (5400 * K) ^ 2)), by positivity, ?_⟩
  intro ι _ _ k g o hw ε₀ hε₀ hε₁ ε hε
  obtain ⟨r, hr⟩ := exists_isTolerant_lineU.{0} g (by positivity)
    (mul_le_one_div_of_le hK0 (two_mul_sqrt_le_of_le hK0 (hε₁.trans (min_le_right _ _))))
    (Real.sqrt_pos.mpr hε)
  refine ⟨r, fun {N} e => ?_⟩
  obtain ⟨c₀, hc₀, htol⟩ := hr e
  obtain ⟨m₀, hm₀⟩ := h (MagicU.waits ((facU g r).loc e)) e (lineNN_lineU g r e)
    (lineU_rho g r e) hε₀ (hε₁.trans (min_le_left _ _))
    (fun o' ho' => (bornLaw_lineU_eq_zero_iff g r e o').mpr (hw o' ho')) hc₀ htol
  refine ⟨m₀, fun m hm Ns => ?_⟩
  have h1 := hm₀ m hm Ns
  rw [Real.sq_sqrt hε.le] at h1
  exact le_of_eq_of_le (congrArg _ (funext fun o' => (bornLaw_lineU g r e o').symm)) h1

end BS5Fac
