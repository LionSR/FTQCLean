/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Coherent.UnitaryThreshold

/-!
# The threshold for independent coherent noise with its overhead

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 (2026 draft;
Section 15.4.1 of the earlier numbering) with Theorem 15.5 ("the overhead is polylogarithmic"):
the simulations of `FTQCSkel.FT.Coherent.UnitaryThreshold` need only `O(n polylog (n / δ))`
locations. The level comes from the coherent feed-forward tower
(`QFF.exists_level_polylog_statDist_ff`), the number of distillation rounds is doubly
logarithmic, and a circuit over a finite gate set is compiled first (`FProg.exists_word_approx`).

## Main statements

* `QCohU.exists_rounds_le`: doubly logarithmic distillation rounds.
* `QCohU.exists_level_word_polylog`: the level and its size for the composite of a word.
* `QCohU.threshold_word_polylog_encRaw`, `QCohU.threshold_gateSet_polylog_encRaw`: the threshold
  for independent coherent noise with a polylogarithmic overhead, for Clifford + `T` words and
  for circuits over a finite gate set.

## Restrictions

Those of `FTQCSkel.FT.Coherent.UnitaryThreshold` (`encRaw`: raw magic states encoded
noiselessly; pure locations in the amplitude form (15.33); the Steane tower).
-/

open Matrix Finset

namespace QCohU

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QFF MagicTwirl
  GateTeleportation DistillTower QDistill

/-! ### The overhead -/

section Overhead

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]
variable {ι' : Type} [Fintype ι'] [DecidableEq ι']

open CDist MagicRealize HilbertMB.MemTower

/-- **The number of distillation rounds is doubly logarithmic**: below the raw threshold there
are, for every word of `k` gates on `m` qubits and every `δ > 0`, rounds `r` with
`k (105 p) ^ (2 ^ r) < (δ / 4) ^ 2` and `15 ^ r ≤ C log (2 + (k + 2 m) / δ) ^ 4`, `C` depending
on `p` only. -/
theorem exists_rounds_le {p : ℝ} (hp0 : 0 ≤ p) (hp : 105 * p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k m : ℕ) {δ : ℝ}, 0 < δ → ∃ r : ℕ,
      (k : ℝ) * (105 * p) ^ (2 ^ r) < (δ / 4) ^ 2 ∧
        (15 : ℝ) ^ r ≤ C * Real.log (2 + (k + 2 * m) / δ) ^ 4 := by
  set a := 105 * p with ha
  have ha0 : 0 ≤ a := by positivity
  set s := -Real.log a with hs
  have hs0 : 0 ≤ s := neg_nonneg.mpr (Real.log_nonpos ha0 hp.le)
  set c := 2 + 12 / s with hc
  have hc2 : 2 ≤ c := le_add_of_nonneg_right (div_nonneg (by norm_num) hs0)
  refine ⟨15 * c ^ 4, by positivity, fun k m δ hδ => ?_⟩
  set Y : ℝ := 2 + (k + 2 * m) / δ with hY
  have hkY : (k : ℝ) ≤ δ * Y := by
    have h : (k : ℝ) / δ ≤ (k + 2 * m) / δ :=
      div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hδ.le
    rw [div_le_iff₀ hδ] at h
    nlinarith
  have hY2 : 2 ≤ Y := le_add_of_nonneg_right (by positivity)
  set y := Real.log Y with hy
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ y := Real.log_le_log two_pos hY2
  set X := c * y with hX
  have hX1 : 1 ≤ X := by nlinarith
  refine ⟨⌈Real.logb 2 X⌉₊, ?_, ?_⟩
  · set r := ⌈Real.logb 2 X⌉₊
    have hδ2 : 0 < (δ / 4) ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, Nat.cast_zero, zero_mul]
      exact hδ2
    rcases ha0.eq_or_lt with ha' | ha'
    · rw [← ha', zero_pow (by positivity), mul_zero]
      exact hδ2
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hspos : 0 < s := neg_pos.mpr (Real.log_neg ha' hp)
    have h2r : X ≤ (2 : ℝ) ^ r := by
      calc X = (2 : ℝ) ^ Real.logb 2 X := (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
        _ ≤ (2 : ℝ) ^ ((r : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
        _ = (2 : ℝ) ^ r := Real.rpow_natCast _ _
    have hXs : 12 * y ≤ (2 : ℝ) ^ r * s := by
      have e : X * s = 2 * y * s + 12 * y := by
        rw [hX, hc]
        field_simp
      nlinarith [mul_le_mul_of_nonneg_right h2r hspos.le]
    have hpow : a ^ (2 ^ r) ≤ (Y ^ 12)⁻¹ := by
      have e1 : a = Real.exp (-s) := by rw [hs, neg_neg, Real.exp_log ha']
      have e2 : (Y ^ 12)⁻¹ = Real.exp (-(12 * y)) := by
        rw [Real.exp_neg, show (12 : ℝ) * y = ((12 : ℕ) : ℝ) * y by norm_num,
          Real.exp_natCast_mul, hy, Real.exp_log (by linarith)]
      rw [e1, e2, ← Real.exp_natCast_mul, Real.exp_le_exp]
      push_cast
      linarith
    have hY12 : 16 * (k : ℝ) < δ ^ 2 * Y ^ 12 := by
      have h10 : (1024 : ℝ) ≤ Y ^ 10 := by
        have := pow_le_pow_left₀ (by norm_num) hY2 10
        norm_num at this
        exact this
      have hk2 : (k : ℝ) ≤ (δ * Y) ^ 2 := by nlinarith
      calc 16 * (k : ℝ) < k * 1024 := by linarith
        _ ≤ (δ * Y) ^ 2 * Y ^ 10 := mul_le_mul hk2 h10 (by positivity) (by positivity)
        _ = δ ^ 2 * Y ^ 12 := by ring
    have hY0 : 0 < Y ^ 12 := by positivity
    calc (k : ℝ) * a ^ (2 ^ r) ≤ k * (Y ^ 12)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ < (δ / 4) ^ 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hY0]
        nlinarith
  · have h1 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 15) hX1
    have hlog : Real.logb 2 15 ≤ 4 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
      norm_num
    have h2 : X ^ Real.logb 2 15 ≤ X ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hlog
    have h3 : X ^ (4 : ℝ) = c ^ 4 * y ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hX, mul_pow]
    calc (15 : ℝ) ^ ⌈Real.logb 2 X⌉₊ ≤ 15 * X ^ Real.logb 2 15 := h1
      _ ≤ 15 * (c ^ 4 * y ^ 4) := by rw [← h3]; linarith
      _ = 15 * c ^ 4 * y ^ 4 := by ring

omit [Nontrivial H] in
/-- **The locations of the composite of a word with its factories**: at most
`20 · 15 ^ r k + 4 k + 2 m` for a word of `k` gates on `m` qubits and `r` rounds of
distillation. -/
theorem card_comp_ccirc_le (gl : List (RGate ι')) (r : ℕ) :
    (Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L : ℝ) ≤
      20 * 15 ^ r * gl.length + 4 * gl.length + 2 * Fintype.card ι' := by
  have e : Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L =
      Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).L +
        Fintype.card (ccirc gl.get).C.L := by
    change Fintype.card ((TIdx gl.get × (Fac.depth r).L) ⊕ (ccirc gl.get).C.L) = _
    simp only [Fintype.card_sum, Fintype.card_prod]
  have h := card_compW_ccirc_le gl.get r
  rw [card_compW] at h
  have h' : Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      locB r gl.length (Fintype.card ι') := by
    rw [e]
    omega
  unfold locB at h'
  exact_mod_cast h'

/-- **The level and its size for a composite**: for every amplitude `0 < q < 1 / 10484640` and
`0 < η ≤ 1` there is a level `L` at which every isometric causal coherent noise with outcome-
independent ideal bath dynamics gives a law within `4 η` of the adaptive Born law of the
composite on its input, with at most `450 x ^ (log₂ 450) T` locations,
`x = max 1 (log (e T / (c η)) / log (1 / (c q)))`, `T` the locations of the composite of the
word with its `r`-round factories. -/
theorem exists_level_word_polylog (gl : List (RGate ι')) (r : ℕ) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1 / 10484640) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ L : ℕ, (Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L : ℝ) ≤
        20 * 15 ^ r * gl.length + 4 * gl.length + 2 * Fintype.card ι' ∧
      (∀ ψ : ((ccirc gl.get).C.Q ⊕ (TIdx gl.get × (Fac.depth r).Q) → F2) → ℂ,
        ∑ y, ‖ψ y‖ ^ 2 = 1 →
        ∀ N : FFNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
          (vecMulVec ψ (star ψ)) L) H q, (∀ κ, (N.N κ).IsIsometric) →
          (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
            statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ψ L N h₀)
              ((comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).adaptLaw
                (vecMulVec ψ (star ψ))) ≤ 4 * η) ∧
      ∀ ρ, (Fintype.card (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ρ L).B.L
          : ℝ) ≤ 450 * max 1 (Real.log (Real.exp 1 *
            Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L /
              (10484640 * η)) / Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 *
            Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L := by
  obtain ⟨L, h1, h2⟩ := QFF.exists_level_polylog_statDist_ff (H := H)
    (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) hq hq1 hη hη1
  exact ⟨L, card_comp_ccirc_le gl r, fun ψ hψ N hN hB h₀ hn₀ => h1 ψ hψ N hN hB h₀ hn₀, h2⟩

-- SKEL unit=g15.coh_overhead size=L route=exists_rounds_le, exists_level_word_polylog, mono
/-- **The threshold for independent coherent noise with a polylogarithmic overhead, Clifford + `T`
words** (Section 15.8.2 with Theorem 15.5): there is a constant `K` such that every word of `k`
gates on `m` qubits and every `δ > 0` have rounds `r` and a level `L` whose circuit has at most
`K (k + 2 m) log (2 + (k + 2 m) / δ) ^ 13` locations and whose outcome distribution under every
independent coherent noise of amplitude `q₀`, with raw states of infidelity at most `p` encoded
noiselessly, is within `δ` of that of the word. -/
theorem threshold_word_polylog_encRaw {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : 105 * p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι))
      {δ : ℝ}, 0 < δ → ∃ r L : ℕ,
      (∀ ρ, (Fintype.card (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ρ L).B.L
          : ℝ) ≤ FProg.polyBound K 13 (gl.length + 2 * Fintype.card ι) δ) ∧
      ∀ a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ,
      ∀ ha : (∀ y, ∑ b, ‖a y b‖ ^ 2 = 1), (∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) →
      ∀ N : UNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r a) (star (wRaw gl r a))) L) q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L
            (N.toFFNoise H hq₀
              (igood_level (DistillTower.isDensity_pure _ (sum_norm_wRaw gl r ha)) L)) h₀)
          (FProg.wordLaw gl) ≤ δ := by
  sorry

-- SKEL unit=g15.coh_overhead size=M route=exists_word_approx at δ/2, polyBound_comp; m = 0 apart
/-- **The threshold for independent coherent noise in quantum circuits with a polylogarithmic
overhead** (Section 15.8.2 with Theorem 15.5 and Section 15.1.1): for a finite gate set there is
a constant `K` such that every circuit of `n` gates on `m` qubits and every `δ > 0` have a
Clifford + `T` word, rounds `r` and a level `L` whose circuit has at most
`K (n + 2 m) log (2 + (n + 2 m) / δ) ^ 17` locations and whose outcome distribution under every
independent coherent noise of amplitude `q₀`, raw states of infidelity at most `p` encoded
noiselessly, is within `δ` of that of the circuit on `|0…0⟩`. -/
theorem threshold_gateSet_polylog_encRaw [Finite G] [∀ g, Nonempty (ν g)]
    (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < 1 / 10484640) {p : ℝ} (hp0 : 0 ≤ p) (hp : 105 * p < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
      {δ : ℝ}, 0 < δ → ∃ (gl : List (RGate ι)) (r L : ℕ),
      (∀ ρ, (Fintype.card (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) ρ L).B.L
          : ℝ) ≤ FProg.polyBound K 17 (c.length + 2 * Fintype.card ι) δ) ∧
      ∀ a : TIdx gl.get × (Fac.depth r).Lv → F2 → ℂ,
      ∀ ha : (∀ y, ∑ b, ‖a y b‖ ^ 2 = 1), (∀ y, 1 - ‖amp magicStateT (a y)‖ ^ 2 ≤ p) →
      ∀ N : UNoise (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (vecMulVec (wRaw gl r a) (star (wRaw gl r a))) L) q₀,
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L
            (N.toFFNoise H hq₀
              (igood_level (DistillTower.isDensity_pure _ (sum_norm_wRaw gl r ha)) L)) h₀)
          (FProg.gateSetLaw U c) ≤ δ := by
  sorry

end Overhead

end QCohU
