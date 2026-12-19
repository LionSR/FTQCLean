/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.UnitaryThreshold

/-!
# The threshold for independent coherent noise with its overhead

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 (2026 draft;
Section 15.4.1 of the earlier numbering) with Theorem 15.5 ("the overhead is polylogarithmic"):
the simulations of `FTQCLean.FT.Coherent.UnitaryThreshold` need only `O(n polylog (n / δ))`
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

Those of `FTQCLean.FT.Coherent.UnitaryThreshold` (`encRaw`: raw magic states encoded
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

omit [Nontrivial H] in
/-- **The size of the level in the form of the book**: for an amplitude `0 < q < 1 / 10484640`
and a constant `C₂ ≥ 0` there is a constant `K` such that, whenever the composite has
`T ≤ C₂ (log Y) ^ 4 T₀` locations, `Y = 2 + T₀ / δ`, the bound `450 x ^ (log₂ 450) T` of
`QFF.exists_level_polylog_statDist_ff` at the accuracy `δ / 8` is at most `K T₀ (log Y) ^ 13`. -/
theorem exists_size_le {q C₂ : ℝ} (hq : 0 < q) (hq1 : q < 1 / 10484640) (hC₂ : 0 ≤ C₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ T₀ T : ℝ}, 0 < δ → 0 ≤ T₀ → 0 ≤ T →
      T ≤ C₂ * Real.log (2 + T₀ / δ) ^ 4 * T₀ →
      450 * max 1 (Real.log (Real.exp 1 * T / (10484640 * (δ / 8))) /
          Real.log (1 / (10484640 * q))) ^ Real.logb 2 450 * T ≤
        K * T₀ * Real.log (2 + T₀ / δ) ^ 13 := by
  set d := Real.log (1 / (10484640 * q)) with hd
  have hd0 : 0 < d := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ (by positivity)]
    linarith
  set c₀ := 8 * Real.exp 1 * (C₂ + 1) / 10484640 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set C₄ := 2 + (2 * c₀ + 5) / d with hC₄
  have hC₄2 : 2 ≤ C₄ := le_add_of_nonneg_right (by positivity)
  refine ⟨450 * C₄ ^ 9 * C₂, by positivity, fun {δ T₀ T} hδ hT₀ hT hTle => ?_⟩
  set Y := 2 + T₀ / δ with hY
  have hY2 : 2 ≤ Y := le_add_of_nonneg_right (by positivity)
  have hTY : T₀ / δ ≤ Y := le_add_of_nonneg_left (by norm_num)
  set y := Real.log Y with hy
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ y := Real.log_le_log two_pos hY2
  have hy0 : 0 < y := by linarith
  rcases hT.eq_or_lt with rfl | hT0
  · rw [mul_zero]
    positivity
  set Z := Real.exp 1 * T / (10484640 * (δ / 8)) with hZ
  have hZ0 : 0 < Z := by positivity
  have hZle : Z ≤ c₀ * y ^ 4 * Y := by
    have e : Z = 8 * Real.exp 1 / 10484640 * (T / δ) := by
      rw [hZ]
      field_simp
    have h1 : T / δ ≤ (C₂ + 1) * y ^ 4 * (T₀ / δ) := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hδ.le
      nlinarith [pow_pos hy0 4]
    have h2 : (C₂ + 1) * y ^ 4 * (T₀ / δ) ≤ (C₂ + 1) * y ^ 4 * Y :=
      mul_le_mul_of_nonneg_left hTY (by positivity)
    rw [e, hc₀]
    have h3 := h1.trans h2
    calc 8 * Real.exp 1 / 10484640 * (T / δ)
        ≤ 8 * Real.exp 1 / 10484640 * ((C₂ + 1) * y ^ 4 * Y) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 8 * Real.exp 1 * (C₂ + 1) / 10484640 * y ^ 4 * Y := by ring
  have hlogZ : Real.log Z ≤ (2 * c₀ + 5) * y := by
    calc Real.log Z ≤ Real.log (c₀ * y ^ 4 * Y) := Real.log_le_log hZ0 hZle
      _ = Real.log c₀ + 4 * Real.log y + y := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ (2 * c₀ + 5) * y := by
        have h1 := Real.log_le_sub_one_of_pos hc₀0
        have h2 := Real.log_le_sub_one_of_pos hy0
        nlinarith
  have hx : max 1 (Real.log Z / d) ≤ C₄ * y := by
    refine max_le (by nlinarith) ?_
    calc Real.log Z / d ≤ (2 * c₀ + 5) * y / d := div_le_div_of_nonneg_right hlogZ hd0.le
      _ = (2 * c₀ + 5) / d * y := by ring
      _ ≤ C₄ * y := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hy0.le
  have hx1 : 1 ≤ max 1 (Real.log Z / d) := le_max_left _ _
  have hθ : Real.logb 2 450 ≤ 9 := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
    norm_num
  have hx9 : max 1 (Real.log Z / d) ^ Real.logb 2 450 ≤ (C₄ * y) ^ 9 := by
    calc max 1 (Real.log Z / d) ^ Real.logb 2 450 ≤ max 1 (Real.log Z / d) ^ (9 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 hθ
      _ = max 1 (Real.log Z / d) ^ 9 := by
          rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ (C₄ * y) ^ 9 := pow_le_pow_left₀ (by linarith) hx 9
  calc 450 * max 1 (Real.log Z / d) ^ Real.logb 2 450 * T
      ≤ 450 * (C₄ * y) ^ 9 * (C₂ * y ^ 4 * T₀) :=
        mul_le_mul (by linarith) hTle hT (by positivity)
    _ = 450 * C₄ ^ 9 * C₂ * T₀ * y ^ 13 := by ring

section Law

variable {Out : Type} [Fintype Out] [DecidableEq Out]

omit [Nontrivial H] in
/-- **The outcome distribution of a level under isometric noise is a probability
distribution**: the evolution preserves the norm of the encoded input. -/
theorem isProbDist_ffLaw (A : FCircuit Out) {ψ : (A.C.Q → F2) → ℂ} (hψ : ∑ y, ‖ψ y‖ ^ 2 = 1)
    (L : ℕ) {q : ℝ} (N : FFNoise (ilevel A (vecMulVec ψ (star ψ)) L) H q)
    (hN : ∀ κ, (N.N κ).IsIsometric) {h₀ : H} (hn₀ : ‖h₀‖ = 1) :
    IsProbDist (ffLaw A ψ L N h₀) := by
  have hg := igood_level (QIn.isDensity_pure hψ) L
  refine isProbDist_outDistQ _ ?_
  rw [N.norm_evolution hg hN (vec_zero_clearOff _ _)]
  have h := norm_vec_zero (L := (ilevel A (vecMulVec ψ (star ψ)) L).B.L)
    (encN A (vecMulVec ψ (star ψ)) L ψ) h₀
  rw [sum_norm_encN A _ hψ L, hn₀, one_pow, one_mul] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)

omit [Nontrivial H] [Fintype Out] in
/-- **Raising the amplitude bound does not change the outcome distribution** of an independent
coherent noise. -/
theorem ffLaw_toFFNoise_mono (A : FCircuit Out) (ψ : (A.C.Q → F2) → ℂ) (L : ℕ) {q₀ q : ℝ}
    (N : UNoise (ilevel A (vecMulVec ψ (star ψ)) L) q₀) (hq₀ : 0 ≤ q₀) (hqq : q₀ ≤ q)
    (hg : IGood A (ilevel A (vecMulVec ψ (star ψ)) L)) (h₀ : H) :
    ffLaw A ψ L ((N.mono hq₀ hqq).toFFNoise H (hq₀.trans hqq) hg) h₀ =
      ffLaw A ψ L (N.toFFNoise H hq₀ hg) h₀ :=
  rfl

end Law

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
  set q := max q₀ (1 / (2 * 10484640)) with hqdef
  have hq : 0 < q := lt_max_of_lt_right (by norm_num)
  have hq1 : q < 1 / 10484640 := max_lt hlt (by norm_num)
  have hqq : q₀ ≤ q := le_max_left _ _
  obtain ⟨C, hC, hrounds⟩ := exists_rounds_le hp0 hp
  obtain ⟨K₁, hK₁, hsz⟩ := exists_size_le hq hq1 (by positivity : (0 : ℝ) ≤ 20 * C + 64)
  refine ⟨max K₁ (24 * 2 ^ 13), le_max_of_le_left hK₁, fun {ι} _ _ gl δ hδ => ?_⟩
  set k := gl.length with hk
  set m := Fintype.card ι with hm
  have hY2 : (2 : ℝ) ≤ 2 + (k + 2 * m) / δ := le_add_of_nonneg_right (by positivity)
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ Real.log (2 + (k + 2 * m) / δ) := Real.log_le_log two_pos hY2
  have hyh : 1 / 2 ≤ Real.log (2 + (k + 2 * m) / δ) := by linarith
  have hy4 : 1 ≤ 16 * Real.log (2 + (k + 2 * m) / δ) ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hyh 4
    linarith
  have hy0 : 0 ≤ Real.log (2 + (k + 2 * m) / δ) ^ 13 := pow_nonneg (by linarith) 13
  have hpb : FProg.polyBound (max K₁ (24 * 2 ^ 13)) 13 (gl.length + 2 * Fintype.card ι) δ =
      max K₁ (24 * 2 ^ 13) * (k + 2 * m) * Real.log (2 + (k + 2 * m) / δ) ^ 13 := by
    unfold FProg.polyBound
    push_cast
    rfl
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · obtain ⟨r, hr1, hr2⟩ := hrounds k m hδ
    have hη : 0 < δ / 8 := by positivity
    obtain ⟨L, hT, hstat, hsize⟩ := exists_level_word_polylog (H := H) gl r hq hq1 hη
      (by linarith)
    refine ⟨r, L, fun ρ => ?_, fun a ha hinf N h₀ hn₀ => ?_⟩
    · rw [hpb]
      refine (hsize ρ).trans ?_
      have hT2 : (Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L : ℝ) ≤
          (20 * C + 64) * Real.log (2 + (k + 2 * m) / δ) ^ 4 * (k + 2 * m) := by
        refine hT.trans ?_
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_left hr2 (show (0 : ℝ) ≤ 20 * k by positivity)
        have h2 := mul_le_mul_of_nonneg_left hy4 (show (0 : ℝ) ≤ 4 * (k + 2 * m) by positivity)
        have h3 : 0 ≤ C * Real.log (2 + (k + 2 * m) / δ) ^ 4 * (2 * m) := by positivity
        nlinarith
      refine (hsz hδ (by positivity) (Nat.cast_nonneg _) hT2).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) hy0
    · have hψ := sum_norm_wRaw gl r ha
      have hg := igood_level (A := comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (DistillTower.isDensity_pure _ hψ) L
      have h1 := hstat (wRaw gl r a) hψ ((N.mono hq₀ hqq).toFFNoise H hq.le hg)
        (fun κ => (N.mono hq₀ hqq).toQNoise_isIsometric H hq.le κ)
        (fun κ => (N.mono hq₀ hqq).toQNoise_bathIndep H hq.le κ) h₀ hn₀
      rw [ffLaw_toFFNoise_mono] at h1
      have hz : ∀ x, (∀ r', (cmag gl.get).ι r' ≠ x) → ZeroAt (wRaw gl r a) (.inl x) :=
        fun x hx => zeroAt_prodIn _ fun y e => gr_ne_inl _ (cmag gl.get) (Fac.depth r) hx e
      have h2 := comp_statDist_le_coh (ccirc gl.get) (cmag gl.get) (Fac.depth r) (wRaw gl r a)
        hψ hz hp0 (leafStoch_prod (leafQ_injective _ _ _) ha hinf)
      rw [Fac.dep_depth, adaptLaw_cmag] at h2
      have hr' : (Fintype.card (TIdx gl.get) : ℝ) * (105 * p) ^ (2 ^ r) < (δ / 4) ^ 2 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast card_TIdx_le gl.get)
          (by positivity)) hr1
      have h3 := sqrt_distill_le (Rm := TIdx gl.get) hp0 hδ hr'
      have h4 := statDist_triangle (ffLaw (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r))
        (wRaw gl r a) L (N.toFFNoise H hq₀ hg) h₀)
        ((comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).adaptLaw
          (vecMulVec (wRaw gl r a) (star (wRaw gl r a)))) (FProg.wordLaw gl)
      linarith
  · refine ⟨0, 0, fun ρ => ?_, fun a ha hinf N h₀ hn₀ => ?_⟩
    · rw [hpb]
      have h1 := card_ilevel_le ρ 0 (A := comp (ccirc gl.get) (cmag gl.get) (Fac.depth 0))
      rw [pow_zero, one_mul] at h1
      have h2 := card_comp_ccirc_le gl 0
      have h1' : (Fintype.card (ilevel (comp (ccirc gl.get) (cmag gl.get) (Fac.depth 0)) ρ
          0).B.L : ℝ) ≤ Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth 0)).C.L := by
        exact_mod_cast h1
      have hy13 : 1 ≤ 2 ^ 13 * Real.log (2 + (k + 2 * m) / δ) ^ 13 := by
        have := pow_le_pow_left₀ (by norm_num) hyh 13
        norm_num at this
        linarith
      have hK : (24 * 2 ^ 13 : ℝ) ≤ max K₁ (24 * 2 ^ 13) := le_max_right _ _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      rw [pow_zero, mul_one] at h2
      have h5 := mul_le_mul_of_nonneg_left hy13 (show (0 : ℝ) ≤ 24 * (k + 2 * m) by positivity)
      have h6 := mul_le_mul_of_nonneg_right hK
        (mul_nonneg (show (0 : ℝ) ≤ k + 2 * m by positivity) hy0)
      nlinarith
    · have hP := isProbDist_ffLaw (H := H) (comp (ccirc gl.get) (cmag gl.get) (Fac.depth 0))
        (sum_norm_wRaw gl 0 ha) 0 (N.toFFNoise H hq₀
          (igood_level (DistillTower.isDensity_pure _ (sum_norm_wRaw gl 0 ha)) 0))
        (fun κ => N.toQNoise_isIsometric H hq₀ κ) hn₀
      exact (statDist_le_one hP (FProg.isProbDist_wordLaw gl)).trans hδ1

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
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  obtain ⟨K₁, hK₁, hword⟩ := threshold_word_polylog_encRaw (H := H) hq₀ hlt hp0 hp
  obtain ⟨K, hK, hcomp⟩ := FProg.polyBound_comp hK₁ hK₂
  refine ⟨K, hK, fun {ι} _ _ c δ hδ => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hδ)
  obtain ⟨r, L, hsize, hstat⟩ := hword gl (half_pos hδ)
  refine ⟨gl, r, L, fun ρ => (hsize ρ).trans ?_, fun a ha hinf N h₀ hn₀ => ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm | hm
    · have hι : IsEmpty ι := Fintype.card_eq_zero_iff.mp hm
      have hgl0 : gl = [] := by
        cases gl with
        | nil => rfl
        | cons g _ =>
          cases g with
          | had j | t j | tdg j | cx j _ _ => exact (IsEmpty.false j).elim
      have h1 : (1 : ℝ) ≤ 2 + ((c.length + 2 * Fintype.card ι : ℕ) : ℝ) / δ := by
        have : (0 : ℝ) ≤ ((c.length + 2 * Fintype.card ι : ℕ) : ℝ) / δ := by positivity
        linarith
      rw [hgl0, hm]
      unfold FProg.polyBound
      rw [hm] at h1
      simp only [List.length_nil, mul_zero, add_zero, Nat.cast_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) (pow_nonneg (Real.log_nonneg h1) 17)
    · exact hcomp c.length gl.length (Fintype.card ι) hm hδ hlen
  · linarith [hstat a ha hinf N h₀ hn₀, statDist_triangle (ffLaw (comp (ccirc gl.get)
      (cmag gl.get) (Fac.depth r)) (wRaw gl r a) L (N.toFFNoise H hq₀
        (igood_level (DistillTower.isDensity_pure _ (sum_norm_wRaw gl r ha)) L)) h₀)
      (FProg.wordLaw gl) (FProg.gateSetLaw U c)]

end Overhead

end QCohU
