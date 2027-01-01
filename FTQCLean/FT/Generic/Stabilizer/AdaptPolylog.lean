/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Stabilizer.AdaptTime
import FTQCLean.FT.Generic.Kit.SeqTowerRate
import FTQCLean.FT.NearestNeighbor.Routed.Rates

/-!
# The threshold for adaptive words under Hamiltonian noise, with polylogarithmic overhead

Gottesman, Theorem 15.5 with Definitions 10.1 and 15.2, Lemma 15.7 and Sections 13.5 and 15.8.3.
The program of an adaptive word, with its intermediate measurements and classical feed-forward, is
simulated by the concatenation of a stabilizer code with one logical qubit. Below a threshold for
the strength of the coupling, the sets of bad faults have an amplitude doubly exponentially small
in the number of levels at the ordinary locations (`StabKit.isLocallyBounded_tower_one`), and the
malignant sets of the factories one doubly exponentially small in the number of rounds of
distillation (`QHam.malCost_le`). The choice of the rounds and the levels of
`FProg.exists_rl_powBound` makes the decoded outcome of the simulation `ε`-close to the outcome
law of the word, with a number of locations polylogarithmic in `1 / ε` times the size of the word.

## Main statements

* `FProg.exists_polyBound_div_mul`: the size bound at an error divided by a multiple of the size.
* `StabKit.exists_threshold_awLaw`: **Theorem 15.5 for adaptive words in time steps.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1 and 15.2, Lemma 15.7, Sections 13.5, 15.3 and 15.8.3,
Theorem 15.5.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

/-- **The size bound at an error divided by a multiple of the size**: for `c ≥ 1` the bound
`K V log (2 + c V ^ 2 / ε) ^ a` is at most `K' V log (2 + V / ε) ^ a` for `V ≥ 1` and
`0 < ε ≤ 1`. -/
theorem exists_polyBound_div_mul {K c : ℝ} (hK : 0 ≤ K) (hc : 1 ≤ c) (a : ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (V : ℕ), 1 ≤ V → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      polyBound K a V (ε / (c * V)) ≤ polyBound K' a V ε := by
  have hl2 := Real.log_pos one_lt_two
  have hlc := Real.log_nonneg hc
  refine ⟨K * (Real.log c / Real.log 2 + 2) ^ a, by positivity, fun V hV ε hε hε1 => ?_⟩
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  set y : ℝ := V / ε with hy
  have hy1 : 1 ≤ y := by
    rw [hy, le_div_iff₀ hε]
    linarith
  have e1 : (V : ℝ) / (ε / (c * V)) = c * V ^ 2 / ε := by
    field_simp
  have h1 : c * (V : ℝ) ^ 2 / ε ≤ c * y ^ 2 := by
    rw [hy, div_pow, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by nlinarith)) (by linarith)
  have h2 : 2 + (V : ℝ) / (ε / (c * V)) ≤ c * (2 + y) ^ 2 := by
    rw [e1]
    nlinarith
  have h0 : 0 ≤ (V : ℝ) / (ε / (c * V)) := by positivity
  have h3 : Real.log (2 + (V : ℝ) / (ε / (c * V))) ≤ Real.log c + 2 * Real.log (2 + y) := by
    have h := Real.log_le_log (by linarith) h2
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h
    push_cast at h
    exact h
  have h4 : Real.log c ≤ Real.log c / Real.log 2 * Real.log (2 + y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) hlc
  have h5 : Real.log (2 + (V : ℝ) / (ε / (c * V))) ≤
      (Real.log c / Real.log 2 + 2) * Real.log (2 + y) := by
    have e2 : (Real.log c / Real.log 2 + 2) * Real.log (2 + y) =
        Real.log c / Real.log 2 * Real.log (2 + y) + 2 * Real.log (2 + y) := by ring
    linarith
  have hL0 : 0 ≤ Real.log (2 + (V : ℝ) / (ε / (c * V))) := Real.log_nonneg (by linarith)
  unfold polyBound
  calc K * V * Real.log (2 + (V : ℝ) / (ε / (c * V))) ^ a
      ≤ K * V * ((Real.log c / Real.log 2 + 2) * Real.log (2 + y)) ^ a := by gcongr
    _ = K * (Real.log c / Real.log 2 + 2) ^ a * V * Real.log (2 + V / ε) ^ a := by
        rw [mul_pow]
        ring

/-- **The rate of the ordinary locations after `L` levels below the threshold**: for
`C ≥ 1 / p_th`, `p_th` the threshold of the level map `q ↦ c q ^ (t + 1)`, and `C p ≤ 1`, the
rate `p_th (p / p_th) ^ ((t + 1) ^ L)` is at most `(C p) ^ (2 ^ l) / C` for every `l ≤ L`. -/
theorem towerRate_le_powBound {c C p : ℝ} {t L l : ℕ} (hc : 0 < c) (ht : 1 ≤ t)
    (hC : 1 / thresholdRate c t ≤ C) (hp0 : 0 ≤ p) (hCp : C * p ≤ 1) (hl : l ≤ L) :
    NonMarkovianLevel.towerRate c t p L ≤ 1 / C * (C * p) ^ 2 ^ l := by
  set θ := thresholdRate c t with hθ
  have hθ0 : 0 < θ := thresholdRate_pos hc
  have hC0 : 0 < C := (one_div_pos.2 hθ0).trans_le hC
  have hxC : p / θ ≤ C * p := by
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    exact mul_le_mul_of_nonneg_right hC hp0
  have hx0 : 0 ≤ p / θ := by positivity
  have hCp0 : 0 ≤ C * p := by positivity
  have hx1 : p / θ ≤ 1 := by linarith
  obtain ⟨n', hn'⟩ : ∃ n', 2 ^ L = n' + 1 := ⟨2 ^ L - 1, by
    have := Nat.one_le_two_pow (n := L)
    omega⟩
  have h2 : (p / θ) ^ ((t + 1) ^ L) ≤ (p / θ) ^ (n' + 1) :=
    pow_le_pow_of_le_one hx0 hx1 (hn' ▸ Nat.pow_le_pow_left (by omega) _)
  have h3 : θ * (p / θ) ^ (n' + 1) = p * (p / θ) ^ n' := by
    rw [pow_succ]
    field_simp
  have h4 : 1 / C * (C * p) ^ (n' + 1) = p * (C * p) ^ n' := by
    rw [pow_succ]
    field_simp
  have h5 : (p / θ) ^ n' ≤ (C * p) ^ n' := pow_le_pow_left₀ hx0 hxC _
  have h6 : (C * p) ^ (n' + 1) ≤ (C * p) ^ 2 ^ l :=
    pow_le_pow_of_le_one hCp0 hCp (hn' ▸ Nat.pow_le_pow_right two_pos hl)
  calc NonMarkovianLevel.towerRate c t p L = θ * (p / θ) ^ ((t + 1) ^ L) := rfl
    _ ≤ θ * (p / θ) ^ (n' + 1) := mul_le_mul_of_nonneg_left h2 hθ0.le
    _ = p * (p / θ) ^ n' := h3
    _ ≤ p * (C * p) ^ n' := mul_le_mul_of_nonneg_left h5 hp0
    _ = 1 / C * (C * p) ^ (n' + 1) := h4.symm
    _ ≤ 1 / C * (C * p) ^ 2 ^ l := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **The rate of the magic states after `r` rounds of distillation, times `15 ^ r`**: for
`210 ω ≤ 1` and `J p = 30 ω`, at most `105 ^ (2 ^ r - 1) (J p) ^ (2 ^ r) / 2`. -/
theorem pow_mul_malCost_le {ω J p : ℝ} (r : ℕ) (hω0 : 0 ≤ ω) (hω1 : 210 * ω ≤ 1)
    (hJ : J * p = 30 * ω) :
    (15 : ℝ) ^ r * QHam.malCost r ω ≤ 105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r / 2 := by
  have hmal := QHam.malCost_le r hω0 hω1
  have hm0 := QHam.malCost_nonneg r hω0
  have h15 : (15 : ℝ) ^ r ≤ 15 ^ 2 ^ r :=
    pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self.le
  have h105 : (105 : ℝ) ^ 2 ^ r = 105 * 105 ^ (2 ^ r - 1) := by
    rw [← pow_succ']
    congr 1
    have := Nat.one_le_two_pow (n := r)
    omega
  have e15 : 105 * (J * p) = 15 * (210 * ω) := by
    rw [hJ]
    ring
  calc (15 : ℝ) ^ r * QHam.malCost r ω ≤ 15 ^ 2 ^ r * ((210 * ω) ^ 2 ^ r / 210) :=
        mul_le_mul h15 hmal hm0 (by positivity)
    _ = (105 * (J * p)) ^ 2 ^ r / 210 := by
        rw [e15, mul_pow (15 : ℝ) (210 * ω), mul_div_assoc]
    _ = 105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r / 2 := by
        rw [mul_pow, h105]
        field_simp
        ring

/-- **The error of `T` steps from the amplitudes of the locations**: for
`e = (1 + q) ^ N (1 + Y) ^ K - 1` and `T (N q + K Y) ≤ ε / 14`, `T ≥ 1`, `ε ≤ 14`, the bound
`T (4 e + 3 e ^ 2 / 2)` is at most `ε`. -/
theorem mul_err_le {T q Y ε : ℝ} {N K : ℕ} (hq0 : 0 ≤ q) (hY0 : 0 ≤ Y) (hT : 1 ≤ T)
    (hε : ε ≤ 14) (h : T * (N * q + K * Y) ≤ ε / 14) :
    T * (4 * ((1 + q) ^ N * (1 + Y) ^ K - 1) + 3 / 2 * ((1 + q) ^ N * (1 + Y) ^ K - 1) ^ 2) ≤
      ε := by
  set δ : ℝ := N * q + K * Y with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have := le_mul_of_one_le_left hδ0 hT
    linarith
  have he2 := one_add_pow_mul_sub_one_le hq0 hY0 (M := N) (k := K) le_rfl hδ1
  have he0 : 0 ≤ (1 + q) ^ N * (1 + Y) ^ K - 1 := by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + q) (n := N))
      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + Y) (n := K))
    linarith
  have hee : ((1 + q) ^ N * (1 + Y) ^ K - 1) ^ 2 ≤ 4 * δ := by
    have h1 := pow_le_pow_left₀ he0 he2 2
    have h2 : δ ^ 2 ≤ δ := pow_le_of_le_one hδ0 hδ1 two_ne_zero
    have e : (2 * δ) ^ 2 = 4 * δ ^ 2 := by ring
    linarith
  calc T * (4 * ((1 + q) ^ N * (1 + Y) ^ K - 1) + 3 / 2 * ((1 + q) ^ N * (1 + Y) ^ K - 1) ^ 2)
      ≤ T * (14 * δ) := by
        gcongr
        linarith
    _ = 14 * (T * δ) := by ring
    _ ≤ ε := by linarith

end FProg

end MemTower

end HilbertMB

namespace CRec

/-- **The steps of the consumer, against the size**: `T ≤ (W + 3 max σ + 250) 15 ^ r` for the
bound `T = CRec.awSteps σ r` on the number of steps of the consumer and every `W`. -/
theorem awSteps_le_mul {k : ℕ} (σ : Fin k → ℕ) (r W : ℕ) :
    (awSteps σ r : ℝ) ≤ ((W + 3 * univ.sup σ + 250 : ℕ) : ℝ) * 15 ^ r := by
  have i1 : (r : ℝ) + 1 ≤ 15 ^ r := by
    have : r + 1 ≤ 15 ^ r := Nat.lt_pow_self (by norm_num)
    exact_mod_cast this
  have i2 : (1 : ℝ) ≤ 15 ^ r := one_le_pow₀ (by norm_num)
  have i3 : (3 * univ.sup σ : ℝ) ≤ 3 * univ.sup σ * 15 ^ r :=
    le_mul_of_one_le_right (by positivity) i2
  have i4 : (0 : ℝ) ≤ W * 15 ^ r := by positivity
  have e : ((awSteps σ r : ℕ) : ℝ) = 245 * r + 3 * univ.sup σ + 5 := by
    unfold awSteps
    push_cast
    ring
  have e' : ((W + 3 * univ.sup σ + 250 : ℕ) : ℝ) * 15 ^ r =
      W * 15 ^ r + 3 * univ.sup σ * 15 ^ r + 250 * 15 ^ r := by
    push_cast
    ring
  rw [e, e']
  linarith

end CRec

namespace HilbertMB

open HilbertStrip CMCircuit KitMeas MemEC MemTower FProg Kit CRec CSSTower MTower MInj DistillTower
  CausalLaw QCoh CoherentTower HamNoise

namespace StabKit

open SteaneKit

universe w

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **Theorem 15.5 for adaptive words in time steps, with polylogarithmic overhead** (Gottesman,
Theorem 15.5 with Definitions 10.1 and 15.2, Lemma 15.7 and Sections 13.5, 15.3 and 15.8.3). For a
stabilizer code with one logical qubit correcting `t ≥ 1` errors there are a threshold `η₀ > 0`, a
constant `K` and an exponent `a` such that for every coupling strength `η` and number `m` of
coupling terms per location with `m η ≤ η₀`, every adaptive Clifford + `T` word in time steps whose
measurements write different record slots, with its intermediate measurements and classical
feed-forward, and every `0 < ε ≤ 1` there are a number `r` of rounds of distillation and a number
`L + 1` of levels for which the simulation of the program of the word

* runs in time steps `τ₀`, with a location on every qubit in use at every step;
* under every Hamiltonian model of Definition 15.2 over these time steps, with integrable terms,
  coupling terms of norm at most `η` and at most `m` of them at each location, and every mixed
  state of the bath, has a decoded outcome whose distribution is within `ε` of the outcome law of
  the word;
* has at most `K V log (2 + V / ε) ^ a` locations, wait locations included, where
  `V = W + 3 max σ + 250` and `W` is the size of the word. -/
theorem exists_threshold_awLaw (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (h1 : S.numLogical = 1) (ht : 1 ≤ t) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ a : ℕ, ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ η₀ →
      ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
        {g : Fin k → ALetter κ R} {Out : Type} [Fintype Out] [DecidableEq Out]
        (rd : (κ → F2) → (R → F2) → Out) {σ : Fin k → ℕ}, AWSched g σ → SlotsInj g →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ (r L : ℕ) (j₀ : Lam S.numLogical L)
          (τ₀ : Fin ((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2) → ℕ),
          (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.prog.IsSched id τ₀ ∧
          (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ.prog.IsFull τ₀ ∧
          ACircuit.HamTimeClose.{w}
            (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).circ τ₀
            (adaptOut g rd σ hk t r L j₀ (Tuple.sort τ₀)) η m (awLaw g rd) ε ∧
          (((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2 : ℕ) : ℝ) ≤
            polyBound K a (awsize g σ + 3 * univ.sup σ + 250) ε := by
  set F : ℕ := 6 * wL S t with hF
  have hF1 : (1 : ℝ) ≤ F := by
    rw [hF]
    push_cast
    exact one_le_size S t
  have hc0 : 0 < truncConst F t := truncConst_pos ((le_max_right _ _ :
    t + 1 ≤ (towK hk t True 0).recSize t).trans (recSize_towK_one_le hk h1 t True 0))
  set θ := thresholdRate (truncConst F t) t with hθ
  have hθ0 : 0 < θ := thresholdRate_pos hc0
  set J : ℝ := 270 * F with hJ
  set C : ℝ := max (1 / θ) (max 1 (149 * (105 * J) / 2)) with hC
  have hC1 : 1 ≤ C := le_max_of_le_right (le_max_left _ _)
  have hCθ : 1 / θ ≤ C := le_max_left _ _
  have hCJ : 149 * (105 * J) ≤ 2 * C := by
    have : 149 * (105 * J) / 2 ≤ C := le_max_of_le_right (le_max_right _ _)
    linarith
  have hFa : (F : ℝ) ≤ 2 ^ F := by exact_mod_cast Nat.lt_two_pow_self.le
  obtain ⟨K₀, hK₀, hrl⟩ := exists_rl_powBound (C := C) (J := J) (B := 30000) (F := F) (a := F)
    (e := 1) (by positivity) hC1 (by norm_num) hF1 hCJ hFa
  obtain ⟨K₁, hK₁, hdiv⟩ := exists_polyBound_div_mul hK₀ (by norm_num : (1 : ℝ) ≤ 28) (F + 4 * 1)
  have hth : 0 < towThreshold S t := by
    rw [towThreshold_one h1]
    exact seqThreshold_pos hF1 le_rfl t
  refine ⟨min (towThreshold S t) (1 / (2 * C)), lt_min hth (by positivity), F * K₁,
    by positivity, F + 4 * 1, ?_⟩
  intro η hη m hmη κ R _ _ _ _ _ k g Out _ _ rd σ hσ hg ε hε hε1
  set p : ℝ := m * η with hp
  have hp0 : 0 ≤ p := by positivity
  have hpth : p ≤ towThreshold S t := hmη.trans (min_le_left _ _)
  have hCp : C * p ≤ 1 / 2 := by
    have h := hmη.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set V₁ : ℕ := awsize g σ + 3 * univ.sup σ + 250 with hV₁
  have hkW : k ≤ awsize g σ := by
    unfold awsize
    omega
  have hkV : k + 1 ≤ V₁ := by omega
  have hV0 : (250 : ℝ) ≤ V₁ := by
    have : 250 ≤ V₁ := by omega
    exact_mod_cast this
  obtain ⟨r, l, herr, hsize⟩ := hrl hp0 hCp k V₁ hkV (ε := ε / (28 * V₁)) (by positivity)
  set L := l - 1 with hL
  have hlL : l ≤ L + 1 := by omega
  have hLl : L + 1 ≤ l + 1 := by omega
  set j₀ : Lam S.numLogical L := (nonempty_lam hk L).some
  set q := NonMarkovianLevel.towerRate (truncConst F t) t p (L + 1) with hq
  set ω : ℝ := 9 * (F : ℝ) * p with hω
  have hq0 : 0 ≤ q := by
    rw [hq]
    unfold NonMarkovianLevel.towerRate
    positivity
  have hω0 : 0 ≤ ω := by positivity
  obtain ⟨τ₀, hτ₀, hfull, hclose⟩ := exists_sched_awLaw.{w} rd hk hd hσ hg r L j₀ hq0 hω0
    (fun E _ _ Wt hW => isLocallyBounded_tower_one hk h1 ht True (L + 1) _ hp0 hpth Wt hW)
  refine ⟨r, L, j₀, τ₀, hτ₀, hfull, hclose.mono ?_, ?_⟩
  · have hε' : ε / (28 * V₁) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have herr' := herr hε'
    set X : ℝ := 105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r with hX
    have hsq := Real.sqrt_nonneg ((k : ℝ) * X)
    have ht1 : 0 ≤ (30000 * ((15 : ℝ) ^ r) ^ 1 * V₁) ^ 2 * (1 / C * (C * p) ^ 2 ^ l) := by
      positivity
    have hkX : 0 ≤ (k : ℝ) * X / 2 := by positivity
    have hA : (30000 * ((15 : ℝ) ^ r) ^ 1 * V₁) ^ 2 * (1 / C * (C * p) ^ 2 ^ l) ≤
        ε / (28 * V₁) := by linarith
    have hB : (k : ℝ) * X / 2 ≤ ε / (28 * V₁) := by linarith
    have hqC : q ≤ 1 / C * (C * p) ^ 2 ^ l :=
      towerRate_le_powBound hc0 ht hCθ hp0 (by linarith) hlL
    have hω1 : 210 * ω ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hCJ hp0
      have : 0 ≤ (F : ℝ) * p := by positivity
      rw [hω]
      rw [hJ] at *
      linarith
    have hm0 := QHam.malCost_nonneg r hω0
    have hmalX : (15 : ℝ) ^ r * QHam.malCost r ω ≤ X / 2 :=
      pow_mul_malCost_le r hω0 hω1 (by rw [hJ, hω]; ring)
    set N' : ℕ := (adaptStretch g rd σ r L j₀).n + 2 with hN'
    set Kc : ℕ := Fintype.card (CDist.TIdx (sh g)) with hKc'
    have hN : (N' : ℝ) ≤ 30000 * 15 ^ r * awsize g σ := by
      have h := adaptStretch_n_le rd hσ r L j₀
      unfold linN at h
      have h' : N' ≤ 30000 * 15 ^ r * awsize g σ := h.trans (le_of_eq (by ring))
      exact_mod_cast h'
    have hKc : (Kc : ℝ) ≤ k := by
      exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k)
    have hTs : (awSteps σ r : ℝ) ≤ V₁ * 15 ^ r := awSteps_le_mul σ r (awsize g σ)
    have hW : (awsize g σ : ℝ) ≤ V₁ := by
      have : awsize g σ ≤ V₁ := by omega
      exact_mod_cast this
    have hTs1 : (1 : ℝ) ≤ awSteps σ r := by
      have : 1 ≤ awSteps σ r := by
        unfold awSteps
        omega
      exact_mod_cast this
    have h15r : (1 : ℝ) ≤ 15 ^ r := one_le_pow₀ (by norm_num)
    have i1 : (awSteps σ r : ℝ) * (N' * q) ≤
        (30000 * ((15 : ℝ) ^ r) ^ 1 * V₁) ^ 2 * (1 / C * (C * p) ^ 2 ^ l) := by
      calc (awSteps σ r : ℝ) * (N' * q)
          ≤ (V₁ * 15 ^ r) * ((30000 * 15 ^ r * awsize g σ) * q) := by gcongr
        _ ≤ (V₁ * 15 ^ r) * ((30000 * 15 ^ r * V₁) * q) := by gcongr
        _ ≤ (30000 * ((15 : ℝ) ^ r) ^ 1 * V₁) ^ 2 * q := by
            have hY : (0 : ℝ) ≤ ((15 : ℝ) ^ r * V₁) ^ 2 * q := by positivity
            calc (V₁ * (15 : ℝ) ^ r) * ((30000 * 15 ^ r * V₁) * q)
                = 30000 * (((15 : ℝ) ^ r * V₁) ^ 2 * q) := by ring
              _ ≤ 30000 ^ 2 * (((15 : ℝ) ^ r * V₁) ^ 2 * q) :=
                  mul_le_mul_of_nonneg_right (by norm_num) hY
              _ = _ := by ring
        _ ≤ _ := by gcongr
    have i2 : (awSteps σ r : ℝ) * (Kc * QHam.malCost r ω) ≤ V₁ * (k * X / 2) := by
      calc (awSteps σ r : ℝ) * (Kc * QHam.malCost r ω)
          ≤ (V₁ * 15 ^ r) * (k * QHam.malCost r ω) := by gcongr
        _ = V₁ * (k * (15 ^ r * QHam.malCost r ω)) := by ring
        _ ≤ V₁ * (k * (X / 2)) := by gcongr
        _ = V₁ * (k * X / 2) := by ring
    have i3 : (V₁ : ℝ) * (k * X / 2) ≤ V₁ * (ε / (28 * V₁)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have i4 : (V₁ : ℝ) * (ε / (28 * V₁)) = ε / 28 := by
      field_simp
    have i5 : ε / (28 * V₁) ≤ ε / 28 :=
      div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    exact mul_err_le hq0 hm0 hTs1 (by linarith) (by rw [mul_add]; linarith)
  · have hs1 := levSeq_towK_one_n_le (t := t) hk h1 True (L + 1) (adaptStretch g rd σ r L j₀)
    have hs2 := adaptStretch_n_le rd hσ r L j₀
    have hsN : (((levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2 : ℕ) : ℝ) ≤
        30000 * 15 ^ r * awsize g σ * (F : ℝ) ^ (L + 1) := by
      have h : (levSeq (towK hk t True) (L + 1) (adaptStretch g rd σ r L j₀)).n + 2 ≤
          30000 * 15 ^ r * awsize g σ * F ^ (L + 1) := by
        refine hs1.trans ((Nat.mul_le_mul_right _ hs2).trans (le_of_eq ?_))
        unfold linN
        ring
      exact_mod_cast h
    have hFL : (F : ℝ) ^ (L + 1) ≤ F * F ^ l := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hF1 hLl
    have hW : (awsize g σ : ℝ) ≤ V₁ := by
      have : awsize g σ ≤ V₁ := by omega
      exact_mod_cast this
    have hd' := hdiv V₁ (by omega) hε hε1
    calc _ ≤ 30000 * 15 ^ r * awsize g σ * (F : ℝ) ^ (L + 1) := hsN
      _ ≤ 30000 * 15 ^ r * V₁ * (F * F ^ l) := by gcongr
      _ = F * (F ^ l * (30000 * ((15 : ℝ) ^ r) ^ 1 * V₁)) := by ring
      _ ≤ F * polyBound K₀ (F + 4 * 1) V₁ (ε / (28 * V₁)) := by gcongr
      _ ≤ F * polyBound K₁ (F + 4 * 1) V₁ ε := by gcongr
      _ = polyBound (F * K₁) (F + 4 * 1) V₁ ε := by
        unfold polyBound
        ring

end StabKit

end HilbertMB
