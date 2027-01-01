/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.ReactionTimeUpper
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# With free parities the reaction time of logical measurements is `Θ(log L)`

The lower bound of `FTQCLean/FT/LocalDecoder/Latency/ReactionTime.lean` and the upper bound of
`FTQCLean/FT/LocalDecoder/Latency/ReactionTimeUpper.lean` in one statement (`reaction_time_theta`).
In both directions the announced outcome is a sum modulo `2` of bits, each computed in an arbitrary
way from the measurements within distance `t` of a site, and `t` is the reaction time: signals cross
one site per unit of time, and the sum is free.

* Below `t = c log L` every such announcement of a single logical measurement, already for a block
  with errors in the final readout only, is wrong with probability at least `1/4`.
* With some `t ≤ C log L` there are bits such that in `n ≤ L^a` adaptive logical measurements in
  sequence, on blocks kept for `T + 1 ≤ L^a` noisy rounds, all announced outcomes are right except
  with probability `L^(-a)`.

The constant `c` depends on `p` and `D`, the constant `C` on `a` and `D`.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Reaction

open Torus Memory

variable {D L : ℕ} [NeZero L]

/-- The measurement record of a block: the outcomes of the final readout and of the checks. -/
abbrev Record (D L : ℕ) : Type := (Edge D L → F2) × (ℕ → Site D L → F2)

/-- `g` depends only on the record within distance `t` of the site `x`. -/
def LocalBit (t : ℕ) (x : Site D L) (g : Record D L → F2) : Prop :=
  ∀ r r' : Record D L, (∀ e : Edge D L, Near t x e.1 → r.1 e = r'.1 e) →
    (∀ s y, Near t x y → r.2 s y = r'.2 s y) → g r = g r'

/-- The record of a block in the state `c` with the faults `z`. -/
def record {T : ℕ} (c : Edge D L → F2) (z : Fault D L T → F2) : Record D L :=
  (c + accum z T, outcome z)

/-- The step `i` of a computation in which the outcome of a block is announced as the parity of the
bits `bit x`. -/
def parityStep (bit : Site D L → Record D L → F2) {n T : ℕ}
    (program : ℕ → List F2 → Edge D L → F2) (Φ : Finset (Fin n × Fault D L T)) (i : ℕ)
    (l : List F2) : F2 :=
  if h : i < n then ∑ x, bit x (record (program i l) (F2.indicator (blockFaults ⟨i, h⟩ Φ))) else 0

/-- The bits of the window decoder. -/
noncomputable def windowBit (d₀ : Fin D) (T R : ℕ) (x : Site D L) (r : Record D L) : F2 :=
  if x d₀ = 0 then
    r.1 (x, d₀) + ∑ s : Fin (T + 1), windowCorrection D L T R r.2 s (x, d₀) else 0

theorem windowBit_local (d₀ : Fin D) (T R : ℕ) (x : Site D L) :
    LocalBit (6 * R) x (windowBit d₀ T R x) := by
  intro r r' h1 h2
  unfold windowBit
  split_ifs
  · rw [h1 (x, d₀) (near_refl _ _)]
    refine congrArg _ (sum_congr rfl fun s _ => ?_)
    exact windowCorrection_congr fun t y _ _ hy => h2 t y hy
  · rfl

theorem parityStep_windowBit (d₀ : Fin D) (R : ℕ) {n T : ℕ}
    (program : ℕ → List F2 → Edge D L → F2) (Φ : Finset (Fin n × Fault D L T)) :
    parityStep (windowBit d₀ T R) program Φ = noisyStep d₀ T R program Φ := by
  funext i l
  unfold parityStep noisyStep
  split_ifs with h
  · unfold announce flux windowBit record
    rw [sum_filter]
    simp only [Pi.add_apply, Finset.sum_apply]
  · rfl

open Classical in
/-- **The reaction time of logical measurements with local decoding and free parities is
`Θ(log L)`.** Let `D ≥ 2`, independent (upper bound: local stochastic) faults of rate
`0 < p ≤ (16 e (D+1))⁻¹⁰`, and `a` an exponent. There are `c, C > 0` such that for large `L`:

* the parity of any bits computed from the final readout in balls of radius `t ≤ c log L` is a wrong
  logical outcome with probability at least `1/4`;
* for `n ≤ L^a` steps on blocks of `T + 1 ≤ L^a` rounds there are a radius `t ≤ C log L` and bits
  computed from the record in balls of radius `t`, whose parities are the right outcomes of all
  steps of any adaptive program, except with probability at most `L^(-a)`. -/
theorem reaction_time_theta {d₀ d₁ : Fin D} (hd : d₀ ≠ d₁) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ ((16 * Real.exp 1 * (D + 1))⁻¹) ^ 10) (a : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      (∀ t : ℕ, (t : ℝ) ≤ c * Real.log L →
        ∀ {ι : Type} [Fintype ι] {g : ι → (Edge D L → F2) → F2},
          (∀ i, ∃ v, DependsOnBall t v (g i)) → 1 / 4 ≤ errorProb p d₀ fun b => ∑ i, g i b) ∧
      ∀ n T : ℕ, n ≤ L ^ a → T + 1 ≤ L ^ a →
        ∃ (t : ℕ) (bit : Site D L → Record D L → F2), (t : ℝ) ≤ C * Real.log L ∧
          (∀ x, LocalBit t x (bit x)) ∧
          ∀ w : Finset (Fin n × Fault D L T) → ℝ, IsLocalStochastic w (fun _ => p) →
            ∀ program : ℕ → List F2 → Edge D L → F2,
              ∑ Φ with transcript (parityStep bit program Φ) n ≠
                transcript (idealStep d₀ program) n, w Φ ≤ ((L : ℝ) ^ a)⁻¹ := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast d₀.pos
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hq2 : (16 * Real.exp 1 * ((D : ℝ) + 1))⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hp2 : p ≤ 1 / 2 := hp.trans
    ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans hq2)
  obtain ⟨c, hc, L₁, hlow⟩ := exists_errorProb_ge_of_le_log hd hp0 hp2
  -- the term `exp(-Ω(L))` is smaller than any power
  have hev : ∀ᶠ L : ℕ in Filter.atTop, (L : ℝ) ^ (3 * a + D) / 2 ^ L ≤ 1 / 2 :=
    (tendsto_pow_const_div_const_pow_of_one_lt (3 * a + D)
      (one_lt_two (α := ℝ))).eventually_le_const (by norm_num)
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.1 hev
  refine ⟨c, 6 * (3 * (3 * a + D) + 1), hc, by positivity, max L₁ (max L₂ 3),
    fun L _ hL => ⟨fun t ht ι _ g hg => ?_, fun n T hn hT => ?_⟩⟩
  · refine le_trans ?_ (hlow L t ((le_max_left _ _).trans hL) ht hg)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
    have h1 : 1 ≤ √(L : ℝ) := Real.one_le_sqrt.2 hL1
    have h2 : Real.exp (-√(L : ℝ)) ≤ 1 / 2 := by
      calc Real.exp (-√(L : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
        _ ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
            have := Real.add_one_le_exp (1 : ℝ)
            linarith
    linarith
  · have hL3 : 3 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    have hL2 := hL₂ L ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    set ℓ := Nat.log 2 L + 1 with hℓ
    have hLℓ : L ≤ 2 ^ ℓ := (Nat.lt_pow_succ_log_self (by norm_num) L).le
    set k := a * ℓ + 1 with hk
    set M := n * ((T + 1) * L ^ D) with hM
    have hMle : M ≤ L ^ (2 * a + D) := by
      calc M ≤ L ^ a * (L ^ a * L ^ D) := by rw [hM]; gcongr
        _ = L ^ (2 * a + D) := by ring
    set R := Nat.clog 2 M + k with hR
    have hRle : R ≤ (3 * a + D) * ℓ + 1 := by
      have h1 : Nat.clog 2 M ≤ (2 * a + D) * ℓ := by
        refine Nat.clog_le_of_le_pow (hMle.trans ?_)
        rw [mul_comm (2 * a + D) ℓ, pow_mul]
        exact Nat.pow_le_pow_left hLℓ _
      calc R ≤ (2 * a + D) * ℓ + (a * ℓ + 1) := Nat.add_le_add_right h1 _
        _ = _ := by ring
    refine ⟨6 * R, windowBit d₀ T R, ?_, windowBit_local d₀ T R, fun w hw program => ?_⟩
    · have hlog1 : 1 ≤ Real.log L := by
        rw [Real.le_log_iff_exp_le hL0]
        have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL3
        exact Real.exp_one_lt_d9.le.trans (by linarith)
      have h1 : (Nat.log 2 L : ℝ) ≤ 2 * Real.log L := by
        have h2 : (2 : ℝ) ^ Nat.log 2 L ≤ L := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have h3 := Real.log_le_log (by positivity) h2
        rw [Real.log_pow] at h3
        have h4 := Real.log_two_gt_d9
        have h5 : (0 : ℝ) ≤ Nat.log 2 L := Nat.cast_nonneg _
        nlinarith
      have h2 : (ℓ : ℝ) ≤ 3 * Real.log L := by rw [hℓ]; push_cast; linarith
      have h3 : (R : ℝ) ≤ (3 * a + D) * ℓ + 1 := by exact_mod_cast hRle
      have h4 : ((3 : ℝ) * a + D) * ℓ ≤ (3 * a + D) * (3 * Real.log L) := by gcongr
      push_cast
      nlinarith
    · have h1 := prob_transcript_ne_log_le (T := T) d₀ (by omega : 2 ≤ L) (k := k) (n := n)
        (by omega) hw hp0.le hp program
      simp only [parityStep_windowBit]
      refine h1.trans ?_
      have hLa : (0 : ℝ) < (L : ℝ) ^ a := by positivity
      have h2 : (n : ℝ) * (((T : ℝ) + 1) * (L : ℝ) ^ D) * (1 / 2) ^ L ≤ ((L : ℝ) ^ a)⁻¹ / 2 := by
        have h3 : (n : ℝ) * (((T : ℝ) + 1) * (L : ℝ) ^ D) ≤ (L : ℝ) ^ (2 * a + D) := by
          exact_mod_cast hMle
        have h4 : (L : ℝ) ^ (2 * a + D) * (1 / 2) ^ L * (L : ℝ) ^ a ≤ 1 / 2 := by
          calc _ = (L : ℝ) ^ (3 * a + D) / 2 ^ L := by
                rw [one_div, inv_pow, div_eq_mul_inv]; ring
            _ ≤ _ := hL2
        calc _ ≤ (L : ℝ) ^ (2 * a + D) * (1 / 2) ^ L := by gcongr
          _ ≤ 1 / 2 / (L : ℝ) ^ a := (le_div_iff₀ hLa).2 h4
          _ = _ := by rw [div_div, mul_comm, ← div_div, one_div]
      have h5 : ((1 : ℝ) / 2) ^ k ≤ ((L : ℝ) ^ a)⁻¹ / 2 := by
        have h6 : (L : ℝ) ^ a ≤ 2 ^ (a * ℓ) := by
          have : L ^ a ≤ 2 ^ (a * ℓ) := by
            rw [mul_comm a ℓ, pow_mul]; exact Nat.pow_le_pow_left hLℓ a
          exact_mod_cast this
        rw [hk, pow_succ, one_div, inv_pow, ← one_div (2 : ℝ), mul_one_div]
        gcongr
      linarith

end LocalDecoder.Reaction
