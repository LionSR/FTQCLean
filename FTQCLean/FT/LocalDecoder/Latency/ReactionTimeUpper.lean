/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.LocalMemoryWindow
import FTQCLean.FT.Noise.Models.Pushforward
import FTQCLean.FT.LocalDecoder.Latency.ReactionTime

/-!
# Adaptive logical measurements with a logarithmic reaction time

A computation with `n` logical measurements in sequence. The block `i` of the toric code on
`(ℤ/L)^D` is kept for `T + 1` rounds with noisy measurements of the checks and then read out qubit
by qubit; which state it is in, that is, which cycle `c` the noiseless outcomes would be, may
depend on all outcomes announced before (`program`). The announced outcome is the winding number
of the corrected outcomes (`announce`). It is the sum over the edges of one plane of a bit that
depends on the measurements within distance `6R` only, by `Memory.windowCorrection_congr`, so it
has the form considered in the lower bound `Reaction.errorProb_ge`.

`prob_transcript_ne_le`: for local stochastic noise of rate `p ≤ q^10`, on all blocks together,
the sequence of announced outcomes differs from the one without noise with probability at most `n
(T+1) L^D (r^L + r^(R+1))`, for every adaptive program, with `r = 8 e (D+1) q ≤ 1/2`.

If the next step waits for the announcement, its block has to be kept for the reaction time, `6R`
rounds if signals cross one site per round and the parity is free. With `T = 6R` the computation
takes `n (6R + 1)` rounds, where `R = ⌈log₂ (n (T+1) L^D)⌉ + k` gives an error of at most `n (T+1)
L^D 2^(-L) + 2^(-k)` (`prob_transcript_ne_log_le`). By `Reaction.exists_errorProb_ge_of_le_log` a
reaction time below `c log L` is not possible in this model of free parities, and with
nearest-neighbour signals alone the time is at least `(L-2)/2`.

The upper bound is a union bound over the results of
`FTQCLean/FT/LocalDecoder/Latency/LocalMemoryWindow.lean`. The physical operations that a `T` gate
needs besides the measurement (preparation of the magic state, transversal gates, the Clifford
correction) are not modelled: the noise is local stochastic on a fixed set of locations, whatever
the program does.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Reaction

open Torus Memory

variable {D L T : ℕ} [NeZero L]

/-! ### The announced outcome -/

/-- The announced outcome of a block in the state `c` with the faults `z`: the winding number of the
outcomes `c + accum z T` after all corrections. -/
noncomputable def announce (d₀ : Fin D) (T R : ℕ) (c : Edge D L → F2) (z : Fault D L T → F2) : F2 :=
  flux d₀ 0 (c + accum z T + ∑ s : Fin (T + 1), windowCorrection D L T R (outcome z) s)

/-- The announced outcome is right for every state `c`, unless the memory fails. -/
theorem announce_eq (d₀ : Fin D) {R : ℕ} (c : Edge D L → F2) {z : Fault D L T → F2}
    (h : ¬ WindowFails D L T R z) : announce d₀ T R c z = flux d₀ 0 c := by
  have h1 := (not_not.1 h).2 d₀
  rw [announce, add_assoc, flux_add, h1, add_zero]

/-! ### Adaptive programs -/

/-- The outcomes announced in the first `n` steps, if step `i` with the earlier outcomes `h` has the
outcome `a i h`. -/
def transcript (a : ℕ → List F2 → F2) : ℕ → List F2
  | 0 => []
  | n + 1 => transcript a n ++ [a n (transcript a n)]

theorem transcript_congr {a a' : ℕ → List F2 → F2} {n : ℕ} (h : ∀ i < n, ∀ l, a i l = a' i l) :
    transcript a n = transcript a' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [transcript, transcript, ih fun i hi => h i (by omega), h n (by omega)]

/-- The faults in the block `i`. -/
def blockFaults {n : ℕ} (i : Fin n) (Φ : Finset (Fin n × Fault D L T)) : Finset (Fault D L T) :=
  labelSet (fun l => if l.1 = i then some l.2 else none) Φ

/-- The step `i` of the computation with noise. After the last block nothing is measured. -/
noncomputable def noisyStep (d₀ : Fin D) (T R : ℕ) {n : ℕ}
    (program : ℕ → List F2 → Edge D L → F2) (Φ : Finset (Fin n × Fault D L T)) (i : ℕ)
    (l : List F2) : F2 :=
  if h : i < n then announce d₀ T R (program i l) (F2.indicator (blockFaults ⟨i, h⟩ Φ)) else 0

/-- The step `i` of the computation without noise. -/
def idealStep (d₀ : Fin D) (program : ℕ → List F2 → Edge D L → F2) (i : ℕ) (l : List F2) : F2 :=
  flux d₀ 0 (program i l)

open Classical in
/-- **Adaptive logical measurements with local decoding.** For every program, the announced outcomes
of `n` steps in sequence differ from those of the noiseless computation with probability at most
`n (T+1) L^D (r^L + r^(R+1))`. -/
theorem prob_transcript_ne_le (d₀ : Fin D) (hL : 2 ≤ L) {R n : ℕ} (hR : 1 ≤ R)
    {w : Finset (Fin n × Fault D L T) → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 10) (hq : 16 * Real.exp 1 * (D + 1) * q ≤ 1)
    (program : ℕ → List F2 → Edge D L → F2) :
    ∑ Φ with transcript (noisyStep d₀ T R program Φ) n ≠ transcript (idealStep d₀ program) n, w Φ ≤
      n * ((T + 1) * (L : ℝ) ^ D *
        ((8 * Real.exp 1 * (D + 1) * q) ^ L + (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1))) := by
  have hD : 0 < D := d₀.pos
  set β := (T + 1) * (L : ℝ) ^ D *
    ((8 * Real.exp 1 * (D + 1) * q) ^ L + (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1))
  -- the noise on one block is local stochastic
  have hblock : ∀ i : Fin n, ∑ Φ with WindowFails D L T R (F2.indicator (blockFaults i Φ)),
      w Φ ≤ β := by
    intro i
    set lab : Fin n × Fault D L T → Option (Fault D L T) :=
      fun l => if l.1 = i then some l.2 else none with hlab
    have hrate : linkRate lab (fun _ => p) = fun _ => p := by
      funext e
      unfold linkRate
      refine (sum_congr (s₂ := {(i, e)}) ?_ fun _ _ => rfl).trans (sum_singleton _ _)
      ext ⟨j, e'⟩
      simp only [hlab, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
      by_cases hj : j = i <;> simp [hj]
    have h1 := h.pushWeight lab
    rw [hrate] at h1
    have h2 := prob_window_memory_fail_le hD hL hR h1 hp0 hq0 hpq hq
    rw [sum_pushWeight] at h2
    exact h2
  have hsub : (univ.filter fun Φ => transcript (noisyStep d₀ T R program Φ) n ≠
      transcript (idealStep d₀ program) n) ⊆
      univ.biUnion fun i : Fin n => univ.filter fun Φ => WindowFails D L T R
        (F2.indicator (blockFaults i Φ)) := by
    intro Φ hΦ
    by_contra hno
    refine (mem_filter.1 hΦ).2 (transcript_congr fun i hi l => ?_)
    rw [noisyStep, dite_eq_left hi, idealStep]
    refine announce_eq d₀ _ fun hf => hno ?_
    exact mem_biUnion.2 ⟨⟨i, hi⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, hf⟩⟩
  calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => h.nonneg Φ
    _ ≤ ∑ i : Fin n, ∑ Φ with WindowFails D L T R (F2.indicator (blockFaults i Φ)), w Φ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ h.nonneg
    _ ≤ ∑ _i : Fin n, β := sum_le_sum fun i _ => hblock i
    _ = n * β := by simp

open Classical in
/-- **Logarithmic reaction time suffices**: with `R = ⌈log₂ (n (T+1) L^D)⌉ + k` and noise of rate
`p ≤ (16 e (D+1))⁻¹⁰`, the outcomes are all right except with probability
`n (T+1) L^D 2^(-L) + 2^(-k)`. -/
theorem prob_transcript_ne_log_le (d₀ : Fin D) (hL : 2 ≤ L) {k n : ℕ} (hk : 1 ≤ k)
    {w : Finset (Fin n × Fault D L T) → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p ≤ ((16 * Real.exp 1 * (D + 1))⁻¹) ^ 10)
    (program : ℕ → List F2 → Edge D L → F2) :
    ∑ Φ with transcript
        (noisyStep d₀ T (Nat.clog 2 (n * ((T + 1) * L ^ D)) + k) program Φ) n ≠
          transcript (idealStep d₀ program) n, w Φ ≤
      n * ((T + 1) * (L : ℝ) ^ D) * (1 / 2) ^ L + (1 / 2) ^ k := by
  set M := Nat.clog 2 (n * ((T + 1) * L ^ D)) with hM
  have hpos : (0 : ℝ) < 16 * Real.exp 1 * (D + 1) := by positivity
  have h1 := prob_transcript_ne_le (R := M + k) d₀ hL (by omega) h hp0 (inv_nonneg.2 hpos.le) hp
    (mul_inv_cancel₀ hpos.ne').le program
  have h2 : 8 * Real.exp 1 * (D + 1) * (16 * Real.exp 1 * (D + 1))⁻¹ = 1 / 2 := by
    field_simp; norm_num
  rw [h2, ← mul_assoc, mul_add] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  have h4 : (n : ℝ) * (((T : ℝ) + 1) * (L : ℝ) ^ D) ≤ 2 ^ M := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (n * ((T + 1) * L ^ D))
  calc (n : ℝ) * (((T : ℝ) + 1) * (L : ℝ) ^ D) * (1 / 2) ^ (M + k + 1)
      ≤ 2 ^ M * (1 / 2) ^ (M + k + 1) := by gcongr
    _ = (2 * (1 / 2)) ^ M * ((1 / 2) ^ k * (1 / 2)) := by rw [mul_pow]; ring
    _ ≤ (1 / 2) ^ k := by
        rw [mul_one_div_cancel (two_ne_zero), one_pow, one_mul]
        exact mul_le_of_le_one_right (by positivity) (by norm_num)

end LocalDecoder.Reaction
