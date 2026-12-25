/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.SlicedRounds

/-!
# The postselected bound when the ideal rounds erase the wrong logical states

`SlicedRounds.sliced_bound` (**the erasure bound**). The rounds and their noise are as
follows.

* **Ideal rounds.** Each ideal accepted round is diagonal in a fixed logical basis: it acts
  on the slice `i` by a graded operator `S r i`.
  * On the slice `i₀` of the ideal logical state it is a good round (`IsGood`).
  * On every other slice it is killed (`Killed`). This is how a cultivation check acts on
    the magic state and on the state orthogonal to it.
* **Noise.** Each round carries a bad part `B r` (`BadBound`, with fault distance `d`). The
  noise is memoryless and coherent; probabilities are not used.

The input is `e₀ ⊗ ψ`, with `ψ` along `i₀`. After any number `M` of rounds, the `ℓ¹` sum of
the sector norms of the components orthogonal to `i₀` is at most
`(192/35) ν (τ + 2) (16 η)^τ` times the no-syndrome norm of the output, with `τ = ⌈d/2⌉`.

**Compared with `MemorylessPostselection.memoryless_bound`.**
* There is no factor `M` and no condition on `M`. Wrong logical states made in early rounds
  are erased by the later rounds and do not accumulate.
* There is no projective contraction: the proof is a single induction on block-norm
  estimates. It shows that the `i₀` slice stays in the graded cone, the other slices stay
  graded at `3/5` of its no-syndrome norm, and that norm decays at most by `23/25` per round.

**What is not proved.**
* The exponent is `⌈d/2⌉`, not `d`, because the `ℓ¹` sum includes junk sectors of weight
  about `d/2`.
* The no-syndrome component alone, the accepted wrong logical state after a final ideal
  syndrome measurement, should be of order `η^d`. That bound is not proved here.

Source: `docs/research/memoryless_postselection.md` (Lemmas 1 and 4) and
`docs/research/cultivation_coherent_circuit.md` (§0, the erasure by the check, and §3,
item E1).
-/

open Finset GradedCone GradedContraction GradedLeakage MemorylessPostselection

namespace SlicedRounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ w, NormedAddCommGroup (V w)] [∀ w, NormedSpace ℂ (V w)] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem act_add_ops {E : ι → Type*} [∀ w, NormedAddCommGroup (E w)] [∀ w, NormedSpace ℂ (E w)]
    (A B : ∀ w' w : ι, E w →L[ℂ] E w') (x : ∀ w, E w) :
    act (fun w' w => A w' w + B w' w) x = act A x + act B x := by
  funext w'; simp [act, sum_add_distrib]

omit [DecidableEq ι] [DecidableEq κ] in
theorem act_apply_sliceR (S : κ → ∀ w' w : ι, V w →L[ℂ] V w')
    (x : ∀ w, PiLp 2 (fun _ : κ => V w)) (w' : ι) (i : κ) :
    act (sliceR S) x w' i = ∑ w, S i w' w (x w i) := by
  simp only [act]
  rw [← PiLp.proj_apply (𝕜 := ℂ) (β := fun _ : κ => V w'), map_sum]
  rfl

omit [DecidableEq ι] in
/-- The `i₀` slice of a slice-diagonal round runs by `S i₀`. -/
theorem pv_act_sliceR (i₀ : κ) (S : κ → ∀ w' w : ι, V w →L[ℂ] V w')
    (x : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    pv i₀ (act (sliceR S) x) = act (sliceR fun _ => S i₀) (pv i₀ x) := by
  funext w'; ext i
  simp only [pv, PiLp.toLp_apply]
  rw [act_apply_sliceR, act_apply_sliceR]
  split_ifs with h
  · subst h; simp [pv]
  · simp [pv, h]

omit [DecidableEq ι] in
/-- The other slices run by `S` with the `i₀` slice set to zero. -/
theorem qv_act_sliceR (i₀ : κ) (S : κ → ∀ w' w : ι, V w →L[ℂ] V w')
    (x : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    qv i₀ (act (sliceR S) x) = act (sliceR (Function.update S i₀ 0)) (qv i₀ x) := by
  funext w'; ext i
  simp only [qv, PiLp.toLp_apply]
  rw [act_apply_sliceR, act_apply_sliceR]
  split_ifs with h
  · subst h; simp
  · simp [qv, h]

omit [DecidableEq ι] [DecidableEq κ] in
/-- A row of a round on a graded vector: the diagonal term and the off-diagonal sum. -/
theorem row_le {E : ι → Type*} [∀ w, NormedAddCommGroup (E w)] [∀ w, NormedSpace ℂ (E w)]
    {wt : ι → ℕ} (hwt : Function.Injective wt) {η X : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 32)
    (hX : 0 ≤ X) {A : ∀ w' w : ι, E w →L[ℂ] E w'}
    (hoff : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ 1 * η ^ Nat.dist (wt w) (wt w')) {x : ∀ w, E w}
    (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * X) (w' : ι) :
    ‖act A x w'‖ ≤ ‖A w' w'‖ * ‖x w'‖ + (8 * η) ^ wt w' * X * (1 / 7 + 1 / 127) := by
  classical
  rw [act, ← add_sum_erase _ _ (mem_univ w')]
  refine (norm_add_le _ _).trans (add_le_add ((A w' w').le_opNorm _) ?_)
  have := norm_offdiag_le hwt hη0 hη zero_le_one hX hoff hx w'
  linarith

/-- **The erasure bound.** -/
theorem sliced_bound {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀} {coord : V w₀ →L[ℂ] ℂ}
    (hs : Setting wt w₀ η ρ e₀ coord) (hρ0 : 0 ≤ ρ) (i₀ : κ)
    {S : ℕ → κ → ∀ w' w : ι, V w →L[ℂ] V w'} (hS : ∀ r, IsGood wt w₀ η ρ (S r i₀))
    (hK : ∀ r i, i ≠ i₀ → Killed wt η ρ (S r i)) {ν : ℝ} {d : ℕ} {E : ι → ι → ℕ}
    {B : ℕ → ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : ∀ r, BadBound wt η ν d E (B r)) {ψ : PiLp 2 (fun _ : κ => V w₀)}
    (hψ0 : ∀ i, i ≠ i₀ → ψ i = 0) (M : ℕ) :
    l1 (qv i₀ (run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ))) ≤
      192 / 35 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2) *
        ‖run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ) w₀‖ := by
  have hη0 := hs.η0
  have hη1 := hs.η1
  have hρ1 := hs.ρ1
  set τ := (d + 1) / 2
  set β := 16 / 5 * ν * ((τ : ℝ) + 2) * (16 * η) ^ τ
  have hν0 := (hB 0).ν0
  have hβ : 0 ≤ β := by positivity
  set x := fun n => run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 n (single ψ)
  have hxs : ∀ n, x (n + 1) = act (sliceR (S n)) (x n) + act (B n) (x n) := fun n => by
    simp only [x, run_succ_right, zero_add, act_add_ops]
  -- block bounds
  have hBoff : ∀ r w' w, w' ≠ w → ‖B r w' w‖ ≤ 1 * η ^ Nat.dist (wt w) (wt w') :=
    fun r w' w _ => by
      rw [one_mul]
      refine ((hB r).norm_le w' w).trans ?_
      refine (mul_le_of_le_one_left (pow_nonneg hη0 _) (hB r).ν1).trans ?_
      exact pow_le_pow_of_le_one hη0 (by linarith) ((hB r).dist_le w w')
  have hBdiag : ∀ r w, ‖B r w w‖ ≤ η := fun r w => by
    refine ((hB r).norm_le w w).trans ?_
    refine (mul_le_of_le_one_left (pow_nonneg hη0 _) (hB r).ν1).trans ?_
    exact (pow_le_pow_of_le_one hη0 (by linarith) ((hB r).one_le w w)).trans_eq (pow_one η)
  have hGoff : ∀ r w' w, w' ≠ w →
      ‖sliceR (fun _ : κ => S r i₀) w' w‖ ≤ 1 * η ^ Nat.dist (wt w) (wt w') :=
    fun r w' w h => by
      rw [one_mul]; exact norm_sliceOp_le _ (pow_nonneg hη0 _) fun _ => (hS r).off w' w h
  have hKr : ∀ r, Killed wt η ρ (sliceR (Function.update (S r) i₀ 0)) := fun r =>
    Killed.sliceR hη0 hρ0 fun i => by
      by_cases h : i = i₀
      · subst h
        exact ⟨fun _ _ _ => by simp [pow_nonneg hη0], fun _ => by simp [hρ0]⟩
      · rw [Function.update_of_ne h]; exact hK r i h
  -- the joint invariant
  set Y := fun n => ‖pv i₀ (x n) w₀‖
  have inv : ∀ n, (∀ w, ‖pv i₀ (x n) w‖ ≤ (8 * η) ^ wt w * Y n) ∧
      (∀ w, ‖qv i₀ (x n) w‖ ≤ (8 * η) ^ wt w * (3 / 5 * Y n)) ∧
      l1 (qv i₀ (x n)) ≤ 12 / 7 * β * Y n := by
    intro n
    induction n with
    | zero =>
      have hq : qv i₀ (x 0) = 0 := by
        funext w; ext i
        simp only [x, run, qv, single, PiLp.toLp_apply, Pi.zero_apply, PiLp.zero_apply]
        split_ifs with hi
        · rfl
        · by_cases hw : w = w₀
          · subst hw; simp [hψ0 i hi]
          · simp [Pi.single_eq_of_ne hw]
      refine ⟨fun w => ?_, fun w => ?_, ?_⟩
      · by_cases hw : w = w₀
        · subst hw; simp [hs.wt₀, Y]
        · have : pv i₀ (x 0) w = 0 := by
            ext i; simp [x, run, pv, single, Pi.single_eq_of_ne hw]
          rw [this, norm_zero]; positivity
      · rw [hq]; simp only [Pi.zero_apply, norm_zero]; positivity
      · rw [hq]; simp only [l1, Pi.zero_apply, norm_zero, sum_const_zero]; positivity
    | succ n ih =>
      obtain ⟨hp, hq, hl⟩ := ih
      set p := pv i₀ (x n)
      set q := qv i₀ (x n)
      have hY0 : 0 ≤ Y n := norm_nonneg _
      have hx : ∀ w, ‖x n w‖ ≤ (8 * η) ^ wt w * (8 / 5 * Y n) := fun w => by
        rw [← pv_add_qv i₀ (x n)]
        refine (norm_add_le _ _).trans ?_
        linarith [hp w, hq w]
      have hX0 : 0 ≤ 8 / 5 * Y n := by positivity
      have hp' : pv i₀ (x (n + 1)) =
          act (sliceR fun _ => S n i₀) p + pv i₀ (act (B n) (x n)) := by
        rw [hxs, pv_add, pv_act_sliceR]
      have hq' : qv i₀ (x (n + 1)) =
          act (sliceR (Function.update (S n) i₀ 0)) q + qv i₀ (act (B n) (x n)) := by
        rw [hxs, qv_add, qv_act_sliceR]
      -- the rows of the bad part
      have hBrow : ∀ w', ‖act (B n) (x n) w'‖ ≤
          (8 * η) ^ wt w' * (8 / 5 * Y n) * (η + (1 / 7 + 1 / 127)) := fun w' => by
        have := row_le hs.inj hη0 hη1 hX0 (hBoff n) hx w'
        have h1 := mul_le_mul (hBdiag n w') (hx w') (norm_nonneg _) hη0
        nlinarith
      have hB0 : ‖act (B n) (x n) w₀‖ ≤ 8 / 5 * Y n * (η + 1 / 127) := by
        rw [act, ← add_sum_erase _ _ (mem_univ w₀)]
        have h1 := norm_offdiag_zero_le hs.inj hs.wt₀ hη0 hη1 zero_le_one hX0 (hBoff n) hx
        have h2 := mul_le_mul (hBdiag n w₀) (hx w₀) (norm_nonneg _) hη0
        rw [hs.wt₀, pow_zero, one_mul] at h2
        have := norm_add_le (B n w₀ w₀ (x n w₀)) (∑ w ∈ univ.erase w₀, B n w₀ w (x n w))
        have h3 := (B n w₀ w₀).le_opNorm (x n w₀)
        nlinarith
      -- the no-syndrome norm decays by at most `23/25`
      have hgood0 : Y n - Y n / 127 ≤ ‖act (sliceR fun _ => S n i₀) p w₀‖ := by
        rw [act, ← add_sum_erase _ _ (mem_univ w₀)]
        have hid : sliceR (fun _ : κ => S n i₀) w₀ w₀ (p w₀) = p w₀ := by
          ext i; simp [sliceR, sliceOp_apply, (hS n).diag0]
        rw [hid]
        have h1 := norm_offdiag_zero_le hs.inj hs.wt₀ hη0 hη1 zero_le_one hY0 (hGoff n) hp
        have := norm_sub_norm_le (p w₀) (-∑ w ∈ univ.erase w₀,
          sliceR (fun _ : κ => S n i₀) w₀ w (p w))
        rw [sub_neg_eq_add, norm_neg] at this
        linarith
      have hYn : 23 / 25 * Y n ≤ Y (n + 1) := by
        change _ ≤ ‖pv i₀ (x (n + 1)) w₀‖
        rw [hp', Pi.add_apply]
        have h1 := norm_sub_norm_le (act (sliceR fun _ => S n i₀) p w₀)
          (-pv i₀ (act (B n) (x n)) w₀)
        rw [sub_neg_eq_add, norm_neg] at h1
        have h2 := (norm_pv_le i₀ (act (B n) (x n)) w₀).trans hB0
        nlinarith
      have hY1 : 0 ≤ Y (n + 1) := norm_nonneg _
      refine ⟨fun w' => ?_, fun w' => ?_, ?_⟩
      · by_cases hw : w' = w₀
        · subst hw; rw [hs.wt₀, pow_zero, one_mul]
        · rw [hp', Pi.add_apply]
          refine (norm_add_le _ _).trans ?_
          have h1 := row_le hs.inj hη0 hη1 hY0 (hGoff n) hp w'
          have h2 : ‖sliceR (fun _ : κ => S n i₀) w' w'‖ ≤ ρ :=
            norm_sliceOp_le _ hρ0 fun _ => (hS n).diag w' hw
          have h3 := mul_le_mul h2 (hp w') (norm_nonneg _) hρ0
          have h4 := (norm_pv_le i₀ (act (B n) (x n)) w').trans (hBrow w')
          have hpow : 0 ≤ (8 * η) ^ wt w' := by positivity
          have key : ρ + (1 / 7 + 1 / 127) + 8 / 5 * (η + (1 / 7 + 1 / 127)) ≤ 23 / 25 := by
            linarith
          set P := (8 * η) ^ wt w'
          calc _ ≤ (‖sliceR (fun _ : κ => S n i₀) w' w'‖ * ‖p w'‖ +
                P * Y n * (1 / 7 + 1 / 127)) + P * (8 / 5 * Y n) * (η + (1 / 7 + 1 / 127)) :=
                add_le_add h1 h4
            _ ≤ ρ * (P * Y n) + P * Y n * (1 / 7 + 1 / 127) +
                P * (8 / 5 * Y n) * (η + (1 / 7 + 1 / 127)) := by linarith
            _ = P * (Y n * (ρ + (1 / 7 + 1 / 127) + 8 / 5 * (η + (1 / 7 + 1 / 127)))) := by ring
            _ ≤ P * (Y n * (23 / 25)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hY0) hpow
            _ ≤ P * Y (n + 1) := mul_le_mul_of_nonneg_left (by linarith) hpow
      · rw [hq', Pi.add_apply]
        refine (norm_add_le _ _).trans ?_
        have hY3 : 0 ≤ 3 / 5 * Y n := by positivity
        have h1 := row_le hs.inj hη0 hη1 hY3 (fun w' w h => by
          rw [one_mul]; exact (hKr n).off w' w h) hq w'
        have h3 := mul_le_mul ((hKr n).diag w') (hq w') (norm_nonneg _) hρ0
        have h4 := (norm_qv_le i₀ (act (B n) (x n)) w').trans (hBrow w')
        have hpow : 0 ≤ (8 * η) ^ wt w' := by positivity
        have key : 3 / 5 * ρ + 3 / 5 * (1 / 7 + 1 / 127) + 8 / 5 * (η + (1 / 7 + 1 / 127)) ≤
            3 / 5 * (23 / 25) := by linarith
        set P := (8 * η) ^ wt w'
        calc _ ≤ (‖sliceR (Function.update (S n) i₀ 0) w' w'‖ * ‖q w'‖ +
              P * (3 / 5 * Y n) * (1 / 7 + 1 / 127)) +
              P * (8 / 5 * Y n) * (η + (1 / 7 + 1 / 127)) := add_le_add h1 h4
          _ ≤ ρ * (P * (3 / 5 * Y n)) + P * (3 / 5 * Y n) * (1 / 7 + 1 / 127) +
              P * (8 / 5 * Y n) * (η + (1 / 7 + 1 / 127)) := by linarith
          _ = P * (Y n * (3 / 5 * ρ + 3 / 5 * (1 / 7 + 1 / 127) +
              8 / 5 * (η + (1 / 7 + 1 / 127)))) := by ring
          _ ≤ P * (Y n * (3 / 5 * (23 / 25))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hY0) hpow
          _ ≤ P * (3 / 5 * Y (n + 1)) := mul_le_mul_of_nonneg_left (by linarith) hpow
      · -- the `ℓ¹` recurrence
        have hdecay : l1 (act (sliceR (Function.update (S n) i₀ 0)) q) ≤ 1 / 3 * l1 q :=
          l1_act_le_of_killed hs.inj hη0 hη1 hρ1 (hKr n).off (hKr n).diag q
        have hbad : l1 (qv i₀ (act (B n) (x n))) ≤ β * Y n := by
          have hs0 : 0 ≤ 16 * η := by linarith
          calc l1 (qv i₀ (act (B n) (x n))) ≤ ∑ w, 2 * ν * (8 / 5 * Y n) * (16 * η) ^
                max τ (wt w) := sum_le_sum fun w _ => by
                  refine (norm_qv_le _ _ _).trans ((norm_bad_le hs (hB n) hX0 hx w).trans ?_)
                  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 (by linarith)
                    ?_) (by positivity)
                  omega
            _ = 2 * ν * (8 / 5 * Y n) * ∑ w, (16 * η) ^ max τ (wt w) := by rw [mul_sum]
            _ ≤ 2 * ν * (8 / 5 * Y n) * ((τ + 2) * (16 * η) ^ τ) :=
                mul_le_mul_of_nonneg_left (sum_pow_max_le hs.inj hs0 (by linarith) τ)
                  (by positivity)
            _ = β * Y n := by simp only [β]; ring
        rw [hq']
        refine (l1_add _ _).trans ?_
        nlinarith
  obtain ⟨-, -, hl⟩ := inv M
  have hYx : Y M ≤ ‖x M w₀‖ := norm_pv_le i₀ (x M) w₀
  calc l1 (qv i₀ (x M)) ≤ 12 / 7 * β * Y M := hl
    _ ≤ 12 / 7 * β * ‖x M w₀‖ := mul_le_mul_of_nonneg_left hYx (by positivity)
    _ = _ := by simp only [β]; ring

end SlicedRounds
