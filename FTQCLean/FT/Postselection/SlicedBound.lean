/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.SlicedRounds

/-!
# The postselected bound when the ideal rounds erase the wrong logical states

`SlicedRounds.sliced_bound` and `SlicedRounds.sliced_bound_code` (**the erasure bounds**).
The rounds and their noise are as follows.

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

**The no-syndrome sector** (`SlicedRounds.sliced_bound_code`). In the sector `w₀` (read off
directly; one may interpret this as postselecting on a trivial final syndrome, but nothing is
measured in the statement), the wrong logical amplitude is at most `(256/25) ν (d + 2) (16 η)^d`
times the norm of the sector, with the full fault distance `d` and again no factor `M`. The proof
tracks the erased slices in the leakage norm `Σ_w (4η)^{wt w} ‖·‖`. A killed round contracts
that norm by `ρ + 1/3 + 1/255`. A wrong component made at junk weight `w` costs `η^{d - w}`,
and bringing it back to the code sector costs `(4η)^w`.

**Instances and what is not proved.** `RepetitionCheck.repetition_check_bound` is an instance,
but a degenerate one: its killed slices are exactly `0`, so it does not exercise the
contraction of killed slices. An instance for a cultivation check still needs the frame action
of the check (E3 of the note) and a model of its round.

Source: `docs/research/postselection/memoryless_postselection.md` (Lemmas 1 and 4) and
`docs/research/postselection/cultivation_coherent_circuit.md` (§0, the erasure by the check; §3,
items E1 and E2; §8).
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

omit [DecidableEq ι] [DecidableEq κ] in
/-- **A killed round contracts the leakage norm** `Σ_w (4η)^{wt w} ‖z_w‖` by
`ρ + 1/3 + 1/255`. -/
theorem leak_act_le_of_killed {E : ι → Type*} [∀ w, NormedAddCommGroup (E w)]
    [∀ w, NormedSpace ℂ (E w)] {wt : ι → ℕ} (hwt : Function.Injective wt) {η ρ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 32) {A : ∀ w' w : ι, E w →L[ℂ] E w'}
    (hoff : ∀ w' w, w' ≠ w → ‖A w' w‖ ≤ η ^ Nat.dist (wt w) (wt w'))
    (hdiag : ∀ w, ‖A w w‖ ≤ ρ) (x : ∀ w, E w) :
    ∑ w', (4 * η) ^ wt w' * ‖act A x w'‖ ≤
      (ρ + 1 / 3 + 1 / 255) * ∑ w, (4 * η) ^ wt w * ‖x w‖ := by
  classical
  have h4 : 0 ≤ 4 * η := by linarith
  have hcol : ∀ w, ∑ w', (4 * η) ^ wt w' * ‖A w' w‖ ≤ (4 * η) ^ wt w * (ρ + 1 / 3 + 1 / 255) :=
    fun w => by
      rw [← add_sum_erase _ _ (mem_univ w)]
      set g : ι → ℝ := fun w' => (if wt w' < wt w then (1 / 4 : ℝ) ^ (wt w - wt w') else 0) +
        (if wt w < wt w' then (1 / 256 : ℝ) ^ (wt w' - wt w) else 0)
      have hg := sum_two_sided hwt (by norm_num) (by norm_num) (by norm_num) (by norm_num) w g
        fun _ _ => le_rfl
      have hterm : ∀ w' ∈ univ.erase w, (4 * η) ^ wt w' * ‖A w' w‖ ≤ (4 * η) ^ wt w * g w' :=
        fun w' hw' => by
          have hne : w' ≠ w := (mem_erase.1 hw').1
          have hwne : wt w' ≠ wt w := fun h => hne (hwt h)
          refine (mul_le_mul_of_nonneg_left (hoff w' w hne) (pow_nonneg h4 _)).trans
            ((col_term_le hη0 hη1 (wt w) (wt w')).trans_eq ?_)
          simp only [g]; split_ifs <;> first | omega | ring
      have h1 := sum_le_sum hterm
      rw [← mul_sum] at h1
      have hg' : ∑ w' ∈ univ.erase w, g w' ≤ 1 / 3 + 1 / 255 := hg.trans (le_of_eq (by norm_num))
      have h5 := mul_le_mul_of_nonneg_left hg' (pow_nonneg h4 (wt w))
      have h3 := mul_le_mul_of_nonneg_left (hdiag w) (pow_nonneg h4 (wt w))
      linarith
  calc ∑ w', (4 * η) ^ wt w' * ‖act A x w'‖ ≤ ∑ w', ∑ w, (4 * η) ^ wt w' * ‖A w' w‖ * ‖x w‖ :=
        sum_le_sum fun w' _ => by
          calc (4 * η) ^ wt w' * ‖act A x w'‖ ≤ (4 * η) ^ wt w' * ∑ w, ‖A w' w‖ * ‖x w‖ :=
                mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
                  (sum_le_sum fun w _ => (A w' w).le_opNorm _)) (pow_nonneg h4 _)
            _ = _ := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ = ∑ w, (∑ w', (4 * η) ^ wt w' * ‖A w' w‖) * ‖x w‖ := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ ≤ ∑ w, (4 * η) ^ wt w * (ρ + 1 / 3 + 1 / 255) * ‖x w‖ :=
        sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hcol w) (norm_nonneg _)
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun w _ => by ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
/-- The blocks of a bad part are at most `η ^ dist` and at most `η`. -/
theorem bad_blocks {wt : ι → ℕ} {η ν : ℝ} {d : ℕ} {E : ι → ι → ℕ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 32)
    {B : ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : BadBound wt η ν d E B) (w' w : ι) :
    ‖B w' w‖ ≤ η ^ Nat.dist (wt w) (wt w') ∧ ‖B w' w‖ ≤ η := by
  have h := (hB.norm_le w' w).trans (mul_le_of_le_one_left (pow_nonneg hη0 _) hB.ν1)
  exact ⟨h.trans (pow_le_pow_of_le_one hη0 (by linarith) (hB.dist_le w w')),
    h.trans ((pow_le_pow_of_le_one hη0 (by linarith) (hB.one_le w w')).trans_eq (pow_one η))⟩

omit [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] [DecidableEq κ] in
theorem leakN_add (wt : ι → ℕ) {η : ℝ} (hη0 : 0 ≤ η) (X Y : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    leakN wt η (X + Y) ≤ leakN wt η X + leakN wt η Y := by
  rw [leakN, leakN, leakN, ← sum_add_distrib]
  exact sum_le_sum fun w _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (by linarith) _)

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The bad part of a round on a graded vector**, in the `ℓ¹` sum and the leakage norm
(Lemma 4 of the note, summed over sectors). -/
theorem bad_sums {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀} {coord : V w₀ →L[ℂ] ℂ}
    (hs : Setting wt w₀ η ρ e₀ coord) {ν : ℝ} {d : ℕ} {E : ι → ι → ℕ}
    {B : ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : BadBound wt η ν d E B) [DecidableEq κ] (i₀ : κ) {X : ℝ} (hX : 0 ≤ X)
    {x : ∀ w, PiLp 2 (fun _ : κ => V w)} (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * X) :
    l1 (qv i₀ (act B x)) ≤ 2 * ν * X * ((((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2)) ∧
      leakN wt η (qv i₀ (act B x)) ≤ 2 * ν * X * ((d + 2) * (16 * η) ^ d) := by
  have hη0 := hs.η0
  have hs0 : 0 ≤ 16 * η := by linarith
  have hs1 : 16 * η ≤ 1 / 2 := by linarith [hs.η1]
  have hc : 0 ≤ 2 * ν * X := mul_nonneg (mul_nonneg (by norm_num) hB.ν0) hX
  have hb : ∀ w, ‖qv i₀ (act B x) w‖ ≤ 2 * ν * X * (16 * η) ^ max (d - wt w) (wt w) :=
    fun w => (norm_qv_le i₀ _ w).trans (norm_bad_le hs hB hX hx w)
  refine ⟨?_, ?_⟩
  · calc l1 (qv i₀ (act B x)) ≤ ∑ w, 2 * ν * X * (16 * η) ^ max ((d + 1) / 2) (wt w) :=
          sum_le_sum fun w _ => (hb w).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hs0 (by linarith) (by omega)) hc)
      _ = 2 * ν * X * ∑ w, (16 * η) ^ max ((d + 1) / 2) (wt w) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pow_max_le hs.inj hs0 hs1 _) hc
  · calc leakN wt η (qv i₀ (act B x)) ≤ ∑ w, 2 * ν * X * (16 * η) ^ max d (wt w) :=
          sum_le_sum fun w _ => by
            have e1 : (4 * η) ^ wt w ≤ (16 * η) ^ wt w :=
              pow_le_pow_left₀ (by linarith) (by linarith) _
            have e2 : (16 * η) ^ wt w * (16 * η) ^ max (d - wt w) (wt w) ≤
                (16 * η) ^ max d (wt w) := by
              rw [← pow_add]; exact pow_le_pow_of_le_one hs0 (by linarith) (by omega)
            calc (4 * η) ^ wt w * ‖qv i₀ (act B x) w‖
                ≤ (16 * η) ^ wt w * (2 * ν * X * (16 * η) ^ max (d - wt w) (wt w)) :=
                  mul_le_mul e1 (hb w) (norm_nonneg _) (pow_nonneg hs0 _)
              _ = 2 * ν * X * ((16 * η) ^ wt w * (16 * η) ^ max (d - wt w) (wt w)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left e2 hc
      _ = 2 * ν * X * ∑ w, (16 * η) ^ max d (wt w) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pow_max_le hs.inj hs0 hs1 d) hc

/-- **The erasure bounds**: the `ℓ¹` sum over all sectors, and the no-syndrome sector. -/
theorem sliced_bounds {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀} {coord : V w₀ →L[ℂ] ℂ}
    (hs : Setting wt w₀ η ρ e₀ coord) (hρ0 : 0 ≤ ρ) (i₀ : κ)
    {S : ℕ → κ → ∀ w' w : ι, V w →L[ℂ] V w'} (hS : ∀ r, IsGood wt w₀ η ρ (S r i₀))
    (hK : ∀ r i, i ≠ i₀ → Killed wt η ρ (S r i)) {ν : ℝ} {d : ℕ} {E : ι → ι → ℕ}
    {B : ℕ → ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : ∀ r, BadBound wt η ν d E (B r)) {ψ : PiLp 2 (fun _ : κ => V w₀)}
    (hψ0 : ∀ i, i ≠ i₀ → ψ i = 0) (M : ℕ) :
    l1 (qv i₀ (run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ))) ≤
      192 / 35 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2) *
        ‖run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ) w₀‖ ∧
    ‖qv i₀ (run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ)) w₀‖ ≤
      256 / 25 * ν * ((d : ℝ) + 2) * (16 * η) ^ d *
        ‖run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ) w₀‖ := by
  have hη0 := hs.η0
  have hη1 := hs.η1
  have hρ1 := hs.ρ1
  set τ := (d + 1) / 2
  set β := 16 / 5 * ν * ((τ : ℝ) + 2) * (16 * η) ^ τ
  have hν0 := (hB 0).ν0
  have hβ : 0 ≤ β := by positivity
  set β₂ := 16 / 5 * ν * ((d : ℝ) + 2) * (16 * η) ^ d
  have hβ₂ : 0 ≤ β₂ := by positivity
  set x := fun n => run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 n (single ψ)
  have hxs : ∀ n, x (n + 1) = act (sliceR (S n)) (x n) + act (B n) (x n) := fun n => by
    simp only [x, run_succ_right, zero_add, act_add_ops]
  -- block bounds
  have hBoff : ∀ r w' w, w' ≠ w → ‖B r w' w‖ ≤ 1 * η ^ Nat.dist (wt w) (wt w') :=
    fun r w' w _ => (bad_blocks hη0 hη1 (hB r) w' w).1.trans_eq (one_mul _).symm
  have hBdiag : ∀ r w, ‖B r w w‖ ≤ η := fun r w => (bad_blocks hη0 hη1 (hB r) w w).2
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
      l1 (qv i₀ (x n)) ≤ 12 / 7 * β * Y n ∧ leakN wt η (qv i₀ (x n)) ≤ 16 / 5 * β₂ * Y n := by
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
      refine ⟨fun w => ?_, fun w => ?_, ?_, ?_⟩
      · by_cases hw : w = w₀
        · subst hw; simp [hs.wt₀, Y]
        · have : pv i₀ (x 0) w = 0 := by
            ext i; simp [x, run, pv, single, Pi.single_eq_of_ne hw]
          rw [this, norm_zero]; positivity
      · rw [hq]; simp only [Pi.zero_apply, norm_zero]; positivity
      · rw [hq]; simp only [l1, Pi.zero_apply, norm_zero, sum_const_zero]; positivity
      · rw [hq]; simp only [leakN, Pi.zero_apply, norm_zero, mul_zero, sum_const_zero]
        positivity
    | succ n ih =>
      obtain ⟨hp, hq, hl, hN⟩ := ih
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
      refine ⟨fun w' => ?_, fun w' => ?_, ?_, ?_⟩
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
        have hbad : l1 (qv i₀ (act (B n) (x n))) ≤ β * Y n :=
          (bad_sums hs (hB n) i₀ hX0 hx).1.trans_eq (by simp only [β]; ring)
        rw [hq']
        refine (l1_add _ _).trans ?_
        nlinarith
      · -- the leakage-norm recurrence
        have hdecay : leakN wt η (act (sliceR (Function.update (S n) i₀ 0)) q) ≤
            (ρ + 1 / 3 + 1 / 255) * leakN wt η q :=
          leak_act_le_of_killed hs.inj hη0 hη1 (hKr n).off (hKr n).diag q
        have hbad : leakN wt η (qv i₀ (act (B n) (x n))) ≤ β₂ * Y n :=
          (bad_sums hs (hB n) i₀ hX0 hx).2.trans_eq (by simp only [β₂]; ring)
        have hadd := leakN_add wt hη0 (act (sliceR (Function.update (S n) i₀ 0)) q)
          (qv i₀ (act (B n) (x n)))
        rw [← hq'] at hadd
        have hk : ρ + 1 / 3 + 1 / 255 ≤ 1 / 4 + 1 / 3 + 1 / 255 := by linarith
        have hNq := hN
        calc _ ≤ _ := hadd
          _ ≤ (ρ + 1 / 3 + 1 / 255) * (16 / 5 * β₂ * Y n) + β₂ * Y n :=
              add_le_add (hdecay.trans (mul_le_mul_of_nonneg_left hNq (by linarith))) hbad
          _ ≤ (1 / 4 + 1 / 3 + 1 / 255) * (16 / 5 * β₂ * Y n) + β₂ * Y n := by
              have : 0 ≤ 16 / 5 * β₂ * Y n := by positivity
              nlinarith
          _ ≤ 16 / 5 * β₂ * (23 / 25 * Y n) := by nlinarith
          _ ≤ 16 / 5 * β₂ * Y (n + 1) := mul_le_mul_of_nonneg_left hYn (by positivity)
  obtain ⟨-, -, hl, hN⟩ := inv M
  have hYx : Y M ≤ ‖x M w₀‖ := norm_pv_le i₀ (x M) w₀
  refine ⟨?_, ?_⟩
  · calc l1 (qv i₀ (x M)) ≤ 12 / 7 * β * Y M := hl
      _ ≤ 12 / 7 * β * ‖x M w₀‖ := mul_le_mul_of_nonneg_left hYx (by positivity)
      _ = _ := by simp only [β]; ring
  · have h0 : ‖qv i₀ (x M) w₀‖ ≤ leakN wt η (qv i₀ (x M)) := by
      have := single_le_sum (f := fun w => (4 * η) ^ wt w * ‖qv i₀ (x M) w‖)
        (fun w _ => mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)) (mem_univ w₀)
      rw [hs.wt₀, pow_zero, one_mul] at this
      exact this
    calc ‖qv i₀ (x M) w₀‖ ≤ 16 / 5 * β₂ * Y M := h0.trans hN
      _ ≤ 16 / 5 * β₂ * ‖x M w₀‖ := mul_le_mul_of_nonneg_left hYx (by positivity)
      _ = _ := by simp only [β₂]; ring

/-- **The erasure bound, over all sectors**: the wrong logical states have `ℓ¹` size
`O((16η)^⌈d/2⌉)` relative to the no-syndrome norm, for any number of rounds. -/
theorem sliced_bound {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀} {coord : V w₀ →L[ℂ] ℂ}
    (hs : Setting wt w₀ η ρ e₀ coord) (hρ0 : 0 ≤ ρ) (i₀ : κ)
    {S : ℕ → κ → ∀ w' w : ι, V w →L[ℂ] V w'} (hS : ∀ r, IsGood wt w₀ η ρ (S r i₀))
    (hK : ∀ r i, i ≠ i₀ → Killed wt η ρ (S r i)) {ν : ℝ} {d : ℕ} {E : ι → ι → ℕ}
    {B : ℕ → ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : ∀ r, BadBound wt η ν d E (B r)) {ψ : PiLp 2 (fun _ : κ => V w₀)}
    (hψ0 : ∀ i, i ≠ i₀ → ψ i = 0) (M : ℕ) :
    l1 (qv i₀ (run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ))) ≤
      192 / 35 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2) *
        ‖run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ) w₀‖ :=
  (sliced_bounds hs hρ0 i₀ hS hK hB hψ0 M).1

/-- **The erasure bound in the no-syndrome sector**: reading off the sector `w₀` after `M`
rounds, `‖qv i₀ x_M w₀‖ ≤ (256/25) ν (d + 2) (16η)^d ‖x_M w₀‖`, for every `M`, with the full
fault distance `d`. This is a ratio of amplitude norms (ℓ² over the wrong slices), not a
probability; nothing is measured in the statement. The fields `coord_smul` and `norm_e₀` of
`Setting` are not used by this bound. -/
theorem sliced_bound_code {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀} {coord : V w₀ →L[ℂ] ℂ}
    (hs : Setting wt w₀ η ρ e₀ coord) (hρ0 : 0 ≤ ρ) (i₀ : κ)
    {S : ℕ → κ → ∀ w' w : ι, V w →L[ℂ] V w'} (hS : ∀ r, IsGood wt w₀ η ρ (S r i₀))
    (hK : ∀ r i, i ≠ i₀ → Killed wt η ρ (S r i)) {ν : ℝ} {d : ℕ} {E : ι → ι → ℕ}
    {B : ℕ → ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : ∀ r, BadBound wt η ν d E (B r)) {ψ : PiLp 2 (fun _ : κ => V w₀)}
    (hψ0 : ∀ i, i ≠ i₀ → ψ i = 0) (M : ℕ) :
    ‖qv i₀ (run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ)) w₀‖ ≤
      256 / 25 * ν * ((d : ℝ) + 2) * (16 * η) ^ d *
        ‖run (fun r w' w => sliceR (S r) w' w + B r w' w) 0 M (single ψ) w₀‖ :=
  (sliced_bounds hs hρ0 i₀ hS hK hB hψ0 M).2

end SlicedRounds
