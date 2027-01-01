/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.GradedLeakage

/-!
# Postselected detection rounds under memoryless coherent noise: multiplicative control

The theorem of `docs/research/postselection/memoryless_postselection.md`, §1, in the interaction
picture. One postselected unit of `M` detection rounds acts on `𝒱 ⊗ L`, with `𝒱 = ⊕_w V w` the junk
(syndrome) space graded by fault-unit weight and `L = ℓ²(κ)` the logical space. Round `r` is
`A_r = S_r ⊗ 1 + B_r`, with `S_r` good (`GradedContraction.IsGood`) and `B_r` bad. The logical
unitaries are absorbed into `B_r`, so the ideal logical state is the basis vector `i₀`.

**Result** (`MemorylessPostselection.memoryless_bound`): the accepted output's component
orthogonal to the ideal logical state is at most `2 Σ` times its no-syndrome norm, for every `M`,
with no division by the acceptance probability.

## Scope (the instantiation's assumptions (A1)–(A3) of the note)

* **(A1)** Every round (or block of rounds) measures a complete generating set of the stabilizer.
* **(A2)** The round's logical circuit preserves the fault-unit weight: memory or detection
  rounds, single-block transversal single-qubit gates. No transversal `CNOT` between blocks.
* **(A3)** `d` is the round's fault distance `d_f` (record-blind word length in single-fault data
  errors, hooks included; flags do not raise it).
* One level, fixed local faults, no bath. This file proves the abstract theorem; the
  instantiation from circuits (§5, §9 of the note) is on paper.

## Lean constants

The note's constants are sharper; these are the ones checked here:
`γ₀ = 1/127`, `G = exp (2/63) ≤ 63/61`, `θ₂ = 1/3`, leak constant `1`,
`c₁ = (127/126)(63/61)`, and the bad-part bounds
`β₀ = ν (d+2) (8η)^d`, `β₁ = ν (d+2)² (8η)^d`, `β₂ = 2 ν (τ+2) (16η)^τ`, `τ = ⌈d/2⌉`.
-/

open Finset GradedCone GradedContraction GradedLeakage

namespace MemorylessPostselection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ w, NormedAddCommGroup (V w)] [∀ w, NormedSpace ℂ (V w)] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-! ### Weight sums for the bad parts (Lemma 4) -/

omit [DecidableEq ι] in
/-- `Σ_w s ^ max(m, wt w) ≤ (m + 2) s ^ m` for `0 ≤ s ≤ 1/2` and injective weights. -/
theorem sum_pow_max_le {wt : ι → ℕ} (hwt : Function.Injective wt) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1 / 2) (m : ℕ) : ∑ w, s ^ max m (wt w) ≤ (m + 2) * s ^ m := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun w => wt w < m)]
  have h1 : ∑ w ∈ univ.filter (fun w => wt w < m), s ^ max m (wt w) ≤ m * s ^ m := by
    have hcard : (univ.filter (fun w => wt w < m)).card ≤ m := by
      calc _ = ((univ.filter (fun w => wt w < m)).image wt).card :=
            (card_image_of_injective _ hwt).symm
        _ ≤ (range m).card := card_le_card fun k hk => by
            obtain ⟨w, hw, rfl⟩ := mem_image.1 hk; exact mem_range.2 (mem_filter.1 hw).2
        _ = m := card_range m
    calc _ = ∑ w ∈ univ.filter (fun w => wt w < m), s ^ m :=
          sum_congr rfl fun w hw => by rw [max_eq_left (mem_filter.1 hw).2.le]
      _ ≤ m * s ^ m := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hs0 _)
  have h2 : ∑ w ∈ univ.filter (fun w => ¬ wt w < m), s ^ max m (wt w) ≤ 2 * s ^ m := by
    have hgt := sum_gt_pow_le hwt hs0 (by linarith) m
    have heq : (univ.filter (fun w => wt w = m)).card ≤ 1 := card_le_one.2 fun a ha b hb =>
      hwt ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    rw [← sum_filter_add_sum_filter_not _ (fun w => wt w = m), filter_filter, filter_filter]
    have e1 : ∑ w ∈ univ.filter (fun w => ¬ wt w < m ∧ wt w = m), s ^ max m (wt w) ≤ s ^ m := by
      calc _ = ∑ w ∈ univ.filter (fun w => ¬ wt w < m ∧ wt w = m), s ^ m :=
            sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2.2, max_self]
        _ ≤ 1 * s ^ m := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs0 _)
            have hsub : univ.filter (fun w => ¬ wt w < m ∧ wt w = m) ⊆
                univ.filter (fun w => wt w = m) := fun w hw => by
              simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact hw.2
            exact_mod_cast (card_le_card hsub).trans heq
        _ = s ^ m := one_mul _
    have e2 : ∑ w ∈ univ.filter (fun w => ¬ wt w < m ∧ ¬ wt w = m), s ^ max m (wt w) ≤
        s ^ m * (s / (1 - s)) := by
      calc _ = ∑ w ∈ univ.filter (fun w => ¬ wt w < m ∧ ¬ wt w = m), s ^ m * s ^ (wt w - m) :=
            sum_congr rfl fun w hw => by
              have := (mem_filter.1 hw).2
              rw [max_eq_right (by omega), ← pow_add]; congr 1; omega
        _ ≤ s ^ m * ∑ w ∈ univ.filter (fun w => m < wt w), s ^ (wt w - m) := by
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
              (fun w hw => ?_) fun _ _ _ => pow_nonneg hs0 _) (pow_nonneg hs0 _)
            simp only [mem_filter, mem_univ, true_and] at hw ⊢; omega
        _ ≤ _ := mul_le_mul_of_nonneg_left hgt (pow_nonneg hs0 _)
    have : s / (1 - s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [pow_nonneg hs0 m]
  linarith

/-! ### Projections along the ideal logical state -/

/-- The component orthogonal to the ideal logical state `i₀`. -/
def qv (i₀ : κ) (X : ∀ w, PiLp 2 (fun _ : κ => V w)) : ∀ w, PiLp 2 (fun _ : κ => V w) :=
  fun w => WithLp.toLp 2 fun i => if i = i₀ then 0 else X w i

/-- The component along the ideal logical state `i₀`. -/
def pv (i₀ : κ) (X : ∀ w, PiLp 2 (fun _ : κ => V w)) : ∀ w, PiLp 2 (fun _ : κ => V w) :=
  fun w => WithLp.toLp 2 fun i => if i = i₀ then X w i else 0

omit [Fintype ι] [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] [Fintype κ] in
theorem pv_add_qv (i₀ : κ) (X : ∀ w, PiLp 2 (fun _ : κ => V w)) : pv i₀ X + qv i₀ X = X := by
  funext w; ext i; by_cases h : i = i₀ <;> simp [pv, qv, h]

omit [Fintype ι] [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] in
theorem norm_qv_le (i₀ : κ) (X : ∀ w, PiLp 2 (fun _ : κ => V w)) (w : ι) :
    ‖qv i₀ X w‖ ≤ ‖X w‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum fun i _ => by simp only [qv, PiLp.toLp_apply]; split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] in
theorem norm_pv_le (i₀ : κ) (X : ∀ w, PiLp 2 (fun _ : κ => V w)) (w : ι) :
    ‖pv i₀ X w‖ ≤ ‖X w‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact sum_le_sum fun i _ => by simp only [pv, PiLp.toLp_apply]; split_ifs <;> simp

omit [DecidableEq ι] [DecidableEq κ] in
theorem act_lift_apply (S : ∀ w' w : ι, V w →L[ℂ] V w') (X : ∀ w, PiLp 2 (fun _ : κ => V w))
    (w' : ι) (i : κ) : act (liftR S) X w' i = ∑ w, S w' w (X w i) :=
  congrFun (slice_act S X i) w'

omit [DecidableEq ι] in
theorem qv_act (i₀ : κ) (S : ∀ w' w : ι, V w →L[ℂ] V w') (X : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    qv i₀ (act (liftR S) X) = act (liftR S) (qv i₀ X) := by
  funext w'; ext i
  simp only [qv, PiLp.toLp_apply, act_lift_apply]
  by_cases h : i = i₀ <;> simp [h]

omit [DecidableEq ι] in
theorem pv_act (i₀ : κ) (S : ∀ w' w : ι, V w →L[ℂ] V w') (X : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    pv i₀ (act (liftR S) X) = act (liftR S) (pv i₀ X) := by
  funext w'; ext i
  simp only [pv, PiLp.toLp_apply, act_lift_apply]
  by_cases h : i = i₀ <;> simp [h]

omit [Fintype ι] [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] [Fintype κ] in
theorem qv_add (i₀ : κ) (X Y : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    qv i₀ (X + Y) = qv i₀ X + qv i₀ Y := by
  funext w; ext i; simp only [qv, Pi.add_apply, PiLp.toLp_apply, PiLp.add_apply]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] [Fintype κ] in
theorem pv_add (i₀ : κ) (X Y : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    pv i₀ (X + Y) = pv i₀ X + pv i₀ Y := by
  funext w; ext i; simp only [pv, Pi.add_apply, PiLp.toLp_apply, PiLp.add_apply]
  split_ifs <;> simp

/-! ### The Duhamel expansion -/

omit [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] in
theorem act_sum {E : ι → Type*} [∀ w, NormedAddCommGroup (E w)] [∀ w, NormedSpace ℂ (E w)]
    (A : ∀ w' w : ι, E w →L[ℂ] E w') (s : Finset ℕ) (f : ℕ → ∀ w, E w) :
    act A (∑ k ∈ s, f k) = ∑ k ∈ s, act A (f k) := by
  funext w'; simp only [act, Finset.sum_apply, map_sum]; rw [sum_comm]

omit [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] in
theorem run_succ_right {E : ι → Type*} [∀ w, NormedAddCommGroup (E w)]
    [∀ w, NormedSpace ℂ (E w)] (A : ℕ → ∀ w' w : ι, E w →L[ℂ] E w') (i m : ℕ) (y : ∀ w, E w) :
    run A i (m + 1) y = act (A (i + m)) (run A i m y) := by
  rw [run_steps, run, run]

omit [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] in
/-- **Duhamel.** If `z (n+1) = G_n z n + u n`, then
`z n = run G 0 n (z 0) + Σ_{k<n} run G (k+1) (n-(k+1)) (u k)`. -/
theorem duhamel {E : ι → Type*} [∀ w, NormedAddCommGroup (E w)] [∀ w, NormedSpace ℂ (E w)]
    (G : ℕ → ∀ w' w : ι, E w →L[ℂ] E w') (z u : ℕ → ∀ w, E w)
    (hz : ∀ n, z (n + 1) = act (G n) (z n) + u n) :
    ∀ n, z n = run G 0 n (z 0) + ∑ k ∈ range n, run G (k + 1) (n - (k + 1)) (u k)
  | 0 => by simp [run]
  | n + 1 => by
    rw [hz, duhamel G z u hz n, act_add, act_sum, run_succ_right, zero_add, sum_range_succ,
      Nat.sub_self, run, add_assoc]
    congr 1
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega, run_succ_right,
      show k + 1 + (n - (k + 1)) = n by omega]

/-! ### The theorem -/

variable {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀} {coord : V w₀ →L[ℂ] ℂ}

/-- The noisy round `S ⊗ 1 + B`. -/
noncomputable def noisy (S : ∀ w' w : ι, V w →L[ℂ] V w')
    (B : ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')) :
    ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w') :=
  fun w' w => liftR S w' w + B w' w

omit [DecidableEq ι] [DecidableEq κ] in
theorem act_noisy (S : ∀ w' w : ι, V w →L[ℂ] V w')
    (B : ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w'))
    (X : ∀ w, PiLp 2 (fun _ : κ => V w)) :
    act (noisy S B) X = act (liftR S) X + act B X := by
  funext w'; simp [act, noisy, sum_add_distrib]

/-- The hypotheses (B) on the bad parts, with the exponent `E w w'` of the note
(`max (d - wt w - wt w', |wt w - wt w'|, 1)` or larger). -/
structure BadBound (wt : ι → ℕ) (η ν : ℝ) (d : ℕ) (E : ι → ι → ℕ)
    (B : ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')) : Prop where
  ν0 : 0 ≤ ν
  ν1 : ν ≤ 1
  dist_le : ∀ w w', Nat.dist (wt w) (wt w') ≤ E w w'
  one_le : ∀ w w', 1 ≤ E w w'
  d_le : ∀ w w', d ≤ wt w + wt w' + E w w'
  norm_le : ∀ w' w, ‖B w' w‖ ≤ ν * η ^ E w w'



omit [DecidableEq ι] [DecidableEq κ] in
/-- **Lemma 4, per sector.** On a vector with graded bounds `X`, a bad part gives at sector `w'`
at most `2 ν X (16η) ^ max (d - wt w', wt w')`. -/
theorem norm_bad_le (hs : Setting wt w₀ η ρ e₀ coord) {ν : ℝ} {d : ℕ} {E : ι → ι → ℕ}
    {B : ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : BadBound wt η ν d E B) {X : ℝ} (hX : 0 ≤ X) {x : ∀ w, PiLp 2 (fun _ : κ => V w)}
    (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * X) (w' : ι) :
    ‖act B x w'‖ ≤ 2 * ν * X * (16 * η) ^ max (d - wt w') (wt w') := by
  have hη0 := hs.η0
  have hr0 : 0 ≤ 8 * η := by linarith
  have hr1 : 8 * η ≤ 1 := by linarith [hs.η1]
  set m := max (d - wt w') (wt w')
  have hterm : ∀ w, ‖B w' w (x w)‖ ≤ ν * X * (8 * η) ^ max m (wt w) := fun w => by
    have hE : max m (wt w) ≤ E w w' + wt w := by
      have := hB.d_le w w'; have := hB.dist_le w w'
      simp only [m, Nat.dist] at *; omega
    calc ‖B w' w (x w)‖ ≤ ν * η ^ E w w' * ((8 * η) ^ wt w * X) :=
          ((B w' w).le_opNorm _).trans (mul_le_mul (hB.norm_le w' w) (hx w) (norm_nonneg _)
            (mul_nonneg hB.ν0 (pow_nonneg hη0 _)))
      _ = ν * X * (η ^ E w w' * (8 * η) ^ wt w) := by ring
      _ ≤ ν * X * ((8 * η) ^ E w w' * (8 * η) ^ wt w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ hη0 (by linarith) _) (pow_nonneg hr0 _)) (mul_nonneg hB.ν0 hX)
      _ ≤ ν * X * (8 * η) ^ max m (wt w) := by
          rw [← pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hE)
            (mul_nonneg hB.ν0 hX)
  have hsum := sum_pow_max_le hs.inj hr0 (by linarith [hs.η1]) m
  have h2 : ((m : ℝ) + 2) * (8 * η) ^ m ≤ 2 * (16 * η) ^ m := by
    have key : ∀ n : ℕ, n + 2 ≤ 2 * 2 ^ n := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ]; omega
    have e : (16 * η) ^ m = 2 ^ m * (8 * η) ^ m := by rw [← mul_pow]; ring_nf
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast key m : ((m : ℝ) + 2) ≤ 2 * 2 ^ m)
      (pow_nonneg hr0 _)
  calc ‖act B x w'‖ ≤ ∑ w, ‖B w' w (x w)‖ := norm_sum_le _ _
    _ ≤ ∑ w, ν * X * (8 * η) ^ max m (wt w) := sum_le_sum fun w _ => hterm w
    _ = ν * X * ∑ w, (8 * η) ^ max m (wt w) := by rw [mul_sum]
    _ ≤ ν * X * (2 * (16 * η) ^ m) :=
        mul_le_mul_of_nonneg_left (hsum.trans h2) (mul_nonneg hB.ν0 hX)
    _ = _ := by ring


omit [DecidableEq κ] in
/-- **A bad part, propagated through good rounds** (Lemmas 3 and 4). For a sectorwise contraction
`P` (`qv` or `pv`) and `x` with graded bounds `X`, the term `run (S ⊗ 1) (P (B x))` has `ℓ¹` norm
at most `h X (a + 3⁻ʲ b)`, `a = 2ν(d+4)(16η)^d`, `b = 2ν(τ+2)(16η)^τ`, `τ = (d+1)/2`. -/
theorem l1_term_le (hs : Setting wt w₀ η ρ e₀ coord)
    {S : ℕ → ∀ w' w : ι, V w →L[ℂ] V w'} (hS : ∀ i, IsGood wt w₀ η ρ (S i)) {ν : ℝ} {d : ℕ}
    {E : ι → ι → ℕ} {B : ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : BadBound wt η ν d E B)
    {P : (∀ w, PiLp 2 (fun _ : κ => V w)) → ∀ w, PiLp 2 (fun _ : κ => V w)}
    (hP : ∀ Y w, ‖P Y w‖ ≤ ‖Y w‖) {X : ℝ} (hX : 0 ≤ X) {x : ∀ w, PiLp 2 (fun _ : κ => V w)}
    (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * X) (i j : ℕ) :
    l1 (run (fun r => liftR (S r)) i j (P (act B x))) ≤ ‖run S i j (e0v e₀) w₀‖ * X *
      (2 * ν * (d + 4) * (16 * η) ^ d +
        (1 / 3) ^ j * (2 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2))) := by
  have hη0 := hs.η0
  have hs0 : 0 ≤ 16 * η := by linarith
  have hs1 : 16 * η ≤ 1 / 2 := by linarith [hs.η1]
  have hc : 0 ≤ 2 * ν * X := mul_nonneg (mul_nonneg (by norm_num) hB.ν0) hX
  set y := P (act B x)
  have hy : ∀ w, ‖y w‖ ≤ 2 * ν * X * (16 * η) ^ max (d - wt w) (wt w) :=
    fun w => (hP _ w).trans (norm_bad_le hs hB hX hx w)
  have hjy : ∀ w, ‖junk (w₀ := w₀) y w‖ ≤ 2 * ν * X * (16 * η) ^ max (d - wt w) (wt w) :=
    fun w => by
      by_cases hw : w = w₀
      · subst hw; simp only [junk, Function.update_self, norm_zero]
        exact mul_nonneg hc (pow_nonneg hs0 _)
      · simp only [junk, Function.update_of_ne hw]; exact hy w
  have h0 : ‖y w₀‖ ≤ 2 * ν * X * (16 * η) ^ d := by
    have := hy w₀; rwa [hs.wt₀, Nat.sub_zero, max_eq_left (Nat.zero_le d)] at this
  have hN : leakN wt η (junk (w₀ := w₀) y) ≤ 2 * ν * X * ((d + 2) * (16 * η) ^ d) := by
    calc leakN wt η (junk (w₀ := w₀) y) ≤ ∑ w, 2 * ν * X * (16 * η) ^ max d (wt w) :=
          sum_le_sum fun w _ => by
            have e1 : (4 * η) ^ wt w ≤ (16 * η) ^ wt w := pow_le_pow_left₀ (by linarith)
              (by linarith) _
            have e2 : (16 * η) ^ wt w * (16 * η) ^ max (d - wt w) (wt w) ≤
                (16 * η) ^ max d (wt w) := by
              rw [← pow_add]; exact pow_le_pow_of_le_one hs0 (by linarith) (by omega)
            calc (4 * η) ^ wt w * ‖junk (w₀ := w₀) y w‖
                ≤ (16 * η) ^ wt w * (2 * ν * X * (16 * η) ^ max (d - wt w) (wt w)) :=
                  mul_le_mul e1 (hjy w) (norm_nonneg _) (pow_nonneg hs0 _)
              _ = 2 * ν * X * ((16 * η) ^ wt w * (16 * η) ^ max (d - wt w) (wt w)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left e2 hc
      _ = 2 * ν * X * ∑ w, (16 * η) ^ max d (wt w) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pow_max_le hs.inj hs0 hs1 d) hc
  have hL : l1 (junk (w₀ := w₀) y) ≤
      2 * ν * X * ((((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2)) := by
    calc l1 (junk (w₀ := w₀) y) ≤ ∑ w, 2 * ν * X * (16 * η) ^ max ((d + 1) / 2) (wt w) :=
          sum_le_sum fun w _ => (hjy w).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hs0 (by linarith) (by omega)) hc)
      _ = 2 * ν * X * ∑ w, (16 * η) ^ max ((d + 1) / 2) (wt w) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pow_max_le hs.inj hs0 hs1 _) hc
  refine (l1_run_le hs hS j i y).trans ?_
  have hh := norm_nonneg (run S i j (e0v e₀) w₀)
  have h3 : (0 : ℝ) ≤ (1 / 3) ^ j := by positivity
  have hsd : 0 ≤ 2 * ν * X * (16 * η) ^ d := mul_nonneg hc (pow_nonneg hs0 _)
  have hbr : 4 / 3 * ‖y w₀‖ + leakN wt η (junk (w₀ := w₀) y) +
      (1 / 3) ^ j * l1 (junk (w₀ := w₀) y) ≤
      X * (2 * ν * (d + 4) * (16 * η) ^ d +
        (1 / 3) ^ j * (2 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2))) := by
    have := mul_le_mul_of_nonneg_left hL h3
    nlinarith
  calc _ ≤ ‖run S i j (e0v e₀) w₀‖ * (X * (2 * ν * (d + 4) * (16 * η) ^ d +
        (1 / 3) ^ j * (2 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2)))) :=
        mul_le_mul_of_nonneg_left hbr hh
    _ = _ := by ring


omit [DecidableEq ι] [DecidableEq κ] in
/-- Noisy rounds keep the graded cone (Lemma 1 for `S ⊗ 1 + B`). -/
theorem noisy_inCone (hs : Setting wt w₀ η ρ e₀ coord) {S : ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : IsGood wt w₀ η ρ S) {ν : ℝ} {d : ℕ} {E : ι → ι → ℕ}
    {B : ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : BadBound wt η ν d E B) {x : ∀ w, PiLp 2 (fun _ : κ => V w)} (hx : InCone wt w₀ η x) :
    InCone wt w₀ η (act (noisy S B) x) := by
  have hη0 := hs.η0
  have hνE : ∀ w w', ν * η ^ E w w' ≤ η ^ Nat.dist (wt w) (wt w') ∧ ν * η ^ E w w' ≤ η :=
    fun w w' => by
      have h1 : η ^ E w w' ≤ η ^ Nat.dist (wt w) (wt w') :=
        pow_le_pow_of_le_one hη0 (by linarith [hs.η1]) (hB.dist_le w w')
      have h2 : η ^ E w w' ≤ η ^ 1 :=
        pow_le_pow_of_le_one hη0 (by linarith [hs.η1]) (hB.one_le w w')
      have h3 : ν * η ^ E w w' ≤ η ^ E w w' :=
        mul_le_of_le_one_left (pow_nonneg hη0 _) hB.ν1
      exact ⟨h3.trans h1, h3.trans (h2.trans_eq (pow_one η))⟩
  have hnorm : ∀ w' w, ‖noisy S B w' w‖ ≤ ‖S w' w‖ + ν * η ^ E w w' := fun w' w =>
    (norm_add_le _ _).trans (add_le_add (norm_liftT_le _) (hB.norm_le w' w))
  refine (act_inCone hs.inj hs.wt₀ hη0 hs.η1 (le_refl (1 / 32 : ℝ)) (fun z => ?_)
    (fun w' w h => (hnorm w' w).trans ?_) (fun w h => (hnorm w w).trans ?_) hx).1
  · have hid : liftR S w₀ w₀ z = z := by ext i; simp [liftR, liftT_apply, hS.diag0]
    have hb := ((B w₀ w₀).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((hB.norm_le w₀ w₀).trans (hνE w₀ w₀).2) (norm_nonneg z))
    simp only [noisy, add_apply, hid]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [add_sub_cancel_left]
    exact hb.trans (mul_le_mul_of_nonneg_right hs.η1 (norm_nonneg z))
  · linarith [hS.off w' w h, (hνE w w').1]
  · linarith [hS.diag w h, hs.ρ1, (hνE w w).2, hs.η1]

omit [DecidableEq ι] [∀ w, NormedSpace ℂ (V w)] [DecidableEq κ] in
theorem l1_sum (s : Finset ℕ) (f : ℕ → ∀ w, PiLp 2 (fun _ : κ => V w)) :
    l1 (∑ k ∈ s, f k) ≤ ∑ k ∈ s, l1 (f k) := by
  unfold l1
  calc ∑ w, ‖(∑ k ∈ s, f k) w‖ ≤ ∑ w, ∑ k ∈ s, ‖f k w‖ :=
        sum_le_sum fun w _ => by rw [Finset.sum_apply]; exact norm_sum_le _ _
    _ = _ := sum_comm


omit [DecidableEq κ] in
/-- **The theorem of `memoryless_postselection.md`, §1**, with the Lean constants. Run `M`
noisy rounds `S_r ⊗ 1 + B_r` (good `S_r`, bad `B_r` with exponents `E`, `ν ≤ 1`, `η ≤ 1/32`,
`ρ ≤ 1/4`) from `e₀ ⊗ ψ`, `ψ` the ideal logical state `i₀`, `‖ψ‖ = 1`. With `s = 16 η`,
`τ = (d + 1)/2`, `a = 2ν(d+4)s^d`, `b = 2ν(τ+2)s^τ`, `c₁ = (127/126)(63/61)` and
`D = c₁ (M a + (3/2) b) ≤ 1/4`, the accepted output's component orthogonal to the ideal logical
state has `ℓ¹` sector norm at most `4 D` times its no-syndrome norm. -/
theorem memoryless_bound (hs : Setting wt w₀ η ρ e₀ coord) {S : ℕ → ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : ∀ i, IsGood wt w₀ η ρ (S i)) {ν : ℝ} {d : ℕ} {E : ι → ι → ℕ}
    {B : ℕ → ∀ w' w : ι, PiLp 2 (fun _ : κ => V w) →L[ℂ] PiLp 2 (fun _ : κ => V w')}
    (hB : ∀ r, BadBound wt η ν d E (B r)) [DecidableEq κ] (i₀ : κ)
    {ψ : PiLp 2 (fun _ : κ => V w₀)} (hψ1 : ‖ψ‖ = 1) (hψ0 : ∀ i, i ≠ i₀ → ψ i = 0) (M : ℕ)
    (hD : 127 / 126 * (63 / 61) * (M * (2 * ν * (d + 4) * (16 * η) ^ d) +
      3 / 2 * (2 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2))) ≤ 1 / 4) :
    l1 (qv i₀ (run (fun r => noisy (S r) (B r)) 0 M (single ψ))) ≤
      4 * (127 / 126 * (63 / 61) * (M * (2 * ν * (d + 4) * (16 * η) ^ d) +
        3 / 2 * (2 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2)))) *
        ‖run (fun r => noisy (S r) (B r)) 0 M (single ψ) w₀‖ := by
  set a := 2 * ν * (d + 4) * (16 * η) ^ d
  set b := 2 * ν * (((d + 1) / 2 : ℕ) + 2) * (16 * η) ^ ((d + 1) / 2)
  set c₁ : ℝ := 127 / 126 * (63 / 61)
  set G := fun r => liftR (κ := κ) (S r)
  set x := fun n => run (fun r => noisy (S r) (B r)) 0 n (single ψ)
  set h := fun n => ‖run S 0 n (e0v e₀) w₀‖
  have hν0 := (hB 0).ν0
  have ha : 0 ≤ a := by have := hs.η0; positivity
  have hb : 0 ≤ b := by have := hs.η0; positivity
  have hxs : ∀ n, x (n + 1) = act (noisy (S n) (B n)) (x n) := fun n => by
    simp only [x, run_succ_right, zero_add]
  have hcone : ∀ n, InCone wt w₀ η (x n) := fun n => by
    induction n with
    | zero => intro w; by_cases hw : w = w₀
              · subst hw; simp [hs.wt₀]
              · have : x 0 w = 0 := by simp [x, run, single, Pi.single_eq_of_ne hw]
                rw [this, norm_zero]
                exact mul_nonneg (pow_nonneg (by linarith [hs.η0]) _) (norm_nonneg _)
    | succ n ih => rw [hxs]; exact noisy_inCone hs (hS n) (hB n) ih
  have hrun0 : ∀ i n, run G i n (0 : ∀ w, PiLp 2 (fun _ : κ => V w)) = 0 := fun i n => by
    simpa using run_smul G 0 n i 0
  have hq0 : qv i₀ (x 0) = 0 := by
    funext w; ext i; simp only [x, run, qv, single, PiLp.toLp_apply]
    by_cases hw : w = w₀
    · subst hw; split_ifs with hi <;> simp [hi, hψ0]
    · simp [Pi.single_eq_of_ne hw]
  have hp0 : pv i₀ (x 0) = single ψ := by
    rw [← add_zero (pv i₀ (x 0)), ← hq0, pv_add_qv]; rfl
  have hξ := duhamel G (fun n => qv i₀ (x n)) (fun k => qv i₀ (act (B k) (x k)))
    (fun n => by simp only [hxs, act_noisy, qv_add, qv_act]; rfl)
  have hπ := duhamel G (fun n => pv i₀ (x n)) (fun k => pv i₀ (act (B k) (x k)))
    (fun n => by simp only [hxs, act_noisy, pv_add, pv_act]; rfl)
  have hexp : Real.exp (2 / 63) ≤ 63 / 61 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 2 / 63) (by norm_num) (by norm_num)
    linarith [show (1 : ℝ) / (1 - 2 / 63) = 63 / 61 by norm_num]
  -- the sum of the Duhamel terms, for either projection
  have hsum : ∀ n, (∀ k < n, ‖x k w₀‖ ≤ 2 * h k) →
      ∀ P : (∀ w, PiLp 2 (fun _ : κ => V w)) → ∀ w, PiLp 2 (fun _ : κ => V w),
      (∀ Y w, ‖P Y w‖ ≤ ‖Y w‖) →
      l1 (∑ k ∈ range n, run G (k + 1) (n - (k + 1)) (P (act (B k) (x k)))) ≤
        2 * (c₁ * (n * a + 3 / 2 * b)) * h n := fun n IH P hP => by
    refine (l1_sum _ _).trans ?_
    have hterm : ∀ k ∈ range n, l1 (run G (k + 1) (n - (k + 1)) (P (act (B k) (x k)))) ≤
        2 * c₁ * h n * (a + (1 / 3) ^ (n - (k + 1)) * b) := fun k hk => by
      have hk := mem_range.1 hk
      have hX := norm_nonneg (x k w₀)
      have t := l1_term_le hs hS (hB k) hP hX (hcone k) (k + 1) (n - (k + 1))
      have hsp := split_le hs hS 0 k (n - (k + 1))
      rw [show k + 1 + (n - (k + 1)) = n by omega, zero_add] at hsp
      have hh1 := norm_nonneg (run S (k + 1) (n - (k + 1)) (e0v e₀) w₀)
      have hpos : 0 ≤ a + (1 / 3) ^ (n - (k + 1)) * b := by positivity
      have hprod : ‖run S (k + 1) (n - (k + 1)) (e0v e₀) w₀‖ * ‖x k w₀‖ ≤ 2 * c₁ * h n := by
        have := mul_le_mul_of_nonneg_left (IH k hk) hh1
        have : 126 / 127 * h k * ‖run S (k + 1) (n - (k + 1)) (e0v e₀) w₀‖ ≤ 63 / 61 * h n :=
          hsp.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
        simp only [c₁, h] at *; nlinarith
      exact t.trans (mul_le_mul_of_nonneg_right hprod hpos)
    refine (sum_le_sum hterm).trans ?_
    have hg : ∑ k ∈ range n, (1 / 3 : ℝ) ^ (n - (k + 1)) ≤ 3 / 2 := by
      have e : ∑ k ∈ range n, (1 / 3 : ℝ) ^ (n - (k + 1)) = ∑ k ∈ range n, (1 / 3 : ℝ) ^ k := by
        rw [← sum_range_reflect]; exact sum_congr rfl fun k hk => by
          congr 1; have := mem_range.1 hk; omega
      have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)
      rw [← range_eq_Ico, pow_zero] at this
      rw [e]; linarith
    have hhn : 0 ≤ 2 * c₁ * h n := by positivity
    calc ∑ k ∈ range n, 2 * c₁ * h n * (a + (1 / 3) ^ (n - (k + 1)) * b)
        = 2 * c₁ * h n * (n * a + (∑ k ∈ range n, (1 / 3 : ℝ) ^ (n - (k + 1))) * b) := by
          rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_mul]
      _ ≤ 2 * c₁ * h n * (n * a + 3 / 2 * b) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hg hb]) hhn
      _ = _ := by ring
  -- the bounds at `n`, given the bootstrap below `n`
  have hbd : ∀ n, (∀ k < n, ‖x k w₀‖ ≤ 2 * h k) →
      l1 (qv i₀ (x n)) ≤ 2 * (c₁ * (n * a + 3 / 2 * b)) * h n ∧
        |‖pv i₀ (x n) w₀‖ - h n| ≤ 2 * (c₁ * (n * a + 3 / 2 * b)) * h n := fun n IH => by
    have h1 := hsum n IH (qv i₀) (norm_qv_le i₀)
    have h2 := hsum n IH (pv i₀) (norm_pv_le i₀)
    refine ⟨by rw [hξ n, hq0, hrun0, zero_add]; exact h1, ?_⟩
    have e : ‖run G 0 n (single ψ) w₀‖ = h n := by
      rw [norm_run_single hs, hψ1, one_mul]
    rw [hπ n, hp0, Pi.add_apply]
    set C := (∑ k ∈ range n, run G (k + 1) (n - (k + 1)) (pv i₀ (act (B k) (x k))))
    calc |‖run G 0 n (single ψ) w₀ + C w₀‖ - h n|
        = |‖run G 0 n (single ψ) w₀ + C w₀‖ - ‖run G 0 n (single ψ) w₀‖| := by rw [e]
      _ ≤ ‖run G 0 n (single ψ) w₀ + C w₀ - run G 0 n (single ψ) w₀‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖C w₀‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (single_le_sum (f := fun w => ‖(∑ k ∈ range n, run G (k + 1) (n - (k + 1))
      (pv i₀ (act (B k) (x k)))) w‖) (fun w _ => norm_nonneg _) (mem_univ w₀)).trans h2
  have hmono : ∀ n ≤ M, c₁ * (n * a + 3 / 2 * b) ≤ 1 / 4 := fun n hn => by
    refine le_trans ?_ hD
    have : (n : ℝ) ≤ M := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_right this ha
    simp only [c₁, a, b] at *; nlinarith
  have hboot : ∀ n, n ≤ M → ‖x n w₀‖ ≤ 2 * h n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := hbd n fun k hk => ih k hk (by omega)
      have hsplit : ‖x n w₀‖ ≤ ‖pv i₀ (x n) w₀‖ + ‖qv i₀ (x n) w₀‖ := by
        conv_lhs => rw [← pv_add_qv i₀ (x n)]
        exact norm_add_le _ _
      have hq : ‖qv i₀ (x n) w₀‖ ≤ l1 (qv i₀ (x n)) :=
        single_le_sum (f := fun w => ‖qv i₀ (x n) w‖) (fun w _ => norm_nonneg _) (mem_univ w₀)
      have := (abs_le.1 h2).2
      have := hmono n hn
      have hh : 0 ≤ h n := norm_nonneg _
      nlinarith
  obtain ⟨h1, h2⟩ := hbd M fun k hk => hboot k hk.le
  have hpx : ‖pv i₀ (x M) w₀‖ ≤ ‖x M w₀‖ := norm_pv_le i₀ (x M) w₀
  have := (abs_le.1 h2).1
  have := hmono M le_rfl
  have hh : 0 ≤ h M := norm_nonneg _
  change l1 (qv i₀ (x M)) ≤ 4 * (c₁ * (M * a + 3 / 2 * b)) * ‖x M w₀‖
  have hD0 : 0 ≤ c₁ * (M * a + 3 / 2 * b) := by positivity
  have hhx : h M ≤ 2 * ‖x M w₀‖ := by nlinarith
  calc l1 (qv i₀ (x M)) ≤ 2 * (c₁ * (M * a + 3 / 2 * b)) * h M := h1
    _ ≤ 2 * (c₁ * (M * a + 3 / 2 * b)) * (2 * ‖x M w₀‖) :=
        mul_le_mul_of_nonneg_left hhx (by positivity)
    _ = _ := by ring

/-- `x` to the number of elements with `p` is the product over all elements of `x` or `1`. -/
theorem pow_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (x : ℝ) :
    x ^ (univ.filter p).card = ∏ i, if p i then x else 1 := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]

end MemorylessPostselection
