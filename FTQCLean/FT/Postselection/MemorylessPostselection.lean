/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.GradedLeakage

/-!
# Postselected detection rounds under memoryless coherent noise: multiplicative control

The theorem of `docs/research/memoryless_postselection.md`, §1, in the interaction picture. One
postselected unit of `M` detection rounds acts on `𝒱 ⊗ L`, with `𝒱 = ⊕_w V w` the junk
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

end MemorylessPostselection
