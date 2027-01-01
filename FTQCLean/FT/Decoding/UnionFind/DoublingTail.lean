/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.DoublingAutomaton
import FTQCLean.FT.Decoding.UnionFind.Tail

/-!
# The automaton with doubling growth under local stochastic noise

Bounds for `UnionFind.DoublingAutomaton.run` on any detector graph of bounded degree without open
vertices. Notation: `Δ` bounds the number of edges adjacent to an edge, `p ≤ q^58` is the rate of
the faults (errors and erasures together) and `r = 2eΔq < 1`.

* `relBd_corrFinal`: the final output is a valid correction, for every error and erasure.
* `prob_fail_le`: it leaves a residual error outside the stabilizer space with probability at most
  `|E|/(eΔ) · r^d / (1 - r)`.
* `prob_late_le`: with `J` stages, `14 (R + 1) ≤ 2^J`, the output after the first epoch, that is
  after `(4R+6) J + 3R + 5` steps, is not yet final with probability at most
  `|E|/(eΔ) · r^(R+1) / (1 - r)`.
* `mean_settle_le`: the resulting bound for the mean time until the output is final.

The automaton `UnionFind.Automaton` finds the parities after every round of growth and needs `O(R²)`
steps for its first epoch. Here `O(R log R)` steps are enough, with the same exponent `d` of the
failure probability but a smaller threshold. No claim is made for graphs with open vertices.
-/

open Finset Peeling

namespace UnionFind.DoublingAutomaton

open ClusterAutomaton Doubling

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {num : V → ℕ}
variable {z : E → F2} {ε : Finset E}

/-- **The final output is a valid correction.** -/
theorem relBd_corrFinal (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) (z : E → F2)
    (ε : Finset E) : relBd ends O (corrFinal ends O num (relBd ends O z) ε) = relBd ends O z :=
  relBd_corr_eq hnum (fun v hv => absurd hv (hO v)) (stages_spec hO rfl)

theorem corrFinal_mem (z : E → F2) (ε : Finset E) :
    corrFinal ends O num (relBd ends O z) ε ∈ supp (final ends O (relBd ends O z) ε) :=
  supp_mono tree_subset corr_fix_mem

/-- If the parameter `R` does not suffice for a stage, there is a dense connected set of more than
`R` edges. -/
theorem exists_witness_of_not_suffices (hO : ∀ v, ¬ O v) {R j : ℕ} (hR : 1 ≤ R)
    (h : ¬ Suffices ends O num (relBd ends O z) ε R j) :
    ∃ T : Finset E, R + 1 ≤ #T ∧ (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 58 * #(T ∩ faults z ε) := by
  by_contra hno
  refine h ⟨fun v => ?_, fun i hi v hv => ?_⟩
  · by_contra hv
    exact hno (exists_witness_of_dep hO hR (not_le.1 hv))
  · obtain ⟨a, k, ha, hr, -, hk⟩ := exists_reach hO hi.le hv
    refine ⟨a, ha, hr.mono ?_ le_rfl⟩
    by_contra hR'
    exact hno (hk R hR (not_le.1 hR'))

/-- **If the output is not final after the first epoch, there is a dense connected set of more than
`R` edges.** -/
theorem exists_witness_of_late (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) {R J n : ℕ}
    (hR : 1 ≤ R) (hJ : 14 * (R + 1) ≤ 2 ^ J) (hn : len R J ≤ n)
    (h : (run ends O num (relBd ends O z) ε R J n).out ≠
      corrFinal ends O num (relBd ends O z) ε) :
    ∃ T : Finset E, R + 1 ≤ #T ∧ (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 58 * #(T ∩ faults z ε) := by
  by_cases hs : ∀ j ≤ J, Suffices ends O num (relBd ends O z) ε R j
  · by_cases hst : stages ends O (relBd ends O z) ε ≤ J
    · exact absurd (run_out_early hO hnum z hs hst hn) h
    · have h1 := Nat.notMem_of_lt_sInf (not_le.1 hst)
      simp only [Set.mem_ofPred_eq, not_forall, not_not] at h1
      obtain ⟨v, hv⟩ := h1
      obtain ⟨T, h2, h3, h4⟩ := Doubling.exists_witness_of_active hO hv
      have h5 := card_le_card (inter_subset_left (s₁ := T) (s₂ := faults z ε))
      exact ⟨T, by omega, h2, by omega⟩
  · push Not at hs
    obtain ⟨j, -, hj⟩ := hs
    exact exists_witness_of_not_suffices hO hR hj

variable (ends O num) in
/-- The time after which the output does not change any more and is the final correction. -/
noncomputable def settle (R J : ℕ) (z : E → F2) (ε : Finset E) : ℕ :=
  sInf {m | ∀ n, m ≤ n → (run ends O num (relBd ends O z) ε R J n).out =
    corrFinal ends O num (relBd ends O z) ε}

/-- After the time `settle` the output is the final correction. -/
theorem run_out_settle (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) (R J : ℕ) (z : E → F2)
    (ε : Finset E) {n : ℕ} (hn : settle ends O num R J z ε ≤ n) :
    (run ends O num (relBd ends O z) ε R J n).out = corrFinal ends O num (relBd ends O z) ε :=
  Nat.sInf_mem (s := {m | ∀ n, m ≤ n → (run ends O num (relBd ends O z) ε R J n).out =
    corrFinal ends O num (relBd ends O z) ε}) ⟨_, fun _ hn => run_out_final hO hnum z R J hn⟩ n hn

section Probability

variable [DecidableRel (edgeGraph ends O).Adj]

open Classical in
/-- **Exponential suppression in the distance.** Let every cycle of weight less than `d ≥ 2` be a
stabilizer. Under local stochastic faults of rate `p ≤ q^58`, with `r = 2eΔq < 1`, the probability
that for some error and erasure inside the fault set the final output leaves a nontrivial residual
is at most `|E|/(eΔ) · r^d / (1 - r)`. -/
theorem prob_fail_le (hO : ∀ v, ¬ O v) (hnum : Function.Injective num)
    {S : Submodule F2 (E → F2)} {d Δ : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 58) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ Φ with ∃ z ε, faults z ε ⊆ Φ ∧ z + corrFinal ends O num (relBd ends O z) ε ∉ S, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((edgeGraph ends O).prob_exists_fracFaulty_connected_le (M := 58) (by norm_num) hΔ hΔ1
      (by omega) h hp0 hq0 hq1 hpq hr)
  obtain ⟨z, ε, hsub, hfail⟩ := (mem_filter.1 hΦ).2
  obtain ⟨T, h1, h2, h3⟩ := Doubling.exists_witness_of_fail hO hd2 hd
    (corrFinal_mem (num := num) z ε) (relBd_corrFinal hO hnum z ε) hfail
  exact mem_filter.2 ⟨mem_univ _, T, h2, h1,
    h3.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hsub)))⟩

open Classical in
/-- **The output is final after `(4R+6) J + 3R + 5` steps**, where `2^J ≥ 14 (R + 1)`, except with
probability `|E|/(eΔ) · r^(R+1) / (1 - r)`. -/
theorem prob_late_le (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) {Δ : ℕ}
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 58) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1)
    {R J : ℕ} (hR : 1 ≤ R) (hJ : 14 * (R + 1) ≤ 2 ^ J) :
    ∑ Φ with ∃ z ε n, faults z ε ⊆ Φ ∧ len R J ≤ n ∧
        (run ends O num (relBd ends O z) ε R J n).out ≠
          corrFinal ends O num (relBd ends O z) ε, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (R + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((edgeGraph ends O).prob_exists_fracFaulty_connected_le (M := 58) (by norm_num) hΔ hΔ1
      (Nat.succ_le_succ (Nat.zero_le _)) h hp0 hq0 hq1 hpq hr)
  obtain ⟨z, ε, n, hsub, hn, hne⟩ := (mem_filter.1 hΦ).2
  obtain ⟨T, h1, h2, h3⟩ := exists_witness_of_late hO hnum hR hJ hn hne
  exact mem_filter.2 ⟨mem_univ _, T, h1, h2,
    h3.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hsub)))⟩

open Classical in
/-- **Mean decoding time.** For any choice of an error and an erasure inside the fault set, the mean
of the time after which the output is final is at most `(4R+6) J + 3R + 5` plus the total number of
steps of the program times the probability of `prob_late_le`. -/
theorem mean_settle_le (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) {Δ : ℕ}
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 58) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1)
    {R J : ℕ} (hR : 1 ≤ R) (hJ : 14 * (R + 1) ≤ 2 ^ J) {ζ : Finset E → E → F2}
    {η : Finset E → Finset E} (hsub : ∀ Φ, faults (ζ Φ) (η Φ) ⊆ Φ) :
    ∑ Φ, w Φ * settle ends O num R J (ζ Φ) (η Φ) ≤
      len R J + (len R J + len (Fintype.card V) (Fintype.card E) : ℕ) *
        ((Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
          (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (R + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q)) := by
  set A := len R J
  set B := len R J + len (Fintype.card V) (Fintype.card E) with hB
  set bad : Finset E → Prop := fun Φ => ∃ z ε n, faults z ε ⊆ Φ ∧ A ≤ n ∧
        (run ends O num (relBd ends O z) ε R J n).out ≠ corrFinal ends O num (relBd ends O z) ε
  have hlate := prob_late_le (O := O) hO hnum hΔ hΔ1 h hp0 hq0 hq1 hpq hr hR hJ
  have hpt : ∀ Φ, w Φ * settle ends O num R J (ζ Φ) (η Φ) ≤
      w Φ * A + B * if bad Φ then w Φ else 0 := by
    intro Φ
    have hw := h.nonneg Φ
    by_cases hbad : bad Φ
    · rw [ite_eq_left hbad]
      have h1 : settle ends O num R J (ζ Φ) (η Φ) ≤ B :=
        Nat.sInf_le fun n hn => run_out_final hO hnum _ R _ hn
      have h2 : (settle ends O num R J (ζ Φ) (η Φ) : ℝ) ≤ B := by exact_mod_cast h1
      nlinarith [mul_nonneg hw (Nat.cast_nonneg (α := ℝ) A), mul_le_mul_of_nonneg_left h2 hw]
    · rw [ite_eq_right hbad, mul_zero, add_zero]
      have h1 : settle ends O num R J (ζ Φ) (η Φ) ≤ A := Nat.sInf_le fun n hn => by
        by_contra hne
        exact hbad ⟨_, _, n, hsub Φ, hn, hne⟩
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hw
  calc ∑ Φ, w Φ * settle ends O num R J (ζ Φ) (η Φ)
      ≤ ∑ Φ, (w Φ * A + B * if bad Φ then w Φ else 0) := sum_le_sum fun Φ _ => hpt Φ
    _ = A + B * ∑ Φ with bad Φ, w Φ := by
        rw [sum_add_distrib, ← sum_mul, h.sum_eq_one, one_mul, ← mul_sum, sum_filter]
    _ ≤ _ := by gcongr

end Probability

end UnionFind.DoublingAutomaton
