/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotRounds

/-!
# A quantum memory from single-shot decoding

Run `T` rounds of noisy syndrome measurement, each decoded once by the small-set-flip decoder
(`SingleShotPerc.single_shot_rounds`), then one final round with a perfect syndrome. The final
round decodes the local stochastic residual exactly, unless it has a large cluster with a
constant fraction of faults. Taking a union bound over the `T + 1` rounds, the stored state
suffers a logical error (the total physical error ends outside `S`) with probability at most
`(T + 1)` times the failure probability of one round, which is exponentially small in `t`.

This is the memory part of Fawzi–Grospellier–Leverrier (arXiv:1808.03821), whose Theorem 1 is about
universal computation, with the final perfect round standing for the ideal read-out.

## Main statements

* `SingleShotPerc.physFinal_mem`: if no round fails, the total error is in `S`.
* `SingleShotPerc.single_shot_memory`: the probability of a logical error is at most
  `(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`.
-/

open Finset Matrix Relation SingleShot

namespace SingleShotPerc

variable {κ Q ι : Type*}

section Memory

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ} {T : ℕ}

variable (HX) in
/-- The total physical error after `T` noisy rounds and a final round with a perfect syndrome. -/
def physFinal (decS : (κ → F2) → (κ → F2) × (Q → F2)) (Φ : Finset (Fin T × (Q ⊕ κ))) :
    Q → F2 :=
  phys HX decS T Φ + (decS (HX *ᵥ phys HX decS T Φ)).2

omit [Fintype κ] [DecidableEq Q] in
theorem errC_mk_empty (v : Q → F2) : errC (mk v (∅ : Finset κ)) = 0 := by
  classical
  funext k
  simp [errC, mk]

/-- **No failed round, no logical error.** If the physical residual after `T` rounds equals
`resid T Φ` up to `S`, and the final perfect round has no large cluster with a fraction `1/M`
of faults, the total error is in `S`. -/
theorem physFinal_mem [Finite ι] {S : Submodule F2 (Q → F2)} {W t : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    (rep : Finset (Q ⊕ κ) → Q → F2) (Φ : Finset (Fin T × (Q ⊕ κ)))
    (hmem : phys HX decS T Φ + resid rep T Φ ∈ S)
    (hfin : NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t (mk (resid rep T Φ) ∅)) :
    physFinal HX decS Φ ∈ S := by
  have hσ : HX *ᵥ phys HX decS T Φ = HX *ᵥ resid rep T Φ := by
    have h0 := hS0 _ hmem
    rw [mulVec_add] at h0
    have := congrArg (· + HX *ᵥ resid rep T Φ) h0
    simpa [add_assoc, vec_add_self] using this
  have hin : HX *ᵥ errQ (mk (resid rep T Φ) (∅ : Finset κ)) +
      errC (mk (resid rep T Φ) (∅ : Finset κ)) =
      HX *ᵥ phys HX decS T Φ := by
    rw [errQ_mk, errC_mk_empty, add_zero, hσ]
  obtain ⟨y, hy, hle⟩ := decodes_of_noFracCluster hS0 hdist hkey hcol ht
    (fun C h1 h2 => hfin C h1 h2) (decS (HX *ᵥ phys HX decS T Φ))
    (hin ▸ (hdecS _).1) (hdecS _).2
  rw [errQ_mk, errC_mk_empty, hammingNorm_zero, mul_zero, Nat.le_zero,
    hammingNorm_eq_zero] at hle
  have hC : resid rep T Φ + (decS (HX *ᵥ phys HX decS T Φ)).2 = y := by
    have := congrArg (· + y) hle
    simpa [add_assoc, vec_add_self] using this
  have : physFinal HX decS Φ = (phys HX decS T Φ + resid rep T Φ) +
      (resid rep T Φ + (decS (HX *ᵥ phys HX decS T Φ)).2) := by
    rw [physFinal, add_assoc, ← add_assoc (resid rep T Φ), vec_add_self, zero_add]
  rw [this, hC]
  exact S.add_mem hmem hy

variable (HX) in
/-- A **logical error**: the total physical error ends outside `S`. -/
def LogicalError (S : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (Φ : Finset (Fin T × (Q ⊕ κ))) : Prop :=
  physFinal HX decS Φ ∉ S

noncomputable instance (S : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2)) :
    DecidablePred (LogicalError (T := T) HX S decS) :=
  Classical.decPred _

omit [DecidableEq κ] [DecidableEq Q] in
/-- **Stopped decoders exist**: the decoder states `decS σ` assumed in this file can be chosen,
since every run of the decoder from `(σ, 0)` reaches a terminal state
(`SingleShot.exists_terminal`). -/
theorem exists_stopped_decoder (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) :
    ∃ decS : (κ → F2) → (κ → F2) × (Q → F2),
      ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ) := by
  choose decS hdecS using fun σ : κ → F2 => exists_terminal HX G K (σ, 0)
  exact ⟨decS, hdecS⟩

/-- The union bound for a finite family of events. -/
theorem sum_exists_le {α β : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (I : Finset β) (P : β → α → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred fun a => ∃ i ∈ I, P i a] :
    ∑ a with ∃ i ∈ I, P i a, w a ≤ ∑ i ∈ I, ∑ a with P i a, w a := by
  classical
  calc ∑ a with ∃ i ∈ I, P i a, w a ≤ ∑ a ∈ I.biUnion fun i => univ.filter (P i), w a := by
        refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => hw a
        obtain ⟨i, hi, hP⟩ := (mem_filter.1 ha).2
        exact mem_biUnion.2 ⟨i, hi, mem_filter.2 ⟨mem_univ _, hP⟩⟩
    _ ≤ ∑ i ∈ I, ∑ a with P i a, w a := sum_biUnion_le_sum_of_nonneg _ _ _ fun a => hw a

/-- **A quantum memory from single-shot decoding** (a step toward Fawzi–Grospellier–Leverrier,
Theorem 1). Under the hypotheses of `single_shot_rounds`, run `T` noisy rounds and one final round
with a perfect syndrome. The total physical error ends outside `S` (a logical error) with
probability at most `(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`. -/
theorem single_shot_memory [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    {w : Finset (Fin T × (Q ⊕ κ)) → ℝ} {p : Fin T × (Q ⊕ κ) → ℝ} (h : IsLocalStochastic w p)
    {pQ pD q₀ q : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (hρQ : Real.sqrt (2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q)) + Real.sqrt pQ ≤
      q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρD : Real.sqrt pD ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hqD : Real.sqrt pD ≤ q ^ (20 * K + 1)) :
    ∑ Φ with LogicalError HX S decS Φ, w Φ ≤
      ((T : ℝ) + 1) * ((Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) := by
  classical
  obtain ⟨rep, htrack, hfail, hLS⟩ := single_shot_rounds hS0 hdist hkey hcol ht ht1 hΔG hΔG1
    decS hdecS h hpQ0 hpD0 hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1 hr hρQ hρD hqD
  set M := (1 + 2 * K) * (1 + Δ)
  set fail := (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
    (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)
  set ρ := 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) with hρdef
  have hr0 : 0 ≤ 2 * Real.exp 1 * (ΔG : ℝ) * q := by positivity
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  have hqM1 : q₀ ^ M ≤ 1 := pow_le_one₀ hq₀0 hq₀1
  have hρM : ρ ≤ q₀ ^ M := by
    have hs : Real.sqrt ρ ≤ q₀ ^ M := le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hρQ
    calc ρ = Real.sqrt ρ * Real.sqrt ρ := (Real.mul_self_sqrt hρ0).symm
      _ ≤ Real.sqrt ρ * 1 :=
          mul_le_mul_of_nonneg_left (hs.trans hqM1) (Real.sqrt_nonneg _)
      _ = Real.sqrt ρ := mul_one _
      _ ≤ q₀ ^ M := hs
  -- The final round fails rarely.
  set fin : Finset (Fin T × (Q ⊕ κ)) → Finset (Q ⊕ κ) := fun Φ => mk (resid rep T Φ) ∅
  have hlaw : IsLocalStochastic (push w fin) (fun _ => q₀ ^ M) := by
    refine isLocalStochastic_push h fin fun A => ?_
    rw [prod_const]
    by_cases hR : A.toRight = ∅
    · have hA : #A = #A.toLeft := by
        rw [← card_toLeft_add_card_toRight (u := A), hR, card_empty, add_zero]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        fun x hx => ?_⟩) fun _ _ _ => h.nonneg _) ((hLS T le_rfl A.toLeft).trans ?_)
      · have := (mem_filter.1 hΦ).2 (mem_toLeft.1 hx)
        simpa [fin, mk] using this
      · rw [← hA]
        exact pow_le_pow_left₀ hρ0 hρM _
    · obtain ⟨k, hk⟩ := ne_empty_iff_nonempty.1 hR
      have : (univ.filter fun Φ => A ⊆ fin Φ) = ∅ := by
        refine filter_eq_empty_iff.2 fun Φ _ hA => ?_
        have := hA (mem_toRight.1 hk)
        simp [fin, mk] at this
      rw [this, sum_empty]
      positivity
  have hfin : ∑ Φ with ¬ NoFrac HX G M t (fin Φ), w Φ ≤ fail := by
    rw [← sum_push_filter w fin fun B => ¬ NoFrac HX G M t B]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hlaw.nonneg _)
      (SimpleGraph.prob_exists_fracFaulty_connected_le (clusterGraph HX G) (M := M)
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hΔG hΔG1 ht1 hlaw
        (pow_nonneg hq₀0 _) hq₀0 hq₀1 le_rfl hr₀)
    intro B hB
    simp only [mem_filter, mem_univ, true_and, NoFrac, not_forall, not_lt] at hB ⊢
    obtain ⟨C, h1, h2, h3⟩ := hB
    exact ⟨C, h1, h2, h3⟩
  -- The union bound.
  have hsub : ∀ Φ, LogicalError HX S decS Φ →
      (∃ s ∈ range T, ¬ NoFrac HX G M t (eff rep s Φ)) ∨ ¬ NoFrac HX G M t (fin Φ) := by
    intro Φ hΦ
    by_contra hcon
    push Not at hcon
    obtain ⟨hgood, hgfin⟩ := hcon
    exact hΦ (physFinal_mem hS0 hdist hkey hcol ht decS hdecS rep Φ
      (htrack Φ T fun s hs => hgood s (mem_range.2 hs)) hgfin)
  have hw0 : ∀ Φ, 0 ≤ w Φ := h.nonneg
  calc ∑ Φ with LogicalError HX S decS Φ, w Φ
      ≤ ∑ Φ ∈ (univ.filter fun Φ => ∃ s ∈ range T, ¬ NoFrac HX G M t (eff rep s Φ)) ∪
          univ.filter fun Φ => ¬ NoFrac HX G M t (fin Φ), w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw0 Φ
        rcases hsub Φ (mem_filter.1 hΦ).2 with h1 | h1
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩)
    _ ≤ ∑ Φ with ∃ s ∈ range T, ¬ NoFrac HX G M t (eff rep s Φ), w Φ +
          ∑ Φ with ¬ NoFrac HX G M t (fin Φ), w Φ := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun Φ _ => hw0 Φ)
    _ ≤ ∑ s ∈ range T, ∑ Φ with ¬ NoFrac HX G M t (eff rep s Φ), w Φ + fail :=
        add_le_add (sum_exists_le hw0 (range T) fun s Φ => ¬ NoFrac HX G M t (eff rep s Φ))
          hfin
    _ ≤ ∑ _s ∈ range T, fail + fail :=
        add_le_add (sum_le_sum fun s hs => hfail s (mem_range.1 hs)) le_rfl
    _ = ((T : ℝ) + 1) * fail := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Memory

end SingleShotPerc
