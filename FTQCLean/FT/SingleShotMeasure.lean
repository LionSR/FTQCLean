/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotGates

/-!
# Transversal measurements of blocks between single-shot rounds

Gate teleportation measures some code blocks transversally in the middle of a computation. The
outcome is decoded classically: the measured bits give the perfect syndrome of the error of the
block, which is decoded once. In the error-propagation picture of `FTQCLean.FT.SingleShotGates`:

* the measured outcome is wrong (`MeasError`) when the error of the block after `s` rounds,
  corrected by the decoder of one block from its perfect syndrome, ends outside `S`;
* resetting the measured block to a fresh code state is the block-linear gate that zeroes the
  block (a matrix with a zero row), followed by the fresh errors of the next round.

After `s` good rounds the error of the whole code equals the representative `residG s` up to the
stabilizers, and `residG s` is local stochastic with parameter `ρ`; so is its part on one block.
A perfect round on one block fails rarely (`SingleShotPerc.sum_not_noFrac_mk_le`). A union bound
over the rounds, the measurements and the final read-out gives `blocks_memory_gates_meas`.

## Main statements

* `SingleShotPerc.sum_not_noFrac_mk_le`: a perfect round on a local stochastic residual fails
  with probability at most `(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`.
* `SingleShotBlocks.resetMat`, `SingleShotBlocks.blin_resetMat`: resetting a block is a
  block-linear gate with one nonzero entry per row and column.
* `SingleShotBlocks.blocks_memory_gates_meas`: a wrong measured outcome or a logical error at the
  end has probability at most `(T + 1) ε_B + |Meas| ε₁`.
* `HGPSSF.blocks_gates_meas_threshold`: the same below `p_th(r, a, d)`, for any checks with
  the single-shot key at width `W` and bounded degrees;
  `HGPSSF.hgp_blocks_gates_meas_threshold` is its instance on blocks of `hgp H H`;
  `HGPSSF.exists_hgp_blocks_gates_meas_threshold` instantiates it on Gallager codes.
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace SingleShotPerc

section Final

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q}

/-- **A perfect round on a local stochastic residual fails rarely.** If the support of `v Φ`
contains a given set `A` with probability at most `ρ^{|A|}` and `ρ ≤ q₀^M`, then `v Φ` has a large
cluster with a fraction `1/M` of faults with probability at most
`(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`. -/
theorem sum_not_noFrac_mk_le [DecidableRel (clusterGraph HX G).Adj] {M t ΔG : ℕ} (hM : 1 ≤ M)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG) (ht1 : 1 ≤ t)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {w : Finset Ω → ℝ} {p : Ω → ℝ}
    (h : IsLocalStochastic w p) (v : Finset Ω → Q → F2) {ρ q₀ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρM : ρ ≤ q₀ ^ M) (hq₀0 : 0 ≤ q₀) (_hq₀1 : q₀ ≤ 1)
    (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hv : ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, v Φ x ≠ 0, w Φ ≤ ρ ^ #A) :
    ∑ Φ with ¬ NoFrac HX G M t (mk (v Φ) ∅), w Φ ≤
      (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀) := by
  classical
  set fin : Finset Ω → Finset (Q ⊕ κ) := fun Φ => mk (v Φ) ∅
  have hlaw : IsLocalStochastic (push w fin) (fun _ => q₀ ^ M) := by
    refine isLocalStochastic_push h fin fun A => ?_
    rw [prod_const]
    by_cases hR : A.toRight = ∅
    · have hA : #A = #A.toLeft := by
        rw [← card_toLeft_add_card_toRight (u := A), hR, card_empty, add_zero]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        fun x hx => ?_⟩) fun _ _ _ => h.nonneg _) ((hv A.toLeft).trans ?_)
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
  rw [← sum_push_filter w fin fun B => ¬ NoFrac HX G M t B]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hlaw.nonneg _)
    (SimpleGraph.prob_exists_fracFaulty_connected_le (clusterGraph HX G) (k := M)
      hM hΔG hΔG1 ht1 hlaw hq₀0 le_rfl hr₀)
  intro B hB
  simp only [mem_filter, mem_univ, true_and, NoFrac, not_forall, not_lt] at hB ⊢
  obtain ⟨C, h1, h2, h3⟩ := hB
  exact ⟨C, h1, h2, h3⟩

end Final

end SingleShotPerc

namespace SingleShotBlocks

theorem sum_or_le {γ : Type*} [Fintype γ] {w : γ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (P R : γ → Prop) [DecidablePred P] [DecidablePred R] :
    ∑ x with (P x ∨ R x), w x ≤ ∑ x with P x, w x + ∑ x with R x, w x := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := hw x
  by_cases hP : P x <;> by_cases hR : R x <;> simp [hP, hR, this]

/-- Resetting block `i` to a fresh code state acts on the errors as the block-linear map that
zeroes block `i`; the errors of the preparation are the fresh errors of the next round. -/
def resetMat {β : Type*} [DecidableEq β] (i : β) : Matrix β β F2 :=
  fun j k => if j = k ∧ j ≠ i then 1 else 0

theorem blin_resetMat {β Q : Type*} [Fintype β] [DecidableEq β] (i : β) (u : β × Q → F2)
    (j : β) (q : Q) : blin (resetMat i) u (j, q) = if j = i then 0 else u (j, q) := by
  simp only [blin, resetMat]
  rw [sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  by_cases h : j = i <;> simp [h]

variable {β κ Q ι : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q] [DecidableEq κ]
  [DecidableEq Q] {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ}

variable (HX) in
/-- A **wrong measured outcome** of block `m.2` after `m.1` rounds: the error of the block,
corrected by the decoder `decS₁` of one block from its perfect syndrome, ends outside `S`. -/
def MeasError (S : Submodule F2 (Q → F2)) {T : ℕ}
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)) (L : ℕ → (β × Q → F2) → β × Q → F2)
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : ℕ × β)
    (Φ : Finset (Fin T × ((β × Q) ⊕ (β × κ)))) : Prop :=
  blk (physG (bdiag HX) decS L m.1 Φ) m.2 +
    (decS₁ (HX *ᵥ blk (physG (bdiag HX) decS L m.1 Φ) m.2)).2 ∉ S

noncomputable instance (S : Submodule F2 (Q → F2)) {T : ℕ}
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)) (L : ℕ → (β × Q → F2) → β × Q → F2)
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : ℕ × β) :
    DecidablePred (MeasError (T := T) HX S decS L decS₁ m) :=
  Classical.decPred _

/-- **Several blocks with transversal gates and transversal measurements, decoded by single-shot
decoding.** Under the hypotheses of `blocks_memory_gates`, measure block `m.2` transversally after
`m.1 ≤ T` rounds for every `m ∈ Meas`, decoding the outcome with stopped states `decS₁` of one
block. A wrong measured outcome or a logical error at the end has probability at most
`(T + 1) ε_B + |Meas| ε₁`, where `ε_B` and `ε₁` are the failure bounds of one round on all blocks
and on one block. -/
theorem blocks_memory_gates_meas [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG T : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag HX) (bgen G) K) (σ, 0) (decS σ) ∧
      Terminal (bdiag HX) (bgen G) K (decS σ))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS₁ σ) ∧ Terminal HX G K (decS₁ σ))
    (Ms : ℕ → Matrix β β F2) {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hb : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ b)
    (Meas : Finset (ℕ × β)) (hMeas : ∀ m ∈ Meas, m.1 ≤ T)
    {w : Finset (Fin T × ((β × Q) ⊕ (β × κ))) → ℝ} {p : Fin T × ((β × Q) ⊕ (β × κ)) → ℝ}
    (h : IsLocalStochastic w p)
    {pQ pD q₀ q σ : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) ≤ σ ^ b)
    (hρQ : Real.sqrt ((a : ℝ) * σ) + Real.sqrt pQ ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρD : Real.sqrt pD ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hqD : Real.sqrt pD ≤ q ^ (20 * K + 1)) :
    ∑ Φ with (LogicalErrorG (bdiag HX) (bstab S) decS (fun s => blin (Ms s)) Φ ∨
        ∃ m ∈ Meas, MeasError HX S decS (fun s => blin (Ms s)) decS₁ m Φ), w Φ ≤
      ((T : ℝ) + 1) * ((Fintype.card ((β × Q) ⊕ (β × κ)) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) +
      #Meas * ((Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) := by
  classical
  set L : ℕ → (β × Q → F2) → β × Q → F2 := fun s => blin (Ms s)
  obtain ⟨rep, htrack, hfail, hLS⟩ := single_shot_rounds_gates
    (fun _ hz => bdiag_mulVec_of_mem hS0 hz) (fun _ hx hW => mem_bstab_of_dist hdist hx hW)
    (key_bdiag hkey) (card_nbr_bdiag_le hcol) ht ht1 (card_neighborFinset_bdiag_le hΔG) hΔG1
    decS hdecS L (fun s => blin_add (Ms s)) (fun s _ hz => blin_mem_bstab (Ms s) hz)
    (fun s => blinNbr (Ms s)) (fun s => blin_local (Ms s))
    (fun s => card_blinNbr_le (Ms s) (ha s)) (fun s => card_fanout_blin_le (Ms s) (hb s)) h
    hpQ0 hpD0 hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1 hr hσ0 hσ1 hρσ hρQ hρD hqD
  set M := (1 + 2 * K) * (1 + Δ)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set failB := (Fintype.card ((β × Q) ⊕ (β × κ)) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
    (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)
  set fail1 := (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
    (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)
  set ρ := 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) with hρdef
  have hr0 : 0 ≤ 2 * Real.exp 1 * (ΔG : ℝ) * q := by positivity
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  have hqM1 : q₀ ^ M ≤ 1 := pow_le_one₀ hq₀0 hq₀1
  have haσ0 : 0 ≤ (a : ℝ) * σ := by positivity
  have haσM : (a : ℝ) * σ ≤ q₀ ^ M := by
    have hs : Real.sqrt ((a : ℝ) * σ) ≤ q₀ ^ M :=
      le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hρQ
    calc (a : ℝ) * σ = Real.sqrt ((a : ℝ) * σ) * Real.sqrt ((a : ℝ) * σ) :=
          (Real.mul_self_sqrt haσ0).symm
      _ ≤ Real.sqrt ((a : ℝ) * σ) * 1 :=
          mul_le_mul_of_nonneg_left (hs.trans hqM1) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((a : ℝ) * σ) := mul_one _
      _ ≤ q₀ ^ M := hs
  have hρM : ρ ≤ q₀ ^ M :=
    calc ρ ≤ σ ^ b := hρσ
      _ ≤ σ ^ 1 := pow_le_pow_of_le_one hσ0 hσ1 hb1
      _ = σ := pow_one σ
      _ ≤ (a : ℝ) * σ := le_mul_of_one_le_left hσ0 (by exact_mod_cast ha1)
      _ ≤ q₀ ^ M := haσM
  -- The final round and the measurements fail rarely.
  have hfin : ∑ Φ with ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ) ∅), w Φ ≤
      failB :=
    sum_not_noFrac_mk_le hM1 (card_neighborFinset_bdiag_le hΔG) hΔG1 ht1 h (residG rep L T) hρ0
      hρM hq₀0 hq₀1 hr₀ (hLS T le_rfl)
  have hmeas : ∀ m ∈ Meas,
      ∑ Φ with ¬ NoFrac HX G M t (mk (blk (residG rep L m.1 Φ) m.2) ∅), w Φ ≤ fail1 := by
    intro m hm
    refine sum_not_noFrac_mk_le hM1 hΔG hΔG1 ht1 h (fun Φ => blk (residG rep L m.1 Φ) m.2) hρ0
      hρM hq₀0 hq₀1 hr₀ fun A => ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
      fun y hy => ?_⟩) fun _ _ _ => h.nonneg _)
      ((hLS m.1 (hMeas m hm) (A.map (Function.Embedding.sectR m.2 Q))).trans_eq (by
        rw [card_map]))
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
    exact (mem_filter.1 hΦ).2 x hx
  -- The union bound.
  have hsub : ∀ Φ : Finset (Fin T × ((β × Q) ⊕ (β × κ))),
      (LogicalErrorG (bdiag HX) (bstab S) decS L Φ ∨
      ∃ m ∈ Meas, MeasError HX S decS L decS₁ m Φ) →
      ((∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ)) ∨
        ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ) ∅)) ∨
      ∃ m ∈ Meas, ¬ NoFrac HX G M t (mk (blk (residG rep L m.1 Φ) m.2) ∅) := by
    intro Φ hΦ
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hgood, hgfin⟩, hgmeas⟩ := hcon
    rcases hΦ with hΦ | ⟨m, hm, hΦ⟩
    · exact hΦ (add_corr_mem_of_noFrac (fun _ hz => bdiag_mulVec_of_mem hS0 hz)
        (fun _ hx hW => mem_bstab_of_dist hdist hx hW) (key_bdiag hkey) (card_nbr_bdiag_le hcol)
        ht decS hdecS (htrack Φ T fun s hs => hgood s (mem_range.2 hs)) hgfin)
    · have hmem := htrack Φ m.1 fun s hs =>
        hgood s (mem_range.2 (lt_of_lt_of_le hs (hMeas m hm)))
      exact hΦ (add_corr_mem_of_noFrac hS0 hdist hkey hcol ht decS₁ hdecS₁ (hmem m.2)
        (hgmeas m hm))
  have hw0 : ∀ Φ, 0 ≤ w Φ := h.nonneg
  calc ∑ Φ with (LogicalErrorG (bdiag HX) (bstab S) decS L Φ ∨
        ∃ m ∈ Meas, MeasError HX S decS L decS₁ m Φ), w Φ
      ≤ ∑ Φ with (((∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ)) ∨
          ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ) ∅)) ∨
          ∃ m ∈ Meas, ¬ NoFrac HX G M t (mk (blk (residG rep L m.1 Φ) m.2) ∅)), w Φ :=
        sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
          hsub Φ (mem_filter.1 hΦ).2⟩) fun Φ _ _ => hw0 Φ
    _ ≤ (∑ Φ with ∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ), w Φ +
          ∑ Φ with ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ) ∅), w Φ) +
          ∑ Φ with ∃ m ∈ Meas, ¬ NoFrac HX G M t (mk (blk (residG rep L m.1 Φ) m.2) ∅),
            w Φ :=
        by
          have h1 := sum_or_le hw0
            (fun Φ => (∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ)) ∨
              ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ) ∅))
            (fun Φ => ∃ m ∈ Meas, ¬ NoFrac HX G M t (mk (blk (residG rep L m.1 Φ) m.2) ∅))
          have h2 := sum_or_le hw0
            (fun Φ => ∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ))
            (fun Φ => ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ) ∅))
          linarith
    _ ≤ (∑ s ∈ range T, ∑ Φ with ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ), w Φ +
          failB) +
          ∑ m ∈ Meas, ∑ Φ with ¬ NoFrac HX G M t (mk (blk (residG rep L m.1 Φ) m.2) ∅),
            w Φ :=
        add_le_add (add_le_add (sum_exists_le hw0 (range T) _) hfin) (sum_exists_le hw0 Meas _)
    _ ≤ (∑ _s ∈ range T, failB + failB) + ∑ _m ∈ Meas, fail1 :=
        add_le_add (add_le_add (sum_le_sum fun s hs => hfail s (mem_range.1 hs)) le_rfl)
          (sum_le_sum hmeas)
    _ = ((T : ℝ) + 1) * failB + #Meas * fail1 := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        ring

end SingleShotBlocks

namespace HGPSSF

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition and real powers unfold
through `npowRec`, so checking a strict inequality involving `q ^ 202` can make Lean unfold the
power `202` times. Keep `<` on `ℝ` opaque in this namespace. -/
attribute [local irreducible] Real.instLT

open SingleShotBlocks

/-- **Transversal gates and transversal measurements on blocks of a code with the single-shot
key, with single-shot decoding** (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1 and
Section 1, per code). Let the checks `HX : Matrix κ Q F2` and the generator supports `G` have
degrees at most `r ≥ 1`: every qubit in at most `r` checks and `r` generators, every check and
every generator on at most `2 r` qubits. Let the stabilizers `S` have zero syndrome, let every
vector of zero syndrome and weight below `W` lie in `S`, and let `HX` satisfy the good-flip
hypothesis `SingleShot.Key` with `K = 5` below `W`. Take blocks `β`, block-linear gates
`blin (Ms s)` with at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column, transversal
measurements of block `m.2` after `m.1 ≤ T` rounds for `m ∈ Meas`, every `t ≥ 1` with
`(11 + 10 r) t ≤ W`, and stopped decoder states `decS` of the blocks and `decS₁` of one block. If
the spacetime faults are local stochastic with rates at most `p_th(r, a, d)`, a wrong measured
outcome or a logical error at the end has probability at most
`(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem blocks_gates_meas_threshold {κ Q ι : Type*} [Fintype κ] [Fintype Q] [Fintype ι]
    [DecidableEq κ] [DecidableEq Q] {HX : Matrix κ Q F2} {G : ι → Finset Q}
    {S : Submodule F2 (Q → F2)} {r W : ℕ} (hr : 1 ≤ r) (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S 5 W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ r) (hrow : ∀ k, #(univ.filter (HX k · ≠ 0)) ≤ r + r)
    (hgen : ∀ q, #(univ.filter (q ∈ G ·)) ≤ r) (hsize : ∀ i, #(G i) ≤ r + r) {t T : ℕ}
    (ht1 : 1 ≤ t) (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (Meas : Finset (ℕ × β)) (hMeas : ∀ m ∈ Meas, m.1 ≤ T)
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag HX) (bgen G) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag HX) (bgen G) 5 (decS σ))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step HX G 5) (σ, 0) (decS₁ σ) ∧ Terminal HX G 5 (decS₁ σ))
    {w : Finset (Fin T × ((β × Q) ⊕ (β × κ))) → ℝ} {p : Fin T × ((β × Q) ⊕ (β × κ)) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pthGate r a d) :
    ∑ Φ with (LogicalErrorG (bdiag HX) (bstab S) decS (fun s => blin (Ms s)) Φ ∨
      ∃ m ∈ Meas, MeasError HX S decS (fun s => blin (Ms s)) decS₁ m Φ), w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × κ)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
      #Meas * (2 * (Fintype.card (Q ⊕ κ) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  classical
  set q₀ := thrQ₀ r
  set σ := gateSigma r a
  set q := gateQ r a d
  have hq₀0 : 0 < q₀ := thrQ₀_pos hr
  have hq₀1 : q₀ ≤ 1 := thrQ₀_le_one hr
  have hσ0 : 0 < σ := gateSigma_pos hr ha1
  have hσ1 : σ ≤ 1 := gateSigma_le_one hr ha1
  have hq0 : 0 < q := gateQ_pos hr ha1
  have hqq₀ : q ≤ q₀ := min_le_left _ _
  have hq1 : q ≤ 1 := hqq₀.trans hq₀1
  have hx₀ : 2 * Real.exp 1 * (degG r : ℝ) * q₀ = 1 / 2 := two_e_deg_thrQ₀ hr
  have hx : 2 * Real.exp 1 * (degG r : ℝ) * q ≤ 1 / 2 := by
    rw [← hx₀]
    gcongr
  have hx0 : 0 ≤ 2 * Real.exp 1 * (degG r : ℝ) * q := by positivity
  have hpth0 : 0 < pthGate r a d := pthGate_pos hr ha1
  have hqM : 0 ≤ q₀ ^ expM r / 2 := by positivity
  have hpQ : ∀ s x, p (s, .inl x) ≤ pthGate r a d := fun s x => hp _
  have hpD : ∀ s k, p (s, .inr k) ≤ pthGate r a d := fun s k => hp _
  have hsq : q₀ ^ (2 * expM r) / 4 = (q₀ ^ expM r / 2) ^ 2 := by ring
  have hpthQ : Real.sqrt (pthGate r a d) ≤ q₀ ^ expM r / 2 :=
    sqrt_le_of_le_sq hqM (hsq ▸ min_le_left _ _)
  have hpthD : Real.sqrt (pthGate r a d) ≤ q ^ 101 := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    rw [← pow_mul]
    exact min_le_right _ _
  have haσ : Real.sqrt ((a : ℝ) * σ) ≤ q₀ ^ expM r / 2 := by
    refine sqrt_le_of_le_sq hqM (le_of_eq ?_)
    have : (0 : ℝ) < a := by exact_mod_cast ha1
    simp only [σ, gateSigma]
    field_simp
    ring
  have hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (degG r : ℝ) * q) ≤ σ ^ d := by
    have hden : 1 / 2 ≤ 1 - 2 * Real.exp 1 * (degG r : ℝ) * q := by linarith
    have hq' : q ≤ σ ^ d / (4 * Real.exp 1) := min_le_right _ _
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    calc 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (degG r : ℝ) * q)
        ≤ 2 * Real.exp 1 * q / (1 / 2) := by gcongr
      _ = 4 * Real.exp 1 * q := by ring
      _ ≤ 4 * Real.exp 1 * (σ ^ d / (4 * Real.exp 1)) := by gcongr
      _ = σ ^ d := by field_simp
  have eD : degG r = r * (r + r) + r * (r + r) + r + (r + r) := rfl
  have eM : expM r = (1 + 2 * 5) * (1 + r) := by unfold expM; ring
  rw [eD] at hx₀ hx hρσ
  rw [eM] at haσ hpthQ
  have hq₀M : 0 ≤ q₀ ^ ((1 + 2 * 5) * (1 + r)) := by positivity
  have ht' : (1 + 2 * 5 * (r + 1)) * t ≤ W := by
    have : 1 + 2 * 5 * (r + 1) = 11 + 10 * r := by ring
    rw [this]
    exact ht
  have hG1 : 1 ≤ r * (r + r) + r * (r + r) + r + (r + r) := by
    have := degG_pos hr
    rwa [eD] at this
  have hbound := blocks_memory_gates_meas (K := 5) (Δ := r) hS0 hdist hkey hcol ht' ht1
    (card_neighborFinset_le hcol hrow hgen hsize) hG1 decS hdecS decS₁ hdecS₁ Ms ha1 hd1 ha hd
    Meas hMeas h hpth0.le hpth0.le hpQ hpD hq₀0.le hq₀1
    (by linarith) hq0.le hq1 (by linarith) hσ0.le hσ1 hρσ (by linarith) (by linarith) hpthD
  refine hbound.trans_eq ?_
  rw [eD, hx₀]
  ring

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates and transversal measurements on blocks of the hypergraph product of one
code, with single-shot decoding** (Fawzi–Grospellier–Leverrier, Theorem 1 and Section 1, per
code). Let `H` have column and row weights at most `r`, let the small-set-flip decoder of
`hgp H H` satisfy the expansion key at width `W`, and let `hgp H H` have `Z`-distance at least
`W`. Take blocks `β`, block-linear gates `blin (Ms s)` with at most `a ≥ 1` nonzero entries per
row and `d ≥ 1` per column, transversal measurements of block `m.2` after `m.1 ≤ T` rounds for
`m ∈ Meas`, every `t ≥ 1` with `(11 + 10 r) t ≤ W`, and stopped decoder states `decS` of the
blocks and `decS₁` of one block. If the spacetime faults are local stochastic with rates at most
`p_th(r, a, d)`, a wrong measured outcome or a logical error at the end has probability at most
`(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t`. This is
`blocks_gates_meas_threshold` for `hgp H H`. -/
theorem hgp_blocks_gates_meas_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (Meas : Finset (ℕ × β)) (hMeas : ∀ m ∈ Meas, m.1 ≤ T)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    {w : Finset (Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) → ℝ}
    {p : Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι))) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pthGate r a d) :
    ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
        (fun s => blin (Ms s)) Φ ∨
      ∃ m ∈ Meas, MeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m Φ), w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
      #Meas * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  exact blocks_gates_meas_threshold hr (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist' hkey
    (card_nbr_hgpHX_le hcn hrn) (card_row_hgpHX_le hcn hrn) (card_gensOf_le hcn hrn)
    (card_gen_le hcn hrn) ht1 ht β Ms ha1 hd1 ha hd Meas hMeas decS hdecS decS₁ hdecS₁ h hp

-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates and transversal measurements on blocks of hypergraph-product codes,
with single-shot decoding.** For `121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, some Gallager
code `H` has a hypergraph product with at least `(n - c b)²` logical qubits and both distances
greater than `A`, such that the following holds. Take blocks `β`, block-linear gates `blin (Ms s)`
with at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column, transversal measurements of
block `m.2` after `m.1 ≤ T` rounds for `m ∈ Meas`, every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, and
stopped decoder states `decS` of the blocks and `decS₁` of one block. If the spacetime faults are
local stochastic with rates at most `p_th(r, a, d)`, a wrong measured outcome or a logical error
at the end has probability at most
`(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t`, where `V_B` and `V`
are the qubits and checks of all blocks and of one block. -/
theorem exists_hgp_blocks_gates_meas_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (Meas : Finset (ℕ × β)), (∀ m ∈ Meas, m.1 ≤ T) →
      ∀ (decS : (β × ((Fin c × Fin b) × (Fin b × Fin r)) → F2) →
          (β × ((Fin c × Fin b) × (Fin b × Fin r)) → F2) ×
            (β × Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (decS₁ : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
      ∀ (w : Finset (Fin T × ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
          (β × ((Fin c × Fin b) × (Fin b × Fin r))))) → ℝ)
        (p : Fin T × ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
          (β × ((Fin c × Fin b) × (Fin b × Fin r)))) → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pthGate r a d) →
        ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
            (fun s => blin (Ms s)) Φ ∨
          ∃ m ∈ Meas, MeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m Φ),
            w Φ ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
              (β × ((Fin c × Fin b) × (Fin b × Fin r)))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
          #Meas * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht β _ _ Ms a d ha1 hd1 ha hd Meas hMeas
    decS hdecS decS₁ hdecS₁ w p h hp => hgp_blocks_gates_meas_threshold (by omega)
      (key40 hUA40 hUB40) hdist (fun j => (hcn j).trans_le hc) (fun i => (hrn i).le) ht1 ht β Ms
      ha1 hd1 ha hd Meas hMeas decS hdecS decS₁ hdecS₁ h hp⟩

end HGPSSF
