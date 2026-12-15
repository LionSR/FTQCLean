/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotMeasure
import FTQCLean.FT.HGPSingleShotGates
import FTQCLean.FT.SingleShotCSS

/-!
# Transversal measurements with noisy read-out between single-shot rounds

`FTQCLean.FT.SingleShotMeasure` decodes a transversal measurement of a block from a perfect
read-out of its data. In this file each read-out bit can be flipped. The read-out flips are
further faults of the spacetime noise, at the locations `Fin (T + 1) × (β × Q)`: block `i` read
after `s` rounds has its bit `q` flipped when `(s, (i, q))` is faulty. The faults of the rounds and
of the read-out together are local stochastic.

The decoder of one block runs on the measured bits, the data plus the read-out flips. The data is
a good representative plus a local stochastic residual of parameter `ρ`. The read-out flips add to
that residual. A residual of parameter `ρ` plus fresh faults of rate `p_R` has parameter
`(√ρ + √p_R)²` (`SingleShotPerc.sum_add_readF_le`). So one decoding fails rarely once
`√(a σ) + √p_R ≤ q₀^M`, which holds below `p_th(r, a, d)` for `hgp H H`.

## Main statements

* `SingleShotPerc.sum_add_readF_le`: a local stochastic residual plus fresh local stochastic
  flips is local stochastic.
* `SingleShotBlocks.NoisyMeasError`, `SingleShotBlocks.blocks_memory_gates_noisy_meas`: blocks
  with gates and transversal measurements with noisy read-out.
* `HGPSSF.blocks_gates_noisy_meas_threshold`: the same below `p_th(r, a, d)` for any checks
  with the single-shot key, distance and degree bounds.
* `HGPSSF.hgp_blocks_gates_noisy_meas_threshold`: its instance on blocks of `hgp H H` for any
  `H : Matrix κ ι F2` with the single-shot key.
* `HGPSSF.exists_hgp_blocks_gates_noisy_meas_threshold`: its instance on a Gallager code.
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace SingleShotPerc

/-- The flips at the locations `e x` of a fault path `Φ`. -/
def readF {Ω Q : Type*} [DecidableEq Ω] (e : Q → Ω) (Φ : Finset Ω) : Q → F2 :=
  fun x => if e x ∈ Φ then 1 else 0

/-- **A local stochastic residual plus fresh local stochastic flips is local stochastic**: if the
support of `v Φ` contains `A` with probability at most `ρ^{|A|}` and the flips `readF e Φ` sit at
locations of rate at most `p_R`, then the support of `v Φ + readF e Φ` contains `A` with
probability at most `(√ρ + √p_R)^{|A|}`. -/
theorem sum_add_readF_le {Ω Q : Type*} [Fintype Ω] [DecidableEq Ω]
    {w : Finset Ω → ℝ} {p : Ω → ℝ} (h : IsLocalStochastic w p) {e : Q → Ω}
    (he : Function.Injective e) {ρ pR : ℝ} (hρ0 : 0 ≤ ρ) (hpR0 : 0 ≤ pR)
    (hpR : ∀ x, p (e x) ≤ pR) (v : Finset Ω → Q → F2)
    (hres : ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, v Φ x ≠ 0, w Φ ≤ ρ ^ #A) (A : Finset Q) :
    ∑ Φ with ∀ x ∈ A, v Φ x + readF e Φ x ≠ 0, w Φ ≤ (Real.sqrt ρ + Real.sqrt pR) ^ #A := by
  classical
  have hp0 : ∀ l, 0 ≤ p l := fun l =>
    (sum_nonneg fun Φ _ => h.nonneg Φ).trans ((h.sum_superset_le {l}).trans_eq (prod_singleton _ _))
  set E : Finset Q → Finset Ω → Prop := fun A₁ Φ =>
    (∀ x ∈ A₁, v Φ x ≠ 0) ∧ (A \ A₁).image e ⊆ Φ
  have hcover : ∀ Φ, (∀ x ∈ A, v Φ x + readF e Φ x ≠ 0) → ∃ A₁ ∈ A.powerset, E A₁ Φ := by
    intro Φ hA
    refine ⟨A.filter fun x => v Φ x ≠ 0, mem_powerset.2 (filter_subset _ _),
      fun x hx => (mem_filter.1 hx).2, ?_⟩
    intro l hl
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
    rw [mem_sdiff, mem_filter, not_and, not_not] at hx
    have h1 := hA x hx.1
    rw [hx.2 hx.1, zero_add] at h1
    by_contra hn
    exact h1 (by simp [readF, hn])
  have hE : ∀ A₁ ∈ A.powerset, ∑ Φ with E A₁ Φ, w Φ ≤
      Real.sqrt ρ ^ #A₁ * Real.sqrt pR ^ (#A - #A₁) := by
    intro A₁ hA₁
    have hA₁A := mem_powerset.1 hA₁
    have h1 : ∑ Φ with E A₁ Φ, w Φ ≤ ρ ^ #A₁ :=
      (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 hΦ).2.1⟩) fun _ _ _ => h.nonneg _).trans (hres A₁)
    have h2 : ∑ Φ with E A₁ Φ, w Φ ≤ pR ^ (#A - #A₁) := by
      refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 hΦ).2.2⟩) fun _ _ _ => h.nonneg _).trans ?_
      refine (h.sum_superset_le _).trans ?_
      calc ∏ l ∈ (A \ A₁).image e, p l ≤ ∏ _l ∈ (A \ A₁).image e, pR :=
            prod_le_prod₀ (fun l _ => hp0 l) fun l hl => by
              obtain ⟨x, _, rfl⟩ := mem_image.1 hl
              exact hpR x
        _ = pR ^ (#A - #A₁) := by
            rw [prod_const, card_image_of_injective _ he, card_sdiff_of_subset hA₁A]
    refine (le_sqrt_mul_of_le (sum_nonneg fun _ _ => h.nonneg _) h1 h2).trans_eq ?_
    rw [Real.sqrt_mul (pow_nonneg hρ0 _), sqrt_pow_eq hρ0, sqrt_pow_eq hpR0]
  calc ∑ Φ with ∀ x ∈ A, v Φ x + readF e Φ x ≠ 0, w Φ
      ≤ ∑ Φ ∈ A.powerset.biUnion fun A₁ => univ.filter (E A₁), w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _
        obtain ⟨A₁, hA₁, hE⟩ := hcover Φ (mem_filter.1 hΦ).2
        exact mem_biUnion.2 ⟨A₁, hA₁, mem_filter.2 ⟨mem_univ _, hE⟩⟩
    _ ≤ ∑ A₁ ∈ A.powerset, ∑ Φ with E A₁ Φ, w Φ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ fun _ => h.nonneg _
    _ ≤ ∑ A₁ ∈ A.powerset, Real.sqrt ρ ^ #A₁ * Real.sqrt pR ^ (#A - #A₁) := sum_le_sum hE
    _ = (Real.sqrt ρ + Real.sqrt pR) ^ #A := sum_pow_mul_eq_add_pow _ _ _

end SingleShotPerc

namespace SingleShotBlocks

open SingleShotCSS

variable {β κ Q ι : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q] [DecidableEq κ]
  [DecidableEq Q] {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ}

/-- The read-out flips of block `m.2` measured after `m.1` rounds. -/
def readout {T : ℕ} (m : Fin (T + 1) × β)
    (Φ : Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q)))) : Q → F2 :=
  readF (fun x => .inr (m.1, (m.2, x))) Φ

variable (HX) in
/-- A **wrong measured outcome with noisy read-out**: the measured bits of block `m.2` after
`m.1` rounds, its data plus the read-out flips, corrected by the decoder `decS₁` of one block
from their syndrome, end outside `S`. -/
def NoisyMeasError (S : Submodule F2 (Q → F2)) {T : ℕ}
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)) (L : ℕ → (β × Q → F2) → β × Q → F2)
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (Φ : Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q)))) : Prop :=
  blk (physG (bdiag HX) decS L m.1 Φ.toLeft) m.2 + readout m Φ +
    (decS₁ (HX *ᵥ (blk (physG (bdiag HX) decS L m.1 Φ.toLeft) m.2 + readout m Φ))).2 ∉ S

noncomputable instance (S : Submodule F2 (Q → F2)) {T : ℕ}
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2)) (L : ℕ → (β × Q → F2) → β × Q → F2)
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β) :
    DecidablePred (NoisyMeasError HX S decS L decS₁ m) :=
  Classical.decPred _

/-- **Several blocks with transversal gates and transversal measurements with noisy read-out,
decoded by single-shot decoding.** The spacetime faults of the rounds and the read-out flips are
local stochastic, with rates `p_Q` (qubits), `p_D` (syndrome bits) and `p_R` (read-out bits).
Under the hypotheses of `blocks_memory_gates_meas`, with also `√(a σ) + √p_R ≤ q₀^M`, a wrong
measured outcome or a logical error at the end has probability at most
`(T + 1) ε_B + |Meas| ε₁`. -/
theorem blocks_memory_gates_noisy_meas [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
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
    (Meas : Finset (Fin (T + 1) × β))
    {w : Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q))) → ℝ}
    {p : (Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q)) → ℝ}
    (h : IsLocalStochastic w p)
    {pQ pD pR q₀ q σ : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD) (hpR0 : 0 ≤ pR)
    (hpQ : ∀ s x, p (.inl (s, .inl x)) ≤ pQ) (hpD : ∀ s k, p (.inl (s, .inr k)) ≤ pD)
    (hpR : ∀ s x, p (.inr (s, x)) ≤ pR)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) ≤ σ ^ b)
    (hρQ : Real.sqrt ((a : ℝ) * σ) + Real.sqrt pQ ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρR : Real.sqrt ((a : ℝ) * σ) + Real.sqrt pR ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρD : Real.sqrt pD ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hqD : Real.sqrt pD ≤ q ^ (20 * K + 1)) :
    ∑ Φ with (LogicalErrorG (bdiag HX) (bstab S) decS (fun s => blin (Ms s)) Φ.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError HX S decS (fun s => blin (Ms s)) decS₁ m Φ), w Φ ≤
      ((T : ℝ) + 1) * ((Fintype.card ((β × Q) ⊕ (β × κ)) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) +
      #Meas * ((Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) := by
  classical
  set L : ℕ → (β × Q → F2) → β × Q → F2 := fun s => blin (Ms s)
  have h' := isLocalStochastic_toLeft h
  obtain ⟨rep, htrack, hfail, hLS⟩ := single_shot_rounds_gates
    (fun _ hz => bdiag_mulVec_of_mem hS0 hz) (fun _ hx hW => mem_bstab_of_dist hdist hx hW)
    (key_bdiag hkey) (card_nbr_bdiag_le hcol) ht ht1 (card_neighborFinset_bdiag_le hΔG) hΔG1
    decS hdecS L (fun s => blin_add (Ms s)) (fun s _ hz => blin_mem_bstab (Ms s) hz)
    (fun s => blinNbr (Ms s)) (fun s => blin_local (Ms s))
    (fun s => card_blinNbr_le (Ms s) (ha s)) (fun s => card_fanout_blin_le (Ms s) (hb s)) h'
    hpQ0 hpD0 (fun s x => hpQ s x) (fun s k => hpD s k) hq₀0 hq₀1 hr₀ hq0 hq1 hr hσ0 hσ1 hρσ
    hρQ hρD hqD
  set M := (1 + 2 * K) * (1 + Δ)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set failB := (Fintype.card ((β × Q) ⊕ (β × κ)) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
    (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)
  set fail1 := (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
    (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)
  set ρ := 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) with hρdef
  have hr0 : 0 ≤ 2 * Real.exp 1 * (ΔG : ℝ) * q := by positivity
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  have hqM0 : 0 ≤ q₀ ^ M := pow_nonneg hq₀0 _
  have hqM1 : q₀ ^ M ≤ 1 := pow_le_one₀ hq₀0 hq₀1
  have haσ0 : 0 ≤ (a : ℝ) * σ := by positivity
  have hρaσ : ρ ≤ (a : ℝ) * σ :=
    calc ρ ≤ σ ^ b := hρσ
      _ ≤ σ ^ 1 := pow_le_pow_of_le_one hσ0 hσ1 hb1
      _ = σ := pow_one σ
      _ ≤ (a : ℝ) * σ := le_mul_of_one_le_left hσ0 (by exact_mod_cast ha1)
  have haσM : (a : ℝ) * σ ≤ q₀ ^ M := by
    have hs : Real.sqrt ((a : ℝ) * σ) ≤ q₀ ^ M :=
      le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hρQ
    calc (a : ℝ) * σ = Real.sqrt ((a : ℝ) * σ) * Real.sqrt ((a : ℝ) * σ) :=
          (Real.mul_self_sqrt haσ0).symm
      _ ≤ Real.sqrt ((a : ℝ) * σ) * 1 :=
          mul_le_mul_of_nonneg_left (hs.trans hqM1) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((a : ℝ) * σ) := mul_one _
      _ ≤ q₀ ^ M := hs
  have hρM : ρ ≤ q₀ ^ M := hρaσ.trans haσM
  -- The parameter of a read-out residual.
  set ρR := Real.sqrt ρ + Real.sqrt pR
  have hρR0 : 0 ≤ ρR := by positivity
  have hρRM : ρR ≤ q₀ ^ M := le_trans (add_le_add_left (Real.sqrt_le_sqrt hρaσ) _) hρR
  -- The rounds and the final round fail rarely.
  have hround : ∀ s < T,
      ∑ Φ with ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ.toLeft), w Φ ≤ failB := by
    intro s hs
    rw [← sum_push_filter w Finset.toLeft
      (fun Φ => ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ))]
    exact hfail s hs
  have hfin : ∑ Φ with ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ.toLeft) ∅),
      w Φ ≤ failB := by
    rw [← sum_push_filter w Finset.toLeft
      (fun Φ => ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ) ∅))]
    exact sum_not_noFrac_mk_le hM1 (card_neighborFinset_bdiag_le hΔG) hΔG1 ht1 h'
      (residG rep L T) hρ0 hρM hq₀0 hq₀1 hr₀ (hLS T le_rfl)
  -- The measurements fail rarely.
  have hmeas : ∀ m ∈ Meas, ∑ Φ with ¬ NoFrac HX G M t
      (mk (blk (residG rep L m.1 Φ.toLeft) m.2 + readout m Φ) ∅), w Φ ≤ fail1 := by
    intro m _
    refine sum_not_noFrac_mk_le hM1 hΔG hΔG1 ht1 h
      (fun Φ => blk (residG rep L m.1 Φ.toLeft) m.2 + readout m Φ) hρR0 hρRM hq₀0 hq₀1 hr₀
      fun A => ?_
    have he : Function.Injective fun x : Q =>
        (Sum.inr (m.1, (m.2, x)) : (Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q))) :=
      fun x y hxy => by simpa using hxy
    have hres : ∀ A' : Finset Q,
        ∑ Φ with ∀ x ∈ A', blk (residG rep L m.1 Φ.toLeft) m.2 x ≠ 0, w Φ ≤ ρ ^ #A' := by
      intro A'
      rw [← sum_push_filter w Finset.toLeft
          (fun Φ => ∀ x ∈ A', blk (residG rep L m.1 Φ) m.2 x ≠ 0)]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        fun y hy => ?_⟩) fun _ _ _ => h'.nonneg _)
        ((hLS m.1 (Nat.lt_succ_iff.mp m.1.isLt)
          (A'.map (Function.Embedding.sectR m.2 Q))).trans_eq (by rw [card_map]))
      obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact (mem_filter.1 hΦ).2 x hx
    have key := sum_add_readF_le h he hρ0 hpR0 (fun x => hpR _ _)
      (fun Φ => blk (residG rep L m.1 Φ.toLeft) m.2)
      (fun A' => by convert hres A' using 2; ext Φ; simp only [mem_filter]) A
    convert key using 2
    ext Φ
    simp only [mem_filter]
    rfl
  -- The union bound.
  have hsub : ∀ Φ, (LogicalErrorG (bdiag HX) (bstab S) decS L Φ.toLeft ∨
      ∃ m ∈ Meas, NoisyMeasError HX S decS L decS₁ m Φ) →
      ((∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ.toLeft)) ∨
        ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ.toLeft) ∅)) ∨
      ∃ m ∈ Meas, ¬ NoFrac HX G M t
        (mk (blk (residG rep L m.1 Φ.toLeft) m.2 + readout m Φ) ∅) := by
    intro Φ hΦ
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hgood, hgfin⟩, hgmeas⟩ := hcon
    rcases hΦ with hΦ | ⟨m, hm, hΦ⟩
    · exact hΦ (add_corr_mem_of_noFrac (fun _ hz => bdiag_mulVec_of_mem hS0 hz)
        (fun _ hx hW => mem_bstab_of_dist hdist hx hW) (key_bdiag hkey) (card_nbr_bdiag_le hcol)
        ht decS hdecS (htrack Φ.toLeft T fun s hs => hgood s (mem_range.2 hs)) hgfin)
    · have hmem := htrack Φ.toLeft m.1 fun s hs =>
        hgood s (mem_range.2 (lt_of_lt_of_le hs (Nat.lt_succ_iff.mp m.1.isLt)))
      have hmem' : (blk (physG (bdiag HX) decS L m.1 Φ.toLeft) m.2 + readout m Φ) +
          (blk (residG rep L m.1 Φ.toLeft) m.2 + readout m Φ) ∈ S := by
        have h2 := hmem m.2
        rw [blk_add] at h2
        convert h2 using 1
        funext x
        simp only [Pi.add_apply]
        rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
      exact hΦ (add_corr_mem_of_noFrac hS0 hdist hkey hcol ht decS₁ hdecS₁ hmem'
        (hgmeas m hm))
  have hw0 : ∀ Φ, 0 ≤ w Φ := h.nonneg
  calc ∑ Φ with (LogicalErrorG (bdiag HX) (bstab S) decS L Φ.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError HX S decS L decS₁ m Φ), w Φ
      ≤ ∑ Φ with (((∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ.toLeft)) ∨
          ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ.toLeft) ∅)) ∨
          ∃ m ∈ Meas, ¬ NoFrac HX G M t
            (mk (blk (residG rep L m.1 Φ.toLeft) m.2 + readout m Φ) ∅)), w Φ :=
        sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
          hsub Φ (mem_filter.1 hΦ).2⟩) fun Φ _ _ => hw0 Φ
    _ ≤ (∑ Φ with ∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ.toLeft), w Φ +
          ∑ Φ with ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ.toLeft) ∅), w Φ) +
          ∑ Φ with ∃ m ∈ Meas, ¬ NoFrac HX G M t
            (mk (blk (residG rep L m.1 Φ.toLeft) m.2 + readout m Φ) ∅), w Φ := by
        have h1 := sum_or_le hw0
          (fun Φ => (∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ.toLeft)) ∨
            ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ.toLeft) ∅))
          (fun Φ => ∃ m ∈ Meas, ¬ NoFrac HX G M t
            (mk (blk (residG rep L m.1 Φ.toLeft) m.2 + readout m Φ) ∅))
        have h2 := sum_or_le hw0
          (fun Φ => ∃ s ∈ range T, ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ.toLeft))
          (fun Φ => ¬ NoFrac (bdiag HX) (bgen G) M t (mk (residG rep L T Φ.toLeft) ∅))
        linarith
    _ ≤ (∑ s ∈ range T, ∑ Φ with ¬ NoFrac (bdiag HX) (bgen G) M t (effG rep L s Φ.toLeft),
            w Φ + failB) +
          ∑ m ∈ Meas, ∑ Φ with ¬ NoFrac HX G M t
            (mk (blk (residG rep L m.1 Φ.toLeft) m.2 + readout m Φ) ∅), w Φ :=
        add_le_add (add_le_add (sum_exists_le hw0 (range T) _) hfin) (sum_exists_le hw0 Meas _)
    _ ≤ (∑ _s ∈ range T, failB + failB) + ∑ _m ∈ Meas, fail1 :=
        add_le_add (add_le_add (sum_le_sum fun s hs => hround s (mem_range.1 hs)) le_rfl)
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

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates and transversal measurements with noisy read-out on blocks of a code
with the single-shot key, with single-shot decoding.** Let the checks `HX : Matrix κ Q F2` and
the generator supports `G` have degrees at most `r ≥ 1`: every qubit in at most `r` checks and
`r` generators, every check and every generator on at most `2 r` qubits. Let the stabilizers `S`
have zero syndrome, let every vector of zero syndrome and weight below `W` lie in `S`, and let
`HX` satisfy the good-flip hypothesis `SingleShot.Key` with `K = 5` below `W`. Take blocks `β`,
block-linear gates `blin (Ms s)` with at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per
column, transversal measurements of block `m.2` after `m.1 ≤ T` rounds for `m ∈ Meas`, `t ≥ 1`
with `(11 + 10 r) t ≤ W`, and stopped decoder states `decS` of the blocks and `decS₁` of one
block. If the spacetime faults and the read-out flips are local stochastic with rates at most
`p_th(r, a, d)`, a wrong measured outcome or a logical error at the end has probability at most
`(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t`, where `V_B` and `V`
are the qubits and checks of all blocks and of one block (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Theorem 1). -/
theorem blocks_gates_noisy_meas_threshold {κ Q ι : Type*} [Fintype κ] [Fintype Q] [Fintype ι]
    [DecidableEq κ] [DecidableEq Q] {HX : Matrix κ Q F2} {G : ι → Finset Q}
    {S : Submodule F2 (Q → F2)} {r W : ℕ} (hr : 1 ≤ r) (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S 5 W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ r) (hrow : ∀ k, #(univ.filter (HX k · ≠ 0)) ≤ r + r)
    (hgen : ∀ q, #(univ.filter (q ∈ G ·)) ≤ r) (hsize : ∀ i, #(G i) ≤ r + r) {t T : ℕ}
    (ht1 : 1 ≤ t) (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) (Meas : Finset (Fin (T + 1) × β))
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag HX) (bgen G) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag HX) (bgen G) 5 (decS σ))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step HX G 5) (σ, 0) (decS₁ σ) ∧ Terminal HX G 5 (decS₁ σ))
    {w : Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q))) → ℝ}
    {p : (Fin T × ((β × Q) ⊕ (β × κ))) ⊕ (Fin (T + 1) × (β × Q)) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pthGate r a d) :
    ∑ Φ with (LogicalErrorG (bdiag HX) (bstab S) decS (fun s => blin (Ms s)) Φ.toLeft ∨
      ∃ m ∈ Meas, NoisyMeasError HX S decS (fun s => blin (Ms s)) decS₁ m Φ), w Φ ≤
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
  have hpQ : ∀ s x, p (.inl (s, .inl x)) ≤ pthGate r a d := fun s x => hp _
  have hpD : ∀ s k, p (.inl (s, .inr k)) ≤ pthGate r a d := fun s k => hp _
  have hpR : ∀ s x, p (.inr (s, x)) ≤ pthGate r a d := fun s x => hp _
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
  have hbound := blocks_memory_gates_noisy_meas (K := 5) (Δ := r) hS0 hdist hkey hcol ht' ht1
    (card_neighborFinset_le hcol hrow hgen hsize) hG1 decS hdecS decS₁ hdecS₁ Ms ha1 hd1 ha hd
    Meas h hpth0.le hpth0.le hpth0.le hpQ hpD hpR hq₀0.le hq₀1 (by linarith) hq0.le hq1
    (by linarith) hσ0.le hσ1 hρσ (by linarith) (by linarith) (by linarith) hpthD
  refine hbound.trans_eq ?_
  rw [eD, hx₀]
  ring

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates and transversal measurements with noisy read-out on blocks of
`hgp H H`, with single-shot decoding, for any code with the single-shot key.** Let
`H : Matrix κ ι F2` have bit and check degrees at most `r ≥ 1`, let `hgp H H` satisfy the
good-flip hypothesis `SingleShot.Key` with `K = 5` below the width `W`, and let its `Z`-distance
be at least `W`. Take blocks `β`, block-linear gates `blin (Ms s)` with at most `a ≥ 1` nonzero
entries per row and `d ≥ 1` per column, transversal measurements of block `m.2` after `m.1 ≤ T`
rounds for `m ∈ Meas`, `t ≥ 1` with `(11 + 10 r) t ≤ W`, and stopped decoder states `decS` of
the blocks and `decS₁` of one block. If the spacetime faults and the read-out flips are local
stochastic with rates at most `p_th(r, a, d)`, a wrong measured outcome or a logical error at the
end has probability at most
`(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t`, where `V_B` and `V`
are the qubits and checks of all blocks and of one block (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Theorem 1). This is `blocks_gates_noisy_meas_threshold` for `hgp H H`. -/
theorem hgp_blocks_gates_noisy_meas_threshold {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) (Meas : Finset (Fin (T + 1) × β))
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    {w : Finset ((Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕ (Fin (T + 1) × (β × Qb κ ι))) → ℝ}
    {p : (Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕ (Fin (T + 1) × (β × Qb κ ι)) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pthGate r a d) :
    ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
        (fun s => blin (Ms s)) Φ.toLeft ∨
      ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m Φ),
        w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
      #Meas * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  exact blocks_gates_noisy_meas_threshold hr (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist' hkey
    (card_nbr_hgpHX_le hcn hrn) (card_row_hgpHX_le hcn hrn) (card_gensOf_le hcn hrn)
    (card_gen_le hcn hrn) ht1 ht β Ms ha1 hd1 ha hd Meas decS hdecS decS₁ hdecS₁ h hp


-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates and transversal measurements with noisy read-out on blocks of
hypergraph-product codes, with single-shot decoding.** For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.
Take blocks `β`, block-linear gates `blin (Ms s)` with at most `a ≥ 1` nonzero entries per row and
`d ≥ 1` per column, transversal measurements of block `m.2` after `m.1 ≤ T` rounds for
`m ∈ Meas`, every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, and stopped decoder states `decS` of the
blocks and `decS₁` of one block. If the spacetime faults and the read-out flips are local
stochastic with rates at most `p_th(r, a, d)`, a wrong measured outcome or a logical error at the
end has probability at most
`(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t`, where `V_B` and `V`
are the qubits and checks of all blocks and of one block. -/
theorem exists_hgp_blocks_gates_noisy_meas_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (Meas : Finset (Fin (T + 1) × β)),
      ∀ (decS : (β × ((Fin c × Fin b) × (Fin b × Fin r)) → F2) →
          (β × ((Fin c × Fin b) × (Fin b × Fin r)) → F2) ×
            (β × Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (decS₁ : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
      ∀ (w : Finset ((Fin T × ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
          (β × ((Fin c × Fin b) × (Fin b × Fin r))))) ⊕
          (Fin (T + 1) × (β × Qb (Fin c × Fin b) (Fin b × Fin r)))) → ℝ)
        (p : (Fin T × ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
          (β × ((Fin c × Fin b) × (Fin b × Fin r))))) ⊕
          (Fin (T + 1) × (β × Qb (Fin c × Fin b) (Fin b × Fin r))) → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pthGate r a d) →
        ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
            (fun s => blin (Ms s)) Φ.toLeft ∨
          ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m Φ),
            w Φ ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
              (β × ((Fin c × Fin b) × (Fin b × Fin r)))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
          #Meas * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht β _ _ Ms a d ha1 hd1 ha hd Meas
    decS hdecS decS₁ hdecS₁ w p h hp => hgp_blocks_gates_noisy_meas_threshold (by omega)
      (key40 hUA40 hUB40) hdist (fun j => (hcn j).trans_le hc) (fun i => (hrn i).le) ht1 ht β Ms
      ha1 hd1 ha hd Meas decS hdecS decS₁ hdecS₁ h hp⟩

end HGPSSF
