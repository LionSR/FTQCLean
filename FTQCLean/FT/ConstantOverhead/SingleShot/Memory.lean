/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.Rounds

/-!
# A quantum memory from single-shot decoding

Run `T` rounds of noisy syndrome measurement, each decoded once by the small-set-flip decoder,
with gates between the rounds (`SingleShotPerc.single_shot_rounds_gates`), then one final round with
a perfect syndrome. The final round decodes the local stochastic residual exactly, unless it has a
large cluster with a constant fraction of faults. Taking a union bound over the `T + 1` rounds, the
state suffers a logical error (the total physical error ends outside `S`) with probability at most
`(T + 1)` times the failure probability of one round, which is exponentially small in `t`. The
memory without gates is the case of identity gates.

This is a step toward Fawzi–Grospellier–Leverrier (arXiv:1808.03821), Theorem 1, which is about
universal computation, with the final perfect round standing for the ideal read-out.

## Main statements

* `SingleShotPerc.add_corr_mem_of_noFrac`: a perfect round on a good residual leaves an
  error in `S`.
* `SingleShotPerc.sum_not_noFrac_mk_le`: a perfect round on a local stochastic residual fails
  with probability at most `(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`.
* `SingleShotPerc.single_shot_memory_gates`, `SingleShotPerc.single_shot_memory`: with and without
  gates, the probability of a logical error is at most
  `(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`.
-/

open Finset Matrix Relation SingleShot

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
    (hρM : ρ ≤ q₀ ^ M) (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hv : ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, v Φ x ≠ 0, w Φ ≤ ρ ^ #A) :
    ∑ Φ with ¬ NoFrac HX G M t (mk (v Φ) ∅), w Φ ≤
      (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀) := by
  classical
  set fin : Finset Ω → Finset (Q ⊕ κ) := fun Φ => mk (v Φ) ∅
  have hlaw : IsLocalStochastic (fiberWeight fin w) (fun _ => q₀ ^ M) := by
    refine isLocalStochastic_fiberWeight h fin fun A => ?_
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
  rw [← sum_fiberWeight_filter fin w fun B => ¬ NoFrac HX G M t B]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hlaw.nonneg _)
    (SimpleGraph.prob_exists_fracFaulty_connected_le (clusterGraph HX G) (M := M)
      hM hΔG hΔG1 ht1 hlaw (pow_nonneg hq₀0 _) hq₀0 hq₀1 le_rfl hr₀)
  intro B hB
  simp only [mem_filter, mem_univ, true_and, NoFrac, not_forall, not_lt] at hB ⊢
  obtain ⟨C, h1, h2, h3⟩ := hB
  exact ⟨C, h1, h2, h3⟩

/-- The rate `ρ ≤ σ^b` of the residual after a gate with fan-in `a` is at most `a σ`, and this is
at most `q₀^M` if `√(a σ) + √p ≤ q₀^M`. -/
theorem residual_rate_le {a b M : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) {ρ σ q₀ p : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hρσ : ρ ≤ σ ^ b)
    (h : Real.sqrt ((a : ℝ) * σ) + Real.sqrt p ≤ q₀ ^ M) :
    ρ ≤ (a : ℝ) * σ ∧ (a : ℝ) * σ ≤ q₀ ^ M := by
  have hs : Real.sqrt ((a : ℝ) * σ) ≤ q₀ ^ M :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h
  refine ⟨(hρσ.trans (pow_le_of_le_one hσ0 hσ1 (by omega))).trans
    (le_mul_of_one_le_left hσ0 (by exact_mod_cast ha1)), ?_⟩
  rw [← Real.mul_self_sqrt (by positivity : 0 ≤ (a : ℝ) * σ)]
  exact (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (hs.trans (pow_le_one₀ hq₀0 hq₀1))).trans hs

end Final

variable {κ Q ι : Type*}

section Memory

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ} {T : ℕ}

omit [Fintype κ] [DecidableEq Q] in
theorem errC_mk_empty (v : Q → F2) : errC (mk v (∅ : Finset κ)) = 0 := by
  classical
  funext k
  simp [errC, mk]

variable (HX) in
/-- The total physical error after `T` noisy rounds with the gates `L` and a final round with a
perfect syndrome. -/
def physFinalG (decS : (κ → F2) → (κ → F2) × (Q → F2)) (L : ℕ → (Q → F2) → Q → F2)
    (Φ : Finset (Fin T × (Q ⊕ κ))) : Q → F2 :=
  physG HX decS L T Φ + (decS (HX *ᵥ physG HX decS L T Φ)).2

/-- **A perfect round decodes a good representative.** If `P + R ∈ S` and the faults `R` have no
large cluster with a fraction `1/M` of faults, decoding the perfect syndrome of `P` leaves an
error in `S`. -/
theorem add_corr_mem_of_noFrac [Finite ι] {S : Submodule F2 (Q → F2)} {W t : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    {P R : Q → F2} (hmem : P + R ∈ S)
    (hfin : NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t (mk R ∅)) :
    P + (decS (HX *ᵥ P)).2 ∈ S := by
  have hσ := mulVec_eq_of_add_mem hS0 hmem
  have hin : HX *ᵥ errQ (mk R (∅ : Finset κ)) + errC (mk R (∅ : Finset κ)) = HX *ᵥ P := by
    rw [errQ_mk, errC_mk_empty, add_zero, hσ]
  obtain ⟨y, hy, hle⟩ := decodes_of_noFracCluster hS0 hdist hkey hcol ht
    (fun C h1 h2 => hfin C h1 h2) (decS (HX *ᵥ P)) (hin ▸ (hdecS _).1) (hdecS _).2
  rw [errQ_mk, errC_mk_empty, hammingNorm_zero, mul_zero, Nat.le_zero,
    hammingNorm_eq_zero] at hle
  have hC : R + (decS (HX *ᵥ P)).2 = y := by
    have := congrArg (· + y) hle
    simpa [add_assoc, F2.vec_add_self] using this
  have : P + (decS (HX *ᵥ P)).2 = (P + R) + (R + (decS (HX *ᵥ P)).2) := by
    rw [add_assoc, ← add_assoc R, F2.vec_add_self, zero_add]
  rw [this, hC]
  exact S.add_mem hmem hy

variable (HX) in
/-- A **logical error** with the gates `L`: the total physical error ends outside `S`. -/
def LogicalErrorG (S : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (L : ℕ → (Q → F2) → Q → F2) (Φ : Finset (Fin T × (Q ⊕ κ))) : Prop :=
  physFinalG HX decS L Φ ∉ S

noncomputable instance (S : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (L : ℕ → (Q → F2) → Q → F2) : DecidablePred (LogicalErrorG (T := T) HX S decS L) :=
  Classical.decPred _

/-- **A quantum memory with gates from single-shot decoding.** Under the hypotheses of
`single_shot_rounds_gates` with `1 ≤ a` and `1 ≤ b`, run `T` noisy rounds with the gates `L` and
a final round with a perfect syndrome. The total physical error ends outside `S` with probability
at most `(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`. -/
theorem single_shot_memory_gates [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    (L : ℕ → (Q → F2) → Q → F2)
    (hadd : ∀ t u u', L t (u + u') = L t u + L t u') (hLmem : ∀ t z, z ∈ S → L t z ∈ S)
    (nbr : ℕ → Q → Finset Q) (hloc : ∀ t u x, (∀ y ∈ nbr t x, u y = 0) → L t u x = 0)
    {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : ∀ t x, #(nbr t x) ≤ a)
    (hb : ∀ t y, #(univ.filter fun x => y ∈ nbr t x) ≤ b)
    {w : Finset (Fin T × (Q ⊕ κ)) → ℝ} {p : Fin T × (Q ⊕ κ) → ℝ} (h : IsLocalStochastic w p)
    {pQ pD q₀ q σ : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) ≤ σ ^ b)
    (hρQ : Real.sqrt ((a : ℝ) * σ) + Real.sqrt pQ ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρD : Real.sqrt pD ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hqD : Real.sqrt pD ≤ q ^ (20 * K + 1)) :
    ∑ Φ with LogicalErrorG HX S decS L Φ, w Φ ≤
      ((T : ℝ) + 1) * ((Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) := by
  classical
  obtain ⟨rep, htrack, hfail, hLS⟩ := single_shot_rounds_gates hS0 hdist hkey hcol ht ht1 hΔG
    hΔG1 decS hdecS L hadd hLmem nbr hloc ha hb h hpQ0 hpD0 hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1 hr
    hσ0 hσ1 hρσ hρQ hρD hqD
  set M := (1 + 2 * K) * (1 + Δ)
  set fail := (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
    (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)
  set ρ := 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) with hρdef
  have hr0 : 0 ≤ 2 * Real.exp 1 * (ΔG : ℝ) * q := by positivity
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  have hρM : ρ ≤ q₀ ^ M :=
    let h := residual_rate_le ha1 hb1 hσ0 hσ1 hq₀0 hq₀1 hρσ hρQ
    h.1.trans h.2
  -- The final round fails rarely.
  have hfin : ∑ Φ with ¬ NoFrac HX G M t (mk (residG rep L T Φ) ∅), w Φ ≤ fail :=
    sum_not_noFrac_mk_le (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hΔG
      hΔG1 ht1 h (residG rep L T) hρ0 hρM hq₀0 hq₀1 hr₀ (hLS T le_rfl)
  -- The union bound.
  have hsub : ∀ Φ : Finset (Fin T × (Q ⊕ κ)), LogicalErrorG HX S decS L Φ →
      (∃ s ∈ range T, ¬ NoFrac HX G M t (effG rep L s Φ)) ∨
        ¬ NoFrac HX G M t (mk (residG rep L T Φ) ∅) := by
    intro Φ hΦ
    by_contra hcon
    push Not at hcon
    obtain ⟨hgood, hgfin⟩ := hcon
    exact hΦ (add_corr_mem_of_noFrac hS0 hdist hkey hcol ht decS hdecS
      (htrack Φ T fun s hs => hgood s (mem_range.2 hs)) hgfin)
  have hw0 : ∀ Φ, 0 ≤ w Φ := h.nonneg
  calc ∑ Φ with LogicalErrorG HX S decS L Φ, w Φ
      ≤ ∑ Φ ∈ (univ.filter fun Φ => ∃ s ∈ range T, ¬ NoFrac HX G M t (effG rep L s Φ)) ∪
          univ.filter fun Φ => ¬ NoFrac HX G M t (mk (residG rep L T Φ) ∅), w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw0 Φ
        rcases hsub Φ (mem_filter.1 hΦ).2 with h1 | h1
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩)
    _ ≤ ∑ Φ with ∃ s ∈ range T, ¬ NoFrac HX G M t (effG rep L s Φ), w Φ +
          ∑ Φ with ¬ NoFrac HX G M t (mk (residG rep L T Φ) ∅), w Φ := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun Φ _ => hw0 Φ)
    _ ≤ ∑ s ∈ range T, ∑ Φ with ¬ NoFrac HX G M t (effG rep L s Φ), w Φ + fail :=
        add_le_add (sum_exists_le hw0 (range T) fun s Φ => ¬ NoFrac HX G M t (effG rep L s Φ))
          hfin
    _ ≤ ∑ _s ∈ range T, fail + fail :=
        add_le_add (sum_le_sum fun s hs => hfail s (mem_range.1 hs)) le_rfl
    _ = ((T : ℝ) + 1) * fail := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ### Without gates -/

variable (HX) in
/-- The total physical error after `T` noisy rounds and a final round with a perfect syndrome. -/
def physFinal (decS : (κ → F2) → (κ → F2) × (Q → F2)) (Φ : Finset (Fin T × (Q ⊕ κ))) :
    Q → F2 :=
  phys HX decS T Φ + (decS (HX *ᵥ phys HX decS T Φ)).2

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
  have hρ0 : 0 ≤ 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) :=
    div_nonneg (by positivity) (by linarith)
  exact single_shot_memory_gates hS0 hdist hkey hcol ht ht1 hΔG hΔG1 decS hdecS (fun _ u => u)
    (fun _ _ _ => rfl) (fun _ _ h => h) (fun _ x => {x})
    (fun _ _ x hx => hx x (mem_singleton_self x))
    le_rfl le_rfl (fun _ _ => by simp) (fun _ y => by simp [filter_eq]) h hpQ0 hpD0
    hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1 hr hρ0
    (Real.sqrt_le_one.1 ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (hρQ.trans (pow_le_one₀ hq₀0 hq₀1))))
    (pow_one _).ge (by rwa [Nat.cast_one, one_mul]) hρD hqD

end Memory

end SingleShotPerc
