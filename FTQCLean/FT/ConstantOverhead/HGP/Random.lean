/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.GallagerSingleShot
import FTQCLean.FT.ConstantOverhead.SingleShot.Memory

/-!
# Single-shot decoding of random errors on hypergraph products of Gallager codes

This file instantiates the random-error theorem `SingleShotPerc.prob_fails_le` for the
hypergraph product `hgp H H`, with the good-flip lemma `HGPSSF.key40` (`K = 5`).

* The degrees: when the bits and the checks of `H` have degree at most `D`, every check of
  `hgp H H` acts on at most `2 D` qubits, every generator has at most `2 D` qubits, and every
  qubit is in at most `D` generators and `D` checks. The cluster graph therefore has degree at
  most `Δ_G = 4 D² + 3 D` (`card_neighborFinset_hgp_le`).
* `hgp_prob_fails_le`: under `39/40`-unique-neighbour expansion below `W` (which gives
  `Z`-distance at least `W`, `zDistGE_of_uniq`), local stochastic qubit and syndrome errors of
  rate `p ≤ q^{11 (1 + D)}` with `2 e Δ_G q < 1` are decoded, in one noisy round, to within
  `100 |D|` of a stabilizer, except with probability at most
  `(|V| / (e Δ_G)) (2 e Δ_G q)^t / (1 - 2 e Δ_G q)`, where `(11 + 10 D) t ≤ W`.
* `exists_hgp_single_shot_random`: the same for the linear-size random Gallager codes of
  `HGPSSF.exists_hgp_single_shot_linear` (`121 ≤ c ≤ r`, `D = r`), with `W = A + 1` and `A`
  linear in `n`. The failure probability is exponentially small in `t`, which may be taken
  linear in `n`, i.e. of order `√N` for `N` qubits.

* `hgp_residual_localStochastic`: up to stabilizers, the residual is local stochastic, with a
  parameter of order `q` when syndrome errors have rate at most `q^{101}`
  (`SingleShotPerc.exists_residual_localStochastic` with `K = 5`).
* `hgp_single_shot_rounds`: over `T` rounds of spacetime noise, the residual stays local
  stochastic with a parameter independent of `T`, and each round fails with exponentially small
  probability (`SingleShotPerc.single_shot_rounds` with `K = 5`).
* `hgp_single_shot_memory`, `exists_hgp_single_shot_memory`: after `T` noisy rounds and a final
  perfect round, a logical error occurs with probability at most `(T + 1)` times the failure
  probability of one round; for the random Gallager codes this gives a memory with constant
  rate and both distances linear in `n` (`SingleShotPerc.single_shot_memory`).

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 and Theorem 13 (one round).
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace HGPSSF

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### Degrees of the hypergraph product -/

theorem card_row_hgpHX_le {D : ℕ} (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (k : κ × ι) : #(univ.filter (hgpHX H H k · ≠ 0)) ≤ D + D := by
  obtain ⟨i, j⟩ := k
  have hsub : univ.filter (hgpHX H H (i, j) · ≠ 0) ⊆
      (rn H i).image (fun j₁ => (Sum.inl (j₁, j) : Qb κ ι)) ∪
        (FlipDecoder.nbr H j).image (fun i₂ => (Sum.inr (i, i₂) : Qb κ ι)) := by
    rintro (⟨j₁, j₂⟩ | ⟨i₁, i₂⟩) h
    · simp only [mem_filter, mem_univ, true_and, hgpHX_apply_inl] at h
      split_ifs at h with hj
      · subst hj
        exact mem_union_left _ (mem_image.2 ⟨j₁, by simpa [rn] using h, rfl⟩)
      · exact absurd rfl h
    · simp only [mem_filter, mem_univ, true_and, hgpHX_apply_inr] at h
      split_ifs at h with hi
      · subst hi
        exact mem_union_right _ (mem_image.2 ⟨i₂, by simpa [FlipDecoder.nbr] using h, rfl⟩)
      · exact absurd rfl h
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (hrn i)) (card_image_le.trans (hcn j))))

theorem card_gen_le {D : ℕ} (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (g : ι × κ) : #(gen H g) ≤ D + D := by
  obtain ⟨a, b⟩ := g
  have hsub : gen H (a, b) ⊆
      (rn H b).image (fun j₂ => (Sum.inl (a, j₂) : Qb κ ι)) ∪
        (FlipDecoder.nbr H a).image (fun i₁ => (Sum.inr (i₁, b) : Qb κ ι)) := by
    rintro (⟨j₁, j₂⟩ | ⟨i₁, i₂⟩) h
    · simp only [gen, mem_filter, mem_univ, true_and, hgpHZ_apply_inl] at h
      split_ifs at h with hj
      · subst hj
        exact mem_union_left _ (mem_image.2 ⟨j₂, by simpa [rn] using h, rfl⟩)
      · exact absurd rfl h
    · simp only [gen, mem_filter, mem_univ, true_and, hgpHZ_apply_inr] at h
      split_ifs at h with hi
      · subst hi
        exact mem_union_right _ (mem_image.2 ⟨i₁, by simpa [FlipDecoder.nbr] using h, rfl⟩)
      · exact absurd rfl h
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (hrn b)) (card_image_le.trans (hcn a))))

theorem card_gensOf_le {D : ℕ} (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (q : Qb κ ι) : #(univ.filter (q ∈ gen H ·)) ≤ D := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
  · have hsub : univ.filter (Sum.inl (j₁, j₂) ∈ gen H ·) ⊆ (FlipDecoder.nbr H j₂).image fun b =>
        (j₁, b) := by
      rintro ⟨a, b⟩ h
      simp only [gen, mem_filter, mem_univ, true_and, hgpHZ_apply_inl] at h
      split_ifs at h with ha
      · subst ha
        exact mem_image.2 ⟨b, by simpa [FlipDecoder.nbr] using h, rfl⟩
      · exact absurd rfl h
    exact (card_le_card hsub).trans (card_image_le.trans (hcn j₂))
  · have hsub : univ.filter (Sum.inr (i₁, i₂) ∈ gen H ·) ⊆ (rn H i₁).image fun a => (a, i₂) := by
      rintro ⟨a, b⟩ h
      simp only [gen, mem_filter, mem_univ, true_and, hgpHZ_apply_inr] at h
      split_ifs at h with hb
      · subst hb
        exact mem_image.2 ⟨a, by simpa [rn] using h, rfl⟩
      · exact absurd rfl h
    exact (card_le_card hsub).trans (card_image_le.trans (hrn i₁))

/-- The cluster graph of `hgp H H` has degree at most `D (2 D) + D (2 D) + D + 2 D`. -/
theorem card_neighborFinset_hgp_le [DecidableRel (clusterGraph (hgpHX H H) (gen H)).Adj]
    {D : ℕ} (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) (v : Qb κ ι ⊕
        (κ × ι)) :
    ((clusterGraph (hgpHX H H) (gen H)).neighborFinset v).card ≤
      D * (D + D) + D * (D + D) + D + (D + D) :=
  card_neighborFinset_le (card_nbr_hgpHX_le hcn hrn) (card_row_hgpHX_le hcn hrn)
    (card_gensOf_le hcn hrn) (card_gen_le hcn hrn) v

/-! ### Random errors -/

/-- **Single-shot decoding of random errors on `hgp H H`** (a step toward
Fawzi–Grospellier–Leverrier, Theorem 1, one round, residual bounded in weight). Let the bits and
checks of `H` have `39/40`-unique-neighbour expansion below `W` and degrees at most `D ≥ 1` (the
`Z`-distance of `hgp H H` is then at least `W`, `zDistGE_of_uniq`). Let qubit and syndrome
errors `Φ` follow a local stochastic distribution of rate `p ≤ q^{11 (1 + D)}`, with
`2 e Δ_G q < 1` for `Δ_G = 4 D² + 3 D`. For `1 ≤ t` with `(11 + 10 D) t ≤ W`, the probability
that some stopped run of the noisy-syndrome decoder leaves a residual farther than `100 |D_Φ|`
from the stabilizers is at most
`(|V| / (e Δ_G)) (2 e Δ_G q)^t / (1 - 2 e Δ_G q)`. -/
theorem hgp_prob_fails_le {W D t : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (hD : 1 ≤ D) (ht : (11 + 10 * D) * t ≤ W) (ht1 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ (11 * (1 + D)))
    (hr : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q < 1) :
    ∑ Φ with Fails (hgpHX H H) (gen H) 5 (stab H) Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q) ^ t /
        (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q) := by
  classical
  have hdist := zDistGE_of_uniq hA.exists_uniq hB.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  have ht' : (1 + 2 * 5 * (D + 1)) * t ≤ W := by
    have : 1 + 2 * 5 * (D + 1) = 11 + 10 * D := by ring
    rw [this]; exact ht
  have hpq' : p ≤ q ^ ((1 + 2 * 5) * (1 + D)) := by
    have : (1 + 2 * 5) * (1 + D) = 11 * (1 + D) := by ring
    rw [this]; exact hpq
  have hG1 : 1 ≤ D * (D + D) + D * (D + D) + D + (D + D) := by omega
  exact prob_fails_le (K := 5) (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist
    (key40 hA hB) (card_nbr_hgpHX_le hcn hrn) ht' ht1 (card_neighborFinset_hgp_le hcn hrn)
    hG1 h hq0 hq1 hpq' hr

/-- **The residual of single-shot decoding on `hgp H H` is local stochastic**
(Fawzi–Grospellier–Leverrier, Theorem 13). Under the hypotheses of `hgp_prob_fails_le`, let the
faults have rates at most `q₀^{11 (1 + D)}` and syndrome-error rates at most `q^{101}`, with
`2 e Δ_G q₀ < 1` and `2 e Δ_G q < 1` for `Δ_G = 4 D² + 3 D`. For any choice `dec` of stopped
runs, the event `NoFrac` fails with probability at most
`(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`, and some representative `rep` of the
residual (up to stabilizers) has `P[NoFrac and T ⊆ supp rep] ≤ e^{|T| - 1} (2 q)^{|T|} /
(1 - 2 e Δ_G q)` for every nonempty set `T` of qubits.

The paper assumes expansion with `δ < 1/16`. This theorem assumes `39/40`-unique-neighbour
expansion, which is stronger, and it bounds the joint probability instead of the conditional one.
The `Z`-distance follows from the expansion (`zDistGE_of_uniq`). -/
theorem hgp_residual_localStochastic {W D t : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (hD : 1 ≤ D) (ht : (11 + 10 * D) * t ≤ W) (ht1 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ} (h : IsLocalStochastic w p)
    {q₀ q : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hp₀ : ∀ l, p l ≤ q₀ ^ (11 * (1 + D)))
    (hr₀ : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ 101)
    (hr : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q < 1)
    (dec : Finset (Qb κ ι ⊕ (κ × ι)) → ((κ × ι) → F2) × (Qb κ ι → F2))
    (hdec : ∀ Φ, ReflTransGen (Step (hgpHX H H) (gen H) 5)
      (hgpHX H H *ᵥ errQ Φ + errC Φ, 0) (dec Φ) ∧ Terminal (hgpHX H H) (gen H) 5 (dec Φ)) :
    (∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀) ^ t /
        (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀)) ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (dec Φ).2) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        ∑ Φ with NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ ≤
          Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T /
            (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q) := by
  classical
  have hdist := zDistGE_of_uniq hA.exists_uniq hB.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  have hM : (1 + 2 * 5) * (1 + D) = 11 * (1 + D) := by ring
  have ht' : (1 + 2 * 5 * (D + 1)) * t ≤ W := by
    have : 1 + 2 * 5 * (D + 1) = 11 + 10 * D := by ring
    rw [this]; exact ht
  have hG1 : 1 ≤ D * (D + D) + D * (D + D) + D + (D + D) := by omega
  have := exists_residual_localStochastic (K := 5) (Δ := D)
    (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist (key40 hA hB) (card_nbr_hgpHX_le hcn hrn)
    ht' ht1 (card_neighborFinset_hgp_le hcn hrn) hG1 h hq₀0 hq₀1 (hM ▸ hp₀) hr₀ hq0 hq1 hpq hr
    dec hdec
  rwa [hM] at this

/-- **Single-shot decoding of `hgp H H` over many rounds** (a step toward
Fawzi–Grospellier–Leverrier, Theorem 1). Under the hypotheses of `hgp_prob_fails_le`, let the
spacetime faults of `T` rounds be local stochastic with qubit rates at most `p_Q` and
syndrome-error rates at most `p_D`, and put `ρ = 2 e q / (1 - 2 e Δ_G q)` for `Δ_G = 4 D² + 3 D`.
If `2 e Δ_G q₀ < 1`, `2 e Δ_G q < 1`, `√ρ + √p_Q ≤ q₀^{11 (1 + D)}`, `√p_D ≤ q₀^{11 (1 + D)}` and
`√p_D ≤ q^{101}`, then for any choice `decS` of stopped decoder states there are representatives
`resid t Φ` of the residuals that track the physical residual while no round fails, each round
fails with probability at most `(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`, and every
`resid s` (`s ≤ T`) is local stochastic with parameter `ρ`. -/
theorem hgp_single_shot_rounds {W D t T : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (hD : 1 ≤ D) (ht : (11 + 10 * D) * t ≤ W) (ht1 : 1 ≤ t)
    (decS : ((κ × ι) → F2) → ((κ × ι) → F2) × (Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ))
    {w : Finset (Fin T × (Qb κ ι ⊕ (κ × ι))) → ℝ} {p : Fin T × (Qb κ ι ⊕ (κ × ι)) → ℝ}
    (h : IsLocalStochastic w p) {pQ pD q₀ q : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hr₀ : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q < 1)
    (hρQ : Real.sqrt (2 * Real.exp 1 * q /
        (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q)) +
      Real.sqrt pQ ≤ q₀ ^ (11 * (1 + D)))
    (hρD : Real.sqrt pD ≤ q₀ ^ (11 * (1 + D))) (hqD : Real.sqrt pD ≤ q ^ 101) :
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ (Φ : Finset (Fin T × (Qb κ ι ⊕ (κ × ι)))) t',
        (∀ s < t', NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t (eff rep s Φ)) →
        phys (hgpHX H H) decS t' Φ + resid rep t' Φ ∈ stab H) ∧
      (∀ s < T, ∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (11 * (1 + D)) t (eff rep s Φ), w Φ ≤
        (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
            (Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ)) *
          (2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀) ^ t /
          (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀)) ∧
      (∀ s ≤ T, ∀ A : Finset (Qb κ ι), ∑ Φ with ∀ x ∈ A, resid rep s Φ x ≠ 0, w Φ ≤
        (2 * Real.exp 1 * q /
          (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q)) ^
            #A) := by
  classical
  have hdist := zDistGE_of_uniq hA.exists_uniq hB.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  have hM : (1 + 2 * 5) * (1 + D) = 11 * (1 + D) := by ring
  have ht' : (1 + 2 * 5 * (D + 1)) * t ≤ W := by
    have : 1 + 2 * 5 * (D + 1) = 11 + 10 * D := by ring
    rw [this]; exact ht
  have hG1 : 1 ≤ D * (D + D) + D * (D + D) + D + (D + D) := by omega
  have := single_shot_rounds (K := 5) (Δ := D)
    (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist (key40 hA hB) (card_nbr_hgpHX_le hcn hrn)
    ht' ht1 (card_neighborFinset_hgp_le hcn hrn) hG1 decS hdecS h hpQ0 hpD0 hpQ hpD hq₀0 hq₀1
    hr₀ hq0 hq1 hr (hM ▸ hρQ) (hM ▸ hρD) hqD
  rwa [hM] at this

/-- **A quantum memory on `hgp H H` with single-shot decoding** (a step toward
Fawzi–Grospellier–Leverrier, Theorem 1). Under the hypotheses of `hgp_single_shot_rounds`, after
`T` noisy rounds and a final round with a perfect syndrome, a logical error occurs with probability
at most `(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`. -/
theorem hgp_single_shot_memory {W D t T : ℕ} (hA : UniqA40 H W) (hB : UniqB40 H W)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D)
    (hD : 1 ≤ D) (ht : (11 + 10 * D) * t ≤ W) (ht1 : 1 ≤ t)
    (decS : ((κ × ι) → F2) → ((κ × ι) → F2) × (Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ))
    {w : Finset (Fin T × (Qb κ ι ⊕ (κ × ι))) → ℝ} {p : Fin T × (Qb κ ι ⊕ (κ × ι)) → ℝ}
    (h : IsLocalStochastic w p) {pQ pD q₀ q : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hr₀ : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr : 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q < 1)
    (hρQ : Real.sqrt (2 * Real.exp 1 * q /
        (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q)) +
      Real.sqrt pQ ≤ q₀ ^ (11 * (1 + D)))
    (hρD : Real.sqrt pD ≤ q₀ ^ (11 * (1 + D))) (hqD : Real.sqrt pD ≤ q ^ 101) :
    ∑ Φ with LogicalError (hgpHX H H) (stab H) decS Φ, w Φ ≤
      ((T : ℝ) + 1) * ((Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀) ^ t /
        (1 - 2 * Real.exp 1 * ((D * (D + D) + D * (D + D) + D + (D + D) : ℕ) : ℝ) * q₀)) := by
  classical
  have hdist := zDistGE_of_uniq hA.exists_uniq hB.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  have hM : (1 + 2 * 5) * (1 + D) = 11 * (1 + D) := by ring
  have ht' : (1 + 2 * 5 * (D + 1)) * t ≤ W := by
    have : 1 + 2 * 5 * (D + 1) = 11 + 10 * D := by ring
    rw [this]; exact ht
  have hG1 : 1 ≤ D * (D + D) + D * (D + D) + D + (D + D) := by omega
  exact single_shot_memory (K := 5) (Δ := D)
    (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist (key40 hA hB) (card_nbr_hgpHX_le hcn hrn)
    ht' ht1 (card_neighborFinset_hgp_le hcn hrn) hG1 decS hdecS h hpQ0 hpD0 hpQ hpD hq₀0 hq₀1
    hr₀ hq0 hq1 hr (hM ▸ hρQ) (hM ▸ hρD) hqD

-- The noise space `Qb ⊕ (checks)` is a nested sum of products of `Fin` types, whose decidable
-- equality instance exceeds the default instance size.
set_option synthInstance.maxSize 1024 in
/-- **Single-shot decoding of random errors on hypergraph products of random Gallager codes**
(a step toward Fawzi–Grospellier–Leverrier, Theorem 1, one round, residual bounded in weight). For
`121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check
degree `r`) has the following properties. Its hypergraph product has at least `(n - c b)²`
logical qubits and both distances greater than `A`. For every `t ≥ 1` with
`(11 + 10 r) t ≤ A + 1` and every local stochastic distribution of qubit and syndrome errors of
rate `p ≤ q^{11 (1 + r)}`, with `2 e Δ_G q < 1` for `Δ_G = 4 r² + 3 r`, the probability that
some stopped run of the noisy-syndrome decoder leaves a residual farther than `100 |D_Φ|` from
the stabilizers is at most `(|V| / (e Δ_G)) (2 e Δ_G q)^t / (1 - 2 e Δ_G q)`. -/
theorem exists_hgp_single_shot_random {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (w : Finset (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕ ((Fin c × Fin b) × (Fin b × Fin r))) →
        ℝ) (p q : ℝ), IsLocalStochastic w (fun _ => p) → 0 ≤ q → q ≤ 1 →
        p ≤ q ^ (11 * (1 + r)) →
        2 * Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ) * q < 1 →
        ∑ Φ with Fails (hgpHX H H) (gen H) 5 (stab H) Φ, w Φ ≤
          (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ)) *
            (2 * Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ) * q) ^ t /
            (1 - 2 * Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ) * q) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  refine ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t ht1 ht w p q h hq0 hq1 hpq hr => ?_⟩
  classical
  exact hgp_prob_fails_le hUA40 hUB40 (fun j => (hcn j).trans_le hc)
    (fun i => (hrn i).le) (by omega) ht ht1 h hq0 hq1 hpq hr

set_option synthInstance.maxSize 1024 in
/-- **A constant-rate quantum memory with single-shot decoding** (a step toward
Fawzi–Grospellier–Leverrier, Theorem 1, for hypergraph products of random Gallager codes). For
`121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check
degree `r`) has the following properties. Its hypergraph product has at least `(n - c b)²` logical
qubits and both distances greater than `A`. For every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, every
number `T` of rounds, every choice `decS` of stopped decoder states, and every local stochastic
distribution of spacetime faults with qubit rates at most `p_Q` and syndrome-error rates at most
`p_D` that satisfies the conditions of `hgp_single_shot_memory` (with `D = r`), a logical error
after `T` noisy rounds and a final perfect round has probability at most
`(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`, `Δ_G = 4 r² + 3 r`. -/
theorem exists_hgp_single_shot_memory {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (decS : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
      ∀ (w : Finset (Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
          ((Fin c × Fin b) × (Fin b × Fin r)))) → ℝ)
        (p : Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
          ((Fin c × Fin b) × (Fin b × Fin r))) → ℝ) (pQ pD q₀ q : ℝ),
        IsLocalStochastic w p → 0 ≤ pQ → 0 ≤ pD →
        (∀ s x, p (s, .inl x) ≤ pQ) → (∀ s k, p (s, .inr k) ≤ pD) →
        0 ≤ q₀ → q₀ ≤ 1 →
        2 * Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ) * q₀ < 1 →
        0 ≤ q → q ≤ 1 →
        2 * Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ) * q < 1 →
        Real.sqrt (2 * Real.exp 1 * q /
            (1 - 2 * Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ) * q)) +
          Real.sqrt pQ ≤ q₀ ^ (11 * (1 + r)) →
        Real.sqrt pD ≤ q₀ ^ (11 * (1 + r)) → Real.sqrt pD ≤ q ^ 101 →
        ∑ Φ with LogicalError (hgpHX H H) (stab H) decS Φ, w Φ ≤
          ((T : ℝ) + 1) * ((Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ)) *
            (2 * Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ) * q₀) ^ t /
            (1 - 2 * Real.exp 1 * ((r * (r + r) + r * (r + r) + r + (r + r) : ℕ) : ℝ) * q₀)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  refine ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht decS hdecS w p pQ pD q₀ q h hpQ0 hpD0
    hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1 hr hρQ hρD hqD => ?_⟩
  classical
  exact hgp_single_shot_memory hUA40 hUB40 (fun j => (hcn j).trans_le hc)
    (fun i => (hrn i).le) (by omega) ht ht1 decS hdecS h hpQ0 hpD0 hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1
    hr hρQ hρD hqD

end HGPSSF
