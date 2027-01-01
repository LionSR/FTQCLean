/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.ParallelFGLPercolation

/-!
# Local-stochastic residual for FGL Algorithm 3 at exact `δ < 1/16`, `0 < β < 1 - 16 δ`

This module proves **subset-level local-stochastic residual bounds** (both joint and conditional)
for the `O(log |σ₀|)`-sweep parallel single-shot decoder (FGL Algorithm 3, arXiv:1808.03821,
Section 4, Theorem 30) at the paper's exact parameters `δ < 1/16`, `0 < β < 1 - 16 δ`.

## Key idea

For each connected component `C` of the run's support `X = supp Φ Ls.flatten` in the parallel
cluster graph `Γ = parClusterGraph (hgpHX H H) (gen H) N`, if `NoFracPar` holds then `#C < t`
and `#C ≤ (1 + mFlip cA β * cB) * #(C ∩ Φ)`. Passing to a `stab H`-reduced representative
`R_C = F2.restrict C.toLeft (errQ Φ) + (Ls.flatten.filter (PY C)).sum + y_C` (`y_C ∈ stab H`), we
prove
the **connectivity lemma** `HGPSSF.FGL.isConnectedFinset_union_qfs`: every `clusterGraph`-component
of `supp R_C` meets or has a shared-check edge to `C`, since otherwise its restriction would be a
nonzero small `Red (stab H)` vector in `ker (hgpHX H H)`, contradicting `HGPSSF.FGL.lemma15`.

Consequently, `W_C := C ∪ qfs R_C` is **connected** in `Γ`, contains `C`, and satisfies
`#W_C ≤ (1 + mFlip cA β * cB + cParRes cA δ c_th) * #(C ∩ Φ)`. Combining across pairwise
disjoint components `C` of `X` yields a cluster cover in `Γ` for every subset `T ⊆ supp rep`,
giving both joint and conditional local-stochastic residual bounds.

## Syndrome-rate refinement (`GoodParSynd`)

Inside every non-percolating component `C`, the reduced residual also satisfies
`hammingNorm R_C ≤ cParRes cA δ c_th * #(C ∩ Φ).toRight`, controlled by **syndrome errors alone**.
Tracking both `#P ≤ M₁ * #(P ∩ Φ)` and `#T ≤ M₂ * #(P ∩ Φ).toRight` (`GoodParSynd`) splits the
rate on checks `p (.inr k) ≤ q₀ ^ M₁ * qD ^ M₂` while keeping qubit rates `p (.inl q) ≤ q₀ ^ M₁`
merely sub-threshold: the factor `q₀ ^ #P` pays for cluster entropy in `parClusterGraph`, while
`qD ^ #T` depends solely on the syndrome-error rate `p_D` (vanishing as `p_D → 0` even at fixed
sub-threshold qubit error rate). This resolves the remaining item of
`docs/paper-gaps/fgl18_parallel_rounds.tex`.

## Main statements

* `SingleShotPerc.Parallel.prob_goodPar_le`, `SingleShotPerc.Parallel.prob_goodParSynd_le`:
  cluster-cover witness probability bounds in `parClusterGraph` under combined and split
  (qubit / syndrome) local-stochastic rates.
* `HGPSSF.FGL.isConnectedFinset_union_qfs`: `C ∪ qfs (x + y)` is connected in `parClusterGraph`
  whenever `C` is connected, `supp x ⊆ C.toLeft`, `y ∈ stab H`, `Red (stab H) (x + y)`, and
  `cB * |x + y| < cA * W`.
* `HGPSSF.FGL.witnessed_parallel_of_noFracCluster`,
  `HGPSSF.FGL.witnessed_parallel_synd_of_noFracCluster`: under `NoFracPar`, every `n`-sweep
  maximal parallel run (`n > log_{1/η} |σ₀|`) admits a stabilizer-equivalent residual `rep` such
  that every subset `T ⊆ supp rep` satisfies `GoodPar` and `GoodParSynd`.
* `HGPSSF.FGL.theorem30_parallel_residual_of_expansion`,
  `HGPSSF.FGL.theorem30_parallel_residual_of_expansion_cond`,
  `HGPSSF.FGL.exists_parallel_residual_of_expansion_cond`: combined-rate joint, conditional, and
  unconditional residual bounds.
* `HGPSSF.FGL.theorem30_parallel_residual_synd_of_expansion`,
  `HGPSSF.FGL.theorem30_parallel_residual_synd_of_expansion_cond`,
  `HGPSSF.FGL.exists_parallel_residual_synd_of_expansion_cond`: syndrome-rate-controlled joint,
  conditional, and unconditional local-stochastic residual bounds (`O(q₀ * qD)` per qubit in `T`,
  where `qD` depends solely on the syndrome-error rate `p_D`).
-/

open Finset Matrix SimpleGraph SingleShot SingleShotPerc SingleShotPerc.Parallel

namespace SingleShotPerc

namespace Parallel

section Witness

variable {κ Q ι : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {N : ι → Finset κ}

variable (HX G N) in
/-- `T` has a **parallel witness** for the faults `Φ`: a cluster cover `P` of `T.disjSum ∅` in
`parClusterGraph HX G N` at least a `1 / M` fraction of whose vertices lie in `Φ`. -/
def GoodPar (M : ℕ) (Φ : Finset (Q ⊕ κ)) (T : Finset Q) : Prop :=
  ∃ P : Finset (Q ⊕ κ), (parClusterGraph HX G N).IsClusterCover (T.disjSum ∅) P ∧
    #P ≤ M * #(P ∩ Φ)

noncomputable instance (M : ℕ) (T : Finset Q) : DecidablePred fun Φ => GoodPar HX G N M Φ T :=
  Classical.decPred _

variable (HX G N) in
/-- Every subset `T ⊆ supp x` has a cluster cover `P` in `parClusterGraph HX G N` whose fault
fraction inside `Y` is at least `1 / M`. -/
def WitnessedPar (M : ℕ) (Φ Y : Finset (Q ⊕ κ)) (x : Q → F2) : Prop :=
  ∀ T : Finset Q, (∀ t ∈ T, x t ≠ 0) → ∃ P : Finset (Q ⊕ κ),
    (parClusterGraph HX G N).IsClusterCover (T.disjSum ∅) P ∧
      #P ≤ M * #((P ∩ Y) ∩ Φ)

omit [Fintype κ] [Fintype Q] in
theorem witnessedPar_zero {M : ℕ} (Φ Y : Finset (Q ⊕ κ)) : WitnessedPar HX G N M Φ Y 0 := by
  intro T hT
  have hT0 : T = ∅ := eq_empty_of_forall_notMem fun t ht => hT t ht rfl
  subst hT0
  exact ⟨∅, ⟨fun v hv => by simp at hv, fun v hv => absurd hv (notMem_empty v)⟩, Nat.zero_le _⟩

omit [Fintype κ] [Fintype Q] in
/-- Parallel witnesses with fault anchors in disjoint sets `Y₁`, `Y₂` combine into witnesses for
`x₁ + x₂` anchored in `Y₁ ∪ Y₂`. -/
theorem WitnessedPar.add {M : ℕ} {Φ Y₁ Y₂ : Finset (Q ⊕ κ)} {x₁ x₂ : Q → F2}
    (h₁ : WitnessedPar HX G N M Φ Y₁ x₁) (h₂ : WitnessedPar HX G N M Φ Y₂ x₂)
    (hY : Disjoint Y₁ Y₂) :
    WitnessedPar HX G N M Φ (Y₁ ∪ Y₂) (x₁ + x₂) := by
  intro T hT
  obtain ⟨P₁, hc₁, hn₁⟩ := h₁ (T.filter fun t => x₁ t ≠ 0) fun t ht => (mem_filter.1 ht).2
  obtain ⟨P₂, hc₂, hn₂⟩ := h₂ (T.filter fun t => x₂ t ≠ 0) fun t ht => (mem_filter.1 ht).2
  have hT' : T.disjSum (∅ : Finset κ) =
      (T.filter fun t => x₁ t ≠ 0).disjSum ∅ ∪ (T.filter fun t => x₂ t ≠ 0).disjSum ∅ := by
    ext v
    rcases v with t | k
    · simp only [inl_mem_disjSum, mem_union, mem_filter]
      constructor
      · intro ht
        by_cases h : x₁ t = 0
        · refine Or.inr ⟨ht, fun h' => hT t ht ?_⟩
          simp [h, h']
        · exact Or.inl ⟨ht, h⟩
      · rintro (⟨ht, -⟩ | ⟨ht, -⟩) <;> exact ht
    · simp
  have hdisjF : Disjoint ((P₁ ∩ Y₁) ∩ Φ) ((P₂ ∩ Y₂) ∩ Φ) := by
    refine disjoint_left.2 fun v hv₁ hv₂ => ?_
    exact disjoint_left.1 hY (mem_inter.1 (mem_inter.1 hv₁).1).2
      (mem_inter.1 (mem_inter.1 hv₂).1).2
  have hsubF : ((P₁ ∩ Y₁) ∩ Φ) ∪ ((P₂ ∩ Y₂) ∩ Φ) ⊆ ((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨h1, hvΦ⟩ := mem_inter.1 hv
      obtain ⟨hvP, hvY⟩ := mem_inter.1 h1
      exact mem_inter.2 ⟨mem_inter.2 ⟨mem_union_left _ hvP, mem_union_left _ hvY⟩, hvΦ⟩
    · obtain ⟨h1, hvΦ⟩ := mem_inter.1 hv
      obtain ⟨hvP, hvY⟩ := mem_inter.1 h1
      exact mem_inter.2 ⟨mem_inter.2 ⟨mem_union_right _ hvP, mem_union_right _ hvY⟩, hvΦ⟩
  refine ⟨P₁ ∪ P₂, hT' ▸ isClusterCover_union hc₁ hc₂, ?_⟩
  have hcardU := card_union_le P₁ P₂
  have hcardF : #((P₁ ∩ Y₁) ∩ Φ) + #((P₂ ∩ Y₂) ∩ Φ) ≤ #(((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ) := by
    rw [← card_union_of_disjoint hdisjF]
    exact card_le_card hsubF
  calc #(P₁ ∪ P₂) ≤ #P₁ + #P₂ := hcardU
    _ ≤ M * #((P₁ ∩ Y₁) ∩ Φ) + M * #((P₂ ∩ Y₂) ∩ Φ) := Nat.add_le_add hn₁ hn₂
    _ = M * (#((P₁ ∩ Y₁) ∩ Φ) + #((P₂ ∩ Y₂) ∩ Φ)) := (Nat.mul_add _ _ _).symm
    _ ≤ M * #(((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ) := Nat.mul_le_mul_left M hcardF

/-- **Parallel witnesses are rare.** Under local stochastic noise `IsLocalStochastic w p` on
`Q ⊕ κ` with `∀ l, p l ≤ q ^ M`, in a `parClusterGraph` of maximum degree at most `ΔG ≥ 1` with
`2 e ΔG q < 1`, the probability that a nonempty qubit set `T` satisfies `GoodPar HX G N M Φ T`
is at most `e^{|T| - 1} (2 q)^{|T|} / (1 - 2 e ΔG q)`. -/
theorem prob_goodPar_le [DecidableRel (parClusterGraph HX G N).Adj] {ΔG M : ℕ}
    (hΔG : ∀ v, ((parClusterGraph HX G N).neighborFinset v).card ≤ ΔG)
    (hΔG1 : 1 ≤ ΔG) (hM : 1 ≤ M)
    {w : Finset (Q ⊕ κ) → ℝ} {p : Q ⊕ κ → ℝ} (h : IsLocalStochastic w p) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ l, p l ≤ q ^ M)
    (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1) (T : Finset Q) (hT : T.Nonempty) :
    ∑ Φ with GoodPar HX G N M Φ T, w Φ ≤
      Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) := by
  classical
  set R : Finset (Q ⊕ κ) := T.disjSum ∅ with hRdef
  obtain ⟨t₀, ht₀⟩ := hT
  have hR : R.Nonempty := ⟨.inl t₀, inl_mem_disjSum.2 ht₀⟩
  have hRc : #R = #T := by simp [hRdef]
  set 𝒞 : Finset (Finset (Q ⊕ κ)) :=
    univ.filter fun P => (parClusterGraph HX G N).IsClusterCover R P with h𝒞
  set 𝓑 : BadFamily (Q ⊕ κ) := 𝒞.biUnion fun P => P.powersetCard ((#P + M - 1) / M)
  have hsub : ∀ Φ, GoodPar HX G N M Φ T → ¬ 𝓑.Avoiding Φ := by
    rintro Φ ⟨P, hc, hn⟩
    rw [BadFamily.not_avoiding_iff]
    have hk : (#P + M - 1) / M ≤ #(P ∩ Φ) := (BadFamily.ceil_div_le_iff hM).2 hn
    obtain ⟨f, hf, hfc⟩ := exists_subset_card_eq hk
    refine ⟨f, mem_biUnion.2 ⟨P, mem_filter.2 ⟨mem_univ _, hc⟩,
      mem_powersetCard.2 ⟨hf.trans inter_subset_left, hfc⟩⟩, hf.trans inter_subset_right⟩
  set lam : ℝ := Real.exp 1 * (ΔG : ℝ) with hlamdef
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) < ΔG := by exact_mod_cast hΔG1
    positivity
  have hlamq : lam * (2 * q) = 2 * Real.exp 1 * (ΔG : ℝ) * q := by rw [hlamdef]; ring
  set A : ℝ := Real.exp ((#T : ℝ) - 1) / lam ^ #T with hAdef
  clear_value lam A
  have hf : ∀ P ∈ 𝒞, BadFamily.enumerator (P.powersetCard ((#P + M - 1) / M)) p ≤
      (2 * q) ^ #P := by
    intro P _
    set k := (#P + M - 1) / M
    have hprod : ∀ f ∈ P.powersetCard k, ∏ i ∈ f, p i ≤ (q ^ M) ^ k := by
      intro f hf
      obtain ⟨_, hfc⟩ := mem_powersetCard.1 hf
      calc ∏ i ∈ f, p i ≤ ∏ _i ∈ f, q ^ M :=
            prod_le_prod₀ (fun i _ => h.rate_nonneg i) fun i _ => hpq i
        _ = (q ^ M) ^ k := by rw [prod_const, hfc]
    calc BadFamily.enumerator (P.powersetCard k) p
        ≤ ∑ _f ∈ P.powersetCard k, (q ^ M) ^ k := sum_le_sum hprod
      _ = ((#P).choose k : ℝ) * (q ^ M) ^ k := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
      _ ≤ (2 * q) ^ #P :=
          BadFamily.choose_ceil_mul_pow_le hM #P (pow_nonneg hq0 _) hq0 hq1 le_rfl
  have hcount : ∀ s, #T ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s := by
    intro s hs
    have hfilt : #(𝒞.filter fun C => C.card = s) = #(univ.filter fun C : Finset (Q ⊕ κ) =>
        C.card = s ∧ (parClusterGraph HX G N).IsClusterCover R C) := by
      congr 1
      ext C
      simp only [h𝒞, mem_filter, mem_univ, true_and]
      tauto
    rw [hfilt]
    refine (SimpleGraph.card_clusterCover_le (parClusterGraph HX G N) hΔG R hR s).trans_eq ?_
    rw [hRc, hAdef, ← hlamdef, pow_sub₀ _ hlam0.ne' hs]
    field_simp
  have hd : ∀ C ∈ 𝒞, #T ≤ C.card := by
    intro C hC
    rw [← hRc]
    exact card_le_card (mem_filter.1 hC).2.1
  calc ∑ Φ with GoodPar HX G N M Φ T, w Φ ≤ ∑ Φ with ¬ 𝓑.Avoiding Φ, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _
        rw [mem_filter] at hΦ ⊢
        exact ⟨hΦ.1, hsub Φ hΦ.2⟩
    _ ≤ 𝓑.enumerator p := BadFamily.prob_not_avoiding_le h 𝓑
    _ ≤ ∑ P ∈ 𝒞, BadFamily.enumerator (P.powersetCard ((#P + M - 1) / M)) p :=
        BadFamily.enumerator_biUnion_le 𝒞 _ h.rate_nonneg
    _ ≤ A * (lam * (2 * q)) ^ #T / (1 - lam * (2 * q)) :=
        BadFamily.sum_cluster_le_geom 𝒞 (by positivity) (by rw [hAdef]; positivity) hlam0.le
          (hlamq ▸ hr) hf hcount hd
    _ = Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) := by
        have hnum : A * (lam * (2 * q)) ^ #T = Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T := by
          rw [hAdef, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlam0.ne')]
        rw [hnum, hlamq]

variable (HX G N) in
/-- `T` has a **syndrome-weighted parallel witness** for the faults `Φ`: a cluster cover `P` of
`T.disjSum ∅` in `parClusterGraph HX G N` satisfying both `#P ≤ M₁ * #(P ∩ Φ)` (overall fault
density) and `#T ≤ M₂ * #(P ∩ Φ).toRight` (syndrome-error count alone). -/
def GoodParSynd (M₁ M₂ : ℕ) (Φ : Finset (Q ⊕ κ)) (T : Finset Q) : Prop :=
  ∃ P : Finset (Q ⊕ κ), (parClusterGraph HX G N).IsClusterCover (T.disjSum ∅) P ∧
    #P ≤ M₁ * #(P ∩ Φ) ∧ #T ≤ M₂ * #(P ∩ Φ).toRight

noncomputable instance (M₁ M₂ : ℕ) (T : Finset Q) :
    DecidablePred fun Φ => GoodParSynd HX G N M₁ M₂ Φ T :=
  Classical.decPred _

variable (HX G N) in
/-- Every subset `T ⊆ supp x` has a cluster cover `P` in `parClusterGraph HX G N` whose fault
density inside `Y` is at least `1 / M₁` and whose syndrome-error count inside `Y` is at least
`#T / M₂`. -/
def WitnessedParSynd (M₁ M₂ : ℕ) (Φ Y : Finset (Q ⊕ κ)) (x : Q → F2) : Prop :=
  ∀ T : Finset Q, (∀ t ∈ T, x t ≠ 0) → ∃ P : Finset (Q ⊕ κ),
    (parClusterGraph HX G N).IsClusterCover (T.disjSum ∅) P ∧
      #P ≤ M₁ * #((P ∩ Y) ∩ Φ) ∧ #T ≤ M₂ * #((P ∩ Y) ∩ Φ).toRight

omit [Fintype κ] [Fintype Q] in
theorem witnessedParSynd_zero {M₁ M₂ : ℕ} (Φ Y : Finset (Q ⊕ κ)) :
    WitnessedParSynd HX G N M₁ M₂ Φ Y 0 := by
  intro T hT
  have hT0 : T = ∅ := eq_empty_of_forall_notMem fun t ht => hT t ht rfl
  subst hT0
  exact ⟨∅, ⟨fun v hv => by simp at hv, fun v hv => absurd hv (notMem_empty v)⟩,
    Nat.zero_le _, Nat.zero_le _⟩

omit [Fintype κ] [Fintype Q] in
/-- Syndrome-weighted parallel witnesses with fault anchors in disjoint sets `Y₁`, `Y₂` combine
into witnesses for `x₁ + x₂` anchored in `Y₁ ∪ Y₂`. -/
theorem WitnessedParSynd.add {M₁ M₂ : ℕ} {Φ Y₁ Y₂ : Finset (Q ⊕ κ)} {x₁ x₂ : Q → F2}
    (h₁ : WitnessedParSynd HX G N M₁ M₂ Φ Y₁ x₁)
    (h₂ : WitnessedParSynd HX G N M₁ M₂ Φ Y₂ x₂) (hY : Disjoint Y₁ Y₂) :
    WitnessedParSynd HX G N M₁ M₂ Φ (Y₁ ∪ Y₂) (x₁ + x₂) := by
  intro T hT
  set T₁ := T.filter fun t => x₁ t ≠ 0
  set T₂ := T.filter fun t => x₂ t ≠ 0
  obtain ⟨P₁, hc₁, hn₁, hs₁⟩ := h₁ T₁ fun t ht => (mem_filter.1 ht).2
  obtain ⟨P₂, hc₂, hn₂, hs₂⟩ := h₂ T₂ fun t ht => (mem_filter.1 ht).2
  have hTsubU : T ⊆ T₁ ∪ T₂ := by
    intro t ht
    rw [mem_union]
    by_cases h : x₁ t = 0
    · refine Or.inr (mem_filter.2 ⟨ht, fun h' => hT t ht ?_⟩)
      simp [h, h']
    · exact Or.inl (mem_filter.2 ⟨ht, h⟩)
  have hT' : T.disjSum (∅ : Finset κ) = T₁.disjSum ∅ ∪ T₂.disjSum ∅ := by
    ext v
    rcases v with t | k
    · simp only [inl_mem_disjSum, mem_union, T₁, T₂, mem_filter]
      constructor
      · intro ht
        by_cases h : x₁ t = 0
        · exact Or.inr ⟨ht, fun h' => hT t ht (by simp [h, h'])⟩
        · exact Or.inl ⟨ht, h⟩
      · rintro (⟨ht, -⟩ | ⟨ht, -⟩) <;> exact ht
    · simp
  have hdisjF : Disjoint ((P₁ ∩ Y₁) ∩ Φ) ((P₂ ∩ Y₂) ∩ Φ) := by
    refine disjoint_left.2 fun v hv₁ hv₂ => ?_
    exact disjoint_left.1 hY (mem_inter.1 (mem_inter.1 hv₁).1).2
      (mem_inter.1 (mem_inter.1 hv₂).1).2
  have hsubF : ((P₁ ∩ Y₁) ∩ Φ) ∪ ((P₂ ∩ Y₂) ∩ Φ) ⊆ ((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨h1, hvΦ⟩ := mem_inter.1 hv
      obtain ⟨hvP, hvY⟩ := mem_inter.1 h1
      exact mem_inter.2 ⟨mem_inter.2 ⟨mem_union_left _ hvP, mem_union_left _ hvY⟩, hvΦ⟩
    · obtain ⟨h1, hvΦ⟩ := mem_inter.1 hv
      obtain ⟨hvP, hvY⟩ := mem_inter.1 h1
      exact mem_inter.2 ⟨mem_inter.2 ⟨mem_union_right _ hvP, mem_union_right _ hvY⟩, hvΦ⟩
  have hdisjR : Disjoint ((P₁ ∩ Y₁) ∩ Φ).toRight ((P₂ ∩ Y₂) ∩ Φ).toRight := by
    refine disjoint_left.2 fun k hk₁ hk₂ =>
      disjoint_left.1 hdisjF (mem_toRight.1 hk₁) (mem_toRight.1 hk₂)
  have hsubR : ((P₁ ∩ Y₁) ∩ Φ).toRight ∪ ((P₂ ∩ Y₂) ∩ Φ).toRight ⊆
      (((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ).toRight := by
    intro k hk
    rcases mem_union.1 hk with hk | hk
    · exact mem_toRight.2 (hsubF (mem_union_left _ (mem_toRight.1 hk)))
    · exact mem_toRight.2 (hsubF (mem_union_right _ (mem_toRight.1 hk)))
  refine ⟨P₁ ∪ P₂, hT' ▸ isClusterCover_union hc₁ hc₂, ?_, ?_⟩
  · have hcardF : #((P₁ ∩ Y₁) ∩ Φ) + #((P₂ ∩ Y₂) ∩ Φ) ≤ #(((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ) := by
      rw [← card_union_of_disjoint hdisjF]
      exact card_le_card hsubF
    calc #(P₁ ∪ P₂) ≤ #P₁ + #P₂ := card_union_le P₁ P₂
      _ ≤ M₁ * #((P₁ ∩ Y₁) ∩ Φ) + M₁ * #((P₂ ∩ Y₂) ∩ Φ) := Nat.add_le_add hn₁ hn₂
      _ = M₁ * (#((P₁ ∩ Y₁) ∩ Φ) + #((P₂ ∩ Y₂) ∩ Φ)) := (Nat.mul_add _ _ _).symm
      _ ≤ M₁ * #(((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ) := Nat.mul_le_mul_left M₁ hcardF
  · have hcardR : #((P₁ ∩ Y₁) ∩ Φ).toRight + #((P₂ ∩ Y₂) ∩ Φ).toRight ≤
        #(((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ).toRight := by
      rw [← card_union_of_disjoint hdisjR]
      exact card_le_card hsubR
    calc #T ≤ #(T₁ ∪ T₂) := card_le_card hTsubU
      _ ≤ #T₁ + #T₂ := card_union_le T₁ T₂
      _ ≤ M₂ * #((P₁ ∩ Y₁) ∩ Φ).toRight + M₂ * #((P₂ ∩ Y₂) ∩ Φ).toRight :=
          Nat.add_le_add hs₁ hs₂
      _ = M₂ * (#((P₁ ∩ Y₁) ∩ Φ).toRight + #((P₂ ∩ Y₂) ∩ Φ).toRight) := (Nat.mul_add _ _ _).symm
      _ ≤ M₂ * #(((P₁ ∪ P₂) ∩ (Y₁ ∪ Y₂)) ∩ Φ).toRight := Nat.mul_le_mul_left M₂ hcardR

/-- **Syndrome-rate-controlled parallel witness bound**: under local stochastic noise on `Q ⊕ κ`
with qubit fault rates `p (.inl q) ≤ q₀ ^ M₁` and syndrome-error rates
`p (.inr k) ≤ q₀ ^ M₁ * qD ^ M₂`, whenever `2 e ΔG q₀ < 1` the probability of
`GoodParSynd HX G N M₁ M₂ Φ T` is at most
`e^{|T| - 1} (2 q₀ qD)^{|T|} / (1 - 2 e ΔG q₀)`.
In particular, fixing any sub-threshold `q₀` and letting the syndrome error rate `p_D → 0`
sends the effective residual rate `2 e q₀ qD` to `0` independently of the qubit error rate. -/
theorem prob_goodParSynd_le [DecidableRel (parClusterGraph HX G N).Adj] {ΔG M₁ M₂ : ℕ}
    (hΔG : ∀ v, ((parClusterGraph HX G N).neighborFinset v).card ≤ ΔG)
    (hΔG1 : 1 ≤ ΔG)
    {w : Finset (Q ⊕ κ) → ℝ} {p : Q ⊕ κ → ℝ} (h : IsLocalStochastic w p) {q₀ qD : ℝ}
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hqD0 : 0 ≤ qD) (hqD1 : qD ≤ 1)
    (hpQ : ∀ q : Q, p (.inl q) ≤ q₀ ^ M₁)
    (hpD : ∀ k : κ, p (.inr k) ≤ q₀ ^ M₁ * qD ^ M₂)
    (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1) (T : Finset Q) (hT : T.Nonempty) :
    ∑ Φ with GoodParSynd HX G N M₁ M₂ Φ T, w Φ ≤
      Real.exp ((#T : ℝ) - 1) * (2 * q₀ * qD) ^ #T /
        (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀) := by
  classical
  set R : Finset (Q ⊕ κ) := T.disjSum ∅ with hRdef
  obtain ⟨t₀, ht₀⟩ := hT
  have hR : R.Nonempty := ⟨.inl t₀, inl_mem_disjSum.2 ht₀⟩
  have hRc : #R = #T := by simp [hRdef]
  set 𝒞 : Finset (Finset (Q ⊕ κ)) :=
    univ.filter fun P => (parClusterGraph HX G N).IsClusterCover R P with h𝒞
  let goodSub : Finset (Q ⊕ κ) → Finset (Finset (Q ⊕ κ)) := fun P =>
    P.powerset.filter fun f => #P ≤ M₁ * #f ∧ #T ≤ M₂ * #f.toRight
  set 𝓑 : BadFamily (Q ⊕ κ) := 𝒞.biUnion goodSub
  have hsub : ∀ Φ, GoodParSynd HX G N M₁ M₂ Φ T → ¬ 𝓑.Avoiding Φ := by
    rintro Φ ⟨P, hc, h1, h2⟩
    rw [BadFamily.not_avoiding_iff]
    refine ⟨P ∩ Φ, mem_biUnion.2 ⟨P, mem_filter.2 ⟨mem_univ _, hc⟩,
      mem_filter.2 ⟨mem_powerset.2 inter_subset_left, h1, h2⟩⟩, inter_subset_right⟩
  have hprod_le : ∀ P (f : Finset (Q ⊕ κ)), f ∈ goodSub P →
      ∏ v ∈ f, p v ≤ q₀ ^ #P * qD ^ #T := by
    intro P f hf
    obtain ⟨_, h1, h2⟩ := mem_filter.1 hf
    have hsplit : ∏ v ∈ f, p v =
        (∏ q ∈ f.toLeft, p (.inl q)) * (∏ k ∈ f.toRight, p (.inr k)) := by
      have hf_eq : f = f.toLeft.disjSum f.toRight := by
        ext v; rcases v with q | k <;> simp [mem_toLeft, mem_toRight]
      conv_lhs => rw [hf_eq]
      rw [Finset.prod_disjSum]
    rw [hsplit]
    have hL : ∏ q ∈ f.toLeft, p (.inl q) ≤ (q₀ ^ M₁) ^ #f.toLeft := by
      calc ∏ q ∈ f.toLeft, p (.inl q) ≤ ∏ _q ∈ f.toLeft, q₀ ^ M₁ :=
            prod_le_prod₀ (fun q _ => h.rate_nonneg (.inl q)) fun q _ => hpQ q
        _ = (q₀ ^ M₁) ^ #f.toLeft := by rw [prod_const]
    have hR' : ∏ k ∈ f.toRight, p (.inr k) ≤ (q₀ ^ M₁ * qD ^ M₂) ^ #f.toRight := by
      calc ∏ k ∈ f.toRight, p (.inr k) ≤ ∏ _k ∈ f.toRight, (q₀ ^ M₁ * qD ^ M₂) :=
            prod_le_prod₀ (fun k _ => h.rate_nonneg (.inr k)) fun k _ => hpD k
        _ = (q₀ ^ M₁ * qD ^ M₂) ^ #f.toRight := by rw [prod_const]
    have hL0 : 0 ≤ ∏ q ∈ f.toLeft, p (.inl q) := prod_nonneg fun q _ => h.rate_nonneg (.inl q)
    have hR0 : 0 ≤ ∏ k ∈ f.toRight, p (.inr k) := prod_nonneg fun k _ => h.rate_nonneg (.inr k)
    have hmul : (∏ q ∈ f.toLeft, p (.inl q)) * (∏ k ∈ f.toRight, p (.inr k)) ≤
        (q₀ ^ M₁) ^ #f.toLeft * (q₀ ^ M₁ * qD ^ M₂) ^ #f.toRight :=
      mul_le_mul hL hR' hR0 (pow_nonneg (pow_nonneg hq₀0 _) _)
    have hcombine : (q₀ ^ M₁) ^ #f.toLeft * (q₀ ^ M₁ * qD ^ M₂) ^ #f.toRight =
        q₀ ^ (M₁ * #f) * qD ^ (M₂ * #f.toRight) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, ← pow_mul, ← pow_mul, card_toLeft_add_card_toRight]
    rw [hcombine] at hmul
    exact hmul.trans (mul_le_mul (pow_le_pow_of_le_one hq₀0 hq₀1 h1)
      (pow_le_pow_of_le_one hqD0 hqD1 h2) (pow_nonneg hqD0 _) (pow_nonneg hq₀0 _))
  have henum_le : ∀ P ∈ 𝒞, BadFamily.enumerator (goodSub P) p ≤ qD ^ #T * (2 * q₀) ^ #P := by
    intro P _
    calc BadFamily.enumerator (goodSub P) p
        ≤ ∑ _f ∈ goodSub P, q₀ ^ #P * qD ^ #T := sum_le_sum fun f hf => hprod_le P f hf
      _ = (#(goodSub P) : ℝ) * (q₀ ^ #P * qD ^ #T) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ #P : ℝ) * (q₀ ^ #P * qD ^ #T) := by
          have hcard : #(goodSub P) ≤ 2 ^ #P := by
            calc #(goodSub P) ≤ #(P.powerset) := card_filter_le _ _
              _ = 2 ^ #P := card_powerset P
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg (pow_nonneg hq₀0 _) (pow_nonneg hqD0 _))
      _ = qD ^ #T * (2 * q₀) ^ #P := by rw [mul_pow]; ring
  set lam : ℝ := Real.exp 1 * (ΔG : ℝ) with hlamdef
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) < ΔG := by exact_mod_cast hΔG1
    positivity
  have hlamq : lam * (2 * q₀) = 2 * Real.exp 1 * (ΔG : ℝ) * q₀ := by rw [hlamdef]; ring
  set A : ℝ := Real.exp ((#T : ℝ) - 1) / lam ^ #T with hAdef
  clear_value lam A
  have hcount : ∀ s, #T ≤ s → (#(𝒞.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s := by
    intro s hs
    have hfilt : #(𝒞.filter fun C => C.card = s) = #(univ.filter fun C : Finset (Q ⊕ κ) =>
        C.card = s ∧ (parClusterGraph HX G N).IsClusterCover R C) := by
      congr 1; ext C; simp only [h𝒞, mem_filter, mem_univ, true_and]; tauto
    rw [hfilt]
    refine (SimpleGraph.card_clusterCover_le (parClusterGraph HX G N) hΔG R hR s).trans_eq ?_
    rw [hRc, hAdef, ← hlamdef, pow_sub₀ _ hlam0.ne' hs]
    field_simp
  have hd : ∀ C ∈ 𝒞, #T ≤ C.card := fun C hC => by
    rw [← hRc]; exact card_le_card (mem_filter.1 hC).2.1
  have hgeom : ∑ P ∈ 𝒞, (2 * q₀) ^ #P ≤ A * (lam * (2 * q₀)) ^ #T / (1 - lam * (2 * q₀)) :=
    BadFamily.sum_cluster_le_geom 𝒞 (by positivity) (by rw [hAdef]; positivity) hlam0.le
      (hlamq ▸ hr) (fun _ _ => le_rfl) hcount hd
  calc ∑ Φ with GoodParSynd HX G N M₁ M₂ Φ T, w Φ
      ≤ ∑ Φ with ¬ 𝓑.Avoiding Φ, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _
        rw [mem_filter] at hΦ ⊢
        exact ⟨hΦ.1, hsub Φ hΦ.2⟩
    _ ≤ 𝓑.enumerator p := BadFamily.prob_not_avoiding_le h 𝓑
    _ ≤ ∑ P ∈ 𝒞, BadFamily.enumerator (goodSub P) p :=
        BadFamily.enumerator_biUnion_le 𝒞 _ h.rate_nonneg
    _ ≤ ∑ P ∈ 𝒞, qD ^ #T * (2 * q₀) ^ #P := sum_le_sum henum_le
    _ = qD ^ #T * ∑ P ∈ 𝒞, (2 * q₀) ^ #P := (mul_sum _ _ _).symm
    _ ≤ qD ^ #T * (A * (lam * (2 * q₀)) ^ #T / (1 - lam * (2 * q₀))) :=
        mul_le_mul_of_nonneg_left hgeom (pow_nonneg hqD0 _)
    _ = Real.exp ((#T : ℝ) - 1) * (2 * q₀ * qD) ^ #T /
          (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀) := by
        have hnum : A * (lam * (2 * q₀)) ^ #T = Real.exp ((#T : ℝ) - 1) * (2 * q₀) ^ #T := by
          rw [hAdef, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlam0.ne')]
        rw [hnum, hlamq, mul_div_assoc', mul_pow]
        ring

end Witness

end Parallel

end SingleShotPerc

namespace HGPSSF

namespace FGL

variable {κ ι γ : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {H : Matrix κ ι F2} {cA cB : ℕ} {δ β : ℝ}

/-- Integer residual-weight multiplier `⌈2 (c_th + 1) / ((1 - 8 δ) cA)⌉` for FGL Algorithm 3. -/
noncomputable def cParRes (cA : ℕ) (δ c_th : ℝ) : ℕ :=
  Nat.ceil (2 * (c_th + 1) / ((1 - 8 * δ) * (cA : ℝ)))

/-- Total parallel witness ratio `M_par = (1 + mFlip cA β * cB) + cParRes cA δ c_th`. -/
noncomputable def mParRes (cA cB : ℕ) (δ β c_th : ℝ) : ℕ :=
  1 + mFlip cA β * cB + cParRes cA δ c_th

/-- Monotonicity of induced-subgraph reachability under both subgraph inclusion and vertex-set
inclusion. -/
private theorem reachable_induce_mono_le {V : Type*} {Γ₁ Γ₂ : SimpleGraph V} (hG : Γ₁ ≤ Γ₂)
    {s t : Set V} (h : s ⊆ t) {a b : V} {ha : a ∈ s} {hb : b ∈ s}
    (hr : (Γ₁.induce s).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (Γ₂.induce t).Reachable ⟨a, h ha⟩ ⟨b, h hb⟩ :=
  hr.map (⟨fun x => ⟨x.val, h x.property⟩, fun hadj => hG hadj⟩ : Γ₁.induce s →g Γ₂.induce t)

/-- **Connectivity of a cluster extended by its reduced residual support**:
if `C` is connected in `parClusterGraph (hgpHX H H) (gen H) N`, `x` is supported in `C.toLeft`,
`y ∈ stab H`, and `R = x + y` is `Red (stab H)` with `cB |R| < cA W`, then every component of
`qfs R` in `clusterGraph` meets or shares an `hgpHX`-check with `C`, so `C ∪ qfs R` is connected
in `parClusterGraph`. -/
theorem isConnectedFinset_union_qfs {W : ℕ} {N : ι × κ → Finset (κ × ι)}
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hδ8 : δ < 1 / 8)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    {C : Finset (Qb κ ι ⊕ (κ × ι))}
    (hCconn : (parClusterGraph (hgpHX H H) (gen H) N).IsConnectedFinset C)
    {x y : Qb κ ι → F2} (hx : ∀ q, x q ≠ 0 → q ∈ C.toLeft) (hy : y ∈ stab H)
    (hred : Red (stab H) (x + y)) (hsize : cB * hammingNorm (x + y) < cA * W) :
    (parClusterGraph (hgpHX H H) (gen H) N).IsConnectedFinset (C ∪ qfs (x + y)) := by
  classical
  set Γ := parClusterGraph (hgpHX H H) (gen H) N
  set Γ₀ := clusterGraph (hgpHX H H) (gen H)
  set R := x + y
  set X : Finset (Qb κ ι ⊕ (κ × ι)) := qfs R
  set U : Finset (Qb κ ι ⊕ (κ × ι)) := C ∪ X
  obtain ⟨u₀, hu₀C⟩ := hCconn.nonempty
  have hu₀U : u₀ ∈ U := mem_union_left _ hu₀C
  have hreach_u₀ : ∀ v (hv : v ∈ U), (Γ.induce (U : Set _)).Reachable ⟨u₀, hu₀U⟩ ⟨v, hv⟩ := by
    intro v hv
    by_cases hvC : v ∈ C
    · exact SimpleGraph.Reachable.induce_mono (coe_subset.2 subset_union_left)
        (hCconn.preconnected ⟨u₀, hu₀C⟩ ⟨v, hvC⟩)
    · have hvX : v ∈ X := (mem_union.1 hv).resolve_left hvC
      set A := componentOf Γ₀ X v
      have hvA : v ∈ A := self_mem_componentOf hvX
      have hAX : A ⊆ X := componentOf_subset Γ₀ X v
      have hAU : A ⊆ U := hAX.trans subset_union_right
      have hAsep : Sep Γ₀ X A := sep_componentOf X v
      have hAconn : Γ₀.IsConnectedFinset A := isConnectedFinset_componentOf hvX
      -- Every component `A` of `qfs R` must meet or share an `hgpHX`-check with `C.toLeft`.
      have htouch : ∃ q ∈ A.toLeft, ∃ q' ∈ C.toLeft,
          q = q' ∨ ∃ k, hgpHX H H k q ≠ 0 ∧ hgpHX H H k q' ≠ 0 := by
        by_contra hno
        push Not at hno
        have hmul0 : hgpHX H H *ᵥ F2.restrict A.toLeft R = 0 := by
          funext k
          by_cases hkA : ∃ q ∈ A.toLeft, hgpHX H H k q ≠ 0
          · obtain ⟨q, hqA, hkq⟩ := hkA
            have hcompl0 : (hgpHX H H *ᵥ F2.restrict A.toLeftᶜ R) k = 0 := by
              rw [mulVec, dotProduct]
              refine Finset.sum_eq_zero fun q' _ => ?_
              by_cases hq'A : q' ∈ A.toLeft
              · simp [F2.restrict, hq'A]
              · by_cases hRq' : R q' = 0
                · simp [F2.restrict, hRq']
                · have hkq' : hgpHX H H k q' = 0 := by
                    by_contra hkq'ne
                    have hqq' : q ≠ q' := fun h => hq'A (h ▸ hqA)
                    have hq'X : (.inl q' : Qb κ ι ⊕ (κ × ι)) ∈ X := by
                      simp [X, qfs, hRq']
                    have hadj : Γ₀.Adj (.inl q) (.inl q') :=
                      ⟨hqq', Or.inl ⟨k, hkq, hkq'ne⟩⟩
                    exact hq'A (mem_toLeft.2 (hAsep.mem (mem_toLeft.1 hqA) hq'X hadj))
                  rw [hkq', zero_mul]
            have hx0 : (hgpHX H H *ᵥ x) k = 0 := by
              rw [mulVec, dotProduct]
              refine Finset.sum_eq_zero fun q' _ => ?_
              by_cases hxq' : x q' = 0
              · rw [hxq', mul_zero]
              · have hq'C : q' ∈ C.toLeft := hx q' hxq'
                have hkq' : hgpHX H H k q' = 0 := (hno q hqA q' hq'C).2 k hkq
                rw [hkq', zero_mul]
            have hR0 : (hgpHX H H *ᵥ R) k = 0 := by
              change (hgpHX H H *ᵥ (x + y)) k = 0
              rw [mulVec_add, hgpHX_mulVec_of_mem_stab hy, add_zero]
              exact hx0
            have hsplit : (hgpHX H H *ᵥ R) k =
                (hgpHX H H *ᵥ F2.restrict A.toLeft R) k + (hgpHX H H *ᵥ F2.restrict A.toLeftᶜ R) k
                  := by
              rw [← Pi.add_apply, ← mulVec_add, res_add_res_compl]
            rw [hR0, hcompl0, add_zero] at hsplit
            exact hsplit.symm
          · push Not at hkA
            rw [mulVec, dotProduct]
            refine Finset.sum_eq_zero fun q _ => ?_
            by_cases hqA : q ∈ A.toLeft
            · rw [hkA q hqA, zero_mul]
            · simp [F2.restrict, hqA]
        have hsizeA : cB * hammingNorm (F2.restrict A.toLeft R) < cA * W :=
          lt_of_le_of_lt (Nat.mul_le_mul_left cB (hammingNorm_res_le _ _)) hsize
        have hrob := lemma15 hdegA hdegB hcA hcAB hδ0 hδ8 hA hB (red_res hred A.toLeft) hsizeA
        rw [hmul0, hammingNorm_zero, Nat.cast_zero] at hrob
        have hcoef : (0 : ℝ) < (1 - 8 * δ) * cA / 2 := by
          have : (0 : ℝ) < 1 - 8 * δ := by linarith
          have : (0 : ℝ) < cA := by exact_mod_cast hcA
          positivity
        have hnorm0 : hammingNorm (F2.restrict A.toLeft R) = 0 := by
          have hle0 : (hammingNorm (F2.restrict A.toLeft R) : ℝ) ≤ 0 := by nlinarith
          exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle0)
        rcases v with q₀ | k₀
        · have hRq₀ : R q₀ ≠ 0 := by simpa [X, qfs] using hvX
          have hq₀A : q₀ ∈ A.toLeft := mem_toLeft.2 hvA
          have hpos : 0 < hammingNorm (F2.restrict A.toLeft R) :=
            Finset.card_pos.2 ⟨q₀, mem_filter.2 ⟨mem_univ _,
              by rw [F2.restrict, ite_eq_left hq₀A]; exact hRq₀⟩⟩
          omega
        · simp [X, qfs] at hvX
      obtain ⟨q, hqA, q', hq'C, hqq'⟩ := htouch
      have hqU : (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ U := hAU (mem_toLeft.1 hqA)
      have hq'U : (.inl q' : Qb κ ι ⊕ (κ × ι)) ∈ U := mem_union_left _ (mem_toLeft.1 hq'C)
      have h1 : (Γ.induce (U : Set _)).Reachable ⟨u₀, hu₀U⟩ ⟨.inl q', hq'U⟩ :=
        SimpleGraph.Reachable.induce_mono (coe_subset.2 subset_union_left)
          (hCconn.preconnected ⟨u₀, hu₀C⟩ ⟨.inl q', mem_toLeft.1 hq'C⟩)
      have h2 : (Γ.induce (U : Set _)).Reachable ⟨.inl q', hq'U⟩ ⟨.inl q, hqU⟩ := by
        rcases hqq' with rfl | ⟨k, hkq, hkq'⟩
        · exact Reachable.refl _
        · by_cases heq : q' = q
          · subst heq; exact Reachable.refl _
          · exact (show (Γ.induce (U : Set _)).Adj ⟨.inl q', hq'U⟩ ⟨.inl q, hqU⟩ from
              ⟨heq, Or.inl ⟨k, hkq', hkq⟩⟩).reachable
      have h3 : (Γ.induce (U : Set _)).Reachable ⟨.inl q, hqU⟩ ⟨v, hv⟩ :=
        reachable_induce_mono_le clusterGraph_le_parClusterGraph (coe_subset.2 hAU)
          (hAconn.preconnected ⟨.inl q, mem_toLeft.1 hqA⟩ ⟨v, hvA⟩)
      exact (h1.trans h2).trans h3
  have : Nonempty (U : Set (Qb κ ι ⊕ (κ × ι))) := ⟨⟨u₀, hu₀U⟩⟩
  exact SimpleGraph.Connected.mk fun a b =>
    (hreach_u₀ a.val a.property).symm.trans (hreach_u₀ b.val b.property)

/-- Induction over connected components of `supp Φ L` in `parClusterGraph`. -/
private theorem exists_mem_of_components_par {N : ι × κ → Finset (κ × ι)}
    {Φ : Finset (Qb κ ι ⊕ (κ × ι))} {L : List (Qb κ ι → F2)} {s : κ × ι → F2}
    {R : Finset (Qb κ ι ⊕ (κ × ι)) → (Qb κ ι → F2) → Prop}
    (hrun : FGLRun H cA β s L) (h0 : R ∅ 0)
    (hadd : ∀ A B x y, Disjoint A B → R A x → R B y → R (A ∪ B) (x + y))
    (hcomp : ∀ v ∈ supp Φ L, ∃ y ∈ stab H,
      R (componentOf (parClusterGraph (hgpHX H H) (gen H) N) (supp Φ L) v)
        (F2.restrict (componentOf (parClusterGraph (hgpHX H H) (gen H) N) (supp Φ L) v).toLeft
          (errQ Φ) +
          (L.filter (PY (componentOf (parClusterGraph (hgpHX H H) (gen H) N)
            (supp Φ L) v))).sum + y))
    (Y : Finset (Qb κ ι ⊕ (κ × ι)))
    (hY : Sep (parClusterGraph (hgpHX H H) (gen H) N) (supp Φ L) Y) :
    ∃ y ∈ stab H, R Y (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) := by
  set Γ := parClusterGraph (hgpHX H H) (gen H) N
  induction Y using Finset.strongInduction with
  | H Y ih =>
  rcases Y.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · refine ⟨0, (stab H).zero_mem, ?_⟩
    have h1 : F2.restrict (∅ : Finset (Qb κ ι ⊕ (κ × ι))).toLeft (errQ Φ) = 0 := res_eq_zero (by
      simp)
    have h2 : L.filter (PY (∅ : Finset (Qb κ ι ⊕ (κ × ι)))) = [] :=
      List.filter_eq_nil_iff.2 fun F _ => by simp [PY]
    rw [h1, h2]
    simpa using h0
  set C := componentOf Γ (supp Φ L) v
  have hCY : C ⊆ Y := hY.componentOf_subset hv
  have hC : Sep Γ (supp Φ L) C := sep_componentOf _ _
  have hCcl : Sep (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) C := hC.of_parClusterGraph
  have hvC : v ∈ C := self_mem_componentOf (hY.1 hv)
  have hY' := hY.sdiff hC
  obtain ⟨y₁, hy₁, h₁⟩ := hcomp v (hY.1 hv)
  obtain ⟨y₂, hy₂, h₂⟩ := ih (Y \ C) (sdiff_ssubset hCY ⟨v, hvC⟩) hY'
  have hdisj : Disjoint C (Y \ C) := disjoint_sdiff
  have hYeq : Y = C ∪ (Y \ C) := (union_sdiff_of_subset hCY).symm
  have hL : Disjoint C.toLeft (Y \ C).toLeft := by
    rw [Finset.disjoint_left]; intro q h1 h2
    exact Finset.disjoint_left.1 hdisj (mem_toLeft.1 h1) (mem_toLeft.1 h2)
  have hYL : Y.toLeft = C.toLeft ∪ (Y \ C).toLeft := by rw [← toLeft_union, ← hYeq]
  have hLX : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ supp Φ L := fun F hF q hq =>
    inl_mem_supp.2 (Or.inr ⟨F, hF, hq⟩)
  have hsplit : (L.filter (PY Y)).sum = (L.filter (PY C)).sum + (L.filter (PY (Y \ C))).sum :=
    sum_filter_PY_union hdisj hYL.symm hCcl hrun.small hLX
  refine ⟨y₁ + y₂, (stab H).add_mem hy₁ hy₂, ?_⟩
  have heq : F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + (y₁ + y₂) =
      (F2.restrict C.toLeft (errQ Φ) + (L.filter (PY C)).sum + y₁) +
        (F2.restrict (Y \ C).toLeft (errQ Φ) + (L.filter (PY (Y \ C))).sum + y₂) := by
    rw [hsplit, hYL, res_union hL]
    abel
  rw [heq]
  have := hadd _ _ _ _ hdisj h₁ h₂
  rwa [← hYeq] at this

/-- **Subset witnesses for the whole residual of FGL Algorithm 3** at exact `δ < 1/16`,
`0 < β < 1 - 16 δ`: under `NoFracPar`, every maximal parallel run of `n > log_{1/η} |σ₀|` sweeps
admits a stabilizer `y ∈ stab H` such that every subset `T ⊆ supp (errQ Φ + Ls.flatten.sum + y)`
has a parallel cluster-cover witness (`GoodPar`) with fault ratio `1 / mParRes cA cB δ β c_th`. -/
theorem witnessed_parallel_of_noFracCluster [Fintype γ] {W b t : ℕ}
    {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N)
    (hb : ∀ g, #(N g) ≤ b) (hb0 : 0 < b) (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    {c_th η : ℝ} (hc_th : 0 < c_th)
    (hη : 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
      ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
        (b : ℝ) * c_th) ≤ η)
    (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W)
    {Φ : Finset (Qb κ ι ⊕ (κ × ι))}
    (hno : NoFracPar (hgpHX H H) (gen H) N (1 + mFlip cA β * cB) t Φ)
    {n : ℕ} (hn : Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < n)
    {Ls : List (List (Qb κ ι → F2))}
    (hrun : FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
      (List.replicate n cyc).flatten Ls) :
    ∃ y ∈ stab H, ∀ T : Finset (Qb κ ι),
      (∀ q ∈ T, (errQ Φ + Ls.flatten.sum + y) q ≠ 0) →
        GoodPar (hgpHX H H) (gen H) N (mParRes cA cB δ β c_th) Φ T := by
  classical
  set Γ := parClusterGraph (hgpHX H H) (gen H) N
  set L := Ls.flatten
  set X := supp Φ L
  have hseq : FGLRun H cA β (hgpHX H H *ᵥ errQ Φ + errC Φ) L := hrun.fglRun
  have hLX : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ X := fun F hF q hq =>
    inl_mem_supp.2 (Or.inr ⟨F, hF, hq⟩)
  have hδ8 : δ < 1 / 8 := by linarith
  have hcomp : ∀ v ∈ X, ∃ y ∈ stab H,
      WitnessedPar (hgpHX H H) (gen H) N (mParRes cA cB δ β c_th) Φ (componentOf Γ X v)
        (F2.restrict (componentOf Γ X v).toLeft (errQ Φ) +
          (L.filter (PY (componentOf Γ X v))).sum + y) := by
    intro v hv
    set C := componentOf Γ X v
    have hCsep : Sep Γ X C := sep_componentOf X v
    have hCcl : Sep (clusterGraph (hgpHX H H) (gen H)) X C := hCsep.of_parClusterGraph
    have hCconn : Γ.IsConnectedFinset C := isConnectedFinset_componentOf hv
    have hCfrac : #C ≤ (1 + mFlip cA β * cB) * #(C ∩ Φ) :=
      FGL.card_le_of_sep (fun a => (hdegA a).le.trans hcAB) (fun b => (hdegB b).le)
        hcA (lt_of_lt_of_le hcA hcAB) hβ0 hCcl hseq
    have hClt : #C < t := by
      by_contra hge
      exact absurd (hno C (by omega) hCconn) (not_lt.2 hCfrac)
    have hCL : FGLMaxRun H cA β colour
        (F2.restrict (nbhd (hgpHX H H) C) (hgpHX H H *ᵥ errQ Φ + errC Φ))
        (List.replicate n cyc).flatten (Ls.map fun R => R.filter (PY C)) :=
      hrun.restrict_parClusterGraph hc hcA hβ0 hCsep hLX (hP hCcl hseq.small) (hnP hCcl)
    have h0C : F2.restrict (nbhd (hgpHX H H) C) (hgpHX H H *ᵥ errQ Φ + errC Φ) =
        hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ) := by
      conv_lhs => rw [← res_add_res_compl C.toLeft (errQ Φ)]
      rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hCcl), add_zero,
        res_nbhd_errC hCcl]
    rw [h0C] at hCL
    have hsmallC := component_small_of_lt hdegA hdegB hcA hcAB ht (Φ := Φ) hClt
    have hle_sig : hammingNorm (hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight
      (errC Φ)) ≤
        hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ) := by
      rw [← h0C]; exact hammingNorm_res_le _ _
    have hnC := logb_inv_le_of_le hη0 hη1 hle_sig hn
    have hE := (hCL.round_of_expansion hc hb hb0 hχ hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB
      hc_th hη hη0 hη1 hcyc hsmallC hnC).1
    rw [flatten_map_filter, hammingNorm_res_errC] at hE
    set eC := F2.restrict C.toLeft (errQ Φ)
    set DC := F2.restrict C.toRight (errC Φ)
    set LC := L.filter (PY C)
    obtain ⟨yC, hyCS, hredC, hleC⟩ := exists_red (stab H) (eC + LC.sum)
    have hsumLC : (LC.map hammingNorm).sum ≤ mFlip cA β * hammingNorm (hgpHX H H *ᵥ eC + DC) := by
      have h := hCL.fglRun.sum_le_mFlip hcA hβ0
      rwa [flatten_map_filter] at h
    have hnormLC : hammingNorm LC.sum ≤ (LC.map hammingNorm).sum := hammingNorm_list_sum_le LC
    have hsizeR : cB * hammingNorm (eC + LC.sum + yC) < cA * W := by
      have hex := hammingNorm_add_le eC LC.sum
      have h1 : hammingNorm (eC + LC.sum + yC) ≤
          hammingNorm eC + mFlip cA β * hammingNorm (hgpHX H H *ᵥ eC + DC) := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left cB h1) hsmallC
    have hrob := lemma15 hdegA hdegB hcA hcAB hδ0 hδ8 hA hB hredC hsizeR
    have hσR : hgpHX H H *ᵥ (eC + LC.sum + yC) =
        (hgpHX H H *ᵥ eC + DC + hgpHX H H *ᵥ LC.sum) + DC := by
      rw [mulVec_add (hgpHX H H) (eC + LC.sum) yC, hgpHX_mulVec_of_mem_stab hyCS, add_zero,
        mulVec_add, add_right_comm _ DC, add_assoc _ DC DC, F2.vec_add_self, add_zero]
    have hDCnorm : hammingNorm DC = #(C ∩ Φ).toRight := hammingNorm_res_errC C
    have hRle_real : (1 - 8 * δ) * cA / 2 * (hammingNorm (eC + LC.sum + yC) : ℝ) ≤
        (c_th + 1) * #(C ∩ Φ).toRight := by
      have htri : (hammingNorm (hgpHX H H *ᵥ (eC + LC.sum + yC)) : ℝ) ≤
          (hammingNorm (hgpHX H H *ᵥ eC + DC + hgpHX H H *ᵥ LC.sum) : ℝ) + hammingNorm DC := by
        rw [hσR]; exact_mod_cast hammingNorm_add_le _ _
      rw [hDCnorm] at htri
      linarith
    have hRle_nat : hammingNorm (eC + LC.sum + yC) ≤ cParRes cA δ c_th * #(C ∩ Φ).toRight := by
      have hden : (0 : ℝ) < (1 - 8 * δ) * (cA : ℝ) :=
        mul_pos (by linarith) (by exact_mod_cast hcA)
      have h1 : (hammingNorm (eC + LC.sum + yC) : ℝ) ≤
          2 * (c_th + 1) / ((1 - 8 * δ) * (cA : ℝ)) * #(C ∩ Φ).toRight := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden]
        linarith
      have h2 : 2 * (c_th + 1) / ((1 - 8 * δ) * (cA : ℝ)) ≤ (cParRes cA δ c_th : ℝ) :=
        Nat.le_ceil _
      have h3 : (hammingNorm (eC + LC.sum + yC) : ℝ) ≤
          (cParRes cA δ c_th : ℝ) * #(C ∩ Φ).toRight :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
      exact_mod_cast h3
    -- `eC + LC.sum` is supported in `C.toLeft`.
    have hsupp_x : ∀ q, (eC + LC.sum) q ≠ 0 → q ∈ C.toLeft := by
      intro q hq
      by_contra hqC
      have heCq : eC q = 0 := by simp [eC, hqC]
      have hLCq : LC.sum q = 0 := by
        have aux : ∀ M : List (Qb κ ι → F2), (∀ F ∈ M, F q = 0) → M.sum q = 0 := by
          intro M hM
          induction M with
          | nil => simp
          | cons F M ih =>
            rw [List.sum_cons, Pi.add_apply, hM F List.mem_cons_self,
              ih fun F' hF' => hM F' (List.mem_cons_of_mem _ hF'), zero_add]
        refine aux LC fun F hF => ?_
        obtain ⟨hFL, hPY⟩ := List.mem_filter.1 hF
        obtain ⟨q₁, hq₁C, hFq₁⟩ := of_decide_eq_true hPY
        by_contra hFq
        exact hqC (mem_toLeft.2 (mem_of_flip hCcl hFL (hseq.small F hFL)
          (mem_toLeft.1 hq₁C) hFq₁ hFq))
      exact hq (by simp [heCq, hLCq])
    have hWconn : Γ.IsConnectedFinset (C ∪ qfs (eC + LC.sum + yC)) :=
      isConnectedFinset_union_qfs hdegA hdegB hcA hcAB hδ0 hδ8 hA hB hCconn hsupp_x hyCS hredC
        hsizeR
    refine ⟨yC, hyCS, fun T hT => ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨∅, ⟨fun u hu => by simp at hu, fun u hu => absurd hu (notMem_empty u)⟩, Nat.zero_le _⟩
    · set Wc : Finset (Qb κ ι ⊕ (κ × ι)) := C ∪ qfs (eC + LC.sum + yC)
      have hTsub : T.disjSum (∅ : Finset (κ × ι)) ⊆ Wc := by
        intro u hu
        rcases u with q | k
        · exact mem_union_right _
            (by rw [qfs, inl_mem_disjSum, mem_filter]
                exact ⟨mem_univ _, hT q (inl_mem_disjSum.1 hu)⟩)
        · simp at hu
      have hTne : (T.disjSum (∅ : Finset (κ × ι))).Nonempty := ⟨.inl t₀, inl_mem_disjSum.2 ht₀⟩
      refine ⟨Wc, hWconn.isClusterCover hTne hTsub, ?_⟩
      have hWc_inter : (Wc ∩ C) ∩ Φ = C ∩ Φ := by
        rw [inter_eq_right.2 subset_union_left]
      have hqfs_card : #(qfs (κ := κ × ι) (eC + LC.sum + yC)) =
          hammingNorm (eC + LC.sum + yC) := by
        simp [qfs, hammingNorm]
      have hRtoRight : #(C ∩ Φ).toRight ≤ #(C ∩ Φ) := by
        have := card_toLeft_add_card_toRight (u := C ∩ Φ); omega
      have h1 := card_union_le C (qfs (κ := κ × ι) (eC + LC.sum + yC))
      rw [hWc_inter]
      rw [hqfs_card] at h1
      calc #Wc ≤ #C + hammingNorm (eC + LC.sum + yC) := h1
        _ ≤ (1 + mFlip cA β * cB) * #(C ∩ Φ) + cParRes cA δ c_th * #(C ∩ Φ).toRight :=
            Nat.add_le_add hCfrac hRle_nat
        _ ≤ (1 + mFlip cA β * cB) * #(C ∩ Φ) + cParRes cA δ c_th * #(C ∩ Φ) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hRtoRight) _
        _ = mParRes cA cB δ β c_th * #(C ∩ Φ) := by unfold mParRes; ring
  obtain ⟨y, hyS, hw⟩ := exists_mem_of_components_par
    (R := fun Y x => WitnessedPar (hgpHX H H) (gen H) N (mParRes cA cB δ β c_th) Φ Y x)
    hseq (witnessedPar_zero Φ ∅) (fun A B x y hAB hx hy => hx.add hy hAB) hcomp X (sep_self _)
  have h1 : F2.restrict X.toLeft (errQ Φ) = errQ Φ :=
    res_eq_self fun q hq => mem_toLeft.2 ((subset_supp Φ L) (errQ_ne_zero.1 hq))
  have h3 : L.filter (PY X) = L := by
    refine List.filter_eq_self.2 fun F hFL => ?_
    obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
      by_contra h; push Not at h; exact (hseq.small F hFL).1 (funext h)
    simpa using ⟨q, mem_toLeft.2 (hLX F hFL q hq), hq⟩
  rw [h1, h3] at hw
  refine ⟨y, hyS, fun T hT => ?_⟩
  obtain ⟨P, hcov, hnP⟩ := hw T hT
  have hsub : (P ∩ X) ∩ Φ ⊆ P ∩ Φ := fun v hv =>
    mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hv).1).1, (mem_inter.1 hv).2⟩
  exact ⟨P, hcov, hnP.trans (Nat.mul_le_mul_left _ (card_le_card hsub))⟩

/-- **Local-stochastic residual bound for FGL Algorithm 3 at exact `δ < 1/16`, `0 < β < 1 - 16 δ`**
(joint form; toward Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Section 4, Theorem 30).
Under local stochastic noise `IsLocalStochastic w p` on `Q ⊕ κ` with
`p l ≤ q₀ ^ (1 + mFlip cA β * cB)` and `p l ≤ q ^ mParRes cA cB δ β c_th`:
1. the bad-cluster event `¬ NoFracPar` has probability exponentially small in `t`;
2. for any choice `(nDec, LsDec)` of maximal parallel runs of `nDec Φ > log_{1/η} |σ₀|` sweeps,
   there is a stabilizer-equivalent residual `rep Φ` whose support satisfies
   `P[NoFracPar ∧ T ⊆ supp rep] ≤ e^{|T| - 1} (2 q)^{|T|} / (1 - 2 e Δ_par q)` for every
   nonempty qubit subset `T`.

Note: because `GoodPar` uses faults in `P ∩ Φ` across both qubits and checks, `q` depends on the
combined fault rate `p` on `Q ⊕ κ` rather than on the syndrome error rate `p_D` alone. -/
theorem theorem30_parallel_residual_of_expansion [Fintype γ] {W t : ℕ}
    {colour : ι × κ → γ}
    (hc : IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H))
    (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    {c_th η : ℝ} (hc_th : 0 < c_th)
    (hη : 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
      ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
        ((cA * cB : ℕ) : ℝ) * c_th) ≤ η)
    (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht0 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ}
    (hls : IsLocalStochastic w p)
    {q₀ q : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hp₀ : ∀ l, p l ≤ q₀ ^ (1 + mFlip cA β * cB))
    (hr₀ : 2 * Real.exp 1 * parClusterDeg cA cB * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : ∀ l, p l ≤ q ^ mParRes cA cB δ β c_th)
    (hr : 2 * Real.exp 1 * parClusterDeg cA cB * q < 1)
    (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
    (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2)))
    (hdec : ∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
      FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
        (List.replicate (nDec Φ) cyc).flatten (LsDec Φ)) :
    (∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
        (2 * Real.exp 1 * parClusterDeg cA cB * q₀) ^ t /
          (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q₀)) ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (LsDec Φ).flatten.sum) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        ∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ ≤
          Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T /
            (1 - 2 * Real.exp 1 * (parClusterDeg cA cB : ℝ) * q) := by
  classical
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  have hb0 : 0 < cA * cB := Nat.mul_pos hcA hcB
  have hM₀ : 1 ≤ 1 + mFlip cA β * cB := by omega
  have hMpar : 1 ≤ mParRes cA cB δ β c_th := by unfold mParRes; omega
  have hΔG1 : 1 ≤ parClusterDeg cA cB := by
    unfold parClusterDeg
    have : 1 ≤ (cA + cB) * (cA + cB) := by nlinarith
    omega
  have hdeg := card_neighborFinset_parClusterGraph_hgp_le (H := H)
    (fun a => (hdegA a).le) (fun b => (hdegB b).le)
  have hfail : ∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
        (2 * Real.exp 1 * parClusterDeg cA cB * q₀) ^ t /
          (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q₀) := by
    have h2 := SimpleGraph.prob_exists_fracFaulty_connected_le
      (parClusterGraph (hgpHX H H) (gen H) (hgpSyndromeNbhd H)) hM₀ hdeg hΔG1 ht0
      (hls.mono hp₀) (pow_nonneg hq₀0 _) hq₀0 hq₀1 le_rfl hr₀
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
      fun _ _ _ => hls.nonneg _) h2
    simp only [mem_filter, mem_univ, true_and, NoFracPar, not_forall, not_lt] at hΦ ⊢
    obtain ⟨C, h1C, h2C, h3C⟩ := hΦ
    exact ⟨C, h1C, h2C, h3C⟩
  refine ⟨hfail, ?_⟩
  have hA := uniqAδ_of_expansion hdegA hexpA
  have hB := uniqBδ_of_uniqAδ_transpose (uniqAδ_of_expansion (H := Hᵀ) hdegB hexpB)
  have hnbhd : ∀ g, #(hgpSyndromeNbhd H g) ≤ cA * cB := fun g => by
    rw [hgpSyndromeNbhd, card_product]
    exact Nat.mul_le_mul (hdegA g.1).le (hdegB g.2).le
  have hW : ∀ Φ, NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H) (1 + mFlip cA β * cB) t Φ →
      ∃ y ∈ stab H, ∀ T : Finset (Qb κ ι),
        (∀ x ∈ T, (errQ Φ + (LsDec Φ).flatten.sum + y) x ≠ 0) →
          GoodPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H) (mParRes cA cB δ β c_th) Φ T :=
    fun Φ hΦ => witnessed_parallel_of_noFracCluster hc hnbhd hb0 hχ hdegA hdegB hcA hcAB hδ0 hβ0
      hβ hA hB hc_th hη hη0 hη1 hcyc ht hΦ (hdec Φ).1 (hdec Φ).2
  choose! y hyS hyW using hW
  set y' : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2 :=
    fun Φ => if NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H) (1 + mFlip cA β * cB) t Φ
      then y Φ else 0
  refine ⟨fun Φ => errQ Φ + (LsDec Φ).flatten.sum + y' Φ, fun Φ => ?_, fun T hT => ?_⟩
  · have : errQ Φ + (LsDec Φ).flatten.sum + y' Φ + (errQ Φ + (LsDec Φ).flatten.sum) = y' Φ := by
      rw [add_comm (errQ Φ + (LsDec Φ).flatten.sum) (y' Φ), add_assoc, F2.vec_add_self, add_zero]
    rw [this]
    by_cases hΦ : NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H) (1 + mFlip cA β * cB) t Φ
    · simpa [y', hΦ] using hyS Φ hΦ
    · simp [y', hΦ]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => hls.nonneg _)
    (prob_goodPar_le hdeg hΔG1 hMpar hls hq0 hq1 hpq hr T hT)
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨hΦ, hT'⟩ := hΦ
  exact hyW Φ hΦ T fun x hx => by simpa [y', hΦ] using hT' x hx

/-- **Conditional local-stochastic residual bound for FGL Algorithm 3 at exact `δ < 1/16`,
`0 < β < 1 - 16 δ`** (toward Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Section 4,
Theorem 30): whenever the bad-cluster failure bound is at most `1 / 2`, the event `NoFracPar`
has positive probability and `P[T ⊆ supp rep | NoFracPar]` is bounded by
`2 e^{|T| - 1} (2 q)^{|T|} / (1 - 2 e Δ_par q)` for every nonempty qubit subset `T`. -/
theorem theorem30_parallel_residual_of_expansion_cond [Fintype γ] {W t : ℕ}
    {colour : ι × κ → γ}
    (hc : IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H))
    (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    {c_th η : ℝ} (hc_th : 0 < c_th)
    (hη : 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
      ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
        ((cA * cB : ℕ) : ℝ) * c_th) ≤ η)
    (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht0 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ}
    (hls : IsLocalStochastic w p)
    {q₀ q : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hp₀ : ∀ l, p l ≤ q₀ ^ (1 + mFlip cA β * cB))
    (hr₀ : 2 * Real.exp 1 * parClusterDeg cA cB * q₀ < 1)
    (hhalf : (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
        (2 * Real.exp 1 * parClusterDeg cA cB * q₀) ^ t /
          (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q₀) ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : ∀ l, p l ≤ q ^ mParRes cA cB δ β c_th)
    (hr : 2 * Real.exp 1 * parClusterDeg cA cB * q < 1)
    (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
    (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2)))
    (hdec : ∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
      FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
        (List.replicate (nDec Φ) cyc).flatten (LsDec Φ)) :
    0 < ∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (LsDec Φ).flatten.sum) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ) /
          (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (1 + mFlip cA β * cB) t Φ, w Φ) ≤
          2 * (Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T /
            (1 - 2 * Real.exp 1 * (parClusterDeg cA cB : ℝ) * q)) := by
  classical
  obtain ⟨hfail, rep, hrepS, hjoint⟩ := theorem30_parallel_residual_of_expansion hc hχ hdegA hdegB
    hcA hcAB hδ0 hβ0 hβ hexpA hexpB hc_th hη hη0 hη1 hcyc ht ht0 hls hq₀0 hq₀1 hp₀ hr₀ hq0 hq1
    hpq hr nDec LsDec hdec
  have hfail' : ∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
      (1 + mFlip cA β * cB) t Φ, w Φ ≤ 1 / 2 := hfail.trans hhalf
  have hsum : (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ) +
      (∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hls.sum_eq_one]
  refine ⟨by linarith, rep, hrepS, fun T hT => ?_⟩
  exact (cond_prob_le_two_mul hls hfail' (hjoint T hT)).2

private lemma exists_parColoring_params_hgp
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ) :
    ∃ (colour : ι × κ → Fin ((cA * cB) ^ 2 + 1)) (c_th η : ℝ),
      0 < c_th ∧ 0 < η ∧ η < 1 ∧
      1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
        ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) *
          (Fintype.card (Fin ((cA * cB) ^ 2 + 1)) : ℝ) *
          ((cA * cB : ℕ) : ℝ) * c_th) ≤ η ∧
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      ∃ (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
        (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2))),
        ∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
          FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
            (List.replicate (nDec Φ) (List.finRange ((cA * cB) ^ 2 + 1))).flatten (LsDec Φ) := by
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  obtain ⟨colour, hcol, -, -⟩ :=
    exists_isParColoring_hgp (fun a => (hdegA a).le) (fun b => (hdegB b).le)
  set c_th : ℝ := 2 + 2 * (1 - 8 * δ) / (1 - 16 * δ - β)
  have h16 : 0 < 1 - 16 * δ - β := by linarith
  have h8 : 0 < 1 - 8 * δ := by linarith
  have hc_th_pos : 0 < c_th := by positivity
  let χ : ℕ := (cA * cB) ^ 2 + 1
  let b : ℕ := cA * cB
  have hb0 : 0 < b := Nat.mul_pos hcA hcB
  have hχ0 : 0 < Fintype.card (Fin χ) := by simp [χ]
  set num : ℝ := β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ))
  set den : ℝ := (1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) *
    (Fintype.card (Fin χ) : ℝ) * (b : ℝ) * c_th
  have hnum_eq : num = β * (1 - 16 * δ - β) := by
    simp only [num, c_th]; field_simp [h16.ne']; ring
  have hnum_pos : 0 < num := by rw [hnum_eq]; exact mul_pos hβ0 h16
  have hden_pos : 0 < den := by
    have h1β : 0 < 1 - β := by linarith
    have hcAB_pos : (0 : ℝ) < (cA + cB : ℕ) := by exact_mod_cast Nat.add_pos_left hcA cB
    have hχ' : (0 : ℝ) < Fintype.card (Fin χ) := by exact_mod_cast hχ0
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
    positivity
  have hnum_lt_den : num < den := by
    rw [hnum_eq]
    have h3 : (2 : ℝ) ≤ ((cA + cB : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ cA + cB by omega)
    have h4 : (2 : ℝ) ≤ (Fintype.card (Fin χ) : ℝ) := by
      simp only [Fintype.card_fin, χ]
      have : 1 ≤ (cA * cB) ^ 2 := Nat.one_le_pow 2 (cA * cB) hb0
      exact_mod_cast (show 2 ≤ (cA * cB) ^ 2 + 1 by omega)
    have h5 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
    have h7 : β * (1 - 16 * δ - β) < (1 - 8 * δ) * 1 := by nlinarith
    have h8' : (1 - β) * c_th > 1 := by
      have hcth_ge : 2 + 2 / (1 - β) ≤ c_th := by
        simp only [c_th]
        have hfrac : 1 / (1 - β) ≤ (1 - 8 * δ) / (1 - 16 * δ - β) := by
          rw [div_le_div_iff₀ (by linarith) h16]; nlinarith
        have h2a : 2 * (1 / (1 - β)) = 2 / (1 - β) := by ring
        have h2b : 2 * ((1 - 8 * δ) / (1 - 16 * δ - β)) =
            2 * (1 - 8 * δ) / (1 - 16 * δ - β) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcth_ge (show (0 : ℝ) ≤ 1 - β by linarith)
      have hsimp : (1 - β) * (2 + 2 / (1 - β)) = 2 * (1 - β) + 2 := by
        field_simp [(show (1 : ℝ) - β ≠ 0 by linarith)]
      linarith
    have hprod : (4 : ℝ) ≤ ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) * (b : ℝ) := by
      calc (4 : ℝ) = 2 * 2 * 1 := by norm_num
        _ ≤ ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) * (b : ℝ) := by gcongr
    have hbig : (1 : ℝ) < (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) *
        (b : ℝ) * c_th := by
      have heq : (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) * (b : ℝ) * c_th =
          ((1 - β) * c_th) * (((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) * (b : ℝ)) := by
        ring
      rw [heq]; nlinarith
    calc β * (1 - 16 * δ - β)
        < (1 - 8 * δ) * 1 := h7
      _ < (1 - 8 * δ) * ((1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card (Fin χ) : ℝ) *
            (b : ℝ) * c_th) := mul_lt_mul_of_pos_left hbig h8
      _ = den := by ring
  set η : ℝ := 1 - num / den
  have hη0 : 0 < η := by
    simp only [η]; have : num / den < 1 := (div_lt_one hden_pos).2 hnum_lt_den; linarith
  have hη1 : η < 1 := by
    simp only [η]; have : 0 < num / den := div_pos hnum_pos hden_pos; linarith
  have hex_dec : ∃ (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
      (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2))),
      ∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
        FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
          (List.replicate (nDec Φ) (List.finRange χ)).flatten (LsDec Φ) := by
    let nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ := fun Φ =>
      Nat.floor (Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ))) + 1
    have hrun_ex : ∀ Φ, ∃ Ls, FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
        (List.replicate (nDec Φ) (List.finRange χ)).flatten Ls := fun Φ =>
      exists_fglMaxRun (cA := cA) (β := β) hcol _ _
    choose LsDec hLsDec using hrun_ex
    refine ⟨nDec, LsDec, fun Φ => ⟨?_, hLsDec Φ⟩⟩
    exact_mod_cast Nat.lt_floor_add_one
      (Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)))
  exact ⟨colour, c_th, η, hc_th_pos, hη0, hη1, le_rfl, hcol, hex_dec⟩

/-- **Unconditional conditional local-stochastic residual bound for FGL Algorithm 3** at exact
`δ < 1/16`, `0 < β < 1 - 16 δ`: packages the explicit `χ = (cA * cB)² + 1` colouring, threshold
`c_th > 0`, contraction factor `0 < η < 1`, existence of valid `O(log |σ₀|)`-sweep maximal
parallel decoders `(nDec, LsDec)`, and conditional local-stochastic residual bound for arbitrary
subsets `T` under local stochastic noise on `Q ⊕ κ`. -/
theorem exists_parallel_residual_of_expansion_cond {W : ℕ}
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T)) :
    ∃ (colour : ι × κ → Fin ((cA * cB) ^ 2 + 1)) (c_th η : ℝ),
      0 < c_th ∧ 0 < η ∧ η < 1 ∧
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      (∃ (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
          (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2))),
        ∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
          FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
            (List.replicate (nDec Φ) (List.finRange ((cA * cB) ^ 2 + 1))).flatten (LsDec Φ)) ∧
      ∀ {t : ℕ} {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ}
          {q₀ q : ℝ}
          (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
          (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2))),
        cB * (1 + mFlip cA β * cB) * t ≤ cA * W → 1 ≤ t →
        IsLocalStochastic w p →
        0 ≤ q₀ → q₀ ≤ 1 → (∀ l, p l ≤ q₀ ^ (1 + mFlip cA β * cB)) →
        2 * Real.exp 1 * parClusterDeg cA cB * q₀ < 1 →
        (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
          (2 * Real.exp 1 * parClusterDeg cA cB * q₀) ^ t /
            (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q₀) ≤ 1 / 2 →
        0 ≤ q → q ≤ 1 → (∀ l, p l ≤ q ^ mParRes cA cB δ β c_th) →
        2 * Real.exp 1 * parClusterDeg cA cB * q < 1 →
        (∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
          FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
            (List.replicate (nDec Φ) (List.finRange ((cA * cB) ^ 2 + 1))).flatten (LsDec Φ)) →
        0 < ∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (1 + mFlip cA β * cB) t Φ, w Φ ∧
        ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
          (∀ Φ, rep Φ + (errQ Φ + (LsDec Φ).flatten.sum) ∈ stab H) ∧
          ∀ T : Finset (Qb κ ι), T.Nonempty →
            (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
                (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ) /
              (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
                (1 + mFlip cA β * cB) t Φ, w Φ) ≤
              2 * (Real.exp ((#T : ℝ) - 1) * (2 * q) ^ #T /
                (1 - 2 * Real.exp 1 * (parClusterDeg cA cB : ℝ) * q)) := by
  obtain ⟨colour, c_th, η, hc_th_pos, hη0, hη1, hηle, hcol, hex_dec⟩ :=
    exists_parColoring_params_hgp hdegA hdegB hcA hcAB hδ0 hβ0 hβ
  have hχ0 : 0 < Fintype.card (Fin ((cA * cB) ^ 2 + 1)) := by simp
  refine ⟨colour, c_th, η, hc_th_pos, hη0, hη1, hcol, hex_dec,
    fun nDec LsDec ht ht0 hls hq₀0 hq₀1 hp₀ hr₀ hhalf hq0 hq1 hpq hr hdec => ?_⟩
  exact theorem30_parallel_residual_of_expansion_cond hcol hχ0 hdegA hdegB hcA hcAB hδ0 hβ0 hβ
    hexpA hexpB hc_th_pos hηle hη0 hη1 (fun a => List.mem_finRange a) ht ht0 hls hq₀0 hq₀1 hp₀
    hr₀ hhalf hq0 hq1 hpq hr nDec LsDec hdec

/-! ### Syndrome-rate-controlled residual witnesses (Theorem 30 with rate controlled by `p_D`) -/

/-- **Syndrome-weighted subset witnesses for the whole residual of FGL Algorithm 3** at exact
`δ < 1/16`, `0 < β < 1 - 16 δ`: under `NoFracPar`, every maximal parallel run of
`n > log_{1/η} |σ₀|` sweeps admits a stabilizer `y ∈ stab H` such that every subset
`T ⊆ supp (errQ Φ + Ls.flatten.sum + y)` satisfies `GoodParSynd` with overall fault ratio
`1 / mParRes cA cB δ β c_th` and syndrome-only ratio `1 / cParRes cA δ c_th`. -/
theorem witnessed_parallel_synd_of_noFracCluster [Fintype γ] {W b t : ℕ}
    {colour : ι × κ → γ} {N : ι × κ → Finset (κ × ι)}
    (hc : IsParColoring (hgpHX H H) (gen H) colour N)
    (hb : ∀ g, #(N g) ≤ b) (hb0 : 0 < b) (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    {c_th η : ℝ} (hc_th : 0 < c_th)
    (hη : 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
      ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
        (b : ℝ) * c_th) ≤ η)
    (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W)
    {Φ : Finset (Qb κ ι ⊕ (κ × ι))}
    (hno : NoFracPar (hgpHX H H) (gen H) N (1 + mFlip cA β * cB) t Φ)
    {n : ℕ} (hn : Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < n)
    {Ls : List (List (Qb κ ι → F2))}
    (hrun : FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
      (List.replicate n cyc).flatten Ls) :
    ∃ y ∈ stab H, ∀ T : Finset (Qb κ ι),
      (∀ q ∈ T, (errQ Φ + Ls.flatten.sum + y) q ≠ 0) →
        GoodParSynd (hgpHX H H) (gen H) N (mParRes cA cB δ β c_th) (cParRes cA δ c_th) Φ T := by
  classical
  set Γ := parClusterGraph (hgpHX H H) (gen H) N
  set L := Ls.flatten
  set X := supp Φ L
  have hseq : FGLRun H cA β (hgpHX H H *ᵥ errQ Φ + errC Φ) L := hrun.fglRun
  have hLX : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ X := fun F hF q hq =>
    inl_mem_supp.2 (Or.inr ⟨F, hF, hq⟩)
  have hδ8 : δ < 1 / 8 := by linarith
  have hcomp : ∀ v ∈ X, ∃ y ∈ stab H,
      WitnessedParSynd (hgpHX H H) (gen H) N (mParRes cA cB δ β c_th) (cParRes cA δ c_th)
        Φ (componentOf Γ X v)
        (F2.restrict (componentOf Γ X v).toLeft (errQ Φ) +
          (L.filter (PY (componentOf Γ X v))).sum + y) := by
    intro v hv
    set C := componentOf Γ X v
    have hCsep : Sep Γ X C := sep_componentOf X v
    have hCcl : Sep (clusterGraph (hgpHX H H) (gen H)) X C := hCsep.of_parClusterGraph
    have hCconn : Γ.IsConnectedFinset C := isConnectedFinset_componentOf hv
    have hCfrac : #C ≤ (1 + mFlip cA β * cB) * #(C ∩ Φ) :=
      FGL.card_le_of_sep (fun a => (hdegA a).le.trans hcAB) (fun b => (hdegB b).le)
        hcA (lt_of_lt_of_le hcA hcAB) hβ0 hCcl hseq
    have hClt : #C < t := by
      by_contra hge
      exact absurd (hno C (by omega) hCconn) (not_lt.2 hCfrac)
    have hCL : FGLMaxRun H cA β colour
        (F2.restrict (nbhd (hgpHX H H) C) (hgpHX H H *ᵥ errQ Φ + errC Φ))
        (List.replicate n cyc).flatten (Ls.map fun R => R.filter (PY C)) :=
      hrun.restrict_parClusterGraph hc hcA hβ0 hCsep hLX (hP hCcl hseq.small) (hnP hCcl)
    have h0C : F2.restrict (nbhd (hgpHX H H) C) (hgpHX H H *ᵥ errQ Φ + errC Φ) =
        hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ) := by
      conv_lhs => rw [← res_add_res_compl C.toLeft (errQ Φ)]
      rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hCcl), add_zero,
        res_nbhd_errC hCcl]
    rw [h0C] at hCL
    have hsmallC := component_small_of_lt hdegA hdegB hcA hcAB ht (Φ := Φ) hClt
    have hle_sig : hammingNorm (hgpHX H H *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight
      (errC Φ)) ≤
        hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ) := by
      rw [← h0C]; exact hammingNorm_res_le _ _
    have hnC := logb_inv_le_of_le hη0 hη1 hle_sig hn
    have hE := (hCL.round_of_expansion hc hb hb0 hχ hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB
      hc_th hη hη0 hη1 hcyc hsmallC hnC).1
    rw [flatten_map_filter, hammingNorm_res_errC] at hE
    set eC := F2.restrict C.toLeft (errQ Φ)
    set DC := F2.restrict C.toRight (errC Φ)
    set LC := L.filter (PY C)
    obtain ⟨yC, hyCS, hredC, hleC⟩ := exists_red (stab H) (eC + LC.sum)
    have hsumLC : (LC.map hammingNorm).sum ≤ mFlip cA β * hammingNorm (hgpHX H H *ᵥ eC + DC) := by
      have h := hCL.fglRun.sum_le_mFlip hcA hβ0
      rwa [flatten_map_filter] at h
    have hnormLC : hammingNorm LC.sum ≤ (LC.map hammingNorm).sum := hammingNorm_list_sum_le LC
    have hsizeR : cB * hammingNorm (eC + LC.sum + yC) < cA * W := by
      have hex := hammingNorm_add_le eC LC.sum
      have h1 : hammingNorm (eC + LC.sum + yC) ≤
          hammingNorm eC + mFlip cA β * hammingNorm (hgpHX H H *ᵥ eC + DC) := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left cB h1) hsmallC
    have hrob := lemma15 hdegA hdegB hcA hcAB hδ0 hδ8 hA hB hredC hsizeR
    have hσR : hgpHX H H *ᵥ (eC + LC.sum + yC) =
        (hgpHX H H *ᵥ eC + DC + hgpHX H H *ᵥ LC.sum) + DC := by
      rw [mulVec_add (hgpHX H H) (eC + LC.sum) yC, hgpHX_mulVec_of_mem_stab hyCS, add_zero,
        mulVec_add, add_right_comm _ DC, add_assoc _ DC DC, F2.vec_add_self, add_zero]
    have hDCnorm : hammingNorm DC = #(C ∩ Φ).toRight := hammingNorm_res_errC C
    have hRle_real : (1 - 8 * δ) * cA / 2 * (hammingNorm (eC + LC.sum + yC) : ℝ) ≤
        (c_th + 1) * #(C ∩ Φ).toRight := by
      have htri : (hammingNorm (hgpHX H H *ᵥ (eC + LC.sum + yC)) : ℝ) ≤
          (hammingNorm (hgpHX H H *ᵥ eC + DC + hgpHX H H *ᵥ LC.sum) : ℝ) + hammingNorm DC := by
        rw [hσR]; exact_mod_cast hammingNorm_add_le _ _
      rw [hDCnorm] at htri
      linarith
    have hRle_nat : hammingNorm (eC + LC.sum + yC) ≤ cParRes cA δ c_th * #(C ∩ Φ).toRight := by
      have hden : (0 : ℝ) < (1 - 8 * δ) * (cA : ℝ) :=
        mul_pos (by linarith) (by exact_mod_cast hcA)
      have h1 : (hammingNorm (eC + LC.sum + yC) : ℝ) ≤
          2 * (c_th + 1) / ((1 - 8 * δ) * (cA : ℝ)) * #(C ∩ Φ).toRight := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hden]
        linarith
      have h2 : 2 * (c_th + 1) / ((1 - 8 * δ) * (cA : ℝ)) ≤ (cParRes cA δ c_th : ℝ) :=
        Nat.le_ceil _
      have h3 : (hammingNorm (eC + LC.sum + yC) : ℝ) ≤
          (cParRes cA δ c_th : ℝ) * #(C ∩ Φ).toRight :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
      exact_mod_cast h3
    have hsupp_x : ∀ q, (eC + LC.sum) q ≠ 0 → q ∈ C.toLeft := by
      intro q hq
      by_contra hqC
      have heCq : eC q = 0 := by simp [eC, hqC]
      have hLCq : LC.sum q = 0 := by
        have aux : ∀ M : List (Qb κ ι → F2), (∀ F ∈ M, F q = 0) → M.sum q = 0 := by
          intro M hM
          induction M with
          | nil => simp
          | cons F M ih =>
            rw [List.sum_cons, Pi.add_apply, hM F List.mem_cons_self,
              ih fun F' hF' => hM F' (List.mem_cons_of_mem _ hF'), zero_add]
        refine aux LC fun F hF => ?_
        obtain ⟨hFL, hPY⟩ := List.mem_filter.1 hF
        obtain ⟨q₁, hq₁C, hFq₁⟩ := of_decide_eq_true hPY
        by_contra hFq
        exact hqC (mem_toLeft.2 (mem_of_flip hCcl hFL (hseq.small F hFL)
          (mem_toLeft.1 hq₁C) hFq₁ hFq))
      exact hq (by simp [heCq, hLCq])
    have hWconn : Γ.IsConnectedFinset (C ∪ qfs (eC + LC.sum + yC)) :=
      isConnectedFinset_union_qfs hdegA hdegB hcA hcAB hδ0 hδ8 hA hB hCconn hsupp_x hyCS hredC
        hsizeR
    refine ⟨yC, hyCS, fun T hT => ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · exact ⟨∅, ⟨fun u hu => by simp at hu, fun u hu => absurd hu (notMem_empty u)⟩,
        Nat.zero_le _, Nat.zero_le _⟩
    · set Wc : Finset (Qb κ ι ⊕ (κ × ι)) := C ∪ qfs (eC + LC.sum + yC)
      have hTsub : T.disjSum (∅ : Finset (κ × ι)) ⊆ Wc := by
        intro u hu
        rcases u with q | k
        · exact mem_union_right _
            (by rw [qfs, inl_mem_disjSum, mem_filter]
                exact ⟨mem_univ _, hT q (inl_mem_disjSum.1 hu)⟩)
        · simp at hu
      have hTne : (T.disjSum (∅ : Finset (κ × ι))).Nonempty := ⟨.inl t₀, inl_mem_disjSum.2 ht₀⟩
      have hWc_inter : (Wc ∩ C) ∩ Φ = C ∩ Φ := by
        rw [inter_eq_right.2 subset_union_left]
      have hqfs_card : #(qfs (κ := κ × ι) (eC + LC.sum + yC)) =
          hammingNorm (eC + LC.sum + yC) := by
        simp [qfs, hammingNorm]
      have hRtoRight : #(C ∩ Φ).toRight ≤ #(C ∩ Φ) := by
        have := card_toLeft_add_card_toRight (u := C ∩ Φ); omega
      refine ⟨Wc, hWconn.isClusterCover hTne hTsub, ?_, ?_⟩
      · have h1 := card_union_le C (qfs (κ := κ × ι) (eC + LC.sum + yC))
        rw [hWc_inter]
        rw [hqfs_card] at h1
        calc #Wc ≤ #C + hammingNorm (eC + LC.sum + yC) := h1
          _ ≤ (1 + mFlip cA β * cB) * #(C ∩ Φ) + cParRes cA δ c_th * #(C ∩ Φ).toRight :=
              Nat.add_le_add hCfrac hRle_nat
          _ ≤ (1 + mFlip cA β * cB) * #(C ∩ Φ) + cParRes cA δ c_th * #(C ∩ Φ) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hRtoRight) _
          _ = mParRes cA cB δ β c_th * #(C ∩ Φ) := by unfold mParRes; ring
      · rw [hWc_inter]
        have hTcard : #T ≤ hammingNorm (eC + LC.sum + yC) :=
          card_le_card fun q hq => mem_filter.2 ⟨mem_univ _, hT q hq⟩
        exact hTcard.trans hRle_nat
  obtain ⟨y, hyS, hw⟩ := exists_mem_of_components_par
    (R := fun Y x => WitnessedParSynd (hgpHX H H) (gen H) N
      (mParRes cA cB δ β c_th) (cParRes cA δ c_th) Φ Y x)
    hseq (witnessedParSynd_zero Φ ∅) (fun A B x y hAB hx hy => hx.add hy hAB) hcomp X (sep_self _)
  have h1 : F2.restrict X.toLeft (errQ Φ) = errQ Φ :=
    res_eq_self fun q hq => mem_toLeft.2 ((subset_supp Φ L) (errQ_ne_zero.1 hq))
  have h3 : L.filter (PY X) = L := by
    refine List.filter_eq_self.2 fun F hFL => ?_
    obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
      by_contra h; push Not at h; exact (hseq.small F hFL).1 (funext h)
    simpa using ⟨q, mem_toLeft.2 (hLX F hFL q hq), hq⟩
  rw [h1, h3] at hw
  refine ⟨y, hyS, fun T hT => ?_⟩
  obtain ⟨P, hcov, hnP, hsP⟩ := hw T hT
  have hsub : (P ∩ X) ∩ Φ ⊆ P ∩ Φ := fun v hv =>
    mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 hv).1).1, (mem_inter.1 hv).2⟩
  have hsubR : ((P ∩ X) ∩ Φ).toRight ⊆ (P ∩ Φ).toRight := fun k hk =>
    mem_toRight.2 (hsub (mem_toRight.1 hk))
  exact ⟨P, hcov, hnP.trans (Nat.mul_le_mul_left _ (card_le_card hsub)),
    hsP.trans (Nat.mul_le_mul_left _ (card_le_card hsubR))⟩

/-- **Syndrome-rate-controlled local-stochastic residual bound for FGL Algorithm 3** at exact
`δ < 1/16`, `0 < β < 1 - 16 δ` (joint form; Fawzi–Grospellier–Leverrier, arXiv:1808.03821,
Section 4, Theorem 30). Under local stochastic noise `IsLocalStochastic w p` on `Q ⊕ κ` with
sub-threshold qubit error rates `p (.inl q) ≤ q₀ ^ mParRes cA cB δ β c_th` and syndrome-error
rates `p (.inr k) ≤ q₀ ^ mParRes cA cB δ β c_th * qD ^ cParRes cA δ c_th` (so `q₀` satisfies
`2 e Δ_par q₀ < 1`, while `qD` is controlled solely by the syndrome-error rate `p_D`):
1. `P[¬ NoFracPar]` is exponentially small in `t`;
2. for every nonempty qubit subset `T`,
   `P[NoFracPar ∧ T ⊆ supp rep] ≤ e^{|T| - 1} (2 q₀ qD)^{|T|} / (1 - 2 e Δ_par q₀)`. -/
theorem theorem30_parallel_residual_synd_of_expansion [Fintype γ] {W t : ℕ}
    {colour : ι × κ → γ}
    (hc : IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H))
    (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    {c_th η : ℝ} (hc_th : 0 < c_th)
    (hη : 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
      ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
        ((cA * cB : ℕ) : ℝ) * c_th) ≤ η)
    (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht0 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ}
    (hls : IsLocalStochastic w p)
    {q₀ qD : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hqD0 : 0 ≤ qD) (hqD1 : qD ≤ 1)
    (hpQ : ∀ q : Qb κ ι, p (.inl q) ≤ q₀ ^ mParRes cA cB δ β c_th)
    (hpD : ∀ k : κ × ι, p (.inr k) ≤ q₀ ^ mParRes cA cB δ β c_th * qD ^ cParRes cA δ c_th)
    (hr₀ : 2 * Real.exp 1 * parClusterDeg cA cB * q₀ < 1)
    (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
    (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2)))
    (hdec : ∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
      FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
        (List.replicate (nDec Φ) cyc).flatten (LsDec Φ)) :
    (∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
        (2 * Real.exp 1 * parClusterDeg cA cB * q₀) ^ t /
          (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q₀)) ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (LsDec Φ).flatten.sum) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        ∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ ≤
          Real.exp ((#T : ℝ) - 1) * (2 * q₀ * qD) ^ #T /
            (1 - 2 * Real.exp 1 * (parClusterDeg cA cB : ℝ) * q₀) := by
  classical
  have hcB : 0 < cB := lt_of_lt_of_le hcA hcAB
  have hb0 : 0 < cA * cB := Nat.mul_pos hcA hcB
  have hM₀ : 1 ≤ 1 + mFlip cA β * cB := by omega
  have hMle : 1 + mFlip cA β * cB ≤ mParRes cA cB δ β c_th := by unfold mParRes; omega
  have hΔG1 : 1 ≤ parClusterDeg cA cB := by
    unfold parClusterDeg
    have : 1 ≤ (cA + cB) * (cA + cB) := by nlinarith
    omega
  have hdeg := card_neighborFinset_parClusterGraph_hgp_le (H := H)
    (fun a => (hdegA a).le) (fun b => (hdegB b).le)
  have hp₀ : ∀ l, p l ≤ q₀ ^ (1 + mFlip cA β * cB) := by
    rintro (q | k)
    · exact (hpQ q).trans (pow_le_pow_of_le_one hq₀0 hq₀1 hMle)
    · calc p (.inr k) ≤ q₀ ^ mParRes cA cB δ β c_th * qD ^ cParRes cA δ c_th := hpD k
        _ ≤ q₀ ^ mParRes cA cB δ β c_th * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hqD0 hqD1) (pow_nonneg hq₀0 _)
        _ = q₀ ^ mParRes cA cB δ β c_th := mul_one _
        _ ≤ q₀ ^ (1 + mFlip cA β * cB) := pow_le_pow_of_le_one hq₀0 hq₀1 hMle
  have hfail : ∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
        (2 * Real.exp 1 * parClusterDeg cA cB * q₀) ^ t /
          (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q₀) := by
    have h2 := SimpleGraph.prob_exists_fracFaulty_connected_le
      (parClusterGraph (hgpHX H H) (gen H) (hgpSyndromeNbhd H)) hM₀ hdeg hΔG1 ht0
      (hls.mono hp₀) (pow_nonneg hq₀0 _) hq₀0 hq₀1 le_rfl hr₀
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
      fun _ _ _ => hls.nonneg _) h2
    simp only [mem_filter, mem_univ, true_and, NoFracPar, not_forall, not_lt] at hΦ ⊢
    obtain ⟨C, h1C, h2C, h3C⟩ := hΦ
    exact ⟨C, h1C, h2C, h3C⟩
  refine ⟨hfail, ?_⟩
  have hA := uniqAδ_of_expansion hdegA hexpA
  have hB := uniqBδ_of_uniqAδ_transpose (uniqAδ_of_expansion (H := Hᵀ) hdegB hexpB)
  have hnbhd : ∀ g, #(hgpSyndromeNbhd H g) ≤ cA * cB := fun g => by
    rw [hgpSyndromeNbhd, card_product]
    exact Nat.mul_le_mul (hdegA g.1).le (hdegB g.2).le
  have hW : ∀ Φ, NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H) (1 + mFlip cA β * cB) t Φ →
      ∃ y ∈ stab H, ∀ T : Finset (Qb κ ι),
        (∀ x ∈ T, (errQ Φ + (LsDec Φ).flatten.sum + y) x ≠ 0) →
          GoodParSynd (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (mParRes cA cB δ β c_th) (cParRes cA δ c_th) Φ T :=
    fun Φ hΦ => witnessed_parallel_synd_of_noFracCluster hc hnbhd hb0 hχ hdegA hdegB hcA hcAB hδ0
      hβ0 hβ hA hB hc_th hη hη0 hη1 hcyc ht hΦ (hdec Φ).1 (hdec Φ).2
  choose! y hyS hyW using hW
  set y' : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2 :=
    fun Φ => if NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H) (1 + mFlip cA β * cB) t Φ
      then y Φ else 0
  refine ⟨fun Φ => errQ Φ + (LsDec Φ).flatten.sum + y' Φ, fun Φ => ?_, fun T hT => ?_⟩
  · have : errQ Φ + (LsDec Φ).flatten.sum + y' Φ + (errQ Φ + (LsDec Φ).flatten.sum) = y' Φ := by
      rw [add_comm (errQ Φ + (LsDec Φ).flatten.sum) (y' Φ), add_assoc, F2.vec_add_self, add_zero]
    rw [this]
    by_cases hΦ : NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H) (1 + mFlip cA β * cB) t Φ
    · simpa [y', hΦ] using hyS Φ hΦ
    · simp [y', hΦ]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => hls.nonneg _)
    (prob_goodParSynd_le hdeg hΔG1 hls hq₀0 hq₀1 hqD0 hqD1 hpQ hpD hr₀ T hT)
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨hΦ, hT'⟩ := hΦ
  exact hyW Φ hΦ T fun x hx => by simpa [y', hΦ] using hT' x hx

/-- **Conditional syndrome-rate-controlled local-stochastic residual bound for FGL Algorithm 3**
at exact `δ < 1/16`, `0 < β < 1 - 16 δ` (Fawzi–Grospellier–Leverrier, arXiv:1808.03821,
Section 4, Theorem 30). -/
theorem theorem30_parallel_residual_synd_of_expansion_cond [Fintype γ] {W t : ℕ}
    {colour : ι × κ → γ}
    (hc : IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H))
    (hχ : 0 < Fintype.card γ)
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    {c_th η : ℝ} (hc_th : 0 < c_th)
    (hη : 1 - β * ((1 - 16 * δ - β) * (c_th - 1) - 2 * (1 - 8 * δ)) /
      ((1 - 8 * δ) * (1 - β) * ((cA + cB : ℕ) : ℝ) * (Fintype.card γ : ℝ) *
        ((cA * cB : ℕ) : ℝ) * c_th) ≤ η)
    (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht0 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ}
    (hls : IsLocalStochastic w p)
    {q₀ qD : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hqD0 : 0 ≤ qD) (hqD1 : qD ≤ 1)
    (hpQ : ∀ q : Qb κ ι, p (.inl q) ≤ q₀ ^ mParRes cA cB δ β c_th)
    (hpD : ∀ k : κ × ι, p (.inr k) ≤ q₀ ^ mParRes cA cB δ β c_th * qD ^ cParRes cA δ c_th)
    (hr₀ : 2 * Real.exp 1 * parClusterDeg cA cB * q₀ < 1)
    (hhalf : (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
        (2 * Real.exp 1 * parClusterDeg cA cB * q₀) ^ t /
          (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q₀) ≤ 1 / 2)
    (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
    (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2)))
    (hdec : ∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
      FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
        (List.replicate (nDec Φ) cyc).flatten (LsDec Φ)) :
    0 < ∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (LsDec Φ).flatten.sum) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ) /
          (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (1 + mFlip cA β * cB) t Φ, w Φ) ≤
          2 * (Real.exp ((#T : ℝ) - 1) * (2 * q₀ * qD) ^ #T /
            (1 - 2 * Real.exp 1 * (parClusterDeg cA cB : ℝ) * q₀)) := by
  classical
  obtain ⟨hfail, rep, hrepS, hjoint⟩ := theorem30_parallel_residual_synd_of_expansion hc hχ hdegA
    hdegB hcA hcAB hδ0 hβ0 hβ hexpA hexpB hc_th hη hη0 hη1 hcyc ht ht0 hls hq₀0 hq₀1 hqD0 hqD1
    hpQ hpD hr₀ nDec LsDec hdec
  have hfail' : ∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
      (1 + mFlip cA β * cB) t Φ, w Φ ≤ 1 / 2 := hfail.trans hhalf
  have hsum : (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ) +
      (∑ Φ with ¬ NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
        (1 + mFlip cA β * cB) t Φ, w Φ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, hls.sum_eq_one]
  refine ⟨by linarith, rep, hrepS, fun T hT => ?_⟩
  exact (cond_prob_le_two_mul hls hfail' (hjoint T hT)).2

/-- **Unconditional syndrome-rate-controlled conditional local-stochastic residual bound for FGL
Algorithm 3** at exact `δ < 1/16`, `0 < β < 1 - 16 δ` (Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Section 4, Theorem 30): packages the explicit `χ = (cA * cB)² + 1` colouring,
threshold `c_th > 0`, contraction factor `0 < η < 1`, existence of valid `O(log |σ₀|)`-sweep
maximal parallel decoders `(nDec, LsDec)`, and conditional residual bound with rate
`O(q₀ * qD)` per qubit controlled by the syndrome-error rate `p_D` alone (holding for any fixed
sub-threshold qubit error rate `q₀`). -/
theorem exists_parallel_residual_synd_of_expansion_cond {W : ℕ}
    (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b, #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T)) :
    ∃ (colour : ι × κ → Fin ((cA * cB) ^ 2 + 1)) (c_th η : ℝ),
      0 < c_th ∧ 0 < η ∧ η < 1 ∧
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      (∃ (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
          (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2))),
        ∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
          FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
            (List.replicate (nDec Φ) (List.finRange ((cA * cB) ^ 2 + 1))).flatten (LsDec Φ)) ∧
      ∀ {t : ℕ} {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ}
          {q₀ qD : ℝ}
          (nDec : Finset (Qb κ ι ⊕ (κ × ι)) → ℕ)
          (LsDec : Finset (Qb κ ι ⊕ (κ × ι)) → List (List (Qb κ ι → F2))),
        cB * (1 + mFlip cA β * cB) * t ≤ cA * W → 1 ≤ t →
        IsLocalStochastic w p →
        0 ≤ q₀ → q₀ ≤ 1 → 0 ≤ qD → qD ≤ 1 →
        (∀ q : Qb κ ι, p (.inl q) ≤ q₀ ^ mParRes cA cB δ β c_th) →
        (∀ k : κ × ι, p (.inr k) ≤ q₀ ^ mParRes cA cB δ β c_th * qD ^ cParRes cA δ c_th) →
        2 * Real.exp 1 * parClusterDeg cA cB * q₀ < 1 →
        (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg cA cB) *
          (2 * Real.exp 1 * parClusterDeg cA cB * q₀) ^ t /
            (1 - 2 * Real.exp 1 * parClusterDeg cA cB * q₀) ≤ 1 / 2 →
        (∀ Φ, Real.logb η⁻¹ (hammingNorm (hgpHX H H *ᵥ errQ Φ + errC Φ)) < nDec Φ ∧
          FGLMaxRun H cA β colour (hgpHX H H *ᵥ errQ Φ + errC Φ)
            (List.replicate (nDec Φ) (List.finRange ((cA * cB) ^ 2 + 1))).flatten (LsDec Φ)) →
        0 < ∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
            (1 + mFlip cA β * cB) t Φ, w Φ ∧
        ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
          (∀ Φ, rep Φ + (errQ Φ + (LsDec Φ).flatten.sum) ∈ stab H) ∧
          ∀ T : Finset (Qb κ ι), T.Nonempty →
            (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
                (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0, w Φ) /
              (∑ Φ with NoFracPar (hgpHX H H) (gen H) (hgpSyndromeNbhd H)
                (1 + mFlip cA β * cB) t Φ, w Φ) ≤
              2 * (Real.exp ((#T : ℝ) - 1) * (2 * q₀ * qD) ^ #T /
                (1 - 2 * Real.exp 1 * (parClusterDeg cA cB : ℝ) * q₀)) := by
  obtain ⟨colour, c_th, η, hc_th_pos, hη0, hη1, hηle, hcol, hex_dec⟩ :=
    exists_parColoring_params_hgp hdegA hdegB hcA hcAB hδ0 hβ0 hβ
  have hχ0 : 0 < Fintype.card (Fin ((cA * cB) ^ 2 + 1)) := by simp
  refine ⟨colour, c_th, η, hc_th_pos, hη0, hη1, hcol, hex_dec,
    fun nDec LsDec ht ht0 hls hq₀0 hq₀1 hqD0 hqD1 hpQ hpD hr₀ hhalf hdec => ?_⟩
  exact theorem30_parallel_residual_synd_of_expansion_cond hcol hχ0 hdegA hdegB hcA hcAB hδ0 hβ0
    hβ hexpA hexpB hc_th_pos hηle hη0 hη1 (fun a => List.mem_finRange a) ht ht0 hls hq₀0 hq₀1
    hqD0 hqD1 hpQ hpD hr₀ hhalf nDec LsDec hdec

end FGL

end HGPSSF
