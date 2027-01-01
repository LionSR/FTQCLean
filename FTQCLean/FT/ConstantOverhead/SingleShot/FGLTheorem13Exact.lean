/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.FGLTheorem13
import FTQCLean.ForMathlib.Combinatorics.BinomialEntropy

/-!
# FGL Theorem 13 at exact `δ < 1/16`, `0 < β < 1 - 16 δ`, conditional, and `p_synd^{1/c₀}`

In `FTQCLean/FT/ConstantOverhead/SingleShot/FGLTheorem13.lean`, cluster witnesses are counted on the
bipartite qubit+check graph `Qb κ ι ⊕ (κ × ι)`, which inflates the syndrome-error rate exponent from
`1/c₀` to `1/(c₀ + 1)`. This module counts witnesses strictly as **sets of qubits** on the qubit
cluster graph `SingleShotPerc.qubitGraph HX G` (matching Fawzi–Grospellier–Leverrier,
arXiv:1808.03821, Theorem 13, Definitions 23–24, Lemmas 25–26):

* `SingleShotPerc.qubitGraph`: induced subgraph of `clusterGraph HX G` on qubits `Q`.
* `SingleShotPerc.nbhdQ`: the checks adjacent in `HX` to a set of qubits `A ⊆ Q`.
* `SingleShotPerc.GoodQ`, `SingleShotPerc.WitnessedQ`: qubit-only cluster-cover witnesses whose
  adjacent checks contain at least `#A / M` syndrome errors.
* `SingleShotPerc.prob_goodQ_le`: if syndrome errors have rate at most `q ^ M` (exact exponent
  `1 / M`, no `+ 1`), column weights are `≤ Δ`, and qubit-graph degrees are `≤ Δ_Q`, then
  `P[GoodQ M Φ T] ≤ e^{|T| - 1} (2^Δ q)^{|T|} / (1 - 2^Δ e Δ_Q q)`.
* `HGPSSF.FGL.theorem13_exact_of_expansion` and `HGPSSF.FGL.theorem13_exact_of_expansion_cond`:
  **Theorem 13 of Fawzi–Grospellier–Leverrier** for Algorithm 2 at the paper's exact parameters
  `δ < 1/16`, `0 < β < 1 - 16 δ`, exact exponent `p_synd^{1 / c₀}`
  (`c₀ = ⌈4 / (cA (1 - 16 δ - β))⌉`), and both joint and conditional probabilities.
-/

open Finset Matrix Relation SingleShot
open SimpleGraph (componentOf componentOf_subset self_mem_componentOf isConnectedFinset_componentOf)

namespace SingleShotPerc

variable {κ Q ι : Type*}

section QubitWitness

variable {HX : Matrix κ Q F2} {G : ι → Finset Q}

variable (HX G) in
/-- The **qubit cluster graph**: two distinct qubits are adjacent when they share an `X`-check of
`HX` or a generator `G i` (the induced subgraph of `clusterGraph HX G` on `Q`). -/
def qubitGraph : SimpleGraph Q :=
  SimpleGraph.comap Sum.inl (clusterGraph HX G)

/-- Every neighbor of `q` in `qubitGraph HX G` maps injectively to a neighbor of `.inl q` in
`clusterGraph HX G`, so the degree of `qubitGraph` is at most the degree of `clusterGraph`. -/
theorem card_neighborFinset_qubitGraph_le [Fintype κ] [Fintype Q]
    [DecidableRel (clusterGraph HX G).Adj] [DecidableRel (qubitGraph HX G).Adj] (q : Q) :
    #((qubitGraph HX G).neighborFinset q) ≤ #((clusterGraph HX G).neighborFinset (.inl q)) := by
  refine card_le_card_of_injOn Sum.inl (fun q' hq' => ?_) (fun _ _ _ _ h => Sum.inl.inj h)
  simp only [mem_coe, SimpleGraph.mem_neighborFinset] at hq' ⊢
  exact hq'

variable (HX) in
/-- The checks of `HX` incident to at least one qubit in `A`. -/
def nbhdQ [Fintype κ] [DecidableEq κ] (A : Finset Q) : Finset κ :=
  A.biUnion (FlipDecoder.nbr HX)

theorem mem_nbhdQ [Fintype κ] [DecidableEq κ] {A : Finset Q} {k : κ} :
    k ∈ nbhdQ HX A ↔ ∃ q ∈ A, HX k q ≠ 0 := by
  simp only [nbhdQ, mem_biUnion, FlipDecoder.nbr, mem_filter, mem_univ, true_and]

theorem nbhdQ_union [Fintype κ] [DecidableEq κ] [DecidableEq Q] (A B : Finset Q) :
    nbhdQ HX (A ∪ B) = nbhdQ HX A ∪ nbhdQ HX B := by
  ext k
  simp only [mem_nbhdQ, mem_union]
  constructor
  · rintro ⟨q, hq | hq, h⟩
    · exact Or.inl ⟨q, hq, h⟩
    · exact Or.inr ⟨q, hq, h⟩
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · exact ⟨q, Or.inl hq, h⟩
    · exact ⟨q, Or.inr hq, h⟩

theorem card_nbhdQ_le [Fintype κ] [DecidableEq κ] {Δ : ℕ}
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (A : Finset Q) :
    #(nbhdQ HX A) ≤ Δ * #A := by
  calc #(nbhdQ HX A) ≤ ∑ q ∈ A, #(FlipDecoder.nbr HX q) := card_biUnion_le
    _ ≤ ∑ _q ∈ A, Δ := sum_le_sum fun q _ => hcol q
    _ = Δ * #A := by rw [sum_const, smul_eq_mul, mul_comm]

theorem nbhd_eq_nbhdQ_of_toRight_empty [Fintype κ] [DecidableEq κ] {A : Finset (Q ⊕ κ)}
    (hAr : A.toRight = ∅) :
    nbhd HX A = nbhdQ HX A.toLeft := by
  ext k
  rw [mem_nbhd, mem_nbhdQ]
  constructor
  · rintro (hk | ⟨q, hq, hkq⟩)
    · exfalso
      have : k ∈ A.toRight := mem_toRight.2 hk
      rw [hAr] at this
      exact notMem_empty k this
    · exact ⟨q, mem_toLeft.2 hq, hkq⟩
  · rintro ⟨q, hq, hkq⟩
    exact Or.inr ⟨q, mem_toLeft.1 hq, hkq⟩

variable (HX G) in
/-- `T` has a **qubit-only witness** for the faults `Φ`: a cluster cover `A ⊆ Q` of `T` in
`qubitGraph HX G` whose adjacent checks contain at least `#A / M` syndrome errors. -/
def GoodQ [Fintype κ] [DecidableEq κ] (M : ℕ) (Φ : Finset (Q ⊕ κ)) (T : Finset Q) : Prop :=
  ∃ A : Finset Q, (qubitGraph HX G).IsClusterCover T A ∧
    #A ≤ M * #(nbhdQ HX A ∩ Φ.toRight)

noncomputable instance [Fintype κ] [DecidableEq κ] (M : ℕ) (T : Finset Q) :
    DecidablePred fun Φ => GoodQ HX G M Φ T :=
  Classical.decPred _

variable (HX G) in
/-- Every set of qubits in the support of `x` has a qubit-only witness whose syndrome errors lie in
`(Y ∩ Φ).toRight`. -/
def WitnessedQ [Fintype κ] [DecidableEq κ] [DecidableEq Q]
    (M : ℕ) (Φ Y : Finset (Q ⊕ κ)) (x : Q → F2) : Prop :=
  ∀ T : Finset Q, (∀ t ∈ T, x t ≠ 0) → ∃ A : Finset Q,
    (qubitGraph HX G).IsClusterCover T A ∧
      #A ≤ M * #(nbhdQ HX A ∩ (Y ∩ Φ).toRight)

theorem witnessedQ_zero [Fintype κ] [DecidableEq κ] [DecidableEq Q]
    (M : ℕ) (Φ Y : Finset (Q ⊕ κ)) : WitnessedQ HX G M Φ Y 0 := by
  intro T hT
  have hTe : T = ∅ := eq_empty_of_forall_notMem fun t ht => hT t ht rfl
  subst hTe
  exact ⟨∅, ⟨Subset.refl _, fun _ h => absurd h (notMem_empty _)⟩, by simp⟩

theorem WitnessedQ.add [Fintype κ] [DecidableEq κ] [DecidableEq Q]
    {M : ℕ} {Φ Y₁ Y₂ : Finset (Q ⊕ κ)} {x₁ x₂ : Q → F2}
    (h₁ : WitnessedQ HX G M Φ Y₁ x₁) (h₂ : WitnessedQ HX G M Φ Y₂ x₂) (hdisj : Disjoint Y₁ Y₂) :
    WitnessedQ HX G M Φ (Y₁ ∪ Y₂) (x₁ + x₂) := by
  classical
  intro T hT
  set T₁ := T.filter fun t => x₁ t ≠ 0
  set T₂ := T.filter fun t => x₁ t = 0
  have hT₁ : ∀ t ∈ T₁, x₁ t ≠ 0 := fun t ht => (mem_filter.1 ht).2
  have hT₂ : ∀ t ∈ T₂, x₂ t ≠ 0 := fun t ht => by
    obtain ⟨htT, ht0⟩ := mem_filter.1 ht
    intro h2
    exact hT t htT (by simp [ht0, h2])
  have hTU : T₁ ∪ T₂ = T := by
    ext t
    simp only [T₁, T₂, mem_union, mem_filter]
    tauto
  obtain ⟨A₁, hc₁, hn₁⟩ := h₁ T₁ hT₁
  obtain ⟨A₂, hc₂, hn₂⟩ := h₂ T₂ hT₂
  refine ⟨A₁ ∪ A₂, hTU ▸ isClusterCover_union hc₁ hc₂, ?_⟩
  set B₁ := nbhdQ HX A₁ ∩ (Y₁ ∩ Φ).toRight
  set B₂ := nbhdQ HX A₂ ∩ (Y₂ ∩ Φ).toRight
  have hBdisj : Disjoint B₁ B₂ := by
    refine disjoint_left.2 fun k hk₁ hk₂ => ?_
    exact disjoint_left.1 hdisj (mem_inter.1 (mem_toRight.1 (mem_inter.1 hk₁).2)).1
      (mem_inter.1 (mem_toRight.1 (mem_inter.1 hk₂).2)).1
  have hBsub : B₁ ∪ B₂ ⊆ nbhdQ HX (A₁ ∪ A₂) ∩ ((Y₁ ∪ Y₂) ∩ Φ).toRight := by
    rw [nbhdQ_union]
    intro k hk
    rcases mem_union.1 hk with hk | hk
    · obtain ⟨hkA, hkY⟩ := mem_inter.1 hk
      obtain ⟨h1, h2⟩ := mem_inter.1 (mem_toRight.1 hkY)
      exact mem_inter.2 ⟨mem_union_left _ hkA,
        mem_toRight.2 (mem_inter.2 ⟨mem_union_left _ h1, h2⟩)⟩
    · obtain ⟨hkA, hkY⟩ := mem_inter.1 hk
      obtain ⟨h1, h2⟩ := mem_inter.1 (mem_toRight.1 hkY)
      exact mem_inter.2 ⟨mem_union_right _ hkA,
        mem_toRight.2 (mem_inter.2 ⟨mem_union_right _ h1, h2⟩)⟩
  have hcardA := card_union_le A₁ A₂
  have hcardB : #B₁ + #B₂ ≤ #(nbhdQ HX (A₁ ∪ A₂) ∩ ((Y₁ ∪ Y₂) ∩ Φ).toRight) := by
    rw [← card_union_of_disjoint hBdisj]
    exact card_le_card hBsub
  have hmulB := Nat.mul_le_mul_left M hcardB
  have hmulAdd : M * #B₁ + M * #B₂ = M * (#B₁ + #B₂) := (Nat.mul_add M #B₁ #B₂).symm
  omega

/-- **Qubit-only witnesses are rare (exact `p_synd^{1/M}` exponent).**
If column weights of `HX` are `≤ Δ`, degrees of `qubitGraph HX G` are `≤ Δ_Q`, and syndrome errors
have local stochastic rate `p (.inr k) ≤ q ^ M` (`0 ≤ q ≤ 1`, `2^Δ e Δ_Q q < 1`), then
`P[GoodQ HX G M Φ T] ≤ e^{|T| - 1} (2^Δ q)^{|T|} / (1 - 2^Δ e Δ_Q q)`. -/
theorem prob_goodQ_le [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
    [DecidableRel (qubitGraph HX G).Adj] {Δ ΔQ M : ℕ}
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ)
    (hΔQ : ∀ q, #((qubitGraph HX G).neighborFinset q) ≤ ΔQ) (hΔQ1 : 1 ≤ ΔQ) (hM : 1 ≤ M)
    {w : Finset (Q ⊕ κ) → ℝ} {p : Q ⊕ κ → ℝ} (h : IsLocalStochastic w p) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ M)
    (hr : (2 : ℝ) ^ Δ * Real.exp 1 * (ΔQ : ℝ) * q < 1) (T : Finset Q) (hT : T.Nonempty) :
    ∑ Φ with GoodQ HX G M Φ T, w Φ ≤
      Real.exp ((#T : ℝ) - 1) * ((2 : ℝ) ^ Δ * q) ^ #T /
        (1 - (2 : ℝ) ^ Δ * Real.exp 1 * (ΔQ : ℝ) * q) := by
  classical
  set 𝒞 : Finset (Finset Q) :=
    univ.filter fun A => (qubitGraph HX G).IsClusterCover T A with h𝒞
  set sel : Finset Q → Finset (Q ⊕ κ) := fun A => (nbhdQ HX A).map Function.Embedding.inr
  set 𝓑 : BadFamily (Q ⊕ κ) := 𝒞.biUnion fun A => (sel A).powersetCard ((#A + M - 1) / M)
  have hsub : ∀ Φ, GoodQ HX G M Φ T → ¬ 𝓑.Avoiding Φ := by
    rintro Φ ⟨A, hc, hn⟩
    rw [BadFamily.not_avoiding_iff]
    have hk : (#A + M - 1) / M ≤ #(nbhdQ HX A ∩ Φ.toRight) :=
      (BadFamily.ceil_div_le_iff hM).2 hn
    obtain ⟨g, hg, hgc⟩ := exists_subset_card_eq hk
    refine ⟨g.map Function.Embedding.inr, mem_biUnion.2 ⟨A, mem_filter.2 ⟨mem_univ _, hc⟩,
      mem_powersetCard.2 ⟨?_, by rw [card_map, hgc]⟩⟩, ?_⟩
    · intro v hv
      obtain ⟨k, hk', rfl⟩ := mem_map.1 hv
      exact mem_map.2 ⟨k, (mem_inter.1 (hg hk')).1, rfl⟩
    · intro v hv
      obtain ⟨k, hk', rfl⟩ := mem_map.1 hv
      exact mem_toRight.1 (mem_inter.1 (hg hk')).2
  set lam : ℝ := Real.exp 1 * (ΔQ : ℝ) with hlamdef
  have hlam0 : 0 < lam := by
    have : (0 : ℝ) < ΔQ := by exact_mod_cast hΔQ1
    positivity
  have hlamq : lam * ((2 : ℝ) ^ Δ * q) = (2 : ℝ) ^ Δ * Real.exp 1 * (ΔQ : ℝ) * q := by
    rw [hlamdef]; ring
  set C₀ : ℝ := Real.exp ((#T : ℝ) - 1) / lam ^ #T with hC₀def
  clear_value lam C₀
  have hf : ∀ A ∈ 𝒞, BadFamily.enumerator ((sel A).powersetCard ((#A + M - 1) / M)) p ≤
      ((2 : ℝ) ^ Δ * q) ^ #A := by
    intro A _
    set k := (#A + M - 1) / M
    have hprod : ∀ f ∈ (sel A).powersetCard k, ∏ i ∈ f, p i ≤ (q ^ M) ^ k := by
      intro f hf
      obtain ⟨hfs, hfc⟩ := mem_powersetCard.1 hf
      calc ∏ i ∈ f, p i ≤ ∏ _i ∈ f, q ^ M := by
            refine prod_le_prod₀ (fun i _ => h.rate_nonneg i) fun i hi => ?_
            obtain ⟨k', -, rfl⟩ := mem_map.1 (hfs hi)
            exact hpq k'
        _ = (q ^ M) ^ k := by rw [prod_const, hfc]
    have hMk : #A ≤ M * k := (BadFamily.ceil_div_le_iff hM).1 le_rfl
    have hpow : (q ^ M) ^ k ≤ q ^ #A := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hq0 hq1 hMk
    have hcard_sel : #(sel A) ≤ Δ * #A := by
      rw [card_map]; exact card_nbhdQ_le hcol A
    have hchoose : ((#(sel A)).choose k : ℝ) ≤ ((2 : ℝ) ^ Δ) ^ #A := by
      have h1 : (#(sel A)).choose k ≤ 2 ^ #(sel A) := by
        have hsub' : (sel A).powersetCard k ⊆ (sel A).powerset := fun s hs =>
          mem_powerset.2 (mem_powersetCard.1 hs).1
        simpa [card_powersetCard, card_powerset] using card_le_card hsub'
      have h2 : 2 ^ #(sel A) ≤ 2 ^ (Δ * #A) := Nat.pow_le_pow_right (by norm_num) hcard_sel
      have h3 : ((#(sel A)).choose k : ℝ) ≤ ((2 ^ (Δ * #A) : ℕ) : ℝ) := by
        exact_mod_cast h1.trans h2
      simpa [pow_mul] using h3
    calc BadFamily.enumerator ((sel A).powersetCard k) p
        ≤ ∑ _f ∈ (sel A).powersetCard k, (q ^ M) ^ k := sum_le_sum hprod
      _ = ((#(sel A)).choose k : ℝ) * (q ^ M) ^ k := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ Δ) ^ #A * q ^ #A :=
          mul_le_mul hchoose hpow (pow_nonneg (pow_nonneg hq0 _) _) (by positivity)
      _ = ((2 : ℝ) ^ Δ * q) ^ #A := by rw [mul_pow]
  have hcount : ∀ s, #T ≤ s → (#(𝒞.filter fun A => A.card = s) : ℝ) ≤ C₀ * lam ^ s := by
    intro s hs
    have hfilt : #(𝒞.filter fun A => A.card = s) = #(univ.filter fun A : Finset Q =>
        A.card = s ∧ (qubitGraph HX G).IsClusterCover T A) := by
      congr 1; ext A; simp only [h𝒞, mem_filter, mem_univ, true_and]; tauto
    rw [hfilt]
    refine (SimpleGraph.card_clusterCover_le (qubitGraph HX G) hΔQ T hT s).trans_eq ?_
    rw [hC₀def, ← hlamdef, pow_sub₀ _ hlam0.ne' hs]
    field_simp
  have hd : ∀ A ∈ 𝒞, #T ≤ A.card := fun A hA => card_le_card (mem_filter.1 hA).2.1
  calc ∑ Φ with GoodQ HX G M Φ T, w Φ ≤ ∑ Φ with ¬ 𝓑.Avoiding Φ, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _
        rw [mem_filter] at hΦ ⊢
        exact ⟨hΦ.1, hsub Φ hΦ.2⟩
    _ ≤ 𝓑.enumerator p := BadFamily.prob_not_avoiding_le h 𝓑
    _ ≤ ∑ A ∈ 𝒞, BadFamily.enumerator ((sel A).powersetCard ((#A + M - 1) / M)) p :=
        BadFamily.enumerator_biUnion_le 𝒞 _ h.rate_nonneg
    _ ≤ C₀ * (lam * ((2 : ℝ) ^ Δ * q)) ^ #T / (1 - lam * ((2 : ℝ) ^ Δ * q)) :=
        BadFamily.sum_cluster_le_geom 𝒞 (by positivity) (by rw [hC₀def]; positivity) hlam0.le
          (hlamq ▸ hr) hf hcount hd
    _ = Real.exp ((#T : ℝ) - 1) * ((2 : ℝ) ^ Δ * q) ^ #T /
          (1 - (2 : ℝ) ^ Δ * Real.exp 1 * (ΔQ : ℝ) * q) := by
        have hnum : C₀ * (lam * ((2 : ℝ) ^ Δ * q)) ^ #T =
            Real.exp ((#T : ℝ) - 1) * ((2 : ℝ) ^ Δ * q) ^ #T := by
          rw [hC₀def, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hlam0.ne')]
        rw [hnum, hlamq]

end QubitWitness

end SingleShotPerc

/-! ## Exact FGL Theorem 13 (`δ < 1/16`, `0 < β < 1 - 16 δ`, conditional, `p_synd^{1/c₀}`) -/

namespace HGPSSF

namespace FGL

open SingleShotPerc

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {H : Matrix κ ι F2} {cA cB : ℕ} {δ β : ℝ}

/-- Projecting a walk in `clusterGraph` supported purely on `.inl` vertices to `qubitGraph`. -/
private theorem reachable_qubitGraph_of_clusterGraph {S : Finset (Qb κ ι ⊕ (κ × ι))}
    (hSr : S.toRight = ∅) {q₁ q₂ : Qb κ ι} {h₁ : (.inl q₁ : Qb κ ι ⊕ (κ × ι)) ∈ S}
    {h₂ : (.inl q₂ : Qb κ ι ⊕ (κ × ι)) ∈ S}
    (hr : ((clusterGraph (hgpHX H H) (gen H)).induce (S : Set (Qb κ ι ⊕ (κ × ι)))).Reachable
      ⟨.inl q₁, h₁⟩ ⟨.inl q₂, h₂⟩) :
    ((qubitGraph (hgpHX H H) (gen H)).induce (S.toLeft : Set (Qb κ ι))).Reachable
      ⟨q₁, mem_toLeft.2 h₁⟩ ⟨q₂, mem_toLeft.2 h₂⟩ := by
  have hleft : ∀ v : S, ∃ q : Qb κ ι, v.val = .inl q := fun ⟨v, hv⟩ => by
    rcases v with q | k
    · exact ⟨q, rfl⟩
    · exfalso
      have hk : k ∈ S.toRight := mem_toRight.2 hv
      rw [hSr] at hk
      exact notMem_empty k hk
  choose toQ htoQ using hleft
  have hmem : ∀ v : S, toQ v ∈ S.toLeft := fun v =>
    mem_toLeft.2 (htoQ v ▸ v.property)
  let f : (clusterGraph (hgpHX H H) (gen H)).induce (S : Set (Qb κ ι ⊕ (κ × ι))) →g
      (qubitGraph (hgpHX H H) (gen H)).induce (S.toLeft : Set (Qb κ ι)) :=
    { toFun := fun v => ⟨toQ v, hmem v⟩
      map_rel' := fun {u v} huv => by
        change (clusterGraph (hgpHX H H) (gen H)).Adj (.inl (toQ u)) (.inl (toQ v))
        rw [← htoQ u, ← htoQ v]
        exact huv }
  have hmapped := hr.map f
  have hq₁ : toQ ⟨.inl q₁, h₁⟩ = q₁ := Sum.inl.inj (htoQ ⟨.inl q₁, h₁⟩).symm
  have hq₂ : toQ ⟨.inl q₂, h₂⟩ = q₂ := Sum.inl.inj (htoQ ⟨.inl q₂, h₂⟩).symm
  have hs₁ : f ⟨.inl q₁, h₁⟩ = ⟨q₁, mem_toLeft.2 h₁⟩ := Subtype.ext hq₁
  have hs₂ : f ⟨.inl q₂, h₂⟩ = ⟨q₂, mem_toLeft.2 h₂⟩ := Subtype.ext hq₂
  rwa [hs₁, hs₂] at hmapped

/-- **Qubit-only cluster witnesses for FGL Algorithm 2** (FGL, Lemma 25) with exact constant
`cZero cA δ β` (no `+ 1`). -/
theorem witnessedQ_of_terminal {W : ℕ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA) (hdegB : ∀ b,
    #(rn H b) = cB)
    (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β) (hβ : β < 1 - 16 * δ)
    (hA : UniqAδ H δ W) (hB : UniqBδ H δ W) {Φ C : Finset (Qb κ ι ⊕ (κ × ι))} {x : Qb κ ι → F2}
    (hred : Red (stab H) x) (hsize : cB * hammingNorm x < cA * W)
    (hterm : Terminal H cA β (hgpHX H H *ᵥ x + F2.restrict C.toRight (errC Φ), 0)) :
    WitnessedQ (hgpHX H H) (gen H) (cZero cA δ β) Φ C x := by
  classical
  intro T hT
  set Γ := clusterGraph (hgpHX H H) (gen H)
  set X : Finset (Qb κ ι ⊕ (κ × ι)) := qfs x with hXdef
  have hXs : supp X [] = X := supp_qfs x
  have hx : errQ X = x := errQ_qfs x
  have hTX : ∀ t ∈ T, (.inl t : Qb κ ι ⊕ (κ × ι)) ∈ X := fun t ht => by
    simp [hXdef, qfs, hT t ht]
  have hXr : ∀ k, (.inr k : Qb κ ι ⊕ (κ × ι)) ∉ X := fun k => by simp [hXdef, qfs]
  set A := X.filter fun v => ∃ t ∈ T, v ∈ componentOf Γ X (.inl t) with hAdef
  have hAX : A ⊆ X := filter_subset _ _
  have hsep : Sep Γ (supp X []) A := by
    rw [hXs]
    refine ⟨hAX, fun u hu v hv hvA hadj => hvA ?_⟩
    obtain ⟨-, t, ht, hut⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨hv, t, ht, (sep_componentOf X (.inl t)).mem hut hv hadj⟩
  set N := nbhd (hgpHX H H) A
  set Ry : Finset (Qb κ ι ⊕ (κ × ι)) := (∅ : Finset (Qb κ ι)).disjSum (N ∩ C.toRight)
  set B := Ry ∩ Φ
  have heR' := heR (HX := hgpHX H H) (Φ := X) (Y := A)
  have heRc' := heRc hsep
  rw [hx] at heR' heRc'
  have h0 : F2.restrict N (hgpHX H H *ᵥ x + F2.restrict C.toRight (errC Φ)) =
      hgpHX H H *ᵥ F2.restrict A.toLeft x + F2.restrict Ry.toRight (errC Φ) := by
    have hsplit : hgpHX H H *ᵥ x =
        hgpHX H H *ᵥ F2.restrict A.toLeft x + hgpHX H H *ᵥ F2.restrict A.toLeftᶜ x := by
      rw [← mulVec_add, res_add_res_compl]
    rw [res_add, hsplit, res_add, res_eq_self heR', res_eq_zero heRc', add_zero, res_res_toRight]
  have hterm' : Terminal H cA β (hgpHX H H *ᵥ F2.restrict A.toLeft x + F2.restrict Ry.toRight (errC
    Φ), 0) := by
    rw [← h0]
    exact terminal_res hterm 0
  have hsizeA : cB * hammingNorm (F2.restrict A.toLeft x) < cA * W :=
    lt_of_le_of_lt (Nat.mul_le_mul_left cB (hammingNorm_res_le _ _)) hsize
  have hcor := corollary16 hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB (red_res hred _) hsizeA
    (F2.restrict Ry.toRight (errC Φ)) fun a b P Q hP hQ hne hF => by
      by_contra hlt
      push Not at hlt
      exact hterm' _ ⟨a, b, P, Q, hP, hQ, hne, rfl, hF, hlt⟩
  have hov : ov (F2.restrict Ry.toRight (errC Φ)) (hgpHX H H *ᵥ F2.restrict A.toLeft x) ≤
      hammingNorm (F2.restrict Ry.toRight (errC Φ)) := by
    unfold ov hammingNorm
    exact card_le_card fun k hk => by
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact hk.1
  have hAr : A.toRight = ∅ :=
    eq_empty_of_forall_notMem fun k hk => hXr k (hAX (mem_toRight.1 hk))
  have hcardA : hammingNorm (F2.restrict A.toLeft x) = #A.toLeft := by
    have h1 := hammingNorm_res_errQ (Φ := X) A
    rw [hx] at h1
    rw [h1, inter_eq_left.2 hAX]
  have hcardB : hammingNorm (F2.restrict Ry.toRight (errC Φ)) = #B.toRight := hammingNorm_res_errC
    Ry
  have hAle : #A.toLeft ≤ cZero cA δ β * #B.toRight := by
    have hcoef : 4 / ((cA : ℝ) * (1 - 16 * δ - β)) ≤ (cZero cA δ β : ℝ) := Nat.le_ceil _
    have hcpos : 0 ≤ 4 / ((cA : ℝ) * (1 - 16 * δ - β)) := by
      have : (0 : ℝ) < cA := by exact_mod_cast hcA
      have : 0 < 1 - 16 * δ - β := by linarith
      positivity
    have hRle : (#A.toLeft : ℝ) ≤ (cZero cA δ β : ℝ) * #B.toRight := by
      rw [← hcardA, ← hcardB]
      calc (hammingNorm (F2.restrict A.toLeft x) : ℝ)
          ≤ 4 / ((cA : ℝ) * (1 - 16 * δ - β)) *
              ov (F2.restrict Ry.toRight (errC Φ)) (hgpHX H H *ᵥ F2.restrict A.toLeft x) := hcor
        _ ≤ 4 / ((cA : ℝ) * (1 - 16 * δ - β)) * hammingNorm (F2.restrict Ry.toRight (errC Φ)) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hov) hcpos
        _ ≤ (cZero cA δ β : ℝ) * hammingNorm (F2.restrict Ry.toRight (errC Φ)) :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    exact_mod_cast hRle
  have hBsub : B.toRight ⊆ nbhdQ (hgpHX H H) A.toLeft ∩ (C ∩ Φ).toRight := by
    rw [← nbhd_eq_nbhdQ_of_toRight_empty hAr]
    intro k hk
    rw [mem_toRight, mem_inter] at hk
    have h1 := mem_inter.1 (inr_mem_disjSum.1 hk.1)
    exact mem_inter.2 ⟨h1.1, mem_toRight.2 (mem_inter.2 ⟨mem_toRight.1 h1.2, hk.2⟩)⟩
  refine ⟨A.toLeft, ⟨fun t ht => mem_toLeft.2 (mem_filter.2
      ⟨hTX t ht, t, ht, self_mem_componentOf (hTX t ht)⟩), fun q hq => ?_⟩,
    hAle.trans (Nat.mul_le_mul_left _ (card_le_card hBsub))⟩
  have hqA : (.inl q : Qb κ ι ⊕ (κ × ι)) ∈ A := mem_toLeft.1 hq
  obtain ⟨-, t, ht, hqt⟩ := mem_filter.1 hqA
  have hcomp : componentOf Γ X (.inl t) ⊆ A := fun u hu =>
    mem_filter.2 ⟨componentOf_subset Γ X _ hu, t, ht, hu⟩
  have hconn := isConnectedFinset_componentOf (G := Γ) (hTX t ht)
  have hreach := SimpleGraph.Reachable.induce_mono (coe_subset.2 hcomp)
    (hconn.preconnected ⟨.inl t, self_mem_componentOf (hTX t ht)⟩ ⟨.inl q, hqt⟩)
  exact ⟨t, ht, reachable_qubitGraph_of_clusterGraph hAr hreach⟩

/-- **Qubit-only witnesses for the whole residual of FGL Algorithm 2** (FGL, Lemma 26) with exact
constant `cZero cA δ β`. -/
theorem witnessedQ_of_noFracCluster {W t : ℕ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β)
    (hβ : β < 1 - 16 * δ) (hA : UniqAδ H δ W) (hB : UniqBδ H δ W)
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W)
    {Φ : Finset (Qb κ ι ⊕ (κ × ι))}
    (hΦ : NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ)
    (st : ((κ × ι) → F2) × (Qb κ ι → F2))
    (hrun : ReflTransGen (Step H cA β) (hgpHX H H *ᵥ errQ Φ + errC Φ, 0) st)
    (hterm : Terminal H cA β st) :
    ∃ y ∈ stab H, ∀ T : Finset (Qb κ ι), (∀ q ∈ T, (errQ Φ + st.2 + y) q ≠ 0) →
      SingleShotPerc.GoodQ (hgpHX H H) (gen H) (cZero cA δ β) Φ T := by
  have hcB1 : 1 ≤ cB := by omega
  have hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ cB := fun j => (hdegA j).le.trans hcAB
  have hrn : ∀ i, #(rn H i) ≤ cB := fun i => (hdegB i).le
  have hcol := card_nbr_hgpHX_le hcn hrn
  obtain ⟨L, hL, rfl⟩ := exists_fglRun_of_reflTransGen hrun
  have hterm' : Terminal H cA β (hgpHX H H *ᵥ errQ Φ + errC Φ + hgpHX H H *ᵥ L.sum, 0) :=
    fun F hF => hterm F hF
  have hcomp : ∀ v ∈ supp Φ L,
      ∃ y ∈ stab H, WitnessedQ (hgpHX H H) (gen H) (cZero cA δ β) Φ
        (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v)
        (F2.restrict (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v).toLeft (errQ Φ) +
          (L.filter (PY (componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v))).sum +
          y) := by
    intro v hv
    set Y := componentOf (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) v
    have hY : Sep (clusterGraph (hgpHX H H) (gen H)) (supp Φ L) Y := sep_componentOf _ _
    have hle := card_le_of_sep hcn hrn hcA hcB1 hβ0 hY hL
    have hlt : #Y < t := by
      by_contra h; push Not at h
      have := hΦ Y h (isConnectedFinset_componentOf hv); omega
    set e := F2.restrict Y.toLeft (errQ Φ)
    set D := F2.restrict Y.toRight (errC Φ)
    set C := (L.filter (PY Y)).sum
    obtain ⟨y, hy, hred, hyle⟩ := exists_red (stab H) (e + C)
    have hsumY := (fglRun_res hY hL).sum_le_mFlip hcA hβ0
    have ha := hammingNorm_res_errQ (Φ := Φ) Y
    have hb := hammingNorm_res_errC (Φ := Φ) Y
    have hab : #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight ≤ #Y :=
      card_toLeft_add_card_toRight.trans_le (card_le_card inter_subset_left)
    have hs : hammingNorm (hgpHX H H *ᵥ e + D) ≤ cB * #(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight := by
      refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ hb.le)
      exact (FlipDecoder.hammingNorm_mulVec_le hcol _).trans (Nat.mul_le_mul_left cB ha.le)
    have hCle : hammingNorm C ≤ ((L.filter (PY Y)).map hammingNorm).sum := by
      have aux : ∀ M : List (Qb κ ι → F2), hammingNorm M.sum ≤ (M.map hammingNorm).sum := by
        intro M
        induction M with
        | nil => simp
        | cons F M ih =>
          rw [List.sum_cons, List.map_cons, List.sum_cons]
          exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)
      exact aux _
    have hmb : mFlip cA β * #(Y ∩ Φ).toRight ≤ mFlip cA β * cB * #(Y ∩ Φ).toRight := by
      calc mFlip cA β * #(Y ∩ Φ).toRight = mFlip cA β * (1 * #(Y ∩ Φ).toRight) := by ring
        _ ≤ mFlip cA β * (cB * #(Y ∩ Φ).toRight) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcB1)
        _ = mFlip cA β * cB * #(Y ∩ Φ).toRight := by ring
    have heC : hammingNorm (e + C) ≤ (1 + mFlip cA β * cB) * #Y := by
      have h1 := hammingNorm_add_le e C
      have h2 := hCle.trans (hsumY.trans (Nat.mul_le_mul_left _ hs))
      have ha' : hammingNorm e = #(Y ∩ Φ).toLeft := ha
      have hhab : (1 + mFlip cA β * cB) * (#(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight) ≤
          (1 + mFlip cA β * cB) * #Y := Nat.mul_le_mul_left _ hab
      have hexp : (1 + mFlip cA β * cB) * (#(Y ∩ Φ).toLeft + #(Y ∩ Φ).toRight) =
          #(Y ∩ Φ).toLeft + mFlip cA β * (cB * #(Y ∩ Φ).toLeft) +
            #(Y ∩ Φ).toRight + mFlip cA β * cB * #(Y ∩ Φ).toRight := by ring
      have h2' : hammingNorm C ≤
          mFlip cA β * (cB * #(Y ∩ Φ).toLeft) + mFlip cA β * #(Y ∩ Φ).toRight := by
        simpa [mul_add] using h2
      omega
    have hsize : cB * hammingNorm (e + C + y) < cA * W := by
      have h1 : hammingNorm (e + C + y) ≤ (1 + mFlip cA β * cB) * #Y := hyle.trans heC
      have h2 : cB * hammingNorm (e + C + y) ≤ cB * (1 + mFlip cA β * cB) * #Y := by
        calc cB * hammingNorm (e + C + y) ≤ cB * ((1 + mFlip cA β * cB) * #Y) :=
              Nat.mul_le_mul_left _ h1
          _ = cB * (1 + mFlip cA β * cB) * #Y := by ring
      have hpos : 0 < cB * (1 + mFlip cA β * cB) := Nat.mul_pos hcB1 (by omega)
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt hpos) ht)
    have h0 : F2.restrict (nbhd (hgpHX H H) Y) (hgpHX H H *ᵥ errQ Φ + errC Φ) = hgpHX H H *ᵥ e + D
      := by
      conv_lhs => rw [← res_add_res_compl Y.toLeft (errQ Φ)]
      rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hY), add_zero,
        res_nbhd_errC hY]
    have hfin := res_add_mulVec_sum (PY Y) (hgpHX H H *ᵥ errQ Φ + errC Φ) L
      (hP hY hL.small) (hnP hY)
    rw [h0] at hfin
    have hσ : hgpHX H H *ᵥ (e + C + y) + D = hgpHX H H *ᵥ e + D + hgpHX H H *ᵥ C := by
      rw [mulVec_add, mulVec_add, hgpHX_mulVec_of_mem_stab hy, add_zero]; abel
    have htermY : Terminal H cA β (hgpHX H H *ᵥ (e + C + y) + D, 0) := by
      rw [hσ, ← hfin]; exact terminal_res hterm' 0
    exact ⟨y, hy, witnessedQ_of_terminal hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB hred hsize htermY⟩
  obtain ⟨y, hy, hw⟩ := exists_mem_of_components_fgl (R := fun Y x =>
      WitnessedQ (hgpHX H H) (gen H) (cZero cA δ β) Φ Y x) hL (witnessedQ_zero _ Φ ∅)
    (fun A B x y hAB hx hy => hx.add hy hAB) hcomp (supp Φ L) (sep_self _)
  have h1 : F2.restrict (supp Φ L).toLeft (errQ Φ) = errQ Φ :=
    res_eq_self fun q hq => mem_toLeft.2 ((subset_supp Φ L) (errQ_ne_zero.1 hq))
  have h3 : L.filter (PY (supp Φ L)) = L := by
    refine List.filter_eq_self.2 fun F hFL => ?_
    obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
      by_contra h; push Not at h; exact (hL.small F hFL).1 (funext h)
    simpa using ⟨q, mem_toLeft.2 (inl_mem_supp.2 (Or.inr ⟨F, hFL, hq⟩)), hq⟩
  rw [h1, h3] at hw
  refine ⟨y, hy, fun T hT => ?_⟩
  obtain ⟨A, hc, hn⟩ := hw T fun q hq => by simpa using hT q hq
  refine ⟨A, hc, hn.trans (Nat.mul_le_mul_left _ (card_le_card fun k hk => ?_))⟩
  obtain ⟨hkA, hkS⟩ := mem_inter.1 hk
  exact mem_inter.2 ⟨hkA, mem_toRight.2 (mem_inter.1 (mem_toRight.1 hkS)).2⟩

/-- **Exact Theorem 13 of Fawzi–Grospellier–Leverrier** (arXiv:1808.03821, Theorem 13, joint
form): Algorithm 2 at the paper's exact `δ < 1/16`, `0 < β < 1 - 16 δ`, and **exact rate exponent
`p_synd^{1 / c₀}`** (`c₀ = ⌈4 / (cA (1 - 16 δ - β))⌉`, no `+ 1`). -/
theorem theorem13_exact_of_expansion {W t : ℕ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β)
    (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht1 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ} (h : IsLocalStochastic w p)
    {q₀ q : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hp₀ : ∀ l, p l ≤ q₀ ^ (1 + mFlip cA β * cB))
    (hr₀ : 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
      q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ cZero cA δ β)
    (hr : (2 : ℝ) ^ cB * Real.exp 1 *
      ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q < 1)
    (dec : Finset (Qb κ ι ⊕ (κ × ι)) → ((κ × ι) → F2) × (Qb κ ι → F2))
    (hdec : ∀ Φ, ReflTransGen (Step H cA β) (hgpHX H H *ᵥ errQ Φ + errC Φ, 0) (dec Φ) ∧
      Terminal H cA β (dec Φ)) :
    (∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ ≤
      (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q₀) ^ t /
        (1 - 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
          q₀)) ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (dec Φ).2) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        ∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0,
            w Φ ≤
          Real.exp ((#T : ℝ) - 1) * ((2 : ℝ) ^ cB * q) ^ #T /
            (1 - (2 : ℝ) ^ cB * Real.exp 1 *
              ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q) := by
  classical
  have hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ cB := fun j => (hdegA j).le.trans hcAB
  have hrn : ∀ i, #(rn H i) ≤ cB := fun i => (hdegB i).le
  have hG1 : 1 ≤ cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) := by omega
  have hΔG := card_neighborFinset_hgp_le hcn hrn
  have hΔQ : ∀ x, #((qubitGraph (hgpHX H H) (gen H)).neighborFinset x) ≤
      cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) := fun x =>
    (card_neighborFinset_qubitGraph_le x).trans (hΔG (.inl x))
  have hc0pos : 1 ≤ cZero cA δ β := by
    unfold cZero
    have hden : 0 < (cA : ℝ) * (1 - 16 * δ - β) :=
      mul_pos (by exact_mod_cast hcA) (by linarith)
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos (by norm_num) hden)).ne'
  refine ⟨prob_not_noFrac_le (by omega) hΔG hG1 ht1 (h.mono hp₀) hq₀0 hq₀1 hr₀, ?_⟩
  have hA := uniqAδ_of_expansion hdegA hexpA
  have hB := uniqBδ_of_uniqAδ_transpose (uniqAδ_of_expansion (H := Hᵀ) hdegB hexpB)
  have hW : ∀ Φ, NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ →
      ∃ y ∈ stab H, ∀ T : Finset (Qb κ ι), (∀ x ∈ T, (errQ Φ + (dec Φ).2 + y) x ≠ 0) →
        SingleShotPerc.GoodQ (hgpHX H H) (gen H) (cZero cA δ β) Φ T :=
    fun Φ hΦ => FGL.witnessedQ_of_noFracCluster hdegA hdegB hcA hcAB hδ0 hβ0 hβ hA hB ht hΦ
      (dec Φ) (hdec Φ).1 (hdec Φ).2
  choose! y hyS hyW using hW
  set y' : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2 :=
    fun Φ => if NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ then y Φ else 0
  refine ⟨fun Φ => errQ Φ + (dec Φ).2 + y' Φ, fun Φ => ?_, fun T hT => ?_⟩
  · have : errQ Φ + (dec Φ).2 + y' Φ + (errQ Φ + (dec Φ).2) = y' Φ := by
      rw [add_comm (errQ Φ + (dec Φ).2) (y' Φ), add_assoc, F2.vec_add_self, add_zero]
    rw [this]
    by_cases hΦ : NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ
    · simpa [y', hΦ] using hyS Φ hΦ
    · simp [y', hΦ]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _)
    (prob_goodQ_le (card_nbr_hgpHX_le hcn hrn) hΔQ hG1 hc0pos h hq0 hq1 hpq hr T hT)
  simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
  obtain ⟨hΦ, hT'⟩ := hΦ
  exact hyW Φ hΦ T fun x hx => by simpa [y', hΦ] using hT' x hx

/-- **Exact Theorem 13 of Fawzi–Grospellier–Leverrier, conditional form**
(arXiv:1808.03821, Theorem 13): exact `δ < 1/16`, `0 < β < 1 - 16 δ`, conditional probability on
`NoFrac`, and exact syndrome-error rate exponent `p_synd^{1 / c₀}`. -/
theorem theorem13_exact_of_expansion_cond {W t : ℕ} (hdegA : ∀ a, #(FlipDecoder.nbr H a) = cA)
    (hdegB : ∀ b, #(rn H b) = cB) (hcA : 0 < cA) (hcAB : cA ≤ cB) (hδ0 : 0 ≤ δ) (hβ0 : 0 < β)
    (hβ : β < 1 - 16 * δ)
    (hexpA : ∀ S : Finset ι, S.Nonempty → #S < W →
      (1 - δ) * cA * #S ≤ #(FlipDecoder.nbhd H S))
    (hexpB : ∀ T : Finset κ, T.Nonempty → #T < W →
      (1 - δ) * cB * #T ≤ #(FlipDecoder.nbhd Hᵀ T))
    (ht : cB * (1 + mFlip cA β * cB) * t ≤ cA * W) (ht1 : 1 ≤ t)
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ} {p : Qb κ ι ⊕ (κ × ι) → ℝ} (h : IsLocalStochastic w p)
    {q₀ q : ℝ} (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1)
    (hp₀ : ∀ l, p l ≤ q₀ ^ (1 + mFlip cA β * cB))
    (hr₀ : 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
      q₀ < 1)
    (hhalf : (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q₀) ^ t /
        (1 - 2 * Real.exp 1 * ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) *
          q₀) ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : ∀ k, p (.inr k) ≤ q ^ cZero cA δ β)
    (hr : (2 : ℝ) ^ cB * Real.exp 1 *
      ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q < 1)
    (dec : Finset (Qb κ ι ⊕ (κ × ι)) → ((κ × ι) → F2) × (Qb κ ι → F2))
    (hdec : ∀ Φ, ReflTransGen (Step H cA β) (hgpHX H H *ᵥ errQ Φ + errC Φ, 0) (dec Φ) ∧
      Terminal H cA β (dec Φ)) :
    0 < ∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ ∧
    ∃ rep : Finset (Qb κ ι ⊕ (κ × ι)) → Qb κ ι → F2,
      (∀ Φ, rep Φ + (errQ Φ + (dec Φ).2) ∈ stab H) ∧
      ∀ T : Finset (Qb κ ι), T.Nonempty →
        (∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ ∧ ∀ x ∈ T, rep Φ x ≠ 0,
            w Φ) /
          (∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ) ≤
          2 * (Real.exp ((#T : ℝ) - 1) * ((2 : ℝ) ^ cB * q) ^ #T /
            (1 - (2 : ℝ) ^ cB * Real.exp 1 *
              ((cB * (cB + cB) + cB * (cB + cB) + cB + (cB + cB) : ℕ) : ℝ) * q)) := by
  classical
  obtain ⟨hfail, rep, hrepS, hjoint⟩ := theorem13_exact_of_expansion hdegA hdegB hcA hcAB hδ0 hβ0
    hβ hexpA hexpB ht ht1 h hq₀0 hq₀1 hp₀ hr₀ hq0 hq1 hpq hr dec hdec
  have hfail' : ∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ ≤ 1 / 2 :=
    hfail.trans hhalf
  have hsum : (∑ Φ with NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ) +
      (∑ Φ with ¬ NoFrac (hgpHX H H) (gen H) (1 + mFlip cA β * cB) t Φ, w Φ) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, h.sum_eq_one]
  refine ⟨by linarith, rep, hrepS, fun T hT => ?_⟩
  exact (cond_prob_le_two_mul h hfail' (hjoint T hT)).2

/-! ### Local corrections to the proof of FGL, Theorem 13 -/

/-- **Local correction to FGL, Theorem 13 (point 1)**: for `k > 0`, the function
`n ↦ n * h(k / n)` (with binary entropy `Real.binEntropy`) is strictly increasing on `[k, ∞)`, not
decreasing as printed in Fawzi–Grospellier–Leverrier (arXiv:1808.03821v1, proof of Theorem 13).
The proof needs that it is increasing, since `n = d_B |W| ≤ d_B c_0 |T|`. -/
theorem theorem13_mul_binEntropy_strictMono {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (fun n : ℝ ↦ n * Real.binEntropy (k / n)) (Set.Ici k) ∧
      ¬ AntitoneOn (fun n : ℝ ↦ n * Real.binEntropy (k / n)) (Set.Ici k) :=
  ⟨Real.strictMonoOn_mul_binEntropy_div hk, Real.not_antitoneOn_mul_binEntropy_div hk⟩

/-- **Local correction to FGL, Theorem 13 (point 2)**: when `P[E] > 1/2` and `P[E ∧ B] > 0`, the
conditional probability `P[B | E] = P[E ∧ B] / P[E]` is strictly less than `2 P[E ∧ B]`, refuting
the equality printed in Fawzi–Grospellier–Leverrier (arXiv:1808.03821v1, proof of Theorem 13);
the inequality `P[B | E] ≤ 2 P[E ∧ B]` when `P[¬ E] ≤ 1/2` is `SingleShotPerc.cond_prob_le_two_mul`
and is used in `theorem13_exact_of_expansion_cond`. -/
theorem cond_prob_lt_two_mul_joint {V : Type*} [Fintype V] {w : Finset V → ℝ}
    {E B : Finset V → Prop} [DecidablePred E] [DecidablePred B]
    (hE : (1 / 2 : ℝ) < ∑ Φ with E Φ, w Φ)
    (hEB : 0 < ∑ Φ with E Φ ∧ B Φ, w Φ) :
    (∑ Φ with E Φ ∧ B Φ, w Φ) / (∑ Φ with E Φ, w Φ) < 2 * ∑ Φ with E Φ ∧ B Φ, w Φ := by
  have hE0 : 0 < ∑ Φ with E Φ, w Φ := by linarith
  rw [div_lt_iff₀ hE0]
  nlinarith

end FGL

end HGPSSF
