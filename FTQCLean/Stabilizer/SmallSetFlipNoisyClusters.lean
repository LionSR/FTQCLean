/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SmallSetFlipStochastic

/-!
# The small-set-flip decoder on sparse errors with a noisy syndrome

Fawzi, Grospellier and Leverrier prove that one round of the small-set-flip decoder of a quantum
expander code, run on a syndrome read with errors, leaves a residual error that is again small
in a local sense: it is confined to the neighbourhood of the syndrome errors (FGL,
arXiv:1808.03821, §4, Theorem 2 with syndrome errors, "single-shot"; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §5, L724). This file proves the deterministic core of that statement for the
generic decoder of `FTQCLean.Stabilizer.SmallSetFlip`, combining the cluster argument of
`SmallSetFlip.add_decoder_mem_of_sparse` with a syndrome error.

**Setting.** As in `SmallSetFlip.add_decoder_mem_of_sparse`: a check matrix `H` with columns of
weight at most `Δ`, flips of weight at most `M`, robustness and distance up to weight `W`, a
graph `G` on the qubits in which qubits sharing a check or a flip are adjacent. The data error
`e` is supported in a fault set `Φ` of qubits, and the syndrome error `D` in a fault set `Ψ` of
checks; `Φ` must contain every qubit acted on by a check of `Ψ`. The decoder is run on the
observed syndrome `H e + D`.

**Statement** (`SmallSetFlip.exists_add_decoder_noisy_of_sparse`). If no connected set `C` of at
least `d ≤ W + 1` qubits has `|C| ≤ (1 + M Δ) |C ∩ Φ|`, then the residual `e + D(H e + D)` is
equivalent, modulo the stabilizers `S`, to a vector every qubit of whose support lies in a
connected set `C` with `|C| < d`, `|C| ≤ (1 + M Δ) |C ∩ Φ|`, which is acted on by a check of
`Ψ`. Without syndrome errors (`Ψ = ∅`) the residual is a stabilizer, which is
`add_decoder_mem_of_sparse`.

**The argument.** Let `U` be the union of `Φ` and the supports of the applied flips, and `K` a
connected component of `U`. The observed syndrome next to `K` comes from checks that act on
`K ∩ Φ`: those of `Ψ` by the hypothesis on `Φ`, the others carry the syndrome of `e` restricted
to `K`. So the flips inside `K` have total weight at most `M Δ |K ∩ Φ|`, and `|K| < d` as in the
noiseless case. A component on which no check of `Ψ` acts sees the final syndrome of its own
residual only; if that were nonzero, robustness would give an improving flip, so it is zero and
the residual on `K` is a stabilizer. The residual is the sum of its restrictions to the
components; the clean ones sum to a stabilizer `x`, and `e + D(H e + D) + x` is the sum of the
restrictions to the components touched by `Ψ`.

**Scope restriction (FGL single-shot, deterministic core):** the source's conclusion that the
residual is a local stochastic error of rate controlled by the syndrome noise needs a
percolation bound on the clusters touched by `Ψ`, which is not formalized; here the probability
estimate (`SmallSetFlip.sum_decoder_noisy_fail_le`) bounds only the probability that `Φ` is not
sparse, and the iteration over rounds is not stated. Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, section BE-17.

Source: O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance
with quantum expander codes*, arXiv:1808.03821, §§3.2 and 4; N. P. Breuckmann and
J. N. Eberhardt, *Quantum low-density parity-check codes*, arXiv:2103.06309v2, §5, L724.

## Main statements

* `SmallSetFlip.card_exists_ne_zero_le`: the checks acting on `A` number at most `Δ |A|`.
* `SmallSetFlip.exists_add_decoder_noisy_of_sparse`: the deterministic single-round statement.
* `SmallSetFlip.sum_decoder_noisy_fail_le`: the same with probability at least
  `1 - n / (e D) · (2 e D q)^d / (1 - 2 e D q)` for a local stochastic fault set.
* `CSSCode.exists_ssfDecoder_hgp_noisy_of_sparse`: the statement for the `Z`-errors of quantum
  expander codes.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

omit [Fintype ι] in
/-- The checks acting on a set `A` of qubits number at most `Δ |A|` when every column of `H` has
weight at most `Δ` (FGL, arXiv:1808.03821, §4). -/
theorem card_exists_ne_zero_le (H : Matrix ρ ι F2) {Δ : ℕ}
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ) (A : Finset ι) :
    #{i | (A.filter fun q ↦ H i q ≠ 0).Nonempty} ≤ Δ * #A := by
  classical
  have hsub : (univ.filter fun i ↦ (A.filter fun q ↦ H i q ≠ 0).Nonempty) ⊆
      A.biUnion fun q ↦ univ.filter fun i ↦ H i q ≠ 0 := by
    intro i hi
    obtain ⟨q, hq, hiq⟩ := (filter_nonempty_iff H A i).1 (mem_filter.1 hi).2
    exact mem_biUnion.2 ⟨q, hq, mem_filter.2 ⟨mem_univ _, hiq⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have := Finset.sum_le_card_nsmul A (fun q ↦ #{i | H i q ≠ 0}) Δ fun q _ ↦ hcol q
  simpa [mul_comm] using this

/-- **The small-set-flip decoder on a sparse error with a noisy syndrome** (Fawzi–Grospellier–
Leverrier, arXiv:1808.03821, §4, Theorem 2 with syndrome errors, deterministic part;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §5, L724). Under the hypotheses of
`add_decoder_mem_of_sparse`, let the data error `e` be supported in `Φ` and the syndrome error
`D` in a set `Ψ` of checks, with every qubit acted on by a check of `Ψ` in `Φ`. Then the
residual `e + D(H e + D)` is equivalent modulo `S` to a vector each of whose nonzero qubits lies
in a connected set `C` with `|C| < d` and `|C| ≤ (1 + M Δ) |C ∩ Φ|` on which some check of `Ψ`
acts.

**Scope restriction (FGL single-shot, deterministic core):** see the module docstring and
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, section BE-17. -/
theorem exists_add_decoder_noisy_of_sparse [DecidableEq ι] (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) {c W M Δ d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hdW : d ≤ W + 1) (Φ : Finset ι) (Ψ : Finset ρ)
    (hΨ : ∀ i ∈ Ψ, ∀ q, H i q ≠ 0 → q ∈ Φ)
    (hΦ : ¬ ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ (1 + M * Δ) * (C ∩ Φ).card)
    (e : ι → F2) (he : ∀ q, e q ≠ 0 → q ∈ Φ) (D : ρ → F2) (hD : ∀ i, D i ≠ 0 → i ∈ Ψ) :
    ∃ x ∈ S, ∀ q, (e + decoder H 𝓕 (H *ᵥ e + D) + x) q ≠ 0 →
      ∃ C : Finset ι, q ∈ C ∧ G.IsConnectedFinset C ∧ C.card < d ∧
        C.card ≤ (1 + M * Δ) * (C ∩ Φ).card ∧ ∃ i ∈ Ψ, ∃ q' ∈ C, H i q' ≠ 0 := by
  classical
  set σ := H *ᵥ e + D with hσ
  set l := run H 𝓕 σ with hl
  have hlmem := mem_and_ne_zero_of_mem_run H 𝓕 σ
  rw [← hl] at hlmem
  rw [decoder_eq_sum_run, ← hl]
  set r := e + l.sum with hr
  set U : Finset ι := Φ ∪ univ.filter fun q ↦ ∃ F ∈ l, F q ≠ 0 with hU
  have hFU : ∀ F ∈ l, ∀ q, F q ≠ 0 → q ∈ U := fun F hF q hq ↦
    mem_union_right _ (mem_filter.2 ⟨mem_univ _, F, hF, hq⟩)
  have hrU : ∀ q, r q ≠ 0 → q ∈ U := by
    intro q hq
    by_cases heq : e q = 0
    · rw [hr, Pi.add_apply, heq, zero_add] at hq
      obtain ⟨F, hF, hFq⟩ := exists_mem_of_sum_apply_ne_zero l q hq
      exact hFU F hF q hFq
    · exact mem_union_left _ (he q heq)
  -- closure of a component under sharing a check
  have hclos : ∀ {q₀ q q' : ι} (i : ρ), q ∈ G.compIn U q₀ → q' ∈ U → H i q ≠ 0 →
      H i q' ≠ 0 → q' ∈ G.compIn U q₀ := by
    intro q₀ q q' i hq hq' hi hi'
    by_cases hqq : q = q'
    · exact hqq ▸ hq
    · exact SimpleGraph.compIn_isolated hq hq' (hcheck i q q' hqq hi hi')
  -- the syndrome next to a component sees only the component
  have hloc : ∀ {q₀ : ι} (x : ι → F2), (∀ q, x q ≠ 0 → q ∈ U) → ∀ (i : ρ) (q : ι),
      q ∈ G.compIn U q₀ → H i q ≠ 0 →
      (H *ᵥ x) i = (H *ᵥ restrict (G.compIn U q₀) x) i := by
    intro q₀ x hx i q hq hi
    simp only [mulVec, dotProduct, restrict]
    refine sum_congr rfl fun q' _ ↦ ?_
    by_cases hq' : q' ∈ G.compIn U q₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq')]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq'), mul_zero]
      by_contra h
      exact hq' (hclos i hq (hx q' (right_ne_zero_of_mul h)) hi (left_ne_zero_of_mul h))
  -- every component is small and dense in `Φ`
  have hsmall : ∀ q₀ ∈ U, (G.compIn U q₀).card ≤ (1 + M * Δ) * (G.compIn U q₀ ∩ Φ).card ∧
      (G.compIn U q₀).card < d := by
    intro q₀ hq₀
    set K := G.compIn U q₀ with hK
    have hKU : K ⊆ U := SimpleGraph.compIn_subset G U q₀
    -- a flip meeting `K` lies in `K`
    have hin : ∀ F ∈ l, ∀ q ∈ K, F q ≠ 0 → ∀ q', F q' ≠ 0 → q' ∈ K := by
      intro F hF q hq hFq q' hFq'
      by_cases hqq : q = q'
      · exact hqq ▸ hq
      · exact SimpleGraph.compIn_isolated hq (hFU F hF q' hFq')
          (hflip F (hlmem F hF).1 q q' hqq hFq hFq')
    have hsep : ∀ F ∈ l, (∀ q, F q ≠ 0 → q ∈ K) ∨
        ∀ i, (∃ q ∈ K, H i q ≠ 0) → (H *ᵥ F) i = 0 := by
      intro F hF
      by_cases hm : ∃ q ∈ K, F q ≠ 0
      · obtain ⟨q, hq, hFq⟩ := hm
        exact Or.inl (hin F hF q hq hFq)
      · refine Or.inr fun i ⟨q, hq, hi⟩ ↦ ?_
        simp only [mulVec, dotProduct]
        refine sum_eq_zero fun q' _ ↦ ?_
        by_contra h
        exact hm ⟨q', hclos i hq (hFU F hF q' (right_ne_zero_of_mul h)) hi
          (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩
    have hacc := flipWeightIn_run_le H 𝓕 hM K σ (by rw [← hl]; exact hsep)
    rw [← hl] at hacc
    -- the observed syndrome next to `K` comes from checks acting on `K ∩ Φ`
    have hnear : nearWt H K σ ≤ Δ * (K ∩ Φ).card := by
      have hsub : (univ.filter fun i ↦ σ i ≠ 0 ∧ (K.filter fun q ↦ H i q ≠ 0).Nonempty) ⊆
          univ.filter fun i ↦ ((K ∩ Φ).filter fun q ↦ H i q ≠ 0).Nonempty := by
        intro i hi
        obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
        obtain ⟨q, hq, hiq⟩ := (filter_nonempty_iff H K i).1 h2
        refine mem_filter.2 ⟨mem_univ _, (filter_nonempty_iff H _ i).2 ?_⟩
        by_cases hDi : D i = 0
        · have hHe : (H *ᵥ e) i ≠ 0 := by
            rw [hσ, Pi.add_apply, hDi, add_zero] at h1
            exact h1
          rw [hloc e (fun q hq ↦ mem_union_left _ (he q hq)) i q hq hiq] at hHe
          obtain ⟨q', hq'K, hiq'⟩ := near_of_mulVec_ne_zero H (K := K ∩ Φ)
            (fun q' hq' ↦ by
              simp only [restrict] at hq'
              by_cases hqK : q' ∈ K
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hqK)] at hq'
                exact mem_inter.2 ⟨hqK, he q' hq'⟩
              · exact absurd (ite_eq_right_of_eq_false _ _ (eq_false hqK)) hq') i hHe
          exact ⟨q', hq'K, hiq'⟩
        · exact ⟨q, mem_inter.2 ⟨hq, hΨ i (hD i hDi) q hiq⟩, hiq⟩
      exact (card_le_card hsub).trans (card_exists_ne_zero_le H hcol (K ∩ Φ))
    -- the size of `K`
    have hcard : K.card ≤ (K ∩ Φ).card + flipWeightIn K l := by
      have hsub : K ⊆ (K ∩ Φ) ∪
          univ.filter fun q ↦ ∃ F ∈ l, (∀ q', F q' ≠ 0 → q' ∈ K) ∧ F q ≠ 0 := by
        intro q hq
        rcases mem_union.1 (hKU hq) with hΦ' | hq'
        · exact mem_union_left _ (mem_inter.2 ⟨hq, hΦ'⟩)
        · obtain ⟨F, hF, hFq⟩ := (mem_filter.1 hq').2
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, F, hF, hin F hF q hq hFq, hFq⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_filter_exists_le l _) _))
    have hconn : G.IsConnectedFinset K := SimpleGraph.isConnectedFinset_compIn hq₀
    have hdense : K.card ≤ (1 + M * Δ) * (K ∩ Φ).card := by
      have := Nat.mul_le_mul_left M hnear
      calc K.card ≤ (K ∩ Φ).card + M * (Δ * (K ∩ Φ).card) := by omega
        _ = (1 + M * Δ) * (K ∩ Φ).card := by ring
    refine ⟨hdense, ?_⟩
    by_contra hge
    exact hΦ ⟨K, not_lt.1 hge, hconn, hdense⟩
  -- the final observed syndrome and the stopping condition
  have hstop := le_hammingNorm_add_decoder H 𝓕 σ
  rw [decoder_eq_sum_run, ← hl] at hstop
  have hσf : σ + H *ᵥ l.sum = H *ᵥ r + D := by
    rw [hσ, hr, mulVec_add]
    abel
  rw [hσf] at hstop
  -- a component on which no check of `Ψ` acts carries a residual of zero syndrome
  have hclean : ∀ q₀ ∈ U, (¬ ∃ i ∈ Ψ, ∃ q' ∈ G.compIn U q₀, H i q' ≠ 0) →
      H *ᵥ restrict (G.compIn U q₀) r = 0 := by
    intro q₀ hq₀ hcl
    set K := G.compIn U q₀ with hK
    set rK := restrict K r
    by_contra hrK0
    have hwK : hammingNorm rK ≤ W := by
      have h1 : hammingNorm rK ≤ K.card := hammingNorm_restrict_le_card K r
      have h2 : K.card < d := (hsmall q₀ hq₀).2
      omega
    obtain ⟨F, hF, hF0, hFc⟩ := hrob rK hwK hrK0
    have hpos := hammingNorm_pos_iff.2 hF0
    have hltK : hammingNorm (H *ᵥ rK + H *ᵥ F) < hammingNorm (H *ᵥ rK) := by
      rw [← mulVec_add]
      by_contra hn'
      replace hn' := not_lt.1 hn'
      have := Nat.mul_le_mul_left c hn'
      omega
    have hab : ∀ j, (H *ᵥ rK) j ≠ 0 → (H *ᵥ r + D - H *ᵥ rK) j = 0 := by
      intro j hj
      obtain ⟨q', hq'K, hjq'⟩ := near_of_mulVec_ne_zero H (K := K)
        (fun q' hq' ↦ by
          by_contra hn
          exact hq' (ite_eq_right_of_eq_false _ _ (eq_false hn))) j hj
      have hDj : D j = 0 := by
        by_contra hDj
        exact hcl ⟨j, hD j hDj, q', hq'K, hjq'⟩
      rw [Pi.sub_apply, Pi.add_apply, hloc r hrU j q' hq'K hjq', hDj, add_zero, sub_self]
    have key := hammingNorm_add_add_le (H *ᵥ rK) (H *ᵥ r + D - H *ᵥ rK) (H *ᵥ F) hab
    rw [add_sub_cancel] at key
    have := hstop F hF
    omega
  -- the residual is the sum of its restrictions to the components
  set 𝓚 := U.image (G.compIn U) with h𝓚
  have hsum : r = ∑ K ∈ 𝓚, restrict K r := by
    funext q
    rw [Finset.sum_apply]
    by_cases hqU : q ∈ U
    · rw [sum_eq_single (G.compIn U q)]
      · simp only [restrict]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (SimpleGraph.self_mem_compIn hqU))]
      · intro K hK hne
        obtain ⟨q₀, -, rfl⟩ := mem_image.1 hK
        simp only [restrict]
        refine ite_eq_right_of_eq_false _ _ (eq_false fun hq ↦ hne ?_)
        exact (SimpleGraph.compIn_eq_of_mem hq).symm
      · intro h
        exact absurd (mem_image_of_mem _ hqU) h
    · have hr0 : r q = 0 := by
        by_contra h
        exact hqU (hrU q h)
      rw [hr0]
      refine (sum_eq_zero fun K _ ↦ ?_).symm
      simp only [restrict, hr0, ite_self]
  set P : Finset ι → Prop := fun K ↦ ∃ i ∈ Ψ, ∃ q' ∈ K, H i q' ≠ 0 with hP
  refine ⟨∑ K ∈ 𝓚.filter (fun K ↦ ¬ P K), restrict K r, ?_, ?_⟩
  · refine Submodule.sum_mem S fun K hK ↦ ?_
    obtain ⟨hK𝓚, hKP⟩ := mem_filter.1 hK
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hK𝓚
    refine hdist _ ?_ (hclean q₀ hq₀ hKP)
    have h1 := hammingNorm_restrict_le_card (G.compIn U q₀) r
    have h2 := (hsmall q₀ hq₀).2
    omega
  · intro q hq
    have hsplit := Finset.sum_filter_add_sum_filter_not 𝓚 P fun K ↦ restrict K r
    set A := ∑ K ∈ 𝓚.filter P, restrict K r
    set B := ∑ K ∈ 𝓚.filter (fun K ↦ ¬ P K), restrict K r
    have hres : r + B = A := by
      have hsum' : r = A + B := hsum.trans hsplit.symm
      rw [hsum', add_assoc, F2.vec_add_self, add_zero]
    rw [hres] at hq
    simp only [A, Finset.sum_apply] at hq
    obtain ⟨K, hK, hKq⟩ := exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨hK𝓚, hKP⟩ := mem_filter.1 hK
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hK𝓚
    have hqK : q ∈ G.compIn U q₀ := by
      by_contra hn
      exact hKq (ite_eq_right_of_eq_false _ _ (eq_false hn))
    exact ⟨G.compIn U q₀, hqK, SimpleGraph.isConnectedFinset_compIn hq₀,
      (hsmall q₀ hq₀).2, (hsmall q₀ hq₀).1, hKP⟩

open Classical in
/-- **One noisy round of the small-set-flip decoder against local stochastic noise** (FGL,
arXiv:1808.03821, Theorem 2 with syndrome errors, generic form, the probability that the fault
set is sparse; Breuckmann–Eberhardt, arXiv:2103.06309v2, §5, L724). Under the hypotheses of
`exists_add_decoder_noisy_of_sparse` and of `sum_decoder_fail_le` (`1 ≤ d ≤ W + 1`, `G` of degree
at most `D ≥ 1`, a local stochastic distribution `w` of fault sets of qubits with rate `p`,
`p ≤ q ^ (1 + M Δ)`, `2 e D q < 1`), let `err Φ` be a data error supported in `Φ` and
`synd Φ` a syndrome error whose nonzero checks act only on qubits of `Φ` (a syndrome fault is
charged to the qubits of its check). Then, except with probability at most
`n / (e D) · (2 e D q)^d / (1 - 2 e D q)`, the residual is equivalent modulo `S` to a vector
supported on connected sets `C` with `|C| < d`, `|C| ≤ (1 + M Δ) |C ∩ Φ|`, acted on by a
nonzero check of `synd Φ`.

**Scope restriction (FGL single-shot, deterministic core):** the local stochastic law of the
residual is not derived; see the module docstring and
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, section BE-17. -/
theorem sum_decoder_noisy_fail_le [DecidableEq ι] (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {c W M Δ D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {w : Finset ι → ℝ} {p q : ℝ} (hw : IsLocalStochastic w fun _ ↦ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ (1 + M * Δ)) (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (err : Finset ι → ι → F2) (herr : ∀ Φ q, err Φ q ≠ 0 → q ∈ Φ)
    (synd : Finset ι → ρ → F2) (hsynd : ∀ Φ i, synd Φ i ≠ 0 → ∀ q, H i q ≠ 0 → q ∈ Φ) :
    ∑ Φ with ¬ ∃ x ∈ S, ∀ q,
        (err Φ + decoder H 𝓕 (H *ᵥ err Φ + synd Φ) + x) q ≠ 0 →
        ∃ C : Finset ι, q ∈ C ∧ G.IsConnectedFinset C ∧ C.card < d ∧
          C.card ≤ (1 + M * Δ) * (C ∩ Φ).card ∧ ∃ i, synd Φ i ≠ 0 ∧ ∃ q' ∈ C, H i q' ≠ 0,
      w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q) := by
  refine le_trans ?_ (G.prob_exists_fracFaulty_connected_le (k := 1 + M * Δ) (by omega) hD hD1
    hd1 hw hq0 hpq hr)
  refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ ↦ ?_) fun Φ _ _ ↦ hw.nonneg Φ
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hne
  refine (mem_filter.1 hΦ).2 ?_
  obtain ⟨x, hx, hres⟩ := exists_add_decoder_noisy_of_sparse H 𝓕 S G hcheck hflip hM hcol hrob
    hdist hdW Φ (univ.filter fun i ↦ synd Φ i ≠ 0)
    (fun i hi ↦ hsynd Φ i (mem_filter.1 hi).2) hne (err Φ) (herr Φ) (synd Φ)
    (fun i hi ↦ mem_filter.2 ⟨mem_univ _, hi⟩)
  refine ⟨x, hx, fun q hq ↦ ?_⟩
  obtain ⟨C, hqC, hC, hCd, hCk, i, hi, q', hq', hiq'⟩ := hres q hq
  exact ⟨C, hqC, hC, hCd, hCk, i, (mem_filter.1 hi).2, q', hq', hiq'⟩

end SmallSetFlip

namespace CSSCode

open SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **One noisy round of the small-set-flip decoder of a quantum expander code** (Fawzi–
Grospellier–Leverrier, arXiv:1808.03821, §4, Theorem 2 with syndrome errors, deterministic part,
for the `Z`-errors of the hypergraph product; Breuckmann–Eberhardt, arXiv:2103.06309v2, §5,
L724). Under `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂`, let the data error `e` be supported in a
set `Φ` of qubits and the syndrome error `D` in a set `Ψ` of `X`-checks whose qubits lie in `Φ`.
If no connected set `C` of the adjacency graph `checkGraph` with at least `min(m₁, m₂) + 1`
qubits has `|C| ≤ k |C ∩ Φ|`, `k = 1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂)`, the residual after one round is
equivalent modulo the `Z`-stabilizers to a vector supported on connected sets of fewer than
`min(m₁, m₂) + 1` qubits, of density at least `1 / k` in `Φ`, each acted on by a check of `Ψ`.

**Scope restriction (FGL single-shot, deterministic core):** see the module docstring and
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, section BE-17. -/
theorem exists_ssfDecoder_hgp_noisy_of_sparse {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ₁ δ₂ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂)
    (Φ : Finset ((n₁ × n₂) ⊕ (r₁ × r₂))) (Ψ : Finset (r₁ × n₂))
    (hΨ : ∀ i ∈ Ψ, ∀ q, hgpHX H₁ H₂ i q ≠ 0 → q ∈ Φ)
    (hΦ : ¬ ∃ C : Finset ((n₁ × n₂) ⊕ (r₁ × r₂)), min m₁ m₂ + 1 ≤ C.card ∧
      (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)).IsConnectedFinset C ∧
      C.card ≤ (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) * (C ∩ Φ).card)
    (e : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (he : ∀ q, e q ≠ 0 → q ∈ Φ)
    (D : r₁ × n₂ → F2) (hD : ∀ i, D i ≠ 0 → i ∈ Ψ) :
    ∃ x ∈ (CSSCode.hgp H₁ H₂).C_Z, ∀ q,
      (e + decoder (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (hgpHX H₁ H₂ *ᵥ e + D) + x) q ≠ 0 →
      ∃ C : Finset ((n₁ × n₂) ⊕ (r₁ × r₂)), q ∈ C ∧
        (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂)).IsConnectedFinset C ∧
        C.card < min m₁ m₂ + 1 ∧ C.card ≤ (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) * (C ∩ Φ).card ∧
        ∃ i ∈ Ψ, ∃ q' ∈ C, hgpHX H₁ H₂ i q' ≠ 0 := by
  have hZ := zDistGE_hgp_of_isLTZExpanding hL
  rw [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hZ
  have hcX : (hgpHX H₁ H₂).ColWeightLe (max Δ₁ Δ₂) :=
    colWeightLe_hgpHX (fun j ↦ (hL.col_weight₁ j).le) (fun i ↦ (hL.row_weight₂ i).le)
  exact exists_add_decoder_noisy_of_sparse (hgpHX H₁ H₂) (hgpFlips H₁ H₂)
    (LinearCode.ofGenerator (hgpHZ H₁ H₂)) (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
    (c := 3) (W := min m₁ m₂) (M := Δ₁ + Δ₂) (Δ := max Δ₁ Δ₂) (d := min m₁ m₂ + 1)
    (fun i q q' hne h1 h2 ↦ ⟨hne, Or.inl ⟨i, h1, h2⟩⟩)
    (fun F hF q q' hne h1 h2 ↦ by
      simp only [hgpFlips, mem_filter, mem_univ, true_and] at hF
      obtain ⟨g, hg⟩ := hF
      exact ⟨hne, Or.inr ⟨g, hg q h1, hg q' h2⟩⟩)
    (fun F hF ↦ hammingNorm_le_of_mem_hgpFlips hL.col_weight₁ hL.row_weight₂ hF)
    hcX (exists_flip_hgp hL) (fun ε hε h0 ↦ hZ ε h0 (by omega)) le_rfl Φ Ψ hΨ hΦ e he D hD

end CSSCode
