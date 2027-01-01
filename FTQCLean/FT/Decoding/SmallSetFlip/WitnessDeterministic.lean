/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SmallSetFlip.WitnessComponents

/-!
# The deterministic witness property of one round of small-set-flip

This file proves FGL's Lemma 19 (Fawzi–Grospellier–Leverrier, arXiv:1808.03821v1,
`lem:technical lemma noisy synd`, lines 906–926) in the form `SmallSetFlip.HasWitnessedRounds`
used by `SmallSetFlip.residual_rounds_witnessed`: if the faults of a round are sparse, the
residual left by one round of small-set-flip on a noisy syndrome is equivalent, modulo the
stabilizers, to an error `E_ls` every subset of which has a `c`-witness for the checks with a
syndrome error. The hypotheses are those of `CircuitMemory.IsSSFSector` together with the
stopped-syndrome bound `SmallSetFlip.IsSSFStop` (FGL, Corollary 3), and the conclusion is proved
for the `Z`-errors of the hypergraph product of two expanding check matrices with `δ < 1/16`.

**The argument** (FGL, proof of Lemma 19). Let `r` be the residual and `E` an error of minimal
weighted weight with the syndrome of `r` (FGL's `E_ls`, here minimal for the weights `wt` of
`IsSSFStop`). Let `U` be the union of the faults `Φ`, the supports of the flips applied by the
decoder and the support of `E`, and `K` a connected component of `U`.

* The flips inside `K` have total weight at most `M Δ |K ∩ Φ|` (as in
  `SmallSetFlip.exists_add_decoder_noisy_of_sparse`; FGL, Proposition 13, lines 829–845).
* Swapping `E` for `r` on `K` keeps the syndrome, so minimality gives
  `a |E ∩ K| ≤ b |r ∩ K|` (`SmallSetFlip.wNorm_restrict_le_of_min`; FGL use
  `|E_ls ∩ K| ≤ |(E ⊕ Ê) ∩ K|` with the Hamming weight).
* Hence `a |K| ≤ (a + b)(1 + M Δ) |K ∩ Φ| ≤ a k |K ∩ Φ|` (FGL, Lemma 14, lines 822–827, with the
  factor `(a + b) / a` in place of `2`), so sparsity gives `|K| < d`.
* `E + r` has zero syndrome and its restrictions to the components of `U` have weight below
  `d ≤ W + 1`, so it is a stabilizer: `E` is equivalent to `r`.
* The components of the support of `E` lie inside components of `U`, so they have size at most
  `W`, and `SmallSetFlip.exists_isWitness_of_stopped` (FGL, Lemma 18) gives the witnesses.

The locality of the decoder (FGL, Lemma 12) is not used as an execution statement: the stopping
condition on the final syndrome is transferred to the restrictions directly
(`SmallSetFlip.stopped_restrict`).

**Constants.** FGL obtain `MaxConn_{α₀}` with `α₀` from their Proposition 15; here the density
constant is `k` with `(a + b)(1 + M Δ) ≤ a k`, where `a ≤ wt ≤ b` are the bounds of the weights.
For quantum expander codes `a = min(Δ₁, Δ₂)`, `b = max(Δ₁, Δ₂)`, `M = Δ₁ + Δ₂`,
`Δ = max(Δ₁, Δ₂)`, and `k = (1 + max(Δ₁, Δ₂)) (1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂))` suffices.

## Main statements

* `SmallSetFlip.exists_min_syndrome`: an error of minimal weighted weight in a syndrome class.
* `SmallSetFlip.wNorm_restrict_le_of_min`: minimality on a closed set.
* `SmallSetFlip.mul_card_componentOf_le_of_min`: the density of the components of `U`.
* `SmallSetFlip.mem_of_small_components`: a vector of zero syndrome whose support has only small
  components is a stabilizer.
* `SmallSetFlip.hasWitnessedRounds_of_stop`: FGL Lemma 19 for a sector with the stopped-syndrome
  bound.
* `CSSCode.hasWitnessedRounds_hgp`: FGL Lemma 19 for the `Z`-errors of `CSSCode.hgp H₁ H₂`.
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

omit [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
/-- **An error of minimal weight in a syndrome class** (FGL, arXiv:1808.03821v1, proof of
Lemma 19, line 916: "`E_ls` one of the minimal weight errors whose syndrome is the same than
the syndrome of `E ⊕ Ê`", for the weighted weight `wt`). Such an error is reduced against every
vector of zero syndrome. -/
theorem exists_min_syndrome (H : Matrix ρ ι F2) (wt : ι → ℕ) (r : ι → F2) :
    ∃ E, H *ᵥ E = H *ᵥ r ∧ ∀ x, H *ᵥ x = 0 → wNorm wt E ≤ wNorm wt (E + x) := by
  classical
  obtain ⟨E, hE, hmin⟩ := exists_min_image
    (univ.filter fun e : ι → F2 ↦ H *ᵥ e = H *ᵥ r) (wNorm wt)
    ⟨r, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have hE' := (mem_filter.1 hE).2
  refine ⟨E, hE', fun x hx ↦ hmin _ (mem_filter.2 ⟨mem_univ _, ?_⟩)⟩
  rw [mulVec_add, hx, add_zero, hE']

omit [Fintype ρ] [DecidableEq ρ] in
/-- **Minimality on a closed set** (FGL, arXiv:1808.03821v1, proof of Lemma 19, line 918:
`|E_ls ∩ K| ≤ |(E ⊕ Ê) ∩ K|`). If `E` has minimal weighted weight in the syndrome class of `r`,
both are supported in `Z`, and `K` is closed in `Z` under sharing a check, then the weighted
weight of `E` on `K` is at most that of `r` on `K`: replacing `E` by `r` on `K` adds the vector
`(E + r)|_K`, which has zero syndrome. -/
theorem wNorm_restrict_le_of_min {H : Matrix ρ ι F2} {wt : ι → ℕ} {Z K : Finset ι}
    (hK : IsCheckClosed H Z K) {E r : ι → F2} (hE : ∀ q, E q ≠ 0 → q ∈ Z)
    (hr : ∀ q, r q ≠ 0 → q ∈ Z) (hsyn : H *ᵥ E = H *ᵥ r)
    (hmin : ∀ x, H *ᵥ x = 0 → wNorm wt E ≤ wNorm wt (E + x)) :
    wNorm wt (F2.restrict K E) ≤ wNorm wt (F2.restrict K r) := by
  have hEr : ∀ q, (E + r) q ≠ 0 → q ∈ Z := by
    intro q hq
    by_cases hEq : E q = 0
    · rw [Pi.add_apply, hEq, zero_add] at hq
      exact hr q hq
    · exact hE q hEq
  have hx0 : H *ᵥ F2.restrict K (E + r) = 0 :=
    mulVec_restrict_eq_zero hK hEr (by rw [mulVec_add, hsyn, F2.vec_add_self])
  have h1 := hmin _ hx0
  have h2 : wNorm wt E + wNorm wt (F2.restrict K r) =
      wNorm wt (E + F2.restrict K (E + r)) + wNorm wt (F2.restrict K E) := by
    simp only [wNorm, ← sum_add_distrib]
    refine sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q ∈ K
    · simp only [F2.restrict, hq, ↓reduceIte, Pi.add_apply]
      rw [← add_assoc, F2.add_self, zero_add, add_comm]
    · simp only [F2.restrict, hq, ↓reduceIte, Pi.add_apply, add_zero]
  omega

omit [DecidableEq ρ] in
/-- **The components of the execution support with the minimal representative are dense in the
faults** (FGL, arXiv:1808.03821v1, Proposition 15 (`linear number of flips synd error`),
lines 829–845, with Lemma 14 (`lem:cup alpha subset`), lines 822–827, as used in the proof of
Lemma 19, lines 916–919). Let the decoder run on `H X + u` with `X` supported in `Φ` and every
qubit of a check with a syndrome error in `Φ`; let `E` have minimal weighted weight (weights
between `a` and `b`) in the syndrome class of the residual `r = X + D(H X + u)`, and let `U`
be the union of `Φ`, the supports of the applied flips and the support of `E`. Then every
connected component `K` of `U` satisfies `a |K| ≤ (a + b)(1 + M Δ) |K ∩ Φ|`. -/
theorem mul_card_componentOf_le_of_min (H : Matrix ρ ι F2) (𝓕 : Finset (ι → F2)) (G : SimpleGraph ι)
    {wt : ι → ℕ} {a b M Δ : ℕ} (hlo : ∀ q, a ≤ wt q) (hhi : ∀ q, wt q ≤ b)
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M) (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (Φ : Finset ι) (X : ι → F2) (u : ρ → F2) (hX : ∀ q, X q ≠ 0 → q ∈ Φ)
    (hu : syndQubits H u ⊆ Φ) (E : ι → F2)
    (hsyn : H *ᵥ E = H *ᵥ (X + decoder H 𝓕 (H *ᵥ X + u)))
    (hmin : ∀ x, H *ᵥ x = 0 → wNorm wt E ≤ wNorm wt (E + x)) (U : Finset ι) (hΦU : Φ ⊆ U)
    (hlU : ∀ F ∈ run H 𝓕 (H *ᵥ X + u), ∀ q, F q ≠ 0 → q ∈ U) (hEU : ∀ q, E q ≠ 0 → q ∈ U)
    (hUsub : ∀ q ∈ U, q ∈ Φ ∨ (∃ F ∈ run H 𝓕 (H *ᵥ X + u), F q ≠ 0) ∨ E q ≠ 0) (q₀ : ι) :
    a * (G.componentOf U q₀).card ≤ (a + b) * (1 + M * Δ) * (G.componentOf U q₀ ∩ Φ).card := by
  set σ := H *ᵥ X + u with hσ
  set l := run H 𝓕 σ with hl
  have hlmem : ∀ F ∈ l, F ∈ 𝓕 ∧ F ≠ 0 := mem_and_ne_zero_of_mem_run H 𝓕 σ
  set K := G.componentOf U q₀ with hK
  have hKcl : IsCheckClosed H U K := isCheckClosed_componentOf H G hcheck U q₀
  -- a flip meeting `K` lies in `K`
  have hin : ∀ F ∈ l, ∀ q ∈ K, F q ≠ 0 → ∀ q', F q' ≠ 0 → q' ∈ K := by
    intro F hF q hq hFq q' hFq'
    by_cases hqq : q = q'
    · exact hqq ▸ hq
    · exact SimpleGraph.mem_componentOf_of_adj hq (hlU F hF q' hFq')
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
      exact hm ⟨q', hKcl.2 i q hq q' (hlU F hF q' (right_ne_zero_of_mul h)) hi
        (left_ne_zero_of_mul h), right_ne_zero_of_mul h⟩
  have hacc : flipWeightIn K l ≤ M * nearWt H K σ := flipWeightIn_run_le H 𝓕 hM K σ hsep
  -- the observed syndrome next to `K` comes from checks acting on `K ∩ Φ`
  have hnear : nearWt H K σ ≤ Δ * (K ∩ Φ).card := by
    have hsub : (univ.filter fun i ↦ σ i ≠ 0 ∧ (K.filter fun q ↦ H i q ≠ 0).Nonempty) ⊆
        univ.filter fun i ↦ ((K ∩ Φ).filter fun q ↦ H i q ≠ 0).Nonempty := by
      intro i hi
      obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
      obtain ⟨q, hq, hiq⟩ := (filter_nonempty_iff H K i).1 h2
      refine mem_filter.2 ⟨mem_univ _, (filter_nonempty_iff H _ i).2 ?_⟩
      by_cases hui : u i = 0
      · have hHX : (H *ᵥ X) i ≠ 0 := by
          rw [hσ, Pi.add_apply, hui, add_zero] at h1
          exact h1
        rw [← mulVec_restrict_apply_of_exists hKcl (fun q hq ↦ hΦU (hX q hq)) ⟨q, hq, hiq⟩]
          at hHX
        obtain ⟨q', hq'K, hiq'⟩ := near_of_mulVec_ne_zero H (K := K ∩ Φ)
          (fun q' hq' ↦ by
            simp only [F2.restrict] at hq'
            by_cases hqK : q' ∈ K
            · rw [ite_eq_left hqK] at hq'
              exact mem_inter.2 ⟨hqK, hX q' hq'⟩
            · exact absurd (ite_eq_right hqK) hq') i hHX
        exact ⟨q', hq'K, hiq'⟩
      · exact ⟨q, mem_inter.2 ⟨hq, hu (mem_syndQubits.2 ⟨i, hui, hiq⟩)⟩, hiq⟩
    exact (card_le_card hsub).trans (card_exists_ne_zero_le H hcol (K ∩ Φ))
  -- the qubits of the flips inside `K`
  set fl := univ.filter fun q ↦ ∃ F ∈ l, (∀ q', F q' ≠ 0 → q' ∈ K) ∧ F q ≠ 0 with hfl
  have hflc : fl.card ≤ flipWeightIn K l := card_filter_exists_le l _
  have hflK : ∀ q ∈ K, ∀ F ∈ l, F q ≠ 0 → q ∈ fl := fun q hq F hF hFq ↦
    mem_filter.2 ⟨mem_univ _, F, hF, hin F hF q hq hFq, hFq⟩
  -- the residual on `K`
  set r := X + decoder H 𝓕 σ with hr
  have hrU : ∀ q, r q ≠ 0 → q ∈ U := by
    intro q hq
    by_cases hXq : X q = 0
    · rw [hr, Pi.add_apply, hXq, zero_add, decoder_eq_sum_run] at hq
      obtain ⟨F, hF, hFq⟩ := exists_mem_of_sum_apply_ne_zero _ q hq
      exact hlU F hF q hFq
    · exact hΦU (hX q hXq)
  have hrK : hammingNorm (F2.restrict K r) ≤ (K ∩ Φ).card + fl.card := by
    rw [← F2.card_support]
    refine (card_le_card fun q hq ↦ ?_).trans (card_union_le _ _)
    have hq' := F2.mem_support.1 hq
    simp only [F2.restrict] at hq'
    by_cases hqK : q ∈ K
    · rw [ite_eq_left hqK] at hq'
      by_cases hXq : X q = 0
      · rw [hr, Pi.add_apply, hXq, zero_add, decoder_eq_sum_run] at hq'
        obtain ⟨F, hF, hFq⟩ := exists_mem_of_sum_apply_ne_zero _ q hq'
        exact mem_union_right _ (hflK q hqK F hF hFq)
      · exact mem_union_left _ (mem_inter.2 ⟨hqK, hX q hXq⟩)
    · exact absurd (ite_eq_right hqK) hq'
  -- the size of `K`
  have hKc : K.card ≤ (K ∩ Φ).card + fl.card + hammingNorm (F2.restrict K E) := by
    rw [← F2.card_support (F2.restrict K E)]
    refine (card_le_card fun q hq ↦ ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rcases hUsub q (hKcl.1 hq) with hΦq | ⟨F, hF, hFq⟩ | hEq
    · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hq, hΦq⟩))
    · exact mem_union_left _ (mem_union_right _ (hflK q hq F hF hFq))
    · refine mem_union_right _ (F2.mem_support.2 ?_)
      simp only [F2.restrict]
      rwa [ite_eq_left hq]
  have hmK := wNorm_restrict_le_of_min hKcl hEU hrU hsyn hmin
  have he : a * hammingNorm (F2.restrict K E) ≤ b * ((K ∩ Φ).card + fl.card) :=
    (mul_hammingNorm_le_wNorm hlo _).trans (hmK.trans
      ((wNorm_le_mul_hammingNorm hhi _).trans (Nat.mul_le_mul_left b hrK)))
  have hf : fl.card ≤ M * (Δ * (K ∩ Φ).card) :=
    hflc.trans (hacc.trans (Nat.mul_le_mul_left M hnear))
  calc a * K.card ≤ a * ((K ∩ Φ).card + fl.card + hammingNorm (F2.restrict K E)) :=
        Nat.mul_le_mul_left a hKc
    _ = a * ((K ∩ Φ).card + fl.card) + a * hammingNorm (F2.restrict K E) := by ring
    _ ≤ a * ((K ∩ Φ).card + fl.card) + b * ((K ∩ Φ).card + fl.card) :=
        Nat.add_le_add_left he _
    _ = (a + b) * ((K ∩ Φ).card + fl.card) := by ring
    _ ≤ (a + b) * ((K ∩ Φ).card + M * (Δ * (K ∩ Φ).card)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hf _)
    _ = (a + b) * (1 + M * Δ) * (K ∩ Φ).card := by ring

omit [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
/-- **A vector of zero syndrome with small components is a stabilizer** (FGL,
arXiv:1808.03821v1, proof of Lemma 19, lines 919–920: "the weight of `E ⊕ Ê ⊕ E_ls` is smaller
than the minimal distance"). If `z` has zero syndrome and is supported in `Z`, and every
component of `Z` in a graph joining the qubits of each check has at most `W` qubits, then `z`
lies in `S` as soon as every vector of weight at most `W` and zero syndrome does: its
restrictions to the components have zero syndrome. -/
theorem mem_of_small_components (H : Matrix ρ ι F2) (S : Submodule F2 (ι → F2))
    (G : SimpleGraph ι) {W : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S) (Z : Finset ι)
    (hZ : ∀ q ∈ Z, (G.componentOf Z q).card ≤ W) {z : ι → F2} (hz : ∀ q, z q ≠ 0 → q ∈ Z)
    (h0 : H *ᵥ z = 0) : z ∈ S := by
  classical
  set 𝓚 := Z.image (G.componentOf Z) with h𝓚
  have hsum : z = ∑ K ∈ 𝓚, F2.restrict K z := by
    funext q
    rw [Finset.sum_apply]
    by_cases hqZ : q ∈ Z
    · rw [sum_eq_single (G.componentOf Z q)]
      · simp only [F2.restrict]
        rw [ite_eq_left (SimpleGraph.self_mem_componentOf hqZ)]
      · intro K hK hne
        obtain ⟨q₀, -, rfl⟩ := mem_image.1 hK
        simp only [F2.restrict]
        exact ite_eq_right fun hq ↦ hne (SimpleGraph.componentOf_eq_of_mem hq).symm
      · intro h
        exact absurd (mem_image_of_mem _ hqZ) h
    · have hz0 : z q = 0 := by
        by_contra h
        exact hqZ (hz q h)
      rw [hz0]
      refine (sum_eq_zero fun K _ ↦ ?_).symm
      simp only [F2.restrict, hz0, ite_self]
  rw [hsum]
  refine Submodule.sum_mem S fun K hK ↦ ?_
  obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hK
  exact hdist _ ((hammingNorm_restrict_le_card _ z).trans (hZ q₀ hq₀))
    (mulVec_restrict_eq_zero (isCheckClosed_componentOf H G hcheck Z q₀) hz h0)

/-- **The deterministic witness property of one round** (FGL, arXiv:1808.03821v1, Lemma 19
(`lem:technical lemma noisy synd`), lines 906–926). A small-set-flip sector
(`CircuitMemory.IsSSFSector`, with flips of weight at most `M`, columns of weight at most `Δ`
and distance up to weight `W`) that satisfies the stopped-syndrome bound
`IsSSFStop H 𝓕 wt W a b c₀` (FGL, Corollary 3) has witnessed rounds,
`HasWitnessedRounds H 𝓕 S G k d c`, whenever `(a + b)(1 + M Δ) ≤ a k`, `d ≤ W + 1` and
`c₀ ≤ a c`. The witnessed representative of the residual is an error of minimal weighted weight
in its syndrome class (FGL's `E_ls`). -/
theorem hasWitnessedRounds_of_stop {H : Matrix ρ ι F2} {𝓕 : Finset (ι → F2)}
    {S : Submodule F2 (ι → F2)} {G : SimpleGraph ι} [DecidableRel G.Adj]
    {c' W M Δ D V' : ℕ} (hH : CircuitMemory.IsSSFSector H 𝓕 S G c' W M Δ D V')
    {wt : ι → ℕ} {a b c₀ k d c : ℕ} (hst : IsSSFStop H 𝓕 wt W a b c₀)
    (hk : (a + b) * (1 + M * Δ) ≤ a * k) (hdW : d ≤ W + 1) (hc : c₀ ≤ a * c) :
    HasWitnessedRounds H 𝓕 S G k d c := by
  intro Φ X u hΦ hX hu
  set σ := H *ᵥ X + u with hσ
  set r := X + decoder H 𝓕 σ with hr
  obtain ⟨E, hsyn, hmin⟩ := exists_min_syndrome H wt r
  set U : Finset ι := Φ ∪ (univ.filter fun q ↦ ∃ F ∈ run H 𝓕 σ, F q ≠ 0) ∪ F2.support E
    with hU
  have hΦU : Φ ⊆ U := fun q hq ↦ mem_union_left _ (mem_union_left _ hq)
  have hlU : ∀ F ∈ run H 𝓕 σ, ∀ q, F q ≠ 0 → q ∈ U := fun F hF q hq ↦
    mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, F, hF, hq⟩))
  have hEU : ∀ q, E q ≠ 0 → q ∈ U := fun q hq ↦ mem_union_right _ (F2.mem_support.2 hq)
  have hUsub : ∀ q ∈ U, q ∈ Φ ∨ (∃ F ∈ run H 𝓕 σ, F q ≠ 0) ∨ E q ≠ 0 := by
    intro q hq
    rcases mem_union.1 hq with h | h
    · rcases mem_union.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (mem_filter.1 h).2)
    · exact Or.inr (Or.inr (F2.mem_support.1 h))
  have hrU : ∀ q, r q ≠ 0 → q ∈ U := by
    intro q hq
    by_cases hXq : X q = 0
    · rw [hr, Pi.add_apply, hXq, zero_add, decoder_eq_sum_run] at hq
      obtain ⟨F, hF, hFq⟩ := exists_mem_of_sum_apply_ne_zero _ q hq
      exact hlU F hF q hFq
    · exact hΦU (hX q hXq)
  -- every component of `U` is small (FGL, Proposition 15 and Lemma 14)
  have hsmall : ∀ q₀ ∈ U, (G.componentOf U q₀).card < d := by
    intro q₀ hq₀
    have h1 := mul_card_componentOf_le_of_min H 𝓕 G hst.lo hst.hi hH.check hH.flip hH.flip_le
      hH.col Φ X u hX hu E hsyn hmin U hΦU hlU hEU hUsub q₀
    have hdense : (G.componentOf U q₀).card ≤ k * (G.componentOf U q₀ ∩ Φ).card := by
      refine Nat.le_of_mul_le_mul_left ?_ hst.pos
      calc a * (G.componentOf U q₀).card
          ≤ (a + b) * (1 + M * Δ) * (G.componentOf U q₀ ∩ Φ).card := h1
        _ ≤ a * k * (G.componentOf U q₀ ∩ Φ).card := Nat.mul_le_mul_right _ hk
        _ = a * (k * (G.componentOf U q₀ ∩ Φ).card) := by ring
    by_contra hge
    exact hΦ ⟨_, not_lt.1 hge, SimpleGraph.isConnectedFinset_componentOf hq₀, hdense⟩
  -- the final syndrome `H E + u` is stopped
  have hstop : ∀ F ∈ 𝓕, hammingNorm (H *ᵥ E + u) ≤ hammingNorm (H *ᵥ E + u + H *ᵥ F) := by
    have h := le_hammingNorm_add_decoder H 𝓕 σ
    have heq : σ + H *ᵥ decoder H 𝓕 σ = H *ᵥ E + u := by
      rw [hsyn, hr, hσ, mulVec_add]
      abel
    rwa [heq] at h
  refine ⟨E + r, ?_, ?_⟩
  · -- `E` is equivalent to the residual
    refine mem_of_small_components H S G hH.check hH.dist U (fun q hq ↦ ?_) (z := E + r)
      (fun q hq ↦ ?_) ?_
    · have := hsmall q hq
      omega
    · by_cases hEq : E q = 0
      · rw [Pi.add_apply, hEq, zero_add] at hq
        exact hrU q hq
      · exact hEU q hEq
    · rw [mulVec_add, hsyn, F2.vec_add_self]
  · -- every subset of the support of `E` has a witness (FGL, Lemma 18)
    have hrE : r + (E + r) = E := by
      rw [add_comm E r, ← add_assoc, F2.vec_add_self, zero_add]
    rw [hrE]
    intro A hA
    refine exists_isWitness_of_stopped hst hc G hH.check (fun q hq ↦ ?_) hmin u hstop hA
    have hsub : G.componentOf (F2.support E) q ⊆ G.componentOf U q :=
      SimpleGraph.subset_componentOf_of_isConnectedFinset
        ((SimpleGraph.componentOf_subset _ _ q).trans fun q' hq' ↦ hEU q' (F2.mem_support.1 hq'))
        (SimpleGraph.isConnectedFinset_componentOf hq) (SimpleGraph.self_mem_componentOf hq)
    have := (card_le_card hsub).trans_lt (hsmall q (hEU q (F2.mem_support.1 hq)))
    omega

end SmallSetFlip

namespace CSSCode

open CircuitMemory SmallSetFlip

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **The deterministic witness property for quantum expander codes** (FGL, arXiv:1808.03821v1,
Lemma 19 (`lem:technical lemma noisy synd`), lines 906–926, for the `Z`-errors, with `δ < 1/16`
as in their Corollary 3). Under `IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ` with `0 ≤ δ`, rows of `H₁`
of weight at most `w₁ ≥ 1` and columns of `H₂` of weight at most `w₂`, one round of
small-set-flip on the `X`-syndrome of `CSSCode.hgp H₁ H₂` has witnessed residuals for every
`c` with `4 ≤ (1 - 16 δ) c` and every radius `d ≤ min(m₁, m₂) + 1`, with the density constant
`k = (1 + max(Δ₁, Δ₂)) (1 + (Δ₁ + Δ₂) max(Δ₁, Δ₂))` on the adjacency graph of the code. -/
theorem hasWitnessedRounds_hgp {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {Δ₁ Δ₂ m₁ m₂ : ℕ} {δ : ℝ} (hL : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ δ) (hδ0 : 0 ≤ δ)
    {w₁ w₂ : ℕ} (hw₁ : H₁.RowWeightLe w₁) (hw₂ : H₂.ColWeightLe w₂) (hw₁0 : 1 ≤ w₁)
    {c d : ℕ} (hc : 4 ≤ (1 - 16 * δ) * c) (hdm : d ≤ min m₁ m₂ + 1) :
    HasWitnessedRounds (hgpHX H₁ H₂) (hgpFlips H₁ H₂) (CSSCode.hgp H₁ H₂).C_Z
      (checkGraph (hgpHX H₁ H₂) (hgpHZ H₁ H₂))
      ((1 + max Δ₁ Δ₂) * (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) d c := by
  classical
  have hpos : 0 < min Δ₁ Δ₂ := lt_min hL.pos₁ hL.pos₂
  refine hasWitnessedRounds_of_stop (isSSFSector_hgpZ hL hw₁ hw₂ hw₁0)
    (isSSFStop_hgp hL hδ0 hc) ?_ hdm (Nat.le_mul_of_pos_left c hpos)
  have h1 : min Δ₁ Δ₂ + max Δ₁ Δ₂ ≤ min Δ₁ Δ₂ * (1 + max Δ₁ Δ₂) := by
    have := Nat.le_mul_of_pos_left (max Δ₁ Δ₂) hpos
    rw [mul_add, mul_one]
    omega
  calc (min Δ₁ Δ₂ + max Δ₁ Δ₂) * (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)
      ≤ min Δ₁ Δ₂ * (1 + max Δ₁ Δ₂) * (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂) :=
        Nat.mul_le_mul_right _ h1
    _ = min Δ₁ Δ₂ * ((1 + max Δ₁ Δ₂) * (1 + (Δ₁ + Δ₂) * max Δ₁ Δ₂)) := by ring

end CSSCode
