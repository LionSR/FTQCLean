/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SmallSetFlipStop
import FTQCLean.FT.Decoding.SSFWitnessRounds

/-!
# Witnesses from the components of a reduced residual

Fawzi, Grospellier and Leverrier construct witnesses for the subsets of a reduced residual
error from its connected components (FGL, arXiv:1808.03821v1, Lemma 18
(`lem:technical lemma noisy synd component`), lines 887–904): for `S ⊆ E_R`, the union `W` of the
components of `E_R` meeting `S` lies in `𝓜(S)`, and the decoder makes no flip on the input
`(E_R ∩ W, D ∩ Γ_X(W))`, so their Corollary 3 gives `|W| ≤ c₀ |D ∩ Γ_X(W)|`.

This file proves that statement from the stopped-syndrome bound `SmallSetFlip.IsSSFStop`, for an
arbitrary check matrix, family of flips and graph `G` in which qubits sharing a check are
adjacent. The locality of the decoder (FGL, Lemma 12 (`lem:local`), lines 806–809) enters only
through the stopping condition: if `C` is closed under sharing a check inside the support of
`E`, the syndrome `H (E|_C) + u|_{Γ(C)}` agrees with `H E + u` on the checks acting on `C` and
vanishes elsewhere, so a flip that lowers it would lower `H E + u`
(`SmallSetFlip.stopped_restrict`). The bound is applied to each component of the support of `E`
separately, and the sets of checks acting on distinct components are disjoint.

## Main definitions

* `SmallSetFlip.IsCheckClosed H Z K`: `K ⊆ Z` contains every qubit of `Z` that shares a check
  with a qubit of `K`.

## Main statements

* `SmallSetFlip.mulVec_restrict_apply_of_exists`, `SmallSetFlip.mulVec_restrict_eq_zero`: the
  syndrome of a restriction to a closed set.
* `SmallSetFlip.stopped_restrict`: restricting a stopped syndrome to a closed set.
* `SmallSetFlip.card_le_of_stopped_component`: `a |C| ≤ c₀ |D ∩ Γ(C)|` for a closed set `C` of
  the support of a reduced error with a stopped syndrome.
* `SmallSetFlip.exists_isWitness_of_stopped`: every subset of the support of such an error has a
  `c`-witness (FGL Lemma 18).
-/

open Finset Matrix

namespace SmallSetFlip

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
/-- A check acts on a set of qubits exactly when it acts on one of them. -/
theorem mem_checksOn {H : Matrix ρ ι F2} {K : Finset ι} {i : ρ} :
    i ∈ checksOn H K ↔ ∃ q ∈ K, H i q ≠ 0 := by
  simp only [checksOn, mem_filter, mem_univ, true_and]
  exact filter_nonempty_iff H K i

omit [Fintype ι] [DecidableEq ι] [DecidableEq ρ] in
/-- A check has a syndrome error exactly when its bit of `u` is nonzero. -/
theorem mem_errChecks {u : ρ → F2} {i : ρ} : i ∈ errChecks u ↔ u i ≠ 0 := by
  simp [errChecks]

/-- `K ⊆ Z` is **closed in `Z` under sharing a check**: a qubit of `Z` sharing a check of `H`
with a qubit of `K` lies in `K`. A connected component of `Z` in a graph joining the qubits of
each check is closed (`isCheckClosed_compIn`); this is the separation hypothesis of the locality
of small-set-flip (FGL, arXiv:1808.03821v1, Lemma 12 (`lem:local`), lines 806–809:
`Γ(K) ∩ Γ(U \ K) = ∅`). -/
def IsCheckClosed (H : Matrix ρ ι F2) (Z K : Finset ι) : Prop :=
  K ⊆ Z ∧ ∀ i, ∀ q ∈ K, ∀ q' ∈ Z, H i q ≠ 0 → H i q' ≠ 0 → q' ∈ K

omit [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] in
/-- A connected component of `Z` is closed in `Z` under sharing a check, in a graph joining the
qubits of each check. -/
theorem isCheckClosed_compIn (H : Matrix ρ ι F2) (G : SimpleGraph ι)
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q') (Z : Finset ι) (q₀ : ι) :
    IsCheckClosed H Z (G.compIn Z q₀) := by
  refine ⟨G.compIn_subset Z q₀, fun i q hq q' hq' hi hi' ↦ ?_⟩
  by_cases hqq : q = q'
  · exact hqq ▸ hq
  · exact SimpleGraph.compIn_isolated hq hq' (hcheck i q q' hqq hi hi')

omit [Fintype ρ] [DecidableEq ρ] in
/-- On a check acting on a closed set `K`, the syndrome of the restriction to `K` of a vector
supported in `Z` is the syndrome of the vector (FGL, arXiv:1808.03821v1, proof of Lemma 12). -/
theorem mulVec_restrict_apply_of_exists {H : Matrix ρ ι F2} {Z K : Finset ι}
    (hK : IsCheckClosed H Z K) {x : ι → F2} (hx : ∀ q, x q ≠ 0 → q ∈ Z) {i : ρ}
    (hi : ∃ q ∈ K, H i q ≠ 0) : (H *ᵥ restrict K x) i = (H *ᵥ x) i := by
  obtain ⟨q, hq, hiq⟩ := hi
  simp only [mulVec, dotProduct, restrict]
  refine (sum_congr rfl fun q' _ ↦ ?_).symm
  by_cases hq' : q' ∈ K
  · rw [ite_eq_left hq']
  · rw [ite_eq_right hq', mul_zero]
    by_contra h
    exact hq' (hK.2 i q hq q' (hx q' (right_ne_zero_of_mul h)) hiq (left_ne_zero_of_mul h))

omit [Fintype ρ] [DecidableEq ρ] in
/-- The syndrome of a restriction to `K` vanishes on the checks not acting on `K`. -/
theorem mulVec_restrict_apply_of_not_exists (H : Matrix ρ ι F2) (K : Finset ι) (x : ι → F2)
    {i : ρ} (hi : ¬ ∃ q ∈ K, H i q ≠ 0) : (H *ᵥ restrict K x) i = 0 := by
  simp only [mulVec, dotProduct, restrict]
  refine sum_eq_zero fun q _ ↦ ?_
  by_cases hq : q ∈ K
  · rw [ite_eq_left hq]
    have hHq : H i q = 0 := by
      by_contra h
      exact hi ⟨q, hq, h⟩
    rw [hHq, zero_mul]
  · rw [ite_eq_right hq, mul_zero]

omit [Fintype ρ] [DecidableEq ρ] in
/-- The restriction to a closed set `K` of a vector of zero syndrome supported in `Z` has zero
syndrome. -/
theorem mulVec_restrict_eq_zero {H : Matrix ρ ι F2} {Z K : Finset ι} (hK : IsCheckClosed H Z K)
    {x : ι → F2} (hx : ∀ q, x q ≠ 0 → q ∈ Z) (h0 : H *ᵥ x = 0) : H *ᵥ restrict K x = 0 := by
  funext i
  by_cases hi : ∃ q ∈ K, H i q ≠ 0
  · rw [mulVec_restrict_apply_of_exists hK hx hi, h0]
  · rw [mulVec_restrict_apply_of_not_exists H K x hi]
    rfl

/-- **Restricting a stopped syndrome to a closed set** (FGL, arXiv:1808.03821v1, Lemma 12
(`lem:local`), lines 806–809, in the form used in the proof of Lemma 18, lines 896–897: no flip
is done on the input `(E ∩ W, D ∩ Γ_X(W))`). If `E` is supported in `Z`, `K` is closed in `Z`,
and no flip of `𝓕` lowers the weight of `H E + u`, then no flip lowers the weight of
`H (E|_K) + u|_{Γ(K)}`, where `u|_{Γ(K)}` keeps the syndrome errors on the checks acting on
`K`. -/
theorem stopped_restrict {H : Matrix ρ ι F2} {𝓕 : Finset (ι → F2)} {Z K : Finset ι}
    (hK : IsCheckClosed H Z K) {E : ι → F2} (hE : ∀ q, E q ≠ 0 → q ∈ Z) (u : ρ → F2)
    (hstop : ∀ F ∈ 𝓕, hammingNorm (H *ᵥ E + u) ≤ hammingNorm (H *ᵥ E + u + H *ᵥ F)) :
    ∀ F ∈ 𝓕, hammingNorm (H *ᵥ restrict K E + F2.indicator (errChecks u ∩ checksOn H K)) ≤
      hammingNorm (H *ᵥ restrict K E + F2.indicator (errChecks u ∩ checksOn H K) + H *ᵥ F) := by
  intro F hF
  set a := H *ᵥ restrict K E + F2.indicator (errChecks u ∩ checksOn H K) with ha
  set s := H *ᵥ E + u with hs
  have hab : ∀ i, a i ≠ 0 → (s - a) i = 0 := by
    intro i hi
    have hiK : i ∈ checksOn H K := by
      by_contra hn
      apply hi
      rw [ha, Pi.add_apply, mulVec_restrict_apply_of_not_exists H K E (mt mem_checksOn.2 hn),
        F2.indicator_apply,
        ite_eq_right fun h ↦ hn (mem_inter.1 h).2, add_zero]
    have h1 := mulVec_restrict_apply_of_exists hK hE (mem_checksOn.1 hiK)
    have h2 : F2.indicator (errChecks u ∩ checksOn H K) i = u i := by
      rw [F2.indicator_apply]
      by_cases hu : u i = 0
      · rw [hu, ite_eq_right fun h ↦ (mem_errChecks.1 (mem_inter.1 h).1) hu]
      · rw [ite_eq_left (mem_inter.2 ⟨mem_errChecks.2 hu, hiK⟩), F2.eq_one_of_ne_zero hu]
    rw [Pi.sub_apply, ha, hs, Pi.add_apply, Pi.add_apply, h1, h2, sub_self]
  have key := hammingNorm_add_add_le a (s - a) (H *ᵥ F) hab
  rw [add_sub_cancel] at key
  have := hstop F hF
  omega

omit [DecidableEq ι] in
/-- **One closed set of a reduced residual** (FGL, arXiv:1808.03821v1, Lemma 18
(`lem:technical lemma noisy synd component`), lines 887–904, for one closed set). Let `E` be
reduced for the weighted weight `wt` against every vector of zero syndrome, with no flip of `𝓕`
lowering the weight of `H E + u`, and let `C` be closed in the support of `E` under sharing a
check, with `|C| ≤ W`. Under the stopped-syndrome bound `IsSSFStop H 𝓕 wt W a b c₀`,
`a |C| ≤ c₀ |Y ∩ Γ(C)|`, where `Y` is the set of checks with a syndrome error and `Γ(C)` the
checks acting on `C`. -/
theorem card_le_of_stopped_component {H : Matrix ρ ι F2} {𝓕 : Finset (ι → F2)} {wt : ι → ℕ}
    {W a b c₀ : ℕ} (hst : IsSSFStop H 𝓕 wt W a b c₀) {E : ι → F2} {C : Finset ι}
    (hC : IsCheckClosed H (F2.support E) C) (hCW : C.card ≤ W)
    (hred : ∀ x, H *ᵥ x = 0 → wNorm wt E ≤ wNorm wt (E + x)) (u : ρ → F2)
    (hstop : ∀ F ∈ 𝓕, hammingNorm (H *ᵥ E + u) ≤ hammingNorm (H *ᵥ E + u + H *ᵥ F)) :
    a * C.card ≤ c₀ * (errChecks u ∩ checksOn H C).card := by
  classical
  have hsupp : F2.support (restrict C E) = C := by
    ext q
    rw [F2.mem_support]
    simp only [restrict]
    by_cases hq : q ∈ C
    · rw [ite_eq_left hq]
      exact iff_of_true (F2.mem_support.1 (hC.1 hq)) hq
    · rw [ite_eq_right hq]
      exact iff_of_false (fun h ↦ h rfl) hq
  have hcard : hammingNorm (restrict C E) = C.card := by
    rw [← F2.card_support, hsupp]
  have hsub : ∀ q, restrict C E q ≠ 0 → E q ≠ 0 := by
    intro q hq
    simp only [restrict] at hq
    by_cases hqC : q ∈ C
    · rwa [ite_eq_left hqC] at hq
    · exact absurd (ite_eq_right hqC) hq
  have h1 := mul_hammingNorm_le_wNorm hst.lo (restrict C E)
  have h2 := hst.stop (restrict C E) (F2.indicator (errChecks u ∩ checksOn H C))
    (hcard.le.trans hCW) (fun x hx ↦ wNorm_le_wNorm_add_of_subset hsub (hred x hx))
    (stopped_restrict hC (fun q hq ↦ F2.mem_support.2 hq) u hstop)
  rw [F2.hammingNorm_indicator] at h2
  rw [hcard] at h1
  exact h1.trans h2

omit [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] in
/-- The union of the components of `Z` meeting `A ⊆ Z` is in `𝓜(A)` (FGL, arXiv:1808.03821v1,
Definition 16 (`def:M(S)`), lines 869–872, and the proof of Lemma 18, line 892). -/
theorem isClusterCover_biUnion_compIn [DecidableEq ι] (G : SimpleGraph ι) {Z A : Finset ι}
    (hA : A ⊆ Z) : G.IsClusterCover A (A.biUnion (G.compIn Z)) := by
  refine ⟨fun q hq ↦ mem_biUnion.2 ⟨q, hq, SimpleGraph.self_mem_compIn (hA hq)⟩,
    fun v hv ↦ ?_⟩
  obtain ⟨q, hq, hvq⟩ := mem_biUnion.1 hv
  have hconn := SimpleGraph.isConnectedFinset_compIn (G := G) (hA hq)
  have hr := hconn.preconnected ⟨q, SimpleGraph.self_mem_compIn (hA hq)⟩ ⟨v, hvq⟩
  have hsub : (G.compIn Z q : Set ι) ⊆ (A.biUnion (G.compIn Z) : Set ι) := fun x hx ↦
    mem_biUnion.2 ⟨q, hq, hx⟩
  exact ⟨q, hq, hr.induce_mono hsub⟩

omit [DecidableEq ι] in
/-- **Witnesses for the subsets of a reduced residual** (FGL, arXiv:1808.03821v1, Lemma 18
(`lem:technical lemma noisy synd component`), lines 887–904). Assume the stopped-syndrome bound
`IsSSFStop H 𝓕 wt W a b c₀` with `c₀ ≤ a c`, a graph `G` joining the qubits of each check, and
an error `E` reduced for `wt` against every vector of zero syndrome, with no flip of `𝓕` lowering
the weight of `H E + u` and every component of its support of size at most `W`. Then every
subset `A` of the support of `E` has a `c`-witness for the checks with a syndrome error: the
union of the components of the support of `E` that meet `A`. -/
theorem exists_isWitness_of_stopped {H : Matrix ρ ι F2} {𝓕 : Finset (ι → F2)} {wt : ι → ℕ}
    {W a b c₀ c : ℕ} (hst : IsSSFStop H 𝓕 wt W a b c₀) (hc : c₀ ≤ a * c) (G : SimpleGraph ι)
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q') {E : ι → F2}
    (hsmall : ∀ q ∈ F2.support E, (G.compIn (F2.support E) q).card ≤ W)
    (hred : ∀ x, H *ᵥ x = 0 → wNorm wt E ≤ wNorm wt (E + x)) (u : ρ → F2)
    (hstop : ∀ F ∈ 𝓕, hammingNorm (H *ᵥ E + u) ≤ hammingNorm (H *ᵥ E + u + H *ᵥ F))
    {A : Finset ι} (hA : A ⊆ F2.support E) :
    ∃ Wt, IsWitness G (checksOn H) c (errChecks u) A Wt := by
  classical
  set Z := F2.support E with hZ
  set 𝒞 := A.image (G.compIn Z) with h𝒞
  have hcl : ∀ C ∈ 𝒞, IsCheckClosed H Z C := by
    intro C hC
    obtain ⟨q, -, rfl⟩ := mem_image.1 hC
    exact isCheckClosed_compIn H G hcheck Z q
  have hpd : (𝒞 : Set (Finset ι)).PairwiseDisjoint id := fun C₁ h₁ C₂ h₂ hne ↦ by
    obtain ⟨q₁, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨q₂, -, rfl⟩ := mem_image.1 h₂
    exact SimpleGraph.disjoint_compIn_of_ne hne
  have hpdΓ : (𝒞 : Set (Finset ι)).PairwiseDisjoint
      (fun C ↦ errChecks u ∩ checksOn H C) := by
    intro C₁ h₁ C₂ h₂ hne
    refine Finset.disjoint_left.2 fun i hi1 hi2 ↦ ?_
    obtain ⟨q₁, hq₁, hiq₁⟩ := mem_checksOn.1 (mem_inter.1 hi1).2
    obtain ⟨q₂, hq₂, hiq₂⟩ := mem_checksOn.1 (mem_inter.1 hi2).2
    have hq₂₁ : q₂ ∈ C₁ := (hcl C₁ h₁).2 i q₁ hq₁ q₂ ((hcl C₂ h₂).1 hq₂) hiq₁ hiq₂
    exact Finset.disjoint_left.1 (hpd h₁ h₂ hne) hq₂₁ hq₂
  have hWt : A.biUnion (G.compIn Z) = 𝒞.biUnion id := by
    ext q
    simp only [mem_biUnion, h𝒞, mem_image, id]
    constructor
    · rintro ⟨q₀, hq₀, hq⟩
      exact ⟨_, ⟨q₀, hq₀, rfl⟩, hq⟩
    · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, hq⟩
      exact ⟨q₀, hq₀, hq⟩
  have hcomp : ∀ C ∈ 𝒞, C.card ≤ c * (errChecks u ∩ checksOn H C).card := by
    intro C hC
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hC
    have h1 := card_le_of_stopped_component hst (hcl _ hC) (hsmall q (hA hq)) hred u hstop
    have h2 : a * (G.compIn Z q).card ≤
        a * (c * (errChecks u ∩ checksOn H (G.compIn Z q)).card) := by
      calc a * (G.compIn Z q).card ≤ c₀ * (errChecks u ∩ checksOn H (G.compIn Z q)).card := h1
        _ ≤ (a * c) * (errChecks u ∩ checksOn H (G.compIn Z q)).card :=
          Nat.mul_le_mul_right _ hc
        _ = a * (c * (errChecks u ∩ checksOn H (G.compIn Z q)).card) := by ring
    exact Nat.le_of_mul_le_mul_left h2 hst.pos
  refine ⟨A.biUnion (G.compIn Z), isClusterCover_biUnion_compIn G hA, ?_⟩
  rw [hWt, card_biUnion hpd]
  calc ∑ C ∈ 𝒞, (id C).card ≤ ∑ C ∈ 𝒞, c * (errChecks u ∩ checksOn H C).card :=
        sum_le_sum hcomp
    _ = c * (𝒞.biUnion fun C ↦ errChecks u ∩ checksOn H C).card := by
        rw [card_biUnion hpdΓ, mul_sum]
    _ ≤ c * (errChecks u ∩ checksOn H (𝒞.biUnion id)).card := by
        refine Nat.mul_le_mul_left _ (card_le_card fun i hi ↦ ?_)
        obtain ⟨C, hC, hiC⟩ := mem_biUnion.1 hi
        obtain ⟨hiY, hiΓ⟩ := mem_inter.1 hiC
        obtain ⟨q, hq, hiq⟩ := mem_checksOn.1 hiΓ
        exact mem_inter.2 ⟨hiY, mem_checksOn.2 ⟨q, mem_biUnion.2 ⟨C, hC, hq⟩, hiq⟩⟩

end SmallSetFlip
