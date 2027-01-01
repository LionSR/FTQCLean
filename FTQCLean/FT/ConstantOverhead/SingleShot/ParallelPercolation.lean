/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.ParallelHGP
import FTQCLean.FT.ConstantOverhead.SingleShot.Residual

/-!
# Percolation threshold for the logarithmic-depth parallel single-shot decoder

This module combines the unconditional parallel single-shot decoder
(`FT/ConstantOverhead/SingleShot/ParallelHGP.lean`, `SingleShotRounds.lean`) with the
fraction-percolation framework (`FT/ConstantOverhead/SingleShot/Percolation.lean`,
`FT/ConstantOverhead/SingleShot/Residual.lean`) to prove single-shot decoding of random
linear-weight qubit and syndrome errors in `O(log |σ₀|)` parallel sweeps (toward
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Section 4, Theorem 30):

* `SingleShotPerc.parClusterGraph`: the **parallel cluster graph** on `Q ⊕ κ`, extending
  `clusterGraph HX G` with edges connecting every qubit of a generator `G i` to every check in its
  syndrome neighbourhood `N i` and to every qubit adjacent to a check of `N i`.
* `SingleShotPerc.MaxRound.restrict`, `SingleShotPerc.MaxRun.restrict`: **locality of the maximal
  parallel rule** on every union of components `Y` of the run's support in `parClusterGraph`: not
  only do the flips in `Y` form a valid parallel run, maximality is preserved on `Y`.
* `SingleShotPerc.Parallel.decodes_of_noFracCluster`: if `parClusterGraph` has no connected set of
  size `≥ t` with a `1/M` fraction of faults (`M = (1 + 2 K)(1 + Δ)` and
  `(1 + 2 K (Δ + 1)) t ≤ W`), then every maximal parallel run of `n > log_{1/η} |σ₀|` sweeps leaves
  syndrome weight `≤ c_th |D|` and residual within `5 K (c_th + 1) / 4 · |D|` of `S`.
* `SingleShotPerc.Parallel.prob_fails_le`: under local stochastic qubit and syndrome noise of rate
  `p ≤ q^M`, parallel decoding in `O(log |σ₀|)` sweeps fails with probability exponentially small
  in `t`.
* `HGPSSF.hgp_parallel_prob_fails_le`, `HGPSSF.exists_gallager_parallel_random`: explicit
  instantiations on hypergraph products of expander and random Gallager codes (`121 ≤ c ≤ r`,
  linear distance `> A`), with explicit parallel cluster degree `Δ_par(c, r)`, explicit
  `((c * r)² + 1)`-colouring, and no `Mass` or distance hypothesis.
-/

open Finset Matrix SingleShot SimpleGraph

namespace SingleShotPerc

section ParClusterGraph

variable {κ Q ι : Type*}

/-- Adjacency in the parallel cluster graph `parClusterGraph HX G N`: extends `tAdj HX G` with
edges between each generator `G i` and its syndrome neighbourhood `N i` (and qubits touching
`N i`). -/
def parAdj (HX : Matrix κ Q F2) (G : ι → Finset Q) (N : ι → Finset κ) :
    Q ⊕ κ → Q ⊕ κ → Prop
  | .inl q, .inl q' =>
      q ≠ q' ∧
        ((∃ k, HX k q ≠ 0 ∧ HX k q' ≠ 0) ∨
          (∃ i, q ∈ G i ∧ q' ∈ G i) ∨
          (∃ i k, k ∈ N i ∧ ((HX k q ≠ 0 ∧ q' ∈ G i) ∨ (HX k q' ≠ 0 ∧ q ∈ G i))))
  | .inl q, .inr k => HX k q ≠ 0 ∨ ∃ i, q ∈ G i ∧ k ∈ N i
  | .inr k, .inl q => HX k q ≠ 0 ∨ ∃ i, q ∈ G i ∧ k ∈ N i
  | .inr _, .inr _ => False

/-- **The parallel cluster graph** on `Q ⊕ κ`. -/
def parClusterGraph (HX : Matrix κ Q F2) (G : ι → Finset Q) (N : ι → Finset κ) :
    SimpleGraph (Q ⊕ κ) where
  Adj := parAdj HX G N
  symm := ⟨fun u v h => by
    rcases u with q | k <;> rcases v with q' | k' <;> simp only [parAdj] at h ⊢
    · refine ⟨h.1.symm, ?_⟩
      rcases h.2 with ⟨k, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, k, hk, h12⟩
      · exact Or.inl ⟨k, h2, h1⟩
      · exact Or.inr (Or.inl ⟨i, h2, h1⟩)
      · exact Or.inr (Or.inr ⟨i, k, hk, h12.symm⟩)
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by rcases u with q | k <;> simp [parAdj] at h⟩

theorem clusterGraph_le_parClusterGraph {HX : Matrix κ Q F2} {G : ι → Finset Q}
    {N : ι → Finset κ} : clusterGraph HX G ≤ parClusterGraph HX G N := by
  intro u v h
  rcases u with q | k <;> rcases v with q' | k' <;> simp only [clusterGraph, tAdj,
    parClusterGraph, parAdj] at h ⊢
  · exact ⟨h.1, h.2.imp id Or.inl⟩
  · exact Or.inl h
  · exact Or.inl h

theorem Sep.of_parClusterGraph {HX : Matrix κ Q F2} {G : ι → Finset Q} {N : ι → Finset κ}
    {X Y : Finset (Q ⊕ κ)} (h : Sep (parClusterGraph HX G N) X Y) :
    Sep (clusterGraph HX G) X Y :=
  ⟨h.1, fun u hu v hv hvY hadj => h.2 u hu v hv hvY (clusterGraph_le_parClusterGraph hadj)⟩

/-- **Degree bound of `parClusterGraph`** in terms of the row/column degrees of `HX`, `G`, `N`. -/
theorem card_neighborFinset_parClusterGraph_le [Fintype κ] [Fintype Q] [Fintype ι]
    [DecidableEq κ] [DecidableEq Q]
    {HX : Matrix κ Q F2} {G : ι → Finset Q} {N : ι → Finset κ}
    [DecidableRel (parClusterGraph HX G N).Adj]
    {dQ dK gQ w nK b : ℕ}
    (hdQ : ∀ q, #(univ.filter fun k => HX k q ≠ 0) ≤ dQ)
    (hdK : ∀ k, #(univ.filter fun q => HX k q ≠ 0) ≤ dK)
    (hgQ : ∀ q, #(univ.filter fun i => q ∈ G i) ≤ gQ)
    (hw : ∀ i, #(G i) ≤ w)
    (hnK : ∀ k, #(univ.filter fun i => k ∈ N i) ≤ nK)
    (hb : ∀ i, #(N i) ≤ b) (u : Q ⊕ κ) :
    #((parClusterGraph HX G N).neighborFinset u) ≤
      dQ * dK + gQ * w + dQ * nK * w + gQ * b * dK + dQ + gQ * b + dK + nK * w := by
  classical
  set nQ : Q → Finset κ := fun q => univ.filter fun k => HX k q ≠ 0
  set nK_q : κ → Finset Q := fun k => univ.filter fun q => HX k q ≠ 0
  set gOfQ : Q → Finset ι := fun q => univ.filter fun i => q ∈ G i
  set gOfK : κ → Finset ι := fun k => univ.filter fun i => k ∈ N i
  rcases u with q | k
  · set S₁ : Finset Q := (nQ q).biUnion nK_q
    set S₂ : Finset Q := (gOfQ q).biUnion G
    set S₃ : Finset Q := ((nQ q).biUnion gOfK).biUnion G
    set S₄ : Finset Q := ((gOfQ q).biUnion N).biUnion nK_q
    set K₁ : Finset κ := nQ q
    set K₂ : Finset κ := (gOfQ q).biUnion N
    have hsub : (parClusterGraph HX G N).neighborFinset (.inl q) ⊆
        (S₁ ∪ S₂ ∪ S₃ ∪ S₄).disjSum (K₁ ∪ K₂) := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases v with q' | k'
      · rw [inl_mem_disjSum]
        obtain ⟨-, h2⟩ := hv
        rcases h2 with ⟨k', h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, k', hk', h12⟩
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_biUnion.2 ⟨k', by simpa [nQ] using h1, by simpa [nK_q] using h2⟩)))
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_biUnion.2 ⟨i, by simpa [gOfQ] using h1, h2⟩)))
        · rcases h12 with ⟨hqk', hq'i⟩ | ⟨hq'k', hqi⟩
          · exact mem_union_left _ (mem_union_right _
              (mem_biUnion.2 ⟨i, mem_biUnion.2 ⟨k', by simpa [nQ] using hqk',
                by simpa [gOfK] using hk'⟩, hq'i⟩))
          · exact mem_union_right _
              (mem_biUnion.2 ⟨k', mem_biUnion.2 ⟨i, by simpa [gOfQ] using hqi, hk'⟩,
                by simpa [nK_q] using hq'k'⟩)
      · rw [inr_mem_disjSum]
        rcases hv with h1 | ⟨i, h1, h2⟩
        · exact mem_union_left _ (by simpa [K₁, nQ] using h1)
        · exact mem_union_right _ (mem_biUnion.2 ⟨i, by simpa [gOfQ] using h1, h2⟩)
    have hS₁ : #S₁ ≤ dQ * dK :=
      card_biUnion_le.trans ((sum_le_sum fun k' _ => hdK k').trans
        (by simpa using Nat.mul_le_mul_right dK (hdQ q)))
    have hS₂ : #S₂ ≤ gQ * w :=
      card_biUnion_le.trans ((sum_le_sum fun i _ => hw i).trans
        (by simpa using Nat.mul_le_mul_right w (hgQ q)))
    have hS₃a : #((nQ q).biUnion gOfK) ≤ dQ * nK :=
      card_biUnion_le.trans ((sum_le_sum fun k' _ => hnK k').trans
        (by simpa using Nat.mul_le_mul_right nK (hdQ q)))
    have hS₃ : #S₃ ≤ dQ * nK * w :=
      card_biUnion_le.trans ((sum_le_sum fun i _ => hw i).trans
        (by simpa using Nat.mul_le_mul_right w hS₃a))
    have hS₄a : #((gOfQ q).biUnion N) ≤ gQ * b :=
      card_biUnion_le.trans ((sum_le_sum fun i _ => hb i).trans
        (by simpa using Nat.mul_le_mul_right b (hgQ q)))
    have hS₄ : #S₄ ≤ gQ * b * dK :=
      card_biUnion_le.trans ((sum_le_sum fun k' _ => hdK k').trans
        (by simpa using Nat.mul_le_mul_right dK hS₄a))
    have hK₁ : #K₁ ≤ dQ := hdQ q
    have hK₂ : #K₂ ≤ gQ * b := hS₄a
    have hcard := (card_le_card hsub).trans_eq (card_disjSum _ _)
    have hu1 := card_union_le (S₁ ∪ S₂ ∪ S₃) S₄
    have hu2 := card_union_le (S₁ ∪ S₂) S₃
    have hu3 := card_union_le S₁ S₂
    have hu4 := card_union_le K₁ K₂
    omega
  · set Q₁ : Finset Q := nK_q k
    set Q₂ : Finset Q := (gOfK k).biUnion G
    have hsub : (parClusterGraph HX G N).neighborFinset (.inr k) ⊆ (Q₁ ∪ Q₂).disjSum ∅ := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases v with q' | k'
      · rw [inl_mem_disjSum]
        rcases hv with h1 | ⟨i, h1, h2⟩
        · exact mem_union_left _ (by simpa [Q₁, nK_q] using h1)
        · exact mem_union_right _ (mem_biUnion.2 ⟨i, by simpa [gOfK] using h2, h1⟩)
      · exact False.elim hv
    have hQ₁ : #Q₁ ≤ dK := hdK k
    have hQ₂ : #Q₂ ≤ nK * w :=
      card_biUnion_le.trans ((sum_le_sum fun i _ => hw i).trans
        (by simpa using Nat.mul_le_mul_right w (hnK k)))
    have hcard := (card_le_card hsub).trans_eq (card_disjSum _ _)
    have hu := card_union_le Q₁ Q₂
    simp only [card_empty, add_zero] at hcard
    omega

end ParClusterGraph

/-! ### Locality of the maximal parallel rule -/

section Locality

variable {κ Q ι γ : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ} {colour : ι → γ} {N : ι → Finset κ}

/-- **Locality of one maximal parallel round** on a `Sep`-closed cluster `Y` in
`parClusterGraph`: restricting the round to flips touching `Y.toLeft` yields a maximal
parallel round for the observed syndrome restricted to `nbhd HX Y`. -/
theorem MaxRound.restrict_parClusterGraph (hc : IsParColoring HX G colour N) {X Y : Finset (Q ⊕ κ)}
    (hY : Sep (parClusterGraph HX G N) X Y) {a : γ} {s : κ → F2} {L : List (Q → F2)}
    (hL : MaxRound HX G K colour a s L)
    (hLX : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Q ⊕ κ) ∈ X)
    (hP : ∀ F ∈ L, PY Y F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ nbhd HX Y) :
    MaxRound HX G K colour a (F2.restrict (nbhd HX Y) s) (L.filter (PY Y)) := by
  classical
  refine ⟨hL.1.restrict (PY Y) hP, fun F hF => hL.2.1 F (List.mem_filter.1 hF).1,
    fun i hci F hFsupp hFadm => ?_⟩
  obtain ⟨F', hF'L, hF'supp⟩ := hL.2.2 i hci F hFsupp (Adm.of_res hFadm)
  -- Find a check `k ∈ nbhd HX Y ∩ N i` witnessing overlap of `HX *ᵥ F` with
  -- `F2.restrict (nbhd HX Y) s`.
  have hov_pos : 0 < ov (F2.restrict (nbhd HX Y) s) (HX *ᵥ F) := by
    have hlt := hFadm.lt
    have hadd := hammingNorm_add_add_two_mul_ov (F2.restrict (nbhd HX Y) s) (HX *ᵥ F)
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hov_pos
  simp only [mem_filter, mem_univ, true_and] at hk
  have hk_nbhd : k ∈ nbhd HX Y := by
    by_contra hkn
    exact hk.1 (by simp [F2.restrict, hkn])
  have hk_Ni : k ∈ N i := hc.1 i F hFsupp k hk.2
  -- Pick a nonzero qubit `q` of `F'` and show it belongs to `Y.toLeft`.
  have hF'ne : F' ≠ 0 := (hL.1.1 F' hF'L).1.1
  obtain ⟨q, hq⟩ : ∃ q, F' q ≠ 0 := by
    by_contra h; push Not at h; exact hF'ne (funext h)
  have hqGi : q ∈ G i := hF'supp q hq
  have hqX : (.inl q : Q ⊕ κ) ∈ X := hLX F' hF'L q hq
  have hqY : q ∈ Y.toLeft := by
    rw [mem_toLeft]
    rcases mem_nbhd.1 hk_nbhd with hkY | ⟨q₀, hq₀Y, hkq₀⟩
    · exact hY.mem hkY hqX (Or.inr ⟨i, hqGi, hk_Ni⟩)
    · by_cases hqq₀ : q₀ = q
      · exact hqq₀ ▸ hq₀Y
      · exact hY.mem hq₀Y hqX ⟨hqq₀, Or.inr (Or.inr ⟨i, k, hk_Ni, Or.inl ⟨hkq₀, hqGi⟩⟩)⟩
  exact ⟨F', List.mem_filter.2 ⟨hF'L, decide_eq_true ⟨q, hqY, hq⟩⟩, hF'supp⟩

/-- **Locality of a maximal parallel run** (FGL, Lemma `np locality` with maximality preserved):
for every `Y` separated in `parClusterGraph` from the rest of the run's support, restricting each
round to flips touching `Y.toLeft` yields a maximal parallel run along the same list of colours from
`F2.restrict (nbhd HX Y) s`. -/
theorem MaxRun.restrict_parClusterGraph (hc : IsParColoring HX G colour N) {X Y : Finset (Q ⊕ κ)}
    (hY : Sep (parClusterGraph HX G N) X Y) {s : κ → F2} {as : List γ} {Ls : List (List (Q → F2))}
    (h : MaxRun HX G K colour s as Ls)
    (hLX : ∀ F ∈ Ls.flatten, ∀ q, F q ≠ 0 → (.inl q : Q ⊕ κ) ∈ X)
    (hP : ∀ F ∈ Ls.flatten, PY Y F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ nbhd HX Y)
    (hnP : ∀ F ∈ Ls.flatten, ¬ PY Y F → ∀ k ∈ nbhd HX Y, (HX *ᵥ F) k = 0) :
    MaxRun HX G K colour (F2.restrict (nbhd HX Y) s) as (Ls.map fun L => L.filter (PY Y)) := by
  induction h with
  | nil s => exact MaxRun.nil _
  | cons s a as L Ls hL _ ih =>
    simp only [List.flatten_cons, List.mem_append] at hLX hP hnP
    have hLX_L : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Q ⊕ κ) ∈ X := fun F hF => hLX F (.inl hF)
    have hP_L : ∀ F ∈ L, PY Y F → ∀ k, (HX *ᵥ F) k ≠ 0 → k ∈ nbhd HX Y :=
      fun F hF => hP F (.inl hF)
    have hnP_L : ∀ F ∈ L, ¬ PY Y F → ∀ k ∈ nbhd HX Y, (HX *ᵥ F) k = 0 :=
      fun F hF => hnP F (.inl hF)
    have ih' := ih (fun F hF => hLX F (.inr hF)) (fun F hF => hP F (.inr hF))
      (fun F hF => hnP F (.inr hF))
    rw [res_add_mulVec_sum (PY Y) s L hP_L hnP_L] at ih'
    exact MaxRun.cons _ a as _ _ (MaxRound.restrict_parClusterGraph hc hY hL hLX_L hP_L) ih'

end Locality

/-! ### Parallel percolation decoding and failure probability -/

namespace Parallel

variable {κ Q ι γ : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K : ℕ} {colour : ι → γ} {N : ι → Finset κ}

/-- No connected set of at least `t` vertices in `parClusterGraph HX G N` contains a fraction
`1/M` of the faults `Φ`. -/
def NoFracPar (HX : Matrix κ Q F2) (G : ι → Finset Q) (N : ι → Finset κ)
    (M t : ℕ) (Φ : Finset (Q ⊕ κ)) : Prop :=
  ∀ C : Finset (Q ⊕ κ), t ≤ #C → (parClusterGraph HX G N).IsConnectedFinset C → M * #(C ∩ Φ) < #C

noncomputable instance (HX : Matrix κ Q F2) (G : ι → Finset Q) (N : ι → Finset κ) (M t : ℕ) :
    DecidablePred (NoFracPar HX G N M t) := Classical.decPred _

/-- Flattening `(Ls.map (fun L => L.filter P))` equals `Ls.flatten.filter P`. -/
theorem flatten_map_filter {α : Type*} (P : α → Bool) (Ls : List (List α)) :
    (Ls.map fun L => L.filter P).flatten = Ls.flatten.filter P := by
  induction Ls with
  | nil => simp
  | cons L Ls ih => simp only [List.map_cons, List.flatten_cons, List.filter_append, ih]

/-- Monotonicity of `Real.logb η⁻¹` on natural numbers for `0 < η < 1`. -/
theorem logb_inv_le_of_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {a b n : ℕ}
    (hab : a ≤ b) (hbn : Real.logb η⁻¹ b < n) : Real.logb η⁻¹ a < n := by
  have h1 : 1 < η⁻¹ := (one_lt_inv₀ hη0).2 hη1
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.cast_zero, Real.logb_zero]
    have h0le : (0 : ℝ) ≤ Real.logb η⁻¹ b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      · exact Real.logb_nonneg h1 (by exact_mod_cast hb)
    linarith
  · have hle : Real.logb η⁻¹ a ≤ Real.logb η⁻¹ b :=
      Real.logb_le_logb_of_le h1 (by exact_mod_cast ha) (by exact_mod_cast hab)
    linarith

omit [Fintype κ] [Fintype Q] [DecidableEq κ] in
/-- Splitting a filtered list of flips across a disjoint union `C ∪ Y' = Y` when `C` is
separated from `X \ C` in `clusterGraph HX G` and every flip in `L` is supported in a single
generator and contained in `X`. -/
theorem sum_filter_PY_union {X Y C Y' : Finset (Q ⊕ κ)} {L : List (Q → F2)}
    (hdisj : Disjoint C Y') (htoLeft : C.toLeft ∪ Y'.toLeft = Y.toLeft)
    (hCcl : Sep (clusterGraph HX G) X C)
    (hsmall : ∀ F ∈ L, F ≠ 0 ∧ ∃ i, ∀ q, F q ≠ 0 → q ∈ G i)
    (hLX : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Q ⊕ κ) ∈ X) :
    (L.filter (PY Y)).sum = (L.filter (PY C)).sum + (L.filter (PY Y')).sum := by
  have hdisjF : ∀ F ∈ L, PY Y F ↔ PY C F ∨ PY Y' F := by
    intro F _
    simp only [PY, ← htoLeft, mem_union]
    constructor
    · rintro ⟨q, hq | hq, hFq⟩
      · exact Or.inl ⟨q, hq, hFq⟩
      · exact Or.inr ⟨q, hq, hFq⟩
    · rintro (⟨q, hq, hFq⟩ | ⟨q, hq, hFq⟩)
      · exact ⟨q, Or.inl hq, hFq⟩
      · exact ⟨q, Or.inr hq, hFq⟩
  have hnotboth : ∀ F ∈ L, ¬ (PY C F ∧ PY Y' F) := by
    intro F hF ⟨⟨q₁, hq₁C, hFq₁⟩, ⟨q₂, hq₂Y', hFq₂⟩⟩
    rcases hsmall F hF with ⟨-, i, hi⟩
    have hq₁mem : (.inl q₁ : Q ⊕ κ) ∈ C := mem_toLeft.1 hq₁C
    have hq₂mem : (.inl q₂ : Q ⊕ κ) ∈ Y' := mem_toLeft.1 hq₂Y'
    by_cases hqq : q₁ = q₂
    · exact disjoint_left.1 hdisj (hqq ▸ hq₁mem) hq₂mem
    · exact disjoint_left.1 hdisj
        (hCcl.mem hq₁mem (hLX F hF q₂ hFq₂) (adj_inl_inl_of_gen hqq (hi q₁ hFq₁) (hi q₂ hFq₂)))
        hq₂mem
  have aux : ∀ M : List (Q → F2),
      (∀ F ∈ M, PY Y F ↔ PY C F ∨ PY Y' F) → (∀ F ∈ M, ¬ (PY C F ∧ PY Y' F)) →
      (M.filter (PY Y)).sum = (M.filter (PY C)).sum + (M.filter (PY Y')).sum := by
    intro M hiff hnb
    induction M with
    | nil => simp
    | cons F M ihM =>
      have hI := hiff F List.mem_cons_self
      have hN := hnb F List.mem_cons_self
      have hihM := ihM (fun F' hF' => hiff F' (List.mem_cons_of_mem _ hF'))
        (fun F' hF' => hnb F' (List.mem_cons_of_mem _ hF'))
      by_cases hC : PY C F
      · have hY' : ¬ PY Y' F := fun h => hN ⟨hC, h⟩
        have hY_ : PY Y F := hI.2 (Or.inl hC)
        simp [hY_, hC, hY', hihM]
        abel
      · by_cases hY' : PY Y' F
        · have hY_ : PY Y F := hI.2 (Or.inr hY')
          simp [hY_, hC, hY', hihM]
          abel
        · have hY_ : ¬ PY Y F := fun h => (hI.1 h).elim hC hY'
          simp [hY_, hC, hY', hihM]
  exact aux L hdisjF hnotboth

/-- **Single-shot decoding of random errors in `O(log |σ₀|)` parallel sweeps.**
If `parClusterGraph HX G N` has no connected set of size `≥ t` containing a `1/M` fraction of
faults (`M = (1 + 2 K)(1 + Δ)` and `(1 + 2 K (Δ + 1)) t ≤ W`), then every maximal parallel run of
`n > log_{1/η} |HX e + D|` sweeps leaves syndrome weight `≤ c_th |D|` and residual within
`5 K (c_th + 1) / 4 · |D|` of `S`, with no upper bound on the total weight of `e` or `D`. -/
theorem decodes_of_noFracCluster {Δ b : ℕ} {S : Submodule F2 (Q → F2)} {W t : ℕ}
    {m c₂ c_th η : ℝ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ)
    (hc : IsParColoring HX G colour N) (hb : ∀ i, #(N i) ≤ b) (hb0 : 0 < b)
    (hmass : Mass HX G K colour W m c₂) (hm : 0 ≤ m) (hc₂ : 0 ≤ c₂) (hc_th : 0 < c_th)
    (hη : 1 - m * (c_th - 1 - c₂) / (2 * b * c_th) ≤ η) (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W)
    {Φ : Finset (Q ⊕ κ)}
    (hno : NoFracPar HX G N ((1 + 2 * K) * (1 + Δ)) t Φ)
    {n : ℕ} (hn : Real.logb η⁻¹ (hammingNorm (HX *ᵥ errQ Φ + errC Φ)) < n)
    {Ls : List (List (Q → F2))}
    (hrun : MaxRun HX G K colour (HX *ᵥ errQ Φ + errC Φ) (List.replicate n cyc).flatten Ls) :
    (hammingNorm (HX *ᵥ errQ Φ + errC Φ + HX *ᵥ Ls.flatten.sum) : ℝ) ≤
        c_th * hammingNorm (errC Φ) ∧
      ∃ y ∈ S, 4 * (hammingNorm (errQ Φ + Ls.flatten.sum + y) : ℝ) ≤
        5 * K * (c_th + 1) * hammingNorm (errC Φ) := by
  classical
  set Γ := parClusterGraph HX G N
  set L := Ls.flatten
  set X := supp Φ L
  have hseq : Run HX G K (HX *ᵥ errQ Φ + errC Φ) L := hrun.parRun.run
  have hLX : ∀ F ∈ L, ∀ q, F q ≠ 0 → (.inl q : Q ⊕ κ) ∈ X := fun F hF q hq =>
    inl_mem_supp.2 (Or.inr ⟨F, hF, hq⟩)
  -- Induction over `Sep Γ X Y` sets `Y`, peeling off one connected component at a time.
  suffices hsub : ∀ Y : Finset (Q ⊕ κ), Sep Γ X Y →
      (hammingNorm (HX *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight (errC Φ) +
          HX *ᵥ (L.filter (PY Y)).sum) : ℝ) ≤ c_th * #(Y ∩ Φ).toRight ∧
      ∃ y ∈ S, 4 * (hammingNorm (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + y) : ℝ) ≤
        5 * K * (c_th + 1) * #(Y ∩ Φ).toRight by
    have hX := hsub X (sep_self X)
    have hΦ : Φ ⊆ X := subset_supp Φ L
    have heqQ : F2.restrict X.toLeft (errQ Φ) = errQ Φ := by
      refine res_eq_self fun q hq => ?_
      have hqΦ : q ∈ Φ.toLeft := by by_contra h; simp [errQ, h] at hq
      exact mem_toLeft.2 (hΦ (mem_toLeft.1 hqΦ))
    have heqC : F2.restrict X.toRight (errC Φ) = errC Φ := by
      refine res_eq_self fun k hk => ?_
      have hkΦ : k ∈ Φ.toRight := by by_contra h; simp [errC, h] at hk
      exact mem_toRight.2 (hΦ (mem_toRight.1 hkΦ))
    have hfilt : L.filter (PY X) = L := by
      refine List.filter_eq_self.2 fun F hF => ?_
      have hF0 := (hseq.small F hF).1
      obtain ⟨q, hq⟩ : ∃ q, F q ≠ 0 := by
        by_contra h; push Not at h; exact hF0 (funext h)
      exact decide_eq_true ⟨q, mem_toLeft.2 (hLX F hF q hq), hq⟩
    have hcardC : #(X ∩ Φ).toRight = hammingNorm (errC Φ) := by
      have h := hammingNorm_res_errC (Φ := Φ) X
      rw [heqC] at h
      exact h.symm
    rw [heqQ, heqC, hfilt, hcardC] at hX
    exact hX
  intro Y
  induction hcard : #Y using Nat.strong_induction_on generalizing Y with
  | _ mY ih =>
    intro hY
    rcases Y.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · have hfilt0 : L.filter (PY (∅ : Finset (Q ⊕ κ))) = [] :=
        List.filter_eq_nil_iff.2 fun F _ => by simp [PY]
      have hresQ0 : F2.restrict (∅ : Finset (Q ⊕ κ)).toLeft (errQ Φ) = 0 := by
        funext q; simp [F2.restrict]
      have hresC0 : F2.restrict (∅ : Finset (Q ⊕ κ)).toRight (errC Φ) = 0 := by
        funext k; simp [F2.restrict]
      refine ⟨by simp only [hfilt0, hresQ0, hresC0, List.sum_nil, mulVec_zero, add_zero,
        hammingNorm_zero, Nat.cast_zero, empty_inter]; positivity,
        0, S.zero_mem, by simp only [hfilt0, hresQ0, List.sum_nil, add_zero,
        hammingNorm_zero, Nat.cast_zero, mul_zero, empty_inter]; positivity⟩
    set C := componentOf Γ X u
    have hCsep : Sep Γ X C := sep_componentOf X u
    have hCY : C ⊆ Y := hY.componentOf_subset hu
    have hCcl : Sep (clusterGraph HX G) X C := hCsep.of_parClusterGraph
    have hCconn : Γ.IsConnectedFinset C := isConnectedFinset_componentOf (hY.1 hu)
    have hCfrac : #C ≤ (1 + 2 * K) * (1 + Δ) * #(C ∩ Φ) :=
      card_le_of_sep hcol hCcl hseq
    have hClt : #C < t := by
      by_contra hge
      exact absurd (hno C (by omega) hCconn) (not_lt.2 hCfrac)
    -- Restrict the maximal parallel run to `C` and apply `MaxRun.round`.
    have hCL : MaxRun HX G K colour (F2.restrict (nbhd HX C) (HX *ᵥ errQ Φ + errC Φ))
        (List.replicate n cyc).flatten (Ls.map fun R => R.filter (PY C)) :=
      MaxRun.restrict_parClusterGraph hc hCsep hrun hLX (hP hCcl hseq.small) (hnP hCcl)
    have h0C : F2.restrict (nbhd HX C) (HX *ᵥ errQ Φ + errC Φ) =
        HX *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ) := by
      conv_lhs => rw [← res_add_res_compl C.toLeft (errQ Φ)]
      rw [mulVec_add, res_add, res_add, res_eq_self heR, res_eq_zero (heRc hCcl), add_zero,
        res_nbhd_errC hCcl]
    rw [h0C] at hCL
    have ha := hammingNorm_res_errQ (Φ := Φ) C
    have hbC := hammingNorm_res_errC (Φ := Φ) C
    have hab : #(C ∩ Φ).toLeft + #(C ∩ Φ).toRight ≤ #C :=
      card_toLeft_add_card_toRight.trans_le (card_le_card inter_subset_left)
    have hsC : hammingNorm (HX *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ)) ≤
        Δ * #(C ∩ Φ).toLeft + #(C ∩ Φ).toRight := by
      refine (hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ hbC.le)
      exact (FlipDecoder.hammingNorm_mulVec_le hcol _).trans (Nat.mul_le_mul_left Δ ha.le)
    have hsmallC : hammingNorm (F2.restrict C.toLeft (errQ Φ)) +
        K * (2 * hammingNorm (HX *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC
          Φ))) < W := by
      have h1 : (1 + 2 * K * (Δ + 1)) * #C < W := by
        have hpos : 0 < 1 + 2 * K * (Δ + 1) := by omega
        exact (Nat.mul_lt_mul_of_pos_left hClt hpos).trans_le ht
      have h2 := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 hsC)
      have h3 := Nat.mul_le_mul_left (1 + 2 * K * (Δ + 1)) hab
      have hkey' : (1 + 2 * K * (Δ + 1)) * (#(C ∩ Φ).toLeft + #(C ∩ Φ).toRight) =
          #(C ∩ Φ).toLeft + K * (2 * (Δ * #(C ∩ Φ).toLeft + #(C ∩ Φ).toRight)) +
            (#(C ∩ Φ).toRight + 2 * K * #(C ∩ Φ).toLeft + 2 * K * Δ * #(C ∩ Φ).toRight) := by
        ring
      omega
    have hle_sig : hammingNorm (HX *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC
      Φ)) ≤
        hammingNorm (HX *ᵥ errQ Φ + errC Φ) := by
      rw [← h0C]
      exact hammingNorm_res_le _ _
    have hnC : Real.logb η⁻¹ (hammingNorm (HX *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict
      C.toRight (errC Φ))) <
        n := logb_inv_le_of_le hη0 hη1 hle_sig hn
    have hresC := hCL.round hc hb hb0 hS0 hdist hkey hmass hm hc₂ hc_th hη hη0 hη1 hcyc hsmallC hnC
    rw [flatten_map_filter, hbC] at hresC
    -- Apply IH to `Y' = Y \ C`.
    set Y' := Y \ C
    have hY'sep : Sep Γ X Y' := hY.sdiff hCsep
    have hdisj : Disjoint C Y' := disjoint_sdiff_self_right
    have hunion : C ∪ Y' = Y := union_sdiff_of_subset hCY
    have huC : u ∈ C := self_mem_componentOf (hY.1 hu)
    have hcardY' : #Y' < mY := by
      rw [← hcard, ← hunion, card_union_of_disjoint hdisj]
      have : 0 < #C := card_pos.2 ⟨u, huC⟩
      omega
    obtain ⟨hih_sig, y', hy'S, hih_res⟩ := ih #Y' hcardY' Y' rfl hY'sep
    obtain ⟨hC_sig, yC, hyCS, hC_res⟩ := hresC
    -- Combine `C` and `Y'`.
    have htoLeft : C.toLeft ∪ Y'.toLeft = Y.toLeft := by rw [← toLeft_union, hunion]
    have htoRight : C.toRight ∪ Y'.toRight = Y.toRight := by rw [← toRight_union, hunion]
    have hdisjL : Disjoint C.toLeft Y'.toLeft :=
      disjoint_left.2 fun q hq1 hq2 => disjoint_left.1 hdisj (mem_toLeft.1 hq1) (mem_toLeft.1 hq2)
    have hdisjR : Disjoint C.toRight Y'.toRight :=
      disjoint_left.2 fun k hk1 hk2 => disjoint_left.1 hdisj (mem_toRight.1 hk1) (mem_toRight.1 hk2)
    have hresQ_eq : F2.restrict Y.toLeft (errQ Φ) = F2.restrict C.toLeft (errQ Φ) + F2.restrict
      Y'.toLeft (errQ Φ) := by
      rw [← htoLeft, res_union hdisjL]
    have hresC_eq : F2.restrict Y.toRight (errC Φ) = F2.restrict C.toRight (errC Φ) + F2.restrict
      Y'.toRight (errC Φ) := by
      rw [← htoRight, res_union hdisjR]
    have hfilt_eq : (L.filter (PY Y)).sum = (L.filter (PY C)).sum + (L.filter (PY Y')).sum :=
      sum_filter_PY_union hdisj htoLeft hCcl hseq.small hLX
    have hcardR : #(Y ∩ Φ).toRight = #(C ∩ Φ).toRight + #(Y' ∩ Φ).toRight := by
      have h1 : (Y ∩ Φ).toRight = (C ∩ Φ).toRight ∪ (Y' ∩ Φ).toRight := by
        rw [← hunion, union_inter_distrib_right, toRight_union]
      rw [h1, card_union_of_disjoint]
      refine disjoint_left.2 fun k hk1 hk2 => ?_
      exact disjoint_left.1 hdisj (mem_inter.1 (mem_toRight.1 hk1)).1
        (mem_inter.1 (mem_toRight.1 hk2)).1
    refine ⟨?_, yC + y', S.add_mem hyCS hy'S, ?_⟩
    · have hadd_sig : HX *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight (errC Φ) +
          HX *ᵥ (L.filter (PY Y)).sum =
          (HX *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ) + HX *ᵥ (L.filter
            (PY C)).sum) +
          (HX *ᵥ F2.restrict Y'.toLeft (errQ Φ) + F2.restrict Y'.toRight (errC Φ) +
            HX *ᵥ (L.filter (PY Y')).sum) := by
        rw [hresQ_eq, hresC_eq, hfilt_eq, mulVec_add, mulVec_add]
        abel
      have htri : (hammingNorm (HX *ᵥ F2.restrict Y.toLeft (errQ Φ) + F2.restrict Y.toRight (errC
        Φ) +
            HX *ᵥ (L.filter (PY Y)).sum) : ℝ) ≤
          (hammingNorm (HX *ᵥ F2.restrict C.toLeft (errQ Φ) + F2.restrict C.toRight (errC Φ) +
            HX *ᵥ (L.filter (PY C)).sum) : ℝ) +
          (hammingNorm (HX *ᵥ F2.restrict Y'.toLeft (errQ Φ) + F2.restrict Y'.toRight (errC Φ) +
            HX *ᵥ (L.filter (PY Y')).sum) : ℝ) := by
        rw [hadd_sig]
        exact_mod_cast hammingNorm_add_le _ _
      rw [hcardR, Nat.cast_add]
      linarith
    · have hadd_res : F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + (yC + y') =
          (F2.restrict C.toLeft (errQ Φ) + (L.filter (PY C)).sum + yC) +
          (F2.restrict Y'.toLeft (errQ Φ) + (L.filter (PY Y')).sum + y') := by
        rw [hresQ_eq, hfilt_eq]
        abel
      have htri : (hammingNorm (F2.restrict Y.toLeft (errQ Φ) + (L.filter (PY Y)).sum + (yC + y'))
        : ℝ) ≤
          (hammingNorm (F2.restrict C.toLeft (errQ Φ) + (L.filter (PY C)).sum + yC) : ℝ) +
          (hammingNorm (F2.restrict Y'.toLeft (errQ Φ) + (L.filter (PY Y')).sum + y') : ℝ) := by
        rw [hadd_res]
        exact_mod_cast hammingNorm_add_le _ _
      rw [hcardR, Nat.cast_add]
      linarith

/-- Failure event of the `n`-sweep parallel single-shot decoder on fault set `Φ`. -/
def Fails (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) (colour : ι → γ)
    (S : Submodule F2 (Q → F2)) (c_th η : ℝ) (cyc : List γ) (Φ : Finset (Q ⊕ κ)) : Prop :=
  ∃ (n : ℕ) (Ls : List (List (Q → F2))),
    Real.logb η⁻¹ (hammingNorm (HX *ᵥ errQ Φ + errC Φ)) < n ∧
    MaxRun HX G K colour (HX *ᵥ errQ Φ + errC Φ) (List.replicate n cyc).flatten Ls ∧
    ¬ ((hammingNorm (HX *ᵥ errQ Φ + errC Φ + HX *ᵥ Ls.flatten.sum) : ℝ) ≤
        c_th * hammingNorm (errC Φ) ∧
      ∃ y ∈ S, 4 * (hammingNorm (errQ Φ + Ls.flatten.sum + y) : ℝ) ≤
        5 * K * (c_th + 1) * hammingNorm (errC Φ))

noncomputable instance (HX : Matrix κ Q F2) (G : ι → Finset Q) (K : ℕ) (colour : ι → γ)
    (S : Submodule F2 (Q → F2)) (c_th η : ℝ) (cyc : List γ) :
    DecidablePred (Fails HX G K colour S c_th η cyc) := Classical.decPred _

/-- **Percolation threshold for the `O(log |σ₀|)`-sweep parallel single-shot decoder.**
Under local stochastic noise `IsLocalStochastic w (fun _ => p)` on `Q ⊕ κ` with `p ≤ q^M`,
`M = (1 + 2 K)(1 + Δ)`, `2 e Δ_G q < 1`, and `(1 + 2 K (Δ + 1)) t ≤ W`, the probability that
`n > log_{1/η} |σ₀|` parallel sweeps fail to leave syndrome weight `≤ c_th |D|` and residual
within `5 K (c_th + 1) / 4 · |D|` of `S` is at most
`(|Q ⊕ κ| / (e Δ_G)) (2 e Δ_G q)^t / (1 - 2 e Δ_G q)`. -/
theorem prob_fails_le {Δ ΔG b : ℕ} {S : Submodule F2 (Q → F2)} {W t : ℕ}
    {m c₂ c_th η p q : ℝ} {w : Finset (Q ⊕ κ) → ℝ}
    [DecidableRel (parClusterGraph HX G N).Adj]
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ)
    (hc : IsParColoring HX G colour N) (hb : ∀ i, #(N i) ≤ b) (hb0 : 0 < b)
    (hmass : Mass HX G K colour W m c₂) (hm : 0 ≤ m) (hc₂ : 0 ≤ c₂) (hc_th : 0 < c_th)
    (hη : 1 - m * (c_th - 1 - c₂) / (2 * b * c_th) ≤ η) (hη0 : 0 < η) (hη1 : η < 1)
    {cyc : List γ} (hcyc : ∀ a, a ∈ cyc)
    (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht0 : 1 ≤ t)
    (hdeg : ∀ v, #((parClusterGraph HX G N).neighborFinset v) ≤ ΔG) (hΔG : 1 ≤ ΔG)
    (hls : IsLocalStochastic w (fun _ => p))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ ((1 + 2 * K) * (1 + Δ)))
    (hr : 2 * Real.exp 1 * ΔG * q < 1) :
    ∑ Φ with Fails HX G K colour S c_th η cyc Φ, w Φ ≤
      (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * ΔG) *
        (2 * Real.exp 1 * ΔG * q) ^ t / (1 - 2 * Real.exp 1 * ΔG * q) := by
  classical
  have hM : 1 ≤ (1 + 2 * K) * (1 + Δ) := Nat.mul_pos (by omega) (by omega)
  have h1 : ∑ Φ with Fails HX G K colour S c_th η cyc Φ, w Φ ≤
      ∑ Φ with ¬ NoFracPar HX G N ((1 + 2 * K) * (1 + Δ)) t Φ, w Φ := by
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => hls.nonneg _
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    intro hno
    obtain ⟨n, Ls, hn, hrun, hbad⟩ := hΦ
    exact hbad (decodes_of_noFracCluster hS0 hdist hkey hcol hc hb hb0 hmass hm hc₂ hc_th hη hη0
      hη1 hcyc ht hno hn hrun)
  have h2 := SimpleGraph.prob_exists_fracFaulty_connected_le (parClusterGraph HX G N) hM hdeg hΔG
    ht0 (hls.mono fun _ => hpq) (pow_nonneg hq0 _) hq0 hq1 le_rfl hr
  refine h1.trans (le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
    fun _ _ _ => hls.nonneg _) h2)
  simp only [mem_filter, mem_univ, true_and, NoFracPar, not_forall, not_lt] at hΦ ⊢
  obtain ⟨C, h1C, h2C, h3C⟩ := hΦ
  exact ⟨C, h1C, h2C, h3C⟩

end Parallel

end SingleShotPerc

/-! ## Concrete instantiations for HGP quantum expander and Gallager codes -/

namespace HGPSSF

open SingleShot SingleShotPerc

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-- Explicit degree bound `Δ_par(c, r)` of `parClusterGraph (hgpHX H H) (gen H) (hgpSyndromeNbhd H)`
for a parity-check matrix `H` with column weights `≤ c` and row weights `≤ r`. -/
def parClusterDeg (c r : ℕ) : ℕ :=
  (c + r) * (c + r) + (c + r) * (c + r) + (c + r) * (c * r) * (c + r) +
    (c + r) * (c * r) * (c + r) + (c + r) + (c + r) * (c * r) + (c + r) + (c * r) * (c + r)

theorem card_neighborFinset_parClusterGraph_hgp_le {c r : ℕ}
    (hcn : ∀ a, #(FlipDecoder.nbr H a) ≤ c) (hrn : ∀ b, #(rn H b) ≤ r)
    [DecidableRel (parClusterGraph (hgpHX H H) (gen H) (hgpSyndromeNbhd H)).Adj]
    (u : Qb κ ι ⊕ (κ × ι)) :
    #((parClusterGraph (hgpHX H H) (gen H) (hgpSyndromeNbhd H)).neighborFinset u) ≤
      parClusterDeg c r := by
  have hdQ : ∀ q : Qb κ ι, #(univ.filter fun k => hgpHX H H k q ≠ 0) ≤ c + r := by
    intro q
    have h1 := card_nbr_hgpHX_le (fun a => (hcn a).trans (Nat.le_add_right c r))
      (fun b => (hrn b).trans (Nat.le_add_left r c)) q
    simpa [FlipDecoder.nbr] using h1
  have hdK : ∀ k : κ × ι, #(univ.filter fun q : Qb κ ι => hgpHX H H k q ≠ 0) ≤ c + r := by
    rintro ⟨i, j⟩
    have hsub : (univ.filter fun q : Qb κ ι => hgpHX H H (i, j) q ≠ 0) ⊆
        ((rn H i).image fun a => Sum.inl (a, j)) ∪ ((FlipDecoder.nbr H j).image fun b => Sum.inr (i,
            b)) := by
      intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      simp only [mem_union, mem_image, rn, FlipDecoder.nbr, mem_filter, mem_univ, true_and]
      rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
      · simp only [hgpHX_apply_inl] at hq
        split_ifs at hq with hj
        · subst hj; exact Or.inl ⟨j₁, hq, rfl⟩
        · exact absurd rfl hq
      · simp only [hgpHX_apply_inr] at hq
        split_ifs at hq with hi
        · subst hi; exact Or.inr ⟨i₂, hq, rfl⟩
        · exact absurd rfl hq
    calc _ ≤ #(((rn H i).image fun a => Sum.inl (a, j)) ∪
            ((FlipDecoder.nbr H j).image fun b => Sum.inr (i, b))) := card_le_card hsub
      _ ≤ #((rn H i).image fun a => Sum.inl (a, j)) +
            #((FlipDecoder.nbr H j).image fun b => Sum.inr (i, b)) := card_union_le _ _
      _ ≤ #(rn H i) + #(FlipDecoder.nbr H j) := Nat.add_le_add card_image_le card_image_le
      _ ≤ r + c := Nat.add_le_add (hrn i) (hcn j)
      _ = c + r := add_comm r c
  have hgQ : ∀ q : Qb κ ι, #(univ.filter fun g : ι × κ => q ∈ gen H g) ≤ c + r := by
    intro q
    rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩
    · have hsub : (univ.filter fun g : ι × κ => Sum.inl (j₁, j₂) ∈ gen H g) ⊆
          (FlipDecoder.nbr H j₂).image fun b => (j₁, b) := by
        rintro ⟨a, b⟩ hg
        simp only [mem_filter, mem_univ, true_and, gen, hgpHZ_apply_inl] at hg
        split_ifs at hg with ha
        · subst ha
          exact mem_image.2 ⟨b, by simpa [FlipDecoder.nbr] using hg, rfl⟩
        · exact absurd rfl hg
      exact (card_le_card hsub).trans (card_image_le.trans ((hcn j₂).trans (Nat.le_add_right c r)))
    · have hsub : (univ.filter fun g : ι × κ => Sum.inr (i₁, i₂) ∈ gen H g) ⊆
          (rn H i₁).image fun a => (a, i₂) := by
        rintro ⟨a, b⟩ hg
        simp only [mem_filter, mem_univ, true_and, gen, hgpHZ_apply_inr] at hg
        split_ifs at hg with hb
        · subst hb
          exact mem_image.2 ⟨a, by simpa [rn] using hg, rfl⟩
        · exact absurd rfl hg
      exact (card_le_card hsub).trans (card_image_le.trans ((hrn i₁).trans (Nat.le_add_left r c)))
  have hw : ∀ g : ι × κ, #(gen H g) ≤ c + r := fun g =>
    (card_gen_le_add H g).trans (Nat.add_le_add (hcn g.1) (hrn g.2))
  have hnK : ∀ k : κ × ι, #(univ.filter fun g : ι × κ => k ∈ hgpSyndromeNbhd H g) ≤ c * r := by
    rintro ⟨i, j⟩
    have hsub : (univ.filter fun g : ι × κ => (i, j) ∈ hgpSyndromeNbhd H g) ⊆
        (rn H i) ×ˢ (FlipDecoder.nbr H j) := by
      rintro ⟨a, b⟩ hg
      simp only [mem_filter, mem_univ, true_and, hgpSyndromeNbhd, mem_product, FlipDecoder.nbr,
          rn] at hg ⊢
      exact hg
    calc _ ≤ #(rn H i ×ˢ FlipDecoder.nbr H j) := card_le_card hsub
      _ = #(rn H i) * #(FlipDecoder.nbr H j) := card_product _ _
      _ ≤ r * c := Nat.mul_le_mul (hrn i) (hcn j)
      _ = c * r := mul_comm r c
  have hb : ∀ g : ι × κ, #(hgpSyndromeNbhd H g) ≤ c * r := fun g => by
    rw [hgpSyndromeNbhd, card_product]
    exact Nat.mul_le_mul (hcn g.1) (hrn g.2)
  exact card_neighborFinset_parClusterGraph_le hdQ hdK hgQ hw hnK hb u

/-- **Parallel single-shot decoding of random linear-weight errors on HGP quantum expander codes**
(FGL Section 4, Theorem 30 failure-probability bound in `O(log |σ₀|)` parallel sweeps, with no
`Mass` hypothesis and no distance hypothesis). -/
theorem hgp_parallel_prob_fails_le {W c r t : ℕ} {p q : ℝ}
    {w : Finset (Qb κ ι ⊕ (κ × ι)) → ℝ}
    (hc0 : 0 < c) (hr0 : 0 < r)
    (hcn : ∀ a, #(FlipDecoder.nbr H a) ≤ c) (hrn : ∀ b, #(rn H b) ≤ r)
    (hA : UniqA40 H W) (hB : UniqB40 H W)
    (ht : (1 + 10 * (c + r + 1)) * t ≤ W) (ht0 : 1 ≤ t)
    (hls : IsLocalStochastic w (fun _ => p))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ (11 * (1 + (c + r))))
    (hr : 2 * Real.exp 1 * parClusterDeg c r * q < 1) :
    ∃ (colour : (ι × κ) → Fin ((c * r) ^ 2 + 1)) (η : ℝ),
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      0 < η ∧ η < 1 ∧
      ∑ Φ with Parallel.Fails (hgpHX H H) (gen H) 5 colour (stab H) 18 η
          (Finset.univ : Finset (Fin ((c * r) ^ 2 + 1))).toList Φ, w Φ ≤
        (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) / (Real.exp 1 * parClusterDeg c r) *
          (2 * Real.exp 1 * parClusterDeg c r * q) ^ t /
            (1 - 2 * Real.exp 1 * parClusterDeg c r * q) := by
  classical
  obtain ⟨colour, hcol, hNcard, hgencard⟩ := exists_isParColoring_hgp hcn hrn
  have hdist := zDistGE_of_uniq hA.exists_uniq hB.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  have hkey := key40 hA hB
  let χ : ℕ := (c * r) ^ 2 + 1
  let wg : ℕ := c + r
  let b : ℕ := c * r
  have hwg0 : 0 < wg := by omega
  have hb0 : 0 < b := Nat.mul_pos hc0 hr0
  have hχ0 : 0 < χ := Nat.succ_pos _
  have hmass : Mass (hgpHX H H) (gen H) 5 colour W (1 / (4 * (wg : ℝ) * (χ : ℝ))) 16 :=
    mass_of_key (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist hkey hgencard hwg0 colour hχ0
  set m : ℝ := 1 / (4 * (wg : ℝ) * (χ : ℝ))
  set η : ℝ := 1 - m * ((18 : ℝ) - 1 - 16) / (2 * (b : ℝ) * 18)
  have hm_pos : 0 < m := by positivity
  have hdenom : (2 : ℝ) ≤ 4 * (wg : ℝ) * (χ : ℝ) * (2 * (b : ℝ) * 18) := by
    have h1 : (1 : ℝ) ≤ wg := by exact_mod_cast hwg0
    have h2 : (1 : ℝ) ≤ χ := by exact_mod_cast hχ0
    have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb0
    have h12 : (1 : ℝ) ≤ (wg : ℝ) * (χ : ℝ) := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  have hη_eq : η = 1 - 1 / (4 * (wg : ℝ) * (χ : ℝ) * (2 * (b : ℝ) * 18)) := by
    simp only [η, m]
    field_simp
    ring
  have hη0 : 0 < η := by
    rw [hη_eq]
    have hlt : 1 / (4 * (wg : ℝ) * (χ : ℝ) * (2 * (b : ℝ) * 18)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hη1 : η < 1 := by
    rw [hη_eq]
    have hpos : 0 < 1 / (4 * (wg : ℝ) * (χ : ℝ) * (2 * (b : ℝ) * 18)) :=
      div_pos one_pos (by linarith)
    linarith
  have hcolHX : ∀ q : Qb κ ι, #(FlipDecoder.nbr (hgpHX H H) q) ≤ c + r :=
    card_nbr_hgpHX_le (fun a => (hcn a).trans (Nat.le_add_right c r))
      (fun b => (hrn b).trans (Nat.le_add_left r c))
  have hΔG : 1 ≤ parClusterDeg c r := by
    unfold parClusterDeg
    omega
  have hcyc : ∀ a : Fin χ, a ∈ (Finset.univ : Finset (Fin χ)).toList := fun a =>
    Finset.mem_toList.2 (Finset.mem_univ a)
  refine ⟨colour, η, hcol, hη0, hη1, ?_⟩
  exact Parallel.prob_fails_le (Δ := c + r) (ΔG := parClusterDeg c r) (b := b)
    (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist hkey hcolHX hcol hNcard hb0 hmass hm_pos.le
    (by norm_num) (by norm_num) le_rfl hη0 hη1 hcyc (by simpa using ht) ht0
    (card_neighborFinset_parClusterGraph_hgp_le hcn hrn) hΔG hls hq0 hq1 (by simpa using hpq) hr

set_option synthInstance.maxSize 1024 in
/-- **Linear-distance Gallager HGP codes with `O(log |σ₀|)`-sweep parallel single-shot decoding of
random linear-weight errors.** -/
theorem exists_gallager_parallel_random {b r c A t : ℕ} {p q : ℝ}
    (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r)
    (ht : (1 + 10 * (c + r + 1)) * t ≤ A + 1) (ht0 : 1 ≤ t)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ (11 * (1 + (c + r))))
    (hr : 2 * Real.exp 1 * parClusterDeg c r * q < 1) :
    ∃ (H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2)
      (colour : ((Fin b × Fin r) × (Fin c × Fin b)) → Fin ((c * r) ^ 2 + 1)) (η : ℝ),
      (∀ v, #(FlipDecoder.nbr H v) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      IsParColoring (hgpHX H H) (gen H) colour (hgpSyndromeNbhd H) ∧
      0 < η ∧ η < 1 ∧
      ∀ w : Finset (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕ ((Fin c × Fin b) × (Fin b × Fin r))) → ℝ,
        IsLocalStochastic w (fun _ => p) →
        ∑ Φ with Parallel.Fails (hgpHX H H) (gen H) 5 colour (stab H) 18 η
            (Finset.univ : Finset (Fin ((c * r) ^ 2 + 1))).toList Φ, w Φ ≤
          (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) / (Real.exp 1 * parClusterDeg c r) *
            (2 * Real.exp 1 * parClusterDeg c r * q) ^ t /
              (1 - 2 * Real.exp 1 * parClusterDeg c r * q) := by
  classical
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdistZ, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  obtain ⟨colour, hcol, hNcard, hgencard⟩ :=
    exists_isParColoring_hgp (fun a => (hcn a).le) (fun i => (hrn i).le)
  have hdist := zDistGE_of_uniq hUA40.exists_uniq hUB40.exists_uniq
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist
  have hkey := key40 hUA40 hUB40
  let χ : ℕ := (c * r) ^ 2 + 1
  let wg : ℕ := c + r
  let bN : ℕ := c * r
  have hwg0 : 0 < wg := by omega
  have hb0 : 0 < bN := Nat.mul_pos (by omega) (by omega)
  have hχ0 : 0 < χ := Nat.succ_pos _
  have hmass : Mass (hgpHX H H) (gen H) 5 colour (A + 1) (1 / (4 * (wg : ℝ) * (χ : ℝ))) 16 :=
    mass_of_key (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist hkey hgencard hwg0 colour hχ0
  set m : ℝ := 1 / (4 * (wg : ℝ) * (χ : ℝ))
  set η : ℝ := 1 - m * ((18 : ℝ) - 1 - 16) / (2 * (bN : ℝ) * 18)
  have hm_pos : 0 < m := by positivity
  have hdenom : (2 : ℝ) ≤ 4 * (wg : ℝ) * (χ : ℝ) * (2 * (bN : ℝ) * 18) := by
    have h1 : (1 : ℝ) ≤ wg := by exact_mod_cast hwg0
    have h2 : (1 : ℝ) ≤ χ := by exact_mod_cast hχ0
    have h3 : (1 : ℝ) ≤ bN := by exact_mod_cast hb0
    have h12 : (1 : ℝ) ≤ (wg : ℝ) * (χ : ℝ) := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  have hη_eq : η = 1 - 1 / (4 * (wg : ℝ) * (χ : ℝ) * (2 * (bN : ℝ) * 18)) := by
    simp only [η, m]
    field_simp
    ring
  have hη0 : 0 < η := by
    rw [hη_eq]
    have hlt : 1 / (4 * (wg : ℝ) * (χ : ℝ) * (2 * (bN : ℝ) * 18)) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  have hη1 : η < 1 := by
    rw [hη_eq]
    have hpos : 0 < 1 / (4 * (wg : ℝ) * (χ : ℝ) * (2 * (bN : ℝ) * 18)) :=
      div_pos one_pos (by linarith)
    linarith
  have hcolHX : ∀ q, #(FlipDecoder.nbr (hgpHX H H) q) ≤ c + r :=
    card_nbr_hgpHX_le (fun a => (hcn a).le.trans (Nat.le_add_right c r))
      (fun i => (hrn i).le.trans (Nat.le_add_left r c))
  have hΔG : 1 ≤ parClusterDeg c r := by
    unfold parClusterDeg
    omega
  have hcyc : ∀ a : Fin χ, a ∈ (Finset.univ : Finset (Fin χ)).toList := fun a =>
    Finset.mem_toList.2 (Finset.mem_univ a)
  exact ⟨H, colour, η, hcn, hrn, hrate, hdistX, hdistZ, hcol, hη0, hη1, fun w hls =>
    Parallel.prob_fails_le (Δ := c + r) (ΔG := parClusterDeg c r) (b := bN)
      (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist hkey hcolHX hcol hNcard hb0 hmass hm_pos.le
      (by norm_num) (by norm_num) le_rfl hη0 hη1 hcyc (by simpa using ht) ht0
      (card_neighborFinset_parClusterGraph_hgp_le (fun a => (hcn a).le) (fun i => (hrn i).le))
      hΔG hls hq0 hq1 (by simpa using hpq) hr⟩

end HGPSSF
