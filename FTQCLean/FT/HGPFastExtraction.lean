/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BipartiteEdgeColoring
import FTQCLean.FT.HGPSingleShotPhysGuarantee

/-!
# Depth-`3 D + 2` even-overlap bare-ancilla extraction slots for hypergraph-product codes

In `FTQCLean/FT/ExtractionCompat.lean`, `HGPSSF.exists_xfirst_hgp` builds an `XFirst` bare-ancilla
syndrome extraction slot of depth `2 (3 D - 1) + 2 = 6 D` for `hgp H H` (bits and checks of `H` of
degree at most `D ≥ 1`) by greedy edge colouring of `hgpHX H H`. As noted in
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex` (§3 and §4), even a greedy colouring of
both check matrices together (ignoring the even-overlap parity condition) uses `4 D + 1` steps.

Using König's bipartite edge-colouring theorem (`BipartiteEdgeColoring.exists_proper_of_degree_le`),
this file constructs much shorter bare-ancilla extraction slots for arbitrary (not necessarily
symmetric) hypergraph-product codes `hgp H₁ H₂` with base degrees at most `D₁, D₂ ≥ 1`:

1. **König single-matrix schedule (`ExtractionSchedule.exists_valid_konig`)**: any binary matrix
   `H` of row and column weights at most `D ≥ 1` has a valid schedule of depth `D` (exact optimum,
   improving the greedy `2 D - 1`).
2. **Staggered `EvenOrder` slot of depth `2 D₁ + D₂ + 2` (`HGPSSF.exists_evenOrder_hgp_asym`)**:
   given `D₁`- and `D₂`-colourings `χ₁`, `χ₂` of `H₁` and `H₂`, place the four CNOT sub-blocks in
   three consecutive bands of lengths `D₁`, `D₂`, `D₁`:
   * `hgpHX` on `.inl` (`H₁ ⊗ I`): steps `1, …, D₁` (`1 + χ₁ i₁ j₁`);
   * `hgpHX` on `.inr` (`I ⊗ H₂ᵀ`) **and** `hgpHZ` on `.inl` (`I ⊗ H₂`): steps
     `D₁ + 1, …, D₁ + D₂` (`1 + D₁ + χ₂ i₂ j₂`, acting on disjoint data sublattices `.inr` vs
     `.inl` and disjoint ancillas!);
   * `hgpHZ` on `.inr` (`H₁ᵀ ⊗ I`): steps `D₁ + D₂ + 1, …, 2 D₁ + D₂` (`1 + D₁ + D₂ + χ₁ i₁ j₁`).
   Every `X`-check precedes every `Z`-check on *every* shared qubit (`τX c q < τZ c' q` on both
   `.inl` and `.inr`), so both `cross` and `evenZBeforeX` hold unconditionally with zero overlap
   inversions.
3. **Symmetric `hgp H H` in depth `3 D + 2` (`HGPSSF.exists_evenOrder_hgp_threeD`)**: setting
   `H₁ = H₂ = H`, `D₁ = D₂ = D` yields an `ExtractionSchedule.EvenOrder` slot of `3 D + 2` time
   steps — strictly shorter than `6 D` for every `D ≥ 1` (`HGPSSF.threeD_add_two_lt_sixD`, nearly
   `2×` faster) and strictly shorter than even the `4 D + 1` greedy interleaved benchmark for
   every `D ≥ 2` (`HGPSSF.threeD_add_two_lt_fourD_add_one`).
4. **Strictly `XFirst` slot in depth `4 D + 2` (`HGPSSF.exists_xfirst_hgp_fourD`)**: König
   colouring of `hgpHX H H` in `2 D` steps gives an `XFirst` slot of `4 D + 2` steps (down from
   `6 D`).
5. **Single-shot physical fault effects & constant-overhead protocol**
   (`PhysEff.exists_hgp_eff_threeD`, `SingleShotCSSFamily.constant_overhead_protocol_phys_threeD`):
   wires the `3 D + 2` `EvenOrder` slot directly into `PhysEff` and the full constant-overhead HGP
   physical protocol, preserving the spread bound `sc = 2 D` while cutting both the extraction slot
   depth `S₀` and the coordinate multiplicity bound `K'` from `6 D` down to `3 D + 2`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5 and 7;
D. König (1916); `docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`.

## Main statements

* `ExtractionSchedule.exists_valid_konig`: König `D`-step valid schedule for a matrix of row and
  column weights at most `D`.
* `HGPSSF.exists_evenOrder_hgp_asym`: `EvenOrder` slot of depth `2 D₁ + D₂ + 2` for `hgp H₁ H₂`.
* `HGPSSF.exists_evenOrder_hgp_threeD`: `EvenOrder` slot of depth `3 D + 2` for `hgp H H`.
* `HGPSSF.exists_xfirst_hgp_fourD`: `XFirst` slot of depth `4 D + 2` for `hgp H H`.
* `PhysEff.exists_hgp_eff_threeD`: `hgp H H` physical fault effects with spreads `≤ 2 D` and
  multiplicities `≤ 3 D + 2`.
* `SingleShotCSSFamily.constant_overhead_protocol_phys_threeD`: full constant-overhead HGP
  physical protocol running with `S₀ = K' = 3 D + 2`.
-/

open Finset Matrix

namespace ExtractionSchedule

variable {C Q : Type*} [Fintype C] [Fintype Q]

/-- **König's theorem for bare-ancilla CNOT schedules**: any binary matrix `H` whose rows and
columns have weight at most `D ≥ 1` admits a valid schedule of exact depth `D`. -/
theorem exists_valid_konig (H : Matrix C Q F2) {D : ℕ} (hD : 1 ≤ D)
    (hrow : ∀ c, #(univ.filter fun q => H c q ≠ 0) ≤ D)
    (hcol : ∀ q, #(univ.filter fun c => H c q ≠ 0) ≤ D) :
    ∃ τ : C → Q → Fin D, Valid H τ := by
  classical
  let P : Finset (C × Q) := univ.filter fun p => H p.1 p.2 ≠ 0
  have hL : ∀ c, BipartiteEdgeColoring.degL P c ≤ D := fun c => by
    have hcard : BipartiteEdgeColoring.degL P c = #(univ.filter fun q => H c q ≠ 0) := by
      unfold BipartiteEdgeColoring.degL
      refine Finset.card_nbij' (fun p => p.2) (fun q => (c, q)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P, mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1
      · intro q hq
        simp only [P, mem_coe, mem_filter, mem_univ, true_and] at hq ⊢
        exact ⟨hq, trivial⟩
      · intro p hp
        simp only [P, mem_coe, mem_filter, mem_univ, true_and] at hp
        exact Prod.ext hp.2.symm rfl
      · intro _ _; rfl
    exact hcard.le.trans (hrow c)
  have hR : ∀ q, BipartiteEdgeColoring.degR P q ≤ D := fun q => by
    have hcard : BipartiteEdgeColoring.degR P q = #(univ.filter fun c => H c q ≠ 0) := by
      unfold BipartiteEdgeColoring.degR
      refine Finset.card_nbij' (fun p => p.1) (fun c => (c, q)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P, mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1
      · intro c hc
        simp only [P, mem_coe, mem_filter, mem_univ, true_and] at hc ⊢
        exact ⟨hc, trivial⟩
      · intro p hp
        simp only [P, mem_coe, mem_filter, mem_univ, true_and] at hp
        exact Prod.ext rfl hp.2.symm
      · intro _ _; rfl
    exact hcard.le.trans (hcol q)
  obtain ⟨col, hlt, hprop⟩ := BipartiteEdgeColoring.exists_proper_of_degree_le P hL hR
  let τ : C → Q → Fin D := fun c q =>
    if h : H c q ≠ 0 then ⟨col (c, q), hlt (c, q) (mem_filter.2 ⟨mem_univ _, h⟩)⟩
    else ⟨0, by omega⟩
  refine ⟨τ, ?_, ?_⟩
  · intro c q q' hq hq' hne heq
    have hval := congrArg Fin.val heq
    simp only [τ, dite_eq_left hq, dite_eq_left hq'] at hval
    exact hprop (c, q) (mem_filter.2 ⟨mem_univ _, hq⟩) (c, q') (mem_filter.2 ⟨mem_univ _, hq'⟩)
      (fun h => hne (congrArg Prod.snd h)) (Or.inl rfl) hval
  · intro c c' q hc hc' hne heq
    have hval := congrArg Fin.val heq
    simp only [τ, dite_eq_left hc, dite_eq_left hc'] at hval
    exact hprop (c, q) (mem_filter.2 ⟨mem_univ _, hc⟩) (c', q) (mem_filter.2 ⟨mem_univ _, hc'⟩)
      (fun h => hne (congrArg Prod.fst h)) (Or.inr rfl) hval

end ExtractionSchedule

namespace HGPSSF

open ExtractionSchedule

section Asym

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **Staggered `EvenOrder` bare-ancilla extraction slot of depth `2 D₁ + D₂ + 2`** for an
arbitrary hypergraph-product code `hgp H₁ H₂` whose factor matrices have row and column weights at
most `D₁ ≥ 1` and `D₂ ≥ 1`. Every `X`-check precedes every `Z`-check on every shared data qubit
(so `evenZBeforeX` holds termwise with zero inversions), while the `hgpHX` vertical CNOTs on
`.inr` and the `hgpHZ` vertical CNOTs on `.inl` execute simultaneously in the middle band of `D₂`
steps. -/
theorem exists_evenOrder_hgp_asym {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {D₁ D₂ : ℕ}
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hrow₁ : ∀ i, #(univ.filter fun j => H₁ i j ≠ 0) ≤ D₁)
    (hcol₁ : ∀ j, #(univ.filter fun i => H₁ i j ≠ 0) ≤ D₁)
    (hrow₂ : ∀ i, #(univ.filter fun j => H₂ i j ≠ 0) ≤ D₂)
    (hcol₂ : ∀ j, #(univ.filter fun i => H₂ i j ≠ 0) ≤ D₂) :
    ∃ (τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin (2 * D₁ + D₂ + 2))
      (τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin (2 * D₁ + D₂ + 2)),
      EvenOrder (hgpHX H₁ H₂) (hgpHZ H₁ H₂) τX τZ := by
  obtain ⟨χ₁, hχ₁⟩ := exists_valid_konig H₁ hD₁ hrow₁ hcol₁
  obtain ⟨χ₂, hχ₂⟩ := exists_valid_konig H₂ hD₂ hrow₂ hcol₂
  let τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin (2 * D₁ + D₂ + 2) := fun c q =>
    match q with
    | .inl (j₁, _) => ⟨1 + χ₁ c.1 j₁, by have := (χ₁ c.1 j₁).isLt; omega⟩
    | .inr (_, i₂) => ⟨1 + D₁ + χ₂ i₂ c.2, by have := (χ₂ i₂ c.2).isLt; omega⟩
  let τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin (2 * D₁ + D₂ + 2) := fun c' q =>
    match q with
    | .inl (_, j₂) => ⟨1 + D₁ + χ₂ c'.2 j₂, by have := (χ₂ c'.2 j₂).isLt; omega⟩
    | .inr (i₁, _) => ⟨1 + D₁ + D₂ + χ₁ i₁ c'.1, by have := (χ₁ i₁ c'.1).isLt; omega⟩
  have hlt : ∀ c c' q, (τX c q : ℕ) < τZ c' q := by
    intro ⟨i₁, j₂⟩ ⟨j₁, i₂⟩ q
    rcases q with ⟨j₁', j₂'⟩ | ⟨i₁', i₂'⟩
    · simp only [τX, τZ]
      have := (χ₁ i₁ j₁').isLt
      omega
    · simp only [τX, τZ]
      have := (χ₂ i₂' j₂).isLt
      omega
  refine ⟨τX, τZ, ?_⟩
  refine
    { two_le := by omega
      posX := fun c q => by rcases q with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [τX]
      lastX := fun c q => by
        rcases q with ⟨j₁, _⟩ | ⟨_, i₂⟩
        · have := (χ₁ c.1 j₁).isLt; simp [τX]; omega
        · have := (χ₂ i₂ c.2).isLt; simp [τX]; omega
      posZ := fun c' q => by rcases q with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [τZ]
      lastZ := fun c' q => by
        rcases q with ⟨_, j₂⟩ | ⟨i₁, _⟩
        · have := (χ₂ c'.2 j₂).isLt; simp [τZ]; omega
        · have := (χ₁ i₁ c'.1).isLt; simp [τZ]; omega
      validX := ⟨?_, ?_⟩
      validZ := ⟨?_, ?_⟩
      cross := fun c c' q _ _ he => (hlt c c' q).ne (congrArg Fin.val he)
      evenZBeforeX := fun c c' =>
        sum_eq_zero fun q _ => ite_eq_right (hlt c c' q).not_gt }
  · intro ⟨i₁, j₂⟩ q q' hq hq' hne heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁, j₂a⟩ | ⟨i₁a, i₂⟩ <;> rcases q' with ⟨j₁', j₂b⟩ | ⟨i₁b, i₂'⟩
    · simp only [hgpHX_apply_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
      rcases hq with ⟨rfl, h1⟩
      rcases hq' with ⟨rfl, h2⟩
      have hjne : j₁ ≠ j₁' := fun h => hne (by subst h; rfl)
      simp only [τX] at hval
      exact hχ₁.1 i₁ j₁ j₁' h1 h2 hjne (Fin.ext (by omega))
    · simp only [τX] at hval
      have := (χ₁ i₁ j₁).isLt
      omega
    · simp only [τX] at hval
      have := (χ₁ i₁ j₁').isLt
      omega
    · simp only [hgpHX_apply_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
      rcases hq with ⟨rfl, h1⟩
      rcases hq' with ⟨rfl, h2⟩
      have hine : i₂ ≠ i₂' := fun h => hne (by subst h; rfl)
      simp only [τX] at hval
      exact hχ₂.2 i₂ i₂' j₂ h1 h2 hine (Fin.ext (by omega))
  · intro ⟨i₁, j₂⟩ ⟨i₁', j₂'⟩ q hc hc' hne heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁, j₂q⟩ | ⟨i₁q, i₂⟩
    · simp only [hgpHX_apply_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc hc'
      rcases hc with ⟨rfl, h1⟩
      rcases hc' with ⟨rfl, h2⟩
      have hine : i₁ ≠ i₁' := fun h => hne (by subst h; rfl)
      simp only [τX] at hval
      exact hχ₁.2 i₁ i₁' j₁ h1 h2 hine (Fin.ext (by omega))
    · simp only [hgpHX_apply_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc hc'
      rcases hc with ⟨rfl, h1⟩
      rcases hc' with ⟨rfl, h2⟩
      have hjne : j₂ ≠ j₂' := fun h => hne (by subst h; rfl)
      simp only [τX] at hval
      exact hχ₂.1 i₂ j₂ j₂' h1 h2 hjne (Fin.ext (by omega))
  · intro ⟨j₁, i₂⟩ q q' hq hq' hne heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁a, j₂⟩ | ⟨i₁, i₂a⟩ <;> rcases q' with ⟨j₁b, j₂'⟩ | ⟨i₁', i₂b⟩
    · simp only [hgpHZ_apply_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
      rcases hq with ⟨rfl, h1⟩
      rcases hq' with ⟨rfl, h2⟩
      have hjne : j₂ ≠ j₂' := fun h => hne (by subst h; rfl)
      simp only [τZ] at hval
      exact hχ₂.1 i₂ j₂ j₂' h1 h2 hjne (Fin.ext (by omega))
    · simp only [τZ] at hval
      have := (χ₂ i₂ j₂).isLt
      omega
    · simp only [τZ] at hval
      have := (χ₂ i₂ j₂').isLt
      omega
    · simp only [hgpHZ_apply_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
      rcases hq with ⟨rfl, h1⟩
      rcases hq' with ⟨rfl, h2⟩
      have hine : i₁ ≠ i₁' := fun h => hne (by subst h; rfl)
      simp only [τZ] at hval
      exact hχ₁.2 i₁ i₁' j₁ h1 h2 hine (Fin.ext (by omega))
  · intro ⟨j₁, i₂⟩ ⟨j₁', i₂'⟩ q hc hc' hne heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁q, j₂⟩ | ⟨i₁, i₂q⟩
    · simp only [hgpHZ_apply_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc hc'
      rcases hc with ⟨rfl, h1⟩
      rcases hc' with ⟨rfl, h2⟩
      have hine : i₂ ≠ i₂' := fun h => hne (by subst h; rfl)
      simp only [τZ] at hval
      exact hχ₂.2 i₂ i₂' j₂ h1 h2 hine (Fin.ext (by omega))
    · simp only [hgpHZ_apply_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc hc'
      rcases hc with ⟨rfl, h1⟩
      rcases hc' with ⟨rfl, h2⟩
      have hjne : j₁ ≠ j₁' := fun h => hne (by subst h; rfl)
      simp only [τZ] at hval
      exact hχ₁.1 i₁ j₁ j₁' h1 h2 hjne (Fin.ext (by omega))

end Asym

section Sym

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Depth-`3 D + 2` `EvenOrder` bare-ancilla extraction slot for `hgp H H`** (Gottesman,
`arXiv:1310.2984v3`, Section 5; `docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`). When
every bit and check of `H` has degree at most `D ≥ 1`, `hgp H H` admits a valid even-overlap
bare-ancilla extraction slot of `3 D + 2` time steps (down from `6 D` in `exists_xfirst_hgp`, and
strictly shorter than even the `4 D + 1` greedy interleaved benchmark for `D ≥ 2`). -/
theorem exists_evenOrder_hgp_threeD {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D)
    (hcn : ∀ j, #(cn H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (3 * D + 2))
      (τZ : ι × κ → Qb κ ι → Fin (3 * D + 2)),
      EvenOrder (hgpHX H H) (hgpHZ H H) τX τZ := by
  have heq : 2 * D + D + 2 = 3 * D + 2 := by omega
  have hrow : ∀ i, #(univ.filter fun j => H i j ≠ 0) ≤ D := fun i => by simpa [rn] using hrn i
  have hcol : ∀ j, #(univ.filter fun i => H i j ≠ 0) ≤ D := fun j => by simpa [cn] using hcn j
  obtain ⟨τX, τZ, h⟩ := exists_evenOrder_hgp_asym hD hD hrow hcol hrow hcol
  exact ⟨fun c q => Fin.cast heq (τX c q), fun c q => Fin.cast heq (τZ c q),
    { two_le := by omega
      posX := fun c q => by simpa using h.posX c q
      lastX := fun c q => by simpa [heq] using h.lastX c q
      posZ := fun c q => by simpa using h.posZ c q
      lastZ := fun c q => by simpa [heq] using h.lastZ c q
      validX := h.validX.map (Fin.cast_injective heq)
      validZ := h.validZ.map (Fin.cast_injective heq)
      cross := fun c c' q h1 h2 hc => h.cross c c' q h1 h2 (Fin.cast_injective heq hc)
      evenZBeforeX := fun c c' => by simpa using h.evenZBeforeX c c' }⟩

/-- **Strictly `XFirst` bare-ancilla extraction slot of depth `4 D + 2` for `hgp H H`** via
König's theorem on `hgpHX H H` (row and column degrees at most `2 D`), improving `exists_xfirst_hgp`
from `6 D` to `4 D + 2`. -/
theorem exists_xfirst_hgp_fourD {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D)
    (hcn : ∀ j, #(cn H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (2 * D))
      (τZ : ι × κ → Qb κ ι → Fin (2 * D)),
      Valid (hgpHX H H) τX ∧ Valid (hgpHZ H H) τZ ∧
        XFirst (hgpHX H H) (hgpHZ H H) (slotFst τX) (slotSnd τZ) := by
  have hrow : ∀ c, #(univ.filter fun q => hgpHX H H c q ≠ 0) ≤ 2 * D := fun c => by
    have := card_row_hgpHX_le hcn hrn c; omega
  have hcol : ∀ q, #(univ.filter fun c => hgpHX H H c q ≠ 0) ≤ 2 * D := fun q => by
    have h1 : #(FlipDecoder.nbr (hgpHX H H) q) ≤ D := card_nbr_hgpHX_le hcn hrn q
    have h2 : #(univ.filter fun c => hgpHX H H c q ≠ 0) = #(FlipDecoder.nbr (hgpHX H H) q) := by
      simp [FlipDecoder.nbr]
    omega
  obtain ⟨τ, hτ⟩ := exists_valid_konig (hgpHX H H) (by omega) hrow hcol
  exact ⟨τ, _, hτ, valid_hgpHZ_of_hgpHX hτ, XFirst.slot hτ (valid_hgpHZ_of_hgpHX hτ)⟩

/-- `3 D + 2 < 6 D` for every `D ≥ 1` (strictly shorter than `exists_xfirst_hgp`). -/
theorem threeD_add_two_lt_sixD {D : ℕ} (hD : 1 ≤ D) : 3 * D + 2 < 6 * D := by omega

/-- `3 D + 2 < 4 D + 1` for every `D ≥ 2` (strictly shorter than the greedy interleaved slot). -/
theorem threeD_add_two_lt_fourD_add_one {D : ℕ} (hD : 2 ≤ D) : 3 * D + 2 < 4 * D + 1 := by omega

end Sym

end HGPSSF

namespace PhysEff

open ConstantOverheadCircuit SingleShotSpace ExtractionSchedule HGPSSF

section HGPThreeD

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

set_option synthInstance.maxSize 4096 in
/-- **Physical fault effects for `hgp H H` with `S₀ = 3 D + 2` (`EvenOrder`)** (Gottesman,
`arXiv:1310.2984v3`, Sections 5 and 7; improves `PhysEff.exists_hgp_eff` from `S₀ = K' = 6 D` to
`S₀ = K' = 3 D + 2` while keeping spread `sc = 2 D`). -/
theorem exists_hgp_eff_threeD {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D)
    (hcn : ∀ j, #(cn H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (3 * D + 2))
      (τZ : ι × κ → Qb κ ι → Fin (3 * D + 2)),
      EvenOrder (hgpHX H H) (hgpHZ H H) τX τZ ∧
      ∀ {B T s : ℕ} (slot : Fin B → Fin s) (live : Fin T → Fin B → Bool)
        (partner : Fin T → Fin B → Option (Fin B)) (isTgt : Fin T → Fin B → Bool),
        (∀ t i₁ i₂ i', partner t i₁ = some i' → partner t i₂ = some i' → i₁ = i₂) →
        (∀ l, #(effX (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤ 2 * D) ∧
        (∀ l, #(effZ (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤ 2 * D) ∧
        (∀ e : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) (s * (3 * D + 2)) T,
          #(univ.filter fun l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B T (3 * D + 2) s =>
              e ∈ effX (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤ 3 * D + 2) ∧
        (∀ e : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) (s * (3 * D + 2)) T,
          #(univ.filter fun l : EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B T (3 * D + 2) s =>
              e ∈ effZ (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤ 3 * D + 2) := by
  obtain ⟨τX, τZ, h⟩ := exists_evenOrder_hgp_threeD hD hcn hrn
  have h2 : max 2 (D + D) = 2 * D := by omega
  refine ⟨τX, τZ, h, fun slot live partner isTgt hp => ⟨fun l => ?_, fun l => ?_,
    mult_effX_le_of_evenOrder h hp, mult_effZ_le_of_evenOrder h hp⟩⟩
  · exact h2 ▸ card_effX_le_of_evenOrder h (card_row_hgpHZ_le hcn hrn) l
  · exact h2 ▸ card_effZ_le_of_evenOrder h (card_row_hgpHX_le hcn hrn) l

end HGPThreeD

end PhysEff

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotBlocks HGPSSF FTQCLean FTQCLean.Tower ExtractionSchedule
  SingleShotSpace
open FTQCLean.Tower.Steane (pairBudgetExp)

set_option synthInstance.maxSize 4096 in
/-- **Constant-overhead HGP physical protocol with depth-`3 D + 2` `EvenOrder` extraction slots**
(Gottesman, `arXiv:1310.2984v3`, Sections 5 and 7; improves
`SingleShotCSSFamily.constant_overhead_protocol_phys` from slot depth and multiplicity
`S₀ = K' = 6 D` down to `S₀ = K' = 3 D + 2` via `HGPSSF.exists_evenOrder_hgp_threeD`). -/
theorem constant_overhead_protocol_phys_threeD {κ ι : ℕ → Type} [∀ m, Fintype (κ m)]
    [∀ m, Fintype (ι m)] [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        ∀ Nt Ni : ℕ, Nt + Ni ≤ V ^ βt →
        ∀ (tele : Fin Nt → TeleGate B) (link : Fin Nt → Option (Fin B × Fin B))
          (hlink : ∀ k e, link k = some e → e.1 ≠ e.2) (G : Fin Nt → HGPCSSGate (F.H m))
          (i₁ i₂ : Fin Ni → Fin B) (V0 : Fin Ni → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))),
          Nonempty (F.protocol s hs (3 * D + 2) βt pairBudgetExp V m B Nt Ni tele link
            hlink G i₁ i₂ V0).PhysData ∧
          (F.protocol s hs (3 * D + 2) βt pairBudgetExp V m B Nt Ni tele link hlink G
            i₁ i₂ V0).PhysGuarantee
            (η / R * W) (C * (Nat.log 2 V + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ pairBudgetExp)
            (2 * D) (3 * D + 2) pT ε := by
  have hD := F.one_le_deg
  obtain ⟨s, hs, h⟩ := F.constant_overhead_protocol hη
  obtain ⟨pT, hpT, h2⟩ := h (3 * D + 2) (2 * D) (3 * D + 2) (by omega) (by omega)
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h3⟩ := h2 βt
  refine ⟨C, C', K₀, c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, h4, hN, h5, h6⟩ := h3 ε hε V W hVW
  refine ⟨m, B, h4, hN, h5, fun Nt Ni hNi tele link hlink G i₁ i₂ V0 => ⟨?_, ?_⟩⟩
  · obtain ⟨τX, τZ, heo⟩ := exists_evenOrder_hgp_threeD hD (F.card_cn_le m) (F.card_rn_le m)
    exact ⟨{ enc := fun _ => Classical.choice (PivotBasis.nonempty _)
             τX := τX
             τZ := τZ
             evenOrder := heo
             finalBasis := fun _ => false }⟩
  · have g := h6 Nt Ni hNi tele link hlink G i₁ i₂ V0
    exact { g with
      physBoundIn := fun p hp => CSSProtocol.physBoundIn_of_towerBound _ hD (F.card_cn_le m)
        (F.card_rn_le m) (g.towerBound p hp)
      physBound := fun p hp => CSSProtocol.physBound_of_towerBound _ hD (F.card_cn_le m)
        (F.card_rn_le m) (g.towerBound p hp) }

end SingleShotCSSFamily
