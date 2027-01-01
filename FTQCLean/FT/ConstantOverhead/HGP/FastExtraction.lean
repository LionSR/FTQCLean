/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.BipartiteEdgeColoring
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.PhysGuarantee

/-!
# Optimal-depth palindromic even-overlap bare-ancilla extraction slots for HGP codes

In `FTQCLean/FT/ConstantOverhead/Protocol/ExtractionCompat.lean`, `HGPSSF.exists_xfirst_hgp` builds
an `XFirst` bare-ancilla syndrome extraction slot of depth `2 (3 D - 1) + 2 = 6 D` for `hgp H H`
(bits and checks of `H` of degree at most `D ≥ 1`) by greedy edge colouring of `hgpHX H H`. As noted
in `docs/paper-gaps/gottesman_bare_ancilla_extraction.tex` (§3 and §4), even a greedy colouring of
both check matrices together (ignoring the even-overlap parity condition) uses `4 D + 1` steps.

Using König's bipartite edge-colouring theorem (`BipartiteEdgeColoring.exists_proper_of_degree_le`),
this file constructs much shorter bare-ancilla extraction slots for arbitrary (not necessarily
symmetric) hypergraph-product codes `hgp H₁ H₂` with base degrees at most `D₁, D₂ ≥ 1`:

1. **König single-matrix schedule (`ExtractionSchedule.exists_valid_konig`)**: any binary matrix
   `H` of row and column weights at most `D ≥ 1` has a valid schedule of depth `D` (exact optimum,
   improving the greedy `2 D - 1`).
2. **Staggered `EvenOrder` slot of depth `2 D₁ + D₂ + 2` (`HGPSSF.exists_evenOrder_hgp_asym`)**
   and symmetric `3 D + 2` (`HGPSSF.exists_evenOrder_hgp_threeD`): zero-inversion three-band
   schedule where every `X`-check precedes every `Z`-check on every shared qubit.
3. **Palindromic `EvenOrder` slot of optimal depth `D₁ + D₂ + (D₁ % 2) + 2`**
   (`HGPSSF.exists_evenOrder_hgp_palindromic_asym`) and **symmetric `2 D + (D % 2) + 2`**
   (`HGPSSF.exists_evenOrder_hgp_twoD`): given König colourings `χ₁ < D₁` and `χ₂ < D₂`, set
   `L = (D₁ + 1) / 2` and `S = 2 L + D₂ = D₁ + D₂ + (D₁ % 2)`. Place the middle symmetric band
   `B = [L, L + D₂ - 1]` (fixed under reversal `x ↦ (S - 1) - x`) and its complement
   `[0, L - 1] ∪ [L + D₂, S - 1]`:
   * `τX` on `.inl` (`H₁ ⊗ I`): `1 + f(χ₁)` with `f(a) = if a < L then a else a + D₂` (`∉ B`);
   * `τZ` on `.inl` (`I ⊗ H₂`): `1 + g(χ₂)` with `g(b) = L + b` (`∈ B`);
   * `τX` on `.inr` (`I ⊗ H₂ᵀ`): `1 + h(χ₂)` with `h(b) = (S - 1) - g(b)` (`∈ B`);
   * `τZ` on `.inr` (`H₁ᵀ ⊗ I`): `1 + k(χ₁)` with `k(a) = (S - 1) - f(a)` (`∉ B`).
   Disjointness of `B` and `Bᶜ` eliminates all ancilla, data, and cross-sector collisions, while
   the reversal symmetry gives `k(a) < h(b) ↔ g(b) < f(a)` identically: on every overlapping pair
   of checks `(c, c')`, the `.inl` and `.inr` shared qubits either both have `τZ < τX` or neither
   does, so `evenZBeforeX` vanishes identically in `F₂`!
   - When `D` is even (`2 D + 2`), this **matches the exact degree lower bound**
     `rowWeight + 2 ≤ S₀` (`ExtractionSchedule.EvenOrder.row_weight_add_two_le_X`,
     `ExtractionSchedule.EvenOrder.row_weight_add_two_le_Z`) to the single time step;
   - When `D` is odd (`2 D + 3`), it is within `+1` step of the degree lower bound, cutting `6 D`
     by nearly `3×` and improving `3 D + 2` for every `D ≥ 2`.
4. **Strictly `XFirst` slot in depth `4 D + 2` (`HGPSSF.exists_xfirst_hgp_fourD`)**.
5. **Single-shot physical fault effects & constant-overhead protocol**
   (`PhysEff.exists_hgp_eff_twoD`, `SingleShotCSSFamily.constant_overhead_protocol_phys_twoD`,
   alongside the `3 D + 2` versions): wires the `2 D + (D % 2) + 2` palindromic `EvenOrder` slot
   directly into `PhysEff` and the full constant-overhead HGP physical protocol, keeping spread
   `sc = 2 D` while cutting both `S₀` and `K'` from `6 D` all the way down to `2 D + (D % 2) + 2`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5 and 7;
D. König (1916); M. A. Tremblay, N. Delfosse, M. E. Beverland, `arXiv:2109.14609`, Theorem 1;
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`.

## Main statements

* `ExtractionSchedule.exists_valid_konig`: König `D`-step valid schedule for a matrix of row and
  column weights at most `D`.
* `ExtractionSchedule.EvenOrder.row_weight_add_two_le_X`, `row_weight_add_two_le_Z`: exact degree
  lower bound `rowWeight + 2 ≤ S₀` for every `EvenOrder` bare-ancilla slot.
* `HGPSSF.exists_evenOrder_hgp_palindromic_asym`: palindromic `EvenOrder` slot of depth
  `D₁ + D₂ + (D₁ % 2) + 2` for arbitrary `hgp H₁ H₂` (exact `D₁ + D₂ + 2` whenever `D₁` is even).
* `HGPSSF.exists_evenOrder_hgp_twoD`: palindromic `EvenOrder` slot of depth `2 D + (D % 2) + 2`
  for `hgp H H` (`2 D + 2` for even `D`, `2 D + 3` for odd `D`).
* `HGPSSF.exists_evenOrder_hgp_asym`, `HGPSSF.exists_evenOrder_hgp_threeD`: zero-inversion slots
  of depths `2 D₁ + D₂ + 2` and `3 D + 2`.
* `PhysEff.exists_hgp_eff_twoD`, `SingleShotCSSFamily.constant_overhead_protocol_phys_twoD`:
  physical fault effects and full constant-overhead HGP protocol at `S₀ = K' = 2 D + (D % 2) + 2`.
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

/-- **Exact degree lower bound for every `EvenOrder` bare-ancilla slot (`X` checks)**: every
`X`-check row weight satisfies `w(c) + 2 ≤ S₀`, since all `w(c)` CNOTs of check `c` take distinct
time steps strictly between preparation (`0`) and measurement (`S₀ - 1`). -/
theorem EvenOrder.row_weight_add_two_le_X {CX CZ Q : Type*} [Fintype Q] {S₀ : ℕ}
    {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2} {τX : CX → Q → Fin S₀} {τZ : CZ → Q → Fin S₀}
    (h : EvenOrder HX HZ τX τZ) (c : CX) :
    #(univ.filter fun q => HX c q ≠ 0) + 2 ≤ S₀ := by
  have htwo := h.two_le
  have hle : #(univ.filter fun q => HX c q ≠ 0) ≤ S₀ - 2 := by
    let f : Q → Fin (S₀ - 2) := fun q =>
      ⟨(τX c q : ℕ) - 1, by have h1 := h.posX c q; have h2 := h.lastX c q; omega⟩
    refine (card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro q₁ hq₁ q₂ hq₂ hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq₁ hq₂
    by_contra hne
    have hval := congrArg Fin.val hf
    dsimp only [f] at hval
    have hp1 := h.posX c q₁
    have hp2 := h.posX c q₂
    exact h.validX.1 c q₁ q₂ hq₁ hq₂ hne (Fin.ext (by omega))
  omega

/-- **Exact degree lower bound for every `EvenOrder` bare-ancilla slot (`Z` checks)**: every
`Z`-check row weight satisfies `w(c') + 2 ≤ S₀`. -/
theorem EvenOrder.row_weight_add_two_le_Z {CX CZ Q : Type*} [Fintype Q] {S₀ : ℕ}
    {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2} {τX : CX → Q → Fin S₀} {τZ : CZ → Q → Fin S₀}
    (h : EvenOrder HX HZ τX τZ) (c' : CZ) :
    #(univ.filter fun q => HZ c' q ≠ 0) + 2 ≤ S₀ := by
  have htwo := h.two_le
  have hle : #(univ.filter fun q => HZ c' q ≠ 0) ≤ S₀ - 2 := by
    let f : Q → Fin (S₀ - 2) := fun q =>
      ⟨(τZ c' q : ℕ) - 1, by have h1 := h.posZ c' q; have h2 := h.lastZ c' q; omega⟩
    refine (card_le_card_of_injOn f (fun _ _ => mem_univ _) ?_).trans (by simp)
    intro q₁ hq₁ q₂ hq₂ hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq₁ hq₂
    by_contra hne
    have hval := congrArg Fin.val hf
    dsimp only [f] at hval
    have hp1 := h.posZ c' q₁
    have hp2 := h.posZ c' q₂
    exact h.validZ.1 c' q₁ q₂ hq₁ hq₂ hne (Fin.ext (by omega))
  omega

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

/-- **Palindromic `EvenOrder` bare-ancilla extraction slot of depth `D₁ + D₂ + (D₁ % 2) + 2`**
for an arbitrary hypergraph-product code `hgp H₁ H₂` (base degrees `≤ D₁, D₂ ≥ 1`):
- exact degree-optimal depth `D₁ + D₂ + 2` whenever `D₁` is even,
- `D₁ + D₂ + 3` (within `+1` of the degree lower bound) when `D₁` is odd.
Reversal symmetry `k(a) = (S - 1) - f(a)`, `h(b) = (S - 1) - g(b)` ensures
`k(a) < h(b) ↔ g(b) < f(a)` on every pair of checks `(c, c')`, so the two shared qubits `.inl`
and `.inr` always have matching `τZ < τX` order and cancel in `F₂`. -/
theorem exists_evenOrder_hgp_palindromic_asym {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hrow₁ : ∀ i, #(univ.filter fun j => H₁ i j ≠ 0) ≤ D₁)
    (hcol₁ : ∀ j, #(univ.filter fun i => H₁ i j ≠ 0) ≤ D₁)
    (hrow₂ : ∀ i, #(univ.filter fun j => H₂ i j ≠ 0) ≤ D₂)
    (hcol₂ : ∀ j, #(univ.filter fun i => H₂ i j ≠ 0) ≤ D₂) :
    ∃ (τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin (D₁ + D₂ + D₁ % 2 + 2))
      (τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin (D₁ + D₂ + D₁ % 2 + 2)),
      EvenOrder (hgpHX H₁ H₂) (hgpHZ H₁ H₂) τX τZ := by
  obtain ⟨χ₁, hχ₁⟩ := exists_valid_konig H₁ hD₁ hrow₁ hcol₁
  obtain ⟨χ₂, hχ₂⟩ := exists_valid_konig H₂ hD₂ hrow₂ hcol₂
  let L : ℕ := (D₁ + 1) / 2
  let S : ℕ := D₁ + D₂ + D₁ % 2
  have hS_eq : S = 2 * L + D₂ := by dsimp only [S, L]; omega
  let f : ℕ → ℕ := fun a => if a < L then a else a + D₂
  let g : ℕ → ℕ := fun b => L + b
  let h : ℕ → ℕ := fun b => S - 1 - g b
  let k : ℕ → ℕ := fun a => S - 1 - f a
  have hf_lt : ∀ a < D₁, f a < S := fun a ha => by dsimp only [f, S, L]; split_ifs <;> omega
  have hg_lt : ∀ b < D₂, g b < S := fun b hb => by dsimp only [g, S, L]; omega
  have hh_lt : ∀ b < D₂, h b < S := fun b hb => by dsimp only [h, g, S, L]; omega
  have hk_lt : ∀ a < D₁, k a < S := fun a ha => by have := hf_lt a ha; dsimp only [k, S]; omega
  have hf_notB : ∀ a < D₁, f a < L ∨ L + D₂ ≤ f a := fun a ha => by
    dsimp only [f, L]; split_ifs <;> omega
  have hg_B : ∀ b < D₂, L ≤ g b ∧ g b < L + D₂ := fun b hb => by dsimp only [g]; omega
  have hh_B : ∀ b < D₂, L ≤ h b ∧ h b < L + D₂ := fun b hb => by dsimp only [h, g]; omega
  have hk_notB : ∀ a < D₁, k a < L ∨ L + D₂ ≤ k a := fun a ha => by
    have := hf_notB a ha; have := hf_lt a ha; dsimp only [k]; omega
  have hf_inj : ∀ a₁ < D₁, ∀ a₂ < D₁, f a₁ = f a₂ → a₁ = a₂ := fun a₁ ha₁ a₂ ha₂ he => by
    dsimp only [f] at he; split_ifs at he <;> omega
  have hk_inj : ∀ a₁ < D₁, ∀ a₂ < D₁, k a₁ = k a₂ → a₁ = a₂ := fun a₁ ha₁ a₂ ha₂ he => by
    have := hf_lt a₁ ha₁; have := hf_lt a₂ ha₂; dsimp only [k] at he
    exact hf_inj a₁ ha₁ a₂ ha₂ (by omega)
  have hh_inj : ∀ b₁ < D₂, ∀ b₂ < D₂, h b₁ = h b₂ → b₁ = b₂ := fun b₁ hb₁ b₂ hb₂ he => by
    have := hg_lt b₁ hb₁; have := hg_lt b₂ hb₂; dsimp only [h, g] at he; omega
  let τX : r₁ × n₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin (D₁ + D₂ + D₁ % 2 + 2) := fun c q =>
    match q with
    | .inl (j₁, _) =>
      ⟨1 + f (χ₁ c.1 j₁), by have := hf_lt _ (χ₁ c.1 j₁).isLt; dsimp only [S] at this; omega⟩
    | .inr (_, i₂) =>
      ⟨1 + h (χ₂ i₂ c.2), by have := hh_lt _ (χ₂ i₂ c.2).isLt; dsimp only [S] at this; omega⟩
  let τZ : n₁ × r₂ → (n₁ × n₂) ⊕ (r₁ × r₂) → Fin (D₁ + D₂ + D₁ % 2 + 2) := fun c' q =>
    match q with
    | .inl (_, j₂) =>
      ⟨1 + g (χ₂ c'.2 j₂), by have := hg_lt _ (χ₂ c'.2 j₂).isLt; dsimp only [S] at this; omega⟩
    | .inr (i₁, _) =>
      ⟨1 + k (χ₁ i₁ c'.1), by have := hk_lt _ (χ₁ i₁ c'.1).isLt; dsimp only [S] at this; omega⟩
  refine ⟨τX, τZ, ?_⟩
  refine
    { two_le := by omega
      posX := fun c q => by rcases q with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [τX]
      lastX := fun c q => by
        rcases q with ⟨j₁, _⟩ | ⟨_, i₂⟩
        · have := hf_lt _ (χ₁ c.1 j₁).isLt; simp only [τX]; dsimp only [S] at this; omega
        · have := hh_lt _ (χ₂ i₂ c.2).isLt; simp only [τX]; dsimp only [S] at this; omega
      posZ := fun c' q => by rcases q with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [τZ]
      lastZ := fun c' q => by
        rcases q with ⟨_, j₂⟩ | ⟨i₁, _⟩
        · have := hg_lt _ (χ₂ c'.2 j₂).isLt; simp only [τZ]; dsimp only [S] at this; omega
        · have := hk_lt _ (χ₁ i₁ c'.1).isLt; simp only [τZ]; dsimp only [S] at this; omega
      validX := ⟨?_, ?_⟩
      validZ := ⟨?_, ?_⟩
      cross := ?_
      evenZBeforeX := ?_ }
  · intro ⟨i₁, j₂⟩ q q' hq hq' hne heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁, j₂a⟩ | ⟨i₁a, i₂⟩ <;> rcases q' with ⟨j₁', j₂b⟩ | ⟨i₁b, i₂'⟩
    · simp only [hgpHX_apply_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
      rcases hq with ⟨rfl, h1⟩; rcases hq' with ⟨rfl, h2⟩
      have hjne : j₁ ≠ j₁' := fun hc => hne (by subst hc; rfl)
      simp only [τX] at hval
      exact hχ₁.1 i₁ j₁ j₁' h1 h2 hjne
        (Fin.ext (hf_inj _ (χ₁ i₁ j₁).isLt _ (χ₁ i₁ j₁').isLt (by omega)))
    · simp only [τX] at hval
      have h1 := hf_notB _ (χ₁ i₁ j₁).isLt
      have h2 := hh_B _ (χ₂ i₂' j₂).isLt
      omega
    · simp only [τX] at hval
      have h1 := hf_notB _ (χ₁ i₁ j₁').isLt
      have h2 := hh_B _ (χ₂ i₂ j₂).isLt
      omega
    · simp only [hgpHX_apply_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
      rcases hq with ⟨rfl, h1⟩; rcases hq' with ⟨rfl, h2⟩
      have hine : i₂ ≠ i₂' := fun hc => hne (by subst hc; rfl)
      simp only [τX] at hval
      exact hχ₂.2 i₂ i₂' j₂ h1 h2 hine
        (Fin.ext (hh_inj _ (χ₂ i₂ j₂).isLt _ (χ₂ i₂' j₂).isLt (by omega)))
  · intro ⟨i₁, j₂⟩ ⟨i₁', j₂'⟩ q hc hc' hne heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁, j₂q⟩ | ⟨i₁q, i₂⟩
    · simp only [hgpHX_apply_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc hc'
      rcases hc with ⟨rfl, h1⟩; rcases hc' with ⟨rfl, h2⟩
      have hine : i₁ ≠ i₁' := fun h => hne (by subst h; rfl)
      simp only [τX] at hval
      exact hχ₁.2 i₁ i₁' j₁ h1 h2 hine
        (Fin.ext (hf_inj _ (χ₁ i₁ j₁).isLt _ (χ₁ i₁' j₁).isLt (by omega)))
    · simp only [hgpHX_apply_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc hc'
      rcases hc with ⟨rfl, h1⟩; rcases hc' with ⟨rfl, h2⟩
      have hjne : j₂ ≠ j₂' := fun h => hne (by subst h; rfl)
      simp only [τX] at hval
      exact hχ₂.1 i₂ j₂ j₂' h1 h2 hjne
        (Fin.ext (hh_inj _ (χ₂ i₂ j₂).isLt _ (χ₂ i₂ j₂').isLt (by omega)))
  · intro ⟨j₁, i₂⟩ q q' hq hq' hne heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁a, j₂⟩ | ⟨i₁, i₂a⟩ <;> rcases q' with ⟨j₁b, j₂'⟩ | ⟨i₁', i₂b⟩
    · simp only [hgpHZ_apply_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
      rcases hq with ⟨rfl, h1⟩; rcases hq' with ⟨rfl, h2⟩
      have hjne : j₂ ≠ j₂' := fun h => hne (by subst h; rfl)
      simp only [τZ, g] at hval
      exact hχ₂.1 i₂ j₂ j₂' h1 h2 hjne (Fin.ext (by omega))
    · simp only [τZ] at hval
      have h1 := hg_B _ (χ₂ i₂ j₂).isLt
      have h2 := hk_notB _ (χ₁ i₁' j₁).isLt
      omega
    · simp only [τZ] at hval
      have h1 := hg_B _ (χ₂ i₂ j₂').isLt
      have h2 := hk_notB _ (χ₁ i₁ j₁).isLt
      omega
    · simp only [hgpHZ_apply_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq hq'
      rcases hq with ⟨rfl, h1⟩; rcases hq' with ⟨rfl, h2⟩
      have hine : i₁ ≠ i₁' := fun h => hne (by subst h; rfl)
      simp only [τZ] at hval
      exact hχ₁.2 i₁ i₁' j₁ h1 h2 hine
        (Fin.ext (hk_inj _ (χ₁ i₁ j₁).isLt _ (χ₁ i₁' j₁).isLt (by omega)))
  · intro ⟨j₁, i₂⟩ ⟨j₁', i₂'⟩ q hc hc' hne heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁q, j₂⟩ | ⟨i₁, i₂q⟩
    · simp only [hgpHZ_apply_inl, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc hc'
      rcases hc with ⟨rfl, h1⟩; rcases hc' with ⟨rfl, h2⟩
      have hine : i₂ ≠ i₂' := fun h => hne (by subst h; rfl)
      simp only [τZ, g] at hval
      exact hχ₂.2 i₂ i₂' j₂ h1 h2 hine (Fin.ext (by omega))
    · simp only [hgpHZ_apply_inr, ne_eq, ite_eq_right_iff, Classical.not_imp] at hc hc'
      rcases hc with ⟨rfl, h1⟩; rcases hc' with ⟨rfl, h2⟩
      have hjne : j₁ ≠ j₁' := fun h => hne (by subst h; rfl)
      simp only [τZ] at hval
      exact hχ₁.1 i₁ j₁ j₁' h1 h2 hjne
        (Fin.ext (hk_inj _ (χ₁ i₁ j₁).isLt _ (χ₁ i₁ j₁').isLt (by omega)))
  · intro ⟨i₁, j₂⟩ ⟨j₁, i₂⟩ q _ _ heq
    have hval := congrArg Fin.val heq
    rcases q with ⟨j₁q, j₂q⟩ | ⟨i₁q, i₂q⟩
    · simp only [τX, τZ] at hval
      have h1 := hf_notB _ (χ₁ i₁ j₁q).isLt
      have h2 := hg_B _ (χ₂ i₂ j₂q).isLt
      omega
    · simp only [τX, τZ] at hval
      have h1 := hh_B _ (χ₂ i₂q j₂).isLt
      have h2 := hk_notB _ (χ₁ i₁q j₁).isLt
      omega
  · intro ⟨i₁, j₂⟩ ⟨j₁, i₂⟩
    rw [Fintype.sum_sum_type]
    have hsumL : ∑ p : n₁ × n₂,
        (if (τZ (j₁, i₂) (.inl p) : ℕ) < τX (i₁, j₂) (.inl p) then
          hgpHX H₁ H₂ (i₁, j₂) (.inl p) * hgpHZ H₁ H₂ (j₁, i₂) (.inl p) else 0) =
        if g (χ₂ i₂ j₂) < f (χ₁ i₁ j₁) then H₁ i₁ j₁ * H₂ i₂ j₂ else 0 := by
      rw [Finset.sum_eq_single (j₁, j₂)]
      · simp [τX, τZ, hgpHX_apply_inl, hgpHZ_apply_inl]
      · intro ⟨a, b⟩ _ hne
        have hzero : hgpHX H₁ H₂ (i₁, j₂) (.inl (a, b)) *
            hgpHZ H₁ H₂ (j₁, i₂) (.inl (a, b)) = 0 := by
          simp only [hgpHX_apply_inl, hgpHZ_apply_inl]
          rcases eq_or_ne j₁ a with rfl | ha
          · have hb : j₂ ≠ b := fun h => hne (Prod.ext rfl h.symm)
            simp [hb]
          · simp [ha]
        rw [hzero, ite_self]
      · simp
    have hsumR : ∑ p : r₁ × r₂,
        (if (τZ (j₁, i₂) (.inr p) : ℕ) < τX (i₁, j₂) (.inr p) then
          hgpHX H₁ H₂ (i₁, j₂) (.inr p) * hgpHZ H₁ H₂ (j₁, i₂) (.inr p) else 0) =
        if k (χ₁ i₁ j₁) < h (χ₂ i₂ j₂) then H₂ i₂ j₂ * H₁ i₁ j₁ else 0 := by
      rw [Finset.sum_eq_single (i₁, i₂)]
      · simp [τX, τZ, hgpHX_apply_inr, hgpHZ_apply_inr]
      · intro ⟨a, b⟩ _ hne
        have hzero : hgpHX H₁ H₂ (i₁, j₂) (.inr (a, b)) *
            hgpHZ H₁ H₂ (j₁, i₂) (.inr (a, b)) = 0 := by
          simp only [hgpHX_apply_inr, hgpHZ_apply_inr]
          rcases eq_or_ne i₁ a with rfl | ha
          · have hb : i₂ ≠ b := fun h => hne (Prod.ext rfl h.symm)
            simp [hb]
          · simp [ha]
        rw [hzero, ite_self]
      · simp
    have hiff : k (χ₁ i₁ j₁) < h (χ₂ i₂ j₂) ↔ g (χ₂ i₂ j₂) < f (χ₁ i₁ j₁) := by
      have h1 := hf_lt _ (χ₁ i₁ j₁).isLt
      have h2 := hg_lt _ (χ₂ i₂ j₂).isLt
      dsimp only [k, h]
      omega
    rw [hsumL, hsumR, mul_comm (H₂ i₂ j₂)]
    by_cases hcond : g (χ₂ i₂ j₂) < f (χ₁ i₁ j₁)
    · simp only [hcond, hiff.2 hcond, ↓reduceIte]
      exact CharTwo.add_self_eq_zero _
    · simp only [hcond, mt hiff.1 hcond, ↓reduceIte, add_zero]

end Asym

section Sym

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **Depth-`3 D + 2` `EvenOrder` bare-ancilla extraction slot for `hgp H H`** (Gottesman,
`arXiv:1310.2984v3`, Section 5; `docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`). When
every bit and check of `H` has degree at most `D ≥ 1`, `hgp H H` admits a valid even-overlap
bare-ancilla extraction slot of `3 D + 2` time steps (down from `6 D` in `exists_xfirst_hgp`, and
strictly shorter than even the `4 D + 1` greedy interleaved benchmark for `D ≥ 2`). -/
theorem exists_evenOrder_hgp_threeD {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (3 * D + 2))
      (τZ : ι × κ → Qb κ ι → Fin (3 * D + 2)),
      EvenOrder (hgpHX H H) (hgpHZ H H) τX τZ := by
  have heq : 2 * D + D + 2 = 3 * D + 2 := by omega
  have hrow : ∀ i, #(univ.filter fun j => H i j ≠ 0) ≤ D := fun i => by simpa [rn] using hrn i
  have hcol : ∀ j, #(univ.filter fun i => H i j ≠ 0) ≤ D := fun j => by
      simpa [FlipDecoder.nbr] using hcn j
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
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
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

/-- **Palindromic `EvenOrder` bare-ancilla extraction slot of depth `2 D + (D % 2) + 2` for
`hgp H H`** (Tremblay–Delfosse–Beverland, `arXiv:2109.14609`, Theorem 1; Gottesman,
`arXiv:1310.2984v3`, Section 5; `docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`):
when every bit and check of `H` has degree at most `D ≥ 1`, `hgp H H` admits a valid even-overlap
bare-ancilla extraction slot of `2 D + (D % 2) + 2` time steps (`2 D + 2` for every even `D`,
matching the exact degree lower bound `EvenOrder.row_weight_add_two_le_X`; `2 D + 3` for odd `D`),
cutting `exists_xfirst_hgp` (`6 D`) by nearly `3×` and improving `exists_evenOrder_hgp_threeD`
(`3 D + 2`) for every `D ≥ 2`. -/
theorem exists_evenOrder_hgp_twoD {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (2 * D + D % 2 + 2))
      (τZ : ι × κ → Qb κ ι → Fin (2 * D + D % 2 + 2)),
      EvenOrder (hgpHX H H) (hgpHZ H H) τX τZ := by
  have heq : D + D + D % 2 + 2 = 2 * D + D % 2 + 2 := by omega
  have hrow : ∀ i, #(univ.filter fun j => H i j ≠ 0) ≤ D := fun i => by simpa [rn] using hrn i
  have hcol : ∀ j, #(univ.filter fun i => H i j ≠ 0) ≤ D := fun j => by
      simpa [FlipDecoder.nbr] using hcn j
  obtain ⟨τX, τZ, h⟩ := exists_evenOrder_hgp_palindromic_asym hD hD hrow hcol hrow hcol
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

/-- **Exact degree-optimal `EvenOrder` slot of depth `2 D + 2` for `hgp H H` with even `D ≥ 2`.** -/
theorem exists_evenOrder_hgp_twoD_of_even {H : Matrix κ ι F2} {D : ℕ} (hD : 2 ≤ D)
    (heven : Even D) (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (2 * D + 2))
      (τZ : ι × κ → Qb κ ι → Fin (2 * D + 2)),
      EvenOrder (hgpHX H H) (hgpHZ H H) τX τZ := by
  have heq : 2 * D + D % 2 + 2 = 2 * D + 2 := by
    obtain ⟨m, rfl⟩ := heven; omega
  obtain ⟨τX, τZ, h⟩ := exists_evenOrder_hgp_twoD (by omega : 1 ≤ D) hcn hrn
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

/-- `2 D + (D % 2) + 2 < 3 D + 2` for every `D ≥ 2` (strictly shorter than `3 D + 2`). -/
theorem twoD_mod_add_two_lt_threeD {D : ℕ} (hD : 2 ≤ D) :
    2 * D + D % 2 + 2 < 3 * D + 2 := by omega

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
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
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

set_option synthInstance.maxSize 4096 in
/-- **Physical fault effects for `hgp H H` with palindromic `S₀ = 2 D + (D % 2) + 2`** (Gottesman,
`arXiv:1310.2984v3`, Sections 5 and 7; Tremblay–Delfosse–Beverland, `arXiv:2109.14609`, Thm. 1;
cuts `S₀ = K'` from `6 D` and `3 D + 2` down to the degree-optimal `2 D + (D % 2) + 2` while
keeping spread `sc = 2 D`). -/
theorem exists_hgp_eff_twoD {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D)
    (hcn : ∀ j, #(FlipDecoder.nbr H j) ≤ D) (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (2 * D + D % 2 + 2))
      (τZ : ι × κ → Qb κ ι → Fin (2 * D + D % 2 + 2)),
      EvenOrder (hgpHX H H) (hgpHZ H H) τX τZ ∧
      ∀ {B T s : ℕ} (slot : Fin B → Fin s) (live : Fin T → Fin B → Bool)
        (partner : Fin T → Fin B → Option (Fin B)) (isTgt : Fin T → Fin B → Bool),
        (∀ t i₁ i₂ i', partner t i₁ = some i' → partner t i₂ = some i' → i₁ = i₂) →
        (∀ l, #(effX (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤ 2 * D) ∧
        (∀ l, #(effZ (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤ 2 * D) ∧
        (∀ e : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) (s * (2 * D + D % 2 + 2)) T,
          #(univ.filter fun l :
              EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B T (2 * D + D % 2 + 2) s =>
              e ∈ effX (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤
            2 * D + D % 2 + 2) ∧
        (∀ e : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) (s * (2 * D + D % 2 + 2)) T,
          #(univ.filter fun l :
              EngineLoc (Qb κ ι) ((κ × ι) ⊕ (ι × κ)) B T (2 * D + D % 2 + 2) s =>
              e ∈ effZ (hgpHX H H) (hgpHZ H H) τX τZ slot live partner isTgt l) ≤
            2 * D + D % 2 + 2) := by
  obtain ⟨τX, τZ, h⟩ := exists_evenOrder_hgp_twoD hD hcn hrn
  refine ⟨τX, τZ, h, fun slot live partner isTgt hp => ⟨fun l => ?_, fun l => ?_,
    mult_effX_le_of_evenOrder h hp, mult_effZ_le_of_evenOrder h hp⟩⟩
  · exact (card_effX_le_of_evenOrder h (card_row_hgpHZ_le hcn hrn) l).trans (by omega)
  · exact (card_effZ_le_of_evenOrder h (card_row_hgpHX_le hcn hrn) l).trans (by omega)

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

set_option synthInstance.maxSize 4096 in
/-- **Constant-overhead HGP physical protocol with palindromic optimal-depth `2 D + (D % 2) + 2`
`EvenOrder` extraction slots** (Gottesman, `arXiv:1310.2984v3`, Sections 5 and 7;
Tremblay–Delfosse–Beverland, `arXiv:2109.14609`, Theorem 1; improves
`SingleShotCSSFamily.constant_overhead_protocol_phys` from `S₀ = K' = 6 D` and
`constant_overhead_protocol_phys_threeD` from `S₀ = K' = 3 D + 2` down to
`S₀ = K' = 2 D + (D % 2) + 2`). -/
theorem constant_overhead_protocol_phys_twoD {κ ι : ℕ → Type} [∀ m, Fintype (κ m)]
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
          Nonempty (F.protocol s hs (2 * D + D % 2 + 2) βt pairBudgetExp V m B Nt Ni tele link
            hlink G i₁ i₂ V0).PhysData ∧
          (F.protocol s hs (2 * D + D % 2 + 2) βt pairBudgetExp V m B Nt Ni tele link hlink G
            i₁ i₂ V0).PhysGuarantee
            (η / R * W) (C * (Nat.log 2 V + 1) ^ pairBudgetExp)
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ pairBudgetExp)
            (2 * D) (2 * D + D % 2 + 2) pT ε := by
  have hD := F.one_le_deg
  obtain ⟨s, hs, h⟩ := F.constant_overhead_protocol hη
  obtain ⟨pT, hpT, h2⟩ := h (2 * D + D % 2 + 2) (2 * D) (2 * D + D % 2 + 2) (by omega) (by omega)
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h3⟩ := h2 βt
  refine ⟨C, C', K₀, c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, h4, hN, h5, h6⟩ := h3 ε hε V W hVW
  refine ⟨m, B, h4, hN, h5, fun Nt Ni hNi tele link hlink G i₁ i₂ V0 => ⟨?_, ?_⟩⟩
  · obtain ⟨τX, τZ, heo⟩ := exists_evenOrder_hgp_twoD hD (F.card_cn_le m) (F.card_rn_le m)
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
