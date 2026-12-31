/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.HadamardFree

/-!
# Products of `CCZ` gates: lower bounds for Hadamard-free circuits

For a set `blocks` of three-element sets of qubits, `cczPhase blocks` is the phase function of
the product `∏_{B ∈ blocks} CCZ_B`: `x ↦ ∑_B 4 ∏_{i ∈ B} x i`. It is pure-cubic, with cubic form
the indicator of the blocks.

* `TCount.cczPhase_isPureCubic`.
* `TCount.nondegenerate_of_linear`: if every qubit lies in a block and two blocks share at most
  one qubit, the cubic form is non-degenerate (arXiv:2610.01024v3, Lemma 37,
  `lem:linearoverlap`).
* `TCount.Circuit.sharing_floor`: such a product needs at least `2n + 1` `T` gates in any
  Hadamard-free circuit with clean ancillas (the sharing floor `6m + 1 - 2η`).
* `TCount.Circuit.cczLayer_tCount_ge`: a layer of `m ≥ 1` disjoint `CCZ` gates needs at least
  `6m + 1` (arXiv:2610.01024v3, Theorem 1 / Theorem 35, lower bound).
* `TCount.Circuit.cczFanout_tCount_ge`: `m ≥ 1` `CCZ` gates sharing one control need at least
  `4m + 3` (arXiv:2610.01024v3, Theorem 38, lower bound; Campbell–Howard, PRA 2017, Thm. 5).
-/

namespace TCount

open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The phase function of `∏_{B ∈ blocks} CCZ_B`. -/
def cczPhase (blocks : Finset (Finset D)) (x : D → ZMod 2) : ZMod 8 :=
  ∑ B ∈ blocks, four (∏ i ∈ B, x i)

/-- The cubic form of `∏_{B ∈ blocks} CCZ_B`: the indicator of the blocks. -/
def blockForm (blocks : Finset (Finset D)) (a b c : D) : ZMod 2 :=
  if ({a, b, c} : Finset D) ∈ blocks then 1 else 0

omit [Fintype D] in
lemma cczPhase_ind (blocks : Finset (Finset D)) (S : Finset D) :
    cczPhase blocks (F2.indicator S) = ∑ B ∈ blocks, four (if B ⊆ S then 1 else 0) := by
  refine sum_congr rfl fun B _ => ?_
  congr 1
  simp only [F2.indicator]
  rw [prod_boole]
  rfl

omit [Fintype D] in
lemma cczPhase_ind_small {blocks : Finset (Finset D)} (h3 : ∀ B ∈ blocks, B.card = 3)
    {S : Finset D} (hS : S.card ≤ 2) : cczPhase blocks (F2.indicator S) = 0 := by
  rw [cczPhase_ind]
  refine sum_eq_zero fun B hB => ?_
  have : ¬ B ⊆ S := fun h => by have := card_le_card h; rw [h3 B hB] at this; omega
  simp [this, four_zero]

omit [Fintype D] in
lemma cczPhase_isPureCubic {blocks : Finset (Finset D)} (h3 : ∀ B ∈ blocks, B.card = 3) :
    IsPureCubic (cczPhase blocks) (blockForm blocks) where
  first a := by
    rw [Δ1, cczPhase_ind_small h3 (by simp : ({a} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (by simp : (∅ : Finset D).card ≤ 2)]
    ring
  second a b _ := by
    have h2 : ({a, b} : Finset D).card ≤ 2 := card_le_two
    simp only [Δ2, cczPhase_ind_small h3 h2,
      cczPhase_ind_small h3 (by simp : ({a} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (by simp : ({b} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (by simp : (∅ : Finset D).card ≤ 2)]
    ring
  third a b c hab hac hbc := by
    have habc : ({a, b, c} : Finset D).card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have htop : cczPhase blocks (F2.indicator {a, b, c}) = four (blockForm blocks a b c) := by
      rw [cczPhase_ind]
      have : ∀ B ∈ blocks, (B ⊆ {a, b, c} ↔ B = {a, b, c}) := by
        intro B hB
        constructor
        · intro h; exact eq_of_subset_of_card_le h (by rw [habc, h3 B hB])
        · rintro rfl; exact Subset.rfl
      rw [sum_congr rfl fun B hB => by rw [if_congr (this B hB) rfl rfl], ← four_sum,
        sum_ite_eq' blocks ({a, b, c} : Finset D) (fun _ => (1 : ZMod 2))]
      rfl
    simp only [Δ3, htop, cczPhase_ind_small h3 (card_le_two : ({a, b} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (card_le_two : ({a, c} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (card_le_two : ({b, c} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (by simp : ({a} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (by simp : ({b} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (by simp : ({c} : Finset D).card ≤ 2),
      cczPhase_ind_small h3 (by simp : (∅ : Finset D).card ≤ 2)]
    ring

/-- **Linear overlap keeps the cubic form non-degenerate** (arXiv:2610.01024v3, Lemma 37).
If every qubit lies in some block and two distinct blocks share at most one qubit, the cubic
form of `∏_B CCZ_B` has zero radical. -/
theorem nondegenerate_of_linear {blocks : Finset (Finset D)}
    (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B) : Nondegenerate (blockForm blocks) := by
  intro w hw
  funext p
  obtain ⟨B, hB, hpB⟩ := hcov p
  -- write `B = {p, q, r}`
  obtain ⟨q, r, hpq, hpr, hqr, hBeq⟩ : ∃ q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ B = {p, q, r} := by
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp (h3 B hB)
    simp only [mem_insert, mem_singleton] at hpB
    rcases hpB with rfl | rfl | rfl
    · exact ⟨y, z, hxy, hxz, hyz, rfl⟩
    · exact ⟨x, z, hxy.symm, hyz, hxz, by ext; simp; tauto⟩
    · exact ⟨x, y, hxz.symm, hyz.symm, hxy, by ext; simp; tauto⟩
  have key := hw q r
  rw [sum_eq_single p] at key
  · simpa [cubicForm, blockForm, hpq, hpr, hqr, ← hBeq, hB] using key
  · intro a _ hap
    simp only [cubicForm, blockForm]
    split_ifs with hd hmem
    · exfalso
      have hne : ({a, q, r} : Finset D) ≠ B := by
        intro h
        have : a ∈ B := h ▸ mem_insert_self a _
        rw [hBeq] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with h | h | h
        · exact hap h
        · exact hd.1 h
        · exact hd.2.1 h
      have := hlin _ hmem B hB hne
      have hsub : ({q, r} : Finset D) ⊆ {a, q, r} ∩ B := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rw [hBeq]
        rcases hz with rfl | rfl <;> simp
      have := card_le_card hsub
      rw [card_pair hqr] at this
      omega
    · simp
    · simp
  · simp

namespace Circuit

/-- **The sharing floor** (arXiv:2610.01024v3, Lemma 37 with Theorem 14 and Corollary 18).
Let `blocks` be three-element sets covering the `n ≥ 1` data qubits, two of which share at most
one qubit. Every Hadamard-free `{CNOT, X, T}` circuit with clean ancillas implementing
`∏_B CCZ_B` exactly (up to global phase) has `T`-count at least `2n + 1`. -/
theorem sharing_floor {A : Type*} [DecidableEq A] [Nonempty D]
    {blocks : Finset (Finset D)} (h3 : ∀ B ∈ blocks, B.card = 3)
    (hlin : ∀ B ∈ blocks, ∀ B' ∈ blocks, B ≠ B' → (B ∩ B').card ≤ 1)
    (hcov : ∀ p : D, ∃ B ∈ blocks, p ∈ B)
    {C : List (Gate (D ⊕ A))} (hC : Implements C (cczPhase blocks)) :
    2 * Fintype.card D + 1 ≤ tCount C :=
  tCount_ge_of_pureCubic hC (cczPhase_isPureCubic h3) (nondegenerate_of_linear h3 hlin hcov)

end Circuit

/-! ### The layer of `m` disjoint `CCZ` gates -/

/-- The blocks `{(i,0), (i,1), (i,2)}` of the layer on `Fin m × Fin 3`. -/
def layerBlocks (m : ℕ) : Finset (Finset (Fin m × Fin 3)) :=
  univ.image fun i => {(i, 0), (i, 1), (i, 2)}

lemma layerBlock_eq (m : ℕ) (i : Fin m) :
    ({(i, 0), (i, 1), (i, 2)} : Finset (Fin m × Fin 3)) = univ.filter fun p => p.1 = i := by
  ext ⟨j, k⟩
  simp only [mem_insert, mem_singleton, Prod.mk.injEq, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) <;> rfl
  · rintro rfl; fin_cases k <;> simp

lemma layerBlocks_card3 (m : ℕ) : ∀ B ∈ layerBlocks m, B.card = 3 := by
  intro B hB
  simp only [layerBlocks, mem_image, mem_univ, true_and] at hB
  obtain ⟨i, rfl⟩ := hB
  rw [card_eq_three]
  exact ⟨_, _, _, by simp, by simp, by simp, rfl⟩

lemma layerBlocks_linear (m : ℕ) :
    ∀ B ∈ layerBlocks m, ∀ B' ∈ layerBlocks m, B ≠ B' → (B ∩ B').card ≤ 1 := by
  intro B hB B' hB' hne
  simp only [layerBlocks, mem_image, mem_univ, true_and] at hB hB'
  obtain ⟨i, rfl⟩ := hB
  obtain ⟨j, rfl⟩ := hB'
  have hij : i ≠ j := by rintro rfl; exact hne rfl
  rw [layerBlock_eq, layerBlock_eq]
  have : (univ.filter fun p : Fin m × Fin 3 => p.1 = i) ∩
      (univ.filter fun p : Fin m × Fin 3 => p.1 = j) = ∅ := by
    ext p; simp only [mem_inter, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨h1, h2⟩; exact hij (h1 ▸ h2)
  rw [this]; simp

lemma layerBlocks_cover (m : ℕ) : ∀ p : Fin m × Fin 3, ∃ B ∈ layerBlocks m, p ∈ B := by
  intro p
  refine ⟨_, mem_image_of_mem _ (mem_univ p.1), ?_⟩
  rw [layerBlock_eq]; simp

/-- The phase function of the layer, `x ↦ ∑ᵢ 4 xᵢ₀ xᵢ₁ xᵢ₂`. -/
lemma cczPhase_layer (m : ℕ) (x : Fin m × Fin 3 → ZMod 2) :
    cczPhase (layerBlocks m) x = ∑ i, four (x (i, 0) * x (i, 1) * x (i, 2)) := by
  rw [cczPhase, layerBlocks, sum_image]
  · refine sum_congr rfl fun i _ => ?_
    rw [prod_insert (by simp), prod_pair (by simp), mul_assoc]
  · intro i _ j _ hij
    have : (i, (0 : Fin 3)) ∈ ({(j, 0), (j, 1), (j, 2)} : Finset (Fin m × Fin 3)) := by
      have h' : ({(i, 0), (i, 1), (i, 2)} : Finset (Fin m × Fin 3)) =
          {(j, 0), (j, 1), (j, 2)} := hij
      rw [← h']; simp
    simpa using this

namespace Circuit

/-- **`T`-count of a layer of `m` disjoint `CCZ` gates, lower bound** (arXiv:2610.01024v3,
Theorem 1 and Theorem 35). Every Hadamard-free `{CNOT, X, T}` circuit with clean ancillas that
implements `CCZ^{⊗m}`, `m ≥ 1`, exactly up to global phase, has `T`-count at least `6m + 1`.
Circuits with internal Hadamards, measurement or feedforward are not covered. -/
theorem cczLayer_tCount_ge {m : ℕ} (hm : 1 ≤ m) {A : Type*} [DecidableEq A]
    {C : List (Gate ((Fin m × Fin 3) ⊕ A))} (hC : Implements C (cczPhase (layerBlocks m))) :
    6 * m + 1 ≤ tCount C := by
  have : Nonempty (Fin m × Fin 3) := ⟨(⟨0, hm⟩, 0)⟩
  have := sharing_floor (layerBlocks_card3 m) (layerBlocks_linear m) (layerBlocks_cover m) hC
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  omega

/-- **`T`-count of a fan-out of `m` `CCZ` gates sharing one control, lower bound**
(arXiv:2610.01024v3, Theorem 38; Campbell–Howard, Phys. Rev. A 95, 022316 (2017), Theorem 5).
The control is `none` and the `i`-th gate acts on `none, some (i,0), some (i,1)`. Every
Hadamard-free `{CNOT, X, T}` circuit with clean ancillas implementing the product has
`T`-count at least `4m + 3`. -/
theorem cczFanout_tCount_ge {m : ℕ} (hm : 1 ≤ m) {A : Type*} [DecidableEq A]
    {C : List (Gate (Option (Fin m × Fin 2) ⊕ A))}
    (hC : Implements C (cczPhase (univ.image fun i : Fin m =>
      ({none, some (i, 0), some (i, 1)} : Finset (Option (Fin m × Fin 2)))))) :
    4 * m + 3 ≤ tCount C := by
  have h := sharing_floor (D := Option (Fin m × Fin 2)) ?_ ?_ ?_ hC
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at h
    omega
  · intro B hB
    simp only [mem_image, mem_univ, true_and] at hB
    obtain ⟨i, rfl⟩ := hB
    exact card_eq_three.mpr ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  · intro B hB B' hB' hne
    simp only [mem_image, mem_univ, true_and] at hB hB'
    obtain ⟨i, rfl⟩ := hB
    obtain ⟨j, rfl⟩ := hB'
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    have : ({none, some (i, 0), some (i, 1)} : Finset (Option (Fin m × Fin 2))) ∩
        {none, some (j, 0), some (j, 1)} ⊆ {none} := by
      intro z hz
      simp only [mem_inter, mem_insert, mem_singleton] at hz
      rcases hz with ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> subst h1 <;> simp_all
    simpa using card_le_card this
  · intro p
    rcases p with _ | ⟨i, k⟩
    · exact ⟨_, mem_image_of_mem _ (mem_univ ⟨0, hm⟩), by simp⟩
    · refine ⟨_, mem_image_of_mem _ (mem_univ i), ?_⟩
      fin_cases k <;> simp

end Circuit

end TCount
