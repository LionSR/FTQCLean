/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.CycleObstruction
import FTQCLean.Clifford.TCount.ChainConstruction

/-!
# Exact `T`-count of a cycle of `CCZ` gates

The cycle of `k` blocks on the qubits `Fin k × Fin 2`: block `j` is `{(j,0), (j,1), (j+1,0)}`
(indices mod `k`), so consecutive blocks share the qubit `(j+1, 0)` and `(j,1)` is a leaf. There
are `n = 2k` qubits, `m = k` blocks and `η = k = m` excess incidences, so the sharing floor of
arXiv:2610.01024v3 is `6m + 1 - 2η = 2n + 1 = 4k + 1`.

`TCount.Circuit.cycleLayer_tCount_eq`: for every `k ≥ 3`, the Hadamard-free `T`-count is
exactly `4k + 3 = 2n + 3`. The lower bound is the cycle obstruction (`CycleObstruction.lean`),
the upper bound the chain polynomial with its ends identified (`ChainConstruction.lean`).
For `k = 3` this is the value `15` that the source found by exact decoding (Remark 41); for
`k ≥ 4` it is new.
-/

namespace TCount

open Finset

variable (k : ℕ)

/-- The successor mod `k`. -/
def nxt {k : ℕ} (j : Fin k) : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by have := j.isLt; omega)⟩

lemma nxt_val {k : ℕ} (j : Fin k) : (nxt j).val = if j.val + 1 = k then 0 else j.val + 1 := by
  simp only [nxt]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := j.isLt; omega)

/-- Block `j` of the cycle. -/
def cycBlock {k : ℕ} (j : Fin k) : Finset (Fin k × Fin 2) := {(j, 0), (j, 1), (nxt j, 0)}

/-- The blocks of the cycle of length `k`. -/
def cycleBlocks : Finset (Finset (Fin k × Fin 2)) := univ.image cycBlock

variable {k}

lemma mem_cycBlock {j : Fin k} {a : Fin k × Fin 2} :
    a ∈ cycBlock j ↔ a = (j, 0) ∨ a = (j, 1) ∨ a = (nxt j, 0) := by
  simp [cycBlock]

lemma cycBlock_one {j j' : Fin k} : (j', (1 : Fin 2)) ∈ cycBlock j ↔ j' = j := by
  simp [cycBlock]

lemma cycBlock_zero {j j' : Fin k} : (j', (0 : Fin 2)) ∈ cycBlock j ↔ j' = j ∨ j' = nxt j := by
  simp [cycBlock]

lemma cycBlock_injective : Function.Injective (cycBlock (k := k)) := by
  intro j j' h
  have : (j, (1 : Fin 2)) ∈ cycBlock j' := h ▸ (cycBlock_one.mpr rfl)
  exact cycBlock_one.mp this

lemma nxt_ne_self (hk : 2 ≤ k) (j : Fin k) : nxt j ≠ j := by
  intro h
  have := congrArg Fin.val h
  rw [nxt_val] at this
  split_ifs at this <;> omega

lemma cycBlock_card (hk : 2 ≤ k) (j : Fin k) : (cycBlock j).card = 3 := by
  rw [cycBlock, card_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · simp
  · intro h; exact nxt_ne_self hk j (congrArg Prod.fst h).symm
  · simp

lemma cycle_card3 (hk : 2 ≤ k) : ∀ B ∈ cycleBlocks k, B.card = 3 := by
  intro B hB
  obtain ⟨j, -, rfl⟩ := mem_image.mp hB
  exact cycBlock_card hk j

lemma nxt_nxt_ne (hk : 3 ≤ k) (j : Fin k) : nxt (nxt j) ≠ j := by
  intro h
  have := congrArg Fin.val h
  rw [nxt_val, nxt_val] at this
  have := j.isLt
  split_ifs at * <;> simp_all <;> omega

lemma nxt_injective : Function.Injective (nxt (k := k)) := by
  intro j j' h
  have := congrArg Fin.val h
  rw [nxt_val, nxt_val] at this
  have := j.isLt; have := j'.isLt
  apply Fin.ext
  split_ifs at * <;> omega

lemma common_fst {j j' x : Fin k} (hne : j ≠ j') (h1 : x = j ∨ x = nxt j)
    (h2 : x = j' ∨ x = nxt j') : (x = j ∧ j = nxt j') ∨ (x = j' ∧ j' = nxt j) := by
  rcases h1 with rfl | rfl <;> rcases h2 with h | h
  · exact absurd h hne
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨h, h.symm⟩
  · exact absurd (nxt_injective h) hne

lemma cycle_linear (hk : 3 ≤ k) :
    ∀ B ∈ cycleBlocks k, ∀ B' ∈ cycleBlocks k, B ≠ B' → (B ∩ B').card ≤ 1 := by
  intro B hB B' hB' hne
  obtain ⟨j, -, rfl⟩ := mem_image.mp hB
  obtain ⟨j', -, rfl⟩ := mem_image.mp hB'
  have hjj : j ≠ j' := fun h => hne (h ▸ rfl)
  -- an element of both blocks is `(x, 0)` with `x` in both pairs
  have hform : ∀ a ∈ cycBlock j ∩ cycBlock j', a.2 = 0 ∧
      ((a.1 = j ∧ j = nxt j') ∨ (a.1 = j' ∧ j' = nxt j)) := by
    rintro ⟨x, b⟩ ha
    rw [mem_inter] at ha
    obtain ⟨ha1, ha2⟩ := ha
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · rw [cycBlock_zero] at ha1 ha2
      exact ⟨rfl, common_fst hjj ha1 ha2⟩
    · rw [cycBlock_one] at ha1 ha2
      exact absurd (ha1.symm.trans ha2) hjj
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨ha0, hax⟩ := hform a ha
  obtain ⟨hb0, hbx⟩ := hform b hb
  have h2 := nxt_nxt_ne hk j
  refine Prod.ext ?_ (ha0.trans hb0.symm)
  rcases hax with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> rcases hbx with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h1, h3]
  · exact absurd (h2'.trans (congrArg nxt h4)).symm h2
  · exact absurd (h4.trans (congrArg nxt h2')).symm h2
  · rw [h1, h3]

lemma cycle_cover : ∀ p : Fin k × Fin 2, ∃ B ∈ cycleBlocks k, p ∈ B := by
  rintro ⟨j, b⟩
  refine ⟨cycBlock j, mem_image_of_mem _ (mem_univ j), ?_⟩
  fin_cases b <;> simp [cycBlock]

lemma adjacent_cycle {a b : Fin k × Fin 2} :
    Adjacent (cycleBlocks k) a b ↔ ∃ j, a ∈ cycBlock j ∧ b ∈ cycBlock j := by
  constructor
  · rintro ⟨B, hB, ha, hb⟩
    obtain ⟨j, -, rfl⟩ := mem_image.mp hB
    exact ⟨j, ha, hb⟩
  · rintro ⟨j, ha, hb⟩
    exact ⟨cycBlock j, mem_image_of_mem _ (mem_univ j), ha, hb⟩

lemma cczPhase_cycle (hk : 2 ≤ k) (x : Fin k × Fin 2 → ZMod 2) :
    cczPhase (cycleBlocks k) x = ∑ j, four (x (j, 0) * x (j, 1) * x (nxt j, 0)) := by
  rw [cczPhase, cycleBlocks, sum_image (fun j _ j' _ h => cycBlock_injective h)]
  refine sum_congr rfl fun j _ => ?_
  have h1 : ((j, (1 : Fin 2)) : Fin k × Fin 2) ∉ ({(nxt j, 0)} : Finset (Fin k × Fin 2)) := by
    simp
  have h0 : ((j, (0 : Fin 2)) : Fin k × Fin 2) ∉ ({(j, 1), (nxt j, 0)} : Finset _) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨by simp, fun h => nxt_ne_self hk j h.1.symm⟩
  rw [cycBlock, prod_insert h0, prod_insert h1, prod_singleton, mul_assoc]

variable (k) in
/-- The cycle vertices `(i mod k, 0)`. -/
def cv (hk : 0 < k) (i : ℕ) : Fin k × Fin 2 := (⟨i % k, Nat.mod_lt _ hk⟩, 0)

variable (k) in
/-- The leaves `((i - 1) mod k, 1)`. -/
def cw (hk : 0 < k) (i : ℕ) : Fin k × Fin 2 := (⟨(i - 1) % k, Nat.mod_lt _ hk⟩, 1)

lemma chainPhase_cycle (hk : 2 ≤ k) (x : Fin k × Fin 2 → ZMod 2) :
    chainPhase (cv k (by omega)) (cw k (by omega)) k x =
      ∑ j, four (x (j, 0) * x (j, 1) * x (nxt j, 0)) := by
  rw [chainPhase, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have e1 : cv k (by omega) j = (j, 0) := by
    simp [cv, Nat.mod_eq_of_lt j.isLt]
  have e2 : cw k (by omega) (j + 1) = (j, 1) := by
    simp [cw, Nat.mod_eq_of_lt j.isLt]
  have e3 : cv k (by omega) (j + 1) = (nxt j, 0) := by
    simp [cv, nxt]
  rw [e1, e2, e3]

lemma fin_eq_iff_val {a b : Fin k} : a = b ↔ a.val = b.val := Fin.ext_iff

namespace Circuit

/-- The lower bound `4k + 3` for a cycle of `k ≥ 5` blocks, from the chordless-cycle
obstruction. -/
theorem cycleLayer_tCount_ge_of_five (hk : 5 ≤ k) {A : Type*} [DecidableEq A]
    {C : List (Gate ((Fin k × Fin 2) ⊕ A))} (hC : Implements C (cczPhase (cycleBlocks k))) :
    4 * k + 3 ≤ tCount C := by
  have hk0 : 0 < k := by omega
  have : Nonempty (Fin k × Fin 2) := ⟨(⟨0, hk0⟩, 0)⟩
  have hmod : ∀ i, i < k → i % k = i := fun i hi => Nat.mod_eq_of_lt hi
  have key := cycle_tCount_ge (blocks := cycleBlocks k) (C := C) (cycle_card3 (by omega))
    (cycle_linear (by omega)) cycle_cover hC (cv k hk0) (cw k hk0) (cw k hk0 k) (k - 1)
    (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Fintype.card_prod, Fintype.card_fin] at key
    linarith
  · -- block `C_0 = {p, u_0, u_r}`
    refine mem_image.mpr ⟨⟨k - 1, by omega⟩, mem_univ _, ?_⟩
    ext ⟨a, b⟩
    simp only [cycBlock, cv, cw, mem_insert, mem_singleton, Prod.mk.injEq, fin_eq_iff_val,
      nxt_val, Nat.zero_mod, show k - 1 + 1 = k by omega, ite_true, hmod (k - 1) (by omega)]
    tauto
  · -- blocks `C_i = {u_{i-1}, u_i, w_i}`
    intro i hi1 hi2
    refine mem_image.mpr ⟨⟨i - 1, by omega⟩, mem_univ _, ?_⟩
    ext ⟨a, b⟩
    simp only [cycBlock, cv, cw, mem_insert, mem_singleton, Prod.mk.injEq, fin_eq_iff_val,
      nxt_val, hmod (i - 1) (by omega), hmod i (by omega), show i - 1 + 1 = i by omega,
      show ¬ (i = k) by omega, ite_false]
    tauto
  · simp [cw, cv]
  · simp [cw, cv]
  · simp only [cv, ne_eq, Prod.mk.injEq, and_true, fin_eq_iff_val, hmod (k - 1) (by omega),
      Nat.zero_mod]
    omega
  · intro i hi1 hi2
    simp only [cv, ne_eq, Prod.mk.injEq, and_true, fin_eq_iff_val, hmod (i - 1) (by omega),
      hmod i (by omega)]
    omega
  · intro i _ _; simp [cv, cw]
  · intro i _ _; simp [cv, cw]
  · -- `p` is adjacent to no interior vertex
    intro i hi1 hi2 h
    obtain ⟨j, hp, hu⟩ := adjacent_cycle.mp h
    simp only [cv, cw] at hp hu
    rw [cycBlock_one] at hp
    rw [cycBlock_zero, ← hp] at hu
    simp only [fin_eq_iff_val, nxt_val, hmod i (by omega), hmod (k - 1) (by omega),
      show k - 1 + 1 = k by omega, ite_true] at hu
    omega
  · -- `w_1` is not adjacent to `w_r`
    intro h
    obtain ⟨j, h1, h2⟩ := adjacent_cycle.mp h
    simp only [cw] at h1 h2
    rw [cycBlock_one] at h1 h2
    have := congrArg Fin.val (h1.trans h2.symm)
    simp only [Nat.sub_self, Nat.zero_mod, hmod (k - 1 - 1) (by omega)] at this
    omega
  · -- `u_1` is not adjacent to `u_{r-1}`
    intro h
    obtain ⟨j, h1, h2⟩ := adjacent_cycle.mp h
    simp only [cv] at h1 h2
    rw [cycBlock_zero] at h1 h2
    have hj := j.isLt
    simp only [fin_eq_iff_val, nxt_val, hmod 1 (by omega), hmod (k - 1 - 1) (by omega)] at h1 h2
    split_ifs at h1 h2 <;> omega

/-- The lower bound `15` for the cycle of three blocks (the triangle). -/
theorem cycleLayer_tCount_ge_three {A : Type*} [DecidableEq A]
    {C : List (Gate ((Fin 3 × Fin 2) ⊕ A))} (hC : Implements C (cczPhase (cycleBlocks 3))) :
    4 * 3 + 3 ≤ tCount C := by
  have hnadj : ¬ Adjacent (cycleBlocks 3) (0, 0) (1, 1) := by
    unfold Adjacent; decide
  have := triangle_tCount_ge (blocks := cycleBlocks 3) (cycle_card3 (by norm_num))
    (cycle_linear (by norm_num)) cycle_cover hC
    (a := (0, 0)) (b := (1, 0)) (c := (0, 1)) (d := (2, 0)) (e := (2, 1)) (f := (1, 1))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnadj
  simpa using this

/-- The lower bound `19` for the cycle of four blocks. -/
theorem cycleLayer_tCount_ge_four {A : Type*} [DecidableEq A]
    {C : List (Gate ((Fin 4 × Fin 2) ⊕ A))} (hC : Implements C (cczPhase (cycleBlocks 4))) :
    4 * 4 + 3 ≤ tCount C := by
  have := square_tCount_ge (blocks := cycleBlocks 4) (cycle_card3 (by norm_num))
    (cycle_linear (by norm_num)) cycle_cover hC
    (v0 := (1, 0)) (v1 := (2, 0)) (v2 := (3, 0)) (v3 := (0, 0)) (w0 := (0, 1)) (w1 := (1, 1))
    (w2 := (2, 1)) (w3 := (3, 1)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold Adjacent; decide) (by unfold Adjacent; decide) (by unfold Adjacent; decide)
    (by unfold Adjacent; decide) (by unfold Adjacent; decide) (by unfold Adjacent; decide)
  simpa using this

/-- **The `T`-count of a cycle of `k` `CCZ` gates** (new for `k ≥ 4`; for `k = 3` the value
`15` is arXiv:2610.01024v3, Remark 41, obtained there by exact decoding). For `k ≥ 3`, the
cycle layer on `n = 2k` qubits (block `j` on `(j,0), (j,1), (j+1,0)`) is implemented by a
Hadamard-free circuit with one clean ancilla and `4k + 3 = 2n + 3` `T` gates, and every
Hadamard-free `{CNOT, X, T}` circuit with clean ancillas implementing it uses at least `4k + 3`.
The sharing floor `2n + 1` is missed by exactly two. -/
theorem cycleLayer_tCount_eq (hk : 3 ≤ k) :
    (∃ C : List (Gate ((Fin k × Fin 2) ⊕ Unit)),
      Implements C (cczPhase (cycleBlocks k)) ∧ tCount C = 4 * k + 3) ∧
    ∀ {A : Type} [DecidableEq A] (C : List (Gate ((Fin k × Fin 2) ⊕ A))),
      Implements C (cczPhase (cycleBlocks k)) → 4 * k + 3 ≤ tCount C := by
  refine ⟨?_, fun C hC => ?_⟩
  · obtain ⟨hodd, heval⟩ := chainTerms_spec (cv k (by omega)) (cw k (by omega)) k (by omega)
    have hL : ∀ x, evalTerms (chainTerms (cv k (by omega)) (cw k (by omega)) k) x =
        cczPhase (cycleBlocks k) x + 0 := by
      intro x
      rw [heval, chainPhase_cycle (by omega), cczPhase_cycle (by omega)]
    obtain ⟨himpl, hcount⟩ := realize_implements hL
    exact ⟨_, himpl, by rw [hcount, hodd]⟩
  · rcases Nat.lt_or_ge k 5 with h | h
    · interval_cases k
      · exact cycleLayer_tCount_ge_three hC
      · exact cycleLayer_tCount_ge_four hC
    · exact cycleLayer_tCount_ge_of_five h hC

end Circuit

end TCount
