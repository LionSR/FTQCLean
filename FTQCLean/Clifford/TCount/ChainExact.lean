/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.TCount.ChainConstruction
import FTQCLean.Clifford.TCount.CycleObstruction

/-!
# Exact `T`-count of a chain of `CCZ` gates

The chain of `k` blocks on the qubits `Fin (k+1) ⊕ Fin k`: block `j` is
`{inl j, inr j, inl (j+1)}`, so consecutive blocks share one qubit (the carry triples of a
ripple-carry adder). There are `n = 2k + 1` qubits.

`TCount.Circuit.chainLayer_tCount_eq`: the Hadamard-free `T`-count is exactly `4k + 3 = 2n + 1`,
the sharing floor (arXiv:2610.01024v3, the chain layer after Proposition 39; Theorem 38 for the
related fan-out). Lower bound: `Circuit.sharing_floor`; upper bound: `chainTerms_spec`.
-/

namespace TCount

open Finset

variable {k : ℕ}

/-- Block `j` of the chain. -/
def chBlock (j : Fin k) : Finset (Fin (k + 1) ⊕ Fin k) :=
  {Sum.inl j.castSucc, Sum.inr j, Sum.inl j.succ}

variable (k) in
/-- The blocks of the chain of length `k`. -/
def chainBlocks : Finset (Finset (Fin (k + 1) ⊕ Fin k)) := univ.image chBlock

lemma chBlock_inr {j j' : Fin k} : Sum.inr j' ∈ chBlock j ↔ j' = j := by
  simp [chBlock]

lemma chBlock_inl {j : Fin k} {a : Fin (k + 1)} :
    Sum.inl a ∈ chBlock j ↔ a = j.castSucc ∨ a = j.succ := by
  simp [chBlock]

lemma chBlock_injective : Function.Injective (chBlock (k := k)) := by
  intro j j' h
  exact chBlock_inr.mp (h ▸ chBlock_inr.mpr rfl)

lemma chain_card3 : ∀ B ∈ chainBlocks k, B.card = 3 := by
  intro B hB
  obtain ⟨j, -, rfl⟩ := mem_image.mp hB
  rw [chBlock, card_eq_three]
  refine ⟨_, _, _, by simp, ?_, by simp, rfl⟩
  simp [Fin.ext_iff]

lemma chain_linear :
    ∀ B ∈ chainBlocks k, ∀ B' ∈ chainBlocks k, B ≠ B' → (B ∩ B').card ≤ 1 := by
  intro B hB B' hB' hne
  obtain ⟨j, -, rfl⟩ := mem_image.mp hB
  obtain ⟨j', -, rfl⟩ := mem_image.mp hB'
  have hjj : j ≠ j' := fun h => hne (h ▸ rfl)
  rw [card_le_one]
  rintro (a | a) ha (b | b) hb <;> rw [mem_inter] at ha hb
  · rw [chBlock_inl, chBlock_inl] at ha hb
    have := Fin.val_ne_of_ne hjj
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at ha hb
    congr 1
    apply Fin.ext
    omega
  · rw [chBlock_inr, chBlock_inr] at hb
    exact absurd (hb.1.symm.trans hb.2) hjj
  · rw [chBlock_inr, chBlock_inr] at ha
    exact absurd (ha.1.symm.trans ha.2) hjj
  · rw [chBlock_inr, chBlock_inr] at ha
    exact absurd (ha.1.symm.trans ha.2) hjj

lemma chain_cover (hk : 1 ≤ k) : ∀ p : Fin (k + 1) ⊕ Fin k, ∃ B ∈ chainBlocks k, p ∈ B := by
  rintro (a | j)
  · by_cases ha : a.val < k
    · refine ⟨chBlock ⟨a.val, ha⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [chBlock_inl]; left; ext; simp
    · refine ⟨chBlock ⟨k - 1, by omega⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
      rw [chBlock_inl]; right; ext; simp; have := a.isLt; omega
  · exact ⟨chBlock j, mem_image_of_mem _ (mem_univ _), chBlock_inr.mpr rfl⟩

lemma cczPhase_chain (x : Fin (k + 1) ⊕ Fin k → ZMod 2) :
    cczPhase (chainBlocks k) x =
      ∑ j : Fin k, four (x (Sum.inl j.castSucc) * x (Sum.inr j) * x (Sum.inl j.succ)) := by
  rw [cczPhase, chainBlocks, sum_image (fun j _ j' _ h => chBlock_injective h)]
  refine sum_congr rfl fun j _ => ?_
  have h1 : (Sum.inr j : Fin (k + 1) ⊕ Fin k) ∉ ({Sum.inl j.succ} : Finset _) := by simp
  have h0 : (Sum.inl j.castSucc : Fin (k + 1) ⊕ Fin k) ∉
      ({Sum.inr j, Sum.inl j.succ} : Finset _) := by
    simp [Fin.ext_iff]
  rw [chBlock, prod_insert h0, prod_insert h1, prod_singleton, mul_assoc]

variable (k) in
/-- The chain vertices. -/
def chv (i : ℕ) : Fin (k + 1) ⊕ Fin k := Sum.inl ⟨i % (k + 1), Nat.mod_lt _ (by omega)⟩

lemma chainPhase_chain (hk : 1 ≤ k) (x : Fin (k + 1) ⊕ Fin k → ZMod 2) :
    chainPhase (chv k) (fun i => Sum.inr ⟨(i - 1) % k, Nat.mod_lt _ (by omega)⟩) k x =
      ∑ j : Fin k, four (x (Sum.inl j.castSucc) * x (Sum.inr j) * x (Sum.inl j.succ)) := by
  rw [chainPhase, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hj := j.isLt
  have e1 : chv k j = Sum.inl j.castSucc := by
    simp [chv, Fin.ext_iff, Nat.mod_eq_of_lt (show (j : ℕ) < k + 1 by omega)]
  have e2 : (Sum.inr ⟨(j + 1 - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin (k + 1) ⊕ Fin k) =
      Sum.inr j := by
    simp [Nat.mod_eq_of_lt hj]
  have e3 : chv k (j + 1) = Sum.inl j.succ := by
    simp [chv, Fin.ext_iff, Nat.mod_eq_of_lt (show (j : ℕ) + 1 < k + 1 by omega)]
  rw [e1, e2, e3]

namespace Circuit

/-- **The `T`-count of a chain of `k ≥ 1` `CCZ` gates** (arXiv:2610.01024v3, the chain layer
after Proposition 39; the carry triples of a ripple-carry adder). On `n = 2k + 1` qubits it is
exactly `4k + 3 = 2n + 1`: a Hadamard-free circuit with one clean ancilla attains it, and every
Hadamard-free `{CNOT, X, T}` circuit with clean ancillas needs at least that many. -/
theorem chainLayer_tCount_eq (hk : 1 ≤ k) :
    (∃ C : List (Gate ((Fin (k + 1) ⊕ Fin k) ⊕ Unit)),
      Implements C (cczPhase (chainBlocks k)) ∧ tCount C = 4 * k + 3) ∧
    ∀ {A : Type} [DecidableEq A] (C : List (Gate ((Fin (k + 1) ⊕ Fin k) ⊕ A))),
      Implements C (cczPhase (chainBlocks k)) → 4 * k + 3 ≤ tCount C := by
  refine ⟨?_, fun C hC => ?_⟩
  · obtain ⟨hodd, heval⟩ := chainTerms_spec (chv k)
      (fun i => Sum.inr ⟨(i - 1) % k, Nat.mod_lt _ (by omega)⟩) k hk
    have hL : ∀ x, evalTerms (chainTerms (chv k)
        (fun i => Sum.inr ⟨(i - 1) % k, Nat.mod_lt _ (by omega)⟩) k) x =
        cczPhase (chainBlocks k) x + 0 := by
      intro x
      rw [heval, chainPhase_chain hk, cczPhase_chain]
    obtain ⟨himpl, hcount⟩ := realize_implements hL
    exact ⟨_, himpl, by rw [hcount, hodd]⟩
  · have : Nonempty (Fin (k + 1) ⊕ Fin k) := ⟨Sum.inl 0⟩
    have := sharing_floor chain_card3 chain_linear (chain_cover hk) hC
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega

end Circuit

end TCount
