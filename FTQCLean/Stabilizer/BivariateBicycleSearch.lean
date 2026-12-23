/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BivariateBicycle
import FTQCLean.Stabilizer.SyndromeSearch
import FTQCLean.Stabilizer.TwoBlockShift
import Mathlib.Data.List.Forall2

/-!
# The distance of a bivariate bicycle code from a search

The qubits of a bivariate bicycle code and its `Z`-checks are numbered in some order. The code of a
vector is the binary number formed by its `Z`-syndrome followed by the vector itself. The
translations of the group preserve the code, so an `X`-logical operator outside the stabilizer can
be translated to contain one of the two qubits of the origin; the search `SyndromeSearch.searchG`
from these two qubits then bounds its weight from below, whenever every vector the search is allowed
to reach is a sum of `X`-checks. The argument is the same for all the codes of the family that are
certified in this way; only the numbering and the search depend on the code.

## Main definitions

* `BBSearch.rows`: the rows of the code of a vector: the `Z`-checks, then the qubits.
* `BBSearch.leaf`: the leaf test of the search.

## Main statements

* `BBSearch.forall_mem_C_X`: sums of `X`-checks, given as binary numbers, are in the stabilizer.
* `BBSearch.xDistGE_of_search`: the lower bound on the `X`-distance.

Source: S. Bravyi, A. W. Cross, J. M. Gambetta, D. Maslov, P. Rall, and T. J. Yoder,
*High-threshold and low-overhead fault-tolerant quantum memory*, Nature 627, 778–782 (2024),
arXiv:2308.07915v2, Table 1.
-/

open Matrix

namespace BBSearch

variable {ℓ m : ℕ} [NeZero ℓ] [NeZero m] {A B : Finset (ZMod ℓ × ZMod m)} {N n R : ℕ}

/-- The rows of the code of a vector: the `Z`-checks in the order `g`, then the qubits in the
order `e`. -/
def rows (A B : Finset (ZMod ℓ × ZMod m)) (g : (ZMod ℓ × ZMod m) ≃ Fin N)
    (e : ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) ≃ Fin n) (R : ℕ) : Matrix (Fin R) (Fin n) F2 :=
  Matrix.of fun r q => if h : r.val < N then bbHZ ℓ m A B (g.symm ⟨r.val, h⟩) (e.symm q)
    else if r.val = q.val + N then 1 else 0

variable {g : (ZMod ℓ × ZMod m) ≃ Fin N} {e : ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) ≃ Fin n}

/-- The bits of the code of a vector. -/
theorem testBit_enc (x : Fin n → F2) (j : ℕ) :
    ((SyndromePacking.bitmask R).enc (rows A B g e R *ᵥ x)).testBit j =
      if h : j < R then decide ((rows A B g e R *ᵥ x) ⟨j, h⟩ = 1) else false :=
  SyndromePacking.testBit_bitmask_sum _ j

/-- A vector of the kernel of the `Z`-checks has no bit of the syndrome. -/
theorem enc_and_eq_zero (hR : N ≤ R) {v : (ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m) → F2}
    (hv : v ∈ (CSSCode.bivariateBicycle ℓ m A B).C_Z.dual) :
    (SyndromePacking.bitmask R).enc (rows A B g e R *ᵥ (v ∘ e.symm)) &&& (2 ^ N - 1) = 0 := by
  rw [CSSCode.bivariateBicycle, CSSCode.abelianTwoBlock, CSSCode.ofCommuting,
    CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hv
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit, testBit_enc]
  by_cases hj : j < N
  · have hrow : (rows A B g e R *ᵥ (v ∘ e.symm)) ⟨j, hj.trans_le hR⟩ = 0 := by
      have h0 := congrFun hv (g.symm ⟨j, hj⟩)
      rw [Pi.zero_apply] at h0
      rw [← h0]
      simp only [rows, Matrix.mulVec, dotProduct, Matrix.of_apply, hj, dite_true,
        Function.comp_apply]
      exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [dite_eq_left_of_eq_true (eq_true (hj.trans_le hR)), hrow]
    simp
  · simp [hj]

/-- The bits of the code above the syndrome are the vector. -/
theorem testBit_enc_shiftRight (hR : N + n ≤ R) (x : Fin n → F2) (q : Fin n) :
    ((SyndromePacking.bitmask R).enc (rows A B g e R *ᵥ x) >>> N).testBit q.val =
      decide (x q = 1) := by
  have hrow : (rows A B g e R *ᵥ x) ⟨N + q.val, by omega⟩ = x q := by
    simp only [rows, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single q]
    · simp [Nat.add_comm N]
    · intro q' _ hq'
      have h2 : ¬ (N + q.val = q'.val + N) := fun h => hq' (Fin.ext (by omega))
      simp [h2]
    · simp
  rw [Nat.testBit_shiftRight, testBit_enc, dite_eq_left_of_eq_true (eq_true (by omega)), hrow]

/-- The sums of `X`-checks listed in `L` are stabilizers; they are given in binary by `allowed`. -/
theorem forall_mem_C_X {allowed : List ℕ} (L : List (List (ZMod ℓ × ZMod m)))
    (h : List.Forall₂ (fun a s => ∀ p, (if a.testBit (e p) then (1 : F2) else 0) =
      (s.map fun t => bbHX ℓ m A B t p).sum) allowed L) :
    ∀ a ∈ allowed, (fun p => if a.testBit (e p) then (1 : F2) else 0) ∈
      (CSSCode.bivariateBicycle ℓ m A B).C_X := by
  have hrow : ∀ t, (bbHX ℓ m A B).row t ∈ (CSSCode.bivariateBicycle ℓ m A B).C_X := fun t =>
    LinearCode.mem_ofGenerator.2 ⟨Pi.single t 1, Matrix.single_one_vecMul t _⟩
  induction h with
  | nil => simp
  | @cons a s l₁ l₂ has _ ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    rw [show (fun p => if a.testBit (e p) then (1 : F2) else 0) =
      (s.map fun t => (bbHX ℓ m A B).row t).sum from funext fun p => by
        rw [has p]
        exact ((map_list_sum (Pi.evalAddMonoidHom (fun _ => F2) p) _).trans
          (by rw [List.map_map]; rfl)).symm]
    exact list_sum_mem fun c hc => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hc
      exact hrow t

/-- The leaf test of the search: a vector with zero syndrome (mask `F`, `N` bits) that is not in
the list `allowed`. -/
def leaf (F N : ℕ) (allowed : List ℕ) (c : ℕ) : Bool :=
  (c &&& F).beq 0 && !allowed.contains (c >>> N)

/-- **The distance from the search.** If the searches from the two qubits of the origin, numbered
`0` and `1`, reach no leaf outside a list of stabilizers within `k` more qubits, every `X`-logical
operator outside the stabilizer has weight at least `k + 2`. -/
theorem xDistGE_of_search
    {e : ((ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m)) ≃ Fin (n + 2)} (h0 : e (Sum.inl 0) = 0)
    (h1 : e (Sum.inr 0) = 1) (hR : N + (n + 2) ≤ R) {allowed : List ℕ}
    (hall : ∀ a ∈ allowed, (fun p => if a.testBit (e p) then (1 : F2) else 0) ∈
      (CSSCode.bivariateBicycle ℓ m A B).C_X)
    {M : Fin (n + 2) → ℕ} {L : List (ℕ × ℕ)}
    (hL : L = List.ofFn fun i =>
      (M i, (SyndromePacking.bitmask R).enc (rows A B g e R *ᵥ Pi.single i 1)))
    {F w k : ℕ} (hF : F = 2 ^ N - 1) (hV : SyndromeSearch.Valid L = true)
    (hP : ∀ p ∈ L, p.1 &&& F = p.1 ∧ SyndromeSearch.pop N (p.2 &&& F) ≤ w)
    {c₀ c₁ : ℕ} (hc₀ : (SyndromePacking.bitmask R).enc (rows A B g e R *ᵥ Pi.single 0 1) = c₀)
    (hS0 : SyndromeSearch.searchG w F (leaf F N allowed) (L.drop 1) c₀ k = true)
    (hc₁ : (SyndromePacking.bitmask R).enc (rows A B g e R *ᵥ Pi.single 1 1) = c₁)
    (hS1 : SyndromeSearch.searchG w F (leaf F N allowed) (L.drop 2) c₁ k = true) :
    (CSSCode.bivariateBicycle ℓ m A B).XDistGE (k + 2) := by
  subst hc₀ hc₁
  intro u hu hw
  by_contra hX
  obtain ⟨q, hq⟩ : ∃ q, u q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hX (by rw [show u = 0 from funext h]; exact zero_mem _)
  obtain ⟨t, ht⟩ : ∃ t : ZMod ℓ × ZMod m,
      u (twoBlockShift t (Sum.inl 0)) ≠ 0 ∨ u (twoBlockShift t (Sum.inr 0)) ≠ 0 := by
    rcases q with t | t
    · exact ⟨t, Or.inl (by simpa [twoBlockShift] using hq)⟩
    · exact ⟨t, Or.inr (by simpa [twoBlockShift] using hq)⟩
  set v := u ∘ twoBlockShift t with hvdef
  have hv : v ∈ (CSSCode.bivariateBicycle ℓ m A B).C_Z.dual :=
    CSSCode.abelianTwoBlock_dual_C_Z_shift _ _ t hu
  have hvX : v ∉ (CSSCode.bivariateBicycle ℓ m A B).C_X := fun h =>
    hX (CSSCode.abelianTwoBlock_C_X_of_shift _ _ t h)
  have h01 : (v ∘ e.symm) 0 ≠ 0 ∨ (v ∘ e.symm) 1 ≠ 0 := by
    simpa only [hvdef, Function.comp_apply, ← h0, ← h1, Equiv.symm_apply_apply] using ht
  have hF0 := enc_and_eq_zero (g := g) (e := e) (R := R) (by omega) hv
  rw [← hF] at hF0
  have hbad : leaf F N allowed ((SyndromePacking.bitmask R).enc
      (rows A B g e R *ᵥ (v ∘ e.symm))) = true := by
    rw [leaf, hF0, Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    rw [Bool.not_eq_true']
    by_contra hc
    rw [Bool.not_eq_false, List.contains_iff_mem] at hc
    refine hvX ?_
    convert hall _ hc using 1
    funext p
    rw [testBit_enc_shiftRight hR]
    rcases F2.eq_zero_or_eq_one (v p) with h | h <;> simp [h]
  have hlt := SyndromeSearch.lt_hammingNorm_of_searchG
    (ε := fun u => (SyndromePacking.bitmask R).enc (rows A B g e R *ᵥ u))
    (fun u v => by rw [Matrix.mulVec_add, ← (SyndromePacking.bitmask R).add_enc]; rfl) hL
    (hF ▸ Nat.sub_lt (by positivity) one_pos : F < 2 ^ N) hV hP hS0 hS1 _ h01 hbad hF0
  rw [hammingNorm_comp_equiv, hvdef, hammingNorm_comp_equiv] at hlt
  omega

end BBSearch
