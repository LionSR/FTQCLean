/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SubspaceCount
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# The Möbius function of the subspace lattice

Let `V` be a finite vector space over a field with `q` elements.

* `alt_sum_qbinom` : `∑_k (-1)^k q^{C(k,2)} [n, k]_q = 0` for `n ≥ 1` (the `q`-binomial theorem at
  `t = -1`).
* `sum_submodule_eq_zero` : `∑_{W ≤ V} (-1)^{dim W} q^{C(dim W, 2)} = 0` when `dim V ≥ 1`.
* `mu_bot` : the Möbius function of the lattice of subspaces is
  `μ(0, U) = (-1)^{dim U} q^{C(dim U, 2)}` (Philip Hall; Rota).
-/

namespace SubspaceMobius

open Finset Module Submodule QBinomial

/-- `∑_k (-1)^k q^{C(k,2)} [n, k]_q = 0` for `n ≥ 1`. -/
theorem alt_sum_qbinom {R : Type*} [CommRing R] (q : R) {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ range (n + 1), (-1) ^ k * q ^ k.choose 2 * qbinom q n k = 0 := by
  have h := q_binomial_theorem q (-1) n
  rw [prod_eq_zero (mem_range.mpr hn) (by simp)] at h
  rw [h]
  refine sum_congr rfl fun k _ => ?_
  ring

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]

local notation "q" => Fintype.card K

/-- The candidate value `(-1)^{dim W} q^{C(dim W, 2)}`. -/
def f (n : ℕ) : ℤ := (-1) ^ n * (q : ℤ) ^ n.choose 2

omit [Fintype K] in
theorem finite_submodule : Finite (Submodule K V) :=
  Finite.of_injective (fun W : Submodule K V => (W : Set V)) SetLike.coe_injective

/-- The alternating sum over all subspaces vanishes in positive dimension. -/
theorem sum_submodule_eq_zero [Fintype (Submodule K V)] (hV : 0 < finrank K V) :
    ∑ W : Submodule K V, f (K := K) (finrank K W) = 0 := by
  classical
  set n := finrank K V
  rw [← sum_fiberwise_of_maps_to (fun (W : Submodule K V) (_ : W ∈ univ) =>
    (mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le W)) : finrank K W ∈ range (n + 1)))]
  have hcard : ∀ k ∈ range (n + 1),
      ∑ W ∈ (univ.filter fun W : Submodule K V => finrank K W = k), f (K := K) (finrank K W) =
        (-1) ^ k * (q : ℤ) ^ k.choose 2 * qbinom (q : ℤ) n k := by
    intro k hk
    rw [sum_congr rfl fun W hW => by rw [(mem_filter.mp hW).2], sum_const, nsmul_eq_mul]
    have hG : #({W ∈ univ | finrank K W = k} : Finset (Submodule K V)) =
        Nat.card (SubspaceCount.Gr K V k) := by
      rw [SubspaceCount.Gr, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hG, SubspaceCount.card_grassmannian k (by have := mem_range.mp hk; omega),
      QBinomial.qbinom_natCast, f]
    ring
  rw [sum_congr rfl hcard]
  exact alt_sum_qbinom _ hV

omit [Fintype K] [Finite V] in
open Classical in
/-- Transport: the sum over subspaces of `V` contained in `U` is the sum over subspaces of `U`. -/
theorem sum_Iic [Fintype (Submodule K V)] (U' : Submodule K V) [Fintype (Submodule K U')]
    (g : ℕ → ℤ) :
    ∑ W ∈ (univ.filter fun W : Submodule K V => W ≤ U'), g (finrank K W) =
      ∑ W : Submodule K U', g (finrank K W) := by
  classical
  refine sum_nbij' (fun W => W.comap U'.subtype) (fun W => W.map U'.subtype)
    (fun _ _ => mem_univ _) (fun W _ => mem_filter.mpr ⟨mem_univ _, map_subtype_le U' W⟩)
    (fun W hW => ?_) (fun W _ => comap_map_eq_of_injective U'.injective_subtype W)
    (fun W hW => ?_)
  · rw [map_comap_subtype, inf_eq_right.mpr (mem_filter.mp hW).2]
  · rw [← finrank_map_subtype_eq U' (W.comap U'.subtype), map_comap_subtype,
      inf_eq_right.mpr (mem_filter.mp hW).2]

/-- **The Möbius function of the subspace lattice**: `μ(0, U) = (-1)^{dim U} q^{C(dim U, 2)}`. -/
theorem mu_bot [DecidableEq (Submodule K V)] [LocallyFiniteOrder (Submodule K V)]
    (U : Submodule K V) :
    IncidenceAlgebra.mu ℤ ⊥ U = f (K := K) (finrank K U) := by
  classical
  induction hU : finrank K U using Nat.strong_induction_on generalizing U with
  | _ d ih =>
  rw [IncidenceAlgebra.mu_apply]
  by_cases h0 : (⊥ : Submodule K V) = U
  · subst h0
    rw [ite_eq_left rfl]
    rw [finrank_bot] at hU
    subst hU
    simp [f]
  rw [ite_eq_right h0]
  have hIH : ∑ x ∈ Ico ⊥ U, IncidenceAlgebra.mu ℤ ⊥ x =
      ∑ x ∈ Ico ⊥ U, f (K := K) (finrank K x) := by
    refine sum_congr rfl fun x hx => ?_
    have hlt : x < U := (mem_Ico.mp hx).2
    exact ih _ (hU ▸ Submodule.finrank_lt_finrank_of_lt hlt) x rfl
  rw [hIH]
  have : Finite (Submodule K U) := finite_submodule
  let _ : Fintype (Submodule K U) := Fintype.ofFinite _
  let _ : Fintype (Submodule K V) := Fintype.ofFinite _
  have hpos : 0 < finrank K U := by
    rcases Nat.eq_zero_or_pos (finrank K U) with h | h
    · exact absurd (Submodule.finrank_eq_zero.mp h).symm h0
    · exact h
  have hsum := sum_submodule_eq_zero (K := K) (V := U) hpos
  rw [← sum_Iic U (fun n => f (K := K) n)] at hsum
  have hIcc : (univ.filter fun W : Submodule K V => W ≤ U) = (Ico ⊥ U).cons U (by simp) := by
    ext W
    simp only [mem_filter, mem_univ, true_and, mem_cons, mem_Ico, bot_le]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inr h
      · exact Or.inl h
    · rintro (h | h)
      · exact h.le
      · exact h.le
  rw [hIcc, sum_cons] at hsum
  rw [← hU]
  linarith

end SubspaceMobius
