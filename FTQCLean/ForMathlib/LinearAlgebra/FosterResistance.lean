/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace

/-!
# Foster's theorem on effective resistances

For a graph `G` with Laplacian `L` and a generalised inverse `M` of `L` (`L M L = L`; the
Moore–Penrose pseudoinverse is one), the **effective resistance** between `u` and `v` is
`R(u, v) = (e_u - e_v)ᵀ M (e_u - e_v)`. On the range of `L`, which contains `e_u - e_v` for a
connected graph, the quadratic form does not depend on the choice of `M` (`quad_range`).

**Theorem** (`foster`, `foster_connected`). `∑_{edges uv} R(u, v) = rank L`, which is `n - 1`
for a connected graph on `n` vertices.

**Proof.** `L = ½ ∑_{(u, v) adjacent} b_{uv} b_{uv}ᵀ` with `b_{uv} = e_u - e_v`
(`sum_adj_b_mul`), so `∑ b_{uv}ᵀ M b_{uv} = 2 tr(M L)` (`sum_adj_quad`). As `M L` is idempotent
its trace is its rank, and `rank (M L) = rank L` because `L = L (M L)`. Finally
`rank L = n - #components` by Mathlib's description of the kernel of `L`.

Equivalently, the edge leverage scores of a graph sum to `n - 1`: this is why sampling edges with
probability proportional to `R(u, v)` (Spielman–Srivastava sparsification) keeps `O(n log n)`
edges in expectation.

## References

* R. M. Foster, *The average impedance of an electrical network*, Contributions to Applied
  Mechanics (1949).
* D. A. Spielman and N. Srivastava, *Graph sparsification by effective resistances*, SIAM J.
  Comput. 40 (2011).
-/

open Finset Matrix SimpleGraph

namespace FosterResistance

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `b_{uv} = e_u - e_v`. -/
def b (u v : V) : V → ℝ := Pi.single u 1 - Pi.single v 1

theorem sum_adj_b_mul (i j : V) :
    ∑ u, ∑ v, (if G.Adj u v then b u v i * b u v j else 0) =
      2 * ((if i = j then (G.degree i : ℝ) else 0) - if G.Adj i j then 1 else 0) := by
  have hexp : ∀ u v, (if G.Adj u v then b u v i * b u v j else 0) =
      (if G.Adj u v ∧ u = i ∧ u = j then (1 : ℝ) else 0) +
      (if G.Adj u v ∧ v = i ∧ v = j then (1 : ℝ) else 0) -
      (if G.Adj u v ∧ u = i ∧ v = j then (1 : ℝ) else 0) -
      (if G.Adj u v ∧ v = i ∧ u = j then (1 : ℝ) else 0) := by
    intro u v
    by_cases ha : G.Adj u v
    · have huv : u ≠ v := G.ne_of_adj ha
      simp only [b, Pi.sub_apply, Pi.single_apply, ha, true_and, ite_true]
      by_cases hui : u = i <;> by_cases huj : u = j <;> by_cases hvi : v = i <;>
        by_cases hvj : v = j <;> simp_all [eq_comm]
    · simp [ha]
  have hdeg : ∀ i, ∑ v, (if G.Adj i v then (1 : ℝ) else 0) = G.degree i := by
    intro i
    rw [← G.card_neighborFinset_eq_degree, sum_boole]
    congr 2; ext v; simp
  have t1 : ∑ u, ∑ v, (if G.Adj u v ∧ u = i ∧ u = j then (1 : ℝ) else 0) =
      if i = j then (G.degree i : ℝ) else 0 := by
    have : ∀ u, ∑ v, (if G.Adj u v ∧ u = i ∧ u = j then (1 : ℝ) else 0) =
        if u = i then (if i = j then ∑ v, (if G.Adj i v then (1 : ℝ) else 0) else 0) else 0 := by
      intro u
      by_cases hu : u = i
      · subst hu; by_cases hij : u = j <;> simp [hij]
      · simp [hu]
    simp only [this, sum_ite_eq', mem_univ, ite_true, hdeg]
  have t2 : ∑ u, ∑ v, (if G.Adj u v ∧ v = i ∧ v = j then (1 : ℝ) else 0) =
      if i = j then (G.degree i : ℝ) else 0 := by
    rw [sum_comm]
    have : ∀ v, ∑ u, (if G.Adj u v ∧ v = i ∧ v = j then (1 : ℝ) else 0) =
        if v = i then (if i = j then ∑ u, (if G.Adj i u then (1 : ℝ) else 0) else 0) else 0 := by
      intro v
      by_cases hv : v = i
      · subst hv; by_cases hij : v = j <;> simp [hij, G.adj_comm]
      · simp [hv]
    simp only [this, sum_ite_eq', mem_univ, ite_true, hdeg]
  have t3 : ∑ u, ∑ v, (if G.Adj u v ∧ u = i ∧ v = j then (1 : ℝ) else 0) =
      if G.Adj i j then 1 else 0 := by
    have : ∀ u, ∑ v, (if G.Adj u v ∧ u = i ∧ v = j then (1 : ℝ) else 0) =
        if u = i then (if G.Adj i j then 1 else 0) else 0 := by
      intro u
      by_cases hu : u = i
      · subst hu
        rw [sum_eq_single j (fun v _ hv => by simp [hv]) (by simp)]
        simp
      · simp [hu]
    simp only [this, sum_ite_eq', mem_univ, ite_true]
  have t4 : ∑ u, ∑ v, (if G.Adj u v ∧ v = i ∧ u = j then (1 : ℝ) else 0) =
      if G.Adj i j then 1 else 0 := by
    have : ∀ u, ∑ v, (if G.Adj u v ∧ v = i ∧ u = j then (1 : ℝ) else 0) =
        if u = j then (if G.Adj i j then 1 else 0) else 0 := by
      intro u
      by_cases hu : u = j
      · subst hu
        rw [sum_eq_single i (fun v _ hv => by simp [hv]) (by simp)]
        simp [G.adj_comm]
      · simp [hu]
    simp only [this, sum_ite_eq', mem_univ, ite_true]
  simp only [hexp, sum_add_distrib, sum_sub_distrib, t1, t2, t3, t4]
  ring

theorem lap_apply (i j : V) : G.lapMatrix ℝ i j =
    (if i = j then (G.degree i : ℝ) else 0) - if G.Adj i j then 1 else 0 := by
  simp [lapMatrix, degMatrix, diagonal_apply, adjMatrix_apply]

omit [DecidableEq V] in
theorem sum_swap4 (F : V → V → V → V → ℝ) :
    ∑ u, ∑ v, ∑ i, ∑ j, F u v i j = ∑ i, ∑ j, ∑ u, ∑ v, F u v i j := by
  have e1 : ∀ u, ∑ v, ∑ i, ∑ j, F u v i j = ∑ i, ∑ j, ∑ v, F u v i j := by
    intro u; rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
  simp only [e1]
  rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm

theorem sum_adj_quad (M : Matrix V V ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then b u v ⬝ᵥ (M *ᵥ b u v) else 0) = 2 * (M * G.lapMatrix ℝ).trace
    := by
  have h1 : ∀ u v, (if G.Adj u v then b u v ⬝ᵥ (M *ᵥ b u v) else 0) =
      ∑ i, ∑ j, M i j * (if G.Adj u v then b u v i * b u v j else 0) := by
    intro u v
    split_ifs
    · simp only [dotProduct, mulVec, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · simp
  simp only [h1]
  rw [sum_swap4 (fun u v i j => M i j * (if G.Adj u v then b u v i * b u v j else 0))]
  simp only [← mul_sum, sum_adj_b_mul]
  rw [trace, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [lap_apply]
  by_cases hij : i = j
  · subst hij; ring
  · simp only [hij, Ne.symm hij, ite_false, G.adj_comm i j]
    ring

omit [DecidableEq V] in
/-- The trace of an idempotent real matrix is its rank. -/
theorem trace_eq_rank_of_idem {P : Matrix V V ℝ} (h : P * P = P) :
    P.trace = P.rank := by
  classical
  have hf : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  rw [← Matrix.trace_mulVecLin_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hf).trace,
    Matrix.finrank_range_mulVecLin]

/-- **Foster's theorem** for a generalised inverse `M` of the Laplacian (`L M L = L`):
`∑_{(u, v) adjacent} (e_u - e_v)ᵀ M (e_u - e_v) = 2 rank L`. -/
theorem foster (M : Matrix V V ℝ) (hM : G.lapMatrix ℝ * M * G.lapMatrix ℝ = G.lapMatrix ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then b u v ⬝ᵥ (M *ᵥ b u v) else 0) = 2 * (G.lapMatrix ℝ).rank := by
  rw [sum_adj_quad]
  congr 1
  set L := G.lapMatrix ℝ
  have hidem : (M * L) * (M * L) = M * L := by
    calc M * L * (M * L) = M * (L * M * L) := by simp only [Matrix.mul_assoc]
      _ = M * L := by rw [hM]
  rw [trace_eq_rank_of_idem hidem]
  have h1 : (M * L).rank ≤ L.rank := rank_mul_le_right M L
  have h2 : L.rank ≤ (M * L).rank := by
    calc L.rank = (L * (M * L)).rank := by rw [← Matrix.mul_assoc, hM]
      _ ≤ (M * L).rank := rank_mul_le_right L (M * L)
  exact_mod_cast le_antisymm h1 h2

theorem rank_lap_connected (hconn : G.Connected) :
    (G.lapMatrix ℝ).rank = Fintype.card V - 1 := by
  have hcard : Fintype.card G.ConnectedComponent = 1 := by
    rw [Fintype.card_eq_one_iff]
    obtain ⟨v⟩ := hconn.nonempty
    refine ⟨G.connectedComponentMk v, fun c => ?_⟩
    induction c using ConnectedComponent.ind with
    | h w => exact ConnectedComponent.eq.2 (hconn.preconnected w v)
  have hker := G.card_connectedComponent_eq_finrank_ker_mulVecLin_lapMatrix
  have hrn := LinearMap.finrank_range_add_finrank_ker (G.lapMatrix ℝ).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, ← hker, hcard] at hrn
  have : (G.lapMatrix ℝ).rank = Module.finrank ℝ (LinearMap.range (G.lapMatrix ℝ).mulVecLin) :=
    (Matrix.finrank_range_mulVecLin _).symm
  omega

/-- **Foster's theorem**: in a connected graph the effective resistances of the edges sum to
`n - 1`. Summing over ordered adjacent pairs counts each edge twice. -/
theorem foster_connected (hconn : G.Connected) (M : Matrix V V ℝ)
    (hM : G.lapMatrix ℝ * M * G.lapMatrix ℝ = G.lapMatrix ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then b u v ⬝ᵥ (M *ᵥ b u v) else 0) =
      2 * ((Fintype.card V : ℝ) - 1) := by
  rw [foster G M hM, rank_lap_connected G hconn]
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 hconn.nonempty
  push_cast [Nat.cast_sub this]
  ring

/-- The quadratic form of a generalised inverse is independent of the choice on the range of
`L`: `(L y)ᵀ M (L y) = yᵀ L y`. -/
theorem quad_range (M : Matrix V V ℝ) (hM : G.lapMatrix ℝ * M * G.lapMatrix ℝ = G.lapMatrix ℝ)
    (y : V → ℝ) :
    (G.lapMatrix ℝ *ᵥ y) ⬝ᵥ (M *ᵥ (G.lapMatrix ℝ *ᵥ y)) = y ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) := by
  have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := (G.isSymm_lapMatrix (R := ℝ)).eq
  rw [dotProduct_comm, dotProduct_mulVec, mulVec_mulVec, ← mulVec_transpose, hsymm]
  rw [mulVec_mulVec, ← Matrix.mul_assoc, hM, dotProduct_comm]

end FosterResistance
