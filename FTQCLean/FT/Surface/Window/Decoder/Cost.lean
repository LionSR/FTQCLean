/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Decoder.Logical
import Mathlib.Analysis.Complex.ExponentialBounds
import FTQCLean.FT.Counting.Peierls

/-!
# One Peierls charge for all advances

A committed discrepancy can involve three supports. On any fixed
cluster of size s the union over offending subsets costs at most
(2t)^s at rate t cubed. Summing over connected sets of degree at
most ten pays only once for a given fault history.
-/

open Finset Matrix

namespace SurfaceComputation.Window

variable {V Ω : Type} [DecidableEq V]

theorem third_cost (path : Ω → Finset V) {t : ℝ} (pos : 0 ≤ t) (small : t ≤ 1)
    (C : Finset V) :
    Witnessed path (fun _ => t ^ 3) C (fun ω => C.card ≤ 3 * (C ∩ path ω).card)
      ((2 * t) ^ C.card) := by
  let bad := C.powerset.filter fun H => C.card ≤ 3 * H.card
  refine ⟨bad, fun H h => mem_powerset.mp (mem_filter.mp h).1, fun ω h =>
    ⟨C ∩ path ω, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, h⟩, inter_subset_right⟩, ?_⟩
  calc
    BadFamily.enumerator bad (fun _ => t ^ 3) ≤ ∑ _H ∈ bad, t ^ C.card := by
      refine sum_le_sum fun H h => ?_
      rw [prod_const, ← pow_mul]
      exact pow_le_pow_of_le_one pos small (mem_filter.mp h).2
    _ ≤ (2 * t) ^ C.card := by
      rw [sum_const, nsmul_eq_mul, mul_pow]
      have h : bad.card ≤ 2 ^ C.card := (card_filter_le _ _).trans_eq (card_powerset C)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

variable [Fintype V] {J O : Type} [Fintype J] [Fintype O]
  (P : DistProblem J O V) [DecidableRel P.adjGraph.Adj]

noncomputable def charge (t : ℝ) (N b : ℕ) : ℝ := 2 * N * (64 * t) ^ b

theorem charged (degree : ∀ v, (P.adjGraph.neighborFinset v).card ≤ 10)
    {t : ℝ} (pos : 0 ≤ t) (small : 64 * t ≤ 1 / 2) {b : ℕ} (hb : 1 ≤ b)
    (f : Ω → V → F2) :
    Witnessed (fun ω => F2.support (f ω)) (fun _ => t ^ 3) univ
      (fun ω => Dense P b (f ω)) (charge t (Fintype.card V) b) := by
  classical
  have _ := hb
  let G := P.adjGraph
  let S := G.connectedClustersGE b
  have h : 0 ≤ (Fintype.card V : ℝ) := by positivity
  have num (s : ℕ) (_hs : b ≤ s) :
      (#(S.filter fun C => C.card = s) : ℝ) ≤ (Fintype.card V : ℝ) * 32 ^ s := by
    have hsub : (S.filter fun C => C.card = s) ⊆
        univ.filter fun C => C.card = s ∧ G.IsConnectedFinset C := by
      intro C hC
      rw [mem_filter] at hC ⊢
      exact ⟨mem_univ _, hC.2, (SimpleGraph.mem_connectedClustersGE.mp hC.1).2⟩
    have h1 : (#(S.filter fun C => C.card = s) : ℝ) ≤
        (Fintype.card V : ℝ) * (Real.exp 1 * (↑(10 : ℕ) : ℝ)) ^ (s - 1) :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (G.card_connectedFinset_le degree s)
    have he1 : (1 : ℝ) ≤ Real.exp 1 * (↑(10 : ℕ) : ℝ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) (by norm_num)
    have he32 : Real.exp 1 * (↑(10 : ℕ) : ℝ) ≤ 32 := by
      norm_num
      linarith [Real.exp_one_lt_d9]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ h)
    exact (pow_le_pow_right₀ he1 (Nat.sub_le s 1)).trans (pow_le_pow_left₀ (by positivity) he32 s)
  refine (Witnessed.biUnion (fun _ => pow_nonneg pos 3) S
    (fun C _ => third_cost (fun ω => F2.support (f ω)) pos (by linarith) C)).mono
      (subset_univ _) (fun ω hω => ?_) ?_
  · obtain ⟨C, big, conn, frac⟩ := hω
    exact ⟨C, SimpleGraph.mem_connectedClustersGE.mpr ⟨big, conn⟩, frac⟩
  have sum := BadFamily.sum_cluster_le_geom S (q := 2 * t) (by positivity) h
    (show (0 : ℝ) ≤ 32 by norm_num) (by linarith)
    (fun C _ => le_refl ((2 * t) ^ C.card)) num
    (fun _ hC => (SimpleGraph.mem_connectedClustersGE.mp hC).1)
  refine sum.trans ?_
  rw [show 32 * (2 * t) = 64 * t by ring, div_le_iff₀ (by linarith), charge]
  have p := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - 64 * t by linarith)
    (show 0 ≤ 2 * (Fintype.card V : ℝ) * (64 * t) ^ b by positivity)
  linarith

end SurfaceComputation.Window
