/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.FrameWitness
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A local bound for clusters incident on a prescribed output

A cluster may affect a qubit even when no data error there occurs
on the last slice. For a cluster of size s we allow a polynomial
number of possible roots, bounded here by 32^s. Each footprint
contains at most s qubits.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

variable {Q V Ω : Type} [Fintype V] [DecidableEq Q]

/-- Positions charged to a connected set, and possible origins
in the spacetime graph for any charge to a given position. -/
structure Shadow (V Q : Type) where
  foot : Finset V → Finset Q
  roots : Q → ℕ → Finset V
  size : ∀ C, (foot C).card ≤ C.card
  bound : ∀ q s, 0 < s → (roots q s).card ≤ 32 ^ s
  hit : ∀ q C, q ∈ foot C → ∃ v ∈ roots q C.card, v ∈ C

namespace Shadow

variable (D : Shadow V Q) (G : SimpleGraph V)

open scoped Classical in
noncomputable def options (q : Q) := univ.filter fun C : Finset V =>
  q ∈ D.foot C ∧ G.IsConnectedFinset C

theorem mem_options {q : Q} {C : Finset V} :
    C ∈ D.options G q ↔ q ∈ D.foot C ∧ G.IsConnectedFinset C := by
  classical
  simp [options]

theorem cost [DecidableRel G.Adj] (degree : ∀ v, (G.neighborFinset v).card ≤ 10)
    (q : Q) : (∑ C ∈ D.options G q, (1 / 2048 : ℝ) ^ C.card) ≤ 1 := by
  classical
  refine le_trans (BadFamily.sum_cluster_le_geom (D.options G q) (d := 1)
    (q := 1 / 2048) (A := 1) (lam := 1024) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ => le_rfl) ?_ ?_) (by norm_num)
  · intro s hs
    let pieces (v : V) := univ.filter fun C : Finset V =>
      C.card = s ∧ v ∈ C ∧ G.IsConnectedFinset C
    have sub : ((D.options G q).filter fun C => C.card = s) ⊆ (D.roots q s).biUnion pieces := by
      intro C hC
      obtain ⟨mem, eq⟩ := mem_filter.mp hC
      obtain ⟨h, c⟩ := (D.mem_options G).mp mem
      obtain ⟨v, hv, hv'⟩ := D.hit q C h
      rw [eq] at hv
      exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, eq, hv', c⟩⟩
    have b (v : V) : ((pieces v).card : ℝ) ≤ 32 ^ s := by
      refine (G.card_connectedFinset_mem_le degree v s).trans ?_
      have le : Real.exp 1 * (↑(10 : ℕ) : ℝ) ≤ 32 := by
        norm_num
        linarith [Real.exp_one_lt_d9]
      exact (pow_le_pow_left₀ (by positivity) le _).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le s 1))
    refine (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum fun v _ => b v).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have ha : ((D.roots q s).card : ℝ) ≤ 32 ^ s := by exact_mod_cast D.bound q s hs
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
    rw [← mul_pow]
    norm_num
  · intro C hC
    obtain ⟨v, _, hv⟩ := D.hit q C ((D.mem_options G).mp hC).1
    exact card_pos.mpr ⟨v, hv⟩

end Shadow

noncomputable def loss (r : ℝ) := (r / 4096) ^ 2

omit [Fintype V] in
theorem half [DecidableEq V] (path : Ω → Finset V) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (C : Finset V) :
    Witnessed path (fun _ => loss r) C
      (fun ω => C.card ≤ 2 * (C ∩ path ω).card) ((r / 2048) ^ C.card) := by
  let F := C.powerset.filter fun H => C.card ≤ 2 * H.card
  refine ⟨F, fun H h => mem_powerset.mp (mem_filter.mp h).1,
    fun ω h => ⟨C ∩ path ω, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, h⟩,
      inter_subset_right⟩, ?_⟩
  have hu : r / 4096 ≤ 1 := by linarith
  calc
    BadFamily.enumerator F (fun _ => loss r) ≤ ∑ _H ∈ F, (r / 4096) ^ C.card := by
      refine sum_le_sum fun H h => ?_
      rw [prod_const, loss, ← pow_mul]
      exact pow_le_pow_of_le_one (by positivity) hu (mem_filter.mp h).2
    _ = (F.card : ℝ) * (r / 4096) ^ C.card := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ C.card * (r / 4096) ^ C.card := by
      have h : F.card ≤ 2 ^ C.card := (card_le_card (filter_subset _ C.powerset)).trans_eq
        (card_powerset C)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = (r / 2048) ^ C.card := by rw [← mul_pow]; congr 1; ring

end LatticeSurgery.Seam.Parallel.Initialization
