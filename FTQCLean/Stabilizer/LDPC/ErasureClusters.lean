/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.BoundedChecks
import FTQCLean.Stabilizer.Expander.SmallSetFlip.LocalStochasticSet
import FTQCLean.FT.Limits.CodeBounds.SeparatorBound
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Exact-size erasure witnesses for sparse quantum codes

If an erased region is not correctable then it contains a connected
erased set of size **exactly** the distance lower bound d. Counting
these sets gives a finite Peierls bound with no geometric tail and no
count of possible Pauli labels. Only local stochasticity of the erased
set enters the bound.

The graph is the qubit connectivity graph of Baspin and Krishna
(arXiv:2106.00765). See also the cluster analysis of Fawzi, Grospellier
and Leverrier (arXiv:1808.03821).
-/

open Finset SimpleGraph SmallSetFlip

namespace StabCode

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {g : α → Pauli ι} {w l d : ℕ}

/-- Qubits are adjacent when they share a check. -/
def checkGraph (g : α → Pauli ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ a, i ∈ (g a).support ∧ j ∈ (g a).support
  symm := ⟨fun _ _ ⟨h, a, hi, hj⟩ => ⟨h.symm, a, hj, hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem checkGraph_degree [Fintype α] [DecidableRel (checkGraph g).Adj]
    (hr : ∀ a, (g a).weight ≤ w) (hc : ∀ i, checkDegree g i ≤ l) (i : ι) :
    ((checkGraph g).neighborFinset i).card ≤ l * (w - 1) := by
  let A := univ.filter fun a => i ∈ (g a).support
  have h : (checkGraph g).neighborFinset i ⊆ A.biUnion fun a => (g a).support.erase i := by
    intro j hj
    obtain ⟨hne, a, ha, hb⟩ := (mem_neighborFinset _ _ _).mp hj
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩,
      mem_erase.mpr ⟨hne.symm, hb⟩⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _a ∈ A, (w - 1) := by
      refine sum_le_sum fun a ha => ?_
      rw [card_erase_of_mem (mem_filter.mp ha).2, ← GenPauli.weight_eq_card_support]
      exact Nat.sub_le_sub_right (hr a) _
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hc i)

omit [Fintype ι] [DecidableEq ι] in
private theorem single_connected (G : SimpleGraph ι) (i : ι) : G.IsConnectedFinset {i} := by
  exact (isConnectedFinset_iff_isClusterCover_singleton (mem_singleton_self i)).mpr
    (isClusterCover_self _ _)

omit [DecidableEq ι] in
/-- Grow a maximum connected erased set with a size cap. Unless it
reaches the cap it is unlinked from the remaining erasures. -/
theorem IsGeneratedBy.correctsErasure_of_no_cluster (hg : S.IsGeneratedBy g)
    (hS : S.DistGE d) (hd : 1 ≤ d) (E : Finset ι)
    (h : ∀ C ⊆ E, C.card = d → ¬ (checkGraph g).IsConnectedFinset C) :
    S.CorrectsErasure E := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact LocalCode.correctsErasure_empty
    let G := checkGraph g
    let A := E.powerset.filter fun C => C.card ≤ d ∧ G.IsConnectedFinset C
    have ha : A.Nonempty :=
      ⟨{i}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
        by simpa using hd, single_connected G i⟩⟩
    obtain ⟨U, hu, hmax⟩ := A.exists_max_image card ha
    have hpos : 1 ≤ U.card := by
      simpa using hmax {i} (mem_filter.mpr
        ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi), by simpa using hd,
          single_connected G i⟩)
    obtain ⟨hU, hle, hconn⟩ := mem_filter.mp hu
    have hsub := mem_powerset.mp hU
    have hlt : U.card < d := lt_of_le_of_ne hle fun he => h U hsub he hconn
    have hsep : Unlinked (Set.range g) U (E \ U) := by
      intro x hx y hy
      obtain ⟨hyE, hyU⟩ := mem_sdiff.mp hy
      have hne : x ≠ y := by rintro rfl; contradiction
      refine ⟨hne, ?_⟩
      rintro _ ⟨a, rfl⟩ hxy
      have hxy' : G.Adj x y := ⟨hne, a, hxy⟩
      have hnew : G.IsConnectedFinset (insert y U) := by
        have h' := connected_induce_union hconn.preconnected
          (single_connected G y).preconnected (show x ∈ (U : Set ι) from hx)
          (show y ∈ (({y} : Finset ι) : Set ι) from mem_singleton_self _) hxy'
        rw [IsConnectedFinset, ← Finset.union_singleton, Finset.coe_union]
        exact h'
      have hc := card_insert_of_notMem hyU
      have := hmax (insert y U) (mem_filter.mpr
        ⟨mem_powerset.mpr (insert_subset hyE hsub), by omega, hnew⟩)
      omega
    have hrest : E \ U ⊂ E := by
      refine ⟨sdiff_subset, ?_⟩
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      exact fun he => (mem_sdiff.mp (he (hsub hx))).2 hx
    have hc := ih _ hrest (fun C hC => h C (hC.trans sdiff_subset))
    rw [← union_sdiff_of_subset hsub]
    exact LocalCode.correctsErasure_union_of_separated (genDist_self _)
      (isLocal_genDist hg) le_rfl (correctsErasure_of_card_lt hS hlt) hc hsep.isSeparated

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {E : Ω → Finset ι} {p : ℝ}

open Classical in
/-- **Finite erasure bound** for arbitrary locally stochastic losses. -/
theorem HasBoundedChecks.erasure_bound (h : S.HasBoundedChecks w l)
    (hS : S.DistGE d) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (hw : ∀ a, 0 ≤ μ a) (he : IsLocalStochasticSet μ E p) :
    d * (∑ a with ¬ S.CorrectsErasure (E a), μ a) ≤
      Fintype.card ι * (Real.exp 1 * (l * ((w - 1 : ℕ) : ℝ))) ^ (d - 1) * p ^ d := by
  obtain ⟨α, _, g, hg, hr, hc⟩ := h
  let G := checkGraph g
  let A := univ.filter fun C : Finset ι => C.card = d ∧ G.IsConnectedFinset C
  let B := fun C : Finset ι => univ.filter fun a => C ⊆ E a
  have hsub : (univ.filter fun a => ¬ S.CorrectsErasure (E a)) ⊆ A.biUnion B := by
    intro a ha
    by_contra hn
    refine (mem_filter.mp ha).2 (hg.correctsErasure_of_no_cluster hS hd _ ?_)
    intro C hC heq hcon
    exact hn (mem_biUnion.mpr ⟨C, mem_filter.mpr ⟨mem_univ _, heq, hcon⟩,
      mem_filter.mpr ⟨mem_univ _, hC⟩⟩)
  have hle : (∑ a with ¬ S.CorrectsErasure (E a), μ a) ≤ (A.card : ℝ) * p ^ d := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hw a)).trans
      ((sum_biUnion_le_sum_of_nonneg A B μ hw).trans ?_)
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun C hC => (he C).trans ?_
    rw [(mem_filter.mp hC).2.1]
  refine (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc]
  have hcount := G.mul_card_connectedFinset_le (checkGraph_degree hr hc) d
  rw [Nat.cast_mul] at hcount
  exact mul_le_mul_of_nonneg_right hcount (pow_nonneg hp _)

open Classical in
/-- A convenient form for a family with growing distance. No normalization
of the underlying nonnegative weights is needed. -/
theorem HasBoundedChecks.erasure_le_pow (h : S.HasBoundedChecks w l)
    (hS : S.DistGE d) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (hw : ∀ a, 0 ≤ μ a) (he : IsLocalStochasticSet μ E p)
    {q : ℝ} (hpq : p ≤ q) (hq : Real.exp 1 * (l * ((w - 1 : ℕ) : ℝ)) * p ≤ q) :
    (∑ a with ¬ S.CorrectsErasure (E a), μ a) ≤ Fintype.card ι * q ^ d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  refine (le_mul_of_one_le_left (sum_nonneg fun a _ => hw a)
    (by exact_mod_cast hd : (1 : ℝ) ≤ ↑(t + 1 : ℕ))).trans
    ((h.erasure_bound hS hd hp hw he).trans ?_)
  rw [Nat.succ_sub_one, pow_succ p, pow_succ q, mul_assoc, ← mul_assoc (_ ^ t), ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hq t) hpq hp
      (pow_nonneg (hp.trans hpq) _)) (by positivity)

end StabCode
