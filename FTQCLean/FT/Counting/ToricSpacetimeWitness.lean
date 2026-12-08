/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricSpacetimeDecoding
import FTQCLean.Codes.Quantum.ToricSpacetimeDEM

/-!
# Weighted closed witnesses in a toric spacetime residual

Toggling a closed subchain preserves the detector record. A least-cost fit therefore
owns at most half the weight of any closed subchain of the symmetric difference. A
nonzero projected winding forces at least one spatial period of horizontal data edges.
All results concern the bounded-time phenomenological experiment.
-/

open Finset Matrix
open scoped symmDiff

namespace Toric.Spacetime

variable {L T : ℕ}

/-- Reconstruct a binary history from its labelled fault locations. -/
def ofSet (S : Finset (Location L T)) : History L T :=
  ⟨fun t q => F2.indicator S (.inl (t, q)), fun t v => F2.indicator S (.inr (t, v))⟩

theorem faultVector_ofSet (S : Finset (Location L T)) :
    faultVector (ofSet S) = F2.indicator S := by
  funext i
  cases i <;> rfl

/-- The full binary support reconstructs the data and readout histories exactly. -/
theorem ofSet_support (f : History L T) : ofSet (F2.support (faultVector f)) = f := by
  unfold ofSet
  rw [F2.indicator_support]
  rfl

/-- The cost of a single labelled spatial or temporal edge. -/
def edgeCost (h v : ℕ) : Location L T → ℕ := Sum.elim (fun _ => h) (fun _ => v)

/-- Sum of spatial and temporal edge costs over a fault set. -/
def setCost (h v : ℕ) (S : Finset (Location L T)) : ℕ :=
  ∑ i ∈ S, edgeCost h v i

theorem setCost_support (h v : ℕ) (f : History L T) :
    setCost h v (F2.support (faultVector f)) = cost h v f := by
  unfold setCost F2.support
  rw [sum_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, faultVector, Sum.elim_inl, Sum.elim_inr,
    edgeCost, cost, hammingNorm, card_filter, Nat.mul_add, Finset.mul_sum, mul_ite, mul_one,
    mul_zero]
  rfl

private theorem setCost_ofSet (h v : ℕ) (S : Finset (Location L T)) :
    cost h v (ofSet S) = setCost h v S := by
  rw [← setCost_support, faultVector_ofSet, F2.support_indicator]

private theorem indicator_symmDiff (A B : Finset (Location L T)) :
    F2.indicator (A ∆ B) = F2.indicator A + F2.indicator B := by
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [Finset.mem_symmDiff, ha, hb, F2.add_self]

theorem boundary_symmDiff (hL : 2 ≤ L) (A B : Finset (Location L T)) :
    chainBoundary (ofSet (A ∆ B)) = chainBoundary (ofSet A) + chainBoundary (ofSet B) := by
  funext t v
  simp only [Pi.add_apply, ← checkMatrix_mulVec hL, faultVector_ofSet, indicator_symmDiff,
    mulVec_add, Pi.add_apply]

private theorem project_symmDiff (A B : Finset (Location L T)) :
    project (ofSet (A ∆ B)) = project (ofSet A) + project (ofSet B) := by
  funext q
  simp only [project, ofSet, indicator_symmDiff, Pi.add_apply, Finset.sum_apply, sum_add_distrib]

private theorem split_cost (h v : ℕ) (A S : Finset (Location L T)) :
    setCost h v (A \ S) + setCost h v (S ∩ A) = setCost h v A := by
  have disj : Disjoint (A \ S) (S ∩ A) := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hi).2 (mem_inter.mp hj).1
  unfold setCost
  rw [← sum_union disj]
  congr 1
  ext
  simp only [mem_union, mem_sdiff, mem_inter]
  tauto

/-- On every closed subset of the discrepancy, the chosen fit accounts for at most
half the weight and the true faults account for at least half. No tie convention enters. -/
theorem decode_half_weight (hL : 2 ≤ L) (h v : ℕ) {f c : History L T}
    (hc : decode h v (chainBoundary f) = some c) {S : Finset (Location L T)}
    (hS : S ⊆ F2.support (faultVector f) ∆ F2.support (faultVector c))
    (closed : chainBoundary (ofSet S) = 0) :
    2 * setCost h v (S ∩ F2.support (faultVector c)) ≤ setCost h v S ∧
      setCost h v S ≤ 2 * setCost h v (S ∩ F2.support (faultVector f)) := by
  let F := F2.support (faultVector f)
  let C := F2.support (faultVector c)
  have compl : S \ C = S ∩ F := by
    ext i
    have hi : i ∈ S → i ∈ F ∆ C := fun hi => hS hi
    simp only [mem_sdiff, mem_inter, mem_symmDiff] at *
    tauto
  obtain ⟨syn, minCost⟩ := decode_spec hL hc
  have fit : chainBoundary (ofSet (C ∆ S)) = chainBoundary f := by
    rw [boundary_symmDiff hL, closed, add_zero, ofSet_support, syn]
  have better := minCost _ fit
  rw [← setCost_support, setCost_ofSet] at better
  change setCost h v C ≤ setCost h v (C ∆ S) at better
  have disj : Disjoint (C \ S) (S \ C) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have toggle : setCost h v (C ∆ S) = setCost h v (C \ S) + setCost h v (S \ C) :=
    sum_union disj
  have inside := split_cost h v C S
  have whole := split_cost h v S C
  rw [inter_comm C S, compl] at whole
  rw [toggle, compl] at better
  change 2 * setCost h v (S ∩ C) ≤ setCost h v S ∧ setCost h v S ≤ 2 * setCost h v (S ∩ F)
  omega

/-- Every closed component with nontrivial projected winding has at least `L`
spatial edges, even if it contains arbitrarily many temporal edges. -/
theorem spatial_length_of_winding (hL : 2 ≤ L) (cut : Site L) {S : Finset (Location L T)}
    (closed : chainBoundary (ofSet S) = 0) (logical : winding cut (project (ofSet S)) ≠ 0) :
    L ≤ setCost 1 0 S := by
  by_contra! small
  have hd : (toricCode L hL).ZDistGE L := CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  have closed' : boundary (project (ofSet S)) = 0 := by
    rw [← sum_chainBoundary, closed]
    simp
  have weight := weight_project_le (ofSet S)
  rw [← setCost_ofSet] at small
  simp only [cost, one_mul, zero_mul, add_zero] at small
  have hz := hd _ ((mem_dual_xStabilizers_iff hL _).mpr closed') (lt_of_le_of_lt weight small)
  exact logical ((closed_bounds_iff hL cut closed).mp ((mem_zStabilizers_iff hL _).mp hz))

/-- Logical failure supplies a closed discrepancy witness obeying both the geometric
spatial-length bound and the weighted half-fault inequality. -/
theorem exists_witness_of_failure (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {f c : History L T}
    (hc : decode h v (chainBoundary f) = some c)
    (fail : project f + project c ∉ (toricCode L hL).C_Z) :
    ∃ S ⊆ F2.support (faultVector f) ∆ F2.support (faultVector c),
      chainBoundary (ofSet S) = 0 ∧ winding cut (project (ofSet S)) ≠ 0 ∧
      L ≤ setCost 1 0 S ∧ setCost h v S ≤ 2 * setCost h v (S ∩ F2.support (faultVector f)) := by
  let S := F2.support (faultVector f) ∆ F2.support (faultVector c)
  have syn := (decode_spec hL hc).1
  have closed : chainBoundary (ofSet S) = 0 := by
    dsimp only [S]
    rw [boundary_symmDiff hL, ofSet_support, ofSet_support, syn]
    exact funext fun t => F2.vec_add_self (chainBoundary f t)
  have nonzero : winding cut (project (ofSet S)) ≠ 0 := by
    dsimp only [S]
    rw [project_symmDiff, ofSet_support, ofSet_support, map_add]
    intro he
    apply fail
    apply (recovery_iff hL cut syn.symm).mpr
    exact Prod.ext (CharTwo.add_eq_zero.mp (congrArg Prod.fst he))
      (CharTwo.add_eq_zero.mp (congrArg Prod.snd he))
  exact ⟨S, fun _ hi => hi, closed, nonzero, spatial_length_of_winding hL cut closed nonzero,
    (decode_half_weight hL h v hc (fun _ hi => hi) closed).2⟩

/-- For an observed fault path, bound the mass of the half-weight event on a *fixed*
set of edges. Local stochastic rates may vary by location and need no independence. -/
theorem prob_half_weight_le {w : Finset (Location L T) → ℝ} {p : Location L T → ℝ}
    (noise : IsLocalStochastic w p) (h v : ℕ) (S : Finset (Location L T)) :
    ∑ F with setCost h v S ≤ 2 * setCost h v (S ∩ F), w F ≤
      ∑ U ∈ S.powerset.filter (fun U => setCost h v S ≤ 2 * setCost h v U), ∏ i ∈ U, p i := by
  apply noise.sum_le_sum_of_exists_subset
  intro F bad
  exact ⟨S ∩ F, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, bad⟩, inter_subset_right⟩

/-- Location-dependent product bound for the moment of a multiplicative fault score.
Expansion over subsets uses exactly the joint-containment inequalities of local stochastic noise. -/
private theorem prod_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : Finset ι → ℝ}
    {p : ι → ℝ} (noise : IsLocalStochastic w p) (S : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ F, w F * ∏ i ∈ S, (1 + if i ∈ F then u i else 0) ≤ ∏ i ∈ S, (1 + p i * u i) := by
  have term (F U : Finset ι) : (∏ i ∈ U, if i ∈ F then u i else 0) =
      if U ⊆ F then ∏ i ∈ U, u i else 0 := by
    by_cases H : U ⊆ F
    · rw [ite_eq_left H]
      exact prod_congr rfl fun i hi => ite_eq_left (H hi)
    · rw [ite_eq_right H]
      obtain ⟨i, hi, hn⟩ := not_subset.mp H
      exact prod_eq_zero hi (ite_eq_right hn)
  simp_rw [prod_one_add, Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro U _
  simp_rw [term, mul_ite, mul_zero]
  rw [← sum_filter, ← Finset.sum_mul, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (noise.sum_superset_le U) (prod_nonneg fun i _ => hu i)

/-- Exponential-moment bound on a fixed half-faulty witness with spatial cost `h`,
temporal cost `v` and arbitrary location-dependent rates. The base `b ≥ 1` is free. -/
theorem half_weight_moment_bound {w : Finset (Location L T) → ℝ} {p : Location L T → ℝ}
    (noise : IsLocalStochastic w p) (h v : ℕ) (S : Finset (Location L T)) {b : ℝ} (hb : 1 ≤ b) :
    (∑ F with setCost h v S ≤ 2 * setCost h v (S ∩ F), w F) * b ^ setCost h v S ≤
      ∏ i ∈ S, (1 + p i * (b ^ (2 * edgeCost h v i) - 1)) := by
  let u (i : Location L T) := b ^ (2 * edgeCost h v i) - 1
  have hu (i) : 0 ≤ u i := sub_nonneg.mpr (one_le_pow₀ hb)
  have score (F : Finset (Location L T)) :
      (∏ i ∈ S, (1 + if i ∈ F then u i else 0)) = b ^ (2 * setCost h v (S ∩ F)) := by
    calc
      _ = ∏ i ∈ S, if i ∈ F then b ^ (2 * edgeCost h v i) else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ F <;> simp [u, hi]
      _ = _ := by
        let : DecidablePred (fun i : Location L T => i ∈ F) := fun i => Finset.decidableMem i F
        have expand := S.prod_filter (fun i : Location L T => i ∈ F)
          (fun i : Location L T => b ^ (2 * edgeCost h v i))
        rw [filter_mem_eq_inter, prod_pow_eq_pow_sum, ← Finset.mul_sum] at expand
        exact expand.symm
  apply le_trans _ (prod_moment_le noise S u hu)
  rw [Finset.sum_mul, sum_filter]
  apply sum_le_sum
  intro F _
  rw [score]
  split
  next H => exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb H) (noise.nonneg F)
  next => exact mul_nonneg (noise.nonneg F) (pow_nonneg (by linarith) _)

/-- Normalize the moment estimate as a product of per-location factors. At odds-matched
costs each factor is twice the geometric mean of its fault and no-fault probabilities. -/
theorem half_weight_product_bound {w : Finset (Location L T) → ℝ} {p : Location L T → ℝ}
    (noise : IsLocalStochastic w p) (h v : ℕ) (S : Finset (Location L T)) {b : ℝ} (hb : 1 ≤ b) :
    ∑ F with setCost h v S ≤ 2 * setCost h v (S ∩ F), w F ≤
      ∏ i ∈ S, ((1 - p i) / b ^ edgeCost h v i + p i * b ^ edgeCost h v i) := by
  have hb0 : 0 < b := by linarith
  have bound := half_weight_moment_bound noise h v S hb
  apply le_trans ((le_div_iff₀ (pow_pos hb0 _)).mpr bound)
  apply le_of_eq
  rw [setCost, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [two_mul, pow_add]
  field_simp
  ring

/-- The normalized exponential-moment factor for a binary location of cost `c`,
local-stochastic rate `p`, and moment base `b ≥ 1`. -/
noncomputable def momentFactor (b : ℝ) (c : ℕ) (p : ℝ) : ℝ := (1 - p) / b ^ c + p * b ^ c

/-- At matched odds the per-edge factor is twice the geometric mean of the two probabilities. -/
theorem momentFactor_of_odds {p b : ℝ} {c : ℕ} (hp : 0 ≤ p) (hb : 1 ≤ b)
    (odds : p * b ^ (2 * c) = 1 - p) : momentFactor b c p = 2 * Real.sqrt (p * (1 - p)) := by
  have hpow := pow_pos (show 0 < b by linarith) c
  rw [two_mul, pow_add] at odds
  have root : p * (1 - p) = (p * b ^ c) ^ 2 := by rw [← odds]; ring
  rw [momentFactor, root, Real.sqrt_sq (mul_nonneg hp hpow.le), ← odds]
  field_simp
  ring

/-- For odds matched to the integer costs, the fixed-witness factor is
`2 √(p (1-p))` per location, valid also for correlated local-stochastic faults. -/
theorem half_weight_odds_bound {w : Finset (Location L T) → ℝ} {p : Location L T → ℝ}
    (noise : IsLocalStochastic w p) (h v : ℕ) (S : Finset (Location L T)) {b : ℝ} (hb : 1 ≤ b)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (odds : ∀ i ∈ S, p i * b ^ (2 * edgeCost h v i) = 1 - p i) :
    ∑ F with setCost h v S ≤ 2 * setCost h v (S ∩ F), w F ≤
      ∏ i ∈ S, 2 * Real.sqrt (p i * (1 - p i)) := by
  apply le_trans (half_weight_product_bound noise h v S hb)
  apply le_of_eq (prod_congr rfl ?_)
  intro i hi
  exact momentFactor_of_odds (hp i hi) hb (odds i hi)

/-- An executable logical-failure flag for the fitted history at the given cut. -/
def logicalFailure (cut : Site L) (h v : ℕ) (F : Finset (Location L T)) : Bool :=
  let f := ofSet F
  (decode h v (chainBoundary f)).any fun c => winding cut (project f) != winding cut (project c)

open scoped Classical in
/-- A finite local-stochastic upper bound on the decoder failure event. Enumerate heavy
subsets of closed logical witnesses with at least `L` spatial edges; the union counts a shared
fault subset once. No assumption on independence, or count of simple cycles, is required. -/
theorem prob_logicalFailure_le {w : Finset (Location L T) → ℝ} {p : Location L T → ℝ}
    (noise : IsLocalStochastic w p) (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) :
    let cycles := univ.filter (fun S : Finset (Location L T) => chainBoundary (ofSet S) = 0 ∧
      winding cut (project (ofSet S)) ≠ 0 ∧ L ≤ setCost 1 0 S)
    let witnesses : Finset (Finset (Location L T)) := cycles.biUnion fun S =>
      S.powerset.filter (fun U => setCost h v S ≤ 2 * setCost h v U)
    ∑ F with logicalFailure cut h v F, w F ≤ ∑ U ∈ witnesses, ∏ i ∈ U, p i := by
  apply noise.sum_le_sum_of_exists_subset
  intro F bad
  cases hc : decode h v (chainBoundary (ofSet F)) with
  | none => simp [logicalFailure, hc] at bad
  | some c =>
    have mismatch : winding cut (project (ofSet F)) ≠ winding cut (project c) := by
      simpa [logicalFailure, hc] using bad
    have fail := mt (recovery_iff hL cut (decode_spec hL hc).1.symm).mp mismatch
    obtain ⟨S, _, closed, logical, long, heavy⟩ := exists_witness_of_failure hL cut h v hc fail
    simp only [faultVector_ofSet, F2.support_indicator] at heavy
    exact ⟨S ∩ F, mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, closed, logical, long⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, heavy⟩⟩, inter_subset_right⟩

end Toric.Spacetime
