/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.DetectorCycles
import FTQCLean.FT.Counting.ToricCircuit.Threshold
import FTQCLean.FT.Counting.Peierls

/-!
# Local-stochastic memory bound for a single-sector matching decoder

A physical slot has at most three possible detector vertices. Each detector
touches at most sixty labelled edges. The resulting degree bound counts
connected *sets of distinct physical slots*, so a CNOT with two Pauli outputs
is charged once. The noise law is on the original hardware support.
-/

namespace Toric.Extraction.DetectorGraph

open DetectorCover Finset Filter

variable {L T : ℕ}

/-- Slots overlap in this sector when their possible endpoint sets intersect. -/
def sectorOverlap (s : Sector) (hL : 2 ≤ L) (T : ℕ) : SimpleGraph (ChargedLocation L T) where
  Adj i j := i ≠ j ∧ ∃ v, v ∈ activeVertices hL (sectorLocation s i) ∧
    v ∈ activeVertices hL (sectorLocation s j)
  symm := ⟨fun _ _ ⟨ne,v,hi,hj⟩ => ⟨ne.symm,v,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (s : Sector) (hL : 2 ≤ L) : DecidableRel (sectorOverlap s hL T).Adj :=
  Classical.decRel _

theorem touching_le (s : Sector) (hL : 2 ≤ L) (v : Detector L T) :
    Nat.card {i : ChargedLocation L T // v ∈ activeVertices hL (sectorLocation s i)} ≤ 60 := by
  classical
  let I := {i : ChargedLocation L T // v ∈ activeVertices hL (sectorLocation s i)}
  have chooseEdge (i : I) : ∃ e : Incident hL v, e.val.1 = sectorLocation s i.val := by
    obtain ⟨u,ne,f,hf⟩ := (show ∃ u, AtEdge hL (sectorLocation s i.val) v u by
      simpa [activeVertices] using i.property)
    have nz : incidence v u v ≠ 0 := by simp [incidence,ne]
    exact ⟨⟨⟨_,incidence v u,fun e => nz (congrFun e v),f,hf⟩,nz⟩,rfl⟩
  choose edge he using chooseEdge
  apply le_trans (Nat.card_le_card_of_injective edge ?_) (degree_le hL v)
  intro i j same
  exact Subtype.ext ((sectorLocation s).injective ((he i).symm.trans
    ((congrArg (fun e : Incident hL v => e.val.1) same).trans (he j))))

theorem sectorOverlap_degree_le (s : Sector) (hL : 2 ≤ L) (i : ChargedLocation L T) :
    ((sectorOverlap s hL T).neighborFinset i).card ≤ 180 := by
  classical
  let slots (v : Detector L T) := univ.filter fun j : ChargedLocation L T =>
    v ∈ activeVertices hL (sectorLocation s j)
  have bound (v) : (slots v).card ≤ 60 := by
    simpa only [slots,← Fintype.card_subtype,← Nat.card_eq_fintype_card] using touching_le s hL v
  have sub : (sectorOverlap s hL T).neighborFinset i ⊆
      (activeVertices hL (sectorLocation s i)).biUnion slots := by
    intro j hj
    obtain ⟨_,v,hi,hj⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
    exact mem_biUnion.mpr ⟨v,hi,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ 60 (fun v _ => bound v)).trans
    (Nat.mul_le_mul_right 60 (card_active_le hL _)))

theorem active_of_discrepancy (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (i : ChargedLocation L T) (v : Detector L T) (hne : discrepancy s hL A B i v ≠ 0) :
    v ∈ activeVertices hL (sectorLocation s i) := by
  classical
  obtain ⟨g,hg⟩ := discrepancy_label s hL A B i
  cases g with
  | none => exact False.elim (hne (congrFun hg.symm v))
  | some f =>
    obtain ⟨a,b,ne,eq⟩ := (signature_endpoints hL _ f.val).resolve_left
      (fun hz => hne (congrFun (hg.symm.trans hz) v))
    have edge : AtEdge hL (sectorLocation s i) a b := ⟨ne,f,eq⟩
    have hn : incidence a b v ≠ 0 := fun hz => hne ((congrFun (hg.symm.trans eq) v).trans hz)
    by_cases va : v = a
    · exact va ▸ (atEdge_iff ..).mp edge |>.1
    · have vb : v = b := by
        by_contra no
        exact hn (by simp [incidence,va,no])
      exact vb ▸ (atEdge_iff ..).mp edge |>.2.1

/-- A minimal closed discrepancy cannot split across components of the
potential-slot graph. Boundary cancellation holds inside each component. -/
theorem circuit_connected (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    {C : Finset (ChargedLocation L T)} (hc : IsDetectorCircuit (discrepancy s hL A B) C) :
    (sectorOverlap s hL T).IsConnectedFinset C := by
  classical
  let col := discrepancy s hL A B
  have ht : ∑ _ ∈ C, (1 : ℕ) ≠ 0 := by simpa using hc.1.ne_empty
  obtain ⟨K,sub,conn,isolated,_⟩ := (sectorOverlap s hL T).exists_isolated_connected_sum_ne_zero
    C (fun _ => (1 : ℕ)) ht
  by_contra no
  have proper : K ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => no (eq ▸ conn)⟩
  apply hc.2.2 K proper conn.nonempty
  funext v
  rw [Finset.sum_apply]
  by_cases hit : ∃ i ∈ K, col i v ≠ 0
  · obtain ⟨i,hi,hn⟩ := hit
    have rest : ∑ j ∈ C \ K, col j v = 0 := by
      apply sum_eq_zero
      intro j hj
      by_contra nz
      have ne : i ≠ j := fun eq => (mem_sdiff.mp hj).2 (eq ▸ hi)
      exact isolated i hi j hj ⟨ne,v,active_of_discrepancy s hL A B i v hn,
        active_of_discrepancy s hL A B j v nz⟩
    have eq := congrFun hc.2.1 v
    rw [Finset.sum_apply] at eq
    have split := sum_sdiff (f := fun i => col i v) sub
    rw [rest,zero_add] at split
    exact split.trans eq
  · exact sum_eq_zero fun i hi => Classical.byContradiction fun hn => hit ⟨i,hi,hn⟩

/-- The unit-weight shortest-path theorem supplies the estimator used in the
counting bound for either CSS sector. Its cost is the number of occupied slots. -/
theorem exists_sector_matching (s : Sector) (hL : 2 ≤ L) (A : FaultAssignment L T) :
    ∃ (B : FaultAssignment L T) (ps : List (RoutedPair hL (fun _ => 1))),
      sectorRecord s hL B = sectorRecord s hL A ∧ Perfect ps (sectorRecord s hL A) ∧
      (occupied B univ : ℝ) = EndpointPairing.cost RoutedPair.charge ps ∧
      ∀ F, sectorRecord s hL F = sectorRecord s hL B → occupied B univ ≤ occupied F univ := by
  have unit (F : FaultAssignment L T) : historyCost (fun _ => 1) F = (occupied F univ : ℝ) := by
    rw [historyCost_unit,cost_assignedRounds]
  cases s with
  | z =>
    have recordEq (F : FaultAssignment L T) : sectorRecord .z hL F = historyWord hL F :=
      funext fun v => (sectorRecord_eq_records .z hL F v).trans (historyWord_eq_records hL F v).symm
    obtain ⟨B,ps,_,fit,perf,cost,least,_,_⟩ := shortest_matching_optimum hL (fun _ => 1)
      (fun _ => zero_lt_one) _ ⟨A,rfl⟩
    refine ⟨B,ps,(recordEq B).trans (fit.trans (recordEq A).symm),recordEq A ▸ perf,
      (unit B).symm.trans cost,?_⟩
    intro F eq
    have le := least F ((recordEq F).symm.trans (eq.trans ((recordEq B).trans fit)))
    simpa only [unit,Nat.cast_le] using le
  | x =>
    have recordEq (F : FaultAssignment L T) : sectorRecord .x hL F = CircuitDual.faceWord hL F :=
      funext fun v => sectorRecord_eq_records .x hL F v
    obtain ⟨B,ps,_,fit,perf,cost,least,_,_⟩ := CircuitDual.shortest_face_matching hL (fun _ => 1)
      (fun _ => zero_lt_one) _ ⟨A,rfl⟩
    refine ⟨B,ps,(recordEq B).trans (fit.trans (recordEq A).symm),recordEq A ▸ perf,
      (unit B).symm.trans cost,?_⟩
    intro F eq
    have le := least F ((recordEq F).symm.trans (eq.trans ((recordEq B).trans fit)))
    simpa only [unit,Nat.cast_le] using le

/-- Sum of the masses of one-sector logical failures for a supplied fit. -/
noncomputable def sectorFailureMass (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) : ℝ := by
  classical
  let label (F : FaultAssignment L T) :=
    s.logicalLabel (origin hL) (s.component (evolved (assignedRounds F) 1))
  exact ∑ ω with label (A ω) ≠ label (B ω), w ω

/-- Local-stochastic physical Pauli noise, any tie choice among the unit-cost
matching minimizers, and a perfect terminal syndrome. -/
theorem sectorFailureMass_le (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω))
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupied (B ω) univ ≤ occupied F univ) {p : ℝ}
    (noise : IsLocalStochastic (supportLaw A w) (fun _ => p))
    (hr : 2 * Real.exp 1 * 180 * Real.sqrt p < 1) :
    sectorFailureMass s hL A B w ≤
      (Fintype.card (ChargedLocation L T) : ℝ) / (Real.exp 1 * 180) *
      (2 * Real.exp 1 * 180 * Real.sqrt p) ^ L / (1 - 2 * Real.exp 1 * 180 * Real.sqrt p) := by
  classical
  let G := sectorOverlap s hL T
  let event (S : Finset (ChargedLocation L T)) :=
    ∃ C : Finset (ChargedLocation L T), L ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ 2 * (C ∩ S).card
  let label (F : FaultAssignment L T) :=
    s.logicalLabel (origin hL) (s.component (evolved (assignedRounds F) 1))
  have sub (ω : Ω) (bad : label (A ω) ≠ label (B ω)) : event (occupiedSites (A ω)) := by
    obtain ⟨C,circ,_,_,large,half⟩ := exists_minimal_circuit s hL _ _ (fit ω) (minimum ω) bad
    exact ⟨C,large,circuit_connected s hL _ _ circ,by simpa only [occupied_inter] using half⟩
  calc
    sectorFailureMass s hL A B w ≤ ∑ ω with event (occupiedSites (A ω)), w ω := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hw ω)
      intro ω h
      exact mem_filter.mpr ⟨mem_univ _,sub ω (mem_filter.mp h).2⟩
    _ = ∑ S with event S, supportLaw A w S := by
      unfold supportLaw
      rw [Finset.sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ _ := G.prob_exists_halfFaulty_connected_le (Δ := 180) (sectorOverlap_degree_le s hL)
      (by decide) (by omega) noise hr

/-- For polynomially many rounds and a fixed rate below the explicit
connected-set threshold, a sector-wise minimum-location fit succeeds
asymptotically, uniformly over its tie choices and correlated Pauli labels. -/
theorem sectorFailureMass_tendsto_zero (s : Sector) {T : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, Fintype (Ω n)] (A B : ∀ n, Ω n → FaultAssignment (n + 2) (T n))
    (w : ∀ n, Ω n → ℝ) (hw : ∀ n ω, 0 ≤ w n ω)
    (fit : ∀ n ω, sectorRecord s (by omega) (A n ω) = sectorRecord s (by omega) (B n ω))
    (minimum : ∀ n ω F, sectorRecord s (by omega) F = sectorRecord s (by omega) (B n ω) →
      occupied (B n ω) univ ≤ occupied F univ) {p : ℝ} (hp : 0 ≤ p)
    (noise : ∀ n, IsLocalStochastic (supportLaw (A n) (w n)) (fun _ => p))
    (small : p < ((2 * Real.exp 1 * 180) ^ 2)⁻¹) {c : ℝ} {d : ℕ}
    (time : ∀ n, (T n : ℝ) ≤ c * ((n + 2 : ℕ) : ℝ) ^ d) :
    Tendsto (fun n => sectorFailureMass s (by omega) (A n) (B n) (w n)) atTop (nhds 0) := by
  classical
  have hr := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (Δ := 180) (by decide) hp small
  apply squeeze_zero (fun n => Finset.sum_nonneg fun ω _ => hw n ω)
    (fun n => sectorFailureMass_le s (by omega) (A n) (B n) (w n) (hw n) (fit n)
      (minimum n) (noise n) hr)
  exact charged_geometric_tendsto_zero (Δ := 180) (by decide) (by positivity) hr time

end Toric.Extraction.DetectorGraph
