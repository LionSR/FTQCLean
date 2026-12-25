/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuitThreshold

/-!
# A memory threshold for the toric extraction circuit with leakage

Aliferis and Terhal (`quant-ph/0511065`) prove a threshold with leakage for concatenated codes
only. Fowler (`1308.6642`, Sec. I) notes that the threshold proofs for topological codes assume
that leakage does not occur. This file proves a memory threshold for the library's toric
syndrome-extraction circuit (`ToricCircuitThreshold.lean`) when leakage events occur, under the
following model.

* A *fault mechanism* `x` has a *footprint* `fp x`: a set of hardware locations. A mechanism of
  the history `M` may put an arbitrary Pauli or readout label on every location of its footprint.
  The labels may be chosen adversarially: they may depend on the whole random history. A history
  `A` is *explained* by `M` when every occupied location of `A` lies in the footprint of a
  mechanism of `M`.
* The random set of mechanisms is local stochastic: `M ⊇ S` has probability at most `q ^ |S|`.
* The decoder knows the footprints and chooses, for the observed record, an explained history with
  the fewest mechanisms (`Mechanism.estimate`).

For leakage (`Leakage.footprint`) the mechanisms are the single locations (ordinary faults) and the
pairs `(w, t)` of a wire and a round: wire `w` leaks in round `t` and acts adversarially on every
location that touches it in rounds `t, …, t + ℓ - 1`. Here `ℓ` is the leakage lifetime: the
number of rounds until a leakage-reduction unit returns the qubit to the computational space
(`ℓ = 1` for an ancilla reset in every round, `ℓ = 2` for SWAP-based leakage reduction of the data).

The argument counts *mechanisms* instead of locations in the connected-witness (Peierls)
argument: a failed decoding contains a set `K` of mechanisms that is connected in the overlap graph
of footprints, has at least `L / m` elements and has at least half of its elements in the actual
history (`exists_mechanism_witness`). The threshold condition is polynomial in `ℓ`, not
exponential.

The labels are Pauli labels. The theorem covers a leaked qubit that acts on its neighbours as an
arbitrary, adversarially chosen mixture of Pauli faults (for example after Pauli twirling). It does
not cover coherent non-Pauli action.

## Main statements

* `Mechanism.exists_mechanism_witness`: the witness of a failed minimum-mechanism decoding.
* `Mechanism.graph_degree_le`: the overlap graph of footprints of size at most `m`, each location
  in at most `k` footprints, has degree at most `m * (Δ + 1) * k`.
* `Mechanism.failureMass_le`: the finite-size failure bound.
* `Leakage.failureMass_le`, `Leakage.failureMass_tendsto_zero`: the threshold with leakage of
  lifetime `ℓ`, for rates `p` of ordinary faults and `pL` of leakage events with
  `max p pL < (2 e Δℓ) ^ (-2)`, `Δℓ = 7 ℓ * 115201 * (2 ℓ + 1)`.
* `Mechanism.supportLaw_isLocalStochastic`, `Leakage.unaware_failureMass_le`: the occupied
  locations are local stochastic with rate `k * q ^ (1 / m)`, so the library's
  minimum-location decoder, which ignores leakage, also has a threshold, with an admissible rate
  exponentially small in `ℓ`.
* `Mechanism.le_mul_card_of_logical`, `Leakage.le_mul_card_of_logical`: an undetected logical
  history needs at least `L / (7 ℓ)` mechanisms.

The write-up is `docs/new-results/leakage-surface.tex`. The copies of the private winding lemmas
of `ToricCircuitWitness.lean` could move there as public lemmas.
-/

open Finset Filter

namespace Toric.Extraction

variable {L T : ℕ}

/-! ### Logical windings of labelled histories

These are copies of private lemmas of `ToricCircuitWitness.lean`. -/

private def leakWindingMap (s : Sector) (u : Site L) : (Edge L → F2) →+ F2 × F2 :=
  match s with
  | .z => (winding u).toAddMonoidHom
  | .x => { toFun := dualWinding u
            map_zero' := (winding u.swap).map_zero
            map_add' := fun _ _ => (winding u.swap).map_add _ _ }

private def leakWindingTerm (s : Sector) (u : Site L) (A : FaultAssignment L T)
    (i : ChargedLocation L T) :=
  leakWindingMap s u (fromLabel (A i) fun f => s.component f.insert.output)

private theorem leak_winding_evolved (s : Sector) (u : Site L) (A : FaultAssignment L T) :
    leakWindingMap s u (s.component (evolved (assignedRounds A) 1)) =
      ∑ i, leakWindingTerm s u A i := by
  rw [assigned_evolved, map_sum]
  rfl

private theorem leak_cancel_winding (v : F2 × F2) : v + v = 0 :=
  Prod.ext (F2.add_self v.1) (F2.add_self v.2)

private theorem leak_difference_winding (s : Sector) (u : Site L) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) :
    leakWindingMap s u (s.component (evolved (assignedRounds (componentDifference C A B)) 1)) =
      ∑ i ∈ C, (leakWindingTerm s u A i + leakWindingTerm s u B i) := by
  rw [leak_winding_evolved, ← Finset.sum_filter_add_sum_filter_not _ (fun i => i ∈ C)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have zeroOutside : ∀ i ∈ (univ.filter fun i : ChargedLocation L T => i ∉ C),
      leakWindingTerm s u (componentDifference C A B) i = 0 := by
    intro i hi
    simp [leakWindingTerm, componentDifference, (Finset.mem_filter.mp hi).2, fromLabel]
  rw [Finset.sum_eq_zero zeroOutside, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [leakWindingTerm, componentDifference, ite_eq_left hi, labelProduct_add _ _
    (fun h : Insertions L => s.component h.output) (output_combine s), map_add]

private theorem leak_exists_sector (hL : 2 ≤ L) (A B : FaultAssignment L T) (u : Site L)
    (same : records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1)
    (bad : CircuitLogicalFailure hL A B) :
    ∃ s, leakWindingMap s u (s.component (evolved (assignedRounds A) 1)) ≠
      leakWindingMap s u (s.component (evolved (assignedRounds B) 1)) := by
  by_contra! hn
  apply bad
  apply (pauliCorrection_iff hL u u _ _).mpr
  have last := congrArg List.getLast? same
  rw [last_record, last_record, Option.some.injEq] at last
  exact ⟨last, hn .z, hn .x⟩

namespace Mechanism

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A set `M` of mechanisms *explains* the labelled history `A` when every occupied location of
`A` lies in the footprint of a mechanism of `M`. The labels themselves are arbitrary. -/
def Explains (fp : X → Finset (ChargedLocation L T)) (A : FaultAssignment L T)
    (M : Finset X) : Prop :=
  occupiedSites A ⊆ M.biUnion fp

/-- The overlap graph of footprints: two distinct mechanisms are adjacent when their footprints
share a location or contain two locations adjacent in `G`. -/
def graph (G : SimpleGraph (ChargedLocation L T)) (fp : X → Finset (ChargedLocation L T)) :
    SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ i ∈ fp x, ∃ j ∈ fp y, i = j ∨ G.Adj i j
  symm := ⟨by
    rintro x y ⟨hne, i, hi, j, hj, h⟩
    exact ⟨hne.symm, j, hj, i, hi, h.elim (fun e => Or.inl e.symm) (fun a => Or.inr a.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance (G : SimpleGraph (ChargedLocation L T))
    (fp : X → Finset (ChargedLocation L T)) : DecidableRel (graph G fp).Adj :=
  Classical.decRel _

private theorem mem_occupiedSites {A : FaultAssignment L T} {i : ChargedLocation L T} :
    i ∈ occupiedSites A ↔ (A i).isSome := by
  simp [occupiedSites]

omit [Fintype X] in
/-- **Witness of a failed minimum-mechanism decoding.** Let the actual history `A` be explained by
the mechanisms `MA`, and let the estimate `B`, explained by `MB`, have the same complete record and
the fewest mechanisms among all explained histories with this record. If `A` and `B` differ by a
logical operator, there is a set `K ⊆ MA ∪ MB` of mechanisms, connected in the overlap graph of
footprints, whose footprints cover at least `L` locations, and with at least half of its elements
in `MA`. -/
theorem exists_mechanism_witness (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (A B : FaultAssignment L T) (MA MB : Finset X)
    (hA : Explains fp A MA) (hB : Explains fp B MB)
    (same : records hL (assignedRounds A) 1 = records hL (assignedRounds B) 1)
    (minimum : ∀ (F : FaultAssignment L T) (M : Finset X), Explains fp F M →
      records hL (assignedRounds F) 1 = records hL (assignedRounds B) 1 → MB.card ≤ M.card)
    (bad : CircuitLogicalFailure hL A B) :
    ∃ K : Finset X, K ⊆ MA ∪ MB ∧ (graph (detectorOverlap hL T) fp).IsConnectedFinset K ∧
      L ≤ (K.biUnion fp).card ∧ K.card ≤ 2 * (K ∩ MA).card := by
  classical
  let H := graph (detectorOverlap hL T) fp
  let u : Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  obtain ⟨s, hs⟩ := leak_exists_sector hL A B u same bad
  let D := univ.filter fun i => A i ≠ B i
  let mark i := leakWindingTerm s u A i + leakWindingTerm s u B i
  have hz (i : ChargedLocation L T) (hi : A i = B i) : mark i = 0 := by
    simp only [mark, leakWindingTerm, hi]
    exact leak_cancel_winding _
  have total : ∑ i ∈ D, mark i ≠ 0 := by
    intro zero
    have all : ∑ i, mark i = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => A i ≠ B i), zero]
      simp only [zero_add]
      exact Finset.sum_eq_zero fun i hi => hz i (not_not.mp (mem_filter.mp hi).2)
    change ∑ i, (leakWindingTerm s u A i + leakWindingTerm s u B i) = 0 at all
    rw [Finset.sum_add_distrib] at all
    apply hs
    rw [leak_winding_evolved, leak_winding_evolved]
    calc
      _ = (∑ i, leakWindingTerm s u A i) + ((∑ i, leakWindingTerm s u B i) +
          (∑ i, leakWindingTerm s u B i)) := by rw [leak_cancel_winding, add_zero]
      _ = _ := by rw [← add_assoc, all, zero_add]
  have covered : ∀ i ∈ D, ∃ x ∈ MA ∪ MB, i ∈ fp x := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    by_cases ha : (A i).isSome
    · obtain ⟨x, hx, hix⟩ := mem_biUnion.mp (hA (mem_occupiedSites.mpr ha))
      exact ⟨x, mem_union_left _ hx, hix⟩
    · have hb : (B i).isSome := by
        cases h1 : A i <;> cases h2 : B i <;> simp_all
      obtain ⟨x, hx, hix⟩ := mem_biUnion.mp (hB (mem_occupiedSites.mpr hb))
      exact ⟨x, mem_union_right _ hx, hix⟩
  obtain ⟨i₀, hi₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero total
  obtain ⟨x₀, -, -⟩ := covered i₀ hi₀
  let own (i : ChargedLocation L T) : X :=
    if h : ∃ x ∈ MA ∪ MB, i ∈ fp x then h.choose else x₀
  have own_spec : ∀ i ∈ D, own i ∈ MA ∪ MB ∧ i ∈ fp (own i) := by
    intro i hi
    have h := covered i hi
    simp only [own, dite_eq_left h]
    exact h.choose_spec
  let markX (x : X) := ∑ i ∈ D with own i = x, mark i
  have totalX : ∑ x ∈ MA ∪ MB, markX x ≠ 0 := by
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi => (own_spec i hi).1)]
    exact total
  obtain ⟨K, hKsub, hKconn, hKiso, hKmark⟩ :=
    H.exists_isolated_connected_sum_ne_zero (MA ∪ MB) markX totalX
  let C := K.biUnion fp
  have sep : ∀ y ∈ MA ∪ MB, ∀ i ∈ fp y, i ∈ C → y ∈ K := by
    intro y hy i hiy hiC
    obtain ⟨x, hx, hix⟩ := mem_biUnion.mp hiC
    by_contra hyK
    exact hKiso x hx y (mem_sdiff.mpr ⟨hy, hyK⟩)
      ⟨fun e => hyK (e ▸ hx), i, hix, i, hiy, Or.inl rfl⟩
  have cut : DetectorCut hL A B C := by
    intro i hi j hj _ hdj hadj
    obtain ⟨x, hx, hix⟩ := mem_biUnion.mp hi
    have hjD : j ∈ D := mem_filter.mpr ⟨mem_univ _, hdj⟩
    obtain ⟨hy, hjy⟩ := own_spec j hjD
    have hyK : own j ∉ K := fun h => hj (mem_biUnion.mpr ⟨_, h, hjy⟩)
    exact hKiso x hx (own j) (mem_sdiff.mpr ⟨hy, hyK⟩)
      ⟨fun e => hyK (e ▸ hx), i, hix, j, hjy, Or.inr hadj⟩
  have markC : ∑ i ∈ C, mark i ≠ 0 := by
    have e1 : ∑ x ∈ K, markX x = ∑ i ∈ D.filter (fun i => own i ∈ K), mark i := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := D.filter (fun i => own i ∈ K)) (t := K)
        (g := own) (fun i hi => (mem_filter.mp hi).2)]
      apply sum_congr rfl
      intro x hx
      simp only [markX, filter_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [mem_filter]
      constructor
      · rintro ⟨hD, rfl⟩
        exact ⟨hD, hx, rfl⟩
      · rintro ⟨hD, -, rfl⟩
        exact ⟨hD, rfl⟩
    have e2 : D.filter (fun i => own i ∈ K) = C.filter (fun i => A i ≠ B i) := by
      ext i
      constructor
      · intro h
        obtain ⟨hD, hK⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨_, hK, (own_spec i hD).2⟩, (mem_filter.mp hD).2⟩
      · intro h
        obtain ⟨hC, hne⟩ := mem_filter.mp h
        have hD : i ∈ D := mem_filter.mpr ⟨mem_univ _, hne⟩
        exact mem_filter.mpr ⟨hD, sep _ (own_spec i hD).1 i (own_spec i hD).2 hC⟩
    have e3 : ∑ i ∈ C, mark i = ∑ i ∈ C.filter (fun i => A i ≠ B i), mark i := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split_ifs with h
      · rfl
      · exact hz i (not_not.mp h)
    rw [e3, ← e2, ← e1]
    exact hKmark
  have hF : CircuitLogicalFailure hL (componentDifference C A B) (emptyAssignment L T) := by
    intro stable
    obtain ⟨_, hzs, hxs⟩ := (pauliCorrection_iff hL u u _ _).mp stable
    have he : leakWindingMap s u (s.component (evolved (assignedRounds
          (componentDifference C A B)) 1)) =
        leakWindingMap s u (s.component (evolved (assignedRounds (emptyAssignment L T)) 1)) := by
      cases s <;> assumption
    rw [leak_difference_winding, leak_winding_evolved] at he
    exact markC (he.trans (by simp [emptyAssignment, leakWindingTerm, fromLabel]))
  have lower := distance_lower hL _ _ (componentDifference_records hL A B C same cut) hF
  have clean : cost (assignedRounds (emptyAssignment L T)) = 0 := by
    simp [cost_assignedRounds, emptyAssignment, occupied]
  rw [clean, add_zero] at lower
  have hsize : L ≤ C.card := lower.trans (cost_componentDifference_le C A B)
  let B' := switchAssignment A B C
  let M' := (MB \ K) ∪ (MA ∩ K)
  have hB' : Explains fp B' M' := by
    intro i hi
    have hsome : (B' i).isSome := mem_occupiedSites.mp hi
    by_cases hiC : i ∈ C
    · have ha : (A i).isSome := by simpa [B', switchAssignment, hiC] using hsome
      obtain ⟨y, hy, hiy⟩ := mem_biUnion.mp (hA (mem_occupiedSites.mpr ha))
      exact mem_biUnion.mpr ⟨y, mem_union_right _
        (mem_inter.mpr ⟨hy, sep y (mem_union_left _ hy) i hiy hiC⟩), hiy⟩
    · have hb : (B i).isSome := by simpa [B', switchAssignment, hiC] using hsome
      obtain ⟨y, hy, hiy⟩ := mem_biUnion.mp (hB (mem_occupiedSites.mpr hb))
      have hyK : y ∉ K := fun h => hiC (mem_biUnion.mpr ⟨y, h, hiy⟩)
      exact mem_biUnion.mpr ⟨y, mem_union_left _ (mem_sdiff.mpr ⟨hy, hyK⟩), hiy⟩
  have hmin := minimum B' M' hB' (switch_records_eq hL A B C same cut)
  have c1 : M'.card ≤ (MB \ K).card + (MA ∩ K).card := card_union_le _ _
  have c2 : (MB \ K).card + (MB ∩ K).card = MB.card := card_sdiff_add_card_inter MB K
  have c3 : K.card ≤ (K ∩ MA).card + (K ∩ MB).card := by
    calc K.card = ((K ∩ MA) ∪ (K ∩ MB)).card := by
          rw [← inter_union_distrib_left, inter_eq_left.mpr hKsub]
      _ ≤ _ := card_union_le _ _
  rw [inter_comm MA K] at c1
  rw [inter_comm MB K] at c2
  exact ⟨K, hKsub, hKconn, hsize, by omega⟩


/-! ### Degree of the overlap graph -/

omit [DecidableEq X] in
/-- The overlap graph of footprints has bounded degree when footprints are small, every location
lies in few footprints and the location graph has bounded degree. -/
theorem graph_degree_le (G : SimpleGraph (ChargedLocation L T)) [DecidableRel G.Adj]
    (fp : X → Finset (ChargedLocation L T)) {m k Δ : ℕ}
    (hG : ∀ i, (G.neighborFinset i).card ≤ Δ) (hm : ∀ x, (fp x).card ≤ m)
    (hk : ∀ i, (univ.filter fun x => i ∈ fp x).card ≤ k) (x : X) :
    ((graph G fp).neighborFinset x).card ≤ m * (Δ + 1) * k := by
  classical
  have hsub : (graph G fp).neighborFinset x ⊆ (fp x).biUnion (fun i =>
      (insert i (G.neighborFinset i)).biUnion (fun j => univ.filter fun y => j ∈ fp y)) := by
    intro y hy
    obtain ⟨_, i, hi, j, hj, h⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
    refine mem_biUnion.mpr ⟨i, hi, mem_biUnion.mpr ⟨j, ?_, mem_filter.mpr ⟨mem_univ _, hj⟩⟩⟩
    rcases h with rfl | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
  have inner (i : ChargedLocation L T) : ((insert i (G.neighborFinset i)).biUnion
      (fun j => univ.filter fun y => j ∈ fp y)).card ≤ (Δ + 1) * k :=
    (card_biUnion_le_card_mul _ _ _ fun j _ => hk j).trans
      (Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (Nat.succ_le_succ (hG i))))
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (fp x).card * ((Δ + 1) * k) := card_biUnion_le_card_mul _ _ _ fun i _ => inner i
    _ ≤ m * ((Δ + 1) * k) := Nat.mul_le_mul_right _ (hm x)
    _ = _ := by ring

/-! ### The minimum-mechanism decoder -/

omit [Fintype X] [DecidableEq X] in
/-- Among the explained histories with a given attainable record, one has the fewest
mechanisms. -/
theorem exists_minimum (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    {rs : List (Anc L → F2)}
    (h : ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
      records hL (assignedRounds F) 1 = rs) :
    ∃ (B : FaultAssignment L T) (MB : Finset X), Explains fp B MB ∧
      records hL (assignedRounds B) 1 = rs ∧
      ∀ (F : FaultAssignment L T) (M : Finset X), Explains fp F M →
        records hL (assignedRounds F) 1 = rs → MB.card ≤ M.card := by
  classical
  let P (n : ℕ) := ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
    records hL (assignedRounds F) 1 = rs ∧ M.card = n
  have hex : ∃ n, P n := by
    obtain ⟨F, M, hF, hr⟩ := h
    exact ⟨_, F, M, hF, hr, rfl⟩
  obtain ⟨B, MB, hB, hr, hc⟩ := Nat.find_spec hex
  exact ⟨B, MB, hB, hr, fun F M hF hrF => hc ▸ Nat.find_min' hex ⟨F, M, hF, hrF, rfl⟩⟩

/-- A record-only estimate that knows the footprints: an explained history with the fewest
mechanisms on attainable records, and the empty assignment on all other inputs. It is defined by
exhaustive search; no efficient algorithm is claimed. -/
noncomputable def estimate (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (rs : List (Anc L → F2)) : FaultAssignment L T := by
  classical
  exact if h : ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
      records hL (assignedRounds F) 1 = rs then
    (exists_minimum hL fp h).choose else emptyAssignment L T

omit [Fintype X] [DecidableEq X] in
/-- The estimate is explained, reproduces the record and has the fewest mechanisms. -/
theorem estimate_spec (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    (A : FaultAssignment L T) (MA : Finset X) (hA : Explains fp A MA) :
    ∃ MB : Finset X, Explains fp (estimate hL fp (records hL (assignedRounds A) 1)) MB ∧
      records hL (assignedRounds (estimate hL fp (records hL (assignedRounds A) 1))) 1 =
        records hL (assignedRounds A) 1 ∧
      ∀ (F : FaultAssignment L T) (M : Finset X), Explains fp F M →
        records hL (assignedRounds F) 1 = records hL (assignedRounds A) 1 → MB.card ≤ M.card := by
  classical
  have h : ∃ (F : FaultAssignment L T) (M : Finset X), Explains fp F M ∧
      records hL (assignedRounds F) 1 = records hL (assignedRounds A) 1 := ⟨A, MA, hA, rfl⟩
  rw [estimate, dite_eq_left h]
  exact (exists_minimum hL fp h).choose_spec

/-! ### The failure probability -/

/-- Probability of each set of mechanisms under a finite ensemble of histories. -/
noncomputable def mechanismLaw {Ω : Type*} [Fintype Ω] (M : Ω → Finset X) (w : Ω → ℝ)
    (S : Finset X) : ℝ :=
  ∑ ω with M ω = S, w ω

/-- Failure of the minimum-mechanism estimate: the final data differs from the estimate by more
than a stabilizer and a global phase. -/
noncomputable def failureMass (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (w : Ω → ℝ) : ℝ := by
  classical
  exact ∑ ω with CircuitLogicalFailure hL (A ω)
    (estimate hL fp (records hL (assignedRounds (A ω)) 1)), w ω

/-- **Finite-size memory bound for mechanisms with footprints.** Let every history `A ω` be
explained by the mechanisms `M ω`, let the law of `M` be local stochastic with rate `q`, let every
footprint have at most `m` locations and let the overlap graph of footprints have degree at most
`Δ`. If `2 e Δ √q < 1`, the minimum-mechanism estimate fails with probability at most
`|X| / (e Δ) * (2 e Δ √q) ^ ⌈L / m⌉ / (1 - 2 e Δ √q)`. -/
theorem failureMass_le (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T))
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset X)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Explains fp (A ω) (M ω)) {q : ℝ}
    (noise : IsLocalStochastic (mechanismLaw M w) (fun _ => q)) {m Δ : ℕ}
    (hm : ∀ x, (fp x).card ≤ m) (hm1 : 1 ≤ m)
    (hΔ : ∀ x, ((graph (detectorOverlap hL T) fp).neighborFinset x).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt q < 1) :
    failureMass hL fp A w ≤
      (Fintype.card X : ℝ) / (Real.exp 1 * Δ) *
      (2 * Real.exp 1 * Δ * Real.sqrt q) ^ ((L + m - 1) / m) /
      (1 - 2 * Real.exp 1 * Δ * Real.sqrt q) := by
  classical
  let H := graph (detectorOverlap hL T) fp
  let d := (L + m - 1) / m
  let bad (S : Finset X) :=
    ∃ K : Finset X, d ≤ K.card ∧ H.IsConnectedFinset K ∧ K.card ≤ 2 * (K ∩ S).card
  have sub (ω : Ω) (fail : CircuitLogicalFailure hL (A ω)
      (estimate hL fp (records hL (assignedRounds (A ω)) 1))) : bad (M ω) := by
    obtain ⟨MB, hB, fit, minimum⟩ := estimate_spec hL fp (A ω) (M ω) (hexp ω)
    obtain ⟨K, -, conn, large, half⟩ := exists_mechanism_witness hL fp _ _ (M ω) MB (hexp ω) hB
      fit.symm (fun F M' hF eq => minimum F M' hF (eq.trans fit)) fail
    refine ⟨K, ?_, conn, half⟩
    have hcov : (K.biUnion fp).card ≤ K.card * m := card_biUnion_le_card_mul _ _ _ fun x _ => hm x
    have : (L + m - 1) / m < K.card + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [add_mul, one_mul]
      omega
    omega
  have hd : 1 ≤ d := by
    change 1 ≤ (L + m - 1) / m
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  calc
    failureMass hL fp A w ≤ ∑ ω with bad (M ω), w ω := by
      unfold failureMass
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ => hw ω)
      intro ω hf
      exact mem_filter.mpr ⟨mem_univ _, sub ω (mem_filter.mp hf).2⟩
    _ = ∑ S with bad S, mechanismLaw M w S := by
      unfold mechanismLaw
      rw [Finset.sum_fiberwise_eq_sum_filter]
      simp
    _ ≤ _ := H.prob_exists_halfFaulty_connected_le (Δ := Δ) hΔ hΔ1 hd noise hr


/-! ### Effective distance and the decoder that ignores footprints -/

omit [Fintype X] [DecidableEq X] in
/-- **Effective distance with mechanisms.** A history with the record of the empty history that
differs from it by a logical operator needs at least `L / m` mechanisms when every footprint has at
most `m` locations. -/
theorem le_mul_card_of_logical (hL : 2 ≤ L) (fp : X → Finset (ChargedLocation L T)) {m : ℕ}
    (hm : ∀ x, (fp x).card ≤ m) (F : FaultAssignment L T) (M : Finset X)
    (hF : Explains fp F M)
    (silent : records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1)
    (fail : CircuitLogicalFailure hL F (emptyAssignment L T)) : L ≤ m * M.card := by
  classical
  have lower := distance_lower hL _ _ silent fail
  have clean : cost (assignedRounds (emptyAssignment L T)) = 0 := by
    simp [cost_assignedRounds, emptyAssignment, occupied]
  rw [clean, add_zero, cost_assignedRounds, ← occupied_inter, univ_inter] at lower
  calc L ≤ (occupiedSites F).card := lower
    _ ≤ (M.biUnion fp).card := card_le_card hF
    _ ≤ M.card * m := card_biUnion_le_card_mul _ _ _ fun x _ => hm x
    _ = m * M.card := Nat.mul_comm _ _

/-- **Support of mechanisms is local stochastic.** If the law of the mechanisms is local
stochastic with rate `q ≤ 1`, every footprint has at most `m ≥ 1` locations and every location
lies in at most `k` footprints, then the law of the occupied locations of the explained histories
is local stochastic with rate `k * q ^ (1 / m)`. -/
theorem supportLaw_isLocalStochastic {Ω : Type*} [Fintype Ω] (fp : X → Finset (ChargedLocation L T))
    (A : Ω → FaultAssignment L T) (M : Ω → Finset X) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hexp : ∀ ω, Explains fp (A ω) (M ω)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (noise : IsLocalStochastic (mechanismLaw M w) (fun _ => q)) {m k : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ x, (fp x).card ≤ m) (hk : ∀ i, (univ.filter fun x => i ∈ fp x).card ≤ k) :
    IsLocalStochastic (supportLaw A w) (fun _ => k * q ^ ((1 : ℝ) / m)) where
  nonneg S := sum_nonneg fun ω _ => hw ω
  sum_eq_one := by
    rw [← noise.sum_eq_one]
    unfold supportLaw mechanismLaw
    rw [Finset.sum_fiberwise (univ : Finset Ω) (fun ω => occupiedSites (A ω)) w,
      Finset.sum_fiberwise (univ : Finset Ω) M w]
  sum_superset_le R := by
    classical
    have lhs : ∑ S with R ⊆ S, supportLaw A w S = ∑ ω with R ⊆ occupiedSites (A ω), w ω := by
      unfold supportLaw
      rw [Finset.sum_fiberwise_eq_sum_filter]
      simp
    have mid : ∑ ω with R ⊆ occupiedSites (A ω), w ω ≤
        ∑ F with R ⊆ F.biUnion fp, mechanismLaw M w F := by
      calc _ ≤ ∑ ω with R ⊆ (M ω).biUnion fp, w ω := by
            apply sum_le_sum_of_subset_of_nonneg _ fun ω _ _ => hw ω
            intro ω hω
            exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.trans (hexp ω)⟩
        _ = _ := by
          unfold mechanismLaw
          rw [Finset.sum_fiberwise_eq_sum_filter]
          simp
    let choices := Fintype.piFinset fun i : R => univ.filter fun x => i.val ∈ fp x
    let family := choices.image fun c => univ.image c
    have cover := noise.sum_le_sum_of_exists_subset (fun F => R ⊆ F.biUnion fp) family (by
      intro F hF
      have h (i : R) : ∃ x ∈ F, i.val ∈ fp x := mem_biUnion.mp (hF i.property)
      choose c hcF hcfp using h
      refine ⟨univ.image c, mem_image.mpr ⟨c, Fintype.mem_piFinset.mpr fun i =>
        mem_filter.mpr ⟨mem_univ _, hcfp i⟩, rfl⟩, ?_⟩
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      exact hcF i)
    have hroot : 0 ≤ q ^ ((1 : ℝ) / m) := Real.rpow_nonneg hq0 _
    have each : ∀ c ∈ choices, ∏ _x ∈ univ.image c, q ≤ (q ^ ((1 : ℝ) / m)) ^ R.card := by
      intro c hc
      have hfib : R.card ≤ m * (univ.image c).card := by
        have := card_le_mul_card_image (univ : Finset R) m (f := c) (by
          intro x _
          have hinj : Set.InjOn (fun i : R => i.val)
              ((univ : Finset R).filter (fun i => c i = x) : Set R) :=
            fun a _ b _ e => Subtype.ext e
          refine (card_le_card_of_injOn (fun i : R => i.val) ?_ hinj).trans (hm x)
          intro i hi
          have hci := (mem_filter.mp hi).2
          have := (mem_filter.mp (Fintype.mem_piFinset.mp hc i)).2
          rw [hci] at this
          exact this)
        simpa using this
      rw [prod_const, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
      apply Real.rpow_le_rpow_of_exponent_ge' hq0 hq1 (by positivity)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      rw [one_div_mul_eq_div, div_le_iff₀ hm0]
      exact_mod_cast (by rw [mul_comm] at hfib; exact hfib)
    calc ∑ S with R ⊆ S, supportLaw A w S
        ≤ ∑ F with R ⊆ F.biUnion fp, mechanismLaw M w F := lhs ▸ mid
      _ ≤ ∑ S ∈ family, ∏ _x ∈ S, q := cover
      _ ≤ ∑ c ∈ choices, ∏ _x ∈ univ.image c, q :=
          sum_image_le_sum_of_nonneg _ _ (fun S => ∏ _x ∈ S, q) fun S => prod_nonneg fun _ _ => hq0
      _ ≤ ∑ _c ∈ choices, (q ^ ((1 : ℝ) / m)) ^ R.card := sum_le_sum each
      _ = choices.card * (q ^ ((1 : ℝ) / m)) ^ R.card := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ R.card * (q ^ ((1 : ℝ) / m)) ^ R.card := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hroot _)
          rw [Fintype.card_piFinset]
          have : ∏ i : R, (univ.filter fun x => i.val ∈ fp x).card ≤ k ^ R.card := by
            calc _ ≤ ∏ _i : R, k := prod_le_prod fun i _ => hk i.val
              _ = k ^ R.card := by simp
          exact_mod_cast this
      _ = ∏ _l ∈ R, (k * q ^ ((1 : ℝ) / m)) := by rw [prod_const, mul_pow]

end Mechanism

/-! ### Leakage with a bounded lifetime -/

namespace Leakage

/-- The wires on which a hardware location acts. A CNOT acts on its ancilla and on its data
partner. -/
def touched : Slot L → Finset (Wire L)
  | .prep w => {w}
  | .cnot d a => {.inl a, .inr (partner d a)}
  | .read a => {.inl a}
  | .readIdle e => {.inr e}
  | .finalIdle e => {.inr e}

theorem card_touched_le (s : Slot L) : (touched s).card ≤ 2 := by
  cases s <;> simp only [touched, card_singleton] <;> first | omega | exact card_le_two

/-- The slots that act on a wire, in one round. -/
def touching : Wire L → Finset (Slot L)
  | .inl a => [Slot.prep (.inl a), .cnot .east a, .cnot .north a, .cnot .south a,
      .cnot .west a, .read a].toFinset
  | .inr e => [Slot.prep (.inr e), .readIdle e, .finalIdle e,
      .cnot .east ((partner .east).symm e), .cnot .north ((partner .north).symm e),
      .cnot .south ((partner .south).symm e), .cnot .west ((partner .west).symm e)].toFinset

theorem card_touching_le (w : Wire L) : (touching w).card ≤ 7 := by
  cases w with
  | inl a => exact (List.toFinset_card_le _).trans (by simp)
  | inr e => exact List.toFinset_card_le _

theorem mem_touching {s : Slot L} {w : Wire L} (h : w ∈ touched s) : s ∈ touching w := by
  cases s with
  | prep v =>
    obtain rfl : w = v := by simpa [touched] using h
    cases w <;> simp [touching]
  | cnot d a =>
    rcases (by simpa [touched] using h : w = .inl a ∨ w = .inr (partner d a)) with rfl | rfl
    · cases d <;> simp [touching]
    · cases d <;> simp [touching]
  | read a =>
    obtain rfl : w = .inl a := by simpa [touched] using h
    simp [touching]
  | readIdle e =>
    obtain rfl : w = .inr e := by simpa [touched] using h
    simp [touching]
  | finalIdle e =>
    obtain rfl : w = .inr e := by simpa [touched] using h
    simp [touching]

/-- Mechanisms: an ordinary fault at one location, or a leakage event `(w, t)` of wire `w` in
round `t`. -/
abbrev Mech (L T : ℕ) := ChargedLocation L T ⊕ (Wire L × Fin T)

instance : DecidableEq (Mech L T) := instDecidableEqSum

/-- Footprints for leakage of lifetime `ℓ`. An ordinary fault charges its location. A leakage
event `(w, t)` charges every location that acts on `w` in the rounds `t, …, t + ℓ - 1`: the
leaked qubit may corrupt every gate, idle, preparation and readout that touches it until the
leakage-reduction unit at the end of round `t + ℓ - 1`. -/
def footprint (ℓ : ℕ) : Mech L T → Finset (ChargedLocation L T)
  | .inl i => {i}
  | .inr (w, t) => univ.filter fun i =>
      t.val ≤ i.val.1.val ∧ i.val.1.val < t.val + ℓ ∧ w ∈ touched i.val.2

theorem card_footprint_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Mech L T) :
    (footprint ℓ x).card ≤ 7 * ℓ := by
  classical
  cases x with
  | inl i => simp only [footprint, card_singleton]; omega
  | inr x =>
    obtain ⟨w, t⟩ := x
    let f (i : ChargedLocation L T) : ℕ × Slot L := (i.val.1.val, i.val.2)
    have hinj : Set.InjOn f (footprint ℓ (.inr (w, t)) : Set (ChargedLocation L T)) := by
      intro i _ j _ e
      apply Subtype.ext
      exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (congrArg (fun x : ℕ × Slot L => x.2) e)
    have hmap : ∀ i ∈ footprint ℓ (.inr (w, t)), f i ∈ Ico t.val (t.val + ℓ) ×ˢ touching w := by
      intro i hi
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_Ico.mpr ⟨h1, h2⟩, mem_touching h3⟩
    calc _ ≤ (Ico t.val (t.val + ℓ) ×ˢ touching w).card := card_le_card_of_injOn f hmap hinj
      _ = ℓ * (touching w).card := by rw [card_product, Nat.card_Ico]; congr 1; omega
      _ ≤ ℓ * 7 := Nat.mul_le_mul_left _ (card_touching_le w)
      _ = 7 * ℓ := by ring

theorem card_footprint_mem_le (ℓ : ℕ) (i : ChargedLocation L T) :
    (univ.filter fun x : Mech L T => i ∈ footprint ℓ x).card ≤ 2 * ℓ + 1 := by
  classical
  let times := univ.filter fun t : Fin T => t.val ≤ i.val.1.val ∧ i.val.1.val < t.val + ℓ
  have htimes : times.card ≤ ℓ := by
    have : times.card ≤ (Ico (i.val.1.val + 1 - ℓ) (i.val.1.val + 1)).card := by
      apply card_le_card_of_injOn (fun t : Fin T => t.val)
      · intro t ht
        obtain ⟨-, h1, h2⟩ := mem_filter.mp ht
        dsimp only
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a _ b _ e
        exact Fin.ext e
    rw [Nat.card_Ico] at this
    omega
  have hsub : (univ.filter fun x : Mech L T => i ∈ footprint ℓ x) ⊆
      insert (.inl i) ((touched i.val.2 ×ˢ times).image Sum.inr) := by
    intro x hx
    have hx := (mem_filter.mp hx).2
    cases x with
    | inl j =>
      obtain rfl : i = j := by simpa [footprint] using hx
      exact mem_insert_self _ _
    | inr y =>
      obtain ⟨w, t⟩ := y
      obtain ⟨h1, h2, h3⟩ := (by simpa [footprint] using hx :
        t.val ≤ i.val.1.val ∧ i.val.1.val < t.val + ℓ ∧ w ∈ touched i.val.2)
      exact mem_insert_of_mem (mem_image.mpr ⟨(w, t),
        mem_product.mpr ⟨h3, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩, rfl⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((touched i.val.2 ×ˢ times).image Sum.inr).card + 1 := card_insert_le _ _
    _ ≤ (touched i.val.2 ×ˢ times).card + 1 := Nat.add_le_add_right card_image_le _
    _ = (touched i.val.2).card * times.card + 1 := by rw [card_product]
    _ ≤ 2 * ℓ + 1 := Nat.add_le_add_right
      (Nat.mul_le_mul (card_touched_le _) htimes) _

/-- The degree bound `Δℓ = 7 ℓ * 115201 * (2 ℓ + 1)` of the overlap graph of leakage
footprints. -/
def degreeBound (ℓ : ℕ) : ℕ := 7 * ℓ * (115200 + 1) * (2 * ℓ + 1)

theorem graph_degree_le (hL : 2 ≤ L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Mech L T) :
    ((Mechanism.graph (detectorOverlap hL T) (footprint ℓ)).neighborFinset x).card ≤
      degreeBound ℓ :=
  Mechanism.graph_degree_le _ _ (detectorOverlap_degree_le hL) (card_footprint_le hℓ)
    (card_footprint_mem_le ℓ) x

theorem one_le_degreeBound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ degreeBound ℓ := by
  unfold degreeBound
  have : 1 ≤ 7 * ℓ := by omega
  have h2 : 1 ≤ 2 * ℓ + 1 := by omega
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ 7 * ℓ * (115200 + 1) * (2 * ℓ + 1) := by gcongr; omega

/-- Rate `p` for ordinary faults and `pL` for leakage events. -/
def rate (p pL : ℝ) : Mech L T → ℝ
  | .inl _ => p
  | .inr _ => pL

theorem card_mech_le : Fintype.card (Mech L T) ≤ 22 * T * L ^ 2 := by
  have hw : Fintype.card (Wire L) = 4 * L ^ 2 := by
    simp [Wire, Anc, Edge, Site, Fintype.card_sum]; ring
  rw [Fintype.card_sum, Fintype.card_prod, hw, Fintype.card_fin]
  have := card_chargedLocation_le (L := L) (T := T)
  nlinarith

/-- **Memory threshold with leakage, finite size.** Ordinary faults occur at locations, leakage
events `(w, t)` at wires and rounds, and the joint law of the set of occurred mechanisms is local
stochastic with rate `p` for ordinary faults and `pL` for leakage events. A leaked wire may corrupt,
with arbitrary and adversarially correlated Pauli and readout labels, every location acting on it
during `ℓ ≥ 1` rounds. With `q = max p pL` and `Δℓ = degreeBound ℓ`, if `2 e Δℓ √q < 1`, the
minimum-mechanism estimate fails with probability at most
`|Mech| / (e Δℓ) * (2 e Δℓ √q) ^ ⌈L / 7ℓ⌉ / (1 - 2 e Δℓ √q)`. -/
theorem failureMass_le (hL : 2 ≤ L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    {p pL : ℝ} (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL))
    (hr : 2 * Real.exp 1 * degreeBound ℓ * Real.sqrt (max p pL) < 1) :
    Mechanism.failureMass hL (footprint ℓ) A w ≤
      (Fintype.card (Mech L T) : ℝ) / (Real.exp 1 * degreeBound ℓ) *
      (2 * Real.exp 1 * degreeBound ℓ * Real.sqrt (max p pL)) ^ ((L + 7 * ℓ - 1) / (7 * ℓ)) /
      (1 - 2 * Real.exp 1 * degreeBound ℓ * Real.sqrt (max p pL)) := by
  have noise' : IsLocalStochastic (Mechanism.mechanismLaw M w) (fun _ => max p pL) :=
    noise.mono fun x => by cases x <;> simp [rate]
  exact Mechanism.failureMass_le hL (footprint ℓ) A M w hw hexp noise' (card_footprint_le hℓ)
    (by omega) (graph_degree_le hL hℓ) (one_le_degreeBound hℓ) hr

/-- **Effective distance with leakage.** An undetected logical history explained by ordinary
faults and leakage events of lifetime `ℓ ≥ 1` uses at least `L / (7 ℓ)` mechanisms. -/
theorem le_mul_card_of_logical (hL : 2 ≤ L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : FaultAssignment L T)
    (M : Finset (Mech L T)) (hF : Mechanism.Explains (footprint ℓ) F M)
    (silent : records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1)
    (fail : CircuitLogicalFailure hL F (emptyAssignment L T)) : L ≤ 7 * ℓ * M.card :=
  Mechanism.le_mul_card_of_logical hL (footprint ℓ) (card_footprint_le hℓ) F M hF silent fail

/-- **The decoder that ignores leakage.** The library's minimum-location estimate
(`referenceEstimate`, which does not know the footprints) also has a threshold with leakage, but
the admissible leakage rate is exponentially small in the lifetime: the occupied locations are
local stochastic with rate `(2 ℓ + 1) * max p pL ^ (1 / (7 ℓ))`. -/
theorem unaware_failureMass_le (hL : 2 ≤ L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hexp : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    {p pL : ℝ} (hp0 : 0 ≤ p) (hq1 : max p pL ≤ 1)
    (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL))
    (hr : 2 * Real.exp 1 * 115200 *
      Real.sqrt ((2 * ℓ + 1 : ℕ) * max p pL ^ ((1 : ℝ) / (7 * ℓ : ℕ))) < 1) :
    circuitFailureMass hL A w ≤
      (Fintype.card (ChargedLocation L T) : ℝ) / (Real.exp 1 * 115200) *
      (2 * Real.exp 1 * 115200 *
        Real.sqrt ((2 * ℓ + 1 : ℕ) * max p pL ^ ((1 : ℝ) / (7 * ℓ : ℕ)))) ^ L /
      (1 - 2 * Real.exp 1 * 115200 *
        Real.sqrt ((2 * ℓ + 1 : ℕ) * max p pL ^ ((1 : ℝ) / (7 * ℓ : ℕ)))) := by
  have noise' : IsLocalStochastic (Mechanism.mechanismLaw M w) (fun _ => max p pL) :=
    noise.mono fun x => by cases x <;> simp [rate]
  have support := Mechanism.supportLaw_isLocalStochastic (footprint ℓ) A M w hw hexp
    (le_max_of_le_left hp0) hq1 noise' (m := 7 * ℓ) (by omega) (card_footprint_le hℓ)
    (card_footprint_mem_le ℓ)
  exact circuitFailureMass_le hL A w hw support hr

/-- **Threshold with leakage.** For a fixed lifetime `ℓ ≥ 1`, polynomially many rounds and
rates with `max p pL < (2 e Δℓ) ^ (-2)`, the minimum-mechanism estimate fails with probability
tending to zero as the side length grows. The sample space and the law of the labels may vary with
the size. -/
theorem failureMass_tendsto_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {T : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, Fintype (Ω n)] (A : ∀ n, Ω n → FaultAssignment (n + 2) (T n))
    (M : ∀ n, Ω n → Finset (Mech (n + 2) (T n))) (w : ∀ n, Ω n → ℝ)
    (hw : ∀ n ω, 0 ≤ w n ω)
    (hexp : ∀ n ω, Mechanism.Explains (footprint ℓ) (A n ω) (M n ω)) {p pL : ℝ}
    (hp : 0 ≤ p) (noise : ∀ n, IsLocalStochastic (Mechanism.mechanismLaw (M n) (w n)) (rate p pL))
    (small : max p pL < ((2 * Real.exp 1 * degreeBound ℓ) ^ 2)⁻¹) {c : ℝ} {d : ℕ}
    (time : ∀ n, (T n : ℝ) ≤ c * ((n + 2 : ℕ) : ℝ) ^ d) :
    Tendsto (fun n => Mechanism.failureMass (L := n + 2) (by omega) (footprint ℓ) (A n) (w n))
      atTop (nhds 0) := by
  classical
  have hq : 0 ≤ max p pL := le_max_of_le_left hp
  have hr := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (one_le_degreeBound hℓ) hq small
  set r := 2 * Real.exp 1 * degreeBound ℓ * Real.sqrt (max p pL)
  have hr0 : 0 ≤ r := by positivity
  let m := 7 * ℓ
  have hm : 0 < m := by omega
  let deff (n : ℕ) := (n + 2 + m - 1) / m
  have hc : 0 ≤ c := by
    have h := time 0
    have : (0 : ℝ) < ((0 + 2 : ℕ) : ℝ) ^ d := by positivity
    by_contra hneg
    push Not at hneg
    nlinarith [(T 0).cast_nonneg (α := ℝ)]
  have hdeff : ∀ n, ((n + 2 : ℕ) : ℝ) ≤ m * deff n := by
    intro n
    have h : n + 2 ≤ m * deff n := by
      have := Nat.div_add_mod (n + 2 + m - 1) m
      have := Nat.mod_lt (n + 2 + m - 1) hm
      change n + 2 ≤ m * ((n + 2 + m - 1) / m)
      omega
    exact_mod_cast h
  apply squeeze_zero (fun n => Finset.sum_nonneg fun ω _ => hw n ω)
    (fun n => failureMass_le (by omega) hℓ (A n) (M n) (w n) (hw n) (hexp n) (noise n) hr)
  apply AFT.tendsto_zero_of_poly_in_dist (Δ := degreeBound ℓ) (A := 22 * c * (m : ℝ) ^ (d + 2))
    (a := d + 2) (d_eff := deff) (one_le_degreeBound hℓ) hr0 hr (fun _ => by positivity)
  · intro n
    have hcard : (Fintype.card (Mech (n + 2) (T n)) : ℝ) ≤
        22 * (T n : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast card_mech_le
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (d + 2) ≤ ((m : ℝ) * deff n) ^ (d + 2) :=
      pow_le_pow_left₀ (by positivity) (hdeff n) _
    calc _ ≤ 22 * (T n : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2 := hcard
      _ ≤ 22 * (c * ((n + 2 : ℕ) : ℝ) ^ d) * ((n + 2 : ℕ) : ℝ) ^ 2 := by gcongr; exact time n
      _ = 22 * c * ((n + 2 : ℕ) : ℝ) ^ (d + 2) := by rw [pow_add]; ring
      _ ≤ 22 * c * ((m : ℝ) * deff n) ^ (d + 2) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b * m, fun n hn => ?_⟩
    change b ≤ (n + 2 + m - 1) / m
    rw [Nat.le_div_iff_mul_le hm]
    omega

end Leakage

end Toric.Extraction
