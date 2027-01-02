/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.Seam.ParallelWitness
import FTQCLean.FT.Counting.LatticeSurgery.WitnessedSpread
import FTQCLean.FT.Counting.Peierls

/-!
# A physical local-stochastic bound for incoming ZZ surgery parity

Each of the T+1 rounds is the parallel native schedule. A physical location
is a round and a slot, so both Pauli outputs of one CNOT are charged together.
A path is bad if *any* histories supported there, encoded input, split faults
and outcomes leave a nonzero branch with the wrong decoded incoming sector.
Only the path law is constrained. The adversary may choose the labels jointly.

A source can reach four effective slots and each slot has at most 75 sources.
Pulling the detector witness back to the physical path therefore works at
effective rate (75 p)^(1/4). The bound is for the incoming parity alone.
It neither decodes the outgoing frame nor bounds classical decoding time.
-/

open Finset Matrix Filter SurfaceComputation
open ComposableFT (clusterBound)
open LatticeSurgery.Seam.CircuitNoise (SplitFaults)

namespace LatticeSurgery.Seam.Parallel

variable {m T : ℕ}

/-- Repeating or changing the label of a mark still uses the same location. -/
def Supported (Φ : Finset (Place m T)) (fs : History m T) : Prop :=
  ∀ i, ∀ f ∈ fs i, (i, f.1) ∈ Φ

theorem Supported.sources_subset {Φ : Finset (Place m T)} {fs : History m T}
    (h : Supported Φ fs) : sources fs ⊆ Φ := by
  classical
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact h i f (List.mem_filter.mp hf).1

/-- The adversary can make some incoming parity sector survive on a branch
whose detector decoder, seeing only the measured tape, reports the other bit. -/
def Bad (Φ : Finset (Place m T)) : Prop :=
  ∃ (fs : History m T) (o : Time.Tape m T) (h : SplitFaults m) (t : Fin m → F2)
    (b : F2) (ψ : Early.Word m → ℂ), Supported Φ fs ∧ ψ ∈ (incoming m).codeSpace ∧
    protocol fs o h t *ᵥ (Split.parityProj m b *ᵥ ψ) ≠ 0 ∧ Time.Detector.localDecode o ≠ b

/-- A good path annihilates every wrong-sector branch, column by column
for an arbitrary reference. The final split is unrestricted. -/
theorem good_reference {R : Type} (Ψ : Matrix (Early.Word m) R ℂ)
    (enc : ∀ j, Ψ.col j ∈ (incoming m).codeSpace) {Φ : Finset (Place m T)}
    (good : ¬ Bad Φ) (fs : History m T) (supp : Supported Φ fs)
    (o : Time.Tape m T) (h : SplitFaults m) (t : Fin m → F2) (b : F2)
    (wrong : Time.Detector.localDecode o ≠ b) :
    protocol fs o h t * (Split.parityProj m b * Ψ) = 0 := by
  ext y j
  have zero : protocol fs o h t *ᵥ (Split.parityProj m b *ᵥ Ψ.col j) = 0 :=
    by_contra fun nz => good ⟨fs, o, h, t, b, Ψ.col j, supp, enc j, nz, wrong⟩
  rw [← Matrix.mul_assoc]
  rw [Matrix.mulVec_mulVec] at zero
  exact congrFun zero y

open scoped Classical in
private theorem bad_cluster {Φ : Finset (Place m T)} (bad : Bad Φ) :
    ∃ C : Finset (EffectiveSlot m T), Time.distance m T ≤ C.card ∧
      (Time.Detector.problem m T).adjGraph.IsConnectedFinset C ∧
      C.card ≤ 2 * (C ∩ Φ.biUnion reaches).card := by
  obtain ⟨fs, o, h, t, b, ψ, supp, enc, nz, wrong⟩ := bad
  obtain ⟨C, wit, _⟩ := physical_witness fs o h t b enc nz wrong
  refine ⟨C, wit.size, wit.connected, wit.half.trans (Nat.mul_le_mul_left 2 (card_le_card ?_))⟩
  intro v hv
  obtain ⟨p, hp, hit⟩ := exists_source_of_mem_support fs v (mem_inter.mp hv).2
  exact mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_biUnion.mpr ⟨p, supp.sources_subset hp, hit⟩⟩

/-- A sufficient uniform per-location threshold for the native rounds. -/
noncomputable def threshold : ℝ := (((2 * Real.exp 1 * 10) ^ 2)⁻¹) ^ 4 / 75

theorem threshold_pos : 0 < threshold := by unfold threshold; positivity

/-- Effective rate obtained by charging each physical fault once. -/
noncomputable def effectiveRate (p : ℝ) := Real.sqrt (Real.sqrt (75 * p))

theorem effectiveRate_pow {p : ℝ} (hp : 0 ≤ p) : effectiveRate p ^ 4 = 75 * p := by
  unfold effectiveRate
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]

private theorem effectiveRate_lt {p : ℝ} (hp : 0 ≤ p) (small : p < threshold) :
    effectiveRate p < ((2 * Real.exp 1 * 10) ^ 2)⁻¹ := by
  apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
  rw [effectiveRate_pow hp, mul_comm]
  exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 75)).mp small

theorem rate_lt_one {p : ℝ} (hp : 0 ≤ p) (small : p < threshold) :
    2 * Real.exp 1 * 10 * Real.sqrt (effectiveRate p) < 1 := by
  exact_mod_cast two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (Δ := 10)
    (by decide) (Real.sqrt_nonneg _) (by exact_mod_cast effectiveRate_lt hp small)

variable {Loc Ω : Type*}

variable {I S : Type*}

open scoped Classical in
private noncomputable def physicalPool (emb : I ↪ Loc) (candidates : S → Finset I)
    (target : I → Finset S) (v : S) :=
  ((candidates v).filter fun x => v ∈ target x).map emb

open scoped Classical in
private theorem physicalPool_fan [Fintype S] (emb : I ↪ Loc) (candidates : S → Finset I)
    (target : I → Finset S) (fan : ∀ x, #(target x) ≤ 4) (l : Loc) :
    #(univ.filter fun v => l ∈ physicalPool emb candidates target v) ≤ 4 := by
  by_cases h : ∃ x, emb x = l
  · obtain ⟨x, rfl⟩ := h
    refine (card_le_card ?_).trans (fan x)
    intro v hv
    obtain ⟨y, hy, eq⟩ := mem_map.mp (mem_filter.mp hv).2
    obtain rfl := emb.injective eq
    exact (mem_filter.mp hy).2
  · have empty : (univ.filter fun v => l ∈ physicalPool emb candidates target v) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨x, _, eq⟩ := mem_map.mp (mem_filter.mp hv).2
      exact h ⟨x, eq⟩
    simp [empty]

/-- Lift a detector or frame certificate through a fixed physical
embedding. The bound uses the same constants for each error type. -/
theorem witnessed_of_pools [Fintype I] [Finite S] {path : Ω → Finset Loc} {eff : Ω → Finset S}
    (emb : I ↪ Loc)
    (candidates : S → Finset I) (target : I → Finset S)
    (count : ∀ v, #(candidates v) ≤ 75) (fan : ∀ x, #(target x) ≤ 4)
    {p : ℝ} (hp : 0 ≤ p) (small : p < threshold)
    (hit : ∀ ω v, v ∈ eff ω → ∃ x ∈ candidates v, v ∈ target x ∧ emb x ∈ path ω)
    {R : Finset S} {E : Ω → Prop} {b : ℝ}
    (h : Witnessed eff (fun _ => effectiveRate p) R E b) :
    Witnessed path (fun _ => p) (univ.map emb) E b := by
  classical
  let _ := Fintype.ofFinite S
  have hq : 0 ≤ effectiveRate p := Real.sqrt_nonneg _
  have hq1 : effectiveRate p ≤ 1 := by
    apply (effectiveRate_lt hp small).le.trans
    apply inv_le_one_of_one_le₀
    apply one_le_pow₀
    linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
  let P := physicalPool emb candidates target
  have cover (ω : Ω) (v : S) (hv : v ∈ eff ω) : ∃ l ∈ P v, l ∈ path ω := by
    obtain ⟨x, hx, hvx, mem⟩ := hit ω v hv
    exact ⟨emb x, mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩, rfl⟩, mem⟩
  have cost (v : S) : ∑ _ ∈ P v, p ≤ effectiveRate p ^ 4 := by
    rw [sum_const, nsmul_eq_mul, effectiveRate_pow hp]
    apply mul_le_mul_of_nonneg_right _ hp
    unfold P physicalPool
    rw [card_map]
    exact_mod_cast (card_filter_le _ _).trans (count v)
  refine (Witnessed.ofSpread P cover (physicalPool_fan emb candidates target fan)
    (fun _ => hp) hq hq1 cost h).mono ?_ (fun _ h => h) le_rfl
  exact biUnion_subset_iff_forall_subset.mpr fun _ _ => map_subset_map.mpr (subset_univ _)

/-- A certificate on physical locations of a larger computation. Different
surgeries can use dependent path restrictions and arbitrary correlated labels. -/
theorem witnessed {path : Ω → Finset Loc} (emb : Place m T ↪ Loc)
    {p : ℝ} (hp : 0 ≤ p) (small : p < threshold)
    (loc : Ω → Finset (Place m T)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (fun ω => Bad (loc ω))
      (clusterBound (Fintype.card (EffectiveSlot m T)) 10 (Time.distance m T)
        (effectiveRate p)) := by
  classical
  let eff := fun ω => (loc ω).biUnion reaches
  have hq : 0 ≤ effectiveRate p := Real.sqrt_nonneg _
  have h := Witnessed.ofCluster (path := eff) (E := fun ω => Bad (loc ω))
    (Function.Embedding.refl _) (Time.Detector.problem m T).adjGraph
    Time.Detector.degree_le (by decide) (by simp [Time.distance]) hq
    (by exact_mod_cast rate_lt_one hp small) eff (fun _ => by rw [map_refl])
    (fun _ => bad_cluster)
  refine witnessed_of_pools emb pool reaches pool_card reaches_card hp small ?_ h
  intro ω v hv
  obtain ⟨x, hx, hvx⟩ := mem_biUnion.mp hv
  exact ⟨x, mem_pool x v hvx, hvx, hloc ω (mem_map.mpr ⟨x, hx, rfl⟩)⟩

/-- The counting volume is on effective slots. The physical schedule itself
also uses only quadratically many locations per round, including waits. -/
theorem card_places_le (m T : ℕ) :
    Fintype.card (Place m T) ≤ 90 * (T + 1) * (m + 1) ^ 2 := by
  classical
  have sub : (univ : Finset (Slot m)) ⊆ incident univ := by
    intro l _
    have nt : (touch l).Nonempty := by
      rcases l with v|(⟨d,b|v⟩|v|r) <;> simp [touch, footprint]
    obtain ⟨w, hw⟩ := nt
    exact incident_of_touch _ l w (mem_univ _) hw
  have sites : Fintype.card (Site m) ≤ 6 * (m + 1) ^ 2 := by
    simp [Site, Check, Data, SurfaceMergeQubit, SurfaceMergeZCheck, SurfaceQubit,
      Fintype.card_sum, Fintype.card_prod]
    ring_nf
    omega
  have slots := (card_le_card sub).trans (incident_card _)
  rw [card_univ, card_univ] at slots
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ (slots.trans (Nat.mul_le_mul_left _ sites))).trans ?_
  exact le_of_eq (by ring)

open scoped Classical in
/-- Total weight of physical paths admitting at least one wrong branch. -/
noncomputable def failureMass (w : Finset (Place m T) → ℝ) : ℝ :=
  ∑ Φ with Bad Φ, w Φ

open scoped Classical in
/-- Finite-size bound under a local-stochastic law on physical locations. -/
theorem failureMass_le {w : Finset (Place m T) → ℝ} {p : ℝ}
    (hp : 0 ≤ p) (small : p < threshold) (noise : IsLocalStochastic w (fun _ => p)) :
    failureMass w ≤ clusterBound (Fintype.card (EffectiveSlot m T)) 10 (Time.distance m T)
      (effectiveRate p) := by
  classical
  have h := witnessed (path := id) (Function.Embedding.refl (Place m T)) hp small id
    (fun _ => by rw [map_refl])
  have law : fiberWeight id w = w := fiberWeight_id w
  exact Witnessed.prob_le noise.nonneg (by rwa [law]) h

/-- The weight of an incoming ZZ failure in a distance-d merge with d
rounds, in the uniform form used for composing surface-code gadgets. -/
theorem witnessed_uniform {path : Ω → Finset Loc} {d : ℕ} (hd : 1 ≤ d)
    (emb : Place (d - 1) (d - 1) ↪ Loc) {p : ℝ} (hp : 0 ≤ p) (small : p < threshold)
    (loc : Ω → Finset (Place (d - 1) (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    Witnessed path (fun _ => p) (univ.map emb) (fun ω => Bad (loc ω))
      (uniformBound 12 10 (effectiveRate p) d) := by
  obtain ⟨hdist, hcard⟩ := mergeZZ_card_le d hd
  have h := witnessed emb hp small loc hloc
  rw [hdist] at h
  exact h.mono subset_rfl (fun _ h => h) (clusterBound_le_uniform (by positivity) hcard
    (by decide) le_rfl hd le_rfl (Real.sqrt_nonneg _) (by exact_mod_cast rate_lt_one hp small))

theorem bound_tendsto_zero {roundIndex : ℕ → ℕ} {p c : ℝ} {d : ℕ}
    (hp : 0 ≤ p) (small : p < threshold)
    (long : ∀ n, n ≤ roundIndex n)
    (time : ∀ n, ((roundIndex n + 1 : ℕ) : ℝ) ≤ c * ((n + 1 : ℕ) : ℝ) ^ d) :
    Tendsto (fun n => clusterBound (Fintype.card (EffectiveSlot n (roundIndex n))) 10
      (Time.distance n (roundIndex n)) (effectiveRate p)) atTop (nhds 0) := by
  have dist (n : ℕ) : Time.distance n (roundIndex n) = n + 1 :=
    min_eq_left (by have := long n; omega)
  have hr : 2 * Real.exp 1 * ((10 : ℕ) : ℝ) * Real.sqrt (effectiveRate p) < 1 := by
    exact_mod_cast rate_lt_one hp small
  have hq0 : 0 ≤ effectiveRate p := Real.sqrt_nonneg _
  have hq : effectiveRate p < ((2 * Real.exp 1 * ((10 : ℕ) : ℝ)) ^ 2)⁻¹ :=
    ComposableFT.lt_inv_sq_of_two_mul_exp_mul_sqrt_lt_one (by decide) hq0 hr
  refine squeeze_zero
    (g := fun n => (Fintype.card (EffectiveSlot n (roundIndex n)) : ℝ) /
      (Real.exp 1 * ((10 : ℕ) : ℝ)) *
      (2 * Real.exp 1 * ((10 : ℕ) : ℝ) * Real.sqrt (effectiveRate p)) ^ (n + 1) /
      (1 - 2 * Real.exp 1 * ((10 : ℕ) : ℝ) * Real.sqrt (effectiveRate p)))
    (fun n => by
      have h1 := sub_pos.2 (ComposableFT.sq_mul_lt_one (by decide) hq)
      unfold clusterBound
      positivity)
    (fun n => by
      rw [dist n]
      exact ComposableFT.clusterBound_le_sqrt (by positivity) (by decide) (n + 1) hq0 hq) ?_
  apply AFT.tendsto_zero_of_poly_in_dist (Δ := 10) (A := 12 * c) (a := d + 2)
    (by decide) (by positivity) hr
    (fun _ => by positivity)
  · intro n
    calc
      _ ≤ 12 * ((roundIndex n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast Time.Detector.card_slots_le n (roundIndex n)
      _ ≤ 12 * (c * ((n + 1 : ℕ) : ℝ) ^ d) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
        gcongr
        exact time n
      _ = _ := by rw [pow_add]; ring
  · exact tendsto_add_atTop_nat 1

open scoped Classical in
/-- For at least distance many rounds and at most polynomially many, the
bad mass vanishes uniformly in the joint law of the physical fault path. -/
theorem physical_threshold {roundIndex : ℕ → ℕ} {p c ε : ℝ} {d : ℕ}
    (hp : 0 ≤ p) (small : p < threshold)
    (long : ∀ n, n ≤ roundIndex n)
    (time : ∀ n, ((roundIndex n + 1 : ℕ) : ℝ) ≤ c * ((n + 1 : ℕ) : ℝ) ^ d)
    (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ w : Finset (Place n (roundIndex n)) → ℝ,
      IsLocalStochastic w (fun _ => p) → failureMass w < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((bound_tendsto_zero hp small long time).eventually
    (gt_mem_nhds hε))
  exact ⟨N, fun n hn _ noise => (failureMass_le hp small noise).trans_lt (hN n hn)⟩

end LatticeSurgery.Seam.Parallel
