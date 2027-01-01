/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.RelativeCyclePeierls
import FTQCLean.FT.Counting.ToricCircuit.MatchingThreshold
import FTQCLean.FT.Counting.Toric.SpacetimePolygon
import FTQCLean.FT.Surface.Universal.Computation

/-!
# The path threshold of the toric syndrome-extraction circuit

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7: with the syndrome measured by the
four-layer CNOT circuit (`Toric.Extraction`, order E-N-S-W), a single fault of a preparation,
a CNOT, a readout or a storage step flips the records of at most two detectors. Faults that
propagate through later CNOTs give *hooks* (two data errors from one ancilla fault) and
*diagonal* detector pairs (one endpoint in each of two consecutive rounds at different sites);
neither is a link of the phenomenological spacetime lattice of DKLP §5.

The decoding graph used here is therefore the circuit's own detector multigraph: its vertices
are the star detectors `Detector L T` (rounds `0, …, T`, the last one perfect), and its links
are the pairs `⟨i, e⟩` of a charged hardware location `i` and a nonzero two-endpoint detector
word `e` produced by some single Pauli fault at `i` (`DetectorGraph.LocalEdge`). Hooks and
diagonal pairs are links of this graph, and the library's stencil computation gives degree at
most `60` (`DetectorGraph.degree_le`, `face_degree_le` for the face sector).

* `SurfaceComputation.Witnessed.ofWalkSetsInjOn`: **the generic statement.** In a decoding
  graph of degree at most `D + 1`, let each link have one source location, and let every
  failing run leave a relative polygon of at least `ℓ` links with distinct sources, at least
  half of them at faulty locations. Then the failure is witnessed with weight
  `walkBound |S| D ℓ p = 2 |S| / D · (2 D √p) ^ ℓ / (1 - 2 D √p)` under local stochastic noise of
  rate `p` on the locations.
* `DetectorGraph.exists_walkSet_of_sectorFailure`: **the detector map.** A logical failure of a
  minimum-location fit of one sector's record leaves a simple cycle of at least `L` links of
  the circuit detector graph, at distinct hardware locations, at least half of them faulty.
* `DetectorGraph.sectorFailureMass_le_path`: **the circuit-level threshold.** Under local
  stochastic noise of rate `p` on the hardware locations (Pauli labels arbitrary and
  correlated), the sector-wise minimum-location decoder fails with probability at most
  `(60/59) (T+1) L² (118 √p) ^ L / (1 - 118 √p)`; the threshold is `p < 118⁻² ≈ 7.2 × 10⁻⁵`.
  The cluster bound of the same decoder (`sectorFailureMass_le`, degree `180` of the overlap
  graph) needs `p < (360 e)⁻² ≈ 1.04 × 10⁻⁶`.

**Scope restriction (one rate for all locations, single sector):** DKLP §7 weigh single-link
and hook faults by separate effective rates `p_single`, `p_hook`, `q_single`, `q_hook` and
obtain `(p_s)_c > 1.7 × 10⁻⁴` by the binomial count of hook positions. Here every hardware
location has the same rate `p` and the hook geometry enters only through the degree `60`; the
bound is for one CSS sector decoded from its own record.
-/

open Finset

namespace SurfaceComputation

/-- The path weight `2 V / D · (2 D √p) ^ ℓ / (1 - 2 D √p)` of a decoding graph with `V` labels,
degree at most `D + 1` and distance `ℓ` (DKLP §5.3). -/
noncomputable def walkBound (V : ℝ) (D ℓ : ℕ) (p : ℝ) : ℝ :=
  2 * V / D * (D * (2 * Real.sqrt p)) ^ ℓ / (1 - D * (2 * Real.sqrt p))

/-- The half-faulty subsets of a fixed set `C` have weight at most `(2 √p) ^ |C|` (DKLP §5.2,
`Prob(H, V) ≤ 2^(H+V) p^((H+V)/2)` for local stochastic noise). -/
theorem sum_halfSubsets_le {S : Type*} [Fintype S] [DecidableEq S] (C : Finset S) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ F with F ⊆ C ∧ C.card ≤ 2 * F.card, p ^ F.card ≤ (2 * Real.sqrt p) ^ C.card := by
  have hs := Real.sqrt_nonneg p
  have hs1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  calc ∑ F with F ⊆ C ∧ C.card ≤ 2 * F.card, p ^ F.card
      ≤ ∑ F with F ⊆ C ∧ C.card ≤ 2 * F.card, Real.sqrt p ^ C.card := by
        refine sum_le_sum fun F hF => ?_
        have h2 : C.card ≤ 2 * F.card := by
          simp only [mem_filter] at hF
          exact hF.2.2
        calc p ^ F.card = Real.sqrt p ^ (2 * F.card) := by rw [pow_mul, Real.sq_sqrt hp]
          _ ≤ Real.sqrt p ^ C.card := pow_le_pow_of_le_one hs hs1 h2
    _ = (#(univ.filter fun F : Finset S => F ⊆ C ∧ C.card ≤ 2 * F.card) : ℝ) *
          Real.sqrt p ^ C.card := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ C.card * Real.sqrt p ^ C.card := by
        gcongr
        calc (#(univ.filter fun F : Finset S => F ⊆ C ∧ C.card ≤ 2 * F.card) : ℝ)
            ≤ #C.powerset := by
              have : (univ.filter fun F : Finset S => F ⊆ C ∧ C.card ≤ 2 * F.card) ⊆
                  C.powerset := fun F hF => by
                simp only [mem_filter] at hF
                exact mem_powerset.mpr hF.2.1
              exact_mod_cast card_le_card this
          _ = 2 ^ C.card := by rw [card_powerset]; push_cast; rfl
    _ = _ := (mul_pow _ _ _).symm

section Injective

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **Gadgets whose links have one source each** (DKLP §5.2–5.3 and §7). Let a decoding graph
`ends` on `S` have distinct ends and degree at most `D + 1`, and let each link `s` be caused by
the location `src s`. If every failing run has a relative polygon of at least `ℓ` links on
which `src` is injective, at least half of whose links have a faulty source, the failure is
witnessed under uniform rate `p` with weight `walkBound |S| D ℓ p`. -/
theorem Witnessed.ofWalkSetsInjOn {S V : Type*} [Fintype S] [DecidableEq S] [Finite V]
    [DecidableEq V] [DecidableEq Loc] (ends : S → V × V) (good : ∀ i, (ends i).1 ≠ (ends i).2)
    {D : ℕ} (hD : 1 ≤ D) (deg : ∀ x, LabelledCycles.degreeIn ends univ x ≤ D + 1)
    (src : S → Loc) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hr : D * (2 * Real.sqrt p) < 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {E : Ω → Prop}
    (hE : ∀ ω, E ω → ∃ C, LabelledCycles.IsWalkSet ends C ∧ Set.InjOn src C ∧ ℓ ≤ C.card ∧
      C.card ≤ 2 * (C.filter fun s => src s ∈ path ω).card) :
    Witnessed path (fun _ => p) (univ.image src) E (walkBound (Fintype.card S) D ℓ p) := by
  classical
  let H : BadFamily S := univ.filter fun U =>
    ∃ C, LabelledCycles.IsWalkSet ends C ∧ Set.InjOn src C ∧ ℓ ≤ C.card ∧ U ⊆ C ∧
      C.card ≤ 2 * U.card
  refine ⟨H.image fun U => U.image src, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨U, -, rfl⟩ := mem_image.mp hf
    exact image_subset_image (subset_univ U)
  · obtain ⟨C, walk, inj, long, half⟩ := hE ω hω
    refine ⟨(C.filter fun s => src s ∈ path ω).image src, mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_univ _, C, walk, inj, long, filter_subset _ _, half⟩), fun l hl => ?_⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hl
    exact (mem_filter.mp hs).2
  · have bound := LabelledCycles.sum_le_of_walk_witness ends univ hD deg (fun i _ => good i)
      (fun U => p ^ U.card) (fun U => by positivity) (fun U => U ∈ H)
      (fun C U => U ⊆ C ∧ C.card ≤ 2 * U.card) (u := 2 * Real.sqrt p) (by positivity) hr hℓ
      (fun U hU => by
        obtain ⟨C, walk, -, long, sub, half⟩ := (mem_filter.mp hU).2
        exact ⟨C, subset_univ C, walk, long, sub, half⟩)
      (fun C _ => sum_halfSubsets_le C hp hp1)
    have hH : (univ.filter fun U : Finset S => U ∈ H) = H := by ext; simp
    rw [hH, card_univ] at bound
    calc BadFamily.enumerator (H.image fun U => U.image src) (fun _ => p)
        ≤ ∑ U ∈ H, ∏ _l ∈ U.image src, p :=
          sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp
      _ = ∑ U ∈ H, p ^ U.card := sum_congr rfl fun U hU => by
          obtain ⟨C, -, inj, -, sub, -⟩ := (mem_filter.mp hU).2
          rw [prod_const, card_image_of_injOn (inj.mono (coe_subset.mpr sub))]
      _ ≤ _ := bound

end Injective

end SurfaceComputation

namespace Toric.Extraction.DetectorGraph

open DetectorCover SurfaceComputation

variable {L T : ℕ}

/-- The links of the circuit detector multigraph: a charged hardware location together with a
nonzero two-endpoint detector word of a single fault there (DKLP §7: data links, readout
links, hooks and diagonal pairs alike). -/
abbrev Lab (hL : 2 ≤ L) (T : ℕ) := (i : ChargedLocation L T) × LocalEdge hL i

noncomputable instance (hL : 2 ≤ L) : Fintype (Lab hL T) := Fintype.ofFinite _

noncomputable instance (hL : 2 ≤ L) : DecidableEq (Lab hL T) := Classical.decEq _

/-- A choice of the two (distinct) endpoints of a link. -/
noncomputable def labEnds (hL : 2 ≤ L) (a : Lab hL T) : Detector L T × Detector L T :=
  ((LocalEdge.endpoints a.2).choose, (LocalEdge.endpoints a.2).choose_spec.choose)

theorem labEnds_spec (hL : 2 ≤ L) (a : Lab hL T) :
    (labEnds hL a).1 ≠ (labEnds hL a).2 ∧ a.2.val = incidence (labEnds hL a).1 (labEnds hL a).2 :=
  (LocalEdge.endpoints a.2).choose_spec.choose_spec

theorem edgeMark_labEnds (hL : 2 ≤ L) (a : Lab hL T) :
    LabelledCycles.edgeMark (labEnds hL) a = a.2.val := by
  rw [(labEnds_spec hL a).2]
  rfl

/-- **Degree of the circuit detector graph** (from `degree_le`): at most `60` links at every
detector. -/
theorem degreeIn_labEnds_le (hL : 2 ≤ L) (v : Detector L T) :
    LabelledCycles.degreeIn (labEnds hL) univ v ≤ 60 := by
  classical
  have h : (univ.filter fun a => LabelledCycles.Incident (labEnds hL) a v) =
      univ.filter fun a : Lab hL T => a.2.val v ≠ 0 := by
    ext a
    simp only [mem_filter, mem_univ, true_and]
    rw [LabelledCycles.incident_iff_edgeMark_ne_zero _ _ (labEnds_spec hL a).1,
      edgeMark_labEnds]
  unfold LabelledCycles.degreeIn
  rw [h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact degree_le hL v

/-- The number of links of the circuit detector graph, by the handshake count. -/
theorem card_lab_le (hL : 2 ≤ L) : Fintype.card (Lab hL T) ≤ 30 * (T + 1) * L ^ 2 := by
  classical
  have hs := LabelledCycles.sum_degreeIn (labEnds (T := T) hL) univ
    fun a _ => (labEnds_spec hL a).1
  have hle : ∑ v, LabelledCycles.degreeIn (labEnds (T := T) hL) univ v ≤
      ∑ _v : Detector L T, 60 :=
    sum_le_sum fun v _ => degreeIn_labEnds_le hL v
  rw [hs, sum_const, card_univ, smul_eq_mul, card_univ] at hle
  have hd : Fintype.card (Detector L T) = (T + 1) * L ^ 2 := by
    simp [Detector, Site, pow_two]
  rw [hd] at hle
  nlinarith

/-- The source location of a link, in the labelling of sector `s` (the face sector is read
through the circuit duality `sectorLocation`). -/
def labSource {hL : 2 ≤ L} (s : Sector) (a : Lab hL T) : ChargedLocation L T :=
  (sectorLocation s).symm a.1

theorem exists_localEdge (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (i : ChargedLocation L T) (hn : discrepancy s hL A B i ≠ 0) :
    ∃ f : LocationLabel (sectorLocation s i),
      zSignature hL (sectorLocation s i).val.1 f.val = discrepancy s hL A B i := by
  obtain ⟨g, hg⟩ := discrepancy_label s hL A B i
  cases g with
  | none => exact absurd hg.symm hn
  | some f => exact ⟨f, hg⟩

/-- The link of a visible discrepancy slot. -/
noncomputable def visLab (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (i : {i : ChargedLocation L T // discrepancy s hL A B i ≠ 0}) : Lab hL T :=
  ⟨sectorLocation s i.val,
    ⟨discrepancy s hL A B i.val, i.property, exists_localEdge s hL A B i.val i.property⟩⟩

theorem labSource_visLab (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (i : {i : ChargedLocation L T // discrepancy s hL A B i ≠ 0}) :
    labSource s (visLab s hL A B i) = i.val := by
  simp [labSource, visLab]

theorem visLab_injective (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T) :
    Function.Injective (visLab s hL A B) := fun i j h => Subtype.ext (by
  have := congrArg (labSource s) h
  rwa [labSource_visLab, labSource_visLab] at this)

/-- **The detector map of the extraction circuit** (DKLP §5.2 and §7). If a minimum-location
fit `B` of the sector-`s` record of `A` has a different logical label, the circuit detector
graph has a relative polygon (a simple cycle) of at least `L` links at distinct hardware
locations, at least half of which are occupied by `A`. -/
theorem exists_walkSet_of_sectorFailure (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (fit : sectorRecord s hL A = sectorRecord s hL B)
    (minimum : ∀ F, sectorRecord s hL F = sectorRecord s hL B → occupied B univ ≤ occupied F univ)
    (bad : s.logicalLabel (origin hL) (s.component (evolved (assignedRounds A) 1)) ≠
      s.logicalLabel (origin hL) (s.component (evolved (assignedRounds B) 1))) :
    ∃ C : Finset (Lab hL T), LabelledCycles.IsWalkSet (labEnds hL) C ∧
      Set.InjOn (labSource s) (C : Set (Lab hL T)) ∧ L ≤ C.card ∧
      C.card ≤ 2 * (C.filter fun a => labSource s a ∈ occupiedSites A).card := by
  classical
  obtain ⟨C, circ, -, edges, large, half⟩ := exists_minimal_circuit s hL A B fit minimum bad
  have nz (i) (hi : i ∈ C) : discrepancy s hL A B i ≠ 0 := by
    obtain ⟨u, v, ne, eq⟩ := edges i hi
    intro z
    have h := congrFun (eq.symm.trans z) u
    simp [incidence, ne] at h
  let P := fun i => discrepancy s hL A B i ≠ 0
  let vis : {i // P i} ↪ Lab hL T := ⟨visLab s hL A B, visLab_injective s hL A B⟩
  let C' := (C.subtype P).map vis
  have mem' (a) (ha : a ∈ C') : ∃ i : {i // P i}, i.val ∈ C ∧ visLab s hL A B i = a := by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    exact ⟨i, mem_subtype.mp hi, rfl⟩
  have srcC (a) (ha : a ∈ C') : labSource s a ∈ C := by
    obtain ⟨i, hi, rfl⟩ := mem' a ha
    rwa [labSource_visLab]
  have markC (a) (ha : a ∈ C') :
      LabelledCycles.edgeMark (labEnds hL) a = discrepancy s hL A B (labSource s a) := by
    obtain ⟨i, -, rfl⟩ := mem' a ha
    rw [edgeMark_labEnds, labSource_visLab]
    rfl
  have inj : Set.InjOn (labSource s) (C' : Set (Lab hL T)) := by
    intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem' a ha
    obtain ⟨j, -, rfl⟩ := mem' b hb
    rw [labSource_visLab, labSource_visLab] at hab
    rw [Subtype.ext hab]
  have hcard : C'.card = C.card := by
    rw [card_map, card_subtype, filter_true_of_mem nz]
  have sumC' (K : Finset (Lab hL T)) (hK : K ⊆ C') :
      ∑ a ∈ K, LabelledCycles.edgeMark (labEnds hL) a =
        ∑ i ∈ K.image (labSource s), discrepancy s hL A B i := by
    rw [sum_image (fun a ha b hb h => inj (hK ha) (hK hb) h)]
    exact sum_congr rfl fun a ha => markC a (hK ha)
  have even : ∑ a ∈ C', LabelledCycles.edgeMark (labEnds hL) a = 0 := by
    rw [sumC' C' (subset_refl _)]
    have himg : C'.image (labSource s) = C := by
      ext i
      constructor
      · intro hi
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
        exact srcC a ha
      · intro hi
        refine mem_image.mpr ⟨visLab s hL A B ⟨i, nz i hi⟩, ?_, labSource_visLab ..⟩
        exact mem_map.mpr ⟨⟨i, nz i hi⟩, mem_subtype.mpr hi, rfl⟩
    rw [himg]
    exact circ.2.1
  have ne' : C'.Nonempty := by
    rw [← card_pos, hcard]
    omega
  obtain ⟨K, sub, kne, cyc, closed⟩ := LabelledCycles.exists_cycle (labEnds hL) C' ne'
    (fun a _ => (labEnds_spec hL a).1) even
  have himgK : K.image (labSource s) = C := by
    by_contra hne
    have hsub : K.image (labSource s) ⊆ C := fun i hi => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact srcC a (sub ha)
    apply circ.2.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) (kne.image _)
    rw [← sumC' K sub]
    exact closed
  have hK : K = C' := by
    refine eq_of_subset_of_card_le sub ?_
    rw [hcard, ← himgK]
    exact card_image_le
  rw [hK] at cyc
  refine ⟨C', LabelledCycles.isWalkSet_of_isSimpleCycle cyc, inj, hcard ▸ large, ?_⟩
  have hocc : C ∩ occupiedSites A ⊆
      (C'.filter fun a => labSource s a ∈ occupiedSites A).image (labSource s) := by
    intro i hi
    obtain ⟨hiC, hiA⟩ := mem_inter.mp hi
    refine mem_image.mpr ⟨visLab s hL A B ⟨i, nz i hiC⟩, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_map.mpr ⟨⟨i, nz i hiC⟩, mem_subtype.mpr hiC, rfl⟩
    · rwa [labSource_visLab]
    · exact labSource_visLab ..
  have := (card_le_card hocc).trans card_image_le
  rw [occupied_inter] at this
  rw [hcard]
  omega

/-- **Circuit-level path bound** (DKLP §5.2–5.3 and §7). Labelled histories `A ω` with weights
`w ω` whose occupied hardware locations follow a local stochastic law of rate `p`, and a
sector-wise minimum-location fit `B ω` of the same sector-`s` record: the logical failure mass
is at most `walkBound |Lab| 59 L p`. -/
theorem sectorFailureMass_le_walkBound (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω))
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupied (B ω) univ ≤ occupied F univ) {p : ℝ}
    (noise : IsLocalStochastic (supportLaw A w) (fun _ => p)) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 59 * (2 * Real.sqrt p) < 1) :
    sectorFailureMass s hL A B w ≤ walkBound (Fintype.card (Lab hL T)) 59 L p := by
  classical
  let label (F : FaultAssignment L T) :=
    s.logicalLabel (origin hL) (s.component (evolved (assignedRounds F) 1))
  have wit := Witnessed.ofWalkSetsInjOn (path := fun ω => occupiedSites (A ω)) (labEnds hL)
    (fun a => (labEnds_spec hL a).1) (D := 59) (by norm_num) (fun x => degreeIn_labEnds_le hL x)
    (labSource s) hp hp1 (by exact_mod_cast hr) (ℓ := L) (by omega)
    (E := fun ω => label (A ω) ≠ label (B ω))
    (fun ω bad => exists_walkSet_of_sectorFailure s hL _ _ (fit ω) (minimum ω) bad)
  have := Witnessed.prob_le hw noise wit
  unfold sectorFailureMass
  convert this

/-- **The threshold of the toric syndrome-extraction circuit** (DKLP §7, with the path count
of §5.3). For local stochastic noise of rate `p` on the charged hardware locations of `T`
rounds of the four-layer extraction circuit followed by a perfect readout, with arbitrary
(correlated) Pauli labels, a sector-wise minimum-location decoder fails with probability at most
`(60/59) (T+1) L² (118 √p) ^ L / (1 - 118 √p)`; the threshold condition is `118 √p < 1`, i.e.
`p < 1/13924 ≈ 7.2 × 10⁻⁵`. -/
theorem sectorFailureMass_le_path (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω))
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupied (B ω) univ ≤ occupied F univ) {p : ℝ}
    (noise : IsLocalStochastic (supportLaw A w) (fun _ => p)) (hp : 0 ≤ p)
    (hr : 118 * Real.sqrt p < 1) :
    sectorFailureMass s hL A B w ≤
      60 / 59 * (T + 1) * L ^ 2 * (118 * Real.sqrt p) ^ L / (1 - 118 * Real.sqrt p) := by
  have hs := Real.sqrt_nonneg p
  have hp1 : p ≤ 1 := by
    have h1 : Real.sqrt p ≤ 1 := by linarith
    nlinarith [Real.sq_sqrt hp]
  refine (sectorFailureMass_le_walkBound s hL A B w hw fit minimum noise hp hp1
    (by linarith)).trans ?_
  unfold walkBound
  have hV : (Fintype.card (Lab hL T) : ℝ) ≤ 30 * (T + 1) * L ^ 2 := by
    exact_mod_cast card_lab_le hL
  have hden : 0 < 1 - (59 : ℕ) * (2 * Real.sqrt p) := by push_cast; linarith
  have hq : (59 : ℕ) * (2 * Real.sqrt p) = 118 * Real.sqrt p := by push_cast; ring
  rw [hq] at hden ⊢
  have hpow : 0 ≤ (118 * Real.sqrt p) ^ L := by positivity
  rw [div_le_div_iff_of_pos_right hden]
  have : 2 * (Fintype.card (Lab hL T) : ℝ) / (59 : ℕ) ≤ 60 / 59 * (T + 1) * L ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  exact mul_le_mul_of_nonneg_right this hpow

/-- **Asymptotic form.** For polynomially many extraction rounds `T n ≤ c (n + 2) ^ d` on the
torus of size `n + 2` and a fixed rate with `118 √p < 1`, the sector-wise minimum-location
decoder of the extraction circuit fails with probability tending to zero, uniformly over its tie
choices and the (correlated) Pauli labels. -/
theorem sectorFailureMass_tendsto_zero_path (s : Sector) {T : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, Fintype (Ω n)] (A B : ∀ n, Ω n → FaultAssignment (n + 2) (T n))
    (w : ∀ n, Ω n → ℝ) (hw : ∀ n ω, 0 ≤ w n ω)
    (fit : ∀ n ω, sectorRecord s (by omega) (A n ω) = sectorRecord s (by omega) (B n ω))
    (minimum : ∀ n ω F, sectorRecord s (by omega) F = sectorRecord s (by omega) (B n ω) →
      occupied (B n ω) univ ≤ occupied F univ) {p : ℝ} (hp : 0 ≤ p)
    (noise : ∀ n, IsLocalStochastic (supportLaw (A n) (w n)) (fun _ => p))
    (small : 118 * Real.sqrt p < 1) {c : ℝ} {d : ℕ}
    (time : ∀ n, (T n : ℝ) ≤ c * ((n + 2 : ℕ) : ℝ) ^ d) :
    Filter.Tendsto (fun n => sectorFailureMass s (L := n + 2) (by omega) (A n) (B n) (w n))
      Filter.atTop (nhds 0) := by
  have hr0 : 0 ≤ 118 * Real.sqrt p := by positivity
  have hc : 0 ≤ c := by
    have h := time 0
    have hpos : (0 : ℝ) < ((0 + 2 : ℕ) : ℝ) ^ d := by positivity
    by_contra hneg
    have hneg : c < 0 := lt_of_not_ge hneg
    nlinarith [(T 0).cast_nonneg (α := ℝ)]
  let V : ℕ → ℝ := fun n => Real.exp 1 * (60 / 59 * ((T n : ℝ) + 1) * ((n + 2 : ℕ) : ℝ) ^ 2)
  have hlim := AFT.tendsto_zero_of_poly_in_dist (Δ := 1) (A := Real.exp 1 * (60 / 59) * (c + 1))
    (a := d + 2) (V := V) (d_eff := fun n => n + 2) le_rfl hr0 small
    (fun n => by positivity) (fun n => by
      have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ d := one_le_pow₀ (by norm_cast; omega)
      have hT : (T n : ℝ) + 1 ≤ (c + 1) * ((n + 2 : ℕ) : ℝ) ^ d := by
        nlinarith [time n]
      have he := Real.exp_pos 1
      have hsq : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
      calc V n = Real.exp 1 * (60 / 59) * (((T n : ℝ) + 1) * ((n + 2 : ℕ) : ℝ) ^ 2) := by
            simp only [V]; ring
        _ ≤ Real.exp 1 * (60 / 59) * ((c + 1) * ((n + 2 : ℕ) : ℝ) ^ d *
            ((n + 2 : ℕ) : ℝ) ^ 2) := by gcongr
        _ = _ := by rw [pow_add]; ring)
    (Filter.tendsto_add_atTop_nat 2)
  have heq : ∀ n, V n / (Real.exp 1 * ((1 : ℕ) : ℝ)) * (118 * Real.sqrt p) ^ (n + 2) /
      (1 - 118 * Real.sqrt p) = 60 / 59 * ((T n : ℝ) + 1) * ((n + 2 : ℕ) : ℝ) ^ 2 *
        (118 * Real.sqrt p) ^ (n + 2) / (1 - 118 * Real.sqrt p) := fun n => by
    simp only [V, Nat.cast_one, mul_one]
    rw [mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']
  simp only [heq] at hlim
  refine squeeze_zero (fun n => Finset.sum_nonneg fun ω _ => hw n ω) (fun n => ?_) hlim
  exact sectorFailureMass_le_path s (by omega) (A n) (B n) (w n) (hw n) (fit n) (minimum n)
    (noise n) hp small

end Toric.Extraction.DetectorGraph
