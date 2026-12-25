/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuitPathThreshold
import FTQCLean.FT.Counting.ToricSpacetimeAnisotropic

/-!
# Typed rates for the toric syndrome-extraction circuit: a weighted decoder

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7: the faults of the syndrome-extraction
circuit have different rates (DKLP's effective rates `p_single`, `p_hook`, `q_single`, `q_hook`),
and the decoder weighs each fault by its log-odds. `FTQCLean/FT/Counting/ToricCircuitPathThreshold`
proves the circuit-level path threshold for one rate and the minimum-location decoder. This file
allows a rate and an integer cost for every hardware location.

* `LabelledCycles.momentFactor`: the per-location moment factor
  `u(r, b, c) = (1 - r) / b ^ c + r b ^ c` of a location of rate `r` and cost `c` (DKLP §5.2:
  with `b ^ (2c) = (1 - r) / r` it is `2 √(r (1 - r))`).
* `LabelledCycles.sum_le_of_cycle_witness_sources`: **the generic weighted Peierls bound**, stated
  once. On a decoding graph whose links have sources among the locations, for local stochastic
  noise with rates `r` on the locations and costs `c`: if every bad fault set has a simple cycle
  of at least `ℓ` links, injective on sources, carrying at least half of its source cost on
  faulty locations, and the weighted walk sums decay at rate `ρ < 1`, then the bad event has
  probability at most `2 (∑ᵢ uᵢ gᵢ) ρ ^ (ℓ - 1) / (1 - ρ)`.
* `Toric.Extraction.DetectorGraph.exists_cycle_of_sectorFailure_weighted`: **the weighted
  half-weight witness.** A logical failure of a minimum-cost fit of one sector's record leaves a
  simple cycle of at least `L` links of the circuit detector graph, at distinct hardware
  locations, carrying at least half of its cost on actual faults.
* `Toric.Extraction.DetectorGraph.sectorFailureMass_le_weighted`: the weighted decoder fails with
  probability at most `(T + 1) L² ρ ^ L / (1 - ρ)` when, at every detector, the moment factors
  of the incident links sum to at most `ρ < 1`.
* `Toric.Extraction.DetectorGraph.sectorFailureMass_le_typed`: **typed rates.** With location
  kinds `κ`, rates at most `p k` and costs `c k` for the locations of kind `k`, and at most
  `d k` links of kind `k` at every detector, the bound holds with
  `ρ = ∑ₖ d k ((1 - p k) / b ^ (c k) + p k b ^ (c k))`. For DKLP's two kinds (single and hook
  faults) this is `ρ = d_s u_s + d_h u_h`. `sectorFailureMass_le_weighted_uniform` is the
  instance with one kind and the proved degree bound `60`.

**Scope restriction (typed degrees):** the number `d k` of links of each kind at a detector is a
hypothesis of `sectorFailureMass_le_typed`; only the untyped degree bound `60`
(`Toric.Extraction.DetectorGraph.degree_le`) is proved, and the cut argument of DKLP §7 bounding
the number of hook links along a polygon is not formalized. DKLP's region
`p_hook < 5 p_single² (p_single^(-1/2) - 10)` is therefore not derived. Each sector is decoded
from its own record. Documented in `docs/paper-gaps/dklp02_hook_mechanisms.tex`.
-/

open Finset

namespace LabelledCycles

variable {ι V Loc : Type*} [DecidableEq ι] [DecidableEq V]

/-- The moment factor of a location of rate `r` and integer cost `c` with base `b` (DKLP §5.2:
the factor `(1 - r) b ^ (-c) + r b ^ c` of the exponential moment of the cost carried by
faults; with `b ^ (2 c) = (1 - r) / r` it is `2 √(r (1 - r))`). -/
noncomputable def momentFactor (r b : ℝ) (c : ℕ) : ℝ := (1 - r) / b ^ c + r * b ^ c

/-- The moment factor increases with the rate (DKLP §6.3: the counting bound is monotone in the
error rates). -/
theorem momentFactor_mono {r r' b : ℝ} (c : ℕ) (hb : 1 ≤ b) (h : r ≤ r') :
    momentFactor r b c ≤ momentFactor r' b c := by
  have hB := one_le_pow₀ (n := c) hb
  have hB0 : 0 < b ^ c := by linarith
  have le : 1 / b ^ c ≤ b ^ c := by
    rw [div_le_iff₀ hB0]
    nlinarith
  have eq (x : ℝ) : momentFactor x b c = 1 / b ^ c + x * (b ^ c - 1 / b ^ c) := by
    unfold momentFactor
    field_simp
    ring
  rw [eq, eq]
  have : 0 ≤ b ^ c - 1 / b ^ c := by linarith
  nlinarith

/-- **The weighted Peierls bound with sources** (DKLP §5.2–5.3 with the weights of §4.2 and the
separate rates of §7). Let the links `ι` of a decoding graph with distinct ends have source
locations `src`, let the noise on the locations be local stochastic with rates `r`, and let the
locations have integer costs `c` and moment factors `uᵢ = momentFactor (r (src i)) b (c (src i))`
with `b ≥ 1`. If every bad fault set `F` has a simple cycle `C` of at least `ℓ ≥ 1` links, with
`src` injective on `C` and at least half of the cost of `src C` on `F`, and `g ≥ 1` certifies the
decay rate `ρ < 1` of the weighted walk sums, then the bad sets have weight at most
`2 (∑ᵢ uᵢ gᵢ) ρ ^ (ℓ - 1) / (1 - ρ)`. -/
theorem sum_le_of_cycle_witness_sources [Fintype ι] [Finite V] [Fintype Loc] [DecidableEq Loc]
    (ends : ι → V × V) (good : ∀ i, (ends i).1 ≠ (ends i).2) (src : ι → Loc)
    {w : Finset Loc → ℝ} {r : Loc → ℝ} (noise : IsLocalStochastic w r) (c : Loc → ℕ) {b : ℝ}
    (hb : 1 ≤ b) (g : ι → ℝ) (hg : ∀ i, 1 ≤ g i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (cert : ∀ j x, Incident ends j x →
      ∑ i ∈ univ.filter (fun i => Incident ends i x ∧ i ≠ j),
        momentFactor (r (src i)) b (c (src i)) * g i ≤
        ρ * g j)
    (bad : Finset Loc → Prop) [DecidablePred bad] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (witness : ∀ F, bad F → ∃ C : Finset ι, IsSimpleCycle ends C ∧ Set.InjOn src C ∧
      ℓ ≤ C.card ∧ labelCost c (C.image src) ≤ 2 * labelCost c (C.image src ∩ F)) :
    ∑ F with bad F, w F ≤
      2 * (∑ i, momentFactor (r (src i)) b (c (src i)) * g i) * ρ ^ (ℓ - 1) / (1 - ρ) := by
  classical
  let u : ι → ℝ := fun i => momentFactor (r (src i)) b (c (src i))
  have hu : ∀ i, 0 ≤ u i := fun i => factor_nonneg (noise.rate_nonneg _) hb
  let pre : Finset Loc → Finset ι := fun F => univ.filter fun i => src i ∈ F
  let w' : Finset ι → ℝ := fun G => ∑ F with pre F = G, w F
  let heavy : Finset ι → Finset ι → Prop := fun C G => Set.InjOn src C ∧
    labelCost (fun i => c (src i)) C ≤ 2 * labelCost (fun i => c (src i)) (C ∩ G)
  let bad' : Finset ι → Prop := fun G => ∃ C, IsSimpleCycle ends C ∧ ℓ ≤ C.card ∧ heavy C G
  have cost_image (C : Finset ι) (hC : Set.InjOn src C) :
      labelCost c (C.image src) = labelCost (fun i => c (src i)) C := by
    unfold labelCost
    rw [sum_image fun a ha b hb h => hC ha hb h]
  have inter_image (C : Finset ι) (F : Finset Loc) :
      C.image src ∩ F = (C ∩ pre F).image src := by
    ext l
    simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and, pre]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hl⟩
      exact ⟨i, ⟨hi, hl⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hl⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hl⟩
  have heavy_iff (C : Finset ι) (hC : Set.InjOn src C) (F : Finset Loc) :
      heavy C (pre F) ↔ labelCost c (C.image src) ≤ 2 * labelCost c (C.image src ∩ F) := by
    have hsub : Set.InjOn src (C ∩ pre F : Finset ι) :=
      hC.mono (coe_subset.mpr inter_subset_left)
    simp only [heavy, inter_image, cost_image C hC, cost_image _ hsub]
    exact ⟨fun h => h.2, fun h => ⟨hC, h⟩⟩
  have push (P : Finset ι → Prop) [DecidablePred P] :
      ∑ G with P G, w' G = ∑ F with P (pre F), w F := by
    simp only [w']
    rw [Finset.sum_fiberwise_eq_sum_filter]
    simp
  have hw' : ∀ G, 0 ≤ w' G := fun G => sum_nonneg fun F _ => noise.nonneg F
  calc ∑ F with bad F, w F ≤ ∑ F with bad' (pre F), w F := by
        refine sum_le_sum_of_subset_of_nonneg (fun F hF => mem_filter.mpr ⟨mem_univ _, ?_⟩)
          fun F _ _ => noise.nonneg F
        obtain ⟨C, cyc, inj, long, half⟩ := witness F (mem_filter.mp hF).2
        exact ⟨C, cyc, long, (heavy_iff C inj F).mpr half⟩
    _ = ∑ G with bad' G, w' G := (push bad').symm
    _ ≤ 2 * (∑ i ∈ univ, u i * g i) * ρ ^ (ℓ - 1) / (1 - ρ) := by
        refine sum_le_of_cycle_witness_weighted ends univ (fun i _ => good i) u g hu
          (fun i _ => hg i) hρ0 hρ (fun j _ x hx => cert j x hx) w' hw' bad' heavy hℓ
          (fun G ⟨C, cyc, long, hv⟩ => ⟨C, subset_univ C, cyc, long, hv⟩) fun C _ => ?_
        rw [push (heavy C)]
        by_cases inj : Set.InjOn src C
        · calc ∑ F with heavy C (pre F), w F
              = ∑ F with labelCost c (C.image src) ≤ 2 * labelCost c (C.image src ∩ F),
                  w F := by
                refine sum_congr (filter_congr fun F _ => heavy_iff C inj F) fun _ _ => rfl
            _ ≤ ∏ l ∈ C.image src, momentFactor (r l) b (c l) := sum_heavy_le noise c _ hb
            _ = ∏ i ∈ C, u i := prod_image fun a ha b hb h => inj ha hb h
        · have : (univ.filter fun F => heavy C (pre F)) = ∅ :=
            filter_eq_empty_iff.mpr fun F _ h => inj h.1
          rw [this, sum_empty]
          exact prod_nonneg fun i _ => hu i

end LabelledCycles

namespace Toric.Extraction.DetectorGraph

open DetectorCover SurfaceComputation LabelledCycles

variable {L T : ℕ}

/-! ### Weighted occupation -/

/-- The cost of the locations of `C` occupied by a fault assignment (DKLP §4.2, §7: the weight
of a fault history is the sum of the log-odds weights of its faulty locations). -/
def occupiedCost (c : ChargedLocation L T → ℕ) (A : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) : ℕ :=
  ∑ i ∈ C, if (A i).isSome then c i else 0

/-- The occupied cost is the cost of the occupied locations (DKLP §4.2). -/
theorem occupiedCost_eq_labelCost (c : ChargedLocation L T → ℕ) (A : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) :
    occupiedCost c A C = labelCost c (C ∩ occupiedSites A) := by
  unfold occupiedCost labelCost
  rw [← sum_filter]
  congr 1
  ext i
  simp [occupiedSites]

/-- **Weighted switch** (DKLP §5.2, the comparison of `E_min` with `E_min + C`). If switching `B`
to `A` on `C` does not lower the total cost of `B`, then on `C` the cost of `B` is at most that of
`A`. -/
theorem occupiedCost_le_of_switch (c : ChargedLocation L T → ℕ) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T))
    (h : occupiedCost c B univ ≤ occupiedCost c (switchAssignment A B C) univ) :
    occupiedCost c B C ≤ occupiedCost c A C := by
  classical
  have split (F : FaultAssignment L T) :
      occupiedCost c F univ = occupiedCost c F C + occupiedCost c F Cᶜ := by
    unfold occupiedCost
    exact (sum_add_sum_compl C _).symm
  have onC : occupiedCost c (switchAssignment A B C) C = occupiedCost c A C :=
    sum_congr rfl fun i hi => by simp [switchAssignment, hi]
  have offC : occupiedCost c (switchAssignment A B C) Cᶜ = occupiedCost c B Cᶜ :=
    sum_congr rfl fun i hi => by simp [switchAssignment, mem_compl.mp hi]
  rw [split B, split (switchAssignment A B C), onC, offC] at h
  omega

/-- **Weighted half-weight inequality** (DKLP §5.2: `w(C ∩ E) ≥ w(C) / 2`). On a set of locations
where `A` and `B` differ, and where `B` costs at most as much as `A`, at least half of the cost
is occupied by `A`. -/
theorem labelCost_le_of_occupiedCost (c : ChargedLocation L T → ℕ) (A B : FaultAssignment L T)
    (C : Finset (ChargedLocation L T)) (hdiff : ∀ i ∈ C, A i ≠ B i)
    (hm : occupiedCost c B C ≤ occupiedCost c A C) :
    labelCost c C ≤ 2 * occupiedCost c A C := by
  have cover : labelCost c C ≤ occupiedCost c A C + occupiedCost c B C := by
    unfold labelCost occupiedCost
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hd := hdiff i hi
    cases ha : A i <;> cases hb : B i <;> simp_all
  omega

/-- **Minimal circuit of a weighted fit** (DKLP §5.2 and §7, with location costs). If a
minimum-cost fit `B` of the sector-`s` record of `A` has a different logical label, there is a
detector circuit of at least `L` distinct locations with a nonzero logical shift, every location
of which is a two-endpoint link, and at least half of whose cost is occupied by `A`. -/
theorem exists_minimal_circuit_weighted (s : Sector) (hL : 2 ≤ L) (A B : FaultAssignment L T)
    (c : ChargedLocation L T → ℕ) (fit : sectorRecord s hL A = sectorRecord s hL B)
    (minimum : ∀ F, sectorRecord s hL F = sectorRecord s hL B →
      occupiedCost c B univ ≤ occupiedCost c F univ)
    (bad : s.logicalLabel (origin hL) (s.component (evolved (assignedRounds A) 1)) ≠
      s.logicalLabel (origin hL) (s.component (evolved (assignedRounds B) 1))) :
    ∃ C : Finset (ChargedLocation L T), IsDetectorCircuit (discrepancy s hL A B) C ∧
      logicalShift s hL A B C ≠ 0 ∧
      (∀ i ∈ C, ∃ u v, u ≠ v ∧ discrepancy s hL A B i = incidence u v) ∧
      L ≤ C.card ∧ labelCost c C ≤ 2 * occupiedCost c A C := by
  classical
  let col := discrepancy s hL A B
  let shift := logicalShift s hL A B
  let sets := univ.filter fun C : Finset (ChargedLocation L T) =>
    (∑ i ∈ C, col i) = 0 ∧ shift C ≠ 0
  have total : ∑ i, col i = 0 := by
    simp only [col, discrepancy, sum_add_distrib]
    change sectorRecord s hL A + sectorRecord s hL B = 0
    rw [fit, F2.vec_add_self]
  have nonzero : shift univ ≠ 0 := by
    rw [show shift univ = _ from total_shift s hL A B]
    intro hz
    apply bad
    have cancel (a : F2 × F2) : a + a = 0 := Prod.ext (F2.add_self _) (F2.add_self _)
    exact add_right_cancel (hz.trans (cancel _).symm)
  obtain ⟨C, mem, least⟩ := sets.exists_min_image Finset.card
    ⟨univ, mem_filter.mpr ⟨mem_univ _, total, nonzero⟩⟩
  obtain ⟨closed, logical⟩ := (mem_filter.mp mem).2
  have large := length_of_bad s hL A B C closed logical
  have nonempty := Finset.card_pos.mp (show 0 < C.card by omega)
  have smaller (K : Finset (ChargedLocation L T)) (lt : K.card < C.card)
      (hc : ∑ i ∈ K, col i = 0) : shift K = 0 := by
    by_contra hn
    exact (Nat.not_le_of_lt lt) (least K (mem_filter.mpr ⟨mem_univ _, hc, hn⟩))
  have minimal (K : Finset (ChargedLocation L T)) (sub : K ⊂ C) (ne : K.Nonempty)
      (hc : ∑ i ∈ K, col i = 0) : False := by
    have trivial := smaller K (card_lt_card sub) hc
    have rest := sum_sdiff (f := col) sub.subset
    rw [hc, add_zero, closed] at rest
    have fewer : (C \ K).card < C.card := by
      rw [card_sdiff_of_subset sub.subset]
      have := ne.card_pos
      omega
    have empty := smaller _ fewer rest
    have both := split_shift s hL A B sub.subset
    change shift (C \ K) + shift K = shift C at both
    exact logical (by simpa only [empty, trivial, zero_add] using both.symm)
  have nz (i) (hi : i ∈ C) : col i ≠ 0 := by
    have sub : {i} ⊂ C := Finset.ssubset_iff_subset_ne.mpr
      ⟨singleton_subset_iff.mpr hi, fun eq => by rw [← eq, card_singleton] at large; omega⟩
    simpa only [sum_singleton] using minimal {i} sub (singleton_nonempty _)
  have diff (i) (hi : i ∈ C) : A i ≠ B i := by
    intro eq
    exact nz i hi (by simp [col, discrepancy, eq, F2.vec_add_self])
  exact ⟨C, ⟨nonempty, closed, minimal⟩, logical,
    fun i hi => (discrepancy_endpoints s hL A B i).resolve_left (nz i hi), large,
    labelCost_le_of_occupiedCost c A B C diff
      (occupiedCost_le_of_switch c A B C (minimum _ (switch_closed s hL A B C closed)))⟩

/-- **The weighted detector map of the extraction circuit** (DKLP §5.2 and §7). If a
minimum-cost fit `B` of the sector-`s` record of `A` has a different logical label, the circuit
detector graph has a simple cycle of at least `L` links at distinct hardware locations, at least
half of whose cost lies on locations occupied by `A`. -/
theorem exists_cycle_of_sectorFailure_weighted (s : Sector) (hL : 2 ≤ L)
    (A B : FaultAssignment L T) (c : ChargedLocation L T → ℕ)
    (fit : sectorRecord s hL A = sectorRecord s hL B)
    (minimum : ∀ F, sectorRecord s hL F = sectorRecord s hL B →
      occupiedCost c B univ ≤ occupiedCost c F univ)
    (bad : s.logicalLabel (origin hL) (s.component (evolved (assignedRounds A) 1)) ≠
      s.logicalLabel (origin hL) (s.component (evolved (assignedRounds B) 1))) :
    ∃ C : Finset (Lab hL T), IsSimpleCycle (labEnds hL) C ∧
      Set.InjOn (labSource s) (C : Set (Lab hL T)) ∧ L ≤ C.card ∧
      labelCost c (C.image (labSource s)) ≤
        2 * labelCost c (C.image (labSource s) ∩ occupiedSites A) := by
  classical
  obtain ⟨C, circ, -, edges, large, half⟩ :=
    exists_minimal_circuit_weighted s hL A B c fit minimum bad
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
      edgeMark (labEnds hL) a = discrepancy s hL A B (labSource s a) := by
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
      ∑ a ∈ K, edgeMark (labEnds hL) a = ∑ i ∈ K.image (labSource s), discrepancy s hL A B i := by
    rw [sum_image (fun a ha b hb h => inj (hK ha) (hK hb) h)]
    exact sum_congr rfl fun a ha => markC a (hK ha)
  have himg : C'.image (labSource s) = C := by
    ext i
    constructor
    · intro hi
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      exact srcC a ha
    · intro hi
      refine mem_image.mpr ⟨visLab s hL A B ⟨i, nz i hi⟩, ?_, labSource_visLab ..⟩
      exact mem_map.mpr ⟨⟨i, nz i hi⟩, mem_subtype.mpr hi, rfl⟩
  have even : ∑ a ∈ C', edgeMark (labEnds hL) a = 0 := by
    rw [sumC' C' (subset_refl _), himg]
    exact circ.2.1
  have ne' : C'.Nonempty := by
    rw [← card_pos, hcard]
    omega
  obtain ⟨K, sub, kne, cyc, closed⟩ := exists_cycle (labEnds hL) C' ne'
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
  refine ⟨C', cyc, inj, hcard ▸ large, ?_⟩
  rw [himg, ← occupiedCost_eq_labelCost]
  exact half

/-! ### The weighted threshold -/

/-- The number of star detectors of `T + 1` rounds (DKLP §4.2: one detector per site and
round). -/
theorem card_detector : Fintype.card (Detector L T) = (T + 1) * L ^ 2 := by
  simp [Detector, Site, pow_two]

/-- **Circuit-level weighted threshold** (DKLP §5.2–5.3 and §7, with location rates and costs).
Labelled histories `A ω` with weights `w ω` whose occupied hardware locations follow a local
stochastic law with rates `r`, and a sector-wise minimum-cost fit `B ω` (integer costs `c`) of
the same sector-`s` record. If, at every detector, the moment factors
`momentFactor (r i) b (c i)` (`b ≥ 1`) of the sources of the incident links sum to at most
`ρ < 1`, the logical failure mass is at most `(T + 1) L² ρ ^ L / (1 - ρ)`. -/
theorem sectorFailureMass_le_weighted (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω))
    (c : ChargedLocation L T → ℕ)
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupiedCost c (B ω) univ ≤ occupiedCost c F univ)
    {r : ChargedLocation L T → ℝ} (noise : IsLocalStochastic (supportLaw A w) r) {b : ℝ}
    (hb : 1 ≤ b) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (cert : ∀ v : Detector L T,
      ∑ a ∈ univ.filter (fun a : Lab hL T => LabelledCycles.Incident (labEnds hL) a v),
      momentFactor (r (labSource s a)) b (c (labSource s a)) ≤ ρ) :
    sectorFailureMass s hL A B w ≤ (T + 1) * L ^ 2 * ρ ^ L / (1 - ρ) := by
  classical
  let u : Lab hL T → ℝ := fun a => momentFactor (r (labSource s a)) b (c (labSource s a))
  have hu : ∀ a, 0 ≤ u a := fun a => factor_nonneg (noise.rate_nonneg _) hb
  let label (F : FaultAssignment L T) :=
    s.logicalLabel (origin hL) (s.component (evolved (assignedRounds F) 1))
  let badS : Finset (ChargedLocation L T) → Prop := fun S => ∃ C : Finset (Lab hL T),
    IsSimpleCycle (labEnds hL) C ∧ Set.InjOn (labSource s) (C : Set (Lab hL T)) ∧ L ≤ C.card ∧
      labelCost c (C.image (labSource s)) ≤ 2 * labelCost c (C.image (labSource s) ∩ S)
  have bound := sum_le_of_cycle_witness_sources (labEnds hL) (fun a => (labEnds_spec hL a).1)
    (labSource s) noise c hb (fun _ => 1) (fun _ => le_rfl) hρ0 hρ
    (fun j x _ => by
      simp only [mul_one]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => hu a)
        (cert x)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩)
    badS (ℓ := L) (by omega) fun S h => h
  have hsum : ∑ a, u a ≤ (T + 1) * L ^ 2 * ρ / 2 := by
    have hs := sum_sum_incident (labEnds (T := T) hL) univ
      (fun a _ => (labEnds_spec hL a).1) u
    have hle : ∑ x : Detector L T,
        ∑ a ∈ univ.filter (fun a => LabelledCycles.Incident (labEnds hL) a x), u a ≤
        ∑ _x : Detector L T, ρ := sum_le_sum fun x _ => cert x
    rw [hs, sum_const, card_univ, card_detector, nsmul_eq_mul] at hle
    push_cast at hle
    linarith
  have hden : 0 < 1 - ρ := by linarith
  calc sectorFailureMass s hL A B w
      ≤ ∑ ω with badS (occupiedSites (A ω)), w ω := by
        unfold sectorFailureMass
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => mem_filter.mpr ⟨mem_univ _, ?_⟩)
          fun ω _ _ => hw ω
        exact exists_cycle_of_sectorFailure_weighted s hL (A ω) (B ω) c (fit ω) (minimum ω)
          (mem_filter.mp hω).2
    _ = ∑ S with badS S, supportLaw A w S := by
        unfold supportLaw
        rw [Finset.sum_fiberwise_eq_sum_filter]
        simp
    _ ≤ 2 * (∑ a, u a * 1) * ρ ^ (L - 1) / (1 - ρ) := bound
    _ ≤ 2 * ((T + 1) * L ^ 2 * ρ / 2) * ρ ^ (L - 1) / (1 - ρ) := by
        simp only [mul_one]
        gcongr
    _ = (T + 1) * L ^ 2 * ρ ^ L / (1 - ρ) := by
        obtain ⟨L', hL'⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
        rw [hL', Nat.add_sub_cancel, pow_succ]
        ring

/-- **Typed rates** (DKLP §7: separate rates for single and hook faults). Let every hardware
location have a kind `κ i ∈ K`, rate at most `p k` and cost `cost k` for kind `k`, and let at
most `d k` links of the circuit detector graph whose source has kind `k` meet any one detector.
A sector-wise minimum-cost fit then fails with probability at most `(T + 1) L² ρ ^ L / (1 - ρ)`
for `ρ = ∑ₖ d k ((1 - p k) / b ^ (cost k) + p k b ^ (cost k)) < 1`.

**Scope restriction (typed degrees):** the typed degree bounds `d` are a hypothesis; only the
untyped degree bound `60` of the circuit detector graph is proved (`degree_le`). Documented in
`docs/paper-gaps/dklp02_hook_mechanisms.tex`. -/
theorem sectorFailureMass_le_typed (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω))
    {K : Type*} [Fintype K] [DecidableEq K] (κ : ChargedLocation L T → K) (cost : K → ℕ)
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupiedCost (fun i => cost (κ i)) (B ω) univ ≤ occupiedCost (fun i => cost (κ i)) F univ)
    {r : ChargedLocation L T → ℝ} (noise : IsLocalStochastic (supportLaw A w) r) (p : K → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hrate : ∀ i, r i ≤ p (κ i)) (d : K → ℕ)
    (hdeg : ∀ (v : Detector L T) (k : K), (univ.filter fun a : Lab hL T =>
      LabelledCycles.Incident (labEnds hL) a v ∧ κ (labSource s a) = k).card ≤ d k)
    {b : ℝ} (hb : 1 ≤ b)
    (hρ : ∑ k, d k * momentFactor (p k) b (cost k) < 1) :
    sectorFailureMass s hL A B w ≤
      (T + 1) * L ^ 2 * (∑ k, d k * momentFactor (p k) b (cost k)) ^ L /
        (1 - ∑ k, d k * momentFactor (p k) b (cost k)) := by
  classical
  have hm (k : K) : 0 ≤ momentFactor (p k) b (cost k) := factor_nonneg (hp k) hb
  refine sectorFailureMass_le_weighted s hL A B w hw fit _ minimum noise hb
    (sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hm k)) hρ fun v => ?_
  rw [← sum_fiberwise (univ.filter fun a : Lab hL T => LabelledCycles.Incident (labEnds hL) a v)
    (fun a => κ (labSource s a))]
  refine sum_le_sum fun k _ => ?_
  rw [filter_filter]
  calc ∑ a ∈ univ.filter (fun a : Lab hL T =>
          LabelledCycles.Incident (labEnds hL) a v ∧ κ (labSource s a) = k),
        momentFactor (r (labSource s a)) b (cost (κ (labSource s a)))
      ≤ ∑ _a ∈ univ.filter (fun a : Lab hL T =>
          LabelledCycles.Incident (labEnds hL) a v ∧ κ (labSource s a) = k),
          momentFactor (p k) b (cost k) := by
        refine sum_le_sum fun a ha => ?_
        rw [(mem_filter.mp ha).2.2]
        exact (mem_filter.mp ha).2.2 ▸ momentFactor_mono _ hb (hrate _)
    _ ≤ d k * momentFactor (p k) b (cost k) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg v k) (hm k)

/-- **Uniform instance** (DKLP §5.3 and §7 with one kind of location): with all rates at most `p`,
one integer cost `c₀`, and the proved degree bound `60` of the circuit detector graph, a
sector-wise minimum-cost fit fails with probability at most `(T + 1) L² ρ ^ L / (1 - ρ)` for
`ρ = 60 ((1 - p) / b ^ c₀ + p b ^ c₀) < 1`; with `b ^ (2 c₀) ≈ (1 - p) / p` this is
`ρ ≈ 120 √(p (1 - p))`. -/
theorem sectorFailureMass_le_weighted_uniform (s : Sector) (hL : 2 ≤ L) {Ω : Type*} [Fintype Ω]
    (A B : Ω → FaultAssignment L T) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (fit : ∀ ω, sectorRecord s hL (A ω) = sectorRecord s hL (B ω)) (c₀ : ℕ)
    (minimum : ∀ ω F, sectorRecord s hL F = sectorRecord s hL (B ω) →
      occupiedCost (fun _ => c₀) (B ω) univ ≤ occupiedCost (fun _ => c₀) F univ)
    {r : ChargedLocation L T → ℝ} (noise : IsLocalStochastic (supportLaw A w) r) {p : ℝ}
    (hp : 0 ≤ p) (hrate : ∀ i, r i ≤ p) {b : ℝ} (hb : 1 ≤ b)
    (hρ : 60 * momentFactor p b c₀ < 1) :
    sectorFailureMass s hL A B w ≤
      (T + 1) * L ^ 2 * (60 * momentFactor p b c₀) ^ L / (1 - 60 * momentFactor p b c₀) := by
  classical
  have h := sectorFailureMass_le_typed s hL A B w hw fit (K := Unit) (fun _ => ())
    (fun _ => c₀) minimum noise (fun _ => p) (fun _ => hp) hrate (fun _ => 60)
    (fun v _ => by
      refine le_trans (card_le_card fun a ha => ?_) (degreeIn_labEnds_le hL v)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩)
    hb (by simpa using hρ)
  simpa using h

end Toric.Extraction.DetectorGraph
