/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricSpacetimePeierls
import FTQCLean.FT.Counting.CyclePeierls

/-!
# Polygon witnesses on the toric spacetime lattice

Each fault location of the repeated toric readout is a link of the spacetime lattice
between two detectors: a data fault joins two neighbouring sites of one time slice, a
readout flip joins one site in two consecutive slices. The detector record of a set of
links is the mod-two sum of the endpoint marks (`chainBoundary_ofSet_apply`). Every detector
meets at most six links, and at most four spatial links (`degreeIn_le_six`,
`degreeIn_spatialLinks_le_four`).

If minimum-weight decoding fails, the closed chain `E + E_min` contains a simple cycle
(a self-avoiding polygon, with parallel links at side length two allowed) that winds around
the torus, has at least `L` spatial links, and carries at least half of its weight on the
actual faults (`exists_polygon_of_decode`). This is the witness of Dennis–Kitaev–Landahl–
Preskill, arXiv:quant-ph/0110143, §5.2, eqs. (e_m_ineq1)–(e_ineq) (the TeX source numbers
equations by label only), together with their reduction of a nontrivial closed walk to a
self-avoiding polygon.

**Local fix (half-weight inequality, cycles only):** DKLP §5.2 state the half-weight
inequality for "any connected path, whether or not closed"; it holds for closed sets inside
`E + E_min`, which is all the threshold argument uses. Documented in
`docs/paper-gaps/dklp02_polygon_witness.tex`.
-/

open Finset Matrix
open scoped symmDiff

namespace Toric.Spacetime

variable {L T : ℕ}

/-- The two detectors joined by a fault location. A horizontal data edge `(a, b)` joins the
sites `(a, b)` and `(a - 1, b)`, a vertical one joins `(a, b)` and `(a, b + 1)`, both in the
slice of their round, and a readout flip joins one site in consecutive slices. -/
def linkEnds : Location L T → (Fin (T + 1) × Site L) × (Fin (T + 1) × Site L)
  | .inl (t, .inl (a, b)) => ((t.castSucc, (a, b)), (t.castSucc, ((finRotate L).symm a, b)))
  | .inl (t, .inr (a, b)) => ((t.castSucc, (a, b)), (t.castSucc, (a, finRotate L b)))
  | .inr (t, w) => ((t.castSucc, w), (t.succ, w))

private theorem rotate_ne (hL : 2 ≤ L) (i : Fin L) : finRotate L i ≠ i := by
  intro heq
  have := i.neZero
  have h := congrArg Fin.val heq
  rw [finRotate_apply] at h
  simp only [Fin.val_add] at h
  have h1 : ((1 : Fin L) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1] at h
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at h
    omega

/-- Every link has two distinct ends. -/
theorem linkEnds_ne (hL : 2 ≤ L) (i : Location L T) : (linkEnds i).1 ≠ (linkEnds i).2 := by
  rcases i with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩
  · intro h
    have h' : a = (finRotate L).symm a := congrArg (fun x => x.2.1) h
    exact rotate_ne hL a (by rw [h', Equiv.apply_symm_apply, ← h'])
  · intro h
    have h' : b = finRotate L b := congrArg (fun x => x.2.2) h
    exact rotate_ne hL b h'.symm
  · intro h
    exact (Fin.castSucc_lt_succ (i := t)).ne (congrArg Prod.fst h)

private theorem hgpHX_eq (hL : 2 ≤ L) (v : Site L) (q : Edge L) :
    hgpHX (ringRepCheck L hL) (ringRepCheck L hL) v q = boundary (Pi.single q 1) v := by
  rw [← checks_mulVec_eq_boundary hL, mulVec_single_one, col_apply]

/-- The restricted check matrix is the endpoint incidence of the links. -/
theorem checkMatrix_eq_edgeMark (hL : 2 ≤ L) (x : Fin (T + 1) × Site L) (i : Location L T) :
    checkMatrix hL T x i = LabelledCycles.edgeMark linkEnds i x := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨k, v⟩ := x
  rcases i with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩
  · rw [checkMatrix_data, hgpHX_eq]
    by_cases hk : k = t.castSucc
    · subst hk
      simp [linkEnds, LabelledCycles.edgeMark, EndpointPairing.mark, boundary, Pi.single_apply,
        Prod.ext_iff, eq_sub_iff_add_eq]
    · simp [linkEnds, LabelledCycles.edgeMark, EndpointPairing.mark, hk]
  · rw [checkMatrix_data, hgpHX_eq]
    by_cases hk : k = t.castSucc
    · subst hk
      simp [linkEnds, LabelledCycles.edgeMark, EndpointPairing.mark, boundary, Pi.single_apply,
        Prod.ext_iff, sub_eq_iff_eq_add]
    · simp [linkEnds, LabelledCycles.edgeMark, EndpointPairing.mark, hk]
  · rw [checkMatrix_readout]
    simp [linkEnds, LabelledCycles.edgeMark, EndpointPairing.mark, Pi.single_apply, Prod.ext_iff,
      ite_and]

/-- The detector record of a set of links is the sum of their endpoint marks. -/
theorem chainBoundary_ofSet_apply (hL : 2 ≤ L) (S : Finset (Location L T)) (k : Fin (T + 1))
    (v : Site L) :
    chainBoundary (ofSet S) k v = (∑ i ∈ S, LabelledCycles.edgeMark linkEnds i) (k, v) := by
  classical
  rw [← checkMatrix_mulVec hL, faultVector_ofSet, Finset.sum_apply]
  simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero,
    checkMatrix_eq_edgeMark hL]
  rw [Finset.sum_ite_mem, univ_inter]

/-- A set of links is closed exactly when every detector meets an even number of them. -/
theorem chainBoundary_ofSet_eq_zero_iff (hL : 2 ≤ L) (S : Finset (Location L T)) :
    chainBoundary (ofSet S) = 0 ↔ ∑ i ∈ S, LabelledCycles.edgeMark linkEnds i = 0 := by
  constructor
  · intro h
    funext ⟨k, v⟩
    rw [← chainBoundary_ofSet_apply hL, h]
    rfl
  · intro h
    funext k v
    rw [chainBoundary_ofSet_apply hL, h]
    rfl

/-- Every detector of the spacetime lattice meets at most six links (DKLP §5.3: degree
`2d = 6` of the cubic lattice). -/
theorem degreeIn_le_six (hL : 2 ≤ L) (x : Fin (T + 1) × Site L) :
    LabelledCycles.degreeIn linkEnds (univ : Finset (Location L T)) x ≤ 6 := by
  have h := checkMatrix_rowWeight (T := T) hL x
  unfold hammingNorm at h
  unfold LabelledCycles.degreeIn
  convert h using 2
  ext i
  simp only [mem_filter, mem_univ, true_and,
    LabelledCycles.incident_iff_edgeMark_ne_zero linkEnds i (linkEnds_ne hL i)]
  rw [← checkMatrix_eq_edgeMark hL]
  rfl

/-- The spatial links: data faults, as opposed to readout flips. -/
def spatialLinks : Finset (Location L T) := univ.filter fun i => i.isLeft

/-- Every detector meets at most four spatial links (DKLP §5.3: degree `2d = 4` of the
square lattice of one slice). -/
theorem degreeIn_spatialLinks_le_four (hL : 2 ≤ L) (x : Fin (T + 1) × Site L) :
    LabelledCycles.degreeIn linkEnds (spatialLinks (L := L) (T := T)) x ≤ 4 := by
  obtain ⟨k, v⟩ := x
  have h := rowWeightLe_hgpHX_ringRepCheck L hL v
  unfold hammingNorm at h
  refine le_trans ?_ h
  let f : Location L T → Edge L := Sum.elim Prod.snd fun p => .inl p.2
  apply card_le_card_of_injOn f
  · rintro (⟨t, q⟩ | ⟨t, w⟩) hi
    · simp only [coe_filter, spatialLinks, mem_filter, mem_univ,
        true_and] at hi
      have hne := (LabelledCycles.incident_iff_edgeMark_ne_zero linkEnds _
        (linkEnds_ne hL _) _).mp hi.2
      rw [← checkMatrix_eq_edgeMark hL, checkMatrix_data] at hne
      simp only [coe_filter, mem_univ, true_and, f, Sum.elim_inl]
      split_ifs at hne
      · exact hne
      · exact absurd rfl hne
    · simp [spatialLinks] at hi
  · rintro (⟨t, q⟩ | ⟨t, w⟩) hi (⟨t', q'⟩ | ⟨t', w'⟩) hi' heq
    · simp only [coe_filter, spatialLinks, mem_filter, mem_univ,
        true_and] at hi hi'
      have hne := (LabelledCycles.incident_iff_edgeMark_ne_zero linkEnds _
        (linkEnds_ne hL _) _).mp hi.2
      have hne' := (LabelledCycles.incident_iff_edgeMark_ne_zero linkEnds _
        (linkEnds_ne hL _) _).mp hi'.2
      rw [← checkMatrix_eq_edgeMark hL, checkMatrix_data] at hne hne'
      simp only [f, Sum.elim_inl] at heq
      subst heq
      split_ifs at hne hne' with h1 h2
      · rw [Fin.castSucc_inj.mp (h1.symm.trans h2)]
      all_goals exact absurd rfl ‹_›
    all_goals simp [spatialLinks] at hi hi'

private theorem indicator_union {A B : Finset (Location L T)} (h : Disjoint A B)
    (i : Location L T) : F2.indicator (A ∪ B) i = F2.indicator A i + F2.indicator B i := by
  by_cases ha : i ∈ A
  · have hb : i ∉ B := disjoint_left.mp h ha
    simp [ha, hb]
  · by_cases hb : i ∈ B <;> simp [ha, hb]

/-- The projected winding of a set of links is additive over disjoint sets. -/
theorem winding_project_union (cut : Site L) {A B : Finset (Location L T)}
    (h : Disjoint A B) :
    winding cut (project (ofSet (A ∪ B))) =
      winding cut (project (ofSet A)) + winding cut (project (ofSet B)) := by
  rw [← map_add]
  congr 1
  funext q
  simp only [project, ofSet, Finset.sum_apply, Pi.add_apply, ← sum_add_distrib,
    indicator_union h]

/-- **Polygon witness** (DKLP §5.2). If minimum-weight decoding fails, the discrepancy
`E + E_min` contains a simple cycle of links that is closed, winds around the torus, has
at least `L` spatial links, and has at least half of its weight on the actual faults. -/
theorem exists_polygon_of_decode (hL : 2 ≤ L) (cut : Site L) (h v : ℕ) {f c : History L T}
    (hc : decode h v (chainBoundary f) = some c)
    (fail : project f + project c ∉ (toricCode L hL).C_Z) :
    ∃ C ⊆ F2.support (faultVector f) ∆ F2.support (faultVector c),
      LabelledCycles.IsSimpleCycle linkEnds C ∧ chainBoundary (ofSet C) = 0 ∧
      winding cut (project (ofSet C)) ≠ 0 ∧ L ≤ setCost 1 0 C ∧
      setCost h v C ≤ 2 * setCost h v (C ∩ F2.support (faultVector f)) := by
  obtain ⟨S, hS, closed, logical, _, _⟩ := exists_witness_of_failure hL cut h v hc fail
  obtain ⟨C, sub, cyc, even, wind⟩ := LabelledCycles.exists_isSimpleCycle_of_additive linkEnds
    (fun C => winding cut (project (ofSet C))) (fun _ _ => winding_project_union cut) S
    (fun i _ => linkEnds_ne hL i) ((chainBoundary_ofSet_eq_zero_iff hL S).mp closed) logical
  have closedC := (chainBoundary_ofSet_eq_zero_iff hL C).mpr even
  exact ⟨C, sub.trans hS, cyc, closedC, wind, spatial_length_of_winding hL cut closedC wind,
    (decode_half_weight hL h v hc (sub.trans hS) closedC).2⟩

/-- The polygon witness for a fault set `F` on which the decoder's logical flag fails. -/
theorem exists_polygon_of_logicalFailure (hL : 2 ≤ L) (cut : Site L) (h v : ℕ)
    {F : Finset (Location L T)} (bad : logicalFailure cut h v F) :
    ∃ C, LabelledCycles.IsSimpleCycle linkEnds C ∧ chainBoundary (ofSet C) = 0 ∧
      winding cut (project (ofSet C)) ≠ 0 ∧ L ≤ setCost 1 0 C ∧
      setCost h v C ≤ 2 * setCost h v (C ∩ F) := by
  cases hc : decode h v (chainBoundary (ofSet F)) with
  | none => simp [logicalFailure, hc] at bad
  | some c =>
    have mismatch : winding cut (project (ofSet F)) ≠ winding cut (project c) := by
      simpa [logicalFailure, hc] using bad
    have fail := mt (recovery_iff hL cut (decode_spec hL hc).1.symm).mp mismatch
    obtain ⟨C, _, cyc, closed, wind, long, heavy⟩ := exists_polygon_of_decode hL cut h v hc fail
    simp only [faultVector_ofSet, F2.support_indicator] at heavy
    exact ⟨C, cyc, closed, wind, long, heavy⟩

/-- A spatial cost counts at most the number of links. -/
theorem setCost_one_zero_le_card (S : Finset (Location L T)) : setCost 1 0 S ≤ S.card := by
  calc
    _ ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => by cases i <;> simp [edgeCost]
    _ = _ := by simp

/-- The spacetime lattice has `3 T L²` links. -/
theorem card_location : Fintype.card (Location L T) = 3 * T * L ^ 2 := by
  simp [Location, Edge, Site, Fintype.card_prod]
  ring

/-- Non-backtracking walks of length `n + 1` from a fixed detector number at most
`6 · 5 ^ n` (DKLP §5.3, `n(ℓ) ≤ 2d (2d - 1)^(ℓ - 1)` with `d = 3`). -/
theorem card_walks_le (hL : 2 ≤ L) (x : Fin (T + 1) × Site L) (n : ℕ) :
    (LabelledCycles.walks linkEnds (univ : Finset (Location L T)) (n + 1) x none).card ≤
      6 * 5 ^ n :=
  (LabelledCycles.card_walks_none (degreeIn_le_six hL) n x).trans
    (Nat.mul_le_mul_right _ (degreeIn_le_six hL x))

/-- **Polygon count** (DKLP §5.3, the bound `n_SAP(ℓ) ≤ 2d (2d - 1)^(ℓ - 1)` summed over
the starting sites, as in eq. (saw_prob)). Simple cycles of `n + 1` links of the spacetime
lattice number at most `6 T L² · 5 ^ n`: each is a non-backtracking walk with distinct links
from one of its ends, and the degrees sum to `2 · 3 T L²`. -/
theorem card_polygons_le (hL : 2 ≤ L) (𝒞 : Finset (Finset (Location L T)))
    (h𝒞 : ∀ C ∈ 𝒞, LabelledCycles.IsSimpleCycle linkEnds C) (n : ℕ) :
    (𝒞.filter fun C => C.card = n + 1).card ≤ 6 * T * L ^ 2 * 5 ^ n := by
  classical
  let W := (univ : Finset (Fin (T + 1) × Site L)).sigma fun x =>
    LabelledCycles.walks linkEnds (univ : Finset (Location L T)) (n + 1) x none
  have sub : 𝒞.filter (fun C => C.card = n + 1) ⊆ W.image fun j => j.2.toFinset := by
    intro C hC
    obtain ⟨hC, hn⟩ := mem_filter.mp hC
    obtain ⟨x, l, hl, _, hlC⟩ := LabelledCycles.exists_walk_of_isSimpleCycle (h𝒞 C hC)
      (subset_univ C)
    rw [hn] at hl
    exact mem_image.mpr ⟨⟨x, l⟩, mem_sigma.mpr ⟨mem_univ _, hl⟩, hlC⟩
  calc _ ≤ (W.image fun j => j.2.toFinset).card := card_le_card sub
    _ ≤ W.card := card_image_le
    _ = ∑ x, (LabelledCycles.walks linkEnds univ (n + 1) x none).card := card_sigma _ _
    _ ≤ ∑ x, LabelledCycles.degreeIn linkEnds (univ : Finset (Location L T)) x * 5 ^ n :=
        sum_le_sum fun x _ => LabelledCycles.card_walks_none (degreeIn_le_six hL) n x
    _ = 2 * (univ : Finset (Location L T)).card * 5 ^ n := by
        rw [← sum_mul, LabelledCycles.sum_degreeIn linkEnds _ fun i _ => linkEnds_ne hL i]
    _ = 6 * T * L ^ 2 * 5 ^ n := by
        rw [card_univ, card_location]
        ring

end Toric.Spacetime
