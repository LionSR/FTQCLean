/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PermutationCat.Memory
import FTQCLean.FT.Decoding.SyndromeTransfer.LocalStochasticLaw

/-!
# Coherent pairs across repeated noisy extraction

Put both sector decoders on a common spacetime graph. For a pair of histories
with the same physical record, mark the two fault sets and the two chosen
explanations. Each decoder can charge its support to either history on any
union of active components. Together they can therefore charge their union to
the combined fault count, without charging an individual data fault twice.

If an amplitude contributes a logical discrepancy, a component carries at
least the CSS distance in paired faults. The complex-weight counting argument
of `SyndromeTransfer` can now be used on this actual measurement record.
-/

open Finset Equiv SimpleGraph PermutationCat.Syndrome
open GadgetRecords (links degree_links)

namespace PermutationCat.Quantum

noncomputable section

variable {J K Q V : Type} {r T : ℕ}

/-- The other decoder orders its gadgets with the two check banks exchanged. -/
def mirror : Node J K Q T ≃ Node K J Q T :=
  Equiv.prodCongr (Equiv.refl _) exchange

variable [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]

section Banks

variable {F : Finset (Site J K Q V r T)}

omit [Fintype J] [Fintype K] [Fintype Q] [DecidableEq J] [DecidableEq K]
  [DecidableEq Q] [DecidableEq V] in
theorem mem_bank {i : Node J K Q T} {l : Site J K Q V r T} :
    l ∈ bank i ↔ l.1 = i := by
  rcases l with ⟨j,l⟩
  constructor
  · intro h
    obtain ⟨_,_,he⟩ := mem_map.mp h
    exact congrArg Prod.fst he.symm
  · intro h
    change j = i at h
    subst j
    exact mem_map.mpr ⟨l,mem_univ _,rfl⟩

omit [Fintype J] [Fintype K] [Fintype Q] in
theorem bank_opposite (i : Node J K Q T) (F : Finset (Site J K Q V r T)) :
    bank (mirror i) ∩ opposite F = (bank i ∩ F).map swapSites.toEmbedding := by
  ext l
  obtain ⟨m, rfl⟩ := swapSites.surjective l
  simp only [mem_inter, mem_bank, opposite, mem_map_equiv, Equiv.symm_apply_apply]
  change mirror m.1 = mirror i ∧ m ∈ F ↔ _
  rw [Equiv.apply_eq_iff_eq]

/-- Exposed gadgets on the spacetime graph. -/
def exposed (F : Finset (Site J K Q V r T)) : Finset (Node J K Q T) :=
  univ.filter fun i => (bank i ∩ F).Nonempty

/-- Physical fault count, with multiplicities within each gadget. -/
def tally (F : Finset (Site J K Q V r T)) (S : Finset (Node J K Q T)) : ℕ :=
  ∑ i ∈ S, #(bank i ∩ F)

end Banks

namespace Design

variable {C : CSSCode Q} (D : Design C J K V r)
  {o : Record J K V r T} {s : J ⊕ K → F2}

def graph (T : ℕ) : SimpleGraph (Node J K Q T) :=
  links (incidence D.A D.B false) ⊔ (links (incidence D.B D.A true)).comap mirror

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
theorem graph_x ⦃i j : Node J K Q T⦄ (h : (links (incidence D.A D.B false)).Adj i j) :
    (D.graph T).Adj i j := Or.inl h

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
theorem graph_z ⦃i j : Node K J Q T⦄ (h : (links (incidence D.B D.A true)).Adj i j) :
    (D.graph T).Adj (mirror.symm i) (mirror.symm j) := by
  right
  change (links (incidence D.B D.A true)).Adj (mirror (mirror.symm i)) (mirror (mirror.symm j))
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] in
/-- A uniform bound independent of block length and time horizon. -/
theorem degree_graph [DecidableRel (D.graph T).Adj] {w c : ℕ}
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ k, hammingNorm (D.B k) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (i : Node J K Q T) : #((D.graph T).neighborFinset i) ≤ 2 * degree w w c c := by
  classical
  let X := links (incidence (T := T) D.A D.B false)
  let Z := links (incidence (T := T) D.B D.A true)
  have hsub : (D.graph T).neighborFinset i ⊆ X.neighborFinset i ∪
      (Z.neighborFinset (mirror i)).map mirror.symm.toEmbedding := by
    intro j hj
    rw [mem_neighborFinset] at hj
    rw [mem_union, mem_neighborFinset, mem_map_equiv, mem_neighborFinset]
    exact hj
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_map, two_mul]
  have hx (j k) : D.B k ⬝ᵥ D.A j = 0 := congrFun (D.x_safe j).1 k
  have hz (k j) : D.A j ⬝ᵥ D.B k = 0 := congrFun (D.z_safe k).1 j
  exact Nat.add_le_add
    (degree_links (incidence_row hwB hcA hx false) (incidence_col hwA hcB hx false) i)
    (degree_links (incidence_row hwA hcB hz true) (incidence_col hwB hcA hz true) (mirror i))

/-- Both decoder decisions are functions of the actual transcript. -/
def report (o : Record J K V r T) (s : J ⊕ K → F2) : Finset (Node J K Q T) :=
  (model D.hp D.x_safe D.a false o.x).selected (Equiv.refl _) (differences o.mz (s ∘ Sum.inr)) ∪
    (model D.hp D.z_safe D.b true o.z).selected mirror.symm (differences o.mx (s ∘ Sum.inl))

variable {F F' : Finset (Site J K Q V r T)} {S U : Finset (Node J K Q T)}

private theorem exposure_z (o : Record J K V r T) (F : Finset (Site J K Q V r T)) :
    (model D.hp D.z_safe D.b true o.z).exposed mirror.symm (opposite F) = exposed F := by
  unfold GadgetRecords.exposed exposed
  exact filter_congr fun i _ => by
    change (bank (mirror i) ∩ opposite F).Nonempty ↔ _
    rw [bank_opposite, Finset.map_nonempty]

omit [Fintype K] in
private theorem tally_z (o : Record J K V r T) (F : Finset (Site J K Q V r T))
    (S : Finset (Node J K Q T)) :
    (model D.hp D.z_safe D.b true o.z).load mirror.symm (opposite F) S = tally F S := by
  refine sum_congr rfl fun i _ => ?_
  change #(bank (mirror i) ∩ opposite F) = _
  rw [bank_opposite, card_map]

/-- Use the first trajectory to pay for the first decoder and the
second trajectory to pay for the second. They may use the same charges. -/
theorem report_le (h : D.Possible o s F) (h' : D.Possible o s F')
    (he : exposed F ⊆ S) (he' : exposed F' ⊆ S)
    (hs : D.report o s ⊆ S) (hu : (D.graph T).IsComponentUnion S U) :
    #(U ∩ D.report o s) ≤ tally F U + tally F' U := by
  have hx := (model D.hp D.x_safe D.a false o.x).selected_le
    (model_local _ _ _ _ _) (e := Equiv.refl _) D.graph_x h.1 he (subset_union_left.trans hs) hu
  have hz := (model D.hp D.z_safe D.b true o.z).selected_le
    (model_local _ _ _ _ _) (e := mirror.symm) D.graph_z h'.2
    (by rw [D.exposure_z]; exact he') (subset_union_right.trans hs) hu
  rw [D.tally_z] at hz
  rw [report, inter_union_distrib_left]
  exact (card_union_le _ _).trans (Nat.add_le_add hx hz)

/-- The paired exponent is the CSS distance, with no union over all
possible records or logical observables. -/
theorem costly {d : ℕ} (hd : C.toStabCode.DistGE d)
    (h : D.Mismatch o s F) (h' : D.Possible o s F')
    (he : exposed F ⊆ S) (he' : exposed F' ⊆ S) (hs : D.report o s ⊆ S) :
    ∃ U ∈ (D.graph T).componentsIn S, d ≤ tally F U + tally F' U := by
  obtain ⟨hx,hz⟩ := CSSCode.distGE_toStabCode_iff.mp hd
  rcases h with h|h
  · exact (model D.hp D.x_safe D.a false o.x).paired_distance (model_local _ _ _ _ _)
      (e := Equiv.refl _) D.graph_x ((C.distGE_xDistProblem_iff D.hB d).mpr hx)
      h h'.1 he he' (subset_union_left.trans hs)
  · obtain ⟨U,hu,hle⟩ := (model D.hp D.z_safe D.b true o.z).paired_distance
      (model_local _ _ _ _ _) (e := mirror.symm) D.graph_z
      ((C.distGE_zDistProblem_iff D.hA d).mpr hz)
      h h'.2 (S := S) (by rw [D.exposure_z]; exact he) (by rw [D.exposure_z]; exact he')
      (subset_union_right.trans hs)
    rw [D.tally_z, D.tally_z] at hle
    exact ⟨U,hu,hle⟩

end Design

section Locations

variable {L Ω : Type} [Fintype L] [DecidableEq L] (mark : L → Site J K Q V r T)

/-- Arbitrary fine-grained physical locations, each assigned to one
gadget and one charge within it. Several locations can share a charge. -/
def near (i : Node J K Q T) : Finset L := univ.filter fun l => (mark l).1 = i

omit [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [DecidableEq V] [DecidableEq L] in
theorem mem_near {i : Node J K Q T} {l : L} : l ∈ near mark i ↔ (mark l).1 = i := by
  simp [near]

omit [Fintype J] [Fintype K] [Fintype Q] in
private theorem exposes (F : Finset L) (i : Node J K Q T) :
    bank i ∩ F.image mark ⊆ (near mark i ∩ F).image mark := by
  intro l hl
  obtain ⟨hb,hf⟩ := mem_inter.mp hl
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨j,mem_inter.mpr ⟨(mem_near _).mpr (mem_bank.mp hb), hj⟩,rfl⟩

variable {C : CSSCode Q} (D : Design C J K V r) (f g : Ω → Finset L)
  (o : Ω → Record J K V r T) (s : Ω → J ⊕ K → F2)

/-- The graph sees the faults on both sides of a common observed outcome.
The two copies of the *same* elementary location count separately. -/
def reportPaths (dec : Ω → Finset (Node J K Q T)) :
    SyndromeTransfer.Paths Ω (L ⊕ L) (Node J K Q T) where
  touch i := (near mark i).disjSum (near mark i)
  faults ω := (f ω).disjSum (g ω)
  report := dec

def Design.paths : SyndromeTransfer.Paths Ω (L ⊕ L) (Node J K Q T) :=
  reportPaths mark f g (fun ω => D.report (o ω) (s ω))

variable (dec : Ω → Finset (Node J K Q T))

private theorem active_contains (ω : Ω) :
    exposed ((f ω).image mark) ⊆ (reportPaths mark f g dec).active ω ∧
    exposed ((g ω).image mark) ⊆ (reportPaths mark f g dec).active ω ∧
    dec ω ⊆ (reportPaths mark f g dec).active ω := by
  refine ⟨?_,?_, fun i hi => (SyndromeTransfer.Paths.mem_active _).mpr (Or.inl hi)⟩
  · intro i hi
    obtain ⟨_,hh⟩ := mem_filter.mp hi
    obtain ⟨l,hl⟩ := hh
    obtain ⟨j,hj,_⟩ := mem_image.mp (exposes mark _ _ hl)
    obtain ⟨h1,h2⟩ := mem_inter.mp hj
    exact (SyndromeTransfer.Paths.mem_active _).mpr (Or.inr ⟨.inl j,
      mem_inter.mpr ⟨inl_mem_disjSum.mpr h1, inl_mem_disjSum.mpr h2⟩⟩)
  · intro i hi
    obtain ⟨_,hh⟩ := mem_filter.mp hi
    obtain ⟨l,hl⟩ := hh
    obtain ⟨j,hj,_⟩ := mem_image.mp (exposes mark _ _ hl)
    obtain ⟨h1,h2⟩ := mem_inter.mp hj
    exact (SyndromeTransfer.Paths.mem_active _).mpr (Or.inr ⟨.inr j,
      mem_inter.mpr ⟨inr_mem_disjSum.mpr h1, inr_mem_disjSum.mpr h2⟩⟩)

omit [Fintype J] [Fintype K] [Fintype Q] in
theorem tally_le_cost (ω : Ω) (S : Finset (Node J K Q T)) :
    tally ((f ω).image mark) S + tally ((g ω).image mark) S ≤
      (reportPaths mark f g dec).cost ω S := by
  rw [tally, tally, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : (reportPaths mark f g dec).touch i ∩ (reportPaths mark f g dec).faults ω =
      (near mark i ∩ f ω).disjSum (near mark i ∩ g ω) := by
    ext (l | l) <;> simp [reportPaths]
  rw [he, card_disjSum]
  exact Nat.add_le_add ((card_le_card (exposes mark (f ω) i)).trans card_image_le)
    ((card_le_card (exposes mark (g ω) i)).trans card_image_le)

theorem Design.tally_le_cost (ω : Ω) (S : Finset (Node J K Q T)) :
    tally ((f ω).image mark) S + tally ((g ω).image mark) S ≤ (D.paths mark f g o s).cost ω S :=
  PermutationCat.Quantum.tally_le_cost mark f g _ ω S

variable [Fintype Ω] {w c k d : ℕ} {η u z b : ℝ} {weight : Ω → ℂ}

/-- Cost and locality for paired, complex-weighted paths. A nonzero
weight must be compatible with both records, even on failed paths. -/
theorem Design.bounds [DecidableRel (D.graph T).Adj]
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hk : ∀ i, #(near mark i) ≤ k)
    (hn : (D.paths mark f g o s).CylinderBound weight η)
    (hl : ∀ ω, weight ω ≠ 0 → D.Possible (o ω) (s ω) ((f ω).image mark) ∧
      D.Possible (o ω) (s ω) ((g ω).image mark)) :
    (D.paths mark f g o s).Bounds (D.graph T) weight (2 * degree w w c c) (2 * k) 1 1 η where
  degree := D.degree_graph hwA hwB hcA hcB
  size i := by
    rw [Design.paths, reportPaths, card_disjSum, two_mul]
    exact Nat.add_le_add (hk i) (hk i)
  spread := by
    rintro (l | l) <;>
      simp only [Design.paths, reportPaths, inl_mem_disjSum, inr_mem_disjSum, mem_near]
    all_goals
      exact card_le_one.mpr fun _ hi _ hj => (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  noise := hn
  local_min ω hω S hS := by
    obtain ⟨h1,h2,h3⟩ := active_contains mark f g (fun w => D.report (o w) (s w)) ω
    obtain ⟨hx,hz⟩ := hl ω hω
    rw [one_mul]
    exact (D.report_le hx hz h1 h2 h3 hS).trans (D.tally_le_cost mark f g o s ω S)

/-- An amplitude budget for a common graph of maximum degree `Δ` and
at most `k` elementary locations per vertex on each side. -/
def pairBudget (Δ k : ℕ) (u b : ℝ) : ℝ :=
  b * (u * (1 - u) ^ Δ / (1 + b) ^ (2 * k)) ^ 2

theorem pairBudget_pos (Δ k : ℕ) (hu : 0 < u) (hu' : u < 1) (hb : 0 < b) :
    0 < pairBudget Δ k u b := by
  have h := sub_pos.mpr hu'
  unfold pairBudget
  positivity

/-- **Summing coherent discrepancies at distance exponent `d`.**
The noise bound concerns exact fault patterns on a chosen neighborhood,
after summing over its complement. It need not hold for the absolute
values of individual paths. -/
theorem Design.paired_bound (hd : C.toStabCode.DistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w)
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c)
    (hk : ∀ i, #(near mark i) ≤ k)
    (hn : (D.paths mark f g o s).CylinderBound weight η)
    (hl : ∀ ω, weight ω ≠ 0 → D.Possible (o ω) (s ω) ((f ω).image mark) ∧
      D.Possible (o ω) (s ω) ((g ω).image mark))
    (hm : ∀ ω, weight ω ≠ 0 → D.Mismatch (o ω) (s ω) ((f ω).image mark) ∨
      D.Mismatch (o ω) (s ω) ((g ω).image mark))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ pairBudget (2 * degree w w c c) k u b * z) :
    ‖∑ ω, weight ω‖ ≤ Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  classical
  let P := D.paths mark f g o s
  have he : ∑ ω ∈ P.bad (D.graph T) d, weight ω = ∑ ω, weight ω := by
    refine sum_subset (subset_univ _) fun ω _ hω => ?_
    by_contra hw
    obtain ⟨h1,h2,h3⟩ := active_contains mark f g (fun w => D.report (o w) (s w)) ω
    obtain ⟨hx,hz⟩ := hl ω hw
    apply hω
    apply SyndromeTransfer.Paths.mem_bad.mpr
    rcases hm ω hw with h|h
    · obtain ⟨U,hU,hc⟩ := D.costly hd h hz h1 h2 h3
      exact ⟨U,hU,hc.trans (D.tally_le_cost mark f g o s ω U)⟩
    · obtain ⟨U,hU,hc⟩ := D.costly hd h hx h2 h1 h3
      rw [add_comm] at hc
      exact ⟨U,hU,hc.trans (D.tally_le_cost mark f g o s ω U)⟩
  have h := D.bounds mark f g o s hwA hwB hcA hcB hk hn hl
  rw [← he]
  apply h.norm_sum_bad_le (p := u) (z := z) _ d
  let x := u * (1 - u) ^ (2 * degree w w c c)
  have hx : 0 ≤ x := mul_nonneg hu (pow_nonneg (sub_nonneg.mpr hu') _)
  have hx' : x ≤ 1 := (mul_le_of_le_one_right hu
    (pow_le_one₀ (sub_nonneg.mpr hu') (sub_le_self _ hu))).trans hu'
  have hden : 1 ≤ (1 + b) ^ (2 * k) := one_le_pow₀ (le_add_of_nonneg_right hb)
  refine ⟨hη, hu, hu', hz, hz', b, x / (1 + b) ^ (2 * k), hb, by positivity,
    (div_le_self hx hden).trans hx', ?_, ?_⟩
  · refine ha.trans_eq ?_
    change b * (x / (1 + b) ^ (2 * k)) ^ 2 * z =
      b * (z * (x / (1 + b) ^ (2 * k)) ^ 2) ^ 1
    ring
  · rw [pow_one, mul_div_cancel₀ _ (by positivity)]

section Sector

variable {O : Type} [Fintype O] {A : Matrix J Q F2} {P : DistProblem K O Q}
  {p : Fin r → Perm V} (hp : PermutationExpansion.Expands p)
  (ha : Harmless P A) (a : Ports A V) (late : Bool)

def sectorReport (χ : Flags J V r T) (y : Detector K T → F2) :=
  (model hp ha a late χ).selected (Equiv.refl _) y

/-- A test supported on discrepancies of just one CSS sector can use
the single detector graph. Its selected correction is paid for twice,
once from each trajectory, even with faulty syndrome measurements. -/
theorem sector_bound {w' c' : ℕ} (χ : Ω → Flags J V r T) (y : Ω → Detector K T → F2)
    (hd : P.DistGE d)
    (hwA : ∀ j, hammingNorm (A j) ≤ w) (hwH : ∀ k, hammingNorm (P.H k) ≤ w')
    (hcA : ∀ q, hammingNorm (A.col q) ≤ c) (hcH : ∀ q, hammingNorm (P.H.col q) ≤ c')
    (hk : ∀ i, #(near mark i) ≤ k)
    (hn : (reportPaths mark f g (fun ω => sectorReport hp ha a late (χ ω) (y ω))).CylinderBound
      weight η)
    (hl : ∀ ω, weight ω ≠ 0 →
      (model hp ha a late (χ ω)).Compatible ((f ω).image mark) (y ω) ∧
      (model hp ha a late (χ ω)).Compatible ((g ω).image mark) (y ω))
    (hm : ∀ ω, weight ω ≠ 0 →
      (model hp ha a late (χ ω)).Mismatch ((f ω).image mark) (y ω) ∨
      (model hp ha a late (χ ω)).Mismatch ((g ω).image mark) (y ω))
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (hr : η ≤ SyndromeTransfer.budget (degree w w' c c') k 1 u b * z) :
    ‖∑ ω, weight ω‖ ≤ Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  classical
  let G := links (incidence (T := T) A P.H late)
  let rep := fun ω => sectorReport hp ha a late (χ ω) (y ω)
  let X := reportPaths mark f g rep
  have hadj : ∀ ⦃i j⦄, G.Adj i j → G.Adj ((Equiv.refl _) i) ((Equiv.refl _) j) :=
    fun _ _ h => h
  have hlocal (ω) (hω : weight ω ≠ 0) (S) (hS : G.IsComponentUnion (X.active ω) S) :
      2 * #(S ∩ X.report ω) ≤ X.cost ω S := by
    obtain ⟨h₁, h₂, h₃⟩ := active_contains mark f g rep ω
    obtain ⟨hF, hG⟩ := hl ω hω
    have h₄ := (model hp ha a late (χ ω)).selected_le (model_local _ _ _ _ _) hadj hF h₁ h₃ hS
    have h₅ := (model hp ha a late (χ ω)).selected_le (model_local _ _ _ _ _) hadj hG h₂ h₃ hS
    rw [two_mul]
    exact (Nat.add_le_add h₄ h₅).trans
      (tally_le_cost mark f g rep ω S)
  have ho (j k) : P.H k ⬝ᵥ A j = 0 := congrFun (ha j).1 k
  have hx : X.Bounds G weight (degree w w' c c') (2 * k) 1 2 η := by
    refine ⟨degree_links (incidence_row hwH hcA ho late) (incidence_col hwA hcH ho late),
      ?_, ?_, hn, hlocal⟩
    · intro i
      rw [show X.touch i = (near mark i).disjSum (near mark i) from rfl, card_disjSum, two_mul]
      exact Nat.add_le_add (hk i) (hk i)
    · rintro (l | l) <;> simp only [X, reportPaths, inl_mem_disjSum, inr_mem_disjSum, mem_near]
      all_goals
        exact card_le_one.mpr fun _ hi _ hj => (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
  have he : ∑ ω ∈ X.bad G d, weight ω = ∑ ω, weight ω := by
    refine sum_subset (subset_univ _) fun ω _ hω => ?_
    by_contra hw
    obtain ⟨h₁, h₂, h₃⟩ := active_contains mark f g rep ω
    obtain ⟨hF, hG⟩ := hl ω hw
    apply hω
    apply SyndromeTransfer.Paths.mem_bad.mpr
    rcases hm ω hw with h' | h'
    · obtain ⟨S, hS, hc⟩ := (model hp ha a late (χ ω)).paired_distance
        (model_local _ _ _ _ _) hadj hd h' hG h₁ h₂ h₃
      exact ⟨S, hS, hc.trans (tally_le_cost mark f g rep ω S)⟩
    · obtain ⟨S, hS, hc⟩ := (model hp ha a late (χ ω)).paired_distance
        (model_local _ _ _ _ _) hadj hd h' hF h₂ h₁ h₃
      rw [add_comm] at hc
      exact ⟨S, hS, hc.trans (tally_le_cost mark f g rep ω S)⟩
  rw [← he]
  exact hx.norm_sum_bad_le (SyndromeTransfer.SiteRates.paired hu hu' hb hz hz' hη
    (by rw [pow_one]; exact hr)) d

end Sector

end Locations

end

end PermutationCat.Quantum
