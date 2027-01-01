/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Levels

/-!
# The degree of the graph of the levels

The graph of the levels of the postselected `[[4, 2, 2]]` simulation
(`PostSelC4.Compile.levGraph`) joins two locations of one level that are near each other, two
locations of the top level joined by the wires, and a location to its parents. Every location of
`C` has at most two links with an error detection entering it and two leaving it, so its extended
rectangle has at most `4 · 28 + 6 = 118` locations of `FT(C)`, and a location of `FT(C)` lies in
at most two extended rectangles. So a location has at most `2 · 118 = 236` near locations. A
location of a circuit has at most four links, so at most `4 + 4 · 4 = 20` locations are joined to
it by the wires (`DagExRec.Wiring.card_filter_linked_le`). With `118` children and `2` parents, the
degree of the graph is at most `376` (`PostSelC4.Compile.card_neighborFinset_levGraph_le`).

The count of the threshold weighs a location of depth `j` by `c Q ^ (2 ^ j - 1)`. A location and its
neighbours of its own level and of the level above weigh at most `c Q` each once the location lies
below the top, and its children at most `c` each, so with `Q ≤ 1 / 2` they weigh at most `259 c` in
all (`PostSelC4.Compile.sum_insert_neighborFinset_le`). The admissible sets of an extended
rectangle, its malignant pairs and its sets of three locations, have the enumerator
`1531 y ^ 2 + C(118, 3) y ^ 3` (`PostSelC4.Compile.sum_levFam_le`).

## Main statements

* `PostSelC4.Compile.card_extSites_le`: at most `118` locations in an extended rectangle.
* `PostSelC4.Compile.card_nearSites_le`: at most `236` locations near a location.
* `DagExRec.Wiring.card_filter_linked_le`: the locations joined to a location by the wires.
* `PostSelC4.Compile.card_neighborFinset_levGraph_le`: the degree bound.
* `PostSelC4.Compile.sum_insert_neighborFinset_le`: the weighted neighbours of a location.
* `PostSelC4.Compile.sum_levFam_le`: the enumerator of the admissible sets.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§6–8, 12.1 and Fig. 14.
-/

open Finset CSSTower

namespace DagExRec.Wiring

variable {Loc Lk : Type*} (W : Wiring Loc Lk)

theorem linked_symm {a b : Loc} (h : W.Linked a b) : W.Linked b a := by
  rcases h with h | h | ⟨m, ha, hb⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨m, hb, ha⟩)

variable [Fintype Loc] [Fintype Lk] [DecidableEq Loc]

open Classical in
/-- At most `deg a` locations are joined to `a` by a link. -/
theorem card_filter_precedes_le (a : Loc) :
    (univ.filter fun b => W.Precedes a b ∨ W.Precedes b a).card ≤ W.deg a := by
  let f : Lk → Loc := fun k => if W.cons k = a then W.prod k else W.cons k
  calc (univ.filter fun b => W.Precedes a b ∨ W.Precedes b a).card
      ≤ ((univ.filter fun k => W.cons k = a ∨ W.prod k = a).image f).card :=
        card_le_card fun b hb => by
          rcases (mem_filter.mp hb).2 with ⟨k, hk, rfl⟩ | ⟨k, rfl, hk⟩
          · refine mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, Or.inr hk⟩, ?_⟩
            by_cases h : W.cons k = a
            · simp only [f, h, ↓reduceIte, hk]
            · simp only [f, h, ↓reduceIte]
          · exact mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, Or.inl hk⟩, by simp [f, hk]⟩
    _ ≤ (univ.filter fun k => W.cons k = a ∨ W.prod k = a).card := card_image_le
    _ = W.deg a := rfl

open Classical in
/-- **The locations joined to a location by the wires**: with at most `d` links at every location,
at most `d + d ^ 2` of them. -/
theorem card_filter_linked_le {d : ℕ} (hd : ∀ j, W.deg j ≤ d) (a : Loc) :
    (univ.filter (W.Linked a)).card ≤ d + d * d := by
  let N : Loc → Finset Loc := fun x => univ.filter fun b => W.Precedes x b ∨ W.Precedes b x
  have hN : ∀ x, (N x).card ≤ d := fun x => (W.card_filter_precedes_le x).trans (hd x)
  calc (univ.filter (W.Linked a)).card ≤ (N a ∪ (N a).biUnion N).card :=
        card_le_card fun b hb => by
          rcases (mem_filter.mp hb).2 with h | h | ⟨m, ha, hb⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inl h⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩)
          · exact mem_union_right _ (mem_biUnion.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, ha⟩,
              mem_filter.mpr ⟨mem_univ _, hb.symm⟩⟩)
    _ ≤ d + d * d := (card_union_le _ _).trans (Nat.add_le_add (hN a)
        ((card_biUnion_le_card_mul _ _ d fun x _ => hN x).trans
          (Nat.mul_le_mul_right d (hN a))))

end DagExRec.Wiring

namespace PostSelC4.Compile

section Local

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype Q] [Fintype L]
  {P : List (L × CSSTower.Op Q)}

/-- The links with an error detection leaving `y`. -/
def outLnks (y : L) : Finset (EdLnk P) :=
  univ.filter fun k => k.val.1 = y

/-- The links with an error detection entering `y`. -/
def inLnks (y : L) : Finset (EdLnk P) :=
  univ.filter fun k => k.cons = y

omit [Fintype Q] [Fintype L] in
theorem mem_outs_of_edLnk (k : EdLnk P) : k.val.2 ∈ BitTower.outs (skel P) k.val.1 :=
  (isLink_of_edAt k.property).1

theorem card_outLnks_le (y : L) : (outLnks (P := P) y).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun k : EdLnk P => k.val.2)
    (t := (BitTower.outs (skel P) y).toFinset) (fun k hk => ?_) fun k hk k' hk' h => ?_).trans
    ((List.toFinset_card_le _).trans
      (BitTower.length_outs_le_of BitTower.Instr.length_supp_le _ y))
  · have hk := (mem_filter.mp hk).2
    rw [mem_coe, List.mem_toFinset, ← hk]
    exact mem_outs_of_edLnk k
  · have h1 := (mem_filter.mp (mem_coe.mp hk)).2
    have h2 := (mem_filter.mp (mem_coe.mp hk')).2
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)

theorem card_inLnks_le (hP : (P.map Prod.fst).Nodup) (y : L) :
    (inLnks (P := P) y).card ≤ 2 := by
  have hP' : ((skel P).map Prod.fst).Nodup := by rw [map_fst_skel]; exact hP
  refine (card_le_card_of_injOn (fun k : EdLnk P => k.val.2)
    (t := (BitTower.outs (skel P) y).toFinset) (fun k hk => ?_) fun k hk k' hk' h => ?_).trans
    ((List.toFinset_card_le _).trans
      (BitTower.length_outs_le_of BitTower.Instr.length_supp_le _ y))
  · have hk := (mem_filter.mp hk).2
    rw [mem_coe, List.mem_toFinset, ← hk]
    exact BitTower.mem_outs_of_nextUse hP' k.nextUse_eq
  · have h1 := (mem_filter.mp (mem_coe.mp hk)).2
    have h2 := (mem_filter.mp (mem_coe.mp hk')).2
    exact EdLnk.eq_of_cons_eq hP h (h1.trans h2.symm)

/-- **At most `118` locations of `FT(C)` in an extended rectangle**: the error detections of the
at most four links of `y` and the gadget of `y`. -/
theorem card_extSites_le (hP : (P.map Prod.fst).Nodup) (y : L) :
    (extSites (P := P) y).card ≤ 118 := by
  classical
  have hsub : extSites (P := P) y ⊆
      ((inLnks y ∪ outLnks y) ×ˢ (univ : Finset (Fin 28))).map
        ⟨Sum.inl, Sum.inl_injective⟩ ∪ (univ : Finset (Fin (gadLen (P.lookup y)))).map
        ⟨gadS P y, DagExRec.Site.gad_injective y⟩ := fun s hs => by
    have hs := mem_extSites.mp hs
    rcases s with ⟨k, e⟩ | ⟨j, g⟩
    · refine mem_union_left _ (mem_map.mpr ⟨(k, e), mem_product.mpr ⟨?_, mem_univ _⟩, rfl⟩)
      rcases inExt_ec_iff.mp hs with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · have h : j = y := hs
      subst h
      exact mem_union_right _ (mem_map.mpr ⟨g, mem_univ _, rfl⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_map, card_map, card_product, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin]
  have h1 := (card_union_le (inLnks (P := P) y) (outLnks y)).trans
    (Nat.add_le_add (card_inLnks_le hP y) (card_outLnks_le y))
  have h2 := gadLen_le (P.lookup y)
  nlinarith

open Classical in
/-- The locations of `C` in whose extended rectangle `s` lies. -/
noncomputable def parSet (s : Site P) : Finset L :=
  univ.filter fun y => InExt y s

omit [Fintype Q] in
theorem card_parSet_le (s : Site P) : (parSet s).card ≤ 2 := by
  classical
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · have hsub : parSet (DagExRec.Site.ec k e : Site P) ⊆ {k.cons, k.val.1} := fun y hy => by
      rcases inExt_ec_iff.mp (mem_filter.mp hy).2 with h | h
      · exact h ▸ mem_insert_self _ _
      · exact h ▸ mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card hsub).trans card_le_two
  · have hsub : parSet (gadS P j g) ⊆ {j} := fun y hy =>
      mem_singleton.mpr (inExt_gad_iff.mp (mem_filter.mp hy).2).symm
    exact (card_le_card hsub).trans (by rw [card_singleton]; norm_num)

/-- The locations of `FT(C)` near `s`. -/
noncomputable def nearSites (s : Site P) : Finset (Site P) :=
  (parSet s).biUnion (extSites (P := P))

theorem mem_nearSites_of_near {s s' : Site P} (h : Near s s') : s' ∈ nearSites s := by
  classical
  obtain ⟨x, hx, hx'⟩ := h
  exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, mem_extSites.mpr hx'⟩

/-- **At most `236` locations near a location.** -/
theorem card_nearSites_le (hP : (P.map Prod.fst).Nodup) (s : Site P) :
    (nearSites s).card ≤ 236 :=
  (card_biUnion_le_card_mul _ _ 118 fun x _ => card_extSites_le hP x).trans
    (by nlinarith [card_parSet_le s])

end Local

/-! ### The degree of the graph of the levels -/

variable {Out : Type} {C : Circuit (Option Out)} {K : ℕ}

theorem levNear_symm {a b : LevLoc C K} (h : LevNear a b) : LevNear b a := by
  rcases h with ⟨i, hi, s, s', rfl, rfl, h⟩ | ⟨l, l', rfl, rfl, h⟩
  · exact Or.inl ⟨i, hi, s', s, rfl, rfl, near_symm h⟩
  · exact Or.inr ⟨l', l, rfl, rfl, (towerUp C K).wiring.linked_symm h⟩

/-- The `LevLoc.up` of two levels agree only at the same level and site. -/
theorem LevLoc.up_eq_up {i j : ℕ} {hi : i + 1 ≤ K} {hj : j + 1 ≤ K}
    {s : Site (towerUp C i).prog} {t : Site (towerUp C j).prog}
    (h : LevLoc.up i hi s = LevLoc.up j hj t) : i = j := by
  have : i + 1 = j + 1 := congrArg (fun y : LevLoc C K => (y.1 : ℕ)) h
  omega

open Classical in
theorem card_filter_levNear_le (a : LevLoc C K) : (univ.filter (LevNear a)).card ≤ 256 := by
  have h1 : (univ.filter fun b => ∃ (i : ℕ) (h : i + 1 ≤ K) (s s' : Site (towerUp C i).prog),
      a = LevLoc.up i h s ∧ b = LevLoc.up i h s' ∧ Near s s').card ≤ 236 := by
    by_cases h : ∃ b, ∃ (i : ℕ) (h : i + 1 ≤ K) (s s' : Site (towerUp C i).prog),
        a = LevLoc.up i h s ∧ b = LevLoc.up i h s' ∧ Near s s'
    · obtain ⟨b₀, i, hi, s, -, rfl, -, -⟩ := h
      refine (card_le_card (t := (nearSites s).map ⟨LevLoc.up i hi, LevLoc.up_injective i hi⟩)
        fun b hb => ?_).trans ((card_map _).le.trans (card_nearSites_le (towerUp C i).nodup s))
      obtain ⟨j, hj, t, t', he, rfl, hn⟩ := (mem_filter.mp hb).2
      obtain rfl := LevLoc.up_eq_up he
      obtain rfl := LevLoc.up_injective i hi he
      exact mem_map_of_mem _ (mem_nearSites_of_near hn)
    · rw [filter_false_of_mem fun b _ hb => h ⟨b, hb⟩, card_empty]
      norm_num
  have h2 : (univ.filter fun b => ∃ l l' : (towerUp C K).L, a = LevLoc.emb K le_rfl l ∧
      b = LevLoc.emb K le_rfl l' ∧ (towerUp C K).wiring.Linked l l').card ≤ 20 := by
    by_cases h : ∃ b, ∃ l l' : (towerUp C K).L, a = LevLoc.emb K le_rfl l ∧
        b = LevLoc.emb K le_rfl l' ∧ (towerUp C K).wiring.Linked l l'
    · obtain ⟨b₀, l, -, rfl, -, -⟩ := h
      refine (card_le_card (t := (univ.filter ((towerUp C K).wiring.Linked l)).map
        ⟨LevLoc.emb K le_rfl, LevLoc.emb_injective K le_rfl⟩) fun b hb => ?_).trans
        ((card_map _).le.trans ((towerUp C K).wiring.card_filter_linked_le
          (fun j => BitTower.deg_wiring_le (towerUp C K).nodup_skel j) l))
      obtain ⟨l₁, l', he, rfl, hl⟩ := (mem_filter.mp hb).2
      obtain rfl := LevLoc.emb_injective K le_rfl he
      exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _, hl⟩)
    · rw [filter_false_of_mem fun b _ hb => h ⟨b, hb⟩, card_empty]
      norm_num
  refine (card_le_card fun b hb => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
  rcases (mem_filter.mp hb).2 with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)

open Classical in
theorem card_filter_levPar_le (a : LevLoc C K) : (univ.filter (LevPar a)).card ≤ 118 := by
  by_cases h : (a.1 : ℕ) + 1 ≤ K
  · have hsub : univ.filter (LevPar a) ⊆
        (extSites a.2).map ⟨LevLoc.up a.1 h, LevLoc.up_injective _ h⟩ := fun b hb => by
      obtain ⟨-, s, rfl, hs⟩ := (mem_filter.mp hb).2
      exact mem_map_of_mem _ (mem_extSites.mpr hs)
    exact (card_le_card hsub).trans ((card_map _).le.trans
      (card_extSites_le (towerUp C a.1).nodup a.2))
  · rw [filter_false_of_mem fun b _ hb => h hb.1, card_empty]
    norm_num

open Classical in
theorem card_filter_levPar_swap_le (a : LevLoc C K) :
    (univ.filter fun b => LevPar b a).card ≤ 2 := by
  by_cases h : ∃ b, LevPar b a
  · obtain ⟨b₀, hb₀, s, rfl, -⟩ := h
    have hsub : (univ.filter fun b => LevPar b (LevLoc.up b₀.1 hb₀ s)) ⊆
        (parSet s).map ⟨LevLoc.emb b₀.1 (by omega), LevLoc.emb_injective _ _⟩ := fun b hb => by
      obtain ⟨⟨bi, hbi⟩, y⟩ := b
      obtain ⟨hb, t, he, ht⟩ := (mem_filter.mp hb).2
      have hi := LevLoc.up_eq_up he
      obtain ⟨⟨j, hj⟩, z⟩ := b₀
      simp only at hi
      subst hi
      obtain rfl := LevLoc.up_injective _ _ he
      exact mem_map.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
    exact (card_le_card hsub).trans ((card_map _).le.trans (card_parSet_le s))
  · rw [filter_false_of_mem fun b _ hb => h ⟨b, hb⟩, card_empty]
    norm_num

open Classical in
/-- **The degree of the graph of the levels** is at most `376`. -/
theorem card_neighborFinset_levGraph_le (a : LevLoc C K) :
    ((levGraph C K).neighborFinset a).card ≤ 376 := by
  have hsub : (levGraph C K).neighborFinset a ⊆ (univ.filter (LevNear a) ∪
      univ.filter (LevPar a)) ∪ univ.filter fun b => LevPar b a := fun b hb => by
    rw [SimpleGraph.mem_neighborFinset, levGraph, LevelPieces.graph,
      SimpleGraph.fromRel_adj] at hb
    rcases hb.2 with (h | h) | (h | h)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, levNear_symm h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := (card_union_le (univ.filter (LevNear a)) (univ.filter (LevPar a))).trans
    (Nat.add_le_add (card_filter_levNear_le a) (card_filter_levPar_le a))
  have := card_filter_levPar_swap_le a
  omega

theorem levDepth_eq_of_levNear {a b : LevLoc C K} (h : LevNear a b) :
    levDepth a = levDepth b := by
  rcases h with ⟨i, hi, s, s', rfl, rfl, -⟩ | ⟨l, l', rfl, rfl, -⟩ <;> rfl

open Classical in
/-- **The neighbours of a location in the graph of the levels**, with a location of depth `j`
weighing `c Q ^ (2 ^ j - 1)` and `Q ≤ 1 / 2`, weigh at most `259 c` with the location: a location
of depth zero has at most `256` near locations and `2` parents, and one of positive depth has
`118` children besides, while it, its near locations and its parents weigh at most `c Q`. -/
theorem sum_insert_neighborFinset_le {c Q : ℝ} (hc : 0 ≤ c) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 2)
    (a : LevLoc C K) :
    ∑ b ∈ insert a ((levGraph C K).neighborFinset a), c * Q ^ (2 ^ levDepth b - 1) ≤ 259 * c := by
  set f : LevLoc C K → ℝ := fun b => c * Q ^ (2 ^ levDepth b - 1) with hfdef
  have hf0 : ∀ b, 0 ≤ f b := fun b => by positivity
  have hf1 : ∀ b, f b ≤ c := fun b =>
    mul_le_of_le_one_right hc (pow_le_one₀ hQ0 (by linarith))
  set S1 := insert a (univ.filter (LevNear a)) ∪ univ.filter fun b => LevPar b a with hS1
  set S2 := univ.filter (LevPar a) with hS2
  have hsub : insert a ((levGraph C K).neighborFinset a) ⊆ S1 ∪ S2 := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
    rw [SimpleGraph.mem_neighborFinset, levGraph, LevelPieces.graph,
      SimpleGraph.fromRel_adj] at hb
    rcases hb.2 with (h | h) | (h | h)
    · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_left _ (mem_union_left _
        (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, levNear_symm h⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hc1 : S1.card ≤ 259 := by
    have := (card_union_le (insert a (univ.filter (LevNear a)))
      (univ.filter fun b => LevPar b a)).trans (Nat.add_le_add ((card_insert_le _ _).trans
        (Nat.add_le_add_right (card_filter_levNear_le a) 1)) (card_filter_levPar_swap_le a))
    omega
  have hdepth : ∀ b ∈ S1, levDepth a ≤ levDepth b := fun b hb => by
    rcases mem_union.mp hb with hb | hb
    · rcases mem_insert.mp hb with rfl | hb
      · exact le_rfl
      · exact (levDepth_eq_of_levNear (mem_filter.mp hb).2).le
    · have := levDepth_eq_of_levPar (mem_filter.mp hb).2
      omega
  calc ∑ b ∈ insert a ((levGraph C K).neighborFinset a), f b
      ≤ ∑ b ∈ S1 ∪ S2, f b := sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => hf0 b
    _ ≤ ∑ b ∈ S1, f b + ∑ b ∈ S2, f b := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun b _ => hf0 b)
    _ ≤ 259 * c := by
      rcases Nat.eq_zero_or_pos (levDepth a) with h0 | hpos
      · have hS2e : S2 = ∅ := filter_false_of_mem fun b _ hb => by
          have := levDepth_eq_of_levPar hb
          omega
        rw [hS2e, sum_empty, add_zero]
        calc ∑ b ∈ S1, f b ≤ ∑ _b ∈ S1, c := sum_le_sum fun b _ => hf1 b
          _ = S1.card * c := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 259 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) hc
      · have h1 : ∑ b ∈ S1, f b ≤ 259 * (c * Q) := by
          calc ∑ b ∈ S1, f b ≤ ∑ _b ∈ S1, c * Q := sum_le_sum fun b hb => by
                refine mul_le_mul_of_nonneg_left ?_ hc
                calc Q ^ (2 ^ levDepth b - 1) ≤ Q ^ 1 := pow_le_pow_of_le_one hQ0 (by linarith)
                      (by have := Nat.one_lt_two_pow_iff.mpr
                            (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le hpos (hdepth b hb))); omega)
                  _ = Q := pow_one Q
            _ = S1.card * (c * Q) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ 259 * (c * Q) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (by positivity)
        have h2 : ∑ b ∈ S2, f b ≤ 118 * c := by
          calc ∑ b ∈ S2, f b ≤ ∑ _b ∈ S2, c := sum_le_sum fun b _ => hf1 b
            _ = S2.card * c := by rw [sum_const, nsmul_eq_mul]
            _ ≤ 118 * c := mul_le_mul_of_nonneg_right
                (by exact_mod_cast card_filter_levPar_le a) hc
        nlinarith

/-- The enumerator of the sets of three elements of `E` and of a family `M` of pairs. -/
theorem sum_powersetCard_union_le {α : Type*} [DecidableEq α] {E : Finset α}
    {M : Finset (Finset α)} {a b : ℕ} (hE : E.card ≤ b) (hM : ∀ P ∈ M, P.card = 2)
    (hMc : M.card ≤ a) {y : ℝ} (hy : 0 ≤ y) :
    ∑ P ∈ E.powersetCard 3 ∪ M, y ^ P.card ≤ a * y ^ 2 + (Nat.choose b 3 : ℕ) * y ^ 3 := by
  have e1 : ∑ P ∈ E.powersetCard 3, y ^ P.card = (Nat.choose E.card 3 : ℕ) * y ^ 3 := by
    rw [sum_congr rfl fun P hP => congrArg (y ^ ·) (mem_powersetCard.mp hP).2, sum_const,
      card_powersetCard, nsmul_eq_mul]
  have e2 : ∑ P ∈ M, y ^ P.card = M.card * y ^ 2 := by
    rw [sum_congr rfl fun P hP => congrArg (y ^ ·) (hM P hP), sum_const, nsmul_eq_mul]
  have h3 : ((Nat.choose E.card 3 : ℕ) : ℝ) ≤ (Nat.choose b 3 : ℕ) := by
    exact_mod_cast Nat.choose_le_choose 3 hE
  have h2 : (M.card : ℝ) ≤ a := by exact_mod_cast hMc
  calc ∑ P ∈ E.powersetCard 3 ∪ M, y ^ P.card
      ≤ ∑ P ∈ E.powersetCard 3, y ^ P.card + ∑ P ∈ M, y ^ P.card := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun P _ => by positivity)
    _ ≤ _ := by
        rw [e1, e2]
        nlinarith [pow_nonneg hy 2, pow_nonneg hy 3]

open Classical in
/-- **The enumerator of the admissible sets**: an extended rectangle has at most `1531` malignant
pairs and `C(118, 3)` sets of three locations, so `∑_{P ∈ fam x} y ^ |P| ≤ 1531 y ^ 2 +
C(118, 3) y ^ 3`. -/
theorem sum_levFam_le (hH : ∀ n, SimHyp (towerUp C n).prog) {y : ℝ} (hy : 0 ≤ y)
    (x : LevLoc C K) :
    ∑ P ∈ levFam C K x, y ^ P.card ≤ 1531 * y ^ 2 + (Nat.choose 118 3 : ℕ) * y ^ 3 := by
  unfold levFam
  split_ifs with h
  · refine (sum_image_le_sum_of_nonneg _ _ _ fun P => by positivity).trans ?_
    simp only [card_map]
    exact_mod_cast sum_powersetCard_union_le (card_extSites_le (towerUp C x.1).nodup x.2)
      (fun P hP => (mem_powersetCard.mp (mem_filter.mp hP).1).2)
      (card_malPairs_le _ (towerUp C x.1).nodup (hH x.1) x.2) hy
  · rw [sum_empty]
    positivity

end PostSelC4.Compile
