/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomDuality
import FTQCLean.FT.Counting.MatchingGrowthState

/-!
# Growth states exist at every time

`MatchingGrowth.GrowthState` collects the invariants of a primal-dual matching algorithm with
uniform growth. We show that for rational lengths and every rational time `τ` such a state
exists, for every syndrome, so the theorems about growth states are not vacuous.

The state at time `τ` is a maximum-weight matching in disguise. Let `t u` be the smaller of `τ` and
the distance of the defect `u` to the open vertices. Give the pair `u, v` of defects the weight
`t u + t v - dist(u, v)`, and take an optimal matching and optimal dual variables `x, z` with odd
sets (`Edmonds.exists_optimal_dual`). A defect then has radius `t u - x u`, and the dual variable of
a blossom is half its weight. An uncovered defect has `x u = 0`, hence radius `t u`: it is matched
to the boundary if this is its distance to the boundary, and is unmatched at radius `τ` otherwise.

## Main result

* `exists_growthState`.
-/

open Finset Peeling UnionFind

namespace MatchingGrowth

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- The rational length of a chain. -/
private def costQ (ℓ : E → ℚ) (c : E → F2) : ℚ := ∑ e, if c e = 0 then 0 else ℓ e

omit [DecidableEq V] [Fintype V] in
private theorem cast_costQ (ℓ : E → ℚ) (c : E → F2) :
    F2.cost (fun e => (ℓ e : ℝ)) c = (costQ ℓ c : ℝ) := by
  unfold F2.cost costQ
  push_cast
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

omit [Fintype V] in
private theorem mark_comm (a b : V) : EndpointPairing.mark a b = EndpointPairing.mark b a :=
  add_comm _ _

/-! ### Shortest chains -/

omit [Fintype V] in
/-- Shortest chains with a given boundary exist. -/
private theorem exists_shortest {ends : E → V × V} (ℓ : E → ℚ) (m : V → F2) :
    ∃ K₀ : E → F2, (∃ K, bd ends K = m) →
      bd ends K₀ = m ∧ ∀ K, bd ends K = m → costQ ℓ K₀ ≤ costQ ℓ K := by
  classical
  by_cases h : ∃ K, bd ends K = m
  · obtain ⟨K, hK⟩ := h
    obtain ⟨K₀, h0, hmin⟩ := exists_min_image (univ.filter fun K => bd ends K = m) (costQ ℓ)
      ⟨K, mem_filter.2 ⟨mem_univ _, hK⟩⟩
    exact ⟨K₀, fun _ => ⟨(mem_filter.1 h0).2, fun K hK => hmin K (mem_filter.2 ⟨mem_univ _, hK⟩)⟩⟩
  · exact ⟨0, fun h' => absurd h' h⟩

omit [Fintype V] in
/-- The smaller of `τ` and the distance from `u` to the open vertices, with a shortest chain. -/
private theorem exists_openDist [Finite V] {ends : E → V × V} (O : V → Prop) (ℓ : E → ℚ) (τ : ℚ)
    (u : V) :
    ∃ (t : ℚ) (o : V) (K : E → F2), t ≤ τ ∧
      (∀ o K, O o → bd ends K = EndpointPairing.mark u o → t ≤ costQ ℓ K) ∧
      (t ≠ τ → O o ∧ bd ends K = EndpointPairing.mark u o ∧ costQ ℓ K = t) := by
  classical
  have := Fintype.ofFinite V
  set S := univ.filter fun a : V × (E → F2) =>
    O a.1 ∧ bd ends a.2 = EndpointPairing.mark u a.1 ∧ costQ ℓ a.2 ≤ τ with hS
  by_cases h : S.Nonempty
  · obtain ⟨⟨o, K⟩, h0, hmin⟩ := exists_min_image S (fun a => costQ ℓ a.2) h
    obtain ⟨h1, h2, h3⟩ := (mem_filter.1 h0).2
    refine ⟨costQ ℓ K, o, K, h3, fun o' K' ho' hK' => ?_, fun _ => ⟨h1, h2, rfl⟩⟩
    by_cases hle : costQ ℓ K' ≤ τ
    · exact hmin (o', K') (mem_filter.2 ⟨mem_univ _, ho', hK', hle⟩)
    · exact h3.trans (not_le.1 hle).le
  · refine ⟨τ, u, 0, le_rfl, fun o K ho hK => ?_, fun h' => absurd rfl h'⟩
    by_contra hlt
    exact h ⟨(o, K), mem_filter.2 ⟨mem_univ _, ho, hK, (not_le.1 hlt).le⟩⟩

/-! ### Two forms of the dual variables -/

/-- Half the weights of the sets that contain exactly one end of an edge complete its load to the
sum of the vertex weights and half the weights of the sets at each end. -/
private theorem load_add_sep {D : Type*} [DecidableEq D] {d : Edmonds.Dual D}
    (hz : ∀ B ∈ d.sets, 0 ≤ d.z B) {u w : D} (hne : u ≠ w) :
    d.load s(u, w) + ∑ B ∈ d.sets.filter (fun B => 0 < d.z B) with ¬ (u ∈ B ↔ w ∈ B), d.z B / 2 =
      d.x u + d.x w + (∑ B ∈ d.sets.filter (fun B => 0 < d.z B) with u ∈ B, d.z B / 2 +
        ∑ B ∈ d.sets.filter (fun B => 0 < d.z B) with w ∈ B, d.z B / 2) := by
  unfold Edmonds.Dual.load
  rw [Edmonds.pot_mk _ hne, add_assoc]
  congr 1
  simp only [filter_filter, sum_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun B hB => ?_
  have hiff : (s(u, w) : Sym2 D).toFinset ⊆ B ↔ u ∈ B ∧ w ∈ B := by
    rw [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
  simp only [hiff]
  rcases (hz B hB).lt_or_eq with h | h
  · by_cases hu : u ∈ B <;> by_cases hw : w ∈ B <;> simp [hu, hw, h]
  · simp [← h]

/-! ### The pairs of a matching of the defects -/

section Pairs

variable {σ : V → F2} {M : Finset (Sym2 {v : V // σ v ≠ 0})} {Bd : Finset {v : V // σ v ≠ 0}}
  {o : {v : V // σ v ≠ 0} → V}

/-- The pairs of the matching `M`, with an order of their ends, and the pairs `(u, o u)` for
`u ∈ Bd`. -/
private noncomputable def pairsOf (M : Finset (Sym2 {v : V // σ v ≠ 0}))
    (Bd : Finset {v : V // σ v ≠ 0}) (o : {v : V // σ v ≠ 0} → V) : Finset (V × V) :=
  M.image (fun e => (e.out.1.val, e.out.2.val)) ∪ Bd.image fun u => (u.val, o u)

private theorem mk_out {D : Type*} (e : Sym2 D) : s(e.out.1, e.out.2) = e := Quot.out_eq e

omit [Fintype V] in
private theorem mem_pairsOf {m : V × V} : m ∈ pairsOf M Bd o ↔
    (∃ u w, s(u, w) ∈ M ∧ s(u, w).out = (u, w) ∧ m = (u.val, w.val)) ∨
      ∃ u ∈ Bd, m = (u.val, o u) := by
  simp only [pairsOf, mem_union, mem_image]
  refine or_congr ⟨?_, ?_⟩ ⟨fun ⟨u, h, h'⟩ => ⟨u, h, h'.symm⟩, fun ⟨u, h, h'⟩ => ⟨u, h, h'.symm⟩⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e.out.1, e.out.2, by rwa [mk_out], by rw [mk_out], rfl⟩
  · rintro ⟨u, w, h, h1, rfl⟩
    exact ⟨_, h, by simp only [h1]⟩

private theorem covered_pairsOf (hBdO : ∀ u ∈ Bd, σ (o u) = 0) (v : {v : V // σ v ≠ 0}) :
    v.val ∈ covered (pairsOf M Bd o) ↔ v ∈ Edmonds.cover M ∨ v ∈ Bd := by
  simp only [covered, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, hv⟩
    rcases mem_pairsOf.1 hm with ⟨u, w, h, -, rfl⟩ | ⟨u, hu, rfl⟩
    · refine Or.inl (Edmonds.mem_cover.2 ⟨_, h, ?_⟩)
      rcases hv with hv | hv
      · exact Subtype.ext hv ▸ Sym2.mem_mk_left _ _
      · exact Subtype.ext hv ▸ Sym2.mem_mk_right _ _
    · rcases hv with hv | hv
      · exact Or.inr (Subtype.ext hv ▸ hu)
      · exact absurd (hv ▸ hBdO u hu) v.property
  · rintro (h | h)
    · obtain ⟨e, he, hv⟩ := Edmonds.mem_cover.1 h
      refine ⟨_, mem_union_left _ (mem_image_of_mem _ he), ?_⟩
      rw [← mk_out e] at hv
      rcases Sym2.mem_iff.1 hv with hv | hv
      · exact Or.inl (congrArg Subtype.val hv.symm)
      · exact Or.inr (congrArg Subtype.val hv.symm)
    · exact ⟨_, mem_pairsOf.2 (Or.inr ⟨v, h, rfl⟩), Or.inl rfl⟩

omit [Fintype V] in
private theorem once_pairsOf (hM : ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f)
    (hBd : ∀ u ∈ Bd, u ∉ Edmonds.cover M) (hBdO : ∀ u ∈ Bd, σ (o u) = 0) :
    ∀ v, σ v ≠ 0 → ∀ m ∈ pairsOf M Bd o, ∀ m' ∈ pairsOf M Bd o, (m.1 = v ∨ m.2 = v) →
      (m'.1 = v ∨ m'.2 = v) → m = m' := by
  intro v hv m hm m' hm' h h'
  have key : ∀ m ∈ pairsOf M Bd o, (m.1 = v ∨ m.2 = v) →
      (∃ e ∈ M, ⟨v, hv⟩ ∈ e ∧ m = (e.out.1.val, e.out.2.val)) ∨
        (⟨v, hv⟩ ∈ Bd ∧ m = (v, o ⟨v, hv⟩)) := by
    intro m hm h
    rcases mem_pairsOf.1 hm with ⟨u, w, he, ho, rfl⟩ | ⟨u, hu, rfl⟩
    · refine Or.inl ⟨_, he, ?_, by simp only [ho]⟩
      rcases h with h | h
      · exact Subtype.ext (a1 := u) (a2 := ⟨v, hv⟩) h ▸ Sym2.mem_mk_left _ _
      · exact Subtype.ext (a1 := w) (a2 := ⟨v, hv⟩) h ▸ Sym2.mem_mk_right _ _
    · rcases h with h | h
      · obtain rfl : u = ⟨v, hv⟩ := Subtype.ext h
        exact Or.inr ⟨hu, rfl⟩
      · exact absurd (h ▸ hBdO u hu) hv
  rcases key m hm h with ⟨e, he, hve, rfl⟩ | ⟨hB, rfl⟩ <;>
    rcases key m' hm' h' with ⟨e', he', hve', rfl⟩ | ⟨hB', rfl⟩
  · rw [hM e he e' he' _ hve hve']
  · exact absurd (Edmonds.mem_cover.2 ⟨e, he, hve⟩) (hBd _ hB')
  · exact absurd (Edmonds.mem_cover.2 ⟨e', he', hve'⟩) (hBd _ hB)
  · rfl

omit [Fintype V] in
private theorem card_inside_pairsOf {B : Finset {v : V // σ v ≠ 0}} {B' : Finset V}
    (hmem : ∀ u : {v : V // σ v ≠ 0}, u.val ∈ B' ↔ u ∈ B) (hB' : ∀ v ∈ B', σ v ≠ 0)
    (hBdO : ∀ u ∈ Bd, σ (o u) = 0) :
    #(Edmonds.inside M B) = #((pairsOf M Bd o).filter fun m => m.1 ∈ B' ∧ m.2 ∈ B') := by
  refine card_bij (fun e _ => (e.out.1.val, e.out.2.val)) (fun e he => ?_)
    (fun e _ e' _ h => ?_) fun m hm => ?_
  · obtain ⟨he, hs⟩ := mem_filter.1 he
    refine mem_filter.2 ⟨mem_union_left _ (mem_image_of_mem _ he), ?_, ?_⟩
    · exact (hmem _).2 (hs (Sym2.mem_toFinset.2 (Sym2.out_fst_mem e)))
    · exact (hmem _).2 (hs (Sym2.mem_toFinset.2 (Sym2.out_snd_mem e)))
  · rw [← mk_out e, ← mk_out e', Subtype.ext (congrArg Prod.fst h),
      Subtype.ext (congrArg Prod.snd h)]
  · obtain ⟨hm, h1, h2⟩ := mem_filter.1 hm
    rcases mem_pairsOf.1 hm with ⟨u, w, he, ho, rfl⟩ | ⟨u, hu, rfl⟩
    · refine ⟨s(u, w), mem_filter.2 ⟨he, ?_⟩, by simp only [ho]⟩
      rw [Sym2.toFinset_mk_eq, insert_subset_iff, singleton_subset_iff]
      exact ⟨(hmem u).1 h1, (hmem w).1 h2⟩
    · exact absurd (hBdO u hu) (hB' _ h2)

/-- A set of `2 k + 1` defects with `k` pairs inside is crossed by one pair or contains one
uncovered defect. -/
private theorem crossed_of_inside {N : Finset (V × V)} (hNne : ∀ m ∈ N, m.1 ≠ m.2)
    (honce : ∀ v, σ v ≠ 0 → ∀ m ∈ N, ∀ m' ∈ N, (m.1 = v ∨ m.2 = v) →
      (m'.1 = v ∨ m'.2 = v) → m = m') {B' : Finset V} (hB' : ∀ v ∈ B', σ v ≠ 0) {k : ℕ}
    (hcard : #B' = 2 * k + 1) (hin : #(N.filter fun m => m.1 ∈ B' ∧ m.2 ∈ B') = k) :
    #(N.filter fun m => ¬ (m.1 ∈ B' ↔ m.2 ∈ B')) + #(B'.filter (· ∉ covered N)) = 1 := by
  have h1 := sum_ends (f := fun v => if v ∈ B' then 1 else 0) hNne fun v hv => honce v (by
    by_contra h
    exact hv (ite_eq_right fun hvB => hB' v hvB h))
  have h2 : ∑ v ∈ covered N, (if v ∈ B' then 1 else 0) = #(B'.filter (· ∈ covered N)) := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter, filter_mem_eq_inter,
      inter_comm]
  have h3 : ∑ m ∈ N, ((if m.1 ∈ B' then 1 else 0) + if m.2 ∈ B' then 1 else 0) =
      2 * #(N.filter fun m => m.1 ∈ B' ∧ m.2 ∈ B') +
        #(N.filter fun m => ¬ (m.1 ∈ B' ↔ m.2 ∈ B')) := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    by_cases ha : m.1 ∈ B' <;> by_cases hb : m.2 ∈ B' <;> simp [ha, hb]
  have h4 := card_filter_add_card_filter_not (s := B') (· ∈ covered N)
  rw [h2, h3, hin] at h1
  omega

end Pairs

/-! ### Existence -/

/-- **Growth states exist**, for every syndrome `σ`, all rational lengths and every rational time
`τ`. -/
theorem exists_growthState (ends : E → V × V) (O : V → Prop) (ℓ : E → ℚ) {σ : V → F2}
    (hσ : ∀ v, O v → σ v = 0) (τ : ℚ) :
    Nonempty (GrowthState ends O (fun e => (ℓ e : ℝ)) σ τ) := by
  classical
  let D := {v : V // σ v ≠ 0}
  choose path hpath using exists_shortest (ends := ends) ℓ
  -- the smaller of `τ` and the distance to the boundary
  choose t o Kb htτ htle hteq using fun u : D => exists_openDist (ends := ends) O ℓ τ u.val
  -- the matching problem on the defects
  let mk : Sym2 D → V → F2 := Sym2.lift ⟨fun u v => EndpointPairing.mark u.val v.val,
    fun u v => mark_comm _ _⟩
  let W : Sym2 D → ℚ := fun e => Edmonds.pot t e - costQ ℓ (path (mk e))
  let G : Finset (Sym2 D) := univ.filter fun e => ¬ e.IsDiag ∧ ∃ K, bd ends K = mk e
  have hG : Edmonds.Loopless G := fun e he => (mem_filter.1 he).2.1
  obtain ⟨d, hd, hodd, M, hM, heq⟩ := Edmonds.exists_optimal_dual hG W
  have hslack := Edmonds.slack_of_optimal hG hM hd heq
  -- the dual variables of the state
  let ι : D ↪ V := Function.Embedding.subtype _
  let S₀ : Finset (Finset D) := d.sets.filter fun B => 0 < d.z B
  let lift : Finset D ↪ Finset V := ⟨Finset.map ι, Finset.map_injective ι⟩
  let res : Finset V → Finset D := fun B => univ.filter fun u => u.val ∈ B
  have hres : ∀ B : Finset D, res (B.map ι) = B := fun B => by
    ext u
    simp only [res, mem_filter, mem_univ, true_and, mem_map, ι]
    exact ⟨fun ⟨a, ha, h⟩ => Subtype.ext h ▸ ha, fun h => ⟨u, h, rfl⟩⟩
  have hmemB : ∀ (B : Finset D) (u : D), u.val ∈ B.map ι ↔ u ∈ B := fun B u => by
    conv_rhs => rw [← hres B]
    simp [res]
  have hnotB : ∀ (B : Finset D) (v : V), v ∈ B.map ι → σ v ≠ 0 := fun B v hv => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hv
    exact u.property
  let gd : GrowthDual V :=
    { y := fun v => if h : σ v ≠ 0 then
        ((t ⟨v, h⟩ - d.x ⟨v, h⟩ - ∑ B ∈ S₀ with (⟨v, h⟩ : D) ∈ B, d.z B / 2 : ℚ) : ℝ) else 0
      Ω := S₀.map lift
      z := fun B => ((d.z (res B) / 2 : ℚ) : ℝ) }
  have hsub : ∀ B ∈ gd.Ω, ∀ v ∈ B, σ v ≠ 0 := by
    intro B hB v hv
    obtain ⟨B, -, rfl⟩ := mem_map.1 hB
    exact hnotB B v hv
  have hsumΩ : ∀ (q : Finset V → Prop) [DecidablePred q],
      ∑ B ∈ gd.Ω with q B, gd.z B = ((∑ B ∈ S₀ with q (B.map ι), d.z B / 2 : ℚ) : ℝ) := by
    intro q _
    rw [sum_filter, sum_map, sum_filter (s := S₀)]
    push_cast
    refine sum_congr rfl fun B _ => ?_
    change (if q (B.map ι) then ((d.z (res (B.map ι)) / 2 : ℚ) : ℝ) else 0) = _
    rw [hres]
    split_ifs <;> simp
  have hrad : ∀ u : D, gd.rad u.val = ((t u - d.x u : ℚ) : ℝ) := by
    intro u
    unfold GrowthDual.rad
    rw [hsumΩ (fun B => u.val ∈ B)]
    simp only [gd, hmemB, dite_eq_left u.property, Subtype.coe_eta]
    push_cast
    ring
  have hloadO : ∀ (u : D) (w : V), O w → gd.load σ u.val w = ((t u - d.x u : ℚ) : ℝ) :=
    fun u w hw => (GrowthDual.load_eq_rad hsub u.property (hσ w hw)).trans (hrad u)
  -- the load of a pair of defects
  have hload : ∀ u w : D, u ≠ w → gd.load σ u.val w.val =
      ((Edmonds.pot t s(u, w) - d.load s(u, w) : ℚ) : ℝ) := by
    intro u w hne
    have h1 := load_add_sep hd.z_nonneg hne
    unfold GrowthDual.load GrowthDual.yd
    rw [hsumΩ (fun B => ¬ (u.val ∈ B ↔ w.val ∈ B))]
    simp only [gd, hmemB, u.property, w.property, ite_false, dite_eq_left u.property,
      dite_eq_left w.property, Subtype.coe_eta]
    rw [Edmonds.pot_mk _ hne]
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) h1
    push_cast at h2 ⊢
    linarith
  -- the matched pairs
  let Bd : Finset D := univ.filter fun u => u ∉ Edmonds.cover M ∧ t u ≠ τ
  let N : Finset (V × V) := pairsOf M Bd o
  have hN : ∀ m, m ∈ N ↔ (∃ u w : D, s(u, w) ∈ M ∧ s(u, w).out = (u, w) ∧
      m = (u.val, w.val)) ∨ ∃ u ∈ Bd, m = (u.val, o u) := fun m => mem_pairsOf
  have hBd : ∀ u ∈ Bd, u ∉ Edmonds.cover M ∧ t u ≠ τ := fun u hu => (mem_filter.1 hu).2
  have hBdO : ∀ u ∈ Bd, σ (o u) = 0 := fun u hu => hσ _ ((hteq u (hBd u hu).2).1)
  have hMne : ∀ u w : D, s(u, w) ∈ M → u ≠ w := fun u w h h' =>
    hG _ (hM.subset h) (Sym2.mk_isDiag_iff.2 h')
  have hMbd : ∀ u w : D, s(u, w) ∈ M →
      bd ends (path (EndpointPairing.mark u.val w.val)) = EndpointPairing.mark u.val w.val :=
    fun u w h => (hpath _ (mem_filter.1 (hM.subset h)).2.2).1
  have hcovD : ∀ v : D, v.val ∈ covered N ↔ v ∈ Edmonds.cover M ∨ v ∈ Bd :=
    covered_pairsOf hBdO
  have hNne : ∀ m ∈ N, m.1 ≠ m.2 := by
    intro m hm
    rcases (hN m).1 hm with ⟨u, w, h, -, rfl⟩ | ⟨u, hu, rfl⟩
    · exact fun h' => hMne u w h (Subtype.ext h')
    · intro h'
      simp only at h'
      exact u.property (h' ▸ hBdO u hu)
  have honce := once_pairsOf hM.disjoint (fun u hu => (hBd u hu).1) hBdO
  have hx0 : ∀ u : D, u ∉ Edmonds.cover M → d.x u = 0 := hslack.unmatched
  -- a full odd set is crossed once or contains one unmatched defect
  have hcross : ∀ B ∈ S₀, #(N.filter fun m => ¬ (m.1 ∈ B.map ι ↔ m.2 ∈ B.map ι)) +
      #((B.map ι).filter (· ∉ covered N)) = 1 := by
    intro B hB
    obtain ⟨hBs, hBpos⟩ := mem_filter.1 hB
    have hfull := hslack.full B hBs hBpos
    obtain ⟨k, hk⟩ := hodd B hBs
    refine crossed_of_inside hNne honce (hnotB B) (k := k) (by rw [card_map, hk]) ?_
    have hk' : #(Edmonds.inside M B) = k := by rw [hfull, hk]; omega
    rw [← hk']
    exact (card_inside_pairsOf (hmemB B) (hnotB B) hBdO).symm
  refine ⟨{ toGrowthDual := gd, M := N
            path := fun m => if σ m.2 = 0 then (if h : σ m.1 ≠ 0 then Kb ⟨m.1, h⟩ else 0) else
              path (EndpointPairing.mark m.1 m.2)
            z_nonneg := ?_, odd := ?_, sub := hsub, feasible := ?_, fst_defect := ?_
            snd_defect := ?_, ne := hNne, bd_path := ?_, tight := ?_, once := honce, crossed := ?_
            rad_le := ?_, rad_eq := ?_ }⟩
  · intro B hB
    obtain ⟨B, hB', rfl⟩ := mem_map.1 hB
    change (0 : ℝ) ≤ ((d.z (res (B.map ι)) / 2 : ℚ) : ℝ)
    rw [hres]
    have := (mem_filter.1 hB').2
    exact_mod_cast (half_pos this).le
  · intro B hB
    obtain ⟨B, hB', rfl⟩ := mem_map.1 hB
    change Odd #(B.map ι)
    rw [card_map]
    exact hodd B (mem_filter.1 hB').1
  · intro u w hu hw hne K hK
    rw [cast_costQ]
    by_cases hw0 : σ w = 0
    · have hwO := hw.resolve_left fun h => h hw0
      rw [hloadO ⟨u, hu⟩ w hwO, Rat.cast_le]
      have h1 := htle ⟨u, hu⟩ w K hwO hK
      have h2 := hd.x_nonneg ⟨u, hu⟩
      linarith
    · have hne' : (⟨u, hu⟩ : D) ≠ ⟨w, hw0⟩ := fun h => hne (congrArg Subtype.val h)
      rw [hload ⟨u, hu⟩ ⟨w, hw0⟩ hne', Rat.cast_le]
      have h1 := hd.cover s(⟨u, hu⟩, ⟨w, hw0⟩) (mem_filter.2 ⟨mem_univ _,
        fun h => hne' (Sym2.mk_isDiag_iff.1 h), K, hK⟩)
      have h2 : costQ ℓ (path (EndpointPairing.mark u w)) ≤ costQ ℓ K := (hpath _ ⟨K, hK⟩).2 K hK
      change Edmonds.pot t _ - costQ ℓ (path (EndpointPairing.mark u w)) ≤ _ at h1
      linarith
  · intro m hm
    rcases (hN m).1 hm with ⟨u, w, -, -, rfl⟩ | ⟨u, -, rfl⟩ <;> exact u.property
  · intro m hm
    rcases (hN m).1 hm with ⟨u, w, -, -, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl w.property
    · exact Or.inr ((hteq u (hBd u hu).2).1)
  · intro m hm
    rcases (hN m).1 hm with ⟨u, w, h, -, rfl⟩ | ⟨u, hu, rfl⟩
    · simp only [w.property, ite_false]
      exact hMbd u w h
    · simp only [hBdO u hu, ite_true, dite_eq_left u.property, Subtype.coe_eta]
      exact (hteq u (hBd u hu).2).2.1
  · intro m hm
    rw [cast_costQ]
    rcases (hN m).1 hm with ⟨u, w, h, -, rfl⟩ | ⟨u, hu, rfl⟩
    · simp only [w.property, ite_false]
      rw [hload u w (hMne u w h), Rat.cast_inj]
      have h1 : Edmonds.pot t s(u, w) - costQ ℓ (path (EndpointPairing.mark u.val w.val)) =
        d.load s(u, w) := hslack.tight _ h
      linarith
    · simp only [hBdO u hu, ite_true, dite_eq_left u.property, Subtype.coe_eta]
      rw [hloadO u _ ((hteq u (hBd u hu).2).1), (hteq u (hBd u hu).2).2.2, hx0 u (hBd u hu).1,
          sub_zero]
  · intro B hB
    obtain ⟨B, hB', rfl⟩ := mem_map.1 hB
    exact hcross B hB'
  · intro v hv
    rw [hrad ⟨v, hv⟩, Rat.cast_le]
    have h1 := htτ ⟨v, hv⟩
    have h2 := hd.x_nonneg ⟨v, hv⟩
    linarith
  · intro v hv hvN
    rw [hrad ⟨v, hv⟩, Rat.cast_inj]
    have h1 : (⟨v, hv⟩ : D) ∉ Edmonds.cover M ∧ (⟨v, hv⟩ : D) ∉ Bd := by
      rw [← not_or, ← hcovD]
      exact hvN
    have h2 : t ⟨v, hv⟩ = τ := by
      by_contra h
      exact h1.2 (mem_filter.2 ⟨mem_univ _, h1.1, h⟩)
    rw [h2, hx0 _ h1.1, sub_zero]

end MatchingGrowth
