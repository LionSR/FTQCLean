/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.WitnessMulti
import FTQCLean.FT.Decoding.UnionFind.AutomatonTail

/-!
# The union-find decoder depends on the syndrome in a small neighbourhood

For graphs without open vertices. Let `U` be the final erasure of the union-find growth for the
error `z`. `Hop U n x y` says that there is a path from `x` to `y` with at most `n` edges outside
`U`, where moves inside a cluster of `U` are free.

* `halves_congr`: the half-edges grown at `x` after `n` rounds are the same for every other syndrome
  that agrees on the vertices `y` with `Hop U n x y`.
* `corrAt_congr`: the same for the correction after `n` rounds.
* `exists_witness_of_hop`: if `Hop U n x y` and the distance `ℓ` of `x` and `y` in the graph is at
  least `2n`, there is a connected set of at least `ℓ` edges, at least one tenth of them
  faults.
* `exists_witness_of_residual`: if `x` and `y` are joined by edges of `U` and of the error
  `z`, there is a connected set of at least `ℓ` edges, at least one fifth of them faults.

So the correction at an edge depends on the syndrome within distance `O(log |E|)` with high
probability, and not only `O(log² |E|)`, which would follow from the number of rounds times the size
of the clusters.
-/

open Finset Peeling

namespace UnionFind

open ClusterAutomaton Automaton

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {num : V → ℕ}

/-- There is a path from `x` to `y` with at most `n` edges outside `U`, all of them with the
property `Q`. -/
inductive HopIn (ends : E → V × V) (U : Finset E) (Q : E → Prop) : ℕ → V → V → Prop
  | base {n : ℕ} {x y : V} : (LabelledCycles.graph ends U).Reachable x y → HopIn ends U Q n x y
  | step {n : ℕ} {x y : V} {h : E × Bool} : Q h.1 →
      (LabelledCycles.graph ends U).Reachable x (endOf ends h) →
      HopIn ends U Q n (endOf ends (mirror h)) y → HopIn ends U Q (n + 1) x y

/-- There is a path from `x` to `y` with at most `n` edges outside `U`. -/
abbrev Hop (ends : E → V × V) (U : Finset E) : ℕ → V → V → Prop := HopIn ends U fun _ => True

section Hop

variable {U : Finset E} {Q : E → Prop}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem HopIn.of_reachable {n : ℕ} {x x' y : V} (h : (LabelledCycles.graph ends U).Reachable x x')
    (hy : HopIn ends U Q n x' y) : HopIn ends U Q n x y := by
  cases hy with
  | base h' => exact .base (h.trans h')
  | step hQ h' hy => exact .step hQ (h.trans h') hy

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem HopIn.succ {n : ℕ} {x y : V} (h : HopIn ends U Q n x y) : HopIn ends U Q (n + 1) x y := by
  induction h with
  | base h => exact .base h
  | step hQ h _ ih => exact .step hQ h ih

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem HopIn.mono {m n : ℕ} (hmn : m ≤ n) {x y : V} (h : HopIn ends U Q m x y) :
    HopIn ends U Q n x y := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ

end Hop

/-! ### The growth depends on a neighbourhood in the hop distance -/

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Reachability inside a set closed under the edges of `X`. -/
theorem reachable_of_closed {X X' : Finset E} {N : V → Prop}
    (h : ∀ g : E × Bool, N (endOf ends g) → g.1 ∈ X → g.1 ∈ X' ∧ N (endOf ends (mirror g)))
    {x w : V} (hx : N x) (hw : (LabelledCycles.graph ends X).Reachable x w) :
    (LabelledCycles.graph ends X').Reachable x w := by
  obtain ⟨q⟩ := hw
  induction q with
  | nil => rfl
  | cons hadj _ ih =>
    obtain ⟨g, hg, h1, h2⟩ := exists_half_of_adj hadj.symm
    obtain ⟨h3, h4⟩ := h g (h1 ▸ hx) hg
    have := endOf_reachable (ends := ends) h3
    rw [h1, h2] at this
    exact this.trans (ih (h2 ▸ h4))

omit [DecidableEq V] [DecidablePred O] in
/-- **Locality of the growth**: the half-edges grown at `x` after `n` rounds depend only on the
syndrome within `n` hops of `x`. -/
theorem halves_congr {σ σ' : V → F2} {ε : Finset E} (n : ℕ) :
    ∀ x, (∀ y, Hop ends (ufErasure ends O σ ε) n x y → σ y = σ' y) → ∀ h, endOf ends h = x →
      (h ∈ halves ends O σ ε n ↔ h ∈ halves ends O σ' ε n) ∧
        (mirror h ∈ halves ends O σ ε n ↔ mirror h ∈ halves ends O σ' ε n) := by
  set U := ufErasure ends O σ ε
  induction n with
  | zero => intro x _ h _; exact ⟨Iff.rfl, Iff.rfl⟩
  | succ n ih =>
    -- the clusters after `n` rounds agree
    have hcl : ∀ x, (∀ y, Hop ends U n x y → σ y = σ' y) →
        (IsActive O σ (cluster ends (grownAt ends O σ ε n) x) ↔
          IsActive O σ' (cluster ends (grownAt ends O σ' ε n) x)) := by
      intro x hx
      have hagree : ∀ x', (LabelledCycles.graph ends U).Reachable x x' → ∀ g, endOf ends g = x' →
          (g.1 ∈ grownAt ends O σ ε n ↔ g.1 ∈ grownAt ends O σ' ε n) := by
        intro x' hx' g hg
        obtain ⟨h1, h2⟩ := ih x' (fun y hy => hx y (hy.of_reachable hx')) g hg
        unfold grownAt
        rw [mem_grownEdges_half, mem_grownEdges_half, h1, h2]
      have hclosed : ∀ g : E × Bool, (LabelledCycles.graph ends U).Reachable x (endOf ends g) →
          g.1 ∈ grownAt ends O σ ε n →
          (LabelledCycles.graph ends U).Reachable x (endOf ends (mirror g)) := fun g hg hgX =>
        hg.trans (endOf_reachable (grownAt_subset_ufErasure n hgX))
      have heq : cluster ends (grownAt ends O σ ε n) x =
          cluster ends (grownAt ends O σ' ε n) x := by
        ext w
        rw [mem_cluster, mem_cluster]
        constructor
        · exact reachable_of_closed (N := (LabelledCycles.graph ends U).Reachable x)
            (fun g hg hgX => ⟨(hagree _ hg g rfl).1 hgX, hclosed g hg hgX⟩) (.refl _)
        · exact reachable_of_closed (N := (LabelledCycles.graph ends U).Reachable x)
            (fun g hg hgX => ⟨(hagree _ hg g rfl).2 hgX,
              hclosed g hg ((hagree _ hg g rfl).2 hgX)⟩) (.refl _)
      unfold IsActive
      rw [← heq]
      refine and_congr_right fun _ => ?_
      rw [sum_congr rfl fun w hw => hx w (.base ((mem_cluster.1 hw).mono
        (graph_mono (grownAt_subset_ufErasure n))))]
    intro x hx h hh
    have h1 := hcl x fun y hy => hx y hy.succ
    have h2 := hcl (endOf ends (mirror h)) fun y hy =>
      hx y (.step (h := h) trivial (hh ▸ .refl _) hy)
    obtain ⟨h3, h4⟩ := ih x (fun y hy => hx y hy.succ) h hh
    obtain ⟨e, b⟩ := h
    have hb : mirror (e, b) = (e, !b) := rfl
    rw [hb] at h2 h4 ⊢
    rw [mem_halves_succ, mem_halves_succ, mem_halves_succ, mem_halves_succ, Bool.not_not, hh,
      h1, h2, h3, h4]
    exact ⟨Iff.rfl, Iff.rfl⟩

variable (ends O num) in
/-- The correction read off after `n` rounds of growth. -/
noncomputable def corrAt (σ : V → F2) (ε : Finset E) (n : ℕ) : E → F2 :=
  corr ends (fix ends O num (grownAt ends O σ ε n) σ)

/-- The automaton on two sets of edges that agree on a closed set of vertices. -/
theorem iterate_comm_congr {X X' : Finset E} {σ σ' : V → F2} {N : V → Prop}
    (hX : ∀ g : E × Bool, N (endOf ends g) → (g.1 ∈ X ↔ g.1 ∈ X'))
    (hN : ∀ g : E × Bool, N (endOf ends g) → g.1 ∈ X → N (endOf ends (mirror g)))
    (hσ : ∀ v, N v → σ v = σ' v) (k : ℕ) :
    let s := (comm ends O num X σ)^[k] (start O num)
    let s' := (comm ends O num X' σ')^[k] (start O num)
    (∀ v, N v → s.lab v = s'.lab v ∧ s.par v = s'.par v ∧ s.y v = s'.y v ∧ s.act v = s'.act v) ∧
      (∀ v h, s.par v = some h → h.1 ∈ X ∧ endOf ends h = v) ∧
      (∀ v h, s'.par v = some h → h.1 ∈ X' ∧ endOf ends h = v) := by
  induction k with
  | zero =>
    exact ⟨fun v _ => ⟨rfl, rfl, rfl, rfl⟩, fun v h hh => by simp [start] at hh,
      fun v h hh => by simp [start] at hh⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    set s := (comm ends O num X σ)^[k] (start O num)
    set s' := (comm ends O num X' σ')^[k] (start O num)
    obtain ⟨h1, h2, h3⟩ := ih
    have hpar : ∀ (Y : Finset E) (τ : V → F2) (r : Cell V E) v h,
        (comm ends O num Y τ r).par v = some h → h.1 ∈ Y ∧ endOf ends h = v := by
      intro Y τ r v h hh
      change newPar ends O num Y r.lab v = some h at hh
      unfold newPar at hh
      split_ifs at hh
      exact mem_links.1 (mem_filter.1 (pick_mem hh)).1
    refine ⟨fun v hv => ?_, hpar X σ s, hpar X' σ' s'⟩
    have hlinks : links ends X v = links ends X' v := by
      ext h
      rw [mem_links, mem_links]
      exact and_congr_left fun hh => hX h (hh ▸ hv)
    have hnb : ∀ h ∈ links ends X v, N (endOf ends (mirror h)) := fun h hh => by
      obtain ⟨h4, h5⟩ := mem_links.1 hh
      exact hN h (h5 ▸ hv) h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · change newLab ends O num X s.lab v = newLab ends O num X' s'.lab v
      unfold newLab
      congr 2
      rw [← hlinks]
      exact image_congr fun h hh => by rw [(h1 _ (hnb h hh)).1]
    · change newPar ends O num X s.lab v = newPar ends O num X' s'.lab v
      unfold newPar
      rw [← hlinks, (h1 v hv).1]
      congr 2
      exact filter_congr fun h hh => by rw [(h1 _ (hnb h hh)).1]
    · change newY ends O σ s.par s.y v = newY ends O σ' s'.par s'.y v
      unfold newY
      rw [hσ v hv, sum_filter, sum_filter]
      congr 2
      refine sum_congr rfl fun h _ => ?_
      by_cases hh : endOf ends h = v
      · by_cases hhX : h.1 ∈ X
        · have h4 := h1 _ (hnb h (mem_links.2 ⟨hhX, hh⟩))
          rw [h4.2.1, h4.2.2.1]
        · have h5 : s.par (endOf ends (mirror h)) ≠ some (mirror h) := fun h' =>
            hhX (h2 _ _ h').1
          have h6 : s'.par (endOf ends (mirror h)) ≠ some (mirror h) := fun h' =>
            hhX ((hX h (hh ▸ hv)).2 (h3 _ _ h').1)
          simp [h5, h6]
      · simp [hh]
    · change newAct ends O s.par s.y s.act v = newAct ends O s'.par s'.y s'.act v
      unfold newAct
      rw [(h1 v hv).2.1, (h1 v hv).2.2.1]
      cases hp : s'.par v with
      | none => rfl
      | some h =>
        obtain ⟨h4, h5⟩ := h3 v h hp
        have h6 := h1 _ (hnb h (mem_links.2 ⟨(hX h (h5 ▸ hv)).2 h4, h5⟩))
        simp only [h6.2.2.2]

/-- **Locality of the correction**: after `n` rounds the correction on `e` is the same for every
syndrome that agrees with `σ` within `n` hops of an end of `e`. -/
theorem corrAt_congr {σ σ' : V → F2} {ε : Finset E} {n : ℕ} {e : E}
    (h : ∀ y, Hop ends (ufErasure ends O σ ε) n (ends e).1 y → σ y = σ' y) :
    corrAt ends O num σ ε n e = corrAt ends O num σ' ε n e := by
  set U := ufErasure ends O σ ε
  set N : V → Prop := (LabelledCycles.graph ends U).Reachable (ends e).1 with hNdef
  have hX : ∀ g : E × Bool, N (endOf ends g) →
      (g.1 ∈ grownAt ends O σ ε n ↔ g.1 ∈ grownAt ends O σ' ε n) := by
    intro g hg
    obtain ⟨h1, h2⟩ := halves_congr n _ (fun y hy => h y (hy.of_reachable hg)) g rfl
    unfold grownAt
    rw [mem_grownEdges_half, mem_grownEdges_half, h1, h2]
  have hN : ∀ g : E × Bool, N (endOf ends g) → g.1 ∈ grownAt ends O σ ε n →
      N (endOf ends (mirror g)) := fun g hg hgX =>
    hg.trans (endOf_reachable (grownAt_subset_ufErasure n hgX))
  obtain ⟨h1, h2, h3⟩ := iterate_comm_congr (O := O) (num := num) hX hN
    (fun v hv => h v (.base hv)) (3 * Fintype.card V + 4)
  unfold corrAt corr ClusterAutomaton.fix
  refine sum_congr rfl fun b _ => ?_
  have he1 : N (ends e).1 := .refl _
  by_cases heX : e ∈ grownAt ends O σ ε n
  · have he2 : N (ends e).2 := hN (e, false) he1 heX
    have h4 := h1 (endOf ends (e, b)) (by cases b <;> assumption)
    rw [h4.2.1, h4.2.2.1]
  · rw [ite_eq_right fun h' => heX (h2 _ _ h').1,
      ite_eq_right fun h' => heX ((hX (e, false) he1).2 (h3 _ (e, b) h').1)]

/-! ### Long paths with few hops have dense witnesses -/

omit [DecidableEq E] [Fintype V] in
/-- A vector whose only boundary vertices are `x` and possibly `y` has at least `dist x y` edges. -/
theorem dist_le_card [Finite V] (hO : ∀ v, ¬ O v) {c : E → F2} {x y : V} (hx : relBd ends O c x = 1)
    (hc : ∀ w, w ≠ x → w ≠ y → relBd ends O c w = 0) :
    (LabelledCycles.graph ends univ).dist x y ≤ #(univ.filter (c · ≠ 0)) := by
  classical
  have := Fintype.ofFinite V
  set G := LabelledCycles.graph ends (univ : Finset E) with hG
  set ℓ := G.dist x y with hℓ
  have hcross : ∀ j < ℓ, ∃ f, c f ≠ 0 ∧ min (G.dist x (ends f).1) (G.dist x (ends f).2) = j := by
    intro j hj
    set N := (cluster ends univ x).filter fun w => G.dist x w ≤ j with hN
    have hyN : y ∉ N := fun hw => by have := (mem_filter.1 hw).2; omega
    have hxN : x ∈ N := mem_filter.2 ⟨self_mem_cluster _ x, by simp⟩
    have hsum : ∑ w ∈ N, relBd ends O c w = 1 := by
      rw [sum_eq_single_of_mem x hxN fun w hw hwx => hc w hwx fun h => hyN (h ▸ hw), hx]
    rw [sum_relBd_eq fun v _ => hO v] at hsum
    obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    refine ⟨f, hne, ?_⟩
    have key : ∀ b, endOf ends (mirror (f, b)) ∈ N → endOf ends (f, b) ∉ N →
        G.dist x (endOf ends (mirror (f, b))) = j ∧ G.dist x (endOf ends (f, b)) = j + 1 := by
      intro b h1 h2
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      have h5 := dist_le_succ (ends := ends) (h := (f, b)) (mem_univ _) (mem_cluster.1 h3)
      rw [← hG] at h5
      have h6 : endOf ends (f, b) ∈ cluster ends univ x :=
        mem_cluster.2 ((mem_cluster.1 h3).trans (endOf_reachable (h := (f, b)) (mem_univ _)).symm)
      have h7 : j < G.dist x (endOf ends (f, b)) := by
        by_contra h
        exact h2 (mem_filter.2 ⟨h6, not_lt.1 h⟩)
      omega
    have hcr := (mem_filter.1 hf).2
    unfold Crosses at hcr
    by_cases h1 : (ends f).1 ∈ N
    · have h2 : (ends f).2 ∉ N := fun h => hcr ⟨fun _ => h, fun _ => h1⟩
      obtain ⟨h3, h4⟩ := key true h1 h2
      change G.dist x (ends f).1 = j at h3
      change G.dist x (ends f).2 = j + 1 at h4
      omega
    · have h2 : (ends f).2 ∈ N := by
        by_contra h
        exact hcr ⟨fun h' => absurd h' h1, fun h' => absurd h' h⟩
      obtain ⟨h3, h4⟩ := key false h2 h1
      change G.dist x (ends f).2 = j at h3
      change G.dist x (ends f).1 = j + 1 at h4
      omega
  rw [← card_range ℓ]
  refine (card_le_card fun j hj => ?_).trans (card_image_le (s := univ.filter (c · ≠ 0))
    (f := fun f => min (G.dist x (ends f).1) (G.dist x (ends f).2)))
  obtain ⟨f, hf, h⟩ := hcross j (mem_range.1 hj)
  exact mem_image.2 ⟨f, mem_filter.2 ⟨mem_univ _, hf⟩, h⟩

omit [DecidableEq E] in
/-- A shortest path in the hop distance: a vector `p` in the forest, with at most two boundary
vertices in every cluster of `U`, and at most `n` further edges, all with the property `Q`. -/
theorem exists_path_data (hO : ∀ v, ¬ O v) {U F : Finset E} {Q : E → Prop}
    (hreal : ∀ c ∈ supp U, ∃ a ∈ supp F, relBd ends O a = relBd ends O c) {y : V} (n : ℕ) :
    ∀ x, HopIn ends U Q n x y → (∀ m < n, ¬ HopIn ends U Q m x y) →
      ∃ p ∈ supp F, ∃ g : E → F2, ∃ B : Finset V, #(univ.filter (g · ≠ 0)) ≤ n ∧
        (∀ e, g e ≠ 0 → Q e) ∧
        relBd ends O (p + g) = EndpointPairing.mark x y ∧ (∀ v, relBd ends O p v ≠ 0 → v ∈ B) ∧
        (∀ u, #(B ∩ cluster ends U u) ≤ 2) ∧ ∀ w ∈ B, HopIn ends U Q n w y := by
  classical
  have hbd : ∀ c : E → F2, relBd ends O c = bd ends c := fun c => by
    funext v; rw [relBd_eq_ite, ite_eq_right (hO v)]
  have hpath : ∀ x x', (LabelledCycles.graph ends U).Reachable x x' →
      ∃ p ∈ supp F, relBd ends O p = EndpointPairing.mark x x' := fun x x' h => by
    obtain ⟨c, hc, hc'⟩ := bd_of_reachable h
    obtain ⟨p, hp, hp'⟩ := hreal c hc
    exact ⟨p, hp, by rw [hp', hbd, hc']⟩
  have hmark : ∀ a b v : V, EndpointPairing.mark a b v ≠ 0 → v ∈ ({a, b} : Finset V) := by
    intro a b v hv
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact hv (by simp [EndpointPairing.mark, h.1, h.2])
  induction n with
  | zero =>
    intro x hx _
    cases hx with
    | base h =>
      obtain ⟨p, hp, hp'⟩ := hpath x y h
      refine ⟨p, hp, 0, {x, y}, by simp, by simp, by rw [add_zero, hp'],
        fun v hv => ?_, fun u => ?_, ?_⟩
      · rw [hp'] at hv; exact hmark x y v hv
      · exact (card_le_card inter_subset_left).trans card_le_two
      · intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact .base h
        · rw [mem_singleton.1 hw]; exact .base (.refl _)
  | succ n ih =>
    intro x hx hmin
    cases hx with
    | base h => exact absurd (.base h) (hmin 0 (Nat.succ_pos n))
    | @step _ _ _ h hQ hxb hy =>
      have hmin' : ∀ m < n, ¬ HopIn ends U Q m (endOf ends (mirror h)) y := fun m hm h' =>
        hmin (m + 1) (by omega) (.step hQ hxb h')
      obtain ⟨p, hp, g, B, hg, hgQ, hpg, hpB, hB2, hBy⟩ := ih _ hy hmin'
      obtain ⟨p₀, hp₀, hp₀'⟩ := hpath _ _ hxb
      refine ⟨p₀ + p, Submodule.add_mem _ hp₀ hp, g + Pi.single h.1 1,
        B ∪ {x, endOf ends h}, ?_, fun e he => ?_, ?_, ?_, ?_, ?_⟩
      · refine (card_le_card (t := univ.filter (g · ≠ 0) ∪ {h.1}) fun e he => ?_).trans
          ((card_union_le _ _).trans (by rw [card_singleton]; omega))
        by_contra hne
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton, not_or,
          not_not] at hne
        exact (mem_filter.1 he).2 (by simp [hne.1, hne.2])
      · by_cases heh : e = h.1
        · exact heh ▸ hQ
        · exact hgQ e (by simpa [heh] using he)
      · have h1 : relBd ends O (Pi.single h.1 1) =
            EndpointPairing.mark (endOf ends h) (endOf ends (mirror h)) := by
          rw [hbd, bd_single]
          obtain ⟨e, b⟩ := h
          cases b
          · rfl
          · exact EndpointPairing.mark_comm _ _
        rw [show p₀ + p + (g + Pi.single h.1 1) = p₀ + Pi.single h.1 1 + (p + g) by abel,
          map_add, map_add, hpg, hp₀', h1, mark_add_mark, mark_add_mark]
      · intro v hv
        rw [map_add, Pi.add_apply] at hv
        by_cases h1 : relBd ends O p v = 0
        · rw [h1, add_zero, hp₀'] at hv
          exact mem_union_right _ (hmark _ _ v hv)
        · exact mem_union_left _ (hpB v h1)
      · intro u
        by_cases hu : x ∈ cluster ends U u
        · -- the rest of the path does not return to this cluster
          refine (card_le_card (t := {x, endOf ends h}) fun w hw => ?_).trans card_le_two
          obtain ⟨hwB, hwu⟩ := mem_inter.1 hw
          rcases mem_union.1 hwB with hwB | hwB
          · exact absurd ((hBy w hwB).of_reachable
              ((mem_cluster.1 hu).symm.trans (mem_cluster.1 hwu))) (hmin n (Nat.lt_succ_self n))
          · exact hwB
        · refine (card_le_card fun w hw => ?_).trans (hB2 u)
          obtain ⟨hwB, hwu⟩ := mem_inter.1 hw
          rcases mem_union.1 hwB with hwB | hwB
          · exact mem_inter.2 ⟨hwB, hwu⟩
          · exfalso
            rcases mem_insert.1 hwB with rfl | hwB
            · exact hu hwu
            · rw [mem_singleton.1 hwB] at hwu
              exact hu (mem_cluster.2 ((mem_cluster.1 hwu).trans hxb.symm))
      · intro w hw
        rcases mem_union.1 hw with hw | hw
        · exact (hBy w hw).succ
        · rcases mem_insert.1 hw with rfl | hw
          · exact .step hQ hxb hy
          · rw [mem_singleton.1 hw]; exact .step hQ (.refl _) hy

/-- A path from `x` to `y` whose edges outside the final erasure have the property `Q` gives a
connected set of at least as many edges as the distance `ℓ ≥ 1` of `x` and `y`: at most five times
as many as its faults, and at most `n` further edges with the property `Q`. -/
theorem exists_witness_of_hopIn (hO : ∀ v, ¬ O v) {z : E → F2} {ε : Finset E} {Q : E → Prop}
    {n : ℕ} {x y : V} (h : HopIn ends (ufErasure ends O (relBd ends O z) ε) Q n x y)
    (h1 : 1 ≤ (LabelledCycles.graph ends univ).dist x y) :
    ∃ T A : Finset E, (LabelledCycles.graph ends univ).dist x y ≤ #T ∧
      (edgeGraph ends O).IsConnectedFinset T ∧ #T ≤ 5 * #(T ∩ faults z ε) + #A ∧ #A ≤ n ∧
      ∀ e ∈ A, Q e ∧ z e = 0 := by
  classical
  obtain ⟨F, hF, hFU, hs, hreal, C, hC, hCz⟩ :=
    exists_growthForest_realising (ends := ends) (O := O) z ε
  set U := ufErasure ends O (relBd ends O z) ε with hU
  set ℓ := (LabelledCycles.graph ends (univ : Finset E)).dist x y
  have hex : ∃ m, HopIn ends U Q m x y := ⟨n, h⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, HopIn ends U Q m x y ∧ ∀ k < m, ¬ HopIn ends U Q k x y :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hmn : m ≤ n := by
    by_contra h'
    exact hmin n (not_le.1 h') h
  obtain ⟨p, hp, g, B, hg, hgQ, hpg, hpB, hB2, -⟩ := exists_path_data hO hreal m x hm hmin
  have hxy : x ≠ y := by rintro rfl; simp [ℓ] at h1
  have hbx : relBd ends O (p + g) x = 1 := by
    rw [hpg]; simp [EndpointPairing.mark, hxy]
  -- an edge of the path at `x`
  obtain ⟨e₀, he₀, hpe₀⟩ : ∃ e₀, Crosses ends {x} e₀ ∧ (p + g) e₀ ≠ 0 := by
    have h2 := sum_relBd_eq (ends := ends) (O := O) (N := {x}) (fun w _ => hO w) (p + g)
    rw [sum_singleton, hbx] at h2
    obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero (h2.symm.trans_ne one_ne_zero)
    exact ⟨f, (mem_filter.1 hf).2, hne⟩
  have he₀x : Inc ends e₀ x := by
    unfold Crosses at he₀
    simp only [mem_singleton] at he₀
    unfold Inc
    tauto
  set A : Finset E := univ.filter fun e => g e ≠ 0 ∧ z e = 0 with hA
  set P : E → Prop := fun e =>
    (Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0) ∨ e ∈ A with hPdef
  have hPpg : ∀ e, (p + g) e ≠ 0 → P e := fun e he => by
    by_cases hpe : p e = 0
    · by_cases hz : z e = 0
      · exact Or.inr (mem_filter.2 ⟨mem_univ _, by simpa [hpe] using he, hz⟩)
      · exact Or.inl (Or.inr hz)
    · exact Or.inl (Or.inl (.base hpe))
  obtain ⟨T, hconn, he₀T, hTP, hT⟩ := exists_component (ends := ends) (O := O) (P := P)
    (hPpg e₀ hpe₀)
  have hcard := card_component_le hF hFU hs hC hCz hp hpB hB2 hTP hT
  -- the part of the path in `T` reaches from `x` to `y`
  have hlen : ℓ ≤ #T := by
    refine (dist_le_card hO (c := T.piecewise (p + g) 0) (x := x) (y := y) ?_
      fun w hwx hwy => ?_).trans (card_le_card fun e he => ?_)
    · rcases relBd_component hT hPpg (hO x) with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h, hbx]
      · exact absurd he₀x (h e₀ he₀T (hPpg e₀ hpe₀))
    · rcases relBd_component hT hPpg (hO w) with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h, hpg]; simp [EndpointPairing.mark, hwx, hwy]
      · exact h
    · by_contra heT
      exact (mem_filter.1 he).2 (by simp [heT])
  have hAg : #A ≤ #(univ.filter (g · ≠ 0)) := card_le_card fun e he =>
    mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.1⟩
  exact ⟨T, A, hlen, hconn, hcard, by omega, fun e he =>
    ⟨hgQ e (mem_filter.1 he).2.1, (mem_filter.1 he).2.2⟩⟩

/-- **Long paths with few hops have a dense connected witness.** If `y` is within `n` hops of `x`
for the final erasure of the growth, but at distance `ℓ ≥ 2n`, `ℓ ≥ 1`, in the graph, there is a
connected set of at least `ℓ` edges, at least one tenth of them faults. -/
theorem exists_witness_of_hop (hO : ∀ v, ¬ O v) {z : E → F2} {ε : Finset E} {n : ℕ} {x y : V}
    (h : Hop ends (ufErasure ends O (relBd ends O z) ε) n x y)
    (hn : 2 * n ≤ (LabelledCycles.graph ends univ).dist x y)
    (h1 : 1 ≤ (LabelledCycles.graph ends univ).dist x y) :
    ∃ T : Finset E, (LabelledCycles.graph ends univ).dist x y ≤ #T ∧
      (edgeGraph ends O).IsConnectedFinset T ∧ #T ≤ 10 * #(T ∩ faults z ε) := by
  obtain ⟨T, A, h2, h3, h4, h5, -⟩ := exists_witness_of_hopIn hO h h1
  exact ⟨T, h2, h3, by omega⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A path in `U` and further edges with the property `Q`. -/
theorem exists_hopIn {U X : Finset E} {Q : E → Prop} (hX : ∀ e ∈ X, e ∈ U ∨ Q e) {x y : V}
    (h : (LabelledCycles.graph ends X).Reachable x y) : ∃ n, HopIn ends U Q n x y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact ⟨0, .base (.refl _)⟩
  | cons hadj _ ih =>
    obtain ⟨n, ih⟩ := ih
    obtain ⟨g, hg, h1, h2⟩ := exists_half_of_adj hadj.symm
    subst h1 h2
    rcases hX _ hg with h | h
    · exact ⟨n, ih.of_reachable (endOf_reachable h)⟩
    · exact ⟨n + 1, .step h (.refl _) ih⟩

/-- **The residual error does not reach far without a dense connected witness.** If `x` and `y` are
joined by edges of the error and of the final erasure, and have distance `ℓ ≥ 1`, there is a
connected set of at least `ℓ` edges, at least one fifth of them faults. -/
theorem exists_witness_of_residual (hO : ∀ v, ¬ O v) {z : E → F2} {ε X : Finset E}
    (hX : ∀ e ∈ X, e ∈ ufErasure ends O (relBd ends O z) ε ∨ z e ≠ 0) {x y : V}
    (h : (LabelledCycles.graph ends X).Reachable x y)
    (h1 : 1 ≤ (LabelledCycles.graph ends univ).dist x y) :
    ∃ T : Finset E, (LabelledCycles.graph ends univ).dist x y ≤ #T ∧
      (edgeGraph ends O).IsConnectedFinset T ∧ #T ≤ 5 * #(T ∩ faults z ε) := by
  obtain ⟨n, hn⟩ := exists_hopIn (Q := (z · ≠ 0)) hX h
  obtain ⟨T, A, h2, h3, h4, -, h5⟩ := exists_witness_of_hopIn hO hn h1
  have hA : A = ∅ := eq_empty_of_forall_notMem fun e he => (h5 e he).1 (h5 e he).2
  rw [hA, card_empty] at h4
  exact ⟨T, h2, h3, h4⟩

end UnionFind
