/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Witness

/-!
# Accounting for growing clusters, without parity

`FTQCLean/Binary/UnionFind/Witness.lean` bounds the number of edges that the union-find decoder of
a graph uses by the number of active clusters, where a cluster is active if its syndrome is odd.
Here the same primal-dual accounting (Goemans–Williamson) is proved for an arbitrary notion of
activity. It is used for decoders of general codes, where a cluster is active if its syndrome has
no solution inside it.

Let `K 0 ⊆ K 1 ⊆ …` be edge sets, the *cluster* of a vertex at time `τ` being its connected
component in `K τ`, and let `F` be a forest that spans every `K τ`. Some clusters are *active*, and
some vertices are *cores*: a core at time `τ` lies in an active cluster at all times up to `τ`,
every active cluster contains a core, and every edge that is new at time `τ + 1` has an end in a
cluster that is active at time `τ`.

`Link` is the least set of edges of `F` with the following paths of `F`: between two cores of time
`τ` that lie in one cluster at time `τ + 1`; from an edge of `Link` that leaves an active cluster to
the cores of the cluster; and between the ends of the given segments `Seg`, at most one in each
cluster of the last time `R`.

## Main result

* `card_new_le`: in a connected part `Z` of `Link`, at most `4 a` edges are new at time `τ + 1`,
  where `a` is the number of active clusters at time `τ` with a core touched by `Z`.
-/

open Finset Peeling UnionFind

namespace ForestMoat

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The data of a growth process with activity. -/
structure Process (ends : E → V × V) where
  /-- The edges inside clusters at each time. -/
  K : ℕ → Finset E
  mono : Monotone K
  /-- A forest that spans the clusters at all times. -/
  F : Finset E
  forest : IsForest ends (fun _ => False) F
  spans : ∀ τ, Spans ends (fun _ => False) (K τ) (F ∩ K τ)
  /-- The active clusters. -/
  Act : ℕ → Finset V → Prop
  /-- The cores. -/
  core : ℕ → V → Prop
  core_anti : ∀ {τ τ' w}, τ' ≤ τ → core τ w → core τ' w
  act_of_core : ∀ {τ w}, core τ w → Act τ (cluster ends (K τ) w)
  exists_core : ∀ {τ v}, Act τ (cluster ends (K τ) v) → ∃ w ∈ cluster ends (K τ) v, core τ w
  act_of_new : ∀ {τ e}, e ∈ K (τ + 1) → e ∉ K τ →
    ∃ x, Inc ends e x ∧ Act τ (cluster ends (K τ) x)
  /-- The last time. -/
  R : ℕ
  /-- The segments. -/
  Seg : V → V → Prop
  seg_mem : ∀ {x y}, Seg x y → y ∈ cluster ends (K R) x
  seg_unique : ∀ {x y x' y'}, Seg x y → Seg x' y' → x' ∈ cluster ends (K R) x → x = x' ∧ y = y'

namespace Process

variable {ends : E → V × V} (P : Process ends)

/-- The cluster of `v` at time `τ`. -/
noncomputable abbrev cl (τ : ℕ) (v : V) : Finset V := cluster ends (P.K τ) v

/-- `q` is the path of the forest from `u` to `v` inside `K τ`. -/
def IsPath (τ : ℕ) (u v : V) (q : E → F2) : Prop :=
  q ∈ supp (P.F ∩ P.K τ) ∧ bd ends q = EndpointPairing.mark u v

/-- The linked edges. -/
inductive Link : E → Prop
  | group {τ : ℕ} {u v : V} {q : E → F2} {e : E} : P.core τ u → P.core τ v → v ∈ P.cl (τ + 1) u →
      P.IsPath (τ + 1) u v q → q e ≠ 0 → Link e
  | attach {τ : ℕ} {w x : V} {f : E} {q : E → F2} {e : E} : Link f → Inc ends f x →
      Crosses ends (P.cl τ w) f → x ∈ P.cl τ w → P.core τ w → P.IsPath τ w x q → q e ≠ 0 → Link e
  | seg {x y : V} {q : E → F2} {e : E} : P.Seg x y → P.IsPath P.R x y q → q e ≠ 0 → Link e

variable {P}

theorem exists_isPath {τ : ℕ} {u v : V} (h : v ∈ P.cl τ u) : ∃ q, P.IsPath τ u v q := by
  obtain ⟨q₀, hq₀, hbd⟩ := bd_of_reachable (mem_cluster.1 h)
  obtain ⟨q, hq, hrel⟩ := (P.spans τ).2 q₀ hq₀
  exact ⟨q, hq, hrel.trans hbd⟩

theorem IsPath.mem {τ : ℕ} {u v : V} {q : E → F2} (h : P.IsPath τ u v q) {e : E} (he : q e ≠ 0) :
    e ∈ P.F ∧ e ∈ P.K τ := by
  by_contra hn
  exact he (h.1 e fun h' => hn (mem_inter.1 h'))

theorem Link.mem_forest {e : E} (h : P.Link e) : e ∈ P.F := by
  cases h with
  | group _ _ _ hq he => exact (hq.mem he).1
  | attach _ _ _ _ _ hq he => exact (hq.mem he).1
  | seg _ hq he => exact (hq.mem he).1

theorem cl_mono {τ τ' : ℕ} (h : τ ≤ τ') (v : V) : P.cl τ v ⊆ P.cl τ' v :=
  cluster_mono (P.mono h) v

theorem cl_eq {τ : ℕ} {v w : V} (h : w ∈ P.cl τ v) : P.cl τ w = P.cl τ v := cluster_eq_of_mem h

/-- A path that leaves `N` and has no end in `N` leaves it twice. -/
theorem IsPath.exists_ne {τ : ℕ} {u v : V} {q : E → F2} (h : P.IsPath τ u v q) {N : Finset V}
    (hu : u ∉ N) (hv : v ∉ N) {e : E} (he : q e ≠ 0) (hN : Crosses ends N e) :
    ∃ f, f ≠ e ∧ q f ≠ 0 ∧ Crosses ends N f := by
  classical
  by_contra hno
  push Not at hno
  have h1 := sum_relBd_eq (ends := ends) (O := fun _ => False) (N := N) (fun _ _ h => h) q
  have h2 : ∑ w ∈ N, relBd ends (fun _ => False) q w = 0 := by
    change ∑ w ∈ N, bd ends q w = 0
    rw [h.2, sum_mark]
    simp [hu, hv]
  rw [h2, sum_eq_single_of_mem e (mem_filter.2 ⟨mem_univ _, hN⟩) fun f hf hne => by
    by_contra hq
    exact hno f hne hq (mem_filter.1 hf).2] at h1
  exact he h1.symm

/-- An end of a path is an end of one of its edges. -/
theorem IsPath.exists_inc {τ : ℕ} {u v : V} {q : E → F2} (h : P.IsPath τ u v q) (hne : u ≠ v) :
    ∃ e, q e ≠ 0 ∧ Inc ends e u := by
  by_contra hno
  push Not at hno
  have h1 : bd ends q u = bd ends 0 u := relBd_congr fun e he => by
    by_contra hq; exact hno e hq he
  rw [h.2, map_zero] at h1
  simp [EndpointPairing.mark, hne] at h1

theorem IsPath.symm {τ : ℕ} {u v : V} {q : E → F2} (h : P.IsPath τ u v q) : P.IsPath τ v u q :=
  ⟨h.1, h.2.trans (add_comm _ _)⟩

/-- An edge of the forest that is not in `K τ` leaves the clusters of its ends. -/
theorem crosses_of_notMem {τ : ℕ} {e : E} (heF : e ∈ P.F) (he : e ∉ P.K τ) {x : V}
    (hx : Inc ends e x) : Crosses ends (P.cl τ x) e := by
  have h := notMem_cluster_of_forest P.forest (P.spans τ) heF he
  rintro hiff
  rcases hx with rfl | rfl
  · exact h (hiff.1 (self_mem_cluster _ _))
  · have h1 := hiff.2 (self_mem_cluster _ _)
    refine h ?_
    change _ ∈ P.cl τ _
    rw [cl_eq h1]
    exact self_mem_cluster _ _

/-! ### A connected part of the linked edges -/

/-- `Z` is a part of the linked edges closed under sharing a vertex, and `t` says which vertices it
touches; `t` may hold for further vertices, at which every linked edge is in `Z`. -/
structure Part (P : Process ends) (Z : Finset E) (t : V → Prop) : Prop where
  link : ∀ e ∈ Z, P.Link e
  touch : ∀ e ∈ Z, ∀ x, Inc ends e x → t x
  mem : ∀ e, P.Link e → ∀ x, Inc ends e x → t x → e ∈ Z

variable {Z : Finset E} {t : V → Prop}

/-- A linked path with an edge in `Z` lies in `Z` and has its ends touched. -/
theorem Part.path_mem (hZ : P.Part Z t) {τ : ℕ} {u v : V} {q : E → F2} (h : P.IsPath τ u v q)
    (hL : ∀ e, q e ≠ 0 → P.Link e) {e : E} (he : q e ≠ 0) (heZ : e ∈ Z) :
    (∀ f, q f ≠ 0 → f ∈ Z) ∧ t u ∧ t v := by
  classical
  have hqF : q ∈ supp P.F := supp_mono inter_subset_left h.1
  have hne : u ≠ v := by
    rintro rfl
    have h0 : q = 0 := P.forest.eq_of_relBd_eq hqF (Submodule.zero_mem _) (by
      rw [map_zero]; exact h.2.trans (mark_self u))
    exact he (by rw [h0]; rfl)
  have hU : IsUnionOfComponents ends (fun _ => False) P.Link Z := fun a b x _ hb _ ha' hb' haZ =>
    hZ.mem b hb x hb' (hZ.touch a haZ x ha')
  set q' : E → F2 := Z.piecewise q 0 with hq'
  have hq'F : q' ∈ supp P.F := fun f hf => by
    by_cases hfZ : f ∈ Z <;> simp [hq', hfZ, hqF f hf]
  have hbd : ∀ x, bd ends q' x = bd ends q x ∨ bd ends q' x = 0 := fun x => by
    rcases relBd_component hU hL (w := x) (fun h => h) with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  have hsum : bd ends q' u + bd ends q' v = 0 := by
    have h1 := sum_relBd_eq (ends := ends) (O := fun _ => False) (N := univ) (fun _ _ h => h) q'
    rw [filter_false_of_mem (fun f _ => by simp [Crosses]), sum_empty] at h1
    rw [← h1, ← sum_pair hne]
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    simp only [mem_insert, mem_singleton, not_or] at hx
    rcases hbd x with h2 | h2
    · refine h2.trans ?_
      rw [h.2]
      simp [EndpointPairing.mark, hx.1, hx.2]
    · exact h2
  have hu1 : bd ends q u = 1 := by rw [h.2]; simp [EndpointPairing.mark, hne]
  have hv1 : bd ends q v = 1 := by rw [h.2]; simp [EndpointPairing.mark, hne.symm]
  have hother : ∀ x, x ≠ u → x ≠ v → bd ends q' x = 0 := fun x hx hx' => by
    rcases hbd x with h2 | h2
    · rw [h2, h.2]; simp [EndpointPairing.mark, hx, hx']
    · exact h2
  have hqq : q' = q := by
    refine P.forest.eq_of_relBd_eq hq'F hqF (funext fun x => ?_)
    change bd ends q' x = bd ends q x
    rcases hbd u with hu | hu
    · have hv : bd ends q' v = bd ends q v := by
        rcases hbd v with hv | hv
        · exact hv
        · rw [hu, hu1, hv] at hsum
          exact absurd hsum (by decide)
      by_cases hx : x = u
      · rw [hx, hu]
      · by_cases hx' : x = v
        · rw [hx', hv]
        · rw [hother x hx hx', h.2]
          simp [EndpointPairing.mark, hx, hx']
    · have hv : bd ends q' v = 0 := by rwa [hu, zero_add] at hsum
      have h0 : q' = 0 := P.forest.eq_of_relBd_eq hq'F (Submodule.zero_mem _) (by
        rw [map_zero]
        funext y
        change bd ends q' y = 0
        by_cases hx : y = u
        · rw [hx, hu]
        · by_cases hx' : y = v
          · rw [hx', hv]
          · exact hother y hx hx')
      have h1 := congrFun h0 e
      simp only [hq', heZ, piecewise_eq_of_mem, Pi.zero_apply] at h1
      exact absurd h1 he
  have hall : ∀ f, q f ≠ 0 → f ∈ Z := fun f hf => by
    by_contra hfZ
    rw [← hqq] at hf
    simp [hq', hfZ] at hf
  refine ⟨hall, ?_, ?_⟩
  · obtain ⟨f, hf, hfu⟩ := h.exists_inc hne
    exact hZ.touch f (hall f hf) u hfu
  · obtain ⟨f, hf, hfv⟩ := h.symm.exists_inc hne.symm
    exact hZ.touch f (hall f hf) v hfv

/-- If one end of a linked path is touched, so is the other. -/
theorem Part.touch_of_path (hZ : P.Part Z t) {τ : ℕ} {u v : V} {q : E → F2} (h : P.IsPath τ u v q)
    (hL : ∀ e, q e ≠ 0 → P.Link e) (hu : t u) : t v := by
  by_cases hne : u = v
  · exact hne ▸ hu
  obtain ⟨e, he, heu⟩ := h.exists_inc hne
  exact (hZ.path_mem h hL he (hZ.mem e (hL e he) u heu hu)).2.2

/-- An active cluster that an edge of `Z` leaves has a touched core. -/
theorem Part.exists_touched_core (hZ : P.Part Z t) {τ : ℕ} {e : E} (he : e ∈ Z) {x : V}
    (hx : Inc ends e x) (hcr : Crosses ends (P.cl τ x) e) (hact : P.Act τ (P.cl τ x)) :
    ∃ w ∈ P.cl τ x, P.core τ w ∧ t w := by
  obtain ⟨w, hw, hcore⟩ := P.exists_core hact
  have hcl := cl_eq hw
  have hxw : x ∈ P.cl τ w := hcl ▸ self_mem_cluster _ _
  obtain ⟨q, hq⟩ := exists_isPath hxw
  exact ⟨w, hw, hcore, hZ.touch_of_path hq.symm
    (fun f hf => .attach (hZ.link e he) hx (hcl ▸ hcr) hxw hcore hq hf) (hZ.touch e he x hx)⟩

/-- The end of a segment lies in the inactive cluster `N` that its path leaves. -/
def Exceptional (P : Process ends) (Z : Finset E) (τ : ℕ) (N : Finset V) : Prop :=
  ∃ x y q e, P.Seg x y ∧ P.IsPath P.R x y q ∧ q e ≠ 0 ∧ e ∈ Z ∧ e ∉ P.K τ ∧ (x ∈ N ∨ y ∈ N)

/-- **An inactive cluster that is left by an edge of `Z` is left by two**, unless it is
exceptional. -/
theorem Part.exists_ne (hZ : P.Part Z t) {τ : ℕ} {n : V} (hN : ¬ P.Act τ (P.cl τ n)) {e : E}
    (he : e ∈ Z) (hcr : Crosses ends (P.cl τ n) e) (hex : ¬ P.Exceptional Z τ (P.cl τ n)) :
    ∃ f ∈ Z, f ≠ e ∧ Crosses ends (P.cl τ n) f := by
  have hcore : ∀ {τ' w}, τ ≤ τ' → P.core τ' w → w ∉ P.cl τ n := fun h hw hmem =>
    hN (cl_eq hmem ▸ P.act_of_core (P.core_anti h hw))
  have heK : e ∉ P.K τ := fun h => not_crosses_of_mem h n hcr
  cases hZ.link e he with
  | @group τ' u v q _ hu hv hvu hq hqe =>
    have hL : ∀ f, q f ≠ 0 → P.Link f := fun f hf => .group hu hv hvu hq hf
    have hlt : τ ≤ τ' := by
      by_contra h
      exact heK (P.mono (by omega) (hq.mem hqe).2)
    obtain ⟨f, hne, hqf, hf⟩ := hq.exists_ne (hcore hlt hu) (hcore hlt hv) hqe hcr
    exact ⟨f, (hZ.path_mem hq hL hqe he).1 f hqf, hne, hf⟩
  | @attach τ' w x f₀ q _ hf₀ hinc hcr₀ hx hw hq hqe =>
    have hL : ∀ f, q f ≠ 0 → P.Link f := fun f hf => .attach hf₀ hinc hcr₀ hx hw hq hf
    have hlt : τ ≤ τ' := by
      by_contra h
      exact heK (P.mono (by omega) (hq.mem hqe).2)
    have hall := hZ.path_mem hq hL hqe he
    by_cases hxN : x ∈ P.cl τ n
    · refine ⟨f₀, hZ.mem f₀ hf₀ x hinc hall.2.2, ?_, ?_⟩
      · rintro rfl
        exact not_crosses_of_mem (hq.mem hqe).2 w hcr₀
      · have hsub : P.cl τ n ⊆ P.cl τ' w := by
          rw [← cl_eq hxN, ← cl_eq hx]
          exact cl_mono hlt x
        intro hiff
        refine hcr₀ ?_
        rcases hinc with rfl | rfl
        · exact iff_of_true hx (hsub (hiff.1 hxN))
        · exact iff_of_true (hsub (hiff.2 hxN)) hx
    · obtain ⟨f, hne, hqf, hf⟩ := hq.exists_ne (hcore hlt hw) hxN hqe hcr
      exact ⟨f, hall.1 f hqf, hne, hf⟩
  | @seg x y q _ hs hq hqe =>
    have hL : ∀ f, q f ≠ 0 → P.Link f := fun f hf => .seg hs hq hf
    have hxy : ¬ (x ∈ P.cl τ n ∨ y ∈ P.cl τ n) := fun h =>
      hex ⟨x, y, q, e, hs, hq, hqe, he, heK, h⟩
    rw [not_or] at hxy
    obtain ⟨f, hne, hqf, hf⟩ := hq.exists_ne hxy.1 hxy.2 hqe hcr
    exact ⟨f, (hZ.path_mem hq hL hqe he).1 f hqf, hne, hf⟩

/-- Below an edge of `Z` that is not yet in `K τ` there is a touched core of time `τ`, in the same
cluster of the last time. -/
theorem Part.exists_core_of_late (hZ : P.Part Z t) {τ : ℕ} {e : E} (he : e ∈ Z) (hτ : e ∉ P.K τ)
    (hR : e ∈ P.K P.R) {x : V} (hx : Inc ends e x) : ∃ w ∈ P.cl P.R x, P.core τ w ∧ t w := by
  classical
  have hex : ∃ s, e ∈ P.K s := ⟨P.R, hR⟩
  have hs := Nat.find_spec hex
  have hsR : Nat.find hex ≤ P.R := Nat.find_min' hex hR
  have hτs : τ < Nat.find hex := by
    by_contra h
    exact hτ (P.mono (not_lt.1 h) hs)
  obtain ⟨s, hs1⟩ : ∃ s, Nat.find hex = s + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hns : e ∉ P.K s := Nat.find_min hex (by omega)
  rw [hs1] at hs hsR
  obtain ⟨y, hy, hact⟩ := P.act_of_new hs hns
  obtain ⟨w, hw, hcore, htw⟩ := hZ.exists_touched_core he hy
    (crosses_of_notMem (hZ.link e he).mem_forest hns hy) hact
  refine ⟨w, ?_, P.core_anti (by omega) hcore, htw⟩
  have h1 : y ∈ P.cl P.R x := by
    have h2 := reachable_ends (ends := ends) hR
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact self_mem_cluster _ _
    · exact mem_cluster.2 h2
    · exact mem_cluster.2 h2.symm
    · exact self_mem_cluster _ _
  rw [← cl_eq h1]
  exact cl_mono (by omega) y hw

/-! ### Counting -/

open Classical in
/-- The active clusters at time `τ` with a touched core. -/
noncomputable def activeCores (P : Process ends) (t : V → Prop) (τ : ℕ) : Finset (Finset V) :=
  (clusters ends (P.K τ)).filter fun N => P.Act τ N ∧ ∃ w ∈ N, P.core τ w ∧ t w

theorem mem_activeCores {τ : ℕ} {N : Finset V} : N ∈ P.activeCores t τ ↔
    (∃ v, P.cl τ v = N) ∧ P.Act τ N ∧ ∃ w ∈ N, P.core τ w ∧ t w := by
  classical
  unfold activeCores
  rw [mem_filter, mem_clusters]

theorem cl_mem_activeCores {τ : ℕ} {w : V} (hw : P.core τ w) (ht : t w) :
    P.cl τ w ∈ P.activeCores t τ := by
  classical
  exact mem_filter.2 ⟨cluster_mem_clusters _ _, P.act_of_core hw, w, self_mem_cluster _ _, hw, ht⟩

open Classical in
/-- The exceptional clusters are at most twice as many as the active clusters with a touched
core. -/
theorem Part.card_exceptional_le (hZ : P.Part Z t) (τ : ℕ) (I : Finset (Finset V))
    (hI : ∀ N ∈ I, ∃ v, P.cl τ v = N) (hex : ∀ N ∈ I, P.Exceptional Z τ N) :
    #I ≤ 2 * #(P.activeCores t τ) := by
  -- the segment, the end in `N` and a core below the path
  have h : ∀ N ∈ I, ∃ (x y w : V) (b : Bool), P.Seg x y ∧ (if b then x else y) ∈ N ∧
      w ∈ P.cl P.R x ∧ P.core τ w ∧ t w := by
    intro N hN
    obtain ⟨x, y, q, e, hs, hq, hqe, he, heK, hxy⟩ := hex N hN
    obtain ⟨w, hw, hcore, htw⟩ := hZ.exists_core_of_late he heK (hq.mem hqe).2 (Or.inl rfl)
    have hin := (path_inside (K := P.K) P.forest (self_mem_cluster (P.K P.R) x) (P.seg_mem hs) hq.1
      hq.2 hqe).1
    rw [cl_eq (P := P) hin] at hw
    rcases hxy with h | h
    · exact ⟨x, y, w, true, hs, h, hw, hcore, htw⟩
    · exact ⟨x, y, w, false, hs, h, hw, hcore, htw⟩
  rcases I.eq_empty_or_nonempty with rfl | ⟨N₀, hN₀⟩
  · simp
  have : Nonempty V := ⟨(h N₀ hN₀).choose⟩
  choose! x y w b hs hb hw hcore htw using h
  have hmaps : ∀ N ∈ I, (P.cl τ (w N), b N) ∈ P.activeCores t τ ×ˢ (univ : Finset Bool) :=
    fun N hN => mem_product.2 ⟨cl_mem_activeCores (hcore N hN) (htw N hN), mem_univ _⟩
  have hinj : Set.InjOn (fun N => (P.cl τ (w N), b N)) (I : Set (Finset V)) := by
    intro N hN N' hN' heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    rw [mem_coe] at hN hN'
    by_cases hτ : τ ≤ P.R
    · have h3 : w N' ∈ P.cl P.R (w N) := cl_mono hτ _ (h1 ▸ self_mem_cluster _ _)
      have h4 : P.cl P.R (x N') = P.cl P.R (x N) := by
        rw [← cl_eq (hw N hN), ← cl_eq (hw N' hN'), cl_eq h3]
      obtain ⟨h5, h6⟩ := P.seg_unique (hs N hN) (hs N' hN') (by
        change _ ∈ P.cl P.R _
        rw [← h4]
        exact self_mem_cluster _ _)
      have hcl : ∀ N ∈ I, ∀ v ∈ N, P.cl τ v = N := by
        rintro N hN v hv
        obtain ⟨u, rfl⟩ := hI N hN
        exact cl_eq hv
      have h7 := hb N hN
      have h8 := hb N' hN'
      rw [← h5, ← h6, ← h2] at h8
      rw [← hcl N hN _ h7, ← hcl N' hN' _ h8]
    · obtain ⟨_, _, _, e, _, hq, hqe, _, heK, _⟩ := hex N hN
      exact absurd (P.mono (by omega) (hq.mem hqe).2) heK
  have := card_le_card_of_injOn _ hmaps hinj
  rwa [card_product, card_univ, Fintype.card_bool, mul_comm] at this

open Classical in
/-- **One step.** At most four edges of `Z` per active cluster with a touched core are new at time
`τ + 1`. -/
theorem Part.card_new_le (hZ : P.Part Z t) (τ : ℕ) :
    #(Z.filter fun e => e ∈ P.K (τ + 1) ∧ e ∉ P.K τ) ≤ 4 * #(P.activeCores t τ) := by
  set Y := Z.filter fun e => e ∉ P.K τ with hY
  have hYF : Y ⊆ P.F := fun e he => (hZ.link e (mem_filter.1 he).1).mem_forest
  set 𝒮 := touched ends (fun _ => False) (P.K τ) Y with h𝒮
  set 𝒜 := 𝒮.filter (P.Act τ)
  set ℐ := 𝒮.filter fun N => ¬ P.Act τ N
  have h1 : #𝒜 + #ℐ = #𝒮 := card_filter_add_card_filter_not _
  have h2 : ∑ N ∈ 𝒜, #(Y.filter (Crosses ends N)) + ∑ N ∈ ℐ, #(Y.filter (Crosses ends N)) =
      ∑ N ∈ 𝒮, #(Y.filter (Crosses ends N)) := sum_filter_add_sum_filter_not _ _ _
  have h3 : ∑ N ∈ 𝒮, #(Y.filter (Crosses ends N)) ≤ 2 * #Y := sum_degree_le (P.K τ) Y
  have h4 : #Y ≤ #𝒮 := card_le_card_touched P.forest (P.spans τ) hYF fun e he =>
    notMem_cluster_of_forest P.forest (P.spans τ) (hYF he) (mem_filter.1 he).2
  -- a cluster of `𝒮` is left by an edge of `Z`, at an end of the edge
  have hin : ∀ N ∈ 𝒮, ∃ x, P.cl τ x = N ∧ ∃ e ∈ Y, Inc ends e x ∧ Crosses ends N e := by
    intro N hN
    obtain ⟨⟨v, rfl⟩, -, e, he, hcr⟩ := mem_touched.1 hN
    obtain ⟨x, hx, hinc, -⟩ := exists_inner hcr
    exact ⟨x, cl_eq (P := P) hx, e, he, hinc, hcr⟩
  have h𝒜 : 𝒜 ⊆ P.activeCores t τ := by
    intro N hN
    obtain ⟨hN, hact⟩ := mem_filter.1 hN
    obtain ⟨x, rfl, e, he, hinc, hcr⟩ := hin N hN
    obtain ⟨w, hw, hcore, htw⟩ := hZ.exists_touched_core (mem_filter.1 he).1 hinc hcr hact
    exact mem_filter.2 ⟨cluster_mem_clusters _ _, hact, w, hw, hcore, htw⟩
  -- inactive clusters are left twice, with exceptions
  set 𝒳 := ℐ.filter (P.Exceptional Z τ)
  have h𝒳 : #𝒳 ≤ 2 * #(P.activeCores t τ) := by
    refine hZ.card_exceptional_le τ 𝒳 (fun N hN => ?_) fun N hN => (mem_filter.1 hN).2
    obtain ⟨x, hx, -⟩ := hin N (mem_filter.1 (mem_filter.1 hN).1).1
    exact ⟨x, hx⟩
  have h5 : 2 * #ℐ ≤ ∑ N ∈ ℐ, #(Y.filter (Crosses ends N)) + #𝒳 := by
    rw [show #𝒳 = ∑ N ∈ ℐ, if P.Exceptional Z τ N then 1 else 0 from card_filter _ _,
      ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun N hN => ?_
    obtain ⟨hNS, hact⟩ := mem_filter.1 hN
    obtain ⟨x, rfl, e, he, hinc, hcr⟩ := hin N hNS
    have he' : e ∈ Y.filter (Crosses ends (P.cl τ x)) := mem_filter.2 ⟨he, hcr⟩
    split_ifs with hX
    · have := card_pos.2 ⟨e, he'⟩
      omega
    · obtain ⟨f, hf, hne, hcrf⟩ := hZ.exists_ne hact (mem_filter.1 he).1 hcr hX
      have hfY : f ∈ Y := mem_filter.2 ⟨hf, fun h => not_crosses_of_mem h x hcrf⟩
      exact one_lt_card.2 ⟨f, mem_filter.2 ⟨hfY, hcrf⟩, e, he', hne⟩
  -- every new edge leaves an active cluster
  have h6 : #(Z.filter fun e => e ∈ P.K (τ + 1) ∧ e ∉ P.K τ) ≤
      ∑ N ∈ 𝒜, #(Y.filter (Crosses ends N)) := by
    refine (card_le_card fun e he => ?_).trans card_biUnion_le
    obtain ⟨heZ, heK, heK'⟩ := mem_filter.1 he
    have heY : e ∈ Y := mem_filter.2 ⟨heZ, heK'⟩
    obtain ⟨x, hx, hact⟩ := P.act_of_new heK heK'
    have hcr := crosses_of_notMem (P := P) (hYF heY) heK' hx
    exact mem_biUnion.2 ⟨P.cl τ x, mem_filter.2 ⟨mem_touched.2 ⟨⟨x, rfl⟩, fun _ _ h => h, e, heY,
      hcr⟩, hact⟩, mem_filter.2 ⟨heY, hcr⟩⟩
  have h7 := card_le_card h𝒜
  omega

end Process

end ForestMoat
