/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Growth
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Local witnesses for the growth of the union-find decoder

A uniform growth of odd clusters is a primal–dual (Goemans–Williamson) process, and its total
length is paid for by the error *globally*. Here the accounting is made local.

Let `F` be a relative forest spanning the grown edges after every round, `C` the correction
supported in `F`, and `p` a further vector supported in `F`. The set of `Linked` edges is the
least set of edges that contains the supports of `C` and `p` and, with two edges leaving a
cluster `N` without open vertices (after any round), the path of `F` inside `N` between them. Let
`Z` be a union of connected components of the linked edges together with the error `z`.

* If `N` carries an even number of syndrome vertices and the boundary of `p` has an even number
  of vertices in `N`, no cluster `N` is met by exactly one linked edge (`Linked.exists_ne`).
* If an active cluster is met by a linked edge of `Z`, it is met by an edge of the error in `Z`
  (`exists_error_of_active`).
* In every round, contracting the clusters turns the linked edges into a forest, so the average
  degree of the active clusters is at most `2`, up to the endpoints of `p` (`round_le`).

Summing over the rounds: the linked edges of `Z` outside the erasure and the error number at most
`2 + b` times the errors of `Z` outside the erasure, where `b` is the number of boundary
vertices of `p` (`card_linked_le`), and if a cluster met by `Z` is active after `t` rounds, `Z`
contains at least `(t + 1) / 2` errors outside the erasure (`rounds_lt`). The forest `F` may
contain edges of the error that are not grown.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-! ### Boundaries of restricted vectors -/

/-- `v` is an end of `e`. -/
def Inc (ends : E → V × V) (e : E) (v : V) : Prop := (ends e).1 = v ∨ (ends e).2 = v

omit [Fintype V] [DecidableEq E] in
theorem relBd_congr {z z' : E → F2} {v : V} (h : ∀ e, Inc ends e v → z e = z' e) :
    relBd ends O z v = relBd ends O z' v := by
  rw [relBd_apply, relBd_apply]
  refine if_congr Iff.rfl rfl (sum_congr rfl fun e _ => ?_)
  by_cases he : Inc ends e v
  · rw [h e he]
  · unfold Inc at he
    push Not at he
    simp [EndpointPairing.mark, he.1.symm, he.2.symm]

omit [Fintype V] in
theorem relBd_piecewise_of_mem {A : Finset E} {z : E → F2} {v : V}
    (h : ∀ e, z e ≠ 0 → Inc ends e v → e ∈ A) :
    relBd ends O (A.piecewise z 0) v = relBd ends O z v := by
  refine relBd_congr fun e he => ?_
  by_cases hz : z e = 0
  · by_cases hA : e ∈ A <;> simp [hA, hz]
  · simp [h e hz he]

omit [Fintype V] in
theorem relBd_piecewise_of_notMem {A : Finset E} {z : E → F2} {v : V}
    (h : ∀ e, z e ≠ 0 → Inc ends e v → e ∉ A) :
    relBd ends O (A.piecewise z 0) v = 0 := by
  rw [relBd_congr (z' := 0), map_zero, Pi.zero_apply]
  intro e he
  by_cases hz : z e = 0
  · by_cases hA : e ∈ A <;> simp [hA, hz]
  · simp [h e hz he]

omit [Fintype V] [DecidableEq E] in
/-- **Parity of a cut**: over a set of vertices without open vertices the boundary of `z` sums to
the number of edges of `z` leaving the set. -/
theorem sum_relBd_eq {N : Finset V} (hN : ∀ v ∈ N, ¬ O v) (z : E → F2) :
    ∑ v ∈ N, relBd ends O z v = ∑ e with Crosses ends N e, z e := by
  have h1 : ∀ v ∈ N, relBd ends O z v = bd ends z v := fun v hv => by
    rw [relBd_eq_ite]; simp [hN v hv]
  rw [sum_congr rfl h1]
  simp only [bd_apply]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum, sum_mark]
  unfold Crosses
  by_cases h1 : (ends e).1 ∈ N <;> by_cases h2 : (ends e).2 ∈ N <;> simp [h1, h2, F2.add_self]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An edge leaving `N` has an end in `N`, and leaves every subset of `N` containing this end. -/
theorem exists_inner {N : Finset V} {e : E} (h : Crosses ends N e) :
    ∃ x ∈ N, Inc ends e x ∧ ∀ N' ⊆ N, x ∈ N' → Crosses ends N' e := by
  classical
  unfold Crosses at h ⊢
  by_cases h1 : (ends e).1 ∈ N
  · refine ⟨_, h1, Or.inl rfl, fun N' hN' hx h' => ?_⟩
    exact h ⟨fun _ => hN' (h'.1 hx), fun _ => h1⟩
  · by_cases h2 : (ends e).2 ∈ N
    · refine ⟨_, h2, Or.inr rfl, fun N' hN' hx h' => ?_⟩
      exact h1 (hN' (h'.2 hx))
    · exact absurd (iff_of_false h1 h2) h

/-! ### Linked edges -/

section Linked

variable (ends O)

/-- The **linked edges**: the least set of edges containing the supports of `C` and `p` and, with
two of its edges `f, g` leaving a cluster `N` without open vertices (after some round `t`) at
the inner ends `x, y`, the path `q` of `F` inside `N` from `x` to `y`. -/
inductive Linked (K : ℕ → Finset E) (F : Finset E) (C p : E → F2) : E → Prop
  | corr {e : E} : C e ≠ 0 → Linked K F C p e
  | base {e : E} : p e ≠ 0 → Linked K F C p e
  | hook {e f g : E} {x y v : V} {t : ℕ} {q : E → F2} :
      (∀ w ∈ cluster ends (K t) v, ¬ O w) → Linked K F C p f → Linked K F C p g →
      x ∈ cluster ends (K t) v → y ∈ cluster ends (K t) v →
      (∀ N' ⊆ cluster ends (K t) v, x ∈ N' → Crosses ends N' f) →
      (∀ N' ⊆ cluster ends (K t) v, y ∈ N' → Crosses ends N' g) →
      q ∈ supp (F ∩ K t) → relBd ends O q = EndpointPairing.mark x y → q e ≠ 0 →
      Linked K F C p e

variable {ends O}

variable {K : ℕ → Finset E} {F : Finset E} {C p : E → F2}

/-- A path of the forest between two vertices of a cluster without open vertices stays inside the
cluster. -/
theorem path_inside (hF : IsForest ends O F) {t : ℕ} {v x y : V} {q : E → F2}
    (hx : x ∈ cluster ends (K t) v) (hy : y ∈ cluster ends (K t) v)
    (hq : q ∈ supp (F ∩ K t)) (hrel : relBd ends O q = EndpointPairing.mark x y) {e : E}
    (he : q e ≠ 0) :
    (ends e).1 ∈ cluster ends (K t) v ∧ (ends e).2 ∈ cluster ends (K t) v := by
  set N := cluster ends (K t) v
  set A := univ.filter fun e => (ends e).1 ∈ N ∧ (ends e).2 ∈ N with hA
  have hK : ∀ e, q e ≠ 0 → ((ends e).1 ∈ N ↔ (ends e).2 ∈ N) := fun e he => by
    have : e ∈ K t := by
      by_contra h
      exact he (hq e fun h' => h (mem_inter.1 h').2)
    exact not_not.1 (not_crosses_of_mem this v)
  have hq' : (A.piecewise q 0 : E → F2) ∈ supp F := fun e he => by
    by_cases h : e ∈ A
    · simp [h, hq e fun h' => he (mem_inter.1 h').1]
    · simp [h]
  have heq : relBd ends O (A.piecewise q 0) = relBd ends O q := by
    funext w
    by_cases hw : w ∈ N
    · refine relBd_piecewise_of_mem fun e he hinc => ?_
      rw [hA, mem_filter]
      rcases hinc with h | h
      · exact ⟨mem_univ _, h ▸ hw, (hK e he).1 (h ▸ hw)⟩
      · exact ⟨mem_univ _, (hK e he).2 (h ▸ hw), h ▸ hw⟩
    · rw [relBd_piecewise_of_notMem, hrel]
      · have h1 : w ≠ x := fun h => hw (h ▸ hx)
        have h2 : w ≠ y := fun h => hw (h ▸ hy)
        simp [EndpointPairing.mark, h1, h2]
      · intro e he hinc h
        rw [hA, mem_filter] at h
        rcases hinc with h' | h'
        · exact hw (h' ▸ h.2.1)
        · exact hw (h' ▸ h.2.2)
  have := hF.eq_of_relBd_eq hq' (supp_mono inter_subset_left hq) heq
  by_contra h
  refine he ?_
  rw [← this]
  simp [hA, h]

omit [DecidableEq E] [DecidablePred O] in
theorem Linked.mem_forest [DecidableEq E] [DecidablePred O] (hC : C ∈ supp F) (hp : p ∈ supp F)
    {e : E} (h : Linked ends O K F C p e) : e ∈ F := by
  by_contra hne
  cases h with
  | corr h => exact h (hC e hne)
  | base h => exact h (hp e hne)
  | hook _ _ _ _ _ _ _ hq _ h => exact h (hq e fun h' => hne (mem_inter.1 h').1)

/-- **No cluster is met by exactly one linked edge**, if it has no open vertex and the boundaries
of `C` and of `p` have an even number of vertices in it. -/
theorem Linked.exists_ne (hK : Monotone K) (hF : IsForest ends O F) {t : ℕ} {v : V}
    (hN : ∀ w ∈ cluster ends (K t) v, ¬ O w)
    (hCN : ∑ w ∈ cluster ends (K t) v, relBd ends O C w = 0)
    (hpN : ∑ w ∈ cluster ends (K t) v, relBd ends O p w = 0)
    {f : E} (hf : Linked ends O K F C p f) (hfN : Crosses ends (cluster ends (K t) v) f) :
    ∃ g ≠ f, Linked ends O K F C p g ∧ Crosses ends (cluster ends (K t) v) g := by
  by_contra hno
  push Not at hno
  -- a vector of linked edges meets the cluster at most in `f`
  have key : ∀ c : E → F2, (∀ e, c e ≠ 0 → Linked ends O K F C p e) →
      ∑ w ∈ cluster ends (K t) v, relBd ends O c w = c f := by
    intro c hc
    rw [sum_relBd_eq hN, sum_eq_single_of_mem f (mem_filter.2 ⟨mem_univ _, hfN⟩)]
    intro g hg hgf
    by_contra h
    exact hno g hgf (hc g h) (mem_filter.1 hg).2
  cases hf with
  | corr h => exact h ((key C fun _ => .corr).symm.trans hCN)
  | base h => exact h ((key p fun _ => .base).symm.trans hpN)
  | @hook _ f₁ f₂ x y u s q hNs h₁ h₂ hx hy hf₁ hf₂ hq hrel hqf =>
    have hin := path_inside hF hx hy hq hrel hqf
    -- the cluster met by `f` is inside the cluster of the hook
    obtain ⟨a, haN, ha⟩ : ∃ a ∈ cluster ends (K t) v, a ∈ cluster ends (K s) u := by
      obtain ⟨a, haN, ha | ha, -⟩ := exists_inner hfN
      · exact ⟨a, haN, ha ▸ hin.1⟩
      · exact ⟨a, haN, ha ▸ hin.2⟩
    have hts : t ≤ s := by
      by_contra hlt
      have hsub := cluster_mono (ends := ends) (hK (le_of_not_ge hlt)) a
      rw [cluster_eq_of_mem haN, cluster_eq_of_mem ha] at hsub
      exact hfN (iff_of_true (hsub hin.1) (hsub hin.2))
    have hsub : cluster ends (K t) v ⊆ cluster ends (K s) u := by
      have := cluster_mono (ends := ends) (hK hts) a
      rwa [cluster_eq_of_mem haN, cluster_eq_of_mem ha] at this
    have h1 := key q fun e he => .hook hNs h₁ h₂ hx hy hf₁ hf₂ hq hrel he
    rw [hrel, sum_mark, F2.eq_one_of_ne_zero hqf] at h1
    -- exactly one of the two hooked edges enters through the cluster
    by_cases hxN : x ∈ cluster ends (K t) v
    · refine hno f₁ ?_ h₁ (hf₁ _ hsub hxN)
      rintro rfl
      exact hf₁ _ Subset.rfl hx (iff_of_true hin.1 hin.2)
    · by_cases hyN : y ∈ cluster ends (K t) v
      · refine hno f₂ ?_ h₂ (hf₂ _ hsub hyN)
        rintro rfl
        exact hf₂ _ Subset.rfl hy (iff_of_true hin.1 hin.2)
      · simp [hxN, hyN] at h1

/-! ### Components of the linked edges and the error -/

/-- `Z` is a union of connected components of the edges satisfying `P`, where two edges are
adjacent if they share a vertex that is not open. -/
def IsUnionOfComponents (ends : E → V × V) (O : V → Prop) (P : E → Prop) (Z : Finset E) : Prop :=
  ∀ e f w, P e → P f → ¬ O w → Inc ends e w → Inc ends f w → e ∈ Z → f ∈ Z

variable {P : E → Prop} {Z : Finset E}

omit [Fintype V] in
/-- The boundary of the part of `c` in `Z` agrees with that of `c` or vanishes. -/
theorem relBd_component (hZ : IsUnionOfComponents ends O P Z) {c : E → F2}
    (hc : ∀ e, c e ≠ 0 → P e) {w : V} (hw : ¬ O w) :
    ((∃ e ∈ Z, P e ∧ Inc ends e w) ∧ relBd ends O (Z.piecewise c 0) w = relBd ends O c w) ∨
      ((∀ e ∈ Z, P e → ¬ Inc ends e w) ∧ relBd ends O (Z.piecewise c 0) w = 0) := by
  by_cases h : ∃ e ∈ Z, P e ∧ Inc ends e w
  · refine Or.inl ⟨h, relBd_piecewise_of_mem fun f hf hinc => ?_⟩
    obtain ⟨e, heZ, heP, he⟩ := h
    exact hZ e f w heP (hc f hf) hw he hinc heZ
  · push Not at h
    exact Or.inr ⟨h, relBd_piecewise_of_notMem fun f hf hinc hfZ => h f hfZ (hc f hf) hinc⟩

omit [Fintype V] in
/-- The part in `Z` of a relative cycle is a relative cycle. -/
theorem relBd_component_eq (hZ : IsUnionOfComponents ends O P Z) {c c' : E → F2}
    (hc : ∀ e, c e ≠ 0 → P e) (hc' : ∀ e, c' e ≠ 0 → P e)
    (h : relBd ends O c = relBd ends O c') :
    relBd ends O (Z.piecewise c 0) = relBd ends O (Z.piecewise c' 0) := by
  funext w
  by_cases hw : O w
  · rw [relBd_apply_of_open _ _ _ hw, relBd_apply_of_open _ _ _ hw]
  rcases relBd_component hZ hc hw with ⟨⟨e, he, hP, hi⟩, h1⟩ | ⟨h0, h1⟩
  · rcases relBd_component hZ hc' hw with ⟨-, h2⟩ | ⟨h0', -⟩
    · rw [h1, h2, h]
    · exact absurd hi (h0' e he hP)
  · rcases relBd_component hZ hc' hw with ⟨⟨e, he, hP, hi⟩, -⟩ | ⟨-, h2⟩
    · exact absurd hi (h0 e he hP)
    · rw [h1, h2]

/-- Two vertices of a cluster without open vertices are joined by a path of the forest. -/
theorem exists_path (hs : ∀ t, Spans ends O (K t) (F ∩ K t)) {t : ℕ} {v x y : V}
    (hN : ∀ w ∈ cluster ends (K t) v, ¬ O w) (hx : x ∈ cluster ends (K t) v)
    (hy : y ∈ cluster ends (K t) v) :
    ∃ q ∈ supp (F ∩ K t), relBd ends O q = EndpointPairing.mark x y := by
  obtain ⟨q₀, hq₀, hbd⟩ := bd_of_reachable
    ((mem_cluster.1 hx).symm.trans (mem_cluster.1 hy))
  obtain ⟨q, hq, hrel⟩ := (hs t).2 q₀ hq₀
  refine ⟨q, hq, hrel.trans ?_⟩
  funext w
  rw [relBd_eq_ite, hbd]
  split_ifs with hw
  · have h1 : w ≠ x := fun h => hN x hx (h ▸ hw)
    have h2 : w ≠ y := fun h => hN y hy (h ▸ hw)
    simp [EndpointPairing.mark, h1, h2]
  · rfl

/-- **A path inside a cluster stays in one component.** -/
theorem mem_component_of_path (hZ : IsUnionOfComponents ends O P Z) {t : ℕ} {v x y : V}
    (hN : ∀ w ∈ cluster ends (K t) v, ¬ O w) (hx : x ∈ cluster ends (K t) v)
    (hy : y ∈ cluster ends (K t) v) {q : E → F2} (hq : q ∈ supp (F ∩ K t))
    (hrel : relBd ends O q = EndpointPairing.mark x y) (hqP : ∀ e, q e ≠ 0 → P e) {f g : E}
    (hf : P f) (hg : P g) (hfx : Inc ends f x) (hgy : Inc ends g y) (hfZ : f ∈ Z) : g ∈ Z := by
  by_cases hxy : x = y
  · subst hxy
    exact hZ f g x hf hg (hN x hx) hfx hgy hfZ
  by_contra hgZ
  have hsum : ∑ w ∈ cluster ends (K t) v, relBd ends O (Z.piecewise q 0) w = 0 := by
    rw [sum_relBd_eq hN]
    refine sum_eq_zero fun e he => ?_
    have h0 : q e = 0 := by
      by_contra h
      refine not_crosses_of_mem ?_ v (mem_filter.1 he).2
      by_contra h'
      exact h (hq e fun h'' => h' (mem_inter.1 h'').2)
    by_cases h : e ∈ Z <;> simp [h, h0]
  rw [sum_eq_single_of_mem x hx] at hsum
  · rcases relBd_component hZ hqP (hN x hx) with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h, hrel] at hsum
      simp [EndpointPairing.mark, hxy] at hsum
    · exact h f hfZ hf hfx
  · intro w hw hwx
    rcases relBd_component hZ hqP (hN w hw) with ⟨⟨e, heZ, heP, hinc⟩, h⟩ | ⟨-, h⟩
    · rw [h, hrel]
      have hwy : w ≠ y := by
        rintro rfl
        exact hgZ (hZ e g w heP hg (hN w hw) hinc hgy heZ)
      simp [EndpointPairing.mark, hwx, hwy]
    · exact h

/-- **The linked edges leaving a cluster lie in one component.** -/
theorem mem_component_of_crosses
    (hs : ∀ t, Spans ends O (K t) (F ∩ K t)) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O K F C p e → P e) {t : ℕ} {v : V}
    (hN : ∀ w ∈ cluster ends (K t) v, ¬ O w) {f g : E} (hf : Linked ends O K F C p f)
    (hg : Linked ends O K F C p g) (hfN : Crosses ends (cluster ends (K t) v) f)
    (hgN : Crosses ends (cluster ends (K t) v) g) (hfZ : f ∈ Z) : g ∈ Z := by
  obtain ⟨x, hx, hfx, hfx'⟩ := exists_inner hfN
  obtain ⟨y, hy, hgy, hgy'⟩ := exists_inner hgN
  obtain ⟨q, hq, hrel⟩ := exists_path hs hN hx hy
  exact mem_component_of_path hZ hN hx hy hq hrel
    (fun e he => hP e (.hook hN hf hg hx hy hfx' hgy' hq hrel he)) (hP f hf) (hP g hg) hfx hgy hfZ

/-- If a cluster is met by a linked edge of `Z`, the part of `C` in `Z` has the same parity in it
as `C`. -/
theorem sum_component_eq
    (hs : ∀ t, Spans ends O (K t) (F ∩ K t)) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O K F C p e → P e) {t : ℕ} {v : V}
    (hN : ∀ w ∈ cluster ends (K t) v, ¬ O w) {f : E} (hf : Linked ends O K F C p f)
    (hfN : Crosses ends (cluster ends (K t) v) f) (hfZ : f ∈ Z) :
    ∑ w ∈ cluster ends (K t) v, relBd ends O (Z.piecewise C 0) w =
      ∑ w ∈ cluster ends (K t) v, relBd ends O C w := by
  rw [sum_relBd_eq hN, sum_relBd_eq hN]
  refine sum_congr rfl fun e he => ?_
  by_cases h : C e = 0
  · by_cases hZe : e ∈ Z <;> simp [hZe, h]
  · simp [mem_component_of_crosses hs hZ hP hN hf (.corr h) hfN (mem_filter.1 he).2 hfZ]

/-- **An active cluster met by a linked edge of `Z` is met by an error of `Z`.** -/
theorem exists_error_of_active
    (hs : ∀ t, Spans ends O (K t) (F ∩ K t)) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O K F C p e → P e) {z : E → F2} (hPz : ∀ e, z e ≠ 0 → P e)
    (hCz : relBd ends O C = relBd ends O z) {t : ℕ} {v : V}
    (hact : IsActive O (relBd ends O z) (cluster ends (K t) v)) {f : E}
    (hf : Linked ends O K F C p f) (hfN : Crosses ends (cluster ends (K t) v) f) (hfZ : f ∈ Z) :
    ∃ e ∈ Z, z e ≠ 0 ∧ Crosses ends (cluster ends (K t) v) e := by
  by_contra hno
  push Not at hno
  have h1 := sum_component_eq hs hZ hP hact.1 hf hfN hfZ
  rw [relBd_component_eq hZ (fun e he => hP e (.corr he)) hPz hCz, hCz, hact.2,
    sum_relBd_eq hact.1] at h1
  refine zero_ne_one ((sum_eq_zero fun e he => ?_).symm.trans h1)
  by_cases hZe : e ∈ Z
  · by_contra h
    exact hno e hZe (by simpa [hZe] using h) (mem_filter.1 he).2
  · simp [hZe]

/-- **Going back in time.** If after `s` rounds an active cluster is met by a linked edge of `Z`,
the same holds after every earlier round `t ≤ s`. -/
theorem exists_active_of_le (hK : Monotone K)
    (hs : ∀ t, Spans ends O (K t) (F ∩ K t)) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O K F C p e → P e) {σ : V → F2} (hσ : relBd ends O C = σ) {s t : ℕ}
    (hts : t ≤ s) {v : V} (hact : IsActive O σ (cluster ends (K s) v)) {f : E}
    (hf : Linked ends O K F C p f) (hfN : Crosses ends (cluster ends (K s) v) f) (hfZ : f ∈ Z) :
    ∃ v', IsActive O σ (cluster ends (K t) v') ∧
      ∃ g ∈ Z, Linked ends O K F C p g ∧ Crosses ends (cluster ends (K t) v') g := by
  subst hσ
  have h1 := sum_component_eq hs hZ hP hact.1 hf hfN hfZ
  rw [hact.2] at h1
  have hsub : ∀ u ∈ cluster ends (K s) v, cluster ends (K t) u ⊆ cluster ends (K s) v :=
    fun u hu => cluster_eq_of_mem hu ▸ cluster_mono (hK hts) u
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ cluster ends (K s) v,
      ∑ w ∈ cluster ends (K t) u, relBd ends O (Z.piecewise C 0) w ≠ 0 := by
    by_contra h
    push Not at h
    rw [sum_eq_zero_of_clusters hsub h] at h1
    exact zero_ne_one h1
  have hN : ∀ w ∈ cluster ends (K t) u, ¬ O w := fun w hw => hact.1 w (hsub u hu hw)
  have hne' := hne
  rw [sum_relBd_eq hN] at hne'
  obtain ⟨g, hg, hg0⟩ := exists_ne_zero_of_sum_ne_zero hne'
  have hgZ : g ∈ Z := by by_contra h; simp [h] at hg0
  have hgC : C g ≠ 0 := by simpa [hgZ] using hg0
  have hgN := (mem_filter.1 hg).2
  refine ⟨u, ⟨hN, ?_⟩, g, hgZ, .corr hgC, hgN⟩
  rw [← sum_component_eq hs hZ hP hN (.corr hgC) hgN hgZ]
  exact F2.eq_one_of_ne_zero hne

end Linked

/-! ### Contracting the clusters of one round -/

section Round

open Classical in
/-- The clusters of `X` without open vertices that are left by an edge of `Y`. -/
noncomputable def touched (ends : E → V × V) (O : V → Prop) (X Y : Finset E) :
    Finset (Finset V) :=
  (clusters ends X).filter fun S => (∀ v ∈ S, ¬ O v) ∧ ∃ e ∈ Y, Crosses ends S e

omit [Fintype E] [DecidableEq E] [DecidablePred O] in
theorem mem_touched {X Y : Finset E} {S : Finset V} :
    S ∈ touched ends O X Y ↔ (∃ v, cluster ends X v = S) ∧ (∀ v ∈ S, ¬ O v) ∧
      ∃ e ∈ Y, Crosses ends S e := by
  simp [touched, mem_clusters]

/-- Let `F` be a relative forest such that `F ∩ X` spans `X`, and `Y ⊆ F` a set of edges joining
different clusters of `X`. If the parities of a vector supported in `Y` on the clusters of `R`
determine its parities on all clusters without open vertices touched by `Y`, then `Y` has at most
as many edges as `R` has clusters. -/
theorem card_le_card_of_determines {F X Y : Finset E} (hF : IsForest ends O F)
    (hs : Spans ends O X (F ∩ X)) (hYF : Y ⊆ F)
    (hY : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1) {R : Finset (Finset V)}
    (hR : ∀ z ∈ supp Y, (∀ S ∈ R, ∑ v ∈ S, bd ends z v = 0) →
      ∀ S ∈ touched ends O X Y, ∑ v ∈ S, bd ends z v = 0) :
    #Y ≤ #R := by
  classical
  let Φ : supp Y →ₗ[F2] (R → F2) :=
    { toFun := fun z S => ∑ v ∈ S.val, bd ends (z : E → F2) v
      map_add' := fun a b => by
        funext S; simp [map_add, sum_add_distrib]
      map_smul' := fun a b => by
        funext S; simp [map_smul, mul_sum] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, hz⟩ h0
    have hsum : ∀ S ∈ touched ends O X Y, ∑ v ∈ S, relBd ends O z v = 0 := by
      intro S hS
      rw [← hR z hz (fun S hS => congrFun h0 ⟨S, hS⟩) S hS]
      exact sum_congr rfl fun v hv => by
        rw [relBd_eq_ite, ite_eq_right ((mem_touched.1 hS).2.1 v hv)]
    obtain ⟨z', hz', hrel'⟩ := realisable_of_components (ends := ends) (O := O) X
      (relBd ends O z) (fun v hv => relBd_apply_of_open ends O z hv) (fun u hu => by
        have hN : ∀ v ∈ cluster ends X u, ¬ O v := fun v hv => hu v (mem_cluster.1 hv)
        change ∑ w ∈ cluster ends X u, relBd ends O z w = 0
        by_cases ht : ∃ e ∈ Y, Crosses ends (cluster ends X u) e
        · exact hsum _ (mem_touched.2 ⟨⟨u, rfl⟩, hN, ht⟩)
        · push Not at ht
          rw [sum_relBd_eq hN]
          refine sum_eq_zero fun e he => hz e fun heY => ht e heY (mem_filter.1 he).2)
    obtain ⟨a, ha, hrela⟩ := hs.2 z' hz'
    have heq : z = a := hF.eq_of_relBd_eq (supp_mono hYF hz) (supp_mono inter_subset_left ha)
      (hrela.trans hrel').symm
    refine Subtype.ext (funext fun e => ?_)
    change z e = 0
    by_cases he : e ∈ Y
    · rw [heq]
      refine ha e fun h => hY e he ?_
      exact mem_cluster.2 (reachable_ends (mem_inter.1 h).2)
    · exact hz e he
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_supp, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-- **The contracted edges form a forest.** Let `F` be a relative forest such that `F ∩ X` spans
`X`, and `Y ⊆ F` a set of edges joining different clusters of `X`. Then `Y` has at most as many
edges as it touches clusters without open vertices. -/
theorem card_le_card_touched {F X Y : Finset E} (hF : IsForest ends O F)
    (hs : Spans ends O X (F ∩ X)) (hYF : Y ⊆ F)
    (hY : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1) :
    #Y ≤ #(touched ends O X Y) :=
  card_le_card_of_determines hF hs hYF hY fun _ _ h => h

omit [Fintype E] [DecidableEq E] [DecidablePred O] in
/-- Every edge leaves at most two clusters. -/
theorem sum_degree_le (X Y : Finset E) :
    ∑ S ∈ touched ends O X Y, #(Y.filter (Crosses ends S)) ≤ 2 * #Y := by
  classical
  calc ∑ S ∈ touched ends O X Y, #(Y.filter (Crosses ends S))
      = ∑ e ∈ Y, #((touched ends O X Y).filter fun S => Crosses ends S e) :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _e ∈ Y, 2 := sum_le_sum fun e _ => by
        refine (card_le_card (t := {cluster ends X (ends e).1, cluster ends X (ends e).2})
          fun S hS => ?_).trans card_le_two
        obtain ⟨hS, hcr⟩ := mem_filter.1 hS
        obtain ⟨⟨v, rfl⟩, -⟩ := mem_touched.1 hS
        simpa using eq_of_crosses hcr
    _ = 2 * #Y := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- **One round.** Let `Y` be a set of edges of `F` between different clusters of `X`, and suppose
every inactive cluster without open vertices and without a vertex of `B` that is left by an edge
of `Y` is left by two. Then the active clusters are left by at most `2 + |B|` edges of `Y` on
average. -/
theorem round_le {σ : V → F2} {F X Y : Finset E} (hF : IsForest ends O F)
    (hs : Spans ends O X (F ∩ X)) (hYF : Y ⊆ F)
    (hY : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1) (B : Finset V)
    (hdeg : ∀ S ∈ touched ends O X Y, ¬ IsActive O σ S → (∀ b ∈ B, b ∉ S) →
      2 ≤ #(Y.filter (Crosses ends S))) :
    ∑ S ∈ (touched ends O X Y).filter (IsActive O σ), #(Y.filter (Crosses ends S)) ≤
      (2 + #B) * #((touched ends O X Y).filter (IsActive O σ)) := by
  set 𝒮 := touched ends O X Y
  set 𝒜 := 𝒮.filter (IsActive O σ)
  set ℐ := 𝒮.filter fun S => ¬ IsActive O σ S
  have h1 : #𝒜 + #ℐ = #𝒮 := card_filter_add_card_filter_not _
  have h2 : ∑ S ∈ 𝒜, #(Y.filter (Crosses ends S)) + ∑ S ∈ ℐ, #(Y.filter (Crosses ends S)) =
      ∑ S ∈ 𝒮, #(Y.filter (Crosses ends S)) := sum_filter_add_sum_filter_not _ _ _
  have h3 : ∑ S ∈ 𝒮, #(Y.filter (Crosses ends S)) ≤ 2 * #Y := sum_degree_le X Y
  have h4 : #Y ≤ #𝒮 := card_le_card_touched hF hs hYF hY
  have h5 : 2 * #ℐ ≤ ∑ S ∈ ℐ, #(Y.filter (Crosses ends S)) + #B := by
    have h6 : #(ℐ.filter fun S => S ∈ B.image (cluster ends X)) ≤ #B :=
      (card_le_card fun S hS => (mem_filter.1 hS).2).trans card_image_le
    have h7 : 2 * #ℐ ≤ ∑ S ∈ ℐ, (#(Y.filter (Crosses ends S)) +
        if S ∈ B.image (cluster ends X) then 1 else 0) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun S hS => ?_
      obtain ⟨hS, hin⟩ := mem_filter.1 hS
      have hpos : 1 ≤ #(Y.filter (Crosses ends S)) := by
        obtain ⟨e, he, hcr⟩ := (mem_touched.1 hS).2.2
        exact card_pos.2 ⟨e, mem_filter.2 ⟨he, hcr⟩⟩
      split_ifs with hB
      · omega
      · refine hdeg S hS hin fun b hb hbS => hB ?_
        obtain ⟨⟨v, rfl⟩, -⟩ := mem_touched.1 hS
        exact mem_image.2 ⟨b, hb, cluster_eq_of_mem hbS⟩
    rw [sum_add_distrib, ← card_filter] at h7
    exact h7.trans (Nat.add_le_add_left h6 _)
  rcases 𝒜.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  · have h8 : #B ≤ #B * #𝒜 := Nat.le_mul_of_pos_right _ (card_pos.2 h0)
    have h9 : (2 + #B) * #𝒜 = 2 * #𝒜 + #B * #𝒜 := by ring
    omega

end Round

/-! ### Summing over the rounds -/

section Total

variable {z : E → F2} {ε F : Finset E} {C p : E → F2} {P : E → Prop} {Z : Finset E}

open Classical in
/-- The linked edges of `Z`, for the growth from the erasure `ε` and the syndrome of `z`. -/
noncomputable def linkedIn (ends : E → V × V) (O : V → Prop) [DecidablePred O] (z : E → F2)
    (ε F : Finset E) (C p : E → F2) (Z : Finset E) : Finset E :=
  Z.filter (Linked ends O (grownAt ends O (relBd ends O z) ε) F C p)

theorem mem_linkedIn {e : E} : e ∈ linkedIn ends O z ε F C p Z ↔
    e ∈ Z ∧ Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e := by simp [linkedIn]

open Classical in
/-- The active clusters after `t` rounds that are left by an edge of `Y`. -/
noncomputable def activeTouched (ends : E → V × V) (O : V → Prop) (σ : V → F2)
    (ε Y : Finset E) (t : ℕ) : Finset (Finset V) :=
  (clusters ends (grownAt ends O σ ε t)).filter fun S =>
    IsActive O σ S ∧ ∃ e ∈ Y, Crosses ends S e

omit [DecidablePred O] in
theorem sum_activity_eq (σ : V → F2) (ε Y : Finset E) (t : ℕ) :
    ∑ e ∈ Y, activity ends O σ ε t e =
      ∑ S ∈ activeTouched ends O σ ε Y t, #(Y.filter (Crosses ends S)) := by
  classical
  have h1 : ∑ e ∈ Y, activity ends O σ ε t e =
      ∑ S ∈ (clusters ends (grownAt ends O σ ε t)).filter (IsActive O σ),
        #(Y.filter (Crosses ends S)) := by
    refine Eq.trans (sum_congr rfl fun e _ => ?_)
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun e S => Crosses ends S e))
    unfold activity bipartiteAbove
    rw [filter_filter]
    congr!
  rw [h1]
  refine (sum_subset (fun S hS => ?_) fun S hS hS' => ?_).symm
  · obtain ⟨h, h', -⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨h, h'⟩
  · obtain ⟨h, h'⟩ := mem_filter.1 hS
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hcr => hS' ?_)
    exact mem_filter.2 ⟨h, h', e, he, hcr⟩

/-- In every round the linked edges of `Z` collect activity at most `2 + |B|` for each active
cluster they leave. -/
private theorem sum_activity_linkedIn_le (hF : IsForest ends O F)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e) (t : ℕ) :
    ∑ e ∈ linkedIn ends O z ε F C p Z, activity ends O (relBd ends O z) ε t e ≤
      (2 + #B) * #(activeTouched ends O (relBd ends O z) ε (linkedIn ends O z ε F C p Z) t) := by
  classical
  set σ := relBd ends O z with hσ
  set X := grownAt ends O σ ε t with hX
  set W := linkedIn ends O z ε F C p Z with hW
  set Y := W.filter fun e => (ends e).2 ∉ cluster ends X (ends e).1 with hYdef
  have hfil : ∀ S ∈ clusters ends X, Y.filter (Crosses ends S) = W.filter (Crosses ends S) := by
    intro S hS
    obtain ⟨v, rfl⟩ := mem_clusters.1 hS
    ext e
    simp only [hYdef, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, notMem_cluster_of_crosses h.2⟩, h.2⟩⟩
  have hset : activeTouched ends O σ ε W t = (touched ends O X Y).filter (IsActive O σ) := by
    ext S
    simp only [activeTouched, mem_filter, mem_touched, ← mem_clusters]
    constructor
    · rintro ⟨h1, h2, e, he, hcr⟩
      have := (Finset.ext_iff.1 (hfil S h1) e).2 (mem_filter.2 ⟨he, hcr⟩)
      exact ⟨⟨h1, h2.1, e, (mem_filter.1 this).1, hcr⟩, h2⟩
    · rintro ⟨⟨h1, -, e, he, hcr⟩, h2⟩
      exact ⟨h1, h2, e, (mem_filter.1 he).1, hcr⟩
  rw [sum_activity_eq, hset]
  refine le_trans (le_of_eq (sum_congr rfl fun S hS => ?_))
    (round_le hF (hs t) (fun e he => ?_) (fun e he => (mem_filter.1 he).2) B ?_)
  · obtain ⟨hS, -⟩ := mem_filter.1 hS
    rw [hfil S (mem_clusters.2 (mem_touched.1 hS).1)]
  · exact (mem_linkedIn.1 (mem_filter.1 he).1).2.mem_forest hC hp
  · intro S hS hin hBS
    obtain ⟨⟨v, rfl⟩, hN, f, hf, hfN⟩ := mem_touched.1 hS
    obtain ⟨hfZ, hfl⟩ := mem_linkedIn.1 (mem_filter.1 hf).1
    have h1 : ∑ w ∈ cluster ends X v, relBd ends O C w = 0 := by
      rw [hCz]
      by_contra h
      exact hin ⟨hN, F2.eq_one_of_ne_zero h⟩
    have h2 : ∑ w ∈ cluster ends X v, relBd ends O p w = 0 := by
      refine sum_eq_zero fun w hw => ?_
      by_contra h
      exact hBS w (hB w h) hw
    obtain ⟨g, hgf, hgl, hgN⟩ := hfl.exists_ne grownAt_mono hF hN h1 h2 hfN
    have hgZ := mem_component_of_crosses hs hZ hP hN hfl hgl hfN hgN hfZ
    refine one_lt_card.2 ⟨f, mem_filter.2 ⟨hf, hfN⟩, g, ?_, hgf.symm⟩
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_linkedIn.2 ⟨hgZ, hgl⟩,
      notMem_cluster_of_crosses hgN⟩, hgN⟩

/-- In every round each active cluster left by a linked edge of `Z` contributes activity to an
error of `Z`. -/
private theorem card_activeTouched_le
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hCz : relBd ends O C = relBd ends O z) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) (t : ℕ) :
    #(activeTouched ends O (relBd ends O z) ε (linkedIn ends O z ε F C p Z) t) ≤
      ∑ e ∈ Z.filter (z · ≠ 0), activity ends O (relBd ends O z) ε t e := by
  classical
  rw [sum_activity_eq]
  have hmem : ∀ S ∈ activeTouched ends O (relBd ends O z) ε (linkedIn ends O z ε F C p Z) t,
      ∃ e ∈ Z.filter (z · ≠ 0), Crosses ends S e := by
    intro S hS
    obtain ⟨hS, hact, f, hf, hfN⟩ := mem_filter.1 hS
    obtain ⟨v, rfl⟩ := mem_clusters.1 hS
    obtain ⟨hfZ, hfl⟩ := mem_linkedIn.1 hf
    obtain ⟨e, heZ, hze, hcr⟩ := exists_error_of_active hs hZ hP hPz hCz hact hfl hfN hfZ
    exact ⟨e, mem_filter.2 ⟨heZ, hze⟩, hcr⟩
  calc #(activeTouched ends O (relBd ends O z) ε (linkedIn ends O z ε F C p Z) t)
      ≤ #(activeTouched ends O (relBd ends O z) ε (Z.filter (z · ≠ 0)) t) := by
        refine card_le_card fun S hS => ?_
        obtain ⟨h1, h2, -⟩ := mem_filter.1 hS
        exact mem_filter.2 ⟨h1, h2, hmem S hS⟩
    _ = ∑ S ∈ activeTouched ends O (relBd ends O z) ε (Z.filter (z · ≠ 0)) t, 1 := by simp
    _ ≤ _ := by
        refine sum_le_sum fun S hS => ?_
        obtain ⟨-, -, e, he, hcr⟩ := mem_filter.1 hS
        exact card_pos.2 ⟨e, mem_filter.2 ⟨he, hcr⟩⟩

/-- Over any number of rounds, the active clusters left by linked edges of `Z` number at most
twice the errors of `Z` outside the erasure. -/
theorem sum_card_activeTouched_le
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hCz : relBd ends O C = relBd ends O z) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) (T : ℕ) :
    ∑ t ∈ range T,
        #(activeTouched ends O (relBd ends O z) ε (linkedIn ends O z ε F C p Z) t) ≤
      2 * #(Z.filter (z · ≠ 0) \ ε) := by
  calc ∑ t ∈ range T, #(activeTouched ends O (relBd ends O z) ε (linkedIn ends O z ε F C p Z) t)
      ≤ ∑ t ∈ range T, ∑ e ∈ Z.filter (z · ≠ 0), activity ends O (relBd ends O z) ε t e :=
        sum_le_sum fun t _ => card_activeTouched_le hs hCz hZ hP hPz t
    _ = ∑ e ∈ Z.filter (z · ≠ 0), ∑ t ∈ range T, activity ends O (relBd ends O z) ε t e :=
        sum_comm
    _ = ∑ e ∈ Z.filter (z · ≠ 0) \ ε, ∑ t ∈ range T, activity ends O (relBd ends O z) ε t e := by
        refine (sum_subset sdiff_subset fun e he he' => sum_activity_eq_zero T ?_).symm
        by_contra h
        exact he' (mem_sdiff.2 ⟨he, h⟩)
    _ ≤ ∑ _e ∈ Z.filter (z · ≠ 0) \ ε, 2 :=
        sum_le_sum fun e _ => (sum_activity_le T e).trans (halfCount_le_two T e)
    _ = 2 * #(Z.filter (z · ≠ 0) \ ε) := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The local primal–dual bound.** Let `F` be a relative forest that spans the grown edges after
every round and consists of grown edges and edges of the error, `C` the correction supported in
`F`, `p` a vector supported in `F` with boundary inside `B`, and `Z` a union of components of the
linked edges and the error. Then the linked edges of `Z` outside the erasure and the error number
at most `2 + |B|` times the errors of `Z` outside the erasure. -/
theorem card_linked_le (hF : IsForest ends O F)
    (hFU : ∀ e ∈ F, z e = 0 → e ∈ ufErasure ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) :
    #((linkedIn ends O z ε F C p Z \ ε).filter (z · = 0)) ≤
      (2 + #B) * #(Z.filter (z · ≠ 0) \ ε) := by
  rw [← grownAt_card] at hFU
  generalize Fintype.card (E × Bool) = T at hFU
  have h1 := sum_card_activeTouched_le hs hCz hZ hP hPz T
  have h2 := sum_activity_linkedIn_le hF hs hC hCz hp hB hZ hP
  set σ := relBd ends O z with hσ
  set W := linkedIn ends O z ε F C p Z
  refine Nat.le_of_mul_le_mul_left (c := 2) ?_ two_pos
  calc 2 * #((W \ ε).filter (z · = 0)) = ∑ _e ∈ (W \ ε).filter (z · = 0), 2 := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ (W \ ε).filter (z · = 0), ∑ t ∈ range T, activity ends O σ ε t e := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨he, hze⟩ := mem_filter.1 he
        obtain ⟨heW, heε⟩ := mem_sdiff.1 he
        have heF : e ∈ F := (mem_linkedIn.1 heW).2.mem_forest hC hp
        exact two_le_sum_activity (σ := σ) (ε := ε) hF hs heF heε (hFU e heF hze)
    _ ≤ ∑ e ∈ W, ∑ t ∈ range T, activity ends O σ ε t e :=
        sum_le_sum_of_subset ((filter_subset _ _).trans sdiff_subset)
    _ = ∑ t ∈ range T, ∑ e ∈ W, activity ends O σ ε t e := sum_comm
    _ ≤ ∑ t ∈ range T, (2 + #B) * #(activeTouched ends O σ ε W t) :=
        sum_le_sum fun t _ => h2 t
    _ = (2 + #B) * ∑ t ∈ range T, #(activeTouched ends O σ ε W t) := (mul_sum _ _ _).symm
    _ ≤ (2 + #B) * (2 * #(Z.filter (z · ≠ 0) \ ε)) := Nat.mul_le_mul_left _ h1
    _ = 2 * ((2 + #B) * #(Z.filter (z · ≠ 0) \ ε)) := by ring

/-- **Long growth needs many errors nearby.** If after `t` rounds some active cluster is left by a
linked edge of `Z`, then `Z` contains more than `t / 2` errors outside the erasure. -/
theorem rounds_lt
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hCz : relBd ends O C = relBd ends O z) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) {t : ℕ} {v : V}
    (hact : IsActive O (relBd ends O z) (cluster ends (grownAt ends O (relBd ends O z) ε t) v))
    {f : E} (hf : f ∈ linkedIn ends O z ε F C p Z)
    (hfN : Crosses ends (cluster ends (grownAt ends O (relBd ends O z) ε t) v) f) :
    t < 2 * #(Z.filter (z · ≠ 0) \ ε) := by
  classical
  obtain ⟨hfZ, hfl⟩ := mem_linkedIn.1 hf
  have key : ∀ s ∈ range (t + 1),
      1 ≤ #(activeTouched ends O (relBd ends O z) ε (linkedIn ends O z ε F C p Z) s) := by
    intro s hst
    obtain ⟨v', hv', g, hgZ, hgl, hgN⟩ := exists_active_of_le grownAt_mono hs hZ hP hCz
      (Nat.lt_succ_iff.1 (mem_range.1 hst)) hact hfl hfN hfZ
    exact card_pos.2 ⟨_, mem_filter.2 ⟨cluster_mem_clusters _ v', hv', g,
      mem_linkedIn.2 ⟨hgZ, hgl⟩, hgN⟩⟩
  have h1 := sum_card_activeTouched_le hs hCz hZ hP hPz (t + 1)
  have h2 := card_nsmul_le_sum _ _ 1 key
  rw [card_range, smul_eq_mul, mul_one] at h2
  exact Nat.lt_of_succ_le (h2.trans h1)

end Total

end UnionFind
