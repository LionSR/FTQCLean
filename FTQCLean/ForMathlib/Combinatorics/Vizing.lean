/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib

/-!
# Vizing's theorem

Every finite simple graph of maximum degree `Δ` has a proper edge colouring with `Δ + 1`
colours (`Vizing.vizing`): its line graph is `(Δ + 1)`-colourable.  Conversely, every proper
edge colouring uses at least `Δ` colours (`Vizing.maxDegree_le_of_colorable`).

We colour the edges one at a time.  An edge colouring is a function `c : Sym2 V → Fin k`,
proper on a finite set of edges `S` (`Vizing.Proper`).  To add an uncoloured edge `x y₀` we use
the classical fan argument.

* A *fan* at `x` is a sequence of distinct vertices `y₀, …, y_m` such that each edge `x y_{j+1}`
  is coloured with a colour missing at `y_j` (`Vizing.IsFan`).  If some colour is missing both
  at `x` and at `y_m`, shifting the colours along the fan colours `x y₀`
  (`Vizing.shift_proper`).
* Otherwise take a maximal fan, a colour `β` missing at `y_m` and a colour `α` missing at `x`.
  The edge of colour `β` at `x` goes to some `y_{i+1}`, so `β` is also missing at `y_i`.
  Swapping `α` and `β` on a connected component of the `α/β`-subgraph (a Kempe chain,
  `Vizing.kempe`) keeps the colouring proper (`Vizing.kempe_proper`).
* The `α/β`-subgraph has maximum degree two, so a connected component contains at most two
  vertices of degree at most one (`Vizing.three_leaves`).  Hence `x` is not connected to both
  `y_i` and `y_m`, and a Kempe swap away from `x` produces a fan to which shifting applies.

## Main results

* `Vizing.step`: one more edge can always be coloured with `Δ + 1` colours.
* `Vizing.exists_proper_subset`: every set of edges of `G` has a proper `(Δ + 1)`-colouring.
* `Vizing.vizing`: the line graph of `G` is `(G.maxDegree + 1)`-colourable.
* `Vizing.maxDegree_le_of_colorable`: an `n`-colourable line graph has `G.maxDegree ≤ n`.
-/

namespace Vizing

open Finset SimpleGraph

variable {V : Type*} {k : ℕ}

/-- `c` is a proper edge colouring of the edge set `S`: distinct edges of `S` sharing a vertex
get distinct colours. -/
def Proper (S : Finset (Sym2 V)) (c : Sym2 V → Fin k) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, e ≠ f → ∀ v, v ∈ e → v ∈ f → c e ≠ c f

/-- The colour `a` is missing at `v`: no edge of `S` at `v` has colour `a`. -/
def Miss (S : Finset (Sym2 V)) (c : Sym2 V → Fin k) (v : V) (a : Fin k) : Prop :=
  ∀ e ∈ S, v ∈ e → c e ≠ a

/-- A vertex with fewer than `k` edges misses some colour. -/
theorem exists_miss [DecidableEq V] (S : Finset (Sym2 V)) (c : Sym2 V → Fin k) (v : V)
    (h : #{f ∈ S | v ∈ f} < k) : ∃ a, Miss S c v a := by
  by_contra! hne
  have hsub : (univ : Finset (Fin k)) ⊆ ({f ∈ S | v ∈ f}).image c := by
    intro a _
    have := hne a
    unfold Miss at this
    push Not at this
    obtain ⟨f, hf, hv, rfl⟩ := this
    exact mem_image_of_mem c (mem_filter.2 ⟨hf, hv⟩)
  have := (card_le_card hsub).trans card_image_le
  rw [card_univ, Fintype.card_fin] at this
  omega

/-! ### Kempe chains -/

section Kempe

variable (S : Finset (Sym2 V)) (c : Sym2 V → Fin k) (α β : Fin k)

/-- The transposition of the colours `α` and `β`. -/
def swapC (a : Fin k) : Fin k := if a = α then β else if a = β then α else a

theorem swapC_swapC (a : Fin k) : swapC α β (swapC α β a) = a := by
  unfold swapC
  split_ifs <;> simp_all

theorem swapC_mem {a : Fin k} (h : a = α ∨ a = β) : swapC α β a = α ∨ swapC α β a = β := by
  unfold swapC
  split_ifs <;> simp_all

/-- The `α/β`-subgraph: edges of `S` coloured `α` or `β`. -/
def kg : SimpleGraph V where
  Adj u w := u ≠ w ∧ s(u, w) ∈ S ∧ (c s(u, w) = α ∨ c s(u, w) = β)
  symm := ⟨fun u w h => by
    rw [Sym2.eq_swap]
    exact ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A set of vertices closed under the edges of the `α/β`-subgraph. -/
def Closed (D : Set V) : Prop := ∀ u w, (kg S c α β).Adj u w → u ∈ D → w ∈ D

open Classical in
/-- Swap the colours `α` and `β` on the edges of the `α/β`-subgraph meeting `D`. -/
noncomputable def kempe (D : Set V) (e : Sym2 V) : Fin k :=
  if (c e = α ∨ c e = β) ∧ ∃ w ∈ e, w ∈ D then swapC α β (c e) else c e

variable {S c α β} {D : Set V}

theorem mem_of_swap (hD : Closed S c α β D) {e : Sym2 V} (he : e ∈ S)
    (hc : c e = α ∨ c e = β) (hw : ∃ w ∈ e, w ∈ D) {v : V} (hv : v ∈ e) : v ∈ D := by
  obtain ⟨w, hwe, hwD⟩ := hw
  by_cases hvw : w = v
  · exact hvw ▸ hwD
  have : e = s(w, v) := (Sym2.mem_and_mem_iff hvw).1 ⟨hwe, hv⟩
  subst this
  exact hD w v ⟨hvw, he, hc⟩ hwD

theorem kempe_eq (hD : Closed S c α β D) {e : Sym2 V} (he : e ∈ S) {v : V} (hv : v ∈ e)
    (hvD : v ∉ D) : kempe c α β D e = c e := by
  unfold kempe
  split_ifs with h
  · exact absurd (mem_of_swap hD he h.1 h.2 hv) hvD
  · rfl

theorem kempe_proper (hc : Proper S c) (hD : Closed S c α β D) :
    Proper S (kempe c α β D) := by
  intro e he f hf hef v hve hvf
  have key : ∀ e ∈ S, ∀ f ∈ S, v ∈ e → v ∈ f →
      ((c e = α ∨ c e = β) ∧ ∃ w ∈ e, w ∈ D) →
      ¬((c f = α ∨ c f = β) ∧ ∃ w ∈ f, w ∈ D) → swapC α β (c e) ≠ c f := by
    intro e he f _ hve hvf hs hns heq
    have hvD := mem_of_swap hD he hs.1 hs.2 hve
    have hm := swapC_mem α β hs.1
    rw [heq] at hm
    exact hns ⟨hm, v, hvf, hvD⟩
  unfold kempe
  split_ifs with h1 h2 h2
  · intro h
    apply hc e he f hf hef v hve hvf
    rw [← swapC_swapC α β (c e), h, swapC_swapC]
  · exact key e he f hf hve hvf h1 h2
  · exact (key f hf e he hvf hve h2 h1).symm
  · exact hc e he f hf hef v hve hvf

theorem kempe_miss_other (hD : Closed S c α β D) {v : V} {γ : Fin k} (hα : γ ≠ α)
    (hβ : γ ≠ β) (h : Miss S c v γ) : Miss S (kempe c α β D) v γ := by
  have _ := hD
  intro e he hv hce
  unfold kempe at hce
  split_ifs at hce with hs
  · unfold swapC at hce
    split_ifs at hce with h1 h2
    · exact hβ hce.symm
    · exact hα hce.symm
    · exact (hs.1.elim h1 h2).elim
  · exact h e he hv hce

theorem kempe_miss_out (hD : Closed S c α β D) {v : V} (hvD : v ∉ D) {γ : Fin k}
    (h : Miss S c v γ) : Miss S (kempe c α β D) v γ := by
  intro e he hv hce
  rw [kempe_eq hD he hv hvD] at hce
  exact h e he hv hce

theorem kempe_miss_swap {v : V} (hvD : v ∈ D) (h : Miss S c v β) :
    Miss S (kempe c α β D) v α := by
  intro e he hv hce
  unfold kempe at hce
  split_ifs at hce with hs
  · unfold swapC at hce
    split_ifs at hce with h1 h2
    · exact h e he hv (h1.trans hce.symm)
    · exact h e he hv h2
    · exact (hs.1.elim h1 h2).elim
  · exact hs ⟨Or.inl hce, v, hv, hvD⟩

/-- The degree of `v` in the `α/β`-subgraph is at most the number of colours that its
`α/β`-edges can take. -/
theorem degree_kg_le [Fintype V] [DecidableRel (kg S c α β).Adj] (hc : Proper S c) (v : V)
    (T : Finset (Fin k)) (hT : ∀ e ∈ S, v ∈ e → (c e = α ∨ c e = β) → c e ∈ T) :
    (kg S c α β).degree v ≤ #T := by
  rw [← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun w => c s(v, w)) ?_ ?_
  · intro w hw
    have hw' : (kg S c α β).Adj v w := (mem_neighborFinset _ _ _).1 hw
    exact hT _ hw'.2.1 (Sym2.mem_mk_left v w) hw'.2.2
  · intro w1 hw1 w2 hw2 heq
    have h1 : (kg S c α β).Adj v w1 := (mem_neighborFinset _ _ _).1 hw1
    have h2 : (kg S c α β).Adj v w2 := (mem_neighborFinset _ _ _).1 hw2
    by_contra hne
    exact hc _ h1.2.1 _ h2.2.1 (fun h => hne (Sym2.congr_right.1 h)) v
      (Sym2.mem_mk_left v w1) (Sym2.mem_mk_left v w2) heq

end Kempe

/-- In a finite graph of maximum degree at most two, a connected component contains at most
two vertices of degree at most one. -/
theorem three_leaves [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (h2 : ∀ v, H.degree v ≤ 2) {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : H.degree a ≤ 1) (hb : H.degree b ≤ 1) (hd : H.degree d ≤ 1)
    (rb : H.Reachable a b) (rd : H.Reachable a d) : False := by
  classical
  let C := H.connectedComponentMk a
  have haC : a ∈ C.supp := rfl
  have hbC : b ∈ C.supp := (ConnectedComponent.eq.2 rb).symm
  have hdC : d ∈ C.supp := (ConnectedComponent.eq.2 rd).symm
  let G' : SimpleGraph C.supp := H.induce C.supp
  have hconn : G'.Connected := C.connected_toSimpleGraph
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h1
  have hdeg : ∀ u : C.supp, G'.degree u ≤ H.degree u := by
    intro u
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro w hw
    have : G'.Adj u w := (mem_neighborFinset _ _ _).1 hw
    exact (mem_neighborFinset _ _ _).2 this
  have hle : ∀ u : C.supp, G'.degree u +
      (if (u : V) = a ∨ (u : V) = b ∨ (u : V) = d then 1 else 0) ≤ 2 := by
    intro u
    have := hdeg u
    split_ifs with h
    · rcases h with h | h | h <;> rw [h] at this <;> omega
    · have := h2 u
      omega
  have hsum := Finset.sum_le_sum (fun u (_ : u ∈ (univ : Finset C.supp)) => hle u)
  rw [sum_add_distrib, sum_boole, sum_const, smul_eq_mul, card_univ,
    G'.sum_degrees_eq_twice_card_edges] at hsum
  have h3 : 3 ≤ #(univ.filter fun u : C.supp => (u : V) = a ∨ (u : V) = b ∨ (u : V) = d) := by
    have hsub : ({⟨a, haC⟩, ⟨b, hbC⟩, ⟨d, hdC⟩} : Finset C.supp) ⊆
        (univ.filter fun u : C.supp => (u : V) = a ∨ (u : V) = b ∨ (u : V) = d) := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp
    refine le_trans (le_of_eq ?_) (card_le_card hsub)
    rw [card_insert_of_notMem, card_pair]
    · exact fun h => hbd (congrArg Subtype.val h)
    · simp only [mem_insert, mem_singleton, Subtype.mk.injEq]
      tauto
  simp only [Nat.cast_id] at hsum
  omega

/-! ### Fans -/

section Fan

open Classical in
/-- Shift the colours along the fan `y₀, …, y_m` at `x`, and give `x y_m` the colour `γ`. -/
noncomputable def shiftC (c : Sym2 V → Fin k) (x : V) (y : ℕ → V) (m : ℕ) (γ : Fin k)
    (f : Sym2 V) : Fin k :=
  if h : ∃ j < m, f = s(x, y j) then c s(x, y (h.choose + 1))
  else if f = s(x, y m) then γ else c f

variable {c : Sym2 V → Fin k} {x : V} {y : ℕ → V} {m : ℕ} {γ : Fin k}

theorem shiftC_lt (hidx : ∀ i ≤ m, ∀ j ≤ m, s(x, y i) = s(x, y j) → i = j) {j : ℕ}
    (hj : j < m) : shiftC c x y m γ s(x, y j) = c s(x, y (j + 1)) := by
  unfold shiftC
  split_ifs with h
  · have hs := h.choose_spec
    rw [show h.choose = j from (hidx j hj.le _ hs.1.le hs.2).symm]
  all_goals exact absurd ⟨j, hj, rfl⟩ h

theorem shiftC_m (hidx : ∀ i ≤ m, ∀ j ≤ m, s(x, y i) = s(x, y j) → i = j) :
    shiftC c x y m γ s(x, y m) = γ := by
  unfold shiftC
  split_ifs with h h'
  · obtain ⟨j, hj, hjm⟩ := h
    have := hidx m le_rfl j hj.le hjm
    omega
  · rfl
  · exact absurd rfl h'

theorem shiftC_other {f : Sym2 V} (hf : ∀ j ≤ m, f ≠ s(x, y j)) :
    shiftC c x y m γ f = c f := by
  unfold shiftC
  split_ifs with h h'
  · obtain ⟨j, hj, hjm⟩ := h
    exact absurd hjm (hf j hj.le)
  · exact absurd h' (hf m le_rfl)
  · rfl

/-- **Fan shifting.**  If the colour `γ` is missing at `x` and at the last vertex `y_m` of a
fan, shifting colours along the fan colours the new edge `x y₀`. -/
theorem shift_proper [DecidableEq V] {S : Finset (Sym2 V)} (hc : Proper S c)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, y i = y j → i = j) (hmem : ∀ j < m, s(x, y (j + 1)) ∈ S)
    (hfan : ∀ j < m, Miss S c (y j) (c s(x, y (j + 1))))
    (hγx : Miss S c x γ) (hγy : Miss S c (y m) γ) :
    Proper (insert s(x, y 0) S) (shiftC c x y m γ) := by
  have hidx : ∀ i ≤ m, ∀ j ≤ m, s(x, y i) = s(x, y j) → i = j :=
    fun i hi j hj h => hinj i hi j hj (Sym2.congr_right.1 h)
  have hfo : ∀ i ≤ m, ∀ g ∈ insert s(x, y 0) S, (∀ j ≤ m, g ≠ s(x, y j)) → ∀ v,
      v ∈ s(x, y i) → v ∈ g → shiftC c x y m γ s(x, y i) ≠ shiftC c x y m γ g := by
    intro i hi g hg hgf v hvi hvg
    have hgS : g ∈ S := (mem_insert.1 hg).resolve_left (hgf 0 (Nat.zero_le _))
    rw [shiftC_other hgf]
    rcases Sym2.mem_iff.1 hvi with hv | hv <;> rw [hv] at hvg
    · rcases Nat.lt_or_ge i m with him | him
      · rw [shiftC_lt hidx him]
        exact hc _ (hmem i him) g hgS (fun h => hgf (i + 1) him h.symm) _
          (Sym2.mem_mk_left _ _) hvg
      · rw [show i = m by omega, shiftC_m hidx]
        exact fun h => hγx g hgS hvg h.symm
    · rcases Nat.lt_or_ge i m with him | him
      · rw [shiftC_lt hidx him]
        exact fun h => hfan i him g hgS hvg h.symm
      · rw [show i = m by omega, shiftC_m hidx]
        exact fun h => hγy g hgS (show y m ∈ g by rwa [show i = m by omega] at hvg) h.symm
  intro e he f hf hef v hve hvf
  by_cases hfe : ∃ i ≤ m, e = s(x, y i)
  · obtain ⟨i, hi, rfl⟩ := hfe
    by_cases hff : ∃ j ≤ m, f = s(x, y j)
    · obtain ⟨j, hj, rfl⟩ := hff
      have hij : i ≠ j := fun h => hef (by rw [h])
      rcases Nat.lt_or_ge i m with him | him <;> rcases Nat.lt_or_ge j m with hjm | hjm
      · rw [shiftC_lt hidx him, shiftC_lt hidx hjm]
        refine hc _ (hmem i him) _ (hmem j hjm) (fun h => hij ?_) x
          (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        have := hidx (i + 1) him (j + 1) hjm h
        omega
      · rw [shiftC_lt hidx him, show j = m by omega, shiftC_m hidx]
        exact hγx _ (hmem i him) (Sym2.mem_mk_left _ _)
      · rw [show i = m by omega, shiftC_m hidx, shiftC_lt hidx hjm]
        exact fun h => hγx _ (hmem j hjm) (Sym2.mem_mk_left _ _) h.symm
      · omega
    · push Not at hff
      exact hfo i hi f hf hff v hve hvf
  · push Not at hfe
    by_cases hff : ∃ j ≤ m, f = s(x, y j)
    · obtain ⟨j, hj, rfl⟩ := hff
      exact (hfo j hj e he hfe v hvf hve).symm
    · push Not at hff
      have heS : e ∈ S := (mem_insert.1 he).resolve_left (hfe 0 (Nat.zero_le _))
      have hfS : f ∈ S := (mem_insert.1 hf).resolve_left (hff 0 (Nat.zero_le _))
      rw [shiftC_other hfe, shiftC_other hff]
      exact hc e heS f hfS hef v hve hvf

/-- A fan at `x`: distinct vertices `y₀, …, y_m` such that each edge `x y_{j+1}` lies in `S`
and has a colour missing at `y_j`. -/
def IsFan (S : Finset (Sym2 V)) (c : Sym2 V → Fin k) (x : V) (y : ℕ → V) (m : ℕ) : Prop :=
  (∀ i ≤ m, ∀ j ≤ m, y i = y j → i = j) ∧ (∀ j < m, s(x, y (j + 1)) ∈ S) ∧
    ∀ j < m, Miss S c (y j) (c s(x, y (j + 1)))

theorem IsFan.le_card {S : Finset (Sym2 V)} (h : IsFan S c x y m) : m ≤ #S := by
  classical
  have hcard : #((range m).image fun j => s(x, y (j + 1))) = m := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    have hi' : i < m := by simpa using hi
    have hj' : j < m := by simpa using hj
    have := h.1 (i + 1) hi' (j + 1) hj' (Sym2.congr_right.1 hij)
    omega
  rw [← hcard]
  apply card_le_card
  intro e he
  obtain ⟨j, hj, rfl⟩ := mem_image.1 he
  exact h.2.1 j (mem_range.1 hj)

end Fan

/-! ### Colouring one more edge -/

theorem degree_kg_le_one_of_miss_left [Fintype V] {S : Finset (Sym2 V)} {c : Sym2 V → Fin k}
    {α β : Fin k} [DecidableRel (kg S c α β).Adj] (hc : Proper S c) {v : V}
    (h : Miss S c v α) : (kg S c α β).degree v ≤ 1 := by
  refine (degree_kg_le hc v {β} ?_).trans (card_singleton β).le
  intro e he hv hce
  rcases hce with hce | hce
  · exact absurd hce (h e he hv)
  · exact mem_singleton.2 hce

theorem degree_kg_le_one_of_miss_right [Fintype V] {S : Finset (Sym2 V)} {c : Sym2 V → Fin k}
    {α β : Fin k} [DecidableRel (kg S c α β).Adj] (hc : Proper S c) {v : V}
    (h : Miss S c v β) : (kg S c α β).degree v ≤ 1 := by
  refine (degree_kg_le hc v {α} ?_).trans (card_singleton α).le
  intro e he hv hce
  rcases hce with hce | hce
  · exact mem_singleton.2 hce
  · exact absurd hce (h e he hv)

/-- **Vizing's step.**  If all degrees in `S` are at most `Δ`, a proper `(Δ + 1)`-colouring of
`S` extends to a proper `(Δ + 1)`-colouring of `S ∪ {e}` (after recolouring). -/
theorem step [Finite V] [DecidableEq V] {Δ : ℕ} {S : Finset (Sym2 V)} {c : Sym2 V → Fin (Δ + 1)}
    (hc : Proper S c) {e : Sym2 V} (he : e ∉ S) (hloop : ∀ f ∈ insert e S, ¬ f.IsDiag)
    (hdeg : ∀ v, #{f ∈ S | v ∈ f} ≤ Δ) :
    ∃ c' : Sym2 V → Fin (Δ + 1), Proper (insert e S) c' := by
  classical
  have := Fintype.ofFinite V
  have hmiss : ∀ v, ∃ a, Miss S c v a := fun v => exists_miss S c v (by have := hdeg v; omega)
  induction e using Sym2.inductionOn with
  | mk x y0 =>
  -- a maximal fan
  let P : ℕ → Prop := fun m => ∃ y : ℕ → V, y 0 = y0 ∧ IsFan S c x y m
  have hP0 : P 0 := ⟨fun _ => y0, rfl, fun i hi j hj _ => by omega,
    fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨m, hPm, hPm1⟩ : ∃ m, P m ∧ ¬ P (m + 1) := by
    refine ⟨Nat.findGreatest P #S, Nat.findGreatest_spec (Nat.zero_le _) hP0, fun h => ?_⟩
    have h1 : Nat.findGreatest P #S + 1 ≤ #S := by
      obtain ⟨y, -, hy⟩ := h
      exact hy.le_card
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h1 h
  obtain ⟨y, hy0, hinj, hmem, hfan⟩ := hPm
  subst hy0
  have hxy : ∀ j ≤ m, x ≠ y j := by
    intro j hj hxj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hloop _ (mem_insert_self _ _) (Sym2.mk_isDiag_iff.2 hxj)
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact hloop _ (mem_insert_of_mem (hmem j' (by omega))) (Sym2.mk_isDiag_iff.2 hxj)
  obtain ⟨β, hβ⟩ := hmiss (y m)
  by_cases hβx : Miss S c x β
  · exact ⟨_, shift_proper hc hinj hmem hfan hβx hβ⟩
  unfold Miss at hβx
  push Not at hβx
  obtain ⟨f, hfS, hxf, hcf⟩ := hβx
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hxf
  by_cases hz : ∃ i ≤ m, z = y i
  swap
  · -- the fan could be extended
    push Not at hz
    exfalso
    apply hPm1
    refine ⟨fun j => if j = m + 1 then z else y j, by simp, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      dsimp only at hij
      split_ifs at hij with h1 h2 h2
      · omega
      · exact absurd hij (hz j (by omega))
      · exact absurd hij.symm (hz i (by omega))
      · exact hinj i (by omega) j (by omega) hij
    · intro j hj
      dsimp only
      split_ifs with h
      · exact hfS
      · exact hmem j (by omega)
    · intro j hj
      have hj1 : j ≠ m + 1 := by omega
      by_cases hjm : j = m
      · rw [hjm] at hj1 ⊢
        simp only [hj1, ↓reduceIte, hcf]
        exact hβ
      · have hj2 : j + 1 ≠ m + 1 := by omega
        simp only [hj1, hj2, ↓reduceIte]
        exact hfan j (by omega)
  obtain ⟨i, him, rfl⟩ := hz
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact he hfS
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hβi : Miss S c (y i) β := by
    rw [← hcf]
    exact hfan i (by omega)
  obtain ⟨α, hα⟩ := hmiss x
  have hother : ∀ j < m, j ≠ i → c s(x, y (j + 1)) ≠ α ∧ c s(x, y (j + 1)) ≠ β := by
    intro j hj hji
    refine ⟨hα _ (hmem j hj) (Sym2.mem_mk_left _ _), ?_⟩
    rw [← hcf]
    refine hc _ (hmem j hj) _ hfS (fun h => hji ?_) x (Sym2.mem_mk_left _ _)
      (Sym2.mem_mk_left _ _)
    have := hinj _ hj _ him (Sym2.congr_right.1 h)
    omega
  have hclosed : ∀ v, Closed S c α β {w | (kg S c α β).Reachable v w} :=
    fun v u w huw hu => (show (kg S c α β).Reachable v u from hu).trans huw.reachable
  have hdeg2 : ∀ v, (kg S c α β).degree v ≤ 2 := by
    intro v
    refine (degree_kg_le hc v {α, β} ?_).trans card_le_two
    intro e _ _ h
    rcases h with h | h <;> simp [h]
  by_cases hA : (kg S c α β).Reachable x (y i)
  · -- `y i` lies in the component of `x`, so `y m` does not
    have hB : ¬ (kg S c α β).Reachable x (y m) := by
      intro hB
      refine three_leaves (kg S c α β) hdeg2 (hxy i (by omega)) (hxy m le_rfl) ?_
        (degree_kg_le_one_of_miss_left hc hα) (degree_kg_le_one_of_miss_right hc hβi)
        (degree_kg_le_one_of_miss_right hc hβ) hA hB
      intro h
      have := hinj i (by omega) m le_rfl h
      omega
    have hxD : x ∉ {w | (kg S c α β).Reachable (y m) w} :=
      fun h => hB (show (kg S c α β).Reachable (y m) x from h).symm
    have hiD : y i ∉ {w | (kg S c α β).Reachable (y m) w} :=
      fun h => hB (hA.trans (show (kg S c α β).Reachable (y m) (y i) from h).symm)
    refine ⟨_, shift_proper (kempe_proper hc (hclosed (y m))) hinj hmem ?_
      (kempe_miss_out (hclosed _) hxD hα)
      (kempe_miss_swap (show y m ∈ {w | (kg S c α β).Reachable (y m) w} from
        Reachable.refl _) hβ)⟩
    intro j hj
    rw [kempe_eq (hclosed _) (hmem j hj) (Sym2.mem_mk_left _ _) hxD]
    by_cases hji : j = i
    · rw [hji, hcf]
      exact kempe_miss_out (hclosed _) hiD hβi
    · have := hother j hj hji
      exact kempe_miss_other (hclosed _) this.1 this.2 (hfan j hj)
  · -- `y i` lies outside the component of `x`: swap there and shorten the fan
    have hxD : x ∉ {w | (kg S c α β).Reachable (y i) w} :=
      fun h => hA (show (kg S c α β).Reachable (y i) x from h).symm
    refine ⟨_, shift_proper (m := i) (kempe_proper hc (hclosed (y i)))
      (fun a ha b hb h => hinj a (by omega) b (by omega) h) (fun j hj => hmem j (by omega)) ?_
      (kempe_miss_out (hclosed _) hxD hα)
      (kempe_miss_swap (show y i ∈ {w | (kg S c α β).Reachable (y i) w} from
        Reachable.refl _) hβi)⟩
    intro j hj
    rw [kempe_eq (hclosed _) (hmem j (by omega)) (Sym2.mem_mk_left _ _) hxD]
    have := hother j (by omega) (by omega)
    exact kempe_miss_other (hclosed _) this.1 this.2 (hfan j (by omega))

/-! ### Vizing's theorem -/

/-- Every set of edges of `G` has a proper edge colouring with `G.maxDegree + 1` colours. -/
theorem exists_proper_subset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (hS : S ⊆ G.edgeFinset) :
    ∃ c : Sym2 V → Fin (G.maxDegree + 1), Proper S c := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun e he => absurd he (notMem_empty e)⟩
  | insert e S he ih =>
    obtain ⟨c, hc⟩ := ih ((subset_insert _ _).trans hS)
    refine step hc he (fun f hf => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (hS hf))) ?_
    intro v
    calc #{f ∈ S | v ∈ f} ≤ #(G.incidenceFinset v) := by
          refine card_le_card fun f hf => ?_
          obtain ⟨hfS, hv⟩ := mem_filter.1 hf
          exact mem_incidenceFinset.2
            ⟨mem_edgeFinset.1 (hS (mem_insert_of_mem hfS)), hv⟩
      _ = G.degree v := card_incidenceFinset_eq_degree _ _
      _ ≤ G.maxDegree := G.degree_le_maxDegree v

/-- **Vizing's theorem.**  The edges of a finite simple graph of maximum degree `Δ` can be
properly coloured with `Δ + 1` colours: its line graph is `(Δ + 1)`-colourable. -/
theorem vizing [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lineGraph.Colorable (G.maxDegree + 1) := by
  obtain ⟨c, hc⟩ := exists_proper_subset G G.edgeFinset subset_rfl
  refine ⟨Coloring.mk (fun e => c e) fun {e f} hef => ?_⟩
  obtain ⟨hne, v, hve, hvf⟩ := lineGraph_adj_iff_exists.1 hef
  exact hc e (mem_edgeFinset.2 e.property) f (mem_edgeFinset.2 f.property) (fun h =>
    hne (Subtype.ext h)) v
    hve hvf

/-- Conversely, a proper edge colouring needs at least `Δ` colours. -/
theorem maxDegree_le_of_colorable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (h : G.lineGraph.Colorable n) : G.maxDegree ≤ n := by
  classical
  obtain ⟨col⟩ := h
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [maxDegree, Finset.univ_eq_empty]
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv, ← card_incidenceFinset_eq_degree]
  calc #(G.incidenceFinset v) = #((G.incidenceFinset v).attach) := card_attach.symm
    _ ≤ #(univ : Finset (Fin n)) := by
        refine card_le_card_of_injOn
          (fun e => col ⟨e.val, (mem_incidenceFinset.1 e.property).1⟩) (fun _ _ => mem_univ _) ?_
        intro e1 _ e2 _ heq
        by_contra hne
        refine col.valid ?_ heq
        have hne' : (⟨e1.val, (mem_incidenceFinset.1 e1.property).1⟩ : G.edgeSet) ≠
            ⟨e2.val, (mem_incidenceFinset.1 e2.property).1⟩ :=
          fun h => hne (Subtype.ext (Subtype.mk.inj h))
        exact lineGraph_adj_iff_exists.2 ⟨hne', v,
          (mem_incidenceFinset.1 e1.property).2, (mem_incidenceFinset.1 e2.property).2⟩
    _ = n := by simp

end Vizing
