/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Chain

/-!
# The Erdős–Gallai theorem on paths

**Erdős–Gallai (1959).** A graph on `n` vertices with no path on `k` vertices has at most
`(k - 2) n / 2` edges.

The proof goes through **Dirac's lemma**: in a connected vertex set `S` in which every vertex has
at least `δ` neighbours inside `S`, there is a path with at least `min (#S) (2 δ + 1)` vertices.
For that, take a longest path `v₀ … vₘ`. All neighbours of its ends lie on it. If it were shorter
than `2 δ + 1`, counting the consecutive pairs `(vᵢ, vᵢ₊₁)` gives an `i` with `v₀ ~ vᵢ₊₁` and
`vᵢ ~ vₘ`, so the path closes into a cycle. If moreover it missed a vertex of `S`, connectivity
gives an edge leaving the cycle, and opening the cycle there yields a longer path.

For the theorem, induct on the vertex set: delete a vertex of degree at most `(k - 2) / 2`, or
split a disconnected set, or else apply Dirac's lemma with `δ = k / 2`.

Paths are lists of distinct vertices with consecutive vertices adjacent, and everything is
relative to a vertex set `S`, so the induction never changes the vertex type.

## Main results

* `ErdosGallaiPath.exists_long_path`: Dirac's long path lemma.
* `ErdosGallaiPath.two_mul_card_edgeFinset_le`: `2 |E| ≤ (k - 2) n` without paths on `k` vertices.
* `ErdosGallaiPath.exists_path`: more than `(k - 2) n / 2` edges force a path on `k` vertices.

## References

* P. Erdős, T. Gallai, *On maximal paths and circuits of graphs*, Acta Math. Acad. Sci. Hungar.
  10 (1959), 337–356.
* G. A. Dirac, *Some theorems on abstract graphs*, Proc. London Math. Soc. 2 (1952), 69–81.
-/

open Finset

namespace ErdosGallaiPath

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `P` is a path of `G` with all vertices in `S`. -/
def IsPathIn (S : Finset V) (P : List V) : Prop :=
  P.Nodup ∧ P.IsChain G.Adj ∧ ∀ x ∈ P, x ∈ S

/-- The number of neighbours of `v` inside `S`. -/
def degIn (S : Finset V) (v : V) : ℕ := #(S.filter (G.Adj v))

/-- `S` is connected: every nonempty proper part of `S` has an edge to the rest of `S`. -/
def Conn (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ x ∈ T, ∃ y ∈ S \ T, G.Adj x y

/-- Twice the number of edges inside `S`. -/
def D (S : Finset V) : ℕ := ∑ v ∈ S, degIn G S v

variable {G}

/-! ### Lists -/

omit [DecidableEq V] in
lemma exists_pair_of_mem_tail : ∀ {l : List V} {y : V}, y ∈ l.tail → ∃ x, (x, y) ∈ l.zip l.tail
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: l, y, h => by
    rw [List.tail_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp⟩
    · obtain ⟨x, hx⟩ := exists_pair_of_mem_tail (l := b :: l) h
      exact ⟨x, by rw [List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hx⟩

omit [DecidableEq V] in
lemma exists_pair_of_mem_dropLast :
    ∀ {l : List V} {x : V}, x ∈ l.dropLast → ∃ y, (x, y) ∈ l.zip l.tail
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: l, x, h => by
    rw [List.dropLast_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨b, by simp⟩
    · obtain ⟨y, hy⟩ := exists_pair_of_mem_dropLast (l := b :: l) h
      exact ⟨y, by rw [List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hy⟩

omit [DecidableEq V] in
lemma split_of_mem_zip :
    ∀ {l : List V} {x y : V}, (x, y) ∈ l.zip l.tail → ∃ L₁ L₂, l = L₁ ++ x :: y :: L₂
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: l, x, y, h => by
    rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨[], l, rfl⟩
    · obtain ⟨L₁, L₂, hL⟩ := split_of_mem_zip (l := b :: l) h
      exact ⟨a :: L₁, L₂, by rw [hL]; rfl⟩

omit [DecidableEq V] in
/-- A closed chain can be rotated to start at any of its vertices. -/
lemma exists_rotate {R : V → V → Prop} {C : List V} (hC : C.IsChain R)
    (hcl : ∀ a ∈ C.getLast?, ∀ b ∈ C.head?, R a b) {x : V} (hx : x ∈ C) :
    ∃ D : List V, D.Perm C ∧ D.head? = some x ∧ D.IsChain R := by
  obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hx
  refine ⟨(x :: M₂) ++ M₁, List.perm_append_comm, rfl, ?_⟩
  obtain ⟨h₁, h₂, -⟩ := List.isChain_append.1 hC
  refine List.isChain_append.2 ⟨h₂, h₁, fun a ha b hb => hcl a ?_ b ?_⟩
  · rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x M₂)]
  · cases M₁ with
    | nil => simp at hb
    | cons c M₁ => simpa using hb

/-! ### Dirac's long path lemma -/

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma length_le_card {S : Finset V} {P : List V} (hP : IsPathIn G S P) : P.length ≤ #S := by
  classical
  rw [← List.toFinset_card_of_nodup hP.1]
  exact card_le_card fun x hx => hP.2.2 x (List.mem_toFinset.1 hx)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma exists_longest {S : Finset V} (hS : S.Nonempty) :
    ∃ P, IsPathIn G S P ∧ P ≠ [] ∧ ∀ Q, IsPathIn G S Q → Q.length ≤ P.length := by
  classical
  let p : ℕ → Prop := fun L => ∃ Q, IsPathIn G S Q ∧ Q.length = L
  obtain ⟨v, hv⟩ := hS
  have h1 : p 1 := ⟨[v], ⟨List.nodup_singleton v, List.isChain_singleton v, by simpa⟩, rfl⟩
  have h1S : 1 ≤ #S := card_pos.2 ⟨v, hv⟩
  obtain ⟨P, hP, hlen⟩ := Nat.findGreatest_spec h1S h1
  refine ⟨P, hP, ?_, fun Q hQ => ?_⟩
  · have := Nat.le_findGreatest h1S h1
    rintro rfl
    rw [List.length_nil] at hlen
    omega
  · rw [hlen]
    exact Nat.le_findGreatest (length_le_card hQ) ⟨Q, hQ, rfl⟩

lemma nbr_subset {S : Finset V} {P : List V} (hP : IsPathIn G S P)
    (hmax : ∀ Q, IsPathIn G S Q → Q.length ≤ P.length) {v : V} {rest : List V}
    (hv : P = v :: rest) : S.filter (G.Adj v) ⊆ rest.toFinset := by
  intro y hy
  obtain ⟨hyS, hvy⟩ := mem_filter.1 hy
  rw [List.mem_toFinset]
  by_contra hyr
  have hyP : y ∉ P := by
    rw [hv, List.mem_cons]
    rintro (rfl | h)
    · exact hvy.ne rfl
    · exact hyr h
  have hQ : IsPathIn G S (y :: P) := by
    refine ⟨List.nodup_cons.2 ⟨hyP, hP.1⟩, hP.2.1.cons fun z hz => ?_,
      List.forall_mem_cons.2 ⟨hyS, hP.2.2⟩⟩
    rw [hv, List.head?_cons, Option.mem_some_iff] at hz
    exact hz ▸ hvy.symm
  have := hmax _ hQ
  rw [List.length_cons] at this
  omega

/-- **Dirac's lemma.** In a connected set `S` in which every vertex has at least `δ` neighbours
inside `S`, some path inside `S` has at least `min (#S) (2 δ + 1)` vertices. -/
theorem exists_long_path {S : Finset V} (hS : S.Nonempty) (hconn : Conn G S) {δ : ℕ}
    (hdeg : ∀ v ∈ S, δ ≤ degIn G S v) :
    ∃ P, IsPathIn G S P ∧ min #S (2 * δ + 1) ≤ P.length := by
  obtain ⟨P, hP, hne, hmax⟩ := exists_longest (G := G) hS
  refine ⟨P, hP, ?_⟩
  by_contra hlt
  push Not at hlt
  have hlS : P.length < #S := lt_of_lt_of_le hlt (min_le_left _ _)
  have hl2 : P.length < 2 * δ + 1 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hpos : 0 < P.length := List.length_pos_iff.2 hne
  obtain ⟨v₀, rest, hv₀⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨L, vₘ, hvₘ⟩ : ∃ L vₘ, P = L ++ [vₘ] := by
    rcases List.eq_nil_or_concat P with h | ⟨L, b, h⟩
    · exact absurd h hne
    · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
  have hPr : IsPathIn G S P.reverse := ⟨List.nodup_reverse.2 hP.1,
    List.isChain_reverse.2 (List.IsChain.imp (fun _ _ h => h.symm) hP.2.1),
    fun x hx => hP.2.2 x (List.mem_reverse.1 hx)⟩
  have hmaxr : ∀ Q, IsPathIn G S Q → Q.length ≤ P.reverse.length := by
    rw [List.length_reverse]
    exact hmax
  have hrev : P.reverse = vₘ :: L.reverse := by rw [hvₘ]; simp
  have hA := nbr_subset hP hmax hv₀
  have hB := nbr_subset hPr hmaxr hrev
  set Z := (P.zip P.tail).toFinset
  set A := Z.filter fun p => G.Adj v₀ p.2
  set B := Z.filter fun p => G.Adj p.1 vₘ
  have hv₀S : v₀ ∈ S := hP.2.2 v₀ (by rw [hv₀]; exact List.mem_cons_self)
  have hvₘS : vₘ ∈ S := hP.2.2 vₘ (by rw [hvₘ]; simp)
  have hAc : δ ≤ #A := by
    refine (hdeg v₀ hv₀S).trans ((card_le_card ?_).trans (card_image_le (f := Prod.snd)))
    intro y hy
    have hyr := List.mem_toFinset.1 (hA hy)
    obtain ⟨x, hx⟩ := exists_pair_of_mem_tail (l := P) (by rw [hv₀]; exact hyr)
    exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨List.mem_toFinset.2 hx, (mem_filter.1 hy).2⟩, rfl⟩
  have hBc : δ ≤ #B := by
    refine (hdeg vₘ hvₘS).trans ((card_le_card ?_).trans (card_image_le (f := Prod.fst)))
    intro x hx
    have hxr := List.mem_reverse.1 (List.mem_toFinset.1 (hB hx))
    obtain ⟨y, hy⟩ := exists_pair_of_mem_dropLast (l := P)
      (by rw [hvₘ, List.dropLast_concat]; exact hxr)
    exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨List.mem_toFinset.2 hy, (mem_filter.1 hx).2.symm⟩,
      rfl⟩
  have hZ : #Z ≤ P.length - 1 := (List.toFinset_card_le _).trans (by simp [List.length_zip])
  have hAB : (A ∩ B).Nonempty := by
    rw [← card_pos]
    have := card_union_add_card_inter A B
    have : #(A ∪ B) ≤ #Z := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    omega
  obtain ⟨⟨x, y⟩, hxy⟩ := hAB
  obtain ⟨hxyA, hxyB⟩ := mem_inter.1 hxy
  have hv₀y : G.Adj v₀ y := (mem_filter.1 hxyA).2
  have hxvₘ : G.Adj x vₘ := (mem_filter.1 hxyB).2
  obtain ⟨L₁, L₂, hsplit⟩ := split_of_mem_zip (List.mem_toFinset.1 (mem_filter.1 hxyA).1)
  have hsplit' : P = (L₁ ++ [x]) ++ (y :: L₂) := by rw [hsplit]; simp
  have hlast : (y :: L₂).getLast? = some vₘ := by
    have h : P.getLast? = some vₘ := by rw [hvₘ]; simp
    rwa [hsplit', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
  obtain ⟨hc₁, hc₂, -⟩ := List.isChain_append.1 (hsplit' ▸ hP.2.1)
  -- the cycle `v₀ … x vₘ … y`
  set C := (L₁ ++ [x]) ++ (y :: L₂).reverse
  have hCP : C.Perm P := by
    rw [hsplit']
    exact List.Perm.append_left _ (List.reverse_perm _)
  have hCchain : C.IsChain G.Adj := by
    refine List.isChain_append.2
      ⟨hc₁, List.isChain_reverse.2 (List.IsChain.imp (fun _ _ h => h.symm) hc₂), ?_⟩
    intro a ha b hb
    have ha' : a = x := (by simpa using ha : x = a).symm
    rw [List.head?_reverse, hlast, Option.mem_some_iff] at hb
    rw [ha', ← hb]
    exact hxvₘ
  have hcl : ∀ a ∈ C.getLast?, ∀ b ∈ C.head?, G.Adj a b := by
    intro a ha b hb
    have hCl : C.getLast? = some y := by
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_reverse, List.head?_cons]
    rw [hCl, Option.mem_some_iff] at ha
    have ha' : a = y := ha.symm
    have hhead : C.head? = P.head? := by rw [hsplit']; cases L₁ <;> rfl
    rw [hhead, hv₀, List.head?_cons, Option.mem_some_iff] at hb
    rw [ha', ← hb]
    exact hv₀y.symm
  -- an edge leaving the path
  have hT : P.toFinset ⊆ S := fun z hz => hP.2.2 z (List.mem_toFinset.1 hz)
  have hTne : P.toFinset.Nonempty :=
    ⟨v₀, List.mem_toFinset.2 (by rw [hv₀]; exact List.mem_cons_self)⟩
  have hTS : P.toFinset ≠ S := by
    intro h
    have := List.toFinset_card_of_nodup hP.1
    rw [h] at this
    omega
  obtain ⟨z, hz, u, hu, hzu⟩ := hconn _ hT hTne hTS
  obtain ⟨D, hDC, hDh, hDch⟩ :=
    exists_rotate hCchain hcl (hCP.mem_iff.2 (List.mem_toFinset.1 hz))
  have hDP := hDC.trans hCP
  have huP : u ∉ P := fun h => (mem_sdiff.1 hu).2 (List.mem_toFinset.2 h)
  have hQ : IsPathIn G S (u :: D) := by
    refine ⟨List.nodup_cons.2 ⟨fun h => huP (hDP.mem_iff.1 h), hDP.nodup_iff.2 hP.1⟩,
      hDch.cons fun b hb => ?_,
      List.forall_mem_cons.2 ⟨(mem_sdiff.1 hu).1, fun w hw => hP.2.2 w (hDP.mem_iff.1 hw)⟩⟩
    rw [hDh, Option.mem_some_iff] at hb
    exact hb ▸ hzu.symm
  have := hmax _ hQ
  rw [List.length_cons, hDP.length_eq] at this
  omega

/-! ### Counting edges -/

omit [DecidableEq V] in
lemma degIn_le (S : Finset V) {v : V} (hv : v ∈ S) : degIn G S v ≤ #S - 1 := by
  classical
  rw [← card_erase_of_mem hv]
  exact card_le_card fun w hw => mem_erase.2 ⟨(G.ne_of_adj (mem_filter.1 hw).2).symm,
    (mem_filter.1 hw).1⟩

omit [DecidableEq V] in
lemma D_le (S : Finset V) : D G S ≤ #S * (#S - 1) := by
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun v hv => degIn_le S hv

lemma degIn_erase {S : Finset V} {v w : V} (hv : v ∈ S) :
    degIn G S w = degIn G (S.erase v) w + if G.Adj w v then 1 else 0 := by
  unfold degIn
  conv_lhs => rw [← insert_erase hv]
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · exact (add_zero _).symm

lemma D_erase {S : Finset V} {v : V} (hv : v ∈ S) :
    D G S = D G (S.erase v) + 2 * degIn G S v := by
  unfold D
  rw [← add_sum_erase S _ hv, sum_congr rfl fun w _ => degIn_erase hv,
    sum_add_distrib, sum_boole]
  have : (S.erase v).filter (fun w => G.Adj w v) = S.filter (G.Adj v) := by
    ext w
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨-, hw⟩, h⟩
      exact ⟨hw, h.symm⟩
    · rintro ⟨hw, h⟩
      exact ⟨⟨h.ne', hw⟩, h.symm⟩
  rw [this, Nat.cast_id]
  unfold degIn
  omega

lemma D_split {S T : Finset V} (hT : T ⊆ S) (hcut : ∀ x ∈ T, ∀ y ∈ S \ T, ¬G.Adj x y) :
    D G S = D G T + D G (S \ T) := by
  unfold D
  rw [← sum_sdiff hT, add_comm]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    unfold degIn
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨?_, h⟩
      by_contra hyT
      exact hcut x hx y (mem_sdiff.2 ⟨hy, hyT⟩) h
    · rintro ⟨hy, h⟩
      exact ⟨hT hy, h⟩
  · refine sum_congr rfl fun x hx => ?_
    unfold degIn
    congr 1
    ext y
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨⟨hy, fun hyT => hcut y hyT x hx h.symm⟩, h⟩
    · rintro ⟨⟨hy, -⟩, h⟩
      exact ⟨hy, h⟩

variable [Fintype V]

omit [DecidableEq V] in
/-- The local form: every vertex set `S` spans at most `(k - 2) #S / 2` edges. -/
theorem D_le_of_noPath {k : ℕ} (hk : ∀ P, IsPathIn G univ P → P.length < k) (S : Finset V) :
    D G S ≤ (k - 2) * #S := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [D]
  by_cases hlow : ∃ v ∈ S, 2 * degIn G S v ≤ k - 2
  · obtain ⟨v, hv, hdv⟩ := hlow
    have hn1 : #(S.erase v) = n - 1 := by rw [card_erase_of_mem hv, hn]
    have := ih (n - 1) (by have := card_pos.2 hS; omega) (S.erase v) hn1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := card_pos.2 hS; omega⟩
    rw [D_erase hv, mul_add, mul_one]
    rw [Nat.add_sub_cancel] at this
    omega
  · push Not at hlow
    by_cases hc : Conn G S
    · obtain ⟨P, hP, hlen⟩ :=
        exists_long_path hS hc (δ := k / 2) fun v hv => by have := hlow v hv; omega
      have := hk P ⟨hP.1, hP.2.1, fun _ _ => mem_univ _⟩
      have hSk : #S < k := by
        by_contra h
        push Not at h
        have : k ≤ min #S (2 * (k / 2) + 1) := le_min h (by omega)
        omega
      calc D G S ≤ #S * (#S - 1) := D_le S
        _ ≤ (k - 2) * #S := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ (by omega)
        _ = (k - 2) * n := by rw [hn]
    · unfold Conn at hc
      push Not at hc
      obtain ⟨T, hTS, hTne, hTS', hno⟩ := hc
      have hlt : #T < n := hn ▸ card_lt_card (ssubset_of_subset_of_ne hTS hTS')
      have hcard := card_sdiff_add_card_eq_card hTS
      have hlt' : #(S \ T) < n := by have := card_pos.2 hTne; omega
      have h₁ := ih _ hlt T rfl
      have h₂ := ih _ hlt' (S \ T) rfl
      rw [D_split hTS hno, ← hn, ← hcard, mul_add]
      omega

omit [DecidableEq V] in
/-- **Erdős–Gallai.** A graph with no path on `k` vertices has at most `(k - 2) n / 2` edges. -/
theorem two_mul_card_edgeFinset_le {k : ℕ} (hk : ∀ P, IsPathIn G univ P → P.length < k) :
    2 * #G.edgeFinset ≤ (k - 2) * Fintype.card V := by
  have hD : D G univ = ∑ v, G.degree v := sum_congr rfl fun v _ => by
    rw [degIn, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rw [← G.sum_degrees_eq_twice_card_edges, ← hD, ← card_univ]
  exact D_le_of_noPath hk univ

omit [DecidableEq V] in
/-- **Erdős–Gallai.** A graph with more than `(k - 2) n / 2` edges has a path on `k` vertices. -/
theorem exists_path {k : ℕ} (h : (k - 2) * Fintype.card V < 2 * #G.edgeFinset) :
    ∃ P, IsPathIn G univ P ∧ P.length = k := by
  by_contra hno
  push Not at hno
  refine absurd (two_mul_card_edgeFinset_le fun P hP => ?_) (not_le.2 h)
  by_contra hPk
  push Not at hPk
  have hch : (P.take k ++ P.drop k).IsChain G.Adj := by rw [List.take_append_drop]; exact hP.2.1
  refine hno (P.take k) ⟨hP.1.sublist (List.take_sublist _ _), (List.isChain_append.1 hch).1,
    fun _ _ => mem_univ _⟩ ?_
  rw [List.length_take]
  omega

end ErdosGallaiPath
