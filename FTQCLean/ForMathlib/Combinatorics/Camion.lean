/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.TournamentKings
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.EquivFin

/-!
# Camion's theorem: strongly connected tournaments are Hamiltonian

A tournament is *strongly connected* if every player reaches every other along a chain of wins.
**Camion's theorem** (1959) says that a strongly connected tournament on at least two vertices has
a Hamiltonian cycle, and conversely a tournament with a Hamiltonian cycle is strongly connected.

A cycle is written as a closed list `W = [c₀, c₁, …, cₖ₋₁, c₀]`: a chain of wins whose head
equals its last entry, whose tail has no repetitions, and which has length at least `3`.

## Proof

Start from a cycle `[x, c, d, x]`, found from an edge `x → y` and a chain back from `y` to `x`.
Given a cycle missing some vertex:
* a missing vertex `v` that beats one cycle vertex and loses to another can be inserted between
  two consecutive cycle vertices `a → v → b`;
* otherwise every missing vertex beats the whole cycle or loses to the whole cycle; strong
  connectivity gives a missing `c` losing to the cycle with `c → d` for a missing `d` beating the
  cycle, and `[c₀, c, d, c₂, …]` replaces `c₁` by two vertices.
Either way the cycle grows, and iterating gives a Hamiltonian cycle.

## Main results

* `Camion.IsCyc`: closed cycles in a relation.
* `Camion.exists_longer`: a cycle missing a vertex extends.
* `Camion.exists_hamiltonian`: Camion's theorem.
* `Camion.stronglyConnected_iff`: strong connectivity iff a Hamiltonian cycle.

## References

* P. Camion, *Chemins et circuits hamiltoniens des graphes complets*, C. R. Acad. Sci. Paris 249
  (1959).
-/

open List Relation

namespace Camion

variable {V : Type*} {beats : V → V → Prop}

/-- A cycle in `beats`, as a closed list `[c₀, …, cₖ₋₁, c₀]`. -/
structure IsCyc (beats : V → V → Prop) (W : List V) : Prop where
  chain : W.IsChain beats
  closed : W.head? = W.getLast?
  nodup : W.tail.Nodup
  three_le : 3 ≤ W.length

/-- First crossing of a chain out of a predicate. -/
theorem exists_cross {r : V → V → Prop} (Q : V → Prop) {a b : V} (h : ReflTransGen r a b)
    (ha : ¬ Q a) (hb : Q b) : ∃ c d, ¬ Q c ∧ r c d ∧ Q d := by
  induction h with
  | refl => exact absurd hb ha
  | @tail y z _ hyz ih =>
    by_cases hy : Q y
    · exact ih hy
    · exact ⟨y, z, hy, hyz, hb⟩

/-- A list starting inside `P` and meeting its complement has a consecutive exit pair. -/
theorem exists_split_of_head (P : V → Prop) : ∀ (L : List V), (∀ w ∈ L.head?, P w) →
    ∀ z ∈ L, ¬ P z → ∃ l₁ a b l₂, L = l₁ ++ a :: b :: l₂ ∧ P a ∧ ¬ P b
  | [], _, z, hz, _ => by simp at hz
  | [a], h, z, hz, hPz => by
    simp only [mem_singleton] at hz
    subst hz
    exact absurd (h z (by simp)) hPz
  | a :: b :: t, h, z, hz, hPz => by
    have ha : P a := h a (by simp)
    by_cases hb : P b
    · have hz' : z ∈ b :: t := by
        rcases mem_cons.1 hz with rfl | hz
        · exact absurd ha hPz
        · exact hz
      obtain ⟨l₁, c, d, l₂, he, hc, hd⟩ :=
        exists_split_of_head P (b :: t) (by simpa using hb) z hz' hPz
      exact ⟨a :: l₁, c, d, l₂, by rw [he]; rfl, hc, hd⟩
    · exact ⟨[], a, b, t, rfl, ha, hb⟩

/-- A list meeting `P` and ending outside `P` has a consecutive exit pair. -/
theorem exists_split_of_getLast (P : V → Prop) (L : List V) {y : V} (hy : y ∈ L) (hPy : P y)
    (h : ∀ w ∈ L.getLast?, ¬ P w) : ∃ l₁ a b l₂, L = l₁ ++ a :: b :: l₂ ∧ P a ∧ ¬ P b := by
  obtain ⟨l₁, a, b, l₂, he, ha, hb⟩ := exists_split_of_head (fun x => ¬ P x) L.reverse
    (by simpa [head?_reverse] using h) y (mem_reverse.2 hy) (by simpa using hPy)
  refine ⟨l₂.reverse, b, a, l₁.reverse, ?_, not_not.1 hb, ha⟩
  rw [← reverse_reverse L, he]
  simp

variable (hT : TournamentKings.IsTournament beats)
include hT

theorem irrefl (a : V) : ¬ beats a a := fun h => hT.asymm a a h h

/-- Inserting a vertex with an in-neighbour and an out-neighbour on the cycle. -/
theorem exists_insert {W : List V} (hW : IsCyc beats W) {v : V} (hv : v ∉ W) {y z : V}
    (hy : y ∈ W) (hyv : beats y v) (hz : z ∈ W) (hvz : beats v z) :
    ∃ W', IsCyc beats W' ∧ W'.length = W.length + 1 ∧ ∀ u ∈ W, u ∈ W' := by
  obtain ⟨l₁, a, b, l₂, he, ha, hb⟩ : ∃ l₁ a b l₂, W = l₁ ++ a :: b :: l₂ ∧
      beats a v ∧ ¬ beats b v := by
    by_cases h0 : ∀ w ∈ W.head?, beats w v
    · exact exists_split_of_head (beats · v) W h0 z hz (hT.asymm v z hvz)
    · push Not at h0
      obtain ⟨w, hw, hwv⟩ := h0
      exact exists_split_of_getLast (beats · v) W hy hyv (fun w' hw' => by
        rw [← hW.closed] at hw'
        obtain rfl := Option.mem_unique hw hw'
        exact hwv)
  have hbW : b ∈ W := by rw [he]; simp
  have hvb : beats v b := (hT.total v b (fun h => hv (h ▸ hbW))).resolve_right hb
  have hchain := hW.chain
  rw [he, isChain_append_cons_cons] at hchain
  refine ⟨l₁ ++ a :: v :: b :: l₂, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [isChain_append_cons_cons, isChain_cons_cons]
    exact ⟨hchain.1, ha, hvb, hchain.2.2⟩
  · have hc := hW.closed
    rw [he] at hc
    simpa [head?_append, getLast?_append] using hc
  · have hn := hW.nodup
    have hv' : v ∉ l₁ ++ a :: b :: l₂ := he ▸ hv
    rw [he] at hn
    rcases l₁ with _ | ⟨c, l₁⟩
    · simp only [nil_append, tail_cons] at hn ⊢
      exact nodup_cons.2 ⟨fun h => hv' (by simp_all), hn⟩
    · simp only [cons_append, tail_cons] at hn ⊢
      have e : l₁ ++ a :: v :: b :: l₂ = (l₁ ++ [a]) ++ v :: (b :: l₂) := by simp
      have e2 : (l₁ ++ [a]) ++ b :: l₂ = l₁ ++ a :: b :: l₂ := by simp
      rw [e, nodup_middle, nodup_cons, e2]
      exact ⟨fun h => hv' (mem_cons_of_mem c h), hn⟩
  · have := hW.three_le
    rw [he] at this
    simp at this ⊢
    omega
  · rw [he]; simp only [length_append, length_cons]; omega
  · intro u hu
    rw [he] at hu
    simp only [mem_append, mem_cons] at hu ⊢
    tauto

/-- Replacing the second cycle vertex `c₁` by a missing pair `c → d`, with `c` losing to the cycle
and `d` beating it. -/
theorem isCyc_replace {c₀ c₁ c₂ : V} {rest : List V} (hW : IsCyc beats (c₀ :: c₁ :: c₂ :: rest))
    {c d : V} (hc : c ∉ c₀ :: c₁ :: c₂ :: rest) (hd : d ∉ c₀ :: c₁ :: c₂ :: rest)
    (hcW : ∀ u ∈ c₀ :: c₁ :: c₂ :: rest, beats u c) (hdW : ∀ u ∈ c₀ :: c₁ :: c₂ :: rest, beats d u)
    (hcd : beats c d) : IsCyc beats (c₀ :: c :: d :: c₂ :: rest) := by
  have hchain := hW.chain
  simp only [isChain_cons_cons] at hchain
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [isChain_cons_cons]
    exact ⟨hcW c₀ (by simp), hcd, hdW c₂ (by simp), hchain.2.2⟩
  · simpa using hW.closed
  · have hn := hW.nodup
    simp only [tail_cons, nodup_cons, mem_cons] at hn ⊢
    refine ⟨?_, ?_, hn.2⟩
    · rintro (h | h | h)
      · exact irrefl hT c (h ▸ hcd)
      · exact hc (by simp [h])
      · exact hc (by simp [h])
    · rintro (h | h)
      · exact hd (by simp [h])
      · exact hd (by simp [h])
  · simp

theorem exists_replace {W : List V} (hW : IsCyc beats W) {c d : V} (hc : c ∉ W) (hd : d ∉ W)
    (hcW : ∀ u ∈ W, beats u c) (hdW : ∀ u ∈ W, beats d u) (hcd : beats c d) :
    ∃ W', IsCyc beats W' ∧ W'.length = W.length + 1 := by
  obtain ⟨c₀, c₁, c₂, rest, rfl⟩ : ∃ c₀ c₁ c₂ rest, W = c₀ :: c₁ :: c₂ :: rest := by
    match W, hW.three_le with
    | c₀ :: c₁ :: c₂ :: rest, _ => exact ⟨c₀, c₁, c₂, rest, rfl⟩
  exact ⟨_, isCyc_replace hT hW hc hd hcW hdW hcd, by simp⟩

/-- If no missing vertex can be inserted, strong connectivity gives a missing `c` losing to the
whole cycle and a missing `d` beating it, with `c → d`. -/
theorem exists_outside_pair (hs : ∀ u v, ReflTransGen beats u v) {W : List V}
    (hW : IsCyc beats W) {v : V} (hv : v ∉ W)
    (hins : ∀ v ∉ W, (∃ y ∈ W, beats y v) → ∀ z ∈ W, ¬ beats v z) :
    ∃ c d, c ∉ W ∧ d ∉ W ∧ (∀ u ∈ W, beats u c) ∧ (∀ u ∈ W, beats d u) ∧ beats c d := by
  have hdich : ∀ v ∉ W, (∀ u ∈ W, beats u v) ∨ ∀ u ∈ W, beats v u := by
    intro v hv
    by_cases h : ∃ y ∈ W, beats y v
    · left
      intro u hu
      refine (hT.total u v (fun e => hv (e ▸ hu))).resolve_right (hins v hv h u hu)
    · push Not at h
      right
      intro u hu
      exact (hT.total v u (fun e => hv (e ▸ hu))).resolve_right (h u hu)
  obtain ⟨x, hx⟩ : ∃ x, x ∈ W := by
    match W, hW.three_le with
    | x :: _, _ => exact ⟨x, by simp⟩
  rcases hdich v hv with hvd | hvd
  · obtain ⟨c, d, hc, hcd, hd⟩ := exists_cross (fun z => z ∈ W ∨ ∀ u ∈ W, beats z u) (hs v x)
      (by
        rintro (h | h)
        · exact hv h
        · exact hT.asymm _ _ (hvd x hx) (h x hx))
      (Or.inl hx)
    push Not at hc
    have hcW : ∀ u ∈ W, beats u c :=
      ((hdich c hc.1).resolve_right fun h => by
        obtain ⟨u, hu, hcu⟩ := hc.2
        exact hcu (h u hu))
    rcases hd with hd | hd
    · exact absurd (hcW d hd) (hT.asymm _ _ hcd)
    · exact ⟨c, d, hc.1, fun h => hT.asymm _ _ hcd (hcW d h), hcW, hd, hcd⟩
  · obtain ⟨c, d, hc, hcd, hd⟩ := exists_cross (fun z => z ∉ W ∧ ∀ u ∈ W, beats z u) (hs x v)
      (fun h => h.1 hx) ⟨hv, hvd⟩
    have hcW : c ∉ W := fun h => hT.asymm _ _ hcd (hd.2 c h)
    have hcW' : ∀ u ∈ W, beats u c :=
      (hdich c hcW).resolve_right fun h => hc ⟨hcW, h⟩
    exact ⟨c, d, hcW, hd.1, hcW', hd.2, hcd⟩

/-- **Extension step.** In a strongly connected tournament, a cycle missing a vertex extends to a
longer cycle. -/
theorem exists_longer (hs : ∀ u v, ReflTransGen beats u v) {W : List V} (hW : IsCyc beats W)
    {v : V} (hv : v ∉ W) : ∃ W', IsCyc beats W' ∧ W'.length = W.length + 1 := by
  by_cases hins : ∃ v ∉ W, (∃ y ∈ W, beats y v) ∧ ∃ z ∈ W, beats v z
  · obtain ⟨v, hv, ⟨y, hy, hyv⟩, z, hz, hvz⟩ := hins
    obtain ⟨W', h1, h2, -⟩ := exists_insert hT hW hv hy hyv hz hvz
    exact ⟨W', h1, h2⟩
  push Not at hins
  obtain ⟨c, d, hc, hd, hcW, hdW, hcd⟩ := exists_outside_pair hT hs hW hv hins
  exact exists_replace hT hW hc hd hcW hdW hcd

/-- In a strongly connected tournament on at least two vertices, every vertex lies on a cycle of
length three. -/
theorem exists_cyc_mem [Nontrivial V] (hs : ∀ u v, ReflTransGen beats u v) (x : V) :
    ∃ W, IsCyc beats W ∧ W.length = 4 ∧ x ∈ W := by
  obtain ⟨y, hxy⟩ := exists_ne x
  obtain ⟨c₀, y', hc₀, hxy', -⟩ := exists_cross (fun z => z ≠ x) (hs x y) (by simp) hxy
  rw [show c₀ = x from not_not.1 hc₀] at hxy'
  obtain ⟨c, d, hc, hcd, hd⟩ := exists_cross (fun z => beats z x ∨ z = x) (hs y' x)
    (by
      rintro (h | h)
      · exact hT.asymm _ _ hxy' h
      · exact irrefl hT x (h ▸ hxy'))
    (Or.inr rfl)
  push Not at hc
  have hdx : beats d x := hd.resolve_right fun h => hc.1 (h ▸ hcd)
  have hxc : beats x c := (hT.total x c hc.2.symm).resolve_right hc.1
  refine ⟨[x, c, d, x], ⟨by simp [hxc, hcd, hdx], by simp, ?_, by simp⟩, rfl, by simp⟩
  have h1 : c ≠ d := fun h => irrefl hT c (h ▸ hcd)
  have h2 : d ≠ x := fun h => irrefl hT x (h ▸ hdx)
  simp [h1, h2, hc.2]

/-- A strongly connected tournament on at least two vertices contains a cycle. -/
theorem exists_cyc [Nontrivial V] (hs : ∀ u v, ReflTransGen beats u v) :
    ∃ W, IsCyc beats W := by
  obtain ⟨W, hW, -⟩ := exists_cyc_mem hT hs (Classical.arbitrary V)
  exact ⟨W, hW⟩

/-- **Camion's theorem.** A strongly connected tournament on at least two vertices has a
Hamiltonian cycle. -/
theorem exists_hamiltonian [Finite V] [Nontrivial V] (hs : ∀ u v, ReflTransGen beats u v) :
    ∃ W, IsCyc beats W ∧ ∀ v, v ∈ W := by
  have := Fintype.ofFinite V
  have main : ∀ n, ∀ W, IsCyc beats W → Fintype.card V + 1 - W.length = n →
      ∃ W, IsCyc beats W ∧ ∀ v, v ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro W hW hn
      by_cases hall : ∀ v, v ∈ W
      · exact ⟨W, hW, hall⟩
      push Not at hall
      obtain ⟨v, hv⟩ := hall
      obtain ⟨W', hW', hlen⟩ := exists_longer hT hs hW hv
      have hle : W'.tail.length ≤ Fintype.card V := hW'.nodup.length_le_card
      have : W'.tail.length = W'.length - 1 := length_tail
      exact ih _ (by omega) W' hW' rfl
  obtain ⟨W, hW⟩ := exists_cyc hT hs
  exact main _ W hW rfl

omit hT in
theorem reflTransGen_getLast {r : V → V → Prop} : ∀ {W : List V}, W.IsChain r →
    ∀ u ∈ W, ∀ w ∈ W.getLast?, ReflTransGen r u w
  | [], _, u, hu, _, _ => by simp at hu
  | [a], _, u, hu, w, hw => by
    rw [mem_singleton] at hu
    rw [getLast?_singleton, Option.mem_def, Option.some.injEq] at hw
    rw [hu, ← hw]
  | a :: b :: t, h, u, hu, w, hw => by
    rw [isChain_cons_cons] at h
    have hw' : w ∈ (b :: t).getLast? := by simpa using hw
    rcases mem_cons.1 hu with rfl | hu
    · exact ReflTransGen.head h.1 (reflTransGen_getLast h.2 b (by simp) w hw')
    · exact reflTransGen_getLast h.2 u hu w hw'

omit hT in
theorem reflTransGen_head {r : V → V → Prop} : ∀ {W : List V}, W.IsChain r →
    ∀ w ∈ W.head?, ∀ u ∈ W, ReflTransGen r w u
  | [], _, _, _, u, hu => by simp at hu
  | a :: t, h, w, hw, u, hu => by
    simp only [head?_cons, Option.mem_def, Option.some.injEq] at hw
    subst hw
    rcases mem_cons.1 hu with rfl | hu
    · exact ReflTransGen.refl
    · obtain ⟨b, t', rfl⟩ : ∃ b t', t = b :: t' := by
        match t, hu with
        | b :: t', _ => exact ⟨b, t', rfl⟩
      rw [isChain_cons_cons] at h
      exact ReflTransGen.head h.1 (reflTransGen_head h.2 b (by simp) u hu)

omit hT in
/-- A relation with a Hamiltonian cycle is strongly connected. -/
theorem stronglyConnected_of_hamiltonian {W : List V} (hW : IsCyc beats W) (hall : ∀ v, v ∈ W)
    (u v : V) : ReflTransGen beats u v := by
  obtain ⟨x, hx⟩ : ∃ x, W.head? = some x := by
    match W, hW.three_le with
    | x :: _, _ => exact ⟨x, rfl⟩
  have hx' : x ∈ W.getLast? := by rw [← hW.closed]; exact hx
  exact (reflTransGen_getLast hW.chain u (hall u) x hx').trans
    (reflTransGen_head hW.chain x hx v (hall v))

/-- **Camion's theorem**, iff form: a tournament on at least two vertices is strongly connected if
and only if it has a Hamiltonian cycle. -/
theorem stronglyConnected_iff [Finite V] [Nontrivial V] :
    (∀ u v, ReflTransGen beats u v) ↔ ∃ W, IsCyc beats W ∧ ∀ v, v ∈ W :=
  ⟨exists_hamiltonian hT, fun ⟨_, hW, hall⟩ => stronglyConnected_of_hamiltonian hW hall⟩

end Camion
