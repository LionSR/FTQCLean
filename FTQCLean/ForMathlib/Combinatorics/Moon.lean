/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Camion
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Moon's theorem: strongly connected tournaments are vertex-pancyclic

**Moon's theorem** (1966) strengthens Camion's theorem. In a strongly connected tournament on `n`
vertices, every vertex lies on a cycle of each length `3, 4, …, n`.

Every vertex lies on a `3`-cycle (`Camion.exists_cyc_mem`). The extension step of Camion's proof
grows a cycle by one, either by inserting a missing vertex or by replacing one cycle vertex by
two missing vertices. When the vertex to keep is the one being replaced, replace the next cycle
vertex instead.

## Main results

* `Moon.four_le_length`: a cycle in a tournament has length at least `3`, so its closed list has at
  least `4` entries.
* `Moon.exists_longer_mem`: a cycle through `x` missing a vertex extends to a longer cycle
  through `x`.
* `Moon.exists_cyc_length`: Moon's theorem.

## References

* J. W. Moon, *On subtournaments of a tournament*, Canad. Math. Bull. 9 (1966).
-/

open List Relation Camion

namespace Moon

variable {V : Type*} {beats : V → V → Prop} (hT : TournamentKings.IsTournament beats)
include hT

theorem four_le_length {W : List V} (hW : IsCyc beats W) : 4 ≤ W.length := by
  match W, hW.three_le, hW with
  | [a, b, c], _, hW =>
    have hc := hW.closed
    simp only [head?_cons, getLast?_cons_cons, getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hch := hW.chain
    simp only [isChain_cons_cons, isChain_singleton, and_true] at hch
    exact absurd hch.2 (hT.asymm _ _ hch.1)
  | _ :: _ :: _ :: _ :: _, _, _ => simp

omit hT in
theorem mem_tail {W : List V} (hW : IsCyc beats W) {v : V} (hv : v ∈ W) : v ∈ W.tail := by
  match W, hW.three_le, hW, hv with
  | a :: b :: t, _, hW, hv =>
    rcases mem_cons.1 hv with rfl | hv
    · have hc := hW.closed
      simp only [head?_cons, getLast?_cons_cons] at hc
      exact mem_of_getLast? hc.symm
    · exact hv

/-- Replacing the third closed-list entry `c₂` by a missing pair `c → d`. -/
theorem isCyc_replace₂ {c₀ c₁ c₂ c₃ : V} {rest : List V}
    (hW : IsCyc beats (c₀ :: c₁ :: c₂ :: c₃ :: rest)) {c d : V}
    (hc : c ∉ c₀ :: c₁ :: c₂ :: c₃ :: rest) (hd : d ∉ c₀ :: c₁ :: c₂ :: c₃ :: rest)
    (hcW : ∀ u ∈ c₀ :: c₁ :: c₂ :: c₃ :: rest, beats u c)
    (hdW : ∀ u ∈ c₀ :: c₁ :: c₂ :: c₃ :: rest, beats d u) (hcd : beats c d) :
    IsCyc beats (c₀ :: c₁ :: c :: d :: c₃ :: rest) := by
  have hchain := hW.chain
  simp only [isChain_cons_cons] at hchain
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [isChain_cons_cons]
    exact ⟨hchain.1, hcW c₁ (by simp), hcd, hdW c₃ (by simp), hchain.2.2.2⟩
  · simpa using hW.closed
  · have hn := hW.nodup
    simp only [tail_cons, nodup_cons, mem_cons, not_or] at hn hc hd ⊢
    refine ⟨⟨fun h => hc.2.1 h.symm, fun h => hd.2.1 h.symm, hn.1.2.1, hn.1.2.2⟩,
      ⟨fun h => irrefl hT c (h ▸ hcd), hc.2.2.2.1, hc.2.2.2.2⟩, ⟨hd.2.2.2.1, hd.2.2.2.2⟩, hn.2.2⟩
  · simp

/-- **Extension step keeping a vertex.** In a strongly connected tournament, a cycle through `x`
missing some vertex extends to a longer cycle through `x`. -/
theorem exists_longer_mem (hs : ∀ u v, ReflTransGen beats u v) {W : List V} (hW : IsCyc beats W)
    {v : V} (hv : v ∉ W) {x : V} (hx : x ∈ W) :
    ∃ W', IsCyc beats W' ∧ W'.length = W.length + 1 ∧ x ∈ W' := by
  by_cases hins : ∃ v ∉ W, (∃ y ∈ W, beats y v) ∧ ∃ z ∈ W, beats v z
  · obtain ⟨v, hv, ⟨y, hy, hyv⟩, z, hz, hvz⟩ := hins
    obtain ⟨W', h1, h2, h3⟩ := exists_insert hT hW hv hy hyv hz hvz
    exact ⟨W', h1, h2, h3 x hx⟩
  push Not at hins
  obtain ⟨c, d, hc, hd, hcW, hdW, hcd⟩ := exists_outside_pair hT hs hW hv hins
  obtain ⟨c₀, c₁, c₂, c₃, rest, rfl⟩ : ∃ c₀ c₁ c₂ c₃ rest, W = c₀ :: c₁ :: c₂ :: c₃ :: rest := by
    match W, four_le_length hT hW with
    | c₀ :: c₁ :: c₂ :: c₃ :: rest, _ => exact ⟨c₀, c₁, c₂, c₃, rest, rfl⟩
  by_cases hx1 : x = c₁
  · refine ⟨_, isCyc_replace₂ hT hW hc hd hcW hdW hcd, by simp, by simp [hx1]⟩
  · refine ⟨_, isCyc_replace hT hW hc hd hcW hdW hcd, by simp, ?_⟩
    simp only [mem_cons] at hx ⊢
    tauto

/-- **Moon's theorem.** In a strongly connected tournament on at least two vertices, every vertex
lies on a cycle of each length `m` with `3 ≤ m ≤ n`. -/
theorem exists_cyc_length [Finite V] [Nontrivial V] (hs : ∀ u v, ReflTransGen beats u v) (x : V)
    {m : ℕ} (h3 : 3 ≤ m) (hm : m ≤ Nat.card V) :
    ∃ W, IsCyc beats W ∧ W.length = m + 1 ∧ x ∈ W := by
  classical
  have := Fintype.ofFinite V
  induction m, h3 using Nat.le_induction with
  | base => exact exists_cyc_mem hT hs x
  | succ m hm3 ih =>
    obtain ⟨W, hW, hlen, hx⟩ := ih (by omega)
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ W.tail.toFinset := fun v _ =>
        mem_toFinset.2 (mem_tail hW (hall v))
      have h1 := Finset.card_le_card hsub
      have h2 := toFinset_card_le W.tail
      rw [length_tail, hlen] at h2
      rw [Finset.card_univ] at h1
      have := Nat.card_eq_fintype_card (α := V)
      omega
    obtain ⟨W', hW', hlen', hx'⟩ := exists_longer_mem hT hs hW hv hx
    exact ⟨W', hW', by omega, hx'⟩

end Moon
