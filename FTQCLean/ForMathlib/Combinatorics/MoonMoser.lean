/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Moon–Moser bound

**Theorem** (`MoonMoser.mis_cube_le`; Moon and Moser 1965, also Miller and Muller 1960). An
`n`-vertex graph has at most `3^{n/3}` maximal independent sets; we prove `mis(G[s])³ ≤ 3^{|s|}`
for every vertex set `s`. Applied to the complement `Gᶜ`, whose maximal independent sets are the
maximal cliques of `G`, it bounds the number of maximal cliques by `3^{n/3}` as well. Disjoint
triangles show the bound is sharp.

**Proof.** Induction on `|s|`. Take `v ∈ s` with smallest closed neighbourhood `N[v]`, of size
`d + 1`. Every maximal independent set `I` meets `N[v]`, and if `u ∈ I` then `I - u` is a maximal
independent set of `G[s ∖ N[u]]`, which has at most `|s| - d - 1` vertices. Hence
`mis(s) ≤ (d + 1) · max_u mis(s ∖ N[u])`, and by induction
`mis(s)³ ≤ (d + 1)³ 3^{|s| - d - 1} ≤ 3^{|s|}` since `t³ ≤ 3^t` (`MoonMoser.cube_le_three_pow`).

## References

* J. W. Moon and L. Moser, *On cliques in graphs*, Israel J. Math. 3 (1965).
* R. E. Miller and D. E. Muller, *A problem of maximum consistent subsets*, IBM Research Report
  RC-240 (1960).
-/

open Finset

namespace MoonMoser

theorem cube_le_three_pow : ∀ t : ℕ, t ^ 3 ≤ 3 ^ t
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | t + 4 => by
    have ih := cube_le_three_pow (t + 3)
    have h : (t + 4) ^ 3 ≤ 3 * (t + 3) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3)]
    have h3 : (3 : ℕ) ^ (t + 4) = 3 ^ (t + 3) * 3 := pow_succ 3 (t + 3)
    omega

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `I` is a maximal independent set of the induced subgraph `G[s]`. -/
def IsMIS (s I : Finset V) : Prop :=
  I ⊆ s ∧ (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) ∧ ∀ w ∈ s, w ∉ I → ∃ u ∈ I, G.Adj u w

instance (s I : Finset V) : Decidable (IsMIS G s I) := by unfold IsMIS; infer_instance

/-- The number of maximal independent sets of `G[s]`. -/
def mis (s : Finset V) : ℕ := #(s.powerset.filter (IsMIS G s))

/-- The vertices of `s` outside the closed neighbourhood of `u`. -/
def away (s : Finset V) (u : V) : Finset V := s.filter fun w => w ≠ u ∧ ¬ G.Adj u w

/-- The closed neighbourhood of `u` in `s`. -/
def nbhd (s : Finset V) (u : V) : Finset V := s.filter fun w => w = u ∨ G.Adj u w

variable {G}

theorem card_away_add (s : Finset V) (u : V) : #(away G s u) + #(nbhd G s u) = #s := by
  rw [add_comm, nbhd, away]
  convert card_filter_add_card_filter_not (s := s) (fun w => w = u ∨ G.Adj u w) using 3
  simp only [not_or]

theorem isMIS_away {s I : Finset V} (hI : IsMIS G s I) {u : V} (hu : u ∈ I) :
    IsMIS G (away G s u) (I.erase u) := by
  obtain ⟨hIs, hind, hmax⟩ := hI
  refine ⟨fun w hw => ?_, fun a ha b hb => hind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb),
    fun w hw hwI => ?_⟩
  · obtain ⟨hwu, hwI⟩ := mem_erase.1 hw
    exact mem_filter.2 ⟨hIs hwI, hwu, hind u hu w hwI⟩
  · obtain ⟨hws, hwu, hadj⟩ := mem_filter.1 hw
    have hwI' : w ∉ I := fun h => hwI (mem_erase.2 ⟨hwu, h⟩)
    obtain ⟨x, hx, hxw⟩ := hmax w hws hwI'
    refine ⟨x, mem_erase.2 ⟨?_, hx⟩, hxw⟩
    rintro rfl
    exact hadj hxw

theorem card_mis_mem_le (s : Finset V) (u : V) :
    #((s.powerset.filter (IsMIS G s)).filter (u ∈ ·)) ≤ mis G (away G s u) := by
  refine card_le_card_of_injOn (fun I => I.erase u) (fun I hI => ?_) (fun I hI J hJ h => ?_)
  · rw [mem_coe, mem_filter, mem_filter] at hI
    exact mem_filter.2 ⟨mem_powerset.2 (isMIS_away hI.1.2 hI.2).1, isMIS_away hI.1.2 hI.2⟩
  · rw [mem_coe, mem_filter, mem_filter] at hI hJ
    simp only at h
    rw [← insert_erase hI.2, ← insert_erase hJ.2, h]

theorem exists_mem_nbhd {s I : Finset V} (hI : IsMIS G s I) {v : V} (hv : v ∈ s) :
    ∃ u ∈ nbhd G s v, u ∈ I := by
  by_cases hvI : v ∈ I
  · exact ⟨v, mem_filter.2 ⟨hv, Or.inl rfl⟩, hvI⟩
  · obtain ⟨u, hu, huv⟩ := hI.2.2 v hv hvI
    exact ⟨u, mem_filter.2 ⟨hI.1 hu, Or.inr huv.symm⟩, hu⟩

theorem mis_le_sum (s : Finset V) {v : V} (hv : v ∈ s) :
    mis G s ≤ ∑ u ∈ nbhd G s v, mis G (away G s u) := by
  calc mis G s ≤ #((nbhd G s v).biUnion fun u =>
        (s.powerset.filter (IsMIS G s)).filter (u ∈ ·)) := by
        refine card_le_card fun I hI => ?_
        obtain ⟨u, hu, huI⟩ := exists_mem_nbhd (mem_filter.1 hI).2 hv
        exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hI, huI⟩⟩
    _ ≤ ∑ u ∈ nbhd G s v, #((s.powerset.filter (IsMIS G s)).filter (u ∈ ·)) := card_biUnion_le
    _ ≤ _ := sum_le_sum fun u _ => card_mis_mem_le s u

/-- **The Moon–Moser bound.** `G[s]` has at most `3^{|s|/3}` maximal independent sets. -/
theorem mis_cube_le (s : Finset V) : mis G s ^ 3 ≤ 3 ^ #s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · subst hn
    have : mis G ∅ ≤ 1 := by
      calc mis G ∅ ≤ #((∅ : Finset V).powerset) := card_filter_le _ _
        _ = 1 := by simp
    rw [card_empty, pow_zero]
    calc mis G ∅ ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left this 3
      _ = 1 := one_pow 3
  obtain ⟨v, hv, hvmin⟩ := exists_min_image s (fun u => #(nbhd G s u)) hs
  set d := #(nbhd G s v)
  have hd : d ≤ n := by rw [← hn]; exact card_le_card (filter_subset _ _)
  have hd1 : 1 ≤ d := card_pos.2 ⟨v, mem_filter.2 ⟨hv, Or.inl rfl⟩⟩
  have hterm : ∀ u ∈ nbhd G s v, mis G (away G s u) ^ 3 ≤ 3 ^ (n - d) := by
    intro u hu
    have hus : u ∈ s := (mem_filter.1 hu).1
    have h1 := card_away_add (G := G) s u
    have h2 := hvmin u hus
    have hlt : #(away G s u) < n := by
      have : 1 ≤ #(nbhd G s u) := card_pos.2 ⟨u, mem_filter.2 ⟨hus, Or.inl rfl⟩⟩
      omega
    calc mis G (away G s u) ^ 3 ≤ 3 ^ #(away G s u) := ih _ hlt _ rfl
      _ ≤ 3 ^ (n - d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨w, hw, hwmax⟩ := exists_max_image (nbhd G s v) (fun u => mis G (away G s u))
    ⟨v, mem_filter.2 ⟨hv, Or.inl rfl⟩⟩
  have hsum : mis G s ≤ d * mis G (away G s w) := by
    calc mis G s ≤ ∑ u ∈ nbhd G s v, mis G (away G s u) := mis_le_sum s hv
      _ ≤ ∑ _u ∈ nbhd G s v, mis G (away G s w) := sum_le_sum hwmax
      _ = d * mis G (away G s w) := by rw [sum_const, smul_eq_mul]
  calc mis G s ^ 3 ≤ (d * mis G (away G s w)) ^ 3 := Nat.pow_le_pow_left hsum 3
    _ = d ^ 3 * mis G (away G s w) ^ 3 := mul_pow _ _ _
    _ ≤ 3 ^ d * 3 ^ (n - d) := Nat.mul_le_mul (cube_le_three_pow d) (hterm w hw)
    _ = 3 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hd]

end MoonMoser
