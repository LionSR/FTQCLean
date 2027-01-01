/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.GrowthTime

/-!
# States of uniform dual growth are priced optima

A primal-dual matching algorithm keeps a partial matching `M` of the defects, a dual variable `y v`
for every defect and a dual variable `z B ≥ 0` for every blossom `B`, an odd set of defects. The
*radius* of a defect `v` is `y v + ∑ B ∋ v, z B`. If the regions of all unmatched defects grow at
unit speed from time `0`, as in sparse blossom and parity blossom, then at time `τ` every
unmatched defect has radius `τ`, no defect has a larger radius, matched pairs are tight, no pair is
overtight, and every blossom is crossed by one matched pair or contains one unmatched defect.
`GrowthState` is the structure with exactly these properties; distances are lengths of chains in
the detector graph, and an open vertex is a partner of radius `0` that may be used repeatedly.

These are the standard invariants of the algorithm. That a given implementation maintains them is
not proved here; a state is *defined* by them. States exist at every rational time for rational
lengths (`FTQCLean/FT/Decoding/Matching/GrowthExistence.lean`).

## Main results

* `GrowthState.isPricedOpt`: the correction of a growth state at time `τ` is optimal for the price
  `τ` per free vertex, by weak duality, and its free vertices are the unmatched defects.
* `GrowthState.le_growthTime`: so an unmatched defect at time `τ` implies `τ ≤ growthTime`.
* `prob_growthState_le`: the probability that some growth state at time `t` has an unmatched defect
  is at most `(1 + 3 κ n / (1 - ρ)) exp (-θ t / 2)`.
* `GrowthState.cost_path_le`: matched pairs at time `τ` have distance at most `2 τ`.
-/

open Finset Peeling UnionFind

namespace MatchingGrowth

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-! ### Sums over the ends of a set of pairs -/

section Pairs

/-- The vertices covered by the pairs of `N`. -/
def covered (N : Finset (V × V)) : Finset V := univ.filter fun v => ∃ m ∈ N, m.1 = v ∨ m.2 = v

/-- If every vertex with `f v ≠ 0` lies in at most one pair, the sum of `f` over the ends of the
pairs is the sum over the covered vertices. -/
theorem sum_ends {R : Type*} [AddCommMonoid R] {N : Finset (V × V)} (hN : ∀ m ∈ N, m.1 ≠ m.2)
    {f : V → R} (h : ∀ v, f v ≠ 0 → ∀ m ∈ N, ∀ m' ∈ N, (m.1 = v ∨ m.2 = v) →
      (m'.1 = v ∨ m'.2 = v) → m = m') :
    ∑ m ∈ N, (f m.1 + f m.2) = ∑ v ∈ covered N, f v := by
  have h1 : ∀ m ∈ N, f m.1 + f m.2 = ∑ v, if m.1 = v ∨ m.2 = v then f v else 0 := by
    intro m hm
    rw [← sum_filter, show (univ.filter fun v => m.1 = v ∨ m.2 = v) = {m.1, m.2} by
      ext v; simp [eq_comm], sum_pair (hN m hm)]
  rw [sum_congr rfl h1, sum_comm, covered, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  by_cases hf : f v = 0
  · simp [hf]
  split_ifs with hc
  · obtain ⟨m, hm, hmv⟩ := hc
    rw [sum_eq_single_of_mem m hm fun m' hm' hne => ?_]
    · simp [hmv]
    · have : ¬ (m'.1 = v ∨ m'.2 = v) := fun h' => hne (h v hf m' hm' m hm h' hmv)
      simp [this]
  · exact sum_eq_zero fun m hm => by
      have : ¬ (m.1 = v ∨ m.2 = v) := fun h' => hc ⟨m, hm, h'⟩
      simp [this]

end Pairs

/-! ### Pairing the odd vertices of a chain -/

section Decompose

variable {ends : E → V × V} {ℓ : E → ℝ}

omit [DecidableEq V] [Fintype V] in
theorem cost_nonneg (hℓ : ∀ e, 0 ≤ ℓ e) (c : E → F2) : 0 ≤ F2.cost ℓ c :=
  sum_nonneg fun e _ => by split_ifs <;> [exact le_rfl; exact hℓ e]

omit [DecidableEq V] [Fintype V] in
theorem cost_add_le (hℓ : ∀ e, 0 ≤ ℓ e) (a b : E → F2) :
    F2.cost ℓ (a + b) ≤ F2.cost ℓ a + F2.cost ℓ b := by
  unfold F2.cost
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have := hℓ e
  by_cases ha : a e = 0 <;> by_cases hb : b e = 0 <;> simp only [Pi.add_apply, ha, hb, add_zero,
    zero_add, ite_true, ite_false] <;> (try split_ifs) <;> linarith

omit [DecidableEq V] [Fintype V] in
theorem cost_sum_le (hℓ : ∀ e, 0 ≤ ℓ e) {ι : Type*} (I : Finset ι) (a : ι → E → F2) :
    F2.cost ℓ (∑ i ∈ I, a i) ≤ ∑ i ∈ I, F2.cost ℓ (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [F2.cost]
  | insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (cost_add_le hℓ _ _).trans (by linarith)

/-- **Pairing.** The odd vertices of a chain `c` can be paired by chains whose lengths add up to at
most the length of `c`. -/
theorem exists_pairing (hℓ : ∀ e, 0 ≤ ℓ e) (c : E → F2) :
    ∃ (N : Finset (V × V)) (K : V × V → E → F2), (∀ m ∈ N, m.1 ≠ m.2) ∧
      (∀ v, ∀ m ∈ N, ∀ m' ∈ N, (m.1 = v ∨ m.2 = v) → (m'.1 = v ∨ m'.2 = v) → m = m') ∧
      (∀ m ∈ N, bd ends (K m) = EndpointPairing.mark m.1 m.2) ∧
      (∀ v, v ∈ covered N ↔ bd ends c v ≠ 0) ∧ ∑ m ∈ N, F2.cost ℓ (K m) ≤ F2.cost ℓ c := by
  classical
  induction hn : #(univ.filter fun v => bd ends c v ≠ 0) using Nat.strong_induction_on
    generalizing c with
  | _ n ih =>
  by_cases h0 : ∀ v, bd ends c v = 0
  · exact ⟨∅, fun _ => 0, by simp, by simp, by simp, fun v => by simp [covered, h0 v], by
      simpa using cost_nonneg hℓ c⟩
  push Not at h0
  obtain ⟨u, hu⟩ := h0
  set S : Finset E := univ.filter fun e => c e ≠ 0 with hS
  -- another odd vertex in the cluster of `u`
  obtain ⟨w, hwu, hw, hne⟩ : ∃ w ∈ cluster ends S u, bd ends c w ≠ 0 ∧ w ≠ u := by
    by_contra hno
    push Not at hno
    have h1 := sum_relBd_eq (ends := ends) (O := fun _ => False)
      (N := cluster ends S u) (fun _ _ h => h) c
    rw [sum_eq_single_of_mem u (self_mem_cluster S u) fun w hw hwu => by
      by_contra h; exact hwu (hno w hw h)] at h1
    refine hu (h1.trans (sum_eq_zero fun e he => ?_))
    by_contra hc
    exact not_crosses_of_mem (X := S) (mem_filter.2 ⟨mem_univ _, hc⟩) u (mem_filter.1 he).2
  obtain ⟨k, hkS, hk⟩ := bd_of_reachable (mem_cluster.1 hwu)
  have hkc : ∀ e, k e ≠ 0 → c e ≠ 0 := fun e he => by
    by_contra h
    exact he (hkS e (by simp [hS, h]))
  have hbd : ∀ v, bd ends (c + k) v = bd ends c v + EndpointPairing.mark u w v := fun v => by
    rw [map_add, Pi.add_apply, hk]
  have hodd : ∀ v, bd ends (c + k) v ≠ 0 ↔ bd ends c v ≠ 0 ∧ v ≠ u ∧ v ≠ w := by
    intro v
    rw [hbd]
    by_cases hvu : v = u
    · subst hvu
      simp [EndpointPairing.mark, F2.eq_one_of_ne_zero hu, hne.symm, F2.add_self]
    · by_cases hvw : v = w
      · subst hvw
        simp [EndpointPairing.mark, F2.eq_one_of_ne_zero hw, hne, F2.add_self]
      · simp [EndpointPairing.mark, hvu, hvw]
  have hcost : F2.cost ℓ (c + k) + F2.cost ℓ k = F2.cost ℓ c := by
    unfold F2.cost
    rw [← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases hke : k e = 0
    · simp [hke]
    · simp [F2.eq_one_of_ne_zero hke, F2.eq_one_of_ne_zero (hkc e hke), F2.add_self]
  have hlt : #(univ.filter fun v => bd ends (c + k) v ≠ 0) < n := by
    rw [← hn]
    refine card_lt_card ((ssubset_iff_of_subset fun v hv => ?_).2 ⟨u, ?_, ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, ((hodd v).1 (mem_filter.1 hv).2).1⟩
    · exact mem_filter.2 ⟨mem_univ _, hu⟩
    · exact fun h => ((hodd u).1 (mem_filter.1 h).2).2.1 rfl
  obtain ⟨N, K, h1, h2, h3, h4, h5⟩ := ih _ hlt (c + k) rfl
  have hout : ∀ m ∈ N, m.1 ≠ u ∧ m.2 ≠ u ∧ m.1 ≠ w ∧ m.2 ≠ w := by
    intro m hm
    have ha := (hodd m.1).1 ((h4 _).1 (mem_filter.2 ⟨mem_univ _, m, hm, Or.inl rfl⟩))
    have hb := (hodd m.2).1 ((h4 _).1 (mem_filter.2 ⟨mem_univ _, m, hm, Or.inr rfl⟩))
    exact ⟨ha.2.1, hb.2.1, ha.2.2, hb.2.2⟩
  have hnot : (u, w) ∉ N := fun h => (hout _ h).1 rfl
  refine ⟨insert (u, w) N, Function.update K (u, w) k, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases mem_insert.1 hm with rfl | hm
    · exact hne.symm
    · exact h1 m hm
  · intro v m hm m' hm' hv hv'
    rcases mem_insert.1 hm with rfl | hm <;> rcases mem_insert.1 hm' with rfl | hm'
    · rfl
    · obtain ⟨a, b, c, d⟩ := hout m' hm'
      rcases hv with rfl | rfl <;> rcases hv' with h | h <;> contradiction
    · obtain ⟨a, b, c, d⟩ := hout m hm
      rcases hv' with rfl | rfl <;> rcases hv with h | h <;> contradiction
    · exact h2 v m hm m' hm' hv hv'
  · intro m hm
    rcases mem_insert.1 hm with rfl | hm
    · rw [Function.update_self, hk]
    · have hmne : m ≠ (u, w) := fun h => hnot (by rwa [h] at hm)
      rw [Function.update_of_ne hmne, h3 m hm]
  · intro v
    have : v ∈ covered (insert (u, w) N) ↔ (u = v ∨ w = v) ∨ v ∈ covered N := by
      simp [covered]
    rw [this, h4, hodd]
    constructor
    · rintro ((rfl | rfl) | h)
      · exact hu
      · exact hw
      · exact h.1
    · intro h
      by_cases hvu : u = v
      · exact Or.inl (Or.inl hvu)
      · by_cases hvw : w = v
        · exact Or.inl (Or.inr hvw)
        · exact Or.inr ⟨h, Ne.symm hvu, Ne.symm hvw⟩
  · rw [sum_insert hnot, Function.update_self]
    have : ∑ m ∈ N, F2.cost ℓ (Function.update K (u, w) k m) = ∑ m ∈ N, F2.cost ℓ (K m) :=
      sum_congr rfl fun m hm => by
        have hmne : m ≠ (u, w) := fun h => hnot (by rwa [h] at hm)
        rw [Function.update_of_ne hmne]
    rw [this]
    linarith

end Decompose

/-! ### Dual variables -/

/-- Dual variables of matching: `y v` for a vertex, `z B` for a blossom `B ∈ Ω`. -/
structure GrowthDual (V : Type*) where
  /-- The dual variables of the vertices. -/
  y : V → ℝ
  /-- The blossoms. -/
  Ω : Finset (Finset V)
  /-- The dual variables of the blossoms. -/
  z : Finset V → ℝ

namespace GrowthDual

variable (d : GrowthDual V) (σ : V → F2)

/-- The radius of a defect. -/
def rad (v : V) : ℝ := d.y v + ∑ B ∈ d.Ω with v ∈ B, d.z B

/-- The dual variable of a vertex, `0` if it is not a defect. -/
def yd (v : V) : ℝ := if σ v = 0 then 0 else d.y v

/-- The part of the distance between `u` and `w` covered by the regions: the dual variables of all
sets that contain exactly one of `u` and `w`. -/
def load (u w : V) : ℝ := d.yd σ u + d.yd σ w + ∑ B ∈ d.Ω with ¬ (u ∈ B ↔ w ∈ B), d.z B

omit [Fintype V] in
theorem load_comm (u w : V) : d.load σ u w = d.load σ w u := by
  unfold load
  rw [add_comm (d.yd σ u)]
  congr 1
  exact sum_congr (filter_congr fun B _ => not_congr iff_comm) fun _ _ => rfl

variable {d σ}

omit [Fintype V] in
/-- The load between a defect and a vertex that is not a defect is the radius of the defect. -/
theorem load_eq_rad (hsub : ∀ B ∈ d.Ω, ∀ v ∈ B, σ v ≠ 0) {u w : V} (hu : σ u ≠ 0) (hw : σ w = 0) :
    d.load σ u w = d.rad u := by
  unfold load rad yd
  simp only [hu, hw, ite_false, ite_true, add_zero]
  congr 1
  refine sum_congr (filter_congr fun B hB => ?_) fun _ _ => rfl
  have : w ∉ B := fun h => hsub B hB w h hw
  simp [this]

omit [Fintype V] in
theorem load_eq_zero (hsub : ∀ B ∈ d.Ω, ∀ v ∈ B, σ v ≠ 0) {u w : V} (hu : σ u = 0) (hw : σ w = 0) :
    d.load σ u w = 0 := by
  unfold load yd
  rw [filter_false_of_mem fun B hB => ?_]
  · simp [hu, hw]
  · have h1 : w ∉ B := fun h => hsub B hB w h hw
    have h2 : u ∉ B := fun h => hsub B hB u h hu
    simp [h1, h2]

/-- **Accounting.** For a set `N` of pairs that covers every defect at most once, the loads of the
pairs and the radii of the uncovered defects add up to the dual variables, each blossom counted once
for every pair crossing it and every uncovered vertex in it. -/
theorem sum_load_add_sum_rad (hsub : ∀ B ∈ d.Ω, ∀ v ∈ B, σ v ≠ 0) {N : Finset (V × V)}
    (hN : ∀ m ∈ N, m.1 ≠ m.2)
    (hone : ∀ v, σ v ≠ 0 → ∀ m ∈ N, ∀ m' ∈ N, (m.1 = v ∨ m.2 = v) → (m'.1 = v ∨ m'.2 = v) →
      m = m') :
    ∑ m ∈ N, d.load σ m.1 m.2 + ∑ v with σ v ≠ 0 ∧ v ∉ covered N, d.rad v =
      ∑ v, d.yd σ v + ∑ B ∈ d.Ω, d.z B * ((#(N.filter fun m => ¬ (m.1 ∈ B ↔ m.2 ∈ B)) : ℝ) +
        #(B.filter (· ∉ covered N))) := by
  have h1 : ∑ m ∈ N, (d.yd σ m.1 + d.yd σ m.2) = ∑ v ∈ covered N, d.yd σ v :=
    sum_ends hN fun v hv => hone v fun h => hv (by simp [yd, h])
  have h2 : ∑ v with σ v ≠ 0 ∧ v ∉ covered N, d.y v = ∑ v with v ∉ covered N, d.yd σ v := by
    simp only [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : σ v = 0 <;> simp [yd, h]
  have h3 : ∑ m ∈ N, ∑ B ∈ d.Ω with ¬ (m.1 ∈ B ↔ m.2 ∈ B), d.z B =
      ∑ B ∈ d.Ω, d.z B * #(N.filter fun m => ¬ (m.1 ∈ B ↔ m.2 ∈ B)) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h4 : ∑ v with σ v ≠ 0 ∧ v ∉ covered N, ∑ B ∈ d.Ω with v ∈ B, d.z B =
      ∑ B ∈ d.Ω, d.z B * #(B.filter (· ∉ covered N)) := by
    simp only [sum_filter (s := d.Ω)]
    rw [sum_comm]
    refine sum_congr rfl fun B hB => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub B hB v h.1, h.2⟩, h.1⟩⟩
  have h5 : ∑ m ∈ N, d.load σ m.1 m.2 = ∑ m ∈ N, (d.yd σ m.1 + d.yd σ m.2) +
      ∑ m ∈ N, ∑ B ∈ d.Ω with ¬ (m.1 ∈ B ↔ m.2 ∈ B), d.z B := sum_add_distrib
  have h6 : ∑ v with σ v ≠ 0 ∧ v ∉ covered N, d.rad v =
      ∑ v with σ v ≠ 0 ∧ v ∉ covered N, d.y v +
        ∑ v with σ v ≠ 0 ∧ v ∉ covered N, ∑ B ∈ d.Ω with v ∈ B, d.z B := sum_add_distrib
  have h7 : ∑ v ∈ covered N, d.yd σ v + ∑ v with v ∉ covered N, d.yd σ v = ∑ v, d.yd σ v := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ covered N) (d.yd σ), filter_mem_eq_inter,
      univ_inter]
  rw [h5, h6, h1, h2, h3, h4, ← h7]
  simp_rw [mul_add]
  rw [sum_add_distrib]
  ring

end GrowthDual

/-! ### Growth states -/

/-- The state of a primal-dual matching algorithm with uniform growth at time `τ`, for the syndrome
`σ` on the detector graph `ends` with open vertices `O` and edge lengths `ℓ`. -/
structure GrowthState (ends : E → V × V) (O : V → Prop) (ℓ : E → ℝ) (σ : V → F2) (τ : ℝ)
    extends GrowthDual V where
  /-- The matched pairs. The first vertex is a defect, the second a defect or an open vertex. -/
  M : Finset (V × V)
  /-- The chain that connects a matched pair. -/
  path : V × V → E → F2
  /-- Blossoms have nonnegative dual variables. -/
  z_nonneg : ∀ B ∈ Ω, 0 ≤ z B
  /-- A blossom has an odd number of vertices. -/
  odd : ∀ B ∈ Ω, Odd #B
  /-- The vertices of a blossom are defects. -/
  sub : ∀ B ∈ Ω, ∀ v ∈ B, σ v ≠ 0
  /-- No pair of defects and no defect and open vertex is overtight. -/
  feasible : ∀ u w, σ u ≠ 0 → (σ w ≠ 0 ∨ O w) → u ≠ w → ∀ K : E → F2,
    bd ends K = EndpointPairing.mark u w → toGrowthDual.load σ u w ≤ F2.cost ℓ K
  /-- The first vertex of a matched pair is a defect. -/
  fst_defect : ∀ m ∈ M, σ m.1 ≠ 0
  /-- The second vertex of a matched pair is a defect or open. -/
  snd_defect : ∀ m ∈ M, σ m.2 ≠ 0 ∨ O m.2
  /-- A matched pair has two different vertices. -/
  ne : ∀ m ∈ M, m.1 ≠ m.2
  /-- The chain of a matched pair connects its vertices. -/
  bd_path : ∀ m ∈ M, bd ends (path m) = EndpointPairing.mark m.1 m.2
  /-- Matched pairs are tight. -/
  tight : ∀ m ∈ M, F2.cost ℓ (path m) = toGrowthDual.load σ m.1 m.2
  /-- A defect is matched at most once. -/
  once : ∀ v, σ v ≠ 0 → ∀ m ∈ M, ∀ m' ∈ M, (m.1 = v ∨ m.2 = v) → (m'.1 = v ∨ m'.2 = v) → m = m'
  /-- A blossom is crossed by one matched pair or contains one unmatched defect. -/
  crossed : ∀ B ∈ Ω, #(M.filter fun m => ¬ (m.1 ∈ B ↔ m.2 ∈ B)) + #(B.filter (· ∉ covered M)) = 1
  /-- No radius exceeds the time. -/
  rad_le : ∀ v, σ v ≠ 0 → toGrowthDual.rad v ≤ τ
  /-- The region of an unmatched defect has grown at unit speed since time `0`. -/
  rad_eq : ∀ v, σ v ≠ 0 → v ∉ covered M → toGrowthDual.rad v = τ

namespace GrowthState

variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {ℓ : E → ℝ} {σ : V → F2} {τ : ℝ}
  (s : GrowthState ends O ℓ σ τ)

/-- The correction of a state: the sum of the chains of the matched pairs. -/
def correction : E → F2 := ∑ m ∈ s.M, s.path m

/-- The unmatched defects. -/
def unmatched : Finset V := univ.filter fun v => σ v ≠ 0 ∧ v ∉ covered s.M

/-- The free vertices of the correction are the unmatched defects. -/
theorem free_correction (hσ : ∀ v, O v → σ v = 0) :
    free ends O σ s.correction = s.unmatched := by
  ext v
  rw [mem_free, unmatched, mem_filter]
  simp only [mem_univ, true_and, Pi.add_apply]
  by_cases hv : O v
  · simp [relBd_apply_of_open _ _ _ hv, hσ v hv]
  have hsum : relBd ends O s.correction v =
      ∑ m ∈ s.M, ((if m.1 = v then 1 else 0 : F2) + if m.2 = v then 1 else 0) := by
    rw [relBd_eq_ite, ite_eq_right hv, correction, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun m hm => ?_
    rw [s.bd_path m hm]
    simp [EndpointPairing.mark, Pi.single_apply, eq_comm]
  by_cases hd : σ v = 0
  · have h0 : ∀ m ∈ s.M, ((if m.1 = v then 1 else 0 : F2) + if m.2 = v then 1 else 0) = 0 := by
      intro m hm
      have h1 : m.1 ≠ v := fun h => s.fst_defect m hm (h ▸ hd)
      have h2 : m.2 ≠ v := fun h => (s.snd_defect m hm).elim (fun h' => h' (h ▸ hd))
        fun h' => hv (h ▸ h')
      simp [h1, h2]
    rw [hsum, sum_eq_zero h0]
    simp [hd]
  · rw [hsum, sum_ends (f := fun u => if u = v then (1 : F2) else 0) s.ne fun u hu => by
      have : u = v := by by_contra h; exact hu (by simp [h])
      exact this ▸ s.once v hd, sum_ite_eq']
    by_cases hc : v ∈ covered s.M <;> simp [hc, F2.eq_one_of_ne_zero hd, F2.add_self]

/-- **The correction of a growth state at time `τ` is optimal for the price `τ`.** -/
theorem isPricedOpt (hℓ : ∀ e, 0 ≤ ℓ e) (hσ : ∀ v, O v → σ v = 0) (hτ : 0 ≤ τ) :
    IsPricedOpt ends O ℓ τ σ s.correction := by
  classical
  intro c'
  set d := s.toGrowthDual with hd
  -- the value of the state is at most the dual objective
  have hprimal : F2.cost ℓ s.correction + τ * #(free ends O σ s.correction) ≤
      ∑ v, d.yd σ v + ∑ B ∈ d.Ω, d.z B := by
    have h1 := d.sum_load_add_sum_rad s.sub s.ne s.once
    have h2 : ∑ B ∈ d.Ω, d.z B * ((#(s.M.filter fun m => ¬ (m.1 ∈ B ↔ m.2 ∈ B)) : ℝ) +
        #(B.filter (· ∉ covered s.M))) = ∑ B ∈ d.Ω, d.z B :=
      sum_congr rfl fun B hB => by
        have := s.crossed B hB
        rw [← Nat.cast_add, this, Nat.cast_one, mul_one]
    have h3 : ∑ v with σ v ≠ 0 ∧ v ∉ covered s.M, d.rad v = τ * #s.unmatched := by
      rw [sum_congr rfl fun v hv => s.rad_eq v (mem_filter.1 hv).2.1 (mem_filter.1 hv).2.2,
        sum_const, nsmul_eq_mul, mul_comm]
      rfl
    have h4 : F2.cost ℓ s.correction ≤ ∑ m ∈ s.M, d.load σ m.1 m.2 :=
      (cost_sum_le hℓ _ _).trans_eq (sum_congr rfl s.tight)
    rw [s.free_correction hσ]
    linarith
  refine hprimal.trans ?_
  -- weak duality for `c'`
  obtain ⟨N, K, hN, hone, hbd, hcov, hcost⟩ := exists_pairing (ends := ends) hℓ c'
  have h1 := d.sum_load_add_sum_rad s.sub hN fun v _ => hone v
  have h2 : ∑ B ∈ d.Ω, d.z B ≤ ∑ B ∈ d.Ω, d.z B *
      ((#(N.filter fun m => ¬ (m.1 ∈ B ↔ m.2 ∈ B)) : ℝ) + #(B.filter (· ∉ covered N))) := by
    refine sum_le_sum fun B hB => le_mul_of_one_le_right (s.z_nonneg B hB) ?_
    norm_cast
    by_contra hlt
    have hz1 : #(N.filter fun m => ¬ (m.1 ∈ B ↔ m.2 ∈ B)) = 0 := by omega
    have hz2 : #(B.filter (· ∉ covered N)) = 0 := by omega
    rw [card_eq_zero, filter_eq_empty_iff] at hz1 hz2
    have h3 := sum_ends (f := fun v => if v ∈ B then 1 else 0) hN fun v _ => hone v
    have h4 : ∑ v ∈ covered N, (if v ∈ B then 1 else 0) = #B := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext v
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨not_not.1 (hz2 h), h⟩⟩
    have h5 : Even (∑ m ∈ N, ((if m.1 ∈ B then 1 else 0) + if m.2 ∈ B then 1 else 0)) := by
      refine Finset.even_sum _ fun m hm => ?_
      have := not_not.1 (hz1 hm)
      by_cases h : m.1 ∈ B
      · simp [h, this.1 h]
      · simp [h, this.not.1 h]
    rw [h3, h4] at h5
    exact Nat.not_even_iff_odd.2 (s.odd B hB) h5
  let bad : V → ℝ := fun x => if σ x = 0 ∧ ¬ O x then τ else 0
  have hbad0 : ∀ x, 0 ≤ bad x := fun x => by simp only [bad]; split_ifs <;> [exact hτ; exact le_rfl]
  have h3 : ∀ m ∈ N, d.load σ m.1 m.2 ≤ F2.cost ℓ (K m) + (bad m.1 + bad m.2) := by
    intro m hm
    have hK := cost_nonneg hℓ (K m)
    have hb1 := hbad0 m.1
    have hb2 := hbad0 m.2
    by_cases h1 : σ m.1 = 0 <;> by_cases h2 : σ m.2 = 0
    · rw [GrowthDual.load_eq_zero s.sub h1 h2]; positivity
    · by_cases hO : O m.1
      · have := s.feasible m.2 m.1 h2 (Or.inr hO) (hN m hm).symm (K m)
          (by rw [hbd m hm]; exact add_comm _ _)
        rw [d.load_comm]
        linarith
      · rw [d.load_comm, GrowthDual.load_eq_rad s.sub h2 h1]
        have h3 : bad m.1 = τ := by simp [bad, h1, hO]
        have := s.rad_le m.2 h2
        linarith
    · by_cases hO : O m.2
      · have := s.feasible m.1 m.2 h1 (Or.inr hO) (hN m hm) (K m) (hbd m hm)
        linarith
      · rw [GrowthDual.load_eq_rad s.sub h1 h2]
        have h3 : bad m.2 = τ := by simp [bad, h2, hO]
        have := s.rad_le m.1 h1
        linarith
    · have := s.feasible m.1 m.2 h1 (Or.inl h2) (hN m hm) (K m) (hbd m hm)
      linarith
  have h4 : ∑ m ∈ N, (bad m.1 + bad m.2) = ∑ v ∈ covered N, bad v :=
    sum_ends hN fun v _ => hone v
  have h5 : ∑ v with σ v ≠ 0 ∧ v ∉ covered N, d.rad v ≤
      ∑ _v ∈ univ.filter fun v => σ v ≠ 0 ∧ v ∉ covered N, τ :=
    sum_le_sum fun v hv => s.rad_le v (mem_filter.1 hv).2.1
  have h6 : ∑ v ∈ covered N, bad v + ∑ _v ∈ univ.filter (fun v => σ v ≠ 0 ∧ v ∉ covered N), τ =
      τ * #(free ends O σ c') := by
    have hf : ∀ v, v ∈ free ends O σ c' ↔
        (v ∈ covered N ∧ σ v = 0 ∧ ¬ O v) ∨ (σ v ≠ 0 ∧ v ∉ covered N) := by
      intro v
      rw [mem_free, hcov, Pi.add_apply, relBd_eq_ite]
      by_cases hO : O v
      · simp [hO, hσ v hO]
      · rcases F2.eq_zero_or_eq_one (σ v) with h | h <;>
          rcases F2.eq_zero_or_eq_one (bd ends c' v) with h' | h' <;>
          simp [hO, h, h', F2.add_self]
    have hdisj : Disjoint ((covered N).filter fun v => σ v = 0 ∧ ¬ O v)
        (univ.filter fun v => σ v ≠ 0 ∧ v ∉ covered N) :=
      disjoint_left.2 fun v h h' => (mem_filter.1 h').2.1 (mem_filter.1 h).2.1
    have hun : free ends O σ c' = ((covered N).filter fun v => σ v = 0 ∧ ¬ O v) ∪
        univ.filter fun v => σ v ≠ 0 ∧ v ∉ covered N := by
      ext v
      rw [hf]
      simp only [mem_union, mem_filter, mem_univ, true_and]
    simp only [bad]
    rw [hun, card_union_of_disjoint hdisj, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    ring
  have h7 := sum_le_sum h3
  rw [sum_add_distrib, h4] at h7
  linarith

omit [DecidablePred O] in
/-- Matched pairs at time `τ` have distance at most `2 τ`. -/
theorem cost_path_le (hτ : 0 ≤ τ) {m : V × V} (hm : m ∈ s.M) : F2.cost ℓ (s.path m) ≤ 2 * τ := by
  rw [s.tight m hm]
  have h1 := s.rad_le _ (s.fst_defect m hm)
  by_cases h : σ m.2 = 0
  · rw [GrowthDual.load_eq_rad s.sub (s.fst_defect m hm) h]
    linarith
  · have h2 := s.rad_le _ h
    have h3 : ∑ B ∈ s.Ω with ¬ (m.1 ∈ B ↔ m.2 ∈ B), s.z B ≤
        ∑ B ∈ s.Ω with m.1 ∈ B, s.z B + ∑ B ∈ s.Ω with m.2 ∈ B, s.z B := by
      simp only [sum_filter]
      rw [← sum_add_distrib]
      refine sum_le_sum fun B hB => ?_
      have := s.z_nonneg B hB
      by_cases ha : m.1 ∈ B <;> by_cases hb : m.2 ∈ B <;> simp [ha, hb, this]
    unfold GrowthDual.rad at h1 h2
    unfold GrowthDual.load GrowthDual.yd
    simp only [s.fst_defect m hm, h, ite_false]
    linarith

end GrowthState

/-! ### The growth time bounds every growth state -/

section Time

variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {ℓ : E → ℝ}

/-- A priced optimum with a free vertex has a price of at most the growth time. -/
theorem le_growthTime (hℓ : ∀ e, 0 ≤ ℓ e) {Φ : Finset E} {τ : ℝ} (hτ : 0 ≤ τ) {z c : E → F2}
    (hz : ∀ e, z e ≠ 0 → e ∈ Φ) (hc : IsPricedOpt ends O ℓ τ (relBd ends O z) c)
    (hfree : (free ends O (relBd ends O z) c).Nonempty) : τ ≤ growthTime ends O ℓ Φ := by
  classical
  refine le_csSup ⟨∑ e, ℓ e, ?_⟩ ⟨hτ, z, c, hz, hc, hfree⟩
  rintro t ⟨ht, z, c, hz, hc, v, hv⟩
  obtain ⟨l, -, h⟩ := exists_gain_of_free hℓ ht hz hc hv
  refine h.trans ?_
  unfold gain
  have h1 : 0 ≤ ∑ e ∈ edgesOf l with e ∉ Φ, ℓ e := sum_nonneg fun e _ => hℓ e
  have h2 : ∑ e ∈ edgesOf l with e ∈ Φ, ℓ e ≤ ∑ e, ℓ e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hℓ e
  linarith

/-- **An unmatched defect at time `τ` implies that `τ` is at most the growth time.** -/
theorem GrowthState.le_growthTime (hℓ : ∀ e, 0 ≤ ℓ e) {Φ : Finset E} {τ : ℝ} (hτ : 0 ≤ τ)
    {z : E → F2} (hz : ∀ e, z e ≠ 0 → e ∈ Φ) (s : GrowthState ends O ℓ (relBd ends O z) τ)
    (h : s.unmatched.Nonempty) : τ ≤ growthTime ends O ℓ Φ := by
  have hσ : ∀ v, O v → relBd ends O z v = 0 := fun v hv => relBd_apply_of_open _ _ _ hv
  exact MatchingGrowth.le_growthTime hℓ hτ hz (s.isPricedOpt hℓ hσ hτ)
    (by rwa [s.free_correction hσ])

/-- **At time `t = O(log n)` every defect is matched, with high probability**, in every growth state
for every error inside the fault set. -/
theorem prob_growthState_le [DecidableEq E] {w : Finset E → ℝ} {p : E → ℝ} {θ ρ κ : ℝ}
    (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e)
    (hℓ : ∀ e, 0 ≤ ℓ e) (hθ : 0 < θ) (hκ : 1 ≤ κ)
    (hp : ∀ e, p e ≤ openFactor ends O κ e * Real.exp (-(θ * ℓ e))) (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    (hsum : ∀ v, ¬ O v → ∑ e with (ends e).1 = v ∨ (ends e).2 = v,
      2 * Real.exp (-(θ * ℓ e / 2)) / (ρ + 2 * Real.exp (-(θ * ℓ e / 2))) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    eventProb w (fun Φ => ∃ z : E → F2, (∀ e, z e ≠ 0 → e ∈ Φ) ∧
        ∃ s : GrowthState ends O ℓ (relBd ends O z) t, s.unmatched.Nonempty) ≤
      (1 + 3 * κ * Fintype.card V / (1 - ρ)) * Real.exp (-(θ * t / 2)) :=
  (eventProb_mono hw.nonneg fun _ ⟨_, hz, s, hs⟩ => s.le_growthTime hℓ ht hz hs).trans
    (prob_growthTime_ge_le hw hp0 hℓ hθ hκ hp hρ hρ1 hsum t)

end Time

end MatchingGrowth
