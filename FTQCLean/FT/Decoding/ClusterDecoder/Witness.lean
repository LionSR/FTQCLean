/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ClusterDecoder.Growth

/-!
# Long growth of clusters has a dense connected witness, for every parity-check matrix

The accounting of `FTQCLean/Binary/UnionFind/ForestMoat.lean` is applied to the growth of
`FTQCLean/FT/Decoding/ClusterDecoder/Growth.lean`. Two faults are adjacent if they share a check
(`faultGraph`). Let every fault have at most `w` checks. We construct connected sets `T` of faults
of which at least a fraction `1 / (12 w + 1)` belongs to the error, although the clusters
themselves may contain exponentially more checks.

A round is split in two steps, so that every new pair of checks touches a cluster that grows: first
the unsolvable clusters absorb the new checks, then clusters that share a fault merge.

## Main result

* `exists_dense`: for an error `z` and given segments, a connected set `T` of faults that touches
  a given check, contains all faults of `z` that share a check with `T`, and the segments that it
  touches, with `|T| ≤ (12 w + 1) |T ∩ z|`. If it touches a check whose cluster is unsolvable in the
  first `s + 1` rounds, then `s + 1 ≤ w |T ∩ z|`.
-/

open Finset Matrix Peeling UnionFind ForestMoat

namespace ClusterGrowth

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F]
variable (H : Matrix C F F2) (σ : C → F2)

/-- The number of rounds after which the region is stable. -/
abbrev lastRound (C : Type*) [Fintype C] : ℕ := Fintype.card C

omit [DecidableEq F] in
theorem region_eq_last {s : ℕ} (h : lastRound C ≤ s) :
    region H σ s = region H σ (lastRound C) := by
  have hfix := iterate_fixed (grow H σ) (fun U => subset_union_left)
    (univ.filter fun c => σ c ≠ 0)
  induction s, h using Nat.le_induction with
  | base => rfl
  | succ s _ ih => rw [region_succ, ih]; exact hfix

omit [DecidableEq F] in
theorem region_subset_last (s : ℕ) : region H σ s ⊆ region H σ (lastRound C) := by
  rcases le_total s (lastRound C) with h | h
  · exact region_mono h
  · rw [region_eq_last H σ h]

/-! ### Two steps per round -/

open Classical in
/-- The pairs in the region of round `s` and the pairs that touch an unsolvable cluster. -/
noncomputable def halfPairs (s : ℕ) : Finset (F × C × C) :=
  pairs H (region H σ s) ∪ univ.filter fun e => e.2.1 ∈ FlipDecoder.nbr H e.1 ∧ e.2.2 ∈
      FlipDecoder.nbr H e.1 ∧
    ((e.2.1 ∈ region H σ s ∧ ¬ Solvable H σ (clAt H σ s e.2.1)) ∨
      (e.2.2 ∈ region H σ s ∧ ¬ Solvable H σ (clAt H σ s e.2.2)))

/-- The pairs at each step: none, then alternately those of round `s` and `halfPairs s`. -/
noncomputable def tick : ℕ → Finset (F × C × C)
  | 0 => ∅
  | n + 1 => if n % 2 = 0 then pairs H (region H σ (n / 2)) else halfPairs H σ (n / 2)

/-- The clusters that are active at each step. -/
def tickAct : ℕ → Finset C → Prop
  | 0, N => ∃ c ∈ N, σ c ≠ 0
  | n + 1, N => if n % 2 = 0 then ¬ Solvable H σ N else
      ∃ d ∈ N, d ∈ region H σ (n / 2) ∧ ¬ Solvable H σ (clAt H σ (n / 2) d)

variable {H σ}

theorem tick_odd (s : ℕ) : tick H σ (2 * s + 1) = pairs H (region H σ s) := by
  simp [tick]

theorem tick_even (s : ℕ) : tick H σ (2 * s + 2) = halfPairs H σ s := by
  have h1 : (2 * s + 1) % 2 = 1 := by omega
  have h2 : (2 * s + 1) / 2 = s := by omega
  simp [tick, h1, h2]

omit [DecidableEq F] in
theorem tickAct_odd (s : ℕ) (N : Finset C) :
    tickAct H σ (2 * s + 1) N ↔ ¬ Solvable H σ N := by
  simp [tickAct]

omit [DecidableEq F] in
theorem tickAct_even (s : ℕ) (N : Finset C) : tickAct H σ (2 * s + 2) N ↔
    ∃ d ∈ N, d ∈ region H σ s ∧ ¬ Solvable H σ (clAt H σ s d) := by
  have h1 : (2 * s + 1) % 2 = 1 := by omega
  have h2 : (2 * s + 1) / 2 = s := by omega
  simp [tickAct, h1, h2]

theorem step_cases (τ : ℕ) : τ = 0 ∨ (∃ s, τ = 2 * s + 1) ∨ ∃ s, τ = 2 * s + 2 := by
  rcases Nat.even_or_odd' τ with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨k, by ring⟩)
  · exact Or.inr (Or.inl ⟨k, rfl⟩)

theorem pairs_subset_half (s : ℕ) : pairs H (region H σ s) ⊆ halfPairs H σ s :=
  subset_union_left

theorem half_subset_pairs (s : ℕ) : halfPairs H σ s ⊆ pairs H (region H σ (s + 1)) := by
  classical
  refine union_subset (pairs_mono (region_mono (Nat.le_succ s))) fun e he => ?_
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 he
  refine mem_filter.2 ⟨mem_univ _, h1, h2, ?_⟩
  rw [region_succ]
  rcases h3 with ⟨hU, hact⟩ | ⟨hU, hact⟩
  · exact ⟨mem_union_left _ hU, mem_union_right _
      (mem_filter.2 ⟨mem_univ _, e.1, h2, e.2.1, h1, hU, hact⟩)⟩
  · exact ⟨mem_union_right _ (mem_filter.2 ⟨mem_univ _, e.1, h1, e.2.2, h2, hU, hact⟩),
      mem_union_left _ hU⟩

theorem tick_mono : Monotone (tick H σ) := by
  refine monotone_nat_of_le_succ fun τ => ?_
  rcases step_cases τ with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact empty_subset _
  · rw [tick_odd, tick_even]; exact pairs_subset_half s
  · rw [tick_even, show 2 * s + 2 + 1 = 2 * (s + 1) + 1 by ring, tick_odd]
    exact half_subset_pairs s

/-- The last step. -/
abbrev lastTick (C : Type*) [Fintype C] : ℕ := 2 * lastRound C + 1

theorem tick_subset_last (τ : ℕ) : tick H σ τ ⊆ tick H σ (lastTick C) := by
  rw [tick_odd]
  refine (tick_mono (show τ ≤ 2 * τ + 1 by omega)).trans ?_
  rw [tick_odd]
  exact pairs_mono (region_subset_last H σ τ)

theorem mem_checks_of_tick {τ : ℕ} {e : F × C × C} (he : e ∈ tick H σ τ) :
    e.2.1 ∈ FlipDecoder.nbr H e.1 ∧ e.2.2 ∈ FlipDecoder.nbr H e.1 := by
  have h := tick_subset_last τ he
  rw [tick_odd] at h
  exact ⟨(mem_filter.1 h).2.1, (mem_filter.1 h).2.2.1⟩

/-- The growth of the clusters as a process with activity. -/
noncomputable def process (H : Matrix C F F2) (σ : C → F2) (Seg : C → C → Prop)
    (hSeg : ∀ {x y}, Seg x y → y ∈ clAt H σ (lastRound C) x)
    (huniq : ∀ {x y x' y'}, Seg x y → Seg x' y' → x' ∈ clAt H σ (lastRound C) x →
      x = x' ∧ y = y') : Process (ends (C := C) (F := F)) where
  K := tick H σ
  mono := tick_mono
  F := (exists_forest_spans_all (ends := ends) (O := fun _ => False) (tick_mono (H := H) (σ := σ))
    (lastTick C)).choose
  forest := (exists_forest_spans_all (ends := ends) (O := fun _ => False)
    (tick_mono (H := H) (σ := σ)) (lastTick C)).choose_spec.2.1
  spans τ := by
    have h := (exists_forest_spans_all (ends := ends) (O := fun _ => False)
      (tick_mono (H := H) (σ := σ)) (lastTick C)).choose_spec.2.2
    rcases le_total τ (lastTick C) with hτ | hτ
    · exact h τ hτ
    · rw [show tick H σ τ = tick H σ (lastTick C) from
        (tick_subset_last τ).antisymm (tick_mono hτ)]
      exact h _ le_rfl
  Act := tickAct H σ
  core τ w := PreCore H σ ((τ + 1) / 2) w
  core_anti h hw := hw.mono (by omega)
  act_of_core := by
    intro τ w hw
    rcases step_cases τ with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨w, self_mem_cluster _ _, hw.1⟩
    · rw [tickAct_odd, tick_odd]
      exact hw.2 s (by omega)
    · rw [tickAct_even]
      exact ⟨w, self_mem_cluster _ _, mem_region_of_ne hw.1 s, hw.2 s (by omega)⟩
  exists_core := by
    intro τ v hv
    rcases step_cases τ with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · obtain ⟨c, hc, hσ⟩ := hv
      exact ⟨c, hc, hσ, fun s hs => absurd hs (by omega)⟩
    · rw [tickAct_odd, tick_odd] at hv
      obtain ⟨w, hw, hcore⟩ := ClusterGrowth.exists_core hv
      rw [tick_odd]
      exact ⟨w, hw, hcore.mono (by omega)⟩
    · rw [tickAct_even] at hv
      obtain ⟨d, hd, -, hact⟩ := hv
      obtain ⟨w, hw, hcore⟩ := ClusterGrowth.exists_core hact
      refine ⟨w, ?_, hcore.mono (by omega)⟩
      rw [← cluster_eq_of_mem hd, tick_even]
      exact cluster_mono (pairs_subset_half s) d hw
  act_of_new := by
    classical
    intro τ e he he'
    rcases step_cases τ with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [show 0 + 1 = 2 * 0 + 1 from rfl, tick_odd] at he
      have h1 := (mem_filter.1 he).2.2.2.1
      exact ⟨e.2.1, Or.inl rfl, e.2.1, self_mem_cluster _ _, (mem_filter.1 h1).2⟩
    · rw [show 2 * s + 1 + 1 = 2 * s + 2 from rfl, tick_even] at he
      rw [tick_odd] at he'
      obtain ⟨-, -, -, h | h⟩ := mem_filter.1 ((mem_union.1 he).resolve_left he')
      · exact ⟨e.2.1, Or.inl rfl, by rw [tickAct_odd, tick_odd]; exact h.2⟩
      · exact ⟨e.2.2, Or.inr rfl, by rw [tickAct_odd, tick_odd]; exact h.2⟩
    · rw [show 2 * s + 2 + 1 = 2 * (s + 1) + 1 by ring, tick_odd] at he
      obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 he
      -- a check that is absorbed in this round lies in a growing cluster
      have key : ∀ b, b ∈ region H σ (s + 1) → b ∉ region H σ s →
          tickAct H σ (2 * s + 2) (cluster ends (tick H σ (2 * s + 2)) b) := by
        intro b hb hb'
        rw [region_succ] at hb
        obtain ⟨-, g, hbg, d, hdg, hdU, hact⟩ := mem_filter.1 ((mem_union.1 hb).resolve_left hb')
        rw [tickAct_even, tick_even]
        have hmem : (g, d, b) ∈ halfPairs H σ s := mem_union_right _
          (mem_filter.2 ⟨mem_univ _, hdg, hbg, Or.inl ⟨hdU, hact⟩⟩)
        exact ⟨d, mem_cluster.2 (reachable_ends (ends := ends) hmem).symm, hdU, hact⟩
      by_cases ha : e.2.1 ∈ region H σ s
      · by_cases hb : e.2.2 ∈ region H σ s
        · rw [tick_even] at he'
          exact absurd (pairs_subset_half s (mem_filter.2 ⟨mem_univ _, h1, h2, ha, hb⟩)) he'
        · exact ⟨e.2.2, Or.inr rfl, key _ h4 hb⟩
      · exact ⟨e.2.1, Or.inl rfl, key _ h3 ha⟩
  R := lastTick C
  Seg := Seg
  seg_mem h := by rw [tick_odd]; exact hSeg h
  seg_unique h h' hx := by rw [tick_odd] at hx; exact huniq h h' hx

/-! ### The witness -/

/-- Two faults are adjacent if they share a check. -/
def faultGraph (H : Matrix C F F2) : SimpleGraph F where
  Adj f g := f ≠ g ∧ ∃ c, c ∈ FlipDecoder.nbr H f ∧ c ∈ FlipDecoder.nbr H g
  symm := ⟨fun _ _ ⟨h, c, h1, h2⟩ => ⟨h.symm, c, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype C] [DecidableEq C] [Fintype F] [DecidableEq F] in
/-- The connected component of `f₀` among the faults satisfying `Q`. -/
theorem exists_faultComponent [Fintype C] [Finite F] {Q : F → Prop} {f₀ : F} (h₀ : Q f₀) :
    ∃ T : Finset F, (faultGraph H).IsConnectedFinset T ∧ f₀ ∈ T ∧ (∀ f ∈ T, Q f) ∧
      ∀ f ∈ T, ∀ g, Q g → ∀ c ∈ FlipDecoder.nbr H f, c ∈ FlipDecoder.nbr H g → g ∈ T := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨T, hTQ, hconn, hiso, hne⟩ :=
    (faultGraph H).exists_isolated_connected_sum_ne_zero (univ.filter Q)
      (fun f => if f = f₀ then (1 : ℕ) else 0) (by simp [h₀])
  refine ⟨T, hconn, ?_, fun f hf => (mem_filter.1 (hTQ hf)).2, fun f hf g hg c hcf hcg => ?_⟩
  · by_contra h
    exact hne (sum_eq_zero fun f hf => by
      have : f ≠ f₀ := fun h' => h (h' ▸ hf)
      simp [this])
  · by_contra hgT
    exact hiso f hf g (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hg⟩, hgT⟩)
      ⟨fun h => hgT (h ▸ hf), c, hcf, hcg⟩

/-- The active clusters at the first step of a round are clusters of cores. -/
theorem activeCores_odd {Seg : C → C → Prop}
    (hSeg : ∀ {x y}, Seg x y → y ∈ clAt H σ (lastRound C) x)
    (huniq : ∀ {x y x' y'}, Seg x y → Seg x' y' → x' ∈ clAt H σ (lastRound C) x →
      x = x' ∧ y = y') {t : C → Prop} {s : ℕ} {N : Finset C}
    (hN : N ∈ (process H σ Seg hSeg huniq).activeCores t (2 * s + 1)) :
    ∃ u, PreCore H σ (s + 1) u ∧ t u ∧ N = clAt H σ s u := by
  set P := process H σ Seg hSeg huniq
  obtain ⟨⟨v, rfl⟩, -, u, huN, hcore, htu⟩ := Process.mem_activeCores.1 hN
  refine ⟨u, hcore.mono (by omega), htu, ?_⟩
  rw [← Process.cl_eq (P := P) huN]
  change cluster ends (tick H σ (2 * s + 1)) u = _
  rw [tick_odd]

/-- At the second step of a round there are at most as many active clusters as at the first. -/
theorem card_activeCores_even (Seg : C → C → Prop)
    (hSeg : ∀ {x y}, Seg x y → y ∈ clAt H σ (lastRound C) x)
    (huniq : ∀ {x y x' y'}, Seg x y → Seg x' y' → x' ∈ clAt H σ (lastRound C) x →
      x = x' ∧ y = y') (t : C → Prop) (s : ℕ) :
    #((process H σ Seg hSeg huniq).activeCores t (2 * s + 2)) ≤
      #((process H σ Seg hSeg huniq).activeCores t (2 * s + 1)) := by
  classical
  set P := process H σ Seg hSeg huniq
  have h : ∀ N ∈ P.activeCores t (2 * s + 2), ∃ M ∈ P.activeCores t (2 * s + 1), ∃ u ∈ M,
      N = P.cl (2 * s + 2) u := by
    intro N hN
    obtain ⟨⟨v, rfl⟩, -, u, huN, hcore, htu⟩ := Process.mem_activeCores.1 hN
    refine ⟨P.cl (2 * s + 1) u, Process.cl_mem_activeCores (hcore.mono (by omega)) htu, u,
      self_mem_cluster _ _, (Process.cl_eq (P := P) huN).symm⟩
  rcases (P.activeCores t (2 * s + 2)).eq_empty_or_nonempty with h0 | ⟨N₀, hN₀⟩
  · rw [h0]; simp
  have : Nonempty C := by
    obtain ⟨_, _, u, _⟩ := h N₀ hN₀
    exact ⟨u⟩
  choose! M hM u hu hN using h
  refine card_le_card_of_injOn M hM fun N hN₁ N' hN₂ heq => ?_
  rw [hN N hN₁, hN N' hN₂]
  obtain ⟨v, hv⟩ := (Process.mem_activeCores.1 (hM N hN₁)).1
  have h1 := hu N hN₁
  have h2 := hu N' hN₂
  rw [← heq, ← hv] at h2
  rw [← hv] at h1
  have h3 : u N' ∈ P.cl (2 * s + 1) (u N) := by
    rw [Process.cl_eq (P := P) h1]; exact h2
  exact (Process.cl_eq (P := P) (Process.cl_mono (Nat.le_succ (2 * s + 1)) _ h3)).symm

omit [DecidableEq F] in
/-- **A dense connected witness.** Let `z` be an error with syndrome `σ`, all of whose faults have
at most `w` checks, and `Seg` a family of pairs of checks in the final clusters, at most one pair in
each. Let `c₀` be a check of a fault of `z` or the start of a segment. A connected component `T` of
the faults of `z` and the linked faults contains a fault with the check `c₀` and satisfies
`|T| ≤ (12 w + 1) |T ∩ z|`. It contains, with one end of a segment, a path to the other end, and it
bounds the number of rounds in which the clusters that it touches grow. -/
theorem exists_dense {z : F → F2} {w : ℕ} (hw : ∀ f, #(FlipDecoder.nbr H f) ≤ w) (hz : H *ᵥ z = σ)
    (Seg : C → C → Prop) (hSeg : ∀ {x y}, Seg x y → y ∈ clAt H σ (lastRound C) x)
    (huniq : ∀ {x y x' y'}, Seg x y → Seg x' y' → x' ∈ clAt H σ (lastRound C) x →
      x = x' ∧ y = y') {c₀ : C}
    (hc₀ : (∃ f, z f ≠ 0 ∧ c₀ ∈ FlipDecoder.nbr H f) ∨ ∃ y, Seg c₀ y ∧ c₀ ≠ y) :
    ∃ T : Finset F, (faultGraph H).IsConnectedFinset T ∧ (∃ f ∈ T, c₀ ∈ FlipDecoder.nbr H f) ∧
      (∀ f ∈ T, ∀ g, z g ≠ 0 → ∀ c ∈ FlipDecoder.nbr H f, c ∈ FlipDecoder.nbr H g → g ∈ T) ∧
      (∀ x y, Seg x y → (∃ f ∈ T, x ∈ FlipDecoder.nbr H f) → ∃ f ∈ T, y ∈ FlipDecoder.nbr H f) ∧
      #T ≤ (12 * w + 1) * #(T.filter (z · ≠ 0)) ∧
      ∀ s c, PreCore H σ (s + 1) c → (∃ f ∈ T, c ∈ FlipDecoder.nbr H f) →
        s + 1 ≤ w * #(T.filter (z · ≠ 0)) := by
  classical
  let P := process H σ Seg hSeg huniq
  obtain ⟨f₀, hf₀, hcf₀⟩ : ∃ f, (z f ≠ 0 ∨ ∃ a b, P.Link (f, a, b)) ∧ c₀ ∈ FlipDecoder.nbr H f := by
    rcases hc₀ with ⟨f, hf, hcf⟩ | ⟨y, hs, hne⟩
    · exact ⟨f, Or.inl hf, hcf⟩
    · obtain ⟨q, hq⟩ := Process.exists_isPath (P.seg_mem hs)
      obtain ⟨e, he, hinc⟩ := hq.exists_inc hne
      have h1 := mem_checks_of_tick (hq.mem he).2
      refine ⟨e.1, Or.inr ⟨e.2.1, e.2.2, .seg hs hq he⟩, ?_⟩
      rcases hinc with h | h
      · exact h ▸ h1.1
      · exact h ▸ h1.2
  obtain ⟨T, hconn, hf₀T, hTQ, hTcl⟩ := exists_faultComponent (H := H)
    (Q := fun f => z f ≠ 0 ∨ ∃ a b, P.Link (f, a, b)) hf₀
  let t : C → Prop := fun c => ∃ f ∈ T, c ∈ FlipDecoder.nbr H f
  set D := T.filter (z · ≠ 0) with hD
  let Z : Finset (F × C × C) := univ.filter fun e => P.Link e ∧ e.1 ∈ T
  have hLK : ∀ {e}, P.Link e → e.2.1 ∈ FlipDecoder.nbr H e.1 ∧ e.2.2 ∈ FlipDecoder.nbr H e.1 := by
    intro e he
    cases he with
    | group _ _ _ hq hqe => exact mem_checks_of_tick (hq.mem hqe).2
    | attach _ _ _ _ _ hq hqe => exact mem_checks_of_tick (hq.mem hqe).2
    | seg _ hq hqe => exact mem_checks_of_tick (hq.mem hqe).2
  have hinc : ∀ {e x}, P.Link e → Inc ends e x → x ∈ FlipDecoder.nbr H e.1 := by
    rintro e x he (rfl | rfl)
    · exact (hLK he).1
    · exact (hLK he).2
  have hZ : P.Part Z t :=
    { link := fun e he => (mem_filter.1 he).2.1
      touch := fun e he x hx => ⟨e.1, (mem_filter.1 he).2.2, hinc (mem_filter.1 he).2.1 hx⟩
      mem := fun e he x hx ⟨f, hf, hxf⟩ => mem_filter.2 ⟨mem_univ _, he,
        hTcl f hf e.1 (Or.inr ⟨e.2.1, e.2.2, he⟩) x hxf (hinc he hx)⟩ }
  have htz : ∀ f, z f ≠ 0 → ∀ c ∈ FlipDecoder.nbr H f, t c → f ∈ T := fun f hf c hc ⟨g, hg, hcg⟩ =>
    hTcl g hg f (Or.inl hf) c hcg hc
  -- `t` is closed under merges of cores
  have hgroup : ∀ {τ u v}, P.core τ u → P.core τ v → v ∈ P.cl (τ + 1) u → t u → t v := by
    intro τ u v hu hv hvu htu
    obtain ⟨q, hq⟩ := Process.exists_isPath hvu
    exact hZ.touch_of_path hq (fun f hf => .group hu hv hvu hq hf) htu
  have hclosed : Closed H σ t := by
    intro n u v htu hu hv hvu
    have h1 : (2 * n + 1) / 2 = n := by omega
    refine hgroup (τ := 2 * n) (show PreCore H σ ((2 * n + 1) / 2) u by rwa [h1])
      (show PreCore H σ ((2 * n + 1) / 2) v by rwa [h1]) ?_ htu
    change v ∈ cluster ends (tick H σ (2 * n + 1)) u
    rwa [tick_odd]
  have hmerge : ∀ {s u v}, PreCore H σ (s + 1) u → PreCore H σ (s + 1) v → v ∈ clAt H σ s u →
      t u → t v := by
    intro s u v hu hv hvu htu
    have h1 : (2 * s + 1 + 1) / 2 = s + 1 := by omega
    refine hgroup (τ := 2 * s + 1) (show PreCore H σ ((2 * s + 1 + 1) / 2) u by rwa [h1])
      (show PreCore H σ ((2 * s + 1 + 1) / 2) v by rwa [h1]) ?_ htu
    change v ∈ cluster ends (tick H σ (2 * s + 2)) u
    rw [tick_even]
    exact cluster_mono (pairs_subset_half s) u hvu
  -- incidences of faults of `z` in `T` with their checks
  let J : Finset (Σ _ : F, C) := D.sigma fun f => FlipDecoder.nbr H f
  have hJ : #J ≤ w * #D := by
    rw [card_sigma, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun f _ => hw f
  -- every active cluster with a touched core is left by a fault of `z` in `T`
  have hcross : ∀ {s u}, PreCore H σ (s + 1) u → t u → ∃ j ∈ J, j.2 ∈ clAt H σ s u ∧
      ¬ FlipDecoder.nbr H j.1 ⊆ clAt H σ s u := by
    intro s u hu htu
    obtain ⟨f, hf, c, hc, htc, hcN, hsub⟩ := exists_crossing hz hclosed
      (fun f hf c hc d hd htc => ⟨f, htz f hf c hc htc, hd⟩) hu
      fun v hv hvu => hmerge hu hv hvu htu
    exact ⟨⟨f, c⟩, mem_sigma.2 ⟨mem_filter.2 ⟨htz f hf c hc htc, hf⟩, hc⟩, hcN, hsub⟩
  have hinj : ∀ {s s' u u' : _} {j : Σ _ : F, C}, PreCore H σ (s + 1) u →
      j ∈ J → j.2 ∈ clAt H σ s u → j.2 ∈ clAt H σ s' u' → ¬ FlipDecoder.nbr H j.1 ⊆ clAt H σ s' u' →
      ¬ s < s' := by
    intro s s' u u' j hu hj hju hju' hsub hlt
    refine hsub ?_
    rw [← clAt_eq hju']
    have hact : ¬ Solvable H σ (clAt H σ s j.2) := by
      rw [clAt_eq hju]; exact hu.2 s (Nat.lt_succ_self s)
    have hreg : j.2 ∈ region H σ s := by
      by_contra h
      exact hact (solvable_of_notMem h)
    exact (checks_subset_of_not_solvable (mem_sigma.1 hj).2 hreg hact).trans (clAt_mono hlt _)
  -- the active clusters of the first steps
  have hA0 : #(P.activeCores t 0) ≤ w * #D := by
    refine le_trans ?_ hJ
    have h : ∀ N ∈ P.activeCores t 0, ∃ j ∈ J, N = P.cl 0 j.2 := by
      intro N hN
      obtain ⟨⟨v, rfl⟩, -, u, huN, hcore, htu⟩ := Process.mem_activeCores.1 hN
      obtain ⟨f, hf, huf⟩ : ∃ f, z f ≠ 0 ∧ u ∈ FlipDecoder.nbr H f := by
        by_contra hno
        push Not at hno
        refine hcore.1 ?_
        rw [← hz, mulVec_congr (y := 0), mulVec_zero, Pi.zero_apply]
        intro f hf
        by_contra h
        exact hno f h hf
      exact ⟨⟨f, u⟩, mem_sigma.2 ⟨mem_filter.2 ⟨htz f hf u huf htu, hf⟩, huf⟩,
        (Process.cl_eq (P := P) huN).symm⟩
    refine (card_le_card fun N hN => ?_).trans (card_image_le (s := J) (f := fun j => P.cl 0 j.2))
    obtain ⟨j, hj, rfl⟩ := h N hN
    exact mem_image_of_mem _ hj
  have hodd : ∀ {s N}, N ∈ P.activeCores t (2 * s + 1) → ∃ u, PreCore H σ (s + 1) u ∧ t u ∧
      N = clAt H σ s u := activeCores_odd hSeg huniq
  have hAodd : ∀ n, ∑ s ∈ range n, #(P.activeCores t (2 * s + 1)) ≤ w * #D := by
    intro n
    refine le_trans ?_ hJ
    rw [← card_sigma (range n) fun s => P.activeCores t (2 * s + 1)]
    have h : ∀ a ∈ (range n).sigma fun s => P.activeCores t (2 * s + 1), ∃ j ∈ J,
        j.2 ∈ a.2 ∧ ¬ FlipDecoder.nbr H j.1 ⊆ a.2 := by
      rintro ⟨s, N⟩ ha
      obtain ⟨u, hu, htu, hN⟩ := hodd (mem_sigma.1 ha).2
      simp only at hN ⊢
      rw [hN]
      exact hcross hu htu
    rcases ((range n).sigma fun s => P.activeCores t (2 * s + 1)).eq_empty_or_nonempty with
      h0 | ⟨a₀, ha₀⟩
    · rw [h0]; simp
    have : Nonempty (Σ _ : F, C) := ⟨(h a₀ ha₀).choose⟩
    choose! g hg hg1 hg2 using h
    refine card_le_card_of_injOn g hg ?_
    rintro ⟨s, N⟩ ha ⟨s', N'⟩ ha' heq
    have hj := hg _ ha
    have h1 := hg1 _ ha
    have h2 := hg2 _ ha
    have h1' := hg1 _ ha'
    have h2' := hg2 _ ha'
    rw [← heq] at h1' h2'
    obtain ⟨u, hu, -, hN⟩ := hodd (mem_sigma.1 ha).2
    obtain ⟨u', hu', -, hN'⟩ := hodd (mem_sigma.1 ha').2
    simp only at hN hN' h1 h2 h1' h2'
    subst hN hN'
    obtain rfl : s = s' :=
      le_antisymm (not_lt.1 (hinj hu' hj h1' h1 h2)) (not_lt.1 (hinj hu hj h1 h1' h2'))
    rw [← clAt_eq h1, ← clAt_eq h1']
  have hAeven : ∀ s, #(P.activeCores t (2 * s + 2)) ≤ #(P.activeCores t (2 * s + 1)) :=
    card_activeCores_even Seg hSeg huniq t
  -- the number of linked pairs
  have hZcard : #Z ≤ 12 * (w * #D) := by
    have hsub : Z ⊆ (range (2 * lastRound C + 1)).biUnion fun τ =>
        Z.filter fun e => e ∈ P.K (τ + 1) ∧ e ∉ P.K τ := by
      intro e he
      have hex : ∃ τ, e ∈ P.K τ := by
        cases (mem_filter.1 he).2.1 with
        | group _ _ _ hq hqe => exact ⟨_, (hq.mem hqe).2⟩
        | attach _ _ _ _ _ hq hqe => exact ⟨_, (hq.mem hqe).2⟩
        | seg _ hq hqe => exact ⟨_, (hq.mem hqe).2⟩
      have h1 := Nat.find_spec hex
      have h0 : Nat.find hex ≠ 0 := fun h => by
        rw [h] at h1
        exact absurd h1 (notMem_empty e)
      have h2 : Nat.find hex ≤ 2 * lastRound C + 1 := by
        obtain ⟨τ, hτ⟩ := hex
        exact Nat.find_min' _ (tick_subset_last τ hτ)
      refine mem_biUnion.2 ⟨Nat.find hex - 1, mem_range.2 (by omega), mem_filter.2 ⟨he, ?_, ?_⟩⟩
      · rwa [Nat.sub_add_cancel (by omega)]
      · exact Nat.find_min hex (by omega)
    have hsum : ∀ n, ∑ τ ∈ range (2 * n + 1), #(P.activeCores t τ) ≤
        #(P.activeCores t 0) + 2 * ∑ s ∈ range n, #(P.activeCores t (2 * s + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
          sum_range_succ (fun s => #(P.activeCores t (2 * s + 1))) n]
        have := hAeven n
        rw [show 2 * n + 1 + 1 = 2 * n + 2 from rfl]
        omega
    have h3 := (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun τ _ => hZ.card_new_le τ))
    rw [← mul_sum] at h3
    have h4 := hsum (lastRound C)
    have h5 := hAodd (lastRound C)
    omega
  refine ⟨T, hconn, ⟨f₀, hf₀T, hcf₀⟩, fun f hf g hg c hcf hcg => hTcl f hf g (Or.inl hg) c hcf hcg,
    fun x y hs hx => ?_, ?_, fun s c hc htc => ?_⟩
  · obtain ⟨q, hq⟩ := Process.exists_isPath (P.seg_mem hs)
    exact hZ.touch_of_path hq (fun f hf => .seg hs hq hf) hx
  · have h1 : T ⊆ D ∪ Z.image Prod.fst := by
      intro f hf
      rcases hTQ f hf with h | ⟨a, b, h⟩
      · exact mem_union_left _ (mem_filter.2 ⟨hf, h⟩)
      · exact mem_union_right _ (mem_image.2 ⟨(f, a, b), mem_filter.2 ⟨mem_univ _, h, hf⟩, rfl⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
    calc #T ≤ #D + #Z := h2
      _ ≤ #D + 12 * (w * #D) := Nat.add_le_add_left hZcard _
      _ = (12 * w + 1) * #D := by ring
  · refine le_trans ?_ (hAodd (s + 1))
    calc s + 1 = ∑ _r ∈ range (s + 1), 1 := by simp
      _ ≤ _ := sum_le_sum fun r hr => card_pos.2 ⟨P.cl (2 * r + 1) c,
          Process.cl_mem_activeCores (show PreCore H σ _ c from
            hc.mono (by have := mem_range.1 hr; omega)) htc⟩

end ClusterGrowth
