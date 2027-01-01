/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Automaton
import FTQCLean.Binary.UnionFind.WitnessMulti
import FTQCLean.FT.Decoding.UnionFind.Tail

/-!
# A cellular automaton decoder with exponential suppression in the distance

Bounds for the automaton `UnionFind.Automaton.run` under local stochastic faults (errors and
erasures together), on any detector graph of bounded degree. Notation: `Δ` bounds the number of
edges adjacent to an edge, `p ≤ q^6` is the rate and `r = 2eΔq < 1`.

* `exists_witness_of_dep`: if after some round of growth a vertex has distance `ℓ ≥ 2` to the root
  of its cluster, there is a connected set of at least `ℓ` edges, at least one sixth of them
  faults.
* `prob_run_fail_le`: the output after the second epoch leaves a residual error outside the
  stabilizer space with probability at most `|E|/(eΔ) · r^d / (1 - r)`.
* `prob_late_le`: the output after the first epoch, that is after `(3R+5)(3R+1)` steps, is not yet
  the final one with probability at most `|E|/(eΔ) · r^(R+1) / (1 - r)`.
* `mean_settle_le`: the resulting bound for the mean time until the output is final.

## Comparison with the source

E. Lake, *Fast offline decoding with local message-passing automata*, arXiv:2506.03266, theorem on
"threshold scaling and expected decoding time": the message-passing decoder has logical error rate
`(p/p_c)^Ω(L^β)` and mean time `O((log L)^η)` for all `p`-bounded noise, with `β > log_13 2` and
`η < log_2 13` from the proof, and by his proposition on "Gerrymandering" `β ≤ log_6 5` for that
decoder. Here the exponent of the distance is `1` for all such noise, and the mean time is `O(log²
L)`, with labels of about `2 log₂ |V|` bits, as in the source. The automaton is of a different
kind: it changes the correction only after `O(log L)` steps of communication, which the source
does not count as local, and it uses a common clock. The strictly local union-find decoder of T.
Chan and S. C. Benjamin, arXiv:2305.18534, has worst-case time `O(d³)` and a mean time found by
simulation; no bound on its failure probability or mean time is proved there. Measurement errors
are covered only in the sense that the detector graph may be a space-time graph, decoded
afterwards.
-/

open Finset Peeling

namespace UnionFind.Automaton

open ClusterAutomaton

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {num : V → ℕ}
variable {z : E → F2} {ε : Finset E}

omit [Fintype V] [DecidableEq V] [DecidablePred O] in
theorem errors_subset_faults (T : Finset E) :
    T.filter (z · ≠ 0) \ ε ⊆ T ∩ faults z ε := fun e he => by
  obtain ⟨h1, -⟩ := mem_sdiff.1 he
  obtain ⟨h1, h2⟩ := mem_filter.1 h1
  exact mem_inter.2 ⟨h1, mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2⟩)⟩

/-- Let `p` be a vector in the growth forest with at most two boundary vertices in every final
cluster, and `T` a component of the linked edges, the error and further edges `A`. -/
theorem card_component_le {F T A : Finset E} {C p : E → F2} (hF : IsForest ends O F)
    (hFU : F ⊆ ufErasure ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B)
    (hB2 : ∀ u, #(B ∩ cluster ends (ufErasure ends O (relBd ends O z) ε) u) ≤ 2)
    (hTP : ∀ e ∈ T, (Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0) ∨
      e ∈ A)
    (hT : IsUnionOfComponents ends O (fun e =>
      (Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0) ∨ e ∈ A) T) :
    #T ≤ 5 * #(T ∩ faults z ε) + #A := by
  classical
  have h1 := card_linked_le_of_cluster hF hFU hs hC hCz hp hB hB2 hT
    (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr h))
  have h3 := card_le_card (errors_subset_faults (z := z) (ε := ε) T)
  have h4 : T ⊆ ((T ∩ faults z ε) ∪ (linkedIn ends O z ε F C p T \ ε)) ∪ A := by
    intro e he
    by_cases hef : e ∈ faults z ε
    · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨he, hef⟩))
    · simp only [faults, mem_union, mem_filter, mem_univ, true_and, not_or] at hef
      rcases hTP e he with (h | h) | h
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2
          ⟨mem_linkedIn.2 ⟨he, h⟩, hef.1⟩))
      · exact absurd h hef.2
      · exact mem_union_right _ h
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype V] in
theorem dist_le_succ {X : Finset E} {v : V} {h : E × Bool} (hX : h.1 ∈ X)
    (hv : (LabelledCycles.graph ends X).Reachable v (endOf ends (mirror h))) :
    (LabelledCycles.graph ends X).dist v (endOf ends h) ≤
      (LabelledCycles.graph ends X).dist v (endOf ends (mirror h)) + 1 := by
  by_cases heq : endOf ends (mirror h) = endOf ends h
  · rw [heq]; exact Nat.le_succ _
  · obtain ⟨p, hp⟩ := hv.exists_walk_length_eq_dist
    have hadj : (LabelledCycles.graph ends X).Adj (endOf ends (mirror h)) (endOf ends h) := by
      refine ⟨heq, h.1, hX, ?_⟩
      obtain ⟨e, b⟩ := h
      cases b
      · exact Sym2.eq_swap
      · rfl
    refine (SimpleGraph.dist_le (p.concat hadj)).trans ?_
    rw [SimpleGraph.Walk.length_concat, hp]

/-- **Deep clusters have a dense connected witness.** If after `t` rounds of growth the vertex `v`
has depth `ℓ ≥ 2`, there is a connected set of at least `ℓ` edges, at least one sixth of them
faults. -/
theorem exists_witness_of_dep {t : ℕ} {v : V}
    (hℓ : 2 ≤ dep ends O num (grownAt ends O (relBd ends O z) ε t) v) :
    ∃ T : Finset E, dep ends O num (grownAt ends O (relBd ends O z) ε t) v ≤ #T ∧
      (edgeGraph ends O).IsConnectedFinset T ∧ #T ≤ 6 * #(T ∩ faults z ε) := by
  classical
  obtain ⟨F, hF, hFU, hs, -, C, hC, hCz⟩ :=
    exists_growthForest_realising (ends := ends) (O := O) z ε
  set X := grownAt ends O (relBd ends O z) ε t with hX
  set G := LabelledCycles.graph ends X with hG
  obtain ⟨u, hu, hdep, hpot⟩ := exists_dep_eq (ends := ends) (O := O) (num := num) (X := X) v
  set ℓ := dep ends O num X v
  have hvO : ¬ O v := fun hO => by
    have h1 := pot_open (ends := ends) (num := num) (X := X) hO
    omega
  have huv : v ≠ u := by rintro rfl; simp [SimpleGraph.dist_self] at hdep; omega
  -- a path in the forest from `v` to `u`
  obtain ⟨c, hcX, hc⟩ := bd_of_reachable hu.symm
  obtain ⟨p, hpX, hpc⟩ := (hs t).2 c hcX
  have hpbd : ∀ w, relBd ends O p w = if O w then 0 else EndpointPairing.mark v u w := by
    intro w; rw [hpc, relBd_eq_ite, hc]
  have hpv : relBd ends O p v = 1 := by
    rw [hpbd, ite_eq_right hvO]; simp [EndpointPairing.mark, huv]
  obtain ⟨e₀, he₀, hpe₀⟩ : ∃ e₀, Crosses ends {v} e₀ ∧ p e₀ ≠ 0 := by
    have h1 := sum_relBd_eq (ends := ends) (O := O) (N := {v})
      (fun w hw => by rw [mem_singleton.1 hw]; exact hvO) p
    rw [sum_singleton, hpv] at h1
    obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero (h1.symm.trans_ne one_ne_zero)
    exact ⟨f, (mem_filter.1 hf).2, hne⟩
  have he₀v : Inc ends e₀ v := by
    unfold Crosses at he₀
    simp only [mem_singleton] at he₀
    unfold Inc
    tauto
  obtain ⟨T, hconn, he₀T, hTP, hT⟩ := exists_component (ends := ends) (O := O)
    (P := fun e => (Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0) ∨
      e ∈ ({e₀} : Finset E)) (e₀ := e₀) (Or.inr (mem_singleton_self _))
  have hcard := card_component_le (T := T) (A := {e₀}) hF hFU hs hC hCz
    (supp_mono inter_subset_left hpX) (B := {v, u}) (fun w hw => by
      rw [hpbd] at hw
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      exact hw (by simp [EndpointPairing.mark, h.1, h.2]))
    (fun u => (card_le_card inter_subset_left).trans card_le_two) hTP hT
  rw [card_singleton] at hcard
  -- the part of the path in `T` crosses every ball around `v` of radius less than `ℓ`
  have hcross : ∀ j < ℓ, ∃ f ∈ T,
      min (G.dist v (ends f).1) (G.dist v (ends f).2) = j := by
    intro j hj
    set N := (cluster ends X v).filter fun w => G.dist v w ≤ j with hN
    have hNO : ∀ w ∈ N, ¬ O w := fun w hw hO => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hw
      have h3 := pot_le (O := O) (num := num) (mem_cluster.1 h1).symm
      rw [show base O num w = 0 from ite_eq_left hO, SimpleGraph.dist_comm, ← hG] at h3
      omega
    have huN : u ∉ N := fun hw => by
      have := (mem_filter.1 hw).2
      rw [SimpleGraph.dist_comm] at this
      rw [← hG] at hdep
      omega
    have hvN : v ∈ N := mem_filter.2 ⟨self_mem_cluster X v, by simp⟩
    have hPp : ∀ e, p e ≠ 0 →
        (Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0) ∨
          e ∈ ({e₀} : Finset E) :=
      fun e he => Or.inl (Or.inl (.base he))
    have hsum : ∑ w ∈ N, relBd ends O (T.piecewise p 0) w = 1 := by
      rw [sum_eq_single_of_mem v hvN fun w hw hwv => ?_]
      · rcases relBd_component hT hPp hvO with ⟨-, h⟩ | ⟨h, -⟩
        · rw [h, hpv]
        · exact absurd he₀v (h e₀ he₀T (Or.inr (mem_singleton_self _)))
      · rcases relBd_component hT hPp (hNO w hw) with ⟨-, h⟩ | ⟨-, h⟩
        · have hwu : w ≠ u := fun h => huN (h ▸ hw)
          rw [h, hpbd, ite_eq_right (hNO w hw)]
          simp [EndpointPairing.mark, hwv, hwu]
        · exact h
    rw [sum_relBd_eq hNO] at hsum
    obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    have hfT : f ∈ T := by by_contra h; exact hne (by simp [h])
    have hfX : f ∈ X := by
      by_contra h
      refine hne ?_
      simp [hfT, hpX f fun h' => h (mem_inter.1 h').2]
    refine ⟨f, hfT, ?_⟩
    -- one end at distance `j`, the other at distance `j + 1`
    have key : ∀ b, endOf ends (mirror (f, b)) ∈ N → endOf ends (f, b) ∉ N →
        G.dist v (endOf ends (mirror (f, b))) = j ∧ G.dist v (endOf ends (f, b)) = j + 1 := by
      intro b h1 h2
      obtain ⟨h3, h4⟩ := mem_filter.1 h1
      have h5 := dist_le_succ (ends := ends) (h := (f, b)) hfX (mem_cluster.1 h3)
      rw [← hG] at h5
      have h6 : endOf ends (f, b) ∈ cluster ends X v :=
        mem_cluster.2 ((mem_cluster.1 h3).trans (endOf_reachable (h := (f, b)) hfX).symm)
      have h7 : j < G.dist v (endOf ends (f, b)) := by
        by_contra h
        exact h2 (mem_filter.2 ⟨h6, not_lt.1 h⟩)
      omega
    have hc := (mem_filter.1 hf).2
    unfold Crosses at hc
    by_cases h1 : (ends f).1 ∈ N
    · have h2 : (ends f).2 ∉ N := fun h => hc ⟨fun _ => h, fun _ => h1⟩
      obtain ⟨h3, h4⟩ := key true h1 h2
      change G.dist v (ends f).1 = j at h3
      change G.dist v (ends f).2 = j + 1 at h4
      omega
    · have h2 : (ends f).2 ∈ N := by by_contra h; exact hc ⟨fun h' => absurd h' h1,
        fun h' => absurd h' h⟩
      obtain ⟨h3, h4⟩ := key false h2 h1
      change G.dist v (ends f).2 = j at h3
      change G.dist v (ends f).1 = j + 1 at h4
      omega
  have hlen : ℓ ≤ #T := by
    rw [← card_range ℓ]
    refine (card_le_card fun j hj => ?_).trans
      (card_image_le (s := T) (f := fun f => min (G.dist v (ends f).1) (G.dist v (ends f).2)))
    obtain ⟨f, hf, h⟩ := hcross j (mem_range.1 hj)
    exact mem_image.2 ⟨f, hf, h⟩
  exact ⟨T, hlen, hconn, by omega⟩

/-! ### The growth stops -/

theorem grownAt_eq_of_rounds_le {T : ℕ} (h : rounds ends O z ε ≤ T) :
    grownAt ends O (relBd ends O z) ε T = ufErasure ends O (relBd ends O z) ε := by
  classical
  have hne : {t | grow ends O (relBd ends O z) (halves ends O (relBd ends O z) ε t) =
      halves ends O (relBd ends O z) ε t}.Nonempty := ⟨Fintype.card (E × Bool), by
    change grow ends O _ (halves ends O _ ε _) = halves ends O _ ε _
    rw [halves_eq_of_card_le le_rfl]; exact grow_finalHalves _ _⟩
  have hfix := Nat.sInf_mem hne
  change grow ends O _ (halves ends O _ ε (rounds ends O z ε)) = halves ends O _ ε _ at hfix
  have hconst : ∀ n, rounds ends O z ε ≤ n → halves ends O (relBd ends O z) ε n =
      halves ends O (relBd ends O z) ε (rounds ends O z ε) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n _ ih => rw [halves_succ, ih, hfix]; rfl
  rw [← grownAt_card]
  unfold grownAt
  rw [hconst T h, ← hconst (max T (Fintype.card (E × Bool))) (h.trans (le_max_left _ _)),
    halves_eq_of_card_le (le_max_right _ _), halves_eq_of_card_le le_rfl]

/-- If the output is not final after the first epoch, there is a dense connected set of more than
`R` edges. -/
theorem exists_witness_of_late (hnum : Function.Injective num) {R n : ℕ} (hR : 1 ≤ R)
    (hn : len R (3 * R) ≤ n)
    (h : (run ends O num (relBd ends O z) ε R (3 * R) n).out ≠
      ufCorr ends O num (relBd ends O z) ε) :
    ∃ T : Finset E, R + 1 ≤ #T ∧ (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 6 * #(T ∩ faults z ε) := by
  by_cases hdep : ∀ t ≤ 3 * R, ∀ v, dep ends O num (grownAt ends O (relBd ends O z) ε t) v ≤ R
  · by_cases hr : rounds ends O z ε ≤ 3 * R
    · exact absurd (run_out_early hnum hdep (grownAt_eq_of_rounds_le hr) hn) h
    · obtain ⟨T, h1, h2, h3⟩ := exists_witness_of_lt_rounds (not_le.1 hr)
      exact ⟨T, by omega, h2, by omega⟩
  · push Not at hdep
    obtain ⟨t, -, v, hv⟩ := hdep
    obtain ⟨T, h1, h2, h3⟩ := exists_witness_of_dep (ends := ends) (O := O) (num := num) (v := v)
      (t := t) (z := z) (ε := ε) (by omega)
    exact ⟨T, by omega, h2, h3⟩

/-! ### Correctness of the output -/

/-- The output of the automaton is an output of the union-find decoder: the peeling decoder on
the breadth-first forest of the grown erasure returns it. -/
theorem exists_run_ufCorr (hnum : Function.Injective num) (z : E → F2) (ε : Finset E) :
    ∃ F₀ σ' C₀, IsForest ends O F₀ ∧ Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀ ∧
      Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀) ∧
      C₀ = ufCorr ends O num (relBd ends O z) ε := by
  set σ := relBd ends O z with hσ
  set X := ufErasure ends O σ ε
  have hF := isForest_tree (ends := ends) (O := O) (num := num) (X := X)
  obtain ⟨σ', C₀, hrun⟩ := exists_run hF σ 0
  refine ⟨_, σ', C₀, hF, spans_tree hnum, hrun, hrun.eq_of_isForest hF corr_fix_mem ?_⟩
  refine relBd_corr_eq hnum (fun v hv => relBd_apply_of_open _ _ _ hv) fun v hv => ?_
  exact not_isOdd_finalHalves hσ.symm ε (.inl v) (isOdd_inl_iff.2 hv)

/-- **The output is a valid correction** after the second epoch, for every error and erasure. -/
theorem relBd_run_out (hnum : Function.Injective num) (R T : ℕ) {n : ℕ}
    (hn : len R T + len (Fintype.card V) (Fintype.card (E × Bool)) ≤ n) (z : E → F2)
    (ε : Finset E) :
    relBd ends O (run ends O num (relBd ends O z) ε R T n).out = relBd ends O z := by
  obtain ⟨F₀, σ', C₀, hF, hs, hrun, hC⟩ := exists_run_ufCorr (ends := ends) (O := O) hnum z ε
  rw [run_out_final hnum R T hn, ← hC]
  exact ((uf_consistent hF hs).2 σ' C₀ hrun).2.2

/-! ### Probabilities -/

section Probability

variable [DecidableRel (edgeGraph ends O).Adj]

open Classical in
/-- **The automaton decoder suppresses errors exponentially in the distance.** Let every relative
cycle of weight less than `d ≥ 2` be a stabilizer. Under local stochastic faults of rate `p ≤ q^6`,
with `r = 2eΔq < 1`, the probability that for some error and erasure inside the fault set the output
at some time after the second epoch leaves a nontrivial residual is at most
`|E|/(eΔ) · r^d / (1 - r)`. -/
theorem prob_run_fail_le (hnum : Function.Injective num) {S : Submodule F2 (E → F2)} {d Δ : ℕ}
    (hd2 : 2 ≤ d) (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 6) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1)
    (R T : ℕ) :
    ∑ Φ with ∃ z ε n, faults z ε ⊆ Φ ∧
        len R T + len (Fintype.card V) (Fintype.card (E × Bool)) ≤ n ∧
        z + (run ends O num (relBd ends O z) ε R T n).out ∉ S, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    (prob_uf_fail_le hd2 hd hΔ hΔ1 h hp0 hq0 hq1 hpq hr)
  obtain ⟨z, ε, n, hsub, hn, hfail⟩ := (mem_filter.1 hΦ).2
  obtain ⟨F₀, σ', C₀, hF, hs, hrun, hC⟩ := exists_run_ufCorr (ends := ends) (O := O) hnum z ε
  rw [run_out_final hnum R T hn, ← hC] at hfail
  exact mem_filter.2 ⟨mem_univ _, z, ε, hsub, F₀, σ', C₀, hF, hs, hrun, hfail⟩

open Classical in
/-- **The output is final after `(3R+5)(3R+1)` steps**, except with probability
`|E|/(eΔ) · r^(R+1) / (1 - r)`. -/
theorem prob_late_le (hnum : Function.Injective num) {Δ : ℕ}
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 6) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1)
    {R : ℕ} (hR : 1 ≤ R) :
    ∑ Φ with ∃ z ε n, faults z ε ⊆ Φ ∧ len R (3 * R) ≤ n ∧
        (run ends O num (relBd ends O z) ε R (3 * R) n).out ≠
          ufCorr ends O num (relBd ends O z) ε, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (R + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((edgeGraph ends O).prob_exists_fracFaulty_connected_le (M := 6) (by norm_num) hΔ hΔ1
      (Nat.succ_le_succ (Nat.zero_le _)) h hp0 hq0 hq1 hpq hr)
  obtain ⟨z, ε, n, hsub, hn, hne⟩ := (mem_filter.1 hΦ).2
  obtain ⟨T, h1, h2, h3⟩ := exists_witness_of_late hnum hR hn hne
  exact mem_filter.2 ⟨mem_univ _, T, h1, h2,
    h3.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hsub)))⟩

variable (ends O num) in
/-- The time after which the output does not change any more and is the final correction. -/
noncomputable def settle (R T : ℕ) (z : E → F2) (ε : Finset E) : ℕ :=
  sInf {m | ∀ n, m ≤ n → (run ends O num (relBd ends O z) ε R T n).out =
    ufCorr ends O num (relBd ends O z) ε}

omit [DecidableRel (edgeGraph ends O).Adj] in
/-- After the time `settle` the output is the union-find correction. -/
theorem run_out_settle (hnum : Function.Injective num) (R T : ℕ) (z : E → F2) (ε : Finset E)
    {n : ℕ} (hn : settle ends O num R T z ε ≤ n) :
    (run ends O num (relBd ends O z) ε R T n).out = ufCorr ends O num (relBd ends O z) ε :=
  Nat.sInf_mem (s := {m | ∀ n, m ≤ n → (run ends O num (relBd ends O z) ε R T n).out =
    ufCorr ends O num (relBd ends O z) ε}) ⟨_, fun _ hn => run_out_final hnum R T hn⟩ n hn

omit [DecidableRel (edgeGraph ends O).Adj] in
/-- After the time `settle` the output is a valid correction. -/
theorem relBd_run_settle (hnum : Function.Injective num) (R T : ℕ) (z : E → F2) (ε : Finset E)
    {n : ℕ} (hn : settle ends O num R T z ε ≤ n) :
    relBd ends O (run ends O num (relBd ends O z) ε R T n).out = relBd ends O z := by
  rw [run_out_settle hnum R T z ε hn, ← run_out_final hnum R T le_rfl]
  exact relBd_run_out hnum R T le_rfl z ε

open Classical in
/-- **Mean decoding time.** For any choice of an error and an erasure inside the fault set, the mean
of the time after which the output is final is at most `(3R+5)(3R+1)` plus the total number of steps
of the program times the probability of `prob_late_le`. -/
theorem mean_settle_le (hnum : Function.Injective num) {Δ : ℕ}
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 6) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1)
    {R : ℕ} (hR : 1 ≤ R) {ζ : Finset E → E → F2} {η : Finset E → Finset E}
    (hsub : ∀ Φ, faults (ζ Φ) (η Φ) ⊆ Φ) :
    ∑ Φ, w Φ * settle ends O num R (3 * R) (ζ Φ) (η Φ) ≤
      len R (3 * R) + (len R (3 * R) + len (Fintype.card V) (Fintype.card (E × Bool)) : ℕ) *
        ((Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
          (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (R + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q)) := by
  set A := len R (3 * R)
  set B := len R (3 * R) + len (Fintype.card V) (Fintype.card (E × Bool)) with hB
  set bad : Finset E → Prop := fun Φ => ∃ z ε n, faults z ε ⊆ Φ ∧ A ≤ n ∧
        (run ends O num (relBd ends O z) ε R (3 * R) n).out ≠ ufCorr ends O num (relBd ends O z) ε
  have hlate := prob_late_le (O := O) hnum hΔ hΔ1 h hp0 hq0 hq1 hpq hr hR
  have hpt : ∀ Φ, w Φ * settle ends O num R (3 * R) (ζ Φ) (η Φ) ≤
      w Φ * A + B * if bad Φ then w Φ else 0 := by
    intro Φ
    have hw := h.nonneg Φ
    by_cases hbad : bad Φ
    · rw [ite_eq_left hbad]
      have h1 : settle ends O num R (3 * R) (ζ Φ) (η Φ) ≤ B :=
        Nat.sInf_le fun n hn => run_out_final hnum R _ hn
      have h2 : (settle ends O num R (3 * R) (ζ Φ) (η Φ) : ℝ) ≤ B := by exact_mod_cast h1
      nlinarith [mul_nonneg hw (Nat.cast_nonneg (α := ℝ) A), mul_le_mul_of_nonneg_left h2 hw]
    · rw [ite_eq_right hbad, mul_zero, add_zero]
      have h1 : settle ends O num R (3 * R) (ζ Φ) (η Φ) ≤ A := Nat.sInf_le fun n hn => by
        by_contra hne
        exact hbad ⟨_, _, n, hsub Φ, hn, hne⟩
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) hw
  calc ∑ Φ, w Φ * settle ends O num R (3 * R) (ζ Φ) (η Φ)
      ≤ ∑ Φ, (w Φ * A + B * if bad Φ then w Φ else 0) := sum_le_sum fun Φ _ => hpt Φ
    _ = A + B * ∑ Φ with bad Φ, w Φ := by
        rw [sum_add_distrib, ← sum_mul, h.sum_eq_one, one_mul, ← mul_sum, sum_filter]
    _ ≤ _ := by gcongr

end Probability

end UnionFind.Automaton
