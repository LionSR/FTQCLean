/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.PricedMatching
import FTQCLean.FT.Decoding.UnionFind.Tail
import FTQCLean.FT.Noise.TailBounds.EventProb
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Window decoding with a logarithmic buffer is exact

A window decoder sees a set `W` of edges of the detector graph. It matches the defects at the
*interior* vertices of `W`, all of whose edges lie in `W`, treats every other vertex as open, and
minimizes the length of its correction (`IsWindowOpt`). For `W = univ` this is minimum-weight
matching on the whole graph. The decoder then keeps its correction only on a core `U ⊆ W`.

We show that this commitment is *exactly* that of a global minimum-weight correction, unless a
connected set of edges that reaches from the core to the frontier of the window carries at least a
third of its length on faults. Below a constant rate the probability of such a set decays
exponentially in the buffer, so a buffer `O(log n)` suffices for all windows at once.

## Main results

* `IsWindowOpt.exists_eq_on_core`: the deterministic statement, for a window `W` inside a larger
  window `W'`: some optimum of `W'` agrees with the given optimum of `W` on the core, and with the
  given optimum of `W'` outside `W`.
* `exists_global_of_windows`: many windows at once, if no core meets another window.
* `eq_on_core_of_unique`: if the global optimum is unique, all windows, overlapping or not, agree
  with it on their cores.
* `prob_dense_le`: the probability that some connected set of at least `B` edges has a third of its
  length on faults is at most `|E| / (e Δ) · r ^ B / (1 - r)`.
* `prob_window_inexact_le`: so except with this probability *every* window with buffer `B` is
  exact, simultaneously; `prob_window_inexact_le_of_log_le` solves for `B = O(log (|E| / δ))`.
* `sep_of_height`: a window with `B - 1` further rounds on each side of the core has buffer `B`.

## Comparison with the sources

Dennis–Kitaev–Landahl–Preskill, quant-ph/0110143, propose the overlapping recovery method; Skoric et
al., arXiv:2209.08552, and Tan et al., arXiv:2209.09219, run windows in parallel with buffers of
about `d` rounds and support them by simulation; arXiv:2608.27740 compares local with global
matching numerically as a function of the buffer. arXiv:2609.12262, Theorem 1, proves that a
parallel sparse blossom on a hierarchy of clusters returns the matching of the serial one. The
statement here is about the minimization problem, not about one algorithm: any minimum-weight
decoder may be used in each window. The rate has to be smaller than for the threshold of matching,
because connected sets with a third of faults are counted in place of paths with a half; the
constants are not optimized.
-/

open Finset Peeling UnionFind

namespace MatchingGrowth

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O]

/-! ### Windows -/

/-- All edges at `v` lie in `W`. -/
def Interior (W : Finset E) (v : V) : Prop := ∀ e, Inc ends e v → e ∈ W

/-- The chain `c` is a correction of the window `W`: it uses edges of `W` and has the syndrome `σ`
at every interior vertex that is not open. -/
def IsWindowChain (W : Finset E) (σ : V → F2) (c : E → F2) : Prop :=
  (∀ e, c e ≠ 0 → e ∈ W) ∧ ∀ v, ¬ O v → Interior ends W v → relBd ends O c v = σ v

/-- The chain `c` is a shortest correction of the window `W`. -/
def IsWindowOpt (ℓ : E → ℝ) (W : Finset E) (σ : V → F2) (c : E → F2) : Prop :=
  IsWindowChain ends O W σ c ∧ ∀ c', IsWindowChain ends O W σ c' → F2.cost ℓ c ≤ F2.cost ℓ c'

open Classical in
/-- The edges of `W` whose ends are open or interior. -/
noncomputable def deep (W : Finset E) : Finset E :=
  W.filter fun e => ∀ v, Inc ends e v → ¬ O v → Interior ends W v

variable {ends O}

omit [DecidableEq V] [Fintype E] [DecidableEq E] [DecidablePred O] in
theorem mem_deep {W : Finset E} {e : E} :
    e ∈ deep ends O W ↔ e ∈ W ∧ ∀ v, Inc ends e v → ¬ O v → Interior ends W v := by
  classical
  unfold deep
  rw [mem_filter]

omit [DecidableEq E] in
/-- For the whole graph, a window optimum is a correction of least length. -/
theorem isWindowOpt_univ {ℓ : E → ℝ} {σ : V → F2} (hσ : ∀ v, O v → σ v = 0) {c : E → F2} :
    IsWindowOpt ends O ℓ univ σ c ↔
      relBd ends O c = σ ∧ ∀ c', relBd ends O c' = σ → F2.cost ℓ c ≤ F2.cost ℓ c' := by
  have h : ∀ c, IsWindowChain ends O univ σ c ↔ relBd ends O c = σ := fun c => by
    constructor
    · intro hc
      funext v
      by_cases hv : O v
      · rw [relBd_apply_of_open _ _ _ hv, hσ v hv]
      · exact hc.2 v hv fun e _ => mem_univ e
    · rintro rfl
      exact ⟨fun e _ => mem_univ e, fun _ _ _ => rfl⟩
  unfold IsWindowOpt
  simp only [h]

section Exact

variable {ℓ : E → ℝ} {W W' : Finset E} {z c cW : E → F2}

/-- The error in the window plus the correction. -/
private def resid (W : Finset E) (z c : E → F2) : E → F2 := W.piecewise z 0 + c

private theorem relBd_resid (hc : IsWindowChain ends O W (relBd ends O z) c) {v : V}
    (hv : ¬ O v) (hi : Interior ends W v) : relBd ends O (resid W z c) v = 0 := by
  rw [resid, map_add, Pi.add_apply, hc.2 v hv hi,
    relBd_congr (z' := z) (fun e he => by simp [hi e he]), F2.add_self]

omit [DecidableEq V] [DecidablePred O] [Fintype E] in
private theorem mem_of_resid_ne (hc : ∀ e, c e ≠ 0 → e ∈ W) {e : E} (he : resid W z c e ≠ 0) :
    e ∈ W := by
  by_contra h
  have : c e = 0 := by by_contra h'; exact h (hc e h')
  exact he (by simp [resid, h, this])

/-- Closed parts of the residual error have at least half of their length on faults. -/
private theorem cost_le_of_closed (hc : IsWindowOpt ends O ℓ W (relBd ends O z) c) {T : Finset E}
    (hT : ∀ v, ¬ O v → Interior ends W v → relBd ends O (T.piecewise (resid W z c) 0) v = 0) :
    ∑ e ∈ T with resid W z c e ≠ 0 ∧ z e = 0, ℓ e ≤
      ∑ e ∈ T with resid W z c e ≠ 0 ∧ z e ≠ 0, ℓ e := by
  set A := T.filter fun e => resid W z c e ≠ 0
  have hAW : ∀ e ∈ A, e ∈ W := fun e he => mem_of_resid_ne hc.1.1 (mem_filter.1 he).2
  have hA : ∀ e ∈ A, z e + c e ≠ 0 := fun e he => by
    have := (mem_filter.1 he).2
    simpa [resid, hAW e he] using this
  have hind : F2.indicator A = T.piecewise (resid W z c) 0 := by
    funext e
    by_cases he : e ∈ T
    · rcases F2.eq_zero_or_eq_one (resid W z c e) with h | h <;>
        simp [F2.indicator_apply, A, he, h]
    · simp [F2.indicator_apply, A, he]
  have h1 := cost_add_indicator (ℓ := ℓ) hA
  have h2 := hc.2 (c + F2.indicator A) ⟨fun e he => ?_, fun v hv hi => ?_⟩
  · rw [filter_filter, filter_filter] at h1
    linarith
  · by_contra h
    have h3 : c e = 0 := by by_contra h'; exact h (hc.1.1 e h')
    have h4 : e ∉ A := fun h' => h (hAW e h')
    exact he (by simp [F2.indicator_apply, h3, h4])
  · rw [map_add, Pi.add_apply, hind, hT v hv hi, add_zero, hc.1.2 v hv hi]

omit [DecidableEq V] [DecidablePred O] in
private theorem cost_piecewise (X : Finset E) (a b : E → F2) :
    F2.cost ℓ (X.piecewise a b) = ∑ e ∈ X, (if a e = 0 then 0 else ℓ e) +
      ∑ e ∈ Xᶜ, if b e = 0 then 0 else ℓ e := by
  unfold F2.cost
  rw [← sum_add_sum_compl X]
  exact congrArg₂ _ (sum_congr rfl fun e he => by simp [he])
    (sum_congr rfl fun e he => by simp [mem_compl.1 he])

/-- **Window decoding is exact on the core.** Let `cW` be a shortest correction of the window `W`
and `c` one of the larger window `W'` (for example of the whole graph), both for the syndrome of
`z`. Suppose that every connected set of edges that meets the core `U` and is not contained in the
deep part of `W` has at least `B` edges, and that every connected set of at least `B` edges has less
than a third of its length on the fault set `Φ ⊇ z`. Then some shortest correction of `W'` equals
`cW` on the core and `c` outside the deep part of `W`. -/
theorem IsWindowOpt.exists_eq_on_core (hℓ : ∀ e, 0 ≤ ℓ e) {Φ : Finset E}
    (hz : ∀ e, z e ≠ 0 → e ∈ Φ) (hWW' : W ⊆ W')
    (hc : IsWindowOpt ends O ℓ W' (relBd ends O z) c)
    (hcW : IsWindowOpt ends O ℓ W (relBd ends O z) cW) {U : Finset E} (hU : U ⊆ W) {B : ℕ}
    (hsep : ∀ T, (edgeGraph ends O).IsConnectedFinset T → (∃ e ∈ T, e ∈ U) →
      ¬ T ⊆ deep ends O W → B ≤ #T)
    (hgood : ∀ T, (edgeGraph ends O).IsConnectedFinset T → B ≤ #T →
      3 * ∑ e ∈ T with e ∈ Φ, ℓ e < ∑ e ∈ T, ℓ e) :
    ∃ c', IsWindowOpt ends O ℓ W' (relBd ends O z) c' ∧ (∀ e ∈ U, c' e = cW e) ∧
      ∀ e ∉ deep ends O W, c' e = c e := by
  classical
  set y' := resid W' z c with hy'
  set y := resid W z cW with hy
  let P : E → Prop := fun e => y' e ≠ 0 ∨ y e ≠ 0
  have hintW : ∀ {v}, Interior ends W v → Interior ends W' v := fun h e he => hWW' (h e he)
  -- the components that meet the core are deep
  have hcomp : ∀ T, (edgeGraph ends O).IsConnectedFinset T → (∃ e ∈ T, e ∈ U) → (∀ e ∈ T, P e) →
      IsUnionOfComponents ends O P T → T ⊆ deep ends O W := by
    intro T hconn hTU hTP hT
    by_contra hdeep
    have hbig := hgood T hconn (hsep T hconn hTU hdeep)
    have hcl : ∀ {W₁ : Finset E} {c₁ : E → F2},
        IsWindowOpt ends O ℓ W₁ (relBd ends O z) c₁ → (∀ e, resid W₁ z c₁ e ≠ 0 → P e) →
        ∑ e ∈ T with resid W₁ z c₁ e ≠ 0 ∧ z e = 0, ℓ e ≤ ∑ e ∈ T with e ∈ Φ, ℓ e := by
      intro W₁ c₁ h₁ hP₁
      refine (cost_le_of_closed h₁ fun v hv hi => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun e _ he => hz e he.2)
          fun e _ _ => hℓ e)
      rcases relBd_component hT hP₁ hv with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h, relBd_resid h₁.1 hv hi]
      · exact h
    have h1 := hcl hc fun e he => Or.inl he
    have h2 := hcl hcW fun e he => Or.inr he
    have h3 : ∑ e ∈ T, ℓ e ≤ ∑ e ∈ T with e ∈ Φ, ℓ e +
        (∑ e ∈ T with y' e ≠ 0 ∧ z e = 0, ℓ e + ∑ e ∈ T with y e ≠ 0 ∧ z e = 0, ℓ e) := by
      simp_rw [sum_filter]
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      have h0 := hℓ e
      by_cases hΦ : e ∈ Φ
      · simp only [hΦ, ite_true]
        split_ifs <;> linarith
      · have hz0 : z e = 0 := by by_contra h; exact hΦ (hz e h)
        rcases hTP e he with h | h
        · simp only [hΦ, hz0, h, ite_false, ne_eq, not_false_eq_true, and_self, ite_true]
          split_ifs <;> linarith
        · simp only [hΦ, hz0, h, ite_false, ne_eq, not_false_eq_true, and_self, ite_true]
          split_ifs <;> linarith
    linarith
  -- the union `X` of these components
  have hex : ∀ e₀, P e₀ → ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧ e₀ ∈ T ∧
      (∀ e ∈ T, P e) ∧ IsUnionOfComponents ends O P T := fun e₀ h => exists_component h
  choose! C hCconn hCmem hCP hCunion using hex
  set X : Finset E := (U.filter P).biUnion C with hX
  have hXdeep : X ⊆ deep ends O W := by
    intro e he
    obtain ⟨u, hu, heu⟩ := mem_biUnion.1 he
    obtain ⟨huU, huP⟩ := mem_filter.1 hu
    exact hcomp _ (hCconn u huP) ⟨u, hCmem u huP, huU⟩ (hCP u huP) (hCunion u huP) heu
  have hXu : IsUnionOfComponents ends O P X := by
    intro e f v hPe hPf hv he hf heX
    obtain ⟨u, hu, heu⟩ := mem_biUnion.1 heX
    exact mem_biUnion.2 ⟨u, hu, hCunion u (mem_filter.1 hu).2 e f v hPe hPf hv he hf heu⟩
  have hXW : ∀ e ∈ X, e ∈ W := fun e he => (mem_deep.1 (hXdeep he)).1
  -- both residual errors are closed on `X`
  have hbdX : ∀ v, ¬ O v → Interior ends W' v → relBd ends O (X.piecewise (c + cW) 0) v = 0 := by
    intro v hv hi
    have hsplit : (X.piecewise (c + cW) 0 : E → F2) = X.piecewise y' 0 + X.piecewise y 0 := by
      funext e
      by_cases he : e ∈ X
      · have h1 := hXW e he
        have h2 : z e + z e = 0 := F2.add_self _
        simp only [he, piecewise_eq_of_mem, Pi.add_apply, hy, hy', resid, h1, hWW' h1]
        linear_combination -h2
      · simp [he]
    rw [hsplit, map_add, Pi.add_apply]
    have h1 : relBd ends O (X.piecewise y' 0) v = 0 := by
      rcases relBd_component hXu (c := y') (fun e he => Or.inl he) hv with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h, relBd_resid hc.1 hv hi]
      · exact h
    have h2 : relBd ends O (X.piecewise y 0) v = 0 := by
      rcases relBd_component hXu (c := y) (fun e he => Or.inr he) hv with ⟨⟨e, he, -, hinc⟩, h⟩ |
        ⟨-, h⟩
      · rw [h, relBd_resid hcW.1 hv ((mem_deep.1 (hXdeep he)).2 v hinc hv)]
      · exact h
    rw [h1, h2, add_zero]
  have hswap : ∀ a b : E → F2, (X.piecewise a b : E → F2) = b + X.piecewise (b + a) 0 := by
    intro a b
    funext e
    by_cases he : e ∈ X
    · have : b e + b e = 0 := F2.add_self _
      simp only [he, piecewise_eq_of_mem, Pi.add_apply]
      linear_combination -this
    · simp [he]
  have hle : F2.cost ℓ (X.piecewise cW c) ≤ F2.cost ℓ c := by
    have h1 : F2.cost ℓ cW ≤ F2.cost ℓ (X.piecewise c cW) := by
      refine hcW.2 _ ⟨fun e he => ?_, fun v hv hi => ?_⟩
      · by_cases heX : e ∈ X
        · exact hXW e heX
        · exact hcW.1.1 e (by simpa [heX] using he)
      · rw [hswap, map_add, Pi.add_apply, add_comm cW c, hbdX v hv (hintW hi), add_zero,
          hcW.1.2 v hv hi]
    have h2 : F2.cost ℓ cW = F2.cost ℓ (X.piecewise cW cW) := by rw [piecewise_same]
    have h3 : F2.cost ℓ c = F2.cost ℓ (X.piecewise c c) := by rw [piecewise_same]
    rw [h2, cost_piecewise, cost_piecewise] at h1
    rw [h3, cost_piecewise, cost_piecewise]
    linarith
  refine ⟨X.piecewise cW c, ⟨⟨fun e he => ?_, fun v hv hi => ?_⟩,
    fun c' hc' => hle.trans (hc.2 c' hc')⟩, fun e he => ?_, fun e he => ?_⟩
  · by_cases heX : e ∈ X
    · exact hWW' (hXW e heX)
    · exact hc.1.1 e (by simpa [heX] using he)
  · rw [hswap, map_add, Pi.add_apply, hbdX v hv hi, add_zero, hc.1.2 v hv hi]
  · by_cases hP : P e
    · have : e ∈ X := mem_biUnion.2 ⟨e, mem_filter.2 ⟨he, hP⟩, hCmem e hP⟩
      simp [this]
    · by_cases heX : e ∈ X
      · simp [heX]
      · simp only [P, not_or, not_not] at hP
        obtain ⟨h1, h2⟩ := hP
        have heW := hU he
        simp only [hy', hy, resid, Pi.add_apply, heW, hWW' heW, piecewise_eq_of_mem] at h1 h2
        simp only [heX, not_false_eq_true, piecewise_eq_of_notMem]
        exact add_left_cancel (h1.trans h2.symm)
  · have : e ∉ X := fun h => he (hXdeep h)
    simp [this]

/-- **Parallel windows.** If the core of each window does not meet the deep part of any other
window, then under the hypotheses of `IsWindowOpt.exists_eq_on_core` one shortest correction of
the whole graph agrees with every window on its core. -/
theorem exists_global_of_windows (hℓ : ∀ e, 0 ≤ ℓ e) {Φ : Finset E}
    (hz : ∀ e, z e ≠ 0 → e ∈ Φ) {ι : Type*} (I : Finset ι) {W U : ι → Finset E}
    {cW : ι → E → F2} (hcW : ∀ i ∈ I, IsWindowOpt ends O ℓ (W i) (relBd ends O z) (cW i))
    (hU : ∀ i ∈ I, U i ⊆ W i) (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (U i) (deep ends O (W j)))
    {B : ℕ}
    (hsep : ∀ i ∈ I, ∀ T, (edgeGraph ends O).IsConnectedFinset T → (∃ e ∈ T, e ∈ U i) →
      ¬ T ⊆ deep ends O (W i) → B ≤ #T)
    (hgood : ∀ T, (edgeGraph ends O).IsConnectedFinset T → B ≤ #T →
      3 * ∑ e ∈ T with e ∈ Φ, ℓ e < ∑ e ∈ T, ℓ e) :
    ∃ c, IsWindowOpt ends O ℓ univ (relBd ends O z) c ∧ ∀ i ∈ I, ∀ e ∈ U i, c e = cW i e := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨c, hc, hmin⟩ := exists_min_image
      (univ.filter fun c : E → F2 => IsWindowChain ends O univ (relBd ends O z) c) (F2.cost ℓ)
      ⟨z, mem_filter.2 ⟨mem_univ _, fun e _ => mem_univ e, fun _ _ _ => rfl⟩⟩
    exact ⟨c, ⟨(mem_filter.1 hc).2, fun c' hc' => hmin c' (mem_filter.2 ⟨mem_univ _, hc'⟩)⟩,
      by simp⟩
  | insert i I hi ih =>
    obtain ⟨c, hc, hcI⟩ := ih (fun j hj => hcW j (mem_insert_of_mem hj))
      (fun j hj => hU j (mem_insert_of_mem hj))
      (fun j hj k hk => hdisj j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj => hsep j (mem_insert_of_mem hj))
    have hiI := mem_insert_self i I
    obtain ⟨c', hc', h1, h2⟩ := hc.exists_eq_on_core hℓ hz (subset_univ _) (hcW i hiI) (hU i hiI)
      (hsep i hiI) hgood
    refine ⟨c', hc', fun j hj e he => ?_⟩
    rcases mem_insert.1 hj with rfl | hj'
    · exact h1 e he
    · have hji : j ≠ i := fun h => hi (h ▸ hj')
      rw [h2 e (disjoint_left.1 (hdisj j hj i hiI hji) he), hcI j hj' e he]

/-- If the shortest correction `c` of the whole graph is unique, every window agrees with it on the
core. The windows may overlap. -/
theorem eq_on_core_of_unique (hℓ : ∀ e, 0 ≤ ℓ e) {Φ : Finset E} (hz : ∀ e, z e ≠ 0 → e ∈ Φ)
    (hc : IsWindowOpt ends O ℓ univ (relBd ends O z) c)
    (huniq : ∀ c', IsWindowOpt ends O ℓ univ (relBd ends O z) c' → c' = c)
    (hcW : IsWindowOpt ends O ℓ W (relBd ends O z) cW) {U : Finset E} (hU : U ⊆ W) {B : ℕ}
    (hsep : ∀ T, (edgeGraph ends O).IsConnectedFinset T → (∃ e ∈ T, e ∈ U) →
      ¬ T ⊆ deep ends O W → B ≤ #T)
    (hgood : ∀ T, (edgeGraph ends O).IsConnectedFinset T → B ≤ #T →
      3 * ∑ e ∈ T with e ∈ Φ, ℓ e < ∑ e ∈ T, ℓ e) :
    ∀ e ∈ U, cW e = c e := by
  obtain ⟨c', hc', h, -⟩ := hc.exists_eq_on_core hℓ hz (subset_univ _) hcW hU hsep hgood
  intro e he
  rw [← h e he, huniq c' hc']

omit [DecidableEq V] [Fintype E] [DecidableEq E] [DecidablePred O] in
/-- **The buffer in terms of a height.** Let `h` change by at most `1` between adjacent edges, for
example the round of a detector graph in space-time. A connected set of edges that contains an edge
of height at most `a` and one of height at least `b` has more than `b - a` edges. -/
theorem lt_card_of_height {h : E → ℤ} (hh : ∀ e f, (edgeGraph ends O).Adj e f → h f ≤ h e + 1)
    {T : Finset E} (hT : (edgeGraph ends O).IsConnectedFinset T) {e f : E} (he : e ∈ T)
    (hf : f ∈ T) {a b : ℤ} (ha : h e ≤ a) (hb : b ≤ h f) : b - a < #T := by
  classical
  obtain ⟨p, hp⟩ := (hT.preconnected ⟨e, he⟩ ⟨f, hf⟩).exists_isPath
  have hlen : ∀ {u v : (T : Set E)} (p : ((edgeGraph ends O).induce (T : Set E)).Walk u v),
      h v ≤ h u + p.length := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u v w hadj p ih =>
      have : h v ≤ h u + 1 := hh _ _ hadj
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      linarith
  have h1 := hlen p
  have h2 := hp.length_lt
  have h3 : Fintype.card (T : Set E) = #T := by simp
  simp only at h1
  omega

omit [DecidableEq V] [Fintype E] [DecidableEq E] [DecidablePred O] in
/-- **Windows in time.** Let the core `U` have heights in `[a, b]`, and let every edge that is not
in the deep part of `W` have height at most `a - (B - 1)` or at least `b + (B - 1)`. Then every
connected set from the core to the frontier has at least `B` edges. -/
theorem sep_of_height {h : E → ℤ} (hh : ∀ e f, (edgeGraph ends O).Adj e f → h f ≤ h e + 1)
    {W U : Finset E} {a b : ℤ} {B : ℕ} (hU : ∀ e ∈ U, a ≤ h e ∧ h e ≤ b)
    (hW : ∀ e, e ∉ deep ends O W → h e ≤ a - (B - 1) ∨ b + (B - 1) ≤ h e) :
    ∀ T, (edgeGraph ends O).IsConnectedFinset T → (∃ e ∈ T, e ∈ U) →
      ¬ T ⊆ deep ends O W → B ≤ #T := by
  rintro T hT ⟨e, he, heU⟩ hdeep
  obtain ⟨f, hf, hfW⟩ := not_subset.1 hdeep
  obtain ⟨h1, h2⟩ := hU e heU
  rcases hW f hfW with h3 | h3
  · have := lt_card_of_height hh hT hf he h3 h1
    omega
  · have := lt_card_of_height hh hT he hf h2 h3
    omega

end Exact

/-! ### Probabilities -/

section Probability

variable {w : Finset E → ℝ} {p ℓ : E → ℝ} {θ x : ℝ}

omit [DecidableEq V] [DecidablePred O] in
/-- A fixed set `T` has a third of its length on faults with probability at most `x ^ |T|`. -/
theorem prob_third_le (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e) (hθ : 0 ≤ θ)
    (hp : ∀ e, p e ≤ Real.exp (-(θ * ℓ e))) (hx : ∀ e, 2 * Real.exp (-(θ * ℓ e / 3)) ≤ x)
    (T : Finset E) :
    eventProb w (fun Φ => ∑ e ∈ T, ℓ e ≤ 3 * ∑ e ∈ T with e ∈ Φ, ℓ e) ≤ x ^ #T := by
  classical
  have h1 : ∀ A ∈ T.powerset.filter fun A => ∑ e ∈ T, ℓ e ≤ 3 * ∑ e ∈ A, ℓ e,
      eventProb w (fun Φ => A ⊆ Φ) ≤ ∏ e ∈ T, Real.exp (-(θ * ℓ e / 3)) := by
    intro A hA
    rw [← sum_filter_eq_eventProb]
    refine (hw.sum_superset_le A).trans
      ((prod_le_prod₀ (fun e _ => hp0 e) fun e _ => hp e).trans ?_)
    rw [← Real.exp_sum, ← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, sum_neg_distrib,
      neg_le_neg_iff, ← sum_div, ← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (mem_filter.1 hA).2 hθ
    linarith
  refine (eventProb_le_sum hw.nonneg _ (fun A Φ => A ⊆ Φ) (fun Φ h => ?_) h1).trans ?_
  · exact ⟨T.filter (· ∈ Φ), mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), h⟩,
      fun e he => (mem_filter.1 he).2⟩
  · rw [sum_const, nsmul_eq_mul]
    have hP : 0 ≤ ∏ e ∈ T, Real.exp (-(θ * ℓ e / 3)) := prod_nonneg fun _ _ => (Real.exp_pos _).le
    calc _ ≤ (2 : ℝ) ^ #T * ∏ e ∈ T, Real.exp (-(θ * ℓ e / 3)) := by
          refine mul_le_mul_of_nonneg_right ?_ hP
          exact_mod_cast (card_filter_le _ _).trans (card_powerset T).le
      _ = ∏ e ∈ T, 2 * Real.exp (-(θ * ℓ e / 3)) := by rw [prod_mul_distrib, prod_const]
      _ ≤ ∏ _e ∈ T, x := prod_le_prod₀ (fun e _ => by positivity) fun e _ => hx e
      _ = x ^ #T := prod_const _

variable [DecidableRel (edgeGraph ends O).Adj]

omit [DecidableEq V] [DecidablePred O] in
/-- **Large connected sets have few faults.** Let every edge be adjacent to at most `Δ` others
through vertices that are not open, let the rate of `e` be at most `exp (-θ ℓ e)` and let
`2 exp (-θ ℓ e / 3) ≤ x` with `r = e Δ x < 1`. The probability that some connected set of at least
`B` edges has a third of its length on faults is at most `|E| / (e Δ) · r ^ B / (1 - r)`. -/
theorem prob_dense_le {Δ B : ℕ} (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hB : 1 ≤ B) (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e) (hθ : 0 ≤ θ)
    (hp : ∀ e, p e ≤ Real.exp (-(θ * ℓ e))) (hx : ∀ e, 2 * Real.exp (-(θ * ℓ e / 3)) ≤ x)
    (hx0 : 0 ≤ x) (hr : Real.exp 1 * Δ * x < 1) :
    eventProb w (fun Φ => ∃ T, (edgeGraph ends O).IsConnectedFinset T ∧ B ≤ #T ∧
        ∑ e ∈ T, ℓ e ≤ 3 * ∑ e ∈ T with e ∈ Φ, ℓ e) ≤
      Fintype.card E / (Real.exp 1 * Δ) * (Real.exp 1 * Δ * x) ^ B / (1 - Real.exp 1 * Δ * x) := by
  classical
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  set a : ℝ := Real.exp 1 * Δ with ha
  have ha0 : 0 < a := by positivity
  have hn : ∀ n ∈ Ico B (Fintype.card E + 1),
      eventProb w (fun Φ => ∃ T ∈ univ.filter fun S : Finset E =>
          #S = n ∧ (edgeGraph ends O).IsConnectedFinset S,
        ∑ e ∈ T, ℓ e ≤ 3 * ∑ e ∈ T with e ∈ Φ, ℓ e) ≤
        Fintype.card E / a * (a * x) ^ n := by
    intro n hn
    have hn1 : 1 ≤ n := hB.trans (mem_Ico.1 hn).1
    refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) fun T hT =>
      (prob_third_le hw hp0 hθ hp hx T).trans_eq (by rw [(mem_filter.1 hT).2.1])).trans ?_
    rw [sum_const, nsmul_eq_mul]
    calc _ ≤ (Fintype.card E * a ^ (n - 1)) * x ^ n :=
          mul_le_mul_of_nonneg_right ((edgeGraph ends O).card_connectedFinset_le hΔ n)
            (by positivity)
      _ = Fintype.card E / a * (a * x) ^ n := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          clear_value a
          rw [mul_pow, pow_succ a]
          field_simp
  refine (eventProb_le_sum hw.nonneg _ _ (fun Φ hΦ => ?_) hn).trans ?_
  · obtain ⟨T, hT, hTB, h⟩ := hΦ
    exact ⟨#T, mem_Ico.2 ⟨hTB, Nat.lt_succ_of_le (card_le_univ T)⟩, T,
      mem_filter.2 ⟨mem_univ _, rfl, hT⟩, h⟩
  · rw [← mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) hr) (by positivity)

variable (ends O) in
/-- Some window with buffer `B` is not exact on its core for some error inside `Φ`: there are a
window `W` with a core `U` such that every connected set from the core to the frontier has at least
`B` edges, a shortest correction `cW` of the window, and no shortest correction of the whole graph
agrees with `cW` on the core. -/
def WindowInexact (ℓ : E → ℝ) (B : ℕ) (Φ : Finset E) : Prop :=
  ∃ (z : E → F2) (W U : Finset E) (cW : E → F2), (∀ e, z e ≠ 0 → e ∈ Φ) ∧ U ⊆ W ∧
    (∀ T, (edgeGraph ends O).IsConnectedFinset T → (∃ e ∈ T, e ∈ U) →
      ¬ T ⊆ deep ends O W → B ≤ #T) ∧
    IsWindowOpt ends O ℓ W (relBd ends O z) cW ∧
    ¬ ∃ c, IsWindowOpt ends O ℓ univ (relBd ends O z) c ∧ ∀ e ∈ U, c e = cW e

/-- **Window decoding with a buffer `O(log n)` is exact with high probability**, for all windows
and all rules for ties at once. -/
theorem prob_window_inexact_le {Δ B : ℕ} (hℓ : ∀ e, 0 ≤ ℓ e)
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hB : 1 ≤ B) (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e) (hθ : 0 ≤ θ)
    (hp : ∀ e, p e ≤ Real.exp (-(θ * ℓ e))) (hx : ∀ e, 2 * Real.exp (-(θ * ℓ e / 3)) ≤ x)
    (hx0 : 0 ≤ x) (hr : Real.exp 1 * Δ * x < 1) :
    eventProb w (WindowInexact ends O ℓ B) ≤
      Fintype.card E / (Real.exp 1 * Δ) * (Real.exp 1 * Δ * x) ^ B / (1 - Real.exp 1 * Δ * x) := by
  refine (eventProb_mono hw.nonneg fun Φ h => ?_).trans
    (prob_dense_le hΔ hΔ1 hB hw hp0 hθ hp hx hx0 hr)
  obtain ⟨z, W, U, cW, hz, hU, hsep, hcW, hno⟩ := h
  by_contra hgood
  push Not at hgood
  obtain ⟨c, hc, h⟩ := exists_global_of_windows hℓ hz {()} (W := fun _ => W) (U := fun _ => U)
    (cW := fun _ => cW) (fun _ _ => hcW) (fun _ _ => hU) (fun i _ j _ h => absurd rfl h)
    (fun _ _ => hsep) hgood
  exact hno ⟨c, hc, h () (mem_singleton_self _)⟩

/-- **The buffer in terms of the failure probability.** With `r = e Δ x < 1`, a buffer
`B ≥ log (|E| / (e Δ (1 - r) δ)) / log (1 / r)` makes all windows exact except with probability
`δ`. -/
theorem prob_window_inexact_le_of_log_le {Δ B : ℕ} (hℓ : ∀ e, 0 ≤ ℓ e)
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hB : 1 ≤ B) (hw : IsLocalStochastic w p) (hp0 : ∀ e, 0 ≤ p e) (hθ : 0 ≤ θ)
    (hp : ∀ e, p e ≤ Real.exp (-(θ * ℓ e))) (hx : ∀ e, 2 * Real.exp (-(θ * ℓ e / 3)) ≤ x)
    (hx0 : 0 < x) (hr : Real.exp 1 * Δ * x < 1) {δ : ℝ} (hδ : 0 < δ)
    (hlog : Real.log (Fintype.card E / (Real.exp 1 * Δ * (1 - Real.exp 1 * Δ * x) * δ)) ≤
      B * Real.log (1 / (Real.exp 1 * Δ * x))) :
    eventProb w (WindowInexact ends O ℓ B) ≤ δ := by
  refine (prob_window_inexact_le hℓ hΔ hΔ1 hB hw hp0 hθ hp hx hx0.le hr).trans ?_
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
  set r : ℝ := Real.exp 1 * Δ * x with hrdef
  have hr0 : 0 < r := by positivity
  have h1r : 0 < 1 - r := by linarith
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h0 | hE
  · simp [h0, hδ.le]
  have hEpos : (0 : ℝ) < Fintype.card E := by exact_mod_cast hE
  have hq : 0 < (Fintype.card E : ℝ) / (Real.exp 1 * Δ * (1 - r) * δ) := by positivity
  rw [← Real.log_pow, Real.log_le_log_iff hq (by positivity), one_div, inv_pow,
    div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hlog
  rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
  linarith

end Probability

end MatchingGrowth
