/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ClusterDecoder.Witness
import FTQCLean.FT.Counting.Peierls.FractionPeierls
import FTQCLean.FT.Noise.TailBounds.EventProb
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# A threshold for cluster decoders of LDPC codes with polynomial distance

The decoder grows clusters around the violated checks until every cluster is solvable
(`FTQCLean/FT/Decoding/ClusterDecoder/Growth.lean`) and then returns, in each cluster, *any*
solution inside the cluster (`IsOutput`). This covers union-find decoding of LDPC codes and the
variants that solve the clusters by Gaussian elimination, by weight minimization, or by statistics,
if the clusters are grown in this way.

## Main results

Let every fault have at most `w` checks and share a check with at most `Δ` others. Let the noise be
local stochastic with rate `p ≤ q ^ (12 w + 1)` where `r = 2 e Δ q < 1`; so `p` may be a constant
that depends only on `w` and `Δ`.

* `prob_active_le`: some cluster is still unsolvable in round `s` with probability at most
  `|F| / (e Δ) · r ^ (s / w + 1) / (1 - r)`. So the growth takes `O(log |F|)` rounds.
* `solvable_last`: the growth ends with solvable clusters.
* `exists_wide_witness`: if two faults of one connected part of the residual error have distance
  at least `k + 1`, there is a connected set of at least `k` faults, a fraction `1 / (12 w + 1)` of
  which belongs to the error.
* `prob_wide_le`: so the residual error has a connected part of diameter more than `k` with
  probability at most `|F| / (e Δ) · r ^ k / (1 - r)`.
* `prob_fail_le`: for a code of distance `d`, the decoder fails with probability at most
  `|F| / (e Δ) · r ^ k / (1 - r)` for every `k ≥ 1` with `(Δ + 1) ^ k < d`.

The last exponent is `log d / log (Δ + 1)`, so the bound is `|F|` times a power of `1 / d` that
grows as the rate decreases. It tends to zero below a constant rate for code families with
`d ≥ |F| ^ α`, where the constant depends on `α > 0`; for smaller distances it says nothing. An
exponent linear in `d` is false for general matrices, also for minimum-weight solutions: see
`FTQCLean/FT/Decoding/ClusterDecoder/Limit.lean`. In codes whose logical operators have diameter
linear in `d`, such as surface codes, `prob_wide_le` gives an exponent linear in `d`.

## Comparison with the sources

Delfosse–Londe–Beverland, arXiv:2103.08049, prove that union-find decoding corrects all errors of
weight at most `A n ^ α` for some code families, and leave the existence of a threshold open. Their
Algorithm 1 grows all clusters in every round; here, as in the decoder of Delfosse–Nickerson, only
the unsolvable clusters grow. Hillmann et al., arXiv:2406.18655, and Wolanski–Barber,
arXiv:2406.14527, grow clusters fault by fault in the order of soft information; those orders of
growth are not covered. Yoshida–Lake–Yamasaki, arXiv:2602.20238, prove a threshold for union-find on
detector graphs of the surface code. The constants here are not optimized.
-/

open Finset Matrix

namespace ClusterGrowth

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]
variable {H : Matrix C F F2} {σ : C → F2}

/-! ### The end of the growth -/

/-- Every cluster is solvable after the last round, if the syndrome is that of an error. -/
theorem solvable_last {z : F → F2} (hz : H *ᵥ z = σ) (c : C) :
    Solvable H σ (clAt H σ (lastRound C) c) := by
  classical
  by_contra hact
  obtain ⟨u, hu, hcore⟩ := exists_core hact
  obtain ⟨f, -, d, hd, -, hdN, hsub⟩ := exists_crossing hz (t := fun _ => True)
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) hcore fun _ _ _ => trivial
  have hact' : ¬ Solvable H σ (clAt H σ (lastRound C) d) := by
    rw [clAt_eq hdN]; exact hcore.2 _ (Nat.lt_succ_self _)
  have hreg : d ∈ region H σ (lastRound C) := by
    by_contra h
    exact hact' (solvable_of_notMem h)
  have h1 := checks_subset_of_not_solvable hd hreg hact'
  rw [clAt, region_eq_last H σ (Nat.le_succ _)] at h1
  exact hsub (h1.trans_eq (clAt_eq hdN))

/-- The output of a cluster decoder: faults inside the final clusters with the measured syndrome. -/
def IsOutput (H : Matrix C F F2) (σ : C → F2) (x : F → F2) : Prop :=
  (∀ f, x f ≠ 0 → ∃ c, FlipDecoder.nbr H f ⊆ clAt H σ (lastRound C) c) ∧ H *ᵥ x = σ

/-- The decoder has an output for the syndrome of every error. -/
theorem exists_isOutput {z : F → F2} (hz : H *ᵥ z = σ) : ∃ x, IsOutput H σ x := by
  classical
  choose y hy hHy using solvable_last (H := H) hz
  let 𝒩 : Finset (Finset C) := univ.image (clAt H σ (lastRound C))
  have h : ∀ N ∈ 𝒩, ∃ x : F → F2, (∀ f, x f ≠ 0 → FlipDecoder.nbr H f ⊆ N) ∧
      ∀ c, (H *ᵥ x) c = if c ∈ N then σ c else 0 := by
    intro N hN
    obtain ⟨u, -, rfl⟩ := mem_image.1 hN
    refine ⟨restrict H (clAt H σ (lastRound C) u) (y u), fun f hf => ?_, fun c => ?_⟩
    · by_contra h
      exact hf (by simp [restrict, h])
    · split_ifs with hc
      · rw [mulVec_restrict_of_mem fun f hf _ => hy u f hf, hHy u c hc]
      · exact mulVec_restrict_of_notMem hc
  choose! x hx hHx using h
  refine ⟨∑ N ∈ 𝒩, x N, fun f hf => ?_, funext fun c => ?_⟩
  · rw [Finset.sum_apply] at hf
    obtain ⟨N, hN, hne⟩ := exists_ne_zero_of_sum_ne_zero hf
    obtain ⟨u, -, rfl⟩ := mem_image.1 hN
    exact ⟨u, hx _ hN f hne⟩
  · rw [mulVec_sum, Finset.sum_apply, sum_congr rfl fun N hN => hHx N hN c,
      sum_eq_single_of_mem _ (mem_image_of_mem _ (mem_univ c)) fun N hN hne => ?_]
    · rw [ite_eq_left (UnionFind.self_mem_cluster _ _)]
    · obtain ⟨u, -, rfl⟩ := mem_image.1 hN
      exact ite_eq_right fun hc => hne (clAt_eq hc).symm

/-! ### The number of rounds -/

/-- **Long growth has a dense connected witness.** -/
theorem exists_witness_of_active [DecidableEq F] {z : F → F2} {w : ℕ} (hw : ∀ f,
    #(FlipDecoder.nbr H f) ≤ w)
    (hz : H *ᵥ z = σ) {s : ℕ} {c : C} (hact : ¬ Solvable H σ (clAt H σ s c)) {Φ : Finset F}
    (hΦ : ∀ f, z f ≠ 0 → f ∈ Φ) :
    ∃ T : Finset F, s / w + 1 ≤ #T ∧ (faultGraph H).IsConnectedFinset T ∧
      #T ≤ (12 * w + 1) * #(T ∩ Φ) := by
  classical
  obtain ⟨u, -, hcore⟩ := exists_core hact
  obtain ⟨f, hf, huf⟩ : ∃ f, z f ≠ 0 ∧ u ∈ FlipDecoder.nbr H f := by
    by_contra hno
    push Not at hno
    refine hcore.1 ?_
    rw [← hz, mulVec_congr (y := 0), mulVec_zero, Pi.zero_apply]
    intro f hf
    by_contra h
    exact hno f h hf
  obtain ⟨T, hconn, ht, -, -, hcard, hrounds⟩ := exists_dense hw hz (fun _ _ => False)
    (fun h => h.elim) (fun h => h.elim) (Or.inl ⟨f, hf, huf⟩)
  have h1 : #(T.filter (z · ≠ 0)) ≤ #(T ∩ Φ) := card_le_card fun f hf =>
    mem_inter.2 ⟨(mem_filter.1 hf).1, hΦ f (mem_filter.1 hf).2⟩
  have h2 := hrounds s u hcore ht
  have h3 : #(T.filter (z · ≠ 0)) ≤ #T := card_filter_le _ _
  refine ⟨T, ?_, hconn, hcard.trans (Nat.mul_le_mul_left _ h1)⟩
  refine le_trans (Nat.succ_le_of_lt ?_) h3
  exact Nat.div_lt_of_lt_mul h2

/-! ### The residual error -/

/-- The checks `c` and `c'` are joined by a fault of `z` or lie in one final cluster. -/
def stepGraph (H : Matrix C F F2) (σ : C → F2) (z : F → F2) : SimpleGraph C where
  Adj c c' := c ≠ c' ∧ ((∃ f, z f ≠ 0 ∧ c ∈ FlipDecoder.nbr H f ∧ c' ∈ FlipDecoder.nbr H f) ∨
    c' ∈ clAt H σ (lastRound C) c)
  symm := ⟨fun c c' ⟨h, h'⟩ => ⟨h.symm, h'.imp (fun ⟨f, hf, h1, h2⟩ => ⟨f, hf, h2, h1⟩)
    fun h' => by rw [clAt_eq h']; exact UnionFind.self_mem_cluster _ _⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **A dense connected set between two checks.** Two checks joined by faults of `z` and final
clusters are equal or touched by one connected set of faults with a fraction `1 / (12 w + 1)` of
faults of `z`. -/
theorem exists_dense_of_reachable {z : F → F2} {w : ℕ} (hw : ∀ f, #(FlipDecoder.nbr H f) ≤ w)
    (hz : H *ᵥ z = σ) {a b : C} (hab : (stepGraph H σ z).Reachable a b) (hne : a ≠ b) :
    ∃ T : Finset F, (faultGraph H).IsConnectedFinset T ∧ (∃ f ∈ T, a ∈ FlipDecoder.nbr H f) ∧
      (∃ f ∈ T, b ∈ FlipDecoder.nbr H f) ∧ #T ≤ (12 * w + 1) * #(T.filter (z · ≠ 0)) := by
  classical
  obtain ⟨p, hp⟩ := hab.exists_walk_length_eq_dist
  -- the segments: steps of a shortest walk inside a final cluster
  let Seg : C → C → Prop := fun x y => ∃ i < p.length, x = p.getVert i ∧ y = p.getVert (i + 1) ∧
    y ∈ clAt H σ (lastRound C) x
  have hshort : ∀ {i j}, i < j → j < p.length →
      p.getVert (j + 1) ∉ clAt H σ (lastRound C) (p.getVert i) := by
    intro i j hij hj hmem
    have key : ∃ q : (stepGraph H σ z).Walk a b, q.length < p.length := by
      by_cases heq : p.getVert i = p.getVert (j + 1)
      · refine ⟨(p.take i).append ((p.drop (j + 1)).copy heq.symm rfl), ?_⟩
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
          SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
        omega
      · have hadj : (stepGraph H σ z).Adj (p.getVert i) (p.getVert (j + 1)) := ⟨heq, Or.inr hmem⟩
        refine ⟨(p.take i).append (.cons hadj (p.drop (j + 1))), ?_⟩
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
        omega
    obtain ⟨q, hq⟩ := key
    have := SimpleGraph.dist_le q
    omega
  have huniq : ∀ {x y x' y'}, Seg x y → Seg x' y' → x' ∈ clAt H σ (lastRound C) x →
      x = x' ∧ y = y' := by
    rintro x y x' y' ⟨i, hi, rfl, rfl, hxy⟩ ⟨j, hj, rfl, rfl, hxy'⟩ hx
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd (clAt_eq hx ▸ hxy') (hshort h hj)
    · exact ⟨rfl, rfl⟩
    · refine absurd ?_ (hshort h hi)
      rw [clAt_eq hx]
      exact hxy
  have hlen : 0 < p.length := by
    by_contra h
    exact hne (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.eq_zero_of_not_pos h))
  have hstep : ∀ i < p.length, (stepGraph H σ z).Adj (p.getVert i) (p.getVert (i + 1)) :=
    fun i hi => p.adj_getVert_succ hi
  have hstart : (∃ f, z f ≠ 0 ∧ a ∈ FlipDecoder.nbr H f) ∨ ∃ y, Seg a y ∧ a ≠ y := by
    have h := hstep 0 hlen
    rw [SimpleGraph.Walk.getVert_zero] at h
    rcases h.2 with ⟨f, hf, h1, -⟩ | h1
    · exact Or.inl ⟨f, hf, h1⟩
    · exact Or.inr ⟨_, ⟨0, hlen, p.getVert_zero.symm, rfl, h1⟩, h.1⟩
  obtain ⟨T, hconn, hta, hTz, hTseg, hcard, -⟩ :=
    exists_dense hw hz Seg (fun ⟨_, _, _, _, h⟩ => h) huniq hstart
  have hall : ∀ i ≤ p.length, ∃ f ∈ T, p.getVert i ∈ FlipDecoder.nbr H f := by
    intro i
    induction i with
    | zero => intro _; rw [SimpleGraph.Walk.getVert_zero]; exact hta
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      rcases (hstep i (by omega)).2 with ⟨f, hf, h2, h3⟩ | h2
      · obtain ⟨g, hg, hgc⟩ := h1
        exact ⟨f, hTz g hg f hf _ hgc h2, h3⟩
      · exact hTseg _ _ ⟨i, by omega, rfl, rfl, h2⟩ h1
  have hb := hall p.length le_rfl
  rw [SimpleGraph.Walk.getVert_length] at hb
  exact ⟨T, hconn, hta, hb, hcard⟩

omit [Fintype C] [DecidableEq C] [Fintype F] in
/-- The distance of two faults in a connected set is less than its size. -/
theorem dist_lt_card [Fintype C] {T : Finset F} (hT : (faultGraph H).IsConnectedFinset T) {f g : F}
    (hf : f ∈ T) (hg : g ∈ T) : ∃ p : (faultGraph H).Walk f g, p.length < #T := by
  classical
  obtain ⟨p, hp⟩ := (hT.preconnected ⟨f, hf⟩ ⟨g, hg⟩).exists_isPath
  have h : (p.map (SimpleGraph.Embedding.induce (T : Set F)).toHom).length = p.length :=
    SimpleGraph.Walk.length_map _ _
  refine ⟨p.map (SimpleGraph.Embedding.induce (T : Set F)).toHom, h.trans_lt ?_⟩
  simpa using hp.length_lt

/-- **A wide residual error has a dense connected witness.** Let `x` be an output of the decoder for
the error `z ⊆ Φ`, and let `a` and `b` be faults of one connected set of faults of the residual
error `z + x`, at distance more than `k ≥ 1`. Then there is a connected set of at least `k` faults
of which a fraction `1 / (12 w + 1)` lies in `Φ`. -/
theorem exists_wide_witness [DecidableEq F] {z x : F → F2} {w : ℕ} (hw : ∀ f,
    #(FlipDecoder.nbr H f) ≤ w)
    (hz : H *ᵥ z = σ) (hx : IsOutput H σ x) {Φ : Finset F} (hΦ : ∀ f, z f ≠ 0 → f ∈ Φ)
    {Y : Finset F} (hY : (faultGraph H).IsConnectedFinset Y) (hYr : ∀ f ∈ Y, z f + x f ≠ 0)
    {a b : F} (ha : a ∈ Y) (hb : b ∈ Y) {k : ℕ} (hk : 1 ≤ k) (hab : k < (faultGraph H).dist a b) :
    ∃ T : Finset F, k ≤ #T ∧ (faultGraph H).IsConnectedFinset T ∧
      #T ≤ (12 * w + 1) * #(T ∩ Φ) := by
  classical
  -- checks of one fault of the residual error are joined
  have h1 : ∀ f ∈ Y, ∀ c ∈ FlipDecoder.nbr H f, ∀ c' ∈ FlipDecoder.nbr H f,
      (stepGraph H σ z).Reachable c c' := by
    intro f hf c hc c' hc'
    by_cases hcc : c = c'
    · exact hcc ▸ .refl _
    refine SimpleGraph.Adj.reachable ⟨hcc, ?_⟩
    by_cases hzf : z f = 0
    · obtain ⟨u, hu⟩ := hx.1 f (by simpa [hzf] using hYr f hf)
      exact Or.inr (by rw [clAt_eq (hu hc)]; exact hu hc')
    · exact Or.inl ⟨f, hzf, hc, hc'⟩
  have hwalk : ∀ {u v : (Y : Set F)} (_ : ((faultGraph H).induce (Y : Set F)).Walk u v),
      ∀ c ∈ FlipDecoder.nbr H u.val, ∀ c' ∈ FlipDecoder.nbr H v.val,
          (stepGraph H σ z).Reachable c c' := by
    intro u v p
    induction p with
    | nil => exact h1 _ (Subtype.property _)
    | @cons u v _ hadj p ih =>
      intro c hc c' hc'
      obtain ⟨-, d, hd, hd'⟩ := (show (faultGraph H).Adj u v from hadj)
      exact (h1 _ u.property c hc d hd).trans (ih d hd' c' hc')
  obtain ⟨p⟩ := hY.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  -- both faults have checks
  have hchecks : ∀ {u v : (Y : Set F)} (_ : ((faultGraph H).induce (Y : Set F)).Walk u v), u ≠ v →
      (FlipDecoder.nbr H u.val).Nonempty := by
    intro u v p hne
    cases p with
    | nil => exact absurd rfl hne
    | cons hadj _ =>
      obtain ⟨-, d, hd, -⟩ := (show (faultGraph H).Adj _ _ from hadj)
      exact ⟨d, hd⟩
  have hne : (⟨a, ha⟩ : (Y : Set F)) ≠ ⟨b, hb⟩ := by
    intro h
    have : a = b := congrArg Subtype.val h
    rw [this, SimpleGraph.dist_self] at hab
    omega
  obtain ⟨ca, hca⟩ := hchecks p hne
  obtain ⟨cb, hcb⟩ := hchecks p.reverse hne.symm
  -- a step between faults with a common check
  have hstep : ∀ {f g : F} {c : C}, c ∈ FlipDecoder.nbr H f → c ∈ FlipDecoder.nbr H g →
      ∃ q : (faultGraph H).Walk f g, q.length ≤ 1 := by
    intro f g c hf hg
    by_cases h : f = g
    · subst h; exact ⟨.nil, by simp⟩
    · exact ⟨.cons ⟨h, c, hf, hg⟩ .nil, le_refl 1⟩
  by_cases hcc : ca = cb
  · subst hcc
    obtain ⟨q, hq⟩ := hstep hca hcb
    have := SimpleGraph.dist_le (G := faultGraph H) (u := a) (v := b) q
    omega
  obtain ⟨T, hconn, ⟨f, hf, hcf⟩, ⟨g, hg, hcg⟩, hcard⟩ :=
    exists_dense_of_reachable hw hz (hwalk p ca hca cb hcb) hcc
  refine ⟨T, ?_, hconn, hcard.trans (Nat.mul_le_mul_left _ (card_le_card fun f hf =>
    mem_inter.2 ⟨(mem_filter.1 hf).1, hΦ f (mem_filter.1 hf).2⟩))⟩
  obtain ⟨q₁, h₁⟩ := hstep hca hcf
  obtain ⟨q₂, h₂⟩ := dist_lt_card hconn hf hg
  obtain ⟨q₃, h₃⟩ := hstep hcg hcb
  have h4 := SimpleGraph.dist_le (G := faultGraph H) (u := a) (v := b) ((q₁.append q₂).append q₃)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append] at h4
  omega

/-! ### Probabilities -/

section Probability

variable [DecidableEq F]

omit [DecidableEq C] in
/-- The probability that some connected set of at least `d` faults has a fraction `1 / M` of
faults, as an `eventProb`. -/
private theorem prob_dense_le {Δ d M : ℕ} (hM : 1 ≤ M) [DecidableRel (faultGraph H).Adj]
    (hΔ : ∀ f, #((faultGraph H).neighborFinset f) ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d)
    {W : Finset F → ℝ} {p q : ℝ} (h : IsLocalStochastic W (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ M) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    eventProb W (fun Φ => ∃ T : Finset F, d ≤ #T ∧ (faultGraph H).IsConnectedFinset T ∧
        #T ≤ M * #(T ∩ Φ)) ≤
      (Fintype.card F : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  classical
  rw [← sum_filter_eq_eventProb]
  exact (faultGraph H).prob_exists_fracFaulty_connected_le hM hΔ hΔ1 hd h hp0 hq0 hq1 hpq hr

variable [DecidableRel (faultGraph H).Adj] {w Δ : ℕ} {W : Finset F → ℝ} {p q : ℝ}

/-- **The growth of clusters stops after `O(log |F|)` rounds, for every parity-check matrix of
bounded degree.** The event says that for some error inside the fault set some cluster is not
solvable in round `s`. -/
theorem prob_active_le (hw : ∀ f, #(FlipDecoder.nbr H f) ≤ w)
    (hΔ : ∀ f, #((faultGraph H).neighborFinset f) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (h : IsLocalStochastic W (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q ^ (12 * w + 1)) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) (s : ℕ) :
    eventProb W (fun Φ => ∃ z : F → F2, (∀ f, z f ≠ 0 → f ∈ Φ) ∧
        ∃ c, ¬ Solvable H (H *ᵥ z) (clAt H (H *ᵥ z) s c)) ≤
      (Fintype.card F : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (s / w + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) :=
  (eventProb_mono h.nonneg fun _ ⟨_, hz, _, hact⟩ => exists_witness_of_active hw rfl hact hz).trans
    (prob_dense_le (Nat.le_add_left _ _) hΔ hΔ1 (Nat.le_add_left _ _) h hp0 hq0 hq1 hpq hr)

/-- The residual error of some output has a connected part with two faults at distance more than
`k`. -/
def Wide (H : Matrix C F F2) (k : ℕ) (Φ : Finset F) : Prop :=
  ∃ z x : F → F2, (∀ f, z f ≠ 0 → f ∈ Φ) ∧ IsOutput H (H *ᵥ z) x ∧
    ∃ Y : Finset F, (faultGraph H).IsConnectedFinset Y ∧ (∀ f ∈ Y, z f + x f ≠ 0) ∧
      ∃ a ∈ Y, ∃ b ∈ Y, k < (faultGraph H).dist a b

/-- **The connected parts of the residual error are narrow**, for every choice of solutions inside
the clusters. -/
theorem prob_wide_le (hw : ∀ f, #(FlipDecoder.nbr H f) ≤ w)
    (hΔ : ∀ f, #((faultGraph H).neighborFinset f) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (h : IsLocalStochastic W (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q ^ (12 * w + 1)) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) {k : ℕ} (hk : 1 ≤ k) :
    eventProb W (Wide H k) ≤
      (Fintype.card F : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ k /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) :=
  (eventProb_mono h.nonneg fun _ ⟨_, _, hz, hx, _, hY, hYr, _, ha, _, hb, hab⟩ =>
    exists_wide_witness hw rfl hx hz hY hYr ha hb hk hab).trans
      (prob_dense_le (Nat.le_add_left _ _) hΔ hΔ1 hk h hp0 hq0 hq1 hpq hr)

omit [DecidableEq C] [DecidableEq F] in
/-- A connected set in which all distances from `a` are at most `k` has at most `(Δ + 1) ^ k`
elements. -/
theorem card_le_of_dist_le (hΔ : ∀ f, #((faultGraph H).neighborFinset f) ≤ Δ) (a : F)
    (k : ℕ) (Y : Finset F) (hY : ∀ b ∈ Y, ∃ p : (faultGraph H).Walk a b, p.length ≤ k) :
    #Y ≤ (Δ + 1) ^ k := by
  induction k generalizing Y with
  | zero =>
    rw [pow_zero, card_le_one]
    intro b hb c hc
    obtain ⟨p, hp⟩ := hY b hb
    obtain ⟨q, hq⟩ := hY c hc
    rw [← SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp),
      ← SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hq)]
  | succ k ih =>
    classical
    set B : Finset F := univ.filter fun b => ∃ p : (faultGraph H).Walk a b, p.length ≤ k with hB
    have h1 : Y ⊆ B.biUnion fun b => insert b ((faultGraph H).neighborFinset b) := by
      intro b hb
      obtain ⟨p, hp⟩ := hY b hb
      by_cases hl : p.length ≤ k
      · exact mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_univ _, p, hl⟩, mem_insert_self _ _⟩
      · refine mem_biUnion.2 ⟨p.getVert k, mem_filter.2 ⟨mem_univ _, p.take k, ?_⟩,
          mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 ?_)⟩
        · rw [SimpleGraph.Walk.take_length]; omega
        · have h2 := p.adj_getVert_succ (i := k) (by omega)
          rwa [show k + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at h2
    calc #Y ≤ ∑ b ∈ B, #(insert b ((faultGraph H).neighborFinset b)) :=
          (card_le_card h1).trans card_biUnion_le
      _ ≤ ∑ _b ∈ B, (Δ + 1) := sum_le_sum fun b _ =>
          (card_insert_le _ _).trans (Nat.add_le_add_right (hΔ b) 1)
      _ = #B * (Δ + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ (Δ + 1) ^ k * (Δ + 1) :=
          Nat.mul_le_mul_right _ (ih B fun b hb => (mem_filter.1 hb).2)
      _ = (Δ + 1) ^ (k + 1) := (pow_succ _ _).symm

/-- Some output of the decoder for some error inside `Φ` leaves a residual error outside the
space `S` of harmless errors. -/
def Fails (H : Matrix C F F2) (S : Submodule F2 (F → F2)) (Φ : Finset F) : Prop :=
  ∃ z x : F → F2, (∀ f, z f ≠ 0 → f ∈ Φ) ∧ IsOutput H (H *ᵥ z) x ∧ z + x ∉ S

omit [DecidableEq C] [DecidableEq F] [DecidableRel (faultGraph H).Adj] in
/-- A vector of the kernel outside `S` has a connected part of weight at least the distance. -/
theorem exists_component_of_notMem {S : Submodule F2 (F → F2)} {d : ℕ}
    (hd : ∀ y, H *ᵥ y = 0 → #(univ.filter (y · ≠ 0)) < d → y ∈ S) {y : F → F2} (hy : H *ᵥ y = 0)
    (hyS : y ∉ S) :
    ∃ Y : Finset F, (faultGraph H).IsConnectedFinset Y ∧ (∀ f ∈ Y, y f ≠ 0) ∧ d ≤ #Y := by
  classical
  have hsum : ∀ T : Finset F, ∑ f ∈ T, S.mkQ (Pi.single f (y f)) =
      S.mkQ (T.piecewise y 0) := by
    intro T
    rw [← map_sum]
    congr 1
    funext f
    rw [Finset.sum_apply]
    by_cases hf : f ∈ T
    · rw [sum_eq_single_of_mem f hf fun b _ hb => by simp [Ne.symm hb]]
      simp [hf]
    · rw [sum_eq_zero fun b hb => ?_]
      · simp [hf]
      · have : f ≠ b := fun h => hf (h ▸ hb)
        simp [this]
  have hall : ((univ.filter (y · ≠ 0)).piecewise y 0 : F → F2) = y := by
    funext f
    by_cases hf : y f = 0 <;> simp [hf]
  obtain ⟨Y, hYy, hconn, hiso, hne⟩ :=
    (faultGraph H).exists_isolated_connected_sum_ne_zero (univ.filter (y · ≠ 0))
      (fun f => S.mkQ (Pi.single f (y f))) (by
        rw [hsum, hall]
        exact fun h => hyS ((Submodule.Quotient.mk_eq_zero S).1 h))
  rw [hsum] at hne
  refine ⟨Y, hconn, fun f hf => (mem_filter.1 (hYy hf)).2, ?_⟩
  by_contra hlt
  refine hne ((Submodule.Quotient.mk_eq_zero S).2 (hd _ ?_ (lt_of_le_of_lt ?_ (not_le.1 hlt))))
  · funext c
    rw [Pi.zero_apply]
    by_cases hc : ∃ f ∈ Y, c ∈ FlipDecoder.nbr H f
    · obtain ⟨f, hf, hcf⟩ := hc
      rw [mulVec_congr (y := y), hy, Pi.zero_apply]
      intro g hg
      by_cases hgY : g ∈ Y
      · simp [hgY]
      · have : y g = 0 := by
          by_contra hyg
          exact hiso f hf g (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hyg⟩, hgY⟩)
            ⟨fun h => hgY (h ▸ hf), c, hcf, hg⟩
        simp [hgY, this]
    · push Not at hc
      rw [mulVec_congr (y := 0), mulVec_zero, Pi.zero_apply]
      intro g hg
      have : g ∉ Y := fun h => hc g h hg
      simp [this]
  · refine card_le_card fun f hf => ?_
    by_contra hfY
    exact (mem_filter.1 hf).2 (by simp [hfY])

/-- **A failure bound for cluster decoders of arbitrary LDPC codes.** Let `S` contain all vectors of
the kernel of `H` of weight less than `d`. For every `k ≥ 1` with `(Δ + 1) ^ k < d`, the decoder
fails with probability at most `|F| / (e Δ) · r ^ k / (1 - r)`, whatever solutions it takes in the
clusters. -/
theorem prob_fail_le {S : Submodule F2 (F → F2)} {d k : ℕ}
    (hd : ∀ y, H *ᵥ y = 0 → #(univ.filter (y · ≠ 0)) < d → y ∈ S)
    (hw : ∀ f, #(FlipDecoder.nbr H f) ≤ w)
    (hΔ : ∀ f, #((faultGraph H).neighborFinset f) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (h : IsLocalStochastic W (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p ≤ q ^ (12 * w + 1)) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) (hk : 1 ≤ k)
    (hkd : (Δ + 1) ^ k < d) :
    eventProb W (Fails H S) ≤
      (Fintype.card F : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ k /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine (eventProb_mono h.nonneg fun Φ hΦ => ?_).trans
    (prob_wide_le hw hΔ hΔ1 h hp0 hq0 hq1 hpq hr hk)
  obtain ⟨z, x, hz, hx, hfail⟩ := hΦ
  have hker : H *ᵥ (z + x) = 0 := by rw [mulVec_add, hx.2, F2.vec_add_self]
  obtain ⟨Y, hconn, hYr, hdY⟩ := exists_component_of_notMem hd hker hfail
  obtain ⟨a, ha⟩ := hconn.nonempty
  refine ⟨z, x, hz, hx, Y, hconn, hYr, a, ha, ?_⟩
  by_contra hno
  push Not at hno
  have hcard := card_le_of_dist_le hΔ a k Y fun b hb => by
    obtain ⟨q, -⟩ := dist_lt_card hconn ha hb
    obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
    exact ⟨q', hq'.trans_le (hno b hb)⟩
  omega

end Probability

end ClusterGrowth
