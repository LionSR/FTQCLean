/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.Tanner
import FTQCLean.Binary.F2

/-!
# Parallel bit-flip decoding of Tanner codes on expanders

The iterative bit-flip decoder of Sipser and Spielman for a binary Tanner code: in one round,
every vertex `v` looks for a word `b` of its local code within distance `θ d_B` of the letters
on its edges, and recommends flipping the edges on which `b` and the received word differ. Every
edge with at least one recommendation is flipped. On a `Δ`-regular `λ`-spectral expander whose
local codes have distance at least `d_B`, if the received word differs from a codeword `c` on
few enough edges, the number of wrong edges shrinks by a constant factor in every round, and
the decoder returns `c` after `O(log |E|)` rounds.

Source: R. Trivedi, NAT7038 *High-rate codes*, notes "Recap of Quantum Error Correction",
Section 5 (the decoder, steps (1)–(3), and Theorem 5.1 with its proof, equations (5.1)–(5.11));
M. Sipser and D. Spielman, *Expander codes*, IEEE Trans. Inform. Theory 42 (1996).

## Main definitions

* `LinearCode.Recommends B θ dB x v e`: the vertex `v` recommends flipping the edge `e`.
* `LinearCode.bitFlipStep B θ dB x`: one round of the parallel bit-flip decoder.

## Main statements

* `LinearCode.hammingDist_bitFlipStep_le`: one round, equation (5.10):
  `|S_{t+1}| ≤ |S_t| (2θ / (1 - θ) + λ / (θ d_B) + Δ² |S_t| / (θ² d_B² |E|))`.
* `LinearCode.hammingDist_bitFlipStep_iterate_le`: Theorem 5.1, `|S_t| ≤ |S_0| (1 - α) ^ t`.
* `LinearCode.bitFlipStep_iterate_eq`: Theorem 5.1, last sentence: after
  `t > log |E| / α` rounds the decoder returns the codeword.
-/

open Finset

namespace LinearCode

variable {V : Type*} {G : SimpleGraph V}

/-! ### Counting edges -/

section Counting

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
/-- An edge has exactly two endpoints (Trivedi, NAT7038 Recap, proof of Theorem 5.1:
`∑_v h_v = 2 |S_t|`). -/
theorem card_filter_mem_edge [Fintype V] (e : G.edgeSet) : #{v | v ∈ (e : Sym2 V)} = 2 := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | mk a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.1 hz)
    rw [show ({v | v ∈ s(a, b)} : Finset V) = {a, b} by ext v; simp [Sym2.mem_iff]]
    exact card_pair hab

omit [DecidableRel G.Adj] in
/-- Every edge of a set `T` of edges is counted at its two endpoints (Trivedi, NAT7038 Recap,
proof of Theorem 5.1: `∑_v h_v = 2 |S_t|`). -/
theorem sum_card_filter_mem (T : Finset G.edgeSet) :
    ∑ v, #(T.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) = 2 * #T := by
  simp_rw [card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, card_filter_mem_edge, sum_const, smul_eq_mul, mul_comm]

omit [Fintype V] [DecidableEq V] in
/-- If every endpoint of every edge of `T` lies in `U`, then `2 |T|` is at most the number of
ordered adjacent pairs inside `U` (Trivedi, NAT7038 Recap, proof of Theorem 5.1, item (2)). -/
theorem two_mul_card_le_card_adj_within [Finite V] {T : Finset G.edgeSet} {U : Finset V}
    (hU : ∀ e ∈ T, ∀ v ∈ (e : Sym2 V), v ∈ U) :
    2 * #T ≤ #{p ∈ U ×ˢ U | G.Adj p.1 p.2} := by
  classical
  have := Fintype.ofFinite V
  have hpairs : #{p ∈ U ×ˢ U | G.Adj p.1 p.2} = ∑ v ∈ U, #{u ∈ U | G.Adj v u} := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun v _ ↦ (card_filter _ _).symm
  have h0 : ∀ v ∈ (univ : Finset V), v ∉ U →
      #(T.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) = 0 := by
    intro v _ hv
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun e he hve ↦ hv (hU e he v hve)
  rw [← sum_card_filter_mem, hpairs, ← sum_subset (subset_univ U) h0]
  refine sum_le_sum fun v _ ↦ ?_
  rcases (T.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)).eq_empty_or_nonempty with h | ⟨e₀, -⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  refine card_le_card_of_surjOn
    (fun u ↦ if h : G.Adj v u then (⟨s(v, u), h⟩ : G.edgeSet) else e₀) fun e he ↦ ?_
  simp only [coe_filter, Set.mem_ofPred_eq] at he
  obtain ⟨heT, hve⟩ := he
  have hspec := Sym2.other_spec hve
  have hadj : G.Adj v (Sym2.Mem.other hve) := G.mem_edgeSet.1 (by rw [hspec]; exact e.property)
  refine ⟨Sym2.Mem.other hve, ?_, ?_⟩
  · simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hU e heT _ (Sym2.other_mem hve), hadj⟩
  · simp only [hadj, dite_true]
    exact Subtype.ext hspec

/-- The letters of `x` and `c` at the vertex `v` differ on as many edges as there are edges
at `v` on which `x` and `c` differ: `h_v = d(x|_v, c|_v)` (Trivedi, NAT7038 Recap, proof of
Theorem 5.1). -/
theorem hammingDist_localView {K : Type*} [Field K] [DecidableEq K] (x c : G.edgeSet → K)
    (v : V) :
    hammingDist (localView G v x) (localView G v c) =
      #((univ.filter fun e : G.edgeSet ↦ x e ≠ c e).filter
        fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) := by
  rw [hammingDist]
  refine card_bij (fun f _ ↦ (⟨f.val, G.incidenceSet_subset v f.property⟩ : G.edgeSet)) ?_ ?_ ?_
  · intro f hf
    simp only [mem_filter, mem_univ, true_and] at hf ⊢
    exact ⟨hf, f.property.2⟩
  · intro f _ g _ h
    exact Subtype.ext (by simpa using h)
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨⟨e.val, e.property, he.2⟩, ?_, rfl⟩
    exact mem_filter.2 ⟨mem_univ _, he.1⟩

end Counting

/-! ### The decoder -/

section Decoder

variable [Fintype V] [DecidableRel G.Adj]

/-- The vertex `v` recommends flipping the edge `e`: `v` is an endpoint of `e`, and some word
`b` of the local code at `v` within distance `θ d_B` of the letters of `x` at `v` differs from
`x` on `e` (Trivedi, NAT7038 Recap, Section 5, steps (1) and (2), equation (5.1)). -/
def Recommends (B : ∀ v, LinearCode F2 (G.incidenceSet v)) (θ : ℝ) (dB : ℕ)
    (x : G.edgeSet → F2) (v : V) (e : G.edgeSet) : Prop :=
  ∃ h : v ∈ (e : Sym2 V), ∃ b ∈ B v,
    (hammingDist (localView G v x) b : ℝ) ≤ θ * dB ∧ b ⟨e.val, e.property, h⟩ ≠ x e

open Classical in
/-- One round of the parallel bit-flip decoder: flip every edge that at least one of its
endpoints recommends flipping (Trivedi, NAT7038 Recap, Section 5, step (3)). -/
noncomputable def bitFlipStep (B : ∀ v, LinearCode F2 (G.incidenceSet v)) (θ : ℝ) (dB : ℕ)
    (x : G.edgeSet → F2) : G.edgeSet → F2 :=
  fun e ↦ if ∃ v, Recommends B θ dB x v e then x e + 1 else x e

/-- Two words of a local code of distance at least `d_B` within `θ d_B` of the same word, with
`θ < 1 / 2`, are equal (Trivedi, NAT7038 Recap, Section 5, after equation (5.1)). -/
theorem eq_of_hammingDist_le {ι : Type*} [Fintype ι] {C : LinearCode F2 ι} {dB : ℕ} {θ : ℝ}
    (hC : ∀ y ∈ C, y ≠ 0 → dB ≤ hammingNorm y) (hdB : 0 < dB) (hθ : θ < 1 / 2)
    {y b b' : ι → F2} (hb : b ∈ C) (hb' : b' ∈ C) (h : (hammingDist y b : ℝ) ≤ θ * dB)
    (h' : (hammingDist y b' : ℝ) ≤ θ * dB) : b = b' := by
  by_contra hne
  have h1 := hC _ (C.sub_mem hb hb') (sub_ne_zero.2 hne)
  rw [← hammingDist_eq_hammingNorm_sub] at h1
  have h2 := hammingDist_triangle b y b'
  rw [hammingDist_comm b y] at h2
  have h1' : (dB : ℝ) ≤ hammingDist y b + hammingDist y b' := by exact_mod_cast h1.trans h2
  have hdB' : (0 : ℝ) < dB := by exact_mod_cast hdB
  nlinarith

/-- **One round of the decoder** (Trivedi, NAT7038 Recap, proof of Theorem 5.1, equations
(5.5)–(5.10)): if `x` differs from the codeword `c` on `s` edges, then after one round it
differs from `c` on at most `s (2θ / (1 - θ) + λ / (θ d_B) + Δ² s / (θ² d_B² |E|))` edges. -/
theorem hammingDist_bitFlipStep_le {Δ dB : ℕ} {lam θ : ℝ} (hG : G.IsRegularOfDegree Δ)
    (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode F2 (G.incidenceSet v)}
    (hB : ∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y) (hdB : 0 < dB)
    (hθ0 : 0 < θ) (hθ : θ < 1 / 2) {c : G.edgeSet → F2} (hc : c ∈ tannerCode G B)
    (x : G.edgeSet → F2) :
    (hammingDist (bitFlipStep B θ dB x) c : ℝ) ≤
      hammingDist x c * (2 * θ / (1 - θ) + lam / (θ * dB) +
        Δ ^ 2 * hammingDist x c / (θ ^ 2 * dB ^ 2 * #G.edgeFinset)) := by
  classical
  have hcv : ∀ v, localView G v c ∈ B v := mem_tannerCode.1 hc
  have hdBr : (0 : ℝ) < dB := by exact_mod_cast hdB
  -- the wrong edges, the flipped edges, and the number of wrong edges at each vertex
  obtain ⟨S, hS⟩ : ∃ S : Finset G.edgeSet, S = univ.filter fun e ↦ x e ≠ c e := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset G.edgeSet, F = univ.filter fun e ↦ ∃ v, Recommends B θ dB x v e :=
    ⟨_, rfl⟩
  have hs : hammingDist x c = #S := by rw [hS]; rfl
  have hloc : ∀ v, hammingDist (localView G v x) (localView G v c) =
      #(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) := fun v ↦ by
    rw [hS]; exact hammingDist_localView x c v
  have hsum : ∑ v, #(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) = 2 * #S :=
    sum_card_filter_mem S
  -- (5.9): the new wrong edges are the wrongly flipped and the wrongly unflipped edges
  have hstep : hammingDist (bitFlipStep B θ dB x) c ≤ #(F \ S) + #(S \ F) := by
    have key : ∀ a b : F2, a + 1 ≠ b ↔ a = b := by decide
    rw [hammingDist]
    refine le_trans (card_le_card fun e he ↦ ?_) (card_union_le _ _)
    rw [mem_filter] at he
    simp only [bitFlipStep] at he
    replace he := he.2
    simp only [mem_union, mem_sdiff, hF, hS, mem_filter, mem_univ, true_and]
    split_ifs at he with h
    · exact Or.inl ⟨h, by rw [key] at he; exact not_not.2 he⟩
    · exact Or.inr ⟨he, h⟩
  -- the edges recommended by one vertex
  obtain ⟨R, hR⟩ : ∃ R : V → Finset G.edgeSet,
      R = fun v ↦ univ.filter fun e ↦ Recommends B θ dB x v e :=
    ⟨_, rfl⟩
  have hRcard : ∀ v, (#(R v) : ℝ) ≤ θ * dB := by
    intro v
    rcases (R v).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
    · rw [h, card_empty, Nat.cast_zero]
      positivity
    simp only [hR, mem_filter, mem_univ, true_and] at he₀
    obtain ⟨-, b₀, hb₀, hd₀, -⟩ := he₀
    refine le_trans ?_ hd₀
    rw [hammingDist]
    exact_mod_cast card_le_card_of_surjOn
      (fun f : G.incidenceSet v ↦ (⟨f.val, G.incidenceSet_subset v f.property⟩ : G.edgeSet))
      fun e he ↦ by
        rw [hR] at he
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
        obtain ⟨h, b, hb, hd, hne⟩ := he
        have hbb : b = b₀ := eq_of_hammingDist_le (hB v) hdB hθ hb hb₀ hd hd₀
        refine ⟨⟨e.val, e.property, h⟩, ?_, rfl⟩
        exact Finset.mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [← hbb]; exact hne.symm⟩)
  -- (5.5), (5.6): the wrongly flipped edges
  obtain ⟨W, hW⟩ : ∃ W : Finset V, W = univ.filter fun v ↦ ∃ e ∉ S, Recommends B θ dB x v e :=
    ⟨_, rfl⟩
  have hW1 : ∀ v ∈ W, (1 - θ) * dB ≤ (#(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) : ℝ) := by
    intro v hv
    rw [hW] at hv
    simp only [mem_filter, mem_univ, true_and] at hv
    obtain ⟨e, heS, h, b, hb, hd, hne⟩ := hv
    have hxc : x e = c e := by
      rw [hS] at heS
      simpa using heS
    have hbc : b ≠ localView G v c := by
      intro hbc
      apply hne
      rw [hbc, localView_apply, ← hxc]
    have h1 := hB v _ ((B v).sub_mem hb (hcv v)) (sub_ne_zero.2 hbc)
    rw [← hammingDist_eq_hammingNorm_sub] at h1
    have h2 := hammingDist_triangle b (localView G v x) (localView G v c)
    rw [hammingDist_comm b (localView G v x), hloc] at h2
    have : (dB : ℝ) ≤ hammingDist (localView G v x) b +
        #(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) := by exact_mod_cast h1.trans h2
    linarith
  have hFS : (#(F \ S) : ℝ) ≤ #W * (θ * dB) := by
    have hsub : F \ S ⊆ W.biUnion R := by
      intro e he
      simp only [mem_sdiff, hF, mem_filter, mem_univ, true_and] at he
      obtain ⟨⟨v, hv⟩, heS⟩ := he
      rw [mem_biUnion]
      refine ⟨v, ?_, ?_⟩
      · rw [hW]
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨e, heS, hv⟩
      · rw [hR]
        simpa using hv
    calc (#(F \ S) : ℝ) ≤ ∑ v ∈ W, (#(R v) : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ v ∈ W, θ * dB := sum_le_sum fun v _ ↦ hRcard v
      _ = #W * (θ * dB) := by rw [sum_const, nsmul_eq_mul]
  have hWS : (#W : ℝ) * ((1 - θ) * dB) ≤ 2 * #S := by
    calc (#W : ℝ) * ((1 - θ) * dB) = ∑ v ∈ W, (1 - θ) * dB := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ W, (#(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) : ℝ) := sum_le_sum hW1
      _ ≤ ∑ v, (#(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ W) fun _ _ _ ↦ Nat.cast_nonneg _
      _ = 2 * #S := by exact_mod_cast hsum
  -- (5.7), (5.8): the wrong edges that are not flipped lie inside `U`
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = univ.filter fun v ↦
      θ * dB < #(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) := ⟨_, rfl⟩
  have hSF : 2 * #(S \ F) ≤ #{p ∈ U ×ˢ U | G.Adj p.1 p.2} := by
    refine two_mul_card_le_card_adj_within fun e he v hve ↦ ?_
    rw [hU]
    simp only [mem_filter, mem_univ, true_and]
    by_contra hle
    push Not at hle
    simp only [mem_sdiff, hF, mem_filter, mem_univ, true_and, not_exists] at he
    refine he.2 v ⟨hve, localView G v c, hcv v, by rwa [hloc], ?_⟩
    have : x e ≠ c e := by
      have := he.1
      rw [hS] at this
      simpa using this
    exact this.symm
  have hUS : (#U : ℝ) * (θ * dB) ≤ 2 * #S := by
    calc (#U : ℝ) * (θ * dB) = ∑ v ∈ U, θ * dB := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, (#(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) : ℝ) := by
          refine sum_le_sum fun v hv ↦ ?_
          rw [hU] at hv
          simp only [mem_filter, mem_univ, true_and] at hv
          exact hv.le
      _ ≤ ∑ v, (#(S.filter fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ ↦ Nat.cast_nonneg _
      _ = 2 * #S := by exact_mod_cast hsum
  have hmix := hexp.card_adj_within_le hG hlam U
  -- the arithmetic
  rw [hs]
  have hstep' : (hammingDist (bitFlipStep B θ dB x) c : ℝ) ≤ #(F \ S) + #(S \ F) := by
    exact_mod_cast hstep
  set s : ℝ := (#S : ℝ)
  set u : ℝ := (#U : ℝ)
  have hθ1 : 0 < 1 - θ := by linarith
  have hθd : 0 < θ * dB := by positivity
  have ha : (#(F \ S) : ℝ) ≤ s * (2 * θ / (1 - θ)) := by
    have : (#(F \ S) : ℝ) * (1 - θ) ≤ 2 * θ * s := by
      nlinarith [mul_le_mul_of_nonneg_right hFS hθ1.le]
    rw [mul_div_assoc', le_div_iff₀ hθ1]
    linarith
  have hu : u ≤ 2 * s / (θ * dB) := by
    rw [le_div_iff₀ hθd]
    exact hUS
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos #S with hs0 | hs0
  · -- no wrong edges: nothing changes
    have hs0' : s = 0 := by simp [s, hs0]
    have hu' : u = 0 := le_antisymm (by rw [hs0'] at hu; simpa using hu) hu0
    have hb : (#(S \ F) : ℝ) ≤ 0 := by
      have : (2 * #(S \ F) : ℝ) ≤ #{p ∈ U ×ˢ U | G.Adj p.1 p.2} := by exact_mod_cast hSF
      have hU0 : #U = 0 := by
        have h' : (#U : ℝ) = 0 := hu'
        exact_mod_cast h'
      rw [card_eq_zero.1 hU0] at this
      simp only [empty_product, filter_empty, card_empty, Nat.cast_zero] at this
      linarith
    rw [hs0'] at ha ⊢
    simp only [zero_mul] at ha ⊢
    linarith
  -- at least one edge, so `Δ` and `|V|` are positive
  have hEpos : 0 < #G.edgeFinset := by
    have : #S ≤ #G.edgeFinset := (card_le_univ S).trans_eq G.edgeFinset_card.symm
    omega
  have hE := G.sum_degrees_eq_twice_card_edges
  simp only [hG.degree_eq, sum_const, card_univ, smul_eq_mul] at hE
  have hVpos : 0 < Fintype.card V := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · rw [h, zero_mul] at hE; omega
    · exact h
  have hΔpos : 0 < Δ := by
    rcases Nat.eq_zero_or_pos Δ with h | h
    · rw [h, mul_zero] at hE; omega
    · exact h
  have hEr : (Fintype.card V : ℝ) * Δ = 2 * #G.edgeFinset := by exact_mod_cast hE
  have hVr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hVpos
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔpos
  have hEr' : (0 : ℝ) < #G.edgeFinset := by exact_mod_cast hEpos
  have hb : (#(S \ F) : ℝ) ≤
      Δ ^ 2 * s ^ 2 / (θ ^ 2 * dB ^ 2 * #G.edgeFinset) + lam * s / (θ * dB) := by
    have h2 : (2 * #(S \ F) : ℝ) ≤ Δ * u ^ 2 / Fintype.card V + lam * u :=
      le_trans (by exact_mod_cast hSF) hmix
    have h3 : Δ * u ^ 2 / Fintype.card V ≤ Δ * (2 * s / (θ * dB)) ^ 2 / Fintype.card V := by
      gcongr
    have h4 : lam * u ≤ lam * (2 * s / (θ * dB)) := mul_le_mul_of_nonneg_left hu hlam
    have h5 : Δ * (2 * s / (θ * dB)) ^ 2 / Fintype.card V =
        2 * (Δ ^ 2 * s ^ 2 / (θ ^ 2 * dB ^ 2 * #G.edgeFinset)) := by
      have hV' : (Fintype.card V : ℝ) = 2 * #G.edgeFinset / Δ := by
        rw [eq_div_iff hΔr.ne', hEr]
      rw [hV']
      field_simp
    have h6 : lam * (2 * s / (θ * dB)) = 2 * (lam * s / (θ * dB)) := by ring
    linarith
  calc (hammingDist (bitFlipStep B θ dB x) c : ℝ) ≤ #(F \ S) + #(S \ F) := hstep'
    _ ≤ s * (2 * θ / (1 - θ)) +
        (Δ ^ 2 * s ^ 2 / (θ ^ 2 * dB ^ 2 * #G.edgeFinset) + lam * s / (θ * dB)) :=
        add_le_add ha hb
    _ = s * (2 * θ / (1 - θ) + lam / (θ * dB) +
        Δ ^ 2 * s / (θ ^ 2 * dB ^ 2 * #G.edgeFinset)) := by ring

/-- **Parallel decoding of Tanner codes on expanders** (Trivedi, NAT7038 Recap, Theorem 5.1;
Sipser–Spielman). Let `G` be a `Δ`-regular `λ`-spectral expander, let every local code have
distance at least `d_B`, and let `0 < θ < 1 / 3`. If the received word `x` differs from the
codeword `c` on a set `S₀` of edges with
`|S₀| / |E| < θ² d_B² / Δ² · ((1 - 3θ) / (1 - θ) - λ / (θ d_B))` (equation (5.3)), then after
`t` rounds of the bit-flip decoder the word differs from `c` on at most `|S₀| (1 - α) ^ t`
edges, where `α = (1 - 3θ) / (1 - θ) - λ / (θ d_B) - Δ² |S₀| / (θ² d_B² |E|)` (equation (5.4)).

The condition (5.2), `λ / d_B < θ (1 - 3θ) / (1 - θ)`, of the notes is not needed: it follows
from (5.3). -/
theorem hammingDist_bitFlipStep_iterate_le {Δ dB : ℕ} {lam θ α : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode F2 (G.incidenceSet v)}
    (hB : ∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y)
    (hθ0 : 0 < θ) (hθ : θ < 1 / 3) {c : G.edgeSet → F2} (hc : c ∈ tannerCode G B)
    (x : G.edgeSet → F2)
    (hS₀ : (hammingDist x c : ℝ) / #G.edgeFinset <
      θ ^ 2 * dB ^ 2 / Δ ^ 2 * ((1 - 3 * θ) / (1 - θ) - lam / (θ * dB)))
    (hα : α = (1 - 3 * θ) / (1 - θ) - lam / (θ * dB) -
      Δ ^ 2 * hammingDist x c / (θ ^ 2 * dB ^ 2 * #G.edgeFinset)) (t : ℕ) :
    0 < α ∧
      (hammingDist ((bitFlipStep B θ dB)^[t] x) c : ℝ) ≤ hammingDist x c * (1 - α) ^ t := by
  classical
  set s₀ : ℝ := (hammingDist x c : ℝ)
  set nE : ℝ := (#G.edgeFinset : ℝ)
  obtain ⟨X, hX'⟩ : ∃ X, X = (1 - 3 * θ) / (1 - θ) - lam / (θ * dB) := ⟨_, rfl⟩
  rw [← hX'] at hS₀ hα
  have hθ1 : 0 < 1 - θ := by linarith
  have hs₀ : 0 ≤ s₀ := Nat.cast_nonneg _
  have hnE : 0 ≤ nE := Nat.cast_nonneg _
  -- `θ² d_B² / Δ²` and `X` are positive
  have hlhs : 0 ≤ s₀ / nE := div_nonneg hs₀ hnE
  have hc0 : 0 ≤ θ ^ 2 * dB ^ 2 / Δ ^ 2 := by positivity
  have hprod : 0 < θ ^ 2 * dB ^ 2 / Δ ^ 2 * X := lt_of_le_of_lt hlhs hS₀
  have hcpos : 0 < θ ^ 2 * dB ^ 2 / Δ ^ 2 := by
    rcases hc0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hprod; exact absurd hprod (lt_irrefl 0)
  have hX : 0 < X := pos_of_mul_pos_right hprod hcpos.le
  have hdB : 0 < dB := by
    rcases Nat.eq_zero_or_pos dB with h | h
    · simp [h] at hcpos
    · exact h
  have hΔ : (Δ : ℝ) ≠ 0 := by
    intro h
    simp [h] at hcpos
  have hdBr : (0 : ℝ) < dB := by exact_mod_cast hdB
  -- the term `Δ² s / (θ² d_B² |E|)` is `(s / |E|) / (θ² d_B² / Δ²)`
  have hterm : ∀ s : ℝ,
      Δ ^ 2 * s / (θ ^ 2 * dB ^ 2 * nE) = (s / nE) / (θ ^ 2 * dB ^ 2 / Δ ^ 2) := by
    intro s
    rw [div_div_eq_mul_div]
    ring
  have hα0 : 0 < α := by
    rw [hα, hterm, sub_pos]
    rw [div_lt_iff₀ hcpos, mul_comm]
    exact hS₀
  -- `η(s) = 2θ / (1 - θ) + λ / (θ d_B) + Δ² s / (θ² d_B² |E|)` and `η(s₀) = 1 - α`
  have hη : 2 * θ / (1 - θ) + lam / (θ * dB) + Δ ^ 2 * s₀ / (θ ^ 2 * dB ^ 2 * nE) = 1 - α := by
    have key : 2 * θ / (1 - θ) = 1 - (1 - 3 * θ) / (1 - θ) := by
      field_simp
      ring
    rw [hα, hX', key]
    ring
  have hη0 : 0 ≤ 1 - α := by
    rw [← hη]
    have : 0 ≤ Δ ^ 2 * s₀ / (θ ^ 2 * dB ^ 2 * nE) := by positivity
    have : 0 ≤ lam / (θ * dB) := by positivity
    have : 0 ≤ 2 * θ / (1 - θ) := by positivity
    linarith
  refine ⟨hα0, ?_⟩
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, mul_one]
    exact le_rfl
  | succ t ih =>
    set s : ℝ := (hammingDist ((bitFlipStep B θ dB)^[t] x) c : ℝ)
    have hs : 0 ≤ s := Nat.cast_nonneg _
    have hss₀ : s ≤ s₀ := ih.trans (mul_le_of_le_one_right hs₀ (pow_le_one₀ hη0 (by linarith)))
    have h1 := hammingDist_bitFlipStep_le hG hexp hlam hB hdB hθ0 (by linarith) hc
      ((bitFlipStep B θ dB)^[t] x)
    rw [Function.iterate_succ_apply']
    calc (hammingDist (bitFlipStep B θ dB ((bitFlipStep B θ dB)^[t] x)) c : ℝ)
        ≤ s * (2 * θ / (1 - θ) + lam / (θ * dB) + Δ ^ 2 * s / (θ ^ 2 * dB ^ 2 * nE)) := h1
      _ ≤ s * (1 - α) := by
          rw [← hη]
          gcongr
      _ ≤ s₀ * (1 - α) ^ t * (1 - α) := mul_le_mul_of_nonneg_right ih hη0
      _ = s₀ * (1 - α) ^ (t + 1) := by ring

/-- **Convergence of the decoder** (Trivedi, NAT7038 Recap, Theorem 5.1, last sentence): under
the hypotheses of `LinearCode.hammingDist_bitFlipStep_iterate_le`, after any number
`t > log |E| / α` of rounds the decoder returns the codeword `c`; so `O(log |E|)` rounds
suffice. -/
theorem bitFlipStep_iterate_eq {Δ dB : ℕ} {lam θ α : ℝ}
    (hG : G.IsRegularOfDegree Δ) (hexp : G.IsSpectralExpander lam) (hlam : 0 ≤ lam)
    {B : ∀ v, LinearCode F2 (G.incidenceSet v)}
    (hB : ∀ v, ∀ y ∈ B v, y ≠ 0 → dB ≤ hammingNorm y)
    (hθ0 : 0 < θ) (hθ : θ < 1 / 3) {c : G.edgeSet → F2} (hc : c ∈ tannerCode G B)
    (x : G.edgeSet → F2)
    (hS₀ : (hammingDist x c : ℝ) / #G.edgeFinset <
      θ ^ 2 * dB ^ 2 / Δ ^ 2 * ((1 - 3 * θ) / (1 - θ) - lam / (θ * dB)))
    (hα : α = (1 - 3 * θ) / (1 - θ) - lam / (θ * dB) -
      Δ ^ 2 * hammingDist x c / (θ ^ 2 * dB ^ 2 * #G.edgeFinset)) {t : ℕ}
    (ht : Real.log #G.edgeFinset < α * t) :
    (bitFlipStep B θ dB)^[t] x = c := by
  classical
  obtain ⟨hα0, hdist⟩ :=
    hammingDist_bitFlipStep_iterate_le hG hexp hlam hB hθ0 hθ hc x hS₀ hα t
  rw [← hammingDist_eq_zero]
  rcases Nat.eq_zero_or_pos #G.edgeFinset with hE | hE
  · -- no edges: all words are equal
    have : IsEmpty G.edgeSet := by
      rw [← Fintype.card_eq_zero_iff, ← Set.toFinset_card, ← SimpleGraph.edgeFinset]
      exact hE
    exact hammingDist_eq_zero.2 (Subsingleton.elim _ _)
  have hEr : (0 : ℝ) < #G.edgeFinset := by exact_mod_cast hE
  have hs₀ : (hammingDist x c : ℝ) ≤ #G.edgeFinset := by
    have : hammingDist x c ≤ Fintype.card G.edgeSet := hammingDist_le_card_fintype
    rw [← Set.toFinset_card, ← SimpleGraph.edgeFinset] at this
    exact_mod_cast this
  have hη0 : 0 ≤ 1 - α := by
    have := hdist
    by_contra h
    push Not at h
    -- `1 - α < 0` is impossible: `α ≤ 1` since `α ≤ (1 - 3θ) / (1 - θ) ≤ 1`
    have hθ1 : 0 < 1 - θ := by linarith
    have h1 : (1 - 3 * θ) / (1 - θ) ≤ 1 := by
      rw [div_le_one hθ1]; linarith
    have h2 : 0 ≤ lam / (θ * dB) := by positivity
    have h3 : 0 ≤ Δ ^ 2 * (hammingDist x c : ℝ) / (θ ^ 2 * dB ^ 2 * #G.edgeFinset) := by
      positivity
    linarith
  have hpow : (1 - α) ^ t ≤ Real.exp (-(α * t)) := by
    have h1 : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    calc (1 - α) ^ t ≤ Real.exp (-α) ^ t := pow_le_pow_left₀ hη0 h1 t
      _ = Real.exp (-(α * t)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hlt : (#G.edgeFinset : ℝ) * Real.exp (-(α * t)) < 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _), one_mul]
    calc (#G.edgeFinset : ℝ) = Real.exp (Real.log #G.edgeFinset) := (Real.exp_log hEr).symm
      _ < Real.exp (α * t) := Real.exp_lt_exp.2 ht
  have : (hammingDist ((bitFlipStep B θ dB)^[t] x) c : ℝ) < 1 :=
    calc _ ≤ (hammingDist x c : ℝ) * (1 - α) ^ t := hdist
      _ ≤ #G.edgeFinset * Real.exp (-(α * t)) :=
          mul_le_mul hs₀ hpow (pow_nonneg hη0 _) hEr.le
      _ < 1 := hlt
  exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)

end Decoder

end LinearCode
