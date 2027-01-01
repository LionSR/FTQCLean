/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.BlockPair
import FTQCLean.ForMathlib.Combinatorics.Walks.ConnectedSetCount

/-!
# Local stochastic errors through one transversal CNOT

Cain et al., arXiv:2505.13587v2, Appendix *Bounding error propagation in a single CNOT*,
Theorem `thm:local_stochastic`: for a single transversal CNOT from the first toric block to the
second, decoding `Z̄₁` and then `Z̄₂`, under phenomenological noise of sufficiently small strength
`p`, the errors propagated from decoding `Z̄₁` are local stochastic of strength `O(p)`.

The file has two parts.

## Supports through the transversal CNOT

The errors `(a, b)` of the control and target blocks are supported in one random region `J` of
the disjoint union of the two blocks. After `transversalCNOT` the errors are `(a, a + b)`; they
are supported in `cnotReg J`, the region `J` together with the copy in the target block of its
control part. With `J` local stochastic of rate `p`:

* `isLocalStochasticSet_cnotReg`: the joint region is local stochastic of rate `2 √p`
  (`IsLocalStochasticSet.union`), and so is `cnotDualReg J` for `transversalCNOTDual`;
* `isLocalStochasticSet_toLeft_union_toRight`: the target region `J₁ ∪ J₂` alone is local
  stochastic of rate `2 p`; the control region keeps rate `p` (`IsLocalStochasticSet.comap`);
* `transversalCNOT_supported`: the deterministic support statement.

This is the support-level counterpart of `TransversalCNOT.isLocalStochastic_combine`
(`FT/Counting/ToricCircuit/TransversalCNOT.lean`), stated for random regions on an arbitrary
probability space.

## The connected-cover count

The proof of the theorem bounds the probability that a propagated error contains a fixed set
`e₀` of `w` qubits of the target slice. A minimal stabilizer `s` of the first block with
`Π(s) ⊇ e₀` makes `K = s ⊔ Π(s)` a connected cover of `e₀` in the syndrome adjacency graph `H`
of the first decoding subgraph with the time slice of the target attached; `s` is recovered from
`K` as its part in the first block (the fault locations `F`); `|s| ≥ (2/3) |K|`; and minimum
weight matching makes at least half of `s` faulty. The paper then sums
`p^{|K|/3} 2^{2|K|/3}` over connected covers with the count `e^{ℓ-1} z^{ℓ-w}` of
Aliferis–Gottesman–Preskill (here `SimpleGraph.card_clusterCover_le`).

* `isLocalStochasticSet_of_clusterCover`: for any graph of degree at most `z ≥ 1`, any fault
  locations `F`, faults `E` local stochastic of rate `p`, and a random set `P` disjoint from `F`
  such that every nonempty `A ⊆ P` has a cluster cover `K` with `2 |K| ≤ 3 |K ∩ F|` and
  `|K ∩ F| ≤ 2 |K ∩ F ∩ E|`: if `0 ≤ r`, `4 p ≤ r³` and `2 e z r ≤ 1`, then `P` is local
  stochastic of rate `e³ z² r³`.
* `isLocalStochasticSet_of_clusterCover_rate`: with `r = (4p)^{1/3}`: if
  `32 e³ z³ p ≤ 1`, then `P` is local stochastic of rate `4 e³ z² p = p / p₀`, where
  `p₀ = 1 / (4 e³ z²)` is the paper's constant.

The paper's bound is `4^w e^{3w-1} z^{2w} p^w / (1 - 2^{2/3} e z p^{1/3}) = O((p/p₀)^w)` for
`p < p₀ / z`; at `p ≤ p₀ / (8 z)` the prefactor `1 / (e (1 - 2^{2/3} e z p^{1/3}))` is at most
`2 / e < 1`, and the bound is `(p / p₀)^w`, the paper's rate with no constant.

**Local fix (typo):** the proof prints `|s| ≥ (2/3) |Π(s)|`; the third inequality of the
displayed chain (`p^{|s|/2} ≤ p^{|K|/3}`) and the lower summation limit `ℓ ≥ 3w` use
`|s| ≥ (2/3) |K|`, equivalently `|s| ≥ 2 |Π(s)|`, which is the hypothesis
`2 |K| ≤ 3 |K ∩ F|` here. Documented in `docs/paper-gaps/cain25_local_stochastic_cnot.tex`.

**Scope restriction (structural facts of the toric block as hypotheses):** the toric
spacetime block, the minimum-weight matching decoder and the projection `Π` are not modelled.
That a minimal stabilizer projecting onto a superset of `e₀` yields a connected cover `K` with
the two counting inequalities, and that `Π` lies in the target slice, enter as the hypotheses
`hcover` and `hPF`; the noise is any local stochastic law of rate `p` (independent noise of
strength `p` is a special case). Documented in
`docs/paper-gaps/cain25_local_stochastic_cnot.tex`.
-/

open Finset SmallSetFlip CircuitMemory

namespace AFT.OneCNOT

/-! ## Images of local stochastic sets -/

section Map

variable {Ω β γ : Type*} [Fintype Ω] [Finite β] [DecidableEq β] [DecidableEq γ]

/-- **Image along an embedding.** If a random set `X` has a local stochastic law of rate
`p ≥ 0`, so does its image along an embedding `e`. -/
theorem IsLocalStochasticSet.map {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {X : Ω → Finset β} {p : ℝ}
    (hX : IsLocalStochasticSet w X p) (hp : 0 ≤ p) (e : β ↪ γ) :
    IsLocalStochasticSet w (fun ω ↦ (X ω).map e) p := by
  have := Fintype.ofFinite β
  intro A
  by_cases h : ∀ c ∈ A, ∃ b, e b = c
  · set A' : Finset β := univ.filter fun b ↦ e b ∈ A with hA'
    have hmap : A'.map e = A := by
      ext c
      simp only [hA', mem_map, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro hc
        obtain ⟨b, rfl⟩ := h c hc
        exact ⟨b, hc, rfl⟩
    calc ∑ ω with A ⊆ (X ω).map e, w ω ≤ ∑ ω with A' ⊆ X ω, w ω := by
          refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, ?_⟩)
            fun ω _ _ ↦ hw0 ω
          intro b hb
          have hbA : e b ∈ A := (mem_filter.1 hb).2
          obtain ⟨b', hb', hbb'⟩ := mem_map.1 ((mem_filter.1 hω).2 hbA)
          rwa [← e.injective hbb']
      _ ≤ p ^ #A' := hX A'
      _ = p ^ #A := by rw [← hmap, card_map]
  · push Not at h
    obtain ⟨c, hc, hce⟩ := h
    rw [sum_filter_eq_zero_of_forall fun ω hω ↦ ?_]
    · positivity
    obtain ⟨b, -, hb⟩ := mem_map.1 (hω hc)
    exact hce b hb

end Map

/-! ## Supports through the transversal CNOT -/

section CNOT

variable {Ω Q : Type*} [Fintype Ω] [Fintype Q] [DecidableEq Q]

/-- The region after the transversal CNOT (bit flips spread from control to target): the region
`J` of the two blocks together with the copy of its control part in the target block. -/
def cnotReg (J : Finset (Q ⊕ Q)) : Finset (Q ⊕ Q) :=
  J ∪ (J.toLeft).map Function.Embedding.inr

/-- The region after the transversal CNOT in the phase-flip sector (phase flips spread from
target to control). -/
def cnotDualReg (J : Finset (Q ⊕ Q)) : Finset (Q ⊕ Q) :=
  J ∪ (J.toRight).map Function.Embedding.inl



omit [Fintype Q] in
/-- **Supports through the transversal CNOT, deterministically.** If the bit flips `a` of the
control block and `b` of the target block are supported in the two halves of a region `J`, then
after `transversalCNOT` they are supported in the two halves of `cnotReg J`. -/
theorem transversalCNOT_supported {J : Finset (Q ⊕ Q)} {a b : Q → F2}
    (ha : ∀ q, a q ≠ 0 → Sum.inl q ∈ J) (hb : ∀ q, b q ≠ 0 → Sum.inr q ∈ J) :
    (∀ q, (transversalCNOT (a, b)).1 q ≠ 0 → Sum.inl q ∈ cnotReg J) ∧
      (∀ q, (transversalCNOT (a, b)).2 q ≠ 0 → Sum.inr q ∈ cnotReg J) := by
  refine ⟨fun q hq ↦ mem_union_left _ (ha q hq), fun q hq ↦ ?_⟩
  rcases F2.ne_zero_or_ne_zero_of_add_apply hq with h | h
  · exact mem_union_right _ (mem_map_of_mem _ (mem_toLeft.2 (ha q h)))
  · exact mem_union_left _ (hb q h)

omit [Fintype Q] in
/-- **Supports through the transversal CNOT in the phase-flip sector.** -/
theorem transversalCNOTDual_supported {J : Finset (Q ⊕ Q)} {a b : Q → F2}
    (ha : ∀ q, a q ≠ 0 → Sum.inl q ∈ J) (hb : ∀ q, b q ≠ 0 → Sum.inr q ∈ J) :
    (∀ q, (transversalCNOTDual (a, b)).1 q ≠ 0 → Sum.inl q ∈ cnotDualReg J) ∧
      (∀ q, (transversalCNOTDual (a, b)).2 q ≠ 0 → Sum.inr q ∈ cnotDualReg J) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ mem_union_left _ (hb q hq)⟩
  rcases F2.ne_zero_or_ne_zero_of_add_apply hq with h | h
  · exact mem_union_left _ (ha q h)
  · exact mem_union_right _ (mem_map_of_mem _ (mem_toRight.2 (hb q h)))

omit [Fintype Q] in
theorem toLeft_cnotReg (J : Finset (Q ⊕ Q)) : (cnotReg J).toLeft = J.toLeft := by
  ext q
  simp [cnotReg]

omit [Fintype Q] in
theorem toRight_cnotReg (J : Finset (Q ⊕ Q)) :
    (cnotReg J).toRight = J.toLeft ∪ J.toRight := by
  ext q
  simp [cnotReg, or_comm]

omit [Fintype Q] in
theorem toLeft_cnotDualReg (J : Finset (Q ⊕ Q)) :
    (cnotDualReg J).toLeft = J.toLeft ∪ J.toRight := by
  ext q
  simp [cnotDualReg]

omit [Fintype Q] in
theorem toRight_cnotDualReg (J : Finset (Q ⊕ Q)) : (cnotDualReg J).toRight = J.toRight := by
  ext q
  simp [cnotDualReg]

variable {w : Ω → ℝ} {J : Ω → Finset (Q ⊕ Q)} {p : ℝ}

omit [Fintype Q] in
private theorem isLocalStochasticSet_toLeft [Finite Q] (hw0 : ∀ ω, 0 ≤ w ω)
    (hJ : IsLocalStochasticSet w J p) : IsLocalStochasticSet w (fun ω ↦ (J ω).toLeft) p := by
  have := Fintype.ofFinite Q
  convert hJ.comap hw0 Function.Embedding.inl using 2 with ω
  ext q
  simp

omit [Fintype Q] in
private theorem isLocalStochasticSet_toRight [Finite Q] (hw0 : ∀ ω, 0 ≤ w ω)
    (hJ : IsLocalStochasticSet w J p) : IsLocalStochasticSet w (fun ω ↦ (J ω).toRight) p := by
  have := Fintype.ofFinite Q
  convert hJ.comap hw0 Function.Embedding.inr using 2 with ω
  ext q
  simp

omit [Fintype Q] in
/-- **The joint region after the transversal CNOT** (arXiv:2505.13587v2, Appendix
*Bounding error propagation in a single CNOT*, the propagation step): if `J` is local
stochastic of rate `p ≥ 0`, then `cnotReg J` is local stochastic of rate `2 √p`. -/
theorem isLocalStochasticSet_cnotReg [Finite Q] (hw0 : ∀ ω, 0 ≤ w ω)
    (hJ : IsLocalStochasticSet w J p)
    (hp : 0 ≤ p) : IsLocalStochasticSet w (fun ω ↦ cnotReg (J ω)) (2 * Real.sqrt p) := by
  have := Fintype.ofFinite Q
  have h1 := isLocalStochasticSet_toLeft hw0 hJ
  have h := hJ.union hw0 hp hp (IsLocalStochasticSet.map hw0 h1 hp Function.Embedding.inr)
  rw [← two_mul] at h
  exact h

omit [Fintype Q] in
/-- The joint region after the transversal CNOT in the phase-flip sector is local stochastic of
rate `2 √p`. -/
theorem isLocalStochasticSet_cnotDualReg [Finite Q] (hw0 : ∀ ω, 0 ≤ w ω)
    (hJ : IsLocalStochasticSet w J p)
    (hp : 0 ≤ p) : IsLocalStochasticSet w (fun ω ↦ cnotDualReg (J ω)) (2 * Real.sqrt p) := by
  have := Fintype.ofFinite Q
  have h1 := isLocalStochasticSet_toRight hw0 hJ
  have h := hJ.union hw0 hp hp (IsLocalStochasticSet.map hw0 h1 hp Function.Embedding.inl)
  rw [← two_mul] at h
  exact h

omit [Fintype Q] in
theorem card_map_inl_union_map_inr {A B : Finset Q} (hB : B ⊆ A) :
    #(B.map Function.Embedding.inl ∪ (A \ B).map Function.Embedding.inr) = #A := by
  rw [card_union_of_disjoint, card_map, card_map, card_sdiff_of_subset hB]
  · have := card_le_card hB
    omega
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨q, -, rfl⟩ := mem_map.1 hx
    obtain ⟨q', -, hq'⟩ := mem_map.1 hx'
    exact Sum.inr_ne_inl hq'

omit [Fintype Q] in
/-- **The target block after the transversal CNOT** (arXiv:2505.13587v2, Appendix *Bounding
error propagation in a single CNOT*): if `J` is local stochastic of rate `p`, the union of its
two halves, the region of the target block after the gate (`toRight_cnotReg`), is local
stochastic of rate `2 p`: a set `A` of the target block lies in it only if some split
`A = B ∪ A \ B` has `B` in the control half and `A \ B` in the target half. -/
theorem isLocalStochasticSet_toLeft_union_toRight [Finite Q] (hw0 : ∀ ω, 0 ≤ w ω)
    (hJ : IsLocalStochasticSet w J p) :
    IsLocalStochasticSet w (fun ω ↦ (J ω).toLeft ∪ (J ω).toRight) (2 * p) := by
  have := Fintype.ofFinite Q
  classical
  intro A
  have hsub : (univ.filter fun ω ↦ A ⊆ (J ω).toLeft ∪ (J ω).toRight) ⊆
      A.powerset.biUnion fun B ↦ univ.filter fun ω ↦
        B.map Function.Embedding.inl ∪ (A \ B).map Function.Embedding.inr ⊆ J ω := by
    intro ω hω
    have hA := (mem_filter.1 hω).2
    refine mem_biUnion.2 ⟨A ∩ (J ω).toLeft, mem_powerset.2 inter_subset_left,
      mem_filter.2 ⟨mem_univ _, fun x hx ↦ ?_⟩⟩
    rcases mem_union.1 hx with h | h
    · obtain ⟨q, hq, rfl⟩ := mem_map.1 h
      exact mem_toLeft.1 (mem_inter.1 hq).2
    · obtain ⟨q, hq, rfl⟩ := mem_map.1 h
      obtain ⟨hqA, hqn⟩ := mem_sdiff.1 hq
      rcases mem_union.1 (hA hqA) with h' | h'
      · exact absurd (mem_inter.2 ⟨hqA, h'⟩) hqn
      · exact mem_toRight.1 h'
  calc ∑ ω with A ⊆ (J ω).toLeft ∪ (J ω).toRight, w ω
      ≤ ∑ ω ∈ A.powerset.biUnion (fun B ↦ univ.filter fun ω ↦
          B.map Function.Embedding.inl ∪ (A \ B).map Function.Embedding.inr ⊆ J ω), w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ B ∈ A.powerset, ∑ ω with
          B.map Function.Embedding.inl ∪ (A \ B).map Function.Embedding.inr ⊆ J ω, w ω :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ _B ∈ A.powerset, p ^ #A := sum_le_sum fun B hB ↦
        (hJ _).trans_eq (by rw [card_map_inl_union_map_inr (mem_powerset.1 hB)])
    _ = (2 * p) ^ #A := by
        rw [sum_const, card_powerset, nsmul_eq_mul, mul_pow]
        push_cast
        ring

omit [Fintype Q] in
/-- **Local stochastic errors through one transversal CNOT** (arXiv:2505.13587v2, Appendix
*Bounding error propagation in a single CNOT*, the propagation of the errors of the two blocks).
Let the bit flips `a` of the control block and `b` of the target block be supported in the two
halves of a random region `J` of the two blocks, local stochastic of rate `p ≥ 0` (on one
probability space, no independence assumed). After `transversalCNOT`, the control block is
supported in `J.toLeft`, of rate `p`; the target block in `J.toLeft ∪ J.toRight`, of rate
`2 p`; and the two together in `cnotReg J`, of rate `2 √p`. -/
theorem isLocalStochastic_transversalCNOT [Finite Q] (hw0 : ∀ ω, 0 ≤ w ω)
    (hJ : IsLocalStochasticSet w J p) (hp : 0 ≤ p) {a b : Ω → Q → F2}
    (ha : ∀ ω q, a ω q ≠ 0 → Sum.inl q ∈ J ω) (hb : ∀ ω q, b ω q ≠ 0 → Sum.inr q ∈ J ω) :
    (∀ ω q, (transversalCNOT (a ω, b ω)).1 q ≠ 0 → q ∈ (J ω).toLeft) ∧
    (∀ ω q, (transversalCNOT (a ω, b ω)).2 q ≠ 0 → q ∈ (J ω).toLeft ∪ (J ω).toRight) ∧
    IsLocalStochasticSet w (fun ω ↦ (J ω).toLeft) p ∧
    IsLocalStochasticSet w (fun ω ↦ (J ω).toLeft ∪ (J ω).toRight) (2 * p) ∧
    IsLocalStochasticSet w (fun ω ↦ cnotReg (J ω)) (2 * Real.sqrt p) := by
  have := Fintype.ofFinite Q
  refine ⟨fun ω q hq ↦ ?_, fun ω q hq ↦ ?_, isLocalStochasticSet_toLeft hw0 hJ,
    isLocalStochasticSet_toLeft_union_toRight hw0 hJ, isLocalStochasticSet_cnotReg hw0 hJ hp⟩
  · rw [← toLeft_cnotReg]
    exact mem_toLeft.2 ((transversalCNOT_supported (ha ω) (hb ω)).1 q hq)
  · rw [← toRight_cnotReg]
    exact mem_toRight.2 ((transversalCNOT_supported (ha ω) (hb ω)).2 q hq)

end CNOT

/-! ## The connected-cover count -/

section ClusterCover

variable {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]

omit [Fintype β] in
/-- **One cover: at least half of the stabilizer is faulty.** If the faults `E` are local
stochastic of rate `p`, `4 p ≤ r³` with `0 ≤ r ≤ 1`, and `2 |K| ≤ 3 |s|`, then the probability
that at least half of `s` is faulty is at most `r ^ |K|` (arXiv:2505.13587v2, proof of
`thm:local_stochastic`, the second and third inequalities: `p^{|s|/2} 2^{|s|} ≤
p^{|K|/3} 2^{2|K|/3}`). -/
theorem sum_halfFaulty_le {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {E : Ω → Finset β} {p r : ℝ}
    (hE : IsLocalStochasticSet w E p) (hp0 : 0 ≤ p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hpr : 4 * p ≤ r ^ 3) (K s : Finset β) (hsK : 2 * #K ≤ 3 * #s) :
    ∑ ω with #s ≤ 2 * #(s ∩ E ω), w ω ≤ r ^ #K := by
  classical
  have hp1 : p ≤ 1 := by nlinarith [pow_le_one₀ hr0 hr1 (n := 3)]
  set 𝔅 := s.powerset.filter fun B ↦ #s ≤ 2 * #B with h𝔅
  have hsub : (univ.filter fun ω ↦ #s ≤ 2 * #(s ∩ E ω)) ⊆
      𝔅.biUnion fun B ↦ univ.filter fun ω ↦ B ⊆ E ω := by
    intro ω hω
    exact mem_biUnion.2 ⟨s ∩ E ω, mem_filter.2 ⟨mem_powerset.2 inter_subset_left,
      (mem_filter.1 hω).2⟩, mem_filter.2 ⟨mem_univ _, inter_subset_right⟩⟩
  have h2 : (0 : ℝ) < 2 ^ #s := by positivity
  have hB : ∀ B ∈ 𝔅, p ^ #B ≤ r ^ #K / 2 ^ #s := by
    intro B hB
    have hBs := (mem_filter.1 hB).2
    rw [le_div_iff₀ h2, mul_comm]
    have h6 : (2 ^ #s * p ^ #B) ^ 6 ≤ (r ^ #K) ^ 6 := by
      calc (2 ^ #s * p ^ #B) ^ 6 = 64 ^ #s * p ^ (6 * #B) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm #s 6, mul_comm #B 6, pow_mul]
            norm_num
        _ ≤ 64 ^ #s * p ^ (3 * #s) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 (by omega)) (by positivity)
        _ = (4 * p) ^ (3 * #s) := by
            rw [mul_pow, pow_mul 4 3, show (4 : ℝ) ^ 3 = 64 by norm_num]
        _ ≤ (r ^ 3) ^ (3 * #s) := by gcongr
        _ = r ^ (9 * #s) := by rw [← pow_mul]; ring_nf
        _ ≤ r ^ (6 * #K) := pow_le_pow_of_le_one hr0 hr1 (by omega)
        _ = (r ^ #K) ^ 6 := by rw [← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h6
  calc ∑ ω with #s ≤ 2 * #(s ∩ E ω), w ω
      ≤ ∑ ω ∈ 𝔅.biUnion (fun B ↦ univ.filter fun ω ↦ B ⊆ E ω), w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ B ∈ 𝔅, ∑ ω with B ⊆ E ω, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ B ∈ 𝔅, p ^ #B := sum_le_sum fun B _ ↦ hE B
    _ ≤ ∑ _B ∈ 𝔅, r ^ #K / 2 ^ #s := sum_le_sum hB
    _ ≤ ∑ _B ∈ s.powerset, r ^ #K / 2 ^ #s :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = r ^ #K := by
        rw [sum_const, card_powerset, nsmul_eq_mul]
        push_cast
        field_simp

/-- **The geometric tail of the cover count** (arXiv:2505.13587v2, proof of
`thm:local_stochastic`, the last two lines): if `0 ≤ z`, `0 ≤ r` and `2 e z r ≤ 1`, then
`∑_{3w ≤ ℓ < N} e^{w-1} (e z)^{ℓ-w} r^ℓ ≤ (e³ z² r³)^w`. -/
theorem sum_Ico_clusterCover_le (w N : ℕ) {z r : ℝ} (hz : 0 ≤ z) (hr0 : 0 ≤ r)
    (hr : 2 * Real.exp 1 * z * r ≤ 1) :
    ∑ ℓ ∈ Ico (3 * w) N, Real.exp ((w : ℝ) - 1) * (Real.exp 1 * z) ^ (ℓ - w) * r ^ ℓ ≤
      (Real.exp 1 ^ 3 * z ^ 2 * r ^ 3) ^ w := by
  set E := Real.exp 1 with hE
  have hE2 : (2 : ℝ) ≤ E := by rw [hE]; linarith [Real.add_one_le_exp (1 : ℝ)]
  set x := E * z * r with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx]; linarith
  have hterm : ∀ ℓ ∈ Ico (3 * w) N,
      Real.exp ((w : ℝ) - 1) * (E * z) ^ (ℓ - w) * r ^ ℓ =
        Real.exp ((w : ℝ) - 1) * r ^ w * x ^ (ℓ - w) := by
    intro ℓ hℓ
    obtain ⟨k, rfl⟩ : ∃ k, ℓ = w + k := ⟨ℓ - w, by have := (mem_Ico.1 hℓ).1; omega⟩
    rw [Nat.add_sub_cancel_left, hx, pow_add, mul_pow, mul_pow]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_Ico_eq_sum_range]
  have hshift : ∀ k ∈ range (N - 3 * w), x ^ (3 * w + k - w) = x ^ (2 * w) * x ^ k := by
    intro k _
    rw [← pow_add]
    congr 1
    omega
  rw [sum_congr rfl hshift, ← mul_sum]
  have hgeom : ∑ k ∈ range (N - 3 * w), x ^ k ≤ 2 := by
    rw [range_eq_Ico]
    refine (geom_sum_Ico_le_of_lt_one hx0 (by linarith)).trans ?_
    rw [pow_zero, div_le_iff₀ (by linarith)]
    linarith
  have hexp : Real.exp ((w : ℝ) - 1) = E ^ w / E := by
    rw [Real.exp_sub, hE, ← Real.exp_natCast_mul, mul_one]
  have hkey : E ^ w * r ^ w * x ^ (2 * w) = (E ^ 3 * z ^ 2 * r ^ 3) ^ w := by
    rw [pow_mul, ← mul_pow, ← mul_pow, hx]
    ring
  have hEpos : 0 < E := by linarith
  have hA : 0 ≤ (E ^ 3 * z ^ 2 * r ^ 3) ^ w := by positivity
  rw [hexp]
  calc E ^ w / E * r ^ w * (x ^ (2 * w) * ∑ k ∈ range (N - 3 * w), x ^ k)
      ≤ E ^ w / E * r ^ w * (x ^ (2 * w) * 2) := by gcongr
    _ = 2 / E * (E ^ w * r ^ w * x ^ (2 * w)) := by field_simp
    _ = 2 / E * (E ^ 3 * z ^ 2 * r ^ 3) ^ w := by rw [hkey]
    _ ≤ 1 * (E ^ 3 * z ^ 2 * r ^ 3) ^ w := by
        gcongr
        rw [div_le_one hEpos]
        exact hE2
    _ = (E ^ 3 * z ^ 2 * r ^ 3) ^ w := one_mul _

/-- **Propagated errors through one CNOT are local stochastic: the connected-cover count**
(arXiv:2505.13587v2, Appendix *Bounding error propagation in a single CNOT*, proof of
`thm:local_stochastic`). Let `Γ` be a graph of degree at most `z ≥ 1` (the syndrome adjacency
graph `H` of the first decoding subgraph with the time slice of the target block attached),
`F` a set of vertices (the fault locations of the first block), `E` a random fault set that is
local stochastic of rate `p ≥ 0`, and `P` a random set disjoint from `F` (the propagated error,
in the target slice). Suppose that for every nonempty `A ⊆ P ω` there is a cluster cover `K` of
`A` in `Γ` (every component of `K` meets `A`) with `2 |K| ≤ 3 |K ∩ F|` (the stabilizer
`s = K ∩ F` has `|s| ≥ (2/3) |K|`) and `|K ∩ F| ≤ 2 |K ∩ F ∩ E ω|` (at least half of `s` is
faulty). If `0 ≤ r`, `4 p ≤ r³` and `2 e z r ≤ 1`, then `P` is local stochastic of rate
`e³ z² r³`.

The local fix and the scope restriction of the module docstring apply. -/
theorem isLocalStochasticSet_of_clusterCover (Γ : SimpleGraph β) [DecidableRel Γ.Adj] {z : ℕ}
    (hz : ∀ v, #(Γ.neighborFinset v) ≤ z) (hz1 : 1 ≤ z) (F : Finset β) {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {E P : Ω → Finset β} {p r : ℝ}
    (hE : IsLocalStochasticSet w E p) (hp0 : 0 ≤ p) (hr0 : 0 ≤ r) (hpr : 4 * p ≤ r ^ 3)
    (hr : 2 * Real.exp 1 * z * r ≤ 1) (hPF : ∀ ω, Disjoint (P ω) F)
    (hcover : ∀ ω A, A ⊆ P ω → A.Nonempty → ∃ K, Γ.IsClusterCover A K ∧
      2 * #K ≤ 3 * #(K ∩ F) ∧ #(K ∩ F) ≤ 2 * #(K ∩ F ∩ E ω)) :
    IsLocalStochasticSet w P (Real.exp 1 ^ 3 * z ^ 2 * r ^ 3) := by
  classical
  intro A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [hw1]
  have hE2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hz1' : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  have h4 : (4 : ℝ) ≤ 2 * Real.exp 1 * z := by nlinarith
  have hr1 : r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h4 hr0]
  set 𝒦 : Finset (Finset β) := univ.filter fun K ↦
    Γ.IsClusterCover A K ∧ 3 * #A ≤ #K ∧ 2 * #K ≤ 3 * #(K ∩ F) with h𝒦
  have hsub : (univ.filter fun ω ↦ A ⊆ P ω) ⊆
      𝒦.biUnion fun K ↦ univ.filter fun ω ↦ #(K ∩ F) ≤ 2 * #(K ∩ F ∩ E ω) := by
    intro ω hω
    have hAP := (mem_filter.1 hω).2
    obtain ⟨K, hK, hKF, hKE⟩ := hcover ω A hAP hA
    have hAF : A ⊆ K \ F := fun a ha ↦
      mem_sdiff.2 ⟨hK.subset ha, disjoint_left.1 (hPF ω) (hAP ha)⟩
    have h1 := card_le_card hAF
    have h2 := card_sdiff_add_card_inter K F
    exact mem_biUnion.2 ⟨K, mem_filter.2 ⟨mem_univ _, hK, by omega, hKF⟩,
      mem_filter.2 ⟨mem_univ _, hKE⟩⟩
  have hmaps : ∀ K ∈ 𝒦, #K ∈ Ico (3 * #A) (Fintype.card β + 1) := fun K hK ↦
    mem_Ico.2 ⟨(mem_filter.1 hK).2.2.1, Nat.lt_succ_of_le (card_le_univ K)⟩
  have hcount : ∀ ℓ ∈ Ico (3 * #A) (Fintype.card β + 1),
      ∑ K ∈ 𝒦 with #K = ℓ, r ^ #K ≤
        Real.exp ((#A : ℝ) - 1) * (Real.exp 1 * z) ^ (ℓ - #A) * r ^ ℓ := by
    intro ℓ _
    rw [sum_congr rfl fun K hK ↦ by rw [(mem_filter.1 hK).2], sum_const, nsmul_eq_mul]
    gcongr
    refine le_trans ?_ (Γ.card_clusterCover_le hz A hA ℓ)
    have hsub' : (𝒦.filter fun K ↦ #K = ℓ) ⊆
        univ.filter fun S : Finset β ↦ #S = ℓ ∧ Γ.IsClusterCover A S := by
      intro K hK
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hK).2, (mem_filter.1 (mem_filter.1 hK).1).2.1⟩
    exact_mod_cast card_le_card hsub'
  calc ∑ ω with A ⊆ P ω, w ω
      ≤ ∑ ω ∈ 𝒦.biUnion (fun K ↦ univ.filter fun ω ↦ #(K ∩ F) ≤ 2 * #(K ∩ F ∩ E ω)), w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ K ∈ 𝒦, ∑ ω with #(K ∩ F) ≤ 2 * #(K ∩ F ∩ E ω), w ω :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ K ∈ 𝒦, r ^ #K := sum_le_sum fun K hK ↦
        sum_halfFaulty_le hw0 hE hp0 hr0 hr1 hpr K (K ∩ F) (mem_filter.1 hK).2.2.2
    _ = ∑ ℓ ∈ Ico (3 * #A) (Fintype.card β + 1), ∑ K ∈ 𝒦 with #K = ℓ, r ^ #K :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ ℓ ∈ Ico (3 * #A) (Fintype.card β + 1),
          Real.exp ((#A : ℝ) - 1) * (Real.exp 1 * z) ^ (ℓ - #A) * r ^ ℓ := sum_le_sum hcount
    _ ≤ (Real.exp 1 ^ 3 * z ^ 2 * r ^ 3) ^ #A :=
        sum_Ico_clusterCover_le _ _ (by positivity) hr0 hr

/-- **Theorem `thm:local_stochastic` at the paper's rate** (arXiv:2505.13587v2, Appendix
*Bounding error propagation in a single CNOT*). Under the hypotheses of
`isLocalStochasticSet_of_clusterCover` with `32 e³ z³ p ≤ 1` (that is, `p ≤ p₀ / (8 z)` for the
paper's `p₀ = 1 / (4 e³ z²)`), the propagated error `P` is local stochastic of rate
`4 e³ z² p = p / p₀`.

The local fix and the scope restriction of the module docstring apply. -/
theorem isLocalStochasticSet_of_clusterCover_rate (Γ : SimpleGraph β) [DecidableRel Γ.Adj]
    {z : ℕ} (hz : ∀ v, #(Γ.neighborFinset v) ≤ z) (hz1 : 1 ≤ z) (F : Finset β) {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {E P : Ω → Finset β} {p : ℝ}
    (hE : IsLocalStochasticSet w E p) (hp0 : 0 ≤ p)
    (hp : 32 * Real.exp 1 ^ 3 * z ^ 3 * p ≤ 1) (hPF : ∀ ω, Disjoint (P ω) F)
    (hcover : ∀ ω A, A ⊆ P ω → A.Nonempty → ∃ K, Γ.IsClusterCover A K ∧
      2 * #K ≤ 3 * #(K ∩ F) ∧ #(K ∩ F) ≤ 2 * #(K ∩ F ∩ E ω)) :
    IsLocalStochasticSet w P (4 * Real.exp 1 ^ 3 * z ^ 2 * p) := by
  set r : ℝ := (4 * p) ^ ((1 : ℝ) / 3) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr3 : r ^ 3 = 4 * p := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hrz : 2 * Real.exp 1 * z * r ≤ 1 := by
    have h3 : (2 * Real.exp 1 * z * r) ^ 3 ≤ 1 := by
      rw [mul_pow, hr3]
      nlinarith
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h3
  have h := isLocalStochasticSet_of_clusterCover Γ hz hz1 F hw0 hw1 hE hp0 hr0 hr3.ge hrz hPF
    hcover
  rw [hr3] at h
  convert h using 1
  ring

end ClusterCover

/-! ## The first decoding subgraph with the target slice attached -/

section Join

variable {β₁ β₀ : Type*}

/-- **The syndrome adjacency graph `H` of the first decoding subgraph with a time slice of the
target block attached** (arXiv:2505.13587v2, proof of `thm:local_stochastic`): the graph `Γ₁` on
the fault locations of the first decoding subgraph, the graph `Γ₀` on the qubit errors of one
time slice of the target block (the graph `H₀`), and an edge between a qubit `q` of the slice
and a fault `b` of the first block when `att q b` (the measurement errors of the first block at
`t = -1/2` adjacent to `q`). -/
def joinGraph (Γ₁ : SimpleGraph β₁) (Γ₀ : SimpleGraph β₀) (att : β₀ → β₁ → Prop) :
    SimpleGraph (β₁ ⊕ β₀) where
  Adj
    | Sum.inl a, Sum.inl b => Γ₁.Adj a b
    | Sum.inr a, Sum.inr b => Γ₀.Adj a b
    | Sum.inl b, Sum.inr q => att q b
    | Sum.inr q, Sum.inl b => att q b
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact SimpleGraph.Adj.symm (G := Γ₁) h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm (G := Γ₀) h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl a => exact Γ₁.loopless.irrefl a h
    | inr a => exact Γ₀.loopless.irrefl a h⟩

instance (Γ₁ : SimpleGraph β₁) (Γ₀ : SimpleGraph β₀) (att : β₀ → β₁ → Prop)
    [DecidableRel Γ₁.Adj] [DecidableRel Γ₀.Adj] [∀ q b, Decidable (att q b)] :
    DecidableRel (joinGraph Γ₁ Γ₀ att).Adj
  | Sum.inl a, Sum.inl b => inferInstanceAs (Decidable (Γ₁.Adj a b))
  | Sum.inr a, Sum.inr b => inferInstanceAs (Decidable (Γ₀.Adj a b))
  | Sum.inl b, Sum.inr q => inferInstanceAs (Decidable (att q b))
  | Sum.inr q, Sum.inl b => inferInstanceAs (Decidable (att q b))

variable [Fintype β₁] [Fintype β₀] [DecidableEq β₁] [DecidableEq β₀]
  {Γ₁ : SimpleGraph β₁} {Γ₀ : SimpleGraph β₀} {att : β₀ → β₁ → Prop}
  [DecidableRel Γ₁.Adj] [DecidableRel Γ₀.Adj] [∀ q b, Decidable (att q b)]

omit [DecidableEq β₁] [DecidableEq β₀] in
/-- **Degree of the joined graph.** If `Γ₁` has degree at most `z₁`, `Γ₀` at most `z₀`, every
qubit of the slice is attached to at most `a` faults and every fault to at most `c` qubits, then
every vertex of `joinGraph Γ₁ Γ₀ att` has degree at most `z` whenever `z₁ + c ≤ z` and
`z₀ + a ≤ z` (in the paper `a = 2`). -/
theorem card_neighborFinset_joinGraph_le {z₁ z₀ a c z : ℕ}
    (hz₁ : ∀ b, #(Γ₁.neighborFinset b) ≤ z₁) (hz₀ : ∀ q, #(Γ₀.neighborFinset q) ≤ z₀)
    (ha : ∀ q, #(univ.filter (att q)) ≤ a) (hc : ∀ b, #(univ.filter (att · b)) ≤ c)
    (h₁ : z₁ + c ≤ z) (h₀ : z₀ + a ≤ z) (v : β₁ ⊕ β₀) :
    #((joinGraph Γ₁ Γ₀ att).neighborFinset v) ≤ z := by
  classical
  rw [SimpleGraph.neighborFinset_eq_filter]
  cases v with
  | inl b =>
    have hsub : (univ.filter ((joinGraph Γ₁ Γ₀ att).Adj (Sum.inl b))) ⊆
        (Γ₁.neighborFinset b).map Function.Embedding.inl ∪
          (univ.filter (att · b)).map Function.Embedding.inr := by
      intro x hx
      have hx' := (mem_filter.1 hx).2
      cases x with
      | inl b' => exact mem_union_left _ (mem_map_of_mem _
          ((Γ₁.mem_neighborFinset _ _).2 hx'))
      | inr q => exact mem_union_right _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hx'⟩))
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ z₁ + c := by rw [card_map, card_map]; exact add_le_add (hz₁ b) (hc b)
      _ ≤ z := h₁
  | inr q =>
    have hsub : (univ.filter ((joinGraph Γ₁ Γ₀ att).Adj (Sum.inr q))) ⊆
        (Γ₀.neighborFinset q).map Function.Embedding.inr ∪
          (univ.filter (att q)).map Function.Embedding.inl := by
      intro x hx
      have hx' := (mem_filter.1 hx).2
      cases x with
      | inl b => exact mem_union_right _ (mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hx'⟩))
      | inr q' => exact mem_union_left _ (mem_map_of_mem _
          ((Γ₀.mem_neighborFinset _ _).2 hx'))
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ z₀ + a := by rw [card_map, card_map]; exact add_le_add (hz₀ q) (ha q)
      _ ≤ z := h₀

/-- The faults of the first block lying in a set of vertices of the joined graph. -/
def firstPart (K : Finset (β₁ ⊕ β₀)) : Finset β₁ := univ.filter fun b ↦ Sum.inl b ∈ K

omit [Fintype β₀] in
theorem inter_map_inl_eq (K : Finset (β₁ ⊕ β₀)) (S : Finset β₁) :
    K ∩ S.map Function.Embedding.inl = (firstPart K ∩ S).map Function.Embedding.inl := by
  ext x
  cases x <;> simp [firstPart, and_comm]

/-- **Theorem `thm:local_stochastic` on the joined graph** (arXiv:2505.13587v2, Appendix
*Bounding error propagation in a single CNOT*). Let `Γ₁` (the syndrome adjacency graph of the
first decoding subgraph, degree at most `z₁`) and `Γ₀` (the syndrome adjacency graph of a time
slice of the target block, degree at most `z₀`) be joined by `att` (every qubit of the slice
attached to at most `a` faults of the first block at `t = -1/2`, every fault to at most `c`
qubits), and let `z ≥ 1` with `z₁ + c ≤ z`, `z₀ + a ≤ z`. Let the faults `E` of the first block
be local stochastic of rate `p ≥ 0` with `32 e³ z³ p ≤ 1`, and let `P` be the propagated error,
a random set of qubits of the slice, such that every nonempty `A ⊆ P ω` has a connected cover
`K` in the joined graph whose part `s` in the first block has `2 |K| ≤ 3 |s|` and
`|s| ≤ 2 |s ∩ E ω|`. Then `P` is local stochastic of rate `4 e³ z² p = p / p₀`.

The local fix and the scope restriction of the module docstring apply. -/
theorem isLocalStochasticSet_propagated {Ω : Type*} [Fintype Ω] {z₁ z₀ a c z : ℕ}
    (hz₁ : ∀ b, #(Γ₁.neighborFinset b) ≤ z₁) (hz₀ : ∀ q, #(Γ₀.neighborFinset q) ≤ z₀)
    (ha : ∀ q, #(univ.filter (att q)) ≤ a) (hc : ∀ b, #(univ.filter (att · b)) ≤ c)
    (h₁ : z₁ + c ≤ z) (h₀ : z₀ + a ≤ z) (hz1 : 1 ≤ z) {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) {E : Ω → Finset β₁} {P : Ω → Finset β₀} {p : ℝ}
    (hE : IsLocalStochasticSet w E p) (hp0 : 0 ≤ p) (hp : 32 * Real.exp 1 ^ 3 * z ^ 3 * p ≤ 1)
    (hcover : ∀ ω A, A ⊆ P ω → A.Nonempty → ∃ K,
      (joinGraph Γ₁ Γ₀ att).IsClusterCover (A.map Function.Embedding.inr) K ∧
      2 * #K ≤ 3 * #(firstPart K) ∧ #(firstPart K) ≤ 2 * #(firstPart K ∩ E ω)) :
    IsLocalStochasticSet w P (4 * Real.exp 1 ^ 3 * z ^ 2 * p) := by
  set F : Finset (β₁ ⊕ β₀) := univ.map Function.Embedding.inl with hF
  have hE' := IsLocalStochasticSet.map hw0 hE hp0 (Function.Embedding.inl : β₁ ↪ β₁ ⊕ β₀)
  have hPF : ∀ ω, Disjoint ((P ω).map Function.Embedding.inr) F := fun ω ↦ by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨q, -, rfl⟩ := mem_map.1 hx
    obtain ⟨b, -, hb⟩ := mem_map.1 hx'
    exact Sum.inl_ne_inr hb
  have hcover' : ∀ ω A', A' ⊆ (P ω).map Function.Embedding.inr → A'.Nonempty → ∃ K,
      (joinGraph Γ₁ Γ₀ att).IsClusterCover A' K ∧ 2 * #K ≤ 3 * #(K ∩ F) ∧
        #(K ∩ F) ≤ 2 * #(K ∩ F ∩ (E ω).map Function.Embedding.inl) := by
    intro ω A' hA' hne
    set A : Finset β₀ := univ.filter fun q ↦ Sum.inr q ∈ A' with hA
    have hAA : A.map Function.Embedding.inr = A' := by
      ext x
      constructor
      · intro hx
        obtain ⟨q, hq, rfl⟩ := mem_map.1 hx
        exact (mem_filter.1 hq).2
      · intro hx
        obtain ⟨q, -, rfl⟩ := mem_map.1 (hA' hx)
        exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩)
    have hAP : A ⊆ P ω := fun q hq ↦ by
      obtain ⟨q', hq', hqq'⟩ := mem_map.1 (hA' (mem_filter.1 hq).2)
      rw [← Function.Embedding.injective _ hqq']
      exact hq'
    have hAne : A.Nonempty := by
      rw [← hAA] at hne
      exact (map_nonempty).1 hne
    obtain ⟨K, hK, h2, h3⟩ := hcover ω A hAP hAne
    rw [hAA] at hK
    have hKF : K ∩ F = (firstPart K).map Function.Embedding.inl := by
      rw [hF, inter_map_inl_eq, inter_univ]
    have hKFE : K ∩ F ∩ (E ω).map Function.Embedding.inl =
        (firstPart K ∩ E ω).map Function.Embedding.inl := by
      rw [inter_assoc, hF, ← map_inter, univ_inter, inter_map_inl_eq]
    refine ⟨K, hK, ?_, ?_⟩
    · rw [hKF, card_map]
      exact h2
    · rw [hKFE, hKF, card_map, card_map]
      exact h3
  have h := isLocalStochasticSet_of_clusterCover_rate (joinGraph Γ₁ Γ₀ att)
    (card_neighborFinset_joinGraph_le hz₁ hz₀ ha hc h₁ h₀) hz1 F hw0 hw1 hE' hp0 hp hPF
    hcover'
  have h' := h.comap hw0 Function.Embedding.inr
  have heq : ∀ ω, (univ.filter fun q ↦ Function.Embedding.inr q ∈
      (P ω).map (Function.Embedding.inr : β₀ ↪ β₁ ⊕ β₀)) = P ω := fun ω ↦ by
    ext q
    simp
  simp only [heq] at h'
  exact h'

end Join

end AFT.OneCNOT
