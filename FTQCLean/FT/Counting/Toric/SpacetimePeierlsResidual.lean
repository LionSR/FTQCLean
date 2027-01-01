/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.Circuit
import FTQCLean.FT.Threshold.Reduction.PeierlsDeltaReduction

/-!
# Multi-round noisy-syndrome spacetime residual bounds and δ-reduction (Gottesman Theorem 4)

This module proves the **multi-round noisy-syndrome residual error theorem** (the second half of
Theorem 4 of D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, lines 214–335, closing the spacetime gap noted in
`docs/paper-gaps/gottesman14_theorem3_residual.tex` and `docs/coverage/constant_overhead.md`
for `U12` / `U16`), in both the phenomenological and circuit-level extraction models, and bridges
it directly into Tamiya–Koashi–Yamasaki's partial circuit `δ`-reducibility calculus
(`FTQCLean.FT.Threshold.Reduction.DeltaReduction`).

## Overview of the proof

Consider `T ≥ 1` rounds of noisy syndrome extraction of a binary distance problem `P = (H, L)`
(`P.DistGE d`, checks of weight `≤ r`, data degree `≤ c`, spacetime adjacency degree
`Δ' = (r + 1) * max c 2`) with **open final boundary** (no destructive final readout; the data
qubits exit live into the next computation step):

1. **Open-boundary spacetime problem (`openSpacetime P T`)**:
   Bits are `OpenBit Q C T := (Q × Fin T) ⊕ (C × Fin T)` (round-`t` data flips and syndrome flips).
   Summing the `T` detector equations of check `j` cancels every interior syndrome flip in pairs
   and leaves only the final-round syndrome flip:
   `∑ t : Fin T, (openStH H T *ᵥ g) (j, t) = (H *ᵥ totalOpenData g) j + g (.inr (j, ⟨T - 1, _⟩))`.
2. **Stabilizer + final-boundary decomposition**:
   For any consistent decoder `dec` on `openSpacetime P T`, let `res = f + dec (openStH H T *ᵥ f)`.
   Partition the connected components of `F2.support res` in `(openSpacetime P T).adjGraph` into
   interior components (disjoint from the final syndrome layer `t = T - 1`) and final-boundary
   components (containing at least one `.inr (j, T - 1)`).
   * Whenever no interior component has size `≥ d` (`¬ interiorLargeEvent`), every interior
     component projects to a codeword of `ker H` of weight `< d`, hence a trivial logical
     (`L *ᵥ s = 0`, a code stabilizer). Thus `totalOpenData res = s + r_fin` where `s` is a
     stabilizer (`H *ᵥ s = 0 ∧ L *ᵥ s = 0`) and `F2.support r_fin ⊆ finalBoundaryQubits`.
   * Under local stochastic noise of rate `p` with `2 e Δ' √p < 1`, any cluster-halving (in
     particular minimum-weight) decoder satisfies the Peierls bound on the interior failure event
     `Pr[interiorLargeEvent] ≤ (T (|Q| + |C|) / (e Δ')) * (2 e Δ' √p)^d / (1 - 2 e Δ' √p)`.
3. **Time-uniform final-boundary local stochasticity (`O(√p)`, independent of `T`)**:
   Every edge of `(openSpacetime P T).adjGraph` changes time by at most `1`, so any connected
   cluster of size `s` containing `.inl (q, t)` and touching the final slice `t = T - 1` satisfies
   `T - 1 - t < s`, leaving at most `s` choices for `t` and at most `s (e Δ')^{s - 1}` clusters.
   Chernoff tilting `2 √p = λ β` (`λ = 2 e Δ' √p / θ ≤ 1`, `β = θ / (e Δ')`) plus `Finset.prod_sum`
   and `Finset.prod_one_add` yields an **unconditional** `IsLocalStochastic` bound on
   `finalBoundaryQubits` at per-qubit rate `(2 e Δ' / θ + 2 / (1 - θ)²) √p` — completely
   independent of the number of rounds `T`. At `θ = 1 / 2` (`4 e Δ' √p ≤ 1`) this simplifies to
   `spacetimeResRate Δ' p = (4 e Δ' + 8) √p`, achieving Gottesman's `≤ p₀ / 3` target whenever
   `p ≤ (p₀ / (3 (4 e Δ' + 8)))²`.
4. **Unconditional `δ`-reduction and circuit-level extraction**:
   Packages both the phenomenological `T`-round noisy extraction and the explicit bounded-depth
   CNOT extraction circuit `OpenExtLoc Q C S T` (at induced rate `extRate r c S p`) as
   `DeltaReduction` / `DeltaReduces` morphisms (`U12 spacetime → U16`), composable with any
   surrounding circuit under arbitrarily correlated joint local stochastic noise and across
   `N`-block parallel stages (`DeltaReduces.extend`, `DeltaReduces.piReduce`).

## References

* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 4 & Section 4.
* S. Tamiya, M. Koashi, and H. Yamasaki, *Polylog-time- and constant-space-overhead
  fault-tolerant quantum computation with quantum low-density parity-check codes*,
  `arXiv:2411.03683v2`, Appendix A (Definitions 12–13, Lemmas 14–15).
-/

open Finset Matrix SimpleGraph ConstantOverheadCircuit

/-! ### Part 1: Time-layered graph boundary-cluster local-stochastic theorem -/

namespace SpacetimePeierls

/-- Elementary finite-sum bound `∑_{k < N} (k + 1) x^k ≤ 1 / (1 - x)²` for `0 ≤ x < 1`. -/
theorem sum_succ_mul_pow_le_inv_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) * x ^ k ≤ 1 / (1 - x) ^ 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hident : ∀ n : ℕ,
      (1 - x) ^ 2 * (∑ k ∈ range n, ((k + 1 : ℕ) : ℝ) * x ^ k) =
        1 - ((n + 1 : ℕ) : ℝ) * x ^ n + (n : ℝ) * x ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hle : (1 - x) ^ 2 * (∑ k ∈ range N, ((k + 1 : ℕ) : ℝ) * x ^ k) ≤ 1 := by
    rw [hident N]
    have hrem : 0 ≤ ((N + 1 : ℕ) : ℝ) * x ^ N - (N : ℝ) * x ^ (N + 1) := by
      have hfac : ((N + 1 : ℕ) : ℝ) * x ^ N - (N : ℝ) * x ^ (N + 1) =
          x ^ N * (1 + (N : ℝ) * (1 - x)) := by push_cast; ring
      rw [hfac]
      exact mul_nonneg (pow_nonneg hx0 N) (by positivity)
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos h1x), mul_comm]
  exact hle

/-- Single-cluster half-faulty union bound under uniform local stochastic noise `p ∈ [0, 1]`. -/
theorem prob_exists_halfFaulty_le_sum_pow {V : Type*} [Fintype V] [DecidableEq V]
    {w : Finset V → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (𝒰 : Finset (Finset V)) :
    ∑ Φ with ∃ U ∈ 𝒰, U.card ≤ 2 * (U ∩ Φ).card, w Φ ≤
      ∑ U ∈ 𝒰, (2 * Real.sqrt p) ^ U.card := by
  have hrew : (∑ Φ with ∃ U ∈ 𝒰, U.card ≤ 2 * (U ∩ Φ).card, w Φ) =
      ∑ Φ with ¬ (BadFamily.halfBad 𝒰).Avoiding Φ, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, BadFamily.not_avoiding_halfBad_iff]
  rw [hrew]
  calc ∑ Φ with ¬ (BadFamily.halfBad 𝒰).Avoiding Φ, w Φ
      ≤ (BadFamily.halfBad 𝒰).enumerator (fun _ => p) :=
        BadFamily.prob_not_avoiding_le hw (BadFamily.halfBad 𝒰)
    _ ≤ ∑ U ∈ 𝒰, BadFamily.enumerator (U.powersetCard ((U.card + 1) / 2)) (fun _ => p) :=
        BadFamily.enumerator_biUnion_le 𝒰 (fun U => U.powersetCard ((U.card + 1) / 2))
          fun _ => hp0
    _ ≤ ∑ U ∈ 𝒰, (2 * Real.sqrt p) ^ U.card := by
        refine sum_le_sum fun U _ => ?_
        have henum : BadFamily.enumerator (U.powersetCard ((U.card + 1) / 2)) (fun _ => p) =
            (U.card.choose ((U.card + 1) / 2) : ℝ) * p ^ ((U.card + 1) / 2) := by
          unfold BadFamily.enumerator
          calc ∑ S ∈ U.powersetCard ((U.card + 1) / 2), ∏ _i ∈ S, p
              = ∑ _S ∈ U.powersetCard ((U.card + 1) / 2), p ^ ((U.card + 1) / 2) :=
                sum_congr rfl fun S hS => by rw [prod_const, (mem_powersetCard.mp hS).2]
            _ = (U.card.choose ((U.card + 1) / 2) : ℝ) * p ^ ((U.card + 1) / 2) := by
                rw [sum_const, card_powersetCard, nsmul_eq_mul]
        rw [henum, mul_pow]
        have hch : (U.card.choose ((U.card + 1) / 2) : ℝ) ≤ (2 : ℝ) ^ U.card := by
          exact_mod_cast Nat.choose_le_two_pow U.card ((U.card + 1) / 2)
        have hsqrt1 : Real.sqrt p ≤ 1 := by
          simpa using Real.sqrt_le_sqrt hp1
        have hp_le : p ^ ((U.card + 1) / 2) ≤ Real.sqrt p ^ U.card := by
          have hsq : Real.sqrt p ^ (2 * ((U.card + 1) / 2)) = p ^ ((U.card + 1) / 2) := by
            rw [pow_mul, Real.sq_sqrt hp0]
          rw [← hsq]
          exact pow_le_pow_of_le_one (Real.sqrt_nonneg p) hsqrt1
            (show U.card ≤ 2 * ((U.card + 1) / 2) by omega)
        exact mul_le_mul hch hp_le (pow_nonneg hp0 _) (by positivity)

/-- On a connected finset `C` of a graph where every edge increases `timeOf` by at most `1`,
the time difference between any two vertices of `C` is at most `C.card - 1`. -/
theorem timeOf_le_add_card_sub_one_of_isConnectedFinset {V : Type*}
    {G : SimpleGraph V} {timeOf : V → ℕ}
    (htime_adj : ∀ {u v : V}, G.Adj u v → timeOf v ≤ timeOf u + 1)
    {C : Finset V} (hC : G.IsConnectedFinset C) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    timeOf v ≤ timeOf u + (C.card - 1) := by
  classical
  have hreach : (G.induce (C : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
    hC.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hwalk : ∀ {a b : {x : V // x ∈ C}} (q : (G.induce (C : Set V)).Walk a b),
      timeOf b.val ≤ timeOf a.val + q.length := by
    intro a b q
    induction q with
    | nil => simp
    | @cons x y z hadj rest ih =>
      have h1 : timeOf y.val ≤ timeOf x.val + 1 := htime_adj hadj
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hlen : p.length + 1 ≤ C.card := by
    have hnodup : p.support.Nodup := hp.support_nodup
    have hcard : p.support.toFinset.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup hnodup, SimpleGraph.Walk.length_support]
    have hsub : p.support.toFinset.image Subtype.val ⊆ C := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact y.property
    have hinj : (p.support.toFinset.image Subtype.val).card = p.support.toFinset.card :=
      card_image_of_injective _ Subtype.val_injective
    have := card_le_card hsub
    omega
  have h1 : timeOf v ≤ timeOf u + p.length := hwalk p
  omega

/-- General `θ`-parameterized residual rate for multi-round noisy-syndrome Peierls decoding:
`(2 e Δ / θ + 2 / (1 - θ)²) √p`, valid whenever `2 e Δ √p ≤ θ < 1`. -/
noncomputable def spacetimeResRateOfTheta (Δ : ℕ) (θ p : ℝ) : ℝ :=
  (2 * Real.exp 1 * (Δ : ℝ) / θ + 2 / (1 - θ) ^ 2) * Real.sqrt p

/-- Clean `θ = 1 / 2` residual rate for multi-round noisy-syndrome Peierls decoding:
`(4 e Δ + 8) √p`, valid whenever `4 e Δ √p ≤ 1`. -/
noncomputable def spacetimeResRate (Δ : ℕ) (p : ℝ) : ℝ :=
  (4 * Real.exp 1 * (Δ : ℝ) + 8) * Real.sqrt p

theorem spacetimeResRateOfTheta_half (Δ : ℕ) (p : ℝ) :
    spacetimeResRateOfTheta Δ (1 / 2) p = spacetimeResRate Δ p := by
  unfold spacetimeResRateOfTheta spacetimeResRate
  ring

theorem spacetimeResRateOfTheta_nonneg (Δ : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (p : ℝ) :
    0 ≤ spacetimeResRateOfTheta Δ θ p := by
  unfold spacetimeResRateOfTheta
  positivity

theorem spacetimeResRate_nonneg (Δ : ℕ) (p : ℝ) : 0 ≤ spacetimeResRate Δ p := by
  unfold spacetimeResRate
  positivity

/-- Explicit Gottesman Theorem 4 threshold achieving residual error rate `≤ p₀ / 3`:
whenever `0 ≤ p₀` and `p ≤ (p₀ / (3 * (4 e Δ + 8)))²`, `spacetimeResRate Δ p ≤ p₀ / 3`. -/
theorem spacetimeResRate_le_div_three {Δ : ℕ} {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hp : p ≤ (p₀ / (3 * (4 * Real.exp 1 * (Δ : ℝ) + 8))) ^ 2) :
    spacetimeResRate Δ p ≤ p₀ / 3 := by
  unfold spacetimeResRate
  have hden : 0 < 4 * Real.exp 1 * (Δ : ℝ) + 8 := by positivity
  have hbase : 0 ≤ p₀ / (3 * (4 * Real.exp 1 * (Δ : ℝ) + 8)) := by positivity
  have hsqrt : Real.sqrt p ≤ p₀ / (3 * (4 * Real.exp 1 * (Δ : ℝ) + 8)) :=
    (Real.sqrt_le_sqrt hp).trans_eq (Real.sqrt_sq hbase)
  calc (4 * Real.exp 1 * (Δ : ℝ) + 8) * Real.sqrt p
      ≤ (4 * Real.exp 1 * (Δ : ℝ) + 8) * (p₀ / (3 * (4 * Real.exp 1 * (Δ : ℝ) + 8))) :=
        mul_le_mul_of_nonneg_left hsqrt hden.le
    _ = p₀ / 3 := by field_simp [hden.ne']

open scoped Classical in
/-- Single-qubit generating-function bound for connected sets in a bounded-degree time-layered
graph that visit qubit `q` at some time `t < T` and reach the top slice `timeOf v = T - 1`.
Completely independent of `T`! -/
theorem sum_boundaryClusters_single_le {V Q : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (timeOf : V → ℕ) (htime_adj : ∀ {u v : V}, G.Adj u v → timeOf v ≤ timeOf u + 1)
    {T : ℕ} (hT : 1 ≤ T) (lift : Q → Fin T → V)
    (htime_lift : ∀ q t, timeOf (lift q t) = t.val)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : Real.exp 1 * (Δ : ℝ) * β < 1) (q : Q) :
    ∑ C : Finset V with G.IsConnectedFinset C ∧
        (∃ t : Fin T, lift q t ∈ C) ∧ (∃ v ∈ C, timeOf v = T - 1),
        β ^ C.card ≤
      β / (1 - Real.exp 1 * (Δ : ℝ) * β) ^ 2 := by
  let ℱ : Finset (Finset V) := univ.filter fun C : Finset V =>
    G.IsConnectedFinset C ∧ (∃ t : Fin T, lift q t ∈ C) ∧ (∃ v ∈ C, timeOf v = T - 1)
  have hpos_card : ∀ C ∈ ℱ, 1 ≤ C.card := fun C hC => by
    obtain ⟨_, ⟨t, ht⟩, _⟩ := (mem_filter.mp hC).2
    exact card_pos.mpr ⟨lift q t, ht⟩
  have hcard_le_N : ∀ C ∈ ℱ, C.card ≤ Fintype.card V := fun C _ => card_le_univ C
  have hfib : (∑ C ∈ ℱ, β ^ C.card) =
      ∑ s ∈ range (Fintype.card V), (#(ℱ.filter fun C => C.card = s + 1) : ℝ) * β ^ (s + 1) := by
    rw [← sum_fiberwise_of_maps_to (g := fun C : Finset V => C.card - 1)
      (t := range (Fintype.card V)) (fun C hC => by
        rw [mem_range]
        have h1 := hpos_card C hC
        have h2 := hcard_le_N C hC
        omega)]
    refine sum_congr rfl fun s _ => ?_
    have hEq : (ℱ.filter fun C => C.card - 1 = s) = (ℱ.filter fun C => C.card = s + 1) := by
      ext C
      simp only [mem_filter]
      constructor
      · rintro ⟨hC, hsub⟩
        have h1 := hpos_card C hC
        exact ⟨hC, by omega⟩
      · rintro ⟨hC, heq⟩
        exact ⟨hC, by omega⟩
    rw [hEq]
    calc ∑ C ∈ ℱ.filter (fun C => C.card = s + 1), β ^ C.card
        = ∑ _C ∈ ℱ.filter (fun C => C.card = s + 1), β ^ (s + 1) :=
          sum_congr rfl fun C hC => by rw [(mem_filter.mp hC).2]
      _ = (#(ℱ.filter fun C => C.card = s + 1) : ℝ) * β ^ (s + 1) := by
          rw [sum_const, nsmul_eq_mul]
  have hcount : ∀ s : ℕ, (#(ℱ.filter fun C => C.card = s + 1) : ℝ) ≤
      ((s + 1 : ℕ) : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
    intro s
    let I : Finset (Fin T) := univ.filter fun t : Fin T => T ≤ t.val + (s + 1)
    have hI_card : I.card ≤ s + 1 := by
      have hinj : Set.InjOn (fun t : Fin T => T - 1 - t.val) (I : Set (Fin T)) := by
        intro t₁ _ t₂ _ hEq
        dsimp only at hEq
        have h1 := t₁.isLt
        have h2 := t₂.isLt
        exact Fin.ext (by omega)
      have hmaps : Set.MapsTo (fun t : Fin T => T - 1 - t.val)
          (I : Set (Fin T)) (range (s + 1) : Set ℕ) := by
        intro t ht
        have hcond := (mem_filter.mp ht).2
        have hlt := t.isLt
        rw [mem_coe, mem_range]
        dsimp only
        omega
      simpa using card_le_card_of_injOn _ hmaps hinj
    have hsub : ℱ.filter (fun C => C.card = s + 1) ⊆
        I.biUnion (fun t => univ.filter fun C : Finset V =>
          C.card = s + 1 ∧ lift q t ∈ C ∧ G.IsConnectedFinset C) := by
      intro C hC
      obtain ⟨hCF, hCs⟩ := mem_filter.mp hC
      obtain ⟨hconn, ⟨t, htC⟩, ⟨v, hvC, hvtop⟩⟩ := (mem_filter.mp hCF).2
      have htime_le := timeOf_le_add_card_sub_one_of_isConnectedFinset htime_adj hconn htC hvC
      rw [hvtop, htime_lift q t, hCs] at htime_le
      refine mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by omega⟩,
        mem_filter.mpr ⟨mem_univ _, hCs, htC, hconn⟩⟩
    have hcard_nat : #(ℱ.filter fun C => C.card = s + 1) ≤
        ∑ t ∈ I, #(univ.filter fun C : Finset V =>
          C.card = s + 1 ∧ lift q t ∈ C ∧ G.IsConnectedFinset C) :=
      (card_le_card hsub).trans card_biUnion_le
    calc (#(ℱ.filter fun C => C.card = s + 1) : ℝ)
        ≤ ∑ t ∈ I, (#(univ.filter fun C : Finset V =>
            C.card = s + 1 ∧ lift q t ∈ C ∧ G.IsConnectedFinset C) : ℝ) := by
          exact_mod_cast hcard_nat
      _ ≤ ∑ _t ∈ I, (Real.exp 1 * (Δ : ℝ)) ^ s := by
          refine sum_le_sum fun t _ => ?_
          simpa [Nat.add_sub_cancel] using G.card_connectedFinset_mem_le hΔ (lift q t) (s + 1)
      _ = (I.card : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ s := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((s + 1 : ℕ) : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
          have hΔpos : (0 : ℝ) ≤ (Real.exp 1 * (Δ : ℝ)) ^ s := by positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI_card) hΔpos
  change ∑ C ∈ ℱ, β ^ C.card ≤ _
  rw [hfib]
  calc ∑ s ∈ range (Fintype.card V), (#(ℱ.filter fun C => C.card = s + 1) : ℝ) * β ^ (s + 1)
      ≤ ∑ s ∈ range (Fintype.card V),
          (((s + 1 : ℕ) : ℝ) * (Real.exp 1 * (Δ : ℝ)) ^ s) * β ^ (s + 1) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hcount s) (pow_nonneg hβ0 _)
    _ = β * ∑ s ∈ range (Fintype.card V),
          ((s + 1 : ℕ) : ℝ) * (Real.exp 1 * (Δ : ℝ) * β) ^ s := by
        rw [mul_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [pow_succ, mul_pow]
        ring
    _ ≤ β * (1 / (1 - Real.exp 1 * (Δ : ℝ) * β) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_succ_mul_pow_le_inv_sq (by positivity) hβ1 (Fintype.card V)) hβ0
    _ = β / (1 - Real.exp 1 * (Δ : ℝ) * β) ^ 2 := by ring

open scoped Classical in
/-- Helper factorization lemma for `prob_exists_boundaryClusters_le_of_theta`:
summing `β ^ U.card` over disjoint unions `U` drawn from `(ℱ q)_{q ∈ S}` is bounded by
`∏ q ∈ S, (1 + ∑ C ∈ ℱ q, β ^ C.card)`. -/
private theorem sum_disjointUnion_pow_le_prod_one_add {V Q : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Q] (S : Finset Q) (ℱ : Q → Finset (Finset V)) {β : ℝ} (hβ0 : 0 ≤ β) :
    let Pairs : Finset (Σ R : Finset Q, ∀ q : Q, q ∈ R → Finset V) :=
      S.powerset.sigma fun R => R.pi ℱ
    let unionOf : (Σ R : Finset Q, ∀ q : Q, q ∈ R → Finset V) → Finset V :=
      fun p => p.1.attach.biUnion fun q => p.2 q.val q.property
    let 𝒰 : Finset (Finset V) := univ.filter fun U : Finset V =>
      S.card ≤ U.card ∧
      ∃ p ∈ Pairs,
        (∀ q₁ (h₁ : q₁ ∈ p.1) q₂ (h₂ : q₂ ∈ p.1), q₁ ≠ q₂ → Disjoint (p.2 q₁ h₁) (p.2 q₂ h₂)) ∧
        unionOf p = U
    ∑ U ∈ 𝒰, β ^ U.card ≤ ∏ q ∈ S, (1 + ∑ C ∈ ℱ q, β ^ C.card) := by
  intro Pairs unionOf 𝒰
  have hsec_ex : ∀ U ∈ 𝒰, ∃ p ∈ Pairs,
      (∀ q₁ (h₁ : q₁ ∈ p.1) q₂ (h₂ : q₂ ∈ p.1), q₁ ≠ q₂ → Disjoint (p.2 q₁ h₁) (p.2 q₂ h₂)) ∧
      unionOf p = U := fun U hU => (mem_filter.mp hU).2.2
  choose sec hsec_mem hsec_disj hsec_eq using hsec_ex
  have hsec_card : ∀ U (hU : U ∈ 𝒰),
      U.card = ∑ q ∈ (sec U hU).1.attach, ((sec U hU).2 q.val q.property).card := fun U hU => by
    conv_lhs => rw [← hsec_eq U hU]
    refine card_biUnion fun q₁ _ q₂ _ hne => ?_
    exact hsec_disj U hU q₁.val q₁.property q₂.val q₂.property (fun h => hne (Subtype.ext h))
  have hinj : Set.InjOn (fun U : {U // U ∈ 𝒰} => sec U.val U.property)
      (𝒰.attach : Set {U // U ∈ 𝒰}) := by
    intro U₁ _ U₂ _ hEq
    dsimp only at hEq
    have h1 := hsec_eq U₁.val U₁.property
    have h2 := hsec_eq U₂.val U₂.property
    rw [hEq] at h1
    exact Subtype.ext (h1.symm.trans h2)
  have hmaps : (𝒰.attach.image fun U => sec U.val U.property) ⊆ Pairs := by
    intro p hp
    obtain ⟨U, _, rfl⟩ := mem_image.mp hp
    exact hsec_mem U.val U.property
  calc ∑ U ∈ 𝒰, β ^ U.card
      = ∑ U ∈ 𝒰.attach, β ^ U.val.card := (sum_attach 𝒰 fun U => β ^ U.card).symm
    _ = ∑ U ∈ 𝒰.attach,
          ∏ q ∈ (sec U.val U.property).1.attach,
            β ^ ((sec U.val U.property).2 q.val q.property).card := by
        refine sum_congr rfl fun U _ => ?_
        rw [hsec_card U.val U.property, ← Finset.prod_pow_eq_pow_sum]
    _ = ∑ p ∈ 𝒰.attach.image (fun U => sec U.val U.property),
          ∏ q ∈ p.1.attach, β ^ (p.2 q.val q.property).card := by
        rw [sum_image fun a ha b hb h => hinj ha hb h]
    _ ≤ ∑ p ∈ Pairs, ∏ q ∈ p.1.attach, β ^ (p.2 q.val q.property).card :=
        sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ =>
          prod_nonneg fun _ _ => pow_nonneg hβ0 _
    _ = ∑ R ∈ S.powerset, ∑ g ∈ R.pi ℱ, ∏ q ∈ R.attach, β ^ (g q.val q.property).card := by
        simp only [Pairs, sum_sigma]
    _ = ∑ R ∈ S.powerset, ∏ q ∈ R, ∑ C ∈ ℱ q, β ^ C.card := by
        refine sum_congr rfl fun R _ => ?_
        exact (prod_sum R ℱ (fun _ C => β ^ C.card)).symm
    _ = ∏ q ∈ S, (1 + ∑ C ∈ ℱ q, β ^ C.card) := by
        rw [prod_one_add]

open scoped Classical in
/-- **Abstract time-layered boundary-cluster local-stochastic theorem** (`θ`-parameterized):
in any finite graph `G` of max degree `≤ Δ ≥ 1` with a time function `timeOf` changing by at most
`1` per edge and a qubit-injective lift `lift : Q → Fin T → V` (`T ≥ 1`, `timeOf (lift q t) = t`),
under uniform local stochastic noise `IsLocalStochastic w (fun _ => p)` with
`2 e Δ √p ≤ θ < 1` (`0 < θ`), the probability that a set `S : Finset Q` is covered by a family of
pairwise-disjoint connected half-faulty clusters each touching the top slice `timeOf v = T - 1` is
at most `(spacetimeResRateOfTheta Δ θ p) ^ S.card` — **independent of `T`**! -/
theorem prob_exists_boundaryClusters_le_of_theta {V Q : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (timeOf : V → ℕ) (htime_adj : ∀ {u v : V}, G.Adj u v → timeOf v ≤ timeOf u + 1)
    {T : ℕ} (hT : 1 ≤ T) (lift : Q → Fin T → V)
    (htime_lift : ∀ q t, timeOf (lift q t) = t.val)
    (hlift_inj : ∀ q₁ q₂ t₁ t₂, lift q₁ t₁ = lift q₂ t₂ → q₁ = q₂)
    {w : Finset V → ℝ} {p θ : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p ≤ θ)
    (S : Finset Q) :
    ∑ Φ : Finset V with
        ∃ 𝒞 : Finset (Finset V),
          (𝒞 : Set (Finset V)).PairwiseDisjoint id ∧
          (∀ C ∈ 𝒞, G.IsConnectedFinset C ∧ (∃ v ∈ C, timeOf v = T - 1) ∧
            C.card ≤ 2 * (C ∩ Φ).card) ∧
          (∀ q ∈ S, ∃ C ∈ 𝒞, ∃ t : Fin T, lift q t ∈ C),
        w Φ ≤
      spacetimeResRateOfTheta Δ θ p ^ S.card := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have hp0 : 0 ≤ p := hw.rate_nonneg v₀
    have hr_lt1 : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1 := hr.trans_lt hθ1
    have hp1 : p ≤ 1 := le_one_of_two_mul_exp_mul_sqrt_lt_one hΔ1 hr_lt1
    have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hΔ1
    have heΔ_pos : 0 < Real.exp 1 * (Δ : ℝ) := mul_pos (Real.exp_pos 1) hΔpos
    set lam : ℝ := 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p / θ
    set β : ℝ := θ / (Real.exp 1 * (Δ : ℝ))
    have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : lam ≤ 1 := (div_le_one hθ0).mpr hr
    have hβ0 : 0 ≤ β := by positivity
    have hβ_eq : Real.exp 1 * (Δ : ℝ) * β = θ := by
      simp only [β]; field_simp [heΔ_pos.ne']
    have hlamβ : lam * β = 2 * Real.sqrt p := by
      simp only [lam, β]; field_simp [hθ0.ne', heΔ_pos.ne']
    let ℱ : Q → Finset (Finset V) := fun q => univ.filter fun C : Finset V =>
      G.IsConnectedFinset C ∧ (∃ t : Fin T, lift q t ∈ C) ∧ (∃ v ∈ C, timeOf v = T - 1)
    let Pairs : Finset (Σ R : Finset Q, ∀ q : Q, q ∈ R → Finset V) :=
      S.powerset.sigma fun R => R.pi ℱ
    let unionOf : (Σ R : Finset Q, ∀ q : Q, q ∈ R → Finset V) → Finset V :=
      fun p => p.1.attach.biUnion fun q => p.2 q.val q.property
    let 𝒰 : Finset (Finset V) := univ.filter fun U : Finset V =>
      S.card ≤ U.card ∧
      ∃ p ∈ Pairs,
        (∀ q₁ (h₁ : q₁ ∈ p.1) q₂ (h₂ : q₂ ∈ p.1), q₁ ≠ q₂ → Disjoint (p.2 q₁ h₁) (p.2 q₂ h₂)) ∧
        unionOf p = U
    have hsub : (univ.filter fun Φ : Finset V =>
        ∃ 𝒞 : Finset (Finset V),
          (𝒞 : Set (Finset V)).PairwiseDisjoint id ∧
          (∀ C ∈ 𝒞, G.IsConnectedFinset C ∧ (∃ v ∈ C, timeOf v = T - 1) ∧
            C.card ≤ 2 * (C ∩ Φ).card) ∧
          (∀ q ∈ S, ∃ C ∈ 𝒞, ∃ t : Fin T, lift q t ∈ C)) ⊆
        univ.filter fun Φ : Finset V => ∃ U ∈ 𝒰, U.card ≤ 2 * (U ∩ Φ).card := by
      intro Φ hΦ
      obtain ⟨𝒞, hdisj, h𝒞prop, hScov⟩ := (mem_filter.mp hΦ).2
      choose comp hcomp_mem tq htq_mem using hScov
      let 𝒞' : Finset (Finset V) := S.attach.image fun q => comp q.val q.property
      have h𝒞'sub : 𝒞' ⊆ 𝒞 := fun C hC => by
        obtain ⟨q, _, rfl⟩ := mem_image.mp hC
        exact hcomp_mem q.val q.property
      have hdisj' : (𝒞' : Set (Finset V)).PairwiseDisjoint id := hdisj.subset h𝒞'sub
      let U : Finset V := 𝒞'.biUnion id
      have hScard_le_U : S.card ≤ U.card := by
        have hinj : Set.InjOn (fun q : {x // x ∈ S} => lift q.val (tq q.val q.property))
            (S.attach : Set {x // x ∈ S}) := fun q₁ _ q₂ _ hEq =>
          Subtype.ext (hlift_inj q₁.val q₂.val _ _ hEq)
        have hmaps : Set.MapsTo (fun q : {x // x ∈ S} => lift q.val (tq q.val q.property))
            (S.attach : Set {x // x ∈ S}) (U : Set V) := fun q _ =>
          mem_biUnion.mpr ⟨comp q.val q.property,
            mem_image_of_mem _ (mem_attach S q), htq_mem q.val q.property⟩
        simpa [card_attach] using card_le_card_of_injOn _ hmaps hinj
      have hrep_ex : ∀ C ∈ 𝒞', ∃ q : {x // x ∈ S}, comp q.val q.property = C := fun C hC => by
        obtain ⟨q, _, hq⟩ := mem_image.mp hC
        exact ⟨q, hq⟩
      choose rep hrep_eq using hrep_ex
      let R : Finset Q := 𝒞'.attach.image fun C => (rep C.val C.property).val
      have hRS : R ⊆ S := fun q hq => by
        obtain ⟨C, _, rfl⟩ := mem_image.mp hq
        exact (rep C.val C.property).property
      have hg_mem : ∀ q (hq : q ∈ R), comp q (hRS hq) ∈ ℱ q := fun q hq => by
        obtain ⟨hconn, htop, _⟩ := h𝒞prop _ (hcomp_mem q (hRS hq))
        exact mem_filter.mpr ⟨mem_univ _, hconn, ⟨tq q (hRS hq), htq_mem q (hRS hq)⟩, htop⟩
      let g : ∀ q : Q, q ∈ R → Finset V := fun q hq => comp q (hRS hq)
      have hcomp_inj : ∀ q₁ (h₁ : q₁ ∈ R) q₂ (h₂ : q₂ ∈ R), g q₁ h₁ = g q₂ h₂ → q₁ = q₂ := by
        intro q₁ h₁ q₂ h₂ hEq
        obtain ⟨C₁, _, hq₁⟩ := mem_image.mp h₁
        obtain ⟨C₂, _, hq₂⟩ := mem_image.mp h₂
        have hc₁ : g q₁ h₁ = C₁.val := by simp only [g, ← hq₁]; exact hrep_eq C₁.val C₁.property
        have hc₂ : g q₂ h₂ = C₂.val := by simp only [g, ← hq₂]; exact hrep_eq C₂.val C₂.property
        have hCeq : C₁ = C₂ := Subtype.ext (hc₁.symm.trans (hEq.trans hc₂))
        rw [← hq₁, ← hq₂, hCeq]
      have hg_disj : ∀ q₁ (h₁ : q₁ ∈ R) q₂ (h₂ : q₂ ∈ R), q₁ ≠ q₂ →
          Disjoint (g q₁ h₁) (g q₂ h₂) := fun q₁ h₁ q₂ h₂ hne =>
        hdisj (hcomp_mem q₁ (hRS h₁)) (hcomp_mem q₂ (hRS h₂))
          (fun h => hne (hcomp_inj q₁ h₁ q₂ h₂ h))
      have hunion_eq : unionOf ⟨R, g⟩ = U := by
        ext v
        simp only [unionOf, U, mem_biUnion, mem_attach, true_and, Subtype.exists, id_eq]
        constructor
        · rintro ⟨q, hqR, hv⟩
          exact ⟨comp q (hRS hqR), mem_image_of_mem _ (mem_attach S ⟨q, hRS hqR⟩), hv⟩
        · rintro ⟨C, hC, hv⟩
          refine ⟨(rep C hC).val,
            mem_image_of_mem (fun x : {x // x ∈ 𝒞'} => (rep x.val x.property).val)
            (mem_attach 𝒞' ⟨C, hC⟩), ?_⟩
          have hrepC : comp (rep C hC).val (rep C hC).property = C := hrep_eq C hC
          simpa only [g, hrepC] using hv
      have hU_mem : U ∈ 𝒰 := mem_filter.mpr ⟨mem_univ _, hScard_le_U, ⟨R, g⟩,
        mem_sigma.mpr ⟨mem_powerset.mpr hRS, mem_pi.mpr hg_mem⟩, hg_disj, hunion_eq⟩
      have hU_half : U.card ≤ 2 * (U ∩ Φ).card := by
        have hUcard : U.card = ∑ C ∈ 𝒞', C.card := card_biUnion hdisj'
        have hUinter : U ∩ Φ = 𝒞'.biUnion fun C => C ∩ Φ := by
          ext x; simp only [U, mem_inter, mem_biUnion, id_eq]
          exact ⟨fun ⟨⟨C, hC, hxC⟩, hxΦ⟩ => ⟨C, hC, hxC, hxΦ⟩,
            fun ⟨C, hC, hxC, hxΦ⟩ => ⟨⟨C, hC, hxC⟩, hxΦ⟩⟩
        have hdisj_inter : (𝒞' : Set (Finset V)).PairwiseDisjoint fun C => C ∩ Φ :=
          fun C₁ hC₁ C₂ hC₂ hne =>
            (hdisj' hC₁ hC₂ hne).mono inter_subset_left inter_subset_left
        rw [hUcard, hUinter, card_biUnion hdisj_inter, mul_sum]
        exact sum_le_sum fun C hC => (h𝒞prop C (h𝒞'sub hC)).2.2
      exact mem_filter.mpr ⟨mem_univ _, U, hU_mem, hU_half⟩
    have hsum_beta : ∑ U ∈ 𝒰, β ^ U.card ≤ ∏ q ∈ S, (1 + ∑ C ∈ ℱ q, β ^ C.card) :=
      sum_disjointUnion_pow_le_prod_one_add S ℱ hβ0
    have hfactor : ∀ q ∈ S, 1 + ∑ C ∈ ℱ q, β ^ C.card ≤ 1 + β / (1 - θ) ^ 2 := fun q _ => by
      have h1 := sum_boundaryClusters_single_le G hΔ timeOf htime_adj hT lift htime_lift hβ0
        (hβ_eq.symm ▸ hθ1) q
      rw [hβ_eq] at h1
      linarith
    have hrate_eq : lam * (1 + β / (1 - θ) ^ 2) = spacetimeResRateOfTheta Δ θ p := by
      have h1θ : (1 - θ) ≠ 0 := by linarith
      unfold spacetimeResRateOfTheta
      simp only [lam, β]
      field_simp [hθ0.ne', heΔ_pos.ne', h1θ]
    calc ∑ Φ : Finset V with
            ∃ 𝒞 : Finset (Finset V),
              (𝒞 : Set (Finset V)).PairwiseDisjoint id ∧
              (∀ C ∈ 𝒞, G.IsConnectedFinset C ∧ (∃ v ∈ C, timeOf v = T - 1) ∧
                C.card ≤ 2 * (C ∩ Φ).card) ∧
              (∀ q ∈ S, ∃ C ∈ 𝒞, ∃ t : Fin T, lift q t ∈ C),
            w Φ
        ≤ ∑ Φ : Finset V with ∃ U ∈ 𝒰, U.card ≤ 2 * (U ∩ Φ).card, w Φ :=
          sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => hw.nonneg Φ
      _ ≤ ∑ U ∈ 𝒰, (2 * Real.sqrt p) ^ U.card := prob_exists_halfFaulty_le_sum_pow hw hp0 hp1 𝒰
      _ ≤ ∑ U ∈ 𝒰, lam ^ S.card * β ^ U.card := by
          refine sum_le_sum fun U hU => ?_
          rw [← hlamβ, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hlam0 hlam1 (mem_filter.mp hU).2.1) (pow_nonneg hβ0 _)
      _ = lam ^ S.card * ∑ U ∈ 𝒰, β ^ U.card := (mul_sum 𝒰 _ _).symm
      _ ≤ lam ^ S.card * ∏ q ∈ S, (1 + ∑ C ∈ ℱ q, β ^ C.card) :=
          mul_le_mul_of_nonneg_left hsum_beta (pow_nonneg hlam0 _)
      _ ≤ lam ^ S.card * ∏ _q ∈ S, (1 + β / (1 - θ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (prod_le_prod₀ (fun q _ => by positivity) hfactor) (pow_nonneg hlam0 _)
      _ = (lam * (1 + β / (1 - θ) ^ 2)) ^ S.card := by rw [prod_const, ← mul_pow]
      _ = spacetimeResRateOfTheta Δ θ p ^ S.card := by rw [hrate_eq]
  · rcases S.eq_empty_or_nonempty with rfl | ⟨q, hqS⟩
    · rw [card_empty, pow_zero, ← hw.sum_eq_one]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ => hw.nonneg Φ
    · have hempty : (univ.filter fun Φ : Finset V =>
          ∃ 𝒞 : Finset (Finset V),
            (𝒞 : Set (Finset V)).PairwiseDisjoint id ∧
            (∀ C ∈ 𝒞, G.IsConnectedFinset C ∧ (∃ v ∈ C, timeOf v = T - 1) ∧
              C.card ≤ 2 * (C ∩ Φ).card) ∧
            (∀ q ∈ S, ∃ C ∈ 𝒞, ∃ t : Fin T, lift q t ∈ C)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro Φ hΦ
        obtain ⟨_, _, _, hScov⟩ := (mem_filter.mp hΦ).2
        obtain ⟨_, _, t, _⟩ := hScov q hqS
        exact hV ⟨lift q t⟩
      rw [hempty, sum_empty]
      exact pow_nonneg (spacetimeResRateOfTheta_nonneg Δ hθ0 p) _

open scoped Classical in
/-- Clean `θ = 1 / 2` specialization of `prob_exists_boundaryClusters_le_of_theta`:
whenever `4 e Δ √p ≤ 1`, the probability is at most `((4 e Δ + 8) √p) ^ S.card`, completely
independent of `T`. -/
theorem prob_exists_boundaryClusters_le {V Q : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (timeOf : V → ℕ) (htime_adj : ∀ {u v : V}, G.Adj u v → timeOf v ≤ timeOf u + 1)
    {T : ℕ} (hT : 1 ≤ T) (lift : Q → Fin T → V)
    (htime_lift : ∀ q t, timeOf (lift q t) = t.val)
    (hlift_inj : ∀ q₁ q₂ t₁ t₂, lift q₁ t₁ = lift q₂ t₂ → q₁ = q₂)
    {w : Finset V → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hr : 4 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p ≤ 1) (S : Finset Q) :
    ∑ Φ : Finset V with
        ∃ 𝒞 : Finset (Finset V),
          (𝒞 : Set (Finset V)).PairwiseDisjoint id ∧
          (∀ C ∈ 𝒞, G.IsConnectedFinset C ∧ (∃ v ∈ C, timeOf v = T - 1) ∧
            C.card ≤ 2 * (C ∩ Φ).card) ∧
          (∀ q ∈ S, ∃ C ∈ 𝒞, ∃ t : Fin T, lift q t ∈ C),
        w Φ ≤
      spacetimeResRate Δ p ^ S.card := by
  rw [← spacetimeResRateOfTheta_half]
  exact prob_exists_boundaryClusters_le_of_theta G hΔ hΔ1 timeOf htime_adj hT lift htime_lift
    hlift_inj hw (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by linarith) S

end SpacetimePeierls

/-! ### Part 2: Open-boundary `T`-round noisy-syndrome spacetime problem -/

namespace OpenSpacetime

variable {Q C O : Type*} [Fintype Q] [Fintype C] [Fintype O] [DecidableEq C]

/-- Elementary error bits of `T` rounds of noisy syndrome extraction with **open final boundary**
(no destructive final readout; data qubits exit live after round `T - 1`):
`inl (q, t)` is a data flip on qubit `q` in round `t < T` (with `t = 0` absorbing any input error),
and `inr (j, t)` is a syndrome outcome flip on check `j` in round `t < T`. -/
abbrev OpenBit (Q C : Type*) (T : ℕ) : Type _ := (Q × Fin T) ⊕ (C × Fin T)

/-- Open-boundary detector matrix of `T` rounds of noisy syndrome extraction:
detector `(j, 0)` sees round-`0` data flips on `j` plus `m_0 j`; detector `(j, t)` (`t > 0`) sees
round-`t` data flips on `j` plus `m_{t - 1} j + m_t j`. -/
def openStH (H : Matrix C Q F2) (T : ℕ) : Matrix (C × Fin T) (OpenBit Q C T) F2 :=
  fun x b => match b with
  | .inl y => if y.2 = x.2 then H x.1 y.1 else 0
  | .inr y => if y.1 = x.1 ∧ (y.2.val = x.2.val ∨ y.2.val + 1 = x.2.val) then 1 else 0

/-- Logical observables of the open-boundary spacetime problem, read on the cumulative exiting
data error. -/
def openStL (L : Matrix O Q F2) (T : ℕ) : Matrix O (OpenBit Q C T) F2 :=
  fun o b => match b with
  | .inl y => L o y.1
  | .inr _ => 0

/-- Open-boundary `T`-round noisy-syndrome spacetime distance problem of `P = (H, L)`. -/
def openSpacetime (P : DistProblem C O Q) (T : ℕ) :
    DistProblem (C × Fin T) O (OpenBit Q C T) :=
  ⟨openStH P.H T, openStL P.L T⟩

/-- Cumulative data flip exiting round `T - 1` from a spacetime pattern `f : OpenBit Q C T → F2`. -/
def totalOpenData (T : ℕ) (f : OpenBit Q C T → F2) : Q → F2 :=
  fun q => ∑ t : Fin T, f (.inl (q, t))

/-- Time index of a spacetime bit. -/
def openTimeOf {T : ℕ} : OpenBit Q C T → ℕ
  | .inl (_, t) => t.val
  | .inr (_, t) => t.val

omit [Fintype Q] [Fintype C] [Fintype O] [DecidableEq C] in
private theorem sum_openDetectors_synd {T : ℕ} (hT : 1 ≤ T) (t' : Fin T) :
    ∑ t : Fin T, (if t'.val = t.val ∨ t'.val + 1 = t.val then (1 : F2) else 0) =
      if t'.val = T - 1 then 1 else 0 := by
  rw [sum_boole]
  by_cases hlast : t'.val = T - 1
  · simp only [hlast, ↓reduceIte]
    have hset : (univ.filter fun t : Fin T => T - 1 = t.val ∨ T - 1 + 1 = t.val) =
        {⟨T - 1, by omega⟩} := by
      ext t
      have ht := t.isLt
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      omega
    rw [hset, card_singleton]
    rfl
  · simp only [hlast, ↓reduceIte]
    have hlt : t'.val + 1 < T := by have := t'.isLt; omega
    have hset : (univ.filter fun t : Fin T => t'.val = t.val ∨ t'.val + 1 = t.val) =
        {t', ⟨t'.val + 1, hlt⟩} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      omega
    have hne : t' ≠ ⟨t'.val + 1, hlt⟩ := by simp [Fin.ext_iff]
    rw [hset, card_insert_of_notMem (by simpa using hne), card_singleton]
    decide

omit [Fintype O] in
/-- **Exact open-boundary telescoping identity**: summing all `T` detectors of check `j` cancels
every interior syndrome flip in pairs and leaves the check of the exiting data error plus the
final-round syndrome flip `f (.inr (j, ⟨T - 1, _⟩))`. -/
theorem sum_openStH_mulVec (H : Matrix C Q F2) {T : ℕ} (hT : 1 ≤ T)
    (f : OpenBit Q C T → F2) (j : C) :
    ∑ t : Fin T, (openStH H T *ᵥ f) (j, t) =
      (H *ᵥ totalOpenData T f) j + f (.inr (j, ⟨T - 1, by omega⟩)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, totalOpenData,
    Finset.mul_sum]
  rw [sum_add_distrib]
  have h1 : ∑ t : Fin T, ∑ q, ∑ t', openStH H T (j, t) (.inl (q, t')) * f (.inl (q, t')) =
      ∑ q, ∑ t, H j q * f (.inl (q, t)) := by
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t' _ => ?_
    rw [Fintype.sum_eq_single t']
    · simp [openStH]
    · intro t ht; simp [openStH, Ne.symm ht]
  have h2 : ∑ t : Fin T, ∑ j', ∑ t', openStH H T (j, t) (.inr (j', t')) * f (.inr (j', t')) =
      f (.inr (j, ⟨T - 1, by omega⟩)) := by
    rw [sum_comm, Fintype.sum_eq_single j]
    · rw [sum_comm]
      have hinner : ∀ t' : Fin T,
          (∑ t : Fin T, openStH H T (j, t) (.inr (j, t')) * f (.inr (j, t'))) =
            if t' = ⟨T - 1, by omega⟩ then f (.inr (j, t')) else 0 := fun t' => by
        simp only [openStH, true_and, ← sum_mul, sum_openDetectors_synd hT t']
        by_cases hlast : t'.val = T - 1
        · have heq : t' = ⟨T - 1, by omega⟩ := Fin.ext hlast
          simp [heq]
        · have hne : t' ≠ ⟨T - 1, by omega⟩ := fun h => hlast (congrArg Fin.val h)
          simp [hlast, hne]
      simp only [hinner, sum_ite_eq', mem_univ, ↓reduceIte]
    · intro j' hj'
      refine sum_eq_zero fun t _ => sum_eq_zero fun t' _ => ?_
      simp [openStH, hj']
  rw [h1, h2]

omit [Fintype O] [DecidableEq C] in
theorem hammingNorm_totalOpenData_le (T : ℕ) (f : OpenBit Q C T → F2) :
    hammingNorm (totalOpenData T f) ≤ hammingNorm f := by
  classical
  let S : Finset (Q × Fin T) := univ.filter fun y => f (.inl y) ≠ 0
  have h1 : (univ.filter fun q => totalOpenData T f q ≠ 0) ⊆ S.image Prod.fst := by
    intro q hq
    have hq' : ∑ t : Fin T, f (.inl (q, t)) ≠ 0 := (mem_filter.mp hq).2
    obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hq'
    exact mem_image.mpr ⟨(q, t), mem_filter.mpr ⟨mem_univ _, ht⟩, rfl⟩
  have h2 : S.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ univ.filter fun b => f b ≠ 0 := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
  calc hammingNorm (totalOpenData T f) = #(univ.filter fun q => totalOpenData T f q ≠ 0) := rfl
    _ ≤ #(S.image Prod.fst) := card_le_card h1
    _ ≤ #S := card_image_le
    _ = #(S.map ⟨Sum.inl, Sum.inl_injective⟩) := (card_map _).symm
    _ ≤ hammingNorm f := card_le_card h2

omit [Fintype Q] [Fintype C] [Fintype O] in
private theorem openStH_inl_ne_zero {H : Matrix C Q F2} {T : ℕ} (t : Fin T) (j : C)
    (t' : Fin T) (q : Q) (h : openStH H T (j, t) (.inl (q, t')) ≠ 0) : t' = t ∧ H j q ≠ 0 := by
  simpa [openStH] using h

omit [Fintype Q] [Fintype C] [Fintype O] in
private theorem openStH_inr_ne_zero {H : Matrix C Q F2} {T : ℕ} (t : Fin T) (j : C)
    (t' : Fin T) (j' : C) (h : openStH H T (j, t) (.inr (j', t')) ≠ 0) :
    j' = j ∧ (t'.val = t.val ∨ t'.val + 1 = t.val) := by
  simp only [openStH] at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

omit [Fintype O] in
theorem hammingNorm_openStH_row_le {H : Matrix C Q F2} {r : ℕ}
    (hrow : ∀ j, hammingNorm (H.row j) ≤ r) (T : ℕ) (x : C × Fin T) :
    hammingNorm ((openStH H T).row x) ≤ r + 2 := by
  classical
  have hsplit : hammingNorm ((openStH H T).row x) =
      #(univ.filter fun y : Q × Fin T => openStH H T x (.inl y) ≠ 0) +
      #(univ.filter fun y : C × Fin T => openStH H T x (.inr y) ≠ 0) := by
    rw [hammingNorm, card_filter, Fintype.sum_sum_type, ← card_filter, ← card_filter]
    rfl
  rw [hsplit]
  have h1 : #(univ.filter fun y : Q × Fin T => openStH H T x (.inl y) ≠ 0) ≤ r := by
    have hinj : Set.InjOn Prod.fst
        ((univ.filter fun y : Q × Fin T => openStH H T x (.inl y) ≠ 0) : Set (Q × Fin T)) := by
      intro a ha b hb hab
      have h1a := (openStH_inl_ne_zero x.2 x.1 a.2 a.1 (mem_filter.mp ha).2).1
      have h1b := (openStH_inl_ne_zero x.2 x.1 b.2 b.1 (mem_filter.mp hb).2).1
      exact Prod.ext hab (h1a.trans h1b.symm)
    have hmaps : Set.MapsTo Prod.fst
        ((univ.filter fun y : Q × Fin T => openStH H T x (.inl y) ≠ 0) : Set (Q × Fin T))
        ((univ.filter fun q : Q => H x.1 q ≠ 0) : Set Q) := by
      intro a ha
      have h2 := (openStH_inl_ne_zero x.2 x.1 a.2 a.1 (mem_filter.mp ha).2).2
      exact mem_filter.mpr ⟨mem_univ _, h2⟩
    exact (card_le_card_of_injOn Prod.fst hmaps hinj).trans (hrow x.1)
  have h2 : #(univ.filter fun y : C × Fin T => openStH H T x (.inr y) ≠ 0) ≤ 2 := by
    have hinj : Set.InjOn (fun y : C × Fin T => x.2.val - y.2.val)
        ((univ.filter fun y : C × Fin T => openStH H T x (.inr y) ≠ 0) : Set (C × Fin T)) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := openStH_inr_ne_zero x.2 x.1 a.2 a.1 (mem_filter.mp ha).2
      have hb' := openStH_inr_ne_zero x.2 x.1 b.2 b.1 (mem_filter.mp hb).2
      exact Prod.ext (ha'.1.trans hb'.1.symm) (Fin.ext (by omega))
    have hmaps : Set.MapsTo (fun y : C × Fin T => x.2.val - y.2.val)
        ((univ.filter fun y : C × Fin T => openStH H T x (.inr y) ≠ 0) : Set (C × Fin T))
        (range 2 : Set ℕ) := by
      intro a ha
      have ha' := openStH_inr_ne_zero x.2 x.1 a.2 a.1 (mem_filter.mp ha).2
      rw [mem_coe, mem_range]
      dsimp only
      omega
    simpa using card_le_card_of_injOn _ hmaps hinj
  omega

omit [Fintype O] [Fintype Q] in
theorem hammingNorm_openStH_col_le {H : Matrix C Q F2} {c : ℕ}
    (hcol : ∀ q, hammingNorm (H.col q) ≤ c) (T : ℕ) (b : OpenBit Q C T) :
    hammingNorm ((openStH H T).col b) ≤ max c 2 := by
  classical
  rcases b with ⟨q, t'⟩ | ⟨j', t'⟩
  · refine le_trans ?_ (le_max_left c 2)
    have hinj : Set.InjOn Prod.fst
        ((univ.filter fun x : C × Fin T =>
          openStH H T x (.inl (q, t')) ≠ 0) : Set (C × Fin T)) := by
      intro a ha b hb hab
      have h1a := (openStH_inl_ne_zero a.2 a.1 t' q (mem_filter.mp ha).2).1
      have h1b := (openStH_inl_ne_zero b.2 b.1 t' q (mem_filter.mp hb).2).1
      exact Prod.ext hab (h1a.symm.trans h1b)
    have hmaps : Set.MapsTo Prod.fst
        ((univ.filter fun x : C × Fin T =>
          openStH H T x (.inl (q, t')) ≠ 0) : Set (C × Fin T))
        ((univ.filter fun j : C => H j q ≠ 0) : Set C) := by
      intro a ha
      have h2 := (openStH_inl_ne_zero a.2 a.1 t' q (mem_filter.mp ha).2).2
      exact mem_filter.mpr ⟨mem_univ _, h2⟩
    exact (card_le_card_of_injOn Prod.fst hmaps hinj).trans (hcol q)
  · refine le_trans ?_ (le_max_right c 2)
    have hinj : Set.InjOn (fun x : C × Fin T => x.2.val - t'.val)
        ((univ.filter fun x : C × Fin T =>
          openStH H T x (.inr (j', t')) ≠ 0) : Set (C × Fin T)) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' := openStH_inr_ne_zero a.2 a.1 t' j' (mem_filter.mp ha).2
      have hb' := openStH_inr_ne_zero b.2 b.1 t' j' (mem_filter.mp hb).2
      exact Prod.ext (ha'.1.symm.trans hb'.1) (Fin.ext (by omega))
    have hmaps : Set.MapsTo (fun x : C × Fin T => x.2.val - t'.val)
        ((univ.filter fun x : C × Fin T =>
          openStH H T x (.inr (j', t')) ≠ 0) : Set (C × Fin T))
        (range 2 : Set ℕ) := by
      intro a ha
      have ha' := openStH_inr_ne_zero a.2 a.1 t' j' (mem_filter.mp ha).2
      rw [mem_coe, mem_range]
      dsimp only
      omega
    have hcard : #(univ.filter fun x : C × Fin T => openStH H T x (.inr (j', t')) ≠ 0) ≤ 2 := by
      have h1 := card_le_card_of_injOn _ hmaps hinj
      simpa using h1
    exact hcard

/-- Maximum adjacency degree of `openSpacetime P T` is at most `(r + 1) * max c 2`. -/
theorem degree_openSpacetime_adjGraph_le (P : DistProblem C O Q) {T : ℕ}
    [DecidableRel (openSpacetime P T).adjGraph.Adj] {r c : ℕ}
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (v : OpenBit Q C T) :
    ((openSpacetime P T).adjGraph.neighborFinset v).card ≤ (r + 1) * max c 2 := by
  have h := (openSpacetime P T).degree_adjGraph_le (hammingNorm_openStH_row_le hrow T)
    (hammingNorm_openStH_col_le hcol T) v
  simpa using h

/-- Every edge in `(openSpacetime P T).adjGraph` changes `openTimeOf` by at most `1`. -/
theorem openTimeOf_le_succ_of_adj (P : DistProblem C O Q) {T : ℕ}
    {u v : OpenBit Q C T} (hadj : (openSpacetime P T).adjGraph.Adj u v) :
    openTimeOf v ≤ openTimeOf u + 1 := by
  obtain ⟨_, ⟨j, t₀⟩, hu, hv⟩ := hadj
  have hbound : ∀ b : OpenBit Q C T, openStH P.H T (j, t₀) b ≠ 0 →
      openTimeOf b = t₀.val ∨ openTimeOf b + 1 = t₀.val := fun b hb => by
    rcases b with ⟨q, t⟩ | ⟨j', t⟩
    · left
      exact congrArg Fin.val (openStH_inl_ne_zero t₀ j t q hb).1
    · exact (openStH_inr_ne_zero t₀ j t j' hb).2
  have hu' := hbound u hu
  have hv' := hbound v hv
  omega

omit [Fintype O] [DecidableEq C] in
theorem card_openBit (T : ℕ) :
    Fintype.card (OpenBit Q C T) = T * (Fintype.card Q + Fintype.card C) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

section Decomposition

variable [DecidableEq Q]

/-- The **interior large-cluster failure event** for an open-boundary spacetime decoder `dec`:
some connected component of `F2.support (dec.residualOfSet Φ)` in `(openSpacetime P T).adjGraph`
is disjoint from the final syndrome slice `t = T - 1` and has cardinality at least `d`. -/
def interiorLargeEvent (P : DistProblem C O Q) {T : ℕ} (hT : 1 ≤ T)
    (dec : Decoder (openSpacetime P T)) (d : ℕ) (Φ : Finset (OpenBit Q C T)) : Prop :=
  open Classical in
  ∃ v ∈ F2.support (dec.residualOfSet Φ),
    let Comp := (openSpacetime P T).adjGraph.componentOf (F2.support (dec.residualOfSet Φ)) v
    (∀ j : C, Sum.inr (j, ⟨T - 1, by omega⟩) ∉ Comp) ∧ d ≤ Comp.card

/-- The **final-boundary residual qubit region** of an open-boundary spacetime decoder `dec`:
the data qubits `q : Q` that appear at some round `t < T` inside a connected component of
`F2.support (dec.residualOfSet Φ)` touching the final syndrome slice `t = T - 1`. -/
noncomputable def finalBoundaryQubits (P : DistProblem C O Q) {T : ℕ} (hT : 1 ≤ T)
    (dec : Decoder (openSpacetime P T)) (Φ : Finset (OpenBit Q C T)) : Finset Q :=
  open Classical in
  univ.filter fun q : Q =>
    ∃ t : Fin T,
      Sum.inl (q, t) ∈ F2.support (dec.residualOfSet Φ) ∧
      ∃ j : C, Sum.inr (j, ⟨T - 1, by omega⟩) ∈
        (openSpacetime P T).adjGraph.componentOf (F2.support (dec.residualOfSet Φ)) (.inl (q, t))

/-- **Deterministic stabilizer + final-boundary decomposition**:
for any consistent decoder `dec` on `openSpacetime P T` (`T ≥ 1`) of a distance-`d` problem `P`,
whenever `¬ interiorLargeEvent P hT dec d Φ`, the exiting cumulative data residual
`totalOpenData T (dec.residualOfSet Φ)` decomposes as `s + r_fin` where:
1. `s` is a code stabilizer (`P.H *ᵥ s = 0 ∧ P.L *ᵥ s = 0`), and
2. `F2.support r_fin ⊆ finalBoundaryQubits P hT dec Φ`. -/
theorem exists_stab_add_finalBoundary_of_not_interiorLarge (P : DistProblem C O Q) {T d : ℕ}
    (hT : 1 ≤ T) (hd : P.DistGE d) {dec : Decoder (openSpacetime P T)}
    (hcons : dec.IsConsistent) {Φ : Finset (OpenBit Q C T)}
    (hnfail : ¬ interiorLargeEvent P hT dec d Φ) :
    ∃ s r_fin : Q → F2,
      P.H *ᵥ s = 0 ∧ P.L *ᵥ s = 0 ∧
      F2.support r_fin ⊆ finalBoundaryQubits P hT dec Φ ∧
      totalOpenData T (dec.residualOfSet Φ) = s + r_fin := by
  classical
  set res : OpenBit Q C T → F2 := dec.residualOfSet Φ
  set G := (openSpacetime P T).adjGraph
  set supp : Finset (OpenBit Q C T) := F2.support res
  have hsyn : openStH P.H T *ᵥ res = 0 := by
    change (openSpacetime P T).H *ᵥ
        (F2.indicator Φ + dec.decode ((openSpacetime P T).H *ᵥ F2.indicator Φ)) = 0
    rw [mulVec_add, hcons (F2.indicator Φ)]
    funext x
    exact F2.add_self _
  let 𝒞 : Finset (Finset (OpenBit Q C T)) := supp.image (G.componentOf supp)
  let isFin : Finset (OpenBit Q C T) → Prop := fun Comp =>
    ∃ j : C, Sum.inr (j, ⟨T - 1, by omega⟩) ∈ Comp
  let 𝒞_fin : Finset (Finset (OpenBit Q C T)) := 𝒞.filter isFin
  let 𝒞_int : Finset (Finset (OpenBit Q C T)) := 𝒞.filter fun Comp => ¬ isFin Comp
  let s : Q → F2 := ∑ Comp ∈ 𝒞_int, totalOpenData T (F2.restrict Comp res)
  let r_fin : Q → F2 := ∑ Comp ∈ 𝒞_fin, totalOpenData T (F2.restrict Comp res)
  have hres_decomp : res = ∑ Comp ∈ 𝒞, F2.restrict Comp res := by
    funext b
    rw [Finset.sum_apply]
    by_cases hb : b ∈ supp
    · rw [Finset.sum_eq_single (G.componentOf supp b)]
      · simp [F2.restrict_apply, SimpleGraph.self_mem_componentOf hb]
      · intro Comp hComp hne
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hComp
        have hnot : b ∉ G.componentOf supp u := fun hmem =>
          hne (SimpleGraph.componentOf_eq_of_mem hmem).symm
        simp [F2.restrict_apply, hnot]
      · intro hnot
        exact absurd (mem_image_of_mem _ hb) hnot
    · have hb0 : res b = 0 := not_not.mp (F2.mem_support.not.mp hb)
      rw [hb0]
      symm
      refine sum_eq_zero fun Comp hComp => ?_
      obtain ⟨u, _, rfl⟩ := mem_image.mp hComp
      have hnot : b ∉ G.componentOf supp u := fun hmem =>
        hb (SimpleGraph.componentOf_subset G supp u hmem)
      simp [F2.restrict_apply, hnot]
  have htot_eq : totalOpenData T res = s + r_fin := by
    have hsplit : (∑ Comp ∈ 𝒞, totalOpenData T (F2.restrict Comp res)) = s + r_fin := by
      rw [add_comm]
      exact (sum_filter_add_sum_filter_not 𝒞 isFin
        (fun Comp => totalOpenData T (F2.restrict Comp res))).symm
    rw [← hsplit]
    funext q
    simp only [totalOpenData, Finset.sum_apply]
    conv_lhs => rw [hres_decomp]
    simp only [Finset.sum_apply]
    rw [sum_comm]
  have hcomp_stab : ∀ Comp ∈ 𝒞_int,
      P.H *ᵥ totalOpenData T (F2.restrict Comp res) = 0 ∧
      P.L *ᵥ totalOpenData T (F2.restrict Comp res) = 0 := by
    intro Comp hComp
    obtain ⟨hCmem, hCint⟩ := mem_filter.mp hComp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hCmem
    have hiso : ∀ x ∈ G.componentOf supp v, ∀ y ∈ supp \ G.componentOf supp v, ¬ G.Adj x y :=
      SimpleGraph.componentOf_isolated
    have hst0 : openStH P.H T *ᵥ F2.restrict (G.componentOf supp v) res = 0 :=
      (openSpacetime P T).mulVec_eq_zero_of_component hsyn hiso
    have hH0 : P.H *ᵥ totalOpenData T (F2.restrict (G.componentOf supp v) res) = 0 := by
      funext j
      have hsum := sum_openStH_mulVec P.H hT (F2.restrict (G.componentOf supp v) res) j
      rw [hst0] at hsum
      simp only [Pi.zero_apply, sum_const_zero] at hsum
      have hnot_last : Sum.inr (j, ⟨T - 1, by omega⟩) ∉ G.componentOf supp v := fun hm =>
        hCint ⟨j, hm⟩
      simp only [F2.restrict_apply, hnot_last, ↓reduceIte, add_zero] at hsum
      exact hsum.symm
    have hlt_d : (G.componentOf supp v).card < d := by
      by_contra hge
      push Not at hge
      exact hnfail ⟨v, hv, fun j hj => hCint ⟨j, hj⟩, hge⟩
    have hwt_lt : hammingNorm (totalOpenData T (F2.restrict (G.componentOf supp v) res)) < d := by
      have h1 := hammingNorm_totalOpenData_le T (F2.restrict (G.componentOf supp v) res)
      have h2 : hammingNorm (F2.restrict (G.componentOf supp v) res) =
          (G.componentOf supp v).card :=
        F2.hammingNorm_restrict_of_subset (SimpleGraph.componentOf_subset G supp v)
      omega
    have hL0 : P.L *ᵥ totalOpenData T (F2.restrict (G.componentOf supp v) res) = 0 := by
      by_contra hne
      exact absurd (hd _ ⟨hH0, hne⟩) (by omega)
    exact ⟨hH0, hL0⟩
  have hsH : P.H *ᵥ s = 0 := by
    change P.H.mulVecLin (∑ Comp ∈ 𝒞_int, totalOpenData T (F2.restrict Comp res)) = 0
    rw [map_sum]
    exact sum_eq_zero fun Comp hComp => (hcomp_stab Comp hComp).1
  have hsL : P.L *ᵥ s = 0 := by
    change P.L.mulVecLin (∑ Comp ∈ 𝒞_int, totalOpenData T (F2.restrict Comp res)) = 0
    rw [map_sum]
    exact sum_eq_zero fun Comp hComp => (hcomp_stab Comp hComp).2
  have hr_supp : F2.support r_fin ⊆ finalBoundaryQubits P hT dec Φ := by
    intro q hq
    have hq' : (∑ Comp ∈ 𝒞_fin, totalOpenData T (F2.restrict Comp res)) q ≠ 0 :=
      F2.mem_support.mp hq
    rw [Finset.sum_apply] at hq'
    obtain ⟨Comp, hComp, hne⟩ := exists_ne_zero_of_sum_ne_zero hq'
    obtain ⟨hCmem, j, hj⟩ := mem_filter.mp hComp
    obtain ⟨u, _, rfl⟩ := mem_image.mp hCmem
    obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hne
    have hin : Sum.inl (q, t) ∈ G.componentOf supp u := by
      by_contra hnot
      simp [F2.restrict_apply, hnot] at ht
    have hsupp_in : Sum.inl (q, t) ∈ supp := SimpleGraph.componentOf_subset G supp u hin
    have hcomp_eq : G.componentOf supp (.inl (q, t)) = G.componentOf supp u :=
      SimpleGraph.componentOf_eq_of_mem hin
    exact mem_filter.mpr ⟨mem_univ _, t, hsupp_in, j, hcomp_eq.symm ▸ hj⟩
  exact ⟨s, r_fin, hsH, hsL, hr_supp, htot_eq⟩

/-! ### Part 3: Gottesman Theorem 4 phenomenological residual & failure bounds (`U12` spacetime) -/

open scoped Classical in
/-- **Gottesman Theorem 4 interior failure probability bound**:
for any cluster-halving (in particular minimum-weight) decoder `dec` on `openSpacetime P T`
(`T ≥ 1`, checks of weight `≤ r`, data degree `≤ c`, `Δ' = (r + 1) * max c 2`, `1 ≤ d`), under
local stochastic noise `IsLocalStochastic w (fun _ => p)` with `2 e Δ' √p < 1`,
`Pr[interiorLargeEvent] ≤ (T (|Q| + |C|) / (e Δ')) * (2 e Δ' √p)^d / (1 - 2 e Δ' √p)`. -/
theorem prob_interiorLarge_openSpacetime_le (P : DistProblem C O Q) {T r c d : ℕ}
    (hT : 1 ≤ T) {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd1 : 1 ≤ d) {w : Finset (OpenBit Q C T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ : Finset (OpenBit Q C T) with interiorLargeEvent P hT dec d Φ, w Φ ≤
      (Fintype.card (OpenBit Q C T) : ℝ) / (Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p) := by
  have hsub : (univ.filter fun Φ : Finset (OpenBit Q C T) => interiorLargeEvent P hT dec d Φ) ⊆
      univ.filter fun Φ : Finset (OpenBit Q C T) =>
        ∃ Comp : Finset (OpenBit Q C T), d ≤ Comp.card ∧
          (openSpacetime P T).adjGraph.IsConnectedFinset Comp ∧
          Comp.card ≤ 2 * (Comp ∩ Φ).card := by
    intro Φ hΦ
    obtain ⟨v, hv, _, hdC⟩ := (mem_filter.mp hΦ).2
    set G := (openSpacetime P T).adjGraph
    set supp := F2.support (dec.residualOfSet Φ)
    have hconn : G.IsConnectedFinset (G.componentOf supp v) :=
      SimpleGraph.isConnectedFinset_componentOf hv
    have hsub_supp : G.componentOf supp v ⊆ supp := SimpleGraph.componentOf_subset G supp v
    have hiso : ∀ x ∈ G.componentOf supp v, ∀ y ∈ supp \ G.componentOf supp v, ¬ G.Adj x y :=
      SimpleGraph.componentOf_isolated
    have hhalf := hdec.2 (F2.indicator Φ) (G.componentOf supp v) hsub_supp hiso
    rw [F2.support_indicator] at hhalf
    exact mem_filter.mpr ⟨mem_univ _, G.componentOf supp v, hdC, hconn, hhalf⟩
  have hΔ : ∀ v, ((openSpacetime P T).adjGraph.neighborFinset v).card ≤ (r + 1) * max c 2 :=
    degree_openSpacetime_adjGraph_le P hrow hcol
  have hΔ1 : 1 ≤ (r + 1) * max c 2 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  exact (sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => hw.nonneg Φ).trans
    ((openSpacetime P T).adjGraph.prob_exists_halfFaulty_connected_le hΔ hΔ1 hd1 hw hr)

open scoped Classical in
/-- **Gottesman Theorem 4 time-uniform residual local-stochastic bound (`θ`-form)**:
for any cluster-halving (in particular minimum-weight) decoder `dec` on `openSpacetime P T`
(`T ≥ 1`), under local stochastic noise `IsLocalStochastic w (fun _ => p)` with
`2 e Δ' √p ≤ θ < 1` (`0 < θ`, `Δ' = (r + 1) * max c 2`), for **every** qubit subset `S : Finset Q`:
`Pr[S ⊆ finalBoundaryQubits P hT dec Φ] ≤ (spacetimeResRateOfTheta Δ' θ p) ^ S.card` —
completely independent of `T` and valid unconditionally (without conditioning on success). -/
theorem prob_subset_finalBoundaryQubits_le_of_theta (P : DistProblem C O Q) {T r c : ℕ}
    (hT : 1 ≤ T) {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {w : Finset (OpenBit Q C T) → ℝ} {p θ : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hr : 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ θ) (S : Finset Q) :
    ∑ Φ : Finset (OpenBit Q C T) with S ⊆ finalBoundaryQubits P hT dec Φ, w Φ ≤
      SpacetimePeierls.spacetimeResRateOfTheta ((r + 1) * max c 2) θ p ^ S.card := by
  let lift : Q → Fin T → OpenBit Q C T := fun q t => Sum.inl (q, t)
  have hsub : (univ.filter fun Φ : Finset (OpenBit Q C T) => S ⊆ finalBoundaryQubits P hT dec Φ) ⊆
      univ.filter fun Φ : Finset (OpenBit Q C T) =>
        ∃ 𝒞 : Finset (Finset (OpenBit Q C T)),
          (𝒞 : Set (Finset (OpenBit Q C T))).PairwiseDisjoint id ∧
          (∀ Comp ∈ 𝒞, (openSpacetime P T).adjGraph.IsConnectedFinset Comp ∧
            (∃ v ∈ Comp, openTimeOf v = T - 1) ∧ Comp.card ≤ 2 * (Comp ∩ Φ).card) ∧
          (∀ q ∈ S, ∃ Comp ∈ 𝒞, ∃ t : Fin T, lift q t ∈ Comp) := by
    intro Φ hΦ
    have hSΦ : S ⊆ finalBoundaryQubits P hT dec Φ := (mem_filter.mp hΦ).2
    set G := (openSpacetime P T).adjGraph
    set supp := F2.support (dec.residualOfSet Φ)
    let 𝒞 : Finset (Finset (OpenBit Q C T)) :=
      (supp.image (G.componentOf supp)).filter fun Comp =>
        ∃ j : C, Sum.inr (j, ⟨T - 1, by omega⟩) ∈ Comp
    have hdisj : (𝒞 : Set (Finset (OpenBit Q C T))).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨v₁, _, rfl⟩ := mem_image.mp (mem_filter.mp hC₁).1
      obtain ⟨v₂, _, rfl⟩ := mem_image.mp (mem_filter.mp hC₂).1
      exact SimpleGraph.disjoint_componentOf_of_ne hne
    have h𝒞prop : ∀ Comp ∈ 𝒞, G.IsConnectedFinset Comp ∧
        (∃ v ∈ Comp, openTimeOf v = T - 1) ∧ Comp.card ≤ 2 * (Comp ∩ Φ).card := by
      intro Comp hComp
      obtain ⟨hCmem, j, hj⟩ := mem_filter.mp hComp
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hCmem
      have hconn : G.IsConnectedFinset (G.componentOf supp v) :=
        SimpleGraph.isConnectedFinset_componentOf hv
      have htop : ∃ w ∈ G.componentOf supp v, openTimeOf w = T - 1 :=
        ⟨Sum.inr (j, ⟨T - 1, by omega⟩), hj, rfl⟩
      have hhalf := hdec.2 (F2.indicator Φ) (G.componentOf supp v)
        (SimpleGraph.componentOf_subset G supp v) SimpleGraph.componentOf_isolated
      rw [F2.support_indicator] at hhalf
      exact ⟨hconn, htop, hhalf⟩
    have hScov : ∀ q ∈ S, ∃ Comp ∈ 𝒞, ∃ t : Fin T, lift q t ∈ Comp := by
      intro q hqS
      obtain ⟨t, ht_supp, j, hj⟩ := (mem_filter.mp (hSΦ hqS)).2
      exact ⟨G.componentOf supp (.inl (q, t)),
        mem_filter.mpr ⟨mem_image_of_mem _ ht_supp, j, hj⟩,
        t, SimpleGraph.self_mem_componentOf ht_supp⟩
    exact mem_filter.mpr ⟨mem_univ _, 𝒞, hdisj, h𝒞prop, hScov⟩
  have hΔ : ∀ v, ((openSpacetime P T).adjGraph.neighborFinset v).card ≤ (r + 1) * max c 2 :=
    degree_openSpacetime_adjGraph_le P hrow hcol
  have hΔ1 : 1 ≤ (r + 1) * max c 2 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hpeierls := SpacetimePeierls.prob_exists_boundaryClusters_le_of_theta
    (openSpacetime P T).adjGraph hΔ hΔ1 openTimeOf
    (fun hadj => openTimeOf_le_succ_of_adj P hadj) hT lift
    (fun _ _ => rfl) (fun _ _ _ _ h => by injection h with h'; exact congrArg Prod.fst h')
    hw hθ0 hθ1 hr S
  refine (sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => hw.nonneg Φ).trans ?_
  convert hpeierls using 2
  ext Φ
  simp

open scoped Classical in
/-- **Gottesman Theorem 4 time-uniform residual local-stochastic bound (`θ = 1 / 2` clean form)**:
whenever `4 e Δ' √p ≤ 1` (`Δ' = (r + 1) * max c 2`), for every `S : Finset Q`:
`Pr[S ⊆ finalBoundaryQubits P hT dec Φ] ≤ ((4 e Δ' + 8) √p) ^ S.card`. -/
theorem prob_subset_finalBoundaryQubits_le (P : DistProblem C O Q) {T r c : ℕ}
    (hT : 1 ≤ T) {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {w : Finset (OpenBit Q C T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1) (S : Finset Q) :
    ∑ Φ : Finset (OpenBit Q C T) with S ⊆ finalBoundaryQubits P hT dec Φ, w Φ ≤
      SpacetimePeierls.spacetimeResRate ((r + 1) * max c 2) p ^ S.card := by
  rw [← SpacetimePeierls.spacetimeResRateOfTheta_half]
  exact prob_subset_finalBoundaryQubits_le_of_theta P hT hdec hrow hcol hw
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by linarith) S

/-- Pushforward distribution of `finalBoundaryQubits` on `Finset Q`. -/
noncomputable def finalBoundaryDist (P : DistProblem C O Q) {T : ℕ} (hT : 1 ≤ T)
    (dec : Decoder (openSpacetime P T)) (w : Finset (OpenBit Q C T) → ℝ) (Ψ : Finset Q) : ℝ :=
  open Classical in
  ∑ Φ : Finset (OpenBit Q C T) with finalBoundaryQubits P hT dec Φ = Ψ, w Φ

open scoped Classical in
/-- The pushforward law `finalBoundaryDist` of the final-boundary residual support is literally
`IsLocalStochastic` at uniform rate `spacetimeResRate ((r + 1) * max c 2) p` — completely
independent of `T`. -/
theorem isLocalStochastic_finalBoundaryDist (P : DistProblem C O Q) {T r c : ℕ}
    (hT : 1 ≤ T) {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {w : Finset (OpenBit Q C T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1) :
    IsLocalStochastic (finalBoundaryDist P hT dec w)
      (fun _ => SpacetimePeierls.spacetimeResRate ((r + 1) * max c 2) p) where
  nonneg Ψ := sum_nonneg fun Φ _ => hw.nonneg Φ
  sum_eq_one := by
    unfold finalBoundaryDist
    rw [← hw.sum_eq_one]
    exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
  sum_superset_le S := by
    rw [prod_const]
    have hpush : (∑ Ψ : Finset Q with S ⊆ Ψ, finalBoundaryDist P hT dec w Ψ) =
        ∑ Φ : Finset (OpenBit Q C T) with S ⊆ finalBoundaryQubits P hT dec Φ, w Φ := by
      unfold finalBoundaryDist
      symm
      rw [← sum_fiberwise_of_maps_to (g := finalBoundaryQubits P hT dec)
        (t := univ.filter fun Ψ : Finset Q => S ⊆ Ψ)
        (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2⟩)]
      refine sum_congr rfl fun Ψ hΨ => sum_congr ?_ fun _ _ => rfl
      ext Φ
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.mp hΨ).2, h⟩⟩
    rw [hpush]
    exact prob_subset_finalBoundaryQubits_le P hT hdec hrow hcol hw hr S

/-! ### Part 4: Unconditional `U12 spacetime → U16` (`DeltaReduction` / `DeltaReduces`) bridge -/

/-- **Gottesman Theorem 4 + TKY `δ`-reducibility (`U12 spacetime → U16`)**:
`T ≥ 1` rounds of noisy syndrome extraction on `openSpacetime P T` with any cluster-halving
(in particular minimum-weight) decoder `dec` induce an unconditional `DeltaReduction` from an
incomplete noisy circuit `Circ` on `OpenBit Q C T` to an ideal output circuit `Circ'` on `Q`,
with failure bound `Decoder.peierlsFailRate (T * (|Q| + |C|)) ((r + 1) * max c 2) d p` and
time-uniform output residual rate `spacetimeResRate ((r + 1) * max c 2) p` — with **zero**
`(1 - ε)⁻¹` conditioning blowup. -/
noncomputable def openSpacetime_toDeltaReduction {Sem : Type*} (P : DistProblem C O Q)
    {T r c d : ℕ} (hT : 1 ≤ T) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {p : ℝ} (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1)
    {Circ : IncompleteCircuit (OpenBit Q C T) Sem} {Circ' : IncompleteCircuit Q Sem}
    (hsim : ∀ {Φ : Finset (OpenBit Q C T)} {s r_fin : Q → F2},
      P.H *ᵥ s = 0 → P.L *ᵥ s = 0 →
      F2.support r_fin ⊆ finalBoundaryQubits P hT dec Φ →
      totalOpenData T (dec.residualOfSet Φ) = s + r_fin →
      ∀ r : Circ.Real Φ, ∃ r' : Circ'.Real (finalBoundaryQubits P hT dec Φ),
        Circ'.sem r' = Circ.sem r) :
    DeltaReduction Circ Circ' (fun _ => p)
      (fun _ => SpacetimePeierls.spacetimeResRate ((r + 1) * max c 2) p)
      (Decoder.peierlsFailRate (Fintype.card (OpenBit Q C T)) ((r + 1) * max c 2) d p) := by
  classical
  have hr_lt1 : 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p < 1 := by
    have hΔpos : (0 : ℝ) < ((r + 1) * max c 2 : ℕ) := by
      exact_mod_cast (Nat.mul_pos (Nat.succ_pos r) (by omega : 0 < max c 2))
    have hnn : 0 ≤ Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p := by positivity
    linarith
  refine
    { flag := fun Φ => decide (interiorLargeEvent P hT dec d Φ)
      mapPath := finalBoundaryQubits P hT dec
      sim := fun {Φ} hflag r => by
        have hnfail : ¬ interiorLargeEvent P hT dec d Φ := of_decide_eq_false hflag
        obtain ⟨s, r_fin, hsH, hsL, hr_sub, htot⟩ :=
          exists_stab_add_finalBoundary_of_not_interiorLarge P hT hd hdec.1 hnfail
        exact hsim hsH hsL hr_sub htot r
      flag_le := fun {w} hw => by
        have hEq : (univ.filter fun Φ : Finset (OpenBit Q C T) =>
              decide (interiorLargeEvent P hT dec d Φ) = true) =
            univ.filter fun Φ : Finset (OpenBit Q C T) => interiorLargeEvent P hT dec d Φ := by
          ext Φ; simp
        rw [hEq]
        exact prob_interiorLarge_openSpacetime_le P hT hdec hrow hcol hd1 hw hr_lt1
      superset_le := fun {w} hw S => by
        rw [prod_const]
        have hdrop : ∑ Φ : Finset (OpenBit Q C T) with
              decide (interiorLargeEvent P hT dec d Φ) = false ∧
                S ⊆ finalBoundaryQubits P hT dec Φ, w Φ ≤
            ∑ Φ : Finset (OpenBit Q C T) with S ⊆ finalBoundaryQubits P hT dec Φ, w Φ :=
          sum_le_sum_of_subset_of_nonneg
            (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hΦ).2.2⟩)
            fun Φ _ _ => hw.nonneg Φ
        exact hdrop.trans (prob_subset_finalBoundaryQubits_le P hT hdec hrow hcol hw hr S) }

/-- `DeltaReduces` form of `openSpacetime_toDeltaReduction`, achieving Gottesman Theorem 4's
exact target residual rate `≤ p₀ / 3` when `p ≤ (p₀ / (3 (4 e Δ' + 8)))²`. -/
theorem openSpacetime_deltaReduces_div_three {Sem : Type*} (P : DistProblem C O Q)
    {T r c d : ℕ} (hT : 1 ≤ T) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1)
    (hp : p ≤ (p₀ / (3 * (4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) + 8))) ^ 2)
    {Circ : IncompleteCircuit (OpenBit Q C T) Sem} {Circ' : IncompleteCircuit Q Sem}
    (hsim : ∀ {Φ : Finset (OpenBit Q C T)} {s r_fin : Q → F2},
      P.H *ᵥ s = 0 → P.L *ᵥ s = 0 →
      F2.support r_fin ⊆ finalBoundaryQubits P hT dec Φ →
      totalOpenData T (dec.residualOfSet Φ) = s + r_fin →
      ∀ r : Circ.Real Φ, ∃ r' : Circ'.Real (finalBoundaryQubits P hT dec Φ),
        Circ'.sem r' = Circ.sem r) :
    DeltaReduces Circ Circ' (fun _ => p) (fun _ => p₀ / 3)
      (Decoder.peierlsFailRate (Fintype.card (OpenBit Q C T)) ((r + 1) * max c 2) d p) := by
  have hred : DeltaReduces Circ Circ' (fun _ => p)
      (fun _ => SpacetimePeierls.spacetimeResRate ((r + 1) * max c 2) p)
      (Decoder.peierlsFailRate (Fintype.card (OpenBit Q C T)) ((r + 1) * max c 2) d p) :=
    ⟨openSpacetime_toDeltaReduction P hT hd hd1 hdec hrow hcol hr hsim⟩
  exact hred.mono (fun _ => le_rfl)
    (fun _ => SpacetimePeierls.spacetimeResRate_le_div_three hp₀ hp) le_rfl

/-- **Correlated contextual extension of multi-round noisy-syndrome `δ`-reduction**:
embed `T` rounds of noisy syndrome extraction into ANY surrounding circuit `Circ₀` (e.g.
subsequent gates, ancilla factories, or other code blocks) under **arbitrarily correlated** joint
local stochastic noise on `OpenBit Q C T ⊕ Loc₀`! -/
theorem openSpacetime_extend_deltaReduces {Loc₀ Sem₀ Sem SemOut : Type*}
    [Fintype Loc₀] [DecidableEq Loc₀]
    (P : DistProblem C O Q) {T r c d : ℕ} (hT : 1 ≤ T) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1)
    (hp : p ≤ (p₀ / (3 * (4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) + 8))) ^ 2)
    {Circ : IncompleteCircuit (OpenBit Q C T) Sem} {Circ' : IncompleteCircuit Q Sem}
    (hsim : ∀ {Φ : Finset (OpenBit Q C T)} {s r_fin : Q → F2},
      P.H *ᵥ s = 0 → P.L *ᵥ s = 0 →
      F2.support r_fin ⊆ finalBoundaryQubits P hT dec Φ →
      totalOpenData T (dec.residualOfSet Φ) = s + r_fin →
      ∀ r : Circ.Real Φ, ∃ r' : Circ'.Real (finalBoundaryQubits P hT dec Φ),
        Circ'.sem r' = Circ.sem r)
    (combine : Sem → Sem₀ → SemOut) (Circ₀ : IncompleteCircuit Loc₀ Sem₀) (p_ctx : Loc₀ → ℝ) :
    DeltaReduces (Circ.compose combine Circ₀) (Circ'.compose combine Circ₀)
      (Sum.elim (fun _ => p) p_ctx)
      (Sum.elim (fun _ => p₀ / 3) p_ctx)
      (Decoder.peierlsFailRate (Fintype.card (OpenBit Q C T)) ((r + 1) * max c 2) d p) :=
  (openSpacetime_deltaReduces_div_three P hT hd hd1 hdec hrow hcol hp₀ hr hp hsim).extend
    combine Circ₀ p_ctx

/-- **`N`-block simultaneous multi-round noisy-syndrome `δ`-reduction** under arbitrarily
correlated joint local stochastic noise across all `N` blocks: total failure probability is at most
`N * peierlsFailRate`, and every block's exiting residual error has local stochastic rate
`≤ p₀ / 3`. -/
theorem openSpacetime_piReduce_deltaReduces {N : ℕ} {Sem : Fin N → Type*} {SemOut : Type*}
    (P : DistProblem C O Q) {T r c d : ℕ} (hT : 1 ≤ T) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {p p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) * Real.sqrt p ≤ 1)
    (hp : p ≤ (p₀ / (3 * (4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) + 8))) ^ 2)
    {Circ : ∀ i : Fin N, IncompleteCircuit (OpenBit Q C T) (Sem i)}
    {Circ' : ∀ i : Fin N, IncompleteCircuit Q (Sem i)}
    (hsim : ∀ i, ∀ {Φ : Finset (OpenBit Q C T)} {s r_fin : Q → F2},
      P.H *ᵥ s = 0 → P.L *ᵥ s = 0 →
      F2.support r_fin ⊆ finalBoundaryQubits P hT dec Φ →
      totalOpenData T (dec.residualOfSet Φ) = s + r_fin →
      ∀ r : (Circ i).Real Φ, ∃ r' : (Circ' i).Real (finalBoundaryQubits P hT dec Φ),
        (Circ' i).sem r' = (Circ i).sem r)
    (combine : (∀ i : Fin N, Sem i) → SemOut) :
    DeltaReduces (IncompleteCircuit.piCompose combine Circ)
      (IncompleteCircuit.piCompose combine Circ')
      (fun _ => p) (fun _ => p₀ / 3)
      ((N : ℝ) *
        Decoder.peierlsFailRate (Fintype.card (OpenBit Q C T)) ((r + 1) * max c 2) d p) := by
  have hpi := DeltaReduces.piReduce combine
    (C := Circ) (C' := Circ')
    (p := fun _ _ => p) (q := fun _ _ => p₀ / 3)
    (δ := fun _ =>
      Decoder.peierlsFailRate (Fintype.card (OpenBit Q C T)) ((r + 1) * max c 2) d p)
    (fun i => openSpacetime_deltaReduces_div_three P hT hd hd1 hdec hrow hcol hp₀ hr hp (hsim i))
  simpa [sum_const, nsmul_eq_mul] using hpi

end Decomposition

/-! ### Part 5: Circuit-level `T`-round noisy extraction residual bound (without readout) -/

section CircuitExtraction

variable [DecidableEq Q] {S T : ℕ}

/-- Locations of `T` rounds of bounded-depth CNOT syndrome extraction (schedule depth `S`) with
**open final boundary** (no destructive final readout; data qubits exit live after round `T - 1`):
`inl (q, k, t)` is data qubit `q` before step `k ≤ S` of round `t < T`, and `inr (j, t)` is the
ancilla of check `j` in round `t < T`. -/
abbrev OpenExtLoc (Q C : Type*) (S T : ℕ) : Type _ := (Q × Fin (S + 1) × Fin T) ⊕ (C × Fin T)

/-- Data flips of round `t` on qubit `q`. -/
def openRoundFlip (x : OpenExtLoc Q C S T → F2) (q : Q) (t : Fin T) : F2 :=
  ∑ k : Fin (S + 1), x (.inl (q, k, t))

/-- Data flips of rounds strictly before `t`. -/
def openDataBefore (x : OpenExtLoc Q C S T → F2) (t : ℕ) (q : Q) : F2 :=
  ∑ t' : Fin T with t'.val < t, openRoundFlip x q t'

/-- Total live data error exiting round `T - 1`. -/
def openDataAfter (x : OpenExtLoc Q C S T → F2) (q : Q) : F2 :=
  openDataBefore x T q

/-- Measured outcome of check `j` in round `t < T` under schedule `τ : C → Q → Fin S`. -/
def openMeasured (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : OpenExtLoc Q C S T → F2)
    (t : Fin T) (j : C) : F2 :=
  (∑ q, H j q * (openDataBefore x t.val q +
    ∑ k with k.val ≤ (τ j q).val, x (.inl (q, k, t)))) + x (.inr (j, t))

/-- Physical detectors of `T` rounds of noisy syndrome extraction (comparing consecutive rounds,
round `0` against ideal syndrome `0`). -/
def openPhysDet (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : OpenExtLoc Q C S T → F2) :
    C × Fin T → F2 := fun y =>
  openMeasured H τ x y.2 y.1 +
    if h : y.2.val = 0 then 0 else openMeasured H τ x ⟨y.2.val - 1, by omega⟩ y.1

/-- Open-boundary spacetime pattern induced by circuit flips `x : OpenExtLoc Q C S T → F2`. -/
def openBitVec (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : OpenExtLoc Q C S T → F2) :
    OpenBit Q C T → F2
  | .inl (q, t) => openRoundFlip x q t
  | .inr (j, t) =>
      (∑ q, H j q * ∑ k with (τ j q).val < k.val, x (.inl (q, k, t))) + x (.inr (j, t))

/-- Spread of a circuit location onto open-boundary spacetime bits. -/
def openSpread (H : Matrix C Q F2) (τ : C → Q → Fin S) :
    OpenExtLoc Q C S T → Finset (OpenBit Q C T)
  | .inl (q, k, t) => insert (.inl (q, t))
      ((univ.filter fun j => H j q ≠ 0 ∧ (τ j q).val < k.val).image fun j => .inr (j, t))
  | .inr (j, t) => {.inr (j, t)}

/-- Restriction of circuit flips `x` to fault path `ω`. -/
def openRestrictTo (ω : Finset (OpenExtLoc Q C S T)) (x : OpenExtLoc Q C S T → F2) :
    OpenExtLoc Q C S T → F2 :=
  fun l => if l ∈ ω then x l else 0

omit [Fintype Q] [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C] in
private theorem openDataBefore_succ (x : OpenExtLoc Q C S T → F2) (t : Fin T) (q : Q) :
    openDataBefore x (t.val + 1) q = openDataBefore x t.val q + openRoundFlip x q t := by
  unfold openDataBefore
  have hset : (univ.filter fun t' : Fin T => t'.val < t.val + 1) =
      insert t (univ.filter fun t' : Fin T => t'.val < t.val) := by
    ext t'
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [hset, sum_insert (by simp), add_comm]

omit [Fintype Q] [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C] in
private theorem openRoundFlip_split (x : OpenExtLoc Q C S T → F2) (q : Q) (t : Fin T) (a : Fin S) :
    openRoundFlip x q t = (∑ k with k.val ≤ a.val, x (.inl (q, k, t))) +
      ∑ k with a.val < k.val, x (.inl (q, k, t)) := by
  unfold openRoundFlip
  rw [← sum_filter_add_sum_filter_not univ fun k : Fin (S + 1) => k.val ≤ a.val]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext k; simp

omit [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C] in
theorem openMeasured_eq (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : OpenExtLoc Q C S T → F2)
    (t : Fin T) (j : C) :
    openMeasured H τ x t j =
      (H *ᵥ openDataBefore x (t.val + 1)) j + openBitVec H τ x (.inr (j, t)) := by
  simp only [openMeasured, openBitVec, mulVec, dotProduct]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [openDataBefore_succ, openRoundFlip_split x q t (τ j q), ← mul_add, ← add_assoc,
    CharTwo.add_cancel_right]

omit [Fintype O] [DecidableEq Q] in
/-- The physical detectors of the open-boundary extraction circuit equal
`openStH H T *ᵥ openBitVec H τ x`. -/
theorem openPhysDet_eq (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : OpenExtLoc Q C S T → F2) :
    openPhysDet H τ x = openStH H T *ᵥ openBitVec H τ x := by
  funext ⟨j, t⟩
  have hdata : ∑ y : Q × Fin T, openStH H T (j, t) (.inl y) * openBitVec H τ x (.inl y) =
      ∑ q, H j q * openRoundFlip x q t := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single t]
    · simp [openStH, openBitVec]
    · intro t' ht'; simp [openStH, ht']
  have hsynd : ∑ y : C × Fin T, openStH H T (j, t) (.inr y) * openBitVec H τ x (.inr y) =
      openBitVec H τ x (.inr (j, t)) +
        if h : t.val = 0 then 0 else openBitVec H τ x (.inr (j, ⟨t.val - 1, by omega⟩)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single j]
    · simp only [openStH, true_and, ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      by_cases h0 : t.val = 0
      · simp only [h0, ↓reduceDIte, add_zero]
        have hset : (univ.filter fun t' : Fin T => t'.val = 0 ∨ t'.val + 1 = 0) = {t} := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hset, sum_singleton]
      · simp only [h0, ↓reduceDIte]
        have hlt : t.val - 1 < T := by omega
        have hset : (univ.filter fun t' : Fin T => t'.val = t.val ∨ t'.val + 1 = t.val) =
            {t, ⟨t.val - 1, hlt⟩} := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
          omega
        rw [hset, sum_pair (by simp [Fin.ext_iff]; omega)]
    · intro j' hj'
      refine sum_eq_zero fun t' _ => ?_
      simp [openStH, hj']
  change openPhysDet H τ x (j, t) = ∑ b, openStH H T (j, t) b * openBitVec H τ x b
  rw [Fintype.sum_sum_type, hdata, hsynd]
  unfold openPhysDet
  simp only
  rw [openMeasured_eq]
  by_cases h0 : t.val = 0
  · simp only [h0, ↓reduceDIte, add_zero]
    have hdb : openDataBefore x (0 + 1) = fun q => openRoundFlip x q t := by
      funext q
      rw [← h0, openDataBefore_succ]
      simp [openDataBefore, h0]
    rw [hdb]; rfl
  · simp only [h0, ↓reduceDIte]
    rw [openMeasured_eq]
    have hstep : openDataBefore x (t.val + 1) =
        openDataBefore x (t.val - 1 + 1) + fun q => openRoundFlip x q t := by
      funext q
      rw [openDataBefore_succ, show t.val - 1 + 1 = t.val by omega]
      rfl
    rw [hstep, mulVec_add, Pi.add_apply]
    change (H *ᵥ openDataBefore x (t.val - 1 + 1)) j + (∑ q, H j q * openRoundFlip x q t) +
        openBitVec H τ x (.inr (j, t)) +
        ((H *ᵥ openDataBefore x (t.val - 1 + 1)) j +
          openBitVec H τ x (.inr (j, ⟨t.val - 1, by omega⟩))) = _
    ring_nf
    rw [show (2 : F2) = 0 from rfl]
    ring

omit [Fintype C] [Fintype O] [DecidableEq Q] [DecidableEq C] in
/-- The live exiting data error `openDataAfter x` equals `totalOpenData T (openBitVec H τ x)`. -/
theorem openDataAfter_eq (H : Matrix C Q F2) (τ : C → Q → Fin S) (x : OpenExtLoc Q C S T → F2) :
    openDataAfter x = totalOpenData T (openBitVec H τ x) := by
  funext q
  unfold openDataAfter openDataBefore totalOpenData openBitVec
  rw [filter_true_of_mem fun t _ => t.isLt]

omit [Fintype O] in
theorem support_openBitVec_subset (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (x : OpenExtLoc Q C S T → F2) :
    F2.support (openBitVec H τ x) ⊆ (F2.support x).biUnion (openSpread H τ) := by
  intro b hb
  rw [F2.mem_support] at hb
  rw [mem_biUnion]
  rcases b with ⟨q, t⟩ | ⟨j, t⟩
  · simp only [openBitVec, openRoundFlip] at hb
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero hb
    exact ⟨.inl (q, k, t), F2.mem_support.mpr hk, by simp [openSpread]⟩
  · simp only [openBitVec] at hb
    rcases F2.ne_zero_or_ne_zero_of_add hb with hs | ha
    · obtain ⟨q, -, hq⟩ := exists_ne_zero_of_sum_ne_zero hs
      have hHq : H j q ≠ 0 := left_ne_zero_of_mul hq
      obtain ⟨k, hk, hxk⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hq)
      refine ⟨.inl (q, k, t), F2.mem_support.mpr hxk, ?_⟩
      simp only [openSpread]
      exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hHq,
        (mem_filter.mp hk).2⟩, rfl⟩)
    · exact ⟨.inr (j, t), F2.mem_support.mpr ha, by simp [openSpread]⟩

omit [Fintype O] in
theorem support_openBitVec_restrictTo_subset (H : Matrix C Q F2) (τ : C → Q → Fin S)
    (ω : Finset (OpenExtLoc Q C S T)) (x : OpenExtLoc Q C S T → F2) :
    F2.support (openBitVec H τ (openRestrictTo ω x)) ⊆ ω.biUnion (openSpread H τ) :=
  (support_openBitVec_subset H τ _).trans (biUnion_subset_biUnion_of_subset_left _ (by
    intro l hl
    rw [F2.mem_support, openRestrictTo] at hl
    by_contra h
    exact hl (by rw [ite_eq_right h])))

omit [Fintype Q] [Fintype O] in
theorem card_openSpread_le {H : Matrix C Q F2} {c : ℕ} (hcol : ∀ q, hammingNorm (H.col q) ≤ c)
    (τ : C → Q → Fin S) (l : OpenExtLoc Q C S T) : #(openSpread H τ l) ≤ c + 1 := by
  rcases l with ⟨q, k, t⟩ | ⟨j, t⟩
  · simp only [openSpread]
    refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
    exact (card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩).trans
      (hcol q)
  · simp [openSpread]

omit [Fintype O] in
theorem card_openTouch_le {H : Matrix C Q F2} {r : ℕ} (hrow : ∀ j, hammingNorm (H.row j) ≤ r)
    (τ : C → Q → Fin S) (b : OpenBit Q C T) :
    #(univ.filter fun l : OpenExtLoc Q C S T => b ∈ openSpread H τ l) ≤ extK r S := by
  classical
  unfold extK
  rcases b with ⟨q, t⟩ | ⟨j, t⟩
  · have hsub : (univ.filter fun l : OpenExtLoc Q C S T => Sum.inl (q, t) ∈ openSpread H τ l) ⊆
        (univ : Finset (Fin (S + 1))).image fun k => Sum.inl (q, k, t) := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      rcases l with ⟨q', k, t'⟩ | ⟨j', t'⟩
      · simp only [openSpread, mem_insert, Sum.inl.injEq, Prod.mk.injEq, mem_image, reduceCtorEq,
          and_false, exists_false, or_false] at hl'
        obtain ⟨rfl, rfl⟩ := hl'
        exact mem_image_of_mem _ (mem_univ k)
      · simp [openSpread] at hl'
    have hcard : #((univ : Finset (Fin (S + 1))).image fun k =>
        (Sum.inl (q, k, t) : OpenExtLoc Q C S T)) ≤ S + 1 :=
      card_image_le.trans (by simp)
    have hle := (card_le_card hsub).trans hcard
    have h1 : S + 1 ≤ (r + 1) * (S + 1) + 1 := by nlinarith
    omega
  · let A : Finset (Q × Fin (S + 1)) :=
      (univ.filter fun q => H j q ≠ 0) ×ˢ (univ : Finset (Fin (S + 1)))
    have hsub : (univ.filter fun l : OpenExtLoc Q C S T => Sum.inr (j, t) ∈ openSpread H τ l) ⊆
        insert (.inr (j, t)) (A.image fun qk => .inl (qk.1, qk.2, t)) := by
      intro l hl
      have hl' := (mem_filter.mp hl).2
      rcases l with ⟨q', k, t'⟩ | ⟨j', t'⟩
      · simp only [openSpread, mem_insert, reduceCtorEq, mem_image, Sum.inr.injEq, Prod.mk.injEq,
          false_or] at hl'
        obtain ⟨j'', hj'', rfl, rfl⟩ := hl'
        refine mem_insert_of_mem (mem_image.mpr ⟨(q', k), ?_, rfl⟩)
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj'').2.1⟩, mem_univ _⟩
      · simp only [openSpread, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hl'
        obtain ⟨rfl, rfl⟩ := hl'
        exact mem_insert_self _ _
    have hA : #A ≤ r * (S + 1) := by
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right (S + 1) (hrow j)
    have hle := (card_le_card hsub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans hA) 1))
    nlinarith

open scoped Classical in
/-- **Circuit-level Gottesman Theorem 4 residual & failure bounds**:
run `T ≥ 1` rounds of the explicit bounded-depth CNOT extraction circuit (`OpenExtLoc Q C S T`,
schedule `τ` of depth `S`, NO final destructive readout) under circuit local stochastic noise `w`
at rate `p` with adversarial flip kernel `κ`. Then the induced open-boundary spacetime bit law is
local stochastic at rate `extRate r c S p = (extK r S * p)^(1 / (c + 1))`, so:
1. the interior failure event has probability at most
   `peierlsFailRate (T (|Q| + |C|)) ((r + 1) * max c 2) d (extRate r c S p)`;
2. the final-boundary residual support on the live exiting data qubits is unconditionally local
   stochastic at rate `spacetimeResRate ((r + 1) * max c 2) (extRate r c S p)` — independent of `T`!
-/
theorem prob_openExt_subset_finalBoundaryQubits_le (P : DistProblem C O Q) (τ : C → Q → Fin S)
    {r c : ℕ} (hT : 1 ≤ T) {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {w : Finset (OpenExtLoc Q C S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (OpenExtLoc Q C S T) → (OpenExtLoc Q C S T → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1)
    (hp0 : 0 ≤ p) (hp1 : (extK r S : ℝ) * p ≤ 1)
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) *
      Real.sqrt (extRate r c S p) ≤ 1) (Qsub : Finset Q) :
    ∑ ω, ∑ x, (if Qsub ⊆ finalBoundaryQubits P hT dec
        (F2.support (openBitVec P.H τ (openRestrictTo ω x)))
        then w ω * κ ω x else 0) ≤
      SpacetimePeierls.spacetimeResRate ((r + 1) * max c 2) (extRate r c S p) ^ Qsub.card := by
  set E : Finset (OpenExtLoc Q C S T) → (OpenExtLoc Q C S T → F2) → Finset (OpenBit Q C T) :=
    fun ω x => F2.support (openBitVec P.H τ (openRestrictTo ω x))
  have hLS : IsLocalStochastic (inducedWeight w κ E) fun _ => extRate r c S p :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (openSpread P.H τ)
      (fun ω x => support_openBitVec_restrictTo_subset P.H τ ω x) (Nat.succ_pos c)
      (card_openSpread_le hcol τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_openTouch_le hrow τ b) hp0)
      (extRate_nonneg r c S hp0) (extRate_le_one r c S hp0 hp1) (extRate_pow r c S hp0).ge
  rw [← sum_inducedWeight_filter w κ E (fun Φ => Qsub ⊆ finalBoundaryQubits P hT dec Φ)]
  exact prob_subset_finalBoundaryQubits_le P hT hdec hrow hcol hLS hr Qsub

open scoped Classical in
/-- Circuit-level interior failure probability bound for `OpenExtLoc Q C S T`. -/
theorem prob_openExt_interiorLarge_le (P : DistProblem C O Q) (τ : C → Q → Fin S)
    {r c d : ℕ} (hT : 1 ≤ T) {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    (hd1 : 1 ≤ d) {w : Finset (OpenExtLoc Q C S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (OpenExtLoc Q C S T) → (OpenExtLoc Q C S T → F2) → ℝ}
    (hκ0 : ∀ ω x, 0 ≤ κ ω x) (hκ1 : ∀ ω, ∑ x, κ ω x = 1)
    (hp0 : 0 ≤ p) (hp1 : (extK r S : ℝ) * p ≤ 1)
    (hr : 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) *
      Real.sqrt (extRate r c S p) < 1) :
    ∑ ω, ∑ x, (if interiorLargeEvent P hT dec d
        (F2.support (openBitVec P.H τ (openRestrictTo ω x)))
        then w ω * κ ω x else 0) ≤
      Decoder.peierlsFailRate (Fintype.card (OpenBit Q C T)) ((r + 1) * max c 2) d
        (extRate r c S p) := by
  set E : Finset (OpenExtLoc Q C S T) → (OpenExtLoc Q C S T → F2) → Finset (OpenBit Q C T) :=
    fun ω x => F2.support (openBitVec P.H τ (openRestrictTo ω x))
  have hLS : IsLocalStochastic (inducedWeight w κ E) fun _ => extRate r c S p :=
    isLocalStochastic_inducedWeight hw hκ0 hκ1 (openSpread P.H τ)
      (fun ω x => support_openBitVec_restrictTo_subset P.H τ ω x) (Nat.succ_pos c)
      (card_openSpread_le hcol τ) (mul_nonneg (Nat.cast_nonneg _) hp0)
      (fun b => by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_openTouch_le hrow τ b) hp0)
      (extRate_nonneg r c S hp0) (extRate_le_one r c S hp0 hp1) (extRate_pow r c S hp0).ge
  rw [← sum_inducedWeight_filter w κ E (fun Φ => interiorLargeEvent P hT dec d Φ)]
  exact prob_interiorLarge_openSpacetime_le P hT hdec hrow hcol hd1 hLS hr

/-- **Circuit-level Gottesman Theorem 4 `δ`-reduction (`OpenExtLoc Q C S T → Q`)**:
under a fixed circuit fault realization `x_max` (or worst-case bit flips on faulty locations,
`openRestrictTo ω x`), `T ≥ 1` rounds of explicit bounded-depth CNOT extraction reduce
unconditionally to live data errors on `Q` at rate `≤ p₀ / 3`, with failure bound
`peierlsFailRate (T * (|Q| + |C|)) ((r + 1) * max c 2) d (extRate r c S p)`. -/
theorem openExt_deltaReduces_div_three {Sem : Type*} (P : DistProblem C O Q) (τ : C → Q → Fin S)
    (x : OpenExtLoc Q C S T → F2) {r c d : ℕ} (hT : 1 ≤ T) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {dec : Decoder (openSpacetime P T)} (hdec : dec.IsClusterHalving)
    (hrow : ∀ j, hammingNorm (P.H.row j) ≤ r) (hcol : ∀ q, hammingNorm (P.H.col q) ≤ c)
    {p p₀ : ℝ} (hp0 : 0 ≤ p) (hp₀ : 0 ≤ p₀) (hp1 : (extK r S : ℝ) * p ≤ 1)
    (hr : 4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) *
      Real.sqrt (extRate r c S p) ≤ 1)
    (hp_res : extRate r c S p ≤
      (p₀ / (3 * (4 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) + 8))) ^ 2)
    {Circ : IncompleteCircuit (OpenExtLoc Q C S T) Sem} {Circ' : IncompleteCircuit Q Sem}
    (hsim : ∀ {ω : Finset (OpenExtLoc Q C S T)} {s r_fin : Q → F2},
      let Φ := F2.support (openBitVec P.H τ (openRestrictTo ω x))
      P.H *ᵥ s = 0 → P.L *ᵥ s = 0 →
      F2.support r_fin ⊆ finalBoundaryQubits P hT dec Φ →
      openDataAfter (openRestrictTo ω x) +
        totalOpenData T (dec.decode (openPhysDet P.H τ (openRestrictTo ω x))) = s + r_fin →
      ∀ r : Circ.Real ω, ∃ r' : Circ'.Real (finalBoundaryQubits P hT dec Φ),
        Circ'.sem r' = Circ.sem r) :
    DeltaReduces Circ Circ' (fun _ => p) (fun _ => p₀ / 3)
      (Decoder.peierlsFailRate (Fintype.card (OpenBit Q C T)) ((r + 1) * max c 2) d
        (extRate r c S p)) := by
  classical
  have hr_lt1 : 2 * Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) *
      Real.sqrt (extRate r c S p) < 1 := by
    have hnn : 0 ≤ Real.exp 1 * (((r + 1) * max c 2 : ℕ) : ℝ) *
        Real.sqrt (extRate r c S p) := by positivity
    linarith
  let κ : Finset (OpenExtLoc Q C S T) → (OpenExtLoc Q C S T → F2) → ℝ :=
    fun _ y => if y = x then 1 else 0
  have hκ0 : ∀ ω y, 0 ≤ κ ω y := fun _ y => by simp only [κ]; split_ifs <;> norm_num
  have hκ1 : ∀ ω, ∑ y, κ ω y = 1 := fun _ => by simp [κ]
  refine ⟨
    { flag := fun ω => decide (interiorLargeEvent P hT dec d
        (F2.support (openBitVec P.H τ (openRestrictTo ω x))))
      mapPath := fun ω => finalBoundaryQubits P hT dec
        (F2.support (openBitVec P.H τ (openRestrictTo ω x)))
      sim := fun {ω} hflag r => by
        have hnfail := of_decide_eq_false hflag
        obtain ⟨s, r_fin, hsH, hsL, hr_sub, htot⟩ :=
          exists_stab_add_finalBoundary_of_not_interiorLarge P hT hd hdec.1 hnfail
        have htot' : openDataAfter (openRestrictTo ω x) +
            totalOpenData T (dec.decode (openPhysDet P.H τ (openRestrictTo ω x))) = s + r_fin := by
          rw [openDataAfter_eq P.H τ, openPhysDet_eq P.H τ, ← htot]
          funext q
          simp only [totalOpenData, Decoder.residualOfSet, F2.indicator_support, Pi.add_apply,
            openSpacetime, sum_add_distrib]
        exact hsim hsH hsL hr_sub htot' r
      flag_le := fun {w} hw => by
        have hrew : (∑ ω : Finset (OpenExtLoc Q C S T) with
              decide (interiorLargeEvent P hT dec d
                (F2.support (openBitVec P.H τ (openRestrictTo ω x)))) = true, w ω) =
            ∑ ω, ∑ y, if interiorLargeEvent P hT dec d
                (F2.support (openBitVec P.H τ (openRestrictTo ω y)))
                then w ω * κ ω y else 0 := by
          rw [sum_filter]
          refine sum_congr rfl fun ω _ => ?_
          rw [Fintype.sum_eq_single x]
          · simp [κ]
          · intro y hy; simp [κ, hy]
        rw [hrew]
        exact prob_openExt_interiorLarge_le P τ hT hdec hrow hcol hd1 hw hκ0 hκ1 hp0 hp1 hr_lt1
      superset_le := fun {w} hw Qsub => by
        rw [prod_const]
        have hdrop : ∑ ω : Finset (OpenExtLoc Q C S T) with
              decide (interiorLargeEvent P hT dec d
                (F2.support (openBitVec P.H τ (openRestrictTo ω x)))) = false ∧
              Qsub ⊆ finalBoundaryQubits P hT dec
                (F2.support (openBitVec P.H τ (openRestrictTo ω x))), w ω ≤
            ∑ ω, ∑ y, if Qsub ⊆ finalBoundaryQubits P hT dec
                (F2.support (openBitVec P.H τ (openRestrictTo ω y)))
                then w ω * κ ω y else 0 := by
          have h1 : ∑ ω : Finset (OpenExtLoc Q C S T) with
                decide (interiorLargeEvent P hT dec d
                  (F2.support (openBitVec P.H τ (openRestrictTo ω x)))) = false ∧
                Qsub ⊆ finalBoundaryQubits P hT dec
                  (F2.support (openBitVec P.H τ (openRestrictTo ω x))), w ω ≤
              ∑ ω : Finset (OpenExtLoc Q C S T) with
                Qsub ⊆ finalBoundaryQubits P hT dec
                  (F2.support (openBitVec P.H τ (openRestrictTo ω x))), w ω :=
            sum_le_sum_of_subset_of_nonneg
              (fun ω hω => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2.2⟩)
              fun ω _ _ => hw.nonneg ω
          refine h1.trans_eq ?_
          rw [sum_filter]
          refine sum_congr rfl fun ω _ => ?_
          rw [Fintype.sum_eq_single x]
          · simp [κ]
          · intro y hy; simp [κ, hy]
        have h2 := prob_openExt_subset_finalBoundaryQubits_le P τ hT hdec hrow hcol hw hκ0 hκ1
          hp0 hp1 hr Qsub
        have h3 : SpacetimePeierls.spacetimeResRate ((r + 1) * max c 2) (extRate r c S p) ^
            Qsub.card ≤ (p₀ / 3) ^ Qsub.card :=
          pow_le_pow_left₀ (SpacetimePeierls.spacetimeResRate_nonneg _ _)
            (SpacetimePeierls.spacetimeResRate_le_div_three hp₀ hp_res) Qsub.card
        exact (hdrop.trans h2).trans h3 }⟩

end CircuitExtraction

end OpenSpacetime
