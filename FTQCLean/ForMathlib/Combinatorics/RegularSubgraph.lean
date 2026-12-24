/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Basic

/-!
# Regular subgraphs via Chevalley–Warning (Alon–Friedland–Kalai)

Let `p` be a prime and consider a (multi-, hyper-)graph given by the sets `inc v` of edges at each
vertex `v`.

**Theorem** (`RegularSubgraph.exists_dvd`). If there are more than `(p - 1) |V|` edges, there is a
nonempty set of edges `F` meeting every vertex in a multiple of `p` edges.

**Corollary** (`RegularSubgraph.exists_regular`). If moreover every vertex has degree at most
`2p - 1`, every vertex meets `0` or `p` edges of `F`: the graph contains a nonempty
`p`-regular subgraph. For simple graphs: average degree `> 2p - 2` and maximum degree `≤ 2p - 1`
force a `p`-regular subgraph.

**Proof.** Over `𝔽_p`, the polynomials `f_v = ∑_{e ∋ v} x_e^{p - 1}` have total degree sum
`(p - 1) |V| < |E|`, so by the Chevalley–Warning theorem the number of common zeros is divisible
by `p`. Since `0` is a common zero, there is a nonzero one `x`; by Fermat, `f_v(x)` counts the
edges at `v` in `F = supp x`, modulo `p`.

## References

* N. Alon, S. Friedland and G. Kalai, *Regular subgraphs of almost regular graphs*, J. Combin.
  Theory Ser. B 37 (1984).
* N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), §2.
-/

open Finset MvPolynomial

namespace RegularSubgraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- **Alon–Friedland–Kalai.** More than `(p - 1)|V|` edges force a nonempty edge set meeting every
vertex in a multiple of `p` edges. -/
theorem exists_dvd (p : ℕ) [hp : Fact p.Prime] (inc : V → Finset E)
    (hE : (p - 1) * Fintype.card V < Fintype.card E) :
    ∃ F : Finset E, F.Nonempty ∧ ∀ v, p ∣ #(inc v ∩ F) := by
  classical
  have hp1 : 1 ≤ p - 1 := by have := hp.out.two_le; omega
  set f : V → MvPolynomial E (ZMod p) := fun v => ∑ e ∈ inc v, X e ^ (p - 1)
  have hdeg : ∀ v, (f v).totalDegree ≤ p - 1 := by
    intro v
    refine totalDegree_finsetSum_le fun e _ => ?_
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X, mul_one]
  have hlt : ∑ v, (f v).totalDegree < Fintype.card E := by
    calc ∑ v, (f v).totalDegree ≤ ∑ _v : V, (p - 1) := sum_le_sum fun v _ => hdeg v
      _ = (p - 1) * Fintype.card V := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ < Fintype.card E := hE
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt p hlt
  have hzero : ∀ v, eval 0 (f v) = 0 := by
    intro v
    simp only [f, map_sum, map_pow, eval_X, Pi.zero_apply]
    rw [zero_pow (by omega), sum_const_zero]
  set z : {x : E → ZMod p // ∀ v, eval x (f v) = 0} := ⟨0, hzero⟩
  have hcard : 1 < Fintype.card {x : E → ZMod p // ∀ v, eval x (f v) = 0} := by
    have hpos : 0 < Fintype.card {x : E → ZMod p // ∀ v, eval x (f v) = 0} :=
      Fintype.card_pos_iff.mpr ⟨z⟩
    have := Nat.le_of_dvd hpos hdvd
    have := hp.out.two_le
    omega
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hcard z
  set x := y.val
  have hx0 : x ≠ 0 := fun h => hy (Subtype.ext h)
  refine ⟨univ.filter (x · ≠ 0), ?_, fun v => ?_⟩
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hx0
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  · have hv := y.property v
    simp only [f, map_sum, map_pow, eval_X] at hv
    have hsum : ∑ e ∈ inc v, x e ^ (p - 1) = (#(inc v ∩ univ.filter (x · ≠ 0)) : ZMod p) := by
      have h1 : ∑ e ∈ (inc v).filter (x · ≠ 0), x e ^ (p - 1) =
          (#((inc v).filter (x · ≠ 0)) : ZMod p) := by
        rw [sum_congr rfl fun e he => ZMod.pow_card_sub_one_eq_one (mem_filter.mp he).2,
          sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ e ∈ (inc v).filter (fun e => ¬ x e ≠ 0), x e ^ (p - 1) = 0 :=
        sum_eq_zero fun e he => by
          rw [not_not.mp (mem_filter.mp he).2, zero_pow (by omega)]
      rw [← sum_filter_add_sum_filter_not (inc v) (x · ≠ 0), h1, h2, add_zero]
      congr 2
      ext e; simp
    rw [← ZMod.natCast_eq_zero_iff, ← hsum]
    exact hv

/-- **Regular subgraphs.** If moreover every vertex has degree at most `2p - 1`, the edge set `F`
meets every vertex in `0` or `p` edges. -/
theorem exists_regular (p : ℕ) [hp : Fact p.Prime] (inc : V → Finset E)
    (hE : (p - 1) * Fintype.card V < Fintype.card E) (hmax : ∀ v, #(inc v) ≤ 2 * p - 1) :
    ∃ F : Finset E, F.Nonempty ∧ ∀ v, #(inc v ∩ F) = 0 ∨ #(inc v ∩ F) = p := by
  obtain ⟨F, hF, hdvd⟩ := exists_dvd p inc hE
  refine ⟨F, hF, fun v => ?_⟩
  obtain ⟨c, hc⟩ := hdvd v
  have hle : #(inc v ∩ F) ≤ 2 * p - 1 := (card_le_card inter_subset_left).trans (hmax v)
  have hp2 := hp.out.two_le
  rcases c with _ | _ | c
  · left; simpa using hc
  · right; simpa using hc
  · exfalso
    rw [hc] at hle
    have : 2 * p ≤ p * (c + 1 + 1) := by nlinarith
    omega

end RegularSubgraph
