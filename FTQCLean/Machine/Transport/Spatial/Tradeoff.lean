/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.PartitionBound
import FTQCLean.Quantum.Code.Locality.CutRank

/-!
# A transport tradeoff from correctable regions

One nonzero codeword suffices. Let `E` be a list of links paying for its Schmidt ranks across
spatial cuts, with total Manhattan length `W`. If at most `B L` links cross any square of side
`L`, then a code of dimension at least `2^k`, distance at least `d ≥ 2`, on `n` distinct
integer sites satisfies

* `k L² ≤ 2 ∑ e, separated L e` whenever `L² < d`;
* `k² d ≤ 27 B n W`.

The second bound allows many more physical atoms than data sites. First average over all shifts
of a coarse square tiling, and recursively subdivide *only* the tiles with at least `d` data sites.
The contribution of the subdivisions is controlled by the sum of the numbers of data sites,
even on an unbounded plane with a nonuniform distribution of ancillas.

The use of correctable partitions follows Baspin, Fawzi and Shayeghi, arXiv:2302.04317,
Theorems 23–24. Compare also arXiv:2609.39705v3, Appendix D.4, for fixed hardware graphs.
Here both the endpoints of links and the data layout may vary with the branch.
-/

open Finset ManyBody

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {pos : ι → Point} {Q : QCode (∀ i, X i)} {ψ : (∀ i, X i) → ℂ}
  {E : List Link} {k d B : ℕ}

/-- The links of a branch pay for every finite spatial cut. No codes or distances enter this
definition. A tensor product needs no links, a crossing CZ or a crossing qubit needs one. -/
def Pays (pos : ι → Point) (E : List Link) (ψ : (∀ i, X i) → ℂ) : Prop :=
  ∀ U, cutRank (sites pos U) ψ ≤ 2 ^ crossings E U

private theorem bits_le (hk : 2 ^ k ≤ Module.finrank ℂ Q) : k ≤ Q.regionBits univ := by
  exact (Nat.clog_pow 2 k (by decide)).symm.le.trans
    (Nat.clog_mono_right 2 (hk.trans Q.finrank_le_regionRank_univ))

private theorem Pays.local_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hd : Q.DistGE d) (U : Finset Point) (hU : (sites pos U).card < d) :
    Q.regionBits (sites pos U) ≤ crossings E U :=
  Nat.clog_le_of_le_pow ((QCode.regionRank_le_cutRank (hd _ hU) hc hne).trans (h U))

/-- Successful preparation forces the same total cost across
every partition into correctable cells. -/
theorem Pays.cutDemand (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) : CutDemand pos E d k := by
  intro F hf
  have ht := Q.regionBits_biUnion_le F (sites pos) hf.disjoint
  rw [hf.cover] at ht
  exact (bits_le hk).trans (ht.trans (sum_le_sum fun U hu =>
    h.local_bound hc hne hd U (hf.small U hu)))

/-- Exact shifted-grid inequality. Unlike the sum of lengths, the right side gives no extra
credit to a link once one of its coordinate displacements reaches `L`. -/
theorem Pays.separated_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hp : Function.Injective pos)
    {L : ℕ} (hL : 0 < L) (hsmall : L ^ 2 < d) :
    k * L ^ 2 ≤ 2 * (E.map (separated L)).sum :=
  (h.cutDemand hc hne hk hd).separated_bound hp hL hsmall

/-- This form counts total work, with each individual link charged at most `L`. -/
theorem Pays.clipped_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hp : Function.Injective pos)
    {L : ℕ} (hL : 0 < L) (hsmall : L ^ 2 < d) :
    k * L ≤ 2 * (E.map fun e ↦ min L (length e)).sum :=
  (h.cutDemand hc hne hk hd).clipped_bound hp hL hsmall

/-- **All dyadic scales.** Sparse tiles pay just their crossing counts. Dense tiles pay at
most three times their data count times the side length and the boundary coefficient, divided
by the distance. -/
theorem Pays.adaptive_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hd' : 2 ≤ d)
    (hp : Function.Injective pos) (hb : BoundaryBound E B) (t : ℕ) :
    d * k * 2 ^ t ≤ 2 * d * work E + 3 * (B * Fintype.card ι) * (2 ^ t) ^ 2 :=
  (h.cutDemand hc hne hk hd).adaptive_bound hd' hp hb t

/-- **Work versus boundary capacity.** For one nonzero codeword of a possibly nonadditive
code on distinct integer sites, the product of total link length and boundary coefficient
is at least `k² d / (27 n)`. No assumption is made on the number or location of idle sites. -/
theorem Pays.work_bound (h : Pays pos E ψ) (hc : ψ ∈ Q) (hne : ψ ≠ 0)
    (hk : 2 ^ k ≤ Module.finrank ℂ Q) (hd : Q.DistGE d) (hd' : 2 ≤ d)
    (hp : Function.Injective pos) (hb : BoundaryBound E B) :
    k ^ 2 * d ≤ 27 * (B * Fintype.card ι) * work E :=
  (h.cutDemand hc hne hk hd).work_bound hd' hp hb

end AtomArray.Transport
