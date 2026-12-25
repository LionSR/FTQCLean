/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGPLogicalBasis
import FTQCLean.Stabilizer.HGPTannerGraph

/-!
# Parallel teleportation from a hypergraph product memory: supports and qubit count

Xu et al., arXiv:2308.08648, SI § *Parallel teleportation* (and main text, *Architecture*):
for the hypergraph product `(H, H)` of a classical `[n₀, k₀]` code with `ker Hᵀ = 0`, the
canonical logical `X` operators are labelled by `[k₀] × [k₀]` and each is supported on one line of
the `n₀ × n₀` grid, so `m ≤ k₀` logical qubits with distinct line coordinates can be teleported
simultaneously through disjoint ancilla patches. With `m = O(√k / polylog)` ancilla patches of
size `O(√k d_comp)` the total qubit count stays `O(k)` ("constant space overhead").

## Main statements

* `HGPTeleport.card_qubits_hgp`, `numLogical_hgp_self`, `card_add_finrank`: the code `(H, H)`
  with `ker Hᵀ = 0` has `n₀² + r₀²` qubits, `k = k₀²` logical qubits and `r₀ + k₀ = n₀`.
* `HGPTeleport.card_qubits_le`: if `R n₀ ≤ k₀` then `n₀² + r₀² ≤ (2/R²) k`.
* `HGPTeleport.total_qubits_le`: adding `m` ancilla patches of at most `c k₀ d` qubits each, with
  `m d ≤ k₀`, the total is at most `(2/R² + c) k`.
* `HGPTeleport.hgpCanonicalX_support`, `hgpCanonicalX_mul_eq_zero`: the canonical logical
  `X̄_{(a,b)}` is supported on line `a` of the `n₀ × n₀` block; two of them with different line
  coordinates have disjoint supports. `pairwise_disjoint_of_injective`: any family
  `a ↦ X̄_{(a, f a)}`, one per line, has pairwise disjoint supports, which is the condition under
  which the source performs the `m ≤ k₀` lattice surgeries simultaneously.

**Scope restriction (qubit count and supports only):** the merged code of the simultaneous
surgeries, its dressed distance, and the logical action of the parallel teleportation circuit are
not formalized; the single-patch statements are in `FT/HGPSurgery*.lean`. The "constant space
overhead" is the qubit count above; the threshold theorem it rests on (single-shot decoding of
hypergraph product codes under local stochastic noise) is not formalized. In the library's
convention `X̄_{(a,b)} = e_a ⊗ b_b` lies on a row of the grid, where the source says column.
Documented in `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Module Matrix

namespace HGPTeleport

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]

omit [DecidableEq r] [DecidableEq n] in
/-- The hypergraph product `(H, H)` has `n₀² + r₀²` physical qubits. -/
theorem card_qubits_hgp :
    Fintype.card ((n × n) ⊕ (r × r)) = Fintype.card n ^ 2 + Fintype.card r ^ 2 := by
  simp [Fintype.card_sum, Fintype.card_prod, sq]

/-- With `ker Hᵀ = 0`, the hypergraph product `(H, H)` encodes `k = k₀²` logical qubits
(arXiv:2308.08648, SI § *Parallel teleportation*: "`k₀ = √k`"). -/
theorem numLogical_hgp_self (H : Matrix r n F2) (hT : LinearCode.ofCheck Hᵀ = ⊥) :
    (CSSCode.hgp H H).toStabCode.numLogical = finrank F2 (LinearCode.ofCheck H) ^ 2 := by
  rw [CSSCode.numLogical_hgp, hT, finrank_bot, mul_zero, add_zero, sq]

omit [DecidableEq r] [DecidableEq n] in
/-- With `ker Hᵀ = 0`: `r₀ + k₀ = n₀`. -/
theorem card_add_finrank (H : Matrix r n F2) (hT : LinearCode.ofCheck Hᵀ = ⊥) :
    Fintype.card r + finrank F2 (LinearCode.ofCheck H) = Fintype.card n := by
  have := finrank_ofCheck_transpose_add H
  rw [hT, finrank_bot, zero_add] at this
  omega

/-- **Rate of the memory block** (arXiv:2308.08648, constant space overhead): if the classical code
has rate at least `R > 0`, `R n₀ ≤ k₀`, and `ker Hᵀ = 0`, then the hypergraph product `(H, H)` has
at most `(2/R²) k` physical qubits. -/
theorem card_qubits_le (H : Matrix r n F2) (hT : LinearCode.ofCheck Hᵀ = ⊥) {R : ℝ}
    (hR : 0 < R) (hrate : R * Fintype.card n ≤ finrank F2 (LinearCode.ofCheck H)) :
    (Fintype.card ((n × n) ⊕ (r × r)) : ℝ) ≤
      2 / R ^ 2 * (CSSCode.hgp H H).toStabCode.numLogical := by
  rw [card_qubits_hgp, numLogical_hgp_self H hT]
  have hsum := card_add_finrank H hT
  have hr : (Fintype.card r : ℝ) ≤ Fintype.card n := by exact_mod_cast (by omega : _ ≤ _)
  have hn0 : (0 : ℝ) ≤ Fintype.card r := Nat.cast_nonneg _
  have hk : (R * Fintype.card n) ^ 2 ≤ (finrank F2 (LinearCode.ofCheck H) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrate 2
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hr2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn0 hr 2) (sq_nonneg R)
  nlinarith

/-- **Constant space overhead, the qubit count** (arXiv:2308.08648, SI § *Parallel teleportation*):
with `m` ancilla patches of at most `c k₀ d` qubits each and `m d ≤ k₀` (`m = O(√k/d_comp)`), the
memory block and the ancillas together have at most `(2/R² + c) k` physical qubits. -/
theorem total_qubits_le (H : Matrix r n F2) (hT : LinearCode.ofCheck Hᵀ = ⊥) {R c : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c)
    (hrate : R * Fintype.card n ≤ finrank F2 (LinearCode.ofCheck H)) {m d : ℕ}
    (hmd : m * d ≤ finrank F2 (LinearCode.ofCheck H)) (ancilla : Fin m → ℕ)
    (hanc : ∀ i, (ancilla i : ℝ) ≤ c * finrank F2 (LinearCode.ofCheck H) * d) :
    (Fintype.card ((n × n) ⊕ (r × r)) : ℝ) + ∑ i, (ancilla i : ℝ) ≤
      (2 / R ^ 2 + c) * (CSSCode.hgp H H).toStabCode.numLogical := by
  have h1 := card_qubits_le H hT hR hrate
  set k₀ : ℕ := finrank F2 (LinearCode.ofCheck H)
  have h2 : ∑ i, (ancilla i : ℝ) ≤ c * k₀ ^ 2 := by
    calc ∑ i, (ancilla i : ℝ) ≤ ∑ _i : Fin m, c * k₀ * d := Finset.sum_le_sum fun i _ => hanc i
      _ = c * k₀ * (m * d) := by simp; ring
      _ ≤ c * k₀ * k₀ := by
        gcongr
        exact_mod_cast hmd
      _ = c * k₀ ^ 2 := by ring
  rw [numLogical_hgp_self H hT] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

variable {A : Matrix r n F2} {I : Finset n}

omit [Fintype r] [DecidableEq r] in
/-- The canonical `X̄_{(a,b)}` of `(H, H)` is supported on line `a` of the `n₀ × n₀` block and
vanishes on the `r₀ × r₀` block (arXiv:2308.08648, SI § *Parallel teleportation*, "has support
only in the `j`-th column"). -/
theorem hgpCanonicalX_support (hA : (LinearCode.ofCheck A).IsInfoSet I) (q : I × I)
    (x : (n × n) ⊕ (r × r)) (hx : hgpCanonicalX hA hA q x ≠ 0) :
    ∃ p : n × n, x = Sum.inl p ∧ p.1 = q.1.val := by
  rcases x with p | p
  · refine ⟨p, rfl, ?_⟩
    by_contra h
    exact hx (by simp [hgpCanonicalX, hgpLogicalX, h])
  · exact absurd (by simp [hgpCanonicalX, hgpLogicalX]) hx

omit [Fintype r] [DecidableEq r] in
/-- Two canonical logical `X` operators on different lines have disjoint supports. -/
theorem hgpCanonicalX_mul_eq_zero (hA : (LinearCode.ofCheck A).IsInfoSet I) {q q' : I × I}
    (h : q.1 ≠ q'.1) (x : (n × n) ⊕ (r × r)) :
    hgpCanonicalX hA hA q x * hgpCanonicalX hA hA q' x = 0 := by
  by_contra hne
  obtain ⟨p, rfl, hp⟩ := hgpCanonicalX_support hA q x (left_ne_zero_of_mul hne)
  obtain ⟨p', hp', hp''⟩ := hgpCanonicalX_support hA q' _ (right_ne_zero_of_mul hne)
  cases hp'
  exact h (Subtype.ext (hp.symm.trans hp''))

omit [Fintype r] [DecidableEq r] in
/-- **Simultaneous teleportation** (arXiv:2308.08648, SI § *Parallel teleportation*): for any
choice `f` of one logical qubit `(a, f a)` per line `a` (`m ≤ k₀` of them), the canonical logical
`X` operators have pairwise disjoint supports, so the ancilla patches act on disjoint qubits. -/
theorem pairwise_disjoint_of_injective (hA : (LinearCode.ofCheck A).IsInfoSet I) {ι : Type*}
    (g : ι → I × I) (hg : Function.Injective fun i => (g i).1) :
    Pairwise fun i j => ∀ x, hgpCanonicalX hA hA (g i) x * hgpCanonicalX hA hA (g j) x = 0 :=
  fun _ _ hij x => hgpCanonicalX_mul_eq_zero hA (fun h => hij (hg h)) x

omit [Fintype r] [DecidableEq r] [DecidableEq n] in
/-- At most `k₀ = √k` logical qubits can be chosen with pairwise distinct lines. -/
theorem card_le_of_injective (hA : (LinearCode.ofCheck A).IsInfoSet I) {ι : Type*} [Fintype ι]
    (g : ι → I × I) (hg : Function.Injective fun i => (g i).1) :
    Fintype.card ι ≤ finrank F2 (LinearCode.ofCheck A) := by
  have := Fintype.card_le_of_injective _ hg
  simpa [LinearCode.IsInfoSet.card_eq_finrank hA] using this

end HGPTeleport
