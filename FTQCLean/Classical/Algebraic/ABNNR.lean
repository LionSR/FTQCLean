/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.TannerCodes

/-!
# Distance amplification by expanders (Alon–Bruck–Naor–Naor–Roth)

Let `G` be a `d`-regular `λ`-spectral expander on `n` vertices and `x : V → A` a word. The
*amplified* word puts at every vertex `v` the symbols of `x` on the neighbours of `v`:
`amp x v = (u ↦ x u if u ~ v, else 0)`, a word over the alphabet `A^d`. A vertex `v` carries the
zero symbol exactly when no neighbour of `v` lies in the support `S` of `x`, so the zero
positions `T` of `amp x` have no edges to `S`, and the expander mixing lemma gives
`(d |S| |T| / n)² ≤ λ² |S| |T|`, that is `d² |S| |T| ≤ λ² n²` (`ABNNR.card_zero_mul_le`).

So if every nonzero word of a code has weight at least `δ n`, every nonzero amplified word has
weight at least `n (1 - λ² / (d² δ))` (`ABNNR.le_hammingNorm_amp`): for Ramanujan-like graphs,
`λ ≈ 2 √d`, the relative distance goes from `δ` to `1 - 4 / (d δ)`, close to one, at the cost
of a larger alphabet and the same rate.

## References

* N. Alon, J. Bruck, J. Naor, M. Naor and R. M. Roth, *Construction of asymptotically good
  low-rate error-correcting codes through pseudo-random graphs*, IEEE Trans. Inf. Theory 38,
  509 (1992).
* V. Guruswami and P. Indyk, *Expander-based constructions of efficiently decodable codes*,
  FOCS 2001.
-/

open Finset ExpanderMixing

namespace ABNNR

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {A : Type*} [Zero A]

/-- The amplified word: at `v`, the symbols of `x` on the neighbours of `v`. -/
def amp (x : V → A) : V → V → A := fun v u => if G.Adj u v then x u else 0

omit [Fintype V] in
theorem amp_eq_zero_iff {x : V → A} {v : V} : amp G x v = 0 ↔ ∀ u, G.Adj u v → x u = 0 := by
  constructor
  · intro h u huv
    have := congrFun h u
    simpa [amp, huv] using this
  · intro h
    funext u
    by_cases huv : G.Adj u v
    · simp [amp, huv, h u huv]
    · simp [amp, huv]

variable [DecidableEq A]

/-- **Zero positions of an amplified word.** The vertices where `amp x` vanishes number `t`, the
support of `x` has `s` vertices, and `d² s t ≤ λ² n²`. -/
theorem card_zero_mul_le [Nonempty V] {d : ℕ} (hd : G.IsRegularOfDegree d) {lam : ℝ}
    (hG : IsSpectralExpander G lam) (x : V → A) :
    (d : ℝ) ^ 2 * hammingNorm x * #{v | amp G x v = 0} ≤ lam ^ 2 * Fintype.card V ^ 2 := by
  classical
  set S : Finset V := {u | x u ≠ 0}
  set T : Finset V := {v | amp G x v = 0}
  have hS : hammingNorm x = #S := rfl
  have h0 : bil G (ind S) (ind T) = 0 := by
    rw [bil_ind]
    refine sum_eq_zero fun u hu => ?_
    rw [Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro v hv
    rw [mem_inter, SimpleGraph.mem_neighborFinset] at hv
    have hvT := (mem_filter.1 hv.2).2
    rw [amp_eq_zero_iff] at hvT
    exact (mem_filter.1 hu).2 (hvT u hv.1)
  have hmix := mixing hd hG S T
  rw [h0, zero_sub, neg_sq] at hmix
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos (α := V)
  set s : ℝ := (#S : ℝ)
  set t : ℝ := (#T : ℝ)
  have hs : 0 ≤ s := by positivity
  have ht : 0 ≤ t := by positivity
  rw [hS]
  have key : (d : ℝ) ^ 2 * s * t * (s * t) ≤ lam ^ 2 * n ^ 2 * (s * t) := by
    have e : ((d : ℝ) * s * t / n) ^ 2 = (d : ℝ) ^ 2 * s * t * (s * t) / n ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at hmix
    nlinarith
  rcases eq_or_lt_of_le (mul_nonneg hs ht) with h | h
  · have : (d : ℝ) ^ 2 * s * t = d ^ 2 * (s * t) := by ring
    rw [this, ← h, mul_zero]
    positivity
  · exact le_of_mul_le_mul_right key h

/-- **Distance amplification.** If `x` has weight at least `w₀ > 0`, the amplified word has
weight at least `n - λ² n² / (d² w₀)`. -/
theorem le_hammingNorm_amp [Nonempty V] {d : ℕ} (hd : G.IsRegularOfDegree d) (hd0 : 0 < d)
    {lam : ℝ} (hG : IsSpectralExpander G lam) {x : V → A} {w₀ : ℕ} (hw₀ : 0 < w₀)
    (hx : w₀ ≤ hammingNorm x) :
    (Fintype.card V : ℝ) - lam ^ 2 * Fintype.card V ^ 2 / (d ^ 2 * w₀) ≤
      hammingNorm (amp G x) := by
  have h := card_zero_mul_le G hd hG x
  have hsplit : hammingNorm (amp G x) + #{v | amp G x v = 0} = Fintype.card V := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => amp G x v = 0)
    rw [card_univ] at this
    unfold hammingNorm
    simp only [ne_eq] at this ⊢
    omega
  have hsplit' : (#{v | amp G x v = 0} : ℝ) = Fintype.card V - hammingNorm (amp G x) := by
    have : ((hammingNorm (amp G x) + #{v | amp G x v = 0} : ℕ) : ℝ) = Fintype.card V := by
      exact_mod_cast hsplit
    push_cast at this
    linarith
  have hd2 : (0 : ℝ) < (d : ℝ) ^ 2 * w₀ := by positivity
  have hxw : ((d : ℝ) ^ 2 * w₀) * #{v | amp G x v = 0} ≤ lam ^ 2 * Fintype.card V ^ 2 := by
    refine le_trans ?_ h
    have : (w₀ : ℝ) ≤ hammingNorm x := by exact_mod_cast hx
    have ht : (0 : ℝ) ≤ #{v | amp G x v = 0} := by positivity
    have : (d : ℝ) ^ 2 * w₀ ≤ (d : ℝ) ^ 2 * hammingNorm x := by gcongr
    nlinarith
  rw [hsplit'] at hxw
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hd2]
  linarith

end ABNNR
