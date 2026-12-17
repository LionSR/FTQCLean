/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The sumcheck protocol: completeness and soundness

The sumcheck protocol (Lund–Fortnow–Karloff–Nisan) lets a verifier check a claimed value of
`∑_{x ∈ {0,1}^n} g(x)` with `n` rounds.  In each round the prover sends a univariate
polynomial and the verifier answers with a uniformly random field element.

We work with an abstract description of the honest computation.  A *prefix* is the list of
challenges so far, most recent first.  `val l` is the true value of the claim after prefix `l`.
At the end, `val l` is `g` evaluated at the challenges.  The honest round polynomial `T l` has
degree `≤ d` and satisfies
* `T l (r) = val (r :: l)` for every challenge `r`, and
* `T l (0) + T l (1) = val l`.

A prover is any function `P` from prefixes to polynomials.  In round `l` with current claim
`c`, the verifier checks `deg P l ≤ d` and `P l (0) + P l (1) = c`.  It then draws `r` and
moves to prefix `r :: l` with claim `P l (r)`.  After the last round it checks
`c = val l` by one evaluation of `g`.

## Main results

* `complete`: the honest prover is accepted on every challenge sequence.
* `sound`: if the initial claim is false, then for every prover the number of challenge
  sequences in `F^m` that lead to acceptance is at most `m · d · |F|^{m-1}`.  The
  acceptance probability is therefore `≤ m d / |F|`.  Each round, a wrong claim survives
  only when the challenge is a root of the nonzero polynomial `P l - T l`.
-/

open Finset Polynomial

namespace Sumcheck

variable {F : Type*} [Field F]

/-- The verifier's consistency sum `p(0) + p(1)`. -/
def sum01 (p : F[X]) : F := p.eval 0 + p.eval 1

/-- Acceptance of prover `P` from prefix `l` with current claim `c` on challenges `rs`. -/
def Acc (P : List F → F[X]) (val : List F → F) (d : ℕ) : List F → F → List F → Prop
  | l, c, [] => c = val l
  | l, c, r :: rs => (P l).natDegree ≤ d ∧ sum01 (P l) = c ∧ Acc P val d (r :: l) ((P l).eval r) rs

/-- The honest round polynomials, valid on all prefixes of length `< n`. -/
structure Honest (n d : ℕ) (val : List F → F) (T : List F → F[X]) : Prop where
  deg : ∀ l : List F, l.length < n → (T l).natDegree ≤ d
  eval : ∀ l : List F, l.length < n → ∀ r, (T l).eval r = val (r :: l)
  sum : ∀ l : List F, l.length < n → sum01 (T l) = val l

variable {n d : ℕ} {val : List F → F} {T : List F → F[X]}

/-- **Completeness.**  The honest prover makes a true claim accepted on every challenge
sequence. -/
theorem complete (hT : Honest n d val T) (rs : List F) :
    ∀ l : List F, l.length + rs.length = n → Acc T val d l (val l) rs := by
  induction rs with
  | nil => intro l _; rfl
  | cons r rs ih =>
    intro l hl
    simp only [List.length_cons] at hl
    have hlt : l.length < n := by omega
    refine ⟨hT.deg l hlt, hT.sum l hlt, ?_⟩
    rw [hT.eval l hlt r]
    exact ih (r :: l) (by simp only [List.length_cons]; omega)

section Count

variable [Fintype F]

open Classical in
/-- The number of challenge sequences of length `m` leading to acceptance. -/
noncomputable def count (P : List F → F[X]) (val : List F → F) (d m : ℕ) (l : List F)
    (c : F) : ℕ :=
  ∑ rs : Fin m → F, if Acc P val d l c (List.ofFn rs) then 1 else 0

theorem count_le (P : List F → F[X]) (val : List F → F) (d m : ℕ) (l : List F) (c : F) :
    count P val d m l c ≤ Fintype.card F ^ m := by
  classical
  unfold count
  calc (∑ rs : Fin m → F, if Acc P val d l c (List.ofFn rs) then 1 else 0)
      ≤ ∑ _rs : Fin m → F, 1 := sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = Fintype.card F ^ m := by simp

theorem count_zero_of_ne {P : List F → F[X]} {l : List F} {c : F} (hc : c ≠ val l) :
    count P val d 0 l c = 0 := by
  classical
  unfold count
  refine sum_eq_zero fun rs _ => ?_
  rw [List.ofFn_zero]
  split_ifs with h
  · exact absurd h hc
  · rfl

open Classical in
theorem count_succ (P : List F → F[X]) (m : ℕ) (l : List F) (c : F) :
    count P val d (m + 1) l c =
      if (P l).natDegree ≤ d ∧ sum01 (P l) = c then
        ∑ r : F, count P val d m (r :: l) ((P l).eval r) else 0 := by
  classical
  unfold count
  rw [← (Fin.consEquiv fun _ => F).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  split_ifs with h
  · refine sum_congr rfl fun r _ => sum_congr rfl fun rs _ => ?_
    simp only [Acc, h, true_and]
  · refine sum_eq_zero fun r _ => sum_eq_zero fun rs _ => ?_
    split_ifs with h'
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · rfl

/-- A nonzero polynomial of degree `≤ d` has at most `d` roots in `F`. -/
theorem card_roots_le [DecidableEq F] {Q : F[X]} (hQ : Q ≠ 0) (hd : Q.natDegree ≤ d) :
    (univ.filter fun r => Q.eval r = 0).card ≤ d := by
  refine le_trans ?_ ((card_roots' Q).trans hd)
  refine le_trans (card_le_card fun r hr => ?_) (Multiset.toFinset_card_le Q.roots)
  rw [Multiset.mem_toFinset, mem_roots hQ]
  exact (mem_filter.1 hr).2

/-- **Soundness of sumcheck.**  If the claim `c` at prefix `l` is false and `m` rounds remain,
then for every prover at most `m · d · |F|^{m-1}` of the `|F|^m` challenge sequences lead to
acceptance (stated multiplied out by `|F|`). -/
theorem sound (hT : Honest n d val T) (P : List F → F[X]) :
    ∀ (m : ℕ) (l : List F) (c : F), l.length + m = n → c ≠ val l →
      count P val d m l c * Fintype.card F ≤ m * d * Fintype.card F ^ m := by
  intro m
  induction m with
  | zero => intro l c _ hc; rw [count_zero_of_ne hc]; simp
  | succ m ih =>
    intro l c hl hc
    classical
    have hlt : l.length < n := by omega
    rw [count_succ]
    split_ifs with h
    swap
    · simp
    obtain ⟨hdeg, hsum⟩ := h
    set q := Fintype.card F
    -- the cheating polynomial differs from the honest one
    have hQ : P l - T l ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact hc (by rw [← hsum, h0, hT.sum l hlt])
    have hQd : (P l - T l).natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le hdeg (hT.deg l hlt))
    set B := univ.filter fun r => (P l - T l).eval r = 0
    have hB := card_roots_le hQ hQd
    -- per-challenge bound
    have hr : ∀ r : F, count P val d m (r :: l) ((P l).eval r) * q ≤
        m * d * q ^ m + if r ∈ B then q ^ (m + 1) else 0 := by
      intro r
      split_ifs with hrB
      · have := count_le P val d m (r :: l) ((P l).eval r)
        calc count P val d m (r :: l) ((P l).eval r) * q ≤ q ^ m * q := by gcongr
          _ = q ^ (m + 1) := by ring
          _ ≤ _ := Nat.le_add_left _ _
      · have hne : (P l).eval r ≠ val (r :: l) := by
          intro he
          refine hrB (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [eval_sub, he, hT.eval l hlt r, sub_self]
        have := ih (r :: l) _ (by simp only [List.length_cons]; omega) hne
        omega
    calc (∑ r : F, count P val d m (r :: l) ((P l).eval r)) * q
        = ∑ r : F, count P val d m (r :: l) ((P l).eval r) * q := by rw [sum_mul]
      _ ≤ ∑ r : F, (m * d * q ^ m + if r ∈ B then q ^ (m + 1) else 0) := sum_le_sum fun r _ => hr r
      _ = q * (m * d * q ^ m) + B.card * q ^ (m + 1) := by
          rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, ← sum_filter, sum_const,
            smul_eq_mul, filter_mem_eq_inter, univ_inter]
      _ ≤ q * (m * d * q ^ m) + d * q ^ (m + 1) := by gcongr
      _ = (m + 1) * d * q ^ (m + 1) := by ring

end Count

end Sumcheck
