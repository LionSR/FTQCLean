/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricConnectiveNumbers

/-!
# Rigorous 4-cycle-free connective-constant bounds for 2D and 3D toric decoding

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.3, bound the logical failure rate of
minimum-weight decoding on the 2D and 3D toric lattices via the number of self-avoiding polygons
`n_SAP(ℓ) ≤ P_d(ℓ) μ_d ^ ℓ`. The elementary non-backtracking walk count `2d (2d - 1)^(ℓ - 1)`
proves `μ₂ ≤ 3` (`p ≤ 0.02859` in 2D) and `μ₃ ≤ 5` (`p, q ≤ 0.0101` in 3D) in
`FTQCLean/FT/Counting/ToricConnectiveNumbers.lean`.

This module strictly improves both unconditional rigorous connective constants and thresholds for
every lattice size `L ≥ 3` by forbidding **4-cycles** (`(a, b, -a, -b)`) in addition to immediate
backtracking (`(a, -a)`). On any `L × L` torus (`L ≥ 3`) and any `L × L × (T + 1)` spacetime
lattice (`L ≥ 3`), every self-avoiding path in a simple cycle avoids all 4-cycles (since integer
displacement zero reduces to zero in `Fin L × Fin L` and `Fin (T + 1)`), and every edge footprint
uniquely determines its link.

A unified 3-state transfer-matrix automaton (`walkState`: straight / turn / active U-turn) on any
direction alphabet of size `D ≥ 4` with fixed-point-free involution `opp` has transition counts

* State `0` (straight): `1 → 0`, `D - 2 → 1`, `0 → 2`,
* State `1` (turn): `1 → 0`, `D - 3 → 1`, `1 → 2`,
* State `2` (active U-turn): `1 → 0`, `D - 3 → 1`, `0 → 2`,

with Perron root solving `λ³ - (D - 2) λ² - (D - 2) λ - 1 = 0`:

* **2D (`D = 4`)**: `λ₂ ≈ 2.83118`, certified rationally at **`μ₂ = 28313 / 10000 = 2.8313`**
  with prefactor **`K = L²`** (`Toric.polygonCountPlane_fourCycle`, strictly improving both
  `μ = 3` and `K = (4/3) L²`), raising the unconditional rigorous 2D toric threshold by **+12.7%**
  from `0.02859` to **`p ≤ 3222 / 100000` (`0.03222`)**
  (`Toric.prob_minCorrection_failure_le_of_fourCycle`,
  `Toric.prob_minWeight_failure_le_of_fourCycle`).
* **3D (`D = 6`)**: `λ₃ ≈ 4.86454`, certified rationally at **`μ₃ = 48646 / 10000 = 4.8646`**
  with prefactor **`K = T L²`** (`Toric.Spacetime.polygonCount_fourCycle`, strictly improving both
  `μ = 5` and `K = (6/5) T L²`), raising the unconditional rigorous 3D spacetime toric threshold
  by **+5.7%** from `0.0101` to **`p, q ≤ 10678 / 1000000` (`0.010678`)**
  (`Toric.Spacetime.prob_logicalFailure_le_of_fourCycle`).

## Main statements

* `FourCycleWalk.card_validWords_le`: general 3-state transfer-matrix bound on 4-cycle-free walks
  for any direction alphabet `Dir` with `4 ≤ card Dir`.
* `FourCycleWalk.card_simpleCycles_le`: general simple-cycle count from any lattice step system
  whose 4-cycles close (`step (opp b) ∘ step (opp a) ∘ step b ∘ step a = id`) and whose edge
  footprints are injective.
* `Toric.polygonCountPlane_fourCycle`: `PolygonCountPlane L (28313 / 10000) (L ^ 2)` for `L ≥ 3`.
* `Toric.prob_minWeight_failure_le_of_fourCycle`,
  `Toric.prob_minCorrection_failure_le_of_fourCycle`: unconditional 2D toric threshold at
  `0 < p ≤ 3222 / 100000` (`0.03222`).
* `Toric.Spacetime.polygonCount_fourCycle`: `PolygonCount L T (48646 / 10000) (T * L ^ 2)` for
  `L ≥ 3`.
* `Toric.Spacetime.prob_logicalFailure_le_of_fourCycle`: unconditional 3D spacetime toric
  threshold at `0 ≤ p ≤ 10678 / 1000000`, `q ≤ 10678 / 1000000` (`0.010678`).
-/

open Finset
open scoped symmDiff

namespace FourCycleWalk

/-! ### Part 1: 4-cycle-free words and the 3-state transfer-matrix bound -/

section WordsBasic

variable {Dir : Type*}

/-- A direction list is 4-cycle-free if it has no consecutive opposites `(a, opp a)` and no
4-step closed pattern `(a, b, opp a, opp b)`. -/
def Valid4 (opp : Dir → Dir) : List Dir → Prop
  | [] => True
  | [_] => True
  | [y, x] => y ≠ opp x
  | [z, y, x] => z ≠ opp y ∧ y ≠ opp x
  | (z :: y :: x :: w :: rest) =>
      z ≠ opp y ∧ ¬(y = opp w ∧ z = opp x) ∧ Valid4 opp (y :: x :: w :: rest)

theorem valid4_tail {opp : Dir → Dir} : ∀ {z : Dir} {ls : List Dir},
    Valid4 opp (z :: ls) → Valid4 opp ls
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, [_, _], h => h.2
  | _, (_ :: _ :: _ :: _), h => h.2.2

theorem valid4_ne_opp_head {opp : Dir → Dir} : ∀ {z y : Dir} {rest : List Dir},
    Valid4 opp (z :: y :: rest) → z ≠ opp y
  | _, _, [], h => h
  | _, _, [_], h => h.1
  | _, _, (_ :: _ :: _), h => h.1

end WordsBasic

section Words

variable {Dir : Type*} [DecidableEq Dir]

instance instDecidableValid4 (opp : Dir → Dir) : ∀ ls : List Dir, Decidable (Valid4 opp ls)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | [_, _] => inferInstanceAs (Decidable (_ ≠ _))
  | [_, _, _] => inferInstanceAs (Decidable (_ ∧ _))
  | (_ :: y :: x :: w :: rest) =>
      let _ := instDecidableValid4 opp (y :: x :: w :: rest)
      inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The 3-state automaton classifier of a non-empty prefix of a 4-cycle-free walk:
* `0`: length `≤ 1` or first two directions equal (straight);
* `1`: first two directions distinct (turn), without active U-turn;
* `2`: active U-turn (`y :: x :: w :: _` with `y = opp w`). -/
def walkState (opp : Dir → Dir) : List Dir → Fin 3
  | [] => 0
  | [_] => 0
  | [y, x] => if y = x then 0 else 1
  | (y :: x :: w :: _) => if y = opp w then 2 else if y = x then 0 else 1

variable [Fintype Dir]

/-- All 4-cycle-free direction words of length `m + 1`. -/
def validWords (opp : Dir → Dir) : ℕ → Finset (List Dir)
  | 0 => univ.image fun d : Dir => [d]
  | m + 1 =>
      (validWords opp m).biUnion fun ls =>
        (univ.filter fun z => Valid4 opp (z :: ls)).image fun z => z :: ls

theorem mem_validWords_iff (opp : Dir → Dir) :
    ∀ (m : ℕ) (ls : List Dir),
      ls ∈ validWords opp m ↔ ls.length = m + 1 ∧ Valid4 opp ls
  | 0, ls => by
      simp only [validWords, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨d, rfl⟩; exact ⟨rfl, trivial⟩
      · rintro ⟨hlen, -⟩
        cases ls with
        | nil => simp at hlen
        | cons d tl =>
          cases tl with
          | nil => exact ⟨d, rfl⟩
          | cons _ _ => simp at hlen
  | m + 1, ls => by
      simp only [validWords, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨tl, htl, z, hvalid, rfl⟩
        have htl' := (mem_validWords_iff opp m tl).1 htl
        exact ⟨by simp [htl'.1], hvalid⟩
      · rintro ⟨hlen, hvalid⟩
        cases ls with
        | nil => simp at hlen
        | cons z tl =>
          refine ⟨tl, (mem_validWords_iff opp m tl).2 ⟨by simp at hlen; omega, valid4_tail hvalid⟩,
            z, hvalid, rfl⟩

/-- Helper: sum of weights over `univ.erase a` where `b ≠ a` gets `w0` and all other
elements get `w1`. -/
private theorem sum_erase_one_branch {a b : Dir} (hab : b ≠ a) (w0 w1 : ℝ) :
    ∑ z ∈ (univ : Finset Dir).erase a, (if z = b then w0 else w1) =
      w0 + ((Fintype.card Dir : ℝ) - 2) * w1 := by
  have hb : b ∈ (univ : Finset Dir).erase a := mem_erase.2 ⟨hab, mem_univ b⟩
  rw [← Finset.add_sum_erase _ _ hb]
  simp only [ite_true]
  have hrest : ∑ z ∈ ((univ : Finset Dir).erase a).erase b, (if z = b then w0 else w1) =
      ∑ _z ∈ ((univ : Finset Dir).erase a).erase b, w1 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    simp [(mem_erase.1 hz).1]
  rw [hrest, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((univ : Finset Dir).erase a).erase b).card = Fintype.card Dir - 2 := by
    rw [card_erase_of_mem hb, card_erase_of_mem (mem_univ a), card_univ]
    omega
  have h2 : 2 ≤ Fintype.card Dir := by
    have hsub : ({a, b} : Finset Dir) ⊆ univ := subset_univ _
    have hle := card_le_card hsub
    rw [card_pair hab.symm, card_univ] at hle
    exact hle
  rw [hcard, Nat.cast_sub h2, Nat.cast_ofNat]

/-- Helper: sum of weights over `(univ.erase a).erase c` where `b ∉ {a, c}` gets `w0` and all
other elements get `w1`. -/
private theorem sum_erase_two_branch {a b c : Dir} (hba : b ≠ a) (hbc : b ≠ c) (hac : a ≠ c)
    (w0 w1 : ℝ) :
    ∑ z ∈ ((univ : Finset Dir).erase a).erase c, (if z = b then w0 else w1) =
      w0 + ((Fintype.card Dir : ℝ) - 3) * w1 := by
  have hc : c ∈ (univ : Finset Dir).erase a := mem_erase.2 ⟨hac.symm, mem_univ c⟩
  have hb : b ∈ ((univ : Finset Dir).erase a).erase c :=
    mem_erase.2 ⟨hbc, mem_erase.2 ⟨hba, mem_univ b⟩⟩
  rw [← Finset.add_sum_erase _ _ hb]
  simp only [ite_true]
  have hrest : ∑ z ∈ (((univ : Finset Dir).erase a).erase c).erase b, (if z = b then w0 else w1) =
      ∑ _z ∈ (((univ : Finset Dir).erase a).erase c).erase b, w1 := by
    refine Finset.sum_congr rfl fun z hz => ?_
    simp [(mem_erase.1 hz).1]
  rw [hrest, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((((univ : Finset Dir).erase a).erase c).erase b).card = Fintype.card Dir - 3 := by
    rw [card_erase_of_mem hb, card_erase_of_mem hc, card_erase_of_mem (mem_univ a), card_univ]
    omega
  have h3 : 3 ≤ Fintype.card Dir := by
    have hsub : ({a, b, c} : Finset Dir) ⊆ univ := subset_univ _
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hba.symm, hac]), card_pair hbc, card_univ] at hle
    exact hle
  rw [hcard, Nat.cast_sub h3, Nat.cast_ofNat]

/-- Helper: sum of weights over `univ.erase a` where `c ≠ a` gets `w2`, `b ∉ {a, c}` gets `w0`,
and all other elements get `w1`. -/
private theorem sum_erase_one_two_branches {a b c : Dir} (hba : b ≠ a) (hbc : b ≠ c) (hac : a ≠ c)
    (w0 w1 w2 : ℝ) :
    ∑ z ∈ (univ : Finset Dir).erase a, (if z = c then w2 else if z = b then w0 else w1) =
      w0 + ((Fintype.card Dir : ℝ) - 3) * w1 + w2 := by
  have hc : c ∈ (univ : Finset Dir).erase a := mem_erase.2 ⟨hac.symm, mem_univ c⟩
  rw [← Finset.add_sum_erase _ _ hc]
  simp only [ite_true]
  have hrest : ∑ z ∈ ((univ : Finset Dir).erase a).erase c,
      (if z = c then w2 else if z = b then w0 else w1) =
      ∑ z ∈ ((univ : Finset Dir).erase a).erase c, (if z = b then w0 else w1) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    simp [(mem_erase.1 hz).1]
  rw [hrest, sum_erase_two_branch hba hbc hac w0 w1]
  ring

/-- One-step weighted-sum transition bound for the 3-state 4-cycle-free automaton. -/
theorem step_weight_sum_le {opp : Dir → Dir} (hopp : ∀ d, opp (opp d) = d)
    (hne : ∀ d, opp d ≠ d) {w : Fin 3 → ℝ} {μ : ℝ}
    (h0 : w 0 + ((Fintype.card Dir : ℝ) - 2) * w 1 ≤ μ * w 0)
    (h1 : w 0 + ((Fintype.card Dir : ℝ) - 3) * w 1 + w 2 ≤ μ * w 1)
    (h2 : w 0 + ((Fintype.card Dir : ℝ) - 3) * w 1 ≤ μ * w 2)
    {ls : List Dir} (hnonempty : ls ≠ []) (hvalid : Valid4 opp ls) :
    ∑ z ∈ univ.filter fun z => Valid4 opp (z :: ls), w (walkState opp (z :: ls)) ≤
      μ * w (walkState opp ls) := by
  have hopp_inj : Function.Injective opp := Function.LeftInverse.injective hopp
  cases ls with
  | nil => exact absurd rfl hnonempty
  | cons y tl =>
    cases tl with
    | nil =>
      have hfilt : (univ.filter fun z => Valid4 opp [z, y]) =
          (univ : Finset Dir).erase (opp y) := by
        ext z; rw [mem_filter, mem_erase]; simp [Valid4]
      rw [hfilt]
      have hst : ∀ z, w (walkState opp [z, y]) = if z = y then w 0 else w 1 := fun z => by
        by_cases hzy : z = y <;> simp [walkState, hzy]
      simp_rw [hst]
      rw [sum_erase_one_branch (hne y).symm]
      simpa [walkState] using h0
    | cons x tl2 =>
      have hyx : y ≠ opp x := valid4_ne_opp_head hvalid
      cases tl2 with
      | nil =>
        have hfilt : (univ.filter fun z => Valid4 opp [z, y, x]) =
            (univ : Finset Dir).erase (opp y) := by
          ext z; rw [mem_filter, mem_erase]; simp [Valid4, hyx]
        rw [hfilt]
        by_cases hyeqx : y = x
        · have hst : ∀ z ∈ (univ : Finset Dir).erase (opp y),
              w (walkState opp [z, y, x]) = if z = y then w 0 else w 1 := fun z hz => by
            have hzne : z ≠ opp x := by rw [← hyeqx]; exact (mem_erase.1 hz).1
            by_cases hzy : z = y
            · subst hzy; simp [walkState, hzne]
            · simp [walkState, hzne, hzy]
          rw [Finset.sum_congr rfl hst, sum_erase_one_branch (hne y).symm]
          simpa [walkState, hyeqx] using h0
        · have hst : ∀ z, w (walkState opp [z, y, x]) =
              if z = opp x then w 2 else if z = y then w 0 else w 1 := fun z => by
            by_cases hzx : z = opp x
            · simp [walkState, hzx]
            · by_cases hzy : z = y
              · subst hzy; simp [walkState, hzx]
              · simp [walkState, hzx, hzy]
          simp_rw [hst]
          have hoy_ox : opp y ≠ opp x := fun h => hyeqx (hopp_inj h)
          rw [sum_erase_one_two_branches (hne y).symm hyx hoy_ox]
          simpa [walkState, hyeqx] using h1
      | cons u rest =>
        have hxu : x ≠ opp u := valid4_ne_opp_head (valid4_tail hvalid)
        by_cases hyu : y = opp u
        · have hfilt : (univ.filter fun z => Valid4 opp (z :: y :: x :: u :: rest)) =
              ((univ : Finset Dir).erase (opp y)).erase (opp x) := by
            have hv' : Valid4 opp (opp u :: x :: u :: rest) := hyu ▸ hvalid
            ext z; rw [mem_filter, mem_erase, mem_erase]; simp [Valid4, hyu, hv', and_comm]
          rw [hfilt]
          have hst : ∀ z ∈ ((univ : Finset Dir).erase (opp y)).erase (opp x),
              w (walkState opp (z :: y :: x :: u :: rest)) = if z = y then w 0 else w 1 := by
            intro z hz
            have hzx : z ≠ opp x := (mem_erase.1 hz).1
            by_cases hzy : z = y
            · subst hzy; simp [walkState, hzx]
            · simp [walkState, hzx, hzy]
          rw [Finset.sum_congr rfl hst]
          have hoy_ox : opp y ≠ opp x := fun h => by
            have hyeqx : y = x := hopp_inj h
            rw [hyeqx] at hyu
            exact hxu hyu
          rw [sum_erase_two_branch (hne y).symm hyx hoy_ox]
          rw [walkState, ite_eq_left hyu]
          exact h2
        · have hfilt : (univ.filter fun z => Valid4 opp (z :: y :: x :: u :: rest)) =
              (univ : Finset Dir).erase (opp y) := by
            ext z; rw [mem_filter, mem_erase]; simp [Valid4, hyu, hvalid]
          rw [hfilt]
          by_cases hyeqx : y = x
          · have hst : ∀ z ∈ (univ : Finset Dir).erase (opp y),
                w (walkState opp (z :: y :: x :: u :: rest)) = if z = y then w 0 else w 1 := by
              intro z hz
              have hzx : z ≠ opp x := by rw [← hyeqx]; exact (mem_erase.1 hz).1
              by_cases hzy : z = y
              · subst hzy; simp [walkState, hzx]
              · simp [walkState, hzx, hzy]
            rw [Finset.sum_congr rfl hst, sum_erase_one_branch (hne y).symm]
            rw [walkState, ite_eq_right hyu, ite_eq_left hyeqx]
            exact h0
          · have hst : ∀ z, w (walkState opp (z :: y :: x :: u :: rest)) =
                if z = opp x then w 2 else if z = y then w 0 else w 1 := fun z => by
              by_cases hzx : z = opp x
              · simp [walkState, hzx]
              · by_cases hzy : z = y
                · subst hzy; simp [walkState, hzx]
                · simp [walkState, hzx, hzy]
            simp_rw [hst]
            have hoy_ox : opp y ≠ opp x := fun h => hyeqx (hopp_inj h)
            rw [sum_erase_one_two_branches (hne y).symm hyx hoy_ox]
            rw [walkState, ite_eq_right hyu, ite_eq_right hyeqx]
            exact h1

/-- Inductive weighted sum over all 4-cycle-free words of length `m + 1`. -/
theorem sum_weight_validWords_le {opp : Dir → Dir} (hopp : ∀ d, opp (opp d) = d)
    (hne : ∀ d, opp d ≠ d) {w : Fin 3 → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (h0 : w 0 + ((Fintype.card Dir : ℝ) - 2) * w 1 ≤ μ * w 0)
    (h1 : w 0 + ((Fintype.card Dir : ℝ) - 3) * w 1 + w 2 ≤ μ * w 1)
    (h2 : w 0 + ((Fintype.card Dir : ℝ) - 3) * w 1 ≤ μ * w 2) :
    ∀ m : ℕ, ∑ ls ∈ validWords opp m, w (walkState opp ls) ≤
      (Fintype.card Dir : ℝ) * w 0 * μ ^ m
  | 0 => by
      have hinj : Function.Injective (fun d : Dir => [d]) := fun _ _ h => (List.cons.inj h).1
      simp only [validWords, pow_zero, mul_one,
        Finset.sum_image (fun a _ b _ h => hinj h), walkState, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact le_rfl
  | m + 1 => by
      have hdisj : (validWords opp m : Set (List Dir)).PairwiseDisjoint
          (fun ls => (univ.filter fun z => Valid4 opp (z :: ls)).image fun z => z :: ls) := by
        intro ls₁ _ ls₂ _ hne'
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases mem_image.1 hx₁ with ⟨z₁, _, rfl⟩
        rcases mem_image.1 hx₂ with ⟨z₂, _, hcons⟩
        exact hne' (List.cons.inj hcons).2.symm
      rw [validWords, Finset.sum_biUnion hdisj]
      calc
        ∑ ls ∈ validWords opp m,
            ∑ x ∈ (univ.filter fun z => Valid4 opp (z :: ls)).image (fun z => z :: ls),
              w (walkState opp x)
            = ∑ ls ∈ validWords opp m,
                ∑ z ∈ univ.filter fun z => Valid4 opp (z :: ls), w (walkState opp (z :: ls)) := by
              refine Finset.sum_congr rfl fun ls _ => ?_
              rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).1)]
        _ ≤ ∑ ls ∈ validWords opp m, μ * w (walkState opp ls) := by
              refine Finset.sum_le_sum fun ls hls => ?_
              obtain ⟨hlen, hval⟩ := (mem_validWords_iff opp m ls).1 hls
              have hne_ls : ls ≠ [] := by intro h; simp [h] at hlen
              exact step_weight_sum_le hopp hne h0 h1 h2 hne_ls hval
        _ = μ * ∑ ls ∈ validWords opp m, w (walkState opp ls) := (Finset.mul_sum _ _ _).symm
        _ ≤ μ * ((Fintype.card Dir : ℝ) * w 0 * μ ^ m) :=
              mul_le_mul_of_nonneg_left (sum_weight_validWords_le hopp hne hμ h0 h1 h2 m) hμ
        _ = (Fintype.card Dir : ℝ) * w 0 * μ ^ (m + 1) := by rw [pow_succ]; ring

/-- **Cardinality bound for 4-cycle-free words of length `m + 1`**: if `w_min ≤ w s` for all
`s : Fin 3` with `0 < w_min`, then
`#(validWords opp m) ≤ ((card Dir) * w 0 / w_min) * μ ^ m`. -/
theorem card_validWords_le {opp : Dir → Dir} (hopp : ∀ d, opp (opp d) = d)
    (hne : ∀ d, opp d ≠ d) {w : Fin 3 → ℝ} {w_min μ : ℝ} (hwmin : 0 < w_min)
    (hw : ∀ s : Fin 3, w_min ≤ w s) (hμ : 0 ≤ μ)
    (h0 : w 0 + ((Fintype.card Dir : ℝ) - 2) * w 1 ≤ μ * w 0)
    (h1 : w 0 + ((Fintype.card Dir : ℝ) - 3) * w 1 + w 2 ≤ μ * w 1)
    (h2 : w 0 + ((Fintype.card Dir : ℝ) - 3) * w 1 ≤ μ * w 2) (m : ℕ) :
    ((validWords opp m).card : ℝ) ≤ ((Fintype.card Dir : ℝ) * w 0 / w_min) * μ ^ m := by
  have hsum := sum_weight_validWords_le hopp hne hμ h0 h1 h2 m
  have hlow : ((validWords opp m).card : ℝ) * w_min ≤
      ∑ ls ∈ validWords opp m, w (walkState opp ls) := by
    calc
      ((validWords opp m).card : ℝ) * w_min = ∑ _ls ∈ validWords opp m, w_min := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ls ∈ validWords opp m, w (walkState opp ls) :=
        Finset.sum_le_sum fun ls _ => hw (walkState opp ls)
  rw [div_mul_eq_mul_div, le_div_iff₀ hwmin]
  linarith

end Words

/-! ### Part 2: From simple cycles on a lattice to 4-cycle-free words -/

section LatticeBridge

variable {V ι Dir : Type*}

/-- Execute a direction list from a starting vertex `u`, returning the final vertex and edge
list if every step is defined. -/
def execStep (step : Dir → V → Option V) : V → List Dir → Option (V × List (Sym2 V))
  | u, [] => some (u, [])
  | u, d :: ds =>
      (step d u).bind fun v =>
        (execStep step v ds).map fun p => (p.1, s(u, v) :: p.2)

/-- Extract a direction list from a simple path whose edges lie in the image of `ends`. -/
theorem walk_to_valid4 {ends : ι → V × V} {step : Dir → V → Option V} {opp : Dir → Dir}
    (hopp : ∀ d, opp (opp d) = d)
    (hstep_opp : ∀ d u v, step d u = some v → step (opp d) v = some u)
    (hstep_four : ∀ a b v₀ v₁ v₂ v₃ v₄,
      step a v₀ = some v₁ → step b v₁ = some v₂ →
      step (opp a) v₂ = some v₃ → step (opp b) v₃ = some v₄ → v₄ = v₀)
    (hstep_of_edge : ∀ i : ι, ∀ u v : V,
      LabelledCycles.footprint ends i = s(u, v) → ∃ d : Dir, step d u = some v) :
    ∀ {u v : V} (p : (⊤ : SimpleGraph V).Walk u v),
      p.IsPath →
      (∀ e ∈ p.edges, ∃ i : ι, LabelledCycles.footprint ends i = e) →
      ∃ ds : List Dir, ds.length = p.length ∧ Valid4 opp ds ∧
        execStep step u ds = some (v, p.edges) := by
  intro u v p hpath hedges
  induction p with
  | nil =>
    exact ⟨[], rfl, trivial, rfl⟩
  | @cons v₀ v₁ v_end h01 p1 ih =>
    have hpath1 : p1.IsPath := hpath.of_cons
    have hedges1 : ∀ e ∈ p1.edges, ∃ i : ι, LabelledCycles.footprint ends i = e :=
      fun e he => hedges e (List.mem_cons_of_mem _ he)
    obtain ⟨ds1, hlen1, hval1, hexec1⟩ := ih hpath1 hedges1
    obtain ⟨i0, hi0⟩ := hedges s(v₀, v₁) List.mem_cons_self
    obtain ⟨d0, hd0⟩ := hstep_of_edge i0 v₀ v₁ hi0
    refine ⟨d0 :: ds1, by simp [hlen1], ?_, by simp [execStep, hd0, hexec1]⟩
    have hnodup : (v₀ :: p1.support).Nodup := hpath.support_nodup
    have hv0_notMem : v₀ ∉ p1.support := (List.nodup_cons.1 hnodup).1
    cases p1 with
    | nil =>
      have hds1 : ds1 = [] := List.eq_nil_of_length_eq_zero hlen1
      subst hds1
      exact trivial
    | @cons _ v₂ _ h12 p2 =>
      cases ds1 with
      | nil => simp at hlen1
      | cons d1 ds2 =>
        simp only [execStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hexec1
        obtain ⟨v₂', hd1, ⟨v_end', es2⟩, hexec2, hmk⟩ := hexec1
        have hcons12 := Prod.mk.inj hmk
        have hpair12 : s(v₁, v₂') = s(v₁, v₂) := (List.cons.inj hcons12.2).1
        have hes2 : es2 = p2.edges := (List.cons.inj hcons12.2).2
        have hv_end12 : v_end' = v_end := hcons12.1
        have hv2_eq : v₂' = v₂ := by
          rcases Sym2.eq_iff.1 hpair12 with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (by simpa [SimpleGraph.top_adj] using h12)
        subst v₂'; subst v_end'; subst es2
        have hd0_ne_d1 : d0 ≠ opp d1 := by
          intro heq
          have hrev : step (opp d0) v₁ = some v₀ := hstep_opp d0 v₀ v₁ hd0
          have h1 : d1 = opp d0 := by rw [heq, hopp]
          rw [h1, hrev] at hd1
          have hv02 : v₀ = v₂ := Option.some.inj hd1
          set S : List V := v₁ :: p2.support
          have hmem : v₂ ∈ S := List.mem_cons_of_mem _ p2.start_mem_support
          rw [← hv02] at hmem
          exact hv0_notMem hmem
        cases p2 with
        | nil =>
          have hds2 : ds2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
          subst hds2
          exact hd0_ne_d1
        | @cons _ v₃ _ h23 p3 =>
          cases ds2 with
          | nil => simp at hlen1
          | cons d2 ds3 =>
            simp only [execStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hexec2
            obtain ⟨v₃', hd2, ⟨v_end'', es3⟩, hexec3, hmk2⟩ := hexec2
            have hcons23 := Prod.mk.inj hmk2
            have hpair23 : s(v₂, v₃') = s(v₂, v₃) := (List.cons.inj hcons23.2).1
            have hes3 : es3 = p3.edges := (List.cons.inj hcons23.2).2
            have hv_end23 : v_end'' = v_end := hcons23.1
            have hv3_eq : v₃' = v₃ := by
              rcases Sym2.eq_iff.1 hpair23 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h (by simpa [SimpleGraph.top_adj] using h23)
            subst v₃'; subst v_end''; subst es3
            cases p3 with
            | nil =>
              have hds3 : ds3 = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
              subst hds3
              exact ⟨hd0_ne_d1, hval1⟩
            | @cons _ v₄ _ h34 p4 =>
              cases ds3 with
              | nil => simp at hlen1
              | cons d3 ds4 =>
                simp only [execStep, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hexec3
                obtain ⟨v₄', hd3, ⟨_, _⟩, _, hmk3⟩ := hexec3
                have hpair34 : s(v₃, v₄') = s(v₃, v₄) := (List.cons.inj (Prod.mk.inj hmk3).2).1
                have hv4_eq : v₄' = v₄ := by
                  rcases Sym2.eq_iff.1 hpair34 with ⟨_, h⟩ | ⟨h, _⟩
                  · exact h
                  · exact absurd h (by simpa [SimpleGraph.top_adj] using h34)
                subst v₄'
                refine ⟨hd0_ne_d1, ?_, hval1⟩
                rintro ⟨h13, h02⟩
                have hd2_eq : d2 = opp d0 := by rw [h02, hopp]
                have hd3_eq : d3 = opp d1 := by rw [h13, hopp]
                rw [hd2_eq] at hd2
                rw [hd3_eq] at hd3
                have hv40 : v₄ = v₀ := hstep_four d0 d1 v₀ v₁ v₂ v₃ v₄ hd0 hd1 hd2 hd3
                set S : List V := v₁ :: v₂ :: v₃ :: p4.support
                have hmem : v₄ ∈ S :=
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ p4.start_mem_support))
                rw [hv40] at hmem
                exact hv0_notMem hmem

open scoped Classical in
/-- **General simple-cycle cardinality bound from 4-cycle-free walks**:
if `S₀ : Finset V` contains `(ends r).1` for every `r : ι`, `footprint ends` is injective, and
`step` satisfies the opposite and 4-cycle identities, then the simple cycles of `k + 2` links
number at most `S₀.card * (validWords opp k).card`. -/
theorem card_simpleCycles_le [DecidableEq ι] [DecidableEq Dir]
    [Fintype ι] [Fintype Dir]
    (ends : ι → V × V) (S₀ : Finset V) (hS₀ : ∀ r : ι, (ends r).1 ∈ S₀)
    (hfoot_inj : Function.Injective (LabelledCycles.footprint ends))
    (step : Dir → V → Option V) (opp : Dir → Dir)
    (hopp : ∀ d, opp (opp d) = d)
    (hstep_opp : ∀ d u v, step d u = some v → step (opp d) v = some u)
    (hstep_four : ∀ a b v₀ v₁ v₂ v₃ v₄,
      step a v₀ = some v₁ → step b v₁ = some v₂ →
      step (opp a) v₂ = some v₃ → step (opp b) v₃ = some v₄ → v₄ = v₀)
    (hstep_of_edge : ∀ i : ι, ∀ u v : V,
      LabelledCycles.footprint ends i = s(u, v) → ∃ d : Dir, step d u = some v)
    (k : ℕ) :
    (univ.filter fun C : Finset ι =>
      LabelledCycles.IsSimpleCycle ends C ∧ C.card = k + 2).card ≤
      S₀.card * (validWords opp k).card := by
  set 𝒞 := univ.filter fun C : Finset ι =>
    LabelledCycles.IsSimpleCycle ends C ∧ C.card = k + 2
  have hcode : ∀ C ∈ 𝒞, ∃ p : V × List Dir, p ∈ S₀ ×ˢ validWords opp k ∧
      ∃ (v : V) (es : List (Sym2 V)),
        execStep step p.1 p.2 = some (v, es) ∧
        ∀ i : ι, i ∈ C ↔ LabelledCycles.footprint ends i = s(p.1, v) ∨
          LabelledCycles.footprint ends i ∈ es := by
    intro C hC
    obtain ⟨hcyc, hcard⟩ := (mem_filter.1 hC).2
    obtain ⟨r, -, -, p, hpath, ls, hls_map, hnodup, htoFinset⟩ := hcyc
    have hedges : ∀ e ∈ p.edges, ∃ i : ι, LabelledCycles.footprint ends i = e := by
      intro e he
      rw [← hls_map, List.mem_map] at he
      exact he.imp fun i hi => hi.2
    obtain ⟨ds, hds_len, hds_val, hds_exec⟩ :=
      walk_to_valid4 hopp hstep_opp hstep_four hstep_of_edge p hpath hedges
    have hlen_rls : (r :: ls).length = k + 2 := by
      rw [← List.toFinset_card_of_nodup hnodup, htoFinset, hcard]
    have hp_len : p.length = k + 1 := by
      have h1 : ls.length = p.edges.length := by rw [← hls_map, List.length_map]
      rw [SimpleGraph.Walk.length_edges] at h1
      simp only [List.length_cons] at hlen_rls
      omega
    refine ⟨((ends r).1, ds), mem_product.2 ⟨hS₀ r, (mem_validWords_iff opp k ds).2
      ⟨by rw [hds_len, hp_len], hds_val⟩⟩, (ends r).2, p.edges, hds_exec, fun i => ?_⟩
    rw [← htoFinset, List.mem_toFinset, List.mem_cons, ← hls_map, List.mem_map]
    constructor
    · rintro (rfl | hi)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (heq | ⟨j, hj, hjeq⟩)
      · exact Or.inl (hfoot_inj heq)
      · exact Or.inr (hfoot_inj hjeq ▸ hj)
  choose f hf_mem hf_spec using hcode
  have hf_inj : ∀ C₁ (h₁ : C₁ ∈ 𝒞) C₂ (h₂ : C₂ ∈ 𝒞), f C₁ h₁ = f C₂ h₂ → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ heq
    obtain ⟨v₁, es₁, hexec₁, hiff₁⟩ := hf_spec C₁ h₁
    obtain ⟨v₂, es₂, hexec₂, hiff₂⟩ := hf_spec C₂ h₂
    rw [heq] at hexec₁
    have hpair : (v₁, es₁) = (v₂, es₂) := Option.some.inj (hexec₁.symm.trans hexec₂)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    ext i
    rw [hiff₁, hiff₂, heq]
  let g : {C // C ∈ 𝒞} → {p // p ∈ S₀ ×ˢ validWords opp k} :=
    fun ⟨C, hC⟩ => ⟨f C hC, hf_mem C hC⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ h
    exact Subtype.ext (hf_inj C₁ h₁ C₂ h₂ (congrArg Subtype.val h))
  have := Fintype.card_le_of_injective g hg_inj
  simpa [Fintype.card_coe, Finset.card_product] using this

end LatticeBridge

end FourCycleWalk

/-! ### Part 3: 2D toric lattice (`L ≥ 3`, `μ₂ = 2.8313`, `p ≤ 0.03222`) -/

section Toric2D

open FourCycleWalk

namespace Toric

variable {L : ℕ}

private theorem finRotate_ne_self (hL : 2 ≤ L) (i : Fin L) : finRotate L i ≠ i := by
  intro heq
  have := i.neZero
  have h := congrArg Fin.val heq
  rw [finRotate_apply] at h
  simp only [Fin.val_add] at h
  have h1 : ((1 : Fin L) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1] at h
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at h; omega
  · have : i.val + 1 = L := by omega
    rw [this, Nat.mod_self] at h
    omega

private theorem finRotate_symm_ne_self (hL : 2 ≤ L) (i : Fin L) :
    (finRotate L).symm i ≠ i := by
  intro h
  have := congrArg (finRotate L) h
  rw [Equiv.apply_symm_apply] at this
  exact finRotate_ne_self hL i this.symm

private theorem finRotate_two_ne_self (hL : 3 ≤ L) (i : Fin L) :
    finRotate L (finRotate L i) ≠ i := by
  intro heq
  have := i.neZero
  have h := congrArg Fin.val heq
  rw [finRotate_apply, finRotate_apply] at h
  simp only [Fin.val_add] at h
  have h1 : ((1 : Fin L) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1] at h
  have hmod : ((i.val + 1) % L + 1) % L = (i.val + 2) % L := Nat.mod_add_mod _ _ _
  rw [hmod] at h
  by_cases hi : i.val + 2 < L
  · rw [Nat.mod_eq_of_lt hi] at h; omega
  · have hlt : i.val + 2 - L < L := by omega
    have hge : L ≤ i.val + 2 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt] at h
    omega

private theorem finRotate_symm_two_ne_self (hL : 3 ≤ L) (i : Fin L) :
    (finRotate L).symm ((finRotate L).symm i) ≠ i := by
  intro h
  have h1 := congrArg (finRotate L) h
  rw [Equiv.apply_symm_apply] at h1
  have h2 := congrArg (finRotate L) h1
  rw [Equiv.apply_symm_apply] at h2
  exact finRotate_two_ne_self hL i h2.symm

/-- Injectivity of edge footprints on the `L × L` torus for `L ≥ 3`. -/
theorem footprint_edgeEnds_injective (hL : 3 ≤ L) :
    Function.Injective (LabelledCycles.footprint (edgeEnds (L := L))) := by
  have hL2 : 2 ≤ L := by omega
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨a', b'⟩ | ⟨a', b'⟩) h
  · simp only [LabelledCycles.footprint, edgeEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨_, h2⟩, ⟨h3, _⟩⟩ | ⟨⟨h1, _⟩, ⟨h3, _⟩⟩
    · subst h2; subst h3; rfl
    · rw [h3] at h1
      exact absurd h1 (finRotate_symm_two_ne_self hL a')
  · simp only [LabelledCycles.footprint, edgeEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, _⟩, ⟨h3, _⟩⟩ | ⟨⟨_, h2⟩, ⟨_, h4⟩⟩
    · rw [h3] at h1; exact absurd h1 (finRotate_symm_ne_self hL2 a')
    · rw [h4] at h2; exact absurd h2.symm (finRotate_ne_self hL2 b')
  · simp only [LabelledCycles.footprint, edgeEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, _⟩, ⟨h3, _⟩⟩ | ⟨⟨_, h2⟩, ⟨_, h4⟩⟩
    · rw [h1] at h3; exact absurd h3 (finRotate_symm_ne_self hL2 a')
    · rw [← h4] at h2; exact absurd h2.symm (finRotate_ne_self hL2 b)
  · simp only [LabelledCycles.footprint, edgeEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨_, h2⟩, ⟨_, h4⟩⟩
    · subst h1; subst h2; rfl
    · rw [h2] at h4
      exact absurd h4 (finRotate_two_ne_self hL b')

/-- The opposite involution on the 4 compass directions `Fin 4` (`0↔1`, `2↔3`). -/
def opp2 : Fin 4 → Fin 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2

theorem opp2_opp2 (d : Fin 4) : opp2 (opp2 d) = d := by fin_cases d <;> rfl
theorem opp2_ne (d : Fin 4) : opp2 d ≠ d := by fin_cases d <;> decide

/-- One-step translation on `Site L = Fin L × Fin L` along a direction `d : Fin 4`. -/
def step2 (d : Fin 4) (u : Site L) : Option (Site L) :=
  match d.val with
  | 0 => some (finRotate L u.1, u.2)
  | 1 => some ((finRotate L).symm u.1, u.2)
  | 2 => some (u.1, finRotate L u.2)
  | _ => some (u.1, (finRotate L).symm u.2)

private theorem step2_opp2 (d : Fin 4) (u v : Site L) (h : step2 d u = some v) :
    step2 (opp2 d) v = some u := by
  rcases u with ⟨i, j⟩
  fin_cases d <;> dsimp [step2, opp2] at h ⊢ <;> obtain rfl := Option.some.inj h <;>
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem step2_comm (a b : Fin 4) (u v₁ v₂ : Site L)
    (h1 : step2 a u = some v₁) (h2 : step2 b v₁ = some v₂) :
    ∃ w, step2 b u = some w ∧ step2 a w = some v₂ := by
  rcases u with ⟨i, j⟩
  fin_cases a <;> fin_cases b <;>
    dsimp [step2] at h1 h2 ⊢ <;>
    obtain rfl := Option.some.inj h1 <;>
    obtain rfl := Option.some.inj h2 <;>
    refine ⟨_, rfl, ?_⟩ <;>
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem step2_four (a b : Fin 4) (v₀ v₁ v₂ v₃ v₄ : Site L)
    (h1 : step2 a v₀ = some v₁) (h2 : step2 b v₁ = some v₂)
    (h3 : step2 (opp2 a) v₂ = some v₃) (h4 : step2 (opp2 b) v₃ = some v₄) :
    v₄ = v₀ := by
  obtain ⟨w, hw1, hw2⟩ := step2_comm b (opp2 a) v₁ v₂ v₃ h2 h3
  have hw_eq : w = v₀ := Option.some.inj (hw1.symm.trans (step2_opp2 a v₀ v₁ h1))
  subst w
  exact Option.some.inj (h4.symm.trans (step2_opp2 b v₀ v₃ hw2))

private theorem step2_of_edge (e : Edge L) (u v : Site L)
    (h : LabelledCycles.footprint edgeEnds e = s(u, v)) :
    ∃ d : Fin 4, step2 d u = some v := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩
  · simp only [LabelledCycles.footprint, edgeEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨0, by decide⟩, by dsimp [step2]; simp only [Equiv.apply_symm_apply]⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
  · simp only [LabelledCycles.footprint, edgeEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, by dsimp [step2]; simp only [Equiv.symm_apply_apply]⟩

open scoped Classical in
/-- **Rigorous 2D polygon count with `μ₂ = 2.8313` and `K = L²`** (DKLP §5.3, forbidding
4-cycles on `L × L` for every `L ≥ 3`). Strictly improves `Toric.polygonCountPlane_three`
(`μ = 3`, `K = (4/3) L²`). -/
theorem polygonCountPlane_fourCycle (hL : 3 ≤ L) :
    PolygonCountPlane L (28313 / 10000) (L ^ 2) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hcard := card_simpleCycles_le (V := Site L) (ι := Edge L) (Dir := Fin 4)
    edgeEnds univ (fun _ => mem_univ _) (footprint_edgeEnds_injective hL)
    step2 opp2 opp2_opp2 step2_opp2 step2_four step2_of_edge k
  let w : Fin 3 → ℝ := ![10000, 91565 / 10, 67665 / 10]
  have hw_le : ∀ s : Fin 3, (67665 / 10 : ℝ) ≤ w s := fun s => by
    fin_cases s <;> norm_num [w]
  have hwords := card_validWords_le (Dir := Fin 4) opp2_opp2 opp2_ne (w := w)
    (w_min := 67665 / 10) (μ := 28313 / 10000) (by norm_num) hw_le (by norm_num)
    (by simp [w]; norm_num) (by simp [w]; norm_num) (by simp [w]; norm_num) k
  have hsite : (univ : Finset (Site L)).card = L ^ 2 := by
    simp [Site, sq]
  have hL2_nonneg : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have hmu_pow : (0 : ℝ) ≤ (28313 / 10000 : ℝ) ^ k := by positivity
  calc
    ((univ.filter fun C : Finset (Edge L) =>
        LabelledCycles.IsSimpleCycle edgeEnds C ∧ C.card = k + 2).card : ℝ)
        ≤ ((univ : Finset (Site L)).card : ℝ) * ((validWords opp2 k).card : ℝ) := by
          exact_mod_cast hcard
    _ ≤ (L : ℝ) ^ 2 * (((Fintype.card (Fin 4) : ℝ) * w 0 / (67665 / 10)) *
          (28313 / 10000) ^ k) := by
          rw [hsite]; push_cast
          exact mul_le_mul_of_nonneg_left hwords hL2_nonneg
    _ ≤ (L : ℝ) ^ 2 * (28313 / 10000) ^ (k + 2) := by
          rw [pow_add]
          have hconst : (Fintype.card (Fin 4) : ℝ) * w 0 / (67665 / 10) ≤
              (28313 / 10000 : ℝ) ^ 2 := by
            simp [w]; norm_num
          nlinarith [mul_le_mul_of_nonneg_right hconst hmu_pow]

/-- `2 · 2.8313 · √(p (1 - p)) < 1` for every `0 ≤ p ≤ 0.03222`. -/
theorem two_mul_mu_sqrt_lt_one_fourCycle_plane {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 3222 / 100000) :
    2 * (28313 / 10000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 := by
  have h1 := mul_one_sub_le_of_le hp (by norm_num)
  refine two_mul_mul_sqrt_lt_one_of_sq (by norm_num) (by nlinarith) ?_
  nlinarith

open scoped Classical in
/-- **Unconditional 2D toric threshold at `p ≤ 0.03222` for any minimum-weight decoder**
(DKLP §5.3, `L ≥ 3`, 4-cycle-free connective bound `μ₂ = 2.8313`, `K = L²`). Strictly improves
`Toric.prob_minWeight_failure_le` (`p ≤ 0.02859`, `K = (4/3) L²`). -/
theorem prob_minWeight_failure_le_of_fourCycle {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 3 ≤ L) (cut : Site L) (hp : 0 < p)
    (hpmax : p ≤ 3222 / 100000) (dec : Finset (Edge L) → Finset (Edge L))
    (hsyn : ∀ F, boundary (F2.indicator (dec F)) = boundary (F2.indicator F))
    (hmin : ∀ F G, boundary (F2.indicator G) = boundary (F2.indicator F) →
      (dec F).card ≤ G.card) :
    2 * (28313 / 10000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 ∧
    ∑ F with winding cut (F2.indicator (F ∆ dec F)) ≠ 0, w F ≤
      (L : ℝ) ^ 2 * (2 * (28313 / 10000) * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * (28313 / 10000) * Real.sqrt (p * (1 - p))) := by
  have hr := two_mul_mu_sqrt_lt_one_fourCycle_plane hp.le hpmax
  exact ⟨hr, prob_minWeight_failure_le_of_polygonCount noise (by omega) cut hp (by linarith)
    (by norm_num) (by positivity) (polygonCountPlane_fourCycle hL) hr dec hsyn hmin⟩

open scoped Classical in
/-- **Unconditional 2D toric threshold at `p ≤ 0.03222` on `minCorrection`**
(DKLP §5.3, `L ≥ 3`, 4-cycle-free connective bound `μ₂ = 2.8313`, `K = L²`). Strictly improves
`Toric.prob_minCorrection_failure_le_of_polygonCount_three` (`p ≤ 0.02859`, `K = (4/3) L²`). -/
theorem prob_minCorrection_failure_le_of_fourCycle {w : Finset (Edge L) → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hL : 3 ≤ L) (hp : 0 < p)
    (hpmax : p ≤ 3222 / 100000) :
    2 * (28313 / 10000 : ℝ) * Real.sqrt (p * (1 - p)) < 1 ∧
    ∑ F with F2.indicator F + minCorrection (by omega : 2 ≤ L) (boundary (F2.indicator F)) ∉
        (toricCode L (by omega)).C_Z, w F ≤
      (L : ℝ) ^ 2 * (2 * (28313 / 10000) * Real.sqrt (p * (1 - p))) ^ L /
        (1 - 2 * (28313 / 10000) * Real.sqrt (p * (1 - p))) := by
  have hr := two_mul_mu_sqrt_lt_one_fourCycle_plane hp.le hpmax
  exact ⟨hr, prob_minCorrection_failure_le_of_polygonCount noise (by omega) hp (by linarith)
    (by norm_num) (by positivity) (polygonCountPlane_fourCycle hL) hr⟩

/-! ### Part 4: 3D toric spacetime lattice (`L ≥ 3`, `μ₃ = 4.8646`, `p, q ≤ 0.010678`) -/

namespace Spacetime

variable {T : ℕ}

/-- Injectivity of spacetime link footprints on `L × L × (T + 1)` for `L ≥ 3`. -/
theorem footprint_linkEnds_injective (hL : 3 ≤ L) :
    Function.Injective (LabelledCycles.footprint (linkEnds (L := L) (T := T))) := by
  have hL2 : 2 ≤ L := by omega
  have hcast_ne_succ : ∀ t : Fin T, t.castSucc ≠ t.succ := fun t h => by
    have := congrArg Fin.val h; simp at this
  rintro (⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, ⟨a, b⟩⟩) (⟨t', ⟨a', b'⟩ | ⟨a', b'⟩⟩ | ⟨t', ⟨a', b'⟩⟩) h
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht, ha, hb⟩, _⟩ | ⟨⟨_, ha, _⟩, ⟨_, ha2, _⟩⟩
    · have ht' : t = t' := Fin.castSucc_inj.1 ht
      subst ht'; subst ha; subst hb; rfl
    · rw [ha] at ha2
      exact absurd ha2 (finRotate_symm_two_ne_self hL a')
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨_, ha, _⟩, ⟨_, ha2, _⟩⟩ | ⟨⟨_, ha, _⟩, ⟨_, ha2, _⟩⟩
    · rw [ha] at ha2; exact absurd ha2 (finRotate_symm_ne_self hL2 a')
    · rw [ha] at ha2; exact absurd ha2 (finRotate_symm_ne_self hL2 a')
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩ | ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩
    · exact absurd (ht1.symm.trans ht2) (hcast_ne_succ t')
    · exact absurd (ht2.symm.trans ht1) (hcast_ne_succ t')
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨_, ha, _⟩, ⟨_, ha2, _⟩⟩ | ⟨⟨_, _, hb⟩, ⟨_, _, hb2⟩⟩
    · rw [ha] at ha2; exact absurd ha2.symm (finRotate_symm_ne_self hL2 a')
    · rw [hb] at hb2; exact absurd hb2 (finRotate_ne_self hL2 b')
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht, ha, hb⟩, _⟩ | ⟨⟨_, _, hb⟩, ⟨_, _, hb2⟩⟩
    · have ht' : t = t' := Fin.castSucc_inj.1 ht
      subst ht'; subst ha; subst hb; rfl
    · rw [hb] at hb2
      exact absurd hb2 (finRotate_two_ne_self hL b')
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩ | ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩
    · exact absurd (ht1.symm.trans ht2) (hcast_ne_succ t')
    · exact absurd (ht2.symm.trans ht1) (hcast_ne_succ t')
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩ | ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩
    · exact absurd (ht1.trans ht2.symm) (hcast_ne_succ t)
    · exact absurd (ht1.trans ht2.symm) (hcast_ne_succ t)
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩ | ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩
    · exact absurd (ht1.trans ht2.symm) (hcast_ne_succ t)
    · exact absurd (ht1.trans ht2.symm) (hcast_ne_succ t)
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨ht, ha, hb⟩, _⟩ | ⟨⟨ht1, _, _⟩, ⟨ht2, _, _⟩⟩
    · have ht' : t = t' := Fin.castSucc_inj.1 ht
      subst ht'; subst ha; subst hb; rfl
    · have h1 := congrArg Fin.val ht1
      have h2 := congrArg Fin.val ht2
      simp at h1 h2
      omega

/-- The opposite involution on the 6 lattice directions `Fin 6` (`0↔1`, `2↔3`, `4↔5`). -/
private def opp3 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 4

private theorem opp3_opp3 (d : Fin 6) : opp3 (opp3 d) = d := by fin_cases d <;> rfl
private theorem opp3_ne (d : Fin 6) : opp3 d ≠ d := by fin_cases d <;> decide

/-- One-step partial translation on `Fin (T + 1) × Site L` along a direction `d : Fin 6`. -/
def step3 (d : Fin 6) (u : Fin (T + 1) × Site L) : Option (Fin (T + 1) × Site L) :=
  match d.val with
  | 0 => some (u.1, (finRotate L u.2.1, u.2.2))
  | 1 => some (u.1, ((finRotate L).symm u.2.1, u.2.2))
  | 2 => some (u.1, (u.2.1, finRotate L u.2.2))
  | 3 => some (u.1, (u.2.1, (finRotate L).symm u.2.2))
  | 4 => if h : u.1.val + 1 < T + 1 then some (⟨u.1.val + 1, h⟩, u.2) else none
  | _ => if h : 0 < u.1.val then some (⟨u.1.val - 1, by omega⟩, u.2) else none

private theorem step3_four_apply (u : Fin (T + 1) × Site L) :
    step3 ⟨4, by decide⟩ u =
      if h : u.1.val + 1 < T + 1 then some (⟨u.1.val + 1, h⟩, u.2) else none := rfl

private theorem step3_five_apply (u : Fin (T + 1) × Site L) :
    step3 ⟨5, by decide⟩ u =
      if h : 0 < u.1.val then some (⟨u.1.val - 1, by omega⟩, u.2) else none := rfl

private theorem step3_opp3 (d : Fin 6) (u v : Fin (T + 1) × Site L) (h : step3 d u = some v) :
    step3 (opp3 d) v = some u := by
  rcases u with ⟨t, i, j⟩
  fin_cases d
  · dsimp [step3, opp3] at h ⊢; obtain rfl := Option.some.inj h; simp only [Equiv.symm_apply_apply]
  · dsimp [step3, opp3] at h ⊢; obtain rfl := Option.some.inj h; simp only [Equiv.apply_symm_apply]
  · dsimp [step3, opp3] at h ⊢; obtain rfl := Option.some.inj h; simp only [Equiv.symm_apply_apply]
  · dsimp [step3, opp3] at h ⊢; obtain rfl := Option.some.inj h; simp only [Equiv.apply_symm_apply]
  · dsimp only at h ⊢
    rw [step3_four_apply] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    have hopp4 : opp3 ⟨4, by decide⟩ = ⟨5, by decide⟩ := rfl
    rw [hopp4, step3_five_apply]
    have hpos : 0 < t.val + 1 := by omega
    rw [dite_eq_left hpos]
    congr 1
  · dsimp only at h ⊢
    rw [step3_five_apply] at h
    split_ifs at h with ht
    dsimp only at ht
    obtain rfl := Option.some.inj h
    have hopp5 : opp3 ⟨5, by decide⟩ = ⟨4, by decide⟩ := rfl
    rw [hopp5, step3_four_apply]
    have hlt : t.val - 1 + 1 < T + 1 := by omega
    rw [dite_eq_left hlt]
    congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl

/-- Coordinate deltas for `step3`: x-coordinate and y-coordinate transform via `finRotate`
independently of `t`, while `t.val` changes by `0`, `+1`, or `-1`. -/
private def step3X (d : Fin 6) (i : Fin L) : Fin L :=
  match d.val with
  | 0 => finRotate L i
  | 1 => (finRotate L).symm i
  | _ => i

private def step3Y (d : Fin 6) (j : Fin L) : Fin L :=
  match d.val with
  | 2 => finRotate L j
  | 3 => (finRotate L).symm j
  | _ => j

private def step3DT (d : Fin 6) : ℤ :=
  match d.val with
  | 4 => 1
  | 5 => -1
  | _ => 0

private theorem step3_coords {d : Fin 6} {u v : Fin (T + 1) × Site L} (h : step3 d u = some v) :
    v.2.1 = step3X d u.2.1 ∧ v.2.2 = step3Y d u.2.2 ∧
      (v.1.val : ℤ) = (u.1.val : ℤ) + step3DT d := by
  rcases u with ⟨t, i, j⟩
  fin_cases d
  · dsimp [step3, step3X, step3Y, step3DT] at h ⊢; obtain rfl := Option.some.inj h; simp
  · dsimp [step3, step3X, step3Y, step3DT] at h ⊢; obtain rfl := Option.some.inj h; simp
  · dsimp [step3, step3X, step3Y, step3DT] at h ⊢; obtain rfl := Option.some.inj h; simp
  · dsimp [step3, step3X, step3Y, step3DT] at h ⊢; obtain rfl := Option.some.inj h; simp
  · dsimp only at h ⊢
    rw [step3_four_apply] at h
    split_ifs at h with ht
    obtain rfl := Option.some.inj h
    refine ⟨rfl, rfl, ?_⟩
    change ((t.val + 1 : ℕ) : ℤ) = (t.val : ℤ) + 1
    push_cast; ring
  · dsimp only at h ⊢
    rw [step3_five_apply] at h
    split_ifs at h with ht
    dsimp only at ht
    obtain rfl := Option.some.inj h
    refine ⟨rfl, rfl, ?_⟩
    change ((t.val - 1 : ℕ) : ℤ) = (t.val : ℤ) + (-1)
    rw [Nat.cast_sub (by omega : 1 ≤ t.val)]
    push_cast; ring

private theorem step3X_four (a b : Fin 6) (i : Fin L) :
    step3X (opp3 b) (step3X (opp3 a) (step3X b (step3X a i))) = i := by
  fin_cases a <;> fin_cases b <;>
    dsimp [step3X, opp3] <;>
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem step3Y_four (a b : Fin 6) (j : Fin L) :
    step3Y (opp3 b) (step3Y (opp3 a) (step3Y b (step3Y a j))) = j := by
  fin_cases a <;> fin_cases b <;>
    dsimp [step3Y, opp3] <;>
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private theorem step3DT_opp3 (d : Fin 6) : step3DT (opp3 d) = -step3DT d := by
  fin_cases d <;> rfl

private theorem step3_four (a b : Fin 6) (v₀ v₁ v₂ v₃ v₄ : Fin (T + 1) × Site L)
    (h1 : step3 a v₀ = some v₁) (h2 : step3 b v₁ = some v₂)
    (h3 : step3 (opp3 a) v₂ = some v₃) (h4 : step3 (opp3 b) v₃ = some v₄) :
    v₄ = v₀ := by
  obtain ⟨hx1, hy1, ht1⟩ := step3_coords h1
  obtain ⟨hx2, hy2, ht2⟩ := step3_coords h2
  obtain ⟨hx3, hy3, ht3⟩ := step3_coords h3
  obtain ⟨hx4, hy4, ht4⟩ := step3_coords h4
  refine Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)
  · have ht : (v₄.1.val : ℤ) = (v₀.1.val : ℤ) := by
      rw [ht4, ht3, ht2, ht1, step3DT_opp3, step3DT_opp3]; ring
    exact_mod_cast ht
  · rw [hx4, hx3, hx2, hx1, step3X_four]
  · rw [hy4, hy3, hy2, hy1, step3Y_four]

private theorem step3_of_link (l : Location L T) (u v : Fin (T + 1) × Site L)
    (h : LabelledCycles.footprint linkEnds l = s(u, v)) :
    ∃ d : Fin 6, step3 d u = some v := by
  rcases l with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl⟩
    · exact ⟨⟨0, by decide⟩, by dsimp [step3]; simp only [Equiv.apply_symm_apply]⟩
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl⟩
    · exact ⟨⟨3, by decide⟩, by dsimp [step3]; simp only [Equiv.symm_apply_apply]⟩
  · simp only [LabelledCycles.footprint, linkEnds, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨⟨4, by decide⟩, ?_⟩
      dsimp [step3]
      simp [Fin.ext_iff]
    · refine ⟨⟨5, by decide⟩, ?_⟩
      dsimp [step3]
      simp [Fin.ext_iff]

/-- The `T L²` starting vertices `(t.castSucc, w)` of spacetime links. -/
private def startVerts (L T : ℕ) : Finset (Fin (T + 1) × Site L) :=
  (univ : Finset (Fin T × Site L)).image fun p => (p.1.castSucc, p.2)

private theorem mem_startVerts (l : Location L T) : (linkEnds l).1 ∈ startVerts L T := by
  rcases l with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩ <;>
    exact mem_image.2 ⟨⟨t, _⟩, mem_univ _, rfl⟩

private theorem card_startVerts : (startVerts L T).card = T * L ^ 2 := by
  rw [startVerts, Finset.card_image_of_injective]
  · simp [Site, sq]
  · intro p₁ p₂ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext (Fin.castSucc_inj.1 h1) h2

open scoped Classical in
/-- **Rigorous 3D spacetime polygon count with `μ₃ = 4.8646` and `K = T L²`** (DKLP §5.3,
forbidding 4-cycles on `L × L × (T + 1)` for every `L ≥ 3`). Strictly improves
`Toric.Spacetime.polygonCount_five` (`μ = 5`, `K = (6/5) T L²`). -/
theorem polygonCount_fourCycle (hL : 3 ≤ L) :
    PolygonCount L T (48646 / 10000) (T * L ^ 2) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hcard := card_simpleCycles_le (V := Fin (T + 1) × Site L) (ι := Location L T)
    (Dir := Fin 6) linkEnds (startVerts L T) mem_startVerts (footprint_linkEnds_injective hL)
    step3 opp3 opp3_opp3 step3_opp3 step3_four step3_of_link k
  let w : Fin 3 → ℝ := ![10000, 96615 / 10, 8014]
  have hw_le : ∀ s : Fin 3, (8014 : ℝ) ≤ w s := fun s => by
    fin_cases s <;> norm_num [w]
  have hwords := card_validWords_le (Dir := Fin 6) opp3_opp3 opp3_ne (w := w)
    (w_min := 8014) (μ := 48646 / 10000) (by norm_num) hw_le (by norm_num)
    (by simp [w]; norm_num) (by simp [w]; norm_num) (by simp [w]; norm_num) k
  have hTL2_nonneg : (0 : ℝ) ≤ (T : ℝ) * (L : ℝ) ^ 2 := by positivity
  have hmu_pow : (0 : ℝ) ≤ (48646 / 10000 : ℝ) ^ k := by positivity
  calc
    ((univ.filter fun C : Finset (Location L T) =>
        LabelledCycles.IsSimpleCycle linkEnds C ∧ C.card = k + 2).card : ℝ)
        ≤ ((startVerts L T).card : ℝ) * ((validWords opp3 k).card : ℝ) := by
          exact_mod_cast hcard
    _ ≤ (T : ℝ) * (L : ℝ) ^ 2 * (((Fintype.card (Fin 6) : ℝ) * w 0 / 8014) *
          (48646 / 10000) ^ k) := by
          rw [card_startVerts]; push_cast
          exact mul_le_mul_of_nonneg_left hwords hTL2_nonneg
    _ ≤ (T : ℝ) * (L : ℝ) ^ 2 * (48646 / 10000) ^ (k + 2) := by
          rw [pow_add]
          have hconst : (Fintype.card (Fin 6) : ℝ) * w 0 / 8014 ≤
              (48646 / 10000 : ℝ) ^ 2 := by
            simp [w]; norm_num
          nlinarith [mul_le_mul_of_nonneg_right hconst hmu_pow]

/-- `2 · 4.8646 · √(max (p (1 - p)) (q (1 - q))) < 1` for `0 ≤ p ≤ 0.010678` and
`q ≤ 0.010678`. -/
theorem two_mul_mu_sqrt_lt_one_fourCycle {p q : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 10678 / 1000000) (hq : q ≤ 10678 / 1000000) :
    2 * (48646 / 10000 : ℝ) * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 := by
  have h1 := mul_one_sub_le_of_le hp (by norm_num)
  have h2 := mul_one_sub_le_of_le hq (by norm_num)
  have hm0 : 0 ≤ max (p * (1 - p)) (q * (1 - q)) := le_max_of_le_left (by nlinarith)
  have hm : max (p * (1 - p)) (q * (1 - q)) ≤ (10678 / 1000000 : ℝ) * (1 - 10678 / 1000000) :=
    max_le h1 h2
  refine two_mul_mul_sqrt_lt_one_of_sq (by norm_num) hm0 ?_
  nlinarith

open scoped Classical in
/-- **Unconditional 3D spacetime toric threshold at `p, q ≤ 0.010678`** (DKLP §5.3, `L ≥ 3`,
4-cycle-free connective bound `μ₃ = 4.8646`, `K = T L²`). Strictly improves
`Toric.Spacetime.prob_logicalFailure_le_of_polygonCount_five` (`p, q ≤ 0.0101`,
`K = (6/5) T L²`). -/
theorem prob_logicalFailure_le_of_fourCycle {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 3 ≤ L) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hp0 : 0 ≤ p) (hp : p ≤ 10678 / 1000000) (hq : q ≤ 10678 / 1000000) :
    2 * (48646 / 10000 : ℝ) * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1 ∧
    ∑ F with logicalFailure cut h v F, w F ≤
      (T : ℝ) * (L : ℝ) ^ 2 *
          (2 * (48646 / 10000) * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 2 * (48646 / 10000) * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  have hr := two_mul_mu_sqrt_lt_one_fourCycle hp0 hp hq
  exact ⟨hr, prob_logicalFailure_le_of_polygonCount noise (by omega) cut h v hb oh ov
    (by norm_num) (by positivity) (polygonCount_fourCycle hL) hr⟩

end Spacetime

end Toric

end Toric2D
