/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillUniversal
import FTQCLean.FT.KnillCountedRecursion

/-!
# Knill's `C4/C6` scheme: a threshold of `10 ^ (-13)` from the counts of the layout

Knill (*Quantum computing with realistically noisy devices*, quant-ph/0410199, Discussion):
"Can the high thresholds evidenced by our simulations be mathematically proven?" The library
proves the threshold theorem of Knill's scheme (adaptive computations fed by the nested
verified Bell-pair factories, flagged decoding, two attempts with the first accepted unflagged
attempt selected) under adversarial local stochastic noise, with the explicit threshold
`q ≤ 10 ^ (-42)` per location (`KnillConcat.Top.knill_scheme_threshold_e2`). This file proves,
**for the same scheme, the same layout and the same failure events**, the threshold
`q ≤ 10 ^ (-13)` (three-step encoders), in three steps, each a theorem:

* `KnillConcat.Top.knill_scheme_threshold_sharp`: the library's own bound `kb` with its own
  counts (`c = 6 recB = 912`, `d = 6 recB ^ 2 = 138624`, `r = (6 physB + 2) q = 2816 q`),
  solved with the two-level invariant of `FTQCLean.FT.KnillCountedRecursion`:
  `q ≤ 2.5 · 10 ^ (-19)`;
* `KnillConcat.Top.knill_scheme_threshold_singleton`: the Bell pairs of the layout have singleton
  halves (`KnillConcat.Nested.half_srcBell`, `KnillConcat.Nested.half_gBell`), so the recursion
  `KnillConcat.kbS` applies: `q ≤ 10 ^ (-14)`;
* `KnillConcat.Top.knill_scheme_threshold_counted`: the local gadgets of a node above the qubits
  are counted exactly (`KnillConcat.Nested.card_srcLoc_le'`: the `24 (e + 1) + 14` records of a
  factory on three sub-blocks that may damage a sub-block, `KnillConcat.Nested.CompatPos`), and
  a record reads at most five factories, not six (`KnillConcat.Nested.card_feedS_le5`), so
  `c = 5 (24 (e + 1) + 14) = 430`, `d = 5 recB ^ 2 = 115520`, `r = (5 physB + 2) q = 2347 q`:
  `q ≤ 10 ^ (-13)`.

## Main results

* `KnillConcat.Top.layout_countsS`, `KnillConcat.Top.layout_countsR`: the layout of the whole
  scheme satisfies the counts with singleton halves `KnillConcat.RecLayout.CountsS`, with the
  library's counts and with the counts per node `c = 5 (24 (e + 1) + 14)`, `d = 5 recB ^ 2`,
  `r = (5 physB + 2) q`.
* `KnillConcat.Top.prob_gadget_fail_of_countsS`, `KnillConcat.Top.prob_fail_of_countsS`: from any
  such counts, every gadget fails with probability at most `(kbS c d r j).1`, a run with
  probability at most `2 T k (kbS c d r n).1`.
* `KnillConcat.Top.knill_scheme_threshold_of_counts` (**the threshold as a function of the
  counted numbers**): if `θ = (1 + 3 A) (3 A ^ 2 + d) (4 r + d r ^ 2) ≤ 1`, `A = 1 + c`, a run on
  level-`(2 K + 1)` blocks fails with probability at most `2 T k θ ^ (2 ^ K) / D`,
  `D = (1 + 3 A) (3 A ^ 2 + d)`, and on the complementary event it is correct and every adaptive
  choice is the ideal one.
* `KnillConcat.Top.knill_scheme_threshold_counted`,
  `KnillConcat.Top.knill_scheme_threshold_singleton`,
  `KnillConcat.Top.knill_scheme_threshold_sharp`: the explicit thresholds above.
* `KnillConcat.Top.kbS_le_kb`: the new bound is below the library's at every level and rate.
* `KnillConcat.Top.counted_instance`: the hypotheses are satisfiable.

## Restrictions

* The model, the layout and the failure events are those of `FTQCLean.FT.KnillTopComputation` and
  `FTQCLean.FT.KnillNestedFactory`, with all their restrictions (adversarial logical errors of
  failed records and encoders, encoders' non-`CNOT` gates not modelled, software corrections, no
  idle locations, two attempts).
* The Bell pairs and physical locations per factory keep the library's uniform bounds `recB ^ 2`
  and `physB`; the exact numbers of the layout (enumerated numerically, `351` physical sources
  per qubit at level `1` against `physB = 469`) would give about `1.6 · 10 ^ (-13)`. No exact
  malignant-set count of the factory circuit enters the proof; with counts of this form the
  argument cannot reach `1.29 · 10 ^ (-4)` (`KnillConcat.kbS_ceiling`).
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

namespace Top

open Nested

variable {σ : Sched} {n T k : ℕ}
  {real : Finset (TL σ n T k) → (TL σ n T k → V) × (FI T k → Adv σ n)}

/-- **The Bell pairs of the layout of the scheme have singleton halves**: one record of a
feeding factory in each half (the pairs of own records of `KnillConcat.Nested.srcBell`). -/
theorem layout_half_singleton (P : Sch T k) {m : ℕ} (g : TG σ n T k m) (β : Node m)
    {SS : Finset (TG σ n T k (nlev m β - 1)) × Finset (TG σ n T k (nlev m β - 1))}
    (hSS : SS ∈ (layout P real).bell g β) : #SS.1 = 1 ∧ #SS.2 = 1 := by
  rcases g with ⟨⟨⟨⟩, e⟩, r⟩ | ⟨i, g⟩
  · subst e
    change SS ∈ tbell P r β at hSS
    obtain ⟨f, -, hSS⟩ := mem_biUnion.1 hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    obtain ⟨h1, h2⟩ := half_srcBell n f.2 β SS' hSS'
    exact ⟨(card_map _).trans h1, (card_map _).trans h2⟩
  · change SS ∈ (gBell n g β).map (mapPairE (tup i)) at hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    obtain ⟨h1, h2⟩ := half_gBell n m g β SS' hSS'
    exact ⟨(card_map _).trans h1, (card_map _).trans h2⟩

/-- **The counts of the layout of the scheme with singleton halves**: at most `6 recB` local
gadgets and `6 recB ^ 2` Bell pairs per node, halves of one gadget, at most `6 physB + 2`
physical locations per qubit at rate at most `q` each. -/
theorem layout_countsS (P : Sch T k) {p : TL σ n T k → ℝ} {q : ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q) :
    (layout P real).CountsS p (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) where
  rate_nonneg := hp0
  r_nonneg := mul_nonneg (by positivity) hq0
  loc_le m g β _ := (layout_counts (real := real) P hp0 hq hq0).loc_le m g β
  bell_le m g β _ := (layout_counts (real := real) P hp0 hq hq0).bell_le m g β
  half_le m g β SS hSS := by
    have h := layout_half_singleton P g β hSS
    exact ⟨h.1.le, h.2.le⟩
  phys_le := (layout_counts (real := real) P hp0 hq hq0).phys_le

end Top

/-! ### The local gadgets of a node, counted exactly -/

namespace Nested

variable {σ : Sched}

/-- The records that may damage a sub-block, sent to their kind and the coordinates that are not
the sub-block (all coordinates for an encoder record). -/
def cpMap {M : Type} {n : ℕ} :
    Rc M n → (Fin 2 × Fin 4 × Fin n × M) ⊕ ((Fin 2 × Fin 4) ⊕ (Bool ⊕ (Fin 2 × Bool)))
  | .tp (.enc a X s j') => .inl (a, X, s, j')
  | .tp (.chk a X _) => .inr (.inl (a, X))
  | .tp (.fin b _) => .inr (.inr (.inl b))
  | .rd a Y _ => .inr (.inr (.inr (a, Y)))

open scoped Classical in
/-- **The records of a factory that may damage a sub-block** (`KnillConcat.Nested.CompatPos`):
all `8 n |M|` encoder records, and the `14` other records at the sub-block. -/
theorem card_compat_le {M : Type} [Fintype M] {n : ℕ} (j : M) :
    #(univ.filter (CompatPos (n := n) j)) ≤ 8 * n * Fintype.card M + 14 := by
  have hinj : Set.InjOn cpMap
      (((univ.filter (CompatPos (n := n) j) : Finset (Rc M n))) : Set (Rc M n)) := by
    intro x hx y hy e
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    rcases x with (⟨a, X, s, j₁⟩ | ⟨a, X, j₁⟩ | ⟨b, j₁⟩) | ⟨a, Y, j₁⟩ <;>
    rcases y with (⟨a', X', s', j₂⟩ | ⟨a', X', j₂⟩ | ⟨b', j₂⟩) | ⟨a', Y', j₂⟩ <;>
    simp_all [cpMap, CompatPos]
  refine (card_le_card_of_injOn cpMap (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
    hinj).trans (le_of_eq ?_)
  simp only [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The number of records of a factory of level `≥ 2` that may damage a sub-block:
`24 (e + 1) + 14` (`86` for `e = 2`). -/
def compB (σ : Sched) : ℕ := 24 * (σ.e + 1) + 14

/-- **The local sources of a node above the qubits**: at most `24 (e + 1) + 14` records (the
own records of one factory that may damage the node; above the qubits the factories have three
sub-blocks). -/
theorem card_srcLoc_le' : ∀ (k : ℕ) (b : Bool) (β : Node k), nlev k β ≠ 0 →
    #(srcLoc (σ := σ) k b β) ≤ compB σ
  | 0, _, _, h => absurd rfl h
  | k + 1, b, none, _ => by rw [srcLoc.eq_2]; simp
  | k + 1, b, some (j, β), h => by
    classical
    rw [srcLoc.eq_3]
    by_cases hβ : β = root k
    · subst hβ
      rw [dite_eq_left rfl]
      have hk : k ≠ 0 := by
        rwa [show (some (j, root k) : Node (k + 1)) = child j (root k) from rfl, nlev_child,
          nlev_root] at h
      have h0 : #(srcLoc (σ := σ) k true (root k)) = 0 := by
        rcases k with _ | k
        · exact absurd rfl hk
        · rw [show root (k + 1) = none from rfl, srcLoc.eq_2]; rfl
      refine (card_union_le _ _).trans ?_
      erw [card_map, h0, zero_add, card_map]
      refine (card_compat_le (n := σ.e + 1) j).trans (le_of_eq ?_)
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Fintype.card_fin, Km, compB]
      ring
    · rw [dite_eq_right hβ, union_empty]
      erw [card_map]
      exact card_srcLoc_le' k true β h

/-- **A record reads at most five factories**: its own Bell pair and, for a final record, the
four check factories at its sub-block in the two attempts (the library's bound is `6`). -/
theorem card_feedS_le5 {k : ℕ} (r : Rec σ k) : #(feedS r) ≤ 5 := by
  classical
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
  · exact (card_feed_le 0 _).trans (by norm_num)
  · exact (card_feed_le 0 _).trans (by norm_num)
  · have hsub : feedS (σ := σ) (k := k) (.tp (.fin b j)) ⊆
        insert (.fin b j, false) (insert (.chk 0 0 j, true) (insert (.chk 0 2 j, true)
          (insert (.chk 1 0 j, true) {(.chk 1 2 j, true)}))) := by
      intro x hx
      simp only [feedS, feed, mem_union, mem_insert, mem_singleton] at hx ⊢
      rcases hx with (h | h | h) | (h | h | h) <;> simp [h]
    refine (card_le_card hsub).trans ?_
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  · exact (card_feed_le 0 _).trans (by norm_num)

/-- **The local gadgets of a node above the qubits, in a factory**: at most
`5 (24 (e + 1) + 14)` (five feeding factories, `KnillConcat.Nested.card_feedS_le5`). -/
theorem card_gLoc_le' : ∀ (K n : ℕ) (g : RIn σ n K) (β : Node n), nlev n β ≠ 0 →
    #(gLoc K g β) ≤ 5 * compB σ
  | 0, _, g, _, _ => g.elim
  | K + 1, n, .inl (⟨⟨⟩, h⟩, r), β, hβ => by
    subst h
    change #(oloc r β) ≤ _
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (compB σ) fun f _ => ?_).trans ?_)
    · rw [card_map]
      exact card_srcLoc_le' K f.2 β hβ
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_feedS_le5 r)
  | K + 1, n, .inr (f, g), β, hβ => by
    change #((gLoc K g β).map (gup f)) ≤ _
    rw [card_map]
    exact card_gLoc_le' K n g β hβ

/-- **The Bell pairs of a node, in a factory**: at most `5 recB ^ 2`. -/
theorem card_gBell_le5 : ∀ (K n : ℕ) (g : RIn σ n K) (β : Node n),
    #(gBell K g β) ≤ 5 * recB σ ^ 2
  | 0, _, g, _ => g.elim
  | K + 1, n, .inl (⟨⟨⟩, h⟩, r), β => by
    subst h
    change #(obell r β) ≤ _
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (recB σ ^ 2) fun f _ => ?_).trans ?_)
    · rw [card_map]
      exact card_srcBell_le K f.2 β
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_feedS_le5 r)
  | K + 1, n, .inr (f, g), β => by
    change #((gBell K g β).map (mapPairE (gup f))) ≤ _
    rw [card_map]
    exact card_gBell_le5 K n g β

/-- **The physical locations of a qubit, in a factory**: at most `5 physB + 2`. -/
theorem card_gPhys_le5 : ∀ (K n : ℕ) (g : RIn σ n K) (β : Node n), nlev n β = 0 →
    #(gPhys K g β) ≤ 5 * physB σ + 2
  | 0, _, g, _, _ => g.elim
  | K + 1, n, .inl (⟨⟨⟩, h⟩, r), β, hβ => by
    subst h
    change #(ophys r β) ≤ _
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (physB σ) fun f _ => ?_).trans ?_)
      · rw [card_map]
        exact card_srcPhys_le K f.2 β hβ
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_feedS_le5 r)
    · rw [card_map]
      exact card_win_leaf_le r β
  | K + 1, n, .inr (f, g), β, hβ => by
    change #((gPhys K g β).map (lin f)) ≤ _
    rw [card_map]
    exact card_gPhys_le5 K n g β hβ

end Nested

namespace Top

open Nested

variable {σ : Sched} {n T k : ℕ}
  {real : Finset (TL σ n T k) → (TL σ n T k → V) × (FI T k → Adv σ n)}

theorem card_tloc_le' (P : Sch T k) (r : TRc T k) (β : Node n) (hβ : nlev n β ≠ 0) :
    #(tloc (σ := σ) P r β) ≤ 3 * compB σ := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (compB σ) fun f _ => ?_).trans ?_)
  · rw [card_map]
    exact card_srcLoc_le' n f.2 β hβ
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_feed_le P r)

/-- **The counts of the layout of the scheme, counted exactly per node**: at most
`5 (24 (e + 1) + 14)` local gadgets per node above the qubits (`430` for `e = 2`, against the
uniform `6 recB = 912`), `5 recB ^ 2` Bell pairs per node, singleton halves, at most
`5 physB + 2` physical locations per qubit at rate at most `q` each (a record reads at most five
factories, `KnillConcat.Nested.card_feedS_le5`; the library counts six). -/
theorem layout_countsR (P : Sch T k) {p : TL σ n T k → ℝ} {q : ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q) :
    (layout P real).CountsS p (5 * compB σ) (5 * recB σ ^ 2) ((5 * physB σ + 2) * q) where
  rate_nonneg := hp0
  r_nonneg := mul_nonneg (by positivity) hq0
  loc_le m g β hβ := by
    rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
    · subst h
      change #(tloc P r β) ≤ _
      exact (card_tloc_le' P r β hβ).trans (by omega)
    · change #((gLoc n g β).map (tup i)) ≤ _
      rw [card_map]
      exact card_gLoc_le' n m g β hβ
  bell_le m g β _ := by
    rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
    · subst h
      change #(tbell P r β) ≤ _
      exact (card_tbell_le P r β).trans (by omega)
    · change #((gBell n g β).map (mapPairE (tup i))) ≤ _
      rw [card_map]
      exact card_gBell_le5 n m g β
  half_le m g β SS hSS := by
    have h := layout_half_singleton P g β hSS
    exact ⟨h.1.le, h.2.le⟩
  phys_le m g β hβ := by
    have hc : #((layout P real).phys g β) ≤ 5 * physB σ + 2 := by
      rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
      · subst h
        exact (card_tphys_le P r β hβ).trans (by omega)
      · change #((gPhys n g β).map (tin i)) ≤ _
        rw [card_map]
        exact card_gPhys_le5 n m g β hβ
    refine (sum_le_card_nsmul _ _ q fun l _ => hq l).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq0

end Top

namespace Top

open Nested

variable {σ : Sched} {n T k : ℕ}
  {real : Finset (TL σ n T k) → (TL σ n T k → V) × (FI T k → Adv σ n)}

section Threshold

variable {w : Finset (TL σ n T k) → ℝ} {p : TL σ n T k → ℝ} {q : ℝ}

variable (P : Sch T k)

open scoped Classical in
/-- **Every gadget of the scheme fails rarely, from any counts with singleton halves**: if the
layout of the scheme satisfies `KnillConcat.RecLayout.CountsS p c d r`, under local stochastic
noise the flagged decoding of a level-`j` gadget fails with probability at most
`(kbS c d r j).1` (wrong at most `(kbS c d r j).2`). -/
theorem prob_gadget_fail_of_countsS {c d : ℕ} {r : ℝ} (hw : IsLocalStochastic w p)
    (hC : (layout P real).CountsS p c d r) (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) {j : ℕ}
    (g : TG σ n T k j) :
    ∑ Ψ with (layout P real).Fail g Ψ, w Ψ ≤ (kbS c d r j).1 ∧
      ∑ Ψ with (layout P real).Wrong g Ψ, w Ψ ≤ (kbS c d r j).2 :=
  RecLayout.prob_fail_leDS hw hC (layout_soundD P hreal) g

open scoped Classical in
/-- **A run of the scheme fails rarely, from any counts with singleton halves**: with
probability at most `2 T k (kbS c d r n).1`. -/
theorem prob_fail_of_countsS {c d : ℕ} {r : ℝ} (hw : IsLocalStochastic w p)
    (hC : (layout P real).CountsS p c d r) (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤ 2 * T * k * (kbS c d r n).1 := by
  have hstep := sum_filter_le_sum_of_exists hw.nonneg (fun Ψ => ¬ Success P (real Ψ).1 (real Ψ).2)
    (fun (r : TRc T k) Ψ => decR P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) r ≠ some 0)
    fun Ψ hΨ => by
      simp only [Success, not_forall] at hΨ
      obtain ⟨r, -, hr⟩ := hΨ
      exact ⟨r, hr⟩
  have hrec : ∀ t : TRc T k,
      ∑ Ψ with decR P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) t ≠ some 0, w Ψ ≤
        (kbS c d r n).1 := by
    intro t
    have h := (prob_gadget_fail_of_countsS P hw hC hreal (town t)).1
    simp only [fail_town] at h
    convert h using 0
  refine hstep.trans ((sum_le_sum fun t _ => hrec t).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

open scoped Classical in
/-- **A run of the scheme fails rarely** (the library's uniform counts, singleton halves): with
probability at most `2 T k (kbS c d r n).1`, `c = 6 recB`, `d = 6 recB ^ 2`,
`r = (6 physB + 2) q`. -/
theorem prob_fail_leS (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
      2 * T * k * (kbS (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) ((6 * physB σ + 2) * q) n).1 :=
  prob_fail_of_countsS P hw (layout_countsS P hw.rate_nonneg hq hq0) hreal

open scoped Classical in
/-- **A run of the scheme fails rarely** (counted per node, singleton halves): with probability
at most `2 T k (kbS c d r n).1`, `c = 5 (24 (e + 1) + 14)`, `d = 5 recB ^ 2`,
`r = (5 physB + 2) q`. -/
theorem prob_fail_leR (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
      2 * T * k * (kbS (5 * compB σ : ℕ) (5 * recB σ ^ 2 : ℕ) ((5 * physB σ + 2) * q) n).1 :=
  prob_fail_of_countsS P hw (layout_countsR P hw.rate_nonneg hq hq0) hreal

end Threshold

/-! ### The threshold theorems -/

section Scheme

variable {w : Finset (TL σ n T k) → ℝ} {p : TL σ n T k → ℝ} {q : ℝ}

/-- **The threshold parameter of counts `c`, `d`, `r`**:
`θ = (1 + 3 A) (3 A ^ 2 + d) (4 r + d r ^ 2)`, `A = 1 + c`. -/
noncomputable def θK (c d r : ℝ) : ℝ :=
  (1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d) * (4 * r + d * r ^ 2)

/-- **The scale of the failure bound**: `D = (1 + 3 A) (3 A ^ 2 + d)`. -/
noncomputable def DK (c d : ℝ) : ℝ := (1 + 3 * (1 + c)) * (3 * (1 + c) ^ 2 + d)

open scoped Classical in
/-- **The threshold theorem of Knill's scheme as a function of the counted numbers.** Let the
layout of the scheme (all the factories of all levels and the computation fed by them) satisfy
the counts `KnillConcat.RecLayout.CountsS p c d r`: at most `c` local gadgets and `d` Bell pairs
(with singleton halves) per node above the qubits, physical locations of total rate at most `r`
per qubit. Under local stochastic noise with rates `p`, if `θ = (1 + 3 A) (3 A ^ 2 + d)
(4 r + d r ^ 2) ≤ 1` (`A = 1 + c`), a run of `T` steps on `k` slots of level-`(2 K + 1)` blocks
fails (some physical record does not decode correctly) with probability at most
`2 T k θ ^ (2 ^ K) / D`, `D = (1 + 3 A) (3 A ^ 2 + d)`; on the complementary event, for all
actual logical outcomes, after every step every block is the encoded actual logical state with
only the errors of its last Bell pair, the history of decoded readouts is the ideal one, and every
adaptive logical Clifford is the ideal one. -/
theorem knill_scheme_threshold_of_counts {c d : ℕ} {r : ℝ} (K : ℕ) (hn : n = 2 * K + 1)
    (P : Sch T k) (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) (C : Ada n T k)
    {ρ₀ π₀ : Fin T → Fin k → Symp (Pos n) F2} (hρ : ∀ t b, ρ₀ t b ∈ N n)
    (hπ : ∀ t b, π₀ t b ∈ N n) (hw : IsLocalStochastic w p)
    (hC : (layout P real).CountsS p c d r) (hθ : θK c d r ≤ 1)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
        2 * T * k * (θK c d r ^ (2 ^ K) / DK c d) ∧
      ∀ Ψ, Success P (real Ψ).1 (real Ψ).2 →
        (∀ t ≤ T, run P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t =
          (prevN (dl (real Ψ).1 (real Ψ).2) t, ideal P ρ₀ t)) ∧
        ∀ (t : Fin T) (b : Fin k),
          C t b (run P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t).2 =
            C t b (ideal P ρ₀ t) := by
  refine ⟨?_, fun Ψ hs => ⟨fun t ht => run_eq P _ _ rep ρ₀ π₀ C hρ hπ t ht fun r _ hp => hs r hp,
    choice_eq P _ _ rep ρ₀ π₀ C hρ hπ hs⟩⟩
  subst hn
  refine (prob_fail_of_countsS P hw hC hreal).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (kbS_odd_le (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg hθ K).1

/-- **The counts of the scheme for three-step encoders**: `6 recB = 912`,
`6 recB ^ 2 = 138624`, `6 physB + 2 = 2816` (the library's), and `5 (24 (e + 1) + 14) = 430`,
`5 recB ^ 2 = 115520`, `5 physB + 2 = 2347` (counted per node). -/
theorem counts_e2 (σ : Sched) (he : σ.e = 2) :
    6 * recB σ = 912 ∧ 6 * recB σ ^ 2 = 138624 ∧ 6 * physB σ + 2 = 2816 ∧
      5 * compB σ = 430 ∧ 5 * recB σ ^ 2 = 115520 ∧ 5 * physB σ + 2 = 2347 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [recB, he]
  · simp [recB, he]
  · rw [physB_eq, he]
  · simp [compB, he]
  · simp [recB, he]
  · rw [physB_eq, he]

/-- The explicit condition `θ ≤ 1` for the counts `c`, `d`, `r = a q`, with a rate bound
`q ≤ Q` such that the condition holds at `q = Q`. -/
theorem θK_le_of_le {a c d Q q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hq0 : 0 ≤ q)
    (hq : q ≤ Q) (hQ : θK c d (a * Q) ≤ 1) : θK c d (a * q) ≤ 1 := by
  refine le_trans ?_ hQ
  unfold θK
  have h0 : 0 ≤ a * q := by positivity
  have h1 : a * q ≤ a * Q := mul_le_mul_of_nonneg_left hq ha
  have h2 : (a * q) ^ 2 ≤ (a * Q) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : 4 * (a * q) + d * (a * q) ^ 2 ≤ 4 * (a * Q) + d * (a * Q) ^ 2 := by
    nlinarith
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

open scoped Classical in
/-- **The threshold theorem of Knill's scheme with the counted threshold** (three-step encoders,
`e = 2`): under local stochastic noise of rate at most `q ≤ 10 ^ (-13)` per location, a run on
level-`(2 K + 1)` blocks fails with probability at most `2 T k θ ^ (2 ^ K) / D`, with the counts
`c = 430` (local gadgets per node, counted exactly), `d = 115520`, `r = 2347 q` (five feeding
factories per record, `KnillConcat.Nested.card_feedS_le5`),
`θ = KnillConcat.Top.θK c d r ≤ 1`, `D = KnillConcat.Top.DK c d`; on the complementary event it is
correct and every adaptive choice is the ideal one. This replaces the threshold `10 ^ (-42)` of
`KnillConcat.Top.knill_scheme_threshold_e2`, for the same scheme and the same layout. -/
theorem knill_scheme_threshold_counted (K : ℕ) (hn : n = 2 * K + 1) (he : σ.e = 2)
    (P : Sch T k) (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) (C : Ada n T k)
    {ρ₀ π₀ : Fin T → Fin k → Symp (Pos n) F2} (hρ : ∀ t b, ρ₀ t b ∈ N n)
    (hπ : ∀ t b, π₀ t b ∈ N n) (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 / 10 ^ 13) (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
        2 * T * k * (θK 430 115520 (2347 * q) ^ (2 ^ K) / DK 430 115520) ∧
      ∀ Ψ, Success P (real Ψ).1 (real Ψ).2 →
        (∀ t ≤ T, run P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t =
          (prevN (dl (real Ψ).1 (real Ψ).2) t, ideal P ρ₀ t)) ∧
        ∀ (t : Fin T) (b : Fin k),
          C t b (run P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t).2 =
            C t b (ideal P ρ₀ t) := by
  obtain ⟨-, -, -, h1, h3, h4⟩ := counts_e2 σ he
  have r4 : (5 * (physB σ : ℝ) + 2) = 2347 := by exact_mod_cast h4
  have hC := layout_countsR (real := real) P hw.rate_nonneg hq hq0
  rw [h1, h3, r4] at hC
  have hθ : θK 430 115520 (2347 * q) ≤ 1 :=
    θK_le_of_le (by norm_num) (by norm_num) (by norm_num) hq0 hq1 (by norm_num [θK])
  have h := knill_scheme_threshold_of_counts K hn P rep C hρ hπ hw hC (by exact_mod_cast hθ)
    hreal
  push_cast at h
  exact h

open scoped Classical in
/-- **The threshold with the library's uniform counts and singleton halves** (three-step
encoders, `e = 2`): with `c = 912`, `d = 138624`, `r = 2816 q`, for every `q ≤ 10 ^ (-14)` a run
on level-`(2 K + 1)` blocks fails with probability at most `2 T k θ ^ (2 ^ K) / D`. -/
theorem knill_scheme_threshold_singleton (K : ℕ) (hn : n = 2 * K + 1) (he : σ.e = 2)
    (P : Sch T k) (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 / 10 ^ 14) (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
        2 * T * k * (θK 912 138624 (2816 * q) ^ (2 ^ K) / DK 912 138624) := by
  obtain ⟨h2, h3, h4, -, -, -⟩ := counts_e2 σ he
  have r4 : (6 * (physB σ : ℝ) + 2) = 2816 := by exact_mod_cast h4
  have hC := layout_countsS (real := real) P hw.rate_nonneg hq hq0
  rw [h2, h3, r4] at hC
  have hθ : θK 912 138624 (2816 * q) ≤ 1 :=
    θK_le_of_le (by norm_num) (by norm_num) (by norm_num) hq0 hq1 (by norm_num [θK])
  subst hn
  refine (prob_fail_of_countsS P hw hC hreal).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := (kbS_odd_le (c := 912) (d := 138624) (by norm_num) (by norm_num) hC.r_nonneg
    (by unfold θK at hθ; exact hθ) K).1
  push_cast
  unfold θK DK
  exact h

/-- **The threshold parameter of the library's recursion** (crude halves):
`θ = (1 + 3 A) A ^ 2 (3 + d) (4 r + d r ^ 2)`. -/
noncomputable def θL (c d r : ℝ) : ℝ :=
  (1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d)) * (4 * r + d * r ^ 2)

/-- The scale of the bound of the library's recursion: `(1 + 3 A) A ^ 2 (3 + d)`. -/
noncomputable def DL (c d : ℝ) : ℝ := (1 + 3 * (1 + c)) * ((1 + c) ^ 2 * (3 + d))

open scoped Classical in
/-- **The library's recursion solved sharply** (three-step encoders, `e = 2`): with the library's
own bound `2 T k X_n` (`KnillConcat.Top.prob_fail_le`, recursion `kb`, crude Bell halves,
`c = 912`, `d = 138624`, `r = 2816 q`), for every `q ≤ 2.5 · 10 ^ (-19)` a run on
level-`(2 K + 1)` blocks fails with probability at most `2 T k θ ^ (2 ^ K) / D`
(`θ = KnillConcat.Top.θL c d r ≤ 1`, `D = KnillConcat.Top.DL c d`). Only the solution of the
recursion changes: the condition `κ (4 + d) r ≤ 1` of `KnillConcat.Top.threshold_e2` holds only
for `q ≤ 1.66 · 10 ^ (-42)`. -/
theorem knill_scheme_threshold_sharp (K : ℕ) (hn : n = 2 * K + 1) (he : σ.e = 2) (P : Sch T k)
    (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / (4 * 10 ^ 18))
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
      2 * T * k * (θL 912 138624 (2816 * q) ^ (2 ^ K) / DL 912 138624) := by
  obtain ⟨h2, h3, h4, -, -, -⟩ := counts_e2 σ he
  have hθ : θL 912 138624 (2816 * q) ≤ 1 := by
    unfold θL
    exact kθ_le_of_lib hq0 hq1
  have r2 : 6 * (recB σ : ℝ) = 912 := by exact_mod_cast h2
  have r3 : 6 * (recB σ : ℝ) ^ 2 = 138624 := by exact_mod_cast h3
  have r4 : (6 * (physB σ : ℝ) + 2) = 2816 := by exact_mod_cast h4
  have hb := prob_fail_le (real := real) P hw hq hq0 hreal
  rw [r2, r3, r4] at hb
  subst hn
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := (kb_odd_le_sharp (Nat.cast_nonneg 912) (Nat.cast_nonneg 138624)
    (mul_nonneg (by norm_num) hq0 : (0 : ℝ) ≤ 2816 * q) hθ K).1
  push_cast at h ⊢
  exact h

/-- **The counted bound is below the library's** at every rate: `kbS ≤ kb` level by level
(singleton halves cost less than halves of `1 + c` gadgets). -/
theorem kbS_le_kb {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    ∀ m, (kbS c d r m).1 ≤ (kb c d r m).1 ∧ (kbS c d r m).2 ≤ (kb c d r m).2
  | 0 => ⟨le_rfl, le_rfl⟩
  | m + 1 => by
    have ih := kbS_le_kb hc hd hr m
    have hS := kbS_nonneg hc hd hr m
    have hA : 1 ≤ 1 + c := by linarith
    have hX : kXS c d r m ≤ kX c d r m := by
      unfold kXS kX; split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left ih.1 (by linarith)
    have hZ : kZS c d r m ≤ kZ c d r m := by
      unfold kZS kZ; split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_left ih.2 (by linarith)
    have hX0 : 0 ≤ kXS c d r m := by unfold kXS; split_ifs <;> nlinarith [hS.1]
    have hZ0 : 0 ≤ kZS c d r m := by unfold kZS; split_ifs <;> nlinarith [hS.2]
    have hmono := topE_mono m hX0 hZ0 hX hZ
    have hsq : (kbS c d r m).1 ^ 2 ≤ kX c d r m ^ 2 := by
      have h1 : (kbS c d r m).1 ≤ kX c d r m := by
        unfold kX; split_ifs with h0
        · subst h0; exact le_of_eq rfl
        · calc (kbS c d r m).1 ≤ (kb c d r m).1 := ih.1
            _ ≤ (1 + c) * (kb c d r m).1 :=
                le_mul_of_one_le_left (kb_nonneg hc hd hr m).1 hA
      exact pow_le_pow_left₀ hS.1 h1 2
    rw [kbS_succ, kb_succ]
    exact ⟨add_le_add hmono.1 (mul_le_mul_of_nonneg_left hsq hd),
      add_le_add hmono.2 (mul_le_mul_of_nonneg_left hsq hd)⟩

end Scheme

/-! ### A satisfiable instance -/

/-- **The hypotheses of `KnillConcat.Top.knill_scheme_threshold_counted` are satisfiable**: the
fault-free realization places its faults at faulty locations, and independent noise at the rate
`10 ^ (-13)` is local stochastic. -/
theorem counted_instance (σ : Sched) (n T k : ℕ) :
    (∀ Ψ (l : TL σ n T k), (realZero σ n T k Ψ).1 l ≠ 0 → l ∈ Ψ) ∧
    IsLocalStochastic (faultWeight fun _ : TL σ n T k => (1 / 10 ^ 13 : ℝ))
      (fun _ => (1 / 10 ^ 13 : ℝ)) := by
  obtain ⟨h1, h2, -⟩ := instance_holds σ n T k (q := 1 / 10 ^ 13) (by norm_num) (by norm_num)
  exact ⟨h1, h2⟩

end Top

end KnillConcat
