/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Tournament
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Graphs of large girth and large chromatic number

**Theorem** (`ErdosGirth.exists_girth_chromatic`, Erdős 1959). For all `g` and `k` there is a
finite graph with no cycle of length at most `g` that is not `k`-colourable. Locally the graph
looks like a forest, yet globally it needs many colours.

**Proof** (the deletion method). Take the random graph `G(n, p)` with `m = t²` for
`t = 16 g + 2 k + 40`, `n = m^{2g+3}`, `p = m^{-(2g+1)}` and `a = m^{2g+2}`, so `n p = m²` and
`p a = m` (`ErdosGirth.params`).

* The expected number of cycles of length `ℓ ≤ g` (as injective cyclic sequences) is at most
  `(n p)^ℓ = m^{2ℓ}` (`ErdosGirth.expect_cyc_le`), so the expected number `X` of short cycles
  satisfies `2 g E[X] / n ≤ 2 g² / m³ < 1/2`.
* The probability of an independent set of size `a` is at most
  `C(n, a) (1 - p)^{C(a, 2)} ≤ exp(a log n - p C(a, 2)) < 1/2` (`ErdosGirth.prob_indep_le`),
  since `p (a - 1) / 2 ≈ m / 2 ≫ log n`.
* So some graph has `2 g X < n` and no independent `a`-set (`ErdosGirth.exists_edges`).
  Deleting all vertices of short cycles leaves more than `n / 2 ≥ k (a - 1)` vertices, no short
  cycles, and still no independent `a`-set, so no `k`-colouring exists: some colour class would
  have `a` vertices (`ErdosGirth.exists_graph_of_edges`).

The probability space is modelled by the weights `w(S) = p^{|S|} (1 - p)^{N - |S|}` on edge sets
`S` (`ErdosGirth.sum_weight_superset`, `ErdosGirth.sum_weight_disjoint`).

## References

* P. Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959).
* N. Alon and J. Spencer, *The Probabilistic Method*, §3.3.
-/

open Finset Real

namespace ErdosGirth

/-! ### The random-subset weights -/

section Weights

variable {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ)

/-- The probability `p^{|S|} (1 - p)^{N - |S|}` of the edge set `S`. -/
noncomputable def wt (S : Finset E) : ℝ := p ^ #S * (1 - p) ^ (Fintype.card E - #S)

theorem wt_eq (S : Finset E) : wt p S = (∏ _e ∈ S, p) * ∏ _e ∈ univ \ S, (1 - p) := by
  rw [wt, prod_const, prod_const, card_sdiff_of_subset (subset_univ _), card_univ]

omit [DecidableEq E] in
theorem wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (S : Finset E) : 0 ≤ wt p S := by
  unfold wt; have : 0 ≤ 1 - p := by linarith
  positivity

/-- **The probability that `S ⊇ P` is `p^{|P|}`.** -/
theorem sum_weight_superset (P : Finset E) :
    ∑ S : Finset E, (if P ⊆ S then wt p S else 0) = p ^ #P := by
  have h := prod_add (fun _ : E => p) (fun e => if e ∉ P then 1 - p else 0) univ
  have hL : ∏ e : E, (p + if e ∉ P then 1 - p else 0) = p ^ #P := by
    rw [show (fun e : E => p + if e ∉ P then 1 - p else 0) = fun e => if e ∈ P then p else 1 by
      funext e; split_ifs <;> simp_all]
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter, univ_inter]
  rw [hL, powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_ite_zero]
  by_cases hPS : P ⊆ S
  · have : ∀ e ∈ univ \ S, e ∉ P := fun e he hP => (mem_sdiff.1 he).2 (hPS hP)
    rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_left_of_eq_true _ _ (eq_true hPS), wt_eq]
  · have : ¬ ∀ e ∈ univ \ S, e ∉ P := fun h' => hPS fun e he => by
      by_contra hS; exact h' e (mem_sdiff.2 ⟨mem_univ _, hS⟩) he
    rw [ite_eq_right_of_eq_false _ _ (eq_false this),
      ite_eq_right_of_eq_false _ _ (eq_false hPS), mul_zero]

/-- **The probability that `S` avoids `Q` is `(1 - p)^{|Q|}`.** -/
theorem sum_weight_disjoint (Q : Finset E) :
    ∑ S : Finset E, (if Disjoint Q S then wt p S else 0) = (1 - p) ^ #Q := by
  have h := prod_add (fun e : E => if e ∉ Q then p else 0) (fun _ => 1 - p) univ
  have hL : ∏ e : E, ((if e ∉ Q then p else 0) + (1 - p)) = (1 - p) ^ #Q := by
    rw [show (fun e : E => (if e ∉ Q then p else 0) + (1 - p)) =
        fun e => if e ∈ Q then 1 - p else 1 by funext e; split_ifs <;> simp_all]
    rw [prod_ite, prod_const_one, mul_one, prod_const, filter_mem_eq_inter, univ_inter]
  rw [hL, powerset_univ] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_ite_zero]
  by_cases hQS : Disjoint Q S
  · have : ∀ e ∈ S, e ∉ Q := fun e he hQ => disjoint_left.1 hQS hQ he
    rw [ite_eq_left_of_eq_true _ _ (eq_true this), ite_eq_left_of_eq_true _ _ (eq_true hQS), wt_eq]
  · have : ¬ ∀ e ∈ S, e ∉ Q := fun h' => hQS (disjoint_left.2 fun e hQ hS => h' e hS hQ)
    rw [ite_eq_right_of_eq_false _ _ (eq_false this),
      ite_eq_right_of_eq_false _ _ (eq_false hQS), zero_mul]

omit [DecidableEq E] in
theorem sum_weight : ∑ S : Finset E, wt p S = 1 := by
  classical
  simpa using sum_weight_superset p (∅ : Finset E)

end Weights

/-! ### Graphs on `Fin n` as edge sets -/

open Tournament

variable {n : ℕ}

/-- Adjacency in the edge set `S`. -/
def Adj (S : Finset (Pair n)) (a b : Fin n) : Prop := ∃ h : a ≠ b, pair a b h ∈ S

theorem adj_symm {S : Finset (Pair n)} {a b : Fin n} (h : Adj S a b) : Adj S b a := by
  obtain ⟨hab, h⟩ := h
  exact ⟨hab.symm, by rwa [pair_comm]⟩

/-- The successor `i + 1 mod ℓ` on `Fin ℓ`. -/
def nxt {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ := ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by have := i.isLt; omega)⟩

theorem nxt_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : nxt i ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nxt] at this
  rcases Nat.lt_or_ge (i.val + 1) ℓ with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · have h2 : (i.val + 1) % ℓ = 0 := by
      rw [show i.val + 1 = ℓ by have := i.isLt; omega, Nat.mod_self]
    omega

theorem nxt_nxt_ne {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : nxt (nxt i) ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nxt] at this
  have hi := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) ℓ with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this
    rcases Nat.lt_or_ge (i.val + 2) ℓ with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at this; omega
    · have h3 : (i.val + 1 + 1) % ℓ = 0 := by rw [show i.val + 1 + 1 = ℓ by omega, Nat.mod_self]
      omega
  · have h3 : (i.val + 1) % ℓ = 0 := by rw [show i.val + 1 = ℓ by omega, Nat.mod_self]
    rw [h3, Nat.mod_eq_of_lt (by omega)] at this; omega

/-- A cyclic sequence `c` is a cycle of `S`: consecutive vertices are adjacent. -/
def IsCyc (S : Finset (Pair n)) {ℓ : ℕ} (c : Fin ℓ → Fin n) : Prop :=
  ∀ i, Adj S (c i) (c (nxt i))

/-- The edges of an injective cyclic sequence of length `ℓ ≥ 2`. -/
noncomputable def cycEdges {ℓ : ℕ} (c : Fin ℓ → Fin n) (hc : Function.Injective c)
    (hℓ : 2 ≤ ℓ) : Finset (Pair n) :=
  univ.image fun i => pair (c i) (c (nxt i)) (hc.ne (nxt_ne hℓ i).symm)

theorem card_cycEdges {ℓ : ℕ} (c : Fin ℓ → Fin n) (hc : Function.Injective c) (hℓ : 3 ≤ ℓ) :
    #(cycEdges c hc (by omega)) = ℓ := by
  rw [cycEdges, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  simp only [pair_eq_iff, hc.eq_iff] at hij
  rcases hij with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact h
  · exact absurd (by rw [← h1]; exact h2) (nxt_nxt_ne hℓ j)

theorem isCyc_iff {S : Finset (Pair n)} {ℓ : ℕ} (c : Fin ℓ → Fin n) (hc : Function.Injective c)
    (hℓ : 2 ≤ ℓ) : IsCyc S c ↔ cycEdges c hc hℓ ⊆ S := by
  constructor
  · intro h e he
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    obtain ⟨_, hi⟩ := h i
    exact hi
  · intro h i
    exact ⟨hc.ne (nxt_ne hℓ i).symm, h (mem_image_of_mem _ (mem_univ i))⟩

/-! ### Independent sets -/

/-- The pairs inside `A`. -/
def inside (A : Finset (Fin n)) : Finset (Pair n) := {e | e.val.1 ∈ A ∧ e.val.2 ∈ A}

theorem choose_two_le_card_inside (A : Finset (Fin n)) : (#A).choose 2 ≤ #(inside A) := by
  rw [← card_powersetCard]
  refine card_le_card_of_surjOn (fun e : Pair n => ({e.val.1, e.val.2} : Finset (Fin n))) ?_
  intro T hT
  obtain ⟨hTA, hT2⟩ := mem_powersetCard.1 hT
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT2
  have hx : x ∈ A := hTA (by simp)
  have hy : y ∈ A := hTA (by simp)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨⟨(x, y), h⟩, by simp [inside, hx, hy], rfl⟩
  · exact ⟨⟨(y, x), h⟩, by simp [inside, hx, hy], Finset.pair_comm y x⟩

theorem pair_of_lt {a b : Fin n} (h : a < b) : pair a b h.ne = ⟨(a, b), h⟩ := by
  simp [pair, h]

/-! ### Short cycles and girth -/

/-- If a graph has no injective cyclic sequence of adjacent vertices of length `3 ≤ ℓ ≤ g`, then
its girth exceeds `g`. -/
theorem lt_egirth_of {V : Type*} (G : SimpleGraph V) (g : ℕ)
    (h : ∀ ℓ, 3 ≤ ℓ → ℓ ≤ g → ∀ c : Fin ℓ → V, Function.Injective c →
      ¬ ∀ i, G.Adj (c i) (c (nxt i))) : (g : ℕ∞) < G.egirth := by
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top g), SimpleGraph.le_egirth]
  intro u w hw
  by_contra hlt
  have hlen : w.length < g + 1 := by
    have := not_le.1 hlt
    exact_mod_cast this
  have h3 := hw.three_le_length
  refine h w.length h3 (by omega) (fun i => w.getVert i) ?_ ?_
  · intro i j hij
    exact Fin.ext (hw.getVert_injOn' (show i.val < w.length by omega)
      (show j.val < w.length by omega) hij)
  · intro i
    have hi := i.isLt
    have hadj := w.adj_getVert_succ (i := i.val) hi
    simp only [nxt]
    rcases Nat.lt_or_ge (i.val + 1) w.length with h1 | h1
    · rwa [Nat.mod_eq_of_lt h1]
    · rw [show i.val + 1 = w.length by omega, SimpleGraph.Walk.getVert_length] at hadj
      rwa [show i.val + 1 = w.length by omega, Nat.mod_self, SimpleGraph.Walk.getVert_zero]

/-- The graph on `Fin n` with edge set `S`. -/
def toGraph (S : Finset (Pair n)) : SimpleGraph (Fin n) where
  Adj := Adj S
  symm := ⟨fun _ _ h => adj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### Expectations -/

section Random

variable (p : ℝ)

open Classical in
/-- The injective maps `Fin ℓ → Fin n`. -/
noncomputable def inj (ℓ : ℕ) : Finset (Fin ℓ → Fin n) := {c | Function.Injective c}

open Classical in
/-- The injective `ℓ`-cycles of `S`. -/
noncomputable def cyc (ℓ : ℕ) (S : Finset (Pair n)) : Finset (Fin ℓ → Fin n) :=
  {c ∈ inj ℓ | IsCyc S c}

open Classical in
theorem prob_isCyc {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (c : Fin ℓ → Fin n) (hc : Function.Injective c) :
    ∑ S : Finset (Pair n), (if IsCyc S c then wt p S else 0) = p ^ ℓ := by
  have h := sum_weight_superset p (cycEdges c hc (by omega))
  rw [card_cycEdges c hc hℓ] at h
  rw [← h]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : IsCyc S c
  · simp [hS, (isCyc_iff c hc (by omega)).1 hS]
  · simp [hS, mt (isCyc_iff c hc (by omega)).2 hS]

open Classical in
/-- **The expected number of injective `ℓ`-cycles is at most `(n p)^ℓ`.** -/
theorem expect_cyc_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hp : 0 ≤ p) :
    ∑ S : Finset (Pair n), wt p S * #(cyc ℓ S) ≤ (n : ℝ) ^ ℓ * p ^ ℓ := by
  calc ∑ S : Finset (Pair n), wt p S * #(cyc ℓ S)
      = ∑ c ∈ inj ℓ, ∑ S : Finset (Pair n), (if IsCyc S c then wt p S else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [cyc, card_filter, Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        split_ifs <;> simp
    _ = ∑ c ∈ inj ℓ, p ^ ℓ :=
        sum_congr rfl fun c hc => prob_isCyc p hℓ c (by simpa [inj] using hc)
    _ ≤ (n : ℝ) ^ ℓ * p ^ ℓ := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        have : #(inj ℓ : Finset (Fin ℓ → Fin n)) ≤ n ^ ℓ :=
          (card_filter_le _ _).trans (by simp)
        exact_mod_cast this

open Classical in
/-- The number of short cycles (lengths `3, …, g`). -/
noncomputable def X (g : ℕ) (S : Finset (Pair n)) : ℕ := ∑ ℓ ∈ Icc 3 g, #(cyc ℓ S)

open Classical in
/-- The vertices on short cycles. -/
noncomputable def bad (g : ℕ) (S : Finset (Pair n)) : Finset (Fin n) :=
  (Icc 3 g).biUnion fun ℓ => (cyc ℓ S).biUnion fun c => univ.image c

theorem card_bad_le (g : ℕ) (S : Finset (Pair n)) : #(bad g S) ≤ g * X g S := by
  unfold bad X
  rw [mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun ℓ hℓ => ?_)
  calc #((cyc ℓ S).biUnion fun c => univ.image c) ≤ ∑ c ∈ cyc ℓ S, #(univ.image c) :=
        card_biUnion_le
    _ ≤ ∑ _c ∈ cyc ℓ S, g :=
        sum_le_sum fun c _ => card_image_le.trans (by simp [(mem_Icc.1 hℓ).2])
    _ = g * #(cyc ℓ S) := by rw [sum_const, smul_eq_mul, mul_comm]

theorem expect_X_le (g : ℕ) (hp : 0 ≤ p) :
    ∑ S : Finset (Pair n), wt p S * X g S ≤ ∑ ℓ ∈ Icc 3 g, (n : ℝ) ^ ℓ * p ^ ℓ := by
  simp only [X, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun ℓ hℓ => expect_cyc_le p (mem_Icc.1 hℓ).1 hp

/-- `S` has an independent set of size `a`. -/
def HasIndep (a : ℕ) (S : Finset (Pair n)) : Prop :=
  ∃ A : Finset (Fin n), #A = a ∧ Disjoint (inside A) S

open Classical in
/-- **The probability of an independent `a`-set is at most `C(n, a) (1 - p)^{C(a, 2)}`.** -/
theorem prob_indep_le (a : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ S : Finset (Pair n), (if HasIndep a S then wt p S else 0) ≤
      (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) := by
  have hnn : ∀ (B : Finset (Fin n)) (S : Finset (Pair n)),
      0 ≤ (if Disjoint (inside B) S then wt p S else 0) := fun B S => by
    split_ifs
    · exact wt_nonneg hp0 hp1 S
    · exact le_rfl
  calc ∑ S : Finset (Pair n), (if HasIndep a S then wt p S else 0)
      ≤ ∑ S : Finset (Pair n), ∑ A ∈ powersetCard a (univ : Finset (Fin n)),
          (if Disjoint (inside A) S then wt p S else 0) := by
        refine sum_le_sum fun S _ => ?_
        split_ifs with h
        · obtain ⟨A, hA, hd⟩ := h
          have hmem : A ∈ powersetCard a (univ : Finset (Fin n)) :=
            mem_powersetCard.2 ⟨subset_univ _, hA⟩
          refine le_trans ?_ (single_le_sum
            (f := fun A => if Disjoint (inside A) S then wt p S else 0)
            (fun B _ => hnn B S) hmem)
          simp [hd]
        · exact sum_nonneg fun B _ => hnn B S
    _ = ∑ A ∈ powersetCard a (univ : Finset (Fin n)), (1 - p) ^ #(inside A) := by
        rw [sum_comm]
        exact sum_congr rfl fun A _ => sum_weight_disjoint p _
    _ ≤ ∑ _A ∈ powersetCard a (univ : Finset (Fin n)), (1 - p) ^ (a.choose 2) := by
        refine sum_le_sum fun A hA => pow_le_pow_of_le_one (by linarith) (by linarith) ?_
        rw [← (mem_powersetCard.1 hA).2]
        exact choose_two_le_card_inside A
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem exists_lt_one_of_sum_lt {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (hf : ∑ i, w i * f i < 1) : ∃ i, f i < 1 := by
  by_contra h
  push Not at h
  have : ∑ i, w i ≤ ∑ i, w i * f i :=
    sum_le_sum fun i _ => le_mul_of_one_le_right (hw i) (h i)
  linarith

/-- **The first moment step.** If the expected value of `1[independent a-set] + 2g X / n` is
below `1`, some edge set has no independent `a`-set and fewer than `n / 2` vertices on short
cycles. -/
theorem exists_edges (g a : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 0 < n)
    (h : (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) +
      2 * g / n * ∑ ℓ ∈ Icc 3 g, (n : ℝ) ^ ℓ * p ^ ℓ < 1) :
    ∃ S : Finset (Pair n), ¬ HasIndep a S ∧ 2 * #(bad g S) < n := by
  classical
  have hsum : ∑ S : Finset (Pair n),
      wt p S * ((if HasIndep a S then 1 else 0) + 2 * g / n * X g S) < 1 := by
    calc ∑ S : Finset (Pair n), wt p S * ((if HasIndep a S then 1 else 0) + 2 * g / n * X g S)
        = ∑ S : Finset (Pair n), (if HasIndep a S then wt p S else 0) +
            2 * g / n * ∑ S : Finset (Pair n), wt p S * X g S := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun S _ => ?_
          split_ifs <;> ring
      _ ≤ (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) +
            2 * g / n * ∑ ℓ ∈ Icc 3 g, (n : ℝ) ^ ℓ * p ^ ℓ := by
          gcongr
          · exact prob_indep_le p a hp0 hp1
          · exact expect_X_le p g hp0
      _ < 1 := h
  obtain ⟨S, hS⟩ := exists_lt_one_of_sum_lt (wt p)
    (fun S => (if HasIndep a S then 1 else 0) + 2 * g / n * X g S)
    (wt_nonneg hp0 hp1) (sum_weight p) hsum
  have hX : (0 : ℝ) ≤ 2 * g / n * X g S := by positivity
  refine ⟨S, fun hI => ?_, ?_⟩
  · simp only [hI, ↓reduceIte] at hS
    linarith
  · have h2 : 2 * g / n * (X g S : ℝ) < 1 := by
      split_ifs at hS <;> linarith
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_mul_eq_mul_div, div_lt_one hnR] at h2
    have h3 : (2 * #(bad g S) : ℝ) ≤ 2 * g * X g S := by
      have := card_bad_le g S
      rw [mul_assoc]
      gcongr
      exact_mod_cast this
    exact_mod_cast h3.trans_lt h2

end Random

/-! ### Deleting the short cycles -/

/-- **The deletion step.** Removing the vertices on short cycles leaves a graph of girth `> g`;
if there is no independent `a`-set and more than `k (a - 1)` vertices remain, it is not
`k`-colourable. -/
theorem exists_graph_of_edges (g k a : ℕ) (S : Finset (Pair n)) (hI : ¬ HasIndep a S)
    (hbad : 2 * #(bad g S) < n) (hka : 2 * k * (a - 1) ≤ n) :
    ∃ G : SimpleGraph {v : Fin n // v ∉ bad g S}, (g : ℕ∞) < G.egirth ∧ ¬ G.Colorable k := by
  classical
  refine ⟨(toGraph S).comap Subtype.val, ?_, ?_⟩
  · apply lt_egirth_of
    intro ℓ h3 hg c hc hcyc
    have hmem : Subtype.val ∘ c ∈ cyc ℓ S := by
      simp only [cyc, inj, mem_filter, mem_univ, true_and]
      exact ⟨Subtype.val_injective.comp hc, fun i => hcyc i⟩
    have : (c ⟨0, by omega⟩).val ∈ bad g S := by
      simp only [bad, mem_biUnion, mem_Icc, mem_image, mem_univ, true_and]
      exact ⟨ℓ, ⟨h3, hg⟩, _, hmem, ⟨0, by omega⟩, rfl⟩
    exact (c ⟨0, by omega⟩).property this
  · rintro ⟨C⟩
    have hcard : k * (a - 1) < Fintype.card {v : Fin n // v ∉ bad g S} := by
      simp only [Fintype.card_subtype, filter_not, filter_mem_eq_inter, univ_inter,
        card_univ_sdiff, Fintype.card_fin]
      have : 2 * k * (a - 1) = 2 * (k * (a - 1)) := by ring
      omega
    obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := (univ : Finset {v : Fin n // v ∉ bad g S})) (t := (univ : Finset (Fin k)))
      (f := C) (n := a - 1) (fun _ _ => mem_univ _) (by simpa using hcard)
    obtain ⟨A, hAB, hA⟩ := exists_subset_card_eq
      (s := ({x ∈ univ | C x = y} : Finset {v : Fin n // v ∉ bad g S}).map
        (Function.Embedding.subtype _)) (n := a) (by rw [card_map]; omega)
    apply hI
    refine ⟨A, hA, disjoint_left.2 fun e he heS => ?_⟩
    simp only [inside, mem_filter, mem_univ, true_and] at he
    obtain ⟨u, hu, hu'⟩ := mem_map.1 (hAB he.1)
    obtain ⟨v, hv, hv'⟩ := mem_map.1 (hAB he.2)
    simp only [mem_filter, mem_univ, true_and] at hu hv
    simp only [Function.Embedding.coe_subtype] at hu' hv'
    have hadj : ((toGraph S).comap Subtype.val).Adj u v := by
      change Adj S u.val v.val
      rw [hu', hv']
      exact ⟨e.property.ne, by rw [pair_of_lt e.property]; exact heS⟩
    exact C.valid hadj (hu.trans hv.symm)

/-! ### The parameters -/

/-- The numbers: `t = 16 g + 2 k + 40`, `m = t²`, `n = m^{2g+3}`, `a = m^{2g+2}`,
`p = m^{-(2g+1)}`, so that `n p = m²` and `p a = m`. -/
theorem params (g k : ℕ) : ∃ n a : ℕ, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 < n ∧ 2 * k * (a - 1) ≤ n ∧
    (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) +
      2 * g / n * ∑ ℓ ∈ Icc 3 g, (n : ℝ) ^ ℓ * p ^ ℓ < 1 := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 16 * g + 2 * k + 40 := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by omega
  have hm1 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht1
  refine ⟨(t ^ 2) ^ (2 * g + 3), (t ^ 2) ^ (2 * g + 2), 1 / ((t : ℝ) ^ 2) ^ (2 * g + 1),
    by positivity, ?_, by positivity, ?_, ?_⟩
  · have : (1 : ℝ) ≤ ((t : ℝ) ^ 2) ^ (2 * g + 1) :=
      one_le_pow₀ (by exact_mod_cast hm1)
    exact div_le_one_of_le₀ this (by positivity)
  · have h2k : 2 * k ≤ t ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) t)
    calc 2 * k * ((t ^ 2) ^ (2 * g + 2) - 1) ≤ 2 * k * (t ^ 2) ^ (2 * g + 2) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ t ^ 2 * (t ^ 2) ^ (2 * g + 2) := Nat.mul_le_mul_right _ h2k
      _ = (t ^ 2) ^ (2 * g + 3) := by ring
  · set T : ℝ := (t : ℝ) with hT
    have hT1 : (1 : ℝ) ≤ T := by rw [hT]; exact_mod_cast ht1
    have hTg : (16 * g + 28 : ℝ) ≤ T := by
      rw [hT, ht]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hT0 : (0 : ℝ) < T := by linarith
    set M : ℝ := T ^ 2 with hM
    have hM1 : 1 ≤ M := by rw [hM]; nlinarith
    have hM0 : 0 < M := by linarith
    have hMT : T ≤ M := by rw [hM]; nlinarith
    push_cast
    rw [← hT, ← hM]
    set p : ℝ := 1 / M ^ (2 * g + 1) with hp
    set A : ℝ := M ^ (2 * g + 2) with hA
    have hA2 : 2 ≤ A := by
      rw [hA]
      calc (2 : ℝ) ≤ M := by nlinarith
        _ = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ (2 * g + 2) := pow_le_pow_right₀ hM1 (by omega)
    -- the cycle term
    have hcyc : 2 * g / M ^ (2 * g + 3) * ∑ ℓ ∈ Icc 3 g, (M ^ (2 * g + 3)) ^ ℓ * p ^ ℓ < 1 / 2 := by
      have hnp : M ^ (2 * g + 3) * p = M ^ 2 := by
        rw [hp]; field_simp; ring
      have hsum : ∑ ℓ ∈ Icc 3 g, (M ^ (2 * g + 3)) ^ ℓ * p ^ ℓ ≤ g * (M ^ 2) ^ g := by
        calc ∑ ℓ ∈ Icc 3 g, (M ^ (2 * g + 3)) ^ ℓ * p ^ ℓ
            = ∑ ℓ ∈ Icc 3 g, (M ^ 2) ^ ℓ := by
              refine sum_congr rfl fun ℓ _ => ?_
              rw [← mul_pow, hnp]
          _ ≤ ∑ _ℓ ∈ Icc 3 g, (M ^ 2) ^ g :=
              sum_le_sum fun ℓ hℓ => pow_le_pow_right₀ (by nlinarith) (mem_Icc.1 hℓ).2
          _ = #(Icc 3 g) * (M ^ 2) ^ g := by rw [sum_const, nsmul_eq_mul]
          _ ≤ g * (M ^ 2) ^ g := by
              gcongr
              rw [Nat.card_Icc]
              exact_mod_cast (by omega : g + 1 - 3 ≤ g)
      calc 2 * g / M ^ (2 * g + 3) * ∑ ℓ ∈ Icc 3 g, (M ^ (2 * g + 3)) ^ ℓ * p ^ ℓ
          ≤ 2 * g / M ^ (2 * g + 3) * (g * (M ^ 2) ^ g) := by gcongr
        _ = 2 * g ^ 2 / M ^ 3 := by field_simp; ring
        _ < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hgM : (2 * g + 1 : ℝ) ≤ M := by linarith
          have : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
          nlinarith
    -- the independence term
    have hind : ((((t ^ 2) ^ (2 * g + 3)).choose ((t ^ 2) ^ (2 * g + 2)) : ℕ) : ℝ) *
        (1 - p) ^ (((t ^ 2) ^ (2 * g + 2)).choose 2) < 1 / 2 := by
      set n : ℕ := (t ^ 2) ^ (2 * g + 3) with hn
      set a : ℕ := (t ^ 2) ^ (2 * g + 2) with ha
      have hnR : (n : ℝ) = M ^ (2 * g + 3) := by rw [hn]; push_cast; rfl
      have haR : (a : ℝ) = A := by rw [ha]; push_cast; rfl
      have hnpos : (0 : ℝ) < n := by rw [hnR]; positivity
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hM1) (by positivity)
      have hlog : Real.log n ≤ 2 * (2 * g + 3) * T := by
        rw [hnR, Real.log_pow, hM, Real.log_pow]
        have := Real.log_le_sub_one_of_pos hT0
        push_cast
        nlinarith
      have hpa : p * A = M := by rw [hp, hA]; field_simp; ring
      have hCp : ((a.choose 2 : ℕ) : ℝ) * p = (A - 1) * T ^ 2 / 2 := by
        rw [Nat.cast_choose_two, haR]
        calc A * (A - 1) / 2 * p = (A - 1) / 2 * (p * A) := by ring
          _ = (A - 1) * T ^ 2 / 2 := by rw [hpa, hM]; ring
      have h1 : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by exact_mod_cast Nat.choose_le_pow n a
      have h2 : (1 - p) ^ (a.choose 2) ≤ Real.exp (-p) ^ (a.choose 2) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
      have h3 : (n : ℝ) ^ a = Real.exp (a * Real.log n) := by
        rw [Real.exp_natCast_mul, Real.exp_log hnpos]
      have h4 : Real.exp (-p) ^ (a.choose 2) = Real.exp ((a.choose 2 : ℕ) * (-p)) :=
        (Real.exp_natCast_mul _ _).symm
      have key : (a : ℝ) * Real.log n + (a.choose 2 : ℕ) * (-p) ≤ -1 := by
        have e1 : (a : ℝ) * Real.log n ≤ A * (2 * (2 * g + 3) * T) := by
          rw [haR]; exact mul_le_mul_of_nonneg_left hlog (by linarith)
        have e2 : ((a.choose 2 : ℕ) : ℝ) * (-p) = -((A - 1) * T ^ 2 / 2) := by
          rw [mul_neg, hCp]
        have e3 : A * T ^ 2 / 4 ≤ (A - 1) * T ^ 2 / 2 := by
          nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A - 2) (sq_nonneg T)]
        have e4 : A * (T * (4 * g + 7)) ≤ A * T ^ 2 / 4 := by
          have : T * (4 * g + 7) ≤ T ^ 2 / 4 := by nlinarith
          nlinarith
        have e5 : 1 ≤ A * T := by nlinarith
        rw [e2]
        have e6 : A * (2 * (2 * g + 3) * T) + 1 ≤ A * (T * (4 * g + 7)) := by
          linarith [show A * (T * (4 * g + 7)) = A * (2 * (2 * g + 3) * T) + A * T by ring]
        linarith
      have hexp : Real.exp (-1) < 1 / 2 := by
        have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
        rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      calc (n.choose a : ℝ) * (1 - p) ^ (a.choose 2)
          ≤ (n : ℝ) ^ a * Real.exp (-p) ^ (a.choose 2) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Real.exp ((a : ℝ) * Real.log n + (a.choose 2 : ℕ) * (-p)) := by
            rw [h3, h4, ← Real.exp_add]
        _ ≤ Real.exp (-1) := Real.exp_le_exp.2 key
        _ < 1 / 2 := hexp
    linarith

/-- **Erdős's theorem.** For all `g` and `k` there is a finite graph of girth greater than `g`
that is not `k`-colourable. -/
theorem exists_girth_chromatic (g k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), (g : ℕ∞) < G.egirth ∧ ¬ G.Colorable k := by
  obtain ⟨n, a, p, hp0, hp1, hn, hka, h⟩ := params g k
  obtain ⟨S, hI, hbad⟩ := exists_edges (n := n) g a p hp0 hp1 hn h
  obtain ⟨G, hg, hk⟩ := exists_graph_of_edges g k a S hI hbad hka
  exact ⟨_, inferInstance, G, hg, hk⟩

end ErdosGirth
