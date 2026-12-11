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

/-!
# Graphs of large girth and large chromatic number

**Theorem** (`ErdosGirth.exists_girth_chromatic`, Erdős 1959). For all `g` and `k` there is a
finite graph with no cycle of length at most `g` that is not `k`-colourable. Locally the graph
looks like a forest, yet globally it needs many colours.

**Proof** (the deletion method). Take the random graph `G(n, p)` on `n = m^{4g}` vertices with
`p = m² / n`, and `a = m^{4g-1}`.

* The expected number of cycles of length `ℓ ≤ g` (as injective cyclic sequences) is at most
  `(n p)^ℓ = m^{2ℓ}`, so by Markov the probability that more than `n / (2g)` of them occur is
  small (`ErdosGirth.expect_cycles_le`).
* The probability of an independent set of size `a` is at most
  `C(n, a) (1 - p)^{C(a, 2)} ≤ exp(a (log n - p (a - 1) / 2))`, which is small since
  `p (a - 1) ≥ m - 1 ≫ 4g log m` (`ErdosGirth.prob_indep_le`).
* So some graph has fewer than `n / (2g)` short cycles and no independent `a`-set. Deleting all
  vertices of short cycles leaves more than `n / 2` vertices, no short cycles, and still no
  independent `a`-set, so at least `(n / 2) / a = m / 2 > k` colours are needed.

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
def nxt {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ := ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by have := i.2; omega)⟩

theorem nxt_ne {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (i : Fin ℓ) : nxt i ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nxt] at this
  rcases Nat.lt_or_ge (i.val + 1) ℓ with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at this; omega
  · have h2 : (i.val + 1) % ℓ = 0 := by
      rw [show i.val + 1 = ℓ by have := i.2; omega, Nat.mod_self]
    omega

theorem nxt_nxt_ne {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (i : Fin ℓ) : nxt (nxt i) ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [nxt] at this
  have hi := i.2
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
def inside (A : Finset (Fin n)) : Finset (Pair n) := {e | e.1.1 ∈ A ∧ e.1.2 ∈ A}

theorem choose_two_le_card_inside (A : Finset (Fin n)) : (#A).choose 2 ≤ #(inside A) := by
  rw [← card_powersetCard]
  refine card_le_card_of_surjOn (fun e : Pair n => ({e.1.1, e.1.2} : Finset (Fin n))) ?_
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
    exact Fin.ext (hw.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hij)
  · intro i
    have hi := i.2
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
    have : (c ⟨0, by omega⟩).1 ∈ bad g S := by
      simp only [bad, mem_biUnion, mem_Icc, mem_image, mem_univ, true_and]
      exact ⟨ℓ, ⟨h3, hg⟩, _, hmem, ⟨0, by omega⟩, rfl⟩
    exact (c ⟨0, by omega⟩).2 this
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
      change Adj S u.1 v.1
      rw [hu', hv']
      exact ⟨e.2.ne, by rw [pair_of_lt e.2]; exact heS⟩
    exact C.valid hadj (hu.trans hv.symm)

end ErdosGirth
