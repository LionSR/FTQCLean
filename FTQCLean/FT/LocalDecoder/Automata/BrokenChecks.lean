/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.Geometry
import FTQCLean.FT.LocalDecoder.Latency.PackingBound

/-!
# Broken checks destroy a memory

Some checks of a code are broken for all time: their outcomes are uniform random bits. All other
checks are read without error after every round, and all checks are read without error at the end.
The errors on the edges are independent, with rate `p`.

* `successProb_le`: if there are `n` sets of at most `K` edges with boundaries in the broken checks,
  and their sum is closed and not trivial, **every decoder succeeds with probability at most
  `1/2 + n/2 (1 - (p/(1-p))^K)^T` after `T` rounds.** The decoder may know `p` and the broken
  checks.
* `toric_successProb_le`: this for the toric code, if every piece of `K` sites of one row has a
  broken vertex.
* `toric_memory_time`: **so the memory time is at most of order `log L`**, for fixed `p` and `K`.

## Proof

Errors on a path between two broken checks in one round do not change the outcomes. If this path is
added in any round, the sum of all errors changes in the same way. So for the joint law of the
outcomes and the sum of the errors, the change of one round by this path can be cancelled against
the same change in another round. What remains after `T` rounds is `(1 - (p/(1-p))^K)^T`
(`abs_sum_anti_le`). All `n` paths together are a logical operator, and one correction cannot be
right with and without it.

## Comparison

A. Strikis, S. Benjamin and B. Brown, arXiv:2111.06432, Theorem 1, prove a threshold for defects at
known places. They change the measured checks around the defects. Here the checks stay the same, so
the theorem shows that such a change is necessary. This is the expected behaviour. We found no
earlier proof of the bound for all decoders; our search was short.

## Limits

* The broken checks are given. For checks that are broken at random with a small density, one row
  does not have such a chain with fixed `K` for large `L`. One needs a chain of boxes in the plane;
  `successProb_le` applies to it, but the existence of the chain is not proved here.
* The outcomes of the broken checks are uniform bits. For an error rate below `1/2` the outcomes
  have information, and the theorem does not apply.
* Only one type of errors is considered. The circuit does not adapt to the broken checks.
-/

open Finset LocalDecoder

namespace BrokenChecks

/-! ### Independent rounds -/

section Rounds

variable {X : Type*} [Fintype X] {T : ℕ} {μ : X → ℝ} {σ : X → X}

/-- A function that changes its sign if one round is changed by `σ` has mean zero for weights where
one factor is invariant under `σ`. -/
theorem sum_eq_zero_of_anti (hσ : Function.Involutive σ) {G : (Fin T → X) → ℝ}
    (hG : ∀ Φ t, G (Function.update Φ t (σ (Φ t))) = -G Φ) (t : Fin T) (c : Fin T → X → ℝ)
    (hc : ∀ x, c t (σ x) = c t x) : ∑ Φ : Fin T → X, (∏ s, c s (Φ s)) * G Φ = 0 := by
  classical
  let e : (Fin T → X) → (Fin T → X) := fun Φ => Function.update Φ t (σ (Φ t))
  have he : Function.Involutive e := fun Φ => by
    simp only [e, Function.update_self, Function.update_idem, hσ (Φ t), Function.update_eq_self]
  have h1 := Equiv.sum_comp (Function.Involutive.toPerm e he)
    fun Φ : Fin T → X => (∏ s, c s (Φ s)) * G Φ
  have h2 : ∀ Φ : Fin T → X, (∏ s, c s (Function.Involutive.toPerm e he Φ s)) *
      G (Function.Involutive.toPerm e he Φ) = -((∏ s, c s (Φ s)) * G Φ) := by
    intro Φ
    have h3 : ∏ s, c s (e Φ s) = ∏ s, c s (Φ s) := prod_congr rfl fun s _ => by
      by_cases hs : s = t
      · subst hs; simp only [e, Function.update_self, hc]
      · simp only [e, Function.update_of_ne hs]
    change (∏ s, c s (e Φ s)) * G (e Φ) = _
    rw [h3, hG]; ring
  rw [sum_congr rfl fun Φ _ => h2 Φ, sum_neg_distrib] at h1
  linarith

/-- **Independent rounds forget.** If the change `σ` of one round changes the weight only by a
bounded factor, the mean of a function that changes its sign under `σ` in any round decays
exponentially with the number of rounds. -/
theorem abs_sum_anti_le (hσ : Function.Involutive σ) {κ : ℝ} (hμ1 : ∑ x, μ x = 1)
    (hμ : ∀ x, 0 ≤ μ x) (hκ1 : κ ≤ 1) (hκ : ∀ x, κ * μ x ≤ μ (σ x))
    {G : (Fin T → X) → ℝ} (hG1 : ∀ Φ, |G Φ| ≤ 1)
    (hG : ∀ Φ t, G (Function.update Φ t (σ (Φ t))) = -G Φ) :
    |∑ Φ : Fin T → X, (∏ t, μ (Φ t)) * G Φ| ≤ (1 - κ) ^ T := by
  classical
  set ρ : X → ℝ := fun x => μ x - min (μ x) (μ (σ x))
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => sub_nonneg.2 (min_le_left _ _)
  have key : ∀ A : Finset (Fin T), ∑ Φ : Fin T → X, (∏ t, μ (Φ t)) * G Φ =
      ∑ Φ : Fin T → X, (∏ t, (if t ∈ A then ρ else μ) (Φ t)) * G Φ := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert t A ht ih =>
      rw [ih, ← sub_eq_zero, ← sum_sub_distrib]
      let c : Fin T → X → ℝ := fun s =>
        if s = t then fun x => min (μ x) (μ (σ x)) else if s ∈ A then ρ else μ
      rw [← sum_eq_zero_of_anti hσ hG t c fun x => by
        simp only [c, ite_true, hσ x, min_comm]]
      refine sum_congr rfl fun Φ _ => ?_
      rw [← sub_mul]
      congr 1
      rw [← mul_prod_erase univ _ (mem_univ t), ← mul_prod_erase univ _ (mem_univ t),
        ← mul_prod_erase univ (fun s => c s (Φ s)) (mem_univ t)]
      have h1 : ∀ s ∈ univ.erase t, (if s ∈ insert t A then ρ else μ) (Φ s) =
          (if s ∈ A then ρ else μ) (Φ s) := fun s hs => by
        simp only [mem_insert, ne_of_mem_erase hs, false_or]
      have h2 : ∀ s ∈ univ.erase t, c s (Φ s) = (if s ∈ A then ρ else μ) (Φ s) := fun s hs => by
        simp only [c, ne_of_mem_erase hs, ite_false]
      rw [prod_congr rfl h1, prod_congr rfl h2, ← sub_mul]
      congr 1
      simp only [ht, ite_false, mem_insert_self, ite_true, c, ρ]
      ring
  rw [key univ]
  have hsum : ∑ x, ρ x ≤ 1 - κ := by
    calc _ ≤ ∑ x, (μ x - κ * μ x) := sum_le_sum fun x _ => sub_le_sub_left
          (le_min (mul_le_of_le_one_left (hμ x) hκ1) (hκ x)) _
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, hμ1, mul_one]
  calc _ ≤ ∑ Φ : Fin T → X, |(∏ t, (if t ∈ univ then ρ else μ) (Φ t)) * G Φ| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ Φ : Fin T → X, ∏ t, ρ (Φ t) := sum_le_sum fun Φ _ => by
        simp only [mem_univ, ite_true]
        rw [abs_mul, abs_of_nonneg (prod_nonneg fun t _ => hρ0 _)]
        exact mul_le_of_le_one_right (prod_nonneg fun t _ => hρ0 _) (hG1 Φ)
    _ = (∑ x, ρ x) ^ T := (Fintype.sum_pow _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun x _ => hρ0 x) hsum T

end Rounds

/-! ### The memory -/

variable {V E : Type*} [Fintype E] [DecidableEq E] {T : ℕ}

/-- The sum of the errors of all rounds. -/
def total (Φ : Fin T → Finset E) : E → F2 := ∑ t, F2.indicator (Φ t)

open Classical in
/-- **The outcomes of the checks** after every round. A broken check `v ∈ B` gives the bit `b t v`.
Every other check gives the value for the errors so far. -/
noncomputable def outcomes (bd : (E → F2) →ₗ[F2] V → F2) (B : Set V) (b : Fin T → V → F2)
    (Φ : Fin T → Finset E) : Fin T → V → F2 := fun t v =>
  if v ∈ B then b t v else bd (∑ s with s ≤ t, F2.indicator (Φ s)) v

open Classical in
/-- **The success probability of a decoder** `D`, which gets the outcomes of all rounds and an ideal
measurement of all checks at the end. In every round every edge has an error with probability `p`,
the bits of the broken checks are uniform, and all are independent. The correction is right if
its sum with all errors is in `S`, the errors that act trivially. -/
noncomputable def successProb [Fintype V] (bd : (E → F2) →ₗ[F2] V → F2) (B : Set V)
    (S : Submodule F2 (E → F2)) (p : ℝ) (D : (Fin T → V → F2) → (V → F2) → E → F2) : ℝ :=
  (Fintype.card (Fin T → V → F2) : ℝ)⁻¹ * ∑ b : Fin T → V → F2, ∑ Φ : Fin T → Finset E,
    (∏ t, faultWeight (fun _ => p) (Φ t)) *
      if total Φ + D (outcomes bd B b Φ) (bd (total Φ)) ∈ S then 1 else 0

omit [Fintype E] in
theorem chi_update (Φ : Fin T → Finset E) (t : Fin T) (H : Finset E) (A : Finset (Fin T)) :
    ∑ s ∈ A, F2.indicator (Function.update Φ t (symmDiff (Φ t) H) s) =
      ∑ s ∈ A, F2.indicator (Φ s) + if t ∈ A then F2.indicator H else 0 := by
  classical
  rw [← sum_ite_eq' A t fun _ => F2.indicator H, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s = t
  · subst hs; rw [Function.update_self, F2.indicator_symmDiff]; simp
  · rw [Function.update_of_ne hs]; simp [hs]

omit [Fintype E] in
/-- Errors on a set whose boundary has only broken checks are not seen. -/
theorem outcomes_update {bd : (E → F2) →ₗ[F2] V → F2} {B : Set V} {H : Finset E}
    (hH : ∀ v ∉ B, bd (F2.indicator H) v = 0) (b : Fin T → V → F2) (Φ : Fin T → Finset E) (t
        : Fin T) :
    outcomes bd B b (Function.update Φ t (symmDiff (Φ t) H)) = outcomes bd B b Φ := by
  classical
  funext s v
  unfold outcomes
  by_cases hv : v ∈ B
  · simp only [hv, ite_true]
  · simp only [hv, ite_false]
    rw [chi_update, map_add, Pi.add_apply]
    split_ifs
    · rw [hH v hv, add_zero]
    · simp

/-- **Broken checks destroy a memory.** Let `H 1, …, H n` be sets of at most `K` edges, whose
boundaries have only broken checks. If their sum has no boundary and is not trivial, every
decoder succeeds with probability at most `1/2 + n/2 (1 - (p/(1-p))^K)^T` after `T` rounds. The
decoder may use `p`, the broken checks and all outcomes. -/
theorem successProb_le [Fintype V] {bd : (E → F2) →ₗ[F2] V → F2} {B : Set V}
    {S : Submodule F2 (E → F2)} {n K : ℕ} (H : Fin n → Finset E) (hK : ∀ i, #(H i) ≤ K)
    (hH : ∀ i, ∀ v ∉ B, bd (F2.indicator (H i)) v = 0) (hbd : bd (∑ i, F2.indicator (H i)) = 0)
    (hS : ∑ i, F2.indicator (H i) ∉ S) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (D : (Fin T → V → F2) → (V → F2) → E → F2) :
    successProb bd B S p D ≤ 1 / 2 + n / 2 * (1 - (p / (1 - p)) ^ K) ^ T := by
  classical
  have hq : 0 < 1 - p := by linarith
  have hl0 : 0 ≤ p / (1 - p) := by positivity
  have hl1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  set lam := p / (1 - p)
  set μ : Finset E → ℝ := faultWeight fun _ => p
  have hμ0 : ∀ Φ, 0 ≤ μ Φ := faultWeight_nonneg (fun _ => hp0.le) fun _ => by linarith
  have hμ1 : ∑ Φ, μ Φ = 1 := sum_faultWeight _
  have hw1 : ∑ Φ : Fin T → Finset E, ∏ t, μ (Φ t) = 1 := by
    rw [← Fintype.sum_pow, hμ1, one_pow]
  set ε := (1 - lam ^ K) ^ T
  -- one string of the outcomes of the broken checks
  have key : ∀ b : Fin T → V → F2, ∑ Φ : Fin T → Finset E, (∏ t, μ (Φ t)) *
      (if total Φ + D (outcomes bd B b Φ) (bd (total Φ)) ∈ S then (1 : ℝ) else 0) ≤
        1 / 2 + n / 2 * ε := by
    intro b
    let f : (E → F2) → (Fin T → Finset E) → ℝ := fun z Φ =>
      if total Φ + z + D (outcomes bd B b Φ) (bd (total Φ + z)) ∈ S then 1 else 0
    have hf0 : ∀ z Φ, 0 ≤ f z Φ := fun z Φ => by simp only [f]; split_ifs <;> norm_num
    have hf1 : ∀ z Φ, f z Φ ≤ 1 := fun z Φ => by simp only [f]; split_ifs <;> norm_num
    let P : (E → F2) → ℝ := fun z => ∑ Φ : Fin T → Finset E, (∏ t, μ (Φ t)) * f z Φ
    -- one hop
    have hstep : ∀ i z, P z - P (z + F2.indicator (H i)) ≤ ε := by
      intro i z
      have h1 := abs_sum_anti_le (T := T) (μ := μ) (σ := fun Φ => symmDiff Φ (H i))
        (κ := lam ^ K) (fun Φ => by simp only [symmDiff_symmDiff_cancel_right]) hμ1 hμ0
        (pow_le_one₀ hl0 hl1) (fun Φ => le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hl0 hl1 (hK i)) (hμ0 Φ)) (pow_mul_faultWeight_le hp0 hp Φ (H i)))
        (G := fun Φ => f z Φ - f (z + F2.indicator (H i)) Φ)
        (fun Φ => abs_le.2 ⟨by linarith [hf0 z Φ, hf1 (z + F2.indicator (H i)) Φ],
          by linarith [hf1 z Φ, hf0 (z + F2.indicator (H i)) Φ]⟩) fun Φ t => by
        have h2 : total (Function.update Φ t (symmDiff (Φ t) (H i))) = total Φ + F2.indicator (H i)
            := by
          unfold total; rw [chi_update]; simp
        have h3 : F2.indicator (H i) + F2.indicator (H i) = 0 := funext fun e => F2.add_self _
        have h4 : total Φ + F2.indicator (H i) + (z + F2.indicator (H i)) = total Φ + z := by
          rw [add_add_add_comm, add_right_comm, add_assoc, h3, zero_add]
        have h5 : total Φ + F2.indicator (H i) + z = total Φ + (z + F2.indicator (H i)) := by abel
        simp only [f, outcomes_update (hH i), h2, h4, h5]
        ring
      refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h1)
      simp only [P, mul_sub, sum_sub_distrib]
    -- all hops
    have hall : ∀ A : Finset (Fin n), P 0 - P (∑ i ∈ A, F2.indicator (H i)) ≤ #A * ε := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert i A hi ih =>
        have h1 := hstep i (∑ i ∈ A, F2.indicator (H i))
        rw [sum_insert hi, add_comm (F2.indicator (H i)), card_insert_of_notMem hi]
        push_cast
        linarith
    have h1 := hall univ
    rw [card_univ, Fintype.card_fin] at h1
    -- one correction does not fit to both classes
    have h2 : P 0 + P (∑ i, F2.indicator (H i)) ≤ 1 := by
      rw [← hw1, ← sum_add_distrib]
      refine sum_le_sum fun Φ _ => ?_
      rw [← mul_add]
      refine mul_le_of_le_one_right (prod_nonneg fun t _ => hμ0 _) ?_
      simp only [f, map_add, map_zero, hbd, add_zero]
      split_ifs with h3 h4 <;> norm_num
      refine hS ?_
      have h5 := S.sub_mem h4 h3
      rwa [add_right_comm, add_sub_cancel_left] at h5
    have h3 : P 0 = ∑ Φ : Fin T → Finset E, (∏ t, μ (Φ t)) *
        (if total Φ + D (outcomes bd B b Φ) (bd (total Φ)) ∈ S then (1 : ℝ) else 0) := by
      simp only [P, f, add_zero]
    rw [← h3]
    linarith
  unfold successProb
  have hc : (0 : ℝ) < Fintype.card (Fin T → V → F2) := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ hc]
  refine (sum_le_sum fun b _ => key b).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### The toric code -/

section Torus

open Toric

variable {L n K : ℕ}

/-- The errors on the horizontal edges of the row `j₀`, with the values `u`. -/
def rowErrors (j₀ : Fin L) (u : Fin L → F2) : Edge L → F2
  | .inl (i, j) => if j = j₀ then u i else 0
  | .inr _ => 0

/-- The sites up to `a`. -/
def upTo (a i : Fin L) : F2 := if i ≤ a then 1 else 0

theorem upTo_add_rotate (a i : Fin L) :
    upTo a i + upTo a (finRotate L i) =
      (if i = a then 1 else 0) + if i.val + 1 = L then 1 else 0 := by
  have := i.neZero
  have hr : (finRotate L i).val = (i.val + 1) % L := by
    rw [finRotate_apply]; simp [Fin.val_add, Nat.add_mod_mod]
  have hi := i.isLt
  have ha := a.isLt
  simp only [upTo, Fin.le_def, Fin.ext_iff, hr]
  rcases Nat.lt_or_ge (i.val + 1) L with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> first | omega | decide
  · have h1 : i.val + 1 = L := by omega
    rw [h1, Nat.mod_self]
    split_ifs <;> first | omega | decide

/-- The hop from the broken vertex `a k` to the next one, `a (k+1)`, in a row. -/
def hop (a : Fin n → Fin L) (k : Fin n) (i : Fin L) : F2 :=
  upTo (a (finRotate n k)) i + upTo (a k) i + if k.val + 1 = n then 1 else 0

theorem hop_add_rotate (a : Fin n → Fin L) (k : Fin n) (i : Fin L) (h1 : i ≠ a k)
    (h2 : i ≠ a (finRotate n k)) : hop a k i + hop a k (finRotate L i) = 0 := by
  have h3 := upTo_add_rotate (a k) i
  have h4 := upTo_add_rotate (a (finRotate n k)) i
  rw [ite_eq_right h1, zero_add] at h3
  rw [ite_eq_right h2, zero_add] at h4
  calc _ = (upTo (a (finRotate n k)) i + upTo (a (finRotate n k)) (finRotate L i)) +
        (upTo (a k) i + upTo (a k) (finRotate L i)) +
          ((if k.val + 1 = n then 1 else 0) + if k.val + 1 = n then 1 else 0) := by
        unfold hop; ring
    _ = 0 := by rw [h3, h4, F2.add_self, F2.add_self, add_zero]

theorem sum_hop [NeZero n] (a : Fin n → Fin L) (i : Fin L) : ∑ k, hop a k i = 1 := by
  unfold hop
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp (finRotate n) fun k => upTo (a k) i,
    F2.add_self, zero_add]
  have hn := NeZero.pos n
  rw [sum_eq_single_of_mem ⟨n - 1, by omega⟩ (mem_univ _) fun k _ hk => ite_eq_right fun h =>
    hk (Fin.ext (by simp only; omega))]
  exact ite_eq_left (by simp only; omega)

/-- The set of the edges of a hop. -/
def hopEdges (j₀ : Fin L) (a : Fin n → Fin L) (k : Fin n) : Finset (Edge L) :=
  univ.filter fun e => rowErrors j₀ (hop a k) e = 1

theorem chi_hopEdges (j₀ : Fin L) (a : Fin n → Fin L) (k : Fin n) :
    F2.indicator (hopEdges j₀ a k) = rowErrors j₀ (hop a k) := by
  funext e
  have h : ∀ x : F2, (if x = 1 then (1 : F2) else 0) = x := by decide
  simp only [F2.indicator, hopEdges, mem_filter, mem_univ, true_and, h]

/-- With one broken vertex in each piece of `K` sites, a hop has at most `2 K` edges. -/
theorem card_hopEdges_le (hL : L = n * K) (j₀ : Fin L) (a : Fin n → Fin L)
    (ha : ∀ k, k.val * K ≤ (a k).val ∧ (a k).val < (k.val + 1) * K) (k : Fin n) :
    #(hopEdges j₀ a k) ≤ 2 * K := by
  have := k.neZero
  have hr : (finRotate n k).val = (k.val + 1) % n := by
    rw [finRotate_apply]; simp [Fin.val_add, Nat.add_mod_mod]
  -- the edges are determined by the distance from the start of the piece, modulo `L`
  have hsub : hopEdges j₀ a k ⊆ (range (2 * K)).image fun d =>
      if h : (k.val * K + d) % L < L then Sum.inl (⟨(k.val * K + d) % L, h⟩, j₀)
      else Sum.inl (j₀, j₀) := by
    intro e he
    rw [hopEdges, mem_filter] at he
    rcases e with ⟨i, j⟩ | e
    · have hj : j = j₀ := by
        by_contra h; simp [rowErrors, h] at he
      subst hj
      have hi := i.isLt
      have h1 : hop a k i = 1 := by simpa [rowErrors] using he.2
      have hak := ha k
      have har := ha (finRotate n k)
      rw [hr] at har
      have hmul : (k.val + 1) * K = k.val * K + K := by ring
      have hnon : ∀ x y : F2, x + y + 0 = 1 → x ≠ y := by decide
      have hone : ∀ x y : F2, x + y + 1 = 1 → x = y := by decide
      rcases Nat.lt_or_ge (k.val + 1) n with hk | hk
      · rw [Nat.mod_eq_of_lt hk] at har
        have hmul2 : (k.val + 1 + 1) * K = k.val * K + 2 * K := by ring
        have h2 : hop a k i = upTo (a (finRotate n k)) i + upTo (a k) i + 0 := by
          rw [hop, ite_eq_right (by omega)]
        have h3 := hnon _ _ (h2.symm.trans h1)
        have h4 : k.val * K ≤ i.val ∧ i.val < k.val * K + 2 * K := by
          simp only [upTo, Fin.le_def] at h3
          split_ifs at h3 <;> first | omega | exact absurd rfl h3
        refine mem_image.2 ⟨i.val - k.val * K, mem_range.2 (by omega), ?_⟩
        have h5 : (k.val * K + (i.val - k.val * K)) % L = i.val := by
          rw [Nat.add_sub_cancel' h4.1, Nat.mod_eq_of_lt hi]
        simp only [h5, hi, dite_true]
      · have hkn : k.val + 1 = n := by have := k.isLt; omega
        rw [hkn, Nat.mod_self] at har
        have hLk : L = k.val * K + K :=
          hL.trans ((congrArg (· * K) hkn).symm.trans hmul)
        have h2 : hop a k i = upTo (a (finRotate n k)) i + upTo (a k) i + 1 := by
          rw [hop, ite_eq_left hkn]
        have h3 := hone _ _ (h2.symm.trans h1)
        have h4 : i.val < K ∨ k.val * K ≤ i.val := by
          simp only [upTo, Fin.le_def] at h3
          split_ifs at h3 <;> first | omega | exact absurd h3 (by decide)
        rcases Nat.lt_or_ge i.val (k.val * K) with h6 | h6
        · refine mem_image.2 ⟨K + i.val, mem_range.2 (by omega), ?_⟩
          have h5 : (k.val * K + (K + i.val)) % L = i.val := by
            rw [← add_assoc, ← hLk, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
          simp only [h5, hi, dite_true]
        · refine mem_image.2 ⟨i.val - k.val * K, mem_range.2 (by omega), ?_⟩
          have h5 : (k.val * K + (i.val - k.val * K)) % L = i.val := by
            rw [Nat.add_sub_cancel' h6, Nat.mod_eq_of_lt hi]
          simp only [h5, hi, dite_true]
    · simp [rowErrors] at he
  exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)

/-- **Broken checks destroy the memory of the toric code.** Let every piece of `K` sites of one row
of the `L × L` torus have a broken vertex, `L = n K`. All other vertices are read without error in
every round, and all vertices at the end. For every decoder the probability that the correction is
right up to a stabilizer is at most `1/2 + n/2 (1 - (p/(1-p))^(2K))^T` after `T` rounds with errors
of rate `0 < p ≤ 1/2` on the edges. -/
theorem toric_successProb_le (hL2 : 2 ≤ L) (hL : L = n * K) {B : Set (Site L)} (j₀ : Fin L)
    (a : Fin n → Fin L) (haB : ∀ k, (a k, j₀) ∈ B)
    (ha : ∀ k, k.val * K ≤ (a k).val ∧ (a k).val < (k.val + 1) * K) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) {T : ℕ} (D : (Fin T → Site L → F2) → (Site L → F2) → Edge L → F2) :
    successProb boundary B (toricCode L hL2).C_Z p D ≤
      1 / 2 + n / 2 * (1 - (p / (1 - p)) ^ (2 * K)) ^ T := by
  have hn : NeZero n := ⟨fun h => by subst h; omega⟩
  have hsum : ∑ k, F2.indicator (hopEdges j₀ a k) = loops (j₀, j₀) (1, 0) := by
    funext e
    rw [Finset.sum_apply, sum_congr rfl fun k _ => congrFun (chi_hopEdges j₀ a k) e]
    rcases e with ⟨i, j⟩ | ⟨i, j⟩
    · by_cases hj : j = j₀
      · simp only [rowErrors, loops, hj, ite_true, sum_hop]
      · simp only [rowErrors, loops, hj, ite_false, sum_const_zero]
    · simp [rowErrors, loops]
  refine successProb_le (hopEdges j₀ a) (card_hopEdges_le hL j₀ a ha) (fun k v hv => ?_)
    (by rw [hsum, boundary_loops]) (fun h => ?_) hp0 hp D
  · obtain ⟨i, j⟩ := v
    rw [chi_hopEdges]
    change rowErrors j₀ (hop a k) (.inl (i, j)) +
      rowErrors j₀ (hop a k) (.inl (finRotate L i, j)) + (0 + 0) = 0
    rw [add_zero, add_zero]
    by_cases hj : j = j₀
    · subst hj
      simp only [rowErrors, ite_true]
      exact hop_add_rotate a k i (fun h => hv (h ▸ haB k)) fun h => hv (h ▸ haB _)
    · simp only [rowErrors, hj, ite_false, add_zero]
  · rw [hsum, mem_zStabilizers_iff hL2] at h
    obtain ⟨x, hx⟩ := h
    have h1 := winding_faceBoundary (j₀, j₀) x
    rw [hx, winding_loops] at h1
    exact absurd (congrArg Prod.fst h1) (by decide)

/-- **The memory time is at most of order `log L`.** If every piece of `K` sites of one row has a
broken vertex, every decoder succeeds with probability at most `(1 + ε) / 2` after `T` rounds,
for all `T ≥ ((1-p)/p)^(2K) log(L/ε)`. -/
theorem toric_memory_time (hL2 : 2 ≤ L) (hL : L = n * K) {B : Set (Site L)} (j₀ : Fin L)
    (a : Fin n → Fin L) (haB : ∀ k, (a k, j₀) ∈ B)
    (ha : ∀ k, k.val * K ≤ (a k).val ∧ (a k).val < (k.val + 1) * K) {p ε : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) (hε : 0 < ε) {T : ℕ}
    (hT : ((1 - p) / p) ^ (2 * K) * Real.log (L / ε) ≤ T)
    (D : (Fin T → Site L → F2) → (Site L → F2) → Edge L → F2) :
    successProb boundary B (toricCode L hL2).C_Z p D ≤ (1 + ε) / 2 := by
  have hq : 0 < 1 - p := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hK : 0 < K := Nat.pos_of_ne_zero fun h => by subst h; omega
  have hnL : (n : ℝ) ≤ L := by exact_mod_cast hL ▸ Nat.le_mul_of_pos_right n hK
  have hl0 : 0 < p / (1 - p) := by positivity
  have hl1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  refine (toric_successProb_le hL2 hL j₀ a haB ha hp0 hp D).trans ?_
  set x := (p / (1 - p)) ^ (2 * K) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ hl0.le hl1
  have h1 : Real.log (L / ε) ≤ x * T := by
    have h2 : x * ((1 - p) / p) ^ (2 * K) = 1 := by
      rw [hx, ← mul_pow, div_mul_div_cancel₀ hq.ne', div_self hp0.ne', one_pow]
    calc _ = x * (((1 - p) / p) ^ (2 * K) * Real.log (L / ε)) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ _ := by gcongr
  have h2 : (1 - x) ^ T ≤ ε / L := by
    calc _ ≤ Real.exp (-x) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) T
      _ = Real.exp (-(x * T)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (L / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h3 : (n : ℝ) * (1 - x) ^ T ≤ ε := by
    calc _ ≤ (L : ℝ) * (ε / L) := by
          gcongr
      _ = ε := by field_simp
  linarith

end Torus

end BrokenChecks
