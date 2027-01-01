/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ListReorder
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.BigOperators

/-!
# Circuits of measurements that depend on earlier outcomes

A circuit is a list of events. Each event has an outcome, and its operator can depend on the
outcomes of earlier events. If every event is a complete measurement, then the probabilities of all
records sum to one.

## Main statements

* `CausalProduct.sum_trace_foldl`: the sum of the probabilities of all records.
* `CausalProduct.foldl_conj_congr`: operators that commute can act in another order.
-/

open Finset Matrix

namespace CausalProduct
section Instrument
variable {V H : Type*} [Fintype V] [DecidableEq V] {R : V → Type*} [∀ v, Fintype (R v)]
  [Fintype H]

omit [Fintype V] [DecidableEq V] in
/-- The state after a list of operators, from their product. -/
theorem foldl_conj (K : V → Matrix H H ℂ) (w : List V) (ρ : Matrix H H ℂ) [DecidableEq H] :
    w.foldl (fun ρ v => K v * ρ * (K v)ᴴ) ρ =
      (w.reverse.map K).prod * ρ * ((w.reverse.map K).prod)ᴴ := by
  induction w generalizing ρ with
  | nil => simp
  | cons v w ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_singleton, conjTranspose_mul,
      Matrix.mul_assoc]

/-- **A circuit of complete measurements has the total probability one.** The event `v` has the
outcomes `R v` and the operator `K y v`, which depends on its own outcome and on those of events of
a smaller rank `rk`. For all earlier outcomes the operators of an event are complete:
`∑ Kᴴ K = 1`. All events act once, in the order of the rank. Then the probabilities of all records
sum to the trace of the first state. -/
theorem sum_trace_foldl [∀ v, Nonempty (R v)] [DecidableEq H]
    {K : (∀ v, R v) → V → Matrix H H ℂ} {rk : V → ℕ}
    (hK : ∀ v y y', (∀ u, rk u < rk v → y u = y' u) → y v = y' v → K y v = K y' v)
    (h1 : ∀ v y, ∑ r, (K (Function.update y v r) v)ᴴ * K (Function.update y v r) v = 1)
    {w : List V} (hn : w.Nodup) (hc : ∀ v, v ∈ w) (hw : w.Pairwise fun u v => rk u ≤ rk v)
    (ρ : Matrix H H ℂ) :
    ∑ y, trace (w.foldl (fun ρ v => K y v * ρ * (K y v)ᴴ) ρ) = trace ρ := by
  classical
  have key : ∀ (w : List V), w.Nodup → w.Pairwise (fun u v => rk u ≤ rk v) → ∀ y₀ : ∀ v, R v,
      ∑ y with ∀ v, v ∉ w → y v = y₀ v,
        trace (w.foldl (fun ρ v => K y v * ρ * (K y v)ᴴ) ρ) = trace ρ := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro _ _ y₀
      have : (univ.filter fun y : ∀ v, R v => ∀ v, v ∉ ([] : List V) → y v = y₀ v) = {y₀} := by
        ext y
        simp [funext_iff]
      rw [this, sum_singleton]
      rfl
    | append_singleton w v ih =>
      intro hn hw y₀
      obtain ⟨hn1, -, hd⟩ := List.nodup_append.1 hn
      obtain ⟨hw1, -, hw2⟩ := List.pairwise_append.1 hw
      have hv : v ∉ w := fun h => hd v h v (List.mem_singleton_self v) rfl
      have h2 : ∀ (y : ∀ v, R v) r, w.foldl (fun ρ u => K (Function.update y v r) u * ρ *
          (K (Function.update y v r) u)ᴴ) ρ = w.foldl (fun ρ u => K y u * ρ * (K y u)ᴴ) ρ := by
        intro y r
        refine List.foldl_ext _ _ _ fun ρ u hu => ?_
        rw [hK u (Function.update y v r) y (fun u' hu' => Function.update_of_ne ?_ _ _)
          (Function.update_of_ne (by rintro rfl; exact hv hu) _ _)]
        rintro rfl
        exact absurd (hw2 u hu u' (List.mem_singleton_self _)) (not_le.2 hu')
      rw [← ih hn1 hw1 y₀]
      have h3 : ∀ y : ∀ v, R v, trace (w.foldl (fun ρ u => K y u * ρ * (K y u)ᴴ) ρ) =
          ∑ r, trace ((w ++ [v]).foldl (fun ρ u => K (Function.update y v r) u * ρ *
            (K (Function.update y v r) u)ᴴ) ρ) := by
        intro y
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, h2]
        simp only [trace_mul_cycle _ _ (_)ᴴ]
        rw [← trace_sum, ← Finset.sum_mul, h1, Matrix.one_mul]
      simp only [h3]
      rw [← sum_product']
      symm
      refine sum_nbij' (fun p : (∀ v, R v) × R v => Function.update p.1 v p.2)
        (fun y => (Function.update y v (y₀ v), y v)) ?_ ?_ ?_ ?_ fun _ _ => rfl
      · rintro ⟨y, r⟩ hy
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true, List.mem_append,
          List.mem_singleton, not_or] at hy ⊢
        exact fun u hu => (Function.update_of_ne hu.2 _ _).trans (hy u hu.1)
      · intro y hy
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true, List.mem_append,
          List.mem_singleton, not_or] at hy ⊢
        intro u hu
        by_cases h : u = v
        · subst h
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne h _ _).trans (hy u ⟨hu, h⟩)
      · rintro ⟨y, r⟩ hy
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hy
        simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, and_true]
        rw [← hy v hv, Function.update_eq_self]
      · intro y _
        simp only [Function.update_idem, Function.update_eq_self]
  have h2 := key w hn hw fun v => Classical.arbitrary _
  simpa [hc] using h2
/-- **Operators that commute can act in another order.** Let `w'` have the events of `w` in another
order. If `K a` and `K b` do not commute and `a` comes before `b` in `w`, let `a` come before `b` in
`w'`. -/
theorem foldl_conj_congr {V H : Type*} [Fintype H] (K : V → Matrix H H ℂ)
    {w w' : List V} (hn : w.Nodup) (hp : w.Perm w')
    (h : w.Pairwise fun a b => Commute (K a) (K b) ∨ [a, b].Sublist w') (ρ : Matrix H H ℂ) :
    w.foldl (fun ρ v => K v * ρ * (K v)ᴴ) ρ = w'.foldl (fun ρ v => K v * ρ * (K v)ᴴ) ρ := by
  classical
  rw [foldl_conj, foldl_conj]
  have h2 : (w.reverse.map K).prod = (w'.reverse.map K).prod := by
    refine List.prod_map_eq_of_perm_of_commute K (List.nodup_reverse.2 hn)
      ((List.reverse_perm w).trans (hp.trans (List.reverse_perm w').symm))
      (List.pairwise_reverse.2 (h.imp fun h => ?_))
    exact h.imp (fun h => h.symm) fun h => by simpa using List.reverse_sublist.2 h
  rw [h2]

end Instrument
end CausalProduct
