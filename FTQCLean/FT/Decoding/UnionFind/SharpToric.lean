/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.SpacetimeDEM
import FTQCLean.FT.Decoding.UnionFind.SharpTail
import FTQCLean.FT.Decoding.UnionFind.ToricCode

/-!
# Usable thresholds for union-find decoding of the toric code

* `Toric.toric_unionFind_sharp_le`: perfect syndrome measurement. For local stochastic Pauli errors
  and erasures of rate `p ≤ 1/2100 ≈ 4.8 · 10⁻⁴` the residual error is not a stabilizer with
  probability at most `70 L² √(2100 p) ^ (L - 1)`.
* `Toric.Spacetime.noisy_unionFind_sharp_le`: `T` rounds of noisy syndrome measurement. For local
  stochastic data errors and readout errors of rate `p ≤ 1/12500 = 8 · 10⁻⁵` in every round,
  union-find on the spacetime graph leaves a `Z` error that is not a stabilizer with probability at
  most `42 T L² √(12500 p) ^ (L - 1)`.

The second statement is about the phenomenological model of
`FTQCLean/Codes/Quantum/Toric/Spacetime.lean`: `T` noisy rounds between a perfect preparation and a
perfect final readout. The edges of the graph are the locations of the detector error model of the
repeated measurement circuit, and the relative boundary is its syndrome (`relBd_locEnds`). It is
stated for the `Z` errors and the star checks.
-/

open Finset Matrix Peeling UnionFind

namespace Toric

variable {L : ℕ}

/-- **A usable threshold for union-find on the toric code**: for local stochastic Pauli errors and
erasures of rate `p ≤ 1/2100` the residual error is not a stabilizer with probability at most
`70 L² √(2100 p) ^ (L - 1)`. -/
theorem toric_unionFind_sharp_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2100) :
    eventProb w (PauliFails hL) ≤ 70 * (L : ℝ) ^ 2 * √(p * 2100) ^ (L - 1) := by
  have hy1 : √(p * 2100) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq : √(p * 2100) ^ 2 = p * 2100 := Real.sq_sqrt (by positivity)
  have hX := prob_uf_fail_sharp_le_of_degree (O := fun _ => False)
    (fun w hw0 h => mem_C_X_of_relBd hL w hw0 h) (Or.inl fun _ h => h)
    (fun v _ => card_filter_plaquetteEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 2100)
    (by norm_num) (by rw [hsq]; linarith) (a := 1 / 10) (by norm_num) (by norm_num)
    (τ := 336 / 100) (by norm_num) (by norm_num)
  have hZ := prob_uf_fail_sharp_le_of_degree (O := fun _ => False)
    (fun w hw0 h => mem_C_Z_of_relBd hL w hw0 h) (Or.inl fun _ h => h)
    (fun v _ => card_filter_toricEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 2100)
    (by norm_num) (by rw [hsq]; linarith) (a := 1 / 10) (by norm_num) (by norm_num)
    (τ := 336 / 100) (by norm_num) (by norm_num)
  refine (eventProb_or_le hw.nonneg (fun Φ hΦ => hΦ.fails) hX hZ).trans ?_
  rw [card_edge, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  push_cast
  norm_num
  linarith

namespace Spacetime

variable {T : ℕ}

/-- **The spacetime graph**: a data error in round `t` joins the two ends of its edge in layer `t`,
a readout error joins the copies of its site in the layers `t` and `t + 1`. -/
def locEnds : Location L T → (Fin (T + 1) × Site L) × (Fin (T + 1) × Site L)
  | .inl (t, q) => ((t.castSucc, (toricEnds q).1), (t.castSucc, (toricEnds q).2))
  | .inr (t, v) => ((t.castSucc, v), (t.succ, v))

theorem mark_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (a k : α) (x y v : β) :
    EndpointPairing.mark (a, x) (a, y) (k, v) =
      if k = a then EndpointPairing.mark x y v else 0 := by
  simp only [EndpointPairing.mark, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **The relative boundary of the spacetime graph is the syndrome** of the detector error model. -/
theorem relBd_locEnds (hL : 2 ≤ L) (x : Location L T → F2) :
    relBd locEnds (fun _ => False) x = checkMatrix hL T *ᵥ x := by
  funext ⟨k, v⟩
  rw [relBd_apply, ite_eq_right id]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  congr 1
  rcases l with ⟨t, q⟩ | ⟨t, u⟩
  · change _ = checkMatrix hL T (k, v) (.inl (t, q))
    rw [checkMatrix_data, locEnds, mark_pair]
    refine if_congr Iff.rfl ?_ rfl
    have h1 := congrFun (congrArg (fun f => f (Pi.single q 1)) (relBd_toricEnds (L := L))) v
    have h2 := congrFun (checks_mulVec_eq_boundary hL (Pi.single q 1)) v
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at h2
    rw [h2, ← h1, relBd_apply, ite_eq_right id, sum_eq_single q (fun b _ hb => by simp [hb])
      (by simp)]
    simp
  · change _ = checkMatrix hL T (k, v) (.inr (t, u))
    rw [checkMatrix_readout, locEnds]
    simp only [EndpointPairing.mark, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
    congr 1 <;> (split_ifs <;> simp_all)

/-- The accumulated data error of a history of faults. -/
def dataSum : (Location L T → F2) →ₗ[F2] (Edge L → F2) where
  toFun x q := ∑ t, x (.inl (t, q))
  map_add' x y := by funext q; simp [sum_add_distrib]
  map_smul' a x := by funext q; simp [mul_sum]

/-- A closed history has a closed accumulated data error. -/
theorem boundary_dataSum (x : Location L T → F2)
    (hx : relBd locEnds (fun _ => False) x = 0) : boundary (dataSum x) = 0 := by
  rw [← relBd_toricEnds]
  funext v
  have h : ∑ k, relBd locEnds (fun _ => False) x (k, v) = 0 := by rw [hx]; simp
  simp only [relBd_apply, ite_false] at h ⊢
  rw [sum_comm, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  have h1 : ∀ (t : Fin T) (u : Site L), ∑ k, x (.inr (t, u)) *
      EndpointPairing.mark (locEnds (.inr (t, u))).1 (locEnds (.inr (t, u))).2 (k, v) = 0 := by
    intro t u
    rw [← mul_sum]
    have : ∑ k, EndpointPairing.mark (locEnds (.inr (t, u))).1 (locEnds (.inr (t, u))).2 (k, v) =
        (if u = v then 1 else 0) + if u = v then (1 : F2) else 0 := by
      simp only [locEnds, EndpointPairing.mark, Pi.add_apply, Pi.single_apply, Prod.mk.injEq,
        sum_add_distrib, ite_and, sum_ite_eq', mem_univ, ite_true, eq_comm (a := v)]
    rw [this, F2.add_self, mul_zero]
  have h2 : ∀ (t : Fin T) (q : Edge L), ∑ k, x (.inl (t, q)) *
      EndpointPairing.mark (locEnds (.inl (t, q))).1 (locEnds (.inl (t, q))).2 (k, v) =
        x (.inl (t, q)) * EndpointPairing.mark (toricEnds q).1 (toricEnds q).2 v := by
    intro t q
    rw [← mul_sum]
    simp only [locEnds, mark_pair, sum_ite_eq', mem_univ, ite_true]
  simp only [h1, h2, sum_const_zero, add_zero] at h
  rw [sum_comm] at h
  rw [Pi.zero_apply, ← h]
  exact sum_congr rfl fun q _ => by simp only [dataSum, LinearMap.coe_mk, AddHom.coe_mk, sum_mul]

/-- **The distance of the spacetime graph is `L`**: a closed history with fewer than `L` faults
accumulates to a stabilizer. -/
theorem dataSum_mem_C_Z (hL : 2 ≤ L) (x : Location L T → F2)
    (hx : relBd locEnds (fun _ => False) x = 0) (hw : #(univ.filter (x · ≠ 0)) < L) :
    dataSum x ∈ (toricCode L hL).C_Z := by
  refine mem_C_Z_of_relBd hL _ (by rw [relBd_toricEnds]; exact boundary_dataSum x hx)
    (lt_of_le_of_lt ?_ hw)
  refine card_le_card_of_surjOn (Sum.elim (fun l => l.2) fun l => .inl l.2) fun q hq => ?_
  have hq' : ∑ t, x (.inl (t, q)) ≠ 0 := (mem_filter.1 (mem_coe.1 hq)).2
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hq'
  exact ⟨.inl (t, q), mem_coe.2 (mem_filter.2 ⟨mem_univ _, ht⟩), rfl⟩

/-- At most six edges end at every vertex of the spacetime graph. -/
theorem card_filter_locEnds_le (u : Fin (T + 1) × Site L) :
    #(univ.filter fun l : Location L T => (locEnds l).1 = u ∨ (locEnds l).2 = u) ≤ 6 := by
  obtain ⟨k, v⟩ := u
  let A : Finset (Fin T × Edge L) := univ.filter fun l =>
    l.1.castSucc = k ∧ ((toricEnds l.2).1 = v ∨ (toricEnds l.2).2 = v)
  let B₁ : Finset (Fin T × Site L) := univ.filter fun l => l.1.castSucc = k ∧ l.2 = v
  let B₂ : Finset (Fin T × Site L) := univ.filter fun l => l.1.succ = k ∧ l.2 = v
  have hA : #A ≤ 4 := by
    refine (card_le_card_of_injOn Prod.snd (t := univ.filter fun e => (toricEnds e).1 = v ∨
      (toricEnds e).2 = v) (fun l hl => ?_) fun l hl l' hl' h => ?_).trans
      (card_filter_toricEnds_le v)
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 hl)).2.2⟩)
    · refine Prod.ext (Fin.castSucc_injective _ ?_) h
      exact (mem_filter.1 (mem_coe.1 hl)).2.1.trans (mem_filter.1 (mem_coe.1 hl')).2.1.symm
  have hB₁ : #B₁ ≤ 1 := card_le_one.2 fun l hl l' hl' =>
    Prod.ext (Fin.castSucc_injective _ ((mem_filter.1 hl).2.1.trans (mem_filter.1 hl').2.1.symm))
      ((mem_filter.1 hl).2.2.trans (mem_filter.1 hl').2.2.symm)
  have hB₂ : #B₂ ≤ 1 := card_le_one.2 fun l hl l' hl' =>
    Prod.ext (Fin.succ_injective _ ((mem_filter.1 hl).2.1.trans (mem_filter.1 hl').2.1.symm))
      ((mem_filter.1 hl).2.2.trans (mem_filter.1 hl').2.2.symm)
  have hsub : (univ.filter fun l : Location L T => (locEnds l).1 = (k, v) ∨
      (locEnds l).2 = (k, v)) ⊆ A.disjSum (B₁ ∪ B₂) := by
    intro l hl
    have h := (mem_filter.1 hl).2
    rcases l with ⟨t, q⟩ | ⟨t, w⟩
    · refine inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      simp only [locEnds, Prod.mk.injEq] at h
      rcases h with h | h
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨h.1, Or.inr h.2⟩
    · refine inr_mem_disjSum.2 (mem_union.2 ?_)
      simp only [locEnds, Prod.mk.injEq] at h
      exact h.imp (fun h => mem_filter.2 ⟨mem_univ _, h⟩) fun h => mem_filter.2 ⟨mem_univ _, h⟩
  have h1 := card_le_card hsub
  rw [card_disjSum] at h1
  have h2 := card_union_le B₁ B₂
  omega

/-- The histories whose accumulated data error is a `Z` stabilizer. -/
def trivialHistories (hL : 2 ≤ L) (T : ℕ) : Submodule F2 (Location L T → F2) :=
  (toricCode L hL).C_Z.comap dataSum

/-- **A usable threshold for union-find on the toric code with noisy syndromes.** Let data errors
and readout errors in `T` rounds be local stochastic with rate `p ≤ 1/12500`. The probability that
for some error and some erasure inside the fault set the union-find decoder on the spacetime graph
leaves an accumulated `Z` error that is not a stabilizer is at most `42 T L² √(12500 p) ^ (L - 1)`.
-/ theorem noisy_unionFind_sharp_le (hL : 2 ≤ L) {w : Finset (Location L T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 12500) :
    eventProb w (Fails locEnds (fun _ => False) (trivialHistories hL T)) ≤
      42 * T * (L : ℝ) ^ 2 * √(p * 12500) ^ (L - 1) := by
  have hy1 : √(p * 12500) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hsq : √(p * 12500) ^ 2 = p * 12500 := Real.sq_sqrt (by positivity)
  refine (prob_uf_fail_sharp_le_of_degree (O := fun _ => False)
    (fun x hx h => dataSum_mem_C_Z hL x hx h) (Or.inl fun _ h => h)
    (fun v _ => card_filter_locEnds_le v) hw (Real.sqrt_nonneg _) hy1 (Q := 1 / 12500)
    (by norm_num) (by rw [hsq]; linarith) (a := 55 / 1000) (by norm_num) (by norm_num)
    (τ := 304 / 100) (by norm_num) (by norm_num)).trans ?_
  have hc : Fintype.card (Location L T) = 3 * T * L ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h : (0 : ℝ) ≤ T * (L : ℝ) ^ 2 := by positivity
  push_cast
  norm_num
  linarith

end Spacetime

end Toric
