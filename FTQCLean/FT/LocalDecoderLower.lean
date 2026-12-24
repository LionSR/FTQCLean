/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindWitness
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Local decoders need time `Ω(log L)`: the packing bound

A decoder is *local* with windows `N e` if its correction on the edge `e` depends only on the
syndrome on `N e`. No other restriction is made: memory and computation are unbounded, and the
rule may depend on the place. After `T` steps of any automaton with bounded signal speed the
correction is local with windows the balls of radius `O(T)`.

A correction is *valid* for the fault set `Φ` if it has the syndrome of `Φ`; a decoder that does not
return a valid correction has not returned to the code space.

* `Packing`: chains `c i` of at most `ℓ` edges, pairwise disjoint, and regions `W i` which contain
  an odd number of ends of `c i`, no end of the other chains, and whose boundary edges have
  windows that miss all ends of all chains.
* `eq_of_valid`: among the `2^m` fault sets `Φ ∆ ⋃_{i ∈ S} c i` at most **one** has a valid
  correction.
* `prob_valid_le`: under independent faults of rate `p ≤ 1/2` the correction is valid with
  probability at most `(1 + (p/(1-p))^ℓ)⁻ᵐ`.

The instance for the torus, and the time `Ω(log L)`, are in `FTQCLean/FT/LocalDecoderTorus.lean`.

## Comparison with the source

E. Lake, *Fast offline decoding with local message-passing automata*, arXiv:2506.03266, section on
"Gerrymandering", proves that every local automaton decoder in `D` dimensions needs time
`Ω((log L)^(1/D))` under i.i.d. noise, and conjectures that `log L` is the best possible. The bound
here proves this conjecture, for all `D`.
-/

open Finset Peeling UnionFind

namespace LocalDecoder

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The error with support `Φ`. -/
def chi (Φ : Finset E) : E → F2 := fun e => if e ∈ Φ then 1 else 0

omit [Fintype E] in
theorem chi_symmDiff (Φ Ψ : Finset E) : chi (symmDiff Φ Ψ) = chi Φ + chi Ψ := by
  funext e
  by_cases h1 : e ∈ Φ <;> by_cases h2 : e ∈ Ψ <;> simp [chi, mem_symmDiff, h1, h2, F2.add_self]

/-- `D` is a **local decoder** with windows `N`: the correction on `e` depends only on the syndrome
on `N e`. -/
def IsLocal (N : E → Set V) (D : (V → F2) → E → F2) : Prop :=
  ∀ σ σ' e, (∀ v ∈ N e, σ v = σ' v) → D σ e = D σ' e

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem IsLocal.mono {N N' : E → Set V} (h : ∀ e, N e ⊆ N' e) {D : (V → F2) → E → F2}
    (hD : IsLocal N D) : IsLocal N' D :=
  fun σ σ' e hσ => hD σ σ' e fun v hv => hσ v (h e hv)

variable (ends : E → V × V) (O : V → Prop) [DecidablePred O]

/-- The correction is **valid**: it has the syndrome of the faults `Φ`. -/
def Valid (D : (V → F2) → E → F2) (Φ : Finset E) : Prop :=
  relBd ends O (D (relBd ends O (chi Φ))) = relBd ends O (chi Φ)

/-- Chains `c i` of at most `ℓ` edges, and regions `W i` that separate them for windows `N`. -/
structure Packing (N : E → Set V) (ℓ : ℕ) {ι : Type*} (c : ι → Finset E) (W : ι → Finset V) :
    Prop where
  card_le : ∀ i, #(c i) ≤ ℓ
  disjoint : ∀ i j, i ≠ j → Disjoint (c i) (c j)
  not_open : ∀ i, ∀ v ∈ W i, ¬ O v
  odd : ∀ i, ∑ v ∈ W i, relBd ends O (chi (c i)) v = 1
  avoid : ∀ i j, i ≠ j → ∀ v ∈ W i, relBd ends O (chi (c j)) v = 0
  window : ∀ i j e, Crosses ends (W i) e → ∀ v ∈ N e, relBd ends O (chi (c j)) v = 0

variable {ends O} {N : E → Set V} {ℓ : ℕ} {ι : Type*} {c : ι → Finset E}
  {W : ι → Finset V}

omit [DecidableEq V] [Fintype E] in
theorem chi_biUnion (hc : ∀ i j, i ≠ j → Disjoint (c i) (c j)) (S : Finset ι) :
    chi (S.biUnion c) = ∑ i ∈ S, chi (c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => funext e; simp [chi]
  | insert i S hi ih =>
    rw [sum_insert hi, ← ih, biUnion_insert]
    have hd : Disjoint (c i) (S.biUnion c) :=
      (disjoint_biUnion_right _ _ _).2 fun j hj => hc i j fun h => hi (h ▸ hj)
    rw [← chi_symmDiff]
    congr 1
    exact ((symmDiff_eq_union_iff _ _).2 hd).symm

/-- **At most one fault set of a coset is corrected.** -/
theorem eq_of_valid (hP : Packing ends O N ℓ c W) {D : (V → F2) → E → F2} (hD : IsLocal N D)
    {Φ : Finset E} {S : Finset ι} (h0 : Valid ends O D Φ)
    (h1 : Valid ends O D (symmDiff Φ (S.biUnion c))) : S = ∅ := by
  classical
  by_contra hne
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.1 hne
  have hbd : relBd ends O (chi (symmDiff Φ (S.biUnion c))) =
      relBd ends O (chi Φ) + ∑ j ∈ S, relBd ends O (chi (c j)) := by
    rw [chi_symmDiff, map_add, chi_biUnion hP.disjoint, map_sum]
  -- the two corrections agree on the edges leaving the region
  have hagree : ∀ e, Crosses ends (W i) e →
      D (relBd ends O (chi (symmDiff Φ (S.biUnion c)))) e = D (relBd ends O (chi Φ)) e := by
    intro e he
    refine hD _ _ e fun v hv => ?_
    rw [hbd, Pi.add_apply, Finset.sum_apply, sum_eq_zero fun j _ => hP.window i j e he v hv,
      add_zero]
  have h2 : ∑ v ∈ W i, relBd ends O (chi (symmDiff Φ (S.biUnion c))) v =
      ∑ v ∈ W i, relBd ends O (chi Φ) v := by
    unfold Valid at h0 h1
    conv_lhs => rw [← h1]
    conv_rhs => rw [← h0]
    rw [sum_relBd_eq (hP.not_open i), sum_relBd_eq (hP.not_open i)]
    exact sum_congr rfl fun e he => hagree e (mem_filter.1 he).2
  have h3 : ∑ v ∈ W i, (∑ j ∈ S, relBd ends O (chi (c j))) v = 1 := by
    simp only [Finset.sum_apply]
    rw [sum_comm, sum_eq_single_of_mem i hi fun j _ hj =>
      sum_eq_zero fun v hv => hP.avoid i j (Ne.symm hj) v hv]
    exact hP.odd i
  rw [hbd] at h2
  simp only [Pi.add_apply, sum_add_distrib, h3] at h2
  exact one_ne_zero (add_eq_left.1 h2)

/-- Changing the faults on a set of `n` edges changes the weight at most by `(p/(1-p))^n`. -/
theorem pow_mul_faultWeight_le {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (Φ C : Finset E) :
    (p / (1 - p)) ^ #C * faultWeight (fun _ => p) Φ ≤ faultWeight (fun _ => p) (symmDiff Φ C) := by
  have hq : 0 < 1 - p := by linarith
  have hl0 : 0 ≤ p / (1 - p) := by positivity
  have hl1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  have hw : ∀ Ψ : Finset E, faultWeight (fun _ => p) Ψ = ∏ e, if e ∈ Ψ then p else 1 - p := by
    intro Ψ
    rw [prod_ite, faultWeight]
    congr 1 <;> refine prod_congr ?_ fun _ _ => rfl <;> ext <;> simp
  have hC : (p / (1 - p)) ^ #C = ∏ e, if e ∈ C then p / (1 - p) else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    congr 2; ext; simp
  rw [hw, hw, hC, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun e _ => ?_) fun e _ => ?_
  · refine mul_nonneg ?_ ?_ <;> split_ifs <;> positivity
  · by_cases h1 : e ∈ C <;> by_cases h2 : e ∈ Φ <;>
      simp only [mem_symmDiff, h1, h2, ite_true, ite_false, not_true, not_false_iff, and_true,
        and_false, or_false, false_or, or_self, one_mul, le_refl]
    · exact (mul_le_of_le_one_left hp0.le hl1).trans (by linarith)
    · rw [div_mul_cancel₀ _ hq.ne']

open Classical in
/-- **Packing bound for local decoders.** Under independent faults of rate `0 < p ≤ 1/2`, a local
decoder returns a valid correction with probability at most `(1 + (p/(1-p))^ℓ)⁻ᵐ`, where `m` is the
number of chains of a packing for its windows. -/
theorem prob_valid_le [Fintype ι] (hP : Packing ends O N ℓ c W) {D : (V → F2) → E → F2}
    (hD : IsLocal N D) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∑ Φ with Valid ends O D Φ, faultWeight (fun _ => p) Φ ≤
      ((1 + (p / (1 - p)) ^ ℓ) ^ Fintype.card ι)⁻¹ := by
  have hq : 0 < 1 - p := by linarith
  have hl0 : 0 < p / (1 - p) := by positivity
  have hl1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  set lam := p / (1 - p)
  set w := faultWeight (Loc := E) (fun _ => p)
  have hw0 : ∀ Φ, 0 ≤ w Φ := faultWeight_nonneg (fun _ => hp0.le) (fun _ => by linarith)
  set 𝒱 := univ.filter (Valid ends O D)
  have hinj : Set.InjOn (fun x : Finset E × Finset ι => symmDiff x.1 (x.2.biUnion c))
      (𝒱 ×ˢ (univ : Finset (Finset ι)) : Finset _) := by
    rintro ⟨Φ, S⟩ h ⟨Ψ, S'⟩ h' heq
    simp only [coe_product, Set.mem_prod, mem_coe, 𝒱, mem_filter, mem_univ, true_and,
      and_true] at h h' heq
    have hun : symmDiff (S.biUnion c) (S'.biUnion c) = (symmDiff S S').biUnion c := by
      have h1 : chi (symmDiff (S.biUnion c) (S'.biUnion c)) = chi ((symmDiff S S').biUnion c) := by
        rw [chi_symmDiff, chi_biUnion hP.disjoint, chi_biUnion hP.disjoint,
          chi_biUnion hP.disjoint]
        funext e
        simp only [Pi.add_apply, Finset.sum_apply]
        have h2 := sum_union_inter (s₁ := S) (s₂ := S') (f := fun i => chi (c i) e)
        have h3 : ∑ i ∈ S ∪ S', chi (c i) e =
            ∑ i ∈ symmDiff S S', chi (c i) e + ∑ i ∈ S ∩ S', chi (c i) e := by
          rw [← sum_union]
          · congr 1; ext i; simp only [mem_union, mem_symmDiff, mem_inter]; tauto
          · rw [disjoint_left]; intro i hi hi'
            simp only [mem_symmDiff, mem_inter] at hi hi'; tauto
        rw [← h2, h3, add_assoc, F2.add_self, add_zero]
      ext e
      have h2 := congrFun h1 e
      simp only [chi] at h2
      by_cases ha : e ∈ symmDiff (S.biUnion c) (S'.biUnion c) <;>
        by_cases hb : e ∈ (symmDiff S S').biUnion c <;> simp_all
    have hΨ : Ψ = symmDiff Φ ((symmDiff S S').biUnion c) := by
      rw [← hun, ← symmDiff_assoc, heq, symmDiff_assoc, symmDiff_self, symmDiff_bot]
    have hS := eq_of_valid hP hD h (hΨ ▸ h')
    have hSS : S = S' := symmDiff_eq_bot.1 hS
    subst hSS
    rw [hS] at hΨ
    simp only [biUnion_empty] at hΨ
    exact Prod.ext (hΨ.trans (symmDiff_bot Φ)).symm rfl
  have hpt : ∀ Φ, w Φ * (1 + lam ^ ℓ) ^ Fintype.card ι ≤
      ∑ S : Finset ι, w (symmDiff Φ (S.biUnion c)) := by
    intro Φ
    have h1 : (1 + lam ^ ℓ) ^ Fintype.card ι = ∑ S : Finset ι, (lam ^ ℓ) ^ #S := by
      rw [add_comm, ← Finset.card_univ, ← Finset.sum_pow_mul_eq_add_pow]
      simp
    rw [h1, mul_sum]
    refine sum_le_sum fun S _ => ?_
    refine le_trans ?_ (pow_mul_faultWeight_le hp0 hp Φ (S.biUnion c))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hw0 Φ)
    rw [← pow_mul]
    refine pow_le_pow_of_le_one hl0.le hl1 (card_biUnion_le.trans ?_)
    calc ∑ i ∈ S, #(c i) ≤ ∑ _i ∈ S, ℓ := sum_le_sum fun i _ => hP.card_le i
      _ = ℓ * #S := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [← one_div, le_div_iff₀ (by positivity), sum_mul]
  calc ∑ Φ ∈ 𝒱, w Φ * (1 + lam ^ ℓ) ^ Fintype.card ι
      ≤ ∑ Φ ∈ 𝒱, ∑ S : Finset ι, w (symmDiff Φ (S.biUnion c)) := sum_le_sum fun Φ _ => hpt Φ
    _ = ∑ x ∈ 𝒱 ×ˢ (univ : Finset (Finset ι)), w (symmDiff x.1 (x.2.biUnion c)) :=
        (sum_product' _ _ _).symm
    _ = ∑ Ψ ∈ (𝒱 ×ˢ (univ : Finset (Finset ι))).image
          (fun x => symmDiff x.1 (x.2.biUnion c)), w Ψ := (sum_image hinj).symm
    _ ≤ ∑ Ψ, w Ψ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Ψ _ _ => hw0 Ψ
    _ = 1 := sum_faultWeight _

end LocalDecoder
