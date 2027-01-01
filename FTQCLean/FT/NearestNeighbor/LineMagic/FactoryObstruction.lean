/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryDetect
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Local stochastic noise of the rate `1/15` stops distillation with postselection

Distillation of `|A⟩` from fifteen states that keeps its output only when the syndrome is zero
tolerates independent errors of the rate `14.1 %`. This does not hold for adversarial local
stochastic noise. Let the adversary choose, for every attempt, one of its fifteen inputs uniformly,
independently of the other attempts, and put a `Z` error on it. A set of `k` inputs of different
attempts is then bad with probability `15 ^ (-k)`, and two inputs of one attempt are never both bad,
so the noise is local stochastic with the rate `1/15` (`BS5Fac.isLocalStochastic_oneBad`). Every
attempt has exactly one bad input, its syndrome is not zero, and no attempt is ever accepted
(`BS5Fac.exists_isLocalStochastic_syn`). No number of attempts helps.

## Main definitions

* `BS5Fac.oneBad`: the noise with one uniformly chosen bad input in every attempt.

## Main statements

* `BS5Fac.ablock_reject`: `Z` errors of nonzero syndrome on the inputs `|A⟩` are always detected.
* `BS5Fac.exists_isLocalStochastic_syn`: a noise of the rate `1/15` under which every attempt is
  rejected.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V (the value `14.1 %`); D. Gottesman, *Surviving as a Quantum Computer in
a Classical World* (draft of 31 March 2026), Section 13.4 and Definition 14.1.
-/

open Finset Matrix
open CSSTower (kprod qrec)

namespace BS5Fac

/-! ### Detected errors -/

/-- A word with exactly one digit `1` has nonzero syndrome: every column of the simplex code of
length fifteen is nonzero. -/
theorem syn_single : ∀ i : Fin 15, syn 4 (fun i' => decide (i' = i)) = true := by decide

/-- **Errors of nonzero syndrome are always detected**: if the inputs `|A⟩` of a round have `Z`
errors on a word `p` of nonzero syndrome, the state of every branch with zero syndrome vanishes. -/
theorem ablock_reject {p : Fin 15 → Bool} (hp : syn 4 p = true) (fa fy : Fin 15 → Bool)
    (m : ALoc → Bool)
    (hs : syn 4 (ARound.aMu fa fy (qrec (fun _ => false) 0 aProg m)) = false) :
    kprod (aBas (qrec (fun _ => false) 0 aProg m)) 0 aProg m *ᵥ
      aIn (fun i => magZ true (xor (fa i) (p i))) (fun i => magZ false (fy i)) = 0 := by
  obtain ⟨ν, hν, h⟩ := ablock_detect (fun i => magZ true (xor (fa i) (p i)))
    (fun i => magZ false (fy i)) m
  have h1 : ARound.aMu (fun i => xor (fa i) (p i)) fy (qrec (fun _ => false) 0 aProg m) =
      fun i => xor (ARound.aMu fa fy (qrec (fun _ => false) 0 aProg m) i) (p i) :=
    funext fun i => by
      simp only [ARound.aMu, Bool.xor_assoc, Bool.xor_comm (p i)]
  have h2 := (h (fun i => xor (fa i) (p i)) fy ∅ fun i _ => ⟨rfl, rfl⟩).2
  rw [h1, syn_xor hs] at h2
  rw [hν, h2 hp rfl]
  funext σ
  simp [aOut]

/-! ### One bad input in every attempt -/

section OneBad

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The set with the one input `c j` of every attempt `j`. -/
def chosen (c : J → Fin 15) : Finset (J × Fin 15) := univ.filter fun x => c x.1 = x.2

/-- **One bad input in every attempt**, chosen uniformly and independently. -/
noncomputable def oneBad (B : Finset (J × Fin 15)) : ℝ :=
  ∑ c : J → Fin 15, if chosen c = B then (1 / 15) ^ Fintype.card J else 0

/-- The probability that the chosen inputs contain a set. -/
theorem sum_superset_oneBad (S : Finset (J × Fin 15)) :
    ∑ B with S ⊆ B, oneBad B =
      ∏ j : J, ∑ i : Fin 15, if ∀ i', (j, i') ∈ S → i = i' then (1 / 15 : ℝ) else 0 := by
  have h1 : ∀ c : J → Fin 15, S ⊆ chosen c ↔ ∀ j i', (j, i') ∈ S → c j = i' := fun c =>
    ⟨fun h j i' hj => (mem_filter.mp (h hj)).2, fun h x hx => mem_filter.mpr
      ⟨mem_univ _, h x.1 x.2 hx⟩⟩
  simp only [oneBad]
  rw [sum_comm, Fintype.prod_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_ite_eq, Finset.prod_ite_zero, prod_const, card_univ]
  simp only [mem_filter, mem_univ, true_and, true_implies, h1]

/-- **The noise with one bad input in every attempt is local stochastic with the rate `1/15`.** -/
theorem isLocalStochastic_oneBad :
    IsLocalStochastic (oneBad (J := J)) fun _ => 1 / 15 where
  nonneg B := sum_nonneg fun c _ => by split_ifs <;> positivity
  sum_eq_one := by
    have h := sum_superset_oneBad (J := J) ∅
    simp only [empty_subset, filter_true, notMem_empty, false_implies, implies_true, ↓reduceIte,
      sum_const, card_univ, Fintype.card_fin] at h
    rw [h]
    norm_num
  sum_superset_le S := by
    rw [sum_superset_oneBad]
    have h1 : ∏ x ∈ S, (1 / 15 : ℝ) =
        ∏ j : J, ∏ i : Fin 15, if (j, i) ∈ S then (1 / 15 : ℝ) else 1 := by
      rw [← Fintype.prod_prod_type' (f := fun j i => if (j, i) ∈ S then (1 / 15 : ℝ) else 1),
        Finset.prod_ite_mem, univ_inter]
    rw [h1]
    refine prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => by split_ifs <;> positivity)
      fun j _ => ?_
    have h2 : ∏ i : Fin 15, (if (j, i) ∈ S then (1 / 15 : ℝ) else 1) =
        (1 / 15) ^ #{i | (j, i) ∈ S} := by rw [Finset.prod_ite]; simp
    have h3 : ∑ i : Fin 15, (if ∀ i', (j, i') ∈ S → i = i' then (1 / 15 : ℝ) else 0) =
        #{i : Fin 15 | ∀ i', (j, i') ∈ S → i = i'} * (1 / 15) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [h2, h3]
    rcases Nat.lt_or_ge #{i | (j, i) ∈ S} 2 with hc | hc
    · rcases Nat.lt_or_ge #{i | (j, i) ∈ S} 1 with h0 | h0
      · rw [show #{i | (j, i) ∈ S} = 0 by omega, pow_zero]
        have : #{i : Fin 15 | ∀ i', (j, i') ∈ S → i = i'} ≤ 15 :=
          (card_le_univ _).trans_eq (Fintype.card_fin 15)
        have h4 : ((#{i : Fin 15 | ∀ i', (j, i') ∈ S → i = i'} : ℕ) : ℝ) ≤ 15 := by
          exact_mod_cast this
        linarith
      · rw [show #{i | (j, i) ∈ S} = 1 by omega, pow_one]
        obtain ⟨i₀, hi₀⟩ := card_pos.mp h0
        have h4 : #{i : Fin 15 | ∀ i', (j, i') ∈ S → i = i'} ≤ 1 := card_le_one.mpr
          fun a ha b hb => by
            have h5 := (mem_filter.mp hi₀).2
            rw [(mem_filter.mp ha).2 i₀ h5, (mem_filter.mp hb).2 i₀ h5]
        have h5 : ((#{i : Fin 15 | ∀ i', (j, i') ∈ S → i = i'} : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast h4
        linarith
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hc
      have h4 : #{i : Fin 15 | ∀ i', (j, i') ∈ S → i = i'} = 0 := card_eq_zero.mpr
        (filter_eq_empty_iff.mpr fun i _ h => hab ((h a (mem_filter.mp ha).2).symm.trans
          (h b (mem_filter.mp hb).2)))
      rw [h4, Nat.cast_zero, zero_mul]
      positivity

/-- **Local stochastic noise of the rate `1/15` under which every attempt is rejected.** For any
number of attempts at `|A⟩`, each with fifteen inputs `|A⟩`, there is a local stochastic noise of
the rate `1/15` on the inputs such that, with `Z` errors on the bad inputs and exact states `|Y⟩`,
every branch of every attempt with zero syndrome vanishes. The value `14.1 %` for independent errors
therefore does not transfer to this noise. -/
theorem exists_isLocalStochastic_syn (J : Type) [Fintype J] [DecidableEq J] :
    ∃ w : Finset (J × Fin 15) → ℝ, IsLocalStochastic w (fun _ => 1 / 15) ∧
      ∀ B, w B ≠ 0 → ∀ (j : J) (fa fy : Fin 15 → Bool) (m : ALoc → Bool),
        syn 4 (ARound.aMu fa fy (qrec (fun _ => false) 0 aProg m)) = false →
        kprod (aBas (qrec (fun _ => false) 0 aProg m)) 0 aProg m *ᵥ
          aIn (fun i => magZ true (xor (fa i) (decide ((j, i) ∈ B))))
            (fun i => magZ false (fy i)) = 0 := by
  refine ⟨oneBad, isLocalStochastic_oneBad, fun B hB j fa fy m hs => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, chosen c = B := by
    by_contra h
    exact hB (sum_eq_zero fun c _ => ite_eq_right fun h' => h ⟨c, h'⟩)
  refine ablock_reject (p := fun i => decide ((j, i) ∈ chosen c)) ?_ fa fy m hs
  have h1 : (fun i => decide ((j, i) ∈ chosen c)) = fun i => decide (i = c j) := funext fun i => by
    simp [chosen, eq_comm]
  rw [h1]
  exact syn_single _

end OneBad

end BS5Fac
