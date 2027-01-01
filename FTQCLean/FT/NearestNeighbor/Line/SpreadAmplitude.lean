/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Truncated

/-!
# Gadgets with a spread under coherent noise: the amplitude form of a spread refinement

Gottesman's single line of qubits (Section 15.2.2, p. 284) moves qubits by plain SWAP gates, and
a faulty SWAP gate damages two qubits of a block: in the fault-path expansion, a location of the
line circuit is attributed to at most two locations of the simulation (its *parents*,
`LineBitTower.SpreadRefinement`). For stochastic faults this is counted in
`LineBitTower.SpreadRefinement.enumerator_refine_le`. This file gives the counting for the
fault-path *operators* of coherent or completely positive noise (Section 15.8.3, eqs.
(15.41)-(15.42) and Claim 15.8): if the operators `W_Φ` of the line circuit are locally bounded
with the rate `q`, the operators `∑_{parents Φ = Ψ} W_Φ` of the simulation are locally bounded
with the rate `B √(2 q) (1 + 2 q) ^ B`, where every location is a parent of at most `B`
locations. The square root is the spread: a set `S` of parents is reached by `⌈|S| / 2⌉` faults.

## Main statements

* `LineCP.spreadRate`: the rate `B √(2 q) (1 + 2 q) ^ B`.
* `LineCP.sum_cover_le`: the weight of the sets of locations covering `S` without a useless
  element.
* `LineCP.norm_sum_superset_parents_le`, `LineCP.isLocallyBounded_parents`: the fault-path
  operators pushed to the parents are locally bounded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 16.3 (gadgets with a spread), Section 15.8.3 (Lemma 15.7,
Claim 15.8).
-/

open Finset

namespace LineCP

variable {LocM LocN : Type*} [DecidableEq LocN]

/-- **The rate of the parents of a spread refinement**: `B √(2 q) (1 + 2 q) ^ B`, for locations
of amplitude `q` with at most two parents each, every parent having at most `B` of them. -/
noncomputable def spreadRate (B : ℕ) (q : ℝ) : ℝ :=
  B * Real.sqrt (2 * q) * (1 + 2 * q) ^ B

theorem spreadRate_nonneg (B : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ spreadRate B q := by
  unfold spreadRate
  positivity

/-- A set of locations with at most two parents each has at least half as many elements as a set
of parents it covers. -/
theorem card_le_two_mul_of_subset_biUnion {par : LocM → Finset LocN} (h2 : ∀ x, #(par x) ≤ 2)
    {S : Finset LocN} {T : Finset LocM} (h : S ⊆ T.biUnion par) : #S ≤ 2 * #T :=
  calc #S ≤ #(T.biUnion par) := card_le_card h
    _ ≤ ∑ x ∈ T, #(par x) := card_biUnion_le
    _ ≤ ∑ _x ∈ T, 2 := sum_le_sum fun x _ => h2 x
    _ = 2 * #T := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **The weight of the covers of a set of parents.** Let every location have at most two
parents and every parent at most `B` locations. For `0 ≤ x ≤ 1`, the sets `Υ` of locations whose
parents cover `S` and all of whose elements have a parent in `S` have total weight
`∑ x ^ |Υ| ≤ (B √x (1 + x) ^ B) ^ |S|`. -/
theorem sum_cover_le [Fintype LocM] [DecidableEq LocM] (par : LocM → Finset LocN) {B : ℕ}
    (hB : ∀ l, #(univ.filter fun x => l ∈ par x) ≤ B) (h2 : ∀ x, #(par x) ≤ 2) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (S : Finset LocN) :
    ∑ Υ : Finset LocM with S ⊆ Υ.biUnion par ∧ ∀ y ∈ Υ, (par y ∩ S).Nonempty, x ^ #Υ ≤
      (B * Real.sqrt x * (1 + x) ^ B) ^ #S := by
  classical
  set fib : LocN → Finset LocM := fun l => univ.filter fun y => l ∈ par y
  set Q : Finset (S → LocM) := Fintype.piFinset fun l : S => fib l.val with hQ
  set T : Finset LocM := S.biUnion fib
  set C := univ.filter fun Υ : Finset LocM => S ⊆ Υ.biUnion par ∧ ∀ y ∈ Υ, (par y ∩ S).Nonempty
  have hsq1 : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
  -- a choice of one location above every parent of `S` has at least `|S| / 2` elements
  have himg : ∀ g ∈ Q, x ^ #(univ.image g) ≤ Real.sqrt x ^ #S := by
    intro g hg
    have hcov : S ⊆ (univ.image g).biUnion par := fun l hl =>
      mem_biUnion.mpr ⟨g ⟨l, hl⟩, mem_image_of_mem g (mem_univ _),
        (mem_filter.mp (Fintype.mem_piFinset.mp hg ⟨l, hl⟩)).2⟩
    calc x ^ #(univ.image g) = Real.sqrt x ^ (2 * #(univ.image g)) := by
          rw [pow_mul, Real.sq_sqrt hx0]
      _ ≤ Real.sqrt x ^ #S := pow_le_pow_of_le_one (Real.sqrt_nonneg x) hsq1
          (card_le_two_mul_of_subset_biUnion h2 hcov)
  have hQ : (#Q : ℝ) ≤ (B : ℝ) ^ #S := by
    have h : #Q ≤ B ^ #S := by
      rw [hQ, Fintype.card_piFinset, ← Fintype.card_coe S, ← card_univ]
      exact prod_le_pow_card _ _ _ fun l _ => hB l.val
    exact_mod_cast h
  have hT : #T ≤ B * #S :=
    (card_biUnion_le_card_mul S fib B fun l _ => hB l).trans (le_of_eq (mul_comm _ _))
  -- every cover contains the image of a choice
  have hch : ∀ Υ ∈ C, ∃ g ∈ Q, univ.image g ⊆ Υ := by
    intro Υ hΥ
    have h : ∀ l : S, ∃ y, y ∈ Υ ∧ l.val ∈ par y := fun l => by
      simpa using (mem_filter.mp hΥ).2.1 l.property
    choose g hg using h
    exact ⟨g, Fintype.mem_piFinset.mpr fun l => mem_filter.mpr ⟨mem_univ _, (hg l).2⟩,
      image_subset_iff.mpr fun l _ => (hg l).1⟩
  have hCT : ∀ Υ ∈ C, Υ ⊆ T := fun Υ hΥ y hy => by
    obtain ⟨l, hl⟩ := (mem_filter.mp hΥ).2.2 y hy
    exact mem_biUnion.mpr ⟨l, (mem_inter.mp hl).2, mem_filter.mpr ⟨mem_univ _, (mem_inter.mp hl).1⟩⟩
  choose g hgQ hgΥ using hch
  rw [← sum_attach]
  calc ∑ Υ ∈ C.attach, x ^ #Υ.val
      ≤ ∑ p ∈ Q ×ˢ T.powerset, x ^ #(univ.image p.1) * x ^ #p.2 := by
        refine sum_le_sum_of_injOn
          (fun Υ => (g Υ.val Υ.property, Υ.val \ univ.image (g Υ.val Υ.property))) ?_ ?_ ?_
          fun _ _ _ => by positivity
        · rintro ⟨Υ₁, h₁⟩ - ⟨Υ₂, h₂⟩ - he
          obtain ⟨hg, hd⟩ := Prod.mk.inj he
          refine Subtype.ext ?_
          calc Υ₁ = Υ₁ \ univ.image (g Υ₁ h₁) ∪ univ.image (g Υ₁ h₁) :=
                (sdiff_union_of_subset (hgΥ Υ₁ h₁)).symm
            _ = Υ₂ \ univ.image (g Υ₂ h₂) ∪ univ.image (g Υ₂ h₂) := by
                simp only at hg hd
                rw [hd, hg]
            _ = Υ₂ := sdiff_union_of_subset (hgΥ Υ₂ h₂)
        · intro p hp
          obtain ⟨⟨Υ, hΥ⟩, -, rfl⟩ := mem_image.mp hp
          exact mem_product.mpr ⟨hgQ Υ hΥ, mem_powerset.mpr (sdiff_subset.trans (hCT Υ hΥ))⟩
        · rintro ⟨Υ, hΥ⟩ -
          rw [← pow_add, add_comm, card_sdiff_add_card_eq_card (hgΥ Υ hΥ)]
    _ = (∑ g ∈ Q, x ^ #(univ.image g)) * ∑ Υ ∈ T.powerset, x ^ #Υ := by
        rw [sum_product, sum_mul_sum]
    _ ≤ (B ^ #S * Real.sqrt x ^ #S) * (1 + x) ^ (B * #S) := by
        refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => by positivity) (by positivity)
        · refine (sum_le_card_nsmul _ _ _ himg).trans ?_
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hQ (by positivity)
        · have h := sum_pow_mul_eq_add_pow x 1 T
          simp only [one_pow, mul_one] at h
          rw [h, add_comm]
          exact pow_le_pow_right₀ (by linarith) hT
    _ = (B * Real.sqrt x * (1 + x) ^ B) ^ #S := by rw [mul_pow, mul_pow, pow_mul]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma 15.7 for a spread refinement** (Gottesman, Sections 15.2.2 and 16.3 with Claim 15.8).
Let the fault-path operators `W` be locally bounded with the uniform rate `q`, `2 q ≤ 1`, let
every location have at most two parents and every parent at most `B` locations. The sum of `W`
over the fault paths whose parents contain `S` has norm at most `spreadRate B q ^ |S|`. -/
theorem norm_sum_superset_parents_le [Fintype LocM] [DecidableEq LocM]
    (par : LocM → Finset LocN) {B : ℕ}
    (hB : ∀ l, #(univ.filter fun x => l ∈ par x) ≤ B) (h2 : ∀ x, #(par x) ≤ 2)
    {W : Finset LocM → E} {q : ℝ} (hq : 0 ≤ q) (hq1 : 2 * q ≤ 1)
    (hW : IsLocallyBounded W fun _ => q) (S : Finset LocN) :
    ‖∑ Φ with S ⊆ Φ.biUnion par, W Φ‖ ≤ spreadRate B q ^ #S := by
  have hrep := AmplitudeRep.hasRep_of_pivot hq
    (fun Φ : Finset LocM => if S ⊆ Φ.biUnion par then (1 : ℝ) else 0)
    (fun Φ => by split_ifs <;> simp)
    (fun Υ => S ⊆ Υ.biUnion par ∧ ∀ y ∈ Υ, (par y ∩ S).Nonempty) fun Υ hΥ => by
      rcases not_and_or.mp hΥ with h | h
      · exact Or.inl fun Ξ hΞ =>
          ite_eq_right fun hS => h (hS.trans (biUnion_subset_biUnion_of_subset_left _ hΞ))
      · obtain ⟨y, hy, hyS⟩ := not_forall₂.mp h
        rw [not_nonempty_iff_eq_empty] at hyS
        refine Or.inr ⟨y, hy, fun Ξ _ => ?_⟩
        have hiff : S ⊆ (insert y Ξ).biUnion par ↔ S ⊆ Ξ.biUnion par := by
          rw [biUnion_insert]
          refine ⟨fun hS l hl => ?_, fun hS => hS.trans subset_union_right⟩
          rcases mem_union.mp (hS hl) with h' | h'
          · exact absurd (mem_inter.mpr ⟨h', hl⟩) (by rw [hyS]; exact notMem_empty l)
          · exact h'
        simp only [hiff]
  have hsum : ∑ Φ, (if S ⊆ Φ.biUnion par then (1 : ℝ) else 0) • W Φ =
      ∑ Φ with S ⊆ Φ.biUnion par, W Φ := by
    rw [sum_filter]
    exact sum_congr rfl fun Φ _ => by split_ifs <;> simp
  rw [← hsum]
  refine (AmplitudeRep.norm_sum_smul_le hW hrep).trans ?_
  exact sum_cover_le par hB h2 (by positivity) hq1 S

/-- **The fault-path operators of the parents are locally bounded** with the rate
`spreadRate B q`: the operators `∑_{parents Φ = Ψ} W_Φ` of a spread refinement. -/
theorem isLocallyBounded_parents [Fintype LocM] [DecidableEq LocM] [Fintype LocN]
    (par : LocM → Finset LocN) {B : ℕ}
    (hB : ∀ l, #(univ.filter fun x => l ∈ par x) ≤ B) (h2 : ∀ x, #(par x) ≤ 2)
    {W : Finset LocM → E} {q : ℝ} (hq : 0 ≤ q) (hq1 : 2 * q ≤ 1)
    (hW : IsLocallyBounded W fun _ => q) :
    IsLocallyBounded
      (NonMarkovianLevel.levelWeight (fun Φ : Finset LocM => Φ.biUnion par) (AddMonoidHom.id E) W)
      fun _ => spreadRate B q :=
  NonMarkovianLevel.isLocallyBounded_levelWeight _ (fun _ => le_rfl) fun S => by
    rw [prod_const]
    exact norm_sum_superset_parents_le par hB h2 hq hq1 hW S

end LineCP
