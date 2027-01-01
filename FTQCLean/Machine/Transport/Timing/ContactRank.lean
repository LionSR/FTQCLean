/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.BrokenSites
import FTQCLean.Machine.Transport.Network.WireNetwork

/-!
# A charge for a general two-atom operation

The qubit at one endpoint can first cross the cut, interact locally,
and cross back. Thus two bits of log Schmidt rank per crossing suffice
for every two-qubit Kraus operator. For CZ one bit suffices. We allow
arbitrary local operations before, after and between the interactions.
-/

open Finset Matrix ManyBody

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A]
  {a b : A} {ps qs : List (A × A)} {r t : ℕ} {ψ φ χ : (A → F2) → ℂ}

/-- A pathwise resource bound for an ordered list of interacting pairs.
The exponent `r` charges each pair straddling the chosen cut. -/
def ContactRank (r : ℕ) (ps : List (A × A)) (ψ φ : (A → F2) → ℂ) : Prop :=
  ∀ (p : A → Point) (U : Finset Point),
    cutRank (sites p U) φ ≤ 2 ^ (r * crossings (pulseLinks p ps) U) * cutRank (sites p U) ψ

namespace ContactRank

theorem sites_only {j : A → F2} (h : SiteStep j ψ φ) (r : ℕ) : ContactRank r [] ψ φ := by
  intro p U
  simpa [pulseLinks, crossings] using h.contracts (sites p U)

theorem mono (h : ContactRank r ps ψ φ) (hr : r ≤ t) : ContactRank t ps ψ φ := by
  intro p U
  exact (h p U).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ hr)))

theorem append (h : ContactRank r ps ψ φ) (h' : ContactRank r qs φ χ) :
    ContactRank r (ps ++ qs) ψ χ := by
  intro p U
  rw [pulseLinks, List.map_append, crossings_append, Nat.mul_add, Nat.add_comm,
    pow_add, Nat.mul_assoc]
  exact (h' p U).trans (Nat.mul_le_mul_left _ (h p U))

/-- The sharper charge for CZ. -/
theorem cz (hab : a ≠ b) (ψ : (A → F2) → ℂ) :
    ContactRank 1 [(a, b)] ψ (Clifford.cz a b *ᵥ ψ) := by
  intro p U
  rw [one_mul]
  exact Acts.cz p hab U ψ

omit [Fintype A] in
private theorem across [Finite A] {S : Finset A} (hb : b ∉ S)
    (h : cutRank (insert b S) φ ≤ cutRank (insert b S) ψ) :
    cutRank S φ ≤ 2 ^ 2 * cutRank S ψ := by
  have h₁ := cutRank_change φ (insert b S) S
  have h₂ := cutRank_change ψ S (insert b S)
  have he : S \ insert b S = ∅ := by ext; simp; tauto
  simp only [he, insert_sdiff_cancel hb, card_empty, card_singleton, zero_add,
    add_zero, pow_one] at h₁ h₂
  exact (h₁.trans (Nat.mul_le_mul_left 2 (h.trans h₂))).trans_eq (by ring)

/-- Two crossings allow a completely arbitrary two-site branch matrix,
including a joint measurement, with no Clifford or unitary hypothesis. -/
theorem pair {M : Matrix (A → F2) (A → F2) ℂ} (hM : M.IsSupportedOn {a, b})
    (ψ : (A → F2) → ℂ) : ContactRank 2 [(a, b)] ψ (M *ᵥ ψ) := by
  intro p U
  let S := sites p U
  have h (D : Finset A) (hd : ({a, b} : Finset A) ⊆ D ∨ Disjoint {a, b} D) :
      cutRank D (M *ᵥ ψ) ≤ cutRank D ψ :=
    cutRank_mulVec_le_of_mem_supportedOperators hM hd ψ
  simp only [pulseLinks, List.map_singleton, crossings, List.sum_singleton, crosses,
    ← mem_sites]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp only [← show S = sites p U from rfl, ha, hb, iff_self, not_true_eq_false,
      iff_false, false_iff, ite_true, ite_false, Nat.mul_zero, Nat.mul_one, pow_zero, one_mul]
  · exact h S (.inl (by simp [insert_subset_iff, ha, hb]))
  · exact across hb (h (insert b S) (.inl (by simp [insert_subset_iff, ha])))
  · exact across ha (h (insert a S) (.inl (by simp [insert_subset_iff, hb])))
  exact h S (.inr (by simp [ha, hb]))

end ContactRank

/-- A contact layer followed by an instrument with breaks at `j`.
The local choices can be different on every trajectory. -/
def Intervention (r : ℕ) (o : Op A) (j : A → F2) (ψ φ : (A → F2) → ℂ) : Prop :=
  ∃ χ, ContactRank r (matchingPairs o) ψ χ ∧ SiteStep j χ φ

end AtomArray.Transport
