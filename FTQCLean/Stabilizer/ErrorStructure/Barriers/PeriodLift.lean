/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ErrorPeriods
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalDistance
import FTQCLean.Symplectic.DisjointLifts
import FTQCLean.Symplectic.PairingRank

/-!
# Two disjoint lifts of the protected Pauli algebra

A protected logical Pauli of the enlarged seed is a period of the
original syndrome ball. Translating any fixed low-weight error by
each such period gives representatives in the original normalizer.
Take two starting errors from a shortest nontrivial coset of the
enlarged short normalizer. The two families of *corrections* have
disjoint support, so the cross pairing of the lifts agrees with the
form on the protected Paulis. This bounds the protected count by
the number of qubits encoded in the original code.
-/

open Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] {S T : StabCode ι} {e m : ℕ}

/-- A protected pair requires a coset which has no short representative. -/
private theorem exists_long_coset (ht : 0 < T.distanceQubits m) :
    ∃ v, m < weight v ∧ ∀ w, v - w ∈ T.shortNormalizer m → weight v ≤ weight w := by
  let V := T.shortNormalizer m
  have hn : ¬ dual T.hat ≤ V := by
    intro h
    have h' : dual (T.hat ⊔ V) ≤ T.hat := by
      simpa only [dual_dual] using dual_le_dual (h.trans (le_sup_right (a := T.hat)))
    have hi := ebitNum_mono h'
    rw [ebitNum_eq_zero_iff.2 T.isIsotropic_hat] at hi
    exact ht.not_ge hi
  let X := {v : Symp ι F2 // v ∈ dual T.hat ∧ v ∉ V}
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 hn
  let : Nonempty X := ⟨⟨x, hx, hx'⟩⟩
  obtain ⟨v, hv⟩ := Finite.exists_min (fun v : X => weight v.val)
  refine ⟨v.val, lt_of_not_ge (fun h => v.property.2 (mem_shortNormalizer v.property.1 h)),
    fun w hw => hv ⟨w, ?_, ?_⟩⟩
  · simpa using (dual T.hat).sub_mem v.property.1 (T.shortNormalizer_le_dual m hw)
  · exact fun h => v.property.2 (by simpa using V.add_mem hw h)

/-- A period can be cancelled using the difference of two errors.
The initial error can be chosen once for the entire protected space. -/
private theorem lift_at_error (S : StabCode ι) (hm : 2 * e ≤ m)
    {a : Symp ι F2} (ha : weight a ≤ e) :
    let T := S.errorSeed {P | P.weight ≤ e}
    ∃ f : T.protectedPaulis m → dual S.hat, ∀ x,
      ∃ p, weight p ≤ e ∧ a - p ∈ T.shortNormalizer m ∧ (f x).val = x.val + (a - p) := by
  intro T
  have h (x : T.protectedPaulis m) :
      ∃ p, weight p ≤ e ∧ x.val + (a - p) ∈ dual S.hat := by
    have h₁ : x.val ∈ dual T.hat := (mem_protectedPaulis.1 x.property).1
    unfold T at h₁
    rw [hat_errorSeed, dual_dual] at h₁
    obtain ⟨p, hp, hh⟩ := mem_errorPeriods_weight_iff.1 h₁ a ha
    exact ⟨p, hp, by rwa [← add_sub_assoc, add_comm]⟩
  choose p hp hh using h
  refine ⟨fun x => ⟨_, hh x⟩, fun x => ⟨p x, hp x, mem_shortNormalizer ?_ ?_, rfl⟩⟩
  · have hi : dual S.hat ≤ dual T.hat := dual_le_dual (hat_mono (S.errorSeed_le _))
    simpa using (dual T.hat).sub_mem (hi (hh x)) (mem_protectedPaulis.1 x.property).1
  · rw [sub_eq_add_neg]
    apply (weight_add_le _ _).trans
    rw [weight_neg]
    have := hp x
    omega

/-- **No increase past the original logical count.** Here the
weight budget may already be exactly twice the error radius. -/
theorem errorSeed_distanceQubits_le (S : StabCode ι) (hm : 2 * e ≤ m) :
    (S.errorSeed {P | P.weight ≤ e}).distanceQubits m ≤ S.numLogical := by
  let T := S.errorSeed {P | P.weight ≤ e}
  let V := T.shortNormalizer m
  change T.distanceQubits m ≤ _
  by_cases ht : 0 < T.distanceQubits m
  case neg => omega
  obtain ⟨v, hv, hmin⟩ := exists_long_coset ht
  obtain ⟨a, b, ha, hb, hd⟩ := exists_disjoint_lifts
    (show e + e ≤ weight v by omega) hmin
  obtain ⟨f, hf⟩ := S.lift_at_error hm ha
  obtain ⟨g, hg⟩ := S.lift_at_error hm hb
  rw [← S.ebitNum_dual_hat]
  apply ebitNum_le_of_pairing f g
  intro x y
  obtain ⟨p, hp, hp', hx⟩ := hf x
  obtain ⟨q, hq, hq', hy⟩ := hg y
  have hcross (u w : Symp ι F2) (hu : weight u ≤ e) (hw : weight w ≤ e)
      (hu' : a - u ∈ V) (hw' : b - w ∈ V) : form u w = 0 :=
    form_eq_zero_of_disjoint (Finset.disjoint_coe.2 (hd _ _ hu hw hu' hw'))
      (mem_supported_iff.2 (Set.Subset.refl _)) (mem_supported_iff.2 (Set.Subset.refl _))
  have hab : form (a - p) (b - q) = 0 := by
    have h₁ : a - a ∈ V := by simp
    have h₂ : b - b ∈ V := by simp
    simp only [map_sub, LinearMap.sub_apply, hcross _ _ ha hb h₁ h₂,
      hcross _ _ ha hq h₁ hq', hcross _ _ hp hb hp' h₂, hcross _ _ hp hq hp' hq']
    simp
  have hc : form (a - p) y.val = 0 := y.property _ (le_sup_right (b := V) hp')
  have hc' : form x.val (b - q) = 0 := mem_dual'.1 x.property _ (le_sup_right (b := V) hq')
  simp only [hx, hy, map_add, LinearMap.add_apply, hc, hc', hab]
  simp

end StabCode
