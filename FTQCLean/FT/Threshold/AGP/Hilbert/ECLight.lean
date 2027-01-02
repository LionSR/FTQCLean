/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECDecoded

/-!
# Error correction of a Steane block against one fault, in Hamming data

For the Steane code the conditions of `MemTower.IsSyndromeOp.isECb` at `t = 1` are conditions
on the classical Hamming syndromes of the `X` and `Z` parts of two Pauli operators of the data
qubits: `P₀`, whose syndrome the gadget reads, and the error `E` left on the data.

A syndrome has a correction of weight at most one exactly when its two Hamming syndromes
`a`, `b` satisfy `a = 0`, `b = 0` or `a = b` (`MemTower.IsLight`): a single-qubit `X`, `Z` or
`Y` error. The logical action of `E` on a syndrome `σ` is trivial when `E` moves a light
operator of syndrome `σ` to a light operator of the output syndrome up to the stabilizer, since
two light operators with the same syndrome differ by an element of the normalizer of weight at
most two, which lies in the stabilizer as the distance is three (Section 3.4.2).

## Main statements

* `MemTower.weight_dec_le_one_iff`, `MemTower.weight_dec_le_zero_iff`: the weight of the
  correction of a syndrome, read off the Hamming syndromes.
* `MemTower.logicalAction_toSymp_eq_zero_of_light`: trivial logical action from light operators.
* `MemTower.IsSyndromeOp.isECb_one`: the ECRP and ECCP at `t = 1` from Hamming data.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4.2 and 5.1, Definitions 10.17 and 10.18.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open Hamming743 Stab

/-! ### Light syndromes -/

section Light

/-- **A pair of Hamming syndromes of a single-qubit error**: the syndromes of the `X` and `Z`
parts of an operator of weight at most one (Section 5.1). -/
def IsLight (a b : Fin 3 → F2) : Prop := a = 0 ∨ b = 0 ∨ a = b

instance (a b : Fin 3 → F2) : Decidable (IsLight a b) := by
  unfold IsLight
  infer_instance

/-- The operator of weight at most one with the Hamming syndromes `a` and `b`. -/
noncomputable def lightP (a b : Fin 3 → F2) : Pauli (Fin 7) := ⟨hamLeader a, hamLeader b, 0⟩

theorem checkMatrix_mulVec_lightP_x (a b : Fin 3 → F2) : checkMatrix *ᵥ (lightP a b).x = a :=
  checkMatrix_mulVec_hamLeader a

theorem checkMatrix_mulVec_lightP_z (a b : Fin 3 → F2) : checkMatrix *ᵥ (lightP a b).z = b :=
  checkMatrix_mulVec_hamLeader b

/-- An operator whose `X` and `Z` parts agree weighs as much as its `X` part. -/
theorem weight_le_of_x_eq_z {P : Pauli (Fin 7)} (h : P.x = P.z) : P.weight ≤ hammingNorm P.x := by
  rw [GenPauli.weight_eq_card_support]
  refine card_le_card fun i hi => ?_
  rcases GenPauli.mem_support.1 hi with hi | hi
  · exact mem_filter.2 ⟨mem_univ _, hi⟩
  · exact mem_filter.2 ⟨mem_univ _, h ▸ hi⟩

theorem weight_lightP_le {a b : Fin 3 → F2} (h : IsLight a b) : (lightP a b).weight ≤ 1 := by
  rcases h with rfl | rfl | rfl
  · refine (weight_le_hammingNorm_add _).trans ?_
    change hammingNorm (hamLeader 0) + hammingNorm (hamLeader b) ≤ 1
    rw [hamLeader_zero, hammingNorm_zero, zero_add]
    exact hammingNorm_hamLeader_le b
  · refine (weight_le_hammingNorm_add _).trans ?_
    change hammingNorm (hamLeader a) + hammingNorm (hamLeader 0) ≤ 1
    rw [hamLeader_zero, hammingNorm_zero, add_zero]
    exact hammingNorm_hamLeader_le a
  · exact (weight_le_of_x_eq_z rfl).trans (hammingNorm_hamLeader_le a)

/-- The two parts of an operator of weight at most one vanish or agree. -/
theorem eq_zero_or_eq_of_weight_le_one {E : Pauli (Fin 7)} (h : E.weight ≤ 1) :
    E.x = 0 ∨ E.z = 0 ∨ E.x = E.z := by
  have hc : E.support.card ≤ 1 := h
  have hs : ∀ i j, (E.x i ≠ 0 ∨ E.z i ≠ 0) → (E.x j ≠ 0 ∨ E.z j ≠ 0) → i = j := fun i j hi hj =>
    Finset.card_le_one.1 hc i (GenPauli.mem_support.2 hi) j (GenPauli.mem_support.2 hj)
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hx, hz, hxz⟩ := hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
  obtain rfl := hs i j (Or.inl hi) (Or.inr hj)
  refine hxz (funext fun k => ?_)
  by_cases hk : k = i
  · subst hk
    rcases F2.eq_zero_or_eq_one (E.x k) with h1 | h1
    · exact absurd h1 hi
    rcases F2.eq_zero_or_eq_one (E.z k) with h2 | h2
    · exact absurd h2 hj
    rw [h1, h2]
  · have h1 : E.x k = 0 := by
      by_contra h'
      exact hk (hs k i (Or.inl h') (Or.inl hi))
    have h2 : E.z k = 0 := by
      by_contra h'
      exact hk (hs k i (Or.inr h') (Or.inl hi))
    rw [h1, h2]

/-- **The correction of a syndrome has weight at most one** exactly when its Hamming syndromes
are those of a single-qubit error. -/
theorem weight_dec_le_one_iff (P : Pauli (Fin 7)) :
    (DepthOne.sFrame.dec (DepthOne.sFrame.syndrome P)).weight ≤ 1 ↔
      IsLight (checkMatrix *ᵥ P.x) (checkMatrix *ᵥ P.z) := by
  rw [StabCode.Frame.weight_dec_le_iff _ DepthOne.sFrame_isMinWeight]
  constructor
  · rintro ⟨E, hE, hs⟩
    obtain ⟨hx, hz⟩ := (syndrome_eq_iff _).1 hs
    rw [← hx, ← hz]
    rcases eq_zero_or_eq_of_weight_le_one hE with h | h | h
    · exact Or.inl (by rw [h, mulVec_zero])
    · exact Or.inr (Or.inl (by rw [h, mulVec_zero]))
    · exact Or.inr (Or.inr (by rw [h]))
  · intro h
    refine ⟨lightP _ _, weight_lightP_le h, (syndrome_eq_iff _).2 ⟨?_, ?_⟩⟩
    · exact checkMatrix_mulVec_lightP_x _ _
    · exact checkMatrix_mulVec_lightP_z _ _

/-- **The correction of a syndrome is trivial** exactly when both Hamming syndromes vanish. -/
theorem weight_dec_le_zero_iff (P : Pauli (Fin 7)) :
    (DepthOne.sFrame.dec (DepthOne.sFrame.syndrome P)).weight ≤ 0 ↔
      checkMatrix *ᵥ P.x = 0 ∧ checkMatrix *ᵥ P.z = 0 := by
  rw [StabCode.Frame.weight_dec_le_iff _ DepthOne.sFrame_isMinWeight]
  constructor
  · rintro ⟨E, hE, hs⟩
    obtain ⟨hx, hz⟩ := (syndrome_eq_iff _).1 hs
    have hx0 : E.x = 0 := hammingNorm_eq_zero.1
      (Nat.le_zero.1 ((GenPauli.hammingNorm_x_le_weight E).trans hE))
    have hz0 : E.z = 0 := hammingNorm_eq_zero.1
      (Nat.le_zero.1 ((hammingNorm_le_weight_z E).trans hE))
    rw [← hx, ← hz, hx0, hz0, mulVec_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hz⟩
    refine ⟨1, by rw [GenPauli.weight_one], (syndrome_eq_iff _).2 ⟨?_, ?_⟩⟩
    · rw [GenPauli.one_x, mulVec_zero, hx]
    · rw [GenPauli.one_z, mulVec_zero, hz]

/-- A Pauli operator whose parts lie in the dual Hamming code is a stabilizer element up to a
phase. -/
theorem toSymp_mem_hat_of_mem_dual {P : Pauli (Fin 7)} (hx : P.x ∈ Hamming743.code.dual)
    (hz : P.z ∈ Hamming743.code.dual) : P.toSymp ∈ Steane713.code.hat := by
  change P.toSymp ∈ Steane713.css.toStabCode.hat
  rw [CSSCode.mem_hat_toStabCode, Steane713.css_C_X, Steane713.css_C_Z]
  exact ⟨hx, hz⟩

/-- The correction of the syndrome of an operator of weight at most one differs from it by a
stabilizer element, up to a phase. -/
theorem toSymp_dec_inv_mul_mem_hat {B : Pauli (Fin 7)} (hB : B.weight ≤ 1) :
    ((DepthOne.sFrame.dec (DepthOne.sFrame.syndrome B))⁻¹ * B).toSymp ∈ Steane713.code.hat := by
  apply Steane713.distGE_code
  · rw [← DepthOne.sFrame.isBasis.isGeneratedBy.syndrome_eq_zero_iff, Pauli.syndrome_mul,
      Pauli.syndrome_inv, DepthOne.sFrame.syndrome_dec]
    funext i
    exact CharTwo.add_self_eq_zero _
  · have h1 := GenPauli.weight_mul_le (DepthOne.sFrame.dec (DepthOne.sFrame.syndrome B))⁻¹ B
    rw [GenPauli.weight_inv] at h1
    have h2 := DepthOne.sFrame_isMinWeight B
    omega

/-- **Trivial logical action from light operators** (Section 3.4.2): if `E` takes an operator
`A` of weight at most one with syndrome `σ` to an operator `A'` of weight at most one with the
output syndrome, up to the stabilizer, then `E` acts on the coset of syndrome `σ` as the
logical identity. -/
theorem logicalAction_toSymp_eq_zero_of_light {E A A' : Pauli (Fin 7)} {σ : κS → F2}
    (hA : A.weight ≤ 1) (hA' : A'.weight ≤ 1) (hσ : DepthOne.sFrame.syndrome A = σ)
    (hσ' : DepthOne.sFrame.syndrome A' = σ + DepthOne.sFrame.syndrome E)
    (hE : (A'⁻¹ * E * A).toSymp ∈ Steane713.code.hat) :
    (DepthOne.sFrame.logicalAction E σ).toSymp = 0 := by
  have h1 := toSymp_dec_inv_mul_mem_hat hA
  have h2 := toSymp_dec_inv_mul_mem_hat hA'
  rw [hσ] at h1
  rw [hσ'] at h2
  have hN : (DepthOne.sFrame.transition E σ : Pauli (Fin 7)).toSymp ∈ Steane713.code.hat := by
    simp only [StabCode.Frame.transition, GenPauli.toSymp_mul, GenPauli.toSymp_inv] at h1 h2 hE ⊢
    have heq : -(DepthOne.sFrame.dec (σ + DepthOne.sFrame.syndrome E)).toSymp + E.toSymp +
        (DepthOne.sFrame.dec σ).toSymp = (-A'.toSymp + E.toSymp + A.toSymp) +
        (-(DepthOne.sFrame.dec (σ + DepthOne.sFrame.syndrome E)).toSymp + A'.toSymp) -
        (-(DepthOne.sFrame.dec σ).toSymp + A.toSymp) := by
      abel
    rw [heq]
    exact sub_mem (add_mem hE h2) h1
  have hS := StabCode.toSymp_mem_hat
    (DepthOne.sFrame.toHom_logicalHom_inv_mul_mem (DepthOne.sFrame.transition E σ))
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv] at hS
  rw [StabCode.Frame.logicalAction, ← DepthOne.sFrame.toSymp_toHom_mem_hat_iff]
  set a := (DepthOne.sFrame.toHom (DepthOne.sFrame.logicalHom
    (DepthOne.sFrame.transition E σ))).toSymp
  have heq : a = (DepthOne.sFrame.transition E σ : Pauli (Fin 7)).toSymp -
      (-a + (DepthOne.sFrame.transition E σ : Pauli (Fin 7)).toSymp) := by
    abel
  rw [heq]
  exact sub_mem hN hS

end Light

/-! ### ECRP and ECCP at `t = 1` -/

section One

variable {X : Type} [Fintype X] [DecidableEq X] {K : Matrix (Fin 7 ⊕ X → F2) (Fin 7 ⊕ X → F2) ℂ}
  {P₀ : Pauli (Fin 7)}

/-- **ECRP and ECCP of an error-correction branch against one fault, in Hamming data**
(Definitions 10.17 and 10.18 at `t = 1`). Let `K` read the syndrome of `P₀` and let `E` be the
error of the branch, with data part `E_D`. Without faults, `E_D` must have the syndrome of `P₀`
and, when that syndrome is light, must take its light operator into the stabilizer. With one
fault, the syndrome of `P₀ E_D` must be light and, when `P₀` has trivial syndrome, `E_D` must
be its own light operator up to the stabilizer. -/
theorem IsSyndromeOp.isECb_one (h : IsSyndromeOp X K P₀) (E : Pauli (Fin 7 ⊕ X)) (c : ℂ)
    {s : ℕ}
    (h0 : s = 0 → checkMatrix *ᵥ (P₀.x + (dataPart X E).x) = 0 ∧
      checkMatrix *ᵥ (P₀.z + (dataPart X E).z) = 0 ∧
      (IsLight (checkMatrix *ᵥ P₀.x) (checkMatrix *ᵥ P₀.z) →
        (dataPart X E).x + hamLeader (checkMatrix *ᵥ P₀.x) ∈ Hamming743.code.dual ∧
        (dataPart X E).z + hamLeader (checkMatrix *ᵥ P₀.z) ∈ Hamming743.code.dual))
    (h1 : s = 1 → IsLight (checkMatrix *ᵥ (P₀.x + (dataPart X E).x))
        (checkMatrix *ᵥ (P₀.z + (dataPart X E).z)) ∧
      (checkMatrix *ᵥ P₀.x = 0 → checkMatrix *ᵥ P₀.z = 0 →
        hamLeader (checkMatrix *ᵥ (dataPart X E).x) + (dataPart X E).x ∈
          Hamming743.code.dual ∧
        hamLeader (checkMatrix *ᵥ (dataPart X E).z) + (dataPart X E).z ∈
          Hamming743.code.dual)) :
    (sCodeF.padded X).IsECb 1 (c • Pauli.toMatrix E * K) s := by
  set ED := dataPart X E
  have hmul : DepthOne.sFrame.syndrome P₀ + DepthOne.sFrame.syndrome ED =
      DepthOne.sFrame.syndrome (P₀ * ED) := (Pauli.syndrome_mul _ _ _).symm
  refine h.isECb E c (fun hs => ?_) (fun r hr hw => ?_)
  · rw [hmul]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with rfl | rfl
    · obtain ⟨hx, hz, -⟩ := h0 rfl
      exact (weight_dec_le_zero_iff _).2 ⟨hx, hz⟩
    · exact (weight_dec_le_one_iff _).2 (h1 rfl).1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (le_of_add_le_right hr) with rfl | rfl
    · obtain ⟨hx, hz, hl⟩ := h0 rfl
      have hL : IsLight (checkMatrix *ᵥ P₀.x) (checkMatrix *ᵥ P₀.z) :=
        (weight_dec_le_one_iff P₀).1 (hw.trans (by omega))
      obtain ⟨hdx, hdz⟩ := hl hL
      refine logicalAction_toSymp_eq_zero_of_light (weight_lightP_le hL)
        (A' := 1) (by rw [GenPauli.weight_one]; omega)
        ((syndrome_eq_iff _).2 ⟨checkMatrix_mulVec_lightP_x _ _,
          checkMatrix_mulVec_lightP_z _ _⟩) ?_ ?_
      · rw [hmul]
        exact (syndrome_eq_iff _).2 ⟨by rw [GenPauli.one_x, mulVec_zero, GenPauli.mul_x, hx],
          by rw [GenPauli.one_z, mulVec_zero, GenPauli.mul_z, hz]⟩
      · rw [inv_one, one_mul]
        exact toSymp_mem_hat_of_mem_dual hdx hdz
    · have hr0 : r = 0 := by omega
      subst hr0
      obtain ⟨hx, hz⟩ := (weight_dec_le_zero_iff P₀).1 hw
      obtain ⟨hL, hl⟩ := h1 rfl
      obtain ⟨hdx, hdz⟩ := hl hx hz
      rw [mulVec_add, mulVec_add, hx, hz, zero_add, zero_add] at hL
      have hs1 : DepthOne.sFrame.syndrome (1 : Pauli (Fin 7)) = 0 := Pauli.syndrome_one _
      have hσ : DepthOne.sFrame.syndrome P₀ = 0 :=
        ((syndrome_eq_iff _).2 ⟨by rw [hx, GenPauli.one_x, mulVec_zero],
          by rw [hz, GenPauli.one_z, mulVec_zero]⟩).trans hs1
      refine logicalAction_toSymp_eq_zero_of_light (A := 1) (by rw [GenPauli.weight_one]; omega)
        (weight_lightP_le hL) (by rw [hσ]; exact hs1) ?_ ?_
      · rw [hσ, zero_add]
        exact (syndrome_eq_iff _).2 ⟨checkMatrix_mulVec_lightP_x _ _,
          checkMatrix_mulVec_lightP_z _ _⟩
      · rw [mul_one]
        refine toSymp_mem_hat_of_mem_dual ?_ ?_
        · rw [GenPauli.mul_x, Pauli.inv_x]
          exact hdx
        · rw [GenPauli.mul_z, Pauli.inv_z]
          exact hdz

end One

end MemTower

end HilbertMB
