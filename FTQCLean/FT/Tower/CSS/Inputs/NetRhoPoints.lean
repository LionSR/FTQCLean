/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.States.PairGateState
import FTQCLean.FT.Gadget.LogicalCircuits.PhaseTeleport
import FTQCLean.FT.Tower.CSS.Inputs.Density

/-!
# The phase-point coefficients of a state encoded by two networks

In Gottesman's construction (`arXiv:1310.2984v3`, Section 6, lines 441–449) a logical gate is
applied by teleportation through an encoded ancilla, prepared by a logical circuit followed by
the encoding networks; the ancilla `netRho D₀ V I σ` of
`FTQCLean/FT/Tower/CSS/States/EncGateState.lean` is the logical state `σ` on the logical pivots `I`,
encoded by the network of a pivot basis of `V` and then permuted by the network of a pivot basis
`D₀` of a second code `W`.

This file computes the phase-point coefficients of such a state and reads its points back as
logical points. The coefficient of `netRho D₀ V I σ` at `(x, z)` is that of the encoded state
`encRho V I σ` at the image of `(x, z)` under the networks of `D₀` (`ppCoef_netRho`), hence linear
in the coefficients of `σ` (`netRho_ppCoef_expand`). When the two pivot bases split the pivots
(`NetSplit`), every point in the support of the encoded phase-point operator `A(a, b)` has the
logical coordinates `(a, b)` (`NetSplit.netCoord_eq_of_ppCoef_ppoB_ne_zero`): the `X` coordinates
of the image of `x` under the network of `D₀` on the logical pivots, and the pairings of `z` with
the basis vectors of `D` at the logical pivots (`netCoord`). So summing a weight of the logical
coordinates against the coefficients of a tensor product of such states is the signed
combination, with the products of the coefficients of the logical states, of the weight at the
logical points (`NetSplit.sum_ppCoef_sigmaTensor_netRho_mul`), and likewise for the signed
pushforward of the coefficients (`NetSplit.ppPush_sigmaTensor_netRho`).

## Main definitions

* `FTQCLean.Tower.netCoord`: the logical coordinates of a point.

## Main statements

* `FTQCLean.Tower.ppCoef_netRho`, `FTQCLean.Tower.netRho_ppCoef_expand`.
* `FTQCLean.Tower.NetSplit.netCoord_eq_of_ppCoef_ppoB_ne_zero`.
* `FTQCLean.Tower.NetSplit.sum_ppCoef_sigmaTensor_netRho_mul`,
  `FTQCLean.Tower.NetSplit.ppPush_sigmaTensor_netRho`.
* `CSSInput.trace_sigmaTensor`, `CSSInput.fiberWeight_ppPush`.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport

namespace CSSInput

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

/-- **The trace of a tensor product** is the product of the traces. -/
theorem trace_sigmaTensor (ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) :
    trace (sigmaTensor ρ) = ∏ i, trace (ρ i) := by
  simp only [Matrix.trace, Matrix.diag_apply, sigmaTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => F2) _ _ fun _ => rfl

end Sigma

/-- **Pushing the signed pushforward forward**: the pushforward along `f` of the signed
pushforward of the coefficients along `g` is the signed pushforward along `f ∘ g`. -/
theorem fiberWeight_ppPush {O : Type} [Fintype O] [DecidableEq O] {α β : Type} [Fintype α]
    [DecidableEq α] [DecidableEq β] (ρ : Matrix (O → F2) (O → F2) ℂ)
    (g : (O → Bool) → (O → Bool) → α) (f : α → β) :
    fiberWeight f (ppPush ρ g) = ppPush ρ fun x z => f (g x z) := by
  funext y
  simp only [fiberWeight, ppPush, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

end CSSInput

namespace FTQCLean.Tower

variable {R : Type} [Fintype R] [DecidableEq R] {V W : LinearCode F2 R} {I : Finset R}

/-- **The coefficients of a state encoded by two networks** are those of the encoded state
`encRho V I σ` at the image of the point under the networks of `D₀`: `encX` on the `X` part and
`encZ` on the `Z` part. -/
theorem ppCoef_netRho (D₀ : PivotBasis W) (V : LinearCode F2 R) (I : Finset R)
    (σ : Matrix (I → F2) (I → F2) ℂ) (x z : R → Bool) :
    ppCoef (netRho D₀ V I σ) x z =
      ppCoef (encRho V I σ) (ofF (D₀.encX (toF x))) (ofF (D₀.encZ (toF z))) := by
  unfold ppCoef
  simp only [netRho_apply, toF_ofF]
  refine congrArg (((2 : ℂ) ^ Fintype.card R)⁻¹ * ·) ?_
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ (CSSStateVec.encX_encX D₀)) _ _
    fun u => ?_
  have e : toF z ⬝ᵥ (u + toF x) = D₀.encZ (toF z) ⬝ᵥ (D₀.encX u + D₀.encX (toF x)) := by
    rw [dotProduct_comm (D₀.encZ _), PivotBasis.dotProduct_encZ,
      ← SingleShotBlocks.BlockCSS.encX_add, CSSStateVec.encX_encX, dotProduct_comm]
  exact congrArg (fun t => encRho V I σ (D₀.encX u) (D₀.encX (toF x)) * F2.sign ℂ t) e

/-- **The coefficients are linear in the logical state**: the coefficients of `netRho D₀ V I σ`
are the combination, with the coefficients of `σ`, of those of the encoded phase-point
operators. -/
theorem netRho_ppCoef_expand (D₀ : PivotBasis W) (V : LinearCode F2 R) (I : Finset R)
    (σ : Matrix (I → F2) (I → F2) ℂ) (x z : R → Bool) :
    ppCoef (netRho D₀ V I σ) x z =
      ∑ a : I → Bool, ∑ b : I → Bool, ppCoef σ a b * ppCoef (netRho D₀ V I (ppoB a b)) x z := by
  simp only [ppCoef_netRho]
  exact encRho_ppCoef_expand V I σ _ _

/-- **The logical coordinates of a point** `(x, z)`: on a logical pivot `p`, the `X` coordinate
of the image of `x` under the network of `D₀`, and the pairing of `z` with the basis vector of
`D` at `p`. -/
def netCoord (D : PivotBasis V) (D₀ : PivotBasis W) (I : Finset R) (x z : R → Bool) :
    Symp I F2 :=
  Symp.mk (fun p : I => D₀.encX (toF x) p) fun p : I => toF z ⬝ᵥ D.vec p

/-- **The coefficients of an encoded phase-point operator sum to one.** -/
theorem sum_ppCoef_netRho_ppoB (D₀ : PivotBasis W) {D : PivotBasis V} (hI : I ⊆ D.piv)
    (a b : I → Bool) : ∑ x, ∑ z, ppCoef (netRho D₀ V I (ppoB a b)) x z = 1 := by
  rw [← trace_eq_sum_ppCoef, trace_netRho D₀ V I hI, trace_eq_sum_ppCoef,
    Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun z _ => by
      simp [ppCoef_ppoB, Ne.symm hx]) (by simp),
    Finset.sum_eq_single b (fun z _ hz => by simp [ppCoef_ppoB, Ne.symm hz]) (by simp)]
  simp [ppCoef_ppoB]

namespace NetSplit

variable {D : PivotBasis V} {D₀ : PivotBasis W} (h : NetSplit D D₀ I)
include h

/-- **The support of an encoded phase-point operator lies over its logical point**: when the
pivot bases split the pivots, every point with a nonzero coefficient in
`netRho D₀ V I A(a, b)` has the logical coordinates `(a, b)`. -/
theorem netCoord_eq_of_ppCoef_ppoB_ne_zero {a b : I → Bool} {x z : R → Bool}
    (hc : ppCoef (netRho D₀ V I (ppoB a b)) x z ≠ 0) : netCoord D D₀ I x z = bpt a b := by
  classical
  rw [ppCoef_netRho, ppCoef_encRho_ppoB] at hc
  simp only [toF_ofF] at hc
  obtain ⟨-, hxa, hzb⟩ := (ite_ne_right_iff.1 hc).1
  refine Symp.ext_xz hxa (funext fun p => ?_)
  have hfix : D₀.encX (D.vec p) = D.vec p := encX_eq_self D₀ fun q hq => by
    rw [D.vec_piv p (h.sub p.property) q (h.piv0 hq),
      ite_eq_right fun e : q = (p : R) => h.disj p p.property (e ▸ hq)]
  have hz : toF z ⬝ᵥ D.vec p = D₀.encZ (toF z) ⬝ᵥ D.vec p := by
    rw [dotProduct_comm (D₀.encZ _), PivotBasis.dotProduct_encZ, hfix, dotProduct_comm]
  have h0 := LinearCode.mem_dual.1 hzb _ (D.vec_mem p (h.sub p.property))
  have hres : (fun q : I => D.vec p q) = Pi.single p 1 := by
    funext q
    rw [D.vec_piv p (h.sub p.property) q (h.sub q.property), Pi.single_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  rw [dotProduct_comm, add_dotProduct, extIn_dotProduct, hres, dotProduct_single, mul_one] at h0
  simp only [netCoord, bpt, Symp.z_mk]
  rw [hz]
  exact (add_eq_zero_iff_eq_neg.1 h0).trans (CharTwo.neg_eq _)

/-- **Feeding states encoded by two networks**: summing a weight `G` of the logical coordinates
against the coefficients of a tensor product of the states `netRho D₀ V I (σ c)` is the
combination, with the products of the coefficients of the logical states, of the weight at the
logical points. -/
theorem sum_ppCoef_sigmaTensor_netRho_mul {N : Type} [Fintype N] [DecidableEq N]
    (σ : N → Matrix (I → F2) (I → F2) ℂ) (G : (N → Symp I F2) → ℂ) :
    ∑ x, ∑ z, ppCoef (sigmaTensor fun c : N => netRho D₀ V I (σ c)) x z *
        G (fun c => netCoord D D₀ I (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) =
      ∑ a : N → I → Bool, ∑ b : N → I → Bool,
        (∏ c, ppCoef (σ c) (a c) (b c)) * G fun c => bpt (a c) (b c) := by
  have hc : ∀ x z : (Σ _ : N, R) → Bool,
      ppCoef (sigmaTensor fun c : N => netRho D₀ V I (σ c)) x z =
        ∑ a : N → I → Bool, ∑ b : N → I → Bool, (∏ c, ppCoef (σ c) (a c) (b c)) *
          ppCoef (sigmaTensor fun c : N => netRho D₀ V I (ppoB (a c) (b c))) x z := by
    intro x z
    rw [ppCoef_sigmaTensor]
    simp only [netRho_ppCoef_expand D₀ V I (σ _)]
    rw [Fintype.prod_sum]
    simp only [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ppCoef_sigmaTensor, Finset.prod_mul_distrib]
  have hpt : ∀ a b : N → I → Bool, ∑ x, ∑ z,
      ppCoef (sigmaTensor fun c : N => netRho D₀ V I (ppoB (a c) (b c))) x z *
        G (fun c => netCoord D D₀ I (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) =
        G fun c => bpt (a c) (b c) := by
    intro a b
    have e : ∀ x z : (Σ _ : N, R) → Bool,
        ppCoef (sigmaTensor fun c : N => netRho D₀ V I (ppoB (a c) (b c))) x z *
          G (fun c => netCoord D D₀ I (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) =
        ppCoef (sigmaTensor fun c : N => netRho D₀ V I (ppoB (a c) (b c))) x z *
          G fun c => bpt (a c) (b c) := by
      intro x z
      by_cases h0 : ppCoef (sigmaTensor fun c : N => netRho D₀ V I (ppoB (a c) (b c))) x z = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [ppCoef_sigmaTensor] at h0
        have hne := Finset.prod_ne_zero_iff.1 h0
        have hG : (fun c => netCoord D D₀ I (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) =
            fun c => bpt (a c) (b c) :=
          funext fun c => h.netCoord_eq_of_ppCoef_ppoB_ne_zero (hne c (mem_univ c))
        rw [hG]
    simp only [e, ← Finset.sum_mul]
    rw [← trace_eq_sum_ppCoef, trace_sigmaTensor, Finset.prod_eq_one fun c _ => ?_, one_mul]
    rw [trace_eq_sum_ppCoef]
    exact sum_ppCoef_netRho_ppoB D₀ h.sub (a c) (b c)
  simp only [hc, Finset.sum_mul, ← hpt, Finset.mul_sum, mul_assoc]
  calc _ = ∑ x : (Σ _ : N, R) → Bool, ∑ a : N → I → Bool, ∑ b : N → I → Bool,
        ∑ z : (Σ _ : N, R) → Bool, (∏ c, ppCoef (σ c) (a c) (b c)) *
          (ppCoef (sigmaTensor fun c : N => netRho D₀ V I (ppoB (a c) (b c))) x z *
            G (fun c => netCoord D D₀ I (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩)) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : N → I → Bool, ∑ x : (Σ _ : N, R) → Bool, ∑ b : N → I → Bool,
        ∑ z : (Σ _ : N, R) → Bool, (∏ c, ppCoef (σ c) (a c) (b c)) *
          (ppCoef (sigmaTensor fun c : N => netRho D₀ V I (ppoB (a c) (b c))) x z *
            G (fun c => netCoord D D₀ I (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩)) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- **The signed pushforward of states encoded by two networks**: pushing the coefficients of a
tensor product of the states `netRho D₀ V I (σ c)` forward along a map `g` of the logical
coordinates is the real part of the combination, with the products of the coefficients of the
logical states, of the indicators of the logical points sent to `o`. -/
theorem ppPush_sigmaTensor_netRho {N : Type} [Fintype N] [DecidableEq N]
    (σ : N → Matrix (I → F2) (I → F2) ℂ) {α : Type} [DecidableEq α]
    (g : (N → Symp I F2) → α) (o : α) :
    ppPush (sigmaTensor fun c : N => netRho D₀ V I (σ c))
        (fun x z => g fun c => netCoord D D₀ I (fun q => x ⟨c, q⟩) fun q => z ⟨c, q⟩) o =
      (∑ a : N → I → Bool, ∑ b : N → I → Bool, (∏ c, ppCoef (σ c) (a c) (b c)) *
        if g (fun c => bpt (a c) (b c)) = o then 1 else 0).re := by
  rw [← h.sum_ppCoef_sigmaTensor_netRho_mul σ fun Γ => if g Γ = o then 1 else 0, ppPush]
  simp only [mul_ite, mul_one, mul_zero]

end NetSplit

end FTQCLean.Tower
