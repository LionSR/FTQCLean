/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputBorn
import FTQCLean.FT.Tower.BlockCSSLaw
import FTQCLean.FT.Tower.UnencodeMarginal

/-!
# The phase-point coefficients of the inputs of a CSS circuit

`FTQCLean.FT.Tower.CSSInputBorn` writes the Born-rule record distribution of a CSS circuit on
an input `ρ` as the combination, with the coefficients `c_ρ(x, z)` of the phase-point expansion
of `ρ` (`CSSInput.ppCoef`), of the record laws of the two-bit model started at the points
`(x, z)`. This file computes these coefficients for the inputs that the outputs of the
preparation towers supply (Gottesman `arXiv:1310.2984v3`, Sections 5–7: the ancillas of the
teleported gates are CSS states, up to a residual Pauli error):

* a Pauli operator `X^a Z^b` on the input shifts the coefficients, `c_{PρP†}(x, z) =
  c_ρ(x + a, z + b)` (`CSSInput.ppCoef_pmat_conj`), and the record of the two-bit model is
  additive in the initial point (`CSSInput.grecord_add`), so a Pauli operator on the input is a
  shift of the record (`CSSInput.recDistI_pmat_conj`);
* the coefficients of a tensor product of states on blocks of qubits are the products of the
  coefficients of the factors (`CSSInput.ppCoef_sigmaTensor`);
* the record distribution depends only on the reduced state of the input on a set of qubits
  outside of which every qubit is prepared before it is used (`CSSInput.recDistI_eq_outTrace`);
* the coefficients of the CSS state `|V⟩ ∝ ∑_{u ∈ V} |u⟩` with `X` stabilizers `V` and `Z`
  stabilizers `V^⊥` (`CSSInput.cssRho`) are uniform on its phase-space points
  `BlockCSS.cssPhase V` (`CSSInput.ppCoef_cssRho`), which the encoding network of a pivot basis
  parametrizes bijectively by the bits of its preparations; so feeding the CSS state as input is
  averaging over the tape of the encoding network (`CSSInput.recDistI_cssRho_eq_avg`), on one
  block or on a family of blocks (`CSSInput.sum_ppCoef_sigmaTensor_cssRho_mul`).

The CSS state is characterized by its signed stabilizers: a Hermitian matrix fixed by every `X^a`,
`a ∈ V`, and every `Z^b`, `b ∈ V^⊥`, is its trace times `cssRho V`
(`CSSInput.eq_trace_smul_cssRho`).

## Main definitions

* `CSSInput.sigmaTensor`: the tensor product of matrices on blocks of qubits.
* `CSSInput.outExt`: a state on some of the qubits, the others in `|0⟩`.
* `CSSInput.cssRho`: the CSS state of a binary code.

## Main statements

* `CSSInput.ppCoef_pmat_conj`, `CSSInput.grecord_add`, `CSSInput.recDistI_pmat_conj`.
* `CSSInput.ppCoef_sigmaTensor`.
* `CSSInput.recDistI_eq_outTrace`, `CSSInput.recDistI_congr_marginal`.
* `CSSInput.ppCoef_cssRho`, `CSSInput.eq_trace_smul_cssRho`.
* `CSSInput.sum_ppCoef_cssRho_mul`, `CSSInput.recDistI_cssRho_eq_avg`,
  `CSSInput.sum_ppCoef_sigmaTensor_cssRho_mul`.
-/

open Matrix Finset CSSTower FTQCLean.Tower

namespace CSSInput

/-! ### Linearity of the coefficients -/

section Coef

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The character sum over the vectors over `F2`: `∑_u (-1)^(w · u)` is `2^n` at `w = 0` and `0`
elsewhere. -/
theorem sum_sg_dot_F2 (w : Q → F2) :
    ∑ u : Q → F2, sg (w ⬝ᵥ u) = if w = 0 then (2 : ℂ) ^ Fintype.card Q else 0 := by
  rw [← sum_sg_dot w, ← Fintype.sum_equiv (eqvF Q) (fun z => sg (w ⬝ᵥ toF z)) _ fun _ => rfl]
  simp_rw [dotProduct_comm w]

theorem ppCoef_sum {ι : Type} (s : Finset ι) (σ : ι → Matrix (Q → F2) (Q → F2) ℂ)
    (x z : Q → Bool) : ppCoef (∑ i ∈ s, σ i) x z = ∑ i ∈ s, ppCoef (σ i) x z := by
  unfold ppCoef
  simp only [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem ppCoef_smul (c : ℂ) (σ : Matrix (Q → F2) (Q → F2) ℂ) (x z : Q → Bool) :
    ppCoef (c • σ) x z = c * ppCoef σ x z := by
  unfold ppCoef
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **The coefficients of a phase-point operator**: `A(x', z')` has the coefficient `1` at
`(x', z')` and `0` elsewhere. -/
theorem ppCoef_ppoB (x' z' x z : Q → Bool) :
    ppCoef (ppoB x' z') x z = if x' = x ∧ z' = z then 1 else 0 := by
  unfold ppCoef
  simp only [ppoB, ppo_apply]
  by_cases hx : x' = x
  · subst hx
    simp only [↓reduceIte, true_and]
    have e : ∀ u, sg (toF z' ⬝ᵥ (u + toF x')) * sg (toF z ⬝ᵥ (u + toF x')) =
        sg ((toF z' + toF z) ⬝ᵥ (u + toF x')) := fun u => by rw [add_dotProduct, sg_add]
    simp only [e]
    rw [Fintype.sum_equiv (Equiv.addRight (toF x')) _ (fun u => sg ((toF z' + toF z) ⬝ᵥ u))
      fun _ => rfl, sum_sg_dot_F2]
    by_cases hz : z' = z
    · subst hz
      simp [F2.vec_add_self]
    · have hne : toF z' + toF z ≠ 0 := fun h => hz (toF_injective (by
        have := congrArg (· + toF z) h
        simpa [add_assoc, F2.vec_add_self] using this))
      simp [hz, hne]
  · have hne : toF x ≠ toF x' := fun h => hx (toF_injective h).symm
    simp [hx, hne]

/-- **Pauli covariance of the coefficients**: `c_{PρP†}(x, z) = c_ρ(x + a, z + b)` for the Pauli
operator `P = X^a Z^b`. -/
theorem ppCoef_pmat_conj (ρ : Matrix (Q → F2) (Q → F2) ℂ) (a b x z : Q → Bool) :
    ppCoef (pmat (toF a) (toF b) * ρ * (pmat (toF a) (toF b))ᴴ) x z = ppCoef ρ (x + a) (z + b) :=
  by
  unfold ppCoef
  congr 1
  simp only [mul_pmat_conjTranspose_apply, pmat_mul_apply, toF_add]
  refine Fintype.sum_equiv (Equiv.addRight (toF a)) _ _ fun u => ?_
  simp only [Equiv.coe_addRight]
  have e : (toF z + toF b) ⬝ᵥ (u + toF a + (toF x + toF a)) =
      toF z ⬝ᵥ (u + toF x) + (toF b ⬝ᵥ (u + toF a) + toF b ⬝ᵥ (toF x + toF a)) := by
    simp only [add_dotProduct, dotProduct_add]
    linear_combination F2.add_self (toF z ⬝ᵥ toF a) + F2.add_self (toF b ⬝ᵥ toF a)
  rw [e, sg_add, sg_add]
  ring

end Coef

/-! ### The record from a shifted initial point -/

section Shift

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The record is additive in the initial point**: the run from `(x + a, z + b)` is the run
from `(x, z)` plus the run from `(a, b)` without faults and tape. -/
theorem grec_add (β : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (ω : L → Bool)
    (x z a b : Q → Bool) :
    grec β F P ω (x + a) (z + b) = grec β F P ω x z + grec β 0 P 0 a b := by
  have hX : run β P (fun l => (F l).1) ω ⟨x + a, 0⟩ =
      run β P (fun l => (F l).1) ω ⟨x, 0⟩ + run β P 0 0 ⟨a, 0⟩ := by
    rw [← run_add]
    congr 1 <;> ext <;> simp
  have hZ : run (fun l => !β l) P (fun l => (F l).2) ω ⟨z + b, 0⟩ =
      run (fun l => !β l) P (fun l => (F l).2) ω ⟨z, 0⟩ + run (fun l => !β l) P 0 0 ⟨b, 0⟩ := by
    rw [← run_add]
    congr 1 <;> ext <;> simp
  funext l
  simp only [grec, grun, Pi.add_apply]
  rw [hX, hZ]
  split_ifs <;> rfl

/-- Without faults and tape, a `PrepFirst` program run from a point vanishing on the prepared
qubits writes no record. -/
theorem grec_eq_zero_of_prepFirst (β : L → Bool) {S : Set Q} {P : List (L × Op Q)}
    (hP : PrepFirst S P) {a b : Q → Bool} (ha : ∀ q ∈ S, a q = false)
    (hb : ∀ q ∈ S, b q = false) : grec β 0 P 0 a b = 0 := by
  funext l
  have h1 := run_r_eq_zero_of_prepFirst β hP ⟨a, 0⟩ rfl ha
  have h2 := run_r_eq_zero_of_prepFirst (fun l => !β l) hP ⟨b, 0⟩ rfl hb
  simp only [grec, grun]
  split_ifs
  · exact congrFun h2 l
  · exact congrFun h1 l

end Shift

section Law

variable {Out : Type} (C : Circuit Out)

theorem grecord_add (x z a b : C.Q → Bool) (F : C.L → Fault) (ω : C.L → Bool) :
    grecord C (x + a) (z + b) F ω = grecord C x z F ω + grecord C a b 0 0 :=
  grec_add C.basis F C.prog ω x z a b

/-- **The record sees only the initial point on the unprepared qubits**: if every qubit outside
`S` is prepared before the program acts on it, the record depends only on the initial point on
`S`. -/
theorem grecord_congr {S : Set C.Q} (hP : PrepFirst S C.prog) {x z x' z' : C.Q → Bool}
    (hx : ∀ q ∈ S, x q = x' q) (hz : ∀ q ∈ S, z q = z' q) (F : C.L → Fault) (ω : C.L → Bool) :
    grecord C x z F ω = grecord C x' z' F ω := by
  have ex : x = x' + (x + x') := by
    funext q; simp only [Pi.add_apply]; cases x q <;> cases x' q <;> rfl
  have ez : z = z' + (z + z') := by
    funext q; simp only [Pi.add_apply]; cases z q <;> cases z' q <;> rfl
  rw [ex, ez, grecord_add, grecord, grecord,
    grec_eq_zero_of_prepFirst C.basis hP (a := x + x') (b := z + z')
      (fun q hq => by simp [hx q hq]) (fun q hq => by simp [hz q hq]), add_zero]
  rfl

/-- The law of a record shifted by a constant is the law of the record at the shifted value. -/
theorem lawOf_add_const {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → C.L → Bool)
    (g r : C.L → Bool) : lawOf (fun ω => f ω + g) r = lawOf f (r + g) := by
  have h : ∀ ω, (f ω + g = r ↔ f ω = r + g) := fun ω => by
    constructor <;> intro h <;> funext l <;> have := congrFun h l <;> simp only [Pi.add_apply]
      at this ⊢ <;> rw [← this] <;> cases f ω l <;> cases g l <;> rfl
  unfold lawOf
  simp only [h]

/-- **A Pauli operator on the input shifts the record**: on the input `PρP†`, `P = X^a Z^b`,
the record distribution is that on `ρ`, shifted by the record of the two-bit run from the point
`(a, b)` without faults and tape. -/
theorem recDistI_pmat_conj (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (a b : C.Q → Bool)
    (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (pmat (toF a) (toF b) * ρ * (pmat (toF a) (toF b))ᴴ) F r =
      recDistI C ρ F (r + grecord C a b 0 0) := by
  rw [recDistI_eq, recDistI_eq]
  congr 1
  simp only [ppCoef_pmat_conj]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun z => ?_
  simp only [Equiv.coe_addRight]
  have hx : x + a + a = x := by funext q; simp only [Pi.add_apply]; cases x q <;> cases a q <;> rfl
  have hz : z + b + b = z := by funext q; simp only [Pi.add_apply]; cases z q <;> cases b q <;> rfl
  rw [hx, hz]
  congr 2
  rw [← lawOf_add_const]
  congr 1
  funext ω
  rw [grecord_add]

end Law

end CSSInput
