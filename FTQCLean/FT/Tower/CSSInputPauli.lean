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
    rw [Fintype.sum_equiv (Equiv.addRight (toF x')) (fun u => sg ((toF z' + toF z) ⬝ᵥ (u + toF x')))
      (fun u => sg ((toF z' + toF z) ⬝ᵥ u)) fun _ => rfl, sum_sg_dot_F2]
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
    linear_combination F2.add_self (toF z ⬝ᵥ toF a)
  rw [e, sg_add, sg_add]
  ring

end Coef

/-! ### The record from a shifted initial point -/

section Shift

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The record is additive in the initial point**: the run from `(x + a, z + b)` is the run
from `(x, z)` plus the run from `(a, b)` without faults and tape. -/
theorem grec_add (β : L → Bool) (F : L → Fault) (P : List (L × CSSTower.Op Q)) (ω : L → Bool)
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
theorem grec_eq_zero_of_prepFirst (β : L → Bool) {S : Set Q} {P : List (L × CSSTower.Op Q)}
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
      (fun q hq => by rw [Pi.add_apply, hx q hq]; cases x' q <;> rfl)
      (fun q hq => by rw [Pi.add_apply, hz q hq]; cases z' q <;> rfl), add_zero]

/-- The law of a record shifted by a constant is the law of the record at the shifted value. -/
theorem lawOf_add_const {α : Type} [Fintype α] [DecidableEq α] (f : (α → Bool) → C.L → Bool)
    (g r : C.L → Bool) : lawOf (fun ω => f ω + g) r = lawOf f (r + g) := by
  have h : ∀ ω, (f ω + g = r ↔ f ω = r + g) := fun ω => by
    constructor
    · rintro rfl
      funext l
      simp only [Pi.add_apply]
      cases f ω l <;> cases g l <;> rfl
    · rintro h
      rw [h]
      funext l
      simp only [Pi.add_apply]
      cases r l <;> cases g l <;> rfl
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
  have e : (fun ω => grecord C (x + a) (z + b) F ω) =
      fun ω => grecord C x z F ω + grecord C a b 0 0 := funext fun ω => grecord_add C x z a b F ω
  have hr : r + grecord C a b 0 0 + grecord C a b 0 0 = r := by
    funext l
    simp only [Pi.add_apply]
    cases r l <;> cases grecord C a b 0 0 l <;> rfl
  rw [e, lawOf_add_const, hr]

end Law

/-! ### The reduced state on the unprepared qubits -/

section Marginal

variable {Q O : Type} [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] (out : O ↪ Q)

omit [DecidableEq O] in
theorem outTrace_sum {ι : Type} (s : Finset ι) (σ : ι → Matrix (Q → F2) (Q → F2) ℂ) :
    outTrace out (∑ i ∈ s, σ i) = ∑ i ∈ s, outTrace out (σ i) := by
  ext a b
  simp only [outTrace, Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq O] in
/-- **The reduced phase-point operator**: the partial trace of `A(x, z)` onto the image of `out`
is the phase-point operator of the restricted point. -/
theorem outTrace_ppo (x z : Q → F2) :
    outTrace out (ppo x z) = ppo (fun o => x (out o)) (fun o => z (out o)) := by
  ext a b
  simp only [outTrace, ppo_apply]
  by_cases hb : b = fun o => x (out o)
  · have hj : outJoin out b (fun r => x r.1) = x := by
      rw [hb]
      exact (eq_outJoin x).symm
    rw [Finset.sum_eq_single (fun r : OutRest out => x r.1), ite_eq_left hj, ite_eq_left hb]
    · have e : outJoin out a (fun r => x r.1) + x =
          outJoin out (a + fun o => x (out o)) (fun r : OutRest out => x r.1 + x r.1) := by
        calc outJoin out a (fun r => x r.1) + x =
            outJoin out a (fun r => x r.1) + outJoin out (fun o => x (out o)) fun r => x r.1 := by
              rw [← eq_outJoin x]
          _ = _ := outJoin_add _ _ _ _
      have e' : (fun r : OutRest out => x r.1 + x r.1) = 0 := by
        funext r
        exact F2.add_self _
      rw [e, e', dotProduct_outJoin, dotProduct_zero, add_zero]
    · intro c _ hc
      rw [ite_eq_right]
      intro h
      apply hc
      funext r
      rw [← h]
      exact (outJoin_rest b c r).symm
    · intro h
      exact absurd (mem_univ _) h
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun c _ => ite_eq_right fun h => hb ?_
    funext o
    rw [← h, outJoin_out]

/-- **The coefficients of a reduced state**: summing a weight of the restricted point against
the coefficients of `ρ` is summing it against the coefficients of the partial trace of `ρ`. -/
theorem sum_ppCoef_outTrace_mul (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (H : (O → Bool) → (O → Bool) → ℂ) :
    ∑ a, ∑ b, ppCoef (outTrace out ρ) a b * H a b =
      ∑ x : Q → Bool, ∑ z : Q → Bool, ppCoef ρ x z * H (fun o => x (out o)) fun o => z (out o) :=
  by
  have hρ : outTrace out ρ = ∑ x : Q → Bool, ∑ z : Q → Bool,
      ppCoef ρ x z • ppoB (fun o => x (out o)) (fun o => z (out o)) := by
    conv_lhs => rw [← sum_ppCoef_smul ρ]
    simp only [outTrace_sum, outTrace_smul, ppoB, outTrace_ppo]
    rfl
  have hc : ∀ a b, ppCoef (outTrace out ρ) a b = ∑ x : Q → Bool, ∑ z : Q → Bool,
      if (fun o => x (out o)) = a ∧ (fun o => z (out o)) = b then ppCoef ρ x z else 0 := by
    intro a b
    rw [hρ]
    simp only [ppCoef_sum, ppCoef_smul, ppCoef_ppoB, mul_ite, mul_one, mul_zero]
  simp only [hc, Finset.sum_mul, ite_mul, zero_mul]
  calc _ = ∑ a : O → Bool, ∑ x : Q → Bool, ∑ b : O → Bool, ∑ z : Q → Bool,
        if (fun o => x (out o)) = a ∧ (fun o => z (out o)) = b then ppCoef ρ x z * H a b
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Q → Bool, ∑ a : O → Bool, ∑ b : O → Bool, ∑ z : Q → Bool,
        if (fun o => x (out o)) = a ∧ (fun o => z (out o)) = b then ppCoef ρ x z * H a b
          else 0 := Finset.sum_comm
    _ = ∑ x : Q → Bool, ∑ a : O → Bool, ∑ z : Q → Bool, ∑ b : O → Bool,
        if (fun o => x (out o)) = a ∧ (fun o => z (out o)) = b then ppCoef ρ x z * H a b
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Q → Bool, ∑ z : Q → Bool, ∑ a : O → Bool, ∑ b : O → Bool,
        if (fun o => x (out o)) = a ∧ (fun o => z (out o)) = b then ppCoef ρ x z * H a b
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
        simp only [ite_and]
        rw [Fintype.sum_eq_single (fun o => x (out o)) fun a ha => by simp [Ne.symm ha]]
        simp

/-- **A state on some of the qubits**, the other qubits in `|0⟩`: `σ ⊗ |0…0⟩⟨0…0|`. -/
noncomputable def outExt (σ : Matrix (O → F2) (O → F2) ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun u v => if (∀ r : OutRest out, u r.1 = 0) ∧ ∀ r : OutRest out, v r.1 = 0 then
    σ (fun o => u (out o)) (fun o => v (out o)) else 0

omit [DecidableEq O] in
theorem outTrace_outExt (σ : Matrix (O → F2) (O → F2) ℂ) : outTrace out (outExt out σ) = σ := by
  ext a b
  simp only [outTrace, outExt, Matrix.of_apply, outJoin_out, outJoin_rest]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro c _ hc
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    exact hc (funext h)
  · simp

end Marginal

section MarginalLaw

variable {Out : Type} (C : Circuit Out) {O : Type} [Fintype O] [DecidableEq O] (out : O ↪ C.Q)

/-- **The record distribution depends only on the reduced state on the unprepared qubits**: if
every qubit outside the image of `out` is prepared before the program acts on it, the record
distribution on `ρ` is the combination, with the coefficients of the partial trace of `ρ` onto
the image of `out`, of the record laws of the two-bit model from the points extended by zero. -/
theorem recDistI_eq_outTrace (hP : PrepFirst (Set.range out) C.prog)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C ρ F r = (∑ a : O → Bool, ∑ b : O → Bool, ppCoef (outTrace out ρ) a b *
      (lawOf (fun ω => grecord C (Function.extend out a 0) (Function.extend out b 0) F ω) r :
        ℂ)).re := by
  rw [recDistI_eq, sum_ppCoef_outTrace_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  have e : (fun ω => grecord C x z F ω) = fun ω => grecord C
      (Function.extend out (fun o => x (out o)) 0) (Function.extend out (fun o => z (out o)) 0)
        F ω := by
    funext ω
    refine grecord_congr C hP ?_ ?_ F ω
    · rintro q ⟨o, rfl⟩
      rw [out.injective.extend_apply]
    · rintro q ⟨o, rfl⟩
      rw [out.injective.extend_apply]
  rw [e]

omit [DecidableEq O] in
theorem recDistI_congr_marginal (hP : PrepFirst (Set.range out) C.prog)
    {ρ ρ' : Matrix (C.Q → F2) (C.Q → F2) ℂ} (h : outTrace out ρ = outTrace out ρ')
    (F : C.L → Fault) (r : C.L → Bool) : recDistI C ρ F r = recDistI C ρ' F r := by
  classical
  rw [recDistI_eq_outTrace C out hP, recDistI_eq_outTrace C out hP, h]

end MarginalLaw

/-! ### Tensor products over blocks -/

section Sigma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)]

/-- **The tensor product of matrices on blocks of qubits**: the qubits are `Σ i, B i`, and the
entry at `(u, v)` is the product over the blocks of the entries at the restrictions. -/
noncomputable def sigmaTensor (ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) :
    Matrix ((Σ i, B i) → F2) ((Σ i, B i) → F2) ℂ :=
  Matrix.of fun u v => ∏ i, ρ i (fun q => u ⟨i, q⟩) fun q => v ⟨i, q⟩

theorem sg_sum {κ : Type} (s : Finset κ) (f : κ → F2) : sg (∑ i ∈ s, f i) = ∏ i ∈ s, sg (f i) :=
  by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, sg_add, ih]

/-- **The coefficients of a tensor product** are the products of the coefficients of the
factors at the restricted points. -/
theorem ppCoef_sigmaTensor (ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) (x z : (Σ i, B i) → Bool) :
    ppCoef (sigmaTensor ρ) x z = ∏ i, ppCoef (ρ i) (fun q => x ⟨i, q⟩) fun q => z ⟨i, q⟩ := by
  unfold ppCoef
  rw [Finset.prod_mul_distrib, Fintype.prod_sum]
  congr 1
  · rw [Fintype.card_sigma, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  · refine Fintype.sum_equiv (Equiv.piCurry fun _ _ => F2) _ _ fun u => ?_
    simp only [sigmaTensor, Matrix.of_apply, Equiv.piCurry_apply]
    rw [Finset.prod_mul_distrib, dotProduct, Fintype.sum_sigma, sg_sum]
    rfl

end Sigma

/-! ### The CSS state of a binary code -/

section CSS

open SingleShotBlocks.BlockCSS

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The CSS state of a binary code** `V`: the projector onto `|V⟩ = |V|^(-1/2) ∑_{u ∈ V} |u⟩`,
the state with `X` stabilizers `V` and `Z` stabilizers `V^⊥` (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449: the state prepared by the encoding network of a pivot basis). -/
noncomputable def cssRho (V : LinearCode F2 Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun u v => by
    classical
    exact if u ∈ V ∧ v ∈ V then ((Nat.card V : ℂ))⁻¹ else 0

omit [Fintype Q] [DecidableEq Q] in
open scoped Classical in
theorem cssRho_apply (V : LinearCode F2 Q) (u v : Q → F2) :
    cssRho V u v = if u ∈ V ∧ v ∈ V then ((Nat.card V : ℂ))⁻¹ else 0 :=
  rfl

omit [Fintype Q] [DecidableEq Q] in
theorem natCard_code_ne_zero [Finite Q] (V : LinearCode F2 Q) : (Nat.card V : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Nat.card_pos.ne'

open scoped Classical in
theorem natCard_code_eq_sum (V : LinearCode F2 Q) :
    (Nat.card V : ℂ) = ∑ u : Q → F2, if u ∈ V then 1 else 0 := by
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

open scoped Classical in
/-- **The character sum over a code**: `∑_{u ∈ V} (-1)^(w · u)` is `|V|` for `w ∈ V^⊥` and `0`
otherwise. -/
theorem sum_code_sg (V : LinearCode F2 Q) (w : Q → F2) :
    ∑ u : Q → F2, (if u ∈ V then sg (w ⬝ᵥ u) else 0) =
      if w ∈ V.dual then (Nat.card V : ℂ) else 0 := by
  split_ifs with hw
  · rw [natCard_code_eq_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [dotProduct_comm, LinearCode.mem_dual.1 hw u hu, sg_zero]
    · rfl
  · obtain ⟨u₀, hu₀, h₀⟩ : ∃ u₀ ∈ V, u₀ ⬝ᵥ w ≠ 0 := by
      by_contra h
      exact hw (LinearCode.mem_dual.2 fun u hu => by_contra fun hne => h ⟨u, hu, hne⟩)
    have h1 : w ⬝ᵥ u₀ = 1 := by
      rw [dotProduct_comm]
      exact F2.eq_one_of_ne_zero h₀
    have hmem : ∀ u, u + u₀ ∈ V ↔ u ∈ V := fun u =>
      ⟨fun h => by simpa [add_assoc, F2.vec_add_self] using V.add_mem h hu₀,
        fun h => V.add_mem h hu₀⟩
    have hshift : ∑ u : Q → F2, (if u ∈ V then sg (w ⬝ᵥ u) else 0) =
        ∑ u : Q → F2, (if u + u₀ ∈ V then sg (w ⬝ᵥ (u + u₀)) else 0) :=
      (Fintype.sum_equiv (Equiv.addRight u₀) _ _ fun _ => rfl).symm
    have hneg : ∑ u : Q → F2, (if u + u₀ ∈ V then sg (w ⬝ᵥ (u + u₀)) else 0) =
        -∑ u : Q → F2, (if u ∈ V then sg (w ⬝ᵥ u) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [hmem]
      split_ifs
      · rw [dotProduct_add, sg_add, h1, sg_one, mul_neg_one]
      · simp
    have h2 : (2 : ℂ) * ∑ u : Q → F2, (if u ∈ V then sg (w ⬝ᵥ u) else 0) = 0 := by
      linear_combination hshift + hneg
    simpa using h2

open scoped Classical in
/-- **The coefficients of the CSS state are uniform on its phase-space points**:
`c(x, z) = 2^(-n)` if `x ∈ V` and `z ∈ V^⊥` (the point is in `BlockCSS.cssPhase V`), and `0`
otherwise. -/
theorem ppCoef_cssRho (V : LinearCode F2 Q) (x z : Q → Bool) :
    ppCoef (cssRho V) x z =
      if toF x ∈ V ∧ toF z ∈ V.dual then ((2 : ℂ) ^ Fintype.card Q)⁻¹ else 0 := by
  unfold ppCoef
  by_cases hx : toF x ∈ V
  · have hmem : ∀ u, u + toF x ∈ V ↔ u ∈ V := fun u =>
      ⟨fun h => by simpa [add_assoc, F2.vec_add_self] using V.add_mem h hx,
        fun h => V.add_mem h hx⟩
    have e : ∀ u, cssRho V u (toF x) * sg (toF z ⬝ᵥ (u + toF x)) = (Nat.card V : ℂ)⁻¹ *
        (if u + toF x ∈ V then sg (toF z ⬝ᵥ (u + toF x)) else 0) := by
      intro u
      rw [cssRho_apply, hmem]
      simp only [hx, and_true]
      split_ifs <;> ring
    simp only [e, ← Finset.mul_sum]
    rw [Fintype.sum_equiv (Equiv.addRight (toF x))
      (fun u => if u + toF x ∈ V then sg (toF z ⬝ᵥ (u + toF x)) else 0)
      (fun u => if u ∈ V then sg (toF z ⬝ᵥ u) else 0) fun _ => rfl, sum_code_sg]
    simp only [hx, true_and]
    split_ifs
    · field_simp [natCard_code_ne_zero V]
    · simp
  · have e : ∀ u, cssRho V u (toF x) = 0 := fun u => by
      rw [cssRho_apply]
      simp [hx]
    simp [e, hx]

/-- **The CSS state is fixed by its signed stabilizers, and only it**: a Hermitian matrix fixed
by `X^a` for every `a ∈ V` and by `Z^b` for every `b ∈ V^⊥` is its trace times `cssRho V`. -/
theorem eq_trace_smul_cssRho {V : LinearCode F2 Q} {ρ : Matrix (Q → F2) (Q → F2) ℂ}
    (hX : ∀ a ∈ V, pmat a 0 * ρ = ρ) (hZ : ∀ b ∈ V.dual, pmat 0 b * ρ = ρ) (hH : ρᴴ = ρ) :
    ρ = ρ.trace • cssRho V := by
  classical
  have h0 : ∀ u v, u ∉ V → ρ u v = 0 := by
    intro u v hu
    rw [← LinearCode.dual_dual V] at hu
    obtain ⟨b, hb, hbu⟩ : ∃ b ∈ V.dual, b ⬝ᵥ u ≠ 0 := by
      by_contra h
      exact hu (LinearCode.mem_dual.2 fun b hb => by_contra fun hne => h ⟨b, hb, hne⟩)
    have h := congrFun (congrFun (hZ b hb) u) v
    rw [pmat_mul_apply, add_zero, F2.eq_one_of_ne_zero hbu, sg_one] at h
    linear_combination (-1 / 2 : ℂ) * h
  have h1 : ∀ u v, u ∈ V → ρ u v = ρ 0 v := by
    intro u v hu
    have h := congrFun (congrFun (hX u hu) 0) v
    rwa [pmat_mul_apply, zero_dotProduct, sg_zero, one_mul, zero_add] at h
  have hs : ∀ u v, ρ u v = star (ρ v u) := fun u v => by
    conv_lhs => rw [← hH]
    rfl
  have hent : ∀ u v, ρ u v = if u ∈ V ∧ v ∈ V then ρ 0 0 else 0 := by
    intro u v
    split_ifs with h
    · rw [h1 u v h.1, hs, h1 v 0 h.2, ← hs]
    · rcases not_and_or.1 h with hu | hv
      · exact h0 u v hu
      · rw [hs, h0 v u hv, star_zero]
  have htr : ρ.trace = (Nat.card V : ℂ) * ρ 0 0 := by
    rw [Matrix.trace, natCard_code_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.diag_apply, hent]
    by_cases hu : u ∈ V <;> simp [hu]
  ext u v
  rw [Matrix.smul_apply, cssRho_apply, htr, hent, smul_eq_mul]
  split_ifs
  · field_simp [natCard_code_ne_zero V]
  · simp

/-! ### The CSS state as the average over the tape of its encoding network -/

variable {V : LinearCode F2 Q} (D : PivotBasis V)

theorem encX_apply_of_mem (y : Q → F2) {q : Q} (hq : q ∈ D.piv) : D.encX y q = y q := by
  simp [PivotBasis.encX, hq]

theorem encZ_apply_of_notMem (w : Q → F2) {q : Q} (hq : q ∉ D.piv) : D.encZ w q = w q := by
  simp [PivotBasis.encZ, hq]

/-- The bits of the tape of the encoding network are read off its point: the `X` part on the
pivots, the `Z` part elsewhere. -/
theorem sel_encPoint (t : Q → Bool) :
    (fun q => if q ∈ D.piv then ofF (Symp.x (encPoint D (toF t))) q
      else ofF (Symp.z (encPoint D (toF t))) q) = t := by
  funext q
  split_ifs with hq
  · have e : Symp.x (encPoint D (toF t)) q = bf (t q) := by
      rw [encPoint_apply, Symp.x_mk, encX_apply_of_mem D _ hq]
      simp [PivotBasis.pivIn, hq]
    simp only [ofF, e]
    cases t q <;> rfl
  · have e : Symp.z (encPoint D (toF t)) q = bf (t q) := by
      rw [encPoint_apply, Symp.z_mk, encZ_apply_of_notMem D _ hq]
      simp [PivotBasis.offIn, hq]
    simp only [ofF, e]
    cases t q <;> rfl

/-- Every point of the CSS state is the point of the encoding network on the tape read off it. -/
theorem encPoint_sel {x z : Q → Bool} (h : toF x ∈ V ∧ toF z ∈ V.dual) :
    encPoint D (toF fun q => if q ∈ D.piv then x q else z q) = Symp.mk (toF x) (toF z) := by
  have e : (toF fun q => if q ∈ D.piv then x q else z q) =
      fun q => if q ∈ D.piv then Symp.x (Symp.mk (toF x) (toF z)) q
        else Symp.z (Symp.mk (toF x) (toF z)) q := by
    funext q
    simp only [toF_apply, Symp.x_mk, Symp.z_mk]
    split_ifs <;> rfl
  rw [e]
  exact encPoint_eq_of_mem D (p := Symp.mk (toF x) (toF z)) h

omit [DecidableEq Q] in
/-- **Averaging over a parametrized set of points**: if the coefficient is `c` on the image of a
map `e` with a left inverse `j` and `0` elsewhere, summing a weight against the coefficients is
`c` times the sum of the weight over the parameters. -/
theorem sum_ite_mul_eq_sum {α : Type} [Fintype α] (S : α → α → Prop) [DecidableRel S] (c : ℂ)
    (G : α → α → ℂ) (e : α → α × α) (j : α → α → α) (he : ∀ t, S (e t).1 (e t).2)
    (hje : ∀ t, j (e t).1 (e t).2 = t) (hej : ∀ x z, S x z → e (j x z) = (x, z)) :
    ∑ x, ∑ z, (if S x z then c else 0) * G x z = c * ∑ t, G (e t).1 (e t).2 := by
  simp only [ite_mul, zero_mul]
  rw [← Fintype.sum_prod_type' (f := fun x z => if S x z then c * G x z else 0),
    ← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' e (fun p => j p.1 p.2) (fun t _ => by simpa using he t)
    (fun _ _ => mem_univ _) (fun t _ => hje t) (fun p hp => ?_) (fun _ _ => rfl)
  rw [mem_filter] at hp
  exact hej p.1 p.2 hp.2

/-- **Feeding the CSS state is averaging over the tape of its encoding network**: summing a
weight `G` against the coefficients of `cssRho V` is the average of `G` over the points prepared
by the encoding network of the pivot basis `D` from the bits `t` of its preparations. -/
theorem sum_ppCoef_cssRho_mul (G : (Q → Bool) → (Q → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (cssRho V) x z * G x z = ((2 : ℂ) ^ Fintype.card Q)⁻¹ *
      ∑ t : Q → Bool, G (ofF (Symp.x (encPoint D (toF t)))) (ofF (Symp.z (encPoint D (toF t))))
  := by
  classical
  simp only [ppCoef_cssRho]
  refine sum_ite_mul_eq_sum (fun x z => toF x ∈ V ∧ toF z ∈ V.dual) _ G
    (fun t => (ofF (Symp.x (encPoint D (toF t))), ofF (Symp.z (encPoint D (toF t)))))
    (fun x z q => if q ∈ D.piv then x q else z q) (fun t => ?_) (fun t => sel_encPoint D t)
    (fun x z h => ?_)
  · simp only [toF_ofF]
    exact encPoint_mem D (toF t)
  · simp only [encPoint_sel D h, Symp.x_mk, Symp.z_mk, ofF_toF]

/-- **The record distribution on the CSS state** is the average, over the bits `t` of the
preparations of the encoding network of `D`, of the record laws of the two-bit model from the
points the network prepares. -/
theorem recDistI_cssRho_eq_avg {Out : Type} (C : Circuit Out) {V : LinearCode F2 C.Q}
    (D : PivotBasis V) (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (cssRho V) F r = ((2 : ℝ) ^ Fintype.card C.Q)⁻¹ * ∑ t : C.Q → Bool,
      lawOf (fun ω => grecord C (ofF (Symp.x (encPoint D (toF t))))
        (ofF (Symp.z (encPoint D (toF t)))) F ω) r := by
  rw [recDistI_eq, sum_ppCoef_cssRho_mul D fun x z => (lawOf (fun ω => grecord C x z F ω) r : ℂ),
    ← Complex.ofReal_sum]
  have e : ((2 : ℂ) ^ Fintype.card C.Q)⁻¹ = (((2 : ℝ) ^ Fintype.card C.Q)⁻¹ : ℝ) := by
    push_cast
    rfl
  rw [e, ← Complex.ofReal_mul, Complex.ofReal_re]

end CSS

/-! ### CSS states on a family of blocks -/

section SigmaCSS

open SingleShotBlocks.BlockCSS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)] {V : ∀ i, LinearCode F2 (B i)} (D : ∀ i, PivotBasis (V i))

/-- **Feeding CSS states on a family of blocks is averaging over the tapes of their encoding
networks**: summing a weight `G` against the coefficients of the tensor product of the states
`cssRho (V i)` is the average of `G` over the points prepared, block by block, by the encoding
networks of the pivot bases `D i` from the bits `t` of their preparations. -/
theorem sum_ppCoef_sigmaTensor_cssRho_mul (G : ((Σ i, B i) → Bool) → ((Σ i, B i) → Bool) → ℂ) :
    ∑ x, ∑ z, ppCoef (sigmaTensor fun i => cssRho (V i)) x z * G x z =
      ((2 : ℂ) ^ Fintype.card (Σ i, B i))⁻¹ * ∑ t : (Σ i, B i) → Bool,
        G (fun q => ofF (Symp.x (encPoint (D q.1) (toF fun b => t ⟨q.1, b⟩))) q.2)
          (fun q => ofF (Symp.z (encPoint (D q.1) (toF fun b => t ⟨q.1, b⟩))) q.2) := by
  classical
  have hc : ∀ x z : (Σ i, B i) → Bool, ppCoef (sigmaTensor fun i => cssRho (V i)) x z =
      if (∀ i, toF (fun b => x ⟨i, b⟩) ∈ V i ∧ toF (fun b => z ⟨i, b⟩) ∈ (V i).dual) then
        ((2 : ℂ) ^ Fintype.card (Σ i, B i))⁻¹ else 0 := by
    intro x z
    rw [ppCoef_sigmaTensor]
    simp only [ppCoef_cssRho]
    rw [Fintype.prod_ite_zero, Fintype.card_sigma, Finset.prod_inv_distrib,
      Finset.prod_pow_eq_pow_sum]
  simp only [hc]
  refine sum_ite_mul_eq_sum _ _ G
    (fun t => (fun q => ofF (Symp.x (encPoint (D q.1) (toF fun b => t ⟨q.1, b⟩))) q.2,
      fun q => ofF (Symp.z (encPoint (D q.1) (toF fun b => t ⟨q.1, b⟩))) q.2))
    (fun x z q => if q.2 ∈ (D q.1).piv then x q else z q) (fun t i => ?_) (fun t => ?_)
    (fun x z h => ?_)
  · have hx : (toF fun b => ofF (Symp.x (encPoint (D i) (toF fun b => t ⟨i, b⟩))) b) =
        Symp.x (encPoint (D i) (toF fun b => t ⟨i, b⟩)) := toF_ofF _
    have hz : (toF fun b => ofF (Symp.z (encPoint (D i) (toF fun b => t ⟨i, b⟩))) b) =
        Symp.z (encPoint (D i) (toF fun b => t ⟨i, b⟩)) := toF_ofF _
    rw [hx, hz]
    exact encPoint_mem (D i) _
  · funext ⟨i, b⟩
    exact congrFun (sel_encPoint (D i) fun b => t ⟨i, b⟩) b
  · ext ⟨i, b⟩
    · simp only [encPoint_sel (D i) (h i), Symp.x_mk, ofF, toF_apply]
      cases x ⟨i, b⟩ <;> rfl
    · simp only [encPoint_sel (D i) (h i), Symp.z_mk, ofF, toF_apply]
      cases z ⟨i, b⟩ <;> rfl

end SigmaCSS

end CSSInput
