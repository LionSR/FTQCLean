/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.CausalLaw
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianCausal
import FTQCLean.FT.Generic.CoherentNoise.CutPrefix

/-!
# One block of measurements of a circuit simulated under noise

Gottesman, Section 15.8.3, Definition 15.2, Theorem 15.5. The outcomes of the measurements are
written into noiseless cells, which the later steps do not change. Let a cut separate the locations
before a block of measurements from the others, and let the decoder of Lemma 15.7 map the states
of the simulation to states of the circuit with junk. This file compares, for one block, the law of
the decoded records up to the end of the block with the law up to its beginning times the ideal
conditional law of the block.

The comparison inserts, before the block, the projection of the block outcome for every record
before it. On the good fault paths the decoded runs with the projection of an outcome give that
outcome; the signed sums of the projections are unitary, so the bad fault paths have a small total
weight. The weights with the projections are those of the state at the cut, by causality, and the
decoded state at the cut, on the good fault paths, gives the ideal conditional law.

## Main statements

* `CausalLaw.sum_norm_sq_matB_eq`: an operator family with `∑ Mᴴ M = 1` preserves the squared norm
  in sum.
* `CausalLaw.decH_matB`: a decoder that intertwines two matrices intertwines their operators on
  states with a bath.
* `CausalLaw.recD_decoder`: a record decoder intertwines the multiplications by functions of the
  decoded record.
* `CausalLaw.ctrlOp_unitary`: an operator controlled by a class of the record is unitary if every
  operator is.
* `CausalLaw.sum_abs_pure_le`: the weights of the block projections at the cut against the ideal
  conditional law.
* `CausalLaw.sum_abs_step_le`: **one block of measurements**: the law of the decoded records up to
  the end of the block is within `8 e + 3 e ^ 2` of the law up to its beginning times the ideal
  conditional law of the block.
* `CausalLaw.sum_abs_chain_le`: the distance of the laws after all the blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2, Lemma 15.7, Theorem 15.5.
-/

open Finset Matrix
open scoped Kronecker

namespace CausalLaw

open QHam QCoh CoherentTower HilbertMB.Kit

/-! ### Squared norms as quadratic forms -/

section Gram

variable {Y : Type} [Fintype Y] [DecidableEq Y] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

theorem ofReal_norm_sq (x : H) : ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := by
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

omit [DecidableEq Y] in
theorem inner_sum_smul (c d : Y → ℂ) (z : Y → H) :
    inner ℂ (∑ a, c a • z a) (∑ b, d b • z b) =
      ∑ a, ∑ b, star (c a) * d b * inner ℂ (z a) (z b) := by
  rw [sum_inner]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_smul_left, inner_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [inner_smul_right, Complex.star_def]
  ring

/-- **The squared norm of `M ⊗ 1` on a state**, a quadratic form of `Mᴴ M`. -/
theorem norm_sq_matB (M : Matrix Y Y ℂ) (z : StateSp Y H) :
    ((‖matB M (1 : H →L[ℂ] H) z‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, (Mᴴ * M) a b * inner ℂ (z a) (z b) := by
  rw [ofReal_norm_sq, PiLp.inner_apply]
  have e : ∀ x, (matB M (1 : H →L[ℂ] H) z) x = ∑ a, M x a • z a := fun x => by
    rw [matB_apply]
    rfl
  simp only [e, inner_sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply]

/-- **An operator family with `∑ Mᴴ M = 1` preserves the squared norm in sum.** -/
theorem sum_norm_sq_matB_eq {I : Type*} [Fintype I] (M : I → Matrix Y Y ℂ)
    (hM : ∑ i, (M i)ᴴ * M i = 1) (z : StateSp Y H) :
    ∑ i, ‖matB (M i) (1 : H →L[ℂ] H) z‖ ^ 2 = ‖z‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [norm_sq_matB]
  rw [sum_comm]
  simp only [fun a => sum_comm (γ := I) (s := univ) (t := univ)
    (f := fun i b => ((M i)ᴴ * M i) a b * inner ℂ (z a) (z b))]
  simp only [← sum_mul, ← Matrix.sum_apply, hM, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  rw [ofReal_norm_sq, PiLp.inner_apply]

end Gram

/-! ### Multiplication by a function of the record -/

section Rec

variable {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

/-- **The multiplication by a function of the record**, diagonal in the configurations. -/
noncomputable def recD (χ : R → ℂ) : Matrix (R × S) (R × S) ℂ :=
  diagonal fun p => χ p.1

/-- The indicator of the class `v` of a function `f`. -/
def indOf {α V : Type*} [DecidableEq V] (f : α → V) (v : V) (x : α) : ℂ :=
  if f x = v then 1 else 0

theorem recD_mul (χ χ' : R → ℂ) : (recD χ * recD χ' : Matrix (R × S) (R × S) ℂ) =
    recD (χ * χ') := by
  rw [recD, recD, recD, diagonal_mul_diagonal]
  rfl

theorem recD_mul_one_kronecker (χ : R → ℂ) (U : Matrix S S ℂ) :
    recD χ * ((1 : Matrix R R ℂ) ⊗ₖ U) = ((1 : Matrix R R ℂ) ⊗ₖ U) * recD χ := by
  ext ⟨o, x⟩ ⟨o', x'⟩
  rw [recD, mul_diagonal, diagonal_mul, kroneckerMap_apply]
  by_cases ho : o = o'
  · subst ho
    rw [one_apply_eq, one_mul, mul_comm]
  · rw [one_apply_ne ho, zero_mul, zero_mul, mul_zero]

omit [Fintype R] [Fintype S] in
theorem conjTranspose_recD_indOf {V : Type} [DecidableEq V] (f : R → V) (v : V) :
    (recD (indOf f v) : Matrix (R × S) (R × S) ℂ)ᴴ = recD (indOf f v) := by
  rw [recD, diagonal_conjTranspose]
  congr 1
  funext p
  simp only [Pi.star_apply, indOf]
  split_ifs <;> simp

theorem indOf_mul_indOf {α V : Type*} [DecidableEq V] (f : α → V) (v v' : V) :
    indOf f v * indOf f v' = if v = v' then indOf f v else 0 := by
  funext x
  rw [Pi.mul_apply]
  split_ifs with h
  · subst h
    unfold indOf
    split_ifs <;> simp
  · rw [Pi.zero_apply]
    unfold indOf
    split_ifs with h1 h2 <;> simp_all

theorem sum_indOf {α V : Type*} [Fintype V] [DecidableEq V] (f : α → V) :
    ∑ v, indOf f v = 1 := by
  funext x
  simp [indOf, Finset.sum_apply]

omit [Fintype R] [Fintype S] in
theorem sum_recD_indOf {V : Type} [Fintype V] [DecidableEq V] (f : R → V) :
    ∑ v, (recD (indOf f v) : Matrix (R × S) (R × S) ℂ) = 1 := by
  ext p q
  rw [Matrix.sum_apply]
  by_cases h : p = q
  · subst h
    simp [recD, indOf]
  · simp [recD, h]

theorem recD_indOf_mul_self {V : Type} [DecidableEq V] (f : R → V) (v : V) :
    (recD (indOf f v) * recD (indOf f v) : Matrix (R × S) (R × S) ℂ) = recD (indOf f v) := by
  rw [recD_mul, indOf_mul_indOf, ite_eq_left rfl]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem matB_recD_apply (χ : R → ℂ) (z : StateSp (R × S) H) (p : R × S) :
    matB (recD χ) (1 : H →L[ℂ] H) z p = χ p.1 • z p := by
  rw [matB_apply, sum_eq_single p (fun q _ hq => by
    rw [recD, diagonal_apply_ne _ (Ne.symm hq), zero_smul]) (by simp)]
  simp [recD]

/-- **The weight of a class of the record** is the squared norm of its projection. -/
theorem norm_sq_matB_recD_indOf {V : Type} [DecidableEq V] (f : R → V) (v : V)
    (z : StateSp (R × S) H) :
    ‖matB (recD (indOf f v)) (1 : H →L[ℂ] H) z‖ ^ 2 = outDistQ (fun p => f p.1) z v := by
  rw [PiLp.norm_sq_eq_of_L2, outDistQ, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [matB_recD_apply, indOf]
  split_ifs <;> simp

end Rec

/-! ### Decoders and operators -/

section Decoder

variable {X Y J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype J]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A decoder that intertwines two matrices intertwines their operators** on states with a
bath. -/
theorem decH_matB {D : (X → ℂ) →ₗ[ℂ] (Y × J → ℂ)} {M : Matrix X X ℂ} {N : Matrix Y Y ℂ}
    (h : ∀ ξ, D (M *ᵥ ξ) = actFst N (D ξ)) (Ψ : StateSp X H) :
    decH D (matB M (1 : H →L[ℂ] H) Ψ) = matB N 1 (decH D Ψ) := by
  have key : ∀ x' y j, ∑ x, M x x' * D (Pi.single x 1) (y, j) =
      ∑ y', N y y' * D (Pi.single x' 1) (y', j) := by
    intro x' y j
    have e : M *ᵥ Pi.single x' 1 = ∑ x, M x x' • Pi.single x 1 := by
      funext x''
      simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    have h1 := congrFun (h (Pi.single x' 1)) (y, j)
    simp only [e, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simpa only [actFst, mulVec, dotProduct] using h1
  ext y j
  rw [decH_apply, liftH_apply, matB_apply]
  simp only [matB_apply, decH_apply, liftH_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, smul_sum, smul_smul, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [← sum_smul, ← sum_smul]
  congr 1
  rw [← key x' y j]
  exact sum_congr rfl fun x _ => mul_comm _ _

omit [DecidableEq Y] [Fintype J] in
/-- `actFst` is linear. -/
theorem actFst_sum_smul {I : Type*} [Fintype I] (N : Matrix Y Y ℂ) (c : I → ℂ)
    (Z : I → Y × J → ℂ) : actFst N (∑ i, c i • Z i) = ∑ i, c i • actFst N (Z i) := by
  funext q
  simp only [actFst, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq Y] [Fintype J] in
theorem actFst_mul (N N' : Matrix Y Y ℂ) (Z : Y × J → ℂ) :
    actFst N (actFst N' Z) = actFst (N * N') Z := by
  funext q
  change (N *ᵥ (N' *ᵥ fun y => Z (y, q.2))) q.1 = _
  rw [mulVec_mulVec]
  rfl

/-- **A record decoder intertwines the multiplications by functions of the decoded record.** -/
theorem recD_decoder {Rp Sp Rd Sd : Type} [Fintype Rp] [DecidableEq Rp] [Fintype Sp]
    [DecidableEq Sp] [Fintype Rd] [DecidableEq Rd] [Fintype Sd] [DecidableEq Sd]
    {D : (Rp × Sp → ℂ) →ₗ[ℂ] ((Rd × Sd) × J → ℂ)} {δ : Rp → Rd}
    (hD : IsRecDecoder (fun p => δ p.1) Prod.fst D) (χ : Rd → ℂ) (ξ : Rp × Sp → ℂ) :
    D (recD (fun o => χ (δ o)) *ᵥ ξ) = actFst (recD χ) (D ξ) := by
  have hs : ∀ p, D (recD (fun o => χ (δ o)) *ᵥ Pi.single p 1) =
      actFst (recD χ) (D (Pi.single p 1)) := fun p => by
    have e : (recD (fun o => χ (δ o)) : Matrix (Rp × Sp) (Rp × Sp) ℂ) *ᵥ Pi.single p 1 =
        χ (δ p.1) • Pi.single p 1 := by
      funext x
      rw [recD, mulVec_diagonal]
      by_cases hx : x = p
      · subst hx
        simp
      · simp [Pi.single_eq_of_ne hx]
    rw [e, map_smul]
    funext q
    change χ (δ p.1) * D (Pi.single p 1) q =
      ((recD χ : Matrix (Rd × Sd) (Rd × Sd) ℂ) *ᵥ fun y => D (Pi.single p 1) (y, q.2)) q.1
    rw [recD, mulVec_diagonal]
    by_cases hq : D (Pi.single p 1) q = 0
    · rw [hq, mul_zero]
      exact (mul_zero _).symm.trans (by rw [← hq])
    · rw [hD.2 p q hq]
  have e : ξ = ∑ p, ξ p • Pi.single p 1 := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, mulVec_sum, map_sum, map_sum]
  simp only [mulVec_smul, map_smul, hs]
  exact (actFst_sum_smul _ _ _).symm

end Decoder


/-! ### Record-controlled operators -/

section Ctrl

variable {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

omit [Fintype R] [Fintype S] [DecidableEq S] in
theorem one_kronecker_sum_smul {I : Type*} [Fintype I] (c : I → ℂ) (M : I → Matrix S S ℂ) :
    (1 : Matrix R R ℂ) ⊗ₖ (∑ i, c i • M i) = ∑ i, c i • ((1 : Matrix R R ℂ) ⊗ₖ M i) := by
  ext p q
  simp [kroneckerMap_apply, Matrix.sum_apply, mul_sum, mul_left_comm]

omit [Fintype R] [Fintype S] in
theorem recD_zero : (recD (0 : R → ℂ) : Matrix (R × S) (R × S) ℂ) = 0 := by
  ext p q
  simp [recD, diagonal_apply]

omit [Fintype R] [Fintype S] [DecidableEq S] in
theorem one_kronecker_sum {I : Type*} [Fintype I] (M : I → Matrix S S ℂ) :
    (1 : Matrix R R ℂ) ⊗ₖ (∑ i, M i) = ∑ i, (1 : Matrix R R ℂ) ⊗ₖ M i := by
  simpa using one_kronecker_sum_smul (R := R) (fun _ => (1 : ℂ)) M

/-- **An operator on the systems controlled by a class of the record.** -/
noncomputable def ctrlOp {V : Type} [Fintype V] [DecidableEq V] (f : R → V)
    (N : V → Matrix S S ℂ) : Matrix (R × S) (R × S) ℂ :=
  ∑ v, recD (indOf f v) * ((1 : Matrix R R ℂ) ⊗ₖ N v)

theorem ctrlOp_sum_smul {V : Type} [Fintype V] [DecidableEq V] (f : R → V) {I : Type*}
    [Fintype I] (c : I → ℂ) (N : I → V → Matrix S S ℂ) :
    ctrlOp f (fun v => ∑ i, c i • N i v) = ∑ i, c i • ctrlOp f (N i) := by
  simp only [ctrlOp, one_kronecker_sum_smul, mul_sum, Matrix.mul_smul, smul_sum]
  exact sum_comm

theorem ctrlOp_one {V : Type} [Fintype V] [DecidableEq V] (f : R → V) :
    ctrlOp f (fun _ => (1 : Matrix S S ℂ)) = 1 := by
  simp only [ctrlOp, one_kronecker_one, Matrix.mul_one]
  exact sum_recD_indOf f

theorem recD_mul_ctrlOp {V : Type} [Fintype V] [DecidableEq V] (f : R → V)
    (N : V → Matrix S S ℂ) (v : V) :
    recD (indOf f v) * ctrlOp f N = recD (indOf f v) * ((1 : Matrix R R ℂ) ⊗ₖ N v) := by
  rw [ctrlOp, mul_sum]
  simp only [← Matrix.mul_assoc, recD_mul, indOf_mul_indOf]
  rw [sum_eq_single v (fun w _ hw => by rw [ite_eq_right (Ne.symm hw), recD_zero,
    Matrix.zero_mul]) (fun h => absurd (mem_univ v) h), ite_eq_left rfl]

/-- **An operator controlled by a class of the record is unitary** if every operator is. -/
theorem ctrlOp_unitary {V : Type} [Fintype V] [DecidableEq V] (f : R → V)
    (N : V → Matrix S S ℂ) (hN : ∀ v, (N v)ᴴ * N v = 1) :
    (ctrlOp f N)ᴴ * ctrlOp f N = 1 := by
  have h : ∀ v w, (recD (indOf f v) * ((1 : Matrix R R ℂ) ⊗ₖ N v))ᴴ *
      (recD (indOf f w) * ((1 : Matrix R R ℂ) ⊗ₖ N w)) =
        if v = w then recD (indOf f v) else 0 := by
    intro v w
    rw [conjTranspose_mul, conjTranspose_recD_indOf, conjTranspose_kronecker, conjTranspose_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (recD _) (recD _), recD_mul, indOf_mul_indOf]
    split_ifs with hvw
    · subst hvw
      rw [recD_mul_one_kronecker, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hN,
        one_kronecker_one, Matrix.one_mul]
    · rw [recD_zero, Matrix.zero_mul, Matrix.mul_zero]
  rw [ctrlOp, conjTranspose_sum, sum_mul_sum]
  simp only [h, sum_ite_eq, mem_univ, ite_true]
  exact sum_recD_indOf f

end Ctrl

/-! ### Signed sums and the weights at a cut -/

section Signs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Vectors whose signed sums are all short are short in mean square.** -/
theorem sum_norm_sq_le_of_sgn {W : Type*} [Fintype W] (y : W → E) {β : ℝ}
    (h : ∀ ε : W → Bool, ‖∑ w, F2.boolSpin ℂ (ε w) • y w‖ ≤ β) : ∑ w, ‖y w‖ ^ 2 ≤ β ^ 2 := by
  classical
  have h0 : 0 ≤ β := (norm_nonneg _).trans (h fun _ => true)
  have h1 := sum_norm_sq_sgn y
  have h2 : ∑ ε : W → Bool, ‖∑ w, F2.boolSpin ℂ (ε w) • y w‖ ^ 2 ≤ ∑ _ε : W → Bool, β ^ 2 :=
    sum_le_sum fun ε _ => pow_le_pow_left₀ (norm_nonneg _) (h ε) 2
  rw [h1, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul] at h2
  push_cast at h2
  exact le_of_mul_le_mul_left h2 (by positivity)

omit [InnerProductSpace ℂ E] in
/-- **The weights at a cut on a state close to a pure one** (Gottesman, Section 15.8.3): let the
operators `A v w` and `P v` preserve the squared norm in sum, and let the weights of `A v w` be
`κ v w` times those of `P v` on `z`. Then on `z + b` they are so up to `2 ‖b‖ (‖z + b‖ + ‖z‖)`. -/
theorem sum_abs_sub_le_of_pure {V W : Type*} [Fintype V] [Fintype W] (A : V → W → E → E)
    (P : V → E → E) (hAa : ∀ v w y y', A v w (y + y') = A v w y + A v w y')
    (hPa : ∀ v y y', P v (y + y') = P v y + P v y') (κ : V → W → ℝ) (hκ0 : ∀ v w, 0 ≤ κ v w)
    (hκ1 : ∀ v, ∑ w, κ v w ≤ 1) (hA : ∀ y, ∑ v, ∑ w, ‖A v w y‖ ^ 2 = ‖y‖ ^ 2)
    (hP : ∀ y, ∑ v, ‖P v y‖ ^ 2 = ‖y‖ ^ 2) (z b : E)
    (hz : ∀ v w, ‖A v w z‖ ^ 2 = κ v w * ‖P v z‖ ^ 2) :
    ∑ v, ∑ w, |‖A v w (z + b)‖ ^ 2 - κ v w * ‖P v (z + b)‖ ^ 2| ≤
      2 * ‖b‖ * (‖z + b‖ + ‖z‖) := by
  have hA' : ∀ y, ∑ q : V × W, ‖A q.1 q.2 y‖ ^ 2 = ‖y‖ ^ 2 := fun y => by
    rw [Fintype.sum_prod_type]
    exact hA y
  have hsq : ∀ y : E, √(‖y‖ ^ 2) = ‖y‖ := fun y => Real.sqrt_sq (norm_nonneg y)
  have h1 : ∑ q : V × W, |‖A q.1 q.2 (z + b)‖ ^ 2 - ‖A q.1 q.2 z‖ ^ 2| ≤
      ‖b‖ * (‖z + b‖ + ‖z‖) := by
    calc _ ≤ ∑ q : V × W, (‖A q.1 q.2 b‖ * ‖A q.1 q.2 (z + b)‖ +
          ‖A q.1 q.2 b‖ * ‖A q.1 q.2 z‖) := sum_le_sum fun q _ => by
          have := abs_norm_sq_sub_norm_sq_le (A q.1 q.2 (z + b)) (A q.1 q.2 z)
          rw [hAa, add_sub_cancel_left] at this
          rw [hAa]
          linarith
      _ ≤ ‖b‖ * ‖z + b‖ + ‖b‖ * ‖z‖ := by
          rw [sum_add_distrib]
          refine add_le_add ?_ ?_
          · refine (Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans_eq ?_
            rw [hA', hA', hsq, hsq]
          · refine (Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans_eq ?_
            rw [hA', hA', hsq, hsq]
      _ = _ := by ring
  have h2 : ∑ v, |‖P v z‖ ^ 2 - ‖P v (z + b)‖ ^ 2| ≤ ‖b‖ * (‖z‖ + ‖z + b‖) := by
    calc _ ≤ ∑ v, (‖P v b‖ * ‖P v z‖ + ‖P v b‖ * ‖P v (z + b)‖) := sum_le_sum fun v _ => by
          have := abs_norm_sq_sub_norm_sq_le (P v z) (P v (z + b))
          rw [hPa, sub_add_cancel_left, norm_neg] at this
          rw [hPa]
          linarith
      _ ≤ ‖b‖ * ‖z‖ + ‖b‖ * ‖z + b‖ := by
          rw [sum_add_distrib]
          refine add_le_add ?_ ?_
          · refine (Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans_eq ?_
            rw [hP, hP, hsq, hsq]
          · refine (Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans_eq ?_
            rw [hP, hP, hsq, hsq]
      _ = _ := by ring
  calc ∑ v, ∑ w, |‖A v w (z + b)‖ ^ 2 - κ v w * ‖P v (z + b)‖ ^ 2|
      ≤ ∑ v, ∑ w, (|‖A v w (z + b)‖ ^ 2 - ‖A v w z‖ ^ 2| +
          κ v w * |‖P v z‖ ^ 2 - ‖P v (z + b)‖ ^ 2|) :=
        sum_le_sum fun v _ => sum_le_sum fun w _ => by
          rw [← abs_of_nonneg (hκ0 v w), ← abs_mul, abs_of_nonneg (hκ0 v w)]
          calc _ = |(‖A v w (z + b)‖ ^ 2 - ‖A v w z‖ ^ 2) +
                κ v w * (‖P v z‖ ^ 2 - ‖P v (z + b)‖ ^ 2)| := by rw [hz]; ring_nf
            _ ≤ _ := abs_add_le _ _
    _ = ∑ q : V × W, |‖A q.1 q.2 (z + b)‖ ^ 2 - ‖A q.1 q.2 z‖ ^ 2| +
          ∑ v, (∑ w, κ v w) * |‖P v z‖ ^ 2 - ‖P v (z + b)‖ ^ 2| := by
        rw [Fintype.sum_prod_type, ← sum_add_distrib]
        refine sum_congr rfl fun v _ => ?_
        rw [sum_add_distrib, sum_mul]
    _ ≤ ‖b‖ * (‖z + b‖ + ‖z‖) + ‖b‖ * (‖z‖ + ‖z + b‖) := by
        refine add_le_add h1 (le_trans (sum_le_sum fun v _ => ?_) h2)
        calc (∑ w, κ v w) * |‖P v z‖ ^ 2 - ‖P v (z + b)‖ ^ 2| ≤
              1 * |‖P v z‖ ^ 2 - ‖P v (z + b)‖ ^ 2| :=
            mul_le_mul_of_nonneg_right (hκ1 v) (abs_nonneg _)
          _ = _ := one_mul _
    _ = _ := by ring

end Signs


/-! ### The projections of a block at the cut -/

theorem star_sgn (b : Bool) : star (F2.boolSpin ℂ b) = F2.boolSpin ℂ b := by
  cases b <;> simp [F2.boolSpin]

/-- **A sum over classes against a sum over pairs.** -/
theorem sum_le_sum_sum_of_tr {R R' : Type*} [Fintype R] [Fintype R'] (tr : R' → R) (f : R' → ℝ)
    (T : R → R' → ℝ) (hT : ∀ r r', 0 ≤ T r r') (h : ∀ r', f r' ≤ T (tr r') r') :
    ∑ r', f r' ≤ ∑ r, ∑ r', T r r' :=
  calc ∑ r', f r' ≤ ∑ r', T (tr r') r' := sum_le_sum fun r' _ => h r'
    _ ≤ ∑ r', ∑ r, T r r' := sum_le_sum fun r' _ =>
        single_le_sum (f := fun r => T r r') (fun r _ => hT r r') (mem_univ (tr r'))
    _ = ∑ r, ∑ r', T r r' := sum_comm

section Pure

variable {Rd Sd R R' : Type} [Fintype Rd] [DecidableEq Rd] [Fintype Sd] [DecidableEq Sd]
  [Fintype R] [DecidableEq R] [Fintype R'] {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

omit [Fintype R] [Fintype R'] in
theorem gram_recD_mul_one_kronecker (cls : Rd → R) (v : R) {P : Matrix Sd Sd ℂ}
    (hP : Pᴴ * P = P) :
    (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ P))ᴴ *
        (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ P)) =
      ((1 : Matrix Rd Rd ℂ) ⊗ₖ P) * recD (indOf cls v) := by
  rw [conjTranspose_mul, conjTranspose_recD_indOf, conjTranspose_kronecker, conjTranspose_one,
    Matrix.mul_assoc, ← Matrix.mul_assoc (recD _) (recD _), recD_indOf_mul_self,
    recD_mul_one_kronecker, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hP]

omit [Fintype R'] in
/-- The projections onto the classes of the record preserve the squared norm in sum. -/
theorem sum_norm_sq_recD_indOf (cls : Rd → R) (x : StateSp (Rd × Sd) K) :
    ∑ v, ‖matB (recD (indOf cls v) : Matrix (Rd × Sd) (Rd × Sd) ℂ) (1 : K →L[ℂ] K) x‖ ^ 2 =
      ‖x‖ ^ 2 := by
  refine sum_norm_sq_matB_eq _ ?_ x
  simp only [conjTranspose_recD_indOf, recD_indOf_mul_self]
  exact sum_recD_indOf cls

/-- The projections of a block, controlled by the class of the record, preserve the squared norm
in sum. -/
theorem sum_norm_sq_ctrlProj (cls : Rd → R) {E : R → R' → Matrix Sd Sd ℂ}
    (hE1 : ∀ v, ∑ r', E v r' = 1) (hEp : ∀ v r', (E v r')ᴴ * E v r' = E v r')
    (x : StateSp (Rd × Sd) K) :
    ∑ v, ∑ r', ‖matB (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r'))
      (1 : K →L[ℂ] K) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← Fintype.sum_prod_type' (f := fun v r' =>
    ‖matB (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r')) (1 : K →L[ℂ] K) x‖ ^ 2)]
  refine sum_norm_sq_matB_eq _ ?_ x
  rw [Fintype.sum_prod_type]
  have h : ∀ v, ∑ r', (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r'))ᴴ *
      (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r')) = recD (indOf cls v) := fun v => by
    rw [sum_congr rfl fun r' _ => gram_recD_mul_one_kronecker cls v (hEp v r'), ← sum_mul,
      ← one_kronecker_sum, hE1, one_kronecker_one, Matrix.one_mul]
  simp only [h]
  exact sum_recD_indOf cls

/-- **The block law at the cut** (Gottesman, Section 15.8.3): if the decoded state `z` at the cut
on the good fault paths has the ideal conditional weights `κ`, then the state `z + b` with the bad
fault paths has them up to `4 e + 2 e ^ 2`. -/
theorem sum_abs_pure_le (cls : Rd → R) {E : R → R' → Matrix Sd Sd ℂ}
    (hE1 : ∀ v, ∑ r', E v r' = 1) (hEp : ∀ v r', (E v r')ᴴ * E v r' = E v r')
    {κ : R → R' → ℝ} (hκ0 : ∀ v r', 0 ≤ κ v r') (hκ1 : ∀ v, ∑ r', κ v r' ≤ 1)
    {z b : StateSp (Rd × Sd) K} {e : ℝ} (hn : ‖z + b‖ = 1) (hb : ‖b‖ ≤ e)
    (hz : ∀ v r', ‖matB (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r'))
      (1 : K →L[ℂ] K) z‖ ^ 2 = κ v r' * ‖matB (recD (indOf cls v)) (1 : K →L[ℂ] K) z‖ ^ 2) :
    ∑ v, ∑ r', |‖matB (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r'))
      (1 : K →L[ℂ] K) (z + b)‖ ^ 2 -
        κ v r' * ‖matB (recD (indOf cls v)) (1 : K →L[ℂ] K) (z + b)‖ ^ 2| ≤
      4 * e + 2 * e ^ 2 := by
  have h := sum_abs_sub_le_of_pure
    (fun v r' y => matB (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r')) (1 : K →L[ℂ] K) y)
    (fun v y => matB (recD (indOf cls v) : Matrix (Rd × Sd) (Rd × Sd) ℂ) (1 : K →L[ℂ] K) y)
    (fun _ _ y y' => map_add _ y y') (fun _ y y' => map_add _ y y') κ hκ0 hκ1
    (sum_norm_sq_ctrlProj cls hE1 hEp) (sum_norm_sq_recD_indOf cls) z b hz
  have he : 0 ≤ e := (norm_nonneg b).trans hb
  have hz1 : ‖z‖ ≤ 1 + e :=
    calc ‖z‖ = ‖(z + b) - b‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖z + b‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ 1 + e := by rw [hn]; linarith
  refine h.trans ?_
  rw [hn]
  calc 2 * ‖b‖ * (1 + ‖z‖) ≤ 2 * e * (1 + (1 + e)) := by gcongr
    _ = 4 * e + 2 * e ^ 2 := by ring

end Pure

/-! ### One block of measurements -/

section Step

variable {Rp Sp Rd Sd J R R' Λ : Type} [Fintype Rp] [DecidableEq Rp] [Fintype Sp]
  [DecidableEq Sp] [Fintype Rd] [DecidableEq Rd] [Fintype Sd] [DecidableEq Sd] [Fintype J]
  [DecidableEq R] [Fintype R'] [DecidableEq R'] [Fintype Λ]
  {H₀ H : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- **One block of measurements** (Gottesman, Section 15.8.3, Theorem 15.5). A simulation with
records in `Rp` and systems `Sp` is decoded by `D` to a circuit with records in `Rd` and systems
`Sd`, with junk `J`; `δ` decodes the record, and `Lg` maps operators on the systems of the circuit
to their logical operators. The fault-path operators `Wt Φ V` of the simulation insert an operator
`V` at a cut, and `Pt Φ` give the state at the cut; the multiplications by a function of the class
`cls ∘ δ` of the record before the cut commute with the steps after it (`hcaus`), and the weights of
the classes are those at the cut (`hpref`). The bad fault paths have the amplitude `e`. Let the
projections `E v r'` of the block outcome, inserted before the block in the runs with the records
of class `v`, give runs of the new class `r'` on the good fault paths (`hsupp`), and let the
decoded state at the cut on the good fault paths have the ideal conditional weights `κ v r'`
(`hpure`). Then the law of the new class is within `8 e + 3 e ^ 2` of the law of the old class
times `κ`. -/
theorem sum_abs_step_le [Finite R] {D : (Rp × Sp → ℂ) →ₗ[ℂ] ((Rd × Sd) × J → ℂ)}
    {δ : Rp → Rd} (hD : IsRecDecoder (fun p => δ p.1) Prod.fst D)
    {Lg : Matrix Sd Sd ℂ →ₗ[ℂ] Matrix Sp Sp ℂ} (hL1 : Lg 1 = 1)
    (hLu : ∀ U, Uᴴ * U = 1 → (Lg U)ᴴ * Lg U = 1)
    (hLD : ∀ U ξ, D (((1 : Matrix Rp Rp ℂ) ⊗ₖ Lg U) *ᵥ ξ) =
      actFst ((1 : Matrix Rd Rd ℂ) ⊗ₖ U) (D ξ))
    (Wt : Λ → Matrix (Rp × Sp) (Rp × Sp) ℂ →ₗ[ℂ] H₀ →L[ℂ] StateSp (Rp × Sp) H)
    (Pt : Λ → H₀ →L[ℂ] StateSp (Rp × Sp) H) (good : Λ → Prop) [DecidablePred good] (h₀ : H₀)
    {e : ℝ} (hnorm : ∀ V, Vᴴ * V = 1 → ‖∑ Φ, Wt Φ V h₀‖ = 1) (hnormP : ‖∑ Φ, Pt Φ h₀‖ = 1)
    (hbad : ∀ V, Vᴴ * V = 1 → ‖∑ Φ with ¬ good Φ, Wt Φ V h₀‖ ≤ e)
    (hbadP : ‖∑ Φ with ¬ good Φ, Pt Φ h₀‖ ≤ e)
    {cls : Rd → R} {cls' : Rd × Sd → R'} {tr : R' → R} (htr : ∀ y, cls y.1 = tr (cls' y))
    (hcaus : ∀ v V Φ, Wt Φ (recD (indOf (fun o => cls (δ o)) v) * V) h₀ =
      matB (recD (indOf (fun o => cls (δ o)) v)) 1 (Wt Φ V h₀))
    (hpref : ∀ v V, ‖matB (recD (indOf (fun o => cls (δ o)) v)) (1 : H →L[ℂ] H)
      (∑ Φ, Wt Φ V h₀)‖ = ‖matB (recD (indOf (fun o => cls (δ o)) v) * V) 1 (∑ Φ, Pt Φ h₀)‖)
    {E : R → R' → Matrix Sd Sd ℂ} (hE1 : ∀ v, ∑ r', E v r' = 1)
    (hEm : ∀ v r' r'', (E v r')ᴴ * E v r'' = if r' = r'' then E v r' else 0)
    (hsupp : ∀ Φ, good Φ → ∀ v r' (y : Rd × Sd), cls y.1 = v → cls' y ≠ r' →
      decI D hD.1 (Wt Φ ((1 : Matrix Rp Rp ℂ) ⊗ₖ Lg (E v r')) h₀) y = 0)
    {κ : R → R' → ℝ} (hκ0 : ∀ v r', 0 ≤ κ v r') (hκ1 : ∀ v, ∑ r', κ v r' ≤ 1)
    (hpure : ∀ v r', ‖matB (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r'))
      (1 : StateSp J H →L[ℂ] StateSp J H) (decI D hD.1 (∑ Φ with good Φ, Pt Φ h₀))‖ ^ 2 =
        κ v r' * ‖matB (recD (indOf cls v)) (1 : StateSp J H →L[ℂ] StateSp J H)
          (decI D hD.1 (∑ Φ with good Φ, Pt Φ h₀))‖ ^ 2) :
    ∑ r', |outDistQ cls' (decI D hD.1 (∑ Φ, Wt Φ 1 h₀)) r' -
      κ (tr r') r' * outDistQ (fun y => cls y.1) (decI D hD.1 (∑ Φ, Wt Φ 1 h₀)) (tr r')| ≤
      8 * e + 3 * e ^ 2 := by
  have := Fintype.ofFinite R
  have he : 0 ≤ e := (norm_nonneg _).trans hbadP
  have hEp : ∀ v r', (E v r')ᴴ * E v r' = E v r' := fun v r' =>
    (hEm v r' r').trans (ite_eq_left rfl)
  -- the vectors of a set of fault paths, linear in the inserted operator
  obtain ⟨F, hF⟩ : ∃ F : Finset Λ → Matrix (Rp × Sp) (Rp × Sp) ℂ →ₗ[ℂ] StateSp (Rp × Sp) H,
      ∀ s V, F s V = ∑ Φ ∈ s, Wt Φ V h₀ :=
    ⟨fun s => { toFun := fun V => ∑ Φ ∈ s, Wt Φ V h₀
                map_add' := fun V V' => by
                  simp only [map_add, _root_.add_apply, sum_add_distrib]
                map_smul' := fun c V => by
                  simp only [map_smul, _root_.smul_apply, smul_sum, RingHom.id_apply] },
      fun _ _ => rfl⟩
  have hFc : ∀ s v V, F s (recD (indOf (fun o => cls (δ o)) v) * V) =
      matB (recD (indOf (fun o => cls (δ o)) v)) 1 (F s V) := fun s v V => by
    rw [hF, hF, map_sum]
    exact sum_congr rfl fun Φ _ => hcaus v V Φ
  -- the inserted operators
  obtain ⟨Vr, hVr⟩ : ∃ Vr : R' → Matrix (Rp × Sp) (Rp × Sp) ℂ,
      ∀ r', Vr r' = ctrlOp (fun o => cls (δ o)) fun v => Lg (E v r') := ⟨_, fun _ => rfl⟩
  have hV1 : ∑ r', Vr r' = 1 := by
    have h := ctrlOp_sum_smul (S := Sp) (fun o => cls (δ o)) (fun _ : R' => (1 : ℂ))
      (fun r' v => Lg (E v r'))
    have h1 : ∀ v, ∑ r', Lg (E v r') = 1 := fun v => by rw [← map_sum, hE1, hL1]
    simp only [one_smul, h1] at h
    simp only [hVr]
    rw [← h]
    exact ctrlOp_one _
  have hVs : ∀ ε : R' → Bool,
      (∑ r', F2.boolSpin ℂ (ε r') • Vr r')ᴴ * (∑ r', F2.boolSpin ℂ (ε r') • Vr r') = 1 :=
        fun ε => by
    simp only [hVr]
    rw [← ctrlOp_sum_smul]
    refine ctrlOp_unitary _ _ fun v => ?_
    have hU : (∑ r', F2.boolSpin ℂ (ε r') • E v r')ᴴ * (∑ r', F2.boolSpin ℂ (ε r') • E v r') = 1 :=
      by
      rw [conjTranspose_sum, sum_mul_sum]
      simp only [conjTranspose_smul, star_sgn, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEm,
        smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true, sgn_mul_self, one_smul]
      exact hE1 v
    have e1 : ∑ r', F2.boolSpin ℂ (ε r') • Lg (E v r') = Lg (∑ r', F2.boolSpin ℂ (ε r') • E v r') :=
      by
      rw [map_sum]
      simp only [map_smul]
    rw [e1]
    exact hLu _ hU
  have hPV : ∀ v r', recD (indOf (fun o => cls (δ o)) v) * Vr r' =
      recD (indOf (fun o => cls (δ o)) v) * ((1 : Matrix Rp Rp ℂ) ⊗ₖ Lg (E v r')) :=
    fun v r' => by rw [hVr]; exact recD_mul_ctrlOp _ _ v
  -- the decoder
  have hdec : ∀ {M : Matrix (Rp × Sp) (Rp × Sp) ℂ} {N : Matrix (Rd × Sd) (Rd × Sd) ℂ},
      (∀ ξ, D (M *ᵥ ξ) = actFst N (D ξ)) → ∀ x : StateSp (Rp × Sp) H,
        decI D hD.1 (matB M 1 x) = matB N 1 (decI D hD.1 x) := fun h x => decH_matB h x
  have hPD : ∀ v ξ, D (recD (indOf (fun o => cls (δ o)) v) *ᵥ ξ) =
      actFst (recD (indOf cls v)) (D ξ) := fun v ξ => recD_decoder hD (indOf cls v) ξ
  have hED : ∀ v r' ξ, D ((recD (indOf (fun o => cls (δ o)) v) *
      ((1 : Matrix Rp Rp ℂ) ⊗ₖ Lg (E v r'))) *ᵥ ξ) =
        actFst (recD (indOf cls v) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E v r')) (D ξ) :=
    fun v r' ξ => by rw [← mulVec_mulVec, hPD, hLD, actFst_mul]
  -- the final state with the projections inserted, on the good and the bad fault paths
  have hΨ : F univ 1 = ∑ r', F univ (Vr r') := by rw [← map_sum, hV1]
  have hGB : ∀ r', F univ (Vr r') =
      F (univ.filter good) (Vr r') + F (univ.filter fun Φ => ¬ good Φ) (Vr r') := fun r' => by
    rw [hF, hF, hF]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hB2 : ∑ r', ‖F (univ.filter fun Φ => ¬ good Φ) (Vr r')‖ ^ 2 ≤ e ^ 2 :=
    sum_norm_sq_le_of_sgn _ fun ε => by
      have h : ∑ w, F2.boolSpin ℂ (ε w) • F (univ.filter fun Φ => ¬ good Φ) (Vr w) =
          F (univ.filter fun Φ => ¬ good Φ) (∑ w, F2.boolSpin ℂ (ε w) • Vr w) := by
        rw [map_sum]
        simp only [map_smul]
      rw [h, hF]
      exact hbad _ (hVs ε)
  have hn : ∑ r', ‖F univ (Vr r')‖ ^ 2 ≤ 1 ^ 2 :=
    sum_norm_sq_le_of_sgn _ fun ε => by
      have h : ∑ w, F2.boolSpin ℂ (ε w) • F univ (Vr w) = F univ (∑ w,
        F2.boolSpin ℂ (ε w) • Vr w) := by
        rw [map_sum]
        simp only [map_smul]
      rw [h, hF]
      exact (hnorm _ (hVs ε)).le
  -- the good parts have the new class
  have hGsupp : ∀ r' y, cls' y ≠ r' →
      decI D hD.1 (F (univ.filter good) (Vr r')) y = 0 := fun r' y hy => by
    rw [hVr, ctrlOp, map_sum, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    refine sum_eq_zero fun v _ => ?_
    rw [hFc, hdec (hPD v), matB_recD_apply]
    by_cases hv : cls y.1 = v
    · rw [hF, map_sum]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      rw [sum_eq_zero fun Φ hΦ => hsupp Φ (mem_filter.1 hΦ).2 v r' y hv hy, smul_zero]
    · rw [indOf, ite_eq_right hv, zero_smul]
  -- the two error terms
  obtain ⟨A, hA⟩ : ∃ A : R → R' → ℝ, ∀ r r', A r r' =
      |∑ y with cls y.1 = r ∧ cls' y = r', ‖decI D hD.1 (F univ 1) y‖ ^ 2 -
        ∑ y with cls y.1 = r, ‖(decI D hD.1 (F (univ.filter good) (Vr r')) +
          decI D hD.1 (F (univ.filter fun Φ => ¬ good Φ) (Vr r'))) y‖ ^ 2| :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : R → R' → ℝ, ∀ r r', B r r' =
      |‖matB (recD (indOf cls r) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E r r'))
        (1 : StateSp J H →L[ℂ] StateSp J H) (decI D hD.1 (∑ Φ, Pt Φ h₀))‖ ^ 2 -
        κ r r' * ‖matB (recD (indOf cls r)) (1 : StateSp J H →L[ℂ] StateSp J H)
          (decI D hD.1 (∑ Φ, Pt Φ h₀))‖ ^ 2| :=
    ⟨_, fun _ _ => rfl⟩
  -- the law against the weights with the projections inserted
  have hins : ∑ r, ∑ r', A r r' ≤ 4 * e + e ^ 2 := by
    simp only [hA]
    refine sum_abs_sub_le_of_insert (fun y : Rd × Sd => cls y.1) cls' (decI D hD.1 (F univ 1))
      (fun r' => decI D hD.1 (F (univ.filter good) (Vr r')))
      (fun r' => decI D hD.1 (F (univ.filter fun Φ => ¬ good Φ) (Vr r'))) hGsupp ?_ ?_ ?_ he ?_
      ?_
    · beta_reduce
      rw [hΨ, map_sum]
      exact sum_congr rfl fun r' _ => by rw [hGB, map_add]
    · rw [LinearIsometry.norm_map, hF]
      exact (hnorm 1 (by simp)).le
    · beta_reduce
      calc ∑ r', ‖decI D hD.1 (F (univ.filter good) (Vr r')) +
            decI D hD.1 (F (univ.filter fun Φ => ¬ good Φ) (Vr r'))‖ ^ 2 =
            ∑ r', ‖F univ (Vr r')‖ ^ 2 :=
          sum_congr rfl fun r' _ => by rw [← map_add, ← hGB, LinearIsometry.norm_map]
        _ ≤ 1 ^ 2 := hn
        _ = 1 := one_pow 2
    · beta_reduce
      rw [← map_sum, LinearIsometry.norm_map, ← map_sum, hV1, hF]
      exact hbad 1 (by simp)
    · beta_reduce
      simp only [LinearIsometry.norm_map]
      exact hB2
  -- the weights at the cut against the ideal conditional law
  have hc : decI D hD.1 (∑ Φ, Pt Φ h₀) = decI D hD.1 (∑ Φ with good Φ, Pt Φ h₀) +
      decI D hD.1 (∑ Φ with ¬ good Φ, Pt Φ h₀) := by
    rw [← map_add, sum_filter_add_sum_filter_not]
  have hpur : ∑ r, ∑ r', B r r' ≤ 4 * e + 2 * e ^ 2 := by
    simp only [hB]
    rw [hc]
    refine sum_abs_pure_le cls hE1 hEp hκ0 hκ1 ?_ ?_ hpure
    · rw [← hc, LinearIsometry.norm_map, hnormP]
    · rw [LinearIsometry.norm_map]
      exact hbadP
  -- the weights with the projections are those at the cut
  have ha : ∀ r r', ∑ y with cls y.1 = r,
      ‖(decI D hD.1 (F (univ.filter good) (Vr r')) +
        decI D hD.1 (F (univ.filter fun Φ => ¬ good Φ) (Vr r'))) y‖ ^ 2 =
      ‖matB (recD (indOf cls r) * ((1 : Matrix Rd Rd ℂ) ⊗ₖ E r r'))
        (1 : StateSp J H →L[ℂ] StateSp J H) (decI D hD.1 (∑ Φ, Pt Φ h₀))‖ ^ 2 :=
    fun r r' => by
      rw [← map_add, ← hGB]
      change outDistQ (fun y : Rd × Sd => cls y.1) _ r = _
      rw [← norm_sq_matB_recD_indOf, ← hdec (hPD r), LinearIsometry.norm_map, ← hFc, hPV, hFc,
        hF, hpref, ← hdec (hED r r'), LinearIsometry.norm_map]
  have hμ : ∀ r, outDistQ (fun y : Rd × Sd => cls y.1) (decI D hD.1 (F univ 1)) r =
      ‖matB (recD (indOf cls r)) (1 : StateSp J H →L[ℂ] StateSp J H)
        (decI D hD.1 (∑ Φ, Pt Φ h₀))‖ ^ 2 := fun r => by
    rw [← norm_sq_matB_recD_indOf, ← hdec (hPD r), LinearIsometry.norm_map, hF, hpref,
      Matrix.mul_one, ← hdec (hPD r), LinearIsometry.norm_map]
  have hcls : ∀ r', outDistQ cls' (decI D hD.1 (F univ 1)) r' =
      ∑ y with cls y.1 = tr r' ∧ cls' y = r', ‖decI D hD.1 (F univ 1) y‖ ^ 2 := fun r' => by
    unfold outDistQ
    exact sum_congr (filter_congr fun y _ => ⟨fun h => ⟨by rw [htr, h], h⟩, fun h => h.2⟩)
      fun _ _ => rfl
  -- one class at a time
  refine (sum_le_sum_sum_of_tr tr _ (fun r r' => A r r' + B r r')
    (fun r r' => by rw [hA, hB]; positivity) fun r' => ?_).trans ?_
  · beta_reduce
    rw [hA, hB, ha, ← hF univ 1, hcls, hμ]
    exact abs_sub_le _ _ _
  · rw [sum_congr rfl fun r _ => sum_add_distrib, sum_add_distrib]
    linarith

end Step

/-! ### All the blocks -/

/-- **The distance of the laws after all the blocks** (Gottesman, Theorem 15.5): let the classes
`R (i + 1)` of the records after the block `i` refine those before it along `tr i`, let the ideal
laws `π` be products of the ideal conditional laws `κ i` of the blocks, and let the law `μ (i + 1)`
after every block be within `b i` of the law `μ i` before it times `κ i`. Then the law after the
last block is within the sum of the `b i` of the ideal one, if the laws agree at the start. -/
theorem sum_abs_chain_le {R : ℕ → Type*} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (tr : ∀ i, R (i + 1) → R i) (μ π : ∀ i, R i → ℝ) (κ : ∀ i, R (i + 1) → ℝ)
    (hκ0 : ∀ i r', 0 ≤ κ i r') (hκ1 : ∀ i r, ∑ r' with tr i r' = r, κ i r' ≤ 1)
    (hπ : ∀ i r', π (i + 1) r' = κ i r' * π i (tr i r')) (b : ℕ → ℝ)
    (hstep : ∀ i, ∑ r', |μ (i + 1) r' - κ i r' * μ i (tr i r')| ≤ b i)
    (h0 : ∀ r, μ 0 r = π 0 r) :
    ∀ m, ∑ r, |μ m r - π m r| ≤ ∑ i ∈ range m, b i
  | 0 => by simp [h0]
  | m + 1 => by
    rw [sum_range_succ]
    refine (sum_abs_sub_le_of_kernel (tr m) (μ (m + 1)) (π (m + 1)) (κ m) (μ m) (π m) (hκ0 m)
      (hκ1 m) (hπ m)).trans ?_
    have := sum_abs_chain_le tr μ π κ hκ0 hκ1 hπ b hstep h0 m
    have h1 := hstep m
    linarith

end CausalLaw
