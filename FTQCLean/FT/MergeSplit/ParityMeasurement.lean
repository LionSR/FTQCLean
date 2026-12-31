/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MergeSplit.JointGadget

/-!
# Ideal measurements of parities of logical qubits

A matrix `δ` over `F2` gives the operators `∏ q, Z q ^ δ j q`, one for every row `j`. They commute,
and an ideal measurement of all of them leaves the coherences between basis states `x`, `y` with
`δ x = δ y`. The measurement of `Z₁ Z₂` (`LogicalQubits.measureZZ`) is the case of one row.

* `ParityMeasurement.parityMeasure δ`: the ideal measurement, with the outcomes in a register.
* `ParityMeasurement.logicalFlip`: a Pauli operator on the qubits and a flip of the register.
* `ParityMeasurement.jointProj`: the projectors on the joint values of commuting operators.
* `ParityMeasurement.readMap`: the state of the logical qubits after the measurement, from the
  logical operators that commute with the measured parities.
-/

open Finset Matrix IndependentNoise LogicalQubits FaultyOperation
open scoped ComplexOrder

namespace ParityMeasurement

variable {P S n : Type} [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] [Fintype n]

/-! ### Sums of signs -/

theorem sgn_sum {κ : Type*} (s : Finset κ) (f : κ → F2) :
    F2.sign ℂ (∑ i ∈ s, f i) = ∏ i ∈ s, F2.sign ℂ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, F2.sign_add, ih]

/-- The sum of the signs of all linear functions at a vector. -/
theorem sum_sgn_dotProduct (w : P → F2) :
    ∑ u : P → F2, F2.sign ℂ (u ⬝ᵥ w) = if w = 0 then (2 : ℂ) ^ Fintype.card P else 0 := by
  have h1 : ∑ u : P → F2, F2.sign ℂ (u ⬝ᵥ w) = ∏ q, ∑ x : F2, F2.sign ℂ (x * w q) := by
    rw [prod_univ_sum, Fintype.piFinset_univ]
    exact sum_congr rfl fun u _ => sgn_sum _ _
  have h2 : ∀ y : F2, ∑ x : F2, F2.sign ℂ (x * y) = if y = 0 then 2 else 0 := by
    intro y
    have h : ∀ g : F2 → ℂ, ∑ x, g x = g 0 + g 1 := Fin.sum_univ_two
    rw [h]
    rcases F2.eq_zero_or_eq_one y with rfl | rfl
    · simp only [mul_zero, F2.sign_zero, ite_true]
      norm_num
    · simp
  rw [h1, prod_congr rfl fun q _ => h2 (w q)]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨q, hq⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ q) (ite_eq_right hq)

/-! ### Joint projectors -/

/-- **The projector on the joint value `x`** of the operators `Z u`, which stand for the products
`∏ q, Z q ^ u q`. -/
noncomputable def jointProj (Z : (P → F2) → Matrix n n ℂ) (x : P → F2) : Matrix n n ℂ :=
  ((2 : ℂ) ^ Fintype.card P)⁻¹ • ∑ u, F2.sign ℂ (u ⬝ᵥ x) • Z u

/-- A joint projector moves through a matrix with a shift of its value. -/
theorem jointProj_mul_of_move {l : Type} [Fintype l] {L : (P → F2) → Matrix l l ℂ}
    {Z : (P → F2) → Matrix n n ℂ} {K : Matrix l n ℂ} {e : P → F2}
    (h : ∀ u, L u * K = F2.sign ℂ (u ⬝ᵥ e) • (K * Z u)) (x : P → F2) :
    jointProj L x * K = K * jointProj Z (x + e) := by
  unfold jointProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  refine congrArg _ (sum_congr rfl fun u _ => ?_)
  rw [Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, dotProduct_add, F2.sign_add]

/-- A Kraus operator with definite values contains the projector on these values. -/
theorem mul_jointProj_of_value {Z : (P → F2) → Matrix n n ℂ} {l : Type} {K : Matrix l n ℂ}
    {y : P → F2} (h : ∀ u, K * Z u = F2.sign ℂ (u ⬝ᵥ y) • K) (x : P → F2) :
    K * jointProj Z x = if y = x then K else 0 := by
  have h2 : ∀ y x : F2, y + x = 0 ↔ y = x := by decide
  have h1 : x + y = 0 ↔ y = x := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply]
    exact forall_congr' fun q => by rw [add_comm]; exact h2 _ _
  unfold jointProj
  rw [Matrix.mul_smul, Matrix.mul_sum]
  simp only [Matrix.mul_smul, h, smul_smul, ← F2.sign_add, ← dotProduct_add]
  rw [← sum_smul, sum_sgn_dotProduct]
  simp only [h1]
  split_ifs
  · rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  · rw [zero_smul, smul_zero]

/-- On an encoder through which the operators act as signs of `f`, the projector is the projector
on `f z = x`. -/
theorem jointProj_mul_encoder {Q : Type} [Fintype Q] [DecidableEq Q]
    {Z : (P → F2) → Matrix n n ℂ} {V : Matrix n Q ℂ} {f : Q → P → F2}
    (h : ∀ u, Z u * V = V * diagonal fun z => F2.sign ℂ (u ⬝ᵥ f z)) (x : P → F2) :
    jointProj Z x * V = V * diagonal fun z => if f z = x then (1 : ℂ) else 0 := by
  have h2 : ∀ y x : F2, x + y = 0 ↔ y = x := by decide
  have h1 : ∀ z, x + f z = 0 ↔ f z = x := fun z => by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply]
    exact forall_congr' fun q => h2 _ _
  unfold jointProj
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp only [Matrix.smul_mul, h, ← Matrix.mul_smul]
  rw [← Matrix.mul_sum, ← Matrix.mul_smul]
  congr 1
  ext z z'
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hz : z = z'
  · subst hz
    simp only [ite_true, ← F2.sign_add, ← dotProduct_add]
    rw [sum_sgn_dotProduct]
    simp only [h1]
    split_ifs
    · exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
    · exact mul_zero _
  · simp [hz]

/-! ### The ideal measurement -/

/-- The Kraus operators of the ideal measurement of parities: the projector on the outcome `o`,
which is written to the register. -/
def parityKraus (δ : Matrix S P F2) : KrausFamily (P → F2) ((S → F2) × (P → F2)) :=
  ⟨S → F2, fun o => of fun i x => if i = (o, x) ∧ δ *ᵥ x = o then 1 else 0⟩

/-- **The ideal measurement of the parities** `∏ q, Z q ^ δ j q` for all `j`, with the outcomes in a
register. -/
noncomputable def parityMeasure (δ : Matrix S P F2) : Matrix (P → F2) (P → F2) ℂ →ₗ[ℂ]
    Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ :=
  (parityKraus δ).map

theorem parityMeasure_apply (δ : Matrix S P F2) (X : Matrix (P → F2) (P → F2) ℂ)
    (i j : (S → F2) × (P → F2)) : parityMeasure δ X i j =
      if i.1 = j.1 ∧ δ *ᵥ i.2 = i.1 ∧ δ *ᵥ j.2 = j.1 then X i.2 j.2 else 0 := by
  have h : ∀ o : S → F2, ((parityKraus δ).op o * X * ((parityKraus δ).op o)ᴴ) i j =
      if (i.1 = o ∧ δ *ᵥ i.2 = o) ∧ j.1 = o ∧ δ *ᵥ j.2 = o then X i.2 j.2 else 0 := by
    intro o
    have h1 : ∀ i : (S → F2) × (P → F2), ∀ x, (parityKraus δ).op o i x =
        if x = i.2 then (if i.1 = o ∧ δ *ᵥ i.2 = o then 1 else 0) else 0 := by
      intro i x
      change (if i = (o, x) ∧ δ *ᵥ x = o then (1 : ℂ) else 0) = _
      by_cases hx : x = i.2
      · subst hx
        simp [Prod.ext_iff]
      · rw [ite_eq_right hx, ite_eq_right]
        rintro ⟨h2, -⟩
        exact hx (by rw [h2])
    rw [Matrix.mul_apply, sum_eq_single j.2]
    · rw [Matrix.mul_apply, sum_eq_single i.2]
      · rw [conjTranspose_apply, h1, h1, ite_eq_left rfl, ite_eq_left rfl]
        by_cases h2 : i.1 = o ∧ δ *ᵥ i.2 = o <;> by_cases h3 : j.1 = o ∧ δ *ᵥ j.2 = o <;>
          simp [h2, h3]
      · intro x _ hx
        rw [h1, ite_eq_right hx, zero_mul]
      · exact fun h => absurd (mem_univ _) h
    · intro x _ hx
      rw [conjTranspose_apply, h1, ite_eq_right hx, star_zero, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  rw [parityMeasure, KrausFamily.map_apply, Matrix.sum_apply]
  refine (sum_congr rfl fun o _ => h o).trans ?_
  change ∑ o : S → F2, _ = _
  rw [sum_eq_single i.1]
  · refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩
      exact ⟨h3.symm, h2, h4.trans h3.symm⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨rfl, h3⟩, h2.symm, h4.trans h2.symm⟩
  · intro o _ ho
    exact ite_eq_right fun h2 => ho h2.1.1.symm
  · exact fun h => absurd (mem_univ _) h

theorem trace_parityMeasure (δ : Matrix S P F2) (X : Matrix (P → F2) (P → F2) ℂ) :
    (parityMeasure δ X).trace = X.trace := by
  simp only [Matrix.trace, diag_apply, parityMeasure_apply, true_and, and_self]
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (δ *ᵥ x) (fun o _ ho => ite_eq_right (Ne.symm ho))
    fun h => absurd (mem_univ _) h]
  exact ite_eq_left rfl

/-- The ideal measurement is a quantum channel. -/
theorem isTP_parityKraus (δ : Matrix S P F2) : (parityKraus δ).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one]
  refine Matrix.ext_iff_trace_mul_right.2 fun X => ?_
  rw [← KrausFamily.trace_map_eq_trace_effect_mul, Matrix.one_mul]
  exact trace_parityMeasure δ X

theorem isCP_parityMeasure (δ : Matrix S P F2) : IsCP (parityMeasure δ) := isCP_map _

/-! ### Logical flips -/

/-- The unitary operator of a flip `d` of the register, the operators `X` on the qubits in `e` and
the operators `Z` on the qubits in `g`. -/
def flipMatrix (d : S → F2) (e g : P → F2) :
    Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ :=
  of fun i j => if j = i + (d, e) then F2.sign ℂ (g ⬝ᵥ i.2) else 0

/-- **Logical flips**, as a linear map. -/
def logicalFlip (d : S → F2) (e g : P → F2) :
    Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ →ₗ[ℂ]
      Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ :=
  sandwich (flipMatrix d e g) (flipMatrix d e g)

theorem logicalFlip_apply (d : S → F2) (e g : P → F2)
    (M : Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ) (i j : (S → F2) × (P → F2)) :
    logicalFlip d e g M i j = F2.sign ℂ (g ⬝ᵥ (i.2 + j.2)) * M (i + (d, e)) (j + (d, e)) := by
  rw [logicalFlip, sandwich_apply, Matrix.mul_apply, sum_eq_single (j + (d, e))]
  · rw [Matrix.mul_apply, sum_eq_single (i + (d, e))]
    · rw [conjTranspose_apply, dotProduct_add, F2.sign_add]
      simp only [flipMatrix, of_apply, ite_true, star_sgn]
      ring
    · intro x _ hx
      simp [flipMatrix, hx]
    · exact fun h => absurd (mem_univ _) h
  · intro x _ hx
    simp [flipMatrix, hx]
  · exact fun h => absurd (mem_univ _) h

omit [Fintype P] [DecidableEq P] [Fintype S] [DecidableEq S] in
theorem reg_add_self (i s : (S → F2) × (P → F2)) : i + s + s = i := by
  rw [add_assoc, show s + s = 0 from Prod.ext (F2.vec_add_self _) (F2.vec_add_self _), add_zero]

/-- The flips are unitary. -/
theorem flipMatrix_mul (d : S → F2) (e g : P → F2) :
    (flipMatrix d e g)ᴴ * flipMatrix d e g = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single (i + (d, e))]
  · rw [conjTranspose_apply, Matrix.one_apply]
    simp only [flipMatrix, of_apply, reg_add_self, ite_true, star_sgn]
    by_cases hij : i = j
    · rw [ite_eq_left hij.symm, ite_eq_left hij, F2.sign_mul_self]
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij, mul_zero]
  · intro x _ hx
    have h2 : flipMatrix d e g x i = 0 := ite_eq_right fun h3 => hx (by rw [h3, reg_add_self])
    rw [conjTranspose_apply, h2, star_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem isTP_flipMatrix (d : S → F2) (e g : P → F2) :
    (KrausFamily.single (flipMatrix d e g)).IsTP := by
  change ∑ _i : Unit, (flipMatrix d e g)ᴴ * flipMatrix d e g = 1
  rw [Fintype.sum_unique, flipMatrix_mul]

theorem logicalFlip_eq (d : S → F2) (e g : P → F2) :
    logicalFlip d e g = (KrausFamily.single (flipMatrix d e g)).map :=
  LinearMap.ext fun X => (KrausFamily.map_single _ X).symm

theorem isCP_logicalFlip (d : S → F2) (e g : P → F2) : IsCP (logicalFlip d e g) := by
  rw [logicalFlip_eq]
  exact isCP_map _

theorem trace_logicalFlip (d : S → F2) (e g : P → F2)
    (X : Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ) :
    (logicalFlip d e g X).trace = X.trace := by
  rw [logicalFlip_eq]
  exact KrausFamily.trace_map (isTP_flipMatrix d e g) X

theorem logicalFlip_zero : logicalFlip (0 : S → F2) (0 : P → F2) 0 = LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  ext i j
  rw [logicalFlip_apply, zero_dotProduct, F2.sign_zero, one_mul,
    show ((0 : S → F2), (0 : P → F2)) = 0 from rfl, add_zero, add_zero]
  rfl

theorem logicalFlip_comp (d d' : S → F2) (e e' g g' : P → F2) :
    logicalFlip d e g ∘ₗ logicalFlip d' e' g' = logicalFlip (d + d') (e + e') (g + g') := by
  refine LinearMap.ext fun Y => ?_
  ext i j
  rw [LinearMap.comp_apply, logicalFlip_apply, logicalFlip_apply, logicalFlip_apply, ← mul_assoc,
    ← F2.sign_add]
  have h1 : (i + (d, e)).2 + (j + (d, e)).2 = i.2 + j.2 := by
    rw [Prod.snd_add, Prod.snd_add, add_add_add_comm, F2.vec_add_self, add_zero]
  rw [h1, ← add_dotProduct, add_assoc, add_assoc]
  rfl

/-! ### The logical state from logical operators -/

/-- **The state of the logical qubits with the outcomes `y`.** The operators `Z u` stand for
`∏ q, Z q ^ u q`, and `X w` for `∏ q, X q ^ w q`. Only the operators `X w` with `δ w = 0` occur:
these commute with the measured parities. -/
noncomputable def readMap (δ : Matrix S P F2) (Z X : (P → F2) → Matrix n n ℂ) (y : S → F2) :
    Matrix n n ℂ →ₗ[ℂ] Matrix ((S → F2) × (P → F2)) ((S → F2) × (P → F2)) ℂ where
  toFun M := of fun i j => if (i.1 = y ∧ j.1 = y) ∧ δ *ᵥ (i.2 + j.2) = 0 then
    (X (i.2 + j.2) * jointProj Z i.2 * M).trace else 0
  map_add' M N := by
    ext i j
    simp only [of_apply, Matrix.add_apply]
    split_ifs
    · rw [Matrix.mul_add, trace_add]
    · rw [add_zero]
  map_smul' c M := by
    ext i j
    simp only [of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    · rw [mul_zero]

omit [DecidableEq S] in
theorem readMap_apply (δ : Matrix S P F2) (Z X : (P → F2) → Matrix n n ℂ) (y : S → F2)
    (M : Matrix n n ℂ) (i j : (S → F2) × (P → F2)) : readMap δ Z X y M i j =
      if (i.1 = y ∧ j.1 = y) ∧ δ *ᵥ (i.2 + j.2) = 0 then
        (X (i.2 + j.2) * jointProj Z i.2 * M).trace else 0 := rfl

section Channel

variable [DecidableEq n]

/-- **Logical operators**: representations of the vectors over `F2` by Hermitian matrices with the
relations of the Pauli operators `Z` and `X`. The operators `X` are only given on the kernel of
`δ`. -/
structure IsLogicalPair (δ : Matrix S P F2) (Z X : (P → F2) → Matrix n n ℂ) : Prop where
  /-- The operators `Z` are Hermitian. -/
  z_herm : ∀ u, (Z u)ᴴ = Z u
  /-- The empty product. -/
  z_zero : Z 0 = 1
  /-- Products of operators `Z`. -/
  z_add : ∀ u v, Z (u + v) = Z u * Z v
  /-- The operators `X` are Hermitian. -/
  x_herm : ∀ w, δ *ᵥ w = 0 → (X w)ᴴ = X w
  /-- The empty product. -/
  x_zero : X 0 = 1
  /-- Products of operators `X`. -/
  x_add : ∀ v w, δ *ᵥ v = 0 → δ *ᵥ w = 0 → X (v + w) = X v * X w
  /-- The Pauli relation. -/
  comm : ∀ u w, δ *ᵥ w = 0 → Z u * X w = F2.sign ℂ (u ⬝ᵥ w) • (X w * Z u)

variable {δ : Matrix S P F2} {Z X : (P → F2) → Matrix n n ℂ}

omit [Fintype S] [DecidableEq S] in
theorem IsLogicalPair.jointProj_herm (h : IsLogicalPair δ Z X) (x : P → F2) :
    (jointProj Z x)ᴴ = jointProj Z x := by
  unfold jointProj
  rw [conjTranspose_smul, conjTranspose_sum]
  simp only [conjTranspose_smul, h.z_herm, star_sgn]
  congr 1
  simp

omit [Fintype S] [DecidableEq S] in
theorem IsLogicalPair.jointProj_mul_self (h : IsLogicalPair δ Z X) (x : P → F2) :
    jointProj Z x * jointProj Z x = jointProj Z x := by
  refine (mul_jointProj_of_value (y := x) (fun u => ?_) x).trans (ite_eq_left rfl)
  unfold jointProj
  rw [Matrix.smul_mul, smul_comm (F2.sign ℂ _), Matrix.sum_mul]
  refine congrArg _ (Eq.trans ?_ (smul_sum (r := F2.sign ℂ (u ⬝ᵥ x))).symm)
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun v => ?_
  rw [Matrix.smul_mul, ← h.z_add, Equiv.coe_addRight, smul_smul, add_dotProduct, F2.sign_add,
    mul_left_comm, F2.sign_mul_self, mul_one]

omit [Fintype S] [DecidableEq S] in
theorem IsLogicalPair.sum_jointProj (h : IsLogicalPair δ Z X) : ∑ x, jointProj Z x = 1 := by
  unfold jointProj
  rw [← smul_sum, sum_comm]
  simp only [← Finset.sum_smul]
  have h1 : ∀ u : P → F2, ∑ x : P → F2, F2.sign ℂ (u ⬝ᵥ x) =
      if u = 0 then (2 : ℂ) ^ Fintype.card P else 0 := fun u => by
    rw [← sum_sgn_dotProduct]
    exact sum_congr rfl fun x _ => by rw [dotProduct_comm]
  simp only [h1, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
  rw [h.z_zero, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- The trace is the probability of the outcomes `y`, summed over `y`: all is recorded. -/
theorem IsLogicalPair.trace_readMap (h : IsLogicalPair δ Z X) (y : S → F2) (M : Matrix n n ℂ) :
    (readMap δ Z X y M).trace = M.trace := by
  simp only [Matrix.trace, diag_apply, readMap_apply, F2.vec_add_self, mulVec_zero, and_true,
    and_self]
  rw [Fintype.sum_prod_type, sum_eq_single y (fun o _ ho => sum_eq_zero fun x _ =>
    ite_eq_right ho) fun h => absurd (mem_univ _) h]
  simp only [ite_true, h.x_zero, Matrix.one_mul]
  change ∑ x, (jointProj Z x * M).trace = M.trace
  rw [← trace_sum, ← Matrix.sum_mul, h.sum_jointProj, Matrix.one_mul]

/-- The Kraus operators of `readMap`. -/
noncomputable def readKraus (δ : Matrix S P F2) (Z X : (P → F2) → Matrix n n ℂ) (y : S → F2)
    (r : P → F2) (k : n) : Matrix ((S → F2) × (P → F2)) n ℂ :=
  of fun i a => if i.1 = y ∧ δ *ᵥ (i.2 + r) = 0 then (X (i.2 + r) * jointProj Z i.2) k a else 0

omit [DecidableEq S] in
/-- **The map to the logical state is completely positive.** -/
theorem IsLogicalPair.isCP_readMap (h : IsLogicalPair δ Z X) (y : S → F2) :
    IsCP (readMap δ Z X y) := by
  classical
  set c := #{w : P → F2 | δ *ᵥ w = 0} with hc
  have hc0 : 0 < c := card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, mulVec_zero _⟩⟩
  have key : readMap δ Z X y = (((c : ℝ)⁻¹ : ℝ) : ℂ) • ∑ r : P → F2, ∑ k : n,
      sandwich (readKraus δ Z X y r k) (readKraus δ Z X y r k) := by
    refine LinearMap.ext fun M => ?_
    ext i j
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
      sandwich_apply]
    have h1 : ∀ r : P → F2, ∑ k, (readKraus δ Z X y r k * M * (readKraus δ Z X y r k)ᴴ) i j =
        if (i.1 = y ∧ δ *ᵥ (i.2 + r) = 0) ∧ j.1 = y ∧ δ *ᵥ (j.2 + r) = 0 then
          (X (i.2 + j.2) * jointProj Z i.2 * M).trace else 0 := by
      intro r
      by_cases hi : i.1 = y ∧ δ *ᵥ (i.2 + r) = 0
      swap
      · rw [ite_eq_right fun h' => hi h'.1]
        refine sum_eq_zero fun k _ => ?_
        rw [Matrix.mul_apply]
        refine sum_eq_zero fun a _ => ?_
        rw [Matrix.mul_apply, sum_eq_zero, zero_mul]
        intro a _
        simp only [readKraus, of_apply]
        rw [ite_eq_right hi, zero_mul]
      by_cases hj : j.1 = y ∧ δ *ᵥ (j.2 + r) = 0
      swap
      · rw [ite_eq_right fun h' => hj h'.2]
        refine sum_eq_zero fun k _ => ?_
        rw [Matrix.mul_apply]
        refine sum_eq_zero fun a _ => ?_
        simp only [readKraus, conjTranspose_apply, of_apply]
        rw [ite_eq_right hj, star_zero, mul_zero]
      rw [ite_eq_left ⟨hi, hj⟩]
      set A := X (i.2 + r) * jointProj Z i.2 with hA
      set B := X (j.2 + r) * jointProj Z j.2 with hB
      have h2 : ∀ k, (readKraus δ Z X y r k * M * (readKraus δ Z X y r k)ᴴ) i j =
          (A * M * Bᴴ) k k := by
        intro k
        simp only [Matrix.mul_apply, readKraus, conjTranspose_apply, of_apply, ite_eq_left hi,
          ite_eq_left hj, hA, hB]
      rw [sum_congr rfl fun k _ => h2 k]
      change (A * M * Bᴴ).trace = _
      have hij : i.2 + j.2 = (j.2 + r) + (i.2 + r) := by
        rw [add_add_add_comm, F2.vec_add_self, add_zero, add_comm]
      have hw : δ *ᵥ (i.2 + j.2) = 0 := by rw [hij, mulVec_add, hi.2, hj.2, add_zero]
      have hQ : jointProj Z j.2 * X (i.2 + j.2) = X (i.2 + j.2) * jointProj Z i.2 := by
        rw [jointProj_mul_of_move fun u => h.comm u _ hw, add_comm i.2, ← add_assoc,
          F2.vec_add_self, zero_add]
      rw [trace_mul_comm, ← Matrix.mul_assoc, hB, conjTranspose_mul, h.jointProj_herm,
        h.x_herm _ hj.2, hA]
      congr 2
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (X _) (X _), ← h.x_add _ _ hj.2 hi.2, ← hij,
        ← Matrix.mul_assoc, hQ, Matrix.mul_assoc, h.jointProj_mul_self]
    rw [sum_congr rfl fun r _ => h1 r, readMap_apply]
    by_cases hy : i.1 = y ∧ j.1 = y
    swap
    · rw [ite_eq_right fun h' => hy h'.1, sum_eq_zero, smul_zero]
      exact fun r _ => ite_eq_right fun h' => hy ⟨h'.1.1, h'.2.1⟩
    by_cases hw : δ *ᵥ (i.2 + j.2) = 0
    · have h3 : ∀ r : P → F2, ((i.1 = y ∧ δ *ᵥ (i.2 + r) = 0) ∧ j.1 = y ∧ δ *ᵥ (j.2 + r) = 0) ↔
          δ *ᵥ (i.2 + r) = 0 := by
        intro r
        refine ⟨fun h' => h'.1.2, fun h' => ⟨⟨hy.1, h'⟩, hy.2, ?_⟩⟩
        have h4 : j.2 + r = (i.2 + j.2) + (i.2 + r) := by
          rw [add_add_add_comm, F2.vec_add_self, zero_add]
        rw [h4, mulVec_add, hw, h', add_zero]
      simp only [h3]
      rw [ite_eq_left ⟨hy, hw⟩, ← sum_filter, sum_const]
      have h5 : #{r : P → F2 | δ *ᵥ (i.2 + r) = 0} = c := by
        refine card_bij (fun r _ => i.2 + r) (fun r hr => ?_) (fun r _ r' _ hr => ?_)
          fun w hw' => ⟨i.2 + w, ?_, ?_⟩
        · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2⟩
        · exact add_left_cancel hr
        · rw [mem_filter, ← add_assoc, F2.vec_add_self, zero_add]
          exact ⟨mem_univ _, (mem_filter.1 hw').2⟩
        · rw [← add_assoc, F2.vec_add_self, zero_add]
      rw [h5, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hc0.ne'), one_smul]
    · rw [ite_eq_right fun h' => hw h'.2, sum_eq_zero, smul_zero]
      refine fun r _ => ite_eq_right fun h' => hw ?_
      have h4 : i.2 + j.2 = (i.2 + r) + (j.2 + r) := by
        rw [add_add_add_comm, F2.vec_add_self, add_zero]
      rw [h4, mulVec_add, h'.1.2, h'.2.2, add_zero]
  rw [key]
  refine (IsCP.sum _ fun r _ => IsCP.sum _ fun k _ => ?_).smul (by positivity)
  have h6 : sandwich (readKraus δ Z X y r k) (readKraus δ Z X y r k) =
      (KrausFamily.single (readKraus δ Z X y r k)).map :=
    LinearMap.ext fun X => (KrausFamily.map_single _ X).symm
  rw [h6]
  exact isCP_map _

end Channel

end ParityMeasurement
