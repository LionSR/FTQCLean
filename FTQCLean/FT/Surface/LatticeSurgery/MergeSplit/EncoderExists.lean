/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.LogicalChannel

/-!
# An encoder of two qubits in the two patches exists

* `LogicalQubits.exists_logicalBasis`: from one state that is fixed by a set of operators, and from
  logical operators with the relations of `Z₁`, `Z₂`, `X₁`, `X₂` that commute with this set, one
  gets an encoder of two qubits.
* `FowlerCircuit.exists_isEncoder`: **an encoder of two logical qubits in the two patches**. So the
  theorems on merge and split hold for every state of two logical qubits.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
open scoped ComplexOrder

namespace LogicalQubits

section Abstract

variable {n : Type} [Fintype n] [DecidableEq n] {A₁ A₂ X₁ X₂ : Matrix n n ℂ}

theorem IsSign.bpow_add {X : Matrix n n ℂ} (h : IsSign X) (x y : F2) :
    bpow X x * bpow X y = bpow X (x + y) := by
  have h1 : ¬ ((0 : F2) = 1) := by decide
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    simp [bpow, h1, show (1 : F2) + 1 = 0 from rfl, h.sq]

theorem bpow_comm {A X : Matrix n n ℂ} (h : A * X = X * A) (x : F2) :
    A * bpow X x = bpow X x * A := by
  unfold bpow
  split_ifs
  · exact h
  · rw [Matrix.one_mul, Matrix.mul_one]

theorem mul_bpow_of_anti {A X : Matrix n n ℂ} (h : A * X = F2.sign ℂ 1 • (X * A)) (x : F2) :
    A * bpow X x = F2.sign ℂ x • (bpow X x * A) := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl
  · rw [bpow, ite_eq_right (by decide), Matrix.mul_one, Matrix.one_mul, F2.sign_zero, one_smul]
  · rw [bpow, ite_eq_left rfl, h]

omit [DecidableEq n] in
/-- Every vector that is not zero has a multiple of norm one. -/
theorem exists_smul_unit {v : n → ℂ} (hv : v ≠ 0) : ∃ s : ℂ, star (s • v) ⬝ᵥ (s • v) = 1 := by
  obtain ⟨hN0, hN1⟩ := Complex.pos_iff.1 (dotProduct_star_self_pos_iff.2 hv)
  set N := star v ⬝ᵥ v with hN
  refine ⟨(((√N.re)⁻¹ : ℝ) : ℂ), ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← hN,
    RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt hN0.le]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, inv_mul_cancel₀ hN0.ne', Complex.one_re]
  · rw [Complex.im_ofReal_mul, ← hN1, mul_zero, Complex.one_im]

/-- Eigenvectors with different signs are orthogonal. -/
theorem inner_eq_zero_of_eigen {A : Matrix n n ℂ} (hA : IsSign A) {u v : n → ℂ} {a c : F2}
    (hu : A *ᵥ u = F2.sign ℂ a • u) (hv : A *ᵥ v = F2.sign ℂ c • v) (h : a ≠ c) : star u ⬝ᵥ v = 0 :=
      by
  have h1 := hA.bpow_norm 1 u v
  rw [bpow, ite_eq_left rfl, hu, hv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    F2.star_sign, ← F2.sign_add] at h1
  have h2 : ∀ a c : F2, a ≠ c → a + c = 1 := by decide
  rw [h2 _ _ h, F2.sign_one, neg_one_smul] at h1
  exact self_eq_neg.1 h1.symm

/-- **An encoder from one state and the logical operators.** The operators in `S` commute with the
logical operators and fix the state `ψ`. Then they fix all encoded states. -/
theorem exists_logicalBasis (hA₁ : IsSign A₁) (hA₂ : IsSign A₂) (hX₁ : IsSign X₁) (hX₂ : IsSign X₂)
    (hA : A₁ * A₂ = A₂ * A₁) (hX : X₁ * X₂ = X₂ * X₁) (h₁₁ : A₁ * X₁ = F2.sign ℂ 1 • (X₁ * A₁))
    (h₁₂ : A₁ * X₂ = X₂ * A₁) (h₂₁ : A₂ * X₁ = X₁ * A₂) (h₂₂ : A₂ * X₂ = F2.sign ℂ 1 • (X₂ * A₂))
    {S : Set (Matrix n n ℂ)} (hS : ∀ P ∈ S, P * A₁ = A₁ * P ∧ P * A₂ = A₂ * P ∧ P * X₁ = X₁ * P ∧
      P * X₂ = X₂ * P) {ψ : n → ℂ} (hψ : ψ ≠ 0) (hfix : ∀ P ∈ S, P *ᵥ ψ = ψ) :
    ∃ V : Matrix n (F2 × F2) ℂ, IsLogicalBasis A₁ A₂ (X₁ * X₂) V ∧
      ∀ P ∈ S, ∀ φ, P *ᵥ (V *ᵥ φ) = V *ᵥ φ := by
  -- the flips
  set F : F2 × F2 → Matrix n n ℂ := fun z => bpow X₁ z.1 * bpow X₂ z.2 with hF
  have hFadd : ∀ y z, F y * F z = F (y + z) := by
    intro y z
    have h1 : bpow X₂ y.2 * bpow X₁ z.1 = bpow X₁ z.1 * bpow X₂ y.2 :=
      bpow_comm (bpow_comm hX y.2).symm z.1
    calc F y * F z = bpow X₁ y.1 * (bpow X₂ y.2 * bpow X₁ z.1) * bpow X₂ z.2 := by
          simp only [hF, Matrix.mul_assoc]
      _ = (bpow X₁ y.1 * bpow X₁ z.1) * (bpow X₂ y.2 * bpow X₂ z.2) := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = F (y + z) := by rw [hX₁.bpow_add, hX₂.bpow_add]; rfl
  have hF0 : F 0 = 1 := by simp [hF, bpow]
  have hFn : ∀ z u v, star (F z *ᵥ u) ⬝ᵥ (F z *ᵥ v) = star u ⬝ᵥ v := by
    intro z u v
    simp only [hF, ← mulVec_mulVec]
    rw [hX₁.bpow_norm, hX₂.bpow_norm]
  have hAF₁ : ∀ z, A₁ * F z = F2.sign ℂ z.1 • (F z * A₁) := by
    intro z
    rw [hF]
    simp only
    rw [← Matrix.mul_assoc, mul_bpow_of_anti h₁₁, Matrix.smul_mul, Matrix.mul_assoc,
      bpow_comm h₁₂, Matrix.mul_assoc]
  have hAF₂ : ∀ z, A₂ * F z = F2.sign ℂ z.2 • (F z * A₂) := by
    intro z
    rw [hF]
    simp only
    rw [← Matrix.mul_assoc, bpow_comm h₂₁, Matrix.mul_assoc, mul_bpow_of_anti h₂₂,
      Matrix.mul_smul, Matrix.mul_assoc]
  -- a joint eigenvector of `A₁` and `A₂`
  obtain ⟨x, hx⟩ : ∃ x : F2 × F2, proj A₁ x.1 *ᵥ (proj A₂ x.2 *ᵥ ψ) ≠ 0 := by
    by_contra h
    push Not at h
    refine hψ ?_
    have h1 : ∀ y, proj A₂ y *ᵥ ψ = 0 := fun y => by
      rw [← one_mulVec (proj A₂ y *ᵥ ψ), ← proj_add_proj A₁, add_mulVec, h (0, y), h (1, y),
        add_zero]
    rw [← one_mulVec ψ, ← proj_add_proj A₂, add_mulVec, h1, h1, add_zero]
  set v := proj A₁ x.1 *ᵥ (proj A₂ x.2 *ᵥ ψ) with hv
  have heig : ∀ {A : Matrix n n ℂ}, IsSign A → ∀ z, A * proj A z = F2.sign ℂ z • proj A z := by
    intro A hA z
    rw [proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hA.sq,
      smul_comm (F2.sign ℂ z), smul_add (F2.sign ℂ z), smul_smul (F2.sign ℂ z) (F2.sign ℂ z),
        F2.sign_mul_self, one_smul,
      add_comm]
  have hv₁ : A₁ *ᵥ v = F2.sign ℂ x.1 • v := by
    rw [hv, mulVec_mulVec, heig hA₁, smul_mulVec]
  have hv₂ : A₂ *ᵥ v = F2.sign ℂ x.2 • v := by
    rw [hv, mulVec_mulVec, mul_proj_comm (A := A₂) hA.symm, ← mulVec_mulVec, mulVec_mulVec _ A₂,
      heig hA₂, smul_mulVec, mulVec_smul]
  obtain ⟨s, hs⟩ := exists_smul_unit hx
  -- the encoded basis states
  set w : F2 × F2 → n → ℂ := fun z => F (z + x) *ᵥ (s • v) with hw
  have hw₁ : ∀ z, A₁ *ᵥ w z = F2.sign ℂ z.1 • w z := by
    intro z
    simp only [hw]
    rw [mulVec_mulVec, hAF₁, smul_mulVec, ← mulVec_mulVec, mulVec_smul, hv₁, smul_comm s,
      mulVec_smul, smul_smul, ← F2.sign_add, Prod.fst_add, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]
  have hw₂ : ∀ z, A₂ *ᵥ w z = F2.sign ℂ z.2 • w z := by
    intro z
    simp only [hw]
    rw [mulVec_mulVec, hAF₂, smul_mulVec, ← mulVec_mulVec, mulVec_smul, hv₂, smul_comm s,
      mulVec_smul, smul_smul, ← F2.sign_add, Prod.snd_add, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]
  have hwx : ∀ z, (X₁ * X₂) *ᵥ w z = w (z + (1, 1)) := by
    intro z
    have h1 : X₁ * X₂ = F (1, 1) := by simp [hF, bpow]
    simp only [hw]
    rw [mulVec_mulVec, h1, hFadd]
    congr 2
    abel
  have hVφ : ∀ φ : F2 × F2 → ℂ, (of fun i z => w z i : Matrix n (F2 × F2) ℂ) *ᵥ φ =
      ∑ z, φ z • w z := by
    intro φ
    funext i
    refine Eq.trans ?_ (Finset.sum_apply i univ fun z => φ z • w z).symm
    change ∑ z, w z i * φ z = ∑ z, φ z * w z i
    exact sum_congr rfl fun z _ => mul_comm _ _
  refine ⟨of fun i z => w z i, ⟨?_, fun φ => ?_, fun φ => ?_, fun φ => ?_⟩, fun P hP φ => ?_⟩
  · ext z z'
    have h1 : ((of fun i z => w z i : Matrix n (F2 × F2) ℂ)ᴴ * of fun i z => w z i) z z' =
        star (w z) ⬝ᵥ w z' := rfl
    rw [h1, Matrix.one_apply]
    split_ifs with h
    · rw [h]
      simp only [hw]
      rw [hFn, hs]
    · by_cases h2 : z.1 = z'.1
      · exact inner_eq_zero_of_eigen hA₂ (hw₂ z) (hw₂ z') fun h3 => h (Prod.ext h2 h3)
      · exact inner_eq_zero_of_eigen hA₁ (hw₁ z) (hw₁ z') h2
  · rw [hVφ, hVφ, mulVec_sum]
    exact sum_congr rfl fun z _ => by rw [mulVec_smul, hw₁, smul_smul, mul_comm]
  · rw [hVφ, hVφ, mulVec_sum]
    exact sum_congr rfl fun z _ => by rw [mulVec_smul, hw₂, smul_smul, mul_comm]
  · rw [hVφ, hVφ, mulVec_sum]
    refine Fintype.sum_equiv (Equiv.addRight (1, 1)) _ _ fun z => ?_
    have h1 : ∀ z : F2 × F2, z + (1, 1) + (1, 1) = z := by decide
    rw [mulVec_smul, hwx, Equiv.coe_addRight, h1]
  · obtain ⟨p₁, p₂, p₃, p₄⟩ := hS P hP
    rw [hVφ, mulVec_sum]
    refine sum_congr rfl fun z _ => ?_
    have h1 : ∀ {M : Matrix n n ℂ} {u : n → ℂ}, P * M = M * P → P *ᵥ u = u →
        P *ᵥ (M *ᵥ u) = M *ᵥ u := by
      intro M u hM hu
      rw [mulVec_mulVec, hM, ← mulVec_mulVec, hu]
    have h2 : ∀ {A : Matrix n n ℂ} (z : F2), P * A = A * P → P * proj A z = proj A z * P := by
      intro A z h
      exact mul_proj_comm h z
    rw [mulVec_smul]
    refine congrArg _ ?_
    simp only [hw, hF, ← mulVec_mulVec]
    refine h1 (bpow_comm p₃ _) (h1 (bpow_comm p₄ _) ?_)
    rw [mulVec_smul]
    exact congrArg _ (h1 (h2 _ p₁) (h1 (h2 _ p₂) (hfix P hP)))

end Abstract

end LogicalQubits

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-- The part of the preserved operator on one patch: the data qubits `h 0 Y` with `Y ≤ k` for the
first patch (`0`), and the others for the second patch (`1`). -/
def halfParity (k : ℕ) (j : Fin 2) : Qubit m T → F2
  | .h X Y => if X.val = 0 ∧ (Y.val ≤ k ↔ j = 0) then 1 else 0
  | _ => 0

theorem halfParity_add : (halfParity k 0 + halfParity k 1 : Qubit m T → F2) = obsParity := by
  funext q
  cases q with
  | h X Y =>
    simp only [Pi.add_apply, halfParity, obsParity]
    by_cases h1 : X.val = 0 <;> by_cases h2 : Y.val ≤ k <;> simp [h1, h2]
  | _ => rfl

open Classical in
/-- The form of two operators of different bases that have no common qubits `v`. -/
theorem form_eq_sum_h {r r' : Qubit m T → F2} (hr : ∀ t X Y, r (.xa t X Y) = 0)
    (hr' : ∀ t X Y, r' (.xa t X Y) = 0) (hv : ∀ i j, r (.v i j) * r' (.v j i) = 0) :
    Symp.form (startOp b r).toSymp (startOp b.other r').toSymp =
      ∑ X, ∑ Y, r (.h X Y) * r' (.h Y X) := by
  rw [form_startOp_transpose hr hr', ← Fintype.sum_prod_type' fun X Y => r (.h X Y) * r' (.h Y X)]
  let e : Fin (m + 1) × Fin (m + 1) → Qubit m T := fun x => .h x.1 x.2
  have he : Function.Injective e := fun x y h => by
    have h1 := (Qubit.h.injEq _ _ _ _).mp h
    exact Prod.ext h1.1 h1.2
  refine (sum_subset (subset_univ (univ.image e)) fun q _ hq => ?_).symm.trans
    ((sum_image he.injOn).trans (sum_congr rfl fun x _ => ite_eq_left trivial))
  cases q with
  | h X Y => exact absurd (mem_image.2 ⟨(X, Y), mem_univ _, rfl⟩) hq
  | v i j => exact (ite_eq_left trivial).trans (hv i j)
  | _ => exact ite_eq_right fun h => h

/-- A sum over two neighbours. -/
theorem sum_neighbours (i : Fin m) (g : Fin (m + 1) → F2) :
    ∑ X : Fin (m + 1), (if X.val = i ∨ X.val = i + 1 then g X else 0) =
      g i.castSucc + g i.succ := by
  rw [Fintype.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ).ne fun X hX => ?_]
  · simp
  · refine ite_eq_right fun h => ?_
    rcases h with h | h
    · exact hX.1 (Fin.ext h)
    · exact hX.2 (Fin.ext h)

/-- The parts of the preserved operator commute with the checks of the measured basis. -/
theorem form_half_check (j : Fin 2) (i : Fin m) (Y' : Fin (m + 1)) (hi : i.val ≠ k) :
    Symp.form (startOp b (halfParity k j : Qubit m T → F2)).toSymp
      (startOp b.other (checkSupport i Y')).toSymp = 0 := by
  rw [form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => zero_mul _]
  refine sum_eq_zero fun X _ => ?_
  have h1 : ∀ Y, halfParity k j (.h X Y : Qubit m T) * checkSupport i Y' (.h Y X : Qubit m T) =
      if Y.val = i ∨ Y.val = i + 1 then
        (if X.val = 0 ∧ (Y.val ≤ k ↔ j = 0) then 1 else 0) * (if X = Y' then 1 else 0) else 0 := by
    intro Y
    simp only [halfParity, checkSupport]
    by_cases h2 : Y.val = i ∨ Y.val = i + 1 <;> simp [h2]
  rw [sum_congr rfl fun Y _ => h1 Y, sum_neighbours]
  have h2 : (i.castSucc.val ≤ k) = (i.succ.val ≤ k) := by
    simp only [Fin.val_castSucc, Fin.val_succ, eq_iff_iff]
    omega
  simp only [h2]
  exact CharTwo.add_self_eq_zero _

/-- The logical operators of the measured basis commute with the checks of the other basis. -/
theorem form_check_read (j : Fin 2) (i : Fin m) (Y : Fin (m + 1)) :
    Symp.form (startOp b (patchCheck k i Y : Qubit m T → F2)).toSymp
      (startOp b.other (surgeryParity k j.castSucc)).toSymp = 0 := by
  rw [form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => by fin_cases j <;> rfl)
    fun _ _ => by fin_cases j <;> exact mul_zero _, sum_comm]
  refine sum_eq_zero fun Z _ => ?_
  have h0 : ∀ X, surgeryParity k j.castSucc (.h Z X : Qubit m T) =
      surgeryParity k j.castSucc (.h Z 0 : Qubit m T) := by
    intro X
    fin_cases j <;> rfl
  have h1 : ∀ X, patchCheck k i Y (.h X Z : Qubit m T) *
      surgeryParity k j.castSucc (.h Z X : Qubit m T) = if X.val = i ∨ X.val = i + 1 then
        (if Z = Y then 1 else 0) * surgeryParity k j.castSucc (.h Z 0 : Qubit m T) else 0 := by
    intro X
    rw [h0]
    simp only [patchCheck, checkSupport]
    by_cases h2 : X.val = i ∨ X.val = i + 1 <;> simp [h2]
  rw [sum_congr rfl fun X _ => h1 X, sum_neighbours, CharTwo.add_self_eq_zero]

/-- The parts of the preserved operator cross the logical operator of the same patch once, and
that of the other patch not at all. -/
theorem form_half_read (hk : k < m) (j j' : Fin 2) :
    Symp.form (startOp b (halfParity k j : Qubit m T → F2)).toSymp
      (startOp b.other (surgeryParity k j'.castSucc)).toSymp = if j = j' then 1 else 0 := by
  rw [form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => by fin_cases j' <;> rfl)
    fun _ _ => zero_mul _]
  let y : Fin (m + 1) := ![0, Fin.last m] j'
  have hy : ∀ X Y : Fin (m + 1), surgeryParity k j'.castSucc (.h Y X : Qubit m T) =
      if Y = y then 1 else 0 := by
    intro X Y
    fin_cases j'
    · exact if_congr (Fin.ext_iff (b := (0 : Fin (m + 1)))).symm rfl rfl
    · exact if_congr (Fin.ext_iff (b := Fin.last m)).symm rfl rfl
  have hyk : (y.val ≤ k ↔ j = 0) ↔ j = j' := by
    fin_cases j' <;> fin_cases j <;> simp [y] <;> omega
  rw [sum_eq_single 0]
  · rw [sum_eq_single y]
    · rw [hy, ite_eq_left rfl, mul_one]
      exact if_congr ((and_iff_right rfl).trans hyk) rfl rfl
    · intro Y _ hY
      rw [hy, ite_eq_right hY, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  · intro X _ hX
    refine sum_eq_zero fun Y _ => mul_eq_zero_of_left (ite_eq_right fun h => hX (Fin.ext h.1)) _
  · exact fun h => absurd (mem_univ _) h

/-- An operator on the data qubits commutes with the ancillas of the other basis. -/
theorem form_ancilla_other (r : Fin (T + 1)) (i : Fin m) (Y : Fin (m + 1)) {r' : Qubit m T → F2}
    (hr' : ∀ t X Y, r' (.xa t X Y) = 0) :
    Symp.form (startOp b r').toSymp
      (startOp b.other (Pi.single (Qubit.za r i Y) 1 : Qubit m T → F2)).toSymp = 0 := by
  classical
  rw [form_startOp_transpose hr' (fun _ _ _ => rfl)]
  refine sum_eq_zero fun q _ => ?_
  cases q with
  | h X Y' =>
    exact (ite_eq_left trivial).trans
      (mul_eq_zero_of_right _ (Pi.single_eq_of_ne (by rintro ⟨⟩) _))
  | v X Y' =>
    exact (ite_eq_left trivial).trans
      (mul_eq_zero_of_right _ (Pi.single_eq_of_ne (by rintro ⟨⟩) _))
  | _ => exact ite_eq_right fun h => h

/-- The operators that fix the inputs of the joint measurement. -/
def inputChecks (b : CheckBasis) (m T k : ℕ) : Set (Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) :=
  {P | (∃ i Y, P = Pauli.toMatrix (startOp b (patchCheck k i Y))) ∨
    (∃ r i Y, P = Pauli.toMatrix (startOp b (Pi.single (Qubit.za r i Y) 1))) ∨
    (∃ (i : Fin m) (Y : _), i.val ≠ k ∧ P = Pauli.toMatrix (startOp b.other (checkSupport i Y))) ∨
    (∃ r i Y, P = Pauli.toMatrix (startOp b.other (Pi.single (Qubit.za r i Y) 1))) ∨
    ∃ i Y : Fin m, Y.val = k ∧ P = Pauli.toMatrix (startOp b (Pi.single (Qubit.v i Y) 1))}

/-- The logical operators of the measured basis commute with the qubits of the seam. -/
theorem form_seam_read (j : Fin 2) (i Y : Fin m) :
    Symp.form (startOp b (Pi.single (Qubit.v i Y) 1 : Qubit m T → F2)).toSymp
      (startOp b.other (surgeryParity k j.castSucc)).toSymp = 0 := by
  rw [form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => by fin_cases j <;> rfl)
    fun _ _ => by fin_cases j <;> exact mul_zero _]
  exact sum_eq_zero fun X _ => sum_eq_zero fun Z _ =>
    mul_eq_zero_of_left (Pi.single_eq_of_ne (by rintro ⟨⟩) _) _

/-- An encoder of two logical qubits in the two patches, with the qubits of the seam in the state
`|0⟩` of the basis `b`. -/
theorem exists_isEncoder_seam (b : CheckBasis) (T : ℕ) (hk : k < m) :
    ∃ V, IsEncoder b m T k V ∧ ∀ i Y : Fin m, Y.val = k → ∀ φ, Pauli.toMatrix
      (startOp b (Pi.single (Qubit.v i Y) 1)) *ᵥ (V *ᵥ φ) = V *ᵥ φ := by
  obtain ⟨ψ, h, h', hs⟩ := exists_input_seam b m T k
  have hψ : ψ ≠ 0 := by
    rintro rfl
    have h1 := h.norm
    rw [dotProduct_zero] at h1
    exact zero_ne_one h1
  have hr : ∀ (j : Fin 2) t X Y, surgeryParity k j.castSucc (.xa t X Y : Qubit m T) = 0 :=
    fun j _ _ _ => by fin_cases j <;> rfl
  -- the relation of a logical operator of `b.other` with one of `b`
  have hrel : ∀ j j' : Fin 2, Pauli.toMatrix (startOp b.other (surgeryParity k j'.castSucc)) *
      Pauli.toMatrix (startOp b (halfParity k j : Qubit m T →
        F2)) = F2.sign ℂ (if j = j' then 1 else 0) •
        (Pauli.toMatrix (startOp b (halfParity k j)) *
          Pauli.toMatrix (startOp b.other (surgeryParity k j'.castSucc))) := by
    intro j j'
    rw [← form_half_read (b := b) (T := T) hk j j']
    exact FlatCircuit.toMatrix_mul_comm_sign _ _
  have hS : ∀ P ∈ inputChecks b m T k, ∀ j : Fin 2,
      P * Pauli.toMatrix (startOp b.other (surgeryParity k j.castSucc)) =
        Pauli.toMatrix (startOp b.other (surgeryParity k j.castSucc)) * P ∧
      P * Pauli.toMatrix (startOp b (halfParity k j)) =
        Pauli.toMatrix (startOp b (halfParity k j)) * P := by
    rintro P (⟨i, Y, rfl⟩ | ⟨r, i, Y, rfl⟩ | ⟨i, Y, hi, rfl⟩ | ⟨r, i, Y, rfl⟩ | ⟨i, Y, hY, rfl⟩) j
    · exact ⟨commute_of_form (form_check_read j i Y), startOp_mul_comm _ _ _⟩
    · exact ⟨commute_of_form (form_ancilla r i Y (hr j)), startOp_mul_comm _ _ _⟩
    · exact ⟨startOp_mul_comm _ _ _, (commute_of_form (form_half_check j i Y hi)).symm⟩
    · exact ⟨startOp_mul_comm _ _ _,
        (commute_of_form (form_ancilla_other r i Y fun _ _ _ => rfl)).symm⟩
    · exact ⟨commute_of_form (form_seam_read j i Y), startOp_mul_comm _ _ _⟩
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  obtain ⟨V, hV, hfix⟩ := exists_logicalBasis (S := inputChecks b m T k)
    (A₁ := Pauli.toMatrix (startOp b.other (surgeryParity k (0 : Fin 2).castSucc)))
    (A₂ := Pauli.toMatrix (startOp b.other (surgeryParity k (1 : Fin 2).castSucc)))
    (X₁ := Pauli.toMatrix (startOp b (halfParity k 0)))
    (X₂ := Pauli.toMatrix (startOp b (halfParity k 1)))
    (isSign_startOp _ _) (isSign_startOp _ _) (isSign_startOp _ _) (isSign_startOp _ _)
    (startOp_mul_comm _ _ _) (startOp_mul_comm _ _ _) (by simpa using hrel 0 0)
    (by simpa [h10] using hrel 1 0) (by simpa [h01] using hrel 0 1) (by simpa using hrel 1 1)
    (fun P hP => ⟨(hS P hP 0).1, (hS P hP 1).1, (hS P hP 0).2, (hS P hP 1).2⟩) hψ (by
      rintro P (⟨i, Y, rfl⟩ | ⟨r, i, Y, rfl⟩ | ⟨i, Y, hi, rfl⟩ | ⟨r, i, Y, rfl⟩ | ⟨i, Y, hY, rfl⟩)
      · exact h.check i Y
      · exact h.ancilla r i Y
      · exact h'.check i Y hi
      · exact h'.ancilla r i Y
      · exact hs i Y hY)
  rw [← map_mul, ← startOp_add, halfParity_add] at hV
  have hnorm : ∀ φ : F2 × F2 → ℂ, star φ ⬝ᵥ φ = 1 → star (V *ᵥ φ) ⬝ᵥ (V *ᵥ φ) = 1 :=
    fun φ hφ => (hV.inner φ φ).trans hφ
  refine ⟨V, ⟨hV, fun φ hφ => ⟨hnorm φ hφ, fun i Y => hfix _ (Or.inl ⟨i, Y, rfl⟩) φ,
    fun r i Y => hfix _ (Or.inr (Or.inl ⟨r, i, Y, rfl⟩)) φ⟩, fun φ hφ => ⟨hnorm φ hφ,
      fun i Y hi => hfix _ (Or.inr (Or.inr (Or.inl ⟨i, Y, hi, rfl⟩))) φ,
      fun r i Y => hfix _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, i, Y, rfl⟩)))) φ⟩⟩,
    fun i Y hY φ => hfix _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Y, hY, rfl⟩)))) φ⟩

/-- **There is an encoder of two logical qubits in the two patches.** -/
theorem exists_isEncoder (b : CheckBasis) (T : ℕ) (hk : k < m) : ∃ V, IsEncoder b m T k V :=
  (exists_isEncoder_seam b T hk).imp fun _ h => h.1

end FowlerCircuit
