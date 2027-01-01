/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.StripGadget

/-!
# Encoders of the patches of a strip exist

* `ParityMeasurement.exists_encoder`: an encoder of any number of qubits from one state and the
  logical operators.
* `FowlerCircuit.Strip.exists_isStripEncoder`: **there is an encoder of one logical qubit in every
  patch**, with the qubits of the seams in the state `|0⟩` of the preserved basis. So the theorems
  of `StripGadget.lean` are not empty.
* `FowlerCircuit.Strip.isLogicalPair`: the logical operators at the end of the circuit satisfy the
  Pauli relations. By `ParityMeasurement.IsLogicalPair.isCP_readMap` and
  `ParityMeasurement.IsLogicalPair.trace_readMap` the map from the physical qubits to the logical
  state is then a quantum operation.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
  FaultyOperation ParityMeasurement ParityGadget
open scoped ComplexOrder

namespace ParityMeasurement

variable {P n : Type} [Fintype P] [DecidableEq P] [Fintype n] [DecidableEq n]
  {Z X : (P → F2) → Matrix n n ℂ}

/-- **An encoder from one state and the logical operators.** The operators in `C` commute with the
logical operators and fix the state `ψ`. Then they fix all encoded states. -/
theorem exists_encoder (h : IsLogicalPair (0 : Matrix (Fin 0) P F2) Z X) {C : Set (Matrix n n ℂ)}
    (hC : ∀ A ∈ C, (∀ u, A * Z u = Z u * A) ∧ ∀ w, A * X w = X w * A) {ψ : n → ℂ} (hψ : ψ ≠ 0)
    (hfix : ∀ A ∈ C, A *ᵥ ψ = ψ) : ∃ V : Matrix n (P → F2) ℂ, Vᴴ * V = 1 ∧
      (∀ u, Z u * V = V * diagonal fun x => F2.sign ℂ (u ⬝ᵥ x)) ∧ (∀ w, X w * V = V * shift w) ∧
        ∀ A ∈ C, A * V = V := by
  have h0 : ∀ w : P → F2, (0 : Matrix (Fin 0) P F2) *ᵥ w = 0 := fun w => Subsingleton.elim _ _
  have hself : ∀ x : P → F2, x + x = 0 := F2.vec_add_self
  -- a joint eigenvector
  obtain ⟨x₀, hx₀⟩ : ∃ x, jointProj Z x *ᵥ ψ ≠ 0 := by
    by_contra h1
    push Not at h1
    refine hψ ?_
    rw [← one_mulVec ψ, ← h.sum_jointProj, sum_mulVec]
    exact sum_eq_zero fun x _ => h1 x
  obtain ⟨s, hs⟩ := exists_smul_unit hx₀
  set v := s • (jointProj Z x₀ *ᵥ ψ) with hv
  have hZP : ∀ u, Z u * jointProj Z x₀ = F2.sign ℂ (u ⬝ᵥ x₀) • jointProj Z x₀ := by
    intro u
    unfold jointProj
    rw [Matrix.mul_smul, smul_comm (F2.sign ℂ _), Matrix.mul_sum]
    refine congrArg _ (Eq.trans ?_ (smul_sum (r := F2.sign ℂ (u ⬝ᵥ x₀))).symm)
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun w => ?_
    rw [Matrix.mul_smul, ← h.z_add, Equiv.coe_addRight, smul_smul, add_dotProduct, F2.sign_add,
      mul_left_comm, F2.sign_mul_self, mul_one, add_comm]
  have hZv : ∀ u, Z u *ᵥ v = F2.sign ℂ (u ⬝ᵥ x₀) • v := by
    intro u
    rw [hv, mulVec_smul, mulVec_mulVec, hZP, smul_mulVec, smul_comm]
  -- the encoded basis states
  set c : (P → F2) → n → ℂ := fun z => X (z + x₀) *ᵥ v with hc
  have hZc : ∀ u z, Z u *ᵥ c z = F2.sign ℂ (u ⬝ᵥ z) • c z := by
    intro u z
    simp only [hc]
    rw [mulVec_mulVec, h.comm u _ (h0 _), smul_mulVec, ← mulVec_mulVec, hZv, mulVec_smul,
      smul_smul, dotProduct_add, F2.sign_add, mul_assoc, F2.sign_mul_self, mul_one]
  have hXc : ∀ w z, X w *ᵥ c z = c (z + w) := by
    intro w z
    simp only [hc]
    rw [mulVec_mulVec, ← h.x_add _ _ (h0 _) (h0 _)]
    congr 2
    abel
  have hinner : ∀ (A : Matrix n n ℂ), Aᴴ = A → A * A = 1 → ∀ x y : n → ℂ,
      star (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = star x ⬝ᵥ y := by
    intro A hA hAA x y
    rw [star_mulVec, hA, ← dotProduct_mulVec, mulVec_mulVec, hAA, one_mulVec]
  have hXX : ∀ w, X w * X w = 1 := fun w => by
    rw [← h.x_add _ _ (h0 _) (h0 _), hself, h.x_zero]
  have hZZ : ∀ u, Z u * Z u = 1 := fun u => by rw [← h.z_add, hself, h.z_zero]
  have hcol : ∀ (A : Matrix n n ℂ) z, (A * of fun i z => c z i) *ᵥ Pi.single z 1 = A *ᵥ c z := by
    intro A z
    rw [← mulVec_mulVec]
    refine congrArg _ ?_
    rw [mulVec_single_one]
    rfl
  refine ⟨of fun i z => c z i, ?_, fun u => ?_, fun w => ?_, fun A hA => ?_⟩
  · ext z z'
    have h1 : ((of fun i z => c z i : Matrix n (P → F2) ℂ)ᴴ * of fun i z => c z i) z z' =
        star (c z) ⬝ᵥ c z' := rfl
    rw [h1, Matrix.one_apply]
    split_ifs with hz
    · subst hz
      exact (hinner _ (h.x_herm _ (h0 _)) (hXX _) _ _).trans hs
    · obtain ⟨q, hq⟩ := Function.ne_iff.1 hz
      have h2 := hinner _ (h.z_herm (Pi.single q 1)) (hZZ _) (c z) (c z')
      rw [hZc, hZc, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, F2.star_sign,
          ← F2.sign_add,
        single_one_dotProduct, single_one_dotProduct] at h2
      have h3 : ∀ x y : F2, x ≠ y → x + y = 1 := by decide
      rw [h3 _ _ hq, F2.sign_one, neg_one_smul] at h2
      exact self_eq_neg.1 h2.symm
  · ext i z
    rw [mul_diagonal]
    refine (congrFun (hZc u z) i).trans ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  · ext i z
    refine (congrFun (hXc w z) i).trans ?_
    rw [Matrix.mul_apply, sum_eq_single (z + w)]
    · simp [shift]
    · intro y _ hy
      simp [shift, hy]
    · exact fun h => absurd (mem_univ _) h
  · refine ext_of_mulVec_single fun z => ?_
    rw [hcol, mulVec_single_one]
    change A *ᵥ (X (z + x₀) *ᵥ v) = X (z + x₀) *ᵥ v
    have h1 : A * jointProj Z x₀ = jointProj Z x₀ * A := by
      unfold jointProj
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      refine congrArg _ (sum_congr rfl fun u _ => ?_)
      rw [Matrix.mul_smul, Matrix.smul_mul, (hC A hA).1]
    rw [mulVec_mulVec, (hC A hA).2, ← mulVec_mulVec, hv, mulVec_smul, mulVec_mulVec, h1,
      ← mulVec_mulVec, hfix A hA]

end ParityMeasurement

namespace FowlerCircuit.Strip

variable {m T : ℕ} {b : CheckBasis} {W : Windows}

/-! ### A state that all checks fix -/

/-- **Projection of the product state.** For operators `R x` of the basis `b.other` on the data
qubits there is a state that they fix. It keeps the operators of the basis `b` that fix the product
state and commute with all `R x`, and the operators of the basis `b.other` that fix the product
state. -/
theorem exists_projected_state (b : CheckBasis) {ι : Type} [Finite ι] (R : ι → Qubit m T → F2)
    (hR : ∀ x q, ¬ IsData q → R x q = 0) :
    ∃ ψ : (Qubit m T → F2) → ℂ, ψ ≠ 0 ∧ (∀ x, Fixes b.other ψ (R x)) ∧
      (∀ r, Fixes b (productKet (measBasis b)) r → (∀ x, Symp.form (startOp b r).toSymp
        (startOp b.other (R x)).toSymp = 0) → Fixes b ψ r) ∧
      ∀ r, Fixes b.other (productKet (measBasis b)) r → Fixes b.other ψ r := by
  classical
  cases nonempty_fintype ι
  set ψ₀ := productKet (measBasis b : Qubit m T → CheckBasis) with hψ₀
  let g : (ι → F2) → Qubit m T → F2 := fun c => ∑ x, c x • R x
  let G : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ :=
    ∑ c, Pauli.toMatrix (startOp b.other (g c))
  have hgd : ∀ c q, ¬ IsData q → g c q = 0 := by
    intro c q hq
    refine (Finset.sum_apply _ _ _).trans (sum_eq_zero fun x _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, hR x q hq, mul_zero]
  have hgG : ∀ x, Pauli.toMatrix (startOp b.other (R x)) * G = G := by
    intro x
    rw [Matrix.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single x 1)) _ _ fun c => ?_
    rw [← map_mul, ← startOp_add]
    refine congrArg (fun r => Pauli.toMatrix (startOp b.other r)) ?_
    change R x + ∑ y, c y • R y = ∑ y, (c y + (Pi.single x 1 : ι → F2) y) • R y
    simp only [add_smul, sum_add_distrib]
    have h1 : ∑ y, (Pi.single x 1 : ι → F2) y • R y = R x := by
      rw [sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_smul])
        fun h => absurd (mem_univ _) h, Pi.single_eq_same, one_smul]
    rw [h1, add_comm]
  have hcomm : ∀ A : Pauli (Qubit m T), (∀ c, Pauli.toMatrix A *
      Pauli.toMatrix (startOp b.other (g c)) = Pauli.toMatrix (startOp b.other (g c)) *
        Pauli.toMatrix A) → Pauli.toMatrix A *ᵥ ψ₀ = ψ₀ →
          Pauli.toMatrix A *ᵥ (G *ᵥ ψ₀) = G *ᵥ ψ₀ := by
    intro A hA h
    rw [mulVec_mulVec, Matrix.mul_sum, sum_congr rfl fun c _ => hA c, ← Matrix.sum_mul,
      ← mulVec_mulVec, h]
  have hpos : star ψ₀ ⬝ᵥ (G *ᵥ ψ₀) ≠ 0 := by
    have h1 : star ψ₀ ⬝ᵥ (G *ᵥ ψ₀) = ((#{c | g c = 0} : ℕ) : ℂ) := by
      rw [sum_mulVec, dotProduct_sum, sum_congr rfl fun c _ => expect_productKet (hgd c),
        sum_boole]
    rw [h1, Nat.cast_ne_zero]
    refine (card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, ?_⟩⟩).ne'
    exact sum_eq_zero fun x _ => zero_smul _ _
  have hform : ∀ (r : Qubit m T → F2), (∀ x, Symp.form (startOp b r).toSymp
      (startOp b.other (R x)).toSymp = 0) → ∀ c,
        Symp.form (startOp b r).toSymp (startOp b.other (g c)).toSymp = 0 := by
    intro r hr c
    refine sum_induction (fun x => c x • R x) (fun r' => Symp.form (startOp b r).toSymp
      (startOp b.other r').toSymp = 0) (fun r₁ r₂ h₁ h₂ => ?_) ?_ fun x _ => ?_
    · rw [startOp_add, GenPauli.toSymp_mul, map_add, h₁, h₂, add_zero]
    · rw [startOp_zero, GenPauli.toSymp_one, map_zero]
    · rcases F2.eq_zero_or_eq_one (c x) with h | h
      · simp only [h, zero_smul]
        rw [startOp_zero, GenPauli.toSymp_one, map_zero]
      · simp only [h, one_smul]
        exact hr x
  refine ⟨G *ᵥ ψ₀, fun h => hpos (by rw [h, dotProduct_zero]), fun x => ?_, fun r h1 h2 => ?_,
    fun r h1 => ?_⟩
  · unfold Fixes
    rw [mulVec_mulVec, hgG]
  · exact hcomm _ (fun c => commute_of_form (hform r h2 c)) h1
  · exact hcomm _ (fun c => startOp_mul_comm _ _ _) h1

/-- The checks of the two bases of the surface code commute. -/
theorem form_check_check (i i' : Fin m) (Y Y' : Fin (m + 1)) :
    Symp.form (startOp b (checkSupport i Y : Qubit m T → F2)).toSymp
      (startOp b.other (checkSupport i' Y')).toSymp = 0 := by
  have h : (patchCheck m i Y : Qubit m T → F2) = checkSupport i Y := by
    funext q
    cases q with
    | v i' Y' => exact ite_eq_right (by omega)
    | _ => rfl
  rw [← h]
  exact form_patchCheck i i' Y Y' (by omega)

/-- **There is an input of the strip.** -/
theorem exists_isStripInput (b : CheckBasis) (m T : ℕ) (W : Windows) :
    ∃ ψ : (Qubit m T → F2) → ℂ, ψ ≠ 0 ∧ IsStripInput b m T W ψ := by
  classical
  obtain ⟨ψ, h0, h1, h2, h3⟩ := exists_projected_state (m := m) (T := T) b
    (fun x : {x : Fin m × Fin (m + 1) // ¬ W.cut x.1} => checkSupport x.val.1 x.val.2)
    fun x q hq => by cases q <;> first | rfl | exact (hq trivial).elim
  have hin : IsPreservedInput b m T m (productKet (measBasis b)) := isPreservedInput_productKet
  have hc : ∀ (i : Fin m) (Y : Fin (m + 1)), (patchCheck m i Y : Qubit m T → F2) =
      checkSupport i Y := by
    intro i Y
    funext q
    cases q with
    | v i' Y' => exact ite_eq_right (by omega)
    | _ => rfl
  refine ⟨ψ, h0, ⟨fun i Y => h2 _ (hc i Y ▸ hin.check i Y) fun x => form_check_check _ _ _ _,
    fun i Y hi => h1 ⟨(i, Y), hi⟩, fun i Y hY => h2 _ ?_ fun x => form_seam_check (k := Y) i _ Y _
      rfl fun h => x.property (by rw [h]; exact hY),
    fun r i Y => h2 _ (hin.ancilla r i Y) fun x => form_ancilla r i Y fun _ _ _ => rfl,
    fun r i Y => h3 _ (fixes_ancilla_productKet r i Y)⟩⟩
  exact toMatrix_framed_mulVec_productKet fun q hq => by
    cases b <;> cases q <;> first | rfl | exact (hq (by simp [Qubit.role, Qubit.transpose])).elim

/-! ### The logical operators -/

/-- The patch of a column of qubits. -/
noncomputable def patchOf (m : ℕ) (W : Windows) (Y : Fin (m + 1)) : Patch m W :=
  have h := Nat.sInf_mem (s := {e | Y.val ≤ e ∧ (e = m ∨ W.cut e)})
    ⟨m, Nat.le_of_lt_succ Y.isLt, Or.inl rfl⟩
  ⟨⟨sInf {e | Y.val ≤ e ∧ (e = m ∨ W.cut e)},
    Nat.lt_succ_of_le (Nat.sInf_le ⟨Nat.le_of_lt_succ Y.isLt, Or.inl rfl⟩)⟩, h.2⟩

theorem patchOf_last (q : Patch m W) : patchOf m W q.val = q := by
  refine Subtype.ext (Fin.ext (le_antisymm (Nat.sInf_le ⟨le_rfl, q.property⟩) ?_))
  exact (Nat.sInf_mem (s := {e | q.val.val ≤ e ∧ (e = m ∨ W.cut e)})
    ⟨q.val, le_rfl, q.property⟩).1

/-- Two neighbouring columns without a seam between them are in the same patch. -/
theorem patchOf_succ {i : Fin m} (hi : ¬ W.cut i) :
    patchOf m W i.castSucc = patchOf m W i.succ := by
  refine Subtype.ext (Fin.ext (congrArg sInf (Set.ext fun e => ?_)))
  simp only [Set.mem_ofPred_eq, Fin.val_castSucc, Fin.val_succ]
  refine and_congr_left fun he => ⟨fun h => Nat.lt_of_le_of_ne h ?_, fun h => by omega⟩
  rintro rfl
  rcases he with he | he
  · exact absurd he (by omega)
  · exact hi he

/-- The parts of the row `h 0 Y` in the patches `q` with `w q = 1`. -/
noncomputable def rowParity (w : Patch m W → F2) : Qubit m T → F2
  | .h X Y => if X.val = 0 then w (patchOf m W Y) else 0
  | _ => 0

theorem rowParity_add (w w' : Patch m W → F2) :
    (rowParity (w + w') : Qubit m T → F2) = rowParity w + rowParity w' := by
  funext q
  cases q with
  | h X Y =>
    simp only [rowParity, Pi.add_apply]
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  | _ => rfl

theorem rowParity_const (x : F2) :
    (rowParity (fun _ : Patch m W => x) : Qubit m T → F2) = x • obsParity := by
  funext q
  cases q with
  | h X Y =>
    simp only [rowParity, Pi.smul_apply, obsParity, smul_eq_mul, mul_ite, mul_one, mul_zero]
  | _ => exact (mul_zero x).symm

theorem sum_patchParity (u : Patch m W → F2) : (∑ q, u q • patchParity q : Qubit m T → F2) =
    columnParity fun X => ∑ q : Patch m W, if X = q.val then u q else 0 := by
  funext q
  rw [Finset.sum_apply]
  cases q with
  | h X Y =>
    refine sum_congr rfl fun q _ => ?_
    simp only [Pi.smul_apply, patchParity, columnParity, smul_eq_mul, mul_ite, mul_one, mul_zero]
  | _ => exact sum_eq_zero fun q _ => mul_zero _

/-- A row of a patch crosses the last column of the same patch once. -/
theorem form_row_column (w u : Patch m W → F2) :
    Symp.form (startOp b (rowParity w : Qubit m T → F2)).toSymp
      (startOp b.other (∑ q, u q • patchParity q)).toSymp = u ⬝ᵥ w := by
  rw [sum_patchParity, form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => zero_mul _]
  rw [sum_eq_single 0]
  · simp only [rowParity, columnParity, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_eq_single q.val]
    · rw [ite_eq_left rfl, patchOf_last, mul_comm]
      exact congrArg (u q * ·) (ite_eq_left rfl)
    · exact fun Y _ hY => ite_eq_right fun h => hY (Fin.ext h)
    · exact fun h => absurd (mem_univ _) h
  · intro X _ hX
    exact sum_eq_zero fun Y _ => mul_eq_zero_of_left (ite_eq_right fun h => hX (Fin.ext h)) _
  · exact fun h => absurd (mem_univ _) h

/-- The rows of the patches commute with the checks of the measured basis off the seams. -/
theorem form_row_check (w : Patch m W → F2) {i : Fin m} (Y' : Fin (m + 1)) (hi : ¬ W.cut i) :
    Symp.form (startOp b (rowParity w : Qubit m T → F2)).toSymp
      (startOp b.other (checkSupport i Y')).toSymp = 0 := by
  rw [form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => zero_mul _]
  refine sum_eq_zero fun X _ => ?_
  have h1 : ∀ Y, rowParity w (.h X Y : Qubit m T) * checkSupport i Y' (.h Y X : Qubit m T) =
      if Y.val = i ∨ Y.val = i + 1 then
        (if X.val = 0 then w (patchOf m W Y) else 0) * (if X = Y' then 1 else 0) else 0 := by
    intro Y
    simp only [rowParity, checkSupport]
    by_cases h2 : Y.val = i ∨ Y.val = i + 1 <;> simp [h2]
  rw [sum_congr rfl fun Y _ => h1 Y, sum_neighbours, patchOf_succ hi]
  exact CharTwo.add_self_eq_zero _

/-- Columns commute with the checks of the other basis. -/
theorem form_check_column (g : ℕ → F2) (i : Fin m) (Y : Fin (m + 1)) :
    Symp.form (startOp b (checkSupport i Y : Qubit m T → F2)).toSymp
      (startOp b.other (columnParity g)).toSymp = 0 := by
  rw [form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => mul_zero _, sum_comm]
  refine sum_eq_zero fun Z _ => ?_
  have h1 : ∀ X, checkSupport i Y (.h X Z : Qubit m T) * columnParity g (.h Z X : Qubit m T) =
      if X.val = i ∨ X.val = i + 1 then (if Z = Y then 1 else 0) * g Z else 0 := by
    intro X
    simp only [checkSupport, columnParity]
    by_cases h2 : X.val = i ∨ X.val = i + 1 <;> simp [h2]
  rw [sum_congr rfl fun X _ => h1 X, sum_neighbours, CharTwo.add_self_eq_zero]

/-- The qubits of the seams commute with the columns. -/
theorem form_seam_column (g : ℕ → F2) (i Y : Fin m) :
    Symp.form (startOp b (Pi.single (Qubit.v i Y) 1 : Qubit m T → F2)).toSymp
      (startOp b.other (columnParity g)).toSymp = 0 := by
  rw [form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ => mul_zero _]
  exact sum_eq_zero fun X _ => sum_eq_zero fun Z _ =>
    mul_eq_zero_of_left (Pi.single_eq_of_ne (by rintro ⟨⟩) _) _

/-- **The logical operators of all patches** satisfy the Pauli relations. -/
theorem isLogicalPair_rows (b : CheckBasis) (m T : ℕ) (W : Windows) :
    IsLogicalPair (0 : Matrix (Fin 0) (Patch m W) F2) (logicalZ b m T W)
      (fun w => Pauli.toMatrix (startOp b (rowParity w : Qubit m T → F2))) where
  z_herm u := conjTranspose_startOp _
  z_zero := by
    unfold logicalZ
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, startOp_zero, map_one]
  z_add u v := by
    unfold logicalZ
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
    rw [startOp_add, map_mul]
  x_herm w _ := conjTranspose_startOp _
  x_zero := by
    have h : (rowParity (0 : Patch m W → F2) : Qubit m T → F2) = 0 :=
      (rowParity_const 0).trans (zero_smul _ _)
    rw [h, startOp_zero, map_one]
  x_add v w _ _ := by rw [rowParity_add, startOp_add, map_mul]
  comm u w _ := by
    unfold logicalZ
    rw [← form_row_column (b := b) (T := T) w u]
    exact FlatCircuit.toMatrix_mul_comm_sign _ _

/-- **The logical operators at the end of the circuit** satisfy the Pauli relations. -/
theorem isLogicalPair (b : CheckBasis) (m T : ℕ) (W : Windows) :
    IsLogicalPair (pairMatrix m W) (logicalZ b m T W) (logicalX b m T W) := by
  have h := isLogicalPair_rows b m T W
  have h0 : ∀ w : Patch m W → F2, (0 : Matrix (Fin 0) (Patch m W) F2) *ᵥ w = 0 :=
    fun w => Subsingleton.elim _ _
  have key : ∀ w, pairMatrix m W *ᵥ w = 0 → logicalX b m T W w =
      Pauli.toMatrix (startOp b (rowParity w : Qubit m T → F2)) := by
    intro w hw
    have h1 : w = fun _ => w (lastPatch m W) := funext fun q => eq_last_of_pairMatrix hw q
    unfold logicalX
    rw [← rowParity_const, ← h1]
  refine ⟨h.z_herm, h.z_zero, h.z_add, fun w hw => ?_, ?_, fun v w hv hw => ?_, fun u w hw => ?_⟩
  · rw [key w hw]
    exact h.x_herm w (h0 w)
  · rw [key 0 (mulVec_zero _)]
    exact h.x_zero
  · rw [key v hv, key w hw, key (v + w) (by rw [mulVec_add, hv, hw, add_zero])]
    exact h.x_add v w (h0 v) (h0 w)
  · rw [key w hw]
    exact h.comm u w (h0 w)

/-- **There is an encoder of one logical qubit in every patch.** -/
theorem exists_isStripEncoder (b : CheckBasis) (m T : ℕ) (W : Windows) :
    ∃ V, IsStripEncoder b m T W V := by
  obtain ⟨ψ, hψ, hin⟩ := exists_isStripInput b m T W
  have hpair := isLogicalPair_rows b m T W
  -- the operators that fix the inputs
  set C : Set (Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) :=
    {A | (∃ i Y, A = Pauli.toMatrix (startOp b (checkSupport i Y))) ∨
      (∃ (i : Fin m) (Y : _), ¬ W.cut i ∧ A = Pauli.toMatrix (startOp b.other (checkSupport i Y))) ∨
      (∃ i Y : Fin m, W.cut Y ∧ A = Pauli.toMatrix (startOp b (Pi.single (Qubit.v i Y) 1))) ∨
      (∃ r i Y, A = Pauli.toMatrix (startOp b (Pi.single (Qubit.za r i Y) 1))) ∨
      ∃ r i Y, A = Pauli.toMatrix (startOp b.other (Pi.single (Qubit.za r i Y) 1))} with hCdef
  obtain ⟨V, h1, h2, h3, h4⟩ := exists_encoder hpair (C := C) (ψ := ψ) (by
    rintro A (⟨i, Y, rfl⟩ | ⟨i, Y, hi, rfl⟩ | ⟨i, Y, hY, rfl⟩ | ⟨r, i, Y, rfl⟩ | ⟨r, i, Y, rfl⟩)
    · refine ⟨fun u => ?_, fun w => startOp_mul_comm _ _ _⟩
      unfold logicalZ
      rw [sum_patchParity]
      exact commute_of_form (form_check_column _ i Y)
    · exact ⟨fun u => startOp_mul_comm _ _ _,
        fun w => (commute_of_form (form_row_check w Y hi)).symm⟩
    · refine ⟨fun u => ?_, fun w => startOp_mul_comm _ _ _⟩
      unfold logicalZ
      rw [sum_patchParity]
      exact commute_of_form (form_seam_column _ i Y)
    · refine ⟨fun u => ?_, fun w => startOp_mul_comm _ _ _⟩
      unfold logicalZ
      rw [sum_patchParity]
      exact commute_of_form (form_ancilla r i Y fun _ _ _ => rfl)
    · exact ⟨fun u => startOp_mul_comm _ _ _,
        fun w => (commute_of_form (form_ancilla_other r i Y fun _ _ _ => rfl)).symm⟩) hψ (by
    rintro A (⟨i, Y, rfl⟩ | ⟨i, Y, hi, rfl⟩ | ⟨i, Y, hY, rfl⟩ | ⟨r, i, Y, rfl⟩ | ⟨r, i, Y, rfl⟩)
    · exact hin.preserved i Y
    · exact hin.measured i Y hi
    · exact hin.seam i Y hY
    · exact hin.ancilla r i Y
    · exact hin.ancilla_other r i Y)
  have hfix : ∀ A ∈ C, ∀ φ, A *ᵥ (V *ᵥ φ) = V *ᵥ φ := fun A hA φ => by
    rw [mulVec_mulVec, h4 A hA]
  refine ⟨V, h1, fun q => ?_, ?_, fun φ => ⟨fun i Y => hfix _ (Or.inl ⟨i, Y, rfl⟩) φ,
    fun i Y hi => hfix _ (Or.inr (Or.inl ⟨i, Y, hi, rfl⟩)) φ,
    fun i Y hY => hfix _ (Or.inr (Or.inr (Or.inl ⟨i, Y, hY, rfl⟩))) φ,
    fun r i Y => hfix _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, i, Y, rfl⟩)))) φ,
    fun r i Y => hfix _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, i, Y, rfl⟩)))) φ⟩⟩
  · have h5 := h2 (Pi.single q 1)
    unfold logicalZ at h5
    have h6 : ∑ q', (Pi.single q 1 : Patch m W → F2) q' • (patchParity q' : Qubit m T → F2) =
        patchParity q := by
      rw [sum_eq_single q (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_smul])
        fun h => absurd (mem_univ _) h, Pi.single_eq_same, one_smul]
    rw [h6] at h5
    simpa only [single_one_dotProduct] using h5
  · have h5 := h3 1
    have h6 : (rowParity (1 : Patch m W → F2) : Qubit m T → F2) = obsParity :=
      (rowParity_const 1).trans (one_smul _ _)
    simp only [h6] at h5
    exact h5

end FowlerCircuit.Strip
