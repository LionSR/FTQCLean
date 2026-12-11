/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversalLogic

/-!
# The lattice-surgery CNOT as a program on a register of patches

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.3 (lattice surgery)
and §17.3.5. `LatticeSurgery.surfaceCode_latticeSurgeryCNOT` is the three-block identity for
product basis states. Here the same gate is a program of four steps on a register of `n`
patches, and its composite ideal operation is identified on the whole register code:

1. reset the ancilla patch `a` to `|+̄⟩` (its old content is read with decoded outcome `a₀`);
2. smooth merge-and-split of the control `c` and `a` (decoded `Z̄ Z̄` outcome `b₁`);
3. rough merge-and-split of `a` and the target `t` (decoded `X̄ X̄` outcome `b₂`);
4. destructive `Z̄` readout of `a` (decoded outcome `a₃`) with delivery of a new state `φ`.

## Main definitions and statements

* `cnotT`: the transversal CNOT of two blocks of the same CSS code, the permutation of words
  `(u, v) ↦ (u, u + v)`; `cnotT_tensorSum_ket`: it is the logical CNOT of the two patches.
* `cnotIdeal`: the recorded Pauli frame `Z̄_c^{b₂} X̄_t^{b₁ + a₃}` times the logical CNOT of
  `(c, t)` times the collapse `|φ⟩⟨a₀|` of the ancilla.
* `cnot_ideal_register`: the product of the four ideal operations is a nonzero multiple of
  `cnotIdeal` on the register code.
* `cnot_program`: the same for the composite ideal operation `Step.runIdeal` of any four
  two-patch steps with these ideal operations, lifted to the register (the reset
  `prepPlusStep`, `mergeSplitStep`, `roughMergeSplitStep`, and `readStep` or a reset).

## Restrictions

The scalar is only asserted to be nonzero (it is `± (2 √2)⁻¹` times a power of the norm of
the coset states). The ancilla is collapsed, not restored: it holds `φ` afterwards.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam SurfaceUniversal PatchRegister

/-- **The transversal CNOT** of two blocks on the same qubits: the permutation matrix of
`(u, v) ↦ (u, u + v)` on pairs of words. -/
def cnotT (α : Type) [Fintype α] [DecidableEq α] : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ :=
  fun u v => if u ∘ Sum.inl = v ∘ Sum.inl ∧ u ∘ Sum.inr = v ∘ Sum.inl + v ∘ Sum.inr then 1 else 0

/-- The transversal CNOT reads its input at `(u_L, u_L + u_R)`. -/
theorem cnotT_mulVec_apply {α : Type} [Fintype α] [DecidableEq α] (f : (α ⊕ α → F2) → ℂ)
    (u : α ⊕ α → F2) :
    (cnotT α *ᵥ f) u = f (Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inl + u ∘ Sum.inr)) := by
  simp only [Matrix.mulVec, dotProduct, cnotT, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inl + u ∘ Sum.inr))]
  · refine ite_eq_left_iff.mpr fun h => absurd ⟨rfl, ?_⟩ h
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, ← add_assoc, F2.vec_add_self, zero_add]
  · intro v _ hv
    refine ite_eq_right_iff.mpr ?_
    rintro ⟨h1, h2⟩
    refine absurd (funext fun q => ?_) hv
    rcases q with q | q
    · exact congrFun h1.symm q
    · have := congrFun h2 q
      simp only [Function.comp_apply, Pi.add_apply] at this
      simp only [Sum.elim_inr, Pi.add_apply, Function.comp_apply, this, h1, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
  · simp

variable {n m : ℕ}

open scoped Classical in
/-- The encoded basis state `|ā⟩` is a multiple of the indicator of the coset `a X̄ + C_X`. -/
theorem nX_mul_ket_apply (a : F2) (w : SurfaceQubit m → F2) :
    nX m * (surfaceLogicalBlock m).ket a w =
      if w - a • surfaceXLog m ∈ (surfaceCode m).C_X then 1 else 0 := by
  rw [ket_eq_coset, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (nX_ne_zero m),
    one_mul]
  rfl

/-- `|ā⟩(w) |b̄⟩(w + r) = |ā⟩(w) |a + b⟩(r)`: on the support of `|ā⟩` the word `w` is
`a X̄` up to an `X` stabilizer. -/
theorem ket_mul_ket_add (a b : F2) (w r : SurfaceQubit m → F2) :
    (surfaceLogicalBlock m).ket a w * (surfaceLogicalBlock m).ket b (w + r) =
      (surfaceLogicalBlock m).ket a w * (surfaceLogicalBlock m).ket (a + b) r := by
  classical
  have h : ∀ v : SurfaceQubit m → F2, (surfaceLogicalBlock m).ket a w *
      (surfaceLogicalBlock m).ket b v = (nX m)⁻¹ * (nX m)⁻¹ *
        ((nX m * (surfaceLogicalBlock m).ket a w) * (nX m * (surfaceLogicalBlock m).ket b v)) := by
    intro v
    field_simp [nX_ne_zero m]
  have h' : (surfaceLogicalBlock m).ket a w * (surfaceLogicalBlock m).ket (a + b) r =
      (nX m)⁻¹ * (nX m)⁻¹ * ((nX m * (surfaceLogicalBlock m).ket a w) *
        (nX m * (surfaceLogicalBlock m).ket (a + b) r)) := by
    field_simp [nX_ne_zero m]
  rw [h, h', nX_mul_ket_apply, nX_mul_ket_apply, nX_mul_ket_apply]
  by_cases hw : w - a • surfaceXLog m ∈ (surfaceCode m).C_X
  · have e : w + r - b • surfaceXLog m =
        (r - (a + b) • surfaceXLog m) + (w - a • surfaceXLog m) := by
      funext q
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have key : ∀ a b x₁ x₂ x₃ : F2,
          x₁ + x₂ - b * x₃ = x₂ - (a + b) * x₃ + (x₁ - a * x₃) := by decide
      exact key _ _ _ _ _
    rw [e, (surfaceCode m).C_X.add_mem_iff_left hw]
  · simp [hw]

/-- The transversal CNOT is the logical CNOT of two patches. -/
theorem cnotT_tensorSum_ket (a b : F2) :
    cnotT (SurfaceQubit m) *ᵥ
        tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlock m).ket b) =
      tensorSum ((surfaceLogicalBlock m).ket a) ((surfaceLogicalBlock m).ket (a + b)) := by
  funext u
  rw [cnotT_mulVec_apply]
  simp only [tensorSum, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ket_mul_ket_add a b _ _

/-- **A code state of one patch is determined by its values at `0` and `X̄`**:
`χ = √|C_X| (χ(0) |0̄⟩ + χ(X̄) |1̄⟩)`. -/
theorem apply_eq_sum_ket {χ : (SurfaceQubit m → F2) → ℂ}
    (hχ : χ ∈ (surfaceCode m).toStabCode.codeSpace) (v : SurfaceQubit m → F2) :
    χ v = nX m * ∑ y : F2, (surfaceLogicalBlock m).ket y v * χ (y • surfaceXLog m) := by
  classical
  rw [Finset.mul_sum]
  have e : ∀ y : F2, nX m * ((surfaceLogicalBlock m).ket y v * χ (y • surfaceXLog m)) =
      (if v - y • surfaceXLog m ∈ (surfaceCode m).C_X then 1 else 0) * χ v := by
    intro y
    rw [← mul_assoc, nX_mul_ket_apply]
    split_ifs with h
    · rw [one_mul, one_mul]
      have := apply_add_of_mem hχ (y • surfaceXLog m) h
      rw [add_sub_cancel] at this
      exact this.symm
    · simp
  simp only [e, ← Finset.sum_mul]
  rw [show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide), zero_smul,
    sub_zero, one_smul, coset_ind_add]
  split_ifs with hv
  · rw [one_mul]
  · rw [zero_mul, apply_eq_zero_of_not_mem hχ hv]

/-- **A code state of two patches in the encoded product basis.** -/
theorem eq_sum_tensorSum {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    ψ = ∑ y : F2, ∑ y' : F2,
      (nX m * nX m * ψ (Sum.elim (y • surfaceXLog m) (y' • surfaceXLog m))) •
        tensorSum ((surfaceLogicalBlock m).ket y) ((surfaceLogicalBlock m).ket y') := by
  rw [mem_sumBlock_iff] at hψ
  funext u
  have h1 := apply_eq_sum_ket (hψ.1 (u ∘ Sum.inr)) (u ∘ Sum.inl)
  simp only [lslice, Sum.elim_comp_inl_inr] at h1
  rw [h1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensorSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h2 := apply_eq_sum_ket (hψ.2 (y • surfaceXLog m)) (u ∘ Sum.inr)
  simp only [rslice] at h2
  rw [h2]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- The transversal CNOT preserves the code space of two patches. -/
theorem cnotT_mem {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (incoming m).codeSpace) :
    cnotT (SurfaceQubit m) *ᵥ ψ ∈ (incoming m).codeSpace := by
  rw [eq_sum_tensorSum hψ, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun y _ => ?_
  rw [Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun y' _ => ?_
  rw [Matrix.mulVec_smul, cnotT_tensorSum_ket]
  exact Submodule.smul_mem _ _ (tensorSum_mem_codeSpace_sumBlock
    ((surfaceLogicalBlock m).ket_mem_codeSpace _) ((surfaceLogicalBlock m).ket_mem_codeSpace _))

/-- **The ideal operation of the lattice-surgery CNOT** with control `c`, ancilla `a` and
target `t` on a register: the collapse `|φ⟩⟨a₀ X̄|` of the ancilla, the logical CNOT of
`(c, t)`, and the recorded Pauli frame `Z̄_c^{b₂} X̄_t^{b₁ + a₃}`. -/
noncomputable def cnotIdeal (c a t : Fin n) (φ : (SurfaceQubit m → F2) → ℂ)
    (a₀ b₁ b₂ a₃ : F2) : Matrix (SurfReg n m) (SurfReg n m) ℂ :=
  onPatch c (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) ^ b₂.val) *
    (onPatch t (Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) ^ (b₁ + a₃).val) *
      (lift c t (cnotT (SurfaceQubit m)) *
        onPatch a (vecMulVec φ (Pi.single (a₀ • surfaceXLog m) 1))))

/-! ### Product vectors on three patches of a register -/

section Triple

variable {α : Type} [Fintype α] [DecidableEq α] {i j k : Fin n}

omit [Fintype α] [DecidableEq α] in
/-- Gluing two patches is setting them one after the other. -/
theorem glue_eq_setP (x : Reg n α) (v : α ⊕ α → F2) :
    PatchRegister.glue i j x v = setP i (setP j x (v ∘ Sum.inr)) (v ∘ Sum.inl) := by
  funext l
  simp only [PatchRegister.glue, setP]
  split_ifs <;> rfl

omit [Fintype α] [DecidableEq α] in
/-- The left glued patch reads the left part of the glued word. -/
theorem getP_glue_left (x : Reg n α) (v : α ⊕ α → F2) :
    getP i (PatchRegister.glue i j x v) = v ∘ Sum.inl := by
  funext q
  simp [getP, PatchRegister.glue]

omit [Fintype α] [DecidableEq α] in
/-- The right glued patch reads the right part of the glued word. -/
theorem getP_glue_right (hij : i ≠ j) (x : Reg n α) (v : α ⊕ α → F2) :
    getP j (PatchRegister.glue i j x v) = v ∘ Sum.inr := by
  funext q
  simp [getP, PatchRegister.glue, Ne.symm hij]

/-- **A single-patch operator on a vector that is a product with a function of the other
patches** acts on the factor of its patch. -/
theorem onPatch_mulVec_mul (B : Matrix (α → F2) (α → F2) ℂ) (u : (α → F2) → ℂ)
    {R : Reg n α → ℂ} (hR : ∀ x w, R (setP k x w) = R x) :
    onPatch k B *ᵥ (fun x => u (getP k x) * R x) = fun x => (B *ᵥ u) (getP k x) * R x := by
  funext x
  rw [onPatch_mulVec]
  simp only [getP_setP, hR, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- **A two-patch operator on a vector that is a product with a function of the other
patches** acts on the product of the factors of its two patches. -/
theorem lift_mulVec_mul (hij : i ≠ j) (A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ)
    (u v : (α → F2) → ℂ) {R : Reg n α → ℂ} (hR : ∀ x s, R (PatchRegister.glue i j x s) = R x) :
    lift i j A *ᵥ (fun x => u (getP i x) * v (getP j x) * R x) =
      fun x => (A *ᵥ tensorSum u v) (pick i j x) * R x := by
  funext x
  rw [lift_mulVec hij]
  have e : slice i j x (fun x => u (getP i x) * v (getP j x) * R x) = R x • tensorSum u v := by
    funext s
    simp only [slice, getP_glue_left, getP_glue_right hij, hR, Pi.smul_apply, smul_eq_mul,
      tensorSum]
    ring
  rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The same, when the two-patch operator maps the product to a combination of two products. -/
theorem lift_mulVec_mul_two (hij : i ≠ j) {A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ}
    {u v u₁ v₁ u₂ v₂ : (α → F2) → ℂ} {c₁ c₂ : ℂ}
    (hA : A *ᵥ tensorSum u v = c₁ • tensorSum u₁ v₁ + c₂ • tensorSum u₂ v₂)
    {R : Reg n α → ℂ} (hR : ∀ x s, R (PatchRegister.glue i j x s) = R x) :
    lift i j A *ᵥ (fun x => u (getP i x) * v (getP j x) * R x) =
      c₁ • (fun x => u₁ (getP i x) * v₁ (getP j x) * R x) +
        c₂ • (fun x => u₂ (getP i x) * v₂ (getP j x) * R x) := by
  rw [lift_mulVec_mul hij A u v hR, hA]
  funext x
  have h1 : pick i j x ∘ Sum.inl = getP i x := rfl
  have h2 : pick i j x ∘ Sum.inr = getP j x := rfl
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorSum, h1, h2]
  ring

/-- A function on the register that does not depend on the patches `c`, `a`, `t`. -/
def IsOff3 (c a t : Fin n) (G : Reg n α → ℂ) : Prop :=
  ∀ x w, G (setP c x w) = G x ∧ G (setP a x w) = G x ∧ G (setP t x w) = G x

/-- The product vector `x ↦ p(x_c) q(x_a) r(x_t) G(x)` on a register. -/
def triVec (c a t : Fin n) (p q r : (α → F2) → ℂ) (G : Reg n α → ℂ) : Reg n α → ℂ :=
  fun x => p (getP c x) * q (getP a x) * r (getP t x) * G x

variable {c a t : Fin n} {G : Reg n α → ℂ}

omit [Fintype α] [DecidableEq α] in
/-- A function independent of the patches `c`, `a`, `t` is unchanged by gluing two of
them. -/
theorem IsOff3.glue (hG : IsOff3 c a t G) {i j : Fin n} (hi : i = c ∨ i = a ∨ i = t)
    (hj : j = c ∨ j = a ∨ j = t) (x : Reg n α) (s : α ⊕ α → F2) :
    G (PatchRegister.glue i j x s) = G x := by
  have h : ∀ l, (l = c ∨ l = a ∨ l = t) → ∀ x w, G (setP l x w) = G x := by
    rintro l (rfl | rfl | rfl) x w
    exacts [(hG x w).1, (hG x w).2.1, (hG x w).2.2]
  rw [glue_eq_setP, h i hi, h j hj]

omit [Fintype α] [DecidableEq α] in
/-- Scalars pull out of the factor of patch `c`. -/
theorem triVec_smul_left (s : ℂ) (p q r : (α → F2) → ℂ) :
    triVec c a t (s • p) q r G = s • triVec c a t p q r G := by
  funext x
  simp only [triVec, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype α] [DecidableEq α] in
/-- Scalars pull out of the factor of patch `a`. -/
theorem triVec_smul_mid (s : ℂ) (p q r : (α → F2) → ℂ) :
    triVec c a t p (s • q) r G = s • triVec c a t p q r G := by
  funext x
  simp only [triVec, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype α] [DecidableEq α] in
/-- Scalars pull out of the factor of patch `t`. -/
theorem triVec_smul_right (s : ℂ) (p q r : (α → F2) → ℂ) :
    triVec c a t p q (s • r) G = s • triVec c a t p q r G := by
  funext x
  simp only [triVec, Pi.smul_apply, smul_eq_mul]
  ring

/-- An operator on patch `c` acts on the factor of `c` of a product vector. -/
theorem onPatch_c_triVec (hca : c ≠ a) (hct : c ≠ t)
    (hG : IsOff3 c a t G) (B : Matrix (α → F2) (α → F2) ℂ)
    (p q r : (α → F2) → ℂ) :
    onPatch c B *ᵥ triVec c a t p q r G = triVec c a t (B *ᵥ p) q r G := by
  have e : ∀ p : (α → F2) → ℂ, triVec c a t p q r G =
      fun x => p (getP c x) * (q (getP a x) * r (getP t x) * G x) := fun p => by
    funext x
    simp only [triVec]
    ring
  rw [e, e, onPatch_mulVec_mul]
  intro x w
  rw [getP_setP_ne (Ne.symm hca), getP_setP_ne hct.symm, (hG x w).1]

/-- An operator on patch `a` acts on the factor of `a` of a product vector. -/
theorem onPatch_a_triVec (hca : c ≠ a) (hat : a ≠ t)
    (hG : IsOff3 c a t G) (B : Matrix (α → F2) (α → F2) ℂ)
    (p q r : (α → F2) → ℂ) :
    onPatch a B *ᵥ triVec c a t p q r G = triVec c a t p (B *ᵥ q) r G := by
  have e : ∀ q : (α → F2) → ℂ, triVec c a t p q r G =
      fun x => q (getP a x) * (p (getP c x) * r (getP t x) * G x) := fun q => by
    funext x
    simp only [triVec]
    ring
  rw [e, e, onPatch_mulVec_mul]
  intro x w
  rw [getP_setP_ne hca, getP_setP_ne hat.symm, (hG x w).2.1]

/-- An operator on patch `t` acts on the factor of `t` of a product vector. -/
theorem onPatch_t_triVec (hat : a ≠ t) (hct : c ≠ t)
    (hG : IsOff3 c a t G) (B : Matrix (α → F2) (α → F2) ℂ)
    (p q r : (α → F2) → ℂ) :
    onPatch t B *ᵥ triVec c a t p q r G = triVec c a t p q (B *ᵥ r) G := by
  have e : ∀ r : (α → F2) → ℂ, triVec c a t p q r G =
      fun x => r (getP t x) * (p (getP c x) * q (getP a x) * G x) := fun r => by
    funext x
    simp only [triVec]
    ring
  rw [e, e, onPatch_mulVec_mul]
  intro x w
  rw [getP_setP_ne hct, getP_setP_ne hat, (hG x w).2.2]

/-- An operator on the patches `(c, a)` acts on their factors of a product vector. -/
theorem lift_ca_triVec (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (hG : IsOff3 c a t G) {A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ}
    {p q r p₁ q₁ p₂ q₂ : (α → F2) → ℂ} {c₁ c₂ : ℂ}
    (hA : A *ᵥ tensorSum p q = c₁ • tensorSum p₁ q₁ + c₂ • tensorSum p₂ q₂) :
    lift c a A *ᵥ triVec c a t p q r G =
      c₁ • triVec c a t p₁ q₁ r G + c₂ • triVec c a t p₂ q₂ r G := by
  have e : ∀ p q : (α → F2) → ℂ, triVec c a t p q r G =
      fun x => p (getP c x) * q (getP a x) * (r (getP t x) * G x) := fun p q => by
    funext x
    simp only [triVec]
    ring
  rw [e, e, e, lift_mulVec_mul_two hca hA]
  intro x s
  rw [getP_glue hct.symm (Ne.symm hat), hG.glue (Or.inl rfl) (Or.inr (Or.inl rfl))]

/-- An operator on the patches `(a, t)` acts on their factors of a product vector. -/
theorem lift_at_triVec (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (hG : IsOff3 c a t G) {A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ}
    {p q r q₁ r₁ q₂ r₂ : (α → F2) → ℂ} {c₁ c₂ : ℂ}
    (hA : A *ᵥ tensorSum q r = c₁ • tensorSum q₁ r₁ + c₂ • tensorSum q₂ r₂) :
    lift a t A *ᵥ triVec c a t p q r G =
      c₁ • triVec c a t p q₁ r₁ G + c₂ • triVec c a t p q₂ r₂ G := by
  have e : ∀ q r : (α → F2) → ℂ, triVec c a t p q r G =
      fun x => q (getP a x) * r (getP t x) * (p (getP c x) * G x) := fun q r => by
    funext x
    simp only [triVec]
    ring
  rw [e, e, e, lift_mulVec_mul_two hat hA]
  intro x s
  rw [getP_glue hca hct, hG.glue (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))]

/-- An operator on the patches `(c, t)` acts on their factors of a product vector. -/
theorem lift_ct_triVec (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (hG : IsOff3 c a t G) {A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ}
    {p q r p₁ r₁ p₂ r₂ : (α → F2) → ℂ} {c₁ c₂ : ℂ}
    (hA : A *ᵥ tensorSum p r = c₁ • tensorSum p₁ r₁ + c₂ • tensorSum p₂ r₂) :
    lift c t A *ᵥ triVec c a t p q r G =
      c₁ • triVec c a t p₁ q r₁ G + c₂ • triVec c a t p₂ q r₂ G := by
  have e : ∀ p r : (α → F2) → ℂ, triVec c a t p q r G =
      fun x => p (getP c x) * r (getP t x) * (q (getP a x) * G x) := fun p r => by
    funext x
    simp only [triVec]
    ring
  rw [e, e, e, lift_mulVec_mul_two hct hA]
  intro x s
  rw [getP_glue (Ne.symm hca) hat, hG.glue (Or.inl rfl) (Or.inr (Or.inr rfl))]

end Triple

/-! ### Code states of the register in the encoded basis of three patches -/

section Decompose

variable {α : Type} {k l : Fin n}

/-- Setting a patch twice keeps the second value. -/
theorem setP_setP_self (x : Reg n α) (w w' : α → F2) :
    setP k (setP k x w) w' = setP k x w' := by
  funext q
  simp only [setP]
  split_ifs <;> rfl

/-- Setting two different patches commutes. -/
theorem setP_comm (hkl : k ≠ l) (x : Reg n α) (w w' : α → F2) :
    setP k (setP l x w) w' = setP l (setP k x w') w := by
  funext q
  simp only [setP]
  split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) hkl

variable [Fintype α] [DecidableEq α]

/-- The restriction of an encoded register vector to one patch is an encoded patch vector. -/
theorem patch_mem {S1 : StabCode α} {Ψ : Reg n α → ℂ} (hΨ : Ψ ∈ regCode n S1) (k : Fin n)
    (x : Reg n α) : (fun w => Ψ (setP k x w)) ∈ S1.codeSpace := by
  rw [StabCode.mem_codeSpace]
  intro g hg
  funext w'
  have h := congrFun (hΨ k g hg) (setP k x w')
  rw [onPatch_mulVec] at h
  simp only [getP_setP, setP_setP_self] at h
  exact h

end Decompose

/-- **An encoded register vector in the encoded basis of one patch**:
`Ψ(x) = √|C_X| ∑_y |ȳ⟩(x_k) Ψ(x with patch k set to y X̄)`. -/
theorem reg_apply_eq_sum {Ψ : SurfReg n m → ℂ} (hΨ : Ψ ∈ surfRegCode n m) (k : Fin n)
    (x : SurfReg n m) :
    Ψ x = nX m * ∑ y : F2, (surfaceLogicalBlock m).ket y (getP k x) *
      Ψ (setP k x (y • surfaceXLog m)) := by
  have h := apply_eq_sum_ket (patch_mem hΨ k x) (getP k x)
  rwa [setP_of_off (fun _ _ => rfl)] at h

/-- The register word `x` with the patches `c`, `a`, `t` set to `y₁ X̄`, `y₂ X̄`, `y₃ X̄`. -/
def setCAT (c a t : Fin n) (y₁ y₂ y₃ : F2) (x : SurfReg n m) : SurfReg n m :=
  setP t (setP a (setP c x (y₁ • surfaceXLog m)) (y₂ • surfaceXLog m)) (y₃ • surfaceXLog m)

/-- A register vector read after setting the patches `c`, `a`, `t` does not
depend on them. -/
theorem isOff3_setCAT {c a t : Fin n} (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (Ψ : SurfReg n m → ℂ) (y₁ y₂ y₃ : F2) :
    IsOff3 c a t (fun x => Ψ (setCAT c a t y₁ y₂ y₃ x)) := by
  intro x w
  refine ⟨?_, ?_, ?_⟩ <;> simp only [setCAT]
  · rw [setP_setP_self]
  · rw [setP_comm hca, setP_setP_self]
  · rw [setP_comm hct, setP_comm hat, setP_setP_self]

/-- **An encoded register vector in the encoded basis of three patches.** -/
theorem eq_sum_triVec {c a t : Fin n} (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    {Ψ : SurfReg n m → ℂ} (hΨ : Ψ ∈ surfRegCode n m) :
    Ψ = ∑ y₁ : F2, ∑ y₂ : F2, ∑ y₃ : F2, (nX m * nX m * nX m) •
      triVec c a t ((surfaceLogicalBlock m).ket y₁) ((surfaceLogicalBlock m).ket y₂)
        ((surfaceLogicalBlock m).ket y₃) (fun x => Ψ (setCAT c a t y₁ y₂ y₃ x)) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, triVec, setCAT]
  rw [reg_apply_eq_sum hΨ c x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [reg_apply_eq_sum hΨ a, getP_setP_ne hca.symm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [reg_apply_eq_sum hΨ t, getP_setP_ne hat.symm, getP_setP_ne hct.symm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₃ _ => ?_
  ring

/-! ### The four steps on the encoded basis of three patches -/

section Steps

/-- The smooth merge of `|x̄⟩ ⊗ |+̄⟩` with outcome `b` gives `|x̄⟩ ⊗ |x + b⟩ / √2`. -/
theorem parityProj_tensorSum_ketPlus (b x : F2) :
    Split.parityProj m b *ᵥ
        tensorSum ((surfaceLogicalBlock m).ket x) (surfaceLogicalBlock m).ketPlus =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        tensorSum ((surfaceLogicalBlock m).ket x) ((surfaceLogicalBlock m).ket (x + b)) +
      (0 : ℂ) • tensorSum 0 0 := by
  rw [zero_smul, add_zero]
  exact zzMerge_fanout _ _ b x

/-- The rough merge of `|w̄⟩ ⊗ |z̄⟩` with outcome `b` gives
`(|w̄, z̄⟩ + (-1)^b |w + 1, z + 1⟩) / 2`. -/
theorem roughProj_tensorSum_ket (b w z : F2) :
    Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) b *ᵥ
        tensorSum ((surfaceLogicalBlock m).ket w) ((surfaceLogicalBlock m).ket z) =
      (1 / 2 : ℂ) •
        tensorSum ((surfaceLogicalBlock m).ket w) ((surfaceLogicalBlock m).ket z) +
      ((1 / 2 : ℂ) * (-1 : ℂ) ^ b.val) •
        tensorSum ((surfaceLogicalBlock m).ket (w + 1)) ((surfaceLogicalBlock m).ket (z + 1)) := by
  rw [roughIdeal_eq_xx (tensorSum_mem_codeSpace_sumBlock
    ((surfaceLogicalBlock m).ket_mem_codeSpace w) ((surfaceLogicalBlock m).ket_mem_codeSpace z)),
    Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  have hxx : Pauli.toMatrix (xxOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m)) *ᵥ
      tensorSum ((surfaceLogicalBlock m).ket w) ((surfaceLogicalBlock m).ket z) =
      tensorSum ((surfaceLogicalBlock m).ket (w + 1)) ((surfaceLogicalBlock m).ket (z + 1)) := by
    rw [xxOp, toMatrix_blockPauli_mulVec_tensorSum, (surfaceLogicalBlock m).logX_mulVec_ket]
    exact congrArg _ ((surfaceLogicalBlockLeft m).logX_mulVec_ket z)
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [Pauli.signed_zero, hxx, smul_add]
    simp
  · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, hxx, smul_add]
    simp [show (1 : F2).val = 1 from rfl]

/-- The transversal CNOT on the encoded basis, as a combination of two products. -/
theorem cnotT_tensorSum_ket' (x z : F2) :
    cnotT (SurfaceQubit m) *ᵥ
        tensorSum ((surfaceLogicalBlock m).ket x) ((surfaceLogicalBlock m).ket z) =
      (1 : ℂ) • tensorSum ((surfaceLogicalBlock m).ket x) ((surfaceLogicalBlock m).ket (x + z)) +
      (0 : ℂ) • tensorSum 0 0 := by
  rw [zero_smul, add_zero, one_smul, cnotT_tensorSum_ket]

/-- A power of `X̄` shifts the encoded basis: `X̄^e |w̄⟩ = |w + e⟩`. -/
theorem toMatrix_ofX_pow_mulVec_ket (e w : F2) :
    Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) ^ e.val *ᵥ (surfaceLogicalBlock m).ket w =
      (surfaceLogicalBlock m).ket (w + e) := by
  rw [← map_pow]
  exact (surfaceLogicalBlock m).logX_pow_mulVec_ket e w

/-- A power of `Z̄` is diagonal on the encoded basis: `Z̄^e |w̄⟩ = (-1)^{e w} |w̄⟩`. -/
theorem toMatrix_ofZ_pow_mulVec_ket (e w : F2) :
    Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) ^ e.val *ᵥ (surfaceLogicalBlock m).ket w =
      ((-1 : ℂ) ^ (e * w).val) • (surfaceLogicalBlock m).ket w := by
  rw [← map_pow]
  exact (surfaceLogicalBlock m).logZ_pow_mulVec_ket e w

/-- The scalar of the lattice-surgery CNOT on a register. -/
noncomputable def cnotScalar (m : ℕ) (b₁ b₂ a₃ : F2) : ℂ :=
  (2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (nX m)⁻¹ * (-1 : ℂ) ^ (b₂ * (b₁ + a₃)).val

/-- The scalar of the lattice-surgery CNOT is nonzero. -/
theorem cnotScalar_ne_zero (m : ℕ) (b₁ b₂ a₃ : F2) : cnotScalar m b₁ b₂ a₃ ≠ 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))
  simp [cnotScalar, h2, nX_ne_zero m]

/-- **The four steps on an encoded basis state of the three patches.** -/
theorem cnot_basis {c a t : Fin n} (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (φ : (SurfaceQubit m → F2) → ℂ) (a₀ b₁ b₂ a₃ x y z : F2) {G : SurfReg n m → ℂ}
    (hG : IsOff3 c a t G) :
    onPatch a (vecMulVec φ (Pi.single (a₃ • surfaceXLog m) 1)) *ᵥ
        (lift a t (Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) b₂) *ᵥ
          (lift c a (Split.parityProj m b₁) *ᵥ
            (onPatch a (vecMulVec (surfaceLogicalBlock m).ketPlus
              (Pi.single (a₀ • surfaceXLog m) 1)) *ᵥ
              triVec c a t ((surfaceLogicalBlock m).ket x) ((surfaceLogicalBlock m).ket y)
                ((surfaceLogicalBlock m).ket z) G))) =
      cnotScalar m b₁ b₂ a₃ • (cnotIdeal c a t φ a₀ b₁ b₂ a₃ *ᵥ
        triVec c a t ((surfaceLogicalBlock m).ket x) ((surfaceLogicalBlock m).ket y)
          ((surfaceLogicalBlock m).ket z) G) := by
  rw [onPatch_a_triVec hca hat hG, vecMulVec_single_mulVec, ket_apply_smul, triVec_smul_mid,
    Matrix.mulVec_smul, lift_ca_triVec hca hat hct hG (parityProj_tensorSum_ketPlus b₁ x),
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    lift_at_triVec hca hat hct hG (roughProj_tensorSum_ket b₂ (x + b₁) z)]
  simp only [zero_smul, Matrix.mulVec_zero, add_zero, Matrix.mulVec_smul, Matrix.mulVec_add,
    onPatch_a_triVec hca hat hG, vecMulVec_single_mulVec, ket_apply_smul, triVec_smul_mid]
  rw [cnotIdeal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    onPatch_a_triVec hca hat hG, vecMulVec_single_mulVec, ket_apply_smul, triVec_smul_mid,
    Matrix.mulVec_smul, lift_ct_triVec hca hat hct hG (cnotT_tensorSum_ket' x z)]
  simp only [zero_smul, add_zero, one_smul, Matrix.mulVec_smul, onPatch_t_triVec hat hct hG,
    onPatch_c_triVec hca hct hG, toMatrix_ofX_pow_mulVec_ket, toMatrix_ofZ_pow_mulVec_ket,
    triVec_smul_left]
  rw [show x + z + (b₁ + a₃) = z + (x + b₁ + a₃) by ring, cnotScalar]
  generalize (if y = a₀ then (nX m)⁻¹ else 0) = s
  generalize hV₁ : triVec c a t ((surfaceLogicalBlock m).ket x) φ
    ((surfaceLogicalBlock m).ket (z + 1)) G = V₁
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a₃ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₂ with rfl | rfl
  all_goals
    simp only [show (1 : F2) + 1 = 0 from rfl, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add,
      show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, pow_zero, pow_one,
      zero_smul, smul_zero, hV₁] at *
  all_goals module

end Steps

/-- **The lattice-surgery CNOT on a register.** For distinct patches `c`, `a`, `t` and all
outcomes, the product of the ideal operations of the four steps (reset of `a` to `|+̄⟩`, smooth
merge of `(c, a)`, rough merge of `(a, t)`, readout of `a` with delivery of `φ`) is a nonzero
multiple of `cnotIdeal` on the register code. -/
theorem cnot_ideal_register {c a t : Fin n} (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (φ : (SurfaceQubit m → F2) → ℂ) (a₀ b₁ b₂ a₃ : F2) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ Ψ ∈ surfRegCode n m,
      (onPatch a (vecMulVec φ (Pi.single (a₃ • surfaceXLog m) 1)) *
        (lift a t (Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) b₂) *
          (lift c a (Split.parityProj m b₁) *
            onPatch a (vecMulVec (surfaceLogicalBlock m).ketPlus
              (Pi.single (a₀ • surfaceXLog m) 1))))) *ᵥ Ψ =
        κ • (cnotIdeal c a t φ a₀ b₁ b₂ a₃ *ᵥ Ψ) := by
  refine ⟨cnotScalar m b₁ b₂ a₃, cnotScalar_ne_zero m b₁ b₂ a₃, fun Ψ hΨ => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    eq_sum_triVec hca hat hct hΨ]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ =>
    Finset.sum_congr rfl fun y₃ _ => ?_
  rw [cnot_basis hca hat hct φ a₀ b₁ b₂ a₃ _ _ _ (isOff3_setCAT hca hat hct Ψ y₁ y₂ y₃),
    smul_comm]

variable {Ω : Type*}

set_option maxHeartbeats 400000 in
-- unfolding the run of the four lifted steps to the product of their ideal operations
/-- **The CNOT program.** Four two-patch steps on the pairs `(a, s)`, `(c, a)`, `(a, t)`,
`(a, s')` (`s`, `s'` any spectator patches) whose ideal operations on the run `ω` are the reset
of the left patch to `|+̄⟩`, the `Z̄ Z̄` parity projection, the `X̄ X̄` parity projection and the
readout of the left patch with delivery of `φ`: the composite ideal operation of the lifted
program is a nonzero multiple of `cnotIdeal` on the register code. -/
theorem cnot_program {c a t s s' : Fin n} (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (has : a ≠ s) (has' : a ≠ s')
    (g₁ g₂ g₃ g₄ : Step Ω (Early.Word m) (incoming m).codeSpace)
    (φ : (SurfaceQubit m → F2) → ℂ) (a₀ b₁ b₂ a₃ : F2) (ω : Ω)
    (h₁ : g₁.ideal ω = onL (vecMulVec (surfaceLogicalBlock m).ketPlus
      (Pi.single (a₀ • surfaceXLog m) 1)))
    (h₂ : g₂.ideal ω = Split.parityProj m b₁)
    (h₃ : g₃.ideal ω = Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) b₂)
    (h₄ : g₄.ideal ω = onL (vecMulVec φ (Pi.single (a₃ • surfaceXLog m) 1))) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ Ψ ∈ surfRegCode n m,
      Step.runIdeal (([⟨a, s, has, g₁⟩, ⟨c, a, hca, g₂⟩, ⟨a, t, hat, g₃⟩, ⟨a, s', has', g₄⟩] :
        List (PairStep Ω n m)).map PairStep.lift) ω *ᵥ Ψ =
        κ • (cnotIdeal c a t φ a₀ b₁ b₂ a₃ *ᵥ Ψ) := by
  obtain ⟨κ, hκ, h⟩ := cnot_ideal_register hca hat hct φ a₀ b₁ b₂ a₃
  refine ⟨κ, hκ, fun Ψ hΨ => ?_⟩
  rw [← h Ψ hΨ]
  congr 1
  simp only [List.map_cons, List.map_nil, Step.runIdeal, one_mul, mul_assoc]
  change lift a s' (g₄.ideal ω) * (lift a t (g₃.ideal ω) * (lift c a (g₂.ideal ω) *
    lift a s (g₁.ideal ω))) = _
  rw [h₁, h₂, h₃, h₄, ← onPatch_left has, ← onPatch_left has']

end SurfaceComputation
