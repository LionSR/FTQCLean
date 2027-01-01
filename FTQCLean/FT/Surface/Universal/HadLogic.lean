/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Distillation.Teleport

/-!
# The logical Hadamard as a lattice-surgery program with one ancilla

The Hadamard is, up to a phase, `√X S √X`. Each factor is teleported into the data qubit `x`
through an ancilla prepared in `|Y⟩`:

* `√X` (twice): reset the ancilla to `|Y⟩`, measure `X_x X_a`, read the ancilla in the `Z`
  basis (the destructive readout of the next reset);
* `S`: reset the ancilla to `|Y⟩`, measure `Z_x Z_a`, then `X_a`;

and the ancilla ends in `|0⟩`. `hadProg x` is this program of eight steps on the qubits
`Option κ` (the ancilla is `none`). `hadProg_tens`: for every word of records, the program sends
`φ ⊗ |0⟩` to a multiple of `(X^a Z^b H_x φ) ⊗ |0⟩`, the Pauli frame `(a, b) = hadFrame x l`
depending on the records only.

This replaces the transversal Hadamard followed by the rotation of the patch (Section 17.3.4)
by the injection of `|Y⟩` states, which the same section uses for the phase gate.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4 (Figure 17.24; the phase gate by `|Y⟩` injection).
-/

open Finset Matrix

namespace SurfaceComputation

open LogicalCompile

variable {κ : Type}

/-- **The logical Hadamard on `x` as a program with the ancilla `none`**: `√X`, `S`, `√X`, each
teleported through a fresh `|Y⟩` on the ancilla, then the ancilla reset to `|0⟩`. -/
def hadProg (x : κ) : List (GInstr (Option κ)) :=
  [ug (.prep none .stateY), ug (.mxx (some x) none), ug (.prep none .stateY),
    ug (.mzz (some x) none), ug (.mx none), ug (.prep none .stateY),
    ug (.mxx (some x) none), ug (.prep none .zero)]

/-- The program of the Hadamard has eight steps. -/
@[simp] theorem length_hadProg (x : κ) : (hadProg x).length = 8 := rfl

variable [Fintype κ] [DecidableEq κ]

/-- `X^a Z^b` squares to the sign `(-1)^{a b}`. -/
theorem pauliAt_mulVec_pauliAt (o : κ) (a b : F2) (ψ : (κ → F2) → ℂ) :
    pauliAt o a b *ᵥ (pauliAt o a b *ᵥ ψ) = F2.sign ℂ (a * b) • ψ := by
  funext u
  have hu : u + Pi.single o a + Pi.single o a = u := by
    rw [add_assoc, ← Pi.single_add, F2.add_self, Pi.single_zero, add_zero]
  rw [pauliAt_mulVec, pauliAt_mulVec, hu, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  simp only [Pi.add_apply, Pi.single_eq_same]
  generalize u o = y
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp [F2.sign_eq_ite,
      show (1 : F2) + 1 = 0 from rfl]

/-- The amplitudes of `|Y⟩ = R_{π/4} |+⟩`: `(1 ∓ i) / 2`. -/
theorem ketY_apply (z : F2) : ketY z = (1 - F2.sign ℂ z * Complex.I) / 2 := by
  have h := stateY_vec_apply z
  simp only [PrepState.vec] at h
  rw [h]
  rcases F2.eq_zero_or_eq_one z with rfl | rfl
  · rw [MagicRealize.rf_zero, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, F2.sign_zero]
    field_simp
    push_cast
    ring
  · rw [MagicRealize.rf_one, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [F2.sign_eq_ite, one_ne_zero, ↓reduceIte]
    field_simp
    push_cast
    ring

/-- `|Y⟩` is an eigenvector of `Y`: `⟨c + 1|Y⟩ = i (-1)^c ⟨c|Y⟩`. -/
theorem ketY_add_one (c : F2) : ketY (c + 1) = Complex.I * F2.sign ℂ c * ketY c := by
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp only [ketY_apply, F2.sign_eq_ite, show (1 : F2) + 1 = 0 from rfl, zero_add,
      one_ne_zero, ↓reduceIte] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **The measurement of `X_q X_a` followed by the reset of the ancilla**: measuring `X_q X_a`
with outcome `b`, then reading the ancilla in the `Z` basis with outcome `c` and resetting it to
`s`, acts on the data as `(μ(c) + (-1)^b μ(c + 1) X_q) / 2`. -/
theorem teleport_xdiag_tens (q : κ) (μ s : F2 → ℂ) (b c : F2) (ψ : (κ → F2) → ℂ) :
    resetOp none s c *ᵥ (xProj (Pi.single (some q) 1 + Pi.single none 1) b *ᵥ tens ψ μ) =
      tens ((2 : ℂ)⁻¹ • (μ c • ψ + (F2.sign ℂ b * μ (c + 1)) • (flipOp (Pi.single q 1) *ᵥ ψ))) s :=
        by
  funext u
  have h1 : (fun i => (Function.update u none c + (Pi.single (some q) 1 + Pi.single none 1) :
      Option κ → F2) (some i)) = (fun i => u (some i)) + Pi.single q 1 := by
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [hi]
  have h0 : (fun i => Function.update u none c (some i)) = fun i => u (some i) := by
    funext i; simp
  simp only [resetOp_mulVec, xProj_mulVec, tens, h0, h1, F2.neg_one_pow_val_eq_sign]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, flipOp_mulVec, Function.update_self,
    Pi.single_eq_same, Pi.single_eq_of_ne (Option.some_ne_none q).symm, zero_add]
  ring

/-- The operator `1 + i (-1)^s X_q`, a multiple of `√X` on the qubit `q` (of its inverse for
`s = 1`). -/
noncomputable def sqrtXOp (q : κ) (s : F2) (ψ : (κ → F2) → ℂ) : (κ → F2) → ℂ :=
  ψ + (Complex.I * F2.sign ℂ s) • (flipOp (Pi.single q 1) *ᵥ ψ)

/-- **`√X` teleported through `|Y⟩`**: with the ancilla in a multiple of `|Y⟩`, the measurement
of `X_q X_a` with outcome `b` and the reset of the ancilla after its readout `c` act on the data
as a multiple of `1 + i (-1)^{b + c} X_q`. -/
theorem teleport_sqrtX_tens (q : κ) (k : ℂ) (s : F2 → ℂ) (b c : F2) (ψ : (κ → F2) → ℂ) :
    resetOp none s c *ᵥ (xProj (Pi.single (some q) 1 + Pi.single none 1) b *ᵥ
      tens ψ (k • ketY)) = tens (((2 : ℂ)⁻¹ * (k * ketY c)) • sqrtXOp q (b + c) ψ) s := by
  rw [teleport_xdiag_tens]
  congr 1
  funext v
  simp only [sqrtXOp, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ketY_add_one, F2.sign_add]
  ring

/-- `1 + i (-1)^s X_q` is linear. -/
theorem sqrtXOp_smul (q : κ) (s : F2) (c : ℂ) (ψ : (κ → F2) → ℂ) :
    sqrtXOp q s (c • ψ) = c • sqrtXOp q s ψ := by
  rw [sqrtXOp, sqrtXOp, mulVec_smul, smul_add, smul_comm]

omit [Fintype κ] [DecidableEq κ] in
/-- A diagonal operator on one qubit is linear. -/
theorem dg_smul (q : κ) (d : F2 → ℂ) (c : ℂ) (W : (κ → F2) → ℂ) :
    dg q d (c • W) = c • dg q d W := by
  funext v
  simp only [dg, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The Hadamard as `√X S √X`**: the operator `(1 + i (-1)^{s₃} X) D (1 + i (-1)^{s₁} X)`,
with `D` the diagonal `y ↦ ⟨y + l₃|Y⟩ (-1)^{l₄ (y + l₃)}` (the teleported phase gate), is a
multiple of `X^a Z^b H` for `a = 1 + l₃ + l₄ + s₃`, `b = 1 + s₁ + l₃ + l₄`. -/
theorem sqrtXOp_dg_sqrtXOp (q : κ) (s₁ l₃ l₄ s₃ : F2) (φ : (κ → F2) → ℂ) :
    sqrtXOp q s₃ (dg q (fun y => ketY (y + l₃) * F2.sign ℂ (l₄ * (y + l₃))) (sqrtXOp q s₁ φ)) =
      (((Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * (-Complex.I) ^ (s₁.val + l₄.val + s₃.val))) •
        (pauliAt q (1 + l₃ + l₄ + s₃) (1 + s₁ + l₃ + l₄) *ᵥ (Clifford.hadamard q *ᵥ φ)) := by
  funext v
  have e2 : v + Pi.single q 1 + Pi.single q 1 = v := by
    rw [add_assoc, ← Pi.single_add, F2.add_self, Pi.single_zero, add_zero]
  have e3 : ∀ a c : F2, Function.update (v + Pi.single q a) q c = Function.update v q c := by
    intro a c
    funext i
    by_cases hi : i = q
    · subst hi; simp
    · simp [hi]
  have hs : ∀ K t S : ℂ, ((Real.sqrt 2 : ℝ) : ℂ) * K * (t * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * S)) =
      K * (t * S) := fun K t S => by
    have : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by simp
    field_simp
  simp only [sqrtXOp, dg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, flipOp_mulVec, e2,
    pauliAt_mulVec, hadamard_mulVec, e3, F2.sum_eq, hs]
  simp only [Pi.single_eq_same]
  have h1 : φ (v + Pi.single q 1) = φ (Function.update v q (v q + 1)) := by
    rw [update_eq_add_single]
    congr 2
    rw [add_comm, ← add_assoc, F2.add_self, zero_add]
  have h0 : φ v = φ (Function.update v q (v q)) := by rw [Function.update_eq_self]
  rw [h0, h1]
  generalize v q = y
  have sg1 : F2.sign ℂ 1 = -1 := by simp [F2.sign_eq_ite]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq, neg_one_mul]
  rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
  · simp only [zero_add, show (1 : F2) + 1 = 0 from rfl]
    generalize φ (Function.update v q 0) = p₀
    generalize φ (Function.update v q 1) = p₁
    rcases F2.eq_zero_or_eq_one s₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one l₃ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one l₄ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s₃ with rfl | rfl <;>
    simp only [ketY_apply, F2.sign_zero, sg1, show (1 : F2) + 1 = 0 from rfl,
      show (1 : F2).val = 1 from rfl, show (0 : F2).val = 0 from rfl, add_zero, zero_add,
      mul_zero, mul_one, one_mul] <;>
    ring_nf <;>
    simp only [Complex.I_sq, Complex.I_pow_four, hI3] <;>
    ring_nf

/-- **The program of the Hadamard as a product of its eight operators.** -/
theorem progProd_hadProg (x : κ) (l : Fin 8 → F2) :
    progProd (hadProg x) l =
      resetOp none GateTeleportation.ketZero (l 7) *
        (xProj (Pi.single (some x) 1 + Pi.single none 1) (l 6) *
          (resetOp none ketY (l 5) * (xProj (Pi.single none 1) (l 4) *
            (zProj (Pi.single (some x) 1 + Pi.single none 1) (l 3) *
              (resetOp none ketY (l 2) * (xProj (Pi.single (some x) 1 + Pi.single none 1) (l 1) *
                (resetOp none ketY (l 0) * 1))))))) :=
  rfl

/-- **The program of the Hadamard on product states**: for every word of records `l` there are a
Pauli frame and a scalar such that the program sends `φ ⊗ |0⟩` to the scalar times
`(X^a Z^b H_x φ) ⊗ |0⟩`. The scalar is zero for the records of probability zero. -/
theorem hadProg_tens (x : κ) (l : Fin (hadProg x).length → F2) :
    ∃ fr : F2 × F2, ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      progProd (hadProg x) l *ᵥ tens φ (Pi.single 0 1) =
        c • tens (pauliAt x fr.1 fr.2 *ᵥ (Clifford.hadamard x *ᵥ φ)) (Pi.single 0 1) := by
  change Fin 8 → F2 at l
  refine ⟨(1 + l 3 + l 4 + (l 6 + l 7), 1 + (l 1 + l 2) + l 3 + l 4),
    2⁻¹ * (2⁻¹ * F2.sign ℂ (l 4 * l 5) * ketY (l 7)) *
      (2⁻¹ * ((Pi.single 0 1 : F2 → ℂ) (l 0) * ketY (l 2)) * (((Real.sqrt 2 : ℝ) : ℂ) * (Complex.I *
        (-Complex.I) ^ ((l 1 + l 2).val + (l 4).val + (l 6 + l 7).val)))), fun φ => ?_⟩
  rw [progProd_hadProg, mul_one]
  simp only [← mulVec_mulVec]
  rw [resetOp_none_tens, teleport_sqrtX_tens, teleport_tens, resetOp_none_tens,
    teleport_sqrtX_tens, dg_smul, sqrtXOp_smul, sqrtXOp_dg_sqrtXOp, smul_smul, smul_smul,
    tens_smul_left, smul_tens]
  congr 2
  ring

/-- **The Pauli frame of the Hadamard program** for the word of records `l`. -/
noncomputable def hadFrame (x : κ) (l : Fin (hadProg x).length → F2) : F2 × F2 :=
  (hadProg_tens x l).choose

/-- The defining property of the Pauli frame. -/
theorem hadFrame_spec (x : κ) (l : Fin (hadProg x).length → F2) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      progProd (hadProg x) l *ᵥ tens φ (Pi.single 0 1) =
        c • tens (pauliAt x (hadFrame x l).1 (hadFrame x l).2 *ᵥ (Clifford.hadamard x *ᵥ φ))
          (Pi.single 0 1) :=
  (hadProg_tens x l).choose_spec

end SurfaceComputation
