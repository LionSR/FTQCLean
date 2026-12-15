/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcRunRound

/-!
# Logical steps of the distillation rounds: CNOT by merges and gate teleportation

The rounds of Section 17.3.5 use two logical steps made of lattice-surgery instructions.

* `cnot_by_merges`: the CNOT of Section 17.3.4: an ancilla reset to `|+⟩`, the measurements
  of `Z_c Z_a`, `X_a X_t` and `Z_a`; on states with the ancilla in `|0⟩` it acts as the CNOT
  from `c` to `t` up to a Pauli frame on `c` and `t` fixed by the outcomes, the ancilla left in
  the measured basis state.
* `teleport_diag`: a diagonal gate teleported from an input state `w` on the qubit `i` into the
  qubit `q` by the measurements of `Z_q Z_i` and `X_i`: the gate `diag (w (· + b₁))` up to
  `Z_q^{b₂}`. With `w = |T⟩` it is `T` or `T†` (Protocol 13.2), with `w = |Y⟩` it is `S` or
  `S†`, and with an arbitrary state it is an arbitrary diagonal operator, which is what makes a
  bad input a local error on `q`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.4 (CNOT by lattice surgery) and 13.3 (gate teleportation in Protocol 13.2).
-/

open Finset Matrix

namespace SurfaceComputation

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The CNOT from `c` to `t` on the logical qubits. -/
def cnotOp (c t : A) : Matrix (A → F2) (A → F2) ℂ :=
  Matrix.of fun u u' => if u = Function.update u' t (u' t + u' c) then 1 else 0

/-- The diagonal operator `d (u_q)` on the qubit `q`. -/
def diagAt (q : A) (d : F2 → ℂ) : Matrix (A → F2) (A → F2) ℂ :=
  Matrix.diagonal fun u => d (u q)

/-- The state `v` on the qubit `i` next to the state `ψ` of the other qubits (read with the
qubit `i` set to `0`). -/
def attach (i : A) (v : F2 → ℂ) (ψ : (A → F2) → ℂ) : (A → F2) → ℂ :=
  fun u => v (u i) * ψ (Function.update u i 0)

/-- The `X` basis state `|±_b⟩ = (|0⟩ + (-1)^b |1⟩) / √2`. -/
noncomputable def xKet (b : F2) : F2 → ℂ :=
  fun a => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (b.val * a.val)

open LogicalCompile in
/-- The sign `(-1)^{a b}` of a product of two bits. -/
theorem neg_one_pow_val_mul (a b : F2) : (-1 : ℂ) ^ (a.val * b.val) = sgn (a * b) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [sgn, show (1 : F2).val = 1 from rfl]

/-- The square of `√2` as a complex number. -/
theorem ofReal_sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

open LogicalCompile in
/-- The action of the Pauli operator `X^a Z^b` on the qubit `o`. -/
theorem pauliAt_mulVec (o : A) (a b : F2) (ψ : (A → F2) → ℂ) (u : A → F2) :
    (pauliAt o a b *ᵥ ψ) u = sgn (b * (u o + a)) * ψ (u + Pi.single o a) := by
  simp only [mulVec, dotProduct, pauliAt, Matrix.of_apply]
  rw [Finset.sum_eq_single (u + Pi.single o a)]
  · simp [add_assoc, F2.vec_add_self, neg_one_pow_val_mul]
  · intro v _ hv
    have h : u ≠ v + Pi.single o a := fun h => hv (by rw [h, add_assoc, F2.vec_add_self, add_zero])
    simp [h]
  · simp

/-- The action of the diagonal operator `d (u_q)` on the qubit `q`. -/
theorem diagAt_mulVec (q : A) (d : F2 → ℂ) (ψ : (A → F2) → ℂ) (u : A → F2) :
    (diagAt q d *ᵥ ψ) u = d (u q) * ψ u := by
  rw [diagAt, mulVec_diagonal]

/-- The action of the CNOT from `c` to `t`: the bit of `t` is shifted by the bit of `c`. -/
theorem cnotOp_mulVec {c t : A} (hct : c ≠ t) (ψ : (A → F2) → ℂ) (u : A → F2) :
    (cnotOp c t *ᵥ ψ) u = ψ (Function.update u t (u t + u c)) := by
  simp only [mulVec, dotProduct, cnotOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have key : ∀ u' : A → F2, u = Function.update u' t (u' t + u' c) ↔
      u' = Function.update u t (u t + u c) := by
    intro u'
    constructor <;> rintro rfl <;> funext k <;> by_cases hk : k = t
    all_goals first
      | (subst hk; simp [Function.update_of_ne hct, add_assoc, F2.add_self])
      | simp [hk]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The parity `u_i` read by the `Z` measurement of the qubit `i`. -/
theorem sum_single_mul (i : A) (u : A → F2) : ∑ k, (Pi.single i 1 : A → F2) k * u k = u i := by
  simp [Pi.single_apply]

/-- The parity `u_i + u_j` read by the measurement of `Z_i Z_j`. -/
theorem sum_single_add_single_mul (i j : A) (u : A → F2) :
    ∑ k, (Pi.single i 1 + Pi.single j 1 : A → F2) k * u k = u i + u j := by
  simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]

omit [Fintype A] in
/-- Setting a coordinate forgets a shift of that coordinate. -/
theorem update_add_single_self (u : A → F2) (i : A) (a b : F2) :
    Function.update (u + Pi.single i a) i b = Function.update u i b := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

omit [Fintype A] in
/-- Setting a coordinate commutes with a shift of another coordinate. -/
theorem update_add_single_of_ne {i j : A} (hij : i ≠ j) (u : A → F2) (b c : F2) :
    Function.update (u + Pi.single j b) i c = Function.update u i c + Pi.single j b := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [Pi.single_eq_of_ne hij]
  · simp [hk]

omit [Fintype A] in
/-- Setting a coordinate after a shift of it and of another coordinate. -/
theorem update_add_single_add_single {i j : A} (hij : i ≠ j) (u : A → F2) (a b c : F2) :
    Function.update (u + (Pi.single i a + Pi.single j b)) i c =
      Function.update u i c + Pi.single j b := by
  rw [← add_assoc, update_add_single_of_ne hij, update_add_single_self]

open LogicalCompile in
/-- **The CNOT by lattice surgery, with its frame and scalar**: the frame is `X_t^{b₁ + b₃}
Z_c^{b₂}` and the scalar `(-1)^{b₂ (b₁ + b₃)} / (2 √2)`. -/
theorem cnot_by_merges_eq (c a t : A) (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (b₁ b₂ b₃ : F2) (ψ : (A → F2) → ℂ) :
      (LInstr.mz a).kraus b₃ *ᵥ ((LInstr.mxx a t).kraus b₂ *ᵥ ((LInstr.mzz c a).kraus b₁ *ᵥ
        ((LInstr.prep a PrepState.plus).kraus 0 *ᵥ attach a (Pi.single 0 1) ψ))) =
      (2⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (b₂ * (b₁ + b₃))) • attach a (Pi.single b₃ 1)
        (pauliAt t (b₁ + b₃) 0 *ᵥ (pauliAt c 0 b₂ *ᵥ (cnotOp c t *ᵥ ψ))) := by
  funext u
  have h3 : ∀ x y z : F2, x + y + z + x = y + z := by decide
  simp only [LInstr.kraus, xProj_mulVec, zProj_mulVec, sum_single_add_single_mul, sum_single_mul,
    resetOp_mulVec]
  simp only [attach, Pi.smul_apply, smul_eq_mul, pauliAt_mulVec, cnotOp_mulVec hct,
    PrepState.vec, GateTeleportation.ketPlus, update_add_single_add_single hat,
    update_add_single_of_ne hat, Function.update_idem, Function.update_self, Pi.add_apply,
    Pi.single_eq_same, Pi.single_eq_of_ne hca, Pi.single_eq_of_ne hct, Pi.single_eq_of_ne hat,
    Function.update_of_ne hca, Function.update_of_ne hat.symm, Pi.single_zero, add_zero,
    update_add_single_self, zero_mul, sgn_zero, one_mul]
  rw [update_eq_add_single (Function.update u a 0) t, Function.update_of_ne hat.symm, h3,
    neg_one_pow_val]
  generalize u a = α
  generalize u c = γ
  rcases F2.eq_zero_or_eq_one α with rfl | rfl <;> rcases F2.eq_zero_or_eq_one γ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₂ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₃ with rfl | rfl <;>
    simp [sgn, show (1 : F2) + 1 = 0 from rfl] <;> ring

/-- **The CNOT by lattice surgery**: with the ancilla `a` in `|0⟩`, the reset of `a` to `|+⟩`
and the measurements of `Z_c Z_a`, `X_a X_t`, `Z_a` act as the CNOT from `c` to `t` up to a
Pauli frame `X_t^x Z_c^z` fixed by the outcomes, the ancilla left in `|b₃⟩`. -/
theorem cnot_by_merges (c a t : A) (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (b₁ b₂ b₃ : F2) : ∃ x z : F2, ∀ ψ : (A → F2) → ℂ, ∃ κ : ℂ,
      (LInstr.mz a).kraus b₃ *ᵥ ((LInstr.mxx a t).kraus b₂ *ᵥ ((LInstr.mzz c a).kraus b₁ *ᵥ
        ((LInstr.prep a PrepState.plus).kraus 0 *ᵥ attach a (Pi.single 0 1) ψ))) =
      κ • attach a (Pi.single b₃ 1)
        (pauliAt t x 0 *ᵥ (pauliAt c 0 z *ᵥ (cnotOp c t *ᵥ ψ))) :=
  ⟨b₁ + b₃, b₂, fun ψ => ⟨_, cnot_by_merges_eq c a t hca hat hct b₁ b₂ b₃ ψ⟩⟩

open LogicalCompile in
/-- **Teleportation of a diagonal gate**: with the state `w` on the qubit `i`, the measurements
of `Z_q Z_i` (outcome `b₁`) and `X_i` (outcome `b₂`) apply `Z_q^{b₂} diag (w (· + b₁))` to
`q`, the qubit `i` left in `|±_{b₂}⟩`. -/
theorem teleport_diag (q i : A) (hqi : q ≠ i) (w : F2 → ℂ) (b₁ b₂ : F2)
    (ψ : (A → F2) → ℂ) : ∃ κ : ℂ,
      (LInstr.mx i).kraus b₂ *ᵥ ((LInstr.mzz q i).kraus b₁ *ᵥ attach i w ψ) =
      κ • attach i (xKet b₂) (pauliAt q 0 b₂ *ᵥ (diagAt q (fun a => w (a + b₁)) *ᵥ ψ)) := by
  refine ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (b₂ * b₁), ?_⟩
  funext u
  simp only [LInstr.kraus, xProj_mulVec, zProj_mulVec, sum_single_add_single_mul]
  simp only [attach, Pi.smul_apply, smul_eq_mul, pauliAt_mulVec, diagAt_mulVec, xKet,
    update_add_single_self, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hqi,
    Pi.single_zero, add_zero, Function.update_of_ne hqi, neg_one_pow_val, neg_one_pow_val_mul]
  generalize u i = x
  generalize u q = y
  generalize ψ (Function.update u i 0) = P
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b₂ with rfl | rfl <;>
    simp [sgn, show (1 : F2) + 1 = 0 from rfl] <;> ring_nf <;> simp [ofReal_sqrt_two_sq]

end SurfaceComputation
