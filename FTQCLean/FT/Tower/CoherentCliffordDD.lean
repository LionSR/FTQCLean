/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.QubitBathOps
import FTQCLean.FT.Tower.DecoupledWaits

/-!
# Dynamical decoupling inside the coherent threshold theorem of the quantum Clifford tower

`FTQCLean.FT.Tower.DecoupledWaits` implements the wait locations of the concatenated *bit*
circuits by the robust eight-pulse Eulerian sequence `X Z X Z Z X Z X` (Viola–Knill) and shows
that the coherent tower threshold then applies with the second-order decoupling residual. This
file does the same **for the quantum Clifford tower** (`STower.towerS`, the Steane code, coherent
noise with a shared bath, `QCoh.QNoise`). There the location operators write a register cell
(`QCoh.slotOp`) and the faulty parts must be finite sums of local qubit matrices times bath
operators; the pulse sequence and the decoupled evolution are exponentials, and are brought into
this form by the closed algebra `QCoh.qloc` of operators on a set of qubits and the bath
(`FTQCLean.FT.Tower.QubitBathOps`).

## Results

* `qX`, `qZ`, `qX_eq`, `qZ_eq`: the Pauli operators of one qubit on register, qubits and bath, as
  unitaries, equal to `X_q ⊗ 1` and `Z_q ⊗ 1`.
* `ddFrame`, `ddPulse`, `isCayleyFrame_dd`, `frameAfter_eulerXZ_dd`, `norm_pulsed_sub_exp_le_dd`:
  **the Eulerian decoupling theorem for any pair of anticommuting self-inverse unitaries** `X`,
  `Z` of a C*-algebra: the pulsed evolution is `exp (ddExp)` up to `ddRes S`,
  `S = 4 (2 |τ| ‖H‖ + |w| (‖F_X‖ + ‖F_Z‖))`.
* `twirlM_eq_smul_one`, `twirl_mem_qloc_empty`: **the Pauli twirl of a qubit decouples it**: an
  operator on the qubit `q` and the bath is twirled into `1 ⊗ E`, an operator on the bath alone.
* `exp_ddExp_eq_qbOp`: the decoupled evolution is `1 ⊗ e`, a bath operator: **it performs the
  ideal wait exactly** (identity on every qubit), as the location form `slotOp l (idealK) A`
  requires.
* `QDDNoise`, `QDDNoise.toQNoise`: coherent noise on a Clifford circuit in which the designated
  (plain) waits are decoupled is a `QCoh.QNoise` of amplitude `max q (ddRes S)`.
* `exists_level_wrongProbQ_dd`, `exists_level_wrongProbQ_dd_of_strength`: **the threshold of the
  Steane tower with decoupled waits**: gate amplitude `q < 1 / 10484640` and decoupling strength
  `S ≤ 1 / 4580` suffice for every accuracy (a first-order wait amplitude would need
  `8 |τ| ‖H‖ < 1 / 10484640`).
* `qX_coupling`: the coupling `X_q` itself (self-adjoint, on the qubit `q`) meets the hypotheses.
* `zz_coupling`: the two-qubit coupling `Z_a Z_b` meets the locality and norm hypotheses of
  `QCohAKP.QAKPNoise`.

## Restrictions

* Only plain waits (no Hadamard or phase flag) are decoupled; the other locations carry coherent
  noise of amplitude `q` as in `QCoh.QNoise`.
* The coupling during a decoupled wait acts on the waiting qubit and the bath (a `1`-local
  coupling); the bath may correlate all locations, with memory.
* As in `QCoh.exists_level_wrongProbQ`, the bound is on the outcomes the ideal circuit never
  produces.

## References

* L. Viola, E. Knill, *Robust dynamical decoupling of quantum systems with bounded controls*,
  Phys. Rev. Lett. 90, 037901 (2003).
* H. K. Ng, D. A. Lidar, J. Preskill, *Combining dynamical decoupling with fault-tolerant quantum
  computation*, Phys. Rev. A 84, 012305 (2011).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Sections
  15.8 (Theorem 15.5) and 18.5.
-/

open Matrix Finset

namespace QCohDD

open QCoh CSSTower HTower STower CoherentTower EulerianDecoupling DynamicalDecoupling
  DecoupledWaits

/-! ## Part 1: the Pauli operators of one qubit on register, qubits and bath -/

section Pauli

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unit vector `e_q`. -/
abbrev eQ (q : Q) : Q → F2 := Pi.single q 1

omit [Fintype L] [DecidableEq L] [Fintype Q] in
theorem flipC_flipC (q : Q) (p : Cfg L Q) : (p.1, (p.2 + eQ q) + eQ q) = p := by
  rw [add_assoc, f2_add_self, add_zero]

variable (L) in
/-- Flipping the qubit `q` of a configuration. -/
def flipC (q : Q) : Cfg L Q ≃ Cfg L Q :=
  Function.Involutive.toPerm (fun p => (p.1, p.2 + eQ q)) (flipC_flipC q)

variable (L H) in
/-- **The Pauli operator `X_q`** on register, qubits and bath, a unitary. -/
noncomputable def qX (q : Q) : unitary (CoherentTower.Op (Cfg L Q) H) :=
  Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.piLpCongrLeft 2 ℂ H (flipC L q))

variable (L H) in
/-- **The Pauli operator `Z_q`** on register, qubits and bath, a unitary. -/
noncomputable def qZ (q : Q) : unitary (CoherentTower.Op (Cfg L Q) H) :=
  Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.piLpCongrRight 2 fun p : Cfg L Q =>
    if p.2 q = 0 then LinearIsometryEquiv.refl ℂ H else LinearIsometryEquiv.neg ℂ)

theorem qX_apply (q : Q) (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    (qX L H q : CoherentTower.Op (Cfg L Q) H) Ψ p = Ψ (p.1, p.2 + eQ q) := by
  have h : (flipC L q).symm p = (p.1, p.2 + eQ q) :=
    (Equiv.symm_apply_eq _).mpr (flipC_flipC q p).symm
  simp [qX, Unitary.coe_symm_linearIsometryEquiv_apply, h]

theorem qZ_apply (q : Q) (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    (qZ L H q : CoherentTower.Op (Cfg L Q) H) Ψ p = sg (p.2 q) • Ψ p := by
  change (LinearIsometryEquiv.piLpCongrRight 2 (fun p : Cfg L Q =>
    if p.2 q = 0 then LinearIsometryEquiv.refl ℂ H else LinearIsometryEquiv.neg ℂ) Ψ) p = _
  rw [LinearIsometryEquiv.piLpCongrRight_apply]
  rcases F2.eq_zero_or_eq_one (p.2 q) with h | h <;> simp [h]

/-- `X_q = X_q ⊗ 1`. -/
theorem qX_eq (q : Q) :
    (qX L H q : CoherentTower.Op (Cfg L Q) H) = qbOp L (pmat (eQ q) 0) 1 := by
  ext Ψ p
  rw [qX_apply, qbOp_apply, sum_eq_single (p.2 + eQ q)]
  · rw [pmat_apply, ite_eq_left (by rw [add_assoc, f2_add_self, add_zero])]
    simp
  · intro y _ hy
    rw [pmat_apply, ite_eq_right, zero_smul]
    intro h
    exact hy (by rw [h, add_assoc, f2_add_self, add_zero])
  · simp

/-- `Z_q = Z_q ⊗ 1`. -/
theorem qZ_eq (q : Q) :
    (qZ L H q : CoherentTower.Op (Cfg L Q) H) = qbOp L (pmat 0 (eQ q)) 1 := by
  ext Ψ p
  rw [qZ_apply, qbOp_apply, sum_eq_single p.2]
  · rw [pmat_apply, ite_eq_left (add_zero _).symm, single_dotProduct, one_mul]
    simp
  · intro y _ hy
    rw [pmat_apply, ite_eq_right, zero_smul]
    intro h
    exact hy (by rw [h, add_zero])
  · simp

omit [Fintype L] [DecidableEq L] in
theorem dot_eQ_self (q : Q) : eQ q ⬝ᵥ eQ q = 1 := by
  rw [single_dotProduct, one_mul]
  exact Pi.single_eq_same q 1

theorem qX_mul_self (q : Q) :
    (qX L H q : CoherentTower.Op (Cfg L Q) H) * qX L H q = 1 := by
  rw [qX_eq, qbOp_mul, pmat_mul_pmat, zero_dotProduct, sg_zero, one_smul, f2_add_self (eQ q),
    add_zero, pmat_zero_zero, mul_one, qbOp_one_one]

theorem qZ_mul_self (q : Q) :
    (qZ L H q : CoherentTower.Op (Cfg L Q) H) * qZ L H q = 1 := by
  rw [qZ_eq, qbOp_mul, pmat_mul_pmat, dotProduct_zero, sg_zero, one_smul, f2_add_self (eQ q),
    add_zero, pmat_zero_zero, mul_one, qbOp_one_one]

/-- `Z_q X_q = - X_q Z_q`. -/
theorem qZ_mul_qX (q : Q) :
    (qZ L H q : CoherentTower.Op (Cfg L Q) H) * qX L H q =
      -((qX L H q : CoherentTower.Op (Cfg L Q) H) * qZ L H q) := by
  rw [qZ_eq, qX_eq, qbOp_mul, qbOp_mul, pmat_mul_pmat, pmat_mul_pmat, dot_eQ_self, zero_dotProduct,
    sg_one, sg_zero, one_smul]
  simp only [zero_add, add_zero]
  rw [qbOp_smul, neg_one_smul]

/-- `X_q` acts only on the qubit `q`. -/
theorem qX_mem_qloc (q : Q) : (qX L H q : CoherentTower.Op (Cfg L Q) H) ∈ qloc L H {q} := by
  rw [qX_eq]
  exact qbOp_mem_qloc (isLocalMat_pmat (single_mem_supF q 1 (mem_singleton_self q))
    (zero_mem_supF _)) 1

/-- `Z_q` acts only on the qubit `q`. -/
theorem qZ_mem_qloc (q : Q) : (qZ L H q : CoherentTower.Op (Cfg L Q) H) ∈ qloc L H {q} := by
  rw [qZ_eq]
  exact qbOp_mem_qloc (isLocalMat_pmat (zero_mem_supF _)
    (single_mem_supF q 1 (mem_singleton_self q))) 1

end Pauli

/-! ## Part 2: Eulerian decoupling with two anticommuting self-inverse unitaries -/

section Frames

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
  [StarRing 𝔸] [CStarRing 𝔸] (X Z : unitary 𝔸)

/-- The frames `X ^ a Z ^ c`, `(a, c) ∈ ℤ₂ × ℤ₂`. -/
noncomputable def ddFrame (g : ZMod 2 × ZMod 2) : unitary 𝔸 :=
  (if g.1 = 0 then 1 else X) * (if g.2 = 0 then 1 else Z)

/-- The two ideal pulses: `X` (label `false`) and `Z` (label `true`). -/
noncomputable def ddPulse (a : Bool) : unitary 𝔸 :=
  if a then Z else X

/-- **The decoupled exponent** of the sequence `X Z X Z Z X Z X`:
`-2 i τ Π(H) - i w ∑_λ Π(F_λ)`, `Π` the twirl over the frames. -/
noncomputable def ddExp (F : Bool → 𝔸) (Hf : 𝔸) (τ w : ℝ) : 𝔸 :=
  (-(Complex.I * τ)) • ((2 : ℂ) • twirl (ddFrame X Z) Hf) +
    (-(Complex.I * w)) • ∑ a, twirl (ddFrame X Z) (F a)

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem coe_ddFrame (g : ZMod 2 × ZMod 2) :
    (ddFrame X Z g : 𝔸) = (if g.1 = 0 then 1 else (X : 𝔸)) * (if g.2 = 0 then 1 else (Z : 𝔸)) := by
  rw [ddFrame, Submonoid.coe_mul]
  split_ifs <;> rfl

variable {X Z}
variable (hX : (X : 𝔸) * X = 1) (hZ : (Z : 𝔸) * Z = 1) (hZX : (Z : 𝔸) * X = -((X : 𝔸) * Z))
include hX hZ hZX

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] hZ hZX in
theorem star_eq_of_mul_self : star (X : 𝔸) = X :=
  calc star (X : 𝔸) = star (X : 𝔸) * ((X : 𝔸) * X) := by rw [hX, mul_one]
    _ = X := by rw [← mul_assoc, Unitary.star_mul_self_of_mem X.property, one_mul]

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] hZX in
/-- **The twirl over the frames**: `Π(x) = (x + X x X) + Z (x + X x X) Z`. -/
theorem twirl_ddFrame (x : 𝔸) :
    twirl (ddFrame X Z) x = (x + (X : 𝔸) * x * X) + (Z : 𝔸) * (x + (X : 𝔸) * x * X) * Z := by
  have sX := star_eq_of_mul_self hX
  have sZ := star_eq_of_mul_self (X := Z) hZ
  rw [twirl, Fintype.sum_prod_type, sum_zmod_two', sum_zmod_two', sum_zmod_two']
  simp only [coe_ddFrame, one_ne_zero, ↓reduceIte, mul_one, one_mul, star_one, star_mul, sX, sZ]
  noncomm_ring

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem ddPulse_mul_ddFrame (a : Bool) (g : ZMod 2 × ZMod 2) :
    (ddPulse X Z a : 𝔸) * ddFrame X Z g =
      (if a = true ∧ g.1 ≠ 0 then -1 else 1 : ℂ) • (ddFrame X Z (xzNext a g) : 𝔸) := by
  have hXX : ∀ M : 𝔸, (X : 𝔸) * ((X : 𝔸) * M) = M := fun M => by rw [← mul_assoc, hX, one_mul]
  have hZXM : ∀ M : 𝔸, (Z : 𝔸) * ((X : 𝔸) * M) = -((X : 𝔸) * ((Z : 𝔸) * M)) := fun M => by
    rw [← mul_assoc, hZX, neg_mul, mul_assoc]
  obtain ⟨c₁, c₂⟩ := g
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases Matrix.zmod_two_cases c₁ with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c₂ with rfl | rfl <;>
    cases a <;>
    simp [ddPulse, coe_ddFrame, xzNext, h2, hX, hZ, hXX, hZX, hZXM]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
theorem isCayleyFrame_dd : IsCayleyFrame (ddPulse X Z) (ddFrame X Z) xzNext := by
  intro a g x
  rw [ddPulse_mul_ddFrame hX hZ hZX]
  split_ifs <;> simp

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] hZX in
/-- The Eulerian sequence returns to the identity frame: `X Z X Z Z X Z X = 1`. -/
theorem frameAfter_eulerXZ_dd : (frameAfter (ddPulse X Z) eulerXZ 1 : 𝔸) = 1 := by
  have hXX : ∀ M : 𝔸, (X : 𝔸) * ((X : 𝔸) * M) = M := fun M => by rw [← mul_assoc, hX, one_mul]
  have hZZ : ∀ M : 𝔸, (Z : 𝔸) * ((Z : 𝔸) * M) = M := fun M => by rw [← mul_assoc, hZ, one_mul]
  simp [frameAfter, eulerXZ, ddPulse, Submonoid.coe_mul, hXX, hZZ, hX]

/-- **Robust decoupling with the sequence `X Z X Z Z X Z X`** (Viola–Knill 2003, with
`EulerianDecoupling.eulerian_decoupling`): with imperfect pulses `X e^{-iw F_X}`, `Z e^{-iw F_Z}`
and free evolutions `e^{-iτH}`, the pulsed evolution is `exp (ddExp)` up to `ddRes S`,
`S = 4 (2 |τ| ‖H‖ + |w| (‖F_X‖ + ‖F_Z‖))`. -/
theorem norm_pulsed_sub_exp_le_dd (F : Bool → 𝔸) (Hf : 𝔸) (τ w : ℝ) :
    ‖pulsedEvolution (ddPulse X Z) F Hf τ w eulerXZ - NormedSpace.exp (ddExp X Z F Hf τ w)‖ ≤
      ddRes (ddStrength τ w ‖Hf‖ (∑ a, ‖F a‖)) := by
  have h := (eulerian_decoupling (isCayleyFrame_dd hX hZ hZX) (g₀ := (0, 0))
    (by rw [coe_ddFrame]; simp) isEulerianCycle_eulerXZ F Hf τ w).1
  rw [frameAfter_eulerXZ_dd hX hZ, one_mul] at h
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool] at h
  unfold ddRes ddStrength ddExp
  convert h using 4

omit hX hZ hZX in
theorem norm_pulsed_le_dd [Nontrivial 𝔸] [StarModule ℂ 𝔸] {F : Bool → 𝔸} {Hf : 𝔸}
    (hF : ∀ a, IsSelfAdjoint (F a)) (hH : IsSelfAdjoint Hf) (τ w : ℝ) :
    ∀ l : List Bool, ‖pulsedEvolution (ddPulse X Z) F Hf τ w l‖ ≤ 1
  | [] => by simp [pulsedEvolution]
  | a :: l => by
    have hfree : ∀ (M : 𝔸), IsSelfAdjoint M → ∀ t : ℝ, ‖freeEvolution M t‖ ≤ 1 := by
      intro M hM t
      have hx : (-(Complex.I * t)) • M ∈ skewAdjoint 𝔸 := by
        rw [skewAdjoint.mem_iff, star_smul, hM.star_eq, ← neg_smul]
        congr 1
        simp
      let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
      rw [freeEvolution, CStarRing.norm_of_mem_unitary
        (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hx)]
    rw [pulsedEvolution]
    have hp : ‖(ddPulse X Z a : 𝔸)‖ ≤ 1 :=
      (CStarRing.norm_of_mem_unitary (ddPulse X Z a).property).le
    calc _ ≤ ‖pulsedEvolution (ddPulse X Z) F Hf τ w l‖ *
          (‖(ddPulse X Z a : 𝔸)‖ * ‖freeEvolution (F a) w‖ * ‖freeEvolution Hf τ‖) := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))
      _ ≤ 1 * (1 * 1 * 1) := by
          gcongr
          · exact norm_pulsed_le_dd hF hH τ w l
          · exact hfree _ (hF a) w
          · exact hfree _ hH τ
      _ = 1 := by norm_num

end Frames

/-! ## Part 3: the twirl of a qubit decouples it; the decoupled evolution is a bath operator -/

section Twirl

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The twirl over `{1, X_q, Z_q, X_q Z_q}` on qubit matrices. -/
noncomputable def twirlM (q : Q) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  (M + pmat (eQ q) 0 * M * pmat (eQ q) 0) +
    pmat 0 (eQ q) * (M + pmat (eQ q) 0 * M * pmat (eQ q) 0) * pmat 0 (eQ q)

omit [Fintype Q] [DecidableEq Q] in
theorem f2_add_add_self (e a : Q → F2) : e + a + e = a := by
  rw [add_comm e a, add_assoc, f2_add_self, add_zero]

/-- `X_q P X_q = (-1)^{b_q} P` for `P = X^a Z^b`. -/
theorem pmat_conjX (q : Q) (a b : Q → F2) :
    pmat (eQ q) 0 * pmat a b * pmat (eQ q) 0 = sg (b ⬝ᵥ eQ q) • pmat a b := by
  rw [pmat_mul_pmat, Matrix.smul_mul, pmat_mul_pmat, smul_smul, zero_dotProduct, sg_zero,
    one_mul, zero_add, add_zero, f2_add_add_self]

/-- `Z_q P Z_q = (-1)^{a_q} P` for `P = X^a Z^b`. -/
theorem pmat_conjZ (q : Q) (a b : Q → F2) :
    pmat 0 (eQ q) * pmat a b * pmat 0 (eQ q) = sg (eQ q ⬝ᵥ a) • pmat a b := by
  rw [pmat_mul_pmat, Matrix.smul_mul, pmat_mul_pmat, smul_smul, dotProduct_zero, sg_zero,
    mul_one, zero_add, add_zero, f2_add_add_self]

theorem twirlM_pmat (q : Q) (a b : Q → F2) :
    twirlM q (pmat a b) = ((1 + sg (b ⬝ᵥ eQ q)) * (1 + sg (eQ q ⬝ᵥ a))) • pmat a b := by
  unfold twirlM
  rw [pmat_conjX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, pmat_conjZ]
  module

/-- The twirl on qubit matrices is linear. -/
noncomputable def twirlML (q : Q) :
    Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ] Matrix (Q → F2) (Q → F2) ℂ where
  toFun := twirlM q
  map_add' M N := by
    unfold twirlM
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c M := by
    unfold twirlM
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      RingHom.id_apply]

/-- **The twirl decouples the qubit**: the twirl of a matrix acting only on the qubit `q` is a
multiple of the identity. -/
theorem twirlM_eq_smul_one (q : Q) {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : IsLocalMat {q} M) : ∃ c : ℂ, twirlM q M = c • 1 := by
  have hspan := mem_span_pmat hM
  have h := map_mem_span' (twirlML q) (T := {1}) (fun N hN => ?_) hspan
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    exact ⟨c, hc.symm⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := hN
    change twirlM q (pmat a b) ∈ _
    rw [twirlM_pmat]
    by_cases hbq : b q = 0
    · by_cases haq : a q = 0
      · have ha0 : a = 0 := funext fun q' => by
          by_cases h : q' = q
          · rw [h, haq]; rfl
          · exact mem_supF.mp ha q' (by simpa using h)
        have hb0 : b = 0 := funext fun q' => by
          by_cases h : q' = q
          · rw [h, hbq]; rfl
          · exact mem_supF.mp hb q' (by simpa using h)
        rw [ha0, hb0, pmat_zero_zero]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · have h1 : a q = 1 := (F2.eq_zero_or_eq_one _).resolve_left haq
        rw [single_dotProduct, one_mul, h1, sg_one, add_neg_cancel, mul_zero, zero_smul]
        exact Submodule.zero_mem _
    · have h1 : b q = 1 := (F2.eq_zero_or_eq_one _).resolve_left hbq
      rw [dotProduct_single, mul_one, h1, sg_one, add_neg_cancel, zero_mul, zero_smul]
      exact Submodule.zero_mem _

/-- The twirl is additive. -/
theorem twirl_sum {𝔸 : Type*} [NormedRing 𝔸] [StarRing 𝔸] {G : Type*} [Fintype G]
    (ρ : G → unitary 𝔸) {ι : Type*} (s : Finset ι) (x : ι → 𝔸) :
    twirl ρ (∑ i ∈ s, x i) = ∑ i ∈ s, twirl ρ (x i) := by
  unfold twirl
  simp only [mul_sum, sum_mul]
  exact sum_comm

theorem twirl_qbOp (q : Q) (M : Matrix (Q → F2) (Q → F2) ℂ) (E : H →L[ℂ] H) :
    twirl (ddFrame (qX L H q) (qZ L H q)) (qbOp L M E) = qbOp L (twirlM q M) E := by
  rw [twirl_ddFrame (𝔸 := CoherentTower.Op (Cfg L Q) H) (X := qX L H q) (Z := qZ L H q)
    (qX_mul_self q) (qZ_mul_self q), qX_eq, qZ_eq]
  simp only [twirlM, qbOp_mul, qbOp_add, mul_add, add_mul, one_mul, mul_one]

/-- **The twirl of an operator on the qubit `q` and the bath is a bath operator.** -/
theorem twirl_mem_qloc_empty (q : Q) {O : CoherentTower.Op (Cfg L Q) H}
    (hO : O ∈ qloc L H {q}) : twirl (ddFrame (qX L H q) (qZ L H q)) O ∈ qloc L H ∅ := by
  obtain ⟨W, hW, rfl⟩ := mem_qloc.mp hO
  rw [qbW_eq_sum hW, twirl_sum]
  refine Subalgebra.sum_mem _ fun u _ => ?_
  rw [twirl_sum]
  refine Subalgebra.sum_mem _ fun v _ => ?_
  rw [twirl_qbOp]
  obtain ⟨c, hc⟩ := twirlM_eq_smul_one q (isLocalMat_unitM {q} u v)
  rw [hc, qbOp_smul]
  exact Subalgebra.smul_mem _ (qbOp_mem_qloc (isLocalMat_one _) _) _

omit [Fintype L] [DecidableEq L] in
theorem supF_empty : supF (∅ : Finset Q) = {0} := by
  ext a
  simp only [mem_supF, notMem_empty, not_false_eq_true, forall_const, mem_singleton]
  exact ⟨fun h => funext h, fun h q => by rw [h]; rfl⟩

omit [Fintype L] [DecidableEq L] in
theorem unitM_empty : unitM (∅ : Finset Q) 0 0 = 1 := by
  ext x y
  simp only [unitM, Matrix.one_apply]
  have hr : ∀ z : Q → F2, restr ∅ z = 0 := fun z => funext fun q => by simp [restr]
  simp only [hr, true_and, notMem_empty, not_false_eq_true, forall_const]
  exact if_congr ⟨fun h => funext h, fun h q => by rw [h]⟩ rfl rfl

omit [CompleteSpace H] in
/-- **An operator on the bath alone is `1 ⊗ E`.** -/
theorem eq_qbOp_of_mem_qloc_empty {O : CoherentTower.Op (Cfg L Q) H} (hO : O ∈ qloc L H ∅) :
    ∃ E : H →L[ℂ] H, O = qbOp L 1 E := by
  obtain ⟨W, hW, rfl⟩ := mem_qloc.mp hO
  refine ⟨W 0 0, ?_⟩
  rw [qbW_eq_sum hW, supF_empty, sum_singleton, sum_singleton, unitM_empty]

theorem pulsed_mem_qloc (q : Q) {F : Bool → CoherentTower.Op (Cfg L Q) H}
    {Hf : CoherentTower.Op (Cfg L Q) H} (hF : ∀ a, F a ∈ qloc L H {q}) (hH : Hf ∈ qloc L H {q})
    (τ w : ℝ) : ∀ l : List Bool,
      pulsedEvolution (ddPulse (qX L H q) (qZ L H q)) F Hf τ w l ∈ qloc L H {q}
  | [] => Subalgebra.one_mem _
  | a :: l => by
    rw [pulsedEvolution]
    refine Subalgebra.mul_mem _ (pulsed_mem_qloc q hF hH τ w l) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ ?_ (exp_mem_qloc (Subalgebra.smul_mem _ (hF a) _)))
      (exp_mem_qloc (Subalgebra.smul_mem _ hH _)))
    cases a
    · exact qX_mem_qloc q
    · exact qZ_mem_qloc q

/-- **The decoupled evolution acts on the bath alone**: if the coupling and the pulse errors act
only on the qubit `q` and the bath, `exp (ddExp) = 1 ⊗ e` for a bath operator `e`. -/
theorem exp_ddExp_eq_qbOp (q : Q) {F : Bool → CoherentTower.Op (Cfg L Q) H}
    {Hf : CoherentTower.Op (Cfg L Q) H} (hF : ∀ a, F a ∈ qloc L H {q}) (hH : Hf ∈ qloc L H {q})
    (τ w : ℝ) : ∃ E : H →L[ℂ] H,
      NormedSpace.exp (ddExp (qX L H q) (qZ L H q) F Hf τ w) = qbOp L 1 E := by
  refine eq_qbOp_of_mem_qloc_empty (exp_mem_qloc ?_)
  refine Subalgebra.add_mem _ (Subalgebra.smul_mem _ (Subalgebra.smul_mem _
    (twirl_mem_qloc_empty q hH) _) _) (Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun a _ =>
      twirl_mem_qloc_empty q (hF a)) _)

end Twirl

/-! ## Part 4: coherent noise with decoupled waits on a Clifford circuit, and the threshold -/

/-- **Coherent non-Markovian noise with dynamically decoupled waits on a Clifford circuit**
(Gottesman, Section 18.5 combined with Theorem 15.5). The locations `l` with `ddQ l = some b` are
plain waits on the qubit `b`, implemented physically by the eight-pulse Eulerian sequence
`X Z X Z Z X Z X` on `b` (followed by the write of `0` into the cell of the wait): free
evolutions `e^{-iτ H_l}` under a system-bath coupling `H_l` acting on `b` and the bath (any bath
Hamiltonian included), and imperfect pulses `X e^{-iw F_{l,X}}`, `Z e^{-iw F_{l,Z}}` with pulse
errors acting on `b` and the bath. The other locations are coherent noise of amplitude `q` as in
`QCoh.QNoise`. The bath is shared by all locations, with arbitrary memory. -/
structure QDDNoise {Out : Type} (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q τ w hmax fmax : ℝ) where
  /-- The qubit of a decoupled wait (`none` for the other locations). -/
  ddQ : D.L → Option D.Q
  /-- The decoupled locations are plain waits. -/
  wait_of : ∀ x ∈ D.prog, ∀ b, ddQ x.1 = some b →
    x.2 = Op.wait b ∧ D.had x.1 = false ∧ D.ph x.1 = false
  /-- The operators of the other locations. -/
  V : D.L → CoherentTower.Op (Cfg D.L D.Q) H
  /-- Their ideal parts. -/
  G : D.L → CoherentTower.Op (Cfg D.L D.Q) H
  norm_V_le : ∀ l, ddQ l = none → ‖V l‖ ≤ 1
  ideal : ∀ x ∈ D.prog, ddQ x.1 = none → ∃ A : Bool → H →L[ℂ] H, G x.1 = slotOp x.1 (idealK D x) A
  local_fault : ∀ x ∈ D.prog, ddQ x.1 = none → IsLocalFault D x (V x.1 - G x.1)
  norm_sub_le : ∀ l, ddQ l = none → ‖V l - G l‖ ≤ q
  /-- The system-bath coupling during a decoupled wait. -/
  Hf : D.L → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The errors of the two pulses of a decoupled wait. -/
  Fe : D.L → Bool → CoherentTower.Op (Cfg D.L D.Q) H
  sa_Hf : ∀ l, IsSelfAdjoint (Hf l)
  sa_Fe : ∀ l a, IsSelfAdjoint (Fe l a)
  local_Hf : ∀ l b, ddQ l = some b → Hf l ∈ qloc D.L H {b}
  local_Fe : ∀ l b a, ddQ l = some b → Fe l a ∈ qloc D.L H {b}
  norm_Hf_le : ∀ l, ‖Hf l‖ ≤ hmax
  norm_Fe_le : ∀ l, ∑ a, ‖Fe l a‖ ≤ fmax

namespace QDDNoise

variable {Out : Type} {D : STower.Circuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {q τ w hmax fmax : ℝ}

/-- The physical operator of a location: the cell write after the pulse sequence for a
decoupled wait. -/
noncomputable def Vact (Nz : QDDNoise D H q τ w hmax fmax) (l : D.L) :
    CoherentTower.Op (Cfg D.L D.Q) H :=
  match Nz.ddQ l with
  | some b => cellP l * pulsedEvolution (ddPulse (qX D.L H b) (qZ D.L H b)) (Nz.Fe l) (Nz.Hf l)
      τ w eulerXZ
  | none => Nz.V l

/-- The ideal part of a location: the cell write after the decoupled evolution for a decoupled
wait. -/
noncomputable def Gact (Nz : QDDNoise D H q τ w hmax fmax) (l : D.L) :
    CoherentTower.Op (Cfg D.L D.Q) H :=
  match Nz.ddQ l with
  | some b => cellP l * NormedSpace.exp (ddExp (qX D.L H b) (qZ D.L H b) (Nz.Fe l) (Nz.Hf l) τ w)
  | none => Nz.G l

omit [CompleteSpace H] in
/-- The ideal Kraus operators of a plain wait: the identity (outcome `0`) and `0`. -/
theorem idealK_wait {x : D.L × Op D.Q} {b : D.Q} (hx : x.2 = Op.wait b)
    (hh : D.had x.1 = false) (hp : D.ph x.1 = false) :
    idealK D x = fun c => if c then 0 else 1 := by
  funext c
  obtain ⟨l, op⟩ := x
  simp only at hx hh hp
  subst hx
  simp [idealK, skraus, hkraus, baseH, baseKraus, hh, hp, faultX_zero, faultZ_zero,
    pmat_zero_zero]

theorem Vact_some (Nz : QDDNoise D H q τ w hmax fmax) {l : D.L} {b : D.Q}
    (h : Nz.ddQ l = some b) : Nz.Vact l = cellP l *
      pulsedEvolution (ddPulse (qX D.L H b) (qZ D.L H b)) (Nz.Fe l) (Nz.Hf l) τ w eulerXZ := by
  simp only [Vact, h]

theorem Vact_none (Nz : QDDNoise D H q τ w hmax fmax) {l : D.L} (h : Nz.ddQ l = none) :
    Nz.Vact l = Nz.V l := by
  simp only [Vact, h]

theorem Gact_some (Nz : QDDNoise D H q τ w hmax fmax) {l : D.L} {b : D.Q}
    (h : Nz.ddQ l = some b) : Nz.Gact l = cellP l *
      NormedSpace.exp (ddExp (qX D.L H b) (qZ D.L H b) (Nz.Fe l) (Nz.Hf l) τ w) := by
  simp only [Gact, h]

theorem Gact_none (Nz : QDDNoise D H q τ w hmax fmax) {l : D.L} (h : Nz.ddQ l = none) :
    Nz.Gact l = Nz.G l := by
  simp only [Gact, h]

theorem norm_Vact_le [Nontrivial H] (Nz : QDDNoise D H q τ w hmax fmax) (l : D.L) :
    ‖Nz.Vact l‖ ≤ 1 := by
  cases h : Nz.ddQ l with
  | none => rw [Nz.Vact_none h]; exact Nz.norm_V_le l h
  | some b =>
    rw [Nz.Vact_some h]
    refine (norm_mul_le _ _).trans ?_
    calc _ ≤ 1 * 1 := mul_le_mul (norm_cellP_le l)
          (norm_pulsed_le_dd (Nz.sa_Fe l) (Nz.sa_Hf l) τ w eulerXZ) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem ideal_Gact (Nz : QDDNoise D H q τ w hmax fmax) (x : D.L × Op D.Q) (hx : x ∈ D.prog) :
    ∃ A : Bool → H →L[ℂ] H, Nz.Gact x.1 = slotOp x.1 (idealK D x) A := by
  cases h : Nz.ddQ x.1 with
  | none => rw [Nz.Gact_none h]; exact Nz.ideal x hx h
  | some b =>
    obtain ⟨hw, hh, hp⟩ := Nz.wait_of x hx b h
    obtain ⟨E, hE⟩ := exp_ddExp_eq_qbOp b (Nz.local_Fe x.1 b · h) (Nz.local_Hf x.1 b h) τ w
    refine ⟨fun _ => E, ?_⟩
    rw [Nz.Gact_some h, hE, cellP_mul_qbOp, idealK_wait hw hh hp]

theorem local_fault_act (Nz : QDDNoise D H q τ w hmax fmax) (x : D.L × Op D.Q)
    (hx : x ∈ D.prog) : IsLocalFault D x (Nz.Vact x.1 - Nz.Gact x.1) := by
  cases h : Nz.ddQ x.1 with
  | none => rw [Nz.Vact_none h, Nz.Gact_none h]; exact Nz.local_fault x hx h
  | some b =>
    rw [Nz.Vact_some h, Nz.Gact_some h, ← mul_sub]
    obtain ⟨hw, -, -⟩ := Nz.wait_of x hx b h
    obtain ⟨E, hE⟩ := exp_ddExp_eq_qbOp b (Nz.local_Fe x.1 b · h) (Nz.local_Hf x.1 b h) τ w
    rw [hE]
    have hmem := Subalgebra.sub_mem _ (pulsed_mem_qloc b (Nz.local_Fe x.1 b · h)
      (Nz.local_Hf x.1 b h) τ w eulerXZ)
      (qloc_mono (empty_subset {b}) (qbOp_mem_qloc (L := D.L) (isLocalMat_one _) E))
    have hS : opSupp x.2 = {b} := by rw [hw]; rfl
    obtain ⟨n, M, E', hM, heq⟩ := cellP_mul_mem_qloc hmem x.1
    exact ⟨n, M, E', fun i c => hS ▸ hM i c, heq⟩

theorem norm_sub_act [Nontrivial H] (Nz : QDDNoise D H q τ w hmax fmax) (l : D.L) :
    ‖Nz.Vact l - Nz.Gact l‖ ≤ max q (ddRes (ddStrength τ w hmax fmax)) := by
  cases h : Nz.ddQ l with
  | none =>
    rw [Nz.Vact_none h, Nz.Gact_none h]
    exact (Nz.norm_sub_le l h).trans (le_max_left _ _)
  | some b =>
    rw [Nz.Vact_some h, Nz.Gact_some h, ← mul_sub]
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_cellP_le l)).trans ?_
    refine le_trans ?_ (le_max_right _ _)
    refine (norm_pulsed_sub_exp_le_dd (𝔸 := CoherentTower.Op (Cfg D.L D.Q) H)
      (X := qX D.L H b) (Z := qZ D.L H b) (qX_mul_self b) (qZ_mul_self b) (qZ_mul_qX b) (Nz.Fe l)
      (Nz.Hf l) τ w).trans (ddRes_mono ?_ ?_)
    · exact ddStrength_nonneg τ w (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
    · exact ddStrength_mono τ w (Nz.norm_Hf_le l) (Nz.norm_Fe_le l)

/-- **Decoupled waits are coherent noise of second-order amplitude on the Clifford circuit.** The
noise model with decoupled waits is a `QCoh.QNoise` of amplitude `max q (ddRes S)`,
`S = 4 (2 |τ| h_max + |w| f_max)`: the ideal part of a decoupled wait is the decoupled evolution,
which is `1 ⊗ e` (a bath operator), hence performs the ideal wait, and the deviation, acting
only on the waiting qubit, the cell and the bath, is the DD residual. -/
noncomputable def toQNoise [Nontrivial H] (Nz : QDDNoise D H q τ w hmax fmax) :
    QNoise D H (max q (ddRes (ddStrength τ w hmax fmax))) where
  V := Nz.Vact
  G := Nz.Gact
  norm_V_le := Nz.norm_Vact_le
  ideal := Nz.ideal_Gact
  local_fault := Nz.local_fault_act
  norm_sub_le := Nz.norm_sub_act

end QDDNoise

section Threshold

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **Dynamical decoupling inside the threshold theorem of the quantum Clifford tower**
(Gottesman, Sections 18.5 and 15.8): for the Steane tower under coherent non-Markovian noise in
which every location has amplitude `q` and the plain waits are protected by the Eulerian
sequence `X Z X Z Z X Z X`, the threshold condition is `max q (ddRes S) < 1 / 10484640`,
`S = 4 (2 |τ| h_max + |w| f_max)`: the waits enter only through the second-order DD residual.
For every `ε > 0`, from some level on, every such simulation gives an impossible outcome with
probability at most `ε ^ 2 ‖h₀‖ ^ 2`. -/
theorem exists_level_wrongProbQ_dd (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {q τ w hmax fmax : ℝ} (hq : 0 ≤ q)
    (hlt : max q (ddRes (ddStrength τ w hmax fmax)) < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (Nz : QDDNoise (towerS C L) H q τ w hmax fmax) (h₀ : H),
      wrongProbQ C (towerS C L) (Nz.toQNoise.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  obtain ⟨L₀, hL₀⟩ := exists_level_wrongProbQ (H := H) C hC (le_max_of_le_left hq) hlt hε
  exact ⟨L₀, fun L hL Nz h₀ => hL₀ L hL Nz.toQNoise h₀⟩

/-- **The decoupled threshold of the Clifford tower in terms of the bare noise strength.** If the
locations have coherent amplitude `q < 1 / 10484640` and the decoupling sequences have strength
`S = 4 (2 |τ| h_max + |w| f_max) ≤ 1 / 4580`, the Steane tower reaches every accuracy. Without
decoupling, a wait of duration `8 τ` under the coupling `h_max` has first-order amplitude, and
the threshold `8 |τ| h_max ≲ 1 / 10484640` would be about two thousand times smaller. -/
theorem exists_level_wrongProbQ_dd_of_strength (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {q τ w hmax fmax : ℝ} (hq : 0 ≤ q)
    (hqlt : q < 1 / 10484640) (hh : 0 ≤ hmax) (hf : 0 ≤ fmax)
    (hS : ddStrength τ w hmax fmax ≤ 1 / 4580) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (Nz : QDDNoise (towerS C L) H q τ w hmax fmax) (h₀ : H),
      wrongProbQ C (towerS C L) (Nz.toQNoise.evolution (initVec _ _ h₀)) ≤ ε ^ 2 * ‖h₀‖ ^ 2 := by
  refine exists_level_wrongProbQ_dd C hC hq (max_lt hqlt ?_) hε
  have h0 := ddStrength_nonneg τ w hh hf
  have h1 : |ddStrength τ w hmax fmax| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  calc ddRes (ddStrength τ w hmax fmax) ≤ 2 * ddStrength τ w hmax fmax ^ 2 := ddRes_le_sq h1
    _ ≤ 2 * (1 / 4580) ^ 2 := by gcongr
    _ < 1 / 10484640 := by norm_num

end Threshold

/-! ## Part 5: the hypotheses are met by nontrivial couplings -/

section Instances

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bit-flip coupling `X_q` (and the dephasing coupling `Z_q`) of the waiting qubit meets the
hypotheses of `QDDNoise`: self-adjoint, acting only on `q`, of norm at most `1`. -/
theorem qX_coupling [Nontrivial H] (q : Q) :
    IsSelfAdjoint (qX L H q : CoherentTower.Op (Cfg L Q) H) ∧
      (qX L H q : CoherentTower.Op (Cfg L Q) H) ∈ qloc L H {q} ∧
      IsSelfAdjoint (qZ L H q : CoherentTower.Op (Cfg L Q) H) ∧
      (qZ L H q : CoherentTower.Op (Cfg L Q) H) ∈ qloc L H {q} ∧
      ‖(qX L H q : CoherentTower.Op (Cfg L Q) H)‖ ≤ 1 :=
  ⟨star_eq_of_mul_self (qX_mul_self q), qX_mem_qloc q,
    star_eq_of_mul_self (X := qZ L H q) (qZ_mul_self q), qZ_mem_qloc q,
    (CStarRing.norm_of_mem_unitary (qX L H q).property).le⟩

/-- `Z_a Z_b = Z_b Z_a`. -/
theorem qZ_mul_qZ_comm (a b : Q) :
    (qZ L H a : CoherentTower.Op (Cfg L Q) H) * qZ L H b =
      (qZ L H b : CoherentTower.Op (Cfg L Q) H) * qZ L H a := by
  rw [qZ_eq, qZ_eq, qbOp_mul, qbOp_mul, pmat_mul_pmat, pmat_mul_pmat, dotProduct_zero,
    dotProduct_zero, add_comm (eQ a)]

/-- **A two-qubit coupling for the AKP model**: `Z_a Z_b` is self-adjoint, acts only on the qubits
`a`, `b` (and trivially on the bath), and has norm at most `1`; it meets the hypotheses
`QCohAKP.QAKPNoise.local_Ham`, `norm_Ham_le` (with `str = 1`) and, through
`CoherentAKP.norm_stepFactor_le_one`, `norm_step_le`. -/
theorem zz_coupling [Nontrivial H] (a b : Q) :
    IsSelfAdjoint ((qZ L H a : CoherentTower.Op (Cfg L Q) H) * qZ L H b) ∧
      (qZ L H a : CoherentTower.Op (Cfg L Q) H) * qZ L H b ∈ qloc L H {a, b} ∧
      ‖(qZ L H a : CoherentTower.Op (Cfg L Q) H) * qZ L H b‖ ≤ 1 := by
  have sa : star (qZ L H a : CoherentTower.Op (Cfg L Q) H) = qZ L H a :=
    star_eq_of_mul_self (X := qZ L H a) (qZ_mul_self a)
  have sb : star (qZ L H b : CoherentTower.Op (Cfg L Q) H) = qZ L H b :=
    star_eq_of_mul_self (X := qZ L H b) (qZ_mul_self b)
  refine ⟨?_, Subalgebra.mul_mem _ (qloc_mono (by simp) (qZ_mem_qloc a))
    (qloc_mono (by simp) (qZ_mem_qloc b)), ?_⟩
  · rw [IsSelfAdjoint, star_mul, sa, sb, qZ_mul_qZ_comm]
  · exact (CStarRing.norm_of_mem_unitary ((qZ L H a) * (qZ L H b)).property).le

end Instances

end QCohDD
