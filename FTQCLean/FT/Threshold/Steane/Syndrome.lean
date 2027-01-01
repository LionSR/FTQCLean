/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Preparation.Verification

/-!
# Nondestructive Steane syndrome measurement

The bit-error check couples data to a normalized plus ancilla and reads it in Z.
The phase-error check couples a normalized zero ancilla to data and reads it in X.
Each raw seven-bit record labels a complex-linear, unnormalized branch on data.
See Gottesman, *Surviving as a Quantum Computer in a Classical World*, §§12.3, 13.1.2.
-/

open Matrix Finset Steane713.Ancilla
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome

inductive Axis | bit | phase
  deriving DecidableEq

abbrev Report := Fin 3 → F2
def report (m : Word) : Report := Hamming743.checkMatrix *ᵥ m

theorem mem_translate (m e : Word) : m + e ∈ Hamming743.code ↔ report m = report e := by
  rw [Hamming743.code, LinearCode.mem_ofCheck, Matrix.mulVec_add]
  change report m + report e = 0 ↔ _
  constructor
  · intro h
    have hh := congrArg (· + report e) h
    simpa [add_assoc, F2.vec_add_self] using hh
  · rintro h; rw [h, F2.vec_add_self]

noncomputable abbrev H := Clifford.transversalH Wire
noncomputable abbrev halfRoot := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
noncomputable def plusKet : Ket := (1 / 4 : ℂ) • Gadget.steanePlusState css

open Classical in
theorem plusKet_apply (m : Word) :
    plusKet m = if m ∈ Hamming743.code then (1 / 4 : ℂ) else 0 := by
  simp [plusKet, Gadget.steanePlusState_apply, css, LinearCode.dual_dual, mul_ite]

private theorem H_apply (m y : Word) : H m y = halfRoot ^ 7 * (-1 : ℂ) ^ (m ⬝ᵥ y).val := by
  have single (a b : F2) : (-1 : ℂ) ^ (a.val * b.val) = (-1 : ℂ) ^ (a*b).val := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> rfl
  have signs (s : Finset Wire) : (∏ i ∈ s, (-1 : ℂ) ^ (m i * y i).val) =
      (-1 : ℂ) ^ (∑ i ∈ s, m i * y i).val := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp only [Finset.prod_insert hi, ih, Finset.sum_insert hi]
      rw [← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
        map_add, AddChar.map_add_eq_mul]
  change (∏ i, Qubit.hadamard (m i) (y i)) = _
  simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, single,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, signs]
  rfl

/-- A transversal layer on the candidate wires of the verified zero factory prepares the
normalized uniform state on the sixteen Hamming codewords. -/
theorem H_zero : H *ᵥ zeroKet = plusKet := by
  classical
  have card : Nat.card S = 8 := by
    rw [Module.natCard_eq_pow_finrank (K := F2), Hamming743.hasParams_dual.finrank_eq,
      Nat.card_eq_fintype_card, ZMod.card]
    decide
  have sq : halfRoot ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have coeff : halfRoot ^ 7 * scale * 8 = (1 / 4 : ℂ) := by
    change halfRoot ^ 7 * halfRoot ^ 3 * 8 = _
    rw [← pow_add, show 7+3 = 2*5 by decide, pow_mul, sq]
    norm_num
  funext m
  simp only [Matrix.mulVec, dotProduct, H_apply, zeroKet_apply, mul_ite, mul_zero, ← sum_filter]
  simp_rw [mul_right_comm _ _ scale]
  have hs : ∑ v with v ∈ S, (-1 : ℂ) ^ (m ⬝ᵥ v).val = _ :=
    (sum_congr rfl fun v _ => by rw [dotProduct_comm]).trans
      (LinearCode.sum_neg_one_pow_dotProduct S m)
  simp only [dotProduct] at hs
  rw [← Finset.mul_sum, hs, LinearCode.dual_dual,
    plusKet_apply, card]
  split_ifs
  · exact coeff
  · exact mul_zero _

noncomputable def ancilla : Axis → Ket | .bit => plusKet | .phase => zeroKet

abbrev Registers := Bool × Wire → F2
abbrev State := Registers → ℂ

/-- Read the physical registers as pairs of wires. This is a change of indices. -/
def cells (w : State) : JointKet := fun p => w (fun j => if j.1 then (p j.2).2 else (p j.2).1)

noncomputable def bra : Axis → Word → Word → ℂ
  | .bit, m, y => if y = m then 1 else 0
  | .phase, m, y => H m y

noncomputable def measure (a : Axis) (m : Word) (w : JointKet) : Ket :=
  ∑ y : Word, bra a m y • read y w

theorem cells_product (d v : Ket) : cells (tensorBlock d v) = product d v := rfl

theorem measure_product (a : Axis) (m : Word) (d v : Ket) :
    measure a m (product d v) = (∑ y, bra a m y * v y) • d := by
  funext x
  simp only [measure, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Ancilla.read, product, config,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- All seven physical CNOTs are disjoint and executed in parallel. -/
def gate : Axis → Matrix Registers Registers ℂ
  | .bit => Clifford.transversalCNOT Wire
  | .phase => Gadget.transversalCNOTRev Wire

noncomputable def branch (a : Axis) (m : Word) (d v : Ket) : Ket :=
  measure a m (cells (gate a *ᵥ tensorBlock d v))

abbrev xz (x z : Word) : Pauli Wire := Pauli.ofX x * Pauli.ofZ z
noncomputable abbrev act (P : Pauli Wire) (v : Ket) := Pauli.toMatrix P *ᵥ v

private theorem anc_scale (d v : Ket) (c : ℂ) :
    tensorBlock d (c • v) = c • tensorBlock d v := by
  ext t
  simp [tensorBlock, mul_left_comm]

theorem gate_clean (a : Axis) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    gate a *ᵥ tensorBlock ψ (ancilla a) = tensorBlock ψ (ancilla a) := by
  cases a with
  | bit =>
    simp only [gate, ancilla, plusKet, anc_scale, Matrix.mulVec_smul,
      Gadget.transversalCNOT_mulVec_tensorBlock_steanePlusState (C := css) hψ]
  | phase =>
    simp only [gate, ancilla, zeroKet, anc_scale, Matrix.mulVec_smul,
      Gadget.transversalCNOTRev_mulVec_tensorBlock_steaneZeroState (C := css) hψ]

/-- The records of both orientations can be contracted after physical Pauli propagation. -/
theorem propagated (a : Axis) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) (x z u v : Word) :
    gate a *ᵥ tensorBlock (act (xz x z) ψ) (act (xz u v) (ancilla a)) =
      match a with
      | .bit => tensorBlock (act (xz x (z+v)) ψ) (act (xz (u+x) v) (ancilla .bit))
      | .phase => tensorBlock (act (xz (x+u) z) ψ) (act (xz u (v+z)) (ancilla .phase)) := by
  cases a <;> rw [← Gadget.toMatrix_twoBlockPauli_mulVec_tensorBlock, Matrix.mulVec_mulVec]
  · have hc := gate_clean .bit hψ
    simp only [gate] at hc
    rw [gate, Clifford.transversalCNOT_mul_toMatrix, Gadget.steaneEC_X_propagation,
      ← Matrix.mulVec_mulVec, hc,
      Gadget.toMatrix_twoBlockPauli_mulVec_tensorBlock]
  · have hc := gate_clean .phase hψ
    simp only [gate] at hc
    rw [gate, Gadget.transversalCNOTRev_mul_toMatrix, Gadget.steaneEC_Z_propagation,
      ← Matrix.mulVec_mulVec, hc,
      Gadget.toMatrix_twoBlockPauli_mulVec_tensorBlock]

private theorem x_shift (e : Word) (d : Ket) (m : Word) :
    act (Pauli.ofX e) d m = d (m+e) := by
  have test (s : Word) : m = s + e ↔ s = m + e := by
    constructor <;> intro h <;> rw [h, add_assoc, F2.vec_add_self, add_zero]
  simp [act, Matrix.mulVec, dotProduct, Pauli.toMatrix_apply, test]

private theorem h_pauli (P : Pauli Wire) (d : Ket) :
    H *ᵥ act P d = act (PauliAut.transversalH Wire P) (H *ᵥ d) := by
  rw [act, Matrix.mulVec_mulVec, Clifford.transversalH_mul_toMatrix, ← Matrix.mulVec_mulVec]

def component : Axis → Word → Word → Word | .bit, x, _ => x | .phase, _, z => z

/-- For any logical superposition and any (possibly high-weight) Pauli shift, each raw
record either vanishes or preserves the entire shifted ket with its exact amplitude. -/
theorem ideal_record (a : Axis) (m x z : Word) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    branch a m (act (xz x z) ψ) (ancilla a) =
      if report m = report (component a x z) then (1 / 4 : ℂ) • act (xz x z) ψ else 0 := by
  have h := propagated a hψ x z 0 0
  simp only [xz, GenPauli.ofX_zero, GenPauli.ofZ_zero, one_mul, mul_one, act,
    map_one, Matrix.one_mulVec] at h
  rw [branch, h]
  cases a with
  | bit =>
    simp only [cells_product, measure_product, bra, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add, add_zero, component]
    change act (Pauli.ofX x) plusKet m • _ = _
    rw [x_shift, plusKet_apply, mem_translate]
    by_cases hm : report m = report x <;> simp only [hm, ↓reduceIte, zero_smul]
  | phase =>
    simp only [cells_product, measure_product, bra, add_zero, zero_add, component]
    change (H *ᵥ act (Pauli.ofZ z) zeroKet) m • _ = _
    rw [h_pauli, PauliAut.transversalH_ofZ, H_zero, x_shift, plusKet_apply, mem_translate]
    by_cases hm : report m = report z <;> simp only [hm, ↓reduceIte, zero_smul]

set_option maxRecDepth 100000 in
/-- Each three-bit syndrome has sixteen compatible raw measurement words. -/
theorem records_per_report (t : Report) :
    (univ.filter (fun m : Word => report m = t)).card = 16 := by
  revert t
  decide

/-- Summing the squared norms of the raw branches preserves the squared norm of the
Pauli-shifted input. This includes the full logical subspace of each syndrome sector. -/
theorem ideal_record_norm (a : Axis) (x z : Word) {ψ : Ket} (hψ : ψ ∈ code.codeSpace) :
    ∑ m : Word, star (branch a m (act (xz x z) ψ) (ancilla a)) ⬝ᵥ
        branch a m (act (xz x z) ψ) (ancilla a) =
      star (act (xz x z) ψ) ⬝ᵥ act (xz x z) ψ := by
  simp_rw [ideal_record _ _ _ _ hψ]
  let d := act (xz x z) ψ
  let s := report (component a x z)
  have h (m : Word) : star (if report m = s then (1 / 4 : ℂ) • d else 0) ⬝ᵥ
      (if report m = s then (1 / 4 : ℂ) • d else 0) =
      if report m = s then (1 / 16 : ℂ) * (star d ⬝ᵥ d) else 0 := by
    by_cases hm : report m = s
    · simp only [hm, ↓reduceIte, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      norm_num
      ring
    · simp [hm]
  change (∑ m : Word, star (if report m = s then (1 / 4 : ℂ) • d else 0) ⬝ᵥ
    (if report m = s then (1 / 4 : ℂ) • d else 0)) = _
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, records_per_report, nsmul_eq_mul]
  change (16 : ℂ) * ((1 / 16 : ℂ) * (star d ⬝ᵥ d)) = _
  ring

end Steane713.Syndrome
