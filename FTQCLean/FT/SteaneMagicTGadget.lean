/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SteaneFTProtocol
import FTQCLean.FT.GeneralCode.OneBitTeleport

/-!
# The Steane `T` gadget with a fault-tolerantly prepared magic state

`FTQCLean.FT.SteaneFTProtocol` assembles Theorem 13.3 for the Steane code with the `T` gadget of
`FTQCLean.FT.HilbertMagicInjection`, whose ancilla `(I ⊗ T̄)|Φ̄⟩` is prepared ideally and then hit
by one fault location per qubit. This file replaces that ancilla by the encoded magic state
prepared **fault-tolerantly by Lemma 13.5** (the cat-state measurement of `H^⊗7`), as in the proof
of Theorem 13.3: "for step 1, we invoke lemma 13.5". Every part of the resulting `T` gadget is a
noisy gadget with arbitrary faults; the gadget is assembled with the composition theorem
`QCode.IdealDecoder.oneBitTeleport_isFTGate`.

## The gadget (`TMagicBranch`)

1. **Magic state** (Lemma 13.5): Knill EC on an arbitrary input, then three rounds of the
   cat-state measurement of `H^⊗7` interleaved with two Knill EC gadgets, kept when the majority
   is `0`; this prepares the `H`-type magic state `magicH` (`SteaneFTProtocol.PrepBranch`).
2. **Conversion to `T|+⟩`** (the Clifford relation between the `H`-type and `T`-type magic
   states): the transversal gate `(H S H)^⊗7`, which is the logical `H̄ S̄† H̄`, followed by an
   arbitrary error. `H S† H` maps `(X + Z)/√2` to `(X + Y)/√2`, so it maps `magicH` to a multiple
   of `T|+⟩` (`magicT_one`: the amplitudes satisfy `m₁ = e^{iπ/4} m₀`).
3. **One-bit teleportation** (Figure 13.6): the transversal `CNOT` from the data block to the
   ancilla block with arbitrary faults on the pairs, the measurement of the logical `Z̄` of the
   ancilla block by Lemma 13.5 (three cat rounds of `Z^⊗7` with Knill EC), and the transversal
   correction `(S†)^⊗7 = S̄` when the outcome is `1` (the identity when it is `0`), followed by an
   arbitrary error.

## Main results

* `SteaneMagicT.transversal1_phOne_mul_encoderMatrix`: the transversal phase gate
  `diag(1, c)^⊗7` with `c⁴ = 1` is the logical `diag(1, c³)` (so `S^⊗7 = S̄†`,
  `(S†)^⊗7 = S̄`, `Z^⊗7 = Z̄`).
* `SteaneMagicT.magicT_one`: `H̄ S̄† H̄ magicH` is a multiple of `T|+⟩`.
* `SteaneMagicT.contractTwo_blkCX_injectTwo`: the logical one-bit teleportation circuit with the
  outcome `l` is `diag(m(l + x))`; `SteaneMagicT.corr_teleport_eq`: with the correction it is a
  multiple of the logical `T` for both outcomes.
* `SteaneMagicT.TMagicBranch.isFTGate` (**the `T` gadget with the Lemma 13.5 magic state
  satisfies GPP and GCP**, every fault an arbitrary operator, `t = 1`).
* `SteaneMagicT.protocolMagic`, `SteaneMagicT.nonempty_ftProtocol_magic`: **Theorem 13.3 for the
  Steane code with a fault-tolerantly prepared magic state** (Definition 10.5): the protocol of
  `SteaneFTProtocol` with this `T` gadget.

## Restrictions

The remaining idealizations are those of the components: the Bell pairs of the Knill EC gadgets
are ideal states followed by a fault location on each qubit, and the cat states of the Lemma 13.5
measurements are any states passing the `s`-filter of the cat code (the output of a verified cat
preparation, not built here). The magic state is produced by Lemma 13.5 with post-selection, not by
the distillation of Protocol 13.4.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3 and its proof,
  Lemma 13.5, Section 13.3 (magic states, Figure 13.6), Section 11.3 (transversal gates of the
  7-qubit code), Definition 10.5.
-/

open Finset Matrix QCode CliffordCat
open PauliFrame (majority)
open PauliFrame.CatMeasCircuit (repProd)

namespace SteaneMagicT

open PauliFrame PauliFrame.ECCircuit HilbertStrip.CodeSim SteaneFTProtocol
open PauliFrame.TInjection (omega8 tau tau_one_eq)

/-! ### Transversal phase gates of the Steane code -/

/-- The one-qubit phase gate `diag(1, c)`. -/
noncomputable def phOne (c : ℂ) : Matrix F2 F2 ℂ := Matrix.diagonal fun b => if b = 0 then 1 else c

/-- The logical phase gate `diag(1, c)` of one encoded qubit. -/
noncomputable def phL (c : ℂ) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  Matrix.diagonal fun x => if x 0 = 0 then 1 else c

theorem phOne_one : phOne 1 = 1 := by
  ext a b
  simp [phOne, Matrix.diagonal_apply, Matrix.one_apply]

theorem phL_one : phL 1 = 1 := by
  ext a b
  simp [phL, Matrix.diagonal_apply, Matrix.one_apply]

theorem phOne_unitary {c : ℂ} (hc : star c * c = 1) : phOne c ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, phOne,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  split_ifs <;> simp_all

/-- A transversal operator of one-qubit diagonal gates is diagonal. -/
theorem transversal1_diagonal_apply {ι : Type} [Fintype ι] (g : ι → F2 → ℂ)
    (d a : ι → F2) :
    FT.transversal1 (fun i => Matrix.diagonal (g i)) d a =
      if d = a then ∏ i, g i (d i) else 0 := by
  rw [FT.transversal1, Matrix.piKronecker_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

open Steane713 Hamming743 PauliFrame.TInjection in
theorem prod_phOne (c : ℂ) (d : Fin 7 → F2) :
    ∏ i, (if d i = 0 then (1 : ℂ) else c) = c ^ hammingNorm d := by
  simp only [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul, hammingNorm]

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState} {hMin : F.IsMinWeight}

omit [Fintype κ] [DecidableEq κ] in
open Steane713 Hamming743 PauliFrame.TInjection in
/-- **The transversal phase gates of the Steane code** (Section 11.3): for `c⁴ = 1`,
`diag(1, c)^⊗7` is the logical `diag(1, c³)`, for every frame with the transversal logical
operators: the codewords of even parity have weight `0` or `4`, those of odd parity weight `3`
or `7`. In particular `Z^⊗7 = Z̄`, `S^⊗7 = S̄†` and `(S†)^⊗7 = S̄`. -/
theorem transversal1_phOne_mul_encoderMatrix (hZ : F.zbar 0 = logicalZ)
    (hX : F.xbar 0 = logicalX) {c : ℂ} (hc : c ^ 4 = 1) :
    FT.transversal1 (fun _ : Fin 7 => phOne c) * F.encoderMatrix z =
      F.encoderMatrix z * phL (c ^ 3) := by
  ext d t
  have hL : (FT.transversal1 (fun _ : Fin 7 => phOne c) * F.encoderMatrix z) d t =
      c ^ hammingNorm d * F.encoderMatrix z d t := by
    rw [Matrix.mul_apply, Finset.sum_eq_single d]
    · rw [phOne, transversal1_diagonal_apply, ite_eq_left rfl, prod_phOne]
    · intro b _ hb
      rw [phOne, transversal1_diagonal_apply]
      simp [Ne.symm hb]
    · simp
  have hR : (F.encoderMatrix z * phL (c ^ 3)) d t =
      F.encoderMatrix z d t * (if t 0 = 0 then 1 else c ^ 3) := by
    rw [phL, Matrix.mul_diagonal]
  rw [hL, hR, encoderMatrix_apply F hZ hX]
  by_cases hd : checkMatrix *ᵥ d = 0 ∧ parity d = t 0
  · rw [ite_eq_left hd]
    rcases hamming_weight_mod_four d hd.1 with ⟨hp, hw⟩ | ⟨hp, hw⟩
    · rw [← hd.2, hp, ite_eq_left rfl,
        ← Nat.div_add_mod (hammingNorm d) 4, hw, add_zero, pow_mul, hc, one_pow]
      ring
    · rw [← hd.2, hp, ite_eq_right (by decide),
        ← Nat.div_add_mod (hammingNorm d) 4, hw, pow_add, pow_mul, hc, one_pow]
      ring
  · rw [ite_eq_right hd]
    ring

/-! ### The logical magic states -/

/-- The logical `Z`. -/
noncomputable abbrev zL : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ := phL (-1)

/-- The one-qubit `Z`. -/
noncomputable abbrev zOne : Matrix F2 F2 ℂ := phOne (-1)

theorem zOne_mul_self : zOne * zOne = 1 := by
  ext a b
  simp only [zOne, phOne, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem fin1_ext {x : Fin 1 → F2} {o : F2} : (x = fun _ => o) ↔ x 0 = o :=
  ⟨fun h => h ▸ rfl, fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h⟩

/-- `∑` over one logical qubit. -/
theorem sum_fin1 (f : (Fin 1 → F2) → ℂ) : ∑ x, f x = f (fun _ => 0) + f (fun _ => 1) := by
  rw [← (Equiv.funUnique (Fin 1) F2).symm.sum_comp]
  exact Fin.sum_univ_two _

/-- The measured projectors of the logical `Z` are the basis projectors. -/
theorem logProj_zL (o : F2) :
    logProj zL o = Matrix.single (fun _ => o) (fun _ => o) 1 := by
  ext x y
  simp only [logProj, phL, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.diagonal_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    have hx : ((fun _ => o) = x) ↔ x 0 = o := eq_comm.trans fin1_ext
    rcases F2.eq_zero_or_eq_one o with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one (x 0) with h | h <;>
      simp [hx, h, sgn_one] <;> norm_num
  · have : ¬ ((fun _ => o) = x ∧ (fun _ => o) = y) := fun h => hxy (h.1.symm.trans h.2)
    simp [hxy, this]

/-- `1/√2`. -/
noncomputable abbrev qinv : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem qinv_mul_self : qinv * qinv = 1 / 2 := by
  rw [qinv, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem hBar_mulVec_apply (v : (Fin 1 → F2) → ℂ) (s : Fin 1 → F2) :
    (hBar *ᵥ v) s = qinv * (v (fun _ => 0) + sgn (s 0) * v (fun _ => 1)) := by
  rw [Matrix.mulVec, dotProduct, sum_fin1]
  simp only [hBar, hadamard_one_apply, mul_zero, mul_one, sgn_zero]
  ring

theorem phL_mulVec_apply (c : ℂ) (v : (Fin 1 → F2) → ℂ) (s : Fin 1 → F2) :
    (phL c *ᵥ v) s = (if s 0 = 0 then 1 else c) * v s := by
  rw [phL, Matrix.mulVec_diagonal]

theorem magicH_apply (s : Fin 1 → F2) :
    magicH s = (if s 0 = 0 then 1 else 0) / 2 + qinv / 2 := by
  rw [magicH, Matrix.mulVec, dotProduct, Finset.sum_eq_single 0 (fun b _ hb => by simp [hb])
    (by simp)]
  simp only [logProj, sgn_zero, one_smul, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    hBar, hadamard_one_apply, Pi.zero_apply, mul_zero, smul_eq_mul, Pi.single_eq_same, mul_one]
  by_cases h : s 0 = 0
  · have hs : s = 0 := fin1_ext.2 h
    simp [hs, qinv]
    ring
  · have hs : s ≠ 0 := fun hs => h (by rw [hs]; rfl)
    simp [hs, h, qinv]
    ring

/-- **The `T`-type magic state from the `H`-type one**: `m = H̄ S̄† H̄ magicH`, a multiple of
`T|+⟩`. -/
noncomputable def magicT : (Fin 1 → F2) → ℂ :=
  (hBar * phL (-Complex.I) * hBar) *ᵥ magicH

theorem magicT_zero : magicT (fun _ => 0) = (1 + 2 * qinv - Complex.I) / 4 := by
  rw [magicT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [hBar_mulVec_apply, phL_mulVec_apply, magicH_apply, sgn_zero, sgn_one]
  simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte]
  linear_combination (1 / 2 + qinv - Complex.I / 2) * qinv_mul_self

/-- `e^{iπ/4} = (1 + i)/√2`. -/
theorem omega8_eq : omega8 = qinv * (1 + Complex.I) := by
  rw [omega8, show (Real.pi : ℂ) / 4 * Complex.I = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [qinv]
  field_simp
  push_cast
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  linear_combination (1 + Complex.I) * hs / 2

theorem magicT_one : magicT (fun _ => 1) = omega8 * magicT (fun _ => 0) := by
  have h1 : magicT (fun _ => 1) = (1 + 2 * qinv + Complex.I) / 4 := by
    rw [magicT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [hBar_mulVec_apply, phL_mulVec_apply, magicH_apply, sgn_zero, sgn_one]
    simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte]
    linear_combination (1 / 2 + qinv + Complex.I / 2) * qinv_mul_self
  rw [h1, magicT_zero, omega8_eq]
  linear_combination (-(1 + Complex.I) / 2) * qinv_mul_self + (qinv / 4) * Complex.I_mul_I

theorem omega8_sq : omega8 * omega8 = Complex.I := by
  rw [omega8_eq]
  linear_combination (2 * Complex.I) * qinv_mul_self + (qinv * qinv) * Complex.I_mul_I

theorem tau_zero_ne : tau 0 ≠ 0 := by
  rw [PauliFrame.TInjection.tau_zero]
  exact Complex.exp_ne_zero _

/-- The logical `T` of one encoded qubit is diagonal. -/
theorem tGate_fin1 : Clifford.tGate (0 : Fin 1) = Matrix.diagonal fun x => tau (x 0) := by
  ext x y
  simp only [Clifford.tGate, Clifford.rot, Qubit.onSite_eq_piKronecker, Matrix.piKronecker_apply,
      Fin.prod_univ_one,
    Function.update_self, Qubit.rot, Matrix.diagonal_apply, tau]
  by_cases h : x = y
  · subst h
    simp
  · have h0 : ¬ x 0 = y 0 := fun h0 => h (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h0)
    simp [h, h0]

/-! ### The logical one-bit teleportation -/

/-- **The logical one-bit teleportation circuit**: inserting `m` on block `1`, the `CNOT` from
block `0` to block `1` and reading block `1` with `⟨l|` is the diagonal operator `m(l + x)`. -/
theorem contractTwo_blkCX_injectTwo {A : Type} [AddCommGroup A] [Module F2 A] [Fintype A]
    [DecidableEq A] (l : A) (m : A → ℂ) :
    contractTwo (Pi.single l 1) * HilbertMB.Stab.blkCX (0 : Fin 2) 1 A * injectTwo m =
      Matrix.diagonal fun x => m (l + x) := by
  ext x y
  rw [Matrix.mul_apply, sum_fin_two_fun]
  simp only [HilbertMB.Stab.mul_blkCX_apply, contractTwo, injectTwo, Matrix.of_apply,
    HilbertMB.Stab.blkCXBits, Function.update_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single (l + x)]
  · have hl : l + x + x = l := by rw [add_assoc, f2_add_self, add_zero]
    by_cases hxy : x = y
    · subst hxy
      simp [hl]
    · simp [hxy]
  · intro b _ hb
    have : ¬ b + x = l := fun h => hb (by rw [← h, add_assoc, f2_add_self, add_zero])
    simp [this]
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · simp

/-- The phase of the transversal correction: `S†` on every qubit (the logical `S`) after the
outcome `1`, nothing after the outcome `0`. -/
noncomputable def corrPhase (o : F2) : ℂ := if o = 0 then 1 else -Complex.I

theorem corrPhase_pow_four (o : F2) : corrPhase o ^ 4 = 1 := by
  unfold corrPhase
  split_ifs
  · simp
  · rw [neg_pow, Complex.I_pow_four]
    norm_num

theorem star_corrPhase_mul (o : F2) : star (corrPhase o) * corrPhase o = 1 := by
  unfold corrPhase
  split_ifs
  · simp
  · simp

/-- **The one-bit teleportation of `T` with the corrected outcome**: for both outcomes `o`, the
logical correction `diag(1, c_o³)` after the logical circuit with the ancilla `magicT` is a
multiple of the logical `T`. -/
theorem corr_teleport_eq (o : F2) :
    ∃ c : ℂ, phL (corrPhase o ^ 3) * contractTwo (Pi.single (fun _ : Fin 1 => o) (1 : ℂ)) *
      HilbertMB.Stab.blkCX (0 : Fin 2) 1 (Fin 1 → F2) * injectTwo magicT =
        c • Clifford.tGate (0 : Fin 1) := by
  have hm := magicT_one
  have hτ := tau_one_eq
  have hτ0 := tau_zero_ne
  have h01 : (fun _ : Fin 1 => (0 : F2)) + (fun _ => 1) = fun _ => 1 := by
    funext i
    simp
  have h11 : (fun _ : Fin 1 => (1 : F2)) + (fun _ => 1) = fun _ => 0 := by
    funext i
    exact f2_add_self (1 : F2)
  have h00 : (fun _ : Fin 1 => (0 : F2)) + (fun _ => 0) = fun _ => 0 := by
    funext i
    simp
  have h10 : (fun _ : Fin 1 => (1 : F2)) + (fun _ => 0) = fun _ => 1 := by
    funext i
    simp
  have hx : ∀ x : Fin 1 → F2, x = (fun _ => 0) ∨ x = fun _ => 1 := fun x =>
    (F2.eq_zero_or_eq_one (x 0)).imp fin1_ext.2 fin1_ext.2
  rcases F2.eq_zero_or_eq_one o with rfl | rfl
  · refine ⟨magicT (fun _ => 0) / tau 0, ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (contractTwo _),
      contractTwo_blkCX_injectTwo, corrPhase, ite_eq_left rfl, one_pow, phL_one, Matrix.one_mul,
      tGate_fin1]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      rcases hx x with rfl | rfl
      · rw [h00]
        simp only [↓reduceIte]
        field_simp
      · rw [h01, hm]
        simp only [↓reduceIte]
        rw [show tau 1 = omega8 * tau 0 from hτ]
        field_simp
    · simp [hxy]
  · refine ⟨omega8 * magicT (fun _ => 0) / tau 0, ?_⟩
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (contractTwo _),
      contractTwo_blkCX_injectTwo, tGate_fin1, phL, Matrix.diagonal_mul_diagonal]
    ext x y
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hxy : x = y
    · subst hxy
      rcases hx x with rfl | rfl
      · rw [h10, hm]
        simp only [↓reduceIte]
        field_simp
      · rw [h11, show tau 1 = omega8 * tau 0 from hτ]
        simp only [↓reduceIte, show (1 : F2) ≠ 0 by decide, corrPhase]
        have hI3 : (-Complex.I) ^ 3 = Complex.I := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, neg_sq, Complex.I_sq]
          ring
        rw [hI3]
        field_simp
        linear_combination (-(magicT fun _ => 0)) * omega8_sq
    · simp [hxy]

/-! ### The gadget -/

/-- The one-qubit Clifford `H S H`; transversally it is the logical `H̄ S̄† H̄`, which maps the
`H`-type magic state to the `T`-type one. -/
noncomputable def convOne : Matrix F2 F2 ℂ := hadOne * phOne Complex.I * hadOne

theorem convOne_unitary : convOne ∈ Matrix.unitaryGroup F2 ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ hadOne_unitary
    (phOne_unitary (by rw [Complex.star_def, Complex.conj_I]; ring_nf; rw [Complex.I_sq]; ring)))
    hadOne_unitary

/-- The Kraus operator of the cat-state measurement of `Z̄` (Lemma 13.5 with `Z^⊗7`): the rounds
and EC branches of a `MeasBranch`, with controlled `Z` gates in place of controlled Hadamards. -/
noncomputable def zMeasOp (b : MeasBranch) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  repProd (fun i => round (fun _ => zOne) (b.rounds i).γ (b.rounds i).G (b.rounds i).M
    (b.rounds i).m) (fun j => (b.ecs j).op) (2 * 1)

/-- **A Kraus branch of the `T` gadget with a fault-tolerantly prepared magic state.** -/
structure TMagicBranch where
  /-- The preparation of `magicH` by Lemma 13.5. -/
  prep : PrepBranch
  /-- The error after the transversal conversion `(H S H)^⊗7`. -/
  conv : ErrBranch
  /-- The transversal `CNOT` from the data block to the ancilla block. -/
  cx : CXBranch
  /-- The cat-state measurement of `Z̄` on the ancilla block. -/
  meas : MeasBranch
  /-- The Kraus label of the discarded ancilla block. -/
  ρ : Fin 7 → F2
  /-- The error after the transversal correction. -/
  corr : ErrBranch

/-- The noisy ancilla of a `T` branch: the Lemma 13.5 preparation followed by the conversion. -/
noncomputable def TMagicBranch.ancilla (b : TMagicBranch) : (Fin 7 → F2) → ℂ :=
  (b.conv.E * FT.transversal1 (fun _ => convOne)) *ᵥ
    (b.prep.meas.op *ᵥ (b.prep.ec₀.op *ᵥ b.prep.ψ))

/-- The Kraus operator of a `T` branch: inject the ancilla as block `1`, the noisy transversal
`CNOT`, the noisy measurement of `Z̄` on block `1` (discarding its residual state with the label
`ρ`), and the noisy transversal correction `(S†)^⊗7` or `1` on block `0`. -/
noncomputable def TMagicBranch.op (b : TMagicBranch) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  b.corr.E * FT.transversal1 (fun _ => phOne (corrPhase b.meas.outcome)) *
    contractTwo (zMeasOp b.meas b.ρ) * b.cx.op * injectTwo b.ancilla

/-- The number of faults of a `T` branch. -/
def TMagicBranch.faults (b : TMagicBranch) : ℕ :=
  b.prep.ec₀.Φ.card + b.prep.meas.faults + b.conv.s + b.cx.s + b.meas.faults + b.corr.s

variable (hZ : F.zbar 0 = Steane713.logicalZ) (hX : F.xbar 0 = Steane713.logicalX)

omit [Fintype κ] [DecidableEq κ] in
include hZ hX in
theorem hU_zOne : Matrix.piKronecker (fun _ : Fin 7 => zOne) * F.encoderMatrix z =
    F.encoderMatrix z * zL := by
  have h := transversal1_phOne_mul_encoderMatrix (z := z) hZ hX (c := -1) (by norm_num)
  rwa [FT.transversal1, show ((-1 : ℂ)) ^ 3 = -1 by norm_num] at h

omit [Fintype κ] [DecidableEq κ] in
include hZ hX in
theorem hU_convOne : FT.transversal1 (fun _ : Fin 7 => convOne) * F.encoderMatrix z =
    F.encoderMatrix z * (hBar * phL (-Complex.I) * hBar) := by
  have hp := transversal1_phOne_mul_encoderMatrix (z := z) hZ hX (c := Complex.I)
    (by rw [Complex.I_pow_four])
  have hh := hU_hadOne (z := z) hZ hX
  rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring] at hp
  have hsplit : FT.transversal1 (fun _ : Fin 7 => convOne) =
      FT.transversal1 (fun _ : Fin 7 => hadOne) * FT.transversal1 (fun _ => phOne Complex.I) *
        FT.transversal1 (fun _ : Fin 7 => hadOne) := by
    simp only [FT.transversal1, Matrix.piKronecker_mul, convOne]
  rw [hsplit, Matrix.mul_assoc, hh, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (F.encoderMatrix z),
    hp, ← Matrix.mul_assoc, hh]
  simp only [Matrix.mul_assoc]

include hZ hX in
/-- **Lemma 13.5 for the logical `Z̄`**: the cat-state measurement of `Z^⊗7` with Knill EC
satisfies the MCP for the measurement of `Z̄` in the computational basis. -/
theorem isFTMeas_zMeasOp (b : MeasBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTMeas
      (Matrix.single (fun _ => b.outcome) (fun _ => b.outcome) 1) (zMeasOp b) b.faults := by
  rw [← logProj_zL]
  unfold MeasBranch.outcome zMeasOp MeasBranch.faults CatRound.faults CatRound.bit
  exact F.catRounds_isFTMeas z hMin steane_distGE (fun _ => zOne_mul_self) (hU_zOne hZ hX)
    (fun i => (b.rounds i).hγ) (fun i => (b.rounds i).hG) (fun i => (b.rounds i).hM)
    (fun i => (b.rounds i).m) (fun j _ => (b.ecs j).isFTEC)

include hZ hX in
/-- The noisy ancilla is a fault-tolerant preparation of the `T`-type magic state. -/
theorem TMagicBranch.isFTPrep_ancilla (b : TMagicBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTPrep magicT b.ancilla
      (b.prep.ec₀.Φ.card + b.prep.meas.faults + b.conv.s) :=
  ((F.transversal1_isFTGate z hMin steane_distGE (fun _ => convOne_unitary)
    (hU_convOne hZ hX) b.conv.hE).isFTPrep_mulVec _ (b.prep.isFTPrep hZ hX))

include hZ hX in
/-- **The `T` gadget with a fault-tolerantly prepared magic state satisfies GPP and GCP**
(Theorem 13.3, step 1 of its proof, with Lemma 13.5 and Figure 13.6): every Kraus operator, with
arbitrary faults in the Lemma 13.5 preparation, the conversion, the transversal `CNOT`, the
measurement of `Z̄` and the correction, is a fault-tolerant gadget for the logical `T`. -/
theorem TMagicBranch.isFTGate (b : TMagicBranch) :
    (F.toIdealDecoder z hMin steane_distGE).IsFTGate (Clifford.tGate (0 : Fin 1)) b.op
      b.faults := by
  obtain ⟨c, hc⟩ := corr_teleport_eq b.meas.outcome
  have hG := (F.toIdealDecoder z hMin steane_distGE).transversal_isFTBlockGate
    (fun _ => HilbertMB.Stab.blkCX_unitary PauliFrame.f2_add_self
      (by decide : (0 : Fin 2) ≠ 1))
    (HilbertMB.Stab.blkCX_mul_encoder F hZ hX z (by decide : (0 : Fin 2) ≠ 1)) b.cx.hΦ b.cx.hF
  have hC := F.transversal1_isFTGate z hMin steane_distGE
    (fun _ => phOne_unitary (star_corrPhase_mul b.meas.outcome))
    (transversal1_phOne_mul_encoderMatrix hZ hX (corrPhase_pow_four b.meas.outcome)) b.corr.hE
  exact (F.toIdealDecoder z hMin steane_distGE).oneBitTeleport_isFTGate
    (b.isFTPrep_ancilla hZ hX) hG (isFTMeas_zMeasOp hZ hX b.meas) b.ρ hC hc

/-! ### The protocol -/

variable (F z hMin)

/-- **Theorem 13.3 for the Steane code with a fault-tolerantly prepared magic state**: the
protocol `SteaneFTProtocol.protocol` with the `T` gadget `TMagicBranch`, whose magic state is
prepared by Lemma 13.5 from noisy components (Definition 10.5, `t = 1`). -/
noncomputable def protocolMagic : FTProtocol Steane713.code.codeSpace 1 (Fin 1 → F2) :=
  { protocol F z hMin hZ hX with
    gate₁ := fun g => match g with
      | false => ⟨ErrBranch, fun b => b.E * FT.transversal1 (fun _ => hadOne), ErrBranch.s⟩
      | true => ⟨TMagicBranch, TMagicBranch.op, TMagicBranch.faults⟩
    gate₁_ft := fun g b => match g, b with
      | false, b => ErrBranch.isFTGate_hadamard (hMin := hMin) hZ hX b
      | true, b => TMagicBranch.isFTGate (hMin := hMin) hZ hX b }

/-- **The `T` gadget has branches**, e.g. the fault-free one (ideal cat states, empty fault paths,
all records `0`), so `TMagicBranch.isFTGate` does not hold vacuously. -/
theorem nonempty_tMagicBranch : Nonempty TMagicBranch := by
  obtain ⟨F, -, -, -⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨⟨pb⟩, ⟨mb⟩, -, -, ⟨cb⟩, ⟨eb⟩⟩ := nonempty_branches F z
  exact ⟨⟨pb, eb, cb, mb, 0, eb⟩⟩

/-- **Theorem 13.3 for the Steane code, with the magic state of the `T` gadget prepared
fault-tolerantly by Lemma 13.5**: a universal fault-tolerant protocol (Definition 10.5, `t = 1`)
in which every gadget is a noisy Hilbert-space circuit with arbitrary faults. -/
theorem nonempty_ftProtocol_magic :
    ∃ P : FTProtocol Steane713.code.codeSpace 1 (Fin 1 → F2), ∃ g : P.Gate₁,
      P.gate₁Logical g = Clifford.tGate (0 : Fin 1) ∧
        P.gate₁ g = ⟨TMagicBranch, TMagicBranch.op, TMagicBranch.faults⟩ := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  exact ⟨protocolMagic F z hMin hZ hX, true, rfl, rfl⟩

end SteaneMagicT
