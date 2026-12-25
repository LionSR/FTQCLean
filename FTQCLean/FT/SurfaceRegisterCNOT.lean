/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversalLogic

/-!
# The three-patch lattice-surgery `CNOT` on the surface-code register

`LatticeSurgery.surfaceCode_latticeSurgeryCNOT` computes the lattice-surgery `CNOT` on three
`LogicalBlock`s, and `FTQCLean.FT.SurfaceRegister` composes two-patch gadgets on a register of
many `surfaceCode m` patches, but the `CNOT` had not been composed from register operations.
This file composes it from four witnessed register gadgets acting on pairs of patches of an
`n`-patch register, with any other patches as spectators: a destructive readout of the
ancilla patch `a` delivering `|+̄⟩`, a smooth merge-and-split of the control `c` with `a`
(`Z̄_c Z̄_a`), a rough merge-and-split of `a` with the target `t` (`X̄_a X̄_t`), and a destructive
`Z̄` readout of `a` (§17.3.4, "Hadamard and Lattice Surgery").

## Main results

* `PatchRegister.onPatch_mulVec_mulVec`, `onPatch_mul`, `onPatch_comm`: single-patch operators on
  the same patch multiply, on different patches commute.
* `SurfaceCNOT.ZL`, `SurfaceCNOT.XL`: the logical `Z̄_k`, `X̄_k` of patch `k` on the register;
  `XL_mul_self`, `ZL_mul_self`, `ZL_mul_XL`, and commutation on different patches.
* `SurfaceCNOT.cnotL`: the logical `CNOT_{c → t} = ½ (1 + Z̄_c + X̄_t − Z̄_c X̄_t)`;
  `cnotL_mul_self`, `cnotL_conj_XL_c` (`CNOT X̄_c CNOT = X̄_c X̄_t`), `cnotL_conj_ZL_t`
  (`CNOT Z̄_t CNOT = Z̄_c Z̄_t`), `cnotL_comm_ZL_c`, `cnotL_comm_XL_t`: its Heisenberg action is
  that of `CNOT`.
* `SurfaceCNOT.lift_parityProj_mulVec`, `lift_roughProj_mulVec`: on register code states the
  lifted ideal operations of the smooth and rough merges are the parity projectors
  `½ (1 ± Z̄_i Z̄_j)`, `½ (1 ± X̄_i X̄_j)`.
* `SurfaceCNOT.surgery_identity`: the Pauli-algebra identity behind lattice-surgery `CNOT`.
* **`SurfaceCNOT.cnot_composite`**: the composite of the four ideal operations, on every
  register code state and for all outcomes `s₁, s₂, s₃` and readout word `y₁`, is
  `κ · Z̄_c^{s₂} X̄_t^{s₁ + s₃} · CNOT_{c → t}` applied after the ancilla readout and
  preparation `|φ'⟩⟨y₁|` on `a`, with `κ ≠ 0` (`cnot_scalar_ne_zero`).
* **`SurfaceCNOT.cnot_run`**: hence any four register gadgets (`PairStep`s) on `(a, ·)`,
  `(c, a)`, `(a, t)`, `(a, ·)` with these ideal operations, none of which fails, act on the
  register code as a scalar multiple of the logical `CNOT` with a known Pauli frame.
  `SurfaceCNOT.cnot_run_ops`: the gadgets can be the register operations of
  `universal_surgery_threshold` (`ReadOp`, `MergeOp`, the rough `MergeOp`), so the `CNOT` is
  four operations of that theorem.

## Restrictions

The Pauli frame is tracked classically (not applied). The ancilla is prepared by the readout
gadget's delivery of `|+̄⟩` (`ReadOp.deliver` for that state, as for any delivered state of
`universal_surgery_threshold`; its fault-tolerant preparation is not modelled).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging"), §17.3.4 ("Hadamard and Lattice Surgery").
-/

open Finset Matrix

namespace PatchRegister

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem setP_setP (k : Fin n) (x : Reg n α) (w v : α → F2) :
    setP k (setP k x w) v = setP k x v := by
  funext l
  by_cases h : l.1 = k <;> simp [setP, h]

omit [Fintype α] [DecidableEq α] in
theorem setP_comm {k l : Fin n} (hkl : k ≠ l) (x : Reg n α) (w v : α → F2) :
    setP l (setP k x w) v = setP k (setP l x v) w := by
  funext q
  simp only [setP]
  by_cases h1 : q.1 = l
  · simp only [h1, ↓reduceIte, Ne.symm hkl]
  · by_cases h2 : q.1 = k
    · simp only [h2, ↓reduceIte, hkl]
    · simp only [h1, h2, ↓reduceIte]

omit [Fintype α] [DecidableEq α] in
theorem setP_getP (k : Fin n) (x : Reg n α) : setP k x (getP k x) = x := by
  funext q
  by_cases h : q.1 = k
  · simp only [setP, h, ↓reduceIte, getP]
    rw [← h]
  · simp [setP, h]

/-- **Single-patch operators on the same patch multiply.** -/
theorem onPatch_mulVec_mulVec (k : Fin n) (A B : Matrix (α → F2) (α → F2) ℂ)
    (Ψ : Reg n α → ℂ) : onPatch k A *ᵥ (onPatch k B *ᵥ Ψ) = onPatch k (A * B) *ᵥ Ψ := by
  funext x
  simp only [onPatch_mulVec, getP_setP, setP_setP, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  ring

theorem onPatch_mul (k : Fin n) (A B : Matrix (α → F2) (α → F2) ℂ) :
    onPatch k A * onPatch k B = onPatch k (A * B) := by
  rw [Matrix.ext_iff_mulVec]
  intro Ψ
  rw [← Matrix.mulVec_mulVec, onPatch_mulVec_mulVec]

omit [DecidableEq α] in
theorem onPatch_one (k : Fin n) : onPatch (n := n) (α := α) k 1 = 1 := by
  classical
  rw [Matrix.ext_iff_mulVec]
  intro Ψ
  funext x
  rw [onPatch_mulVec, Matrix.one_mulVec]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, setP_getP]

/-- **Single-patch operators on different patches commute.** -/
theorem onPatch_comm {k l : Fin n} (hkl : k ≠ l) (A B : Matrix (α → F2) (α → F2) ℂ) :
    onPatch k A * onPatch l B = onPatch l B * onPatch k A := by
  rw [Matrix.ext_iff_mulVec]
  intro Ψ
  funext x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [onPatch_mulVec, getP_setP_ne (Ne.symm hkl), getP_setP_ne hkl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [setP_comm hkl]
  ring

omit [Fintype α] [DecidableEq α] in
theorem onPatch_smul (k : Fin n) (c : ℂ) (A : Matrix (α → F2) (α → F2) ℂ) :
    onPatch k (c • A) = c • onPatch k A := by
  ext x y
  simp only [onPatch, Matrix.smul_apply, smul_eq_mul, mul_assoc]

omit [Fintype α] [DecidableEq α] in
theorem onPatch_neg (k : Fin n) (A : Matrix (α → F2) (α → F2) ℂ) :
    onPatch k (-A) = -onPatch k A := by
  ext x y
  simp only [onPatch, Matrix.neg_apply, neg_mul]

/-- The slice of a lifted operator's image and of a single-patch operator's image. -/
theorem slice_onPatch_left {i j : Fin n} (hij : i ≠ j) (B : Matrix (α → F2) (α → F2) ℂ)
    (Ψ : Reg n α → ℂ) (x : Reg n α) : slice i j x (onPatch i B *ᵥ Ψ) = onL B *ᵥ slice i j x Ψ := by
  rw [onPatch_left hij, slice_lift hij]

theorem slice_onPatch_right {i j : Fin n} (hij : i ≠ j) (B : Matrix (α → F2) (α → F2) ℂ)
    (Ψ : Reg n α → ℂ) (x : Reg n α) : slice i j x (onPatch j B *ᵥ Ψ) = onR B *ᵥ slice i j x Ψ := by
  rw [onPatch_right hij, slice_lift hij]

omit [Fintype α] [DecidableEq α] in
theorem slice_add {i j : Fin n} (x : Reg n α) (Ψ Φ : Reg n α → ℂ) :
    slice i j x (Ψ + Φ) = slice i j x Ψ + slice i j x Φ := rfl

omit [Fintype α] [DecidableEq α] in
theorem slice_smul {i j : Fin n} (x : Reg n α) (c : ℂ) (Ψ : Reg n α → ℂ) :
    slice i j x (c • Ψ) = c • slice i j x Ψ := rfl

/-- **A lifted Pauli parity projector**: `lift i j (½ (1 + s P ⊗ Q)) = ½ (1 + s P_i Q_j)`. -/
theorem lift_measProj_tensor_mulVec {i j : Fin n} (hij : i ≠ j) (P Q : Pauli α) (b : F2)
    (Ψ : Reg n α → ℂ) :
    lift i j (Pauli.measProj (GenPauli.tensor (P, Q)) b) *ᵥ Ψ =
      (1 / 2 : ℂ) • (Ψ + CodeDeformation.sgn b •
        (onPatch i (Pauli.toMatrix P) *ᵥ (onPatch j (Pauli.toMatrix Q) *ᵥ Ψ))) := by
  refine ext_slice (i := i) (j := j) fun x => ?_
  rw [slice_lift hij, slice_smul, slice_add, slice_smul, slice_onPatch_left hij,
    slice_onPatch_right hij, Pauli.measProj, LatticeSurgery.Seam.Time.toMatrix_signed,
    toMatrix_tensor]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]

end PatchRegister

namespace SurfaceCNOT

open PatchRegister SurfaceComputation SurfaceUniversal LatticeSurgery LatticeSurgery.Seam
  CodeDeformation

variable {n m : ℕ}

/-! ### Logical Paulis of the register -/

/-- The logical `Z̄` of patch `k` (the right column `surfaceZLogRight m`). -/
noncomputable def ZL (k : Fin n) : Matrix (SurfReg n m) (SurfReg n m) ℂ :=
  onPatch k (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)))

/-- The logical `X̄` of patch `k` (the top row `surfaceXLog m`). -/
noncomputable def XL (k : Fin n) : Matrix (SurfReg n m) (SurfReg n m) ℂ :=
  onPatch k (Pauli.toMatrix (Pauli.ofX (surfaceXLog m)))

section OnePatch

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ofX_mul_ofX (u v : ι → F2) :
    Pauli.toMatrix (Pauli.ofX u) * Pauli.toMatrix (Pauli.ofX v) =
      Pauli.toMatrix (Pauli.ofX (u + v)) := by
  rw [Matrix.ext_iff_mulVec]
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, CSSCode.toMatrix_ofX_mulVec_apply, CSSCode.toMatrix_ofX_mulVec_apply,
    CSSCode.toMatrix_ofX_mulVec_apply, add_assoc]

theorem ofZ_mul_ofZ (u v : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ u) * Pauli.toMatrix (Pauli.ofZ v) =
      Pauli.toMatrix (Pauli.ofZ (u + v)) := by
  rw [Matrix.ext_iff_mulVec]
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, toMatrix_ofZ_mulVec_apply, toMatrix_ofZ_mulVec_apply,
    toMatrix_ofZ_mulVec_apply, add_dotProduct, sgn_add, mul_assoc]

theorem ofZ_zero_toMatrix : Pauli.toMatrix (Pauli.ofZ (0 : ι → F2)) = 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro ψ
  funext x
  rw [toMatrix_ofZ_mulVec_apply, zero_dotProduct, sgn_zero, one_mul, Matrix.one_mulVec]

theorem ofX_zero_toMatrix : Pauli.toMatrix (Pauli.ofX (0 : ι → F2)) = 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro ψ
  funext x
  rw [CSSCode.toMatrix_ofX_mulVec_apply, add_zero, Matrix.one_mulVec]

theorem ofZ_mul_ofX (z v : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ z) * Pauli.toMatrix (Pauli.ofX v) =
      sgn (z ⬝ᵥ v) • (Pauli.toMatrix (Pauli.ofX v) * Pauli.toMatrix (Pauli.ofZ z)) := by
  rw [Matrix.ext_iff_mulVec]
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    toMatrix_ofZ_mulVec_apply, CSSCode.toMatrix_ofX_mulVec_apply, Pi.smul_apply,
    CSSCode.toMatrix_ofX_mulVec_apply, toMatrix_ofZ_mulVec_apply, smul_eq_mul, dotProduct_add,
    sgn_add]
  have hs := sgn_mul_self (z ⬝ᵥ v)
  linear_combination (-(sgn (z ⬝ᵥ x) * ψ (x + v))) * hs

end OnePatch

theorem XL_mul_self (k : Fin n) : XL (m := m) k * XL k = 1 := by
  rw [XL, onPatch_mul, ofX_mul_ofX, F2.vec_add_self, ofX_zero_toMatrix, onPatch_one]

theorem ZL_mul_self (k : Fin n) : ZL (m := m) k * ZL k = 1 := by
  rw [ZL, onPatch_mul, ofZ_mul_ofZ, F2.vec_add_self, ofZ_zero_toMatrix, onPatch_one]

/-- `Z̄` and `X̄` of the same patch anticommute. -/
theorem ZL_mul_XL (k : Fin n) : ZL (m := m) k * XL k = -(XL k * ZL k) := by
  rw [ZL, XL, onPatch_mul, onPatch_mul, ofZ_mul_ofX, dotProduct_comm,
    surfaceXLog_dotProduct_surfaceZLogRight, sgn_one, neg_one_smul, onPatch_neg]

theorem ZL_comm_ZL {k l : Fin n} (h : k ≠ l) : ZL (m := m) k * ZL l = ZL l * ZL k :=
  onPatch_comm h _ _

theorem XL_comm_XL {k l : Fin n} (h : k ≠ l) : XL (m := m) k * XL l = XL l * XL k :=
  onPatch_comm h _ _

theorem ZL_comm_XL {k l : Fin n} (h : k ≠ l) : ZL (m := m) k * XL l = XL l * ZL k :=
  onPatch_comm h _ _

/-! ### The Pauli algebra of lattice-surgery `CNOT` -/

section Alg

variable {R : Type*} [Ring R]

/-- The sign `(-1)^s` in a ring. -/
def sg (s : F2) : R := if s = 0 then 1 else -1

/-- The power `A^s` for `s ∈ F2`. -/
def pw (s : F2) (A : R) : R := if s = 0 then 1 else A

/-- The relations of `Z̄_c, Z̄_a, X̄_a, X̄_t` for three distinct patches `c, a, t`: involutions,
`Z̄_a`, `X̄_a` anticommute, every other pair commutes. -/
structure Rel4 (Zc Za Xa Xt : R) : Prop where
  zc : Zc * Zc = 1
  za : Za * Za = 1
  xa : Xa * Xa = 1
  xt : Xt * Xt = 1
  c1 : Za * Zc = Zc * Za
  c2 : Xa * Zc = Zc * Xa
  c3 : Xt * Zc = Zc * Xt
  ac : Xa * Za = -(Za * Xa)
  c5 : Xt * Za = Za * Xt
  c6 : Xt * Xa = Xa * Xt

theorem mul_mul_of_eq {a b c : R} (h : a * b = c) (w : R) : a * (b * w) = c * w := by
  rw [← mul_assoc, h]

/-- **The Pauli-algebra identity behind lattice-surgery `CNOT`**: on states with `X̄_a = +1`
(the right factor `1 + X̄_a`), measuring `Z̄_c Z̄_a` (`s₁`), `X̄_a X̄_t` (`s₂`) and `Z̄_a` (`s₃`)
is `(-1)^{s₂ (s₁ + s₃)} Z̄_c^{s₂} X̄_t^{s₁ + s₃}` times
`2 CNOT_{c → t} = 1 + Z̄_c + X̄_t − Z̄_c X̄_t`
followed by the `Z̄_a` measurement. -/
theorem surgery_identity {Zc Za Xa Xt : R} (H : Rel4 Zc Za Xa Xt) (s₁ s₂ s₃ : F2) :
    (1 + sg s₃ * Za) * (1 + sg s₂ * (Xa * Xt)) * (1 + sg s₁ * (Zc * Za)) * (1 + Xa) =
      sg (s₂ * (s₁ + s₃)) * ((1 + sg s₃ * Za) * (pw s₂ Zc * pw (s₁ + s₃) Xt) *
        (1 + Zc + Xt - Zc * Xt) * (1 + Xa)) := by
  have r1 := mul_mul_of_eq H.zc
  have r2 := mul_mul_of_eq H.za
  have r3 := mul_mul_of_eq H.xa
  have r5 := mul_mul_of_eq H.c1
  have r6 := mul_mul_of_eq H.c2
  have r7 := mul_mul_of_eq H.c3
  have r8 := mul_mul_of_eq H.ac
  rcases F2.eq_zero_or_eq_one s₁ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s₂ with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s₃ with rfl | rfl <;>
    simp only [sg, pw, show (1 : F2) + 1 = 0 from rfl, show (1 : F2) ≠ 0 by decide, ↓reduceIte,
      add_zero, zero_add, mul_zero, mul_one, one_mul, neg_mul, mul_neg, neg_neg, mul_add, add_mul,
      mul_sub, sub_mul, mul_assoc, H.zc, H.za, H.xt, H.c1, H.c3, H.c5, H.c6,
      r1, r2, r3, r5, r6, r7, r8] <;>
    abel

/-- The relations of `Z̄_c, X̄_c, Z̄_t, X̄_t` for two distinct patches. -/
structure Rel2 (Zc Xc Zt Xt : R) : Prop where
  zc : Zc * Zc = 1
  xc : Xc * Xc = 1
  zt : Zt * Zt = 1
  xt : Xt * Xt = 1
  ac : Xc * Zc = -(Zc * Xc)
  azt : Xt * Zt = -(Zt * Xt)
  c1 : Zt * Zc = Zc * Zt
  c2 : Xt * Zc = Zc * Xt
  c3 : Zt * Xc = Xc * Zt
  c4 : Xt * Xc = Xc * Xt

/-- **The Heisenberg action of `2 CNOT = 1 + Z̄_c + X̄_t − Z̄_c X̄_t`**: it squares to `4`, commutes
with `Z̄_c` and `X̄_t`, and maps `X̄_c ↦ X̄_c X̄_t`, `Z̄_t ↦ Z̄_c Z̄_t`. -/
theorem cnot_relations {Zc Xc Zt Xt : R} (H : Rel2 Zc Xc Zt Xt) :
    (1 + Zc + Xt - Zc * Xt) * (1 + Zc + Xt - Zc * Xt) = 1 + 1 + 1 + 1 ∧
      (1 + Zc + Xt - Zc * Xt) * Zc = Zc * (1 + Zc + Xt - Zc * Xt) ∧
      (1 + Zc + Xt - Zc * Xt) * Xt = Xt * (1 + Zc + Xt - Zc * Xt) ∧
      (1 + Zc + Xt - Zc * Xt) * Xc = Xc * Xt * (1 + Zc + Xt - Zc * Xt) ∧
      (1 + Zc + Xt - Zc * Xt) * Zt = Zc * Zt * (1 + Zc + Xt - Zc * Xt) := by
  have r1 := mul_mul_of_eq H.zc
  have r5 := mul_mul_of_eq H.ac
  have r7 := mul_mul_of_eq H.c1
  have r8 := mul_mul_of_eq H.c2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [one_mul, mul_one, neg_mul, mul_neg, mul_add, add_mul, mul_sub, sub_mul,
      mul_assoc, H.zc, H.xt, H.ac, H.azt, H.c1, H.c2, H.c4, r1, r5, r7, r8] <;>
    abel

end Alg

/-! ### Register code states, and the gadget ideals on them -/

section Code

variable {n m : ℕ}

theorem mem_surfRegCode {Ψ : SurfReg n m → ℂ} :
    Ψ ∈ surfRegCode n m ↔ ∀ k, ∀ g ∈ (surfaceCode m).toStabCode,
      onPatch k (Pauli.toMatrix g) *ᵥ Ψ = Ψ := Iff.rfl

/-- A single-patch operator that commutes with every stabilizer up to another stabilizer maps
the register code into itself. -/
theorem onPatch_mem {k : Fin n} {B : Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ}
    (hB : ∀ g ∈ (surfaceCode m).toStabCode, ∃ g' ∈ (surfaceCode m).toStabCode,
      Pauli.toMatrix g * B = B * Pauli.toMatrix g')
    {Ψ : SurfReg n m → ℂ} (hΨ : Ψ ∈ surfRegCode n m) : onPatch k B *ᵥ Ψ ∈ surfRegCode n m := by
  rw [mem_surfRegCode] at hΨ ⊢
  intro l g hg
  by_cases hl : l = k
  · subst hl
    obtain ⟨g', hg', e⟩ := hB g hg
    rw [onPatch_mulVec_mulVec, e, ← onPatch_mulVec_mulVec, hΨ l g' hg']
  · rw [Matrix.mulVec_mulVec, onPatch_comm hl, ← Matrix.mulVec_mulVec, hΨ l g hg]

theorem stab_comm_ofZ {g : Pauli (SurfaceQubit m)} (hg : g ∈ (surfaceCode m).toStabCode)
    {z : SurfaceQubit m → F2} (hz : z ∈ (surfaceCode m).C_X.dual) :
    Pauli.toMatrix g * Pauli.toMatrix (Pauli.ofZ z) =
      Pauli.toMatrix (Pauli.ofZ z) * Pauli.toMatrix g := by
  obtain ⟨hx, -, hph⟩ := CSSCode.mem_toStabCode.1 hg
  have h0 : z ⬝ᵥ g.x = 0 := by
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 hz _ hx
  rw [SurfaceDual.toMatrix_eq_ofX_mul_ofZ g hph, Matrix.mul_assoc, ofZ_mul_ofZ,
    ← Matrix.mul_assoc, ofZ_mul_ofX, h0, sgn_zero, one_smul, Matrix.mul_assoc, ofZ_mul_ofZ,
    add_comm g.z z]

theorem stab_comm_ofX {g : Pauli (SurfaceQubit m)} (hg : g ∈ (surfaceCode m).toStabCode)
    {x : SurfaceQubit m → F2} (hx : x ∈ (surfaceCode m).C_Z.dual) :
    Pauli.toMatrix g * Pauli.toMatrix (Pauli.ofX x) =
      Pauli.toMatrix (Pauli.ofX x) * Pauli.toMatrix g := by
  obtain ⟨-, hz, hph⟩ := CSSCode.mem_toStabCode.1 hg
  have h0 : g.z ⬝ᵥ x = 0 := LinearCode.mem_dual.1 hx _ hz
  rw [SurfaceDual.toMatrix_eq_ofX_mul_ofZ g hph, Matrix.mul_assoc, ofZ_mul_ofX, h0, sgn_zero,
    one_smul, ← Matrix.mul_assoc, ofX_mul_ofX, ← Matrix.mul_assoc, ofX_mul_ofX, add_comm g.x x]

theorem ZL_mem (k : Fin n) {Ψ : SurfReg n m → ℂ} (hΨ : Ψ ∈ surfRegCode n m) :
    ZL k *ᵥ Ψ ∈ surfRegCode n m :=
  onPatch_mem (fun g hg => ⟨g, hg, stab_comm_ofZ hg (surfaceZLogRight_mem_dual_C_X m)⟩) hΨ

theorem XL_mem (k : Fin n) {Ψ : SurfReg n m → ℂ} (hΨ : Ψ ∈ surfRegCode n m) :
    XL k *ᵥ Ψ ∈ surfRegCode n m :=
  onPatch_mem (fun g hg => ⟨g, hg, stab_comm_ofX hg (surfaceXLog_mem_dual_C_Z m)⟩) hΨ

theorem mul_vecMulVec {κ : Type*} [Fintype κ] (A : Matrix κ κ ℂ) (u v : κ → ℂ) :
    A * vecMulVec u v = vecMulVec (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

theorem vecMulVec_mul {κ : Type*} [Fintype κ] (u v w x : κ → ℂ) :
    vecMulVec u v * vecMulVec w x = (v ⬝ᵥ w) • vecMulVec u x := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- A preparation `|φ⟩⟨y|` of a code state maps the register code into itself. -/
theorem prep_mem (k : Fin n) {φ : (SurfaceQubit m → F2) → ℂ}
    (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace) (v : (SurfaceQubit m → F2) → ℂ)
    {Ψ : SurfReg n m → ℂ} (hΨ : Ψ ∈ surfRegCode n m) :
    onPatch k (vecMulVec φ v) *ᵥ Ψ ∈ surfRegCode n m := by
  refine onPatch_mem (fun g hg => ⟨1, one_mem _, ?_⟩) hΨ
  rw [mul_vecMulVec, StabCode.mem_codeSpace.mp hφ g hg, map_one, Matrix.mul_one]

/-- On register code states, `Z̄` of the left column equals `Z̄` of the right column. -/
theorem zLeft_eq (k : Fin n) {Ψ : SurfReg n m → ℂ} (hΨ : Ψ ∈ surfRegCode n m) :
    onPatch k (Pauli.toMatrix (Pauli.ofZ (surfaceZLogLeft m))) *ᵥ Ψ = ZL k *ᵥ Ψ := by
  have hst : surfaceZLogRight m + surfaceZLogLeft m ∈ (surfaceCode m).C_Z := by
    rw [add_comm (surfaceZLogRight m)]
    exact zLeft_add_zRight_mem m
  have e : Pauli.toMatrix (Pauli.ofZ (surfaceZLogLeft m)) =
      Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *
        Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m + surfaceZLogLeft m)) := by
    rw [ofZ_mul_ofZ, ← add_assoc, F2.vec_add_self, zero_add]
  rw [e, ← onPatch_mulVec_mulVec, hΨ k _ (CSSCode.ofZ_mem_toStabCode hst), ZL]

/-- **The smooth merge's ideal on register code states**: `½ (1 + (-1)^s Z̄_i Z̄_j)`. -/
theorem lift_parityProj_mulVec {i j : Fin n} (hij : i ≠ j) (s : F2) {Ψ : SurfReg n m → ℂ}
    (hΨ : Ψ ∈ surfRegCode n m) :
    lift i j (Split.parityProj m s) *ᵥ Ψ =
      ((1 / 2 : ℂ) • (1 + sgn s • (ZL i * ZL j))) *ᵥ Ψ := by
  change lift i j (Pauli.measProj (GenPauli.tensor (Pauli.ofZ (surfaceZLogRight m),
    Pauli.ofZ (surfaceZLogLeft m))) s) *ᵥ Ψ = _
  rw [lift_measProj_tensor_mulVec hij, zLeft_eq j hΨ]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ZL]

/-- **The rough merge's ideal on register code states**: `½ (1 + (-1)^s X̄_i X̄_j)`. -/
theorem lift_roughProj_mulVec {i j : Fin n} (hij : i ≠ j) (s : F2) {Ψ : SurfReg n m → ℂ}
    (hΨ : Ψ ∈ surfRegCode n m) :
    lift i j (Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) s) *ᵥ Ψ =
      ((1 / 2 : ℂ) • (1 + sgn s • (XL i * XL j))) *ᵥ Ψ := by
  have h := lift_measProj_tensor_mulVec hij (Pauli.ofX (surfaceXLog m))
    (Pauli.ofX (surfaceXLog m)) s Ψ
  have e : lift i j (Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) s) *ᵥ Ψ =
      lift i j (Pauli.measProj (GenPauli.tensor (Pauli.ofX (surfaceXLog m),
        Pauli.ofX (surfaceXLog m))) s) *ᵥ Ψ := by
    refine ext_slice (i := i) (j := j) fun x => ?_
    rw [slice_lift hij, slice_lift hij]
    exact roughIdeal_eq_xx (slice_mem hij hΨ x) s
  rw [e, h]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    XL]

end Code


/-! ### The logical `CNOT` -/

/-- **The logical `CNOT_{c → t}` of the register**: `½ (1 + Z̄_c + X̄_t − Z̄_c X̄_t)`, i.e.
`|0̄⟩⟨0̄|_c ⊗ 1 + |1̄⟩⟨1̄|_c ⊗ X̄_t`. -/
noncomputable def cnotL (c t : Fin n) : Matrix (SurfReg n m) (SurfReg n m) ℂ :=
  (1 / 2 : ℂ) • (1 + ZL c + XL t - ZL c * XL t)

section Cnot

variable {c t : Fin n} (hct : c ≠ t)
include hct

theorem rel2 : Rel2 (ZL (m := m) c) (XL c) (ZL t) (XL t) :=
  ⟨ZL_mul_self c, XL_mul_self c, ZL_mul_self t, XL_mul_self t, by rw [ZL_mul_XL, neg_neg],
    by rw [ZL_mul_XL, neg_neg], ZL_comm_ZL hct.symm, (ZL_comm_XL hct).symm, ZL_comm_XL hct.symm,
    XL_comm_XL hct.symm⟩

/-- `CNOT` is an involution. -/
theorem cnotL_mul_self : cnotL (m := m) c t * cnotL c t = 1 := by
  simp only [cnotL, Matrix.smul_mul, Matrix.mul_smul, smul_smul, (cnot_relations (rel2 hct)).1]
  module

theorem cnotL_comm_ZL : cnotL (m := m) c t * ZL c = ZL c * cnotL c t := by
  simp only [cnotL, Matrix.smul_mul, Matrix.mul_smul, (cnot_relations (rel2 hct)).2.1]

theorem cnotL_comm_XL : cnotL (m := m) c t * XL t = XL t * cnotL c t := by
  simp only [cnotL, Matrix.smul_mul, Matrix.mul_smul, (cnot_relations (rel2 hct)).2.2.1]

/-- `CNOT X̄_c = X̄_c X̄_t CNOT`. -/
theorem cnotL_XL_c : cnotL (m := m) c t * XL c = XL c * XL t * cnotL c t := by
  simp only [cnotL, Matrix.smul_mul, Matrix.mul_smul, (cnot_relations (rel2 hct)).2.2.2.1]

/-- `CNOT Z̄_t = Z̄_c Z̄_t CNOT`. -/
theorem cnotL_ZL_t : cnotL (m := m) c t * ZL t = ZL c * ZL t * cnotL c t := by
  simp only [cnotL, Matrix.smul_mul, Matrix.mul_smul, (cnot_relations (rel2 hct)).2.2.2.2]

end Cnot
/-! ### The composite of the four gadgets -/

section Composite

variable {n m : ℕ} {c a t : Fin n}

/-- The encoded `|+̄⟩` of a patch, delivered to the ancilla. -/
noncomputable abbrev plusBar (m : ℕ) : (SurfaceQubit m → F2) → ℂ := (surfaceLogicalBlock m).ketPlus

theorem plusBar_mem : plusBar m ∈ (surfaceCode m).toStabCode.codeSpace :=
  (surfaceLogicalBlock m).ketPlus_mem_codeSpace

theorem XL_plusBar : Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ plusBar m = plusBar m := by
  have h := (surfaceLogicalBlock m).logX_mulVec_ketX 0
  simp only [show (0 : F2).val = 0 from rfl, pow_zero, one_smul] at h
  exact h

theorem plusBar_apply (s : F2) :
    plusBar m (s • surfaceXLog m) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (nX m)⁻¹ := by
  have h := ketX_apply_smul (m := m) 0 s
  simp only [zero_mul, show (0 : F2).val = 0 from rfl, pow_zero, mul_one] at h
  exact h

theorem plusBar_apply_ne_zero (s : F2) : plusBar m (s • surfaceXLog m) ≠ 0 := by
  rw [plusBar_apply]
  refine mul_ne_zero (inv_ne_zero ?_) (inv_ne_zero (nX_ne_zero m))
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))

theorem sgn_smul_eq (s : F2) (M : Matrix (SurfReg n m) (SurfReg n m) ℂ) :
    sgn s • M = sg s * M := by
  rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp [sg]

theorem sg_eq_smul (s : F2) : (sg s : Matrix (SurfReg n m) (SurfReg n m) ℂ) = sgn s • 1 := by
  rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp [sg]

theorem readout_mul_ZL (φ' : (SurfaceQubit m → F2) → ℂ) (s : F2) :
    onPatch a (vecMulVec φ' (Pi.single (s • surfaceXLog m) 1)) * ZL a =
      sgn s • onPatch a (vecMulVec φ' (Pi.single (s • surfaceXLog m) 1)) := by
  classical
  rw [ZL, onPatch_mul, ← onPatch_smul]
  congr 1
  ext u v
  have hs : surfaceZLogRight m ⬝ᵥ (s • surfaceXLog m) = s := by
    rw [dotProduct_smul, dotProduct_comm, surfaceXLog_dotProduct_surfaceZLogRight, smul_eq_mul,
      mul_one]
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    CodeDeformation.toMatrix_ofZ_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : v = s • surfaceXLog m
  · subst h
    simp only [↓reduceIte, hs]
    ring
  · simp [h]

theorem XL_mul_prep (v : (SurfaceQubit m → F2) → ℂ) :
    XL a * onPatch a (vecMulVec (plusBar m) v) = onPatch a (vecMulVec (plusBar m) v) := by
  rw [XL, onPatch_mul, mul_vecMulVec, XL_plusBar]

/-- The scalar of the composite. -/
noncomputable def cnotScalar (m : ℕ) (s₁ s₂ s₃ : F2) : ℂ :=
  (1 / 2 : ℂ) * sgn (s₂ * (s₁ + s₃)) * plusBar m (s₃ • surfaceXLog m)

theorem cnotScalar_ne_zero (s₁ s₂ s₃ : F2) : cnotScalar m s₁ s₂ s₃ ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) (plusBar_apply_ne_zero s₃)
  rcases F2.eq_zero_or_eq_one (s₂ * (s₁ + s₃)) with h | h <;> rw [h] <;> simp

/-- The Pauli frame `Z̄_c^{s₂} X̄_t^{s₁ + s₃}` of the lattice-surgery `CNOT`. -/
noncomputable def cnotFrame (c t : Fin n) (s₁ s₂ s₃ : F2) : Matrix (SurfReg n m) (SurfReg n m) ℂ :=
  pw s₂ (ZL c) * pw (s₁ + s₃) (XL t)

theorem onPatch_comm_cnot (hca : c ≠ a) (hat : a ≠ t)
    (B : Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ) (s₁ s₂ s₃ : F2) :
    onPatch a B * (cnotFrame c t s₁ s₂ s₃ * cnotL c t) =
      cnotFrame c t s₁ s₂ s₃ * cnotL c t * onPatch a B := by
  have hZ : onPatch a B * ZL (m := m) c = ZL c * onPatch a B := onPatch_comm hca.symm _ _
  have hX : onPatch a B * XL (m := m) t = XL t * onPatch a B := onPatch_comm hat _ _
  have hpZ : ∀ s, onPatch a B * pw s (ZL (m := m) c) = pw s (ZL c) * onPatch a B := by
    intro s
    unfold pw
    split_ifs
    · simp
    · exact hZ
  have hpX : ∀ s, onPatch a B * pw s (XL (m := m) t) = pw s (XL t) * onPatch a B := by
    intro s
    unfold pw
    split_ifs
    · simp
    · exact hX
  have hC : onPatch a B * cnotL (m := m) c t = cnotL c t * onPatch a B := by
    simp only [cnotL, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_sub, sub_mul,
      mul_one, one_mul, hZ, hX, ← mul_assoc]
    rw [mul_assoc (ZL c) (onPatch a B), hX, mul_assoc]
  rw [cnotFrame]
  simp only [mul_assoc]
  rw [← mul_assoc (onPatch a B) (pw s₂ (ZL c)), hpZ, mul_assoc, ← mul_assoc (onPatch a B), hpX,
    mul_assoc, hC]

theorem prep_absorb (v : (SurfaceQubit m → F2) → ℂ) :
    (1 + XL a) * onPatch a (vecMulVec (plusBar m) v) =
      (2 : ℂ) • onPatch a (vecMulVec (plusBar m) v) := by
  rw [add_mul, one_mul, XL_mul_prep, two_smul]

theorem readout_absorb (φ' : (SurfaceQubit m → F2) → ℂ) (s : F2) :
    onPatch a (vecMulVec φ' (Pi.single (s • surfaceXLog m) 1)) * (1 + sg s * ZL a) =
      (2 : ℂ) • onPatch a (vecMulVec φ' (Pi.single (s • surfaceXLog m) 1)) := by
  rw [mul_add, mul_one, ← sgn_smul_eq, Matrix.mul_smul, readout_mul_ZL, smul_smul,
    sgn_mul_self, one_smul, two_smul]

theorem readout_mul_prep (φ' : (SurfaceQubit m → F2) → ℂ) (y₁ : SurfaceQubit m → F2) (s : F2) :
    onPatch a (vecMulVec φ' (Pi.single (s • surfaceXLog m) 1)) *
        onPatch a (vecMulVec (plusBar m) (Pi.single y₁ 1)) =
      plusBar m (s • surfaceXLog m) • onPatch a (vecMulVec φ' (Pi.single y₁ 1)) := by
  rw [onPatch_mul, vecMulVec_mul, onPatch_smul, single_one_dotProduct]

/-- **The composite of the four ideal operations, as a matrix identity**: after the ancilla
readout and preparation `A₁ = |+̄⟩⟨y₁|_a`, the smooth merge `½ (1 + (-1)^{s₁} Z̄_c Z̄_a)`, the
rough merge `½ (1 + (-1)^{s₂} X̄_a X̄_t)` and the readout `A₄ = |φ'⟩⟨s₃ X̄|_a`, the register
undergoes `κ Z̄_c^{s₂} X̄_t^{s₁ + s₃} CNOT_{c → t} |φ'⟩⟨y₁|_a`. -/
theorem cnot_matrix (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t) (y₁ : SurfaceQubit m → F2)
    (φ' : (SurfaceQubit m → F2) → ℂ) (s₁ s₂ s₃ : F2) :
    onPatch a (vecMulVec φ' (Pi.single (s₃ • surfaceXLog m) 1)) *
        ((1 / 2 : ℂ) • (1 + sgn s₂ • (XL a * XL t))) *
        ((1 / 2 : ℂ) • (1 + sgn s₁ • (ZL c * ZL a))) *
        onPatch a (vecMulVec (plusBar m) (Pi.single y₁ 1)) =
      cnotScalar m s₁ s₂ s₃ • (cnotFrame c t s₁ s₂ s₃ * cnotL c t *
        onPatch a (vecMulVec φ' (Pi.single y₁ 1))) := by
  have H : Rel4 (ZL (m := m) c) (ZL a) (XL a) (XL t) :=
    ⟨ZL_mul_self c, ZL_mul_self a, XL_mul_self a, XL_mul_self t, ZL_comm_ZL hca.symm,
      (ZL_comm_XL hca).symm, (ZL_comm_XL hct).symm, by rw [ZL_mul_XL a, neg_neg],
      (ZL_comm_XL hat).symm, XL_comm_XL hat.symm⟩
  have hid := surgery_identity H s₁ s₂ s₃
  have hA1 := prep_absorb (m := m) (a := a) (Pi.single y₁ 1)
  have hA4 := readout_absorb (m := m) (a := a) φ' s₃
  have hcomm := onPatch_comm_cnot (m := m) hca hat
    (vecMulVec φ' (Pi.single (s₃ • surfaceXLog m) 1)) s₁ s₂ s₃
  have hAA := readout_mul_prep (m := m) (a := a) φ' y₁ s₃
  have hC : (1 + ZL c + XL t - ZL c * XL t : Matrix (SurfReg n m) (SurfReg n m) ℂ) =
      (2 : ℂ) • cnotL c t := by
    rw [cnotL, smul_smul]
    norm_num
  rw [sgn_smul_eq, sgn_smul_eq]
  generalize onPatch a (vecMulVec (plusBar m) (Pi.single y₁ 1)) = A1 at hA1 hAA ⊢
  generalize onPatch a (vecMulVec φ' (Pi.single (s₃ • surfaceXLog m) 1)) = A4 at hA4 hAA hcomm ⊢
  have e1 : A4 * ((1 / 2 : ℂ) • (1 + sg s₂ * (XL a * XL t))) *
      ((1 / 2 : ℂ) • (1 + sg s₁ * (ZL c * ZL a))) * A1 =
      ((1 / 2 : ℂ) * (1 / 2) * (1 / 2) * (1 / 2)) • ((A4 * (1 + sg s₃ * ZL a)) *
        (1 + sg s₂ * (XL a * XL t)) * (1 + sg s₁ * (ZL c * ZL a)) * ((1 + XL a) * A1)) := by
    rw [hA4, hA1]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    norm_num
  have e2 : (A4 * (1 + sg s₃ * ZL a)) * (1 + sg s₂ * (XL a * XL t)) *
      (1 + sg s₁ * (ZL c * ZL a)) * ((1 + XL a) * A1) =
      A4 * ((1 + sg s₃ * ZL a) * (1 + sg s₂ * (XL a * XL t)) * (1 + sg s₁ * (ZL c * ZL a)) *
        (1 + XL a)) * A1 := by
    simp only [Matrix.mul_assoc]
  have e3 : A4 * ((1 + sg s₃ * ZL a) * cnotFrame c t s₁ s₂ s₃ * (1 + ZL c + XL t - ZL c * XL t) *
      (1 + XL a)) * A1 = (A4 * (1 + sg s₃ * ZL a)) *
        (cnotFrame c t s₁ s₂ s₃ * (1 + ZL c + XL t - ZL c * XL t)) * ((1 + XL a) * A1) := by
    simp only [Matrix.mul_assoc]
  have e4 : A4 * (cnotFrame c t s₁ s₂ s₃ * cnotL c t) * A1 =
      plusBar m (s₃ • surfaceXLog m) • (cnotFrame c t s₁ s₂ s₃ * cnotL c t *
        onPatch a (vecMulVec φ' (Pi.single y₁ 1))) := by
    rw [hcomm, Matrix.mul_assoc, hAA, Matrix.mul_smul]
  rw [e1, e2, hid, sg_eq_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, show pw s₂ (ZL c) * pw (s₁ + s₃) (XL t) = cnotFrame (m := m) c t s₁ s₂ s₃ from
      rfl, e3, hA4, hA1, hC]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [e4, smul_smul, cnotScalar]
  congr 1
  ring

/-- **The lattice-surgery `CNOT` on the register (ideal operations).** On every register code
state, the composite of the ancilla readout delivering `|+̄⟩` (`A₁`), the smooth merge of `c`
with `a` (outcome `s₁`), the rough merge of `a` with `t` (outcome `s₂`) and the `Z̄` readout of
`a` (outcome `s₃`) delivering `φ'` is the logical `CNOT_{c → t}` with Pauli frame
`Z̄_c^{s₂} X̄_t^{s₁ + s₃}`, after the readout and preparation `|φ'⟩⟨y₁|` of `a`, times the
nonzero scalar `cnotScalar`. -/
theorem cnot_composite (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t) (y₁ : SurfaceQubit m → F2)
    (φ' : (SurfaceQubit m → F2) → ℂ) (s₁ s₂ s₃ : F2) {Ψ : SurfReg n m → ℂ}
    (hΨ : Ψ ∈ surfRegCode n m) :
    onPatch a (vecMulVec φ' (Pi.single (s₃ • surfaceXLog m) 1)) *ᵥ
        (lift a t (Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) s₂) *ᵥ
          (lift c a (Split.parityProj m s₁) *ᵥ
            (onPatch a (vecMulVec (plusBar m) (Pi.single y₁ 1)) *ᵥ Ψ))) =
      cnotScalar m s₁ s₂ s₃ • ((cnotFrame c t s₁ s₂ s₃ * cnotL c t *
        onPatch a (vecMulVec φ' (Pi.single y₁ 1))) *ᵥ Ψ) := by
  have hΦ := prep_mem a plusBar_mem (Pi.single y₁ 1) hΨ
  rw [lift_parityProj_mulVec hca s₁ hΦ]
  have hΦ2 : ((1 / 2 : ℂ) • (1 + sgn s₁ • (ZL c * ZL a))) *ᵥ
      (onPatch a (vecMulVec (plusBar m) (Pi.single y₁ 1)) *ᵥ Ψ) ∈ surfRegCode n m := by
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hΦ
      (Submodule.smul_mem _ _ (ZL_mem c (ZL_mem a hΦ))))
  rw [lift_roughProj_mulVec hat s₂ hΦ2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, cnot_matrix hca hat hct y₁ φ' s₁ s₂ s₃, Matrix.smul_mulVec]

/-- **The lattice-surgery `CNOT` composed from four register gadgets.** If four two-patch
gadgets of the register act on `(a, ·)`, `(c, a)`, `(a, t)`, `(a, ·)` with the ideal operations
of a readout delivering `|+̄⟩`, a smooth merge, a rough merge and a readout, and none of them
fails on the run `ω` (and their prerequisites hold), then the run acts on the register code as
a scalar multiple of `Z̄_c^{s₂} X̄_t^{s₁ + s₃} CNOT_{c → t} |φ'⟩⟨y₁|_a`. -/
theorem cnot_run {Ω : Type*} (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (g₁ g₂ g₃ g₄ : PairStep Ω n m) (ω : Ω) {y₁ : SurfaceQubit m → F2}
    {φ' : (SurfaceQubit m → F2) → ℂ} {s₁ s₂ s₃ : F2}
    (h₁ : g₁.i = a) (h₁' : g₁.step.ideal ω = onL (vecMulVec (plusBar m) (Pi.single y₁ 1)))
    (h₂ : g₂.i = c) (h₂' : g₂.j = a) (h₂'' : g₂.step.ideal ω = Split.parityProj m s₁)
    (h₃ : g₃.i = a) (h₃' : g₃.j = t)
    (h₃'' : g₃.step.ideal ω = Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) s₂)
    (h₄ : g₄.i = a)
    (h₄' : g₄.step.ideal ω = onL (vecMulVec φ' (Pi.single (s₃ • surfaceXLog m) 1)))
    (hok : ∀ g ∈ [g₁, g₂, g₃, g₄], ¬ g.step.fails ω ∧ g.step.needs ω) :
    ∃ κ : ℂ, ∀ Ψ ∈ surfRegCode n m,
      Step.runOp ([g₁, g₂, g₃, g₄].map PairStep.lift) ω *ᵥ Ψ =
        κ • ((cnotFrame c t s₁ s₂ s₃ * cnotL c t *
          onPatch a (vecMulVec φ' (Pi.single y₁ 1))) *ᵥ Ψ) := by
  obtain ⟨κ, hκ⟩ := Step.run_law ([g₁, g₂, g₃, g₄].map PairStep.lift) ω fun g hg => by
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact hok g' hg'
  refine ⟨κ * cnotScalar m s₁ s₂ s₃, fun Ψ hΨ => ?_⟩
  rw [hκ Ψ hΨ, ← smul_smul, ← cnot_composite hca hat hct y₁ φ' s₁ s₂ s₃ hΨ]
  refine congrArg (κ • ·) ?_
  have e₁ : g₁.lift.ideal ω = onPatch a (vecMulVec (plusBar m) (Pi.single y₁ 1)) := by
    change lift g₁.i g₁.j (g₁.step.ideal ω) = _
    rw [h₁', ← onPatch_left g₁.ne, h₁]
  have e₄ : g₄.lift.ideal ω = onPatch a (vecMulVec φ' (Pi.single (s₃ • surfaceXLog m) 1)) := by
    change lift g₄.i g₄.j (g₄.step.ideal ω) = _
    rw [h₄', ← onPatch_left g₄.ne, h₄]
  have e₂ : g₂.lift.ideal ω = lift c a (Split.parityProj m s₁) := by
    change lift g₂.i g₂.j (g₂.step.ideal ω) = _
    rw [h₂'', h₂, h₂']
  have e₃ : g₃.lift.ideal ω =
      lift a t (Pauli.measProj (Pauli.ofX (SurfaceDual.dualMask m)) s₂) := by
    change lift g₃.i g₃.j (g₃.step.ideal ω) = _
    rw [h₃'', h₃, h₃']
  simp only [List.map, Step.runIdeal, Matrix.one_mul, ← Matrix.mulVec_mulVec, e₁, e₂, e₃, e₄]

end Composite


/-! ### The `CNOT` as four operations of `universal_surgery_threshold` -/

section Ops

variable {n d : ℕ} {c a t : Fin n} {Ω Loc : Type*} {path : Ω → Finset Loc} {nT : ℕ}
  {slot : Fin nT → Ω → Distillation.Outcome}

open scoped Classical in
/-- **The lattice-surgery `CNOT` as four operations of `universal_surgery_threshold`**: a readout
of `a` delivering `|+̄⟩`, the smooth merge of `c` with `a`, the rough merge of `a` with `t`, and
a readout of `a` delivering `φ'` (all with minimum-weight decoders). On every run on which none
of them fails and their prerequisites hold, the run acts on the register code as a scalar
multiple of `CNOT_{c → t}` with the Pauli frame of the decoded outcomes, after the readout and
preparation of the ancilla. -/
theorem cnot_run_ops (hca : c ≠ a) (hat : a ≠ t) (hct : c ≠ t)
    (r₁ r₄ : ReadOp Ω Loc n d path slot) (g₂ g₃ : MergeOp Ω Loc n d path)
    (h₁ : r₁.i = a) (hφ : r₁.φ = plusBar (d - 1)) (h₂ : g₂.i = c) (h₂' : g₂.j = a)
    (h₃ : g₃.i = a) (h₃' : g₃.j = t) (h₄ : r₄.i = a) (ω : Ω)
    (hok : ∀ g ∈ [BasicOp.toPairStep (Sum.inr (Sum.inr r₁) : BasicOp Ω Loc n d path slot),
      BasicOp.toPairStep (Sum.inl (Sum.inl g₂) : BasicOp Ω Loc n d path slot),
      BasicOp.toPairStep (Sum.inl (Sum.inr (Sum.inl g₃)) : BasicOp Ω Loc n d path slot),
      BasicOp.toPairStep (Sum.inr (Sum.inr r₄) : BasicOp Ω Loc n d path slot)],
      ¬ g.step.fails ω ∧ g.step.needs ω) :
    ∃ κ : ℂ, ∀ Ψ ∈ surfRegCode n (d - 1),
      Step.runOp (List.map PairStep.lift
        [BasicOp.toPairStep (Sum.inr (Sum.inr r₁) : BasicOp Ω Loc n d path slot),
          BasicOp.toPairStep (Sum.inl (Sum.inl g₂) : BasicOp Ω Loc n d path slot),
          BasicOp.toPairStep (Sum.inl (Sum.inr (Sum.inl g₃)) : BasicOp Ω Loc n d path slot),
          BasicOp.toPairStep (Sum.inr (Sum.inr r₄) : BasicOp Ω Loc n d path slot)]) ω *ᵥ Ψ =
        κ • ((cnotFrame c t (g₂.alg.label (g₂.o ω)) (g₃.alg.label (g₃.o ω))
          (readOutcome (readProblem _).minWeightDecoder (r₄.y ω)) * cnotL c t *
            onPatch a (vecMulVec r₄.φ (Pi.single
              (readOutcome (readProblem _).minWeightDecoder (r₁.y ω) • surfaceXLog (d - 1)) 1))) *ᵥ
            Ψ) :=
  cnot_run hca hat hct _ _ _ _ ω h₁ (by rw [← hφ]; rfl) h₂ h₂' rfl h₃ h₃'
    (roughMergeSplitStep_ideal _ _ _ _ _ _ _ _ _ _ _ ω) h₄ rfl hok

end Ops

end SurfaceCNOT
