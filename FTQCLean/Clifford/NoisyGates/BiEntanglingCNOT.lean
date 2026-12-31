/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Gates
import Mathlib.Analysis.Matrix.Order
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The bi-entangling threshold of the noisy CNOT is `(8 - 2√6)/5`

Virmani, Huelga and Plenio, "Classical simulability, entanglement breaking, and quantum
computation thresholds" (arXiv:quant-ph/0408076), represent a two-qubit operation by its
Jamiołkowski state

> ρ(E1,2) := I_A1 ⊗ I_A2 ⊗ E_B1,B2((|+⟩⟨+|)_A1,B1 ⊗ (|+⟩⟨+|)_A2,B2)

with `|+⟩ = (1/√d) Σ |ii⟩`, and define (Section II):

> A set of operations is bi-entangling if every operation lies within the convex hull of these
> three classes (a),(b) and (c). An operation is hence bi-entangling iff the Jamiolkowski state
> that represents it can be written as:
> ρ = p Σ_i p_i ρ^i_{A1A2} ⊗ ρ^i_{B1B2} + q Σ_j q_j ρ^j_{A1B2} ⊗ ρ^j_{A2B1}
>   + r Σ_k q_k ρ^k_{A1B1} ⊗ ρ^k_{A2B2}   (2)
> where (p, q, r) is a probability distribution, the sets {p_i}, {q_j}, {r_k} are also
> individual probability distributions, and all ρ's on the r.h.s. are valid density matrices.

The three classes are the separable operations, the separable operations after a swap, and the
entanglement-breaking operations. Their noise model for the CNOT (Section III, (c)) is:

> If we adopt the model in equation (56) of [3], with an error parameter p the noisy operation
> is in fact: (1−p)²U + p(1−p)(D ⊗ I)U + p(1−p)(I ⊗ D)U + p² D ⊗ D   (17)
> where D represents the single qubit depolarizing quantum operation, D : ρ → I/2   (18)

with `U` the CNOT. They show that this operation is bi-entangling for `p ≥ 2/3` and write:

> This hence only provides an upper bound to the minimal p required to make the CNOT
> bi-entangling, and hence there is a possibility that this calculation may be improved.
> However, as such full optimization is likely to be difficult, we leave it to another occasion.

## Main result

`Clifford.BiEntanglingCNOT.noisyChoi_mem_biEnt_iff`: for `p ≤ 1`, the Jamiołkowski state of
the noisy CNOT (17) is bi-entangling in the sense of (2) exactly when `p ≥ (8 - 2√6)/5 ≈ 0.6202`.

## Definitions

* `noisyChoi p` is the Jamiołkowski state of (17). The four qubits are `0 = A1`, `1 = A2`
  (references) and `2 = B1`, `3 = B2` (the gate qubits; `B1` is the control). It is
  normalized as in the source (trace one).
* `depol j` is `D : ρ ↦ I/2` on the qubit `j` (`ρ ↦ I/2 ⊗ tr_j ρ`).
* `BiEnt` is the convex hull of the states `α ⊗ β`, with `α` and `β` two-qubit density
  matrices, across one of the three pairings `A1B1 | A2B2`, `A1B2 | A2B1`, `A1A2 | B1B2`. This
  is the set of (2). The text of the source names the pairings of the classes (a) and (c) the
  other way round from its Jamiołkowski formula (`docs/paper-gaps/vhp04_bientangling_labels.md`).
  The set of (2), which uses all three pairings, does not depend on this.

## Proof

* **Lower bound.** The witness `W = ½ Π - |ψ⟩⟨ψ|`, with `ψ` the Jamiołkowski state of the CNOT
  and `Π` the projector onto the `+1` eigenspace of its stabilizer `Z_{A1} X_{A2} Z_{B1} X_{B2}`,
  is written for each pairing as `u u† + Γ(∑ v v†)`, with `Γ` the partial transpose
  (`W4Z_cert`, checked by `decide`). Hence `tr(W σ) ≥ 0` for every product `σ` across that
  pairing, and so on all of `BiEnt`. On the noisy CNOT, `tr(4W J_p) = -2(1 - p)² + (3/4)p²`,
  which is negative below `(8 - 2√6)/5`.
* **Upper bound.** At `p* = (8 - 2√6)/5`, `J_{p*}` is an explicit convex combination of 160
  products of two-qubit stabilizer states, with weights in `ℚ(√6)`. These are ten products and
  their conjugates by the stabilizer group of `ψ` (`upperR`, `upperS`, checked by `decide`).
  For `p ≥ p*`, `J_p` is a convex combination of `J_{p*}`, the central terms of (17) (separable,
  as in the source, eq. (19)–(21)) and `(D ⊗ D)U`.

## Scope

Bi-entangling is the sufficient condition of the source for classical simulability. Nothing
is claimed here about classical simulability of the noisy CNOT below `(8 - 2√6)/5` by other
means.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace Clifford

namespace BiEntanglingCNOT

/-! ### The Choi state of the noisy CNOT -/

/-- Four qubits: `0` and `1` are the references `A1`, `A2` of the two qubits of the gate, `2` and
`3` are the qubits `B1`, `B2` themselves (control and target). -/
abbrev Q4 := Fin 4 → F2

/-- Two qubits. -/
abbrev Q2 := Fin 2 → F2

/-- Matrices on four qubits. -/
abbrev M4 := Matrix Q4 Q4 ℂ

/-- The references `A1 A2` of a configuration. -/
def ref (t : Q4) : Q2 := fun i => t i.castSucc.castSucc

/-- The gate qubits `B1 B2` of a configuration. -/
def out (t : Q4) : Q2 := fun i => t (i.natAdd 2)

/-- The vector `(1 ⊗ CNOT) |+⟩_{A1B1} |+⟩_{A2B2}`, with `|+⟩ = (|00⟩ + |11⟩)/√2`. -/
noncomputable def choiVec (t : Q4) : ℂ := cnot (0 : Fin 2) 1 (out t) (ref t) / 2

/-- The Jamiołkowski state of the CNOT. -/
noncomputable def choiCNOT : M4 := vecMulVec choiVec (star choiVec)

/-- The depolarizing operation `D : ρ ↦ I/2` on the qubit `j`, tensored with the identity:
`(D_j M)_{ts} = [t_j = s_j] · ½ ∑_x M_{t[j↦x], s[j↦x]}`. -/
noncomputable def depol (j : Fin 4) (M : M4) : M4 :=
  Matrix.of fun t s => if t j = s j then (1 / 2 : ℂ) * ∑ x : F2,
    M (Function.update t j x) (Function.update s j x) else 0

/-- The Jamiołkowski state of the noisy CNOT of Virmani, Huelga and Plenio, eq. (17):
`(1 - p)² U + p(1 - p)(D ⊗ I)U + p(1 - p)(I ⊗ D)U + p² D ⊗ D`. -/
noncomputable def noisyChoi (p : ℝ) : M4 :=
  ((1 - p) ^ 2) • choiCNOT + (p * (1 - p)) • (depol 2 choiCNOT + depol 3 choiCNOT) +
    (p ^ 2) • depol 2 (depol 3 choiCNOT)

/-! ### Bi-entangling states -/

/-- The three splittings: `0` is `A1B1 | A2B2` (separable operations), `1` is `A1B2 | A2B1`
(separable after a swap), `2` is `A1A2 | B1B2` (entanglement breaking). -/
def cutX : Fin 3 → Fin 2 → Fin 4 := ![![0, 2], ![0, 3], ![0, 1]]

/-- The other side of each splitting. -/
def cutY : Fin 3 → Fin 2 → Fin 4 := ![![1, 3], ![1, 2], ![2, 3]]

/-- The two qubits `q` of a configuration. -/
def side (q : Fin 2 → Fin 4) (t : Q4) : Q2 := fun i => t (q i)

/-- The product `α ⊗ β` across the splitting `c`. -/
def prodCut {R : Type*} [Mul R] (c : Fin 3) (α β : Matrix Q2 Q2 R) : Matrix Q4 Q4 R :=
  Matrix.of fun t s => α (side (cutX c) t) (side (cutX c) s) * β (side (cutY c) t) (side (cutY c) s)

/-- A two-qubit density matrix. -/
def IsDensity (α : Matrix Q2 Q2 ℂ) : Prop := α.PosSemidef ∧ α.trace = 1

/-- The product states across one of the three splittings. -/
def products : Set M4 :=
  {ρ | ∃ c α β, IsDensity α ∧ IsDensity β ∧ ρ = prodCut c α β}

/-- **Bi-entangling states** (Virmani, Huelga and Plenio, eq. (2)): convex combinations of
states separable across `A1A2 | B1B2`, `A1B2 | A2B1` or `A1B1 | A2B2`. -/
noncomputable def BiEnt : Set M4 := convexHull ℝ products

/-! ### Integer mirrors -/

/-- Gaussian-integer matrices on four qubits. -/
abbrev ZM := Matrix Q4 Q4 GaussianInt

/-- The complex matrix of a Gaussian-integer matrix. -/
noncomputable def castM : ZM →+* M4 := GaussianInt.toComplex.mapMatrix

theorem castM_apply (M : ZM) (t s : Q4) : castM M t s = GaussianInt.toComplex (M t s) := rfl

/-- Twice the Choi vector of the CNOT. -/
def psiZ : Q4 → GaussianInt := fun t => if t 2 = t 0 ∧ t 3 = t 1 + t 0 then 1 else 0

/-- Four times the Choi state of the CNOT. -/
def PsiZ : ZM := Matrix.of fun t s => psiZ t * psiZ s

/-- Twice the depolarizing operation on the qubit `j`, on integer matrices. -/
def DZ (j : Fin 4) (M : ZM) : ZM := Matrix.of fun t s =>
  if t j = s j then ∑ x : F2, M (Function.update t j x) (Function.update s j x) else 0

theorem depol_castM (j : Fin 4) (M : ZM) :
    depol j (castM M) = (1 / 2 : ℂ) • castM (DZ j M) := by
  ext t s
  simp only [depol, DZ, Matrix.of_apply, Matrix.smul_apply, castM_apply, smul_eq_mul]
  split_ifs <;> simp [map_sum]

theorem cnot_iff (t : Q4) :
    out t = Function.update (ref t) 1 (ref t 1 + ref t 0) ↔ (t 2 = t 0 ∧ t 3 = t 1 + t 0) := by
  revert t; decide

theorem choiVec_eq (t : Q4) : choiVec t = GaussianInt.toComplex (psiZ t) / 2 := by
  simp only [choiVec, cnot, Matrix.of_apply, cnot_iff, psiZ]
  split_ifs <;> simp

theorem choiCNOT_eq : choiCNOT = (1 / 4 : ℂ) • castM PsiZ := by
  ext t s
  simp only [choiCNOT, vecMulVec_apply, Pi.star_apply, choiVec_eq, Matrix.smul_apply,
    castM_apply, PsiZ, Matrix.of_apply, smul_eq_mul, map_mul]
  unfold psiZ
  split_ifs <;> simp
  ring

theorem depol_smul (j : Fin 4) (c : ℂ) (M : M4) : depol j (c • M) = c • depol j M := by
  ext t s
  simp only [depol, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp

theorem depol_add (j : Fin 4) (M N : M4) : depol j (M + N) = depol j M + depol j N := by
  ext t s
  simp only [depol, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  split_ifs <;> simp

/-- The noisy Choi state in terms of integer matrices. -/
theorem noisyChoi_eq (p : ℝ) : noisyChoi p =
    ((1 - p) ^ 2 / 4 : ℝ) • castM PsiZ + (p * (1 - p) / 8 : ℝ) • castM (DZ 2 PsiZ + DZ 3 PsiZ) +
      (p ^ 2 / 16 : ℝ) • castM (DZ 2 (DZ 3 PsiZ)) := by
  simp only [noisyChoi, choiCNOT_eq, depol_smul, depol_castM, map_add]
  ext t s
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

/-! ### The lower bound: a witness -/

/-- The stabilizer `Z_{A1} X_{A2} Z_{B1} X_{B2}` of the Choi state of the CNOT. -/
def gstarZ : ZM := Matrix.of fun t s =>
  if t = s + ![0, 1, 0, 1] then (if s 0 + s 2 = 0 then 1 else -1) else 0

/-- Four times the witness `½ Π - |ψ⟩⟨ψ|`, with `Π = (1 + g)/2` for the stabilizer `g` above
and `ψ` the Choi state of the CNOT. -/
def W4Z : ZM := 1 + gstarZ - PsiZ

/-- The witness functional `L(ρ) = Re tr (4W ρ)`. -/
noncomputable def Lfun (M : M4) : ℝ := (trace (castM W4Z * M)).re

theorem trace_castM (M : ZM) : trace (castM M) = GaussianInt.toComplex (trace M) := by
  simp [trace, castM_apply, map_sum]

set_option maxRecDepth 100000 in
theorem trace_W4Z_PsiZ : trace (W4Z * PsiZ) = -8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem trace_W4Z_D : trace (W4Z * (DZ 2 PsiZ + DZ 3 PsiZ)) = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem DZ_DZ_PsiZ : DZ 2 (DZ 3 PsiZ) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem trace_W4Z : trace W4Z = 12 := by decide +kernel

theorem Lfun_smul (a : ℝ) (M : M4) : Lfun (a • M) = a * Lfun M := by
  simp only [Lfun, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem Lfun_add (M N : M4) : Lfun (M + N) = Lfun M + Lfun N := by
  simp only [Lfun, Matrix.mul_add, trace_add, Complex.add_re]

theorem Lfun_castM (M : ZM) : Lfun (castM M) = (GaussianInt.toComplex (trace (W4Z * M))).re := by
  rw [Lfun, ← map_mul, trace_castM]

/-- `L(J_p) = -2 (1 - p)² + (3/4) p²`. -/
theorem Lfun_noisyChoi (p : ℝ) : Lfun (noisyChoi p) = -2 * (1 - p) ^ 2 + 3 / 4 * p ^ 2 := by
  rw [noisyChoi_eq, Lfun_add, Lfun_add, Lfun_smul, Lfun_smul, Lfun_smul, Lfun_castM, Lfun_castM,
    Lfun_castM, trace_W4Z_PsiZ, trace_W4Z_D, DZ_DZ_PsiZ, Matrix.mul_one, trace_W4Z]
  simp only [map_neg, map_ofNat, map_zero, Complex.neg_re, Complex.re_ofNat, Complex.zero_re]
  ring

/-- Exchanging the `Y` side of two configurations. -/
def mix (c : Fin 3) (t s : Q4) : Q4 := fun k => if k = cutY c 0 ∨ k = cutY c 1 then s k else t k

/-- The partial transpose on the `Y` side of the splitting `c`. -/
def gam {R : Type*} (c : Fin 3) (M : Matrix Q4 Q4 R) : Matrix Q4 Q4 R :=
  Matrix.of fun t s => M (mix c t s) (mix c s t)

theorem mix_mix (c : Fin 3) (t s : Q4) : mix c (mix c t s) (mix c s t) = t ∧
    mix c (mix c s t) (mix c t s) = s := by
  constructor <;> funext k <;> simp only [mix] <;> split_ifs <;> rfl

theorem trace_gam_mul (c : Fin 3) (N M : M4) : trace (gam c N * M) = trace (N * gam c M) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, gam, Matrix.of_apply]
  rw [← Finset.sum_product', ← Finset.sum_product']
  let e : Q4 × Q4 ≃ Q4 × Q4 :=
    { toFun := fun x => (mix c x.1 x.2, mix c x.2 x.1)
      invFun := fun x => (mix c x.1 x.2, mix c x.2 x.1)
      left_inv := fun x => by simp only [(mix_mix c x.1 x.2).1, (mix_mix c x.1 x.2).2]
      right_inv := fun x => by simp only [(mix_mix c x.1 x.2).1, (mix_mix c x.1 x.2).2] }
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp only [e, Equiv.coe_fn_mk, (mix_mix c x.1 x.2).1, (mix_mix c x.1 x.2).2]

theorem side_mix (c : Fin 3) (t s : Q4) :
    side (cutX c) (mix c t s) = side (cutX c) t ∧ side (cutY c) (mix c t s) = side (cutY c) s := by
  constructor <;> funext i <;> fin_cases c <;> fin_cases i <;> rfl

theorem gam_prodCut (c : Fin 3) (α β : Matrix Q2 Q2 ℂ) :
    gam c (prodCut c α β) = prodCut c α βᵀ := by
  ext t s
  simp only [gam, prodCut, Matrix.of_apply, (side_mix c t s).1, (side_mix c t s).2,
    (side_mix c s t).1, (side_mix c s t).2, Matrix.transpose_apply]

theorem prodCut_posSemidef (c : Fin 3) {α β : Matrix Q2 Q2 ℂ} (hα : α.PosSemidef)
    (hβ : β.PosSemidef) : (prodCut c α β).PosSemidef := by
  have h := (hα.kronecker hβ).submatrix fun t => (side (cutX c) t, side (cutY c) t)
  convert h using 1
  ext t s
  rfl

/-- Conjugation of a Gaussian integer. -/
def cj (z : GaussianInt) : GaussianInt := ⟨z.re, -z.im⟩

theorem toComplex_cj (z : GaussianInt) :
    GaussianInt.toComplex (cj z) = star (GaussianInt.toComplex z) := by
  rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def]
  apply Complex.ext <;> simp [cj]

/-- `u u†` for a Gaussian-integer vector. -/
def vvZ (u : Q4 → GaussianInt) : ZM := Matrix.of fun t s => u t * cj (u s)

theorem castM_vvZ (u : Q4 → GaussianInt) :
    castM (vvZ u) = vecMulVec (fun t => GaussianInt.toComplex (u t))
      (star fun t => GaussianInt.toComplex (u t)) := by
  ext t s
  simp only [castM_apply, vvZ, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, map_mul,
    toComplex_cj]

theorem gam_castM (c : Fin 3) (M : ZM) : gam c (castM M) = castM (gam c M) := rfl

theorem trace_vecMulVec_mul (u : Q4 → ℂ) (M : M4) :
    trace (vecMulVec u (star u) * M) = star u ⬝ᵥ (M *ᵥ u) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A two-qubit vector given by its four amplitudes. -/
def v2 (a b c d : GaussianInt) : Q2 → GaussianInt := fun y =>
  if y 0 = 0 then (if y 1 = 0 then a else b) else (if y 1 = 0 then c else d)

/-- The index of a four-qubit configuration. -/
def code (t : Q4) : Fin 16 := ⟨8 * (t 0).val + 4 * (t 1).val + 2 * (t 2).val + (t 3).val, by
  have h0 := (t 0).isLt; have h1 := (t 1).isLt; have h2 := (t 2).isLt; have h3 := (t 3).isLt
  simp only [ZMod.val] at *; omega⟩

/-- A four-qubit integer vector given by its sixteen amplitudes. -/
def v16 (l : Fin 16 → ℤ) : Q4 → GaussianInt := fun t => (l (code t) : GaussianInt)

/-- The splittings of the ten base products. -/
def baseCut : Fin 10 → Fin 3 := ![0, 0, 0, 0, 0, 0, 1, 1, 2, 2]
/-- The first factors of the ten base products. -/
def baseA : Fin 10 → Q2 → GaussianInt := ![v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨0, 1⟩),
  v2 (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 1⟩) (⟨0, 1⟩) (⟨-1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 1⟩) (⟨1, 0⟩) (⟨0, -1⟩)]
/-- The second factors of the ten base products. -/
def baseB : Fin 10 → Q2 → GaussianInt := ![v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨1, 0⟩) (⟨1, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨1, 0⟩) (⟨-1, 0⟩) (⟨-1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, -1⟩) (⟨0, -1⟩) (⟨1, 0⟩),
  v2 (⟨0, 0⟩) (⟨1, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨-1, 0⟩) (⟨0, -1⟩) (⟨0, -1⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, -1⟩) (⟨0, 1⟩) (⟨1, 0⟩)]
/-- The squared norms of the ten base products. -/
def baseN : Fin 10 → ℤ := ![2, 4, 8, 8, 8, 2, 4, 16, 4, 16]
/-- The rational parts of the weights, times `6400 / baseN`. -/
def Rw : Fin 10 → ℤ := ![-104, -280, 44, 22, 22, -192, 88, 22, 88, 22]
/-- The `√6` parts of the weights, times `6400 / baseN`. -/
def Sw : Fin 10 → ℤ := ![56, 120, -16, -8, -8, 88, -32, -8, -32, -8]
/-- The first part of the witness certificate for each splitting. -/
def lowP : Fin 3 → Q4 → GaussianInt := ![
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  v16 ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1],
  v16 ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1]]
/-- The second part of the witness certificate, first splitting. -/
def lowQ0 : Fin 5 → Q4 → GaussianInt := ![v16 ![0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  v16 ![0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0],
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0],
  v16 ![0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]]
/-- The second part of the witness certificate, second splitting. -/
def lowQ1 : Fin 5 → Q4 → GaussianInt := ![v16 ![0, 0, 1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0],
  v16 ![0, 0, 0, -1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0],
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
/-- The second part of the witness certificate, third splitting. -/
def lowQ2 : Fin 5 → Q4 → GaussianInt := ![v16 ![0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0],
  v16 ![0, 0, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1, 0, 0],
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  v16 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
/-- The first factors of the decomposition of the central terms. -/
def cenA : Fin 8 → Q2 → GaussianInt := ![
  v2 (⟨0, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩),
  v2 (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩),
  v2 (⟨0, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨-1, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨-1, 0⟩)]
/-- The second factors of the decomposition of the central terms. -/
def cenB : Fin 8 → Q2 → GaussianInt := ![
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨0, 0⟩) (⟨1, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨0, 0⟩) (⟨0, 0⟩) (⟨1, 0⟩),
  v2 (⟨0, 0⟩) (⟨1, 0⟩) (⟨1, 0⟩) (⟨0, 0⟩),
  v2 (⟨1, 0⟩) (⟨1, 0⟩) (⟨1, 0⟩) (⟨1, 0⟩),
  v2 (⟨1, 0⟩) (⟨-1, 0⟩) (⟨1, 0⟩) (⟨-1, 0⟩),
  v2 (⟨1, 0⟩) (⟨1, 0⟩) (⟨-1, 0⟩) (⟨-1, 0⟩),
  v2 (⟨1, 0⟩) (⟨-1, 0⟩) (⟨-1, 0⟩) (⟨1, 0⟩)]

/-- The vectors of the second part of the certificate for each splitting. -/
def lowQ : Fin 3 → Fin 5 → Q4 → GaussianInt := ![lowQ0, lowQ1, lowQ2]

set_option maxRecDepth 100000 in
/-- **The witness certificate**: `4W = u u† + Γ_c(∑ v v†)` for each splitting `c`. -/
theorem W4Z_cert (c : Fin 3) : W4Z = vvZ (lowP c) + gam c (∑ i, vvZ (lowQ c i)) := by
  fin_cases c <;> decide +kernel

theorem lowP_real (c : Fin 3) (t : Q4) : cj (lowP c t) = lowP c t := by
  revert c t; decide +kernel

/-- **The witness is nonnegative on bi-entangling states.** -/
theorem Lfun_nonneg_of_mem {M : M4} (hM : M ∈ BiEnt) : 0 ≤ Lfun M := by
  have hconv : Convex ℝ {M : M4 | 0 ≤ Lfun M} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ Lfun x at hx
    change 0 ≤ Lfun y at hy
    change 0 ≤ Lfun (a • x + b • y)
    rw [Lfun_add, Lfun_smul, Lfun_smul]
    positivity
  refine convexHull_min (fun σ hσ => ?_) hconv hM
  obtain ⟨c, α, β, hα, hβ, rfl⟩ := hσ
  have hσp := prodCut_posSemidef c hα.1 hβ.1
  have hσq := prodCut_posSemidef c hα.1 hβ.1.transpose
  change 0 ≤ Lfun _
  simp only [Lfun]
  rw [W4Z_cert c, map_add, ← gam_castM, map_sum, Matrix.add_mul, trace_add, Complex.add_re,
    trace_gam_mul, gam_prodCut, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => ?_)
  · rw [castM_vvZ, trace_vecMulVec_mul]
    exact hσp.re_dotProduct_nonneg _
  · rw [castM_vvZ, trace_vecMulVec_mul]
    exact hσq.re_dotProduct_nonneg _

/-! ### The upper bound: an explicit decomposition -/

/-- The product `a a† ⊗ b b†` across the splitting `c`, unnormalized. -/
def prodZ (c : Fin 3) (a b : Q2 → GaussianInt) : ZM := Matrix.of fun t s =>
  a (side (cutX c) t) * cj (a (side (cutX c) s)) * b (side (cutY c) t) * cj (b (side (cutY c) s))

/-! The 160 vectors of the decomposition of `J_{p*}`: the ten base products and their conjugates
by the sixteen elements of the stabilizer group of the Choi state of the CNOT. -/

/-- The amplitudes `0, 1, -1, i, -i`. -/
def dig (d : ℕ) : GaussianInt :=
  if d = 0 then 0 else if d = 1 then 1 else if d = 2 then -1 else if d = 3 then ⟨0, 1⟩ else ⟨0, -1⟩

/-- A two-qubit vector coded in base `5`. -/
def dv (n : ℕ) : Q2 → GaussianInt :=
  v2 (dig (n % 5)) (dig (n / 5 % 5)) (dig (n / 25 % 5)) (dig (n / 125 % 5))

/-- The codes of the first factors of the 160 products. -/
def tabAn : Fin 10 → Fin 16 → ℕ := ![
  ![1, 1, 1, 1, 1, 1, 1, 1, 125, 125, 125, 125, 125, 125, 125, 125],
  ![126, 251, 126, 251, 126, 251, 126, 251, 126, 127, 126, 127, 126, 127, 126, 127],
  ![126, 251, 126, 251, 126, 251, 126, 251, 126, 127, 126, 127, 126, 127, 126, 127],
  ![126, 251, 126, 251, 126, 251, 126, 251, 126, 127, 126, 127, 126, 127, 126, 127],
  ![376, 501, 376, 501, 376, 501, 376, 501, 128, 129, 128, 129, 128, 129, 128, 129],
  ![25, 25, 50, 50, 25, 25, 50, 50, 5, 5, 10, 10, 5, 5, 10, 10],
  ![26, 26, 51, 51, 130, 130, 255, 255, 130, 130, 135, 135, 26, 26, 27, 27],
  ![341, 221, 241, 371, 433, 409, 533, 559, 217, 241, 221, 247, 413, 533, 409, 539],
  ![126, 251, 251, 126, 30, 55, 55, 30, 30, 35, 35, 30, 126, 127, 127, 126],
  ![541, 421, 441, 571, 233, 209, 333, 359, 421, 541, 417, 547, 209, 233, 213, 239]]

/-- The codes of the second factors of the 160 products. -/
def tabBn : Fin 10 → Fin 16 → ℕ := ![
  ![126, 126, 126, 126, 126, 126, 126, 126, 30, 30, 30, 30, 30, 30, 30, 30],
  ![26, 51, 26, 51, 130, 135, 130, 135, 130, 255, 130, 255, 26, 27, 26, 27],
  ![156, 186, 156, 186, 156, 186, 156, 186, 156, 282, 156, 282, 156, 282, 156, 282],
  ![306, 286, 306, 286, 162, 182, 162, 182, 306, 182, 306, 182, 162, 286, 162, 286],
  ![246, 216, 246, 216, 246, 216, 246, 216, 534, 408, 534, 408, 534, 408, 534, 408],
  ![30, 60, 30, 60, 30, 60, 30, 60, 126, 252, 126, 252, 126, 252, 126, 252],
  ![126, 126, 251, 251, 30, 30, 35, 35, 30, 30, 55, 55, 126, 126, 127, 127],
  ![611, 581, 481, 461, 299, 173, 169, 293, 607, 481, 581, 457, 199, 169, 173, 193],
  ![26, 51, 51, 26, 130, 255, 255, 130, 130, 135, 135, 130, 26, 27, 27, 26],
  ![221, 241, 371, 341, 409, 533, 559, 433, 241, 221, 247, 217, 533, 409, 539, 413]]

/-- The first factors. -/
def tabA (k : Fin 10) (g : Fin 16) : Q2 → GaussianInt := dv (tabAn k g)

/-- The second factors. -/
def tabB (k : Fin 10) (g : Fin 16) : Q2 → GaussianInt := dv (tabBn k g)

/-- An entry of the rational part of the decomposition. -/
def entR (t s : Q4) : GaussianInt := ∑ k : Fin 10, ∑ g : Fin 16,
  (Rw k : GaussianInt) * prodZ (baseCut k) (tabA k g) (tabB k g) t s

/-- An entry of the `√6` part of the decomposition. -/
def entS (t s : Q4) : GaussianInt := ∑ k : Fin 10, ∑ g : Fin 16,
  (Sw k : GaussianInt) * prodZ (baseCut k) (tabA k g) (tabB k g) t s

/-- The rational part of `6400 J_{p*}`. -/
def rhsR (t s : Q4) : GaussianInt :=
  2112 * PsiZ t s - 1536 * (DZ 2 PsiZ t s + DZ 3 PsiZ t s) + 1408 * DZ 2 (DZ 3 PsiZ) t s

/-- The `√6` part of `6400 J_{p*}`. -/
def rhsS (t s : Q4) : GaussianInt :=
  -768 * PsiZ t s + 704 * (DZ 2 PsiZ t s + DZ 3 PsiZ t s) - 512 * DZ 2 (DZ 3 PsiZ) t s

set_option maxRecDepth 100000 in
theorem entR_0 (s : Q4) : entR ![0, 0, 0, 0] s = rhsR ![0, 0, 0, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_0 (s : Q4) : entS ![0, 0, 0, 0] s = rhsS ![0, 0, 0, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_1 (s : Q4) : entR ![0, 0, 0, 1] s = rhsR ![0, 0, 0, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_1 (s : Q4) : entS ![0, 0, 0, 1] s = rhsS ![0, 0, 0, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_2 (s : Q4) : entR ![0, 0, 1, 0] s = rhsR ![0, 0, 1, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_2 (s : Q4) : entS ![0, 0, 1, 0] s = rhsS ![0, 0, 1, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_3 (s : Q4) : entR ![0, 0, 1, 1] s = rhsR ![0, 0, 1, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_3 (s : Q4) : entS ![0, 0, 1, 1] s = rhsS ![0, 0, 1, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_4 (s : Q4) : entR ![0, 1, 0, 0] s = rhsR ![0, 1, 0, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_4 (s : Q4) : entS ![0, 1, 0, 0] s = rhsS ![0, 1, 0, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_5 (s : Q4) : entR ![0, 1, 0, 1] s = rhsR ![0, 1, 0, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_5 (s : Q4) : entS ![0, 1, 0, 1] s = rhsS ![0, 1, 0, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_6 (s : Q4) : entR ![0, 1, 1, 0] s = rhsR ![0, 1, 1, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_6 (s : Q4) : entS ![0, 1, 1, 0] s = rhsS ![0, 1, 1, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_7 (s : Q4) : entR ![0, 1, 1, 1] s = rhsR ![0, 1, 1, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_7 (s : Q4) : entS ![0, 1, 1, 1] s = rhsS ![0, 1, 1, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_8 (s : Q4) : entR ![1, 0, 0, 0] s = rhsR ![1, 0, 0, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_8 (s : Q4) : entS ![1, 0, 0, 0] s = rhsS ![1, 0, 0, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_9 (s : Q4) : entR ![1, 0, 0, 1] s = rhsR ![1, 0, 0, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_9 (s : Q4) : entS ![1, 0, 0, 1] s = rhsS ![1, 0, 0, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_10 (s : Q4) : entR ![1, 0, 1, 0] s = rhsR ![1, 0, 1, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_10 (s : Q4) : entS ![1, 0, 1, 0] s = rhsS ![1, 0, 1, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_11 (s : Q4) : entR ![1, 0, 1, 1] s = rhsR ![1, 0, 1, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_11 (s : Q4) : entS ![1, 0, 1, 1] s = rhsS ![1, 0, 1, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_12 (s : Q4) : entR ![1, 1, 0, 0] s = rhsR ![1, 1, 0, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_12 (s : Q4) : entS ![1, 1, 0, 0] s = rhsS ![1, 1, 0, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_13 (s : Q4) : entR ![1, 1, 0, 1] s = rhsR ![1, 1, 0, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_13 (s : Q4) : entS ![1, 1, 0, 1] s = rhsS ![1, 1, 0, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_14 (s : Q4) : entR ![1, 1, 1, 0] s = rhsR ![1, 1, 1, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_14 (s : Q4) : entS ![1, 1, 1, 0] s = rhsS ![1, 1, 1, 0] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entR_15 (s : Q4) : entR ![1, 1, 1, 1] s = rhsR ![1, 1, 1, 1] s := by
  revert s; decide +kernel

set_option maxRecDepth 100000 in
theorem entS_15 (s : Q4) : entS ![1, 1, 1, 1] s = rhsS ![1, 1, 1, 1] s := by
  revert s; decide +kernel

theorem q4_eq (t : Q4) : t = ![t 0, t 1, t 2, t 3] := by
  funext i; fin_cases i <;> rfl

theorem entR_eq (t s : Q4) : entR t s = rhsR t s := by
  rw [q4_eq t]
  rcases F2.eq_zero_or_eq_one (t 0) with h0 | h0 <;> rcases F2.eq_zero_or_eq_one (t 1) with h1 | h1
    <;>
    rcases F2.eq_zero_or_eq_one (t 2) with h2 | h2 <;> rcases F2.eq_zero_or_eq_one (t 3) with h3 |
      h3 <;>
    rw [h0, h1, h2, h3]
  · exact entR_0 s
  · exact entR_1 s
  · exact entR_2 s
  · exact entR_3 s
  · exact entR_4 s
  · exact entR_5 s
  · exact entR_6 s
  · exact entR_7 s
  · exact entR_8 s
  · exact entR_9 s
  · exact entR_10 s
  · exact entR_11 s
  · exact entR_12 s
  · exact entR_13 s
  · exact entR_14 s
  · exact entR_15 s

theorem entS_eq (t s : Q4) : entS t s = rhsS t s := by
  rw [q4_eq t]
  rcases F2.eq_zero_or_eq_one (t 0) with h0 | h0 <;> rcases F2.eq_zero_or_eq_one (t 1) with h1 | h1
    <;>
    rcases F2.eq_zero_or_eq_one (t 2) with h2 | h2 <;> rcases F2.eq_zero_or_eq_one (t 3) with h3 |
      h3 <;>
    rw [h0, h1, h2, h3]
  · exact entS_0 s
  · exact entS_1 s
  · exact entS_2 s
  · exact entS_3 s
  · exact entS_4 s
  · exact entS_5 s
  · exact entS_6 s
  · exact entS_7 s
  · exact entS_8 s
  · exact entS_9 s
  · exact entS_10 s
  · exact entS_11 s
  · exact entS_12 s
  · exact entS_13 s
  · exact entS_14 s
  · exact entS_15 s

/-- The rational part of the decomposition of `J_{p*}`. -/
theorem upperR : (∑ k, ∑ g, Rw k • prodZ (baseCut k) (tabA k g) (tabB k g)) =
    (2112 : ℤ) • PsiZ - (1536 : ℤ) • (DZ 2 PsiZ + DZ 3 PsiZ) +
      (1408 : ℤ) • DZ 2 (DZ 3 PsiZ) := by
  refine Matrix.ext fun t s => ?_
  have h := entR_eq t s
  simp only [entR, rhsR] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
  simp only [zsmul_eq_mul]
  push_cast
  exact h

/-- The `√6` part of the decomposition of `J_{p*}`. -/
theorem upperS : (∑ k, ∑ g, Sw k • prodZ (baseCut k) (tabA k g) (tabB k g)) =
    (-768 : ℤ) • PsiZ + (704 : ℤ) • (DZ 2 PsiZ + DZ 3 PsiZ) -
      (512 : ℤ) • DZ 2 (DZ 3 PsiZ) := by
  refine Matrix.ext fun t s => ?_
  have h := entS_eq t s
  simp only [entS, rhsS] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
  simp only [zsmul_eq_mul]
  push_cast
  exact h

/-- The squared norm of a Gaussian-integer vector. -/
def normZ (a : Q2 → GaussianInt) : ℤ := ∑ y, ((a y).re ^ 2 + (a y).im ^ 2)

set_option maxRecDepth 100000 in
theorem normZ_tab (k : Fin 10) (g : Fin 16) :
    normZ (tabA k g) * normZ (tabB k g) = baseN k := by
  revert k g; decide +kernel

set_option maxRecDepth 100000 in
theorem normZ_tabA_pos (k : Fin 10) (g : Fin 16) : 0 < normZ (tabA k g) := by
  revert k g; decide +kernel

set_option maxRecDepth 100000 in
theorem normZ_tabB_pos (k : Fin 10) (g : Fin 16) : 0 < normZ (tabB k g) := by
  revert k g; decide +kernel

theorem sum_baseN_Rw : ∑ k, baseN k * Rw k = 400 := by decide

theorem sum_baseN_Sw : ∑ k, baseN k * Sw k = 0 := by decide

/-- The complex vector of a Gaussian-integer vector. -/
noncomputable def cvec (a : Q2 → GaussianInt) : Q2 → ℂ := fun y => GaussianInt.toComplex (a y)

/-- The normalized pure state of a Gaussian-integer vector. -/
noncomputable def dens (a : Q2 → GaussianInt) : Matrix Q2 Q2 ℂ :=
  (((normZ a : ℝ)⁻¹ : ℝ) : ℂ) • vecMulVec (cvec a) (star (cvec a))

theorem toComplex_mul_star (z : GaussianInt) :
    GaussianInt.toComplex z * star (GaussianInt.toComplex z) = ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℂ) := by
  rw [GaussianInt.toComplex_def]
  apply Complex.ext <;> simp [sq]
  ring

theorem isDensity_dens {a : Q2 → GaussianInt} (ha : 0 < normZ a) : IsDensity (dens a) := by
  have hn : (0 : ℝ) < normZ a := by exact_mod_cast ha
  refine ⟨(posSemidef_vecMulVec_self_star _).smul ?_, ?_⟩
  · exact_mod_cast (inv_pos.2 hn).le
  · rw [dens, trace_smul, trace_vecMulVec]
    simp only [cvec, dotProduct, Pi.star_apply, toComplex_mul_star, smul_eq_mul]
    rw [← Int.cast_sum, ← normZ]
    push_cast
    field_simp

theorem castM_prodZ (c : Fin 3) {a b : Q2 → GaussianInt} (ha : 0 < normZ a) (hb : 0 < normZ b) :
    castM (prodZ c a b) = ((normZ a * normZ b : ℤ) : ℝ) • prodCut c (dens a) (dens b) := by
  have ha' : (normZ a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (normZ b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  ext t s
  simp only [castM_apply, prodZ, prodCut, dens, cvec, Matrix.of_apply, Matrix.smul_apply,
    vecMulVec_apply, Pi.star_apply, map_mul, toComplex_cj, smul_eq_mul, Complex.real_smul]
  push_cast
  field_simp

theorem mem_products {c : Fin 3} {a b : Q2 → GaussianInt} (ha : 0 < normZ a) (hb : 0 < normZ b) :
    prodCut c (dens a) (dens b) ∈ products :=
  ⟨c, _, _, isDensity_dens ha, isDensity_dens hb, rfl⟩

/-- The threshold `p* = (8 - 2√6)/5`. -/
noncomputable def pStar : ℝ := (8 - 2 * Real.sqrt 6) / 5

theorem sqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

theorem sqrt6_bounds : 12 / 5 < Real.sqrt 6 ∧ Real.sqrt 6 < 5 / 2 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem weight_nonneg (k : Fin 10) : 0 ≤ (Rw k : ℝ) + Sw k * Real.sqrt 6 := by
  obtain ⟨h1, h2⟩ := sqrt6_bounds
  fin_cases k <;> simp [Rw, Sw] <;> linarith

theorem castM_zsmul_sum (r : Fin 10 → ℤ) :
    castM (∑ k, ∑ g, r k • prodZ (baseCut k) (tabA k g) (tabB k g)) =
      ∑ k, ∑ g, ((r k : ℝ)) • castM (prodZ (baseCut k) (tabA k g) (tabB k g)) := by
  simp only [map_sum, map_zsmul, Int.cast_smul_eq_zsmul]

theorem pStar_coeffs : (1 - pStar) ^ 2 / 4 = 2112 / 6400 - 768 / 6400 * Real.sqrt 6 ∧
    pStar * (1 - pStar) / 8 = -1536 / 6400 + 704 / 6400 * Real.sqrt 6 ∧
    pStar ^ 2 / 16 = 1408 / 6400 - 512 / 6400 * Real.sqrt 6 := by
  have h := sqrt6_sq
  unfold pStar
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (1 / 25 : ℝ) * h
  · linear_combination (-1 / 50 : ℝ) * h
  · linear_combination (1 / 100 : ℝ) * h

/-- **`J_{p*}` is bi-entangling.** -/
theorem noisyChoi_pStar_mem : noisyChoi pStar ∈ BiEnt := by
  set w : Fin 10 → ℝ := fun k => ((Rw k : ℝ) + Sw k * Real.sqrt 6) * baseN k / 6400
  have hterm : ∀ k g, (w k : ℝ) • prodCut (baseCut k) (dens (tabA k g)) (dens (tabB k g)) =
      (1 / 6400 : ℝ) • ((Rw k : ℝ) • castM (prodZ (baseCut k) (tabA k g) (tabB k g))) +
        (Real.sqrt 6 / 6400 : ℝ) • ((Sw k : ℝ) • castM (prodZ (baseCut k) (tabA k g)
          (tabB k g))) := by
    intro k g
    rw [castM_prodZ _ (normZ_tabA_pos k g) (normZ_tabB_pos k g), normZ_tab, smul_smul,
      smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [w]; ring
  have hJ : noisyChoi pStar = (1 / 6400 : ℝ) • castM (∑ k, ∑ g, Rw k • prodZ (baseCut k)
      (tabA k g) (tabB k g)) + (Real.sqrt 6 / 6400 : ℝ) • castM (∑ k, ∑ g, Sw k •
        prodZ (baseCut k) (tabA k g) (tabB k g)) := by
    rw [upperR, upperS, noisyChoi_eq, pStar_coeffs.1, pStar_coeffs.2.1, pStar_coeffs.2.2]
    simp only [map_add, map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    module
  have key : noisyChoi pStar = ∑ k, ∑ g, w k • prodCut (baseCut k) (dens (tabA k g))
      (dens (tabB k g)) := by
    rw [hJ, castM_zsmul_sum, castM_zsmul_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => (hterm k g).symm
  rw [key, ← Finset.sum_product']
  refine (convex_convexHull ℝ _).sum_mem (fun x _ => ?_) ?_ (fun x _ =>
    subset_convexHull ℝ _ (mem_products (normZ_tabA_pos x.1 x.2) (normZ_tabB_pos x.1 x.2)))
  · have h1 := weight_nonneg x.1
    have h2 : (0 : ℝ) < baseN x.1 := by
      have : ∀ k, 0 < baseN k := by decide
      exact_mod_cast this x.1
    simp only [w]; positivity
  · rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w]
    have hR : (∑ k, (baseN k : ℝ) * Rw k) = 400 := by exact_mod_cast sum_baseN_Rw
    have hS : (∑ k, (baseN k : ℝ) * Sw k) = 0 := by exact_mod_cast sum_baseN_Sw
    rw [← Finset.mul_sum]
    have : ∑ k, ((Rw k : ℝ) + Sw k * Real.sqrt 6) * baseN k / 6400 =
        (∑ k, (baseN k : ℝ) * Rw k) / 6400 + Real.sqrt 6 * (∑ k, (baseN k : ℝ) * Sw k) / 6400 := by
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, hR, hS]; norm_num

/-! ### The central terms and the fully depolarized state -/

/-- Weights of the decomposition of the central terms. -/
def wc : Fin 8 → ℤ := ![4, 4, 4, 4, 1, 1, 1, 1]

set_option maxRecDepth 100000 in
/-- **The central terms are separable** (Virmani, Huelga and Plenio, eq. (19)–(21)). -/
theorem central : ∑ i, wc i • prodZ 0 (cenA i) (cenB i) = (4 : ℤ) • (DZ 2 PsiZ + DZ 3 PsiZ) := by
  decide +kernel

/-- The squared norms of the products of the central decomposition. -/
def cenN : Fin 8 → ℤ := ![2, 2, 2, 2, 8, 8, 8, 8]

theorem normZ_cen (i : Fin 8) :
    normZ (cenA i) * normZ (cenB i) = cenN i ∧ 0 < normZ (cenA i) ∧ 0 < normZ (cenB i) := by
  revert i; decide +kernel

/-- Half the sum of the central terms, `(D ⊗ I)U + (I ⊗ D)U` over two. -/
noncomputable def Mc : M4 := (1 / 16 : ℝ) • castM (DZ 2 PsiZ + DZ 3 PsiZ)

/-- The fully depolarized state `(D ⊗ D)U`. -/
noncomputable def Cc : M4 := (1 / 16 : ℝ) • castM (DZ 2 (DZ 3 PsiZ))

theorem Mc_mem : Mc ∈ BiEnt := by
  have hn := fun i => normZ_cen i
  have hterm : ∀ i, ((wc i : ℝ) / 64) • castM (prodZ 0 (cenA i) (cenB i)) =
      (1 / 8 : ℝ) • prodCut 0 (dens (cenA i)) (dens (cenB i)) := by
    intro i
    rw [castM_prodZ _ (hn i).2.1 (hn i).2.2, smul_smul, (hn i).1]
    congr 1
    fin_cases i <;> norm_num [wc, cenN]
  have e : Mc = ∑ i, (1 / 8 : ℝ) • prodCut 0 (dens (cenA i)) (dens (cenB i)) := by
    rw [Mc, show (1 / 16 : ℝ) • castM (DZ 2 PsiZ + DZ 3 PsiZ) =
      (1 / 64 : ℝ) • castM ((4 : ℤ) • (DZ 2 PsiZ + DZ 3 PsiZ)) by
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]; norm_num, ← central]
    simp only [map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hterm i]; congr 1; ring
  rw [e]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) (by simp) (fun i _ =>
    subset_convexHull ℝ _ (mem_products (hn i).2.1 (hn i).2.2))

set_option maxRecDepth 100000 in
theorem side_eq_iff (t s : Q4) :
    t = s ↔ side (cutX 0) t = side (cutX 0) s ∧ side (cutY 0) t = side (cutY 0) s := by
  revert t s; decide +kernel

theorem Cc_mem : Cc ∈ BiEnt := by
  have hd : IsDensity ((1 / 4 : ℂ) • (1 : Matrix Q2 Q2 ℂ)) := by
    refine ⟨PosSemidef.one.smul (by rw [Complex.nonneg_iff]; norm_num), ?_⟩
    rw [trace_smul, trace_one]; simp
  have e : Cc = prodCut 0 ((1 / 4 : ℂ) • 1) ((1 / 4 : ℂ) • 1) := by
    rw [Cc, DZ_DZ_PsiZ, map_one]
    ext t s
    simp only [Matrix.smul_apply, prodCut, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
      Complex.real_smul, side_eq_iff t s]
    split_ifs <;> simp_all
    norm_num
  rw [e]
  exact subset_convexHull ℝ _ ⟨0, _, _, hd, hd, rfl⟩

/-! ### The threshold -/

theorem pStar_lt_one : pStar < 1 := by
  have := sqrt6_bounds; unfold pStar; linarith

theorem pStar_pos : 0 < pStar := by
  have := sqrt6_bounds; unfold pStar; linarith

/-- **Above the threshold the noisy CNOT is bi-entangling.** -/
theorem noisyChoi_mem_of_le {p : ℝ} (hp : pStar ≤ p) (hp1 : p ≤ 1) : noisyChoi p ∈ BiEnt := by
  have hx : 0 < 1 - pStar := by linarith [pStar_lt_one]
  have h0 := pStar_pos
  set l := (1 - p) ^ 2 / (1 - pStar) ^ 2
  set m := 2 * (1 - p) * (p - pStar) / (1 - pStar)
  set n := (p - pStar) * (p + pStar - 2 * p * pStar) / (1 - pStar) ^ 2
  have e : noisyChoi p = l • noisyChoi pStar + m • Mc + n • Cc := by
    rw [noisyChoi_eq, noisyChoi_eq, Mc, Cc]
    have c1 : (1 - p) ^ 2 / 4 = l * ((1 - pStar) ^ 2 / 4) := by
      simp only [l]; field_simp
    have c2 : p * (1 - p) / 8 = l * (pStar * (1 - pStar) / 8) + m * (1 / 16) := by
      simp only [l, m]; field_simp; ring
    have c3 : p ^ 2 / 16 = l * (pStar ^ 2 / 16) + n * (1 / 16) := by
      simp only [l, n]; field_simp; ring
    rw [c1, c2, c3]
    module
  have hl : 0 ≤ l := by positivity
  have hm : 0 ≤ m := by
    have : 0 ≤ 1 - p := by linarith
    have : 0 ≤ p - pStar := by linarith
    positivity
  have hn : 0 ≤ n := by
    have : 0 ≤ p - pStar := by linarith
    have : 0 ≤ p + pStar - 2 * p * pStar := by nlinarith
    positivity
  have hsum : l + m + n = 1 := by
    simp only [l, m, n]; field_simp; ring
  rw [e]
  have hc := convex_convexHull ℝ products
  have hmem := hc.sum_mem (t := Finset.univ) (w := ![l, m, n]) (z := ![noisyChoi pStar, Mc, Cc])
    (fun i _ => by fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hsum])
    (fun i _ => by
      fin_cases i
      · exact noisyChoi_pStar_mem
      · exact Mc_mem
      · exact Cc_mem)
  change _ ∈ convexHull ℝ products
  simpa [Fin.sum_univ_three] using hmem

/-- **Below the threshold the noisy CNOT is not bi-entangling.** -/
theorem not_mem_of_lt {p : ℝ} (hp : p < pStar) : noisyChoi p ∉ BiEnt := by
  intro h
  have hL := Lfun_nonneg_of_mem h
  rw [Lfun_noisyChoi] at hL
  have h6 := sqrt6_sq
  have hb := sqrt6_bounds
  have key : 5 * p ^ 2 - 16 * p + 8 = 5 * (pStar - p) * ((8 + 2 * Real.sqrt 6) / 5 - p) := by
    unfold pStar; linear_combination (4 / 5 : ℝ) * h6
  have h1 : 0 < pStar - p := by linarith
  have h2 : 0 < (8 + 2 * Real.sqrt 6) / 5 - p := by
    have := pStar_lt_one; unfold pStar at hp this; linarith
  have : 0 < 5 * p ^ 2 - 16 * p + 8 := by rw [key]; positivity
  linarith

/-- **The bi-entangling threshold of the noisy CNOT** (the optimization left open by Virmani,
Huelga and Plenio, arXiv:quant-ph/0408076, Section III (c)): for every noise level `p ≤ 1`, in
particular every `p ∈ [0, 1]`, the Jamiołkowski state of the noisy CNOT (17) is bi-entangling in
the sense of their eq. (2) exactly when `p ≥ (8 - 2√6)/5 ≈ 0.6202`. They show `p ≥ 2/3` is
enough. Bi-entangling is their sufficient condition for classical simulability; nothing is
claimed here about classical simulability below the threshold. -/
theorem noisyChoi_mem_biEnt_iff {p : ℝ} (hp1 : p ≤ 1) :
    noisyChoi p ∈ BiEnt ↔ (8 - 2 * Real.sqrt 6) / 5 ≤ p := by
  change _ ↔ pStar ≤ p
  constructor
  · intro h
    by_contra hlt
    exact not_mem_of_lt (not_le.1 hlt) h
  · intro h
    exact noisyChoi_mem_of_le h hp1

end BiEntanglingCNOT

end Clifford
