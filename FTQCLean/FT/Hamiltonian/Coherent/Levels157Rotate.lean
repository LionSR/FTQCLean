/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Basis
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157CompleteAux
import FTQCLean.FT.MeasurementFree.Deferral
import FTQCLean.FT.Tower.Coherent.QubitBathOps

/-!
# Lemma 15.7 iterated: Hadamard transforms of cells and of qubits

Auxiliary identities for `FTQCLean.FT.Hamiltonian.Coherent.Levels157Unprep`: the Hadamard gate on a
set of qubits, the Hadamard transform of the cell of one location, how they pass through the
locations of a program, and what they do to the operators of a preparation.

## Main definitions

* `QHam.rotK A`: the Hadamard gate on every qubit of `A`.
* `QHam.cellV c l`: the Hadamard transform of the cell `l` (if `c`), and `QHam.mixC`, its effect
  on the operators of the location `l`.
* `QHam.ZeroOff T`: the vectors supported on the configurations that are `0` outside `T`.

## Main statements

* `QHam.cellV_slotC_self`, `QHam.cellV_slotC_of_ne`: the transform of a cell and the locations.
* `QHam.mixC_pkrS`: a Hadamard gate before a preparation is a transform of its cell.
* `QHam.pkr_xz_mulVec_of_zeroOff`: the preparation of `|0⟩` on a clear qubit does nothing.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.67).
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower MFU

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-! ### Hadamard gates on a set of qubits -/

/-- The Hadamard gate on every qubit of `A`. -/
noncomputable def rotK (A : Finset Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.piKron fun q => if q ∈ A then Qubit.hadamard else 1

theorem rotK_empty : rotK (∅ : Finset Q) = 1 := by
  simp [rotK]

theorem rotK_insert {A : Finset Q} {q : Q} (hq : q ∉ A) :
    rotK (insert q A) = Clifford.hadamard q * rotK A := by
  rw [rotK, rotK, Clifford.hadamard, Qubit.onSite, Matrix.piKron_mul]
  congr 1
  funext i
  by_cases h : i = q
  · subst h
    simp [hq]
  · simp [h]

theorem rotK_erase {A : Finset Q} {q : Q} (hq : q ∈ A) :
    rotK A = Clifford.hadamard q * rotK (A.erase q) := by
  rw [← rotK_insert (notMem_erase q A), insert_erase hq]

theorem isLocalMat_rotK (A : Finset Q) : IsLocalMat A (rotK A) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [rotK_empty]
    exact isLocalMat_one _
  | insert q A hq ih =>
    rw [rotK_insert hq]
    exact ((isLocalMat_onSite q _).mono (by simp)).mul (ih.mono (subset_insert q A))

theorem rotK_conjTranspose_mul_self (A : Finset Q) : (rotK A)ᴴ * rotK A = 1 := by
  induction A using Finset.induction_on with
  | empty => rw [rotK_empty, conjTranspose_one, Matrix.one_mul]
  | insert q A hq ih =>
    have h := Matrix.mem_unitaryGroup_iff'.mp (Clifford.hadamard_mem_unitaryGroup q)
    rw [star_eq_conjTranspose] at h
    rw [rotK_insert hq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (rotK A), h,
      Matrix.one_mul, ih]

/-! ### Transforms of cells and operators on qubits -/

/-- The entry `(-1)^(b c) / √2` of the Hadamard matrix, on record bits. -/
noncomputable def had2 (b c : Bool) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * if c && b then -1 else 1

/-- The operators of a location after a Hadamard transform of its cell (`c = true`). -/
noncomputable def mixC (c : Bool) (N : Bool → Matrix (Q → F2) (Q → F2) ℂ) (b : Bool) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  if c then ∑ a, had2 b a • N a else N b

/-- The Hadamard transform of the cell `l`, or nothing. -/
noncomputable def cellV (c : Bool) (l : L) : (Cfg L Q → ℂ) →ₗ[ℂ] (Cfg L Q → ℂ) :=
  cellHad (if c then {l} else ∅)

omit [Fintype Q] [DecidableEq Q] in
theorem cellV_false (l : L) : cellV (Q := Q) false l = LinearMap.id := by
  refine LinearMap.ext fun ξ => funext fun p => ?_
  rw [cellV, cellHad_apply]
  simp only [Bool.false_eq_true, ite_false, card_empty, pow_zero, one_mul, notMem_empty,
    not_false_eq_true, forall_const, cellSign, prod_empty, LinearMap.id_apply]
  rw [sum_eq_single p.1 (fun s _ hs => ite_eq_right fun h => hs (funext h))
    (fun h => absurd (mem_univ _) h)]
  simp

omit [Fintype Q] [DecidableEq Q] in
theorem cellV_true_apply (l : L) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    cellV true l ξ p = ∑ a, had2 (p.1 l) a * ξ (Function.update p.1 l a, p.2) := by
  rw [cellV, cellHad_apply]
  simp only [ite_true, card_singleton, pow_one, cellSign, prod_singleton, mem_singleton]
  have key : ∀ s : L → Bool, (if ∀ l', l' ≠ l → s l' = p.1 l' then
      (if (s l && p.1 l) = true then (-1 : ℂ) else 1) * ξ (s, p.2) else 0) =
      ∑ a, if s = Function.update p.1 l a then
        (if (a && p.1 l) = true then (-1 : ℂ) else 1) * ξ (Function.update p.1 l a, p.2)
          else 0 := by
    intro s
    by_cases hs : ∀ l', l' ≠ l → s l' = p.1 l'
    · have hs' : s = Function.update p.1 l (s l) := by
        funext l'
        by_cases h : l' = l
        · subst h
          simp
        · rw [Function.update_of_ne h, hs l' h]
      rw [ite_eq_left hs, sum_eq_single (s l)]
      · rw [ite_eq_left hs', ← hs']
      · intro a _ ha
        refine ite_eq_right fun h => ha ?_
        rw [h, Function.update_self]
      · exact fun h => absurd (mem_univ _) h
    · rw [ite_eq_right hs, eq_comm]
      refine sum_eq_zero fun a _ => ite_eq_right fun h => hs fun l' hl' => ?_
      rw [h, Function.update_of_ne hl']
  rw [sum_congr rfl fun s _ => key s, sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_eq', ite_eq_left (mem_univ _), had2, mul_assoc]

/-- **The transform of the cell of a location** transforms the operators of the location. -/
theorem cellV_slotC_self (c : Bool) (l : L) (N : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (ξ : Cfg L Q → ℂ) : cellV c l (slotC l N ξ) = slotC l (mixC c N) ξ := by
  cases c
  · rw [cellV_false]
    rfl
  · funext p
    rw [cellV_true_apply]
    simp only [slotC, Function.update_self, Function.update_idem, mixC, ite_true, mul_sum,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
    ring

/-- The transform of a cell commutes with the other locations. -/
theorem cellV_slotC_of_ne (c : Bool) {l l' : L} (h : l' ≠ l)
    (N : Bool → Matrix (Q → F2) (Q → F2) ℂ) (ξ : Cfg L Q → ℂ) :
    cellV c l (slotC l' N ξ) = slotC l' N (cellV c l ξ) := by
  cases c
  · rw [cellV_false]
    rfl
  · funext p
    rw [cellV_true_apply]
    simp only [slotC, cellV_true_apply, Function.update_of_ne h, Function.update_of_ne h.symm,
      mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun a _ => ?_
    rw [Function.update_comm h.symm]
    ring

/-- The transform of a cell commutes with a program that does not write it. -/
theorem cellV_foldl (c : Bool) (l : L) (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ (P : List (L × Op Q)) (_ : l ∉ P.map Prod.fst) (ξ : Cfg L Q → ℂ),
      cellV c l (P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) ξ) =
        P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) (cellV c l ξ)
  | [], _, _ => rfl
  | x :: P, h, ξ => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, List.foldl_cons, cellV_foldl c l M P h.2,
      cellV_slotC_of_ne c (Ne.symm h.1)]

/-- An operator on the qubits which is a unitary matrix preserves the inner product. -/
theorem qopL_inner {K : Matrix (Q → F2) (Q → F2) ℂ} (hK : Kᴴ * K = 1) (ξ ξ' : Cfg L Q → ℂ) :
    ∑ p, star (qopL K ξ p) * qopL K ξ' p = ∑ p, star (ξ p) * ξ' p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  have h : star (K *ᵥ fun y => ξ (s, y)) ⬝ᵥ (K *ᵥ fun y => ξ' (s, y)) =
      star (fun y => ξ (s, y)) ⬝ᵥ fun y => ξ' (s, y) := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hK, vecMul_one]
  exact h

omit [DecidableEq L] in
/-- An operator on the qubits keeps the register. -/
theorem qopL_single_ne_zero {K : Matrix (Q → F2) (Q → F2) ℂ} {p p' : Cfg L Q}
    (h : qopL K (Pi.single p 1) p' ≠ 0) : p'.1 = p.1 := by
  by_contra hne
  refine h ?_
  rw [qopL_apply]
  have e : (fun y => (Pi.single p 1 : Cfg L Q → ℂ) (p'.1, y)) = 0 := by
    funext y
    have hq : ((p'.1, y) : Cfg L Q) ≠ p := by
      rintro rfl
      exact hne rfl
    exact Pi.single_eq_of_ne hq 1
  rw [e, mulVec_zero, Pi.zero_apply]

/-! ### Vectors that vanish unless the untouched qubits are clear -/

/-- The amplitudes vanish unless the qubits outside `T` are `0`. -/
def ZeroOff (T : Finset Q) (φ : (Q → F2) → ℂ) : Prop :=
  ∀ y, φ y ≠ 0 → ∀ q ∉ T, y q = 0

/-- An operator on qubits of `T` keeps the qubits outside `T` clear. -/
theorem ZeroOff.mulVec {T : Finset Q} {φ : (Q → F2) → ℂ} (h : ZeroOff T φ)
    {N : Matrix (Q → F2) (Q → F2) ℂ} (hN : IsLocalMat T N) : ZeroOff T (N *ᵥ φ) := by
  intro x hx q hq
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  have h1 : x q = y q := by
    by_contra hne
    exact left_ne_zero_of_mul hy (hN.1 x y ⟨q, hq, hne⟩)
  rw [h1]
  exact h y (right_ne_zero_of_mul hy) q hq

omit [Fintype Q] [DecidableEq Q] in
theorem ZeroOff.mono {T T' : Finset Q} {φ : (Q → F2) → ℂ} (h : ZeroOff T φ) (hT : T ⊆ T') :
    ZeroOff T' φ :=
  fun y hy q hq => h y hy q fun h' => hq (hT h')

/-- `Z` on a clear qubit does nothing. -/
theorem zq_mulVec_of_zeroOff {T : Finset Q} {φ : (Q → F2) → ℂ} (h : ZeroOff T φ) {q : Q}
    (hq : q ∉ T) : zq q *ᵥ φ = φ := by
  funext x
  rw [mulVec, dotProduct, sum_eq_single x]
  · change pmat 0 (Pi.single q 1) x x * φ x = φ x
    rw [pmat_apply, add_zero, ite_eq_left rfl, single_dotProduct, one_mul]
    by_cases hx : φ x = 0
    · rw [hx, mul_zero]
    · rw [h x hx q hq, F2.sign_zero, one_mul]
  · intro y _ hy
    change pmat 0 (Pi.single q 1) x y * φ y = 0
    rw [pmat_apply, add_zero, ite_eq_right (Ne.symm hy), zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- The preparation of `|0⟩` on a clear qubit records `0` and does nothing. -/
theorem pkr_xz_mulVec_of_zeroOff {T : Finset Q} {φ : (Q → F2) → ℂ} (h : ZeroOff T φ) {q : Q}
    (hq : q ∉ T) (b : Bool) :
    pkr (xq q) (zq q) b *ᵥ φ = (if b then (0 : Matrix (Q → F2) (Q → F2) ℂ) else 1) *ᵥ φ := by
  have hz := zq_mulVec_of_zeroOff h hq
  have hp : ∀ c : F2, prj (zq q) c *ᵥ φ = ((1 / 2 : ℂ) * (1 + F2.sign ℂ c)) • φ := by
    intro c
    rw [prj, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, hz]
    module
  cases b
  · simp only [pkr, mpow, Bool.false_eq_true, ite_false, Matrix.one_mul, F2.ofBool_false,
      one_mulVec]
    rw [hp, F2.sign_zero]
    norm_num
  · simp only [pkr, ite_true, F2.ofBool_true, zero_mulVec]
    rw [← mulVec_mulVec, hp, F2.sign_one]
    simp

/-! ### The Hadamard gate and the operators of a preparation -/

theorem hadamard_mul_xq (q : Q) : Clifford.hadamard q * xq q = zq q * Clifford.hadamard q := by
  have h := hadamard_mul_pmat_single q 1 0
  rw [Pi.single_zero] at h
  rw [h, mul_zero, F2.sign_zero, one_smul]

theorem hadamard_mul_zq (q : Q) : Clifford.hadamard q * zq q = xq q * Clifford.hadamard q := by
  have h := hadamard_mul_pmat_single q 0 1
  rw [Pi.single_zero] at h
  rw [h, zero_mul, F2.sign_zero, one_smul]

/-- **A preparation of a rotated qubit**: a Hadamard gate before the preparation is a Hadamard
transform of its cell, `K_b H = ∑_c (-1)^(b c) K_c / √2`. -/
theorem mixC_pkrS (t : Bool) (q : Q) (b : Bool) :
    mixC true (pkrS t q) b = pkrS t q b * Clifford.hadamard q := by
  have key : ∀ F G : Matrix (Q → F2) (Q → F2) ℂ, F * F = 1 → G * G = 1 → F * G = -(G * F) →
      (∑ a, had2 b a • pkr F G a) =
        pkr F G b * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (F + G)) := by
    intro F G hF hG hFG
    rw [Matrix.mul_smul, Matrix.mul_add, pkr_mul_flip hF hFG, pkr_mul_meas hG, Fintype.sum_bool]
    cases b
    · simp [had2]
    · simp [had2, show (true + true : Bool) = false from rfl]
      module
  simp only [mixC, ite_true]
  rw [hadamard_eq_smul]
  cases t
  · exact (key (zq q) (xq q) (pmatZ_mul_self q) (pmatX_mul_self q) (zq_mul_xq q)).trans
      (by rw [add_comm (zq q)]; rfl)
  · exact key (xq q) (zq q) (pmatX_mul_self q) (pmatZ_mul_self q) (xq_mul_zq q)

/-- The Hadamard gate turns the preparation of `|+⟩` into the preparation of `|0⟩`. -/
theorem hadamard_mul_pkr_mul (q : Q) (b : Bool) :
    Clifford.hadamard q * (pkr (zq q) (xq q) b * Clifford.hadamard q) =
      pkr (xq q) (zq q) b := by
  have hHH := Clifford.hadamard_mul_self q
  have hp : ∀ c, Clifford.hadamard q * prj (xq q) c = prj (zq q) c * Clifford.hadamard q := by
    intro c
    simp only [prj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
      Matrix.add_mul, Matrix.one_mul, hadamard_mul_xq]
  have hm : Clifford.hadamard q * mpow (zq q) b = mpow (xq q) b * Clifford.hadamard q := by
    cases b
    · simp [mpow]
    · simp [mpow, hadamard_mul_zq]
  rw [pkr, pkr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hm, Matrix.mul_assoc _ _ (prj _ _), hp,
    Matrix.mul_assoc, Matrix.mul_assoc, hHH, Matrix.mul_one]

end QHam
