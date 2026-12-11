/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GateTeleportation
import FTQCLean.Stabilizer.Hilbert.CodeSpace

/-!
# Gate teleportation for the Clifford hierarchy and Clifford-eigenstate preparation

This file proves the exact Hilbert-space identities behind Gottesman's Sections 13.2–13.4.

## Gate teleportation (Protocol 13.1)

A register `n` (any finite type of basis states, for qubits `ι → F2`) is teleported through an
unnormalized Bell pair `|Φ⟩ = ∑_x |x⟩|x⟩` on which Bob has already applied a gate `U`. The Bell
basis of the pair `(data, Alice's half)` is `(A ⊗ I) |Φ⟩`, whose amplitude at `(x, y)` is the
matrix entry `A x y` (`bellVec A`); for the Pauli operators `A = X^a Z^b` these vectors form an
orthogonal basis of squared norm `2^n` (`star_bellVec_xz_dotProduct`,
`sum_vecMulVec_bellVec_xz`), so the projectors `2^{-n} |β_P⟩⟨β_P|` are the Bell measurement.
Projecting `|ψ⟩ ⊗ (I ⊗ U)|Φ⟩` onto `β_A` leaves Bob with `U A† |ψ⟩` (`bellProj_joint`), so the
correction `U A U†` restores `U |ψ⟩` exactly (`gate_teleportation`). Every outcome has probability
`4^{-n}` (`gate_teleportation_prob`, `gate_teleportation_prob_qubits`). If `U ∈ C_{k+2}` then
every correction `U P U†` lies in `C_{k+1}`; in particular gates of `C_3` need only Clifford
corrections and Clifford gates only Pauli corrections (`teleportCorr_mem_hierarchy`,
`teleportCorr_mem_clifford`, `teleportCorr_mem_hierarchy_one`).

## One-bit and compressed teleportation (Section 13.3, Figures 13.6 and 13.7)

On `n` qubits at once (transversally), with data register `A` and ancilla register `B`:

* Figure 13.6a: `|ψ⟩|+⟩^{⊗n}`, `CNOT` controlled by `B`, `Z` measurement of `A` with outcome `m`;
  Bob holds `2^{-n/2} X^m |ψ⟩` and the correction is `X^m` (`oneBit_teleportation_plus`).
* Figure 13.6b: `|ψ⟩|0⟩^{⊗n}`, `CNOT` controlled by `A`, `H^{⊗n}` on `A`, `Z` measurement of `A`;
  Bob holds `2^{-n/2} Z^m |ψ⟩` and the correction is `Z^m` (`oneBit_teleportation_zero`).
* Figure 13.7: for every diagonal unitary `D` the ancilla `D|+⟩^{⊗n}` in Figure 13.6a teleports
  `D`: Bob holds `2^{-n/2} D X^m |ψ⟩` and the correction `D X^m D†` restores `D |ψ⟩`
  (`compressed_teleportation`); the correction lies in `C_{k+1}` when `D ∈ C_{k+2}`.

## Clifford-eigenstate preparation (Section 13.4)

* **Proposition 13.4** (`conj_mulVec_eigen`, `mem_conjFixedSpace_iff`, `conjFixedSpace_eq_map`,
  `exists_eq_smul_of_mem_conjFixedSpace`): for a unitary `U` and a stabilizer `S`, the states
  fixed by every `U M U†` (`M ∈ S`) are exactly `U` applied to the code space of `S`; when `S`
  is a stabilizer state `|ψ⟩`, `U|ψ⟩` is the unique such state up to a scalar, and the operators
  `U M U†` lie in `C_{k+1}` when `U ∈ C_{k+2}`.
* **Lemma 13.5, deterministic preparation** (`conjMeasProj_mulVec_eigen`,
  `conj_mulVec_mem_eigSpace_conjOps`, `measureAll_mem_eigSpace`,
  `magic_preparation_deterministic`, `magic_preparation_clifford`): measuring the Clifford
  operators `U_i = V M_i V†` of the generators `M_i` of a stabilizer state with outcomes `s`
  leaves the state in the joint eigenspace, and for any Pauli `Q` of syndrome `s` the Clifford
  correction `V Q V†` (Clifford when `V ∈ C_3`) maps the post-measurement state to a multiple
  of the target `V |ξ⟩`, whatever the input state: no post-selection is needed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Protocol 13.1 and Definition 13.1 (Section 13.2), Section 13.3.1 (Figure 13.6),
Section 13.3.2 (Figure 13.7, eq. (13.12)), Proposition 13.4 (eqs. (13.13)–(13.18)) and the
proof of Lemma 13.5 (Section 13.4).
-/

open Finset Matrix
open scoped Kronecker

namespace HierarchyTeleportation

/-! ### Bell vectors and the teleportation identity -/

section Bell

variable {n : Type*} [Fintype n]

/-- The vector `(A ⊗ I) |Φ⟩` for the unnormalized Bell pair `|Φ⟩ = ∑_x |x⟩|x⟩`: its amplitude at
`(x, y)` is the matrix entry `A x y`. -/
def bellVec (A : Matrix n n ℂ) : n × n → ℂ := fun p => A p.1 p.2

/-- The unnormalized Bell pair `|Φ⟩ = ∑_x |x⟩|x⟩`. -/
def bellPair [DecidableEq n] : n × n → ℂ := bellVec 1

theorem kronecker_one_mulVec_bellPair [DecidableEq n] (A : Matrix n n ℂ) :
    (A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ bellPair = bellVec A := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, bellPair, bellVec, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : p.2 = c
    · subst hc; simp [hb]
    · simp [hc]
  · simp

/-- Bob's gate on his half of the pair: `(I ⊗ U) |Φ⟩ = (Uᵀ ⊗ I) |Φ⟩`. -/
theorem one_kronecker_mulVec_bellPair [DecidableEq n] (U : Matrix n n ℂ) :
    ((1 : Matrix n n ℂ) ⊗ₖ U) *ᵥ bellPair = bellVec Uᵀ := by
  funext p
  simp only [mulVec, dotProduct, kroneckerMap_apply, bellPair, bellVec, Fintype.sum_prod_type,
    Matrix.one_apply, transpose_apply]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single p.1]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Inner products of Bell vectors are trace inner products of matrices. -/
theorem star_bellVec_dotProduct_bellVec (A B : Matrix n n ℂ) :
    star (bellVec A) ⬝ᵥ bellVec B = (Aᴴ * B).trace := by
  simp only [dotProduct, Pi.star_apply, bellVec, Fintype.sum_prod_type, trace, Matrix.diag,
    Matrix.mul_apply, conjTranspose_apply]
  exact Finset.sum_comm

/-- The joint state `|ψ⟩ ⊗ χ` of the data register and a two-register resource; the first pair
of registers is (data, Alice's half), the last register is Bob's. -/
def joint {n : Type*} (ψ : n → ℂ) (χ : n × n → ℂ) : (n × n) × n → ℂ :=
  fun q => ψ q.1.1 * χ (q.1.2, q.2)

/-- Bob's conditional state after Alice projects her two registers onto the vector `β`: the
partial inner product `(⟨β| ⊗ I) v`. -/
def bellProj (β : n × n → ℂ) (v : (n × n) × n → ℂ) : n → ℂ :=
  fun z => ∑ p, star (β p) * v (p, z)

/-- The measurement operator `|β⟩⟨β| ⊗ I` applied to `v` gives `β ⊗ (⟨β| ⊗ I) v`. -/
theorem vecMulVec_kronecker_mulVec [DecidableEq n] (β : n × n → ℂ) (v : (n × n) × n → ℂ) :
    (vecMulVec β (star β) ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ v = fun q => β q.1 * bellProj β v q.2 := by
  funext q
  simp only [mulVec, dotProduct, kroneckerMap_apply, vecMulVec_apply, Matrix.one_apply, bellProj,
    Fintype.sum_prod_type (f := fun r : (n × n) × n => _), Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single q.2]
  · simp only [↓reduceIte, mul_one]
    ring
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem bellProj_smul_left (c : ℂ) (β : n × n → ℂ) (v : (n × n) × n → ℂ) :
    bellProj (c • β) v = star c • bellProj β v := by
  funext z
  simp only [bellProj, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

omit [Fintype n] in
theorem joint_smul_right (c : ℂ) (ψ : n → ℂ) (χ : n × n → ℂ) :
    joint ψ (c • χ) = c • joint ψ χ := by
  funext q
  simp only [joint, Pi.smul_apply, smul_eq_mul]
  ring

theorem bellProj_smul_right (c : ℂ) (β : n × n → ℂ) (v : (n × n) × n → ℂ) :
    bellProj β (c • v) = c • bellProj β v := by
  funext z
  simp only [bellProj, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **The teleportation identity** (Gottesman, Figure 13.4). Projecting Alice's registers of
`|ψ⟩ ⊗ (I ⊗ U)|Φ⟩` onto the Bell vector `(A ⊗ I)|Φ⟩` leaves Bob with `U A† |ψ⟩`. -/
theorem bellProj_joint [DecidableEq n] (A U : Matrix n n ℂ) (ψ : n → ℂ) :
    bellProj (bellVec A) (joint ψ (((1 : Matrix n n ℂ) ⊗ₖ U) *ᵥ bellPair)) =
      (U * Aᴴ) *ᵥ ψ := by
  rw [one_kronecker_mulVec_bellPair]
  funext z
  simp only [bellProj, bellVec, joint, Fintype.sum_prod_type, mulVec, dotProduct, Matrix.mul_apply,
    conjTranspose_apply, transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **Protocol 13.1 (gate teleportation).** For a unitary `U` and a Bell outcome given by any
unitary `A` (for example a Pauli operator `P`), Bob's correction `U A U†` turns his state into
`U |ψ⟩`: the gate is applied to the fixed resource `(I ⊗ U)|Φ⟩` before the data is known. -/
theorem gate_teleportation [DecidableEq n] {U A : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hA : A ∈ unitaryGroup n ℂ) (ψ : n → ℂ) :
    (U * A * Uᴴ) *ᵥ bellProj (bellVec A) (joint ψ (((1 : Matrix n n ℂ) ⊗ₖ U) *ᵥ bellPair)) =
      U *ᵥ ψ := by
  have hU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hA' : A * Aᴴ = 1 := Unitary.mul_star_self_of_mem hA
  rw [bellProj_joint, mulVec_mulVec]
  congr 1
  calc U * A * Uᴴ * (U * Aᴴ) = U * A * (Uᴴ * U) * Aᴴ := by simp only [Matrix.mul_assoc]
    _ = U := by rw [hU', Matrix.mul_one, Matrix.mul_assoc, hA', Matrix.mul_one]

/-- A matrix acting on the last register only. -/
theorem one_kronecker_mulVec_apply {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix n n ℂ) (v : m × n → ℂ) (q : m × n) :
    (((1 : Matrix m m ℂ) ⊗ₖ B) *ᵥ v) q = (B *ᵥ fun z => v (q.1, z)) q.2 := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single q.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem mulVec_smul_const {m : Type*} [Fintype m] (B : Matrix m m ℂ) (c : ℂ) (u : m → ℂ)
    (z : m) : (B *ᵥ fun y => c * u y) z = c * (B *ᵥ u) z := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The full post-measurement state of Protocol 13.1: after the measurement operator
`|β_A⟩⟨β_A| ⊗ I` and Bob's correction `I ⊗ U A U†`, the state is `β_A ⊗ U |ψ⟩`. -/
theorem gate_teleportation_state [DecidableEq n] {U A : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hA : A ∈ unitaryGroup n ℂ) (ψ : n → ℂ) :
    ((1 : Matrix (n × n) (n × n) ℂ) ⊗ₖ (U * A * Uᴴ)) *ᵥ
        ((vecMulVec (bellVec A) (star (bellVec A)) ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ
          joint ψ (((1 : Matrix n n ℂ) ⊗ₖ U) *ᵥ bellPair)) =
      fun q => bellVec A q.1 * (U *ᵥ ψ) q.2 := by
  rw [vecMulVec_kronecker_mulVec, ← gate_teleportation hU hA ψ]
  funext q
  rw [one_kronecker_mulVec_apply]
  exact mulVec_smul_const (U * A * Uᴴ) (bellVec A q.1) _ q.2

/-- The squared norm of Bob's conditional state for a normalized resource and a normalized Bell
vector of squared norm `N = |n|`: `‖U A† ψ‖² / N²`, i.e. `‖ψ‖² / N²` for unitary `U` and `A`. -/
theorem gate_teleportation_prob [DecidableEq n] {U A : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hA : A ∈ unitaryGroup n ℂ) (ψ : n → ℂ) (c : ℝ) :
    let w := bellProj ((c : ℂ) • bellVec A)
      (joint ψ ((c : ℂ) • (((1 : Matrix n n ℂ) ⊗ₖ U) *ᵥ bellPair)))
    star w ⬝ᵥ w = ((c : ℂ) ^ 2) ^ 2 * (star ψ ⬝ᵥ ψ) := by
  intro w
  have hw : w = ((c : ℂ) ^ 2) • ((U * Aᴴ) *ᵥ ψ) := by
    simp only [w, joint_smul_right, bellProj_smul_right, bellProj_smul_left, bellProj_joint,
      smul_smul, Complex.star_def, Complex.conj_ofReal]
    ring_nf
  have hU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hA' : A * Aᴴ = 1 := Unitary.mul_star_self_of_mem hA
  have hUA : (U * Aᴴ)ᴴ * (U * Aᴴ) = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
      hU', Matrix.one_mul, hA']
  rw [hw, star_smul, smul_dotProduct, dotProduct_smul,
    star_mulVec_dotProduct_mulVec_of_isometry hUA, smul_eq_mul, smul_eq_mul]
  simp only [star_pow, Complex.star_def, Complex.conj_ofReal]
  ring

end Bell

/-! ### The Pauli Bell basis on qubits -/

section PauliBell

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem fn_add_self (v : ι → F2) : v + v = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  exact CharTwo.add_self_eq_zero _

omit [Fintype ι] [DecidableEq ι] in
theorem f2_add_add_cancel (u v : ι → F2) : u + v + v = u := by
  rw [add_assoc, fn_add_self, add_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem fn_add_eq_zero_iff {u v : ι → F2} : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    have := congrArg (· + v) h
    simpa [f2_add_add_cancel] using this
  · rintro rfl
    exact fn_add_self u

/-- The sign `(-1)^a` of a bit. -/
theorem neg_one_pow_val_add (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl]

theorem star_neg_one_pow_val (a : F2) : star ((-1 : ℂ) ^ a.val) = (-1) ^ a.val := by
  simp

/-- The character sum `∑_b (-1)^{b · v} = 2^n [v = 0]`. -/
theorem sum_neg_one_pow_dotProduct (v : ι → F2) :
    ∑ b : ι → F2, (-1 : ℂ) ^ (b ⬝ᵥ v).val =
      if v = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  split_ifs with hv
  · subst hv
    simp [ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have h1 : (Pi.single i (1 : F2)) ⬝ᵥ v = 1 := by
      rw [single_dotProduct, one_mul]
      exact F2.eq_one_of_ne_zero hi
    set T := ∑ b : ι → F2, (-1 : ℂ) ^ (b ⬝ᵥ v).val
    have hT : T = -T := by
      calc T = ∑ b : ι → F2, (-1 : ℂ) ^ ((b + Pi.single i 1) ⬝ᵥ v).val :=
            (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl).symm
        _ = -T := by
          simp only [add_dotProduct, neg_one_pow_val_add, h1,
            show (1 : ZMod 2).val = 1 from rfl, pow_one, mul_neg_one, Finset.sum_neg_distrib, T]
    have : (2 : ℂ) * T = 0 := by linear_combination hT
    simpa using this

/-- The Pauli operator `X^a Z^b` with trivial phase. -/
def xz (a b : ι → F2) : Pauli ι := ⟨a, b, 0⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem toSymp_xz (a b : ι → F2) : (xz a b).toSymp = Symp.mk a b := rfl

/-- The matrix of `X^a Z^b`: `|s⟩ ↦ (-1)^{b · s} |s + a⟩`. -/
theorem toMatrix_xz_apply (a b : ι → F2) (t s : ι → F2) :
    Pauli.toMatrix (xz a b) t s = if t = s + a then (-1 : ℂ) ^ (b ⬝ᵥ s).val else 0 := by
  rw [Pauli.toMatrix_apply]
  simp [xz]

/-- `X^a` shifts the argument: `(X^a ψ)(y) = ψ(y + a)`. -/
theorem toMatrix_xz_zero_mulVec (a : ι → F2) (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (Pauli.toMatrix (xz a 0) *ᵥ ψ) y = ψ (y + a) := by
  simp only [mulVec, dotProduct, toMatrix_xz_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (y + a)]
  · simp [f2_add_add_cancel]
  · intro s _ hs
    have : ¬ y = s + a := by
      rintro rfl
      exact hs (f2_add_add_cancel s a).symm
    simp [this]
  · simp

/-- `Z^b` multiplies by a sign: `(Z^b ψ)(y) = (-1)^{b · y} ψ(y)`. -/
theorem toMatrix_xz_zero_left_mulVec (b : ι → F2) (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (Pauli.toMatrix (xz 0 b) *ᵥ ψ) y = (-1 : ℂ) ^ (b ⬝ᵥ y).val * ψ y := by
  simp only [mulVec, dotProduct, toMatrix_xz_apply, add_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single y] <;> simp_all [eq_comm]

theorem toMatrix_xz_mul_self (a b : ι → F2) (hb : b = 0 ∨ a = 0) :
    Pauli.toMatrix (xz a b) * Pauli.toMatrix (xz a b) = 1 := by
  refine Pauli.toMatrix_mul_self_of_isHermitian ?_
  rw [GenPauli.isHermitian_iff_mul_self]
  refine GenPauli.ext ?_ ?_ ?_
  · simp [xz, fn_add_self]
  · simp [xz, fn_add_self]
  · rcases hb with rfl | rfl <;> simp [xz]

/-- **The Bell vectors of the Pauli operators are orthogonal**, of squared norm `2^n`. -/
theorem star_bellVec_xz_dotProduct (a b a' b' : ι → F2) :
    star (bellVec (Pauli.toMatrix (xz a b))) ⬝ᵥ bellVec (Pauli.toMatrix (xz a' b')) =
      if a = a' ∧ b = b' then (2 : ℂ) ^ Fintype.card ι else 0 := by
  rw [star_bellVec_dotProduct_bellVec, Pauli.conjTranspose_toMatrix, ← map_mul,
    Pauli.trace_toMatrix]
  have hsymp : ((xz a b)⁻¹ * xz a' b').toSymp = 0 ↔ a = a' ∧ b = b' := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, neg_add_eq_zero, toSymp_xz, toSymp_xz,
      Symp.mk_inj]
  by_cases h : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := h
    simp [inv_mul_cancel]
  · simp only [mt hsymp.1 h, h, ↓reduceIte]

/-- **Completeness of the Pauli Bell basis**: `∑_{a, b} |β_{a b}⟩⟨β_{a b}| = 2^n I`, so the
projectors `2^{-n} |β_{a b}⟩⟨β_{a b}|` form the complete Bell measurement. -/
theorem sum_vecMulVec_bellVec_xz :
    ∑ a : ι → F2, ∑ b : ι → F2,
        vecMulVec (bellVec (Pauli.toMatrix (xz a b))) (star (bellVec (Pauli.toMatrix (xz a b)))) =
      ((2 : ℂ) ^ Fintype.card ι) • (1 : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [Matrix.sum_apply, vecMulVec_apply, bellVec, Pi.star_apply, toMatrix_xz_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  have hinner : ∀ a : ι → F2, ∑ b : ι → F2,
      (if x = y + a then (-1 : ℂ) ^ (b ⬝ᵥ y).val else 0) *
        star (if x' = y' + a then (-1 : ℂ) ^ (b ⬝ᵥ y').val else 0) =
      if x = y + a ∧ x' = y' + a then
        (if y + y' = 0 then (2 : ℂ) ^ Fintype.card ι else 0) else 0 := by
    intro a
    by_cases h : x = y + a ∧ x' = y' + a
    · have e1 : (x = y + a) = True := eq_true h.1
      have e2 : (x' = y' + a) = True := eq_true h.2
      have e3 : (x = y + a ∧ x' = y' + a) = True := eq_true h
      simp only [e1, e2, ite_true, star_neg_one_pow_val]
      rw [← sum_neg_one_pow_dotProduct]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [dotProduct_add, neg_one_pow_val_add]
    · have e3 : (x = y + a ∧ x' = y' + a) = False := eq_false h
      simp only [e3, ite_false]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : x = y + a
      · have h2 : ¬ x' = y' + a := fun h2 => h ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
  simp_rw [hinner]
  have hxa : ∀ a : ι → F2, x = y + a ↔ a = x + y := by
    intro a
    constructor
    · rintro rfl
      rw [add_comm y a, f2_add_add_cancel]
    · rintro rfl
      rw [add_comm x y, ← add_assoc, fn_add_self, zero_add]
  rw [Finset.sum_eq_single (x + y)]
  · by_cases hy : y = y'
    · subst hy
      have e1 : (x = y + (x + y)) = True := eq_true ((hxa (x + y)).2 rfl)
      have hyx : y + (x + y) = x := by rw [add_comm x y, ← add_assoc, fn_add_self, zero_add]
      have e2 : (x' = y + (x + y)) = (x = x') := by rw [hyx]; exact propext eq_comm
      simp only [e1, true_and, e2, fn_add_self, ite_true, and_true]
      split_ifs <;> simp
    · simp [hy, fn_add_eq_zero_iff]
  · intro a _ ha
    have : ¬ (x = y + a ∧ x' = y' + a) := fun h => ha ((hxa a).1 h.1)
    simp only [this, ↓reduceIte]
  · simp

/-- **Outcome probabilities of qubit gate teleportation.** With the normalized resource
`2^{-n/2} (I ⊗ U)|Φ⟩` and the normalized Bell vector `2^{-n/2} β_P` of a Pauli outcome `P`, Bob's
conditional state has squared norm `4^{-n} ‖ψ‖²`: each of the `4^n` outcomes has probability
`4^{-n}`, independently of `ψ` and `U`. -/
theorem gate_teleportation_prob_qubits {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ unitaryGroup (ι → F2) ℂ) (P : Pauli ι) (ψ : (ι → F2) → ℂ) :
    let c : ℝ := (Real.sqrt ((2 : ℝ) ^ Fintype.card ι))⁻¹
    let w := bellProj ((c : ℂ) • bellVec (Pauli.toMatrix P))
      (joint ψ ((c : ℂ) • (((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ U) *ᵥ bellPair)))
    star w ⬝ᵥ w = ((4 : ℂ) ^ Fintype.card ι)⁻¹ * (star ψ ⬝ᵥ ψ) := by
  intro c w
  rw [gate_teleportation_prob hU (Pauli.toMatrix_mem_unitaryGroup P) ψ c]
  congr 1
  have hc : ((c : ℂ) ^ 2) = ((2 : ℂ) ^ Fintype.card ι)⁻¹ := by
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by positivity
    simp only [c, Complex.ofReal_inv, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt h0]
    push_cast
    rfl
  rw [hc, inv_pow, ← pow_mul, show (4 : ℂ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]

end PauliBell

/-! ### Corrections in the Clifford hierarchy -/

section Hierarchy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coe_inv_unitary (U : unitaryGroup (ι → F2) ℂ) :
    ((U⁻¹ : unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
  rw [← star_eq_conjTranspose]
  rfl

/-- Bob's correction `U P U†` in Protocol 13.1 for the Bell outcome `P`. -/
noncomputable def teleportCorr (U : unitaryGroup (ι → F2) ℂ) (P : Pauli ι) :
    unitaryGroup (ι → F2) ℂ :=
  U * Pauli.toUnitary P * U⁻¹

theorem coe_teleportCorr (U : unitaryGroup (ι → F2) ℂ) (P : Pauli ι) :
    (teleportCorr U P : Matrix (ι → F2) (ι → F2) ℂ) =
      (U : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix P * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
  rw [teleportCorr, ← coe_inv_unitary]
  rfl

/-- **Corrections go one level down the hierarchy** (Definition 13.1): for `U ∈ C_{k+2}` every
correction `U P U†` lies in `C_{k+1}`. -/
theorem teleportCorr_mem_hierarchy {k : ℕ} {U : unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι (k + 2)) (P : Pauli ι) :
    teleportCorr U P ∈ Clifford.hierarchy ι (k + 1) :=
  hU P

/-- For a gate of `C_3` (such as `T` or `CCZ`) the corrections are Clifford gates. -/
theorem teleportCorr_mem_clifford {U : unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι 3) (P : Pauli ι) : teleportCorr U P ∈ Clifford ι :=
  Clifford.mem_hierarchy_two_iff.mp (hU P)

/-- For a Clifford gate the corrections are Pauli operators (up to a phase). -/
theorem teleportCorr_mem_hierarchy_one {U : unitaryGroup (ι → F2) ℂ} (hU : U ∈ Clifford ι)
    (P : Pauli ι) : teleportCorr U P ∈ Clifford.hierarchy ι 1 :=
  teleportCorr_mem_hierarchy (k := 0) (Clifford.mem_hierarchy_two_iff.mpr hU) P

/-- **Protocol 13.1 for the Clifford hierarchy.** Let `U ∈ C_{k+2}`. For every Bell outcome `P`
of the teleportation of `|ψ⟩` through `(I ⊗ U)|Φ⟩` there is a correction in `C_{k+1}`, namely
`U P U†`, after which Bob holds `U |ψ⟩`. -/
theorem hierarchy_gate_teleportation {k : ℕ} {U : unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι (k + 2)) (ψ : (ι → F2) → ℂ) (P : Pauli ι) :
    ∃ C ∈ Clifford.hierarchy ι (k + 1),
      (C : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ
          bellProj (bellVec (Pauli.toMatrix P))
            (joint ψ (((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ (U : Matrix (ι → F2) (ι → F2) ℂ)) *ᵥ
              bellPair)) =
        (U : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ ψ :=
  ⟨teleportCorr U P, teleportCorr_mem_hierarchy hU P, by
    rw [coe_teleportCorr]
    exact gate_teleportation U.property (Pauli.toMatrix_mem_unitaryGroup P) ψ⟩

/-- **Universal fault tolerance by teleportation** (Section 13.2.3): for a gate `U ∈ C_3`, every
Bell outcome `P` has a Clifford correction after which Bob holds `U |ψ⟩`. -/
theorem clifford_correction_of_mem_three {U : unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι 3) (ψ : (ι → F2) → ℂ) (P : Pauli ι) :
    ∃ C ∈ Clifford ι,
      (C : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ
          bellProj (bellVec (Pauli.toMatrix P))
            (joint ψ (((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ (U : Matrix (ι → F2) (ι → F2) ℂ)) *ᵥ
              bellPair)) =
        (U : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ ψ := by
  obtain ⟨C, hC, h⟩ := hierarchy_gate_teleportation (k := 1) hU ψ P
  exact ⟨C, Clifford.mem_hierarchy_two_iff.mp hC, h⟩

/-- The `T` gate on any qubit is teleported with Clifford corrections. -/
theorem tGate_teleportation_clifford_correction (j : ι) (ψ : (ι → F2) → ℂ) (P : Pauli ι) :
    ∃ C ∈ Clifford ι,
      (C : Matrix (ι → F2) (ι → F2) ℂ) *ᵥ
          bellProj (bellVec (Pauli.toMatrix P))
            (joint ψ (((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ Clifford.tGate j) *ᵥ bellPair)) =
        Clifford.tGate j *ᵥ ψ :=
  clifford_correction_of_mem_three (U := ⟨_, Clifford.tGate_mem_unitaryGroup j⟩)
    (Clifford.tGate_mem_hierarchy_three j) ψ P

end Hierarchy

/-! ### One-bit and compressed teleportation -/

section OneBit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product state `|ψ⟩ ⊗ |φ⟩` of the data register `A` and the ancilla register `B`. -/
def prod2 (ψ φ : (ι → F2) → ℂ) : (ι → F2) × (ι → F2) → ℂ := fun p => ψ p.1 * φ p.2

/-- The transversal `CNOT` controlled by the ancilla register `B`, with target `A`. -/
def cnotBA : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ :=
  of fun p q => if p = (q.1 + q.2, q.2) then 1 else 0

/-- The transversal `CNOT` controlled by the data register `A`, with target `B`. -/
def cnotAB : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ :=
  of fun p q => if p = (q.1, q.2 + q.1) then 1 else 0

theorem cnotBA_mulVec (v : (ι → F2) × (ι → F2) → ℂ) (p : (ι → F2) × (ι → F2)) :
    (cnotBA *ᵥ v) p = v (p.1 + p.2, p.2) := by
  simp only [mulVec, dotProduct, cnotBA, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (p.1 + p.2, p.2)]
  · simp [f2_add_add_cancel]
  · rintro ⟨a, b⟩ _ hq
    have : ¬ p = (a + b, b) := by
      rintro rfl
      exact hq (by simp [f2_add_add_cancel])
    simp [this]
  · simp

theorem cnotAB_mulVec (v : (ι → F2) × (ι → F2) → ℂ) (p : (ι → F2) × (ι → F2)) :
    (cnotAB *ᵥ v) p = v (p.1, p.2 + p.1) := by
  simp only [mulVec, dotProduct, cnotAB, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (p.1, p.2 + p.1)]
  · simp [f2_add_add_cancel]
  · rintro ⟨a, b⟩ _ hq
    have : ¬ p = (a, b + a) := by
      rintro rfl
      exact hq (by simp [f2_add_add_cancel])
    simp [this]
  · simp

/-- The projector of the outcome `m` of the `Z` measurement of the data register `A`. -/
def zProjA (m : ι → F2) : Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ :=
  diagonal fun p => if p.1 = m then 1 else 0

/-- Bob's conditional state after the outcome `m` of the `Z` measurement of `A`. -/
def condA (m : ι → F2) (v : (ι → F2) × (ι → F2) → ℂ) : (ι → F2) → ℂ := fun y => v (m, y)

/-- The measurement of `A` with outcome `m` leaves `|m⟩ ⊗ condA m v`. -/
theorem zProjA_mulVec (m : ι → F2) (v : (ι → F2) × (ι → F2) → ℂ) :
    zProjA m *ᵥ v = prod2 (Pi.single m 1) (condA m v) := by
  funext p
  rcases p with ⟨x, y⟩
  simp only [zProjA, mulVec_diagonal, prod2, condA, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- The Hadamard transform `H^{⊗ n}` of a register. -/
noncomputable def hadamardAll : Matrix (ι → F2) (ι → F2) ℂ :=
  of fun x y => ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ * (-1) ^ (x ⬝ᵥ y).val

/-- A matrix acting on the first register only. -/
theorem kronecker_one_mulVec_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix (ι → F2) (ι → F2) ℂ) (v : (ι → F2) × m → ℂ) (q : (ι → F2) × m) :
    ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ v) q = (A *ᵥ fun x => v (x, q.2)) q.1 := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single q.2]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **One-bit teleportation, Figure 13.6a** (transversal on `n` qubits): `|ψ⟩|+⟩^{⊗ n}`, `CNOT`
controlled by the ancilla, `Z` measurement of the data with outcome `m`: Bob holds
`2^{-n/2} X^m |ψ⟩`, and the correction `X^m` gives `2^{-n/2} |ψ⟩`. -/
theorem oneBit_teleportation_plus (ψ : (ι → F2) → ℂ) (m : ι → F2) :
    condA m (cnotBA *ᵥ prod2 ψ (GateTeleportation.plusState ι)) =
        ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ • (Pauli.toMatrix (xz m 0) *ᵥ ψ) ∧
      Pauli.toMatrix (xz m 0) *ᵥ condA m (cnotBA *ᵥ prod2 ψ (GateTeleportation.plusState ι)) =
        ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ • ψ := by
  have h1 : condA m (cnotBA *ᵥ prod2 ψ (GateTeleportation.plusState ι)) =
      ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ • (Pauli.toMatrix (xz m 0) *ᵥ ψ) := by
    funext y
    simp only [condA, cnotBA_mulVec, prod2, GateTeleportation.plusState, Pi.smul_apply,
      toMatrix_xz_zero_mulVec, smul_eq_mul, add_comm m y]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, mulVec_smul, mulVec_mulVec, toMatrix_xz_mul_self m 0 (Or.inl rfl), one_mulVec]

/-- **One-bit teleportation, Figure 13.6b** (transversal on `n` qubits): `|ψ⟩|0⟩^{⊗ n}`, `CNOT`
controlled by the data, `H^{⊗ n}` on the data, `Z` measurement of the data with outcome `m`: Bob
holds `2^{-n/2} Z^m |ψ⟩`, and the correction `Z^m` gives `2^{-n/2} |ψ⟩`. -/
theorem oneBit_teleportation_zero (ψ : (ι → F2) → ℂ) (m : ι → F2) :
    condA m ((hadamardAll ⊗ₖ (1 : Matrix (ι → F2) (ι → F2) ℂ)) *ᵥ
        (cnotAB *ᵥ prod2 ψ (Pi.single 0 1))) =
        ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ • (Pauli.toMatrix (xz 0 m) *ᵥ ψ) ∧
      Pauli.toMatrix (xz 0 m) *ᵥ condA m ((hadamardAll ⊗ₖ (1 : Matrix (ι → F2) (ι → F2) ℂ)) *ᵥ
        (cnotAB *ᵥ prod2 ψ (Pi.single 0 1))) =
        ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ • ψ := by
  have h1 : condA m ((hadamardAll ⊗ₖ (1 : Matrix (ι → F2) (ι → F2) ℂ)) *ᵥ
        (cnotAB *ᵥ prod2 ψ (Pi.single 0 1))) =
      ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ • (Pauli.toMatrix (xz 0 m) *ᵥ ψ) := by
    funext y
    simp only [condA, kronecker_one_mulVec_apply, Pi.smul_apply, toMatrix_xz_zero_left_mulVec,
      smul_eq_mul, cnotAB_mulVec, prod2, Pi.single_apply]
    simp only [mulVec, dotProduct, hadamardAll, of_apply]
    rw [Finset.sum_eq_single y]
    · simp only [fn_add_self, ↓reduceIte, mul_one]
      ring
    · intro x _ hx
      have : ¬ y + x = 0 := fun h => hx (fn_add_eq_zero_iff.1 h).symm
      simp only [this, ↓reduceIte, mul_zero]
    · simp
  refine ⟨h1, ?_⟩
  rw [h1, mulVec_smul, mulVec_mulVec, toMatrix_xz_mul_self 0 m (Or.inr rfl), one_mulVec]

/-- **Compressed gate teleportation, Figure 13.7** (transversal on `n` qubits, any diagonal
unitary `D`, for instance `R_{π/8}` with eq. (13.12)): with the ancilla `D|+⟩^{⊗ n}` in the
circuit of Figure 13.6a, Bob holds `2^{-n/2} D X^m |ψ⟩`, and the correction `D X^m D†` gives
`2^{-n/2} D |ψ⟩`. -/
theorem compressed_teleportation {d : (ι → F2) → ℂ}
    (hd : diagonal d ∈ unitaryGroup (ι → F2) ℂ) (ψ : (ι → F2) → ℂ) (m : ι → F2) :
    condA m (cnotBA *ᵥ prod2 ψ (GateTeleportation.magicState (diagonal d))) =
        ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ •
          ((diagonal d * Pauli.toMatrix (xz m 0)) *ᵥ ψ) ∧
      (diagonal d * Pauli.toMatrix (xz m 0) * (diagonal d)ᴴ) *ᵥ
          condA m (cnotBA *ᵥ prod2 ψ (GateTeleportation.magicState (diagonal d))) =
        ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ • (diagonal d *ᵥ ψ) := by
  have h1 : condA m (cnotBA *ᵥ prod2 ψ (GateTeleportation.magicState (diagonal d))) =
      ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ •
        ((diagonal d * Pauli.toMatrix (xz m 0)) *ᵥ ψ) := by
    funext y
    simp only [condA, cnotBA_mulVec, prod2, GateTeleportation.magicState, mulVec_diagonal,
      GateTeleportation.plusState, Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec,
      toMatrix_xz_zero_mulVec, add_comm m y]
    ring
  refine ⟨h1, ?_⟩
  have hD : (diagonal d)ᴴ * diagonal d = 1 := Unitary.star_mul_self_of_mem hd
  rw [h1, mulVec_smul, mulVec_mulVec]
  congr 2
  calc diagonal d * Pauli.toMatrix (xz m 0) * (diagonal d)ᴴ *
        (diagonal d * Pauli.toMatrix (xz m 0))
      = diagonal d * (Pauli.toMatrix (xz m 0) * ((diagonal d)ᴴ * diagonal d) *
          Pauli.toMatrix (xz m 0)) := by simp only [Matrix.mul_assoc]
    _ = diagonal d := by
      rw [hD, Matrix.mul_one, toMatrix_xz_mul_self m 0 (Or.inl rfl), Matrix.mul_one]

/-- In compressed teleportation of a diagonal gate `D ∈ C_{k+2}` the correction `D X^m D†` lies in
`C_{k+1}`; for `D ∈ C_3` it is a Clifford gate. -/
theorem compressed_teleportation_corr_mem {k : ℕ} {D : unitaryGroup (ι → F2) ℂ}
    (hD : D ∈ Clifford.hierarchy ι (k + 2)) (m : ι → F2) :
    teleportCorr D (xz m 0) ∈ Clifford.hierarchy ι (k + 1) ∧
      (teleportCorr D (xz m 0) : Matrix (ι → F2) (ι → F2) ℂ) =
        (D : Matrix (ι → F2) (ι → F2) ℂ) * Pauli.toMatrix (xz m 0) *
          (D : Matrix (ι → F2) (ι → F2) ℂ)ᴴ :=
  ⟨teleportCorr_mem_hierarchy hD _, coe_teleportCorr D _⟩

end OneBit

/-! ### Proposition 13.4: eigenstates of conjugated stabilizers -/

section Eigenstates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The states fixed by every `U M U†` with `M ∈ S` (the "Clifford stabilizer" of `U` applied to
the code space of `S`). -/
def conjFixedSpace (U : Matrix (ι → F2) (ι → F2) ℂ) (S : StabCode ι) :
    Submodule ℂ ((ι → F2) → ℂ) where
  carrier := {φ | ∀ M ∈ S, (U * Pauli.toMatrix M * Uᴴ) *ᵥ φ = φ}
  add_mem' ha hb M hM := by rw [mulVec_add, ha M hM, hb M hM]
  zero_mem' _ _ := mulVec_zero _
  smul_mem' c _ ha M hM := by rw [mulVec_smul, ha M hM]

/-- **Eq. (13.13).** `U |ψ⟩` is a `+1` eigenstate of `U M U†` for every `M` stabilizing `|ψ⟩`. -/
theorem conj_mulVec_eigen {U : Matrix (ι → F2) (ι → F2) ℂ} (hU : U ∈ unitaryGroup (ι → F2) ℂ)
    {S : StabCode ι} {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) {M : Pauli ι} (hM : M ∈ S) :
    (U * Pauli.toMatrix M * Uᴴ) *ᵥ (U *ᵥ ψ) = U *ᵥ ψ := by
  have hU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  rw [mulVec_mulVec, Matrix.mul_assoc, hU', Matrix.mul_one, ← mulVec_mulVec, hψ M hM]

/-- The operators `U M U†` of Proposition 13.4 lie one level lower in the hierarchy than `U`. -/
theorem conj_mem_hierarchy {k : ℕ} {U : unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι (k + 2)) (M : Pauli ι) :
    teleportCorr U M ∈ Clifford.hierarchy ι (k + 1) :=
  teleportCorr_mem_hierarchy hU M

/-- A state is fixed by every `U M U†` exactly when `U† φ` lies in the code space. -/
theorem mem_conjFixedSpace_iff {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ unitaryGroup (ι → F2) ℂ) {S : StabCode ι} {φ : (ι → F2) → ℂ} :
    φ ∈ conjFixedSpace U S ↔ Uᴴ *ᵥ φ ∈ S.codeSpace := by
  have hU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hU'' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  constructor
  · intro h M hM
    conv_rhs => rw [← h M hM]
    rw [mulVec_mulVec, mulVec_mulVec]
    congr 1
    calc Pauli.toMatrix M * Uᴴ = (Uᴴ * U) * Pauli.toMatrix M * Uᴴ := by rw [hU', Matrix.one_mul]
      _ = Uᴴ * (U * Pauli.toMatrix M * Uᴴ) := by simp only [Matrix.mul_assoc]
  · intro h M hM
    change (U * Pauli.toMatrix M * Uᴴ) *ᵥ φ = φ
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h M hM, mulVec_mulVec, hU'',
      one_mulVec]

/-- **Eq. (13.18).** The joint `+1` eigenspace of the `U M U†` is `U` applied to the code space
of `S`. -/
theorem conjFixedSpace_eq_map {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ unitaryGroup (ι → F2) ℂ) (S : StabCode ι) :
    conjFixedSpace U S = S.codeSpace.map U.mulVecLin := by
  have hU'' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  ext φ
  rw [Submodule.mem_map]
  constructor
  · intro h
    refine ⟨Uᴴ *ᵥ φ, (mem_conjFixedSpace_iff hU).1 h, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, hU'', one_mulVec]
  · rintro ⟨ψ, hψ, rfl⟩ M hM
    exact conj_mulVec_eigen hU hψ hM

/-- **Proposition 13.4, uniqueness.** If `S` is the stabilizer of a stabilizer state `|ψ⟩`, every
state fixed by all `U M U†` (`M ∈ S`) is a multiple of `U |ψ⟩`. -/
theorem exists_eq_smul_of_mem_conjFixedSpace {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ unitaryGroup (ι → F2) ℂ) {S : StabCode ι} (hS : S.numLogical = 0)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) (hψ0 : ψ ≠ 0) {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ conjFixedSpace U S) : ∃ c : ℂ, φ = c • (U *ᵥ ψ) := by
  have hU'' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have h1 := (S.finrank_codeSpace_eq_one_iff).2 hS
  have hne : (⟨ψ, hψ⟩ : S.codeSpace) ≠ 0 := fun h => hψ0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 h1
    ⟨Uᴴ *ᵥ φ, (mem_conjFixedSpace_iff hU).1 hφ⟩
  have hc' : c • ψ = Uᴴ *ᵥ φ := congrArg Subtype.val hc
  refine ⟨c, ?_⟩
  rw [← mulVec_smul, hc', mulVec_mulVec, hU'', one_mulVec]

end Eigenstates

/-! ### Lemma 13.5: deterministic preparation of Clifford eigenstates -/

section CliffordEigen

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The joint eigenspace of the operators `A i` with eigenvalues `(-1)^{s i}`. -/
def eigSpace (A : κ → Matrix (ι → F2) (ι → F2) ℂ) (s : κ → F2) : Submodule ℂ ((ι → F2) → ℂ) where
  carrier := {φ | ∀ i, A i *ᵥ φ = (-1 : ℂ) ^ (s i).val • φ}
  add_mem' ha hb i := by rw [mulVec_add, ha i, hb i, smul_add]
  zero_mem' _ := by rw [mulVec_zero, smul_zero]
  smul_mem' c _ ha i := by rw [mulVec_smul, ha i, smul_comm]

/-- The Clifford operators `U_i = V M_i V†` measured in Lemma 13.5. -/
noncomputable def conjOps (V : Matrix (ι → F2) (ι → F2) ℂ) (M : κ → Pauli ι) :
    κ → Matrix (ι → F2) (ι → F2) ℂ :=
  fun i => V * Pauli.toMatrix (M i) * Vᴴ

/-- The `U_i` have the same eigenvalues as the `M_i`: `φ` is in the joint eigenspace of the `U_i`
exactly when `V† φ` is in the joint eigenspace of the `M_i` with the same signs. -/
theorem mem_eigSpace_conjOps_iff {V : Matrix (ι → F2) (ι → F2) ℂ}
    (hV : V ∈ unitaryGroup (ι → F2) ℂ) {M : κ → Pauli ι} {s : κ → F2} {φ : (ι → F2) → ℂ} :
    φ ∈ eigSpace (conjOps V M) s ↔
      Vᴴ *ᵥ φ ∈ eigSpace (fun i => Pauli.toMatrix (M i)) s := by
  have hV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  have hV'' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  constructor
  · intro h i
    change Pauli.toMatrix (M i) *ᵥ (Vᴴ *ᵥ φ) = _
    rw [← mulVec_smul, ← h i, conjOps, mulVec_mulVec, mulVec_mulVec]
    congr 1
    calc Pauli.toMatrix (M i) * Vᴴ = (Vᴴ * V) * Pauli.toMatrix (M i) * Vᴴ := by
          rw [hV', Matrix.one_mul]
      _ = Vᴴ * (V * Pauli.toMatrix (M i) * Vᴴ) := by simp only [Matrix.mul_assoc]
  · intro h i
    change (V * Pauli.toMatrix (M i) * Vᴴ) *ᵥ φ = _
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, h i, mulVec_smul, mulVec_mulVec,
      hV'', one_mulVec]

/-- The syndrome of a Pauli operator with respect to the generators. -/
def pauliSyn (M : κ → Pauli ι) (Q : Pauli ι) : κ → F2 := fun i => Symp.form (M i).toSymp Q.toSymp

/-- A Pauli operator `Q` moves the joint eigenspace of the generators from the signs `s` to the
signs `s + syn Q`. -/
theorem toMatrix_mulVec_mem_eigSpace {M : κ → Pauli ι} {s : κ → F2} {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ eigSpace (fun i => Pauli.toMatrix (M i)) s) (Q : Pauli ι) :
    Pauli.toMatrix Q *ᵥ φ ∈ eigSpace (fun i => Pauli.toMatrix (M i)) (s + pauliSyn M Q) := by
  intro i
  change Pauli.toMatrix (M i) *ᵥ (Pauli.toMatrix Q *ᵥ φ) = _
  rw [mulVec_mulVec, GenPauli.toMatrix_mul_comm, Pauli.phaseChar_toPhase, smul_mulVec,
    ← mulVec_mulVec, hφ i, mulVec_smul, smul_smul, Pi.add_apply, neg_one_pow_val_add, mul_comm]
  rfl

/-- The corresponding statement for the conjugated generators and the Clifford `V Q V†`. -/
theorem conj_mulVec_mem_eigSpace_conjOps {V : Matrix (ι → F2) (ι → F2) ℂ}
    (hV : V ∈ unitaryGroup (ι → F2) ℂ) {M : κ → Pauli ι} {s : κ → F2} {φ : (ι → F2) → ℂ}
    (hφ : φ ∈ eigSpace (conjOps V M) s) (Q : Pauli ι) :
    (V * Pauli.toMatrix Q * Vᴴ) *ᵥ φ ∈ eigSpace (conjOps V M) (s + pauliSyn M Q) := by
  have hV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  rw [mem_eigSpace_conjOps_iff hV] at hφ ⊢
  have : Vᴴ *ᵥ ((V * Pauli.toMatrix Q * Vᴴ) *ᵥ φ) = Pauli.toMatrix Q *ᵥ (Vᴴ *ᵥ φ) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV',
      Matrix.one_mul]
  rw [this]
  exact toMatrix_mulVec_mem_eigSpace hφ Q

/-- With all signs `+1`, the joint eigenspace of a generating family is the code space. -/
theorem eigSpace_zero_eq_codeSpace {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.toSubgroup = Subgroup.closure (Set.range M)) :
    eigSpace (fun i => Pauli.toMatrix (M i)) 0 = S.codeSpace := by
  have h : S.codeSpace = Pauli.fixedSpace (Set.range M) := by
    rw [StabCode.codeSpace, ← Pauli.fixedSpace_closure (Set.range M), ← hM]
    rfl
  rw [h]
  ext φ
  change (∀ i, Pauli.toMatrix (M i) *ᵥ φ = (-1 : ℂ) ^ ((0 : κ → F2) i).val • φ) ↔
    ∀ P ∈ Set.range M, Pauli.toMatrix P *ᵥ φ = φ
  simp only [Pi.zero_apply, show (0 : ZMod 2).val = 0 from rfl, pow_zero, one_smul,
    Set.forall_mem_range]

/-- `(-1)^b P` as a matrix. -/
theorem toMatrix_signed (b : F2) (P : Pauli ι) :
    Pauli.toMatrix (Pauli.signed b P) = (-1 : ℂ) ^ b.val • Pauli.toMatrix P := by
  rw [Pauli.signed_eq_scalar_mul, map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul,
    Matrix.one_mul, Pauli.phaseChar_toPhase]

/-- The measurement projector of a Hermitian Pauli `P` is an eigenprojector:
`P Π_b = (-1)^b Π_b`. -/
theorem toMatrix_mul_measProj {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    Pauli.toMatrix P * Pauli.measProj P b = (-1 : ℂ) ^ b.val • Pauli.measProj P b := by
  have hsq : ((-1 : ℂ) ^ b.val) * ((-1 : ℂ) ^ b.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hc : (-1 : ℂ) ^ b.val • ((-1 : ℂ) ^ b.val • Pauli.toMatrix P) = Pauli.toMatrix P := by
    rw [smul_smul, hsq, one_smul]
  rw [Pauli.measProj, toMatrix_signed, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, Pauli.toMatrix_mul_self_of_isHermitian hP, smul_comm _ (1 / 2 : ℂ),
    smul_add ((-1 : ℂ) ^ b.val) (1 : Matrix (ι → F2) (ι → F2) ℂ), hc, add_comm]

/-- The spectral projector of the Clifford operator `U_i = V M_i V†` for the outcome `(-1)^b`. -/
noncomputable def conjMeasProj (V : Matrix (ι → F2) (ι → F2) ℂ) (P : Pauli ι) (b : F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  V * Pauli.measProj P b * Vᴴ

/-- After the measurement of `U_i` with outcome `(-1)^b` the state is an eigenvector of `U_i`
with eigenvalue `(-1)^b`. -/
theorem conjMeasProj_mulVec_eigen {V : Matrix (ι → F2) (ι → F2) ℂ}
    (hV : V ∈ unitaryGroup (ι → F2) ℂ) {P : Pauli ι} (hP : P.IsHermitian) (b : F2)
    (φ : (ι → F2) → ℂ) :
    (V * Pauli.toMatrix P * Vᴴ) *ᵥ (conjMeasProj V P b *ᵥ φ) =
      (-1 : ℂ) ^ b.val • (conjMeasProj V P b *ᵥ φ) := by
  have hV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  rw [mulVec_mulVec, ← smul_mulVec]
  congr 1
  rw [conjMeasProj]
  calc V * Pauli.toMatrix P * Vᴴ * (V * Pauli.measProj P b * Vᴴ)
      = V * (Pauli.toMatrix P * Pauli.measProj P b) * Vᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hV', Matrix.one_mul]
    _ = (-1 : ℂ) ^ b.val • (V * Pauli.measProj P b * Vᴴ) := by
        rw [toMatrix_mul_measProj hP, Matrix.mul_smul, Matrix.smul_mul]

/-- The two spectral projectors of `U_i` sum to the identity: the measurement is complete. -/
theorem conjMeasProj_add {V : Matrix (ι → F2) (ι → F2) ℂ} (hV : V ∈ unitaryGroup (ι → F2) ℂ)
    (P : Pauli ι) : conjMeasProj V P 0 + conjMeasProj V P 1 = 1 := by
  have hV'' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  rw [conjMeasProj, conjMeasProj, ← Matrix.add_mul, ← Matrix.mul_add, Pauli.measProj,
    Pauli.measProj, toMatrix_signed, toMatrix_signed, ← smul_add]
  have : (1 : Matrix (ι → F2) (ι → F2) ℂ) + (-1 : ℂ) ^ (0 : F2).val • Pauli.toMatrix P +
      (1 + (-1 : ℂ) ^ (1 : F2).val • Pauli.toMatrix P) = (2 : ℂ) • 1 := by
    rw [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, pow_zero, pow_one,
      one_smul, neg_one_smul, two_smul]
    abel
  rw [this, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, Matrix.mul_one, hV'']

/-- Measuring `U_j` does not disturb an eigenvector of a commuting `U_i`. -/
theorem conjMeasProj_mulVec_preserves {V : Matrix (ι → F2) (ι → F2) ℂ}
    (hV : V ∈ unitaryGroup (ι → F2) ℂ) {P Q : Pauli ι} (hPQ : Commute P Q) (b c : F2)
    {φ : (ι → F2) → ℂ}
    (hφ : (V * Pauli.toMatrix P * Vᴴ) *ᵥ φ = (-1 : ℂ) ^ c.val • φ) :
    (V * Pauli.toMatrix P * Vᴴ) *ᵥ (conjMeasProj V Q b *ᵥ φ) =
      (-1 : ℂ) ^ c.val • (conjMeasProj V Q b *ᵥ φ) := by
  have hV' : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  have hcomm : Pauli.toMatrix P * Pauli.measProj Q b = Pauli.measProj Q b * Pauli.toMatrix P := by
    have hPQ' : Pauli.toMatrix P * Pauli.toMatrix Q = Pauli.toMatrix Q * Pauli.toMatrix P := by
      rw [← map_mul, hPQ.eq, map_mul]
    rw [Pauli.measProj, toMatrix_signed, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hPQ']
  have hop : V * Pauli.toMatrix P * Vᴴ * conjMeasProj V Q b =
      conjMeasProj V Q b * (V * Pauli.toMatrix P * Vᴴ) := by
    rw [conjMeasProj]
    calc V * Pauli.toMatrix P * Vᴴ * (V * Pauli.measProj Q b * Vᴴ)
        = V * (Pauli.toMatrix P * Pauli.measProj Q b) * Vᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Vᴴ V, hV', Matrix.one_mul]
      _ = V * (Pauli.measProj Q b * Pauli.toMatrix P) * Vᴴ := by rw [hcomm]
      _ = V * Pauli.measProj Q b * Vᴴ * (V * Pauli.toMatrix P * Vᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Vᴴ V, hV', Matrix.one_mul]
  rw [mulVec_mulVec, hop, ← mulVec_mulVec, hφ, mulVec_smul]

/-- The state after measuring `U_i` with outcome `(-1)^{s i}` for every `i` of the list `l`, the
last element of the list first. -/
noncomputable def measureAll (V : Matrix (ι → F2) (ι → F2) ℂ) (M : κ → Pauli ι) (s : κ → F2) :
    List κ → ((ι → F2) → ℂ) → (ι → F2) → ℂ
  | [], φ => φ
  | i :: l, φ => conjMeasProj V (M i) (s i) *ᵥ measureAll V M s l φ

/-- After measuring every `U_i` of the list with the recorded outcomes, the state is a joint
eigenvector with the recorded signs. -/
theorem measureAll_eigen {V : Matrix (ι → F2) (ι → F2) ℂ} (hV : V ∈ unitaryGroup (ι → F2) ℂ)
    {M : κ → Pauli ι} (hherm : ∀ i, (M i).IsHermitian) (hcomm : ∀ i j, Commute (M i) (M j))
    (s : κ → F2) (l : List κ) (φ : (ι → F2) → ℂ) :
    ∀ i ∈ l, conjOps V M i *ᵥ measureAll V M s l φ =
      (-1 : ℂ) ^ (s i).val • measureAll V M s l φ := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons j l ih =>
    intro i hi
    change (V * Pauli.toMatrix (M i) * Vᴴ) *ᵥ
      (conjMeasProj V (M j) (s j) *ᵥ measureAll V M s l φ) = _
    by_cases hij : i = j
    · subst hij
      exact conjMeasProj_mulVec_eigen hV (hherm i) (s i) _
    · have hil : i ∈ l := (List.mem_cons.1 hi).resolve_left hij
      exact conjMeasProj_mulVec_preserves hV (hcomm i j) (s j) (s i) (ih i hil)

/-- If every `U_i` has been measured, the state lies in the joint eigenspace. -/
theorem measureAll_mem_eigSpace {V : Matrix (ι → F2) (ι → F2) ℂ}
    (hV : V ∈ unitaryGroup (ι → F2) ℂ) {M : κ → Pauli ι} (hherm : ∀ i, (M i).IsHermitian)
    (hcomm : ∀ i j, Commute (M i) (M j)) (s : κ → F2) {l : List κ} (hl : ∀ i, i ∈ l)
    (φ : (ι → F2) → ℂ) : measureAll V M s l φ ∈ eigSpace (conjOps V M) s :=
  fun i => measureAll_eigen hV hherm hcomm s l φ i (hl i)

/-- **Lemma 13.5, deterministic preparation (Hilbert-space form).** Let `S` be the stabilizer of
a stabilizer state `|ξ⟩` generated by `M_i`, and `V` a unitary. Measure the operators
`U_i = V M_i V†` (Clifford operators when `V ∈ C_3`) on an arbitrary input `φ`, with outcomes
`(-1)^{s i}`, and apply `V Q V†` for any Pauli `Q` of syndrome `s`. The result is a multiple of
the target `V |ξ⟩`: no post-selection is needed. -/
theorem magic_preparation_deterministic {V : Matrix (ι → F2) (ι → F2) ℂ}
    (hV : V ∈ unitaryGroup (ι → F2) ℂ) {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.toSubgroup = Subgroup.closure (Set.range M)) (hS : S.numLogical = 0)
    {ξ : (ι → F2) → ℂ} (hξ : ξ ∈ S.codeSpace) (hξ0 : ξ ≠ 0) (s : κ → F2) {Q : Pauli ι}
    (hQ : pauliSyn M Q = s) {l : List κ} (hl : ∀ i, i ∈ l) (φ : (ι → F2) → ℂ) :
    ∃ c : ℂ, (V * Pauli.toMatrix Q * Vᴴ) *ᵥ measureAll V M s l φ = c • (V *ᵥ ξ) := by
  have hMS : ∀ i, M i ∈ S := fun i => by
    change M i ∈ S.toSubgroup
    rw [hM]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  have hmeas := measureAll_mem_eigSpace hV (fun i => S.isHermitian (hMS i))
    (fun i j => S.commute (hMS i) (hMS j)) s hl φ
  have hcorr := conj_mulVec_mem_eigSpace_conjOps hV hmeas Q
  have hzero : s + pauliSyn M Q = 0 := by rw [hQ]; exact fn_add_self s
  rw [hzero, mem_eigSpace_conjOps_iff hV, eigSpace_zero_eq_codeSpace hM] at hcorr
  have hfix : (V * Pauli.toMatrix Q * Vᴴ) *ᵥ measureAll V M s l φ ∈ conjFixedSpace V S :=
    (mem_conjFixedSpace_iff hV).2 hcorr
  exact exists_eq_smul_of_mem_conjFixedSpace hV hS hξ hξ0 hfix

/-- In Lemma 13.5 with `V ∈ C_3`, both the measured operators `V M_i V†` and the correction
`V Q V†` are Clifford gates. -/
theorem magic_preparation_clifford {V : unitaryGroup (ι → F2) ℂ}
    (hV : V ∈ Clifford.hierarchy ι 3) (M : κ → Pauli ι) (Q : Pauli ι) :
    (∀ i, teleportCorr V (M i) ∈ Clifford ι) ∧ teleportCorr V Q ∈ Clifford ι :=
  ⟨fun i => teleportCorr_mem_clifford hV (M i), teleportCorr_mem_clifford hV Q⟩

end CliffordEigen

end HierarchyTeleportation
