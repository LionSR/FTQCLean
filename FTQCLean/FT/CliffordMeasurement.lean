/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HierarchyTeleportation
import FTQCLean.FT.UniversalityGeneral
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.Stabilizer.SmallExamples
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Lemma 13.5: measuring a Clifford operator with a (qudit) cat state

This file formalizes the measurement gadget in the proof of Gottesman's Lemma 13.5 in Hilbert
space: the eigenvalue of a unitary `U = ⨂_a W_a` of finite order `r`, implemented transversally,
is measured with an `r`-dimensional qudit cat state `∑_b |b b … b⟩`, the controlled gates
`C−W_a : |b⟩ ⊗ |ψ⟩ ↦ |b⟩ ⊗ W_a^b |ψ⟩` of eq. (13.19) between qudit `a` of the cat state and site
`a` of the block, the transversal inverse quantum Fourier transform, and the sum modulo `r` of
the measured values. For `r = 2` this is the qubit cat-state measurement of an operator with
eigenvalues `±1` ("no modification of the procedure is needed").

## Results

* **Spectral projectors.** For `U^r = 1` the operators
  `Π_c = r⁻¹ ∑_b ω^{-c b} U^b` (`CliffordMeasurement.eigProj`, `ω = e^{2πi/r}`) satisfy
  `U Π_c = ω^c Π_c` (`mul_eigProj`), `∑_c Π_c = 1` (`sum_eigProj`),
  `Π_c Π_{c'} = δ_{c c'} Π_c` (`eigProj_mul_eigProj`), and `Π_{c'} ψ = δ_{c c'} ψ` for an
  eigenvector `ψ` of eigenvalue `ω^c` (`eigProj_mulVec_of_eigen`); for a unitary `U` they are
  Hermitian (`eigProj_conjTranspose`) and `∑_c ‖Π_c ψ‖² = ‖ψ‖²` (`sum_eigProj_dot`): they are the
  projectors of the measurement of `U`.
* **The cat-state circuit measures `U`** (`catReadout_apply`): after the qudit cat state, the
  gates `C−W_a` and the transversal inverse Fourier transform, the amplitude at the measured
  values `m` (and data `x`) is `r (Π_{∑ m} ψ)(x)`. Hence an eigenvector of eigenvalue `ω^c` only
  gives outcomes with `∑_a m_a = c` (`catReadout_of_eigen`, the book's "if we measure the
  individual qudits and take the sum modulo `r`, we get out `c`"), and for any input the data
  conditioned on an outcome of sum `c` is `Π_c ψ`: the circuit is the projective measurement of
  `U` (`catReadout_eq_zero_of_eigProj_eq_zero`), reporting `c` with probability
  `‖Π_c ψ‖² / ‖ψ‖²` (`outcome_prob`, the outcome weights of `outcomeWeight`).
* **Fault propagation.** A cat basis state whose qudits differ from `b` on a set `A` of sites
  applies `U^b` followed by an operator acting as the identity off `A`
  (`ctrlBlock_eq_error_mul_pow`): faulty cat qudits act like faults on single data sites, as in
  the proof that cat-state measurement of Paulis is fault tolerant. A phase fault `Z^k` on cat
  qudit `a` shifts the readout by `k` (`catReadout_phaseFault`), so it can only flip the
  reported outcome, which the repetition of the measurement corrects.
* **Non-transversal implementations.** With a cat state of `r m` qudits, the gate `i` of the `j`th
  copy of a circuit `g_1 ⋯ g_m` for `U` controlled by "cat value `> j`" implements `U^a` when all
  qudits carry `a` (`staircase_eq_pow`).
* **Clifford operators have finite order up to a phase** (`exists_pow_eq_smul_one_of_mem_clifford`,
  `exists_rephase_pow_eq_one`): `U^k = c · 1` for some `k ≥ 1`, so a rephased `U` has finite order
  and the qudit procedure applies. The book's justification "since `C_n` is a finite group" is
  incorrect as stated: the Clifford group contains every global phase, and `e^{i} · 1` has
  infinite order (`not_isOfFinOrder_phase`, `clifford_not_finite`).
* **Qubit case.** For `r = 2` the projectors `Π_c` of `V P V†` (`P` a Hermitian Pauli, `V`
  unitary) are the projectors `conjMeasProj V P c` used by
  `HierarchyTeleportation.magic_preparation_deterministic` (`eigProj_two_conj`): the qubit
  cat-state measurement realizes the Clifford measurements of Lemma 13.5.
* **The magic Bell state of Theorem 13.3** (`magicBell_deterministic`,
  `magicBell_postselected`, `magicBell_clifford`): measuring `U_1 = V (X X) V†` and
  `U_2 = V (Z Z) V†` with `V = I ⊗ T` on any input, and correcting by the Clifford `V Q V†`
  for a Pauli `Q` of the observed syndrome, gives `(I ⊗ T)|Φ⟩` (deterministic version); with all
  outcomes `+1` no correction is needed (post-selected version); the measured operators and the
  corrections are Clifford.

## Model

Unencoded Hilbert space; the data register is `∀ a : κ, Q a` (one local space per site, for
instance one qubit per site of a code block), the cat register `κ → ZMod r`. The controlled
gates are given by their action on cat basis states (`ctrlW`): for the cat basis state `c`, the
product of the commuting gates `C−W_a` is `⨂_a W_a^{c_a}`. Normalizations are omitted (the cat
state and the Fourier transform are unnormalized).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.4, Lemma 13.5 and eq. (13.19), Proposition 13.4, Section 13.2.2, Theorem 13.3.
-/

open Finset Matrix
open scoped Kronecker

namespace CliffordMeasurement

/-! ### Powers modulo `r` and spectral projectors -/

section Projectors

variable {r : ℕ} [NeZero r] {n : Type*} [Fintype n] [DecidableEq n]

/-- The value of an additive character on a sum is the product of its values. -/
theorem addChar_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- `U^b` for `b : ZMod r`, through the representative `b.val`. -/
def zpowMod (U : Matrix n n ℂ) (b : ZMod r) : Matrix n n ℂ := U ^ b.val

variable {U : Matrix n n ℂ}

omit [NeZero r] in
theorem pow_mod_of_pow_eq_one (hU : U ^ r = 1) (k : ℕ) : U ^ (k % r) = U ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k r, pow_add, pow_mul, hU, one_pow, one_mul]

theorem zpowMod_add (hU : U ^ r = 1) (b c : ZMod r) :
    zpowMod U (b + c) = zpowMod U b * zpowMod U c := by
  rw [zpowMod, ZMod.val_add, pow_mod_of_pow_eq_one hU, pow_add]
  rfl

omit [NeZero r] in
@[simp]
theorem zpowMod_zero : zpowMod U (0 : ZMod r) = 1 := by
  simp [zpowMod]

omit [NeZero r] in
theorem zpowMod_one (hU : U ^ r = 1) : zpowMod U (1 : ZMod r) = U := by
  rw [zpowMod, ZMod.val_one_eq_one_mod, pow_mod_of_pow_eq_one hU, pow_one]

/-- The primitive `r`-th root of unity as an additive character of `ZMod r`: `ω c = e^{2πi c/r}`. -/
noncomputable abbrev ω : AddChar (ZMod r) ℂ := ZMod.stdAddChar

/-- **The spectral projector of `U` for the eigenvalue `ω^c`** (`U^r = 1`):
`Π_c = r⁻¹ ∑_b ω^{-c b} U^b`. -/
noncomputable def eigProj (U : Matrix n n ℂ) (c : ZMod r) : Matrix n n ℂ :=
  (r : ℂ)⁻¹ • ∑ b : ZMod r, ω (-(c * b)) • zpowMod U b

omit [Fintype n] [DecidableEq n] in
theorem r_ne_zero : (r : ℂ) ≠ 0 := (Nat.cast_ne_zero (R := ℂ)).2 (NeZero.ne r)

omit [Fintype n] [DecidableEq n] in
theorem sum_mulShift_ω (k : ZMod r) :
    ∑ b : ZMod r, ω (b * k) = if k = 0 then (r : ℂ) else 0 := by
  rw [AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar r), ZMod.card]
  split_ifs <;> simp

/-- **`Π_c` is an eigenprojector**: `U Π_c = ω^c Π_c`. -/
theorem mul_eigProj (hU : U ^ r = 1) (c : ZMod r) : U * eigProj U c = ω c • eigProj U c := by
  have hshift : ∀ b : ZMod r, U * zpowMod U b = zpowMod U (1 + b) := fun b => by
    rw [zpowMod_add hU, zpowMod_one hU]
  have h : ∀ b : ZMod r, ω (-(c * b)) • zpowMod U (1 + b) =
      ω c • (ω (-(c * (1 + b))) • zpowMod U (1 + b)) := fun b => by
    rw [smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [eigProj, Matrix.mul_smul, Finset.mul_sum, smul_comm (ω c)]
  congr 1
  rw [Finset.smul_sum]
  simp_rw [Matrix.mul_smul, hshift, h]
  exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod r))
    (fun b => ω c • (ω (-(c * b)) • zpowMod U b))

/-- **The projectors `Π_c` sum to the identity** (the measurement is complete). -/
theorem sum_eigProj (U : Matrix n n ℂ) : ∑ c : ZMod r, eigProj U c = 1 := by
  simp only [eigProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ b : ZMod r, ∑ c : ZMod r, ω (-(c * b)) = if b = 0 then (r : ℂ) else 0 := by
    intro b
    have := sum_mulShift_ω (r := r) (-b)
    simp only [mul_neg, neg_eq_zero] at this
    exact this
  simp_rw [h, ite_smul, zero_smul]
  simp [smul_smul]

/-- Powers of `U` act on an eigenvector by the powers of its eigenvalue. -/
theorem zpowMod_mulVec_of_eigen {ψ : n → ℂ} {c : ZMod r} (h : U *ᵥ ψ = ω c • ψ) (b : ZMod r) :
    zpowMod U b *ᵥ ψ = ω (b * c) • ψ := by
  have hk : ∀ k : ℕ, (U ^ k) *ᵥ ψ = (ω c) ^ k • ψ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]
  rw [zpowMod, hk, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- **`Π_{c'}` on an eigenvector of eigenvalue `ω^c`** is the identity for `c' = c` and zero
otherwise. -/
theorem eigProj_mulVec_of_eigen {ψ : n → ℂ} {c : ZMod r} (h : U *ᵥ ψ = ω c • ψ) (c' : ZMod r) :
    eigProj U c' *ᵥ ψ = if c' = c then ψ else 0 := by
  rw [eigProj, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [Matrix.smul_mulVec, zpowMod_mulVec_of_eigen h, smul_smul, ← AddChar.map_add_eq_mul]
  have he : ∀ b : ZMod r, -(c' * b) + b * c = b * (c - c') := fun b => by ring
  simp_rw [he, ← Finset.sum_smul, sum_mulShift_ω, sub_eq_zero]
  by_cases hc : c = c'
  · subst hc
    simp [smul_smul]
  · simp [hc, Ne.symm hc]

/-- Powers of `U` act on `Π_c` by the powers of `ω^c`. -/
theorem zpowMod_mul_eigProj (hU : U ^ r = 1) (b c : ZMod r) :
    zpowMod U b * eigProj U c = ω (b * c) • eigProj U c := by
  have hk : ∀ k : ℕ, (U ^ k) * eigProj U c = (ω c) ^ k • eigProj U c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, mul_eigProj hU, smul_smul, pow_succ]
  rw [zpowMod, hk, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- `Π_c` applied to an eigenoperator of `U` (`U^b A = ω^{b c'} A`). -/
theorem eigProj_mul_of {A : Matrix n n ℂ} {c' : ZMod r}
    (hA : ∀ b, zpowMod U b * A = ω (b * c') • A) (c : ZMod r) :
    eigProj U c * A = if c = c' then A else 0 := by
  rw [eigProj, Matrix.smul_mul, Finset.sum_mul]
  simp_rw [Matrix.smul_mul, hA, smul_smul, ← AddChar.map_add_eq_mul]
  have he : ∀ b : ZMod r, -(c * b) + b * c' = b * (c' - c) := fun b => by ring
  simp_rw [he, ← Finset.sum_smul, sum_mulShift_ω, sub_eq_zero]
  by_cases hc : c = c'
  · subst hc
    simp [smul_smul]
  · simp [hc, Ne.symm hc]

/-- **The projectors are orthogonal idempotents**: `Π_c Π_{c'} = δ_{c c'} Π_c`. -/
theorem eigProj_mul_eigProj (hU : U ^ r = 1) (c c' : ZMod r) :
    eigProj U c * eigProj U c' = if c = c' then eigProj U c' else 0 :=
  eigProj_mul_of (zpowMod_mul_eigProj hU · c') c

/-- An eigenvector of eigenvalue `ω^c` lies in the range of `Π_c`. -/
theorem eigProj_mulVec_self_of_eigen {ψ : n → ℂ} {c : ZMod r} (h : U *ᵥ ψ = ω c • ψ) :
    eigProj U c *ᵥ ψ = ψ := by
  simp [eigProj_mulVec_of_eigen h]

omit [Fintype n] [DecidableEq n] in
/-- The values of `ω` lie on the unit circle: `ω̄ x = ω (-x)`. -/
theorem star_ω (x : ZMod r) : star (ω x) = ω (-x) := by
  have hpow : (ω x) ^ r = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hnorm : ‖ω x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow (NeZero.ne r)
  rw [AddChar.map_neg_eq_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
  simp

/-- For a unitary `U` with `U^r = 1`, `(U^b)† = U^{-b}`. -/
theorem zpowMod_conjTranspose (hUu : U ∈ Matrix.unitaryGroup n ℂ) (hU : U ^ r = 1) (b : ZMod r) :
    (zpowMod U b)ᴴ = zpowMod U (-b) := by
  have h1 : zpowMod U (-b) * zpowMod U b = 1 := by
    rw [← zpowMod_add hU, neg_add_cancel, zpowMod_zero]
  have h2 : (zpowMod U b)ᴴ * zpowMod U b = 1 :=
    Unitary.star_mul_self_of_mem ((Matrix.unitaryGroup n ℂ).pow_mem hUu b.val)
  have h3 : zpowMod U b * zpowMod U (-b) = 1 := mul_eq_one_comm.1 h1
  calc (zpowMod U b)ᴴ = (zpowMod U b)ᴴ * (zpowMod U b * zpowMod U (-b)) := by
        rw [h3, Matrix.mul_one]
    _ = zpowMod U (-b) := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- **The projectors are Hermitian** for a unitary `U` with `U^r = 1`: together with
`sum_eigProj` and `eigProj_mul_eigProj`, `{Π_c}` is a projective measurement. -/
theorem eigProj_conjTranspose (hUu : U ∈ Matrix.unitaryGroup n ℂ) (hU : U ^ r = 1)
    (c : ZMod r) : (eigProj U c)ᴴ = eigProj U c := by
  rw [eigProj, conjTranspose_smul, conjTranspose_sum]
  simp_rw [conjTranspose_smul, star_ω, zpowMod_conjTranspose hUu hU, neg_neg]
  have h := Equiv.sum_comp (Equiv.neg (ZMod r)) (fun b => ω (-(c * b)) • zpowMod U b)
  simp only [Equiv.neg_apply, mul_neg, neg_neg] at h
  rw [h]
  congr 1
  simp

/-- The squared norm of the projection: `‖Π_c ψ‖² = ⟨ψ, Π_c ψ⟩`. -/
theorem eigProj_dot (hUu : U ∈ Matrix.unitaryGroup n ℂ) (hU : U ^ r = 1) (ψ : n → ℂ)
    (c : ZMod r) :
    star (eigProj U c *ᵥ ψ) ⬝ᵥ (eigProj U c *ᵥ ψ) = star ψ ⬝ᵥ (eigProj U c *ᵥ ψ) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    eigProj_conjTranspose hUu hU, eigProj_mul_eigProj hU]
  simp

/-- **The outcome probabilities sum to one**: `∑_c ‖Π_c ψ‖² = ‖ψ‖²`. -/
theorem sum_eigProj_dot (hUu : U ∈ Matrix.unitaryGroup n ℂ) (hU : U ^ r = 1) (ψ : n → ℂ) :
    ∑ c : ZMod r, star (eigProj U c *ᵥ ψ) ⬝ᵥ (eigProj U c *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  simp_rw [eigProj_dot hUu hU, ← dotProduct_sum, ← Matrix.sum_mulVec, sum_eigProj,
    Matrix.one_mulVec]

end Projectors

/-! ### The qudit cat-state measurement of eq. (13.19) -/

section Cat

variable {r : ℕ} [NeZero r] {κ : Type*} [Fintype κ] [DecidableEq κ] {Q : κ → Type*}
  [∀ a, Fintype (Q a)] [∀ a, DecidableEq (Q a)]

/-- The transversal implementation of a power: `⨂_a W_a^k = (⨂_a W_a)^k`. -/
theorem piKron_pow (W : ∀ a, Matrix (Q a) (Q a) ℂ) (k : ℕ) :
    Matrix.piKronecker (fun a => W a ^ k) = Matrix.piKronecker W ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact Matrix.piKronecker_one
  | succ k ih => rw [pow_succ, ← ih, Matrix.piKronecker_mul]; simp only [pow_succ]

/-- **The qudit cat state** `∑_b |b b … b⟩` (unnormalized) next to the data `ψ`. -/
noncomputable def catInit (ψ : (∀ a, Q a) → ℂ) : (κ → ZMod r) × (∀ a, Q a) → ℂ :=
  fun p => ∑ b : ZMod r, if p.1 = (fun _ => b) then ψ p.2 else 0

/-- **The gates `C−W_a` of eq. (13.19)** between qudit `a` of the cat state and site `a` of the
block, all at once: on the cat basis state `c` they apply `⨂_a W_a^{c_a}`. -/
noncomputable def ctrlW (W : ∀ a, Matrix (Q a) (Q a) ℂ) :
    Matrix ((κ → ZMod r) × (∀ a, Q a)) ((κ → ZMod r) × (∀ a, Q a)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then Matrix.piKronecker (fun a => zpowMod (W a) (p.1 a)) p.2 q.2
    else 0

/-- The (unnormalized) inverse quantum Fourier transform of one qudit:
`|b⟩ ↦ ∑_m ω^{-m b} |m⟩`. -/
noncomputable def qftInv : Matrix (ZMod r) (ZMod r) ℂ :=
  Matrix.of fun m b => ω (-(m * b))

/-- The transversal inverse Fourier transform of the cat register. -/
noncomputable def qftAll : Matrix (κ → ZMod r) (κ → ZMod r) ℂ :=
  Matrix.piKronecker fun _ : κ => (qftInv : Matrix (ZMod r) (ZMod r) ℂ)

/-- **The state before the final measurement** of the cat qudits: the cat state, the gates
`C−W_a`, and the transversal inverse Fourier transform. -/
noncomputable def catReadout (W : ∀ a, Matrix (Q a) (Q a) ℂ) (ψ : (∀ a, Q a) → ℂ) :
    (κ → ZMod r) × (∀ a, Q a) → ℂ :=
  ((qftAll (r := r) (κ := κ)) ⊗ₖ (1 : Matrix (∀ a, Q a) (∀ a, Q a) ℂ)) *ᵥ
    (ctrlW W *ᵥ catInit ψ)

/-- A matrix acting on the first register only. -/
theorem kronecker_one_mulVec_apply' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (v : α × β → ℂ) (q : α × β) :
    ((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v) q = ∑ c, A q.1 c * v (c, q.2) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single q.2]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- On the cat state the controlled gates apply `U^b` to the data next to `|b … b⟩`. -/
theorem ctrlW_mulVec_catInit (W : ∀ a, Matrix (Q a) (Q a) ℂ) (ψ : (∀ a, Q a) → ℂ)
    (p : (κ → ZMod r) × (∀ a, Q a)) :
    (ctrlW W *ᵥ catInit ψ) p =
      ∑ b : ZMod r, if p.1 = (fun _ => b) then (zpowMod (Matrix.piKronecker W) b *ᵥ ψ) p.2 else 0
          := by
  simp only [mulVec, dotProduct, ctrlW, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp only [↓reduceIte, catInit, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : p.1 = fun _ => b
    · simp only [hb, ↓reduceIte, zpowMod, piKron_pow]
    · simp [hb]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

omit [DecidableEq κ] in
/-- The inverse Fourier transform of `|b … b⟩` at the outcome `m`: `ω^{-(∑ m) b}`. -/
theorem qftAll_const (m : κ → ZMod r) (b : ZMod r) :
    (qftAll (r := r) (κ := κ)) m (fun _ => b) = ω (-((∑ a, m a) * b)) := by
  rw [qftAll, Matrix.piKronecker_apply, Finset.sum_mul, ← Finset.sum_neg_distrib, addChar_sum]
  rfl

/-- **The cat-state circuit measures `U = ⨂_a W_a`** (eq. (13.19) and the inverse Fourier
readout): the amplitude at the measured cat values `m` and the data `x` is `r` times that of
`Π_{∑ m} ψ`, the projection of the input on the eigenspace of `U` for the eigenvalue
`ω^{∑ m}`. -/
theorem catReadout_apply (W : ∀ a, Matrix (Q a) (Q a) ℂ) (ψ : (∀ a, Q a) → ℂ)
    (m : κ → ZMod r) (x : ∀ a, Q a) :
    catReadout W ψ (m, x) = (r : ℂ) * (eigProj (Matrix.piKronecker W) (∑ a, m a) *ᵥ ψ) x := by
  rw [catReadout, kronecker_one_mulVec_apply']
  simp_rw [ctrlW_mulVec_catInit, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qftAll_const]
  rw [eigProj, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne r)), one_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- **Fault-free readout of an eigenvector** (Lemma 13.5): if `U ψ = ω^c ψ`, the outcome `m`
has nonzero amplitude only when `∑_a m_a = c`, and then the data is undisturbed: the sum of the
measured values modulo `r` is `c`. -/
theorem catReadout_of_eigen (W : ∀ a, Matrix (Q a) (Q a) ℂ) {ψ : (∀ a, Q a) → ℂ} {c : ZMod r}
    (h : Matrix.piKronecker W *ᵥ ψ = ω c • ψ) (m : κ → ZMod r) (x : ∀ a, Q a) :
    catReadout W ψ (m, x) = if ∑ a, m a = c then (r : ℂ) * ψ x else 0 := by
  rw [catReadout_apply, eigProj_mulVec_of_eigen h]
  split_ifs <;> simp

/-- **The circuit is the projective measurement of `U`**: an outcome whose sum `c` has
`Π_c ψ = 0` never occurs. -/
theorem catReadout_eq_zero_of_eigProj_eq_zero (W : ∀ a, Matrix (Q a) (Q a) ℂ)
    {ψ : (∀ a, Q a) → ℂ} {m : κ → ZMod r} (h : eigProj (Matrix.piKronecker W) (∑ a, m a) *ᵥ ψ = 0)
    (x : ∀ a, Q a) : catReadout W ψ (m, x) = 0 := by
  rw [catReadout_apply, h]
  simp

/-- **Fault propagation from the cat state** (proof of Lemma 13.5, "the same proof as the one
showing cat state measurement of Paulis is fault tolerant"): if the cat qudits carry `c`, which
differs from `b … b` on the sites `A = {a | c a ≠ b}`, the controlled gates apply `U^b` followed
by the operator `⨂_a F_a` with `F_a = 1` off `A`: each faulty cat qudit causes an error on one
site of the block only. -/
theorem ctrlBlock_eq_error_mul_pow {W : ∀ a, Matrix (Q a) (Q a) ℂ} (hW : ∀ a, W a ^ r = 1)
    (c : κ → ZMod r) (b : ZMod r) :
    Matrix.piKronecker (fun a => zpowMod (W a) (c a)) =
      Matrix.piKronecker (fun a => if c a = b then 1 else zpowMod (W a) (c a - b)) *
        zpowMod (Matrix.piKronecker W) b := by
  rw [zpowMod, ← piKron_pow, Matrix.piKronecker_mul]
  congr 1
  funext a
  split_ifs with h
  · rw [Matrix.one_mul, h]
    rfl
  · change zpowMod (W a) (c a) = zpowMod (W a) (c a - b) * zpowMod (W a) b
    rw [← zpowMod_add (hW a), sub_add_cancel]

/-- A phase fault `Z^k` on cat qudit `a₀` (before the Fourier transform). -/
noncomputable def phaseFault (a₀ : κ) (k : ZMod r) (v : (κ → ZMod r) × (∀ a, Q a) → ℂ) :
    (κ → ZMod r) × (∀ a, Q a) → ℂ :=
  fun p => ω (k * p.1 a₀) * v p

/-- **A phase fault on one cat qudit shifts the readout**: with `Z^k` on cat qudit `a₀`, the
amplitude at `m` is the fault-free amplitude at `m - k e_{a₀}`, whose sum is `∑ m - k`. Such a
fault only changes the reported outcome, which the repetition of the measurement handles. -/
theorem catReadout_phaseFault (W : ∀ a, Matrix (Q a) (Q a) ℂ) (ψ : (∀ a, Q a) → ℂ) (a₀ : κ)
    (k : ZMod r) (m : κ → ZMod r) (x : ∀ a, Q a) :
    (((qftAll (r := r) (κ := κ)) ⊗ₖ (1 : Matrix (∀ a, Q a) (∀ a, Q a) ℂ)) *ᵥ
        phaseFault a₀ k (ctrlW W *ᵥ catInit ψ)) (m, x) =
      catReadout W ψ (m - Pi.single a₀ k, x) := by
  rw [catReadout, kronecker_one_mulVec_apply', kronecker_one_mulVec_apply']
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [phaseFault, ← mul_assoc]
  congr 1
  simp only [qftAll, Matrix.piKronecker_apply, qftInv, Matrix.of_apply, ← addChar_sum,
    ← AddChar.map_add_eq_mul]
  congr 1
  have hs : ∑ a, (Pi.single a₀ k : κ → ZMod r) a * c a = k * c a₀ := by
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  simp only [Pi.sub_apply, sub_mul, neg_sub, Finset.sum_sub_distrib, hs]
  rw [Finset.sum_neg_distrib]
  ring

/-- The total weight of the outcomes `m` with `∑_a m_a = c`: the (unnormalized) probability that
the cat-state measurement reports `c`. -/
noncomputable def outcomeWeight (W : ∀ a, Matrix (Q a) (Q a) ℂ) (ψ : (∀ a, Q a) → ℂ)
    (c : ZMod r) : ℂ :=
  ∑ m ∈ univ.filter (fun m : κ → ZMod r => ∑ a, m a = c),
    ∑ x, star (catReadout W ψ (m, x)) * catReadout W ψ (m, x)

theorem outcomeWeight_eq (W : ∀ a, Matrix (Q a) (Q a) ℂ) (ψ : (∀ a, Q a) → ℂ) (c : ZMod r) :
    outcomeWeight W ψ c = (r : ℂ) ^ 2 *
      (univ.filter (fun m : κ → ZMod r => ∑ a, m a = c)).card *
      (star (eigProj (Matrix.piKronecker W) c *ᵥ ψ) ⬝ᵥ (eigProj (Matrix.piKronecker W) c *ᵥ ψ)) :=
          by
  have hterm : ∀ m ∈ univ.filter (fun m : κ → ZMod r => ∑ a, m a = c),
      ∑ x, star (catReadout W ψ (m, x)) * catReadout W ψ (m, x) =
        (r : ℂ) ^ 2 *
          (star (eigProj (Matrix.piKronecker W) c *ᵥ ψ) ⬝ᵥ (eigProj (Matrix.piKronecker W) c *ᵥ ψ))
              := by
    intro m hm
    have hmc : ∑ a, m a = c := (Finset.mem_filter.1 hm).2
    simp only [catReadout_apply, hmc, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_natCast]
    ring
  rw [outcomeWeight, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  ring

/-- All outcome sums are reached by equally many outcomes. -/
theorem card_fiber_eq [Nonempty κ] (c c' : ZMod r) :
    (univ.filter (fun m : κ → ZMod r => ∑ a, m a = c)).card =
      (univ.filter (fun m : κ → ZMod r => ∑ a, m a = c')).card := by
  obtain ⟨a₀⟩ := ‹Nonempty κ›
  have hs : ∀ (m : κ → ZMod r) (d : ZMod r),
      ∑ a, (m + (Pi.single a₀ d : κ → ZMod r)) a = ∑ a, m a + d := by
    intro m d
    simp [Finset.sum_add_distrib]
  refine Finset.card_nbij' (fun m => m + (Pi.single a₀ (c' - c) : κ → ZMod r))
    (fun m => m + (Pi.single a₀ (c - c') : κ → ZMod r)) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm ⊢
    rw [hs, hm]
    ring
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hm ⊢
    rw [hs, hm]
    ring
  · intro m _
    simp only [add_assoc, ← Pi.single_add, sub_add_sub_cancel, sub_self, Pi.single_zero,
      add_zero]
  · intro m _
    simp only [add_assoc, ← Pi.single_add, sub_add_sub_cancel, sub_self, Pi.single_zero,
      add_zero]

/-- **The cat-state circuit reports `c` with probability `‖Π_c ψ‖² / ‖ψ‖²`** (Born rule for the
measurement of `U`): the outcome weights are proportional to `‖Π_c ψ‖²` with a constant
independent of `c`. -/
theorem outcome_prob [Nonempty κ] (W : ∀ a, Matrix (Q a) (Q a) ℂ)
    (hUu : Matrix.piKronecker W ∈ Matrix.unitaryGroup (∀ a, Q a) ℂ) (hU : Matrix.piKronecker W ^ r
        = 1)
    (ψ : (∀ a, Q a) → ℂ) (c : ZMod r) :
    outcomeWeight W ψ c / ∑ c' : ZMod r, outcomeWeight W ψ c' =
      (star (eigProj (Matrix.piKronecker W) c *ᵥ ψ) ⬝ᵥ (eigProj (Matrix.piKronecker W) c *ᵥ ψ)) /
        (star ψ ⬝ᵥ ψ) := by
  set N := (univ.filter (fun m : κ → ZMod r => ∑ a, m a = 0)).card
  have hN : (N : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨0, ?_⟩)
    simp
  have hw : ∀ c' : ZMod r, outcomeWeight W ψ c' = (r : ℂ) ^ 2 * N *
      (star (eigProj (Matrix.piKronecker W) c' *ᵥ ψ) ⬝ᵥ (eigProj (Matrix.piKronecker W) c' *ᵥ ψ))
          := by
    intro c'
    rw [outcomeWeight_eq, card_fiber_eq c' 0]
  simp_rw [hw, ← Finset.mul_sum, sum_eigProj_dot hUu hU]
  have hr : (r : ℂ) ^ 2 * N ≠ 0 := mul_ne_zero (pow_ne_zero 2 (r_ne_zero (r := r))) hN
  rw [mul_div_mul_left _ _ hr]

end Cat

/-! ### Non-transversal implementations -/

section Staircase

variable {G : Type*} [Monoid G]

/-- The product of the copies `j < R` of `U`, copy `j` switched on when `j < a`, is
`U^{min a R}`. -/
theorem staircase_eq_pow_min (U : G) (a R : ℕ) :
    ((List.range R).map fun j => if j < a then U else 1).prod = U ^ min a R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    split_ifs with h
    · rw [min_eq_right h.le, min_eq_right (by omega), pow_succ]
    · rw [mul_one, min_eq_left (by omega), min_eq_left (by omega)]

/-- **The non-transversal Clifford measurement of Lemma 13.5**: with `R = r - 1` copies of a
circuit `g 0 ⋯ g (m - 1)` for `U` and a cat state of `R m` qudits, gate `i` of copy `j` controlled
by the cat qudit `(j, i)` and active when its value exceeds `j`, the circuit performs `U^a` when
all cat qudits carry `a ≤ R`: a conditional `U^a`, as for transversal gates. -/
theorem staircase_eq_pow (g : ℕ → G) (m R a : ℕ) (ha : a ≤ R) :
    ((List.range R).map fun j =>
        ((List.range m).map fun i => if j < a then g i else 1).prod).prod =
      ((List.range m).map g).prod ^ a := by
  have h : ∀ j, ((List.range m).map fun i => if j < a then g i else 1).prod =
      if j < a then ((List.range m).map g).prod else 1 := by
    intro j
    split_ifs <;> simp
  simp_rw [h]
  rw [staircase_eq_pow_min, min_eq_left ha]

end Staircase

/-! ### Clifford operators have finite order up to a phase -/

section FiniteOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coe_pow_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (k : ℕ) :
    ((U ^ k : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl

/-- **Every Clifford operator has finite order up to a phase**: `U^k = c · 1` for some `k ≥ 1`
(Lemma 13.5, "any `U ∈ C_n` has finite order"; the correct statement, since `C_n` is finite only
modulo phases, Section 13.2.2). -/
theorem exists_pow_eq_smul_one_of_mem_clifford {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford ι) :
    ∃ k : ℕ, 0 < k ∧ ∃ c : ℂ, (U : Matrix (ι → F2) (ι → F2) ℂ) ^ k = c • 1 := by
  obtain ⟨F, hF, hrep⟩ := Clifford.hierarchy_finite_mod_phase (ι := ι) 2
  have hmem : ∀ i : ℕ, U ^ i ∈ Clifford.hierarchy ι 2 := fun i =>
    Clifford.mem_hierarchy_two_iff.2 ((Clifford ι).pow_mem hU i)
  choose V hV c hc using fun i : ℕ => hrep (U ^ i) (hmem i)
  have : Finite F := hF.to_subtype
  obtain ⟨i, j, hij, hVij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨V i, hV i⟩ : F))
  have hVij' : V i = V j := congrArg Subtype.val hVij
  -- `U^i` and `U^j` are proportional; cancel the smaller power
  have hunit := coe_pow_unitaryGroup U
  have hci : ∀ i, c i ≠ 0 := fun i h0 => by
    have h := hc i
    rw [h0, zero_smul] at h
    have hu := Unitary.star_mul_self_of_mem (U ^ i).property
    rw [h, Matrix.mul_zero] at hu
    exact one_ne_zero hu.symm
  wlog hlt : i < j generalizing i j
  · exact this j i (Ne.symm hij) hVij.symm hVij'.symm (by omega)
  refine ⟨j - i, by omega, c j / c i, ?_⟩
  have hi := hc i
  have hj := hc j
  rw [hunit] at hi hj
  have hsplit : (U : Matrix (ι → F2) (ι → F2) ℂ) ^ j =
      (U : Matrix (ι → F2) (ι → F2) ℂ) ^ i * (U : Matrix (ι → F2) (ι → F2) ℂ) ^ (j - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le]
  have hinv : star ((U : Matrix (ι → F2) (ι → F2) ℂ) ^ i) *
      (U : Matrix (ι → F2) (ι → F2) ℂ) ^ i = 1 := by
    rw [← hunit]
    exact Unitary.star_mul_self_of_mem (U ^ i).property
  calc (U : Matrix (ι → F2) (ι → F2) ℂ) ^ (j - i)
      = star ((U : Matrix (ι → F2) (ι → F2) ℂ) ^ i) * (U : Matrix (ι → F2) (ι → F2) ℂ) ^ j := by
        rw [hsplit, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    _ = (c j / c i) • (star ((U : Matrix (ι → F2) (ι → F2) ℂ) ^ i) *
          (U : Matrix (ι → F2) (ι → F2) ℂ) ^ i) := by
        rw [hj, ← hVij', Matrix.mul_smul]
        have hV : (V i : Matrix (ι → F2) (ι → F2) ℂ) = (c i)⁻¹ •
            (U : Matrix (ι → F2) (ι → F2) ℂ) ^ i := by
          rw [hi, smul_smul, inv_mul_cancel₀ (hci i), one_smul]
        rw [hV, Matrix.mul_smul, smul_smul, div_eq_mul_inv]
    _ = (c j / c i) • 1 := by rw [hinv]

/-- **A rephased Clifford operator has finite order**: `(d U)^k = 1` for a phase `d`, and `d U`
is again Clifford with the same eigenvectors, so the qudit cat-state measurement of Lemma 13.5
applies to it with `r = k`. -/
theorem exists_rephase_pow_eq_one {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ Clifford ι) :
    ∃ k : ℕ, 0 < k ∧ ∃ d : ℂ, d ≠ 0 ∧ (d • (U : Matrix (ι → F2) (ι → F2) ℂ)) ^ k = 1 := by
  obtain ⟨k, hk, c, hc⟩ := exists_pow_eq_smul_one_of_mem_clifford hU
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hu := Unitary.star_mul_self_of_mem (U ^ k).property
    rw [coe_pow_unitaryGroup, hc, zero_smul, Matrix.mul_zero] at hu
    exact one_ne_zero hu.symm
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ hk
  refine ⟨k, hk, d, fun h0 => ?_, ?_⟩
  · rw [h0, zero_pow hk.ne'] at hd
    exact inv_ne_zero hc0 hd.symm
  · rw [smul_pow, hc, hd, smul_smul, inv_mul_cancel₀ hc0, one_smul]

/-- The global phase `e^{i} · 1` as a unitary. -/
noncomputable def phaseUnitary : Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨Complex.exp Complex.I • 1, by
    have hc : Complex.exp Complex.I * star (Complex.exp Complex.I) = 1 := by
      have : star (Complex.exp Complex.I) = Complex.exp (-Complex.I) := by
        rw [← Complex.conj_I, Complex.exp_conj]
        rfl
      rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, hc, one_smul]⟩

/-- The global phase `e^{i} · 1` is a Clifford operator. -/
theorem phaseUnitary_mem_clifford : (phaseUnitary : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  Universality.phase_mem_clifford rfl

/-- **The Clifford group has elements of infinite order**: no power `k ≥ 1` of the global phase
`e^{i} · 1` is the identity, because `π` is irrational. -/
theorem phaseUnitary_pow_ne_one {k : ℕ} (hk : 0 < k) :
    (phaseUnitary : Matrix.unitaryGroup (ι → F2) ℂ) ^ k ≠ 1 := by
  intro h
  have hm : (Complex.exp Complex.I ^ k • (1 : Matrix (ι → F2) (ι → F2) ℂ)) = 1 := by
    have := congrArg Subtype.val h
    rw [coe_pow_unitaryGroup] at this
    simpa [phaseUnitary, smul_pow] using this
  have h00 := congrFun (congrFun hm 0) 0
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ← Complex.exp_natCast_mul,
    Complex.exp_eq_one_iff] at h00
  obtain ⟨n, hn⟩ := h00
  have him : (k : ℝ) = n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
  have hn0 : (n : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at him
    exact absurd him (Nat.cast_ne_zero.2 hk.ne')
  apply irrational_pi
  refine ⟨(k : ℚ) / (2 * n), ?_⟩
  push_cast
  field_simp
  linarith

/-- The global phase `e^{i} · 1` does not have finite order. -/
theorem not_isOfFinOrder_phase :
    ¬ IsOfFinOrder (phaseUnitary : Matrix.unitaryGroup (ι → F2) ℂ) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨k, hk, h⟩
  exact phaseUnitary_pow_ne_one hk h

/-- **Erratum to the proof of Lemma 13.5**: the Clifford group is not finite (it contains every
global phase), so "any `U ∈ C_n` has finite order `r`, since `C_n` is a finite group" is not
correct as stated; the correct statement is `exists_pow_eq_smul_one_of_mem_clifford`. -/
theorem clifford_not_finite : ¬ Finite (Clifford ι) := by
  intro hfin
  have h := isOfFinOrder_of_finite (⟨phaseUnitary, phaseUnitary_mem_clifford⟩ : Clifford ι)
  rw [isOfFinOrder_iff_pow_eq_one] at h
  obtain ⟨k, hk, hpow⟩ := h
  exact phaseUnitary_pow_ne_one hk (congrArg Subtype.val hpow)

end FiniteOrder

/-! ### The qubit case and the magic Bell state -/

section Qubit

open HierarchyTeleportation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ω 1 = -1` for `r = 2`. -/
theorem ω_two_one : (ω : AddChar (ZMod 2) ℂ) 1 = -1 := by
  have hsq : (ω : AddChar (ZMod 2) ℂ) 1 * (ω : AddChar (ZMod 2) ℂ) 1 = 1 := by
    rw [← AddChar.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 from rfl, AddChar.map_zero_eq_one]
  have hne : (ω : AddChar (ZMod 2) ℂ) 1 ≠ 1 := by
    intro h
    rw [← AddChar.map_zero_eq_one (ω : AddChar (ZMod 2) ℂ)] at h
    exact absurd (ZMod.injective_stdAddChar h) (by decide)
  have hmul : ((ω : AddChar (ZMod 2) ℂ) 1 - 1) * ((ω : AddChar (ZMod 2) ℂ) 1 + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.1 hmul with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · linear_combination h

/-- **For `r = 2` the cat-state projectors are the measurement projectors of Lemma 13.5**: for a
Hermitian Pauli `P` and a unitary `V`, the projector `Π_c` of `U = V P V†` (an operator with
eigenvalues `±1`, so the qubit cat state suffices) is `conjMeasProj V P c`, the projector used in
`HierarchyTeleportation.magic_preparation_deterministic`. -/
theorem eigProj_two_conj {V : Matrix (ι → F2) (ι → F2) ℂ} (hV : V ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (P : Pauli ι) (c : F2) :
    eigProj (r := 2) (V * Pauli.toMatrix P * Vᴴ) c = conjMeasProj V P c := by
  have hV' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [eigProj, huniv, Finset.sum_pair (by decide), conjMeasProj, Pauli.measProj, toMatrix_signed]
  have h1 : zpowMod (V * Pauli.toMatrix P * Vᴴ) (1 : ZMod 2) = V * Pauli.toMatrix P * Vᴴ := by
    rw [zpowMod, show (1 : ZMod 2).val = 1 from rfl, pow_one]
  rw [h1, zpowMod_zero, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul,
    Matrix.add_mul, hV', Matrix.mul_smul, Matrix.smul_mul]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp
  · rw [show -((1 : ZMod 2) * 1) = 1 from rfl, ω_two_one, show (1 : ZMod 2).val = 1 from rfl]
    simp

open SmallExamples in
/-- **Lemma 13.5 for the magic Bell state of Theorem 13.3, deterministic version.** Let
`V = I ⊗ T` on two qubits and measure, on an arbitrary input `φ`, the Clifford operators
`U_1 = V (X X) V†` and `U_2 = V (Z Z) V†` (by `eigProj_two_conj`, with the qubit cat state of
`catReadout`), with outcomes `(-1)^{s i}`. For every Pauli `Q` of syndrome `s` the correction
`V Q V†` turns the post-measurement state into a multiple of the magic state `(I ⊗ T)|Φ⟩`. -/
theorem magicBell_deterministic (s : Fin 2 → F2) {Q : Pauli (Fin 2)}
    (hQ : pauliSyn (bellGens 0 0) Q = s) (φ : (Fin 2 → F2) → ℂ) :
    ∃ c : ℂ, (Clifford.tGate 1 * Pauli.toMatrix Q * (Clifford.tGate (1 : Fin 2))ᴴ) *ᵥ
        measureAll (Clifford.tGate 1) (bellGens 0 0) s [0, 1] φ =
      c • (Clifford.tGate (1 : Fin 2) *ᵥ SmallExamples.bellVec 0 0) := by
  have hξ : SmallExamples.bellVec 0 0 ∈ (bellCode 0 0).codeSpace := by
    rw [codeSpace_bellCode]
    exact Submodule.mem_span_singleton_self _
  have hξ0 : SmallExamples.bellVec 0 0 ≠ 0 := by
    intro h
    have := congrFun h ![0, 0]
    simp [SmallExamples.bellVec, CSSCode.basisVec] at this
  exact magic_preparation_deterministic (Clifford.tGate_mem_unitaryGroup 1)
    (bellCode_isBasis 0 0).isGeneratedBy.symm (numLogical_bellCode 0 0) hξ hξ0 s hQ
    (fun i => by fin_cases i <;> simp) φ

open SmallExamples in
/-- **Lemma 13.5 for the magic Bell state, post-selected version**: if both measured eigenvalues
are `+1`, the state is already a multiple of `(I ⊗ T)|Φ⟩`. -/
theorem magicBell_postselected (φ : (Fin 2 → F2) → ℂ) :
    ∃ c : ℂ, measureAll (Clifford.tGate 1) (bellGens 0 0) 0 [0, 1] φ =
      c • (Clifford.tGate (1 : Fin 2) *ᵥ SmallExamples.bellVec 0 0) := by
  have hQ : pauliSyn (bellGens 0 0) (1 : Pauli (Fin 2)) = 0 := by
    funext i
    simp [pauliSyn]
  obtain ⟨c, hc⟩ := magicBell_deterministic 0 hQ φ
  refine ⟨c, ?_⟩
  have hVV : Clifford.tGate (1 : Fin 2) * (Clifford.tGate (1 : Fin 2))ᴴ = 1 :=
    Unitary.mul_star_self_of_mem (Clifford.tGate_mem_unitaryGroup (1 : Fin 2))
  rw [← hc, map_one, Matrix.mul_one, hVV, Matrix.one_mulVec]

open SmallExamples in
/-- In the magic-state preparation of Theorem 13.3 by Lemma 13.5, the measured operators
`V M_i V†` and every correction `V Q V†` are Clifford, since `T ∈ C_3`. -/
theorem magicBell_clifford (Q : Pauli (Fin 2)) :
    (∀ i, teleportCorr ⟨Clifford.tGate (1 : Fin 2), Clifford.tGate_mem_unitaryGroup 1⟩
        (bellGens 0 0 i) ∈ Clifford (Fin 2)) ∧
      teleportCorr ⟨Clifford.tGate (1 : Fin 2), Clifford.tGate_mem_unitaryGroup 1⟩ Q ∈
        Clifford (Fin 2) :=
  magic_preparation_clifford (Clifford.tGate_mem_hierarchy_three 1) _ Q

end Qubit

end CliffordMeasurement
