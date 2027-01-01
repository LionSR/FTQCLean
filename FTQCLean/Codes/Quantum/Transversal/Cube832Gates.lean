/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.CCZ
import FTQCLean.Quantum.DecoherenceFree

/-!
# The logical gate table of the `[[8, 3, 2]]` cube code

The `[[8, 3, 2]]` cube code `quantumReedMuller_0_1_3` places one qubit on each vertex
`x : Fin 3 → ZMod 2` of the cube. Its logical basis state `|a₀, a₁, a₂⟩` is
`Cube832.logicalBasis a`, the uniform superposition of the two words `linWord a` and
`1 + linWord a`, where `linWord a x = a₀ x₀ + a₁ x₁ + a₂ x₂`. The logical `X̄ᵢ` is `X` on the face
`{x | xᵢ = 1}`.

This file records the in-block logical gate table of arXiv:2312.03982v1, Methods, paragraph
"[[8,3,2]] circuit implementation", as matrix identities `U * encoder = encoder * G` against the
encoder `Cube832.encoder`, whose column `a` is `logicalBasis a`.

* Uniform `T†` on all eight qubits acts as `CCZ · CZ₁₂ · CZ₁₃ · CZ₂₃ · Z₁ · Z₂ · Z₃`
  (`transversalTdag_mul_encoder`).
* `T` on the face `x₂ = 0` and `T†` on the face `x₂ = 1` acts as `CCZ · CZ₂₃ · CZ₁₃ · Z₃`
  (`topBottomT_mul_encoder`).
* `S` and `S†` on the even and odd vertices of the face `xₖ = 0` act as the logical `CZ` between the
  two other logical qubits (`faceS_mul_encoder`).
* The qubit permutation `x ↦ x + xₜ eₖ` (two transpositions) acts as the logical `CNOT` with control
  `k` and target `t` (`qubitPerm_mul_encoder`).

The logical qubits `L1, L2, L3` of the source are the indices `0, 1, 2` here. The source draws the
cube with numbered vertices; the identification of the source's "top row" with the face `x₂ = 0`
is a choice of drawing. The face `x₂ = 1` gives the same logical gate, since the source's gate is
invariant under exchanging `T` and `T†` faces (`topBottomT_swap_mul_encoder`).

The alternating `T / T†` pattern (logical `CCZ`) is `Cube832.transversalAltT_mulVec_logicalBasis`
in `FTQCLean.Codes.Quantum.Transversal.CCZ`.

## Main definitions

* `Qubit.eighthPhase k`: the one-qubit gate `diag(1, e^{iπk/4})`; `T`, `T†`, `S`, `S†` are
  `k = 1, -1, 2, -2`.
* `Cube832.phasePattern k`: `eighthPhase (k x)` on every vertex `x`.
* `Cube832.qubitPerm σ`: the permutation of the qubits along `σ`.
* `Cube832.encoder`: the encoding isometry (up to the normalization `√2`) of the three logical
  qubits.
-/

open Matrix

namespace Qubit

/-- The one-qubit diagonal gate `diag(1, e^{iπk/4})`: `T` for `k = 1`, `T†` for `k = -1`, `S` for
`k = 2`, `S†` for `k = -2` (arXiv:2312.03982v1, main text, "`T` is `π/4` phase gate"). -/
noncomputable def eighthPhase (k : ℤ) : Matrix F2 F2 ℂ :=
  diagonal fun b : F2 => Complex.exp ((k * b.val : ℤ) * (Real.pi / 4) * Complex.I)

end Qubit

namespace Cube832

/-- The transversal diagonal pattern applying `eighthPhase (k x)` to the qubit at the vertex `x`
of the cube. -/
noncomputable def phasePattern (k : (Fin 3 → ZMod 2) → ℤ) :
    Matrix ((Fin 3 → ZMod 2) → F2) ((Fin 3 → ZMod 2) → F2) ℂ :=
  piKron fun x => Qubit.eighthPhase (k x)

/-- The weight `∑ₓ k x · f x` of a word `f` under a phase pattern `k`. -/
def patternWeight (k : (Fin 3 → ZMod 2) → ℤ) (f : (Fin 3 → ZMod 2) → F2) : ℤ :=
  ∑ x, k x * (f x).val

/-- A transversal phase pattern is diagonal with phase `e^{iπ (∑ₓ k x f x)/4}` on `|f⟩`. -/
theorem phasePattern_eq_diagonal (k : (Fin 3 → ZMod 2) → ℤ) :
    phasePattern k = diagonal fun f =>
      Complex.exp ((patternWeight k f : ℂ) * (Real.pi / 4) * Complex.I) := by
  simp only [phasePattern, Qubit.eighthPhase]
  rw [DecoherenceFree.piKron_diagonal]
  congr 1
  funext f
  rw [← Complex.exp_sum, patternWeight, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]

/-- `e^{iπn/4} = (-1)^e` whenever `n ≡ 4e (mod 8)`. -/
theorem exp_mul_pi_div_four_of_modEq {n : ℤ} {e : F2} (h : n ≡ 4 * e.val [ZMOD 8]) :
    Complex.exp ((n : ℂ) * (Real.pi / 4) * Complex.I) = (-1 : ℂ) ^ e.val := by
  obtain ⟨q, hq⟩ := (Int.modEq_iff_dvd.1 h.symm)
  have hn : n = 4 * e.val + 8 * q := by omega
  have harg : (n : ℂ) * (Real.pi / 4) * Complex.I =
      (e.val : ℤ) * (Real.pi * Complex.I) + q * (2 * Real.pi * Complex.I) := by
    rw [hn]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_intCast_mul, Complex.exp_pi_mul_I,
    Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one, zpow_natCast]

/-- The only words of the coset `linWord a + C_X` of the `[[8, 3, 2]]` code are `linWord a` and
`1 + linWord a`. -/
theorem logicalBasis_apply (a : Fin 3 → F2) (f : (Fin 3 → ZMod 2) → F2) :
    logicalBasis a f = if f = linWord a ∨ f = 1 + linWord a then 1 else 0 := by
  simp only [logicalBasis, CSSCode.cosetState]
  have hiff : f - linWord a ∈ quantumReedMuller_0_1_3.C_X ↔
      f = linWord a ∨ f = 1 + linWord a := by
    constructor
    · intro hf
      by_cases h0 : f - linWord a = 0
      · exact Or.inl (sub_eq_zero.1 h0)
      · exact Or.inr (eq_add_of_sub_eq (eq_one_of_mem_reedMuller_zero hf h0))
    · rintro (rfl | rfl)
      · simp
      · rw [add_sub_cancel_right, quantumReedMuller_C_X, ← reedMullerMonomial_empty]
        exact reedMullerMonomial_mem_reedMuller le_rfl
  simp only [hiff]

/-- A diagonal gate whose phases agree, equal to `c`, on the two words of the coset of `|a⟩` acts
on `|a⟩` as the scalar `c`. -/
theorem diagonal_mulVec_logicalBasis {φ : ((Fin 3 → ZMod 2) → F2) → ℂ} {a : Fin 3 → F2} {c : ℂ}
    (h₀ : φ (linWord a) = c) (h₁ : φ (1 + linWord a) = c) :
    diagonal φ *ᵥ logicalBasis a = c • logicalBasis a := by
  ext f
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, logicalBasis_apply]
  split_ifs with hf
  · rcases hf with rfl | rfl
    · rw [h₀]
    · rw [h₁]
  · simp

/-- A phase pattern whose weights on the two words of `|a⟩` are both `≡ 4e (mod 8)` acts on `|a⟩`
as `(-1)^e`. -/
theorem phasePattern_mulVec_logicalBasis {k : (Fin 3 → ZMod 2) → ℤ} {a : Fin 3 → F2} {e : F2}
    (h₀ : patternWeight k (linWord a) ≡ 4 * e.val [ZMOD 8])
    (h₁ : patternWeight k (1 + linWord a) ≡ 4 * e.val [ZMOD 8]) :
    phasePattern k *ᵥ logicalBasis a = (-1 : ℂ) ^ e.val • logicalBasis a := by
  rw [phasePattern_eq_diagonal]
  exact diagonal_mulVec_logicalBasis (exp_mul_pi_div_four_of_modEq h₀)
    (exp_mul_pi_div_four_of_modEq h₁)

/-! ### The encoder -/

/-- The encoder of the `[[8, 3, 2]]` code: column `a` is the logical basis state `|a⟩`. It is an
isometry up to the factor `√2` (`star_logicalBasis_dotProduct_self`). -/
noncomputable def encoder : Matrix ((Fin 3 → ZMod 2) → F2) (Fin 3 → F2) ℂ :=
  of fun f a => logicalBasis a f

/-- A gate acting on every logical basis state `|a⟩` by the scalar `d a` satisfies
`U · encoder = encoder · diag(d)`. -/
theorem mul_encoder_eq_of_mulVec {U : Matrix ((Fin 3 → ZMod 2) → F2) ((Fin 3 → ZMod 2) → F2) ℂ}
    {d : (Fin 3 → F2) → ℂ} (h : ∀ a, U *ᵥ logicalBasis a = d a • logicalBasis a) :
    U * encoder = encoder * diagonal d := by
  ext f a
  rw [mul_diagonal]
  have := congrFun (h a) f
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, encoder, of_apply]
  rw [this, mul_comm]

/-- A logical diagonal gate given by the parity `g` is `diag((-1)^{g s})`. -/
private theorem diagonal_neg_one_pow_mul (g h : (Fin 3 → F2) → F2) :
    (diagonal fun s => (-1 : ℂ) ^ (g s).val) * (diagonal fun s => (-1 : ℂ) ^ (h s).val) =
      diagonal fun s => (-1 : ℂ) ^ (g s + h s).val := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext s
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (g s + h s).val)]
  congr 1
  rw [ZMod.val_add, Nat.mod_mod]

private theorem ccz_eq_parity (a b c : Fin 3) :
    Clifford.ccz a b c = diagonal fun s : Fin 3 → F2 => (-1 : ℂ) ^ (s a * s b * s c).val := by
  rw [Clifford.ccz]
  congr 1
  funext s
  rcases F2.eq_zero_or_eq_one (s a) with ha | ha <;>
    rcases F2.eq_zero_or_eq_one (s b) with hb | hb <;>
    rcases F2.eq_zero_or_eq_one (s c) with hc | hc <;>
    simp [ha, hb, hc, show (1 : F2).val = 1 from rfl]

private theorem cz_eq_parity (a b : Fin 3) :
    Clifford.cz a b = diagonal fun s : Fin 3 → F2 => (-1 : ℂ) ^ (s a * s b).val := by
  rw [Clifford.cz]
  congr 1
  funext s
  rcases F2.eq_zero_or_eq_one (s a) with ha | ha <;>
    rcases F2.eq_zero_or_eq_one (s b) with hb | hb <;>
    simp [ha, hb, show (1 : F2).val = 1 from rfl]

private theorem z_eq_parity (j : Fin 3) :
    Pauli.toMatrix (Pauli.Z j) = diagonal fun s : Fin 3 → F2 => (-1 : ℂ) ^ (s j).val := by
  ext t s
  rw [Pauli.toMatrix_Z_apply, diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-! ### Uniform `T†`: `CCZ · CZ₁₂ · CZ₁₃ · CZ₂₃ · Z₁ · Z₂ · Z₃` -/

/-- Uniform `T†` on all eight qubits of the cube. -/
def uniformTdag : (Fin 3 → ZMod 2) → ℤ := fun _ => -1

/-- The logical parity of uniform `T†`: `a₀a₁a₂ + a₀a₁ + a₀a₂ + a₁a₂ + a₀ + a₁ + a₂`, which is the
disjunction `a₀ ∨ a₁ ∨ a₂`. -/
def uniformTdagParity (a : Fin 3 → F2) : F2 :=
  a 0 * a 1 * a 2 + a 0 * a 1 + a 0 * a 2 + a 1 * a 2 + a 0 + a 1 + a 2

/-- The weights of the words of the cube code and of their complements under uniform `T†`. -/
theorem uniformTdag_weights : ∀ a : Fin 3 → F2,
    patternWeight uniformTdag (linWord a) ≡ 4 * (uniformTdagParity a).val [ZMOD 8] ∧
      patternWeight uniformTdag (1 + linWord a) ≡ 4 * (uniformTdagParity a).val [ZMOD 8] := by
  unfold Int.ModEq
  decide

/-- Uniform `T†` acts on `|a⟩` as `(-1)^{a₀ ∨ a₁ ∨ a₂}`. -/
theorem uniformTdag_mulVec_logicalBasis (a : Fin 3 → F2) :
    phasePattern uniformTdag *ᵥ logicalBasis a =
      (-1 : ℂ) ^ (uniformTdagParity a).val • logicalBasis a :=
  phasePattern_mulVec_logicalBasis (uniformTdag_weights a).1 (uniformTdag_weights a).2

/-- **Uniform `T†` on the `[[8, 3, 2]]` code** (arXiv:2312.03982v1, Methods, "[[8,3,2]] circuit
implementation"): applying `T†` to every physical qubit implements the logical gate
`CCZ_{L1,L2,L3} · CZ_{L1,L2} · CZ_{L1,L3} · CZ_{L2,L3} · Z_{L1} · Z_{L2} · Z_{L3}`. -/
theorem transversalTdag_mul_encoder :
    phasePattern uniformTdag * encoder =
      encoder * (Clifford.ccz (0 : Fin 3) 1 2 * Clifford.cz (0 : Fin 3) 1 *
        Clifford.cz (0 : Fin 3) 2 * Clifford.cz (1 : Fin 3) 2 *
        Pauli.toMatrix (Pauli.Z (0 : Fin 3)) * Pauli.toMatrix (Pauli.Z (1 : Fin 3)) *
        Pauli.toMatrix (Pauli.Z (2 : Fin 3))) := by
  rw [mul_encoder_eq_of_mulVec uniformTdag_mulVec_logicalBasis, ccz_eq_parity, cz_eq_parity,
    cz_eq_parity, cz_eq_parity, z_eq_parity, z_eq_parity, z_eq_parity]
  simp only [diagonal_neg_one_pow_mul]
  rfl

/-! ### `T` on the top face, `T†` on the bottom face: `CCZ · CZ₂₃ · CZ₁₃ · Z₃` -/

/-- `T` on the face `x₂ = 0` and `T†` on the face `x₂ = 1`. -/
def topBottomT : (Fin 3 → ZMod 2) → ℤ := fun x => if x 2 = 0 then 1 else -1

/-- `T†` on the face `x₂ = 0` and `T` on the face `x₂ = 1`. -/
def topBottomTSwap : (Fin 3 → ZMod 2) → ℤ := fun x => if x 2 = 0 then -1 else 1

/-- The logical parity of `topBottomT`: `a₀a₁a₂ + a₁a₂ + a₀a₂ + a₂ = a₂ (1 + a₀)(1 + a₁)`. -/
def topBottomTParity (a : Fin 3 → F2) : F2 :=
  a 0 * a 1 * a 2 + a 1 * a 2 + a 0 * a 2 + a 2

private theorem topBottomT_weights : ∀ a : Fin 3 → F2,
    (patternWeight topBottomT (linWord a) ≡ 4 * (topBottomTParity a).val [ZMOD 8] ∧
      patternWeight topBottomT (1 + linWord a) ≡ 4 * (topBottomTParity a).val [ZMOD 8]) ∧
    (patternWeight topBottomTSwap (linWord a) ≡ 4 * (topBottomTParity a).val [ZMOD 8] ∧
      patternWeight topBottomTSwap (1 + linWord a) ≡ 4 * (topBottomTParity a).val [ZMOD 8]) := by
  unfold Int.ModEq
  decide

private theorem topBottom_logical :
    Clifford.ccz (0 : Fin 3) 1 2 * Clifford.cz (1 : Fin 3) 2 * Clifford.cz (0 : Fin 3) 2 *
        Pauli.toMatrix (Pauli.Z (2 : Fin 3)) =
      diagonal fun s : Fin 3 → F2 => (-1 : ℂ) ^ (topBottomTParity s).val := by
  rw [ccz_eq_parity, cz_eq_parity, cz_eq_parity, z_eq_parity]
  simp only [diagonal_neg_one_pow_mul]
  rfl

/-- **`T` top, `T†` bottom on the `[[8, 3, 2]]` code** (arXiv:2312.03982v1, Methods, "[[8,3,2]]
circuit implementation"): `T` on one face and `T†` on the opposite face implements
`CCZ_{L1,L2,L3} · CZ_{L2,L3} · CZ_{L1,L3} · Z_{L3}`. -/
theorem topBottomT_mul_encoder :
    phasePattern topBottomT * encoder =
      encoder * (Clifford.ccz (0 : Fin 3) 1 2 * Clifford.cz (1 : Fin 3) 2 *
        Clifford.cz (0 : Fin 3) 2 * Pauli.toMatrix (Pauli.Z (2 : Fin 3))) := by
  rw [topBottom_logical]
  exact mul_encoder_eq_of_mulVec fun a =>
    phasePattern_mulVec_logicalBasis (topBottomT_weights a).1.1 (topBottomT_weights a).1.2

/-- The same logical gate results when the roles of the two faces are exchanged. -/
theorem topBottomT_swap_mul_encoder :
    phasePattern topBottomTSwap * encoder =
      encoder * (Clifford.ccz (0 : Fin 3) 1 2 * Clifford.cz (1 : Fin 3) 2 *
        Clifford.cz (0 : Fin 3) 2 * Pauli.toMatrix (Pauli.Z (2 : Fin 3))) := by
  rw [topBottom_logical]
  exact mul_encoder_eq_of_mulVec fun a =>
    phasePattern_mulVec_logicalBasis (topBottomT_weights a).2.1 (topBottomT_weights a).2.2

/-! ### `S / S†` on a face: logical `CZ` -/

/-- `S` on the even vertices and `S†` on the odd vertices of the face `xₖ = 0`, the identity on the
opposite face. -/
def faceS (k : Fin 3) : (Fin 3 → ZMod 2) → ℤ := fun x =>
  if x k = 0 then (if x 0 + x 1 + x 2 = 0 then 2 else -2) else 0

private theorem faceS_weights : ∀ (k : Fin 3) (a : Fin 3 → F2),
    patternWeight (faceS k) (linWord a) ≡ 4 * (a (k + 1) * a (k + 2)).val [ZMOD 8] ∧
      patternWeight (faceS k) (1 + linWord a) ≡ 4 * (a (k + 1) * a (k + 2)).val [ZMOD 8] := by
  unfold Int.ModEq
  decide

/-- **In-block logical `CZ` on the `[[8, 3, 2]]` code** (arXiv:2312.03982v1, Methods, "[[8,3,2]]
circuit implementation": "`CZ_{Li,Lj}` can be realized by `S`, `S†` gates on the face corresponding
to logical qubit `L_k`"): the alternating `S / S†` pattern on the face `xₖ = 0` implements the
logical `CZ` between the logical qubits `k + 1` and `k + 2`. -/
theorem faceS_mul_encoder (k : Fin 3) :
    phasePattern (faceS k) * encoder = encoder * Clifford.cz (k + 1) (k + 2) := by
  rw [cz_eq_parity]
  exact mul_encoder_eq_of_mulVec fun a =>
    phasePattern_mulVec_logicalBasis (faceS_weights k a).1 (faceS_weights k a).2

/-! ### `CNOT` by a qubit permutation -/

/-- The permutation of the physical qubits along `σ`: `(qubitPerm σ ψ) f = ψ (f ∘ σ)`, i.e. the
qubit at the vertex `σ x` is moved to the vertex `x`. -/
def qubitPerm (σ : Equiv.Perm (Fin 3 → ZMod 2)) :
    Matrix ((Fin 3 → ZMod 2) → F2) ((Fin 3 → ZMod 2) → F2) ℂ :=
  of fun f' f => if f = f' ∘ σ then 1 else 0

theorem qubitPerm_mulVec (σ : Equiv.Perm (Fin 3 → ZMod 2)) (ψ : ((Fin 3 → ZMod 2) → F2) → ℂ) :
    qubitPerm σ *ᵥ ψ = fun f => ψ (f ∘ σ) := by
  ext f
  simp [qubitPerm, mulVec, dotProduct]

/-- The vertex map `x ↦ x + xₜ eₖ`: it exchanges the two pairs of vertices of the face `xₜ = 1`
that differ in the coordinate `k`. -/
def cnotVertexMap (k t : Fin 3) (x : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  Function.update x k (x k + x t)

private theorem cnotVertexMap_involutive : ∀ (k t : Fin 3), k ≠ t →
    ∀ x, cnotVertexMap k t (cnotVertexMap k t x) = x := by
  decide

/-- The qubit permutation of the logical `CNOT` with control `k` and target `t`. -/
def cnotPerm (k t : Fin 3) (h : k ≠ t) : Equiv.Perm (Fin 3 → ZMod 2) where
  toFun := cnotVertexMap k t
  invFun := cnotVertexMap k t
  left_inv := cnotVertexMap_involutive k t h
  right_inv := cnotVertexMap_involutive k t h

private theorem linWord_comp_cnotVertexMap : ∀ (k t : Fin 3), k ≠ t → ∀ (a : Fin 3 → F2) x,
    linWord a (cnotVertexMap k t x) = linWord (Function.update a t (a t + a k)) x := by
  decide

private theorem one_add_linWord_comp_cnotVertexMap : ∀ (k t : Fin 3), k ≠ t →
    ∀ (a : Fin 3 → F2) x,
      (1 + linWord a) (cnotVertexMap k t x) =
        (1 + linWord (Function.update a t (a t + a k))) x := by
  decide

/-- The permutation acts on the logical basis as the logical `CNOT`. -/
theorem qubitPerm_mulVec_logicalBasis (k t : Fin 3) (h : k ≠ t) (a : Fin 3 → F2) :
    qubitPerm (cnotPerm k t h) *ᵥ logicalBasis a =
      logicalBasis (Function.update a t (a t + a k)) := by
  rw [qubitPerm_mulVec]
  ext f
  rw [logicalBasis_apply, logicalBasis_apply]
  have hiff : ∀ g : (Fin 3 → ZMod 2) → F2, f ∘ cnotPerm k t h = g ∘ cnotPerm k t h ↔ f = g :=
    fun g => (Equiv.surjective _).injective_comp_right.eq_iff
  have h₀ : linWord a = linWord (Function.update a t (a t + a k)) ∘ cnotPerm k t h := by
    funext x
    have := linWord_comp_cnotVertexMap k t h a (cnotVertexMap k t x)
    rw [cnotVertexMap_involutive k t h] at this
    exact this
  have h₁ : 1 + linWord a = (1 + linWord (Function.update a t (a t + a k))) ∘ cnotPerm k t h := by
    funext x
    have := one_add_linWord_comp_cnotVertexMap k t h a (cnotVertexMap k t x)
    rw [cnotVertexMap_involutive k t h] at this
    exact this
  rw [h₁, h₀]
  simp only [hiff]

/-- **Logical `CNOT` by qubit permutation on the `[[8, 3, 2]]` code** (arXiv:2312.03982v1, Methods,
"[[8,3,2]] circuit implementation": swapping the qubits `4 ↔ 8` and `3 ↔ 7` gives
`X_{L1} ↦ X_{L1} X_{L2}` and `Z_{L2} ↦ Z_{L2} Z_{L1}`): the permutation `cnotPerm k t` implements
the logical `CNOT` with control `k` and target `t`. -/
theorem qubitPerm_mul_encoder (k t : Fin 3) (h : k ≠ t) :
    qubitPerm (cnotPerm k t h) * encoder = encoder * Clifford.cnot k t := by
  ext f a
  have := congrFun (qubitPerm_mulVec_logicalBasis k t h a) f
  simp only [mulVec, dotProduct] at this
  simp only [Matrix.mul_apply, encoder, of_apply, this, Clifford.cnot, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Cube832
