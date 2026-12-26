/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.RotatedCSS
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Clifford.Matrix.Gates

/-!
# Transversal `H_XY` on self-dual CSS codes and color codes

Gidney–Shutty–Jones, *Magic state cultivation*, arXiv:2409.17595, §2.3 and errata. The one-qubit
gate `H_XY = (X + Y)/√2 = [[0, e^{-iπ/4}], [e^{iπ/4}, 0]]` is `RotatedCSS.aMat omega8` (the same
operator `A` as in Bravyi–Kitaev, quant-ph/0403025, §6), and `H_XY^{⊗n}` is
`RotatedCSS.rotOp (aMat omega8) 1`.

* `HXY.hxy_mulVec_apply`: `Z(c) H_XY^{⊗n} ψ` at `y` is `ω^{4 (c·y) + n + 6 |y + 1|} ψ(y + 1)`.
* `HXY.mem_codeSpace_hxy`: for a CSS code with `1 ∈ C_Z^⊥` and `C_X ⊆ C_Z`, and `c` with
  `|u| + 2 (c·u) ≡ 0 (mod 4)` for every `u ∈ C_X`, the operator `Z(c) H_XY^{⊗n}` maps the code
  space into itself.
* `HXY.swap_mulVec_cnot_mulVec_plus`: `CNOT_{p→d} (|+⟩_p ⊗ |ψ⟩)` is invariant under swapping the
  qubits `p` and `d` (Gidney–Shutty–Jones, double checking with time reversal).
* `HXY.hxy_mem_codeSpace_colorCode`: on a 2D color code whose faces all have size divisible
  by `4`, `H_XY^{⊗n}` preserves the code space.

**Scope restriction (sufficient direction only):** the converse (if some face has size
`≡ 2 (mod 4)`, `H_XY^{⊗n}` does not preserve the code space), the reduction of the condition on
`C_X` to the faces, and the logical action are not proved here; see
`docs/paper-gaps/gsj24_transversal_hxy.tex`.
-/

namespace HXY

open Matrix MagicTwirl RotatedCSS

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `X(u)` translates a vector: `(X(u) w)(y) = w(y + u)` (Gidney–Shutty–Jones, arXiv:2409.17595,
§2.3; standard Pauli action). -/
theorem rotOp_sigmaX_mulVec_apply (u : ι → F2) (w : (ι → F2) → ℂ) (y : ι → F2) :
    (rotOp sigmaX u *ᵥ w) y = w (y + u) := by
  rw [rotOp_sigmaX]
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (y + u)]
  · rw [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, add_assoc,
      F2.vec_add_self, add_zero, ite_eq_left rfl, zero_dotProduct]
    simp [show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, GenPauli.ofX_x, ite_eq_right, zero_mul]
    intro hts
    apply hs
    rw [hts, add_assoc, F2.vec_add_self, add_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype ι] [DecidableEq ι] in
/-- Powers of an eighth root of unity depend on the exponent modulo `8` (used for the phases of
`H_XY^{⊗n}`, Gidney–Shutty–Jones, arXiv:2409.17595, §2.3). -/
theorem pow_eq_pow_of_mod_eq {ω : ℂ} (hω : ω ^ 8 = 1) {A B : ℕ} (h : A % 8 = B % 8) :
    ω ^ A = ω ^ B := by
  rw [← Nat.div_add_mod A 8, ← Nat.div_add_mod B 8, pow_add, pow_add, pow_mul, pow_mul, hω,
    one_pow, one_pow, h]

/-- `(e^{iπ/4})^4 = -1` (Gidney–Shutty–Jones, arXiv:2409.17595, §2.3, the phases of `H_XY`). -/
theorem omega8_pow_four : omega8 ^ 4 = -1 := by
  rw [omega8, ← Complex.exp_natCast_mul, show ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

/-- The action of `Z(c) H_XY^{⊗n}`, with `H_XY = [[0, ω^7], [ω, 0]]` and `ω^4 = -1`:
`(Z(c) H_XY^{⊗n} ψ)(y) = ω^{4 (c·y) + n + 6 |y + 1|} ψ(y + 1)` (Gidney–Shutty–Jones,
arXiv:2409.17595, §2.3: `H_XY X H_XY = Y`, `H_XY Z H_XY = -Z`). -/
theorem hxy_mulVec_apply {ω : ℂ} (hω4 : ω ^ 4 = -1) (c : ι → F2) (ψ : (ι → F2) → ℂ)
    (y : ι → F2) :
    (rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ)) y =
      ω ^ (4 * (c ⬝ᵥ y).val + (Fintype.card ι + 6 * hammingNorm (y + 1))) * ψ (y + 1) := by
  rw [rotOp_sigmaZ_mulVec_apply, rotOp_aMat, ← mulVec_mulVec, rotOp_sigmaX_mulVec_apply,
    mulVec_diagonal, aPhase_eq_pow, sum_aExp, ← hω4, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 3
  simp [hammingNorm]

/-- **Transversal `H_XY` with a `Z(c)` correction preserves a self-dual-type CSS code**
(Gidney–Shutty–Jones, arXiv:2409.17595, §2.3 and errata): if `1 ∈ C_Z^⊥`, `C_X ⊆ C_Z`, and
`|u| + 2 (c·u) ≡ 0 (mod 4)` for every `u ∈ C_X`, then `Z(c) H_XY^{⊗n}` maps the code space into
itself. Here `H_XY = [[0, ω^7], [ω, 0]]` for any `ω` with `ω^4 = -1`. -/
theorem mem_codeSpace_hxy {C : CSSCode ι} (h1 : (1 : ι → F2) ∈ C.C_Z.dual) (h2 : C.C_X ≤ C.C_Z)
    {ω : ℂ} (hω4 : ω ^ 4 = -1) {c : ι → F2}
    (hc : ∀ u ∈ C.C_X, 4 ∣ hammingNorm u + 2 * (c ⬝ᵥ u).val) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) :
    rotOp sigmaZ c *ᵥ (rotOp (aMat ω) 1 *ᵥ ψ) ∈ C.toStabCode.codeSpace := by
  have hω8 : ω ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, hω4]; norm_num
  rw [← inSyndrome_zero_iff_mem_codeSpace] at hψ ⊢
  obtain ⟨hZ, hX⟩ := hψ
  simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_smul] at hZ hX
  have hdual {y : ι → F2} (hy : ψ (y + 1) ≠ 0) : y + 1 ∈ C.C_Z.dual :=
    mem_dual_of_rotOp_sigmaZ hZ hy
  refine ⟨fun v hv => ?_, fun u hu => ?_⟩ <;>
    simp only [zero_dotProduct, ZMod.val_zero, pow_zero, one_smul]
  · funext y
    rw [rotOp_sigmaZ_mulVec_apply]
    by_cases hy : ψ (y + 1) = 0
    · rw [hxy_mulVec_apply hω4, hy, mul_zero, mul_zero]
    · have hy' : y ∈ C.C_Z.dual := by
        have := C.C_Z.dual.add_mem (hdual hy) h1
        rwa [add_assoc, F2.vec_add_self, add_zero] at this
      rw [LinearCode.mem_dual.1 hy' v hv, ZMod.val_zero, pow_zero, one_mul]
  · funext y
    have hψu : ψ (y + u + 1) = ψ (y + 1) := by
      have := congrFun (hX u hu) (y + 1)
      rw [rotOp_sigmaX_mulVec_apply] at this
      rwa [add_right_comm]
    rw [rotOp_sigmaX_mulVec_apply, hxy_mulVec_apply hω4, hxy_mulVec_apply hω4, hψu]
    by_cases hy : ψ (y + 1) = 0
    · rw [hy, mul_zero, mul_zero]
    congr 1
    refine pow_eq_pow_of_mod_eq hω8 ?_
    have hadd := hammingNorm_add_add_two_mul (y + 1) u
    rw [add_right_comm] at hadd
    have heven : 2 ∣ hammingNorm (fun i => (y + 1) i * u i) := by
      have h0 : (y + 1) ⬝ᵥ u = 0 := by
        rw [dotProduct_comm]; exact LinearCode.mem_dual.1 (hdual hy) u (h2 hu)
      rw [dotProduct_eq_hammingNorm_mul] at h0
      exact (ZMod.natCast_eq_zero_iff _ _).1 h0
    have hcv : (c ⬝ᵥ (y + u)).val = ((c ⬝ᵥ y).val + (c ⬝ᵥ u).val) % 2 := by
      rw [dotProduct_add, ZMod.val_add]
    have hcu := hc u hu
    have hb := ZMod.val_lt (c ⬝ᵥ u)
    have ha := ZMod.val_lt (c ⬝ᵥ y)
    omega

/-- **Transversal `H_XY` on a doubly even 2D color code** (Gidney–Shutty–Jones,
arXiv:2409.17595, §2.3): if every face has size divisible by `4`, then `H_XY^{⊗n}` maps the code
space into itself, `H_XY = (X + Y)/√2 = aMat omega8`. -/
theorem hxy_mem_codeSpace_colorCode {V F : Type} [Fintype V] [DecidableEq V] [Fintype F]
    [DecidableEq F] (K : ColorComplex2D V F) (h4 : K.IsDoublyEvenFaces)
    {ψ : (V → F2) → ℂ} (hψ : ψ ∈ K.toStabCode.codeSpace) :
    rotOp (aMat omega8) 1 *ᵥ ψ ∈ K.toStabCode.codeSpace := by
  have := mem_codeSpace_hxy (C := K.toCSSCode) K.one_mem_dual_C_X le_rfl omega8_pow_four
    (c := 0) (fun u hu => by simpa using K.isDoublyEven h4 u hu) hψ
  rwa [rotOp_zero, one_mulVec] at this

omit [Fintype ι] in
/-- The controlled-NOT is its own inverse on basis labels: `s' = CNOT(s)` iff `s = CNOT(s')`
(Gidney–Shutty–Jones, arXiv:2409.17595, double checking with time reversal). -/
theorem cnot_eq_iff {c t : ι} (hct : c ≠ t) (s s' : ι → F2) :
    s' = Function.update s t (s t + s c) ↔ s = Function.update s' t (s' t + s' c) := by
  have key : ∀ s s' : ι → F2, s' = Function.update s t (s t + s c) →
      s = Function.update s' t (s' t + s' c) := by
    rintro s s' rfl
    funext i
    by_cases hi : i = t
    · subst hi
      simp [hct, add_assoc, CharTwo.add_self_eq_zero]
    · simp [hi]
  exact ⟨key s s', key s' s⟩

/-- `(CNOT_{c→t} w)(s') = w(CNOT(s'))` (Gidney–Shutty–Jones, arXiv:2409.17595, double checking
with time reversal; Gottesman, eq. (6.11)). -/
theorem cnot_mulVec_apply {c t : ι} (hct : c ≠ t) (w : (ι → F2) → ℂ) (s' : ι → F2) :
    (Clifford.cnot c t *ᵥ w) s' = w (Function.update s' t (s' t + s' c)) := by
  simp only [mulVec, dotProduct, Clifford.cnot, of_apply, cnot_eq_iff hct _ s', ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `(SWAP_{a,b} w)(s') = w(s' ∘ (a b))` (Gidney–Shutty–Jones, arXiv:2409.17595, double checking
with time reversal; Gottesman, eq. (6.19)). -/
theorem swap_mulVec_apply (a b : ι) (w : (ι → F2) → ℂ) (s' : ι → F2) :
    (Clifford.swap a b *ᵥ w) s' = w (s' ∘ Equiv.swap a b) := by
  have h : ∀ s : ι → F2, s' = s ∘ Equiv.swap a b ↔ s = s' ∘ Equiv.swap a b := by
    intro s; constructor <;> rintro rfl <;> funext i <;> simp
  simp only [mulVec, dotProduct, Clifford.swap, of_apply, h, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **`CNOT_{p→d}(|+⟩_p ⊗ |ψ⟩)` is swap-symmetric** (Gidney–Shutty–Jones, arXiv:2409.17595,
double checking with time reversal): a state that does not depend on the bit at `p`, that is
`|+⟩_p` (up to the factor `√2`) times a state `g` of the other qubits, is mapped by `CNOT_{p→d}`
to a state invariant under the swap of `p` and `d`. -/
theorem swap_mulVec_cnot_mulVec_plus {p d : ι} (hpd : p ≠ d) (g : (ι → F2) → ℂ) :
    Clifford.swap p d *ᵥ (Clifford.cnot p d *ᵥ fun s => g (Function.update s p 0)) =
      Clifford.cnot p d *ᵥ fun s => g (Function.update s p 0) := by
  funext s'
  rw [swap_mulVec_apply, cnot_mulVec_apply hpd, cnot_mulVec_apply hpd]
  congr 1
  funext i
  by_cases hp : i = p
  · subst hp; simp
  by_cases hd : i = d
  · subst hd; simp [hp, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  · simp [hp, hd, Equiv.swap_apply_of_ne_of_ne hp hd]

end HXY
