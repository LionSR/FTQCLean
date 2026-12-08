/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small
import FTQCLean.FT.Gadgets

/-!
# Physical encoder for the Steane zero ancilla

The column labels of `Hamming743.checkMatrix` run from binary 111 to 001.
The three pivot wires with labels 1, 2 and 4 are therefore indices 6, 5 and 3.
Hadamards on those wires and nine CNOTs prepare the normalized uniform superposition on
the dual Hamming code. The verification protocol is Gottesman (March 2026), §13.1.2,
Fig. 13.3, pp. 227–228. For this particular known state, all vectors supported on the dual
code belong to its one-error span. The eight restrictions of I and the seven single Zs are
the eight characters of the three-dimensional binary row space.
-/

open Matrix Finset

namespace Steane713.Ancilla

abbrev Wire := Fin 7
abbrev Word := Wire → F2
abbrev Ket := Word → ℂ
abbrev S := Hamming743.code.dual

/-- The three pivot positions in the repository's wire order. -/
def pivots : Finset Wire := {6, 5, 3}

/-- CNOT control and target in chronological order, in the repository's wire order. -/
def encoderGates : List (Wire × Wire) := [(6, 4), (6, 2), (6, 0),
  (5, 4), (5, 1), (5, 0), (3, 2), (3, 1), (3, 0)]

/-- The basis permutation of a CNOT, also its inverse when the wires are distinct. -/
def xorTarget (g : Wire × Wire) (x : Word) : Word :=
  Function.update x g.2 (x g.2 + x g.1)

/-- Pull a final computational basis word backwards through the CNOTs. -/
def before (gs : List (Wire × Wire)) (x : Word) : Word := gs.foldr xorTarget x

theorem cnots_distinct : ∀ g ∈ encoderGates, g.1 ≠ g.2 := by decide

/-- Membership in the dual code is precisely the support test at the entrance to the CNOTs. -/
theorem before_mem (x : Word) : (∀ j ∉ pivots, before encoderGates x j = 0) ↔ x ∈ S := by
  rw [S, Hamming743.dual_code, LinearCode.mem_ofGenerator]
  revert x
  set_option maxRecDepth 100000 in decide

noncomputable def scale : ℂ := (Real.sqrt 2 : ℂ)⁻¹ ^ 3

/-- The normalized intended ancilla ket. -/
noncomputable def zeroKet : Ket := scale • Gadget.steaneZeroState css

open scoped Classical in
theorem zeroKet_apply (x : Word) : zeroKet x = if x ∈ S then scale else 0 := by
  classical
  simp [zeroKet, Gadget.steaneZeroState, CSSCode.cosetState, css, mul_ite]

theorem scale_ne_zero : scale ≠ 0 := by
  apply pow_ne_zero
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')

/-- The parallel H/idle layer, evaluated as a tensor product of physical one-qubit matrices. -/
noncomputable def hadamards : Matrix Word Word ℂ :=
  piKronecker fun j : Wire => if j ∈ pivots then Qubit.hadamard else 1

private theorem hadamards_zero (x : Word) :
    hadamards x 0 = if ∀ j ∉ pivots, x j = 0 then scale else 0 := by
  classical
  have hfactor (j : Wire) :
      (if j ∈ pivots then Qubit.hadamard else (1 : Matrix F2 F2 ℂ)) (x j) 0 =
        if j ∈ pivots then (Real.sqrt 2 : ℂ)⁻¹ else (if x j = 0 then 1 else 0) := by
    by_cases h : j ∈ pivots <;> simp [h, Qubit.hadamard, Matrix.one_apply]
  change (∏ j, (if j ∈ pivots then Qubit.hadamard else (1 : Matrix F2 F2 ℂ)) (x j) 0) = _
  simp_rw [hfactor]
  rw [Finset.prod_ite]
  have hp : (univ.filter (· ∈ pivots)).card = 3 := by decide
  simp only [prod_const, hp, scale]
  by_cases h : ∀ j ∉ pivots, x j = 0
  · rw [ite_eq_left h, prod_eq_one (fun j hj => by simp [h j (mem_filter.mp hj).2]), mul_one]
  · have hex : ∃ j ∉ pivots, x j ≠ 0 := by
      by_contra! hn
      exact h hn
    obtain ⟨j, hj, hx⟩ := hex
    rw [ite_eq_right h, Finset.prod_eq_zero (mem_filter.mpr ⟨mem_univ j, hj⟩)
      (by simp [hx]), mul_zero]

/-- Apply the physical CNOT list by pulling back amplitudes. -/
def cnotLayer (gs : List (Wire × Wire)) (v : Ket) : Ket := fun x => v (before gs x)

private theorem xorTarget_invol (g : Wire × Wire) (h : g.1 ≠ g.2) (x : Word) :
    xorTarget g (xorTarget g x) = x := by
  funext j
  by_cases hj : j = g.2
  · subst j
    simp [xorTarget, Function.update_of_ne h, add_assoc, F2.add_self]
  · simp [xorTarget, Function.update_of_ne hj]

private theorem cnot_action (g : Wire × Wire) (h : g.1 ≠ g.2) (v : Ket) (x : Word) :
    (Clifford.cnot g.1 g.2 *ᵥ v) x = v (xorTarget g x) := by
  change (∑ y, (if x = xorTarget g y then (1 : ℂ) else 0) * v y) = _
  rw [Finset.sum_eq_single (xorTarget g x)]
  · simp [xorTarget_invol g h]
  · intro y _ hy
    have hn : x ≠ xorTarget g y := fun hh => hy (by rw [hh, xorTarget_invol g h])
    simp [hn]
  · simp

/-- Executing the CNOTs as the library's physical matrices gives the pullback circuit. -/
theorem physical_cnots (gs : List (Wire × Wire)) (hg : ∀ g ∈ gs, g.1 ≠ g.2) (v : Ket) :
    gs.foldl (fun w g => Clifford.cnot g.1 g.2 *ᵥ w) v = cnotLayer gs v := by
  induction gs generalizing v with
  | nil => rfl
  | cons g tail ih =>
    rw [List.foldl_cons, ih (fun k hk => hg k (List.mem_cons_of_mem _ hk))]
    funext x
    exact cnot_action g (hg g (List.mem_cons_self ..)) v (before tail x)

/-- The zero preparations, physical H gates and nine CNOTs prepare the Steane zero ancilla. -/
theorem encoder_ideal : cnotLayer encoderGates (hadamards.col 0) = zeroKet := by
  funext x
  change hadamards (before encoderGates x) 0 = _
  classical
  simp only [hadamards_zero, before_mem, zeroKet_apply]

/-- The span of all weight-at-most-one Paulis on this fixed prepared state. -/
noncomputable def oneError : Submodule ℂ Ket :=
  Submodule.span ℂ {v | ∃ P : Pauli Wire, P.weight ≤ 1 ∧ Pauli.toMatrix P *ᵥ zeroKet = v}

theorem pauli_mem {P : Pauli Wire} (h : P.weight ≤ 1) :
    Pauli.toMatrix P *ᵥ zeroKet ∈ oneError := Submodule.subset_span ⟨P, h, rfl⟩

theorem zeroKet_mem : zeroKet ∈ oneError := by
  simpa using pauli_mem (P := 1) (by simp)

theorem oneError_le_filter : oneError ≤ code.errorSpace 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨P, hP, rfl⟩
  exact StabCode.toMatrix_mulVec_mem_errorSpace hP
    (code.codeSpace.smul_mem scale (Gadget.steaneZeroState_mem_codeSpace css))

/-- The physically prepared state has unit squared norm. -/
theorem zeroKet_norm : star zeroKet ⬝ᵥ zeroKet = 1 := by
  have hcard : Nat.card css.C_X = 8 := by
    change Nat.card Hamming743.code.dual = 8
    rw [Module.natCard_eq_pow_finrank (K := F2), Hamming743.hasParams_dual.finrank_eq,
      Nat.card_eq_fintype_card, ZMod.card]
    decide
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  change star (scale • css.cosetState 0) ⬝ᵥ (scale • css.cosetState 0) = _
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    CSSCode.star_cosetState_dotProduct_self, hcard, ← mul_assoc]
  simp only [scale, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    ← mul_pow, ← mul_inv, hsq]
  norm_num

private def sgn (b : F2) : ℤ := if b = 0 then 1 else -1

private theorem sgn_cast (b : F2) : (sgn b : ℂ) = (-1 : ℂ) ^ b.val := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> norm_num [sgn, show (1 : F2).val = 1 from rfl]

private theorem character_sum {x y : Word} (hx : x ∈ S) (hy : y ∈ S) :
    (1 : ℂ) + ∑ j, (sgn (x j) : ℂ) * (sgn (y j) : ℂ) = if y = x then 8 else 0 := by
  have h : (1 : ℤ) + ∑ j, sgn (x j) * sgn (y j) = if y = x then 8 else 0 := by
    rw [S, Hamming743.dual_code, LinearCode.mem_ofGenerator] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    revert a b
    set_option maxRecDepth 100000 in decide
  split_ifs at h ⊢ <;> exact_mod_cast h

private theorem z_apply (j : Wire) (y : Word) :
    (Pauli.toMatrix (Pauli.Z j) *ᵥ zeroKet) y = (sgn (y j) : ℂ) * zeroKet y := by
  simp [Matrix.mulVec, dotProduct, Pauli.toMatrix_Z_apply, ite_mul, sgn_cast]

/-- Fourier inversion on the eight dual-code words puts each computational ket in the
one-error span of the known ancilla. -/
theorem single_mem {x : Word} (hx : x ∈ S) : Pi.single x (1 : ℂ) ∈ oneError := by
  let v : Ket := zeroKet + ∑ j : Wire,
    (sgn (x j) : ℂ) • (Pauli.toMatrix (Pauli.Z j) *ᵥ zeroKet)
  have hv : v ∈ oneError := oneError.add_mem zeroKet_mem (oneError.sum_mem fun j _ =>
    oneError.smul_mem _ (pauli_mem (P := Pauli.Z j) (GenPauli.weight_Z j).le))
  have heq : v = (8 * scale) • Pi.single x (1 : ℂ) := by
    funext y
    simp only [v, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, z_apply,
      ← mul_assoc, ← Finset.sum_mul]
    rw [← one_add_mul, zeroKet_apply]
    by_cases hy : y ∈ S
    · rw [character_sum hx hy, ite_eq_left hy]
      by_cases he : y = x <;> simp [he]
    · have hne : y ≠ x := fun h => hy (h ▸ hx)
      simp [hy, hne]
  rw [heq] at hv
  exact (oneError.smul_mem_iff (mul_ne_zero (by norm_num) scale_ne_zero)).mp hv

/-- A faulty encoder may prepare any vector on its block. After verification it suffices to
show that the candidate amplitudes vanish off the dual Hamming code. -/
theorem mem_of_supported {v : Ket} (hv : ∀ x, x ∉ S → v x = 0) : v ∈ oneError := by
  classical
  have heq : v = ∑ x : Word, v x • Pi.single x (1 : ℂ) := by
    funext y
    simp [Pi.single_apply]
  rw [heq]
  apply oneError.sum_mem
  intro x _
  by_cases hx : x ∈ S
  · exact oneError.smul_mem _ (single_mem hx)
  · simp [hv x hx]

/-- An arbitrary physical operator localized to one wire acts within the one-error span.
This uses the supported-Pauli spanning theorem with the qubit phase character. -/
theorem local_mem {M : Matrix Word Word ℂ} {j : Wire}
    (hM : ManyBody.IsSupportedOn M {j}) : M *ᵥ zeroKet ∈ oneError := by
  have h := hM.mem_weightAtMostOperators (show ({j} : Finset Wire).card ≤ 1 by simp)
  rw [← Pauli.span_toMatrix_weight_le] at h
  clear hM
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨P, hP, rfl⟩ := h; exact pauli_mem hP
  | zero => simp
  | add _ _ _ _ ha hb => simpa [Matrix.add_mulVec] using oneError.add_mem ha hb
  | smul c _ _ ha => simpa [Matrix.smul_mulVec] using oneError.smul_mem c ha

end Steane713.Ancilla
