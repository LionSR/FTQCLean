/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SteaneMagicTGadget

/-!
# Theorem 13.3 for every CSS code with one logical qubit

`FTQCLean.FT.SteaneFTProtocol` assembles a universal fault-tolerant protocol (Definition 10.5)
from noisy Hilbert-space gadgets for the Steane code. Its two-block gate, the transversal `CNOT`,
rests on a Steane-specific computation of the encoder (`HilbertMB.Stab.blkCX_mul_encoder`). This
file proves the transversal `CNOT` for **every CSS code** and every CSS logical frame, and
assembles the protocol for every CSS code with one logical qubit and distance `2 t + 1`.

## The model

For a CSS code `C` (stabilizer `X^a Z^b`, `a ∈ C_X`, `b ∈ C_Z`), a CSS logical frame has
`X̄_j = X^{u_j}` and `Z̄_j = Z^{v_j}` with trivial phases. Then the encoded zero state is a
multiple of the uniform superposition of `C_X`, and the encoder column of the logical value `l`
is a multiple of the indicator of the coset `C_X + ∑ l_j u_j` (`CSSProtocol.encoderMatrix_apply`).
The transversal `CNOT` acts on such coset states as the logical `CNOT`
(`CSSProtocol.transversalOp_blkCX_mul_cosetEnc`, for any encoder of coset form).

The protocol (`CSSProtocol.protocol`) uses:
* preparation of `|0̄⟩`: Knill EC on an arbitrary input and `2 t + 1` rounds of the cat-state
  measurement of `Z^{v}` (Lemma 13.5 with `W_i = Z^{v_i}`), kept when the majority is `0`;
* measurement of `Z̄` by the same rounds (Lemma 13.5);
* the logical Hadamard by Clifford teleportation (Theorem 13.2, `teleCircuit_clifford_isFTGate`);
* the logical `T` by magic-state injection (`magicCircuit_tGate_isFTGate`);
* the transversal `CNOT` between two blocks (`CSSProtocol.transversalCX_isFTBlockGate`);
* storage as the transversal identity, and Knill EC.

## Main results

* `CSSProtocol.transversalOp_blkCX_mul_cosetEnc`: the transversal `CNOT` is the logical `CNOT`
  for every encoder whose columns are multiples of the indicators of the cosets `S + U l`.
* `CSSProtocol.encoderMatrix_apply`: the encoder of a CSS frame is of that form, with `S = C_X`.
* `CSSProtocol.transversalCX_isFTBlockGate`: **the transversal `CNOT` of every CSS code is a
  fault-tolerant two-block gate** (multi-block GPP and GCP, arbitrary faults on `≤ s` pairs).
* `CSSProtocol.piKron_zPow_mul_encoderMatrix`: `Z^{v_j}` is the logical `Z̄_j`.
* `CSSProtocol.exists_cssFrame`: every CSS code with one logical qubit has a CSS frame of least
  weight.
* `CSSProtocol.protocol`, `CSSProtocol.exists_protocol`, `CSSProtocol.nonempty_ftProtocol`:
  **Theorem 13.3 for every CSS code with one logical qubit and distance at least `2 t + 1`**, with
  noisy gadgets.
* `CSSProtocol.nonempty_branches`, `CSSProtocol.nonempty_ftProtocol_steane`: every gadget has a
  branch, and the hypotheses hold for the Steane code.

## Restrictions

* One logical qubit per block (`k = 1`): the universality theorem used is
  `QCode.isUniversal_hadamard_tGate_cnot_fin1`; the transversal `CNOT` theorem holds for any `k`.
* The ancillas of the teleported Hadamard, of the magic-state injection and of the Knill EC
  gadgets are ideal encoded states followed by a fault location on each qubit; the cat states of
  the Lemma 13.5 rounds are any states passing the `s`-filter of the cat code.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3, Lemma 13.5,
  Theorem 13.2, Section 11.3 (transversal `CNOT` of CSS codes), Definition 10.5, Section 5.1.
-/

open Finset Matrix QCode CliffordCat
open PauliFrame (majority)
open PauliFrame.CatMeasCircuit (repProd)

namespace CSSProtocol

open PauliFrame PauliFrame.ECCircuit HilbertMB.Stab SteaneMagicT

/-! ### The transversal `CNOT` on coset encoders -/

section Coset

variable {ι lam J : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype J] [DecidableEq J] {j₁ j₂ : J}

open Classical in
/-- **The transversal `CNOT` on coset encoders** (Section 11.3): if every column `l` of an encoder
is `c` times the indicator of the coset `S + U l` of a subspace `S`, for an additive map `U`,
then `CNOT^⊗n` between the blocks `j₁` and `j₂` is the logical `CNOT`. -/
theorem transversalOp_blkCX_mul_cosetEnc {S : Submodule F2 (ι → F2)}
    {U : (lam → F2) →+ (ι → F2)} {c : ℂ} {enc : Matrix (ι → F2) (lam → F2) ℂ}
    (henc : ∀ x l, enc x l = c * if x + U l ∈ S then 1 else 0) (hj : j₁ ≠ j₂) :
    QCode.transversalOp (X := fun _ : ι => F2) (fun _ => blkCX j₁ j₂ F2) *
        piKronecker (fun _ : J => enc) =
      piKronecker (fun _ : J => enc) * blkCX j₁ j₂ (lam → F2) := by
  rw [transversalOp_blkCX]
  ext x l
  rw [blkCX_mul_apply PauliFrame.f2_add_self hj, mul_blkCX_apply, piKronecker_apply,
      piKronecker_apply]
  have h₂ : j₂ ∈ (univ : Finset J) := Finset.mem_univ _
  have h₁ : j₁ ∈ (univ : Finset J).erase j₂ := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ h₂, ← Finset.mul_prod_erase _ _ h₁,
    ← Finset.mul_prod_erase _ (fun a => enc (x a) (blkCXBits j₁ j₂ l a)) h₂,
    ← Finset.mul_prod_erase _ (fun a => enc (x a) (blkCXBits j₁ j₂ l a)) h₁]
  have hrest : ∏ a ∈ ((univ : Finset J).erase j₂).erase j₁, enc (blkCXBits j₁ j₂ x a) (l a) =
      ∏ a ∈ ((univ : Finset J).erase j₂).erase j₁, enc (x a) (blkCXBits j₁ j₂ l a) := by
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha2 : a ≠ j₂ := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
    simp only [blkCXBits, Function.update_of_ne ha2]
  rw [hrest, ← mul_assoc, ← mul_assoc]
  congr 1
  simp only [blkCXBits, Function.update_self, Function.update_of_ne hj, henc, map_add]
  by_cases h1 : x j₁ + U (l j₁) ∈ S
  · have key : x j₂ + x j₁ + U (l j₂) ∈ S ↔ x j₂ + (U (l j₂) + U (l j₁)) ∈ S := by
      have h2 : U (l j₁) + U (l j₁) = 0 := PauliFrame.f2_add_self _
      have : x j₂ + x j₁ + U (l j₂) =
          x j₂ + (U (l j₂) + U (l j₁)) + (x j₁ + U (l j₁)) := by
        calc x j₂ + x j₁ + U (l j₂) = x j₂ + x j₁ + U (l j₂) + (U (l j₁) + U (l j₁)) := by
              rw [h2, add_zero]
          _ = _ := by abel
      rw [this]
      exact S.add_mem_iff_left h1
    simp only [key]
  · simp [h1]

end Coset

/-! ### CSS frames -/

section Frame

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {C : CSSCode ι}

/-- The logical `X` map `l ↦ ∑ l_j u_j` of a CSS frame. -/
def xMap (u : lam → ι → F2) : (lam → F2) →+ (ι → F2) where
  toFun l := ∑ j, l j • u j
  map_zero' := by simp
  map_add' l l' := by simp [add_smul, Finset.sum_add_distrib]

variable {L : C.toStabCode.LogicalFrame lam} {u v : lam → ι → F2}

omit [DecidableEq ι] in
/-- For a CSS frame, the logical operator of `X^l` is `X^{∑ l_j u_j}`. -/
theorem toHom_ofX (hu : ∀ j, L.xbar j = Pauli.ofX (u j)) (l : lam → F2) :
    L.toHom (Pauli.ofX l) = Pauli.ofX (xMap u l) := by
  have key : ∀ s : Finset lam, L.toHom (Pauli.ofX (∑ j ∈ s, Pi.single j (l j))) =
      Pauli.ofX (∑ j ∈ s, l j • u j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, GenPauli.ofX_add, GenPauli.ofX_add,
        map_mul, ih]
      congr 1
      rcases F2.eq_zero_or_eq_one (l a) with h | h
      · rw [h, Pi.single_zero, zero_smul, GenPauli.ofX_zero, GenPauli.ofX_zero, map_one]
      · rw [h, one_smul, ← GenPauli.X_def, L.toHom_X, hu]
  have h := key univ
  rwa [Finset.univ_sum_single] at h

omit [DecidableEq ι] [DecidableEq lam] in
/-- The vectors of the logical `Z` operators of a CSS frame are orthogonal to `C_X`. -/
theorem mem_dual_of_zbar (hv : ∀ j, L.zbar j = Pauli.ofZ (v j)) (j : lam) :
    v j ∈ C.C_X.dual := by
  refine LinearCode.mem_dual.2 fun a ha => ?_
  have h := L.zbar_mem j (Pauli.ofX a) (CSSCode.ofX_mem_toStabCode_iff.2 ha)
  rw [hv] at h
  exact (CSSCode.commute_ofX_ofZ_iff a (v j)).1 h

omit [DecidableEq ι] in
/-- The logical `Z` and `X` vectors of a CSS frame are biorthogonal: `v_j ⬝ u_k = δ_jk`. -/
theorem dotProduct_v_u (hu : ∀ j, L.xbar j = Pauli.ofX (u j))
    (hv : ∀ j, L.zbar j = Pauli.ofZ (v j)) (j k : lam) :
    v j ⬝ᵥ u k = if j = k then 1 else 0 := by
  have hform : v j ⬝ᵥ u k = Symp.form (L.zbar j).toSymp (L.xbar k).toSymp := by
    rw [hu, hv]
    simp [GenPauli.toSymp, Symp.form_mk]
  rw [hform]
  split_ifs with h
  · subst h
    exact L.isSymplecticFamily.apply_z_x_self j
  · exact L.isSymplecticFamily.apply_z_x_of_ne j k h

/-! ### The encoded zero state and the encoder -/

open Classical in
/-- The indicator of `C_X`. -/
noncomputable def indX (C : CSSCode ι) : (ι → F2) → ℂ := fun x => if x ∈ C.C_X then 1 else 0

open Classical in
/-- The number of words of `C_X`. -/
noncomputable def cardX (C : CSSCode ι) : ℕ := (univ.filter fun x : ι → F2 => x ∈ C.C_X).card

theorem cardX_pos (C : CSSCode ι) : 0 < cardX C := by
  classical
  exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, C.C_X.zero_mem⟩⟩

/-- The normalized uniform superposition of `C_X`. -/
noncomputable def zeroVec (C : CSSCode ι) : (ι → F2) → ℂ :=
  ((Real.sqrt (cardX C) : ℝ) : ℂ)⁻¹ • indX C

theorem indX_mem_codeSpace (C : CSSCode ι) : indX C ∈ C.toStabCode.codeSpace := by
  classical
  intro P hP
  obtain ⟨hx, hz, hph⟩ := CSSCode.mem_toStabCode.1 hP
  funext t
  rw [toMatrix_mulVec_apply, hph]
  by_cases ht : t ∈ C.C_X
  · have htx : t + P.x ∈ C.C_X := C.C_X.add_mem ht hx
    simp [indX, ht, htx, C.dotProduct_eq_zero' htx hz]
  · have htx : t + P.x ∉ C.C_X := fun h => ht (by
      simpa [add_assoc, PauliFrame.f2_add_self] using C.C_X.add_mem h hx)
    simp [indX, ht, htx]

omit [DecidableEq lam] in
theorem zbar_mulVec_indX (hv : ∀ j, L.zbar j = Pauli.ofZ (v j)) (j : lam) :
    Pauli.toMatrix (L.zbar j) *ᵥ indX C = indX C := by
  classical
  funext t
  rw [toMatrix_mulVec_apply, hv]
  by_cases ht : t ∈ C.C_X
  · have h0 : v j ⬝ᵥ t = 0 := by
      rw [dotProduct_comm]
      exact LinearCode.mem_dual.1 (mem_dual_of_zbar hv j) t ht
    simp [indX, ht, h0]
  · simp [indX, ht]

theorem star_indX_dotProduct (C : CSSCode ι) : star (indX C) ⬝ᵥ indX C = cardX C := by
  classical
  simp only [dotProduct, Pi.star_apply, indX, cardX]
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

omit [DecidableEq lam] in
/-- **The encoded zero state of a CSS frame**: the normalized uniform superposition of `C_X`. -/
noncomputable def zeroState (hv : ∀ j, L.zbar j = Pauli.ofZ (v j)) : L.ZeroState where
  vec := zeroVec C
  mem_codeSpace := Submodule.smul_mem _ _ (indX_mem_codeSpace C)
  zbar_mulVec j := by rw [zeroVec, Matrix.mulVec_smul, zbar_mulVec_indX hv]
  norm_eq := by
    have hpos : (0 : ℝ) < cardX C := by exact_mod_cast cardX_pos C
    have hs : ((Real.sqrt (cardX C) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
    have hsq : ((Real.sqrt (cardX C) : ℝ) : ℂ) * ((Real.sqrt (cardX C) : ℝ) : ℂ) = cardX C := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      simp
    rw [zeroVec, star_smul, smul_dotProduct, dotProduct_smul, star_indX_dotProduct,
      smul_eq_mul, smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← hsq]
    field_simp

omit [DecidableEq lam] in
/-- **Every encoded zero state of a CSS frame is a multiple of the superposition of `C_X`.** -/
theorem zeroState_apply (hv : ∀ j, L.zbar j = Pauli.ofZ (v j)) (z : L.ZeroState)
    (x : ι → F2) : z.vec x = z.vec 0 * indX C x := by
  obtain ⟨c, -, hc⟩ := (zeroState hv).exists_smul_eq z
  have h0 : indX C 0 = 1 := by
    classical
    simp [indX, C.C_X.zero_mem]
  rw [hc]
  simp only [zeroState, zeroVec, Pi.smul_apply, smul_eq_mul, h0, mul_one]
  ring

open Classical in
/-- **The encoder of a CSS frame** (Section 5.1, eq. (5.4)): its column at the logical value `l`
is a multiple of the indicator of the coset `C_X + ∑ l_j u_j`. -/
theorem encoderMatrix_apply (hu : ∀ j, L.xbar j = Pauli.ofX (u j))
    (hv : ∀ j, L.zbar j = Pauli.ofZ (v j)) (z : L.ZeroState) (x : ι → F2) (l : lam → F2) :
    L.encoderMatrix z x l = z.vec 0 * if x + xMap u l ∈ C.C_X then 1 else 0 := by
  classical
  change (Pauli.toMatrix (L.toHom (Pauli.ofX l)) *ᵥ z.vec) x = _
  rw [toHom_ofX hu, toMatrix_mulVec_apply, zeroState_apply hv z]
  by_cases h : x + xMap u l ∈ C.C_X <;> simp [indX, h]

open Classical in
/-- **The transversal `CNOT` of a CSS code is the logical `CNOT`** (Section 11.3), for every CSS
frame and any number of logical qubits per block. -/
theorem transversalOp_blkCX_mul_encoder {J : Type} [Fintype J] [DecidableEq J] {j₁ j₂ : J}
    (hu : ∀ j, L.xbar j = Pauli.ofX (u j)) (hv : ∀ j, L.zbar j = Pauli.ofZ (v j))
    (z : L.ZeroState) (hj : j₁ ≠ j₂) :
    QCode.transversalOp (X := fun _ : ι => F2) (fun _ => blkCX j₁ j₂ F2) *
        piKronecker (fun _ : J => L.encoderMatrix z) =
      piKronecker (fun _ : J => L.encoderMatrix z) * blkCX j₁ j₂ (lam → F2) :=
  transversalOp_blkCX_mul_cosetEnc (encoderMatrix_apply hu hv z) hj

/-- The one-qubit `Z^a`. -/
noncomputable abbrev zPow (a : F2) : Matrix F2 F2 ℂ := phOne (sgn a)

theorem zPow_mul_self (a : F2) : zPow a * zPow a = 1 := by
  ext b c
  simp only [phOne, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp [sgn_mul_self]

/-- **`Z^{v_j}` is the logical `Z̄_j`** on the encoder of a CSS frame. -/
theorem piKron_zPow_mul_encoderMatrix (hu : ∀ j, L.xbar j = Pauli.ofX (u j))
    (hv : ∀ j, L.zbar j = Pauli.ofZ (v j)) (z : L.ZeroState) (j : lam) :
    piKronecker (fun i => zPow (v j i)) * L.encoderMatrix z =
      L.encoderMatrix z * Matrix.diagonal fun l => sgn (l j) := by
  classical
  ext x l
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [← FT.transversal1]
    simp only [zPow, phOne]
    rw [transversal1_diagonal_apply, ite_eq_left rfl]
    have hprod : ∏ i, (if x i = 0 then (1 : ℂ) else sgn (v j i)) = sgn (v j ⬝ᵥ x) := by
      rw [dotProduct, ← prod_sgn]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [h]
    rw [hprod, encoderMatrix_apply hu hv]
    by_cases hx : x + xMap u l ∈ C.C_X
    · have hvx : v j ⬝ᵥ x = l j := by
        have h0 : v j ⬝ᵥ (x + xMap u l) = 0 := by
          rw [dotProduct_comm]
          exact LinearCode.mem_dual.1 (mem_dual_of_zbar hv j) _ hx
        have hU : v j ⬝ᵥ xMap u l = l j := by
          simp only [xMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dotProduct_sum, dotProduct_smul,
            smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · rw [dotProduct_v_u hu hv]
            simp
          · intro k _ hk
            rw [dotProduct_v_u hu hv, ite_eq_right (Ne.symm hk), mul_zero]
          · simp
        rw [dotProduct_add, hU] at h0
        calc v j ⬝ᵥ x = v j ⬝ᵥ x + l j + l j := by rw [add_assoc, PauliFrame.f2_add_self, add_zero]
          _ = l j := by rw [h0, zero_add]
      simp only [ite_eq_left hx, hvx]
      ring
    · simp only [ite_eq_right hx]
      ring
  · intro b _ hb
    rw [← FT.transversal1]
    simp only [zPow, phOne]
    rw [transversal1_diagonal_apply, ite_eq_right (Ne.symm hb), zero_mul]
  · simp

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The transversal `CNOT` of every CSS code is a fault-tolerant two-block gate** (Section 11.3,
multi-block GPP and GCP, eqs. (10.12) and (10.14)): for every CSS frame of least weight, distance
at least `2 t + 1`, and arbitrary faults on at most `s` pairs of qubits after the gates. -/
theorem transversalCX_isFTBlockGate (F : C.toStabCode.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hu : ∀ j, F.xbar j = Pauli.ofX (u j))
    (hv : ∀ j, F.zbar j = Pauli.ofZ (v j)) {B : Type} [Fintype B] [DecidableEq B] {j₁ j₂ : B}
    (hj : j₁ ≠ j₂) {Φ : Finset ι} {s : ℕ} (hΦ : Φ.card ≤ s)
    {Fo : ι → Matrix (B → F2) (B → F2) ℂ} (hF : ∀ i ∉ Φ, Fo i = 1) :
    (F.toIdealDecoder z hMin hd).IsFTBlockGate (blkCX j₁ j₂ (lam → F2))
      (QCode.transversalOp (X := fun _ : ι => F2) fun i => Fo i * blkCX j₁ j₂ F2) s :=
  (F.toIdealDecoder z hMin hd).transversal_isFTBlockGate
    (fun _ => blkCX_unitary PauliFrame.f2_add_self hj)
    (transversalOp_blkCX_mul_encoder hu hv z hj) hΦ hF

end Frame

/-! ### CSS frames with one logical qubit -/

section OneQubit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_sgn_eq_zL : (Matrix.diagonal fun l : Fin 1 → F2 => sgn (l 0)) = zL := by
  unfold zL phL
  congr 1
  funext x
  rcases F2.eq_zero_or_eq_one (x 0) with h | h <;> simp [h, sgn_one]

theorem zL_isHermitian : zL.IsHermitian := by
  unfold zL phL
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : x 0 = 0 <;> simp [h]

theorem zL_mul_self : zL * zL = 1 := by
  unfold zL phL
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  split_ifs <;> simp

theorem single_mulVec_eq {L : Type} [Fintype L] [DecidableEq L] (i : L) (y : L → ℂ) :
    Matrix.single i i (1 : ℂ) *ᵥ y = y i • Pi.single i 1 := by
  funext s
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · by_cases h : s = i
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [DecidableEq ι] in
/-- **Every CSS code with one logical qubit has a CSS frame of least weight**: `X̄ = X^u` with
`u ∈ C_Z^⊥ \ C_X`, `Z̄ = Z^v` with `v ∈ C_X^⊥` and `v ⬝ u = 1`. -/
theorem exists_cssFrame (C : CSSCode ι) (hk : C.toStabCode.numLogical = 1) :
    ∃ (F : C.toStabCode.Frame (Fin 1) (Fin C.toStabCode.rank)) (u v : ι → F2),
      F.xbar 0 = Pauli.ofX u ∧ F.zbar 0 = Pauli.ofZ v ∧ F.IsMinWeight := by
  have h1 := C.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank C.C_Z
  have hlt : C.C_X < C.C_Z.dual :=
    Submodule.lt_of_le_of_finrank_lt_finrank C.orth (by omega)
  obtain ⟨u, hu, hux⟩ := IsConcreteLE.exists_of_lt hlt
  have hex : ∃ v ∈ C.C_X.dual, v ⬝ᵥ u ≠ 0 := by
    by_contra h
    push Not at h
    apply hux
    rw [← LinearCode.dual_dual C.C_X]
    exact LinearCode.mem_dual.2 h
  obtain ⟨v, hv, hvu⟩ := hex
  have hvu1 : v ⬝ᵥ u = 1 := F2.eq_one_of_ne_zero hvu
  let L : C.toStabCode.LogicalFrame (Fin 1) :=
    { xbar := fun _ => Pauli.ofX u
      zbar := fun _ => Pauli.ofZ v
      isHermitian_xbar := fun _ => by
        rw [GenPauli.isHermitian_iff_mul_self, ← GenPauli.ofX_add, PauliFrame.f2_add_self,
          GenPauli.ofX_zero]
      isHermitian_zbar := fun _ => by
        rw [GenPauli.isHermitian_iff_mul_self, ← GenPauli.ofZ_add, PauliFrame.f2_add_self,
          GenPauli.ofZ_zero]
      xbar_mem := fun _ => StabCode.mem_normalizer.2 fun Q hQ => by
        obtain ⟨-, hz, -⟩ := CSSCode.mem_toStabCode.1 hQ
        rw [Pauli.commute_iff]
        simp [GenPauli.toSymp, LinearCode.mem_dual.1 hu _ hz]
      zbar_mem := fun _ => StabCode.mem_normalizer.2 fun Q hQ => by
        obtain ⟨hx, -, -⟩ := CSSCode.mem_toStabCode.1 hQ
        rw [Pauli.commute_iff]
        simp [GenPauli.toSymp, LinearCode.mem_dual.1 hv _ hx]
      isSymplecticFamily :=
        ⟨fun _ _ => by simp [GenPauli.toSymp], fun _ _ => by simp [GenPauli.toSymp],
          fun _ => by simp [GenPauli.toSymp, hvu1], fun i j h => absurd (Subsingleton.elim i j) h⟩
      card_eq := by rw [hk]; rfl }
  obtain ⟨M, hM⟩ := StabCode.exists_isBasis C.toStabCode
  obtain ⟨F, hF, -, hmin⟩ := StabCode.exists_frame hM L
  exact ⟨F, u, v, by rw [hF], by rw [hF], hmin⟩

end OneQubit

/-! ### The gadgets -/

section Gadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Knill EC circuit of a CSS code. -/
noncomputable abbrev knill (C : CSSCode ι) (mx mz : ι → F2) :=
  knillCircuit (Subtype.val : C.toStabCode.hat → Symp ι F2)
    (minWeightSympDecoder Subtype.val) (idealPrep (bellState C.toStabCode)) mx mz

/-- **A Kraus branch of the noisy Knill EC gadget** of a CSS code: a measurement record, a fault
path and fault operators on it. -/
structure KnillBranch (C : CSSCode ι) where
  /-- The record of the transversal Bell measurement. -/
  mx : ι → F2
  /-- The record of the transversal Bell measurement. -/
  mz : ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc ι (Fin 2 × ι))
  /-- The fault operators. -/
  N : KnillLoc ι (Fin 2 × ι) → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ
  isFault : (knill C mx mz).IsFaultFamily Φ N

/-- The Kraus operator of a Knill branch. -/
noncomputable def KnillBranch.op {C : CSSCode ι} (b : KnillBranch C) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  (knill C b.mx b.mz).krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

/-- **One round of the cat-state measurement of `Z^{v}`**: a cat state passing the `sc`-filter of
the cat code, fault operators on the controlled gates of the sites `T` and on the cat qubits of
the sites `T'`, and the readout record `m`. -/
structure CatRound (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The cat state. -/
  γ : (ι → F2) → ℂ
  /-- The faults of the cat preparation. -/
  sc : ℕ
  hγ : γ ∈ filterSpace (X := fun _ : ι => F2) (catCode ι) sc
  /-- The faulty controlled gates. -/
  T : Finset ι
  /-- The faults of the controlled gates. -/
  G : ι → Matrix (F2 × F2) (F2 × F2) ℂ
  hG : ∀ j ∉ T, G j = 1
  /-- The faulty readouts. -/
  T' : Finset ι
  /-- The faults of the readouts. -/
  M : ι → Matrix F2 F2 ℂ
  hM : ∀ j ∉ T', M j = 1
  /-- The readout record. -/
  m : ι → F2

/-- The bit reported by a round. -/
def CatRound.bit (c : CatRound ι) : F2 := ∑ j, c.m j

/-- The number of faults of a round. -/
def CatRound.faults (c : CatRound ι) : ℕ := c.sc + c.T.card + c.T'.card

/-- **A Kraus branch of the repeated measurement of `Z̄`** (Lemma 13.5): rounds interleaved with
Knill EC branches. -/
structure MeasBranch (C : CSSCode ι) where
  /-- The rounds. -/
  rounds : ℕ → CatRound ι
  /-- The EC branches between the rounds. -/
  ecs : ℕ → KnillBranch C

variable {C : CSSCode ι}

/-- The Kraus operator of a measurement branch with `2 t + 1` rounds of the cat-state
measurement of `Z^{w}`. -/
noncomputable def MeasBranch.op (t : ℕ) (w : ι → F2) (b : MeasBranch C) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  repProd (fun i => round (fun k => zPow (w k)) (b.rounds i).γ (b.rounds i).G (b.rounds i).M
    (b.rounds i).m) (fun j => (b.ecs j).op) (2 * t)

/-- The outcome of a measurement branch: the majority of the reported bits. -/
noncomputable def MeasBranch.outcome (t : ℕ) (b : MeasBranch C) : F2 :=
  majority (2 * t + 1) fun i => (b.rounds i).bit

/-- The number of faults of a measurement branch. -/
def MeasBranch.faults (t : ℕ) (b : MeasBranch C) : ℕ :=
  ∑ i ∈ range (2 * t + 1), (b.rounds i).faults + ∑ j ∈ range (2 * t), (b.ecs j).Φ.card

/-- **A Kraus branch of the preparation of `|0̄⟩`**: Knill EC on an arbitrary input and a
measurement branch, post-selected on the outcome `0`. -/
structure PrepBranch (C : CSSCode ι) (t : ℕ) where
  /-- The input. -/
  ψ : (ι → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : KnillBranch C
  /-- The measurement branch. -/
  meas : MeasBranch C
  outcome_eq : meas.outcome t = 0

/-- The Hadamard as an element of the Clifford group of one logical qubit. -/
noncomputable def hadCliff : _root_.Clifford (Fin 1) :=
  ⟨⟨Clifford.hadamard 0, Clifford.hadamard_mem_unitaryGroup 0⟩, Clifford.hadamard_mem_clifford 0⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The Clifford-teleportation circuit of the logical Hadamard (Theorem 13.2). -/
noncomputable abbrev hadCircuit (F : C.toStabCode.Frame (Fin 1) κ)
    (z : F.toLogicalFrame.ZeroState) (mx mz : ι → F2) :=
  teleCircuit (Subtype.val : C.toStabCode.hat → Symp ι F2) (minWeightSympDecoder Subtype.val)
    (cliffordAction F.toLogicalFrame hadCliff) (idealPrep (cliffordAncState C.toStabCode
      (encodedGate F z ((hadCliff : Matrix.unitaryGroup (Fin 1 → F2) ℂ) :
        Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ)))) mx mz

/-- A Kraus branch of the teleported Hadamard gadget. -/
structure HBranch (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState) where
  /-- The records. -/
  mx : ι → F2
  /-- The records. -/
  mz : ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc ι (Fin 2 × ι))
  /-- The fault operators. -/
  N : KnillLoc ι (Fin 2 × ι) → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ
  isFault : (hadCircuit F z mx mz).IsFaultFamily Φ N

/-- The Kraus operator of a Hadamard branch. -/
noncomputable def HBranch.op {F : C.toStabCode.Frame (Fin 1) κ} {z : F.toLogicalFrame.ZeroState}
    (b : HBranch F z) : Matrix (ι → F2) (ι → F2) ℂ :=
  (hadCircuit F z b.mx b.mz).krausOp (A := fun _ => Unit) (fun l _ => b.N l) fun _ => ()

/-- The magic-state injection circuit of the logical `T`. -/
noncomputable abbrev tCircuit (F : C.toStabCode.Frame (Fin 1) κ)
    (z : F.toLogicalFrame.ZeroState) (mx mz mx' mz' : ι → F2) :=
  magicCircuit F z (Clifford.tGate_mem_hierarchy_three (0 : Fin 1))
    (Subtype.val : C.toStabCode.hat → Symp ι F2) (minWeightSympDecoder Subtype.val) mx mz mx' mz'

/-- A Kraus branch of the `T` gadget. -/
structure TBranch (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState) where
  /-- The records. -/
  mx : ι → F2
  /-- The records. -/
  mz : ι → F2
  /-- The records. -/
  mx' : ι → F2
  /-- The records. -/
  mz' : ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι))
  /-- The fault operators. -/
  N : KnillLoc ι (Fin 2 × ι) ⊕ KnillLoc ι (Fin 2 × ι) →
    Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ
  isFault : (tCircuit F z mx mz mx' mz').IsFaultFamily Φ N

/-- The Kraus operator of a `T` branch. -/
noncomputable def TBranch.op {F : C.toStabCode.Frame (Fin 1) κ} {z : F.toLogicalFrame.ZeroState}
    (b : TBranch F z) : Matrix (ι → F2) (ι → F2) ℂ :=
  (tCircuit F z b.mx b.mz b.mx' b.mz').krausOp (A := fun _ => Unit) (fun l _ => b.N l)
    fun _ => ()

/-- A Kraus branch of the transversal `CNOT` gadget between two blocks: a fault path, a bound on
its size and fault operators on the pairs of qubits of the path. -/
structure CXBranch (ι : Type) [Fintype ι] where
  /-- The fault path. -/
  Φ : Finset ι
  /-- The bound on the number of faults. -/
  s : ℕ
  hΦ : Φ.card ≤ s
  /-- The fault operators. -/
  Fo : ι → Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ
  hF : ∀ i ∉ Φ, Fo i = 1

/-- The Kraus operator of a `CNOT` branch. -/
noncomputable def CXBranch.op (b : CXBranch ι) :
    Matrix (Fin 2 → ι → F2) (Fin 2 → ι → F2) ℂ :=
  QCode.transversalOp (X := fun _ : ι => F2) fun i => b.Fo i * blkCX (0 : Fin 2) 1 F2

/-- A branch of the storage gadget: the transversal identity followed by an error on at most `s`
qubits. -/
structure ErrBranch (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The error. -/
  E : Matrix (ι → F2) (ι → F2) ℂ
  /-- The bound on its support. -/
  s : ℕ
  hE : E ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) s

/-! ### Fault tolerance of the gadgets -/

variable (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
  (hMin : F.IsMinWeight) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1))

theorem KnillBranch.isFTEC (b : KnillBranch C) :
    (F.toIdealDecoder z hMin hd).IsFTEC b.op b.Φ.card :=
  StabCode.Frame.knillCircuit_isFTEC C.toStabCode hd F z hMin b.mx b.mz
    (A := fun _ => Unit) (fun _ => b.isFault) _

variable {u v : ι → F2} (hu : F.xbar 0 = Pauli.ofX u) (hv : F.zbar 0 = Pauli.ofZ v)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
include hu in
theorem hu_all : ∀ j, F.xbar j = Pauli.ofX ((fun _ : Fin 1 => u) j) := fun j => by
  rw [Fin.fin_one_eq_zero j]
  exact hu

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
include hv in
theorem hv_all : ∀ j, F.zbar j = Pauli.ofZ ((fun _ : Fin 1 => v) j) := fun j => by
  rw [Fin.fin_one_eq_zero j]
  exact hv

omit [Fintype κ] [DecidableEq κ] in
include hu hv in
/-- `Z^{v}` is the logical `Z̄` of a CSS frame with one logical qubit. -/
theorem hU_zPow : piKronecker (fun i => zPow (v i)) * F.encoderMatrix z = F.encoderMatrix z * zL :=
    by
  rw [← diagonal_sgn_eq_zL]
  exact piKron_zPow_mul_encoderMatrix (hu_all F hu) (hv_all F hv) z 0

include hu hv in
/-- **Lemma 13.5 for the logical `Z̄` of a CSS code**: every Kraus operator of the repeated
cat-state measurement of `Z^{v}` satisfies the MCP for the measurement of `Z̄`. -/
theorem MeasBranch.isFTMeas (b : MeasBranch C) :
    (F.toIdealDecoder z hMin hd).IsFTMeas (logProj zL (b.outcome t)) (b.op t v) (b.faults t) := by
  unfold MeasBranch.outcome MeasBranch.op MeasBranch.faults CatRound.faults CatRound.bit
  exact F.catRounds_isFTMeas z hMin hd (fun _ => zPow_mul_self _) (hU_zPow F z hu hv)
    (fun i => (b.rounds i).hγ) (fun i => (b.rounds i).hG) (fun i => (b.rounds i).hM)
    (fun i => (b.rounds i).m) (fun j _ => (b.ecs j).isFTEC F z hMin hd)

include hu hv in
/-- **Lemma 13.5 (preparation form) for `|0̄⟩` of a CSS code.** -/
theorem PrepBranch.isFTPrep (b : PrepBranch C t) :
    (F.toIdealDecoder z hMin hd).IsFTPrep (Pi.single 0 1) (b.meas.op t v *ᵥ (b.ec₀.op *ᵥ b.ψ))
      (b.ec₀.Φ.card + b.meas.faults t) := by
  have hmaj := b.outcome_eq
  unfold MeasBranch.outcome CatRound.bit at hmaj
  unfold MeasBranch.op MeasBranch.faults CatRound.faults
  refine F.catRounds_isFTPrep z hMin hd (fun _ => zPow_mul_self _) (hU_zPow F z hu hv)
    (fun i => (b.meas.rounds i).hγ) (fun i => (b.meas.rounds i).hG)
    (fun i => (b.meas.rounds i).hM) (fun i => (b.meas.rounds i).m)
    (fun j _ => (b.meas.ecs j).isFTEC F z hMin hd) (b.ec₀.isFTEC F z hMin hd)
    (fun y => ⟨y 0, ?_⟩) b.ψ
  rw [hmaj, logProj_zL]
  exact single_mulVec_eq _ y

/-- **The teleported Hadamard of a CSS code is fault-tolerant** (Theorem 13.2). -/
theorem HBranch.isFTGate (b : HBranch F z) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.hadamard (0 : Fin 1)) b.op b.Φ.card :=
  teleCircuit_clifford_isFTGate C.toStabCode hd F z hMin hadCliff b.mx b.mz
    (A := fun _ => Unit) (fun _ => b.isFault) _

/-- **The magic-state injection of `T` for a CSS code is fault-tolerant.** -/
theorem TBranch.isFTGate (b : TBranch F z) :
    (F.toIdealDecoder z hMin hd).IsFTGate (Clifford.tGate (0 : Fin 1)) b.op b.Φ.card :=
  magicCircuit_tGate_isFTGate C.toStabCode hd F z hMin 0 b.mx b.mz b.mx' b.mz'
    (A := fun _ => Unit) (fun _ => b.isFault) _

/-! ### The protocol -/

/-- **Theorem 13.3 for a CSS code with one logical qubit** (Definition 10.5): a universal
fault-tolerant protocol from noisy Hilbert-space gadgets with arbitrary faults, for a CSS frame of
least weight and distance at least `2 t + 1`. -/
noncomputable def protocol (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1)) {u v : ι → F2}
    (hu : F.xbar 0 = Pauli.ofX u) (hv : F.zbar 0 = Pauli.ofZ v) :
    FTProtocol C.toStabCode.codeSpace t (Fin 1 → F2) where
  dec := F.toIdealDecoder z hMin hd
  prepState := Pi.single (0 : Fin 1 → F2) (1 : ℂ)
  prepState_ne_zero h := by
    have h0 := congrFun h 0
    simp at h0
  prep := ⟨PrepBranch C t, fun b => b.meas.op t v *ᵥ (b.ec₀.op *ᵥ b.ψ),
    fun b => b.ec₀.Φ.card + b.meas.faults t⟩
  prep_ft b := b.isFTPrep F z hMin hd hu hv
  Outcome := F2
  measProj := logProj zL
  measProj_isHermitian := logProj_isHermitian zL_isHermitian
  measProj_mul_self := logProj_mul_self zL_mul_self
  sum_measProj := by
    rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)]
    exact logProj_zero_add_one zL
  Residual := ι → F2
  meas := ⟨MeasBranch C, MeasBranch.outcome t, MeasBranch.op t v, MeasBranch.faults t⟩
  meas_ft b := b.isFTMeas F z hMin hd hu hv
  Gate₁ := Bool
  gate₁Logical := hadamardOrTFin1
  gate₁ g := match g with
    | false => ⟨HBranch F z, HBranch.op, fun b => b.Φ.card⟩
    | true => ⟨TBranch F z, TBranch.op, fun b => b.Φ.card⟩
  gate₁_ft g b := match g, b with
    | false, b => b.isFTGate F z hMin hd
    | true, b => b.isFTGate F z hMin hd
  Gate := Unit
  arity _ := 2
  gateLogical _ := cnotFin1
  gate _ := ⟨CXBranch ι, CXBranch.op, CXBranch.s⟩
  gate_ft _ b := by
    rw [SteaneFTProtocol.cnotFin1_eq_blkCX]
    exact transversalCX_isFTBlockGate F z hMin hd (hu_all F hu) (hv_all F hv) (by decide)
      b.hΦ b.hF
  universal := isUniversal_hadamard_tGate_cnot_fin1
  storage := ⟨ErrBranch ι, fun b => b.E * FT.transversal1 (fun _ => 1), ErrBranch.s⟩
  storage_ft b := F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
    (by rw [FT.transversal1, Matrix.piKronecker_one, Matrix.one_mul, Matrix.mul_one]) b.hE
  ec := ⟨KnillBranch C, KnillBranch.op, fun b => b.Φ.card⟩
  ec_ft b := b.isFTEC F z hMin hd
  switch := none

end Gadgets

/-! ### Existence and non-vacuity -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Every gadget of the protocol has a branch**: the fault-free branches (empty fault paths,
the ideal cat state, all readout records `0`), so none of the fault-tolerance properties of
`protocol` holds vacuously. -/
theorem nonempty_branches (C : CSSCode ι) {κ : Type}
    (F : C.toStabCode.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ) :
    Nonempty (PrepBranch C t) ∧ Nonempty (MeasBranch C) ∧ Nonempty (KnillBranch C) ∧
      Nonempty (HBranch F z) ∧ Nonempty (TBranch F z) ∧ Nonempty (CXBranch ι) ∧
        Nonempty (ErrBranch ι) := by
  have kb : KnillBranch C := ⟨0, 0, ∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩
  let cr : CatRound ι := ⟨PauliFrame.CatMeasCircuit.catVec ι, 0, catVec_mem_filterSpace,
    ∅, fun _ => 1, fun _ _ => rfl, ∅, fun _ => 1, fun _ _ => rfl, 0⟩
  let mb : MeasBranch C := ⟨fun _ => cr, fun _ => kb⟩
  have hmb : mb.outcome t = 0 := by
    refine majority_eq (t := t) ?_
    have : (Finset.range (2 * t + 1)).filter (fun i => (mb.rounds i).bit ≠ 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
      simp [mb, cr, CatRound.bit]
    rw [this, Finset.card_empty]
    exact Nat.zero_le _
  exact ⟨⟨⟨0, kb, mb, hmb⟩⟩, ⟨mb⟩, ⟨kb⟩,
    ⟨⟨0, 0, ∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩,
    ⟨⟨0, 0, 0, 0, ∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩,
    ⟨⟨∅, 0, le_rfl, fun _ => 1, fun _ _ => rfl⟩⟩, ⟨⟨1, 0, ManyBody.one_mem_weightAtMostOperators
        0⟩⟩⟩

/-- **Theorem 13.3 for every CSS code with one logical qubit** (Definition 10.5): for a code of
distance at least `2 t + 1`, a CSS frame of least weight and an encoded zero state exist, so the
noisy protocol `protocol` (Lemma 13.5 preparation and measurement of `Z̄`, teleported Hadamard,
magic-state `T`, transversal `CNOT`, Knill EC) is defined. -/
theorem exists_protocol (C : CSSCode ι) (hk : C.toStabCode.numLogical = 1) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) :
    ∃ (F : C.toStabCode.Frame (Fin 1) (Fin C.toStabCode.rank)) (z : F.toLogicalFrame.ZeroState)
      (hMin : F.IsMinWeight) (u v : ι → F2) (hu : F.xbar 0 = Pauli.ofX u)
      (hv : F.zbar 0 = Pauli.ofZ v),
        (protocol F z hMin hd hu hv).gate () = ⟨CXBranch ι, CXBranch.op, CXBranch.s⟩ := by
  obtain ⟨F, u, v, hu, hv, hMin⟩ := exists_cssFrame C hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  exact ⟨F, z, hMin, u, v, hu, hv, rfl⟩

/-- **Theorem 13.3 for every CSS code with one logical qubit**: a universal fault-tolerant
protocol from noisy gadgets exists. -/
theorem nonempty_ftProtocol (C : CSSCode ι) (hk : C.toStabCode.numLogical = 1) {t : ℕ}
    (hd : C.toStabCode.DistGE (2 * t + 1)) :
    Nonempty (FTProtocol C.toStabCode.codeSpace t (Fin 1 → F2)) := by
  obtain ⟨F, z, hMin, u, v, hu, hv, -⟩ := exists_protocol C hk hd
  exact ⟨protocol F z hMin hd hu hv⟩

/-- **The hypotheses are satisfiable**: the Steane code is a CSS code with one logical qubit and
distance `3`, so `exists_protocol` applies with `t = 1`. -/
theorem nonempty_ftProtocol_steane :
    Nonempty (FTProtocol Steane713.code.codeSpace 1 (Fin 1 → F2)) :=
  nonempty_ftProtocol Steane713.css Steane713.numLogical_code steane_distGE

end Existence

end CSSProtocol
