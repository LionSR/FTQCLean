/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation
import FTQCLean.FT.LogicalClifford
import FTQCLean.FT.HierarchyTeleportation

/-!
# 15-to-1 magic-state distillation in Hilbert space

This file derives the 15-to-1 distillation protocols of Gottesman's Section 13.5.1 in Hilbert
space, on the `[[15, 1, 3]]` code `QRM15`, and shows that their output on twirled noisy magic
states is the combinatorial model `QRM15.acceptProb`, `QRM15.logicalZErrProb` of
`FTQCLean.Codes.Quantum.Distillation`. No computation in the `2^15`-dimensional space is done
by brute force: everything goes through the CSS structure (projectors as averages of stabilizers,
character sums over `C_X` and `C_Z`, the coset-state basis).

## Results

1. **`Π = Π_X Π_Z`** (eq. (13.24)) for every CSS code (`CSSCode.projector_eq_projX_mul_projZ`),
   and the detection of phase errors on codewords: `Π Z^e w = [e ∈ C_X⊥] Z^e w`
   (`CSSCode.projector_mulVec_ofZ_mulVec`, eq. (13.26)).
2. **The logical qubit of the 15-qubit code.** The encoder `|a⟩ ↦ |ā⟩ = ¼ ∑_{x ∈ C_X} |a 1 + x⟩`
   (`QRM15.encoder`, an isometry), with `X̄ = X^{⊗ 15}`, `Z̄ = Z^{⊗ 15}`; a phase error with no
   `X`-syndrome acts as `Z̄^{e · 1}` and `e ∈ C_Z ↔ e ∈ C_X⊥ ∧ e · 1 = 0`
   (`QRM15.mem_C_Z_iff`).
3. **Transversal gates** (Protocol 13.2, steps 3–4; eq. (13.22)). `R_{π/8}^{⊗ 15} E =
   E R_{-π/8}` exactly, with no global phase (`QRM15.transversalT_mul_encoder`), and, derived
   from it, **transversal `R_{-π/4}` is the logical `R_{π/4}`**:
   `R_{-π/4}^{⊗ 15} E = E R_{π/4}` (`QRM15.transversalSdg_mul_encoder`; the book's "You can
   check this").
4. **Compressed teleportation with noisy magic states.** For any diagonal unitary `U` and any
   ancilla `U ξ`, teleportation leaves `U diag(ξ(· + b)) ψ`
   (`DistillationHilbert.teleport_diagonal_mulVec`). Phase errors `Z^e` on the magic states become
   `Z^e` on the data (`teleport_ofZ`); **`r` bad magic states only affect `r` qubits**: if the
   magic states are perfect off a set `E` (and arbitrary, even entangled, on `E`), the teleported
   error is a diagonal operator acting on `E` only (`teleport_error_local`), a combination of
   `Z^f` with `f` supported in `E` (`diagonal_eq_sum_zCoeff`, `zCoeff_eq_zero`).
5. **Protocol 13.2** as a family of Kraus operators `protocol132Kraus b` (teleportation outcome
   `b`): encoded `|+̄⟩`, compressed teleportation of `R_{π/8}^{⊗ 15}`, transversal `R_{-π/4}`,
   projection onto the code space, decoding. For phase errors `Z^e` on the magic states the
   output is `0` when `e ∉ C_X⊥` and `±2^{-15/2} Z^{e · 1} |T⟩` otherwise
   (`protocol132Kraus_mulVec_ofZ`). Any two bad magic states, with arbitrary (non-Pauli)
   errors, never cause an accepted logical error (`protocol132Kraus_mulVec_of_local`).
6. **Output on twirled noisy inputs** (Section 13.5.2): for 15 copies of any state of fidelity
   `1 - ε` with `|T⟩`, twirled, the accepted output summed over the teleportation outcomes is
   `(acceptProb ε - logicalZErrProb ε) |T⟩⟨T| + logicalZErrProb ε · Z|T⟩⟨T|Z`
   (`protocol132_output`); its trace is `QRM15.acceptProb ε` (`trace_protocol132_output`) and its
   `Z|T⟩` weight `QRM15.logicalZErrProb ε` (`protocol132_output_error`), so the normalized
   output error is `Distillation.distill15Step ε` (`≈ 35 ε³`).
7. **Protocol 13.3 and eqs. (13.20)–(13.26).** `R_{π/8}^{⊗ 15} Π = Π R_{π/8}^{⊗ 15}`
   (`transversalT_mul_projector`, eq. (13.20)); `Π_X |+⟩^{⊗ 15} = |+⟩^{⊗ 15}`
   (`projX_mulVec_plusState`) and `Π_Z |+⟩^{⊗ 15} = 2^{-5} |+̄⟩` (`projZ_mulVec_plusState`,
   eq. (13.25)); `Π Z^e |+⟩^{⊗ 15} = [e ∈ C_X⊥] 2^{-5} Z^e |+̄⟩` (`projector_mulVec_ofZ_plusState`,
   eqs. (13.24)–(13.26)); `Π R^{⊗ 15} Z^e |+⟩^{⊗ 15} = [e ∈ C_X⊥] 2^{-5} R^{⊗ 15} Z^e |+̄⟩`
   (`projector_mulVec_ofZ_magicState`, eqs. (13.21)–(13.23)). Protocol 13.3 (`protocol133Kraus`:
   syndrome projection, decoding, `R_{π/4}`) outputs `2^{-5} Z^{e · 1} |T⟩` on accepted phase
   errors (`protocol133Kraus_mulVec_ofZ`) and, on twirled inputs, `2^{-10}` times the output of
   Protocol 13.2 (`protocol133_output`).

## Remarks on the book

* Eq. (13.25) holds up to the normalization `2^{-5}`: in Protocol 13.3, which keeps only the
  trivial syndrome of all 14 generators, even perfect magic states are accepted with probability
  `2^{-10}` (`protocol133_output`), as the book remarks after eq. (13.26). The acceptance
  probability `QRM15.acceptProb ε = (1 + 15 (1 - 2ε)^8)/16` of the combinatorial model is that of
  Protocol 13.2 (`trace_protocol132_output`), not of Protocol 13.3 as written; the normalized
  output error is the same.
* "`Π_{15,X}` consisting of the sum over `X` generators" is the normalized average over the
  `X`-type stabilizer group (`CSSCode.projX`).

## Model

States are vectors on bit strings, operators are matrices, as in
`FTQCLean.FT.GateTeleportation`. The teleportation register is `Bool × ι` (data `false`,
magic states `true`); a Kraus operator includes the post-selection on the trivial syndrome and
the ancilla outcome. Inputs are twirled as in `MagicTwirl.twirlT`, whose product is the
independent `Z`-error model by `Distillation.piKron_twirlT_eq_sum`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.5.1 (Protocols 13.2 and 13.3, eqs. (13.20)–(13.26), pp. 237–239) and Section 13.5.2.
-/

open Finset Matrix

/-! ### Part 1: The projector of a CSS code is `Π_X Π_Z` (eq. (13.24)) -/

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)

/-- `Z^b` multiplies the amplitude of `|v⟩` by `(-1)^{b · v}`. -/
theorem toMatrix_ofZ_mulVec_apply (b : ι → F2) (ψ : (ι → F2) → ℂ) (v : ι → F2) :
    (Pauli.toMatrix (Pauli.ofZ b) *ᵥ ψ) v = (-1 : ℂ) ^ (b ⬝ᵥ v).val * ψ v := by
  simp only [mulVec, dotProduct, Pauli.toMatrix_apply, GenPauli.ofZ_x, GenPauli.ofZ_z,
    GenPauli.ofZ_phase, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul]

/-- `X^a` sends the amplitude of `|v⟩` to `|v + a⟩`. -/
theorem toMatrix_ofX_mulVec_apply (a : ι → F2) (ψ : (ι → F2) → ℂ) (v : ι → F2) :
    (Pauli.toMatrix (Pauli.ofX a) *ᵥ ψ) v = ψ (v + a) := by
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single (v + a)]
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

/-- `Z^b` is the diagonal matrix of the signs `(-1)^{b · v}`. -/
theorem toMatrix_ofZ_eq_diagonal (b : ι → F2) :
    Pauli.toMatrix (Pauli.ofZ b) = Matrix.diagonal fun v => (-1 : ℂ) ^ (b ⬝ᵥ v).val := by
  ext t s
  rw [Pauli.toMatrix_apply, Matrix.diagonal_apply]
  by_cases h : t = s
  · subst h
    simp [show (0 : ZMod 4).val = 0 from rfl]
  · simp [h]

open Classical in
/-- The projector `Π_X = |C_X|⁻¹ ∑_{x ∈ C_X} X^x` onto the `+1` eigenspace of the `X`-type
stabilizers (Gottesman, eq. (13.24): "`Π_{15,X}` consisting of the sum over `X` generators"). -/
noncomputable def projX : Matrix (ι → F2) (ι → F2) ℂ :=
  (Nat.card C.C_X : ℂ)⁻¹ • ∑ x ∈ univ.filter (· ∈ C.C_X), Pauli.toMatrix (Pauli.ofX x)

open Classical in
/-- The projector `Π_Z = |C_Z|⁻¹ ∑_{z ∈ C_Z} Z^z` onto the `+1` eigenspace of the `Z`-type
stabilizers. -/
noncomputable def projZ : Matrix (ι → F2) (ι → F2) ℂ :=
  (Nat.card C.C_Z : ℂ)⁻¹ • ∑ z ∈ univ.filter (· ∈ C.C_Z), Pauli.toMatrix (Pauli.ofZ z)

private theorem natCard_ne_zero {κ : Type*} [Finite κ] (D : LinearCode F2 κ) :
    (Nat.card D : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Nat.card_pos.ne'

open Classical in
theorem card_filter_mem (D : LinearCode F2 ι) :
    (univ.filter (· ∈ D)).card = Nat.card D := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
/-- The character sum over a linear code, as a sum over its elements. -/
theorem sum_filter_neg_one_pow (D : LinearCode F2 ι) (w : ι → F2) :
    ∑ v ∈ univ.filter (· ∈ D), (-1 : ℂ) ^ (w ⬝ᵥ v).val =
      if w ∈ D.dual then (Nat.card D : ℂ) else 0 := by
  rw [Finset.sum_filter, ← sum_neg_one_pow_dotProduct D w]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [dotProduct_comm]

open Classical in
/-- `Π_Z` keeps the amplitudes on `C_Z⊥` and kills the others. -/
theorem projZ_mulVec_apply (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (C.projZ *ᵥ ψ) y = if y ∈ C.C_Z.dual then ψ y else 0 := by
  classical
  rw [projZ, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply]
  simp only [toMatrix_ofZ_mulVec_apply, smul_eq_mul]
  rw [← Finset.sum_mul]
  have h := sum_filter_neg_one_pow C.C_Z y
  simp only [dotProduct_comm y] at h
  rw [h]
  split_ifs
  · rw [← mul_assoc, inv_mul_cancel₀ (natCard_ne_zero _), one_mul]
  · simp

open Classical in
/-- `Π_X` averages the amplitudes over the cosets of `C_X`. -/
theorem projX_mulVec_apply (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (C.projX *ᵥ ψ) y =
      (Nat.card C.C_X : ℂ)⁻¹ * ∑ x ∈ univ.filter (· ∈ C.C_X), ψ (y + x) := by
  classical
  rw [projX, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply]
  simp only [toMatrix_ofX_mulVec_apply, smul_eq_mul]

/-- The vectors of the code space are invariant under the translations by `C_X` and vanish off
`C_Z⊥`. -/
theorem apply_add_of_mem_codeSpace {w : (ι → F2) → ℂ} (hw : w ∈ C.toStabCode.codeSpace)
    {x : ι → F2} (hx : x ∈ C.C_X) (y : ι → F2) : w (y + x) = w y := by
  have h := congrFun (hw (Pauli.ofX x) (ofX_mem_toStabCode_iff.2 hx)) y
  rwa [toMatrix_ofX_mulVec_apply] at h

theorem apply_eq_zero_of_mem_codeSpace {w : (ι → F2) → ℂ} (hw : w ∈ C.toStabCode.codeSpace)
    {y : ι → F2} (hy : y ∉ C.C_Z.dual) : w y = 0 := by
  rw [LinearCode.mem_dual] at hy
  push Not at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have h := congrFun (hw (Pauli.ofZ z) (ofZ_mem_toStabCode_iff.2 hz)) y
  rw [toMatrix_ofZ_mulVec_apply, F2.eq_one_of_ne_zero hzy,
    show (1 : F2).val = 1 from rfl, pow_one, neg_one_mul] at h
  exact CharZero.neg_eq_self_iff.1 h

/-- **`Π = Π_X Π_Z`** (Gottesman, eq. (13.24)): the projector onto the code space of a CSS code,
the average of its stabilizers, is the product of the averages of its `X`-type and of its
`Z`-type stabilizers. -/
theorem projector_eq_projX_mul_projZ : C.toStabCode.projector = C.projX * C.projZ := by
  classical
  set fX := univ.filter (· ∈ C.C_X)
  set fZ := univ.filter (· ∈ C.C_Z)
  set fS := univ.filter (· ∈ C.toStabCode)
  have hi : ∀ p ∈ fX ×ˢ fZ, (Pauli.ofX p.1 * Pauli.ofZ p.2 : Pauli ι) ∈ fS := by
    rintro ⟨x, z⟩ hp
    obtain ⟨hx, hz⟩ := Finset.mem_product.1 hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_toStabCode.2 ⟨?_, ?_, ?_⟩⟩
    · simpa using (Finset.mem_filter.1 hx).2
    · simpa using (Finset.mem_filter.1 hz).2
    · simp
  have hj : ∀ P ∈ fS, (P.x, P.z) ∈ fX ×ˢ fZ := by
    intro P hP
    obtain ⟨hx, hz, _⟩ := mem_toStabCode.1 (Finset.mem_filter.1 hP).2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩⟩
  have hji : ∀ p ∈ fX ×ˢ fZ,
      (((Pauli.ofX p.1 * Pauli.ofZ p.2 : Pauli ι)).x, (Pauli.ofX p.1 * Pauli.ofZ p.2 : Pauli ι).z)
        = p := by
    rintro ⟨x, z⟩ _
    simp
  have hij : ∀ P ∈ fS, (Pauli.ofX P.x * Pauli.ofZ P.z : Pauli ι) = P := by
    intro P hP
    obtain ⟨_, _, hph⟩ := mem_toStabCode.1 (Finset.mem_filter.1 hP).2
    ext1
    · simp
    · simp
    · simp [hph]
  have hsum : ∑ P ∈ fS, Pauli.toMatrix P =
      ∑ p ∈ fX ×ˢ fZ, Pauli.toMatrix (Pauli.ofX p.1) * Pauli.toMatrix (Pauli.ofZ p.2) := by
    refine (Finset.sum_nbij' (fun p => Pauli.ofX p.1 * Pauli.ofZ p.2) (fun P => (P.x, P.z))
      hi hj hji hij fun p _ => ?_).symm
    rw [map_mul]
  have hcard : (Nat.card C.toStabCode : ℂ) = Nat.card C.C_X * Nat.card C.C_Z := by
    have h1 : fS.card = (fX ×ˢ fZ).card :=
      (Finset.card_nbij' (fun P => (P.x, P.z)) (fun p => Pauli.ofX p.1 * Pauli.ofZ p.2)
        hj hi hij hji)
    rw [Finset.card_product, card_filter_mem, card_filter_mem] at h1
    have h2 : fS.card = Nat.card C.toStabCode := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← h2, h1]
    push_cast
    ring
  rw [StabCode.projector, projX, projZ, hsum, hcard, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv, Finset.sum_mul_sum, Finset.sum_product]

open Classical in
/-- **Phase errors on a codeword are detected by `Π_X`** (Gottesman, eq. (13.26)): for a vector
`w` of the code space and a phase error `Z^e`, `Π Z^e w = Π_X Z^e w` is `Z^e w` when `e ∈ C_X⊥`
(no `X`-syndrome) and `0` otherwise. -/
theorem projector_mulVec_ofZ_mulVec {w : (ι → F2) → ℂ} (hw : w ∈ C.toStabCode.codeSpace)
    (e : ι → F2) :
    C.toStabCode.projector *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ w) =
      if e ∈ C.C_X.dual then Pauli.toMatrix (Pauli.ofZ e) *ᵥ w else 0 := by
  classical
  have hZ : C.projZ *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ w) = Pauli.toMatrix (Pauli.ofZ e) *ᵥ w := by
    funext y
    rw [projZ_mulVec_apply]
    split_ifs with hy
    · rfl
    · rw [toMatrix_ofZ_mulVec_apply, C.apply_eq_zero_of_mem_codeSpace hw hy, mul_zero]
  rw [projector_eq_projX_mul_projZ, ← Matrix.mulVec_mulVec, hZ]
  funext y
  rw [projX_mulVec_apply]
  have hterm : ∀ x ∈ univ.filter (· ∈ C.C_X),
      (Pauli.toMatrix (Pauli.ofZ e) *ᵥ w) (y + x) =
        (-1 : ℂ) ^ (e ⬝ᵥ x).val * (Pauli.toMatrix (Pauli.ofZ e) *ᵥ w) y := by
    intro x hx
    rw [toMatrix_ofZ_mulVec_apply, toMatrix_ofZ_mulVec_apply,
      C.apply_add_of_mem_codeSpace hw (Finset.mem_filter.1 hx).2, dotProduct_add,
      neg_one_pow_val_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_filter_neg_one_pow]
  split_ifs with he
  · rw [← mul_assoc, inv_mul_cancel₀ (natCard_ne_zero _), one_mul]
  · simp

end CSSCode

/-! ### Part 2: Single-qubit rotations -/

namespace DistillationHilbert

open MagicTwirl GateTeleportation

theorem rot_mul_rot (a b : ℝ) : Qubit.rot a * Qubit.rot b = Qubit.rot (a + b) := by
  rw [Qubit.rot, Qubit.rot, Qubit.rot, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rot_zero : Qubit.rot 0 = 1 := by
  rw [Qubit.rot, ← Matrix.diagonal_one]
  congr 1
  funext s
  simp

theorem rot_conjTranspose (θ : ℝ) : (Qubit.rot θ)ᴴ = Qubit.rot (-θ) := by
  rw [Qubit.rot, Qubit.rot, Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun s => ?_)
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  refine congrArg Complex.exp ?_
  rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl, Complex.conj_ofReal, Complex.conj_I]

theorem rot_mul_rot_neg (θ : ℝ) : Qubit.rot θ * Qubit.rot (-θ) = 1 := by
  rw [rot_mul_rot, add_neg_cancel, rot_zero]

/-- `R_{π/8} |+⟩ = |T⟩`, the magic state. -/
theorem rot_mulVec_ketPlus : Qubit.rot (Real.pi / 8) *ᵥ ketPlus = magicStateT := rfl

/-- The entries of `R_θ`. -/
theorem rot_apply_self (θ : ℝ) (a : F2) :
    Qubit.rot θ a a = Complex.exp ((-1 : ℂ) ^ (a.val + 1) * θ * Complex.I) := by
  simp [Qubit.rot]

end DistillationHilbert

/-! ### Part 3: The logical basis, encoder and decoder of the 15-qubit code -/

namespace QRM15

open MagicTwirl GateTeleportation DistillationHilbert

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- `|C_X| = 16`. -/
theorem natCard_C_X : Nat.card QRM15.C_X = 16 := by
  rw [Module.natCard_eq_pow_finrank (K := F2), finrank_C_X, Nat.card_zmod]
  norm_num

/-- The all-ones vector is not an `X`-stabilizer (its weight is `15`, not `0 mod 8`). -/
theorem one_notMem_C_X : (1 : Q15 → F2) ∉ QRM15.C_X := by
  intro h
  have h0 := hammingNorm_mod_eight 1 h
  have h7 := hammingNorm_one_add_mod_eight 0 QRM15.C_X.zero_mem
  rw [add_zero] at h7
  omega

/-- The all-ones vector is a logical `Z` operator: it commutes with the `X`-stabilizers. -/
theorem one_mem_dual_C_X : (1 : Q15 → F2) ∈ QRM15.C_X.dual := by
  rw [dual_C_X_eq_puncturedReedMuller_two]
  exact one_mem_puncturedReedMuller 2 4

/-- **The `Z`-stabilizers are the undetected phase errors acting trivially**: a phase error `e`
is a `Z`-stabilizer exactly when it commutes with the `X`-stabilizers and with the logical
`X̄ = X^{⊗ 15}`. -/
theorem mem_C_Z_iff {e : Q15 → F2} : e ∈ QRM15.C_Z ↔ e ∈ QRM15.C_X.dual ∧ e ⬝ᵥ 1 = 0 := by
  constructor
  · intro he
    refine ⟨QRM15.C_Z_le_C_X_dual he, ?_⟩
    exact LinearCode.mem_dual.1 one_mem_dual_C_Z e he
  · rintro ⟨hX, h1⟩
    rw [← LinearCode.dual_dual QRM15.C_Z, LinearCode.mem_dual]
    intro u hu
    rw [dual_C_Z_eq_puncturedReedMuller_one, mem_puncturedReedMuller_iff_mem_even_or_one_add]
      at hu
    rcases hu with hu | ⟨x, hx, rfl⟩
    · exact LinearCode.mem_dual.1 hX u hu
    · rw [add_dotProduct, LinearCode.mem_dual.1 hX x hx, add_zero, dotProduct_comm, h1]

/-- The normalized logical basis state `|ā⟩ = ¼ ∑_{x ∈ C_X} |a 1 + x⟩` of the 15-qubit code. -/
noncomputable def logicalKet (a : F2) : (Q15 → F2) → ℂ :=
  (4 : ℂ)⁻¹ • QRM15.cosetState (a • 1)

theorem logicalKet_zero : logicalKet 0 = (4 : ℂ)⁻¹ • QRM15.cosetState 0 := by
  rw [logicalKet, zero_smul]

theorem logicalKet_one : logicalKet 1 = (4 : ℂ)⁻¹ • QRM15.cosetState 1 := by
  rw [logicalKet, one_smul]

theorem smul_one_mem_dual_C_Z (a : F2) : (a • 1 : Q15 → F2) ∈ QRM15.C_Z.dual :=
  QRM15.C_Z.dual.smul_mem a one_mem_dual_C_Z

theorem logicalKet_mem_codeSpace (a : F2) : logicalKet a ∈ QRM15.toStabCode.codeSpace :=
  Submodule.smul_mem _ _ (CSSCode.cosetState_mem_codeSpace (smul_one_mem_dual_C_Z a))

/-- The logical basis is orthonormal. -/
theorem star_logicalKet_dotProduct (a b : F2) :
    star (logicalKet a) ⬝ᵥ logicalKet b = if a = b then 1 else 0 := by
  rw [logicalKet, logicalKet, star_smul, smul_dotProduct, dotProduct_smul]
  split_ifs with hab
  · subst hab
    rw [CSSCode.star_cosetState_dotProduct_self, natCard_C_X]
    simp only [smul_eq_mul, star_inv₀, star_ofNat]
    norm_num
  · have hne : a • (1 : Q15 → F2) - b • 1 ∉ QRM15.C_X := by
      rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one b with rfl | rfl
      · exact absurd rfl hab
      · intro h
        apply one_notMem_C_X
        simpa using QRM15.C_X.neg_mem h
      · simpa using one_notMem_C_X
      · exact absurd rfl hab
    rw [CSSCode.star_cosetState_dotProduct_eq_zero hne]
    simp

/-- The encoder `|a⟩ ↦ |ā⟩` of the 15-qubit code, with logical operators `X̄ = X^{⊗ 15}` and
`Z̄ = Z^{⊗ 15}` (`toMatrix_ofX_one_mulVec_logicalKet`, `toMatrix_ofZ_one_mulVec_logicalKet`). -/
noncomputable def encoder : Matrix (Q15 → F2) F2 ℂ := Matrix.of fun y a => logicalKet a y

/-- The decoder: the adjoint of the encoder. On the code space it inverts the encoder. -/
noncomputable def decoder : Matrix F2 (Q15 → F2) ℂ := encoderᴴ

theorem encoder_mulVec (v : F2 → ℂ) : encoder *ᵥ v = v 0 • logicalKet 0 + v 1 • logicalKet 1 := by
  funext y
  simp only [encoder, Matrix.mulVec, dotProduct, Matrix.of_apply, sum_F2, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem encoder_mulVec_mem_codeSpace (v : F2 → ℂ) :
    encoder *ᵥ v ∈ QRM15.toStabCode.codeSpace := by
  rw [encoder_mulVec]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (logicalKet_mem_codeSpace 0))
    (Submodule.smul_mem _ _ (logicalKet_mem_codeSpace 1))

/-- `E† E = 1`: the encoder is an isometry. -/
theorem decoder_mul_encoder : decoder * encoder = 1 := by
  ext a b
  rw [decoder, Matrix.mul_apply, Matrix.one_apply, ← star_logicalKet_dotProduct]
  simp only [encoder, Matrix.conjTranspose_apply, Matrix.of_apply, dotProduct, Pi.star_apply]

theorem decoder_mulVec_encoder_mulVec (v : F2 → ℂ) : decoder *ᵥ (encoder *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, decoder_mul_encoder, Matrix.one_mulVec]

/-- The columns of a product with the encoder. -/
theorem mul_encoder_apply {κ : Type*} (M : Matrix κ (Q15 → F2) ℂ) (y : κ) (a : F2) :
    (M * encoder) y a = (M *ᵥ logicalKet a) y := by
  simp only [Matrix.mul_apply, encoder, Matrix.of_apply, Matrix.mulVec, dotProduct]

theorem encoder_mul_diagonal_apply (d : F2 → ℂ) (y : Q15 → F2) (a : F2) :
    (encoder * Matrix.diagonal d) y a = d a * logicalKet a y := by
  rw [Matrix.mul_diagonal, encoder, Matrix.of_apply, mul_comm]

/-- The logical `X̄ = X^{⊗ 15}` flips the logical basis. -/
theorem toMatrix_ofX_one_mulVec_logicalKet (a : F2) :
    Pauli.toMatrix (Pauli.ofX 1) *ᵥ logicalKet a = logicalKet (a + 1) := by
  rw [logicalKet, logicalKet, Matrix.mulVec_smul, CSSCode.toMatrix_ofX_mulVec_cosetState,
    add_smul, one_smul]

/-- A phase error `Z^e` with no `X`-syndrome acts on the logical basis as `Z̄^{e · 1}`. -/
theorem toMatrix_ofZ_mulVec_logicalKet {e : Q15 → F2} (he : e ∈ QRM15.C_X.dual) (a : F2) :
    Pauli.toMatrix (Pauli.ofZ e) *ᵥ logicalKet a =
      ((-1 : ℂ) ^ (e ⬝ᵥ 1 * a).val) • logicalKet a := by
  rw [logicalKet, Matrix.mulVec_smul, CSSCode.toMatrix_ofZ_mulVec_cosetState he, smul_comm,
    dotProduct_smul, smul_eq_mul, mul_comm a]

/-- The logical `Z̄ = Z^{⊗ 15}` is diagonal in the logical basis. -/
theorem toMatrix_ofZ_one_mulVec_logicalKet (a : F2) :
    Pauli.toMatrix (Pauli.ofZ 1) *ᵥ logicalKet a = ((-1 : ℂ) ^ a.val) • logicalKet a := by
  rw [toMatrix_ofZ_mulVec_logicalKet one_mem_dual_C_X]
  have h : (1 : Q15 → F2) ⬝ᵥ 1 = 1 := by
    simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, card]
    rfl
  rw [h, one_mul]

/-- **A phase error on an encoded state** (Gottesman, eq. (13.26)): if `Z^e` has no `X`-syndrome
(`e ∈ C_X⊥`), then `Z^e E = E Z^{e · 1}`: it acts as the logical `Z̄` when `e ∉ C_Z` and
trivially when `e ∈ C_Z`. -/
theorem toMatrix_ofZ_mulVec_encoder_mulVec {e : Q15 → F2} (he : e ∈ QRM15.C_X.dual)
    (v : F2 → ℂ) :
    Pauli.toMatrix (Pauli.ofZ e) *ᵥ (encoder *ᵥ v) = encoder *ᵥ (xzMat 0 (e ⬝ᵥ 1) *ᵥ v) := by
  rw [encoder_mulVec, encoder_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    toMatrix_ofZ_mulVec_logicalKet he, toMatrix_ofZ_mulVec_logicalKet he, smul_smul, smul_smul]
  simp only [Matrix.mulVec, dotProduct, sum_F2, xzMat_apply]
  simp [mul_comm]

open Classical in
/-- **Error detection on the 15-qubit code** (Gottesman, eq. (13.26)): the projection onto the
code space of a phase error `Z^e` applied to an encoded state `E v` is `E Z^{e · 1} v` when `e`
has no `X`-syndrome, and `0` otherwise. -/
theorem projector_mulVec_ofZ_encoder (e : Q15 → F2) (v : F2 → ℂ) :
    QRM15.toStabCode.projector *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (encoder *ᵥ v)) =
      if e ∈ QRM15.C_X.dual then encoder *ᵥ (xzMat 0 (e ⬝ᵥ 1) *ᵥ v) else 0 := by
  classical
  rw [CSSCode.projector_mulVec_ofZ_mulVec _ (encoder_mulVec_mem_codeSpace v)]
  split_ifs with he
  · exact toMatrix_ofZ_mulVec_encoder_mulVec he v
  · rfl

end QRM15

/-! ### Part 4: Transversal gates on the 15-qubit code (Protocol 13.2, steps 3–4) -/

namespace QRM15

open MagicTwirl GateTeleportation DistillationHilbert

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

private theorem exp_sub_two_pi (z : ℂ) :
    Complex.exp (z - 2 * Real.pi * Complex.I) = Complex.exp z := by
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- **Transversal `R_{π/8}` is the logical `R_{-π/8}`, exactly** (Gottesman, eq. (13.22)):
`R_{π/8}^{⊗ 15} E = E R_{-π/8}`, with no global phase. This is the exact form of
`QRM15.transversalT_mulVec_cosetState_zero` and `QRM15.transversalT_mulVec_cosetState_one`. -/
theorem transversalT_mul_encoder :
    Clifford.transversalT Q15 * encoder = encoder * Qubit.rot (-(Real.pi / 8)) := by
  ext y a
  rw [mul_encoder_apply, Qubit.rot, encoder_mul_diagonal_apply]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [logicalKet_zero, Matrix.mulVec_smul, transversalT_mulVec_cosetState_zero, smul_comm,
      Pi.smul_apply, smul_eq_mul]
    refine congrArg (· * _) ?_
    rw [show (-(15 : ℂ) * (Real.pi / 8) * Complex.I) =
      ((-1 : ℂ) ^ ((0 : F2).val + 1) * ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I) -
        2 * Real.pi * Complex.I by
          simp only [show (0 : F2).val = 0 from rfl]; push_cast; ring, exp_sub_two_pi]
  · rw [logicalKet_one, Matrix.mulVec_smul, transversalT_mulVec_cosetState_one, smul_comm,
      Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
    refine congrArg (· * _) ?_
    rw [show (-(15 : ℂ) * (Real.pi / 8) * Complex.I + -(Real.pi / 4) * Complex.I) =
      ((-1 : ℂ) ^ ((1 : F2).val + 1) * ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I) -
        2 * Real.pi * Complex.I by
          simp only [show (1 : F2).val = 1 from rfl]; push_cast; ring, exp_sub_two_pi]

/-- `R_{-π/8}^{⊗ 15} E = E R_{π/8}`: derived from `transversalT_mul_encoder` and unitarity. -/
theorem conjTranspose_transversalT_mul_encoder :
    (Clifford.transversalT Q15)ᴴ * encoder = encoder * Qubit.rot (Real.pi / 8) := by
  have hT : (Clifford.transversalT Q15)ᴴ * Clifford.transversalT Q15 = 1 := by
    have := Clifford.transversalT_mem_unitaryGroup (ι := Q15)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this
    exact this
  calc (Clifford.transversalT Q15)ᴴ * encoder
      = (Clifford.transversalT Q15)ᴴ * encoder *
          (Qubit.rot (-(Real.pi / 8)) * Qubit.rot (Real.pi / 8)) := by
        rw [rot_mul_rot, neg_add_cancel, rot_zero, Matrix.mul_one]
    _ = ((Clifford.transversalT Q15)ᴴ * Clifford.transversalT Q15) * encoder *
          Qubit.rot (Real.pi / 8) := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ encoder, ← transversalT_mul_encoder,
          Matrix.mul_assoc _ (Clifford.transversalT Q15)]
    _ = encoder * Qubit.rot (Real.pi / 8) := by rw [hT, Matrix.one_mul]

end QRM15

namespace DistillationHilbert

open MagicTwirl GateTeleportation

/-- The transversal `R_{-π/4} = R_{π/4}†` gate `(R_{-π/4})^{⊗ n}` (Protocol 13.2, step 4). -/
noncomputable def transversalSdg (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron fun _ => Qubit.rot (-(Real.pi / 4))

/-- `R_{-π/4}^{⊗ n} = (R_{-π/8}^{⊗ n})^2`. -/
theorem transversalSdg_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    transversalSdg ι = (Clifford.transversalT ι)ᴴ * (Clifford.transversalT ι)ᴴ := by
  rw [transversalSdg, Clifford.transversalT, Matrix.piKron_conjTranspose, Matrix.piKron_mul]
  congr 1
  funext _
  rw [rot_conjTranspose, rot_mul_rot]
  congr 1
  ring

/-- `R_{-π/4}^{⊗ n}` is diagonal. -/
theorem transversalSdg_eq_diagonal (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ d : (ι → F2) → ℂ, transversalSdg ι = Matrix.diagonal d := by
  obtain ⟨u, hu⟩ : ∃ u : (ι → F2) → ℂ, Clifford.transversalT ι = Matrix.diagonal u :=
    ⟨_, Clifford.transversalT_eq_diagonal⟩
  refine ⟨fun s => star (u s) * star (u s), ?_⟩
  rw [transversalSdg_eq, hu, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rfl

end DistillationHilbert

namespace QRM15

open MagicTwirl GateTeleportation DistillationHilbert

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- **Transversal `R_{-π/4}` is the logical `R_{π/4}` on the 15-qubit code** (Gottesman,
Protocol 13.2, step 4: "The logical `π/4` gate can be performed on the 15-qubit code using
transversal `-π/4` gates. (You can check this.)"): `R_{-π/4}^{⊗ 15} E = E R_{π/4}`, with no
global phase. Derived from transversal `T` being the logical `T†`
(`transversalT_mul_encoder`), since `R_{-π/4} = (R_{π/8}†)^2`. -/
theorem transversalSdg_mul_encoder :
    transversalSdg Q15 * encoder = encoder * Qubit.rot (Real.pi / 4) := by
  rw [transversalSdg_eq, Matrix.mul_assoc, conjTranspose_transversalT_mul_encoder,
    ← Matrix.mul_assoc, conjTranspose_transversalT_mul_encoder, Matrix.mul_assoc, rot_mul_rot]
  congr 2
  ring

/-- Transversal `R_{-π/4}` preserves the code space of the 15-qubit code. -/
theorem transversalSdg_mulVec_encoder (v : F2 → ℂ) :
    transversalSdg Q15 *ᵥ (encoder *ᵥ v) = encoder *ᵥ (Qubit.rot (Real.pi / 4) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, transversalSdg_mul_encoder, ← Matrix.mulVec_mulVec]

/-- **Steps 3–4 of Protocol 13.2 without errors**: transversal `R_{π/8}` followed by
transversal `R_{-π/4}` is the logical `R_{π/8}`: `R_{-π/4}^{⊗ 15} R_{π/8}^{⊗ 15} E =
E R_{π/8}`, so `|+̄⟩` goes to the encoded magic state `E |T⟩`. -/
theorem transversalSdg_mul_transversalT_mul_encoder :
    transversalSdg Q15 * Clifford.transversalT Q15 * encoder =
      encoder * Qubit.rot (Real.pi / 8) := by
  rw [Matrix.mul_assoc, transversalT_mul_encoder, ← Matrix.mul_assoc, transversalSdg_mul_encoder,
    Matrix.mul_assoc, rot_mul_rot]
  congr 2
  ring

end QRM15

/-! ### Part 5: Gate teleportation with noisy magic states (compressed teleportation) -/

namespace DistillationHilbert

open MagicTwirl GateTeleportation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gate teleportation with an arbitrary ancilla** (Gottesman, Section 13.5.1, "compressed
gate teleportation"). For a diagonal unitary `U = diag(u)` and any ancilla state `U ξ` (the magic
state `U |+⟩^{⊗ n}` has `ξ = |+⟩^{⊗ n}`), coupling `|ψ⟩ ⊗ U ξ` by the transversal `CNOT`,
projecting the ancilla onto the outcome `b` and applying the Clifford correction
`U X^b U† X^b` leaves the data register in the state `U D_b ψ` with
`D_b = diag(x ↦ ξ(x + b))`. -/
theorem teleport_diagonal_mulVec {u : (ι → F2) → ℂ} (hu : ∀ x, star (u x) * u x = 1)
    (ψ ξ : (ι → F2) → ℂ) (b : ι → F2) :
    onData (diagCorr (Matrix.diagonal u) b) *ᵥ
        (ancProj b *ᵥ (blockCNOT ι *ᵥ tensorBlock ψ (Matrix.diagonal u *ᵥ ξ))) =
      tensorBlock (Matrix.diagonal u *ᵥ fun x => ξ (x + b) * ψ x) (Pi.single b 1) := by
  ext s
  rw [diagCorr_eq_diagonal, onData_diagonal, ancProj_eq_diagonal, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, blockCNOT_mulVec_apply, tensorBlock, tensorBlock,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
  set x : ι → F2 := fun i => s (false, i)
  set y : ι → F2 := fun i => s (true, i)
  have hsum : (fun i => (if (true, i).1 then s (true, (true, i).2) + s (false, (true, i).2)
      else s (false, (true, i).2))) = y + x := rfl
  have hdata : (fun i => (if (false, i).1 then s (true, (false, i).2) + s (false, (false, i).2)
      else s (false, (false, i).2))) = x := rfl
  rw [hsum, hdata]
  by_cases hyb : y = b
  · subst hyb
    simp only [↓reduceIte, one_mul, Pi.single_eq_same, mul_one, add_comm y x]
    calc u x * star (u (x + y)) * (ψ x * (u (x + y) * ξ (x + y)))
        = u x * (ξ (x + y) * ψ x) * (star (u (x + y)) * u (x + y)) := by ring
      _ = u x * (ξ (x + y) * ψ x) := by rw [hu (x + y), mul_one]
  · simp [hyb]

end DistillationHilbert

namespace DistillationHilbert

open MagicTwirl GateTeleportation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalization `2^{-n/2}` of gate teleportation on `n` qubits. -/
noncomputable def telNorm (ι : Type*) [Fintype ι] : ℂ :=
  ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹

omit [DecidableEq ι] in
theorem plusState_apply (y : ι → F2) : plusState ι y = telNorm ι := rfl

omit [DecidableEq ι] in
theorem telNorm_mul_star : telNorm ι * star (telNorm ι) = ((2 : ℂ) ^ Fintype.card ι)⁻¹ := by
  classical
  have h := star_plusState_dotProduct ι
  simp only [dotProduct, Pi.star_apply, plusState_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, ZMod.card, nsmul_eq_mul] at h
  have h2 : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [mul_comm]
  push_cast at h
  field_simp
  linear_combination h

/-- Diagonal matrices commute. -/
theorem diagonal_mulVec_comm (d d' : (ι → F2) → ℂ) (v : (ι → F2) → ℂ) :
    Matrix.diagonal d *ᵥ (Matrix.diagonal d' *ᵥ v) =
      Matrix.diagonal d' *ᵥ (Matrix.diagonal d *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext s
  ring

theorem diagonal_mulVec_ofZ_comm (d : (ι → F2) → ℂ) (e : ι → F2) (v : (ι → F2) → ℂ) :
    Matrix.diagonal d *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ v) =
      Pauli.toMatrix (Pauli.ofZ e) *ᵥ (Matrix.diagonal d *ᵥ v) := by
  rw [CSSCode.toMatrix_ofZ_eq_diagonal, diagonal_mulVec_comm]

/-- **Phase errors on the magic states become phase errors on the data** (Protocol 13.2,
step 3): teleporting `U = diag(u)` with the ancilla `Z^e U |+⟩^{⊗ n}` (phase errors on the magic
states in `e`) applies `Z^e U` to the data, up to the sign `(-1)^{e · b}`. -/
theorem teleport_ofZ {u : (ι → F2) → ℂ} (hu : ∀ x, star (u x) * u x = 1)
    (ψ : (ι → F2) → ℂ) (e b : ι → F2) :
    onData (diagCorr (Matrix.diagonal u) b) *ᵥ
        (ancProj b *ᵥ (blockCNOT ι *ᵥ tensorBlock ψ
          (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Matrix.diagonal u)))) =
      ((-1 : ℂ) ^ (e ⬝ᵥ b).val * telNorm ι) •
        tensorBlock (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (Matrix.diagonal u *ᵥ ψ)) (Pi.single b 1) := by
  rw [magicState, ← diagonal_mulVec_ofZ_comm, teleport_diagonal_mulVec hu]
  funext s
  simp only [tensorBlock, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
    CSSCode.toMatrix_ofZ_mulVec_apply, plusState_apply, dotProduct_add,
    CSSCode.neg_one_pow_val_add]
  ring

/-- **`r` bad magic states only affect `r` qubits** (Gottesman, Protocol 13.2: "since the
teleportation circuit for a single magic state only touches a single qubit of the 15-qubit code,
`r` incorrect magic states can only produce errors on `r` qubits"). If the ancilla is `U ξ` with
`ξ` depending only on the coordinates in a set `E` of qubits (for instance, the magic states are
perfect off `E` and arbitrary, even entangled, on `E`: `ξ = |+⟩^{⊗ E^c} ⊗ χ_E`), then the
teleported data is `U D ψ` for a diagonal operator `D` that acts only on the qubits in `E`. -/
theorem teleport_error_local {u : (ι → F2) → ℂ} (hu : ∀ x, star (u x) * u x = 1)
    (ψ ξ : (ι → F2) → ℂ) (b : ι → F2) {E : Finset ι}
    (hξ : ∀ y y' : ι → F2, (∀ j ∈ E, y j = y' j) → ξ y = ξ y') :
    ∃ d : (ι → F2) → ℂ, (∀ x x' : ι → F2, (∀ j ∈ E, x j = x' j) → d x = d x') ∧
      onData (diagCorr (Matrix.diagonal u) b) *ᵥ
          (ancProj b *ᵥ (blockCNOT ι *ᵥ tensorBlock ψ (Matrix.diagonal u *ᵥ ξ))) =
        tensorBlock (Matrix.diagonal u *ᵥ (Matrix.diagonal d *ᵥ ψ)) (Pi.single b 1) := by
  refine ⟨fun x => ξ (x + b), fun x x' h => hξ _ _ fun j hj => ?_, ?_⟩
  · simp [h j hj]
  · rw [teleport_diagonal_mulVec hu]
    congr 2
    funext x
    rw [Matrix.mulVec_diagonal]

/-! #### Fourier expansion of diagonal operators in `Z`-type Paulis -/

/-- The coefficient of `Z^f` in the expansion of `diag(d)`. -/
noncomputable def zCoeff (d : (ι → F2) → ℂ) (f : ι → F2) : ℂ :=
  ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y, (-1 : ℂ) ^ (f ⬝ᵥ y).val * d y

/-- `diag(d) = ∑_f d̂(f) Z^f`. -/
theorem diagonal_eq_sum_zCoeff (d : (ι → F2) → ℂ) :
    Matrix.diagonal d = ∑ f, zCoeff d f • Pauli.toMatrix (Pauli.ofZ f) := by
  have h2 : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hval : ∀ x, ∑ f, zCoeff d f * (-1 : ℂ) ^ (f ⬝ᵥ x).val = d x := by
    intro x
    simp only [zCoeff]
    have key : ∀ f : ι → F2, (((2 : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ y, (-1 : ℂ) ^ (f ⬝ᵥ y).val * d y) * (-1 : ℂ) ^ (f ⬝ᵥ x).val =
          ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y, d y * (-1 : ℂ) ^ (f ⬝ᵥ (y + x)).val := by
      intro f
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [dotProduct_add, CSSCode.neg_one_pow_val_add]
      ring
    simp_rw [key]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, HierarchyTeleportation.sum_neg_one_pow_dotProduct]
    rw [Finset.sum_eq_single x]
    · rw [F2.vec_add_self, ite_eq_left rfl, mul_comm (d x), ← mul_assoc, inv_mul_cancel₀ h2,
        one_mul]
    · intro y _ hyx
      have : y + x ≠ 0 := fun h => hyx (by
        have := congrArg (· + x) h
        simpa [add_assoc, F2.vec_add_self] using this)
      rw [ite_eq_right this, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ x) h
  ext t s
  simp only [Matrix.sum_apply, Matrix.smul_apply, CSSCode.toMatrix_ofZ_eq_diagonal,
    Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hts
  · subst hts
    exact (hval t).symm
  · simp

/-- **A diagonal operator acting only on `E` is a combination of `Z^f` supported in `E`**:
if `d` depends only on the coordinates in `E`, then `d̂(f) = 0` unless `f` vanishes off `E`. -/
theorem zCoeff_eq_zero {d : (ι → F2) → ℂ} {E : Finset ι}
    (hd : ∀ x x' : ι → F2, (∀ j ∈ E, x j = x' j) → d x = d x') {f : ι → F2} {j : ι}
    (hj : j ∉ E) (hf : f j ≠ 0) : zCoeff d f = 0 := by
  have hf1 : f ⬝ᵥ Pi.single j 1 = 1 := by
    rw [dotProduct_single, mul_one]
    exact F2.eq_one_of_ne_zero hf
  let g : (ι → F2) → ℂ := fun y => (-1 : ℂ) ^ (f ⬝ᵥ y).val * d y
  have hg : ∀ y, g (y + Pi.single j 1) = -g y := by
    intro y
    have hdy : d (y + Pi.single j 1) = d y := hd _ _ fun i hi => by
      rw [Pi.add_apply, Pi.single_eq_of_ne (fun h : i = j => hj (h ▸ hi)), add_zero]
    simp only [g]
    rw [dotProduct_add, CSSCode.neg_one_pow_val_add, hf1, hdy,
      show (1 : F2).val = 1 from rfl, pow_one]
    ring
  have hS : ∑ y, g y = -∑ y, g y := by
    calc ∑ y, g y = ∑ y, g (y + Pi.single j 1) :=
          (Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) (fun y => g (y + Pi.single j 1)) g
            (fun _ => rfl)).symm
      _ = -∑ y, g y := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun y _ => hg y
  have h0 : ∑ y, g y = 0 := by linear_combination hS / 2
  change ((2 : ℂ) ^ Fintype.card ι)⁻¹ * ∑ y, g y = 0
  rw [h0, mul_zero]

omit [DecidableEq ι] in
theorem hammingNorm_le_card {f : ι → F2} {E : Finset ι} (hf : ∀ j ∉ E, f j = 0) :
    hammingNorm f ≤ E.card := by
  rw [hammingNorm]
  refine Finset.card_le_card fun j hj => ?_
  by_contra h
  exact (Finset.mem_filter.1 hj).2 (hf j h)

end DistillationHilbert

/-! ### Part 6: Protocol 13.2 in Hilbert space -/

namespace DistillationHilbert

open MagicTwirl GateTeleportation

section Registers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The basis state of the two-block register with data `x` and ancilla `b`. -/
def blockJoin (x b : ι → F2) : Bool × ι → F2 := fun p => if p.1 then b p.2 else x p.2

/-- Place the data state `ψ` next to the ancilla register: `φ ↦ ψ ⊗ φ`. -/
def attachData (ψ : (ι → F2) → ℂ) : Matrix (Bool × ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s y => ψ (fun i => s (false, i)) * if (fun i => s (true, i)) = y then 1 else 0

theorem attachData_mulVec (ψ φ : (ι → F2) → ℂ) : attachData ψ *ᵥ φ = tensorBlock ψ φ := by
  funext s
  simp only [attachData, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, tensorBlock]

/-- The data register after the ancilla is found in `|b⟩` (the partial inner product with
`⟨b|` on the ancilla). -/
def extractData (b : ι → F2) : Matrix (ι → F2) (Bool × ι → F2) ℂ :=
  Matrix.of fun x s => if s = blockJoin x b then 1 else 0

theorem extractData_mulVec (b : ι → F2) (v : (Bool × ι → F2) → ℂ) :
    extractData b *ᵥ v = fun x => v (blockJoin x b) := by
  funext x
  simp only [extractData, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem extractData_tensorBlock (b : ι → F2) (χ : (ι → F2) → ℂ) :
    extractData b *ᵥ tensorBlock χ (Pi.single b 1) = χ := by
  rw [extractData_mulVec]
  funext x
  have h1 : (fun i => blockJoin x b (false, i)) = x := rfl
  have h2 : (fun i => blockJoin x b (true, i)) = b := rfl
  rw [tensorBlock, h1, h2, Pi.single_eq_same, mul_one]

theorem xzMat_zero_zero : xzMat 0 0 = 1 := by
  ext a c
  simp [xzMat_apply, Matrix.one_apply]

/-- A diagonal unitary has unimodular entries. -/
theorem exists_diagonal_transversalT (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∃ u : (ι → F2) → ℂ, Clifford.transversalT ι = Matrix.diagonal u ∧
      ∀ x, star (u x) * u x = 1 := by
  refine ⟨_, Clifford.transversalT_eq_diagonal, fun x => ?_⟩
  have hU := Clifford.transversalT_mem_unitaryGroup (ι := ι)
  rw [Clifford.transversalT_eq_diagonal] at hU
  have h1 := Unitary.star_mul_self_of_mem hU
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal] at h1
  simpa using congrFun (congrFun h1 x) x

end Registers

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

open QRM15

/-- **The circuit of Protocol 13.2** for the teleportation outcome `b` (Gottesman, Protocol 13.2,
steps 2–6), as a linear map from the register of the 15 magic states to the output qubit:

* step 2: the encoded `|+̄⟩ = E |+⟩` of the 15-qubit code (`attachData`);
* step 3: compressed gate teleportation of `R_{π/8}^{⊗ 15}`: transversal `CNOT` into the magic
  states, `Z` measurement of the magic states with outcome `b`, Clifford correction
  `T X^b T† X^b` (`blockCNOT`, `ancProj`, `onData (diagCorr _ b)`, `extractData`);
* step 4: transversal `R_{-π/4}` (`transversalSdg`);
* step 5: error detection, the projection onto the code space (post-selection on trivial
  syndrome; `QRM15.toStabCode.projector`);
* step 6: decoding (`QRM15.decoder`).

The output for the input `φ` is the unnormalized post-selected state; its squared norm is the
probability of the outcome `b` and acceptance. -/
noncomputable def protocol132Kraus (b : Q15 → F2) : Matrix F2 (Q15 → F2) ℂ :=
  decoder * QRM15.toStabCode.projector * transversalSdg Q15 * extractData b *
    onData (diagCorr (Clifford.transversalT Q15) b) * ancProj b * blockCNOT Q15 *
      attachData (encoder *ᵥ ketPlus)

theorem protocol132Kraus_mulVec (b : Q15 → F2) (φ : (Q15 → F2) → ℂ) :
    protocol132Kraus b *ᵥ φ =
      decoder *ᵥ (QRM15.toStabCode.projector *ᵥ (transversalSdg Q15 *ᵥ (extractData b *ᵥ
        (onData (diagCorr (Clifford.transversalT Q15) b) *ᵥ (ancProj b *ᵥ
          (blockCNOT Q15 *ᵥ tensorBlock (encoder *ᵥ ketPlus) φ)))))) := by
  simp only [protocol132Kraus, ← Matrix.mulVec_mulVec, attachData_mulVec]

/-- The data block after steps 2–4 when the magic states are `T^{⊗ 15} ξ`. -/
theorem protocol132_data (b : Q15 → F2) (ξ : (Q15 → F2) → ℂ) :
    extractData b *ᵥ (onData (diagCorr (Clifford.transversalT Q15) b) *ᵥ (ancProj b *ᵥ
        (blockCNOT Q15 *ᵥ tensorBlock (encoder *ᵥ ketPlus) (Clifford.transversalT Q15 *ᵥ ξ)))) =
      Clifford.transversalT Q15 *ᵥ fun x => ξ (x + b) * (encoder *ᵥ ketPlus) x := by
  obtain ⟨u, hTu, hu⟩ := exists_diagonal_transversalT Q15
  rw [hTu, teleport_diagonal_mulVec hu, extractData_tensorBlock]

/-- Steps 3–4 of Protocol 13.2 on `|+̄⟩` without errors give the encoded magic state. -/
theorem transversalSdg_mulVec_transversalT_mulVec_plusBar :
    transversalSdg Q15 *ᵥ (Clifford.transversalT Q15 *ᵥ (encoder *ᵥ ketPlus)) =
      encoder *ᵥ magicStateT := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transversalSdg_mul_transversalT_mul_encoder,
    ← Matrix.mulVec_mulVec, rot_mulVec_ketPlus]

open Classical in
/-- **Protocol 13.2 with phase errors on the magic states** (Gottesman, Protocol 13.2 and
eqs. (13.23)–(13.26)): if the 15 magic states are `Z^e |T⟩^{⊗ 15}`, then for every
teleportation outcome `b` the decoded accepted output is `0` (rejected) when `e` has a nontrivial
`X`-syndrome, and otherwise `(-1)^{e · b} 2^{-15/2} Z^{e · 1} |T⟩`: the perfect magic state when
`e ∈ C_Z` and the wrong one `Z|T⟩` when `e` is an undetected logical error. -/
theorem protocol132Kraus_mulVec_ofZ (b e : Q15 → F2) :
    protocol132Kraus b *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15)) =
      if e ∈ QRM15.C_X.dual then
        ((-1 : ℂ) ^ (e ⬝ᵥ b).val * telNorm Q15) • (xzMat 0 (e ⬝ᵥ 1) *ᵥ magicStateT)
      else 0 := by
  classical
  obtain ⟨u, hTu, hu⟩ := exists_diagonal_transversalT Q15
  obtain ⟨d, hSd⟩ := transversalSdg_eq_diagonal Q15
  have hmid : transversalSdg Q15 *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ
      (Clifford.transversalT Q15 *ᵥ (encoder *ᵥ ketPlus))) =
        Pauli.toMatrix (Pauli.ofZ e) *ᵥ (encoder *ᵥ magicStateT) := by
    rw [hSd, diagonal_mulVec_ofZ_comm, ← hSd, transversalSdg_mulVec_transversalT_mulVec_plusBar]
  rw [protocol132Kraus_mulVec, hTu, teleport_ofZ hu, ← hTu, Matrix.mulVec_smul,
    extractData_tensorBlock, Matrix.mulVec_smul, hmid, Matrix.mulVec_smul,
    projector_mulVec_ofZ_encoder]
  split_ifs
  · rw [Matrix.mulVec_smul, decoder_mulVec_encoder_mulVec]
  · rw [smul_zero, Matrix.mulVec_zero]

/-- **Protocol 13.2 tolerates any two bad magic states** (Gottesman, Protocol 13.2: "If
`r ≤ 2`, we end up with a perfect encoded magic state"). If the magic states are perfect off a
set `E` of at most two qubits and arbitrary (even entangled with each other) on `E`, that is,
the ancilla is `T^{⊗ 15} ξ` with `ξ` depending only on the coordinates in `E`, then for every
teleportation outcome the accepted decoded output is a multiple of the perfect magic state
`|T⟩`. The errors need not be Pauli: the teleported error acts on `E` only
(`teleport_error_local`), it expands in phase errors `Z^f` supported in `E`
(`zCoeff_eq_zero`), and those with no `X`-syndrome are stabilizers since the code has distance
`3`. -/
theorem protocol132Kraus_mulVec_of_local (b : Q15 → F2) {E : Finset Q15} (hE : E.card ≤ 2)
    {ξ : (Q15 → F2) → ℂ} (hξ : ∀ y y' : Q15 → F2, (∀ j ∈ E, y j = y' j) → ξ y = ξ y') :
    ∃ c : ℂ, protocol132Kraus b *ᵥ (Clifford.transversalT Q15 *ᵥ ξ) = c • magicStateT := by
  classical
  obtain ⟨u, hTu, hu⟩ := exists_diagonal_transversalT Q15
  obtain ⟨dS, hSd⟩ := transversalSdg_eq_diagonal Q15
  set d : (Q15 → F2) → ℂ := fun x => ξ (x + b)
  have hd : ∀ x x' : Q15 → F2, (∀ j ∈ E, x j = x' j) → d x = d x' := fun x x' h =>
    hξ _ _ fun j hj => by simp [h j hj]
  have hdata : extractData b *ᵥ (onData (diagCorr (Clifford.transversalT Q15) b) *ᵥ
      (ancProj b *ᵥ (blockCNOT Q15 *ᵥ tensorBlock (encoder *ᵥ ketPlus)
        (Clifford.transversalT Q15 *ᵥ ξ)))) =
      Clifford.transversalT Q15 *ᵥ (Matrix.diagonal d *ᵥ (encoder *ᵥ ketPlus)) := by
    rw [protocol132_data]
    refine congrArg _ ?_
    funext x
    rw [Matrix.mulVec_diagonal]
  have hmid : transversalSdg Q15 *ᵥ (Clifford.transversalT Q15 *ᵥ
      (Matrix.diagonal d *ᵥ (encoder *ᵥ ketPlus))) =
        Matrix.diagonal d *ᵥ (encoder *ᵥ magicStateT) := by
    rw [hTu, diagonal_mulVec_comm u d, hSd, diagonal_mulVec_comm dS d, ← hSd, ← hTu,
      transversalSdg_mulVec_transversalT_mulVec_plusBar]
  have hterm : ∀ f : Q15 → F2, QRM15.toStabCode.projector *ᵥ
      ((zCoeff d f • Pauli.toMatrix (Pauli.ofZ f)) *ᵥ (encoder *ᵥ magicStateT)) =
        (if (∀ j ∉ E, f j = 0) ∧ f ∈ QRM15.C_X.dual then zCoeff d f else 0) •
          (encoder *ᵥ magicStateT) := by
    intro f
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, projector_mulVec_ofZ_encoder]
    by_cases hsupp : ∀ j ∉ E, f j = 0
    · by_cases hf : f ∈ QRM15.C_X.dual
      · have hfZ : f ∈ QRM15.C_Z := by
          by_contra hfZ
          have h3 := three_le_hammingNorm_logicalZ hf hfZ
          have h2 := hammingNorm_le_card hsupp
          omega
        rw [ite_eq_left hf, ite_eq_left ⟨hsupp, hf⟩, (mem_C_Z_iff.1 hfZ).2, xzMat_zero_zero,
          Matrix.one_mulVec]
      · rw [ite_eq_right hf, ite_eq_right fun h => hf h.2, smul_zero, zero_smul]
    · push Not at hsupp
      obtain ⟨j, hj, hfj⟩ := hsupp
      rw [zCoeff_eq_zero hd hj hfj, zero_smul, ite_eq_right fun h => hfj (h.1 j hj), zero_smul]
  refine ⟨∑ f : Q15 → F2,
    if (∀ j ∉ E, f j = 0) ∧ f ∈ QRM15.C_X.dual then zCoeff d f else 0, ?_⟩
  rw [protocol132Kraus_mulVec, hdata, hmid, diagonal_eq_sum_zCoeff d, Matrix.sum_mulVec,
    Matrix.mulVec_sum, Finset.sum_congr rfl fun f _ => hterm f, ← Finset.sum_smul,
    Matrix.mulVec_smul, decoder_mulVec_encoder_mulVec]

end DistillationHilbert

/-! ### Part 7: The output state for twirled noisy inputs (Section 13.5.2) -/

namespace DistillationHilbert

open MagicTwirl GateTeleportation

theorem mul_ketBra_mul_conjTranspose {m n : Type} [Fintype n] (M : Matrix m n ℂ)
    (v : n → ℂ) : M * ketBra v * Mᴴ = ketBra (M *ᵥ v) := by
  rw [ketBra, ketBra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem ketBra_smul {n : Type} (c : ℂ) (v : n → ℂ) :
    ketBra (c • v) = (c * star c) • ketBra v := by
  ext i j
  simp only [ketBra, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    star_mul', Matrix.smul_apply]
  ring

theorem ketBra_mulVec {n : Type} [Fintype n] (v w : n → ℂ) :
    ketBra v *ᵥ w = (star v ⬝ᵥ w) • v := by
  funext i
  simp only [ketBra, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem ketBra_zero {n : Type} : ketBra (0 : n → ℂ) = 0 := by
  ext i j
  simp [ketBra, Matrix.vecMulVec_apply]

section Product

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `|v⟩⟨v|^{⊗ n} = |v^{⊗ n}⟩⟨v^{⊗ n}|`. -/
theorem piKron_ketBra (v : F2 → ℂ) :
    Matrix.piKron (fun _ : ι => ketBra v) = ketBra (fun y => ∏ j, v (y j)) := by
  ext x y
  rw [Matrix.piKron_apply]
  simp only [ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Finset.prod_mul_distrib, star_prod]

private theorem sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = Real.sqrt 2 ^ k := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg 2) k), ← pow_mul, mul_comm, pow_mul,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- The magic state of transversal `T` is the product `|T⟩^{⊗ n}` of single-qubit magic
states. -/
theorem magicState_transversalT :
    magicState (Clifford.transversalT ι) = fun y => ∏ j, magicStateT (y j) := by
  funext y
  rw [magicState, Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · rw [Clifford.transversalT, Matrix.piKron_apply, plusState]
    simp only [magicStateT_apply, Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [Qubit.rot]
    · rw [Finset.prod_const, Finset.card_univ, sqrt_two_pow]
      push_cast
      rw [inv_pow]
  · intro s _ hsy
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ s j := by
      by_contra h
      push Not at h
      exact hsy (funext h).symm
    rw [Clifford.transversalT, Matrix.piKron_apply,
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Qubit.rot, hj]), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ y) h

theorem sum_telNorm_mul_star : ∑ _b : ι → F2, telNorm ι * star (telNorm ι) = 1 := by
  rw [telNorm_mul_star, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

theorem conjTranspose_toMatrix_ofZ (e : ι → F2) :
    (Pauli.toMatrix (Pauli.ofZ e))ᴴ = Pauli.toMatrix (Pauli.ofZ e) := by
  rw [CSSCode.toMatrix_ofZ_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1
  funext v
  simp

end Product

theorem neg_one_pow_mul_star (k : ℕ) (c : ℂ) :
    ((-1 : ℂ) ^ k * c) * star ((-1 : ℂ) ^ k * c) = c * star c := by
  rw [star_mul', star_pow, star_neg, star_one, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

theorem ketBra_xzMat_magicStateT (β : F2) :
    ketBra (xzMat 0 β *ᵥ magicStateT) =
      if β = 0 then ketBra magicStateT else ketBra magicStateTPerp := by
  rcases F2.eq_zero_or_eq_one β with rfl | rfl
  · rw [xzMat_zero_zero, Matrix.one_mulVec, ite_eq_left rfl]
  · rw [ite_eq_right (by decide), magicStateTPerp, sigmaZ]

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

open QRM15

open Classical in
/-- The output of Protocol 13.2 for the noisy magic states `Z^e |T⟩^{⊗ 15}`, summed over the
teleportation outcomes. -/
theorem sum_protocol132Kraus_ketBra (e : Q15 → F2) :
    ∑ b, ketBra (protocol132Kraus b *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) =
      if e ∈ QRM15.C_X.dual then
        (if e ∈ QRM15.C_Z then ketBra magicStateT else ketBra magicStateTPerp) else 0 := by
  simp_rw [protocol132Kraus_mulVec_ofZ]
  by_cases h1 : e ∈ QRM15.C_X.dual
  · simp only [h1, ↓reduceIte, ketBra_smul, neg_one_pow_mul_star]
    rw [← Finset.sum_smul, sum_telNorm_mul_star, one_smul, ketBra_xzMat_magicStateT]
    by_cases h2 : e ∈ QRM15.C_Z
    · rw [ite_eq_left (mem_C_Z_iff.1 h2).2, ite_eq_left h2]
    · have hβ : e ⬝ᵥ 1 ≠ 0 := fun h => h2 (mem_C_Z_iff.2 ⟨h1, h⟩)
      rw [ite_eq_right hβ, ite_eq_right h2]
  · simp only [h1, ↓reduceIte, ketBra_zero, Finset.sum_const_zero]

open Classical in
/-- Summing the outcome of each phase-error pattern with its weight: accepted patterns in `C_Z`
give `|T⟩`, accepted patterns outside `C_Z` give `Z|T⟩`. -/
theorem sum_faultWeight_smul_outcome (ε : ℝ) :
    ∑ Φ : Finset Q15, (faultWeight (fun _ => ε) Φ : ℂ) •
        (if faultVec Φ ∈ QRM15.C_X.dual then
          (if faultVec Φ ∈ QRM15.C_Z then ketBra magicStateT else ketBra magicStateTPerp)
        else 0) =
      ((QRM15.acceptProb ε - QRM15.logicalZErrProb ε : ℝ) : ℂ) • ketBra magicStateT +
        (QRM15.logicalZErrProb ε : ℂ) • ketBra magicStateTPerp := by
  rw [QRM15.acceptProb, QRM15.logicalZErrProb, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun Φ => faultVec Φ ∈ QRM15.C_X.dual) (fun Φ => faultVec Φ ∈ QRM15.C_Z),
    Finset.filter_filter, Finset.filter_filter, add_sub_assoc]
  have hsame : (Finset.univ.filter fun Φ : Finset Q15 =>
      faultVec Φ ∈ QRM15.C_X.dual ∧ ¬ faultVec Φ ∈ QRM15.C_Z) =
      Finset.univ.filter fun Φ => faultVec Φ ∈ QRM15.C_X.dual ∧ faultVec Φ ∉ QRM15.C_Z := rfl
  rw [hsame, sub_self, add_zero]
  push_cast
  rw [Finset.sum_smul, Finset.sum_smul, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  split_ifs <;> simp_all

/-- The twirled noisy input as a mixture of phase errors on `|T⟩^{⊗ 15}`. -/
theorem piKron_twirlT_eq_sum_ketBra {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    Matrix.piKron (fun _ : Q15 => twirlT ρ) =
      ∑ Φ : Finset Q15, (faultWeight (fun _ => ε) Φ : ℂ) •
        ketBra (Pauli.toMatrix (Pauli.ofZ (faultVec Φ)) *ᵥ
          magicState (Clifford.transversalT Q15)) := by
  rw [Distillation.piKron_twirlT_eq_sum hρ hε]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  rw [← Distillation.toMatrix_ofZ_faultVec, piKron_ketBra, ← magicState_transversalT,
    ← mul_ketBra_mul_conjTranspose, conjTranspose_toMatrix_ofZ]

theorem mul_sum_ketBra_mul {m n κ : Type} [Fintype n] (K : Matrix m n ℂ) (s : Finset κ)
    (c : κ → ℂ) (v : κ → n → ℂ) :
    K * (∑ k ∈ s, c k • ketBra (v k)) * Kᴴ = ∑ k ∈ s, c k • ketBra (K *ᵥ v k) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_ketBra_mul_conjTranspose]

open Classical in
/-- **Protocol 13.2 on twirled noisy magic states reproduces the 15-to-1 error model**
(Gottesman, Protocol 13.2 and Section 13.5.2). If each of the 15 input magic states is a copy of
a state `ρ` (trace `1`) of fidelity `⟨T|ρ|T⟩ = 1 - ε`, twirled by `{1, X R_{π/4}†}`, then the
unnormalized accepted output of the circuit of Protocol 13.2, summed over the teleportation
outcomes, is
`(acceptProb ε - logicalZErrProb ε) |T⟩⟨T| + logicalZErrProb ε · Z|T⟩⟨T|Z`,
where `QRM15.acceptProb` and `QRM15.logicalZErrProb` are the combinatorial acceptance and
logical-error weights of `FTQCLean.Codes.Quantum.Distillation`
(`(1 + 15 (1 - 2ε)^8)/16` and `(1 + 15 λ⁸ - 15 λ⁷ - λ¹⁵)/32` with `λ = 1 - 2ε`). -/
theorem protocol132_output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    ∑ b, protocol132Kraus b * Matrix.piKron (fun _ : Q15 => twirlT ρ) *
        (protocol132Kraus b)ᴴ =
      ((QRM15.acceptProb ε - QRM15.logicalZErrProb ε : ℝ) : ℂ) • ketBra magicStateT +
        (QRM15.logicalZErrProb ε : ℂ) • ketBra magicStateTPerp := by
  have hK : ∀ b, protocol132Kraus b * Matrix.piKron (fun _ : Q15 => twirlT ρ) *
      (protocol132Kraus b)ᴴ = ∑ Φ : Finset Q15, (faultWeight (fun _ => ε) Φ : ℂ) •
        ketBra (protocol132Kraus b *ᵥ (Pauli.toMatrix (Pauli.ofZ (faultVec Φ)) *ᵥ
          magicState (Clifford.transversalT Q15))) := fun b => by
    rw [piKron_twirlT_eq_sum_ketBra hρ hε, mul_sum_ketBra_mul]
  simp_rw [hK]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, sum_protocol132Kraus_ketBra]
  exact sum_faultWeight_smul_outcome ε

end DistillationHilbert

namespace DistillationHilbert

open MagicTwirl GateTeleportation

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

open QRM15

theorem trace_ketBra_magicStateT : (ketBra magicStateT).trace = 1 := by
  rw [ketBra, Matrix.trace_vecMulVec, dotProduct_comm, star_magicStateT_dotProduct]

theorem trace_ketBra_magicStateTPerp : (ketBra magicStateTPerp).trace = 1 := by
  rw [ketBra, Matrix.trace_vecMulVec, dotProduct_comm]
  exact tBasis_orthonormal true true

/-- The acceptance probability of Protocol 13.2: the trace of the accepted output is
`QRM15.acceptProb ε`. -/
theorem trace_protocol132_output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    (∑ b, protocol132Kraus b * Matrix.piKron (fun _ : Q15 => twirlT ρ) *
        (protocol132Kraus b)ᴴ).trace = QRM15.acceptProb ε := by
  rw [protocol132_output hρ hε, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_ketBra_magicStateT, trace_ketBra_magicStateTPerp]
  push_cast
  simp

/-- The weight of the wrong magic state `Z|T⟩` in the accepted output of Protocol 13.2 is
`QRM15.logicalZErrProb ε`; normalized by the acceptance probability it is the 15-to-1 output
error `Distillation.distill15Step ε` (`≈ 35 ε³`). -/
theorem protocol132_output_error {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    star magicStateTPerp ⬝ᵥ ((∑ b, protocol132Kraus b *
        Matrix.piKron (fun _ : Q15 => twirlT ρ) * (protocol132Kraus b)ᴴ) *ᵥ magicStateTPerp) =
      QRM15.logicalZErrProb ε := by
  have h01 : star magicStateTPerp ⬝ᵥ magicStateT = 0 := tBasis_orthonormal true false
  have h11 : star magicStateTPerp ⬝ᵥ magicStateTPerp = 1 := tBasis_orthonormal true true
  have h10 : star magicStateT ⬝ᵥ magicStateTPerp = 0 := tBasis_orthonormal false true
  rw [protocol132_output hρ hε, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    ketBra_mulVec, ketBra_mulVec, h10, h11, smul_smul, smul_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, h01, h11]
  simp

/-! ### Part 8: Protocol 13.3 and eqs. (13.20)–(13.26) -/

/-- A unitary-like matrix `W` mapping a subspace `Q` into itself, together with `W†`, commutes
with the orthogonal projector onto `Q`. -/
theorem mul_projMatrix_comm {n : Type*} [Fintype n] [DecidableEq n] (Q : Submodule ℂ (n → ℂ))
    {W : Matrix n n ℂ} (h1 : ∀ v ∈ Q, W *ᵥ v ∈ Q) (h2 : ∀ v ∈ Q, Wᴴ *ᵥ v ∈ Q) :
    W * Q.projMatrix = Q.projMatrix * W := by
  have key : ∀ M : Matrix n n ℂ, (∀ v ∈ Q, M *ᵥ v ∈ Q) →
      Q.projMatrix * M * Q.projMatrix = M * Q.projMatrix := by
    intro M hM
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun x => ?_
    simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    exact Q.projMatrix_mulVec_of_mem (hM _ (Q.projMatrix_mulVec_mem x))
  have hW := key W h1
  have hWH := congrArg Matrix.conjTranspose (key Wᴴ h2)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Submodule.conjTranspose_projMatrix, ← Matrix.mul_assoc] at hWH
  rw [← hW, hWH]

/-- The code space of the 15-qubit code is the range of the encoder. -/
theorem mem_codeSpace_iff {w : (Q15 → F2) → ℂ} :
    w ∈ QRM15.toStabCode.codeSpace ↔ ∃ v, encoder *ᵥ v = w := by
  refine ⟨fun hw => ?_, fun ⟨v, hv⟩ => hv ▸ encoder_mulVec_mem_codeSpace v⟩
  rw [← span_cosetState_zero_one_eq_codeSpace, Submodule.mem_span_pair] at hw
  obtain ⟨a, c, rfl⟩ := hw
  refine ⟨fun i => if i = 0 then 4 * a else 4 * c, ?_⟩
  rw [encoder_mulVec, logicalKet_zero, logicalKet_one]
  simp only [ite_eq_right (by decide : (1 : F2) ≠ 0), ↓reduceIte, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- **Eq. (13.20)**: transversal `R_{π/8}` commutes with the projector onto the code space of
the 15-qubit code, since it is a gadget for the code. -/
theorem transversalT_mul_projector :
    Clifford.transversalT Q15 * QRM15.toStabCode.projector =
      QRM15.toStabCode.projector * Clifford.transversalT Q15 := by
  rw [StabCode.projector_eq_projMatrix]
  refine mul_projMatrix_comm _ (fun w hw => ?_) (fun w hw => ?_)
  · obtain ⟨v, rfl⟩ := mem_codeSpace_iff.1 hw
    rw [Matrix.mulVec_mulVec, transversalT_mul_encoder, ← Matrix.mulVec_mulVec]
    exact encoder_mulVec_mem_codeSpace _
  · obtain ⟨v, rfl⟩ := mem_codeSpace_iff.1 hw
    rw [Matrix.mulVec_mulVec, conjTranspose_transversalT_mul_encoder, ← Matrix.mulVec_mulVec]
    exact encoder_mulVec_mem_codeSpace _

/-- `Π_X |+⟩^{⊗ n} = |+⟩^{⊗ n}`: `|+⟩^{⊗ n}` is fixed by every `X`-type stabilizer. -/
theorem projX_mulVec_plusState {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) :
    C.projX *ᵥ plusState ι = plusState ι := by
  classical
  funext y
  rw [C.projX_mulVec_apply]
  simp only [plusState_apply, Finset.sum_const, CSSCode.card_filter_mem, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_mul]

/-- `Π_Z` commutes with phase errors. -/
theorem projZ_mulVec_ofZ {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι) (e : ι → F2)
    (v : (ι → F2) → ℂ) :
    C.projZ *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ v) =
      Pauli.toMatrix (Pauli.ofZ e) *ᵥ (C.projZ *ᵥ v) := by
  classical
  funext y
  rw [C.projZ_mulVec_apply, CSSCode.toMatrix_ofZ_mulVec_apply, CSSCode.toMatrix_ofZ_mulVec_apply,
    C.projZ_mulVec_apply]
  split_ifs <;> simp

open Classical in
/-- The indicator of `C_Z⊥` is `|0̄⟩ + |1̄⟩` (unnormalized coset states). -/
theorem indicator_dual_C_Z :
    (fun y : Q15 → F2 => if y ∈ QRM15.C_Z.dual then (1 : ℂ) else 0) =
      QRM15.cosetState 0 + QRM15.cosetState 1 := by
  funext y
  simp only [Pi.add_apply, CSSCode.cosetState, sub_zero]
  have h1 : ∀ x : Q15 → F2, x ∈ QRM15.C_X → x - 1 ∈ QRM15.C_X → False := fun x hx hx1 =>
    one_notMem_C_X (by simpa using QRM15.C_X.sub_mem hx hx1)
  by_cases hy : y ∈ QRM15.C_Z.dual
  · rw [ite_eq_left hy]
    rw [dual_C_Z_eq_puncturedReedMuller_one, mem_puncturedReedMuller_iff_mem_even_or_one_add] at hy
    rcases hy with hy | ⟨x, hx, rfl⟩
    · have hy' : y ∈ QRM15.C_X := hy
      rw [ite_eq_left hy', ite_eq_right fun h => h1 y hy' h]
      ring
    · have hx' : x ∈ QRM15.C_X := hx
      have hnot : (1 + x : Q15 → F2) ∉ QRM15.C_X := fun h => h1 _ h (by simpa using hx')
      rw [ite_eq_right hnot, ite_eq_left (by simpa using hx')]
      ring
  · rw [ite_eq_right hy]
    have hC := QRM15.orth
    rw [ite_eq_right fun h => hy (hC h), ite_eq_right fun h => hy (by
      simpa using QRM15.C_Z.dual.add_mem (hC h) one_mem_dual_C_Z)]
    ring

/-- `2^{-15/2} · 4 √2 = 1/32`. -/
theorem telNorm_mul : telNorm Q15 * (4 * ((Real.sqrt 2 : ℝ) : ℂ)) = 32⁻¹ := by
  have hs : Real.sqrt ((2 : ℝ) ^ Fintype.card Q15) = 2 ^ 7 * Real.sqrt 2 := by
    rw [QRM15.card]
    rw [show (2 : ℝ) ^ 15 = (2 ^ 7) ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [telNorm, hs]
  push_cast
  field_simp
  norm_num

/-- **Eq. (13.25)**: `Π_Z |+⟩^{⊗ 15} = 2^{-5} |+̄⟩`, the logical `|+⟩` of the 15-qubit code up to
the normalization `1/32` (the probability `2^{-10}` of passing the `Z` checks). -/
theorem projZ_mulVec_plusState :
    QRM15.projZ *ᵥ plusState Q15 = (32 : ℂ)⁻¹ • (encoder *ᵥ ketPlus) := by
  classical
  have hE : encoder *ᵥ ketPlus = (4 * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ •
      (QRM15.cosetState 0 + QRM15.cosetState 1) := by
    rw [encoder_mulVec, logicalKet_zero, logicalKet_one]
    simp only [ketPlus, smul_smul]
    rw [smul_add]
    congr 1 <;> congr 1 <;> rw [mul_inv] <;> ring
  have hZ : QRM15.projZ *ᵥ plusState Q15 =
      telNorm Q15 • (QRM15.cosetState 0 + QRM15.cosetState 1) := by
    rw [← indicator_dual_C_Z]
    funext y
    rw [QRM15.projZ_mulVec_apply, plusState_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  have h4 : (4 * ((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num)))
  rw [hZ, hE, smul_smul, ← telNorm_mul, mul_assoc, mul_inv_cancel₀ h4, mul_one]

/-- `Π_Z` fixes the vectors of the code space. -/
theorem projZ_mulVec_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CSSCode ι)
    {w : (ι → F2) → ℂ} (hw : w ∈ C.toStabCode.codeSpace) : C.projZ *ᵥ w = w := by
  classical
  funext y
  rw [C.projZ_mulVec_apply]
  split_ifs with hy
  · rfl
  · exact (C.apply_eq_zero_of_mem_codeSpace hw hy).symm

open Classical in
/-- **Eqs. (13.24)–(13.26)**: `Π Z^e |+⟩^{⊗ 15} = Π_X Z^e Π_Z |+⟩^{⊗ 15} = 2^{-5} Π_X Z^e |+̄⟩`,
which is `2^{-5} Z^e |+̄⟩` when `e ∈ C_X⊥` and `0` otherwise. -/
theorem projector_mulVec_ofZ_plusState (e : Q15 → F2) :
    QRM15.toStabCode.projector *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ plusState Q15) =
      if e ∈ QRM15.C_X.dual then
        (32 : ℂ)⁻¹ • (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (encoder *ᵥ ketPlus)) else 0 := by
  have hw := encoder_mulVec_mem_codeSpace ketPlus
  have hP := CSSCode.projector_mulVec_ofZ_mulVec QRM15 hw e
  rw [CSSCode.projector_eq_projX_mul_projZ, ← Matrix.mulVec_mulVec] at hP ⊢
  rw [projZ_mulVec_ofZ, projZ_mulVec_plusState, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [projZ_mulVec_ofZ, projZ_mulVec_of_mem QRM15 hw] at hP
  rw [hP]
  split_ifs <;> simp

open Classical in
/-- **Eqs. (13.21)–(13.23)**: `Π R_{π/8}^{⊗ 15} Z^e |+⟩^{⊗ 15} = R_{π/8}^{⊗ 15} Π Z^e |+⟩^{⊗ 15}`
is `2^{-5} R_{π/8}^{⊗ 15} Z^e |+̄⟩` (accepted) or `0` (rejected). -/
theorem projector_mulVec_ofZ_magicState (e : Q15 → F2) :
    QRM15.toStabCode.projector *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15)) =
      if e ∈ QRM15.C_X.dual then (32 : ℂ)⁻¹ •
        (Clifford.transversalT Q15 *ᵥ (Pauli.toMatrix (Pauli.ofZ e) *ᵥ (encoder *ᵥ ketPlus)))
      else 0 := by
  obtain ⟨u, hTu, -⟩ := exists_diagonal_transversalT Q15
  rw [magicState, hTu, ← diagonal_mulVec_ofZ_comm, ← hTu, Matrix.mulVec_mulVec,
    ← transversalT_mul_projector, ← Matrix.mulVec_mulVec, projector_mulVec_ofZ_plusState]
  split_ifs
  · rw [Matrix.mulVec_smul]
  · rw [Matrix.mulVec_zero]

/-- The diagonal single-qubit matrices `R_θ` and `Z^β` commute. -/
theorem rot_mulVec_xzMat (θ : ℝ) (β : F2) (v : F2 → ℂ) :
    Qubit.rot θ *ᵥ (xzMat 0 β *ᵥ v) = xzMat 0 β *ᵥ (Qubit.rot θ *ᵥ v) := by
  funext a
  simp only [Qubit.rot, Matrix.mulVec, dotProduct, sum_F2, xzMat_apply, add_zero]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simp
  · simp only [Matrix.diagonal_apply, ↓reduceIte]
    simp
    ring

theorem transversalT_mulVec_encoder_mulVec (v : F2 → ℂ) :
    Clifford.transversalT Q15 *ᵥ (encoder *ᵥ v) =
      encoder *ᵥ (Qubit.rot (-(Real.pi / 8)) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, transversalT_mul_encoder, ← Matrix.mulVec_mulVec]

/-- **Protocol 13.3** (Gottesman, p. 238): measure the syndrome of the 15-qubit code on the 15
magic states and keep the trivial-syndrome branch (`Π`), decode, and apply `R_{π/4}`. -/
noncomputable def protocol133Kraus : Matrix F2 (Q15 → F2) ℂ :=
  Qubit.rot (Real.pi / 4) * decoder * QRM15.toStabCode.projector

open Classical in
/-- **Protocol 13.3 with phase errors on the magic states** (eqs. (13.21)–(13.26)): the output
for `Z^e |T⟩^{⊗ 15}` is `2^{-5} Z^{e · 1} |T⟩` when `e ∈ C_X⊥` and `0` otherwise. -/
theorem protocol133Kraus_mulVec_ofZ (e : Q15 → F2) :
    protocol133Kraus *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15)) =
      if e ∈ QRM15.C_X.dual then (32 : ℂ)⁻¹ • (xzMat 0 (e ⬝ᵥ 1) *ᵥ magicStateT) else 0 := by
  rw [protocol133Kraus, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    projector_mulVec_ofZ_magicState]
  split_ifs with he
  · rw [toMatrix_ofZ_mulVec_encoder_mulVec he, transversalT_mulVec_encoder_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_smul, decoder_mulVec_encoder_mulVec, Matrix.mulVec_mulVec,
      rot_mul_rot, show Real.pi / 4 + -(Real.pi / 8) = Real.pi / 8 by ring, rot_mulVec_xzMat,
      rot_mulVec_ketPlus]
  · rw [Matrix.mulVec_zero, Matrix.mulVec_zero]

open Classical in
/-- **Protocol 13.3 on twirled noisy magic states.** With the same inputs as
`protocol132_output`, the accepted output of Protocol 13.3 is `2^{-10}` times the output of
Protocol 13.2: `2^{-10} ((acceptProb ε - logicalZErrProb ε) |T⟩⟨T| + logicalZErrProb ε
Z|T⟩⟨T|Z)`. The output error after normalization is the same, but even perfect magic states pass
the `Z` checks only with probability `2^{-10}` (the book's remark after eq. (13.26)). -/
theorem protocol133_output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    protocol133Kraus * Matrix.piKron (fun _ : Q15 => twirlT ρ) * protocol133Krausᴴ =
      (1024 : ℂ)⁻¹ • (((QRM15.acceptProb ε - QRM15.logicalZErrProb ε : ℝ) : ℂ) •
        ketBra magicStateT + (QRM15.logicalZErrProb ε : ℂ) • ketBra magicStateTPerp) := by
  rw [piKron_twirlT_eq_sum_ketBra hρ hε, mul_sum_ketBra_mul, ← sum_faultWeight_smul_outcome,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun Φ _ => ?_
  rw [protocol133Kraus_mulVec_ofZ, smul_comm]
  congr 1
  split_ifs with h1 h2
  · rw [ketBra_smul, ketBra_xzMat_magicStateT, ite_eq_left (mem_C_Z_iff.1 h2).2]
    norm_num
  · rw [ketBra_smul, ketBra_xzMat_magicStateT,
      ite_eq_right fun h => h2 (mem_C_Z_iff.2 ⟨h1, h⟩)]
    norm_num
  · rw [ketBra_zero, smul_zero]

end DistillationHilbert
