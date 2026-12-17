/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversalOps

/-!
# The logical action of the universal surface-code operations

The ideal operations of the universal surface-code operations of
`FTQCLean.FT.SurfaceUniversalOps` (smooth and rough merges, the Hadamard gadget `U`, and the
readout with delivery) are computed on the encoded basis of `surfaceCode m` patches, and
composed into the magic-state gadgets of §17.3.4.

## Main results

* `SurfaceUniversal.sum_sgn_code`: the character sum `∑_{y ∈ C} (-1)^{v·y} = |C| [v ∈ C^⊥]`.
* `SurfaceUniversal.ket_apply_smul`, `coset_ind_add`, `two_pow_card_eq`: the encoded basis
  states at the representatives `b X̄`; `C_Z^⊥ = C_X ⊔ (X̄ + C_X)`; `2^n = 2 |C_Z|²`.
* **`SurfaceUniversal.hadT_ket`**: the Hadamard gadget maps `|ā⟩` to `|+̄_a⟩` exactly.
* **`SurfaceUniversal.apply_smul_eq_inner`**: on a code state `χ`, `χ(a X̄) = ⟨ā|χ⟩ / √|C_X|`:
  the readout ideal `|φ⟩⟨a X̄|` is the logical `Z̄` measurement with outcome `a` followed by the
  preparation of `φ`.
* `SurfaceUniversal.teleOp`, `teleOp_phase`: the gadget operator `R_a U_L Π_b` (smooth merge
  of a magic patch with the data patch, Hadamard and readout of the magic patch) teleports the
  phase `θ` of `|θ̄⟩` into the data patch.
* **`teleOp_S`**: with `|Ȳ⟩` it applies `Z̄^{a + b} S̄` (only a Pauli correction).
  **`teleOp_T`**, **`teleOp_T_corrected`**: with `|T̄⟩` it applies `Z̄^a T̄` if `b = 0`; if
  `b = 1` the conditional `S` gadget run next leaves `Z̄^{a + a' + b'} T̄`.
* **`roughIdeal_eq_xx`**: the ideal operation of the rough merge is the `X̄ X̄` parity projector
  on the code space of the two patches.

With the logical `CNOT` of `LatticeSurgery.surfaceCode_latticeSurgeryCNOT`, built from
`Z̄ Z̄`, `X̄ X̄` and single-patch `Z̄` measurements (all ideals of register operations,
on code states) and `Universality.cliffordT_dense_specialUnitaryGroup`, the ideals of the
operations of `universal_surgery_threshold` generate a universal gate set up to Pauli frames.

## Scope

Two-patch statements: the composition of the three-patch `CNOT` on a register, and the
compilation of an arbitrary Clifford+T circuit into one register program, are not formalized.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Hadamard and Lattice Surgery", "Magic State Injection", Protocol 17.7).
-/

open Finset Matrix

namespace SurfaceUniversal

open LatticeSurgery SurfaceDual

/-! ### Character sums over a binary code -/

section Fourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Classical in
/-- **Character sum over a binary linear code**: `∑_{y ∈ C} (-1)^{v · y}` is `|C|` on `C^⊥` and
`0` elsewhere. -/
theorem sum_sgn_code (C : LinearCode F2 ι) (v : ι → F2) :
    ∑ y, (if y ∈ C then CodeDeformation.sgn (v ⬝ᵥ y) else 0) =
      if v ∈ C.dual then (Fintype.card C : ℂ) else 0 := by
  classical
  split_ifs with hv
  · have h : ∀ y, (if y ∈ C then CodeDeformation.sgn (v ⬝ᵥ y) else 0) =
        if y ∈ C then (1 : ℂ) else 0 := by
      intro y
      split_ifs with hy
      · rw [dotProduct_comm, LinearCode.mem_dual.1 hv y hy, CodeDeformation.sgn_zero]
      · rfl
    rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_boole]
    simp [Fintype.card_subtype]
  · rw [LinearCode.mem_dual] at hv
    push Not at hv
    obtain ⟨c, hc, hcv⟩ := hv
    have hvc : v ⬝ᵥ c = 1 := by
      rw [dotProduct_comm]
      exact F2.eq_one_of_ne_zero hcv
    set F : (ι → F2) → ℂ := fun y => if y ∈ C then CodeDeformation.sgn (v ⬝ᵥ y) else 0 with hF
    have hshift : ∀ y, F (y + c) = -F y := by
      intro y
      simp only [hF, C.add_mem_iff_left hc, dotProduct_add, CodeDeformation.sgn_add, hvc,
        CodeDeformation.sgn_one, mul_neg_one]
      split_ifs <;> simp
    have hsum : ∑ y, F y = ∑ y, F (y + c) :=
      (Fintype.sum_equiv (Equiv.addRight c) (fun y => F (y + c)) F (fun _ => rfl)).symm
    simp only [hshift, Finset.sum_neg_distrib] at hsum
    exact CharZero.neg_eq_self_iff.1 hsum.symm

end Fourier

/-! ### Encoded basis states of a surface-code patch -/

section Kets

variable {m : ℕ}

/-- The normalization `√|C_X|` of the encoded basis states of `surfaceCode m`. -/
noncomputable abbrev nX (m : ℕ) : ℂ := ((Real.sqrt (Nat.card (surfaceCode m).C_X) : ℝ) : ℂ)

theorem nX_ne_zero (m : ℕ) : nX m ≠ 0 := by
  have hpos : 0 < Nat.card (surfaceCode m).C_X :=
    Nat.card_pos_iff.2 ⟨⟨0, (surfaceCode m).C_X.zero_mem⟩, inferInstance⟩
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast hpos))

/-- The two choices of `Z̄` give the same encoded basis states. -/
theorem ket_left (a : F2) : (surfaceLogicalBlockLeft m).ket a = (surfaceLogicalBlock m).ket a :=
  rfl

theorem ket_eq_coset (a : F2) :
    (surfaceLogicalBlock m).ket a = (nX m)⁻¹ • (surfaceCode m).cosetState (a • surfaceXLog m) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [zero_smul]
    rfl
  · rw [one_smul, surfaceLogicalBlock, LogicalBlock.ofCSS_ket_one]

theorem surfaceXLog_not_mem (m : ℕ) : surfaceXLog m ∉ (surfaceCode m).C_X := by
  intro h
  have := LinearCode.mem_dual.1 (surfaceZLogRight_mem_dual_C_X m) _ h
  rw [surfaceXLog_dotProduct_surfaceZLogRight] at this
  exact one_ne_zero this

/-- **The encoded basis states at the representatives `b X̄`.** -/
theorem ket_apply_smul (a b : F2) :
    (surfaceLogicalBlock m).ket a (b • surfaceXLog m) = if a = b then (nX m)⁻¹ else 0 := by
  rw [ket_eq_coset, Pi.smul_apply, CSSCode.cosetState, ← sub_smul, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · simp [surfaceXLog_not_mem]
  · simp [surfaceXLog_not_mem]
  · simp

theorem ketX_apply_smul (c a : F2) :
    (surfaceLogicalBlock m).ketX c (a • surfaceXLog m) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (nX m)⁻¹ * (-1 : ℂ) ^ (c * a).val := by
  simp only [LogicalBlock.ketX, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply_smul]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl]

open scoped Classical in
/-- **Indicator of `C_Z^⊥`**: a word of `C_Z^⊥` lies in exactly one of `C_X`, `X̄ + C_X`. -/
theorem coset_ind_add (v : SurfaceQubit m → F2) :
    (if v ∈ (surfaceCode m).C_X then (1 : ℂ) else 0) +
        (if v - surfaceXLog m ∈ (surfaceCode m).C_X then 1 else 0) =
      if v ∈ (surfaceCode m).C_Z.dual then 1 else 0 := by
  have hx := surfaceXLog_not_mem m
  have hsub : ∀ u : SurfaceQubit m → F2, u - surfaceXLog m = u + surfaceXLog m := fun u => by
    funext q
    simp only [Pi.sub_apply, Pi.add_apply]
    generalize u q = x
    generalize surfaceXLog m q = y
    revert x y
    decide
  rw [hsub]
  by_cases hv : v ∈ (surfaceCode m).C_Z.dual
  · simp only [hv, ↓reduceIte]
    have key := mem_C_X_of_numLogical_one (surfaceCode m) (numLogical_surfaceCode m)
      (surfaceXLog_mem_dual_C_Z m) (surfaceZLogRight_mem_dual_C_X m)
      (surfaceXLog_dotProduct_surfaceZLogRight m)
      (x := v + (v ⬝ᵥ surfaceZLogRight m) • surfaceXLog m)
      (add_mem hv (Submodule.smul_mem _ _ (surfaceXLog_mem_dual_C_Z m))) (by
        rw [add_dotProduct, smul_dotProduct, surfaceXLog_dotProduct_surfaceZLogRight,
          smul_eq_mul, mul_one]
        exact CharTwo.add_self_eq_zero _)
    rcases F2.eq_zero_or_eq_one (v ⬝ᵥ surfaceZLogRight m) with h0 | h1
    · rw [h0, zero_smul, add_zero] at key
      have hn : v + surfaceXLog m ∉ (surfaceCode m).C_X := fun h => hx (by
        have := (surfaceCode m).C_X.sub_mem h key
        rwa [add_sub_cancel_left] at this)
      simp [key, hn]
    · rw [h1, one_smul] at key
      have hn : v ∉ (surfaceCode m).C_X := fun h => hx (by
        have := (surfaceCode m).C_X.sub_mem key h
        rwa [add_sub_cancel_left] at this)
      simp [key, hn]
  · simp only [hv, ↓reduceIte]
    have h1 : v ∉ (surfaceCode m).C_X := fun h => hv ((surfaceCode m).orth h)
    have h2 : v + surfaceXLog m ∉ (surfaceCode m).C_X := fun h => hv (by
      have := add_mem ((surfaceCode m).orth h) (surfaceXLog_mem_dual_C_Z m)
      rwa [add_assoc, F2.vec_add_self, add_zero] at this)
    simp [h1, h2]

end Kets

/-! ### The Hadamard gadget on the encoded basis -/

section HadamardKets

variable {m : ℕ}

theorem comp_trq_mem_C_X_iff (y : SurfaceQubit m → F2) :
    y ∘ trq ∈ (surfaceCode m).C_X ↔ y ∈ (surfaceCode m).C_Z := by
  constructor
  · intro h
    have := trq_mem_C_X (openRepCheck m) h
    rwa [Function.comp_assoc, trq_involutive.comp_self, Function.comp_id] at this
  · intro h
    exact trq_mem_C_Z (openRepCheck m) h

/-- The transpose identifies `C_X` with `C_Z`. -/
noncomputable def trEquiv (m : ℕ) : (surfaceCode m).C_X ≃ₗ[F2] (surfaceCode m).C_Z where
  toFun v := ⟨v.val ∘ trq, trq_mem_C_X (openRepCheck m) v.property⟩
  invFun v := ⟨v.val ∘ trq, trq_mem_C_Z (openRepCheck m) v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := Subtype.ext (by
    change v.val ∘ trq ∘ trq = v.val
    rw [trq_involutive.comp_self, Function.comp_id])
  right_inv v := Subtype.ext (by
    change v.val ∘ trq ∘ trq = v.val
    rw [trq_involutive.comp_self, Function.comp_id])

open scoped Classical in
/-- **`2^n = 2 |C_Z|²`** for the surface code (one logical qubit, `dim C_X = dim C_Z`). -/
theorem two_pow_card_eq (m : ℕ) :
    (2 : ℝ) ^ Fintype.card (SurfaceQubit m) = 2 * (Fintype.card (surfaceCode m).C_Z : ℝ) ^ 2 := by
  have h1 := (surfaceCode m).numLogical_toStabCode_add
  rw [numLogical_surfaceCode, (trEquiv m).finrank_eq] at h1
  have h2 := Module.card_eq_pow_finrank (K := F2) (V := (surfaceCode m).C_Z)
  rw [ZMod.card] at h2
  rw [h2, ← h1]
  push_cast
  ring

open scoped Classical in
theorem had_const (m : ℕ) :
    ((Real.sqrt ((2 : ℝ) ^ Fintype.card (SurfaceQubit m)) : ℝ) : ℂ)⁻¹ *
        (Fintype.card (surfaceCode m).C_Z : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have hK : (0 : ℝ) < Fintype.card (surfaceCode m).C_Z := by
    exact_mod_cast Fintype.card_pos
  rw [two_pow_card_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hK.le]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  push_cast
  field_simp

open scoped Classical in
theorem hadT_ket_zero :
    hadT m *ᵥ (surfaceLogicalBlock m).ket 0 = (surfaceLogicalBlock m).ketPlus := by
  funext v
  have hperm : wordPerm (trq (r := Fin m) (n := Fin (m + 1))) *ᵥ (surfaceLogicalBlock m).ket 0 =
      fun y => if y ∈ (surfaceCode m).C_Z then (nX m)⁻¹ else 0 := by
    rw [wordPerm_mulVec]
    funext y
    rw [ket_eq_coset, Pi.smul_apply, CSSCode.cosetState, zero_smul, sub_zero,
      comp_trq_mem_C_X_iff, smul_eq_mul]
    split_ifs <;> simp
  rw [hadT, SurfaceDual.hperm, ← Matrix.mulVec_mulVec, hperm]
  change ∑ y, (HierarchyTeleportation.hadamardAll : Matrix (SurfaceQubit m → F2) _ ℂ) v y *
      (if y ∈ (surfaceCode m).C_Z then (nX m)⁻¹ else 0) = _
  simp only [CodeDeformation.hadamardAll_apply, mul_ite, mul_zero]
  have e : ∀ y : SurfaceQubit m → F2,
      (if y ∈ (surfaceCode m).C_Z then
        ((Real.sqrt ((2 : ℝ) ^ Fintype.card (SurfaceQubit m)) : ℝ) : ℂ)⁻¹ *
          CodeDeformation.sgn (v ⬝ᵥ y) * (nX m)⁻¹ else 0) =
      (((Real.sqrt ((2 : ℝ) ^ Fintype.card (SurfaceQubit m)) : ℝ) : ℂ)⁻¹ * (nX m)⁻¹) *
        (if y ∈ (surfaceCode m).C_Z then CodeDeformation.sgn (v ⬝ᵥ y) else 0) := by
    intro y
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, sum_sgn_code]
  rw [LogicalBlock.ketPlus_eq, Pi.smul_apply, Pi.add_apply, ket_eq_coset, ket_eq_coset,
    Pi.smul_apply, Pi.smul_apply, CSSCode.cosetState, CSSCode.cosetState, zero_smul, one_smul,
    sub_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hsum := coset_ind_add (m := m) v
  rw [← mul_add, hsum]
  split_ifs with hv
  · rw [mul_one, mul_comm _ (nX m)⁻¹, mul_assoc, had_const]
    ring
  · simp

/-- **The Hadamard gadget on the encoded basis**: `U |ā⟩ = |+̄_a⟩` exactly (no phase). -/
theorem hadT_ket (a : F2) :
    hadT m *ᵥ (surfaceLogicalBlock m).ket a = (surfaceLogicalBlock m).ketX a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · exact hadT_ket_zero
  · rw [LogicalBlock.ket_one]
    have h := hadT_mulVec_logX ((surfaceLogicalBlock m).ket_mem_codeSpace 0)
    rw [LogicalBlock.ket_zero] at h
    change hadT m *ᵥ (Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ
      (surfaceLogicalBlock m).ket0) = _
    rw [h, ← LogicalBlock.ket_zero, hadT_ket_zero, LogicalBlock.ketPlus]
    exact (surfaceLogicalBlock m).logZ_mulVec_ketX 0

end HadamardKets

/-! ### The readout bra on code states -/

section ReadoutBra

variable {m : ℕ}

theorem nX_mul_nX (m : ℕ) : nX m * nX m = (Nat.card (surfaceCode m).C_X : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem star_nX_inv (m : ℕ) : star (nX m)⁻¹ = (nX m)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

open scoped Classical in
/-- **The readout bra is the logical bra**: on a code state `χ`, the value at the representative
`a X̄` is `⟨ā|χ⟩ / √|C_X|`. So the ideal operation `|φ⟩⟨a X̄|` of `readStep` acts on code states
as `|φ⟩⟨ā| / √|C_X|`: a logical `Z̄` measurement with outcome `a` followed by the
preparation of `φ`. -/
theorem apply_smul_eq_inner {χ : (SurfaceQubit m → F2) → ℂ}
    (hχ : χ ∈ (surfaceCode m).toStabCode.codeSpace) (a : F2) :
    χ (a • surfaceXLog m) = (nX m)⁻¹ * (star ((surfaceLogicalBlock m).ket a) ⬝ᵥ χ) := by
  rw [ket_eq_coset, star_smul, smul_dotProduct, smul_eq_mul, star_nX_inv]
  have hsum : star ((surfaceCode m).cosetState (a • surfaceXLog m)) ⬝ᵥ χ =
      (Nat.card (surfaceCode m).C_X : ℂ) * χ (a • surfaceXLog m) := by
    simp only [dotProduct, Pi.star_apply, CSSCode.cosetState]
    have e : ∀ v : SurfaceQubit m → F2,
        star (if v - a • surfaceXLog m ∈ (surfaceCode m).C_X then (1 : ℂ) else 0) * χ v =
          if v - a • surfaceXLog m ∈ (surfaceCode m).C_X then χ (a • surfaceXLog m) else 0 := by
      intro v
      split_ifs with hv
      · rw [star_one, one_mul]
        have := apply_add_of_mem hχ (a • surfaceXLog m) hv
        rwa [add_sub_cancel] at this
      · rw [star_zero, zero_mul]
    rw [Finset.sum_congr rfl fun v _ => e v]
    rw [Fintype.sum_equiv (Equiv.subRight (a • surfaceXLog m))
      (fun v : SurfaceQubit m → F2 => if v - a • surfaceXLog m ∈ (surfaceCode m).C_X then
        χ (a • surfaceXLog m) else 0)
      (fun x : SurfaceQubit m → F2 => if x ∈ (surfaceCode m).C_X then χ (a • surfaceXLog m)
        else 0) (fun v => rfl)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, ← nX_mul_nX]
  field_simp [nX_ne_zero m]

end ReadoutBra

/-! ### The gadgets on two patches, composed from the ideal operations -/

section Gadgets

open PatchRegister LatticeSurgery.Seam

variable {m : ℕ}

theorem onL_tensorSum (B : Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ)
    (u v : (SurfaceQubit m → F2) → ℂ) : onL B *ᵥ tensorSum u v = tensorSum (B *ᵥ u) v := by
  funext w
  rw [onL_mulVec]
  have hs : lslice (tensorSum u v) (w ∘ Sum.inr) = v (w ∘ Sum.inr) • u := by
    funext x
    simp [lslice, tensorSum, mul_comm]
  rw [hs, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  simp [tensorSum, mul_comm]

/-- The ideal operation of a readout of the left patch with announced outcome `a`, delivering
`φ`. -/
noncomputable abbrev readIdeal (m : ℕ) (φ : (SurfaceQubit m → F2) → ℂ) (a : F2) :
    Matrix (Early.Word m) (Early.Word m) ℂ :=
  onL (vecMulVec φ (Pi.single (a • surfaceXLog m) 1))

theorem readIdeal_tensorSum (φ u v : (SurfaceQubit m → F2) → ℂ) (a : F2) :
    readIdeal m φ a *ᵥ tensorSum u v = u (a • surfaceXLog m) • tensorSum φ v := by
  rw [readIdeal, onL_tensorSum, vecMulVec_single_mulVec, tensorSum_smul_left]

/-- **The gadget operator** of a magic-state teleportation: the smooth merge of the left
(magic) and right (data) patches with decoded outcome `b`, the logical Hadamard on the left
patch, and the readout of the left patch with decoded outcome `a` delivering `φ`. -/
noncomputable def teleOp (m : ℕ) (φ : (SurfaceQubit m → F2) → ℂ) (b a : F2) :
    Matrix (Early.Word m) (Early.Word m) ℂ :=
  readIdeal m φ a * (onL (hadT m) * Split.parityProj m b)

theorem teleOp_basis (φ : (SurfaceQubit m → F2) → ℂ) (b a x y : F2) :
    teleOp m φ b a *ᵥ tensorSum ((surfaceLogicalBlock m).ket x) ((surfaceLogicalBlock m).ket y) =
      (if x + y = b then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (nX m)⁻¹ * (-1 : ℂ) ^ (x * a).val
        else 0) • tensorSum φ ((surfaceLogicalBlock m).ket y) := by
  rw [teleOp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ket_left y,
    Split.parityProj, zzMerge_action_on_basis]
  split_ifs
  · rw [onL_tensorSum, hadT_ket, readIdeal_tensorSum, ketX_apply_smul]
  · simp

theorem sqrt_two_inv_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Teleportation of a phase gate through the gadget operators.** On the magic state
`|θ̄⟩ = (|0̄⟩ + θ|1̄⟩)/√2` (left patch) and the data `α|0̄⟩ + β|1̄⟩` (right patch), the gadget
with outcomes `b`, `a` leaves `φ` on the left patch and on the right patch
`α|0̄⟩ + (-1)^a θ β|1̄⟩` (if `b = 0`) or `(-1)^a θ α|0̄⟩ + β|1̄⟩` (if `b = 1`), times
`1/(2√|C_X|)`. -/
theorem teleOp_phase (φ : (SurfaceQubit m → F2) → ℂ) (θ α β : ℂ) (b a : F2) :
    teleOp m φ b a *ᵥ tensorSum ((surfaceLogicalBlock m).ketPhase θ)
        (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1) =
      ((2 : ℂ)⁻¹ * (nX m)⁻¹) • tensorSum φ
        (if b = 0 then
          α • (surfaceLogicalBlock m).ket 0 +
            ((-1 : ℂ) ^ a.val * θ * β) • (surfaceLogicalBlock m).ket 1
         else ((-1 : ℂ) ^ a.val * θ * α) • (surfaceLogicalBlock m).ket 0 +
          β • (surfaceLogicalBlock m).ket 1) := by
  set B := surfaceLogicalBlock m with hB
  have hin : tensorSum (B.ketPhase θ) (α • B.ket 0 + β • B.ket 1) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (α • tensorSum (B.ket 0) (B.ket 0) +
        β • tensorSum (B.ket 0) (B.ket 1) + (θ * α) • tensorSum (B.ket 1) (B.ket 0) +
        (θ * β) • tensorSum (B.ket 1) (B.ket 1)) := by
    simp only [LogicalBlock.ketPhase, tensorSum_smul_left, tensorSum_add_left,
      tensorSum_add_right, tensorSum_smul_right]
    module
  rw [hin]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, hB, teleOp_basis]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
  all_goals
    simp only [show (1 : F2) + 1 = 0 from rfl, show (0 : F2) ≠ 1 by decide,
      show (1 : F2) ≠ 0 by decide, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add,
      show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, pow_zero, pow_one,
      zero_smul, tensorSum_add_right, tensorSum_smul_right]
  all_goals
    rw [← sqrt_two_inv_mul_self]
    module

/-- **The `S` gadget** (Protocol 17.7 with a `|Ȳ⟩` patch, Litinski's twist-free version):
merge, Hadamard and readout with outcomes `b`, `a` apply `Z̄^{a + b} S̄` to the data patch —
only a Pauli correction is needed. -/
theorem teleOp_S (φ : (SurfaceQubit m → F2) → ℂ) (α β : ℂ) (b a : F2) :
    teleOp m φ b a *ᵥ tensorSum (surfaceLogicalBlock m).ketY
        (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1) =
      ((2 : ℂ)⁻¹ * (nX m)⁻¹ * (if b = 0 then 1 else (-1 : ℂ) ^ a.val * Complex.I)) •
        tensorSum φ (Pauli.toMatrix ((surfaceLogicalBlock m).logZ ^ (a + b).val) *ᵥ
          ((surfaceLogicalBlock m).logS *ᵥ
            (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1))) := by
  set B := surfaceLogicalBlock m with hB
  rw [LogicalBlock.ketY, teleOp_phase, B.logS_mulVec_superpos, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, B.logZ_pow_mulVec_ket, B.logZ_pow_mulVec_ket]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
  all_goals
    simp only [show (1 : F2) + 1 = 0 from rfl, show (1 : F2) ≠ 0 by decide, ↓reduceIte,
      mul_zero, mul_one, add_zero, zero_add, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, pow_zero, pow_one, tensorSum_add_right,
      tensorSum_smul_right, smul_add, smul_smul]
  all_goals
    refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)
  all_goals
    first
    | ring1
    | (ring_nf; simp only [Complex.I_sq]; ring1)

/-- The `T` phase `e^{iπ/4}`. -/
noncomputable abbrev tPhase : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)

theorem tPhase_mul_self : tPhase * tPhase = Complex.I := by
  rw [tPhase, ← Complex.exp_add, ← two_mul, ← mul_assoc, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- **The `T` gadget with its conditional `S` correction.** The `T` gadget (magic patch `|T̄⟩`,
outcomes `b`, `a`) applies `Z̄^a T̄` if `b = 0`; if `b = 1` it applies `Z̄^a T̄†` and delivers
`|Ȳ⟩` into the magic patch, and the `S` gadget run next (outcomes `b'`, `a'`) leaves
`Z̄^{a + a' + b'} T̄ ψ` on the data patch. Every branch is the logical `T` up to a Pauli frame
known from the record. -/
theorem teleOp_T (φ : (SurfaceQubit m → F2) → ℂ) (α β : ℂ) (a : F2) :
    teleOp m φ 0 a *ᵥ tensorSum (surfaceLogicalBlock m).ketT
        (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1) =
      ((2 : ℂ)⁻¹ * (nX m)⁻¹) • tensorSum φ (Pauli.toMatrix ((surfaceLogicalBlock m).logZ ^ a.val)
        *ᵥ ((surfaceLogicalBlock m).logT *ᵥ
          (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1))) := by
  rw [LogicalBlock.ketT, teleOp_phase, (surfaceLogicalBlock m).logT_mulVec_superpos,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    (surfaceLogicalBlock m).logZ_pow_mulVec_ket, (surfaceLogicalBlock m).logZ_pow_mulVec_ket]
  simp only [↓reduceIte, mul_zero, show (0 : F2).val = 0 from rfl, pow_zero, one_smul, smul_smul]
  congr 3
  ring_nf

theorem teleOp_T_corrected (φ' : (SurfaceQubit m → F2) → ℂ) (α β : ℂ) (a b' a' : F2) :
    teleOp m φ' b' a' *ᵥ (teleOp m (surfaceLogicalBlock m).ketY 1 a *ᵥ
        tensorSum (surfaceLogicalBlock m).ketT
          (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1)) =
      ((2 : ℂ)⁻¹ * (nX m)⁻¹ * ((2 : ℂ)⁻¹ * (nX m)⁻¹) * ((-1 : ℂ) ^ a.val * tPhase) *
          (if b' = 0 then 1 else (-1 : ℂ) ^ a'.val * Complex.I)) •
        tensorSum φ' (Pauli.toMatrix ((surfaceLogicalBlock m).logZ ^ (a + a' + b').val) *ᵥ
          ((surfaceLogicalBlock m).logT *ᵥ
            (α • (surfaceLogicalBlock m).ket 0 + β • (surfaceLogicalBlock m).ket 1))) := by
  rw [LogicalBlock.ketT, teleOp_phase, Matrix.mulVec_smul, LogicalBlock.ketY]
  simp only [show (1 : F2) ≠ 0 by decide, ↓reduceIte]
  rw [teleOp_phase, (surfaceLogicalBlock m).logT_mulVec_superpos, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, (surfaceLogicalBlock m).logZ_pow_mulVec_ket,
    (surfaceLogicalBlock m).logZ_pow_mulVec_ket, smul_smul]
  have hI : Complex.I = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
      Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := tPhase_mul_self.symm
  have h4 : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 4 = -1 := by
    rw [show Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 4 =
      (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) *
        (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) *
          Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) by ring, ← hI, Complex.I_mul_I]
  rw [tPhase]
  generalize Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) = e at hI h4 ⊢
  rw [hI]
  rcases F2.eq_zero_or_eq_one b' with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a' with rfl | rfl
  all_goals
    simp only [show (1 : F2) + 1 = 0 from rfl, show (1 : F2) ≠ 0 by decide, ↓reduceIte,
      mul_zero, mul_one, add_zero, zero_add, show (0 : F2).val = 0 from rfl,
      show (1 : F2).val = 1 from rfl, pow_zero, pow_one, tensorSum_add_right,
      tensorSum_smul_right, smul_add, smul_smul]
  all_goals
    refine congrArg₂ (· + ·) (congrArg (· • _) ?_) (congrArg (· • _) ?_)
  all_goals
    first
    | ring1
    | (ring_nf; rw [h4]; ring1)

/-! ### The rough merge measures `X̄ X̄` on code states -/

theorem measProj_mulVec_congr {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Pauli ι}
    {ψ : (ι → F2) → ℂ} (h : Pauli.toMatrix P *ᵥ ψ = Pauli.toMatrix Q *ᵥ ψ) (o : F2) :
    Pauli.measProj P o *ᵥ ψ = Pauli.measProj Q o *ᵥ ψ := by
  simp only [Pauli.measProj, Matrix.smul_mulVec, Matrix.add_mulVec,
    LatticeSurgery.Seam.Time.toMatrix_signed, h]

/-- **The ideal operation of the rough merge is the `X̄ X̄` parity projector** of the two patches
on their code space (`dualMask` differs from `X̄ ⊗ X̄` by an `X` stabilizer). -/
theorem roughIdeal_eq_xx {ψ : Early.Word m → ℂ} (hψ : ψ ∈ (Seam.incoming m).codeSpace) (o : F2) :
    Pauli.measProj (Pauli.ofX (dualMask m)) o *ᵥ ψ =
      Pauli.measProj (xxOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m)) o *ᵥ ψ := by
  refine measProj_mulVec_congr ?_ o
  have hxx : xxOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m) =
      Pauli.ofX (Sum.elim (surfaceXLog m) (surfaceXLog m)) := by
    change GenPauli.tensor (Pauli.ofX (surfaceXLog m), Pauli.ofX (surfaceXLog m)) = _
    ext1
    · funext q; cases q <;> rfl
    · funext q; cases q <;> rfl
    · rfl
  have hmask : dualMask m = Sum.elim (xBottom m) (surfaceXLog m) := dualMask_eq m
  have hstab : Pauli.ofX (dualMask m + Sum.elim (surfaceXLog m) (surfaceXLog m)) ∈
      Seam.incoming m := by
    refine SurfaceComputation.ofX_mem_incoming ?_ ?_
    · rw [hmask]
      exact xBottom_add_xTop_mem m
    · rw [hmask]
      change surfaceXLog m + surfaceXLog m ∈ _
      rw [F2.vec_add_self]
      exact (surfaceCode m).C_X.zero_mem
  have hfix := StabCode.mem_codeSpace.mp hψ _ hstab
  have e : dualMask m = Sum.elim (surfaceXLog m) (surfaceXLog m) +
      (dualMask m + Sum.elim (surfaceXLog m) (surfaceXLog m)) := by
    rw [add_comm (dualMask m), ← add_assoc, F2.vec_add_self, zero_add]
  rw [hxx, e, GenPauli.ofX_add, map_mul, ← Matrix.mulVec_mulVec, hfix]

end Gadgets

end SurfaceUniversal
