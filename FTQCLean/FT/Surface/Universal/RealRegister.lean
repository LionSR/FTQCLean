/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Preparation
import FTQCLean.FT.Surface.Universal.RealGadget

/-!
# The register of surface-code patches and its encoding

The logical qubits `κ` of a lattice-surgery program are stored in a register of `|κ| + 2`
patches of the surface code: one patch for every logical qubit and two spare patches, kept in
`|0̄⟩` and in `|+̄⟩`. The spare patches are the partners of the one-qubit operations: `Z_i` is
measured by a smooth merge with the spare `|0̄⟩`, `X_i` by a rough merge with the spare `|+̄⟩`,
and a reset uses a spare as its spectator. `regEnc` is the encoding of the logical register.

A `PatchGadget` is a two-patch step of the library on an explicit sample space: a set of
faulty slots and a record. Its operators over the records are complete up to a constant
factor, the mass, which accounts for delivered states that the library does not normalize.
`PatchGadget.toGadget` turns it into a `Gadget` for a Kraus family once the ideal operations
of the step are known to act on encoded states as that family.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 to 17.3.5.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam PatchRegister

variable {κ : Type} [Fintype κ]

/-- The number of patches of the register for the logical qubits `κ`: one for every logical
qubit and two spare patches. -/
abbrev nPatch (κ : Type) [Fintype κ] : ℕ := Fintype.card κ + 2

/-- The patch of the logical qubit `x`. -/
noncomputable def dataPatch (x : κ) : Fin (nPatch κ) := Fin.castAdd 2 (Fintype.equivFin κ x)

/-- The spare patch kept in `|0̄⟩`. -/
def spareZero : Fin (nPatch κ) := Fin.natAdd (Fintype.card κ) 0

/-- The spare patch kept in `|+̄⟩`. -/
def sparePlus : Fin (nPatch κ) := Fin.natAdd (Fintype.card κ) 1

/-- Different logical qubits have different patches. -/
theorem dataPatch_ne {x y : κ} (h : x ≠ y) : dataPatch x ≠ dataPatch y := fun e =>
  h ((Fintype.equivFin κ).injective (Fin.castAdd_injective _ _ e))

/-- The patch of a logical qubit is not the spare `|0̄⟩`. -/
theorem dataPatch_ne_spareZero (x : κ) : dataPatch x ≠ (spareZero : Fin (nPatch κ)) := by
  intro e
  have := congrArg Fin.val e
  simp only [dataPatch, spareZero, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The patch of a logical qubit is not the spare `|+̄⟩`. -/
theorem dataPatch_ne_sparePlus (x : κ) : dataPatch x ≠ (sparePlus : Fin (nPatch κ)) := by
  intro e
  have := congrArg Fin.val e
  simp only [dataPatch, sparePlus, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The state of the patch `k` in the encoding of the basis state `x`: `|x_q⟩` encoded on the
patch of the logical qubit `q`, `|0̄⟩` and `|+̄⟩` on the spare patches. -/
noncomputable def patchKet (m : ℕ) (x : κ → F2) (k : Fin (nPatch κ)) :
    (SurfaceQubit m → F2) → ℂ :=
  Fin.addCases (fun q => (surfaceLogicalBlock m).ket (x ((Fintype.equivFin κ).symm q)))
    (fun s : Fin 2 =>
      if s = 0 then (surfaceLogicalBlock m).ket 0 else (surfaceLogicalBlock m).ketPlus) k

/-- The encoding of the basis state `x` of the logical register: the product of the states of
the patches. -/
noncomputable def regBasis (m : ℕ) (x : κ → F2) : SurfReg (nPatch κ) m → ℂ :=
  fun X => ∏ k, patchKet m x k (getP k X)

namespace PatchRegister

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {i j : Fin n}

/-- Completing a register word on the patches `i ≠ j` and recording the old content of these
patches is a bijection of pairs (word, content of the two patches), its own inverse. -/
def glueEquiv (hij : i ≠ j) : Reg n α × (α ⊕ α → F2) ≃ Reg n α × (α ⊕ α → F2) where
  toFun p := (glue i j p.1 p.2, pick i j p.1)
  invFun p := (glue i j p.1 p.2, pick i j p.1)
  left_inv p := by simp [glue_glue, glue_pick, pick_glue hij]
  right_inv p := by simp [glue_glue, glue_pick, pick_glue hij]

/-- Summed over all register words, the squared norms of the two-patch slices count every
register word once for every content of the two patches. -/
theorem sum_vecNormSq_slice (hij : i ≠ j) (Ψ : Reg n α → ℂ) :
    ∑ x, vecNormSq (slice i j x Ψ) =
      Fintype.card (α ⊕ α → F2) * vecNormSq Ψ := by
  simp only [vecNormSq, slice]
  rw [← Fintype.sum_prod_type' (f := fun x v => Complex.normSq (Ψ (glue i j x v))),
    ← (glueEquiv hij).sum_comp]
  simp [glueEquiv, glue_glue, glue_pick, Fintype.sum_prod_type, mul_sum]

/-- A product state whose factor on every patch is fixed by `B` there is fixed by `B` applied to
any one patch. -/
theorem onPatch_mulVec_prod (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ)
    {φ : Fin n → (α → F2) → ℂ} (hφ : B *ᵥ φ k = φ k) :
    onPatch k B *ᵥ (fun x => ∏ l, φ l (getP l x)) = fun x => ∏ l, φ l (getP l x) := by
  funext x
  rw [onPatch_mulVec]
  have hsplit : ∀ y : Reg n α, ∏ l, φ l (getP l y) =
      φ k (getP k y) * ∏ l ∈ univ.erase k, φ l (getP l y) :=
    fun y => (Finset.mul_prod_erase univ _ (mem_univ k)).symm
  have hrest : ∀ w, ∏ l ∈ univ.erase k, φ l (getP l (setP k x w)) =
      ∏ l ∈ univ.erase k, φ l (getP l x) :=
    fun w => prod_congr rfl fun l hl => by rw [getP_setP_ne (ne_of_mem_erase hl)]
  simp only [hsplit, hrest, getP_setP, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  exact congrFun hφ (getP k x)

/-- The inner product of two product states of the register is the product over the patches of
the inner products of their factors. -/
theorem star_prod_dotProduct_prod (φ χ : Fin n → (α → F2) → ℂ) :
    star (fun x : Reg n α => ∏ l, φ l (getP l x)) ⬝ᵥ (fun x => ∏ l, χ l (getP l x)) =
      ∏ l, star (φ l) ⬝ᵥ χ l := by
  simp only [dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum, ← (Equiv.curry (Fin n) α F2).sum_comp]
  rfl

end PatchRegister

/-- The state of every patch in the encoding of a basis state is in the code space of the
patch. -/
theorem patchKet_mem (m : ℕ) (x : κ → F2) (k : Fin (nPatch κ)) :
    patchKet m x k ∈ (surfaceCode m).toStabCode.codeSpace := by
  induction k using Fin.addCases with
  | left q =>
    simp only [patchKet, Fin.addCases_left]
    exact (surfaceLogicalBlock m).ket_mem_codeSpace _
  | right s =>
    simp only [patchKet, Fin.addCases_right]
    split_ifs
    · exact (surfaceLogicalBlock m).ket_mem_codeSpace 0
    · exact (surfaceLogicalBlock m).ketPlus_mem_codeSpace

/-- The state of every patch in the encoding of a basis state is a unit vector. -/
theorem star_patchKet_dotProduct_self (m : ℕ) (x : κ → F2) (k : Fin (nPatch κ)) :
    star (patchKet m x k) ⬝ᵥ patchKet m x k = 1 := by
  induction k using Fin.addCases with
  | left q => simp [patchKet, LogicalBlock.star_ket_dotProduct]
  | right s =>
    simp only [patchKet, Fin.addCases_right]
    split_ifs
    · simpa using (surfaceLogicalBlock m).star_ket_dotProduct 0 0
    · simp [LogicalBlock.ketPlus, LogicalBlock.star_ketX_dotProduct]

/-- The encodings of the basis states of the logical register are orthonormal. -/
theorem star_regBasis_dotProduct (m : ℕ) (x y : κ → F2) :
    star (regBasis m x) ⬝ᵥ regBasis m y = if x = y then 1 else 0 := by
  unfold regBasis
  rw [PatchRegister.star_prod_dotProduct_prod]
  split_ifs with h
  · subst h
    exact prod_eq_one fun k _ => star_patchKet_dotProduct_self m x k
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ (dataPatch q)) ?_
    simp [patchKet, dataPatch, LogicalBlock.star_ket_dotProduct, hq]

/-- The encoding of a basis state of the logical register is in the code space of the
register. -/
theorem regBasis_mem (m : ℕ) (x : κ → F2) : regBasis m x ∈ surfRegCode (nPatch κ) m :=
  fun k g hg => PatchRegister.onPatch_mulVec_prod k _
    (StabCode.mem_codeSpace.mp (patchKet_mem m x k) g hg)

variable [DecidableEq κ]

/-- **The encoding of the logical register** in the register of patches of `surfaceCode m`. -/
noncomputable def regEnc (m : ℕ) : ((κ → F2) → ℂ) →ₗ[ℂ] (SurfReg (nPatch κ) m → ℂ) :=
  Matrix.mulVecLin (Matrix.of fun X x => regBasis m x X)

/-- The encoding of the register preserves the norm. -/
theorem regEnc_norm (m : ℕ) (φ : (κ → F2) → ℂ) : vecNormSq (regEnc m φ) = vecNormSq φ := by
  set M : Matrix (SurfReg (nPatch κ) m) (κ → F2) ℂ := Matrix.of fun X x => regBasis m x X
  have hM : Mᴴ * M = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply, ← star_regBasis_dotProduct]
    rfl
  have hnorm : ∀ {V : Type} [Fintype V] (ψ : V → ℂ), (vecNormSq ψ : ℂ) = star ψ ⬝ᵥ ψ := by
    intro V _ ψ
    simp [vecNormSq, dotProduct, Complex.normSq_eq_conj_mul_self]
  apply Complex.ofReal_injective
  rw [hnorm, hnorm, show regEnc m φ = M *ᵥ φ from rfl, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]

/-- Encoded states are in the code space of the register. -/
theorem regEnc_mem (m : ℕ) (φ : (κ → F2) → ℂ) :
    regEnc m φ ∈ surfRegCode (nPatch κ) m := by
  have h : regEnc m φ = ∑ x, φ x • regBasis m x := by
    funext X
    simp [regEnc, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (regBasis_mem m x)

/-- **A two-patch step of the library on an explicit sample space**: a run is a set `F` of
faulty slots and a record `r`. The operators over the records are complete up to the factor
`mass`; outside the event `bad`, witnessed by sets of faulty slots of weight at most `β`, the
step does not fail and its requirement holds. -/
structure PatchGadget (n m : ℕ) (p β : ℝ) where
  /-- The fault slots. -/
  Slot : Type
  /-- The records. -/
  Rec : Type
  /-- The slots are finitely many. -/
  [fintypeSlot : Fintype Slot]
  /-- Equality of slots is decidable. -/
  [decEqSlot : DecidableEq Slot]
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The recorded bit. -/
  bit : Rec → F2
  /-- The step, on two named patches of the register. -/
  pair : PairStep (Finset Slot × Rec) n m
  /-- The total mass of the operators of the step. -/
  mass : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- For every fault set the operators over the records are complete up to the mass. -/
  complete : ∀ (F : Finset Slot) (ψ : Early.Word m → ℂ),
    ∑ r, vecNormSq (pair.step.op (F, r) *ᵥ ψ) = mass * vecNormSq ψ
  /-- The bad event. -/
  bad : Finset Slot × Rec → Prop
  /-- Outside the bad event the step does not fail and its requirement holds. -/
  sound : ∀ θ, ¬ bad θ → ¬ pair.step.fails θ ∧ pair.step.needs θ
  /-- The bad event is witnessed by sets of faulty slots of weight at most `β`. -/
  witnessed : Witnessed (fun θ : Finset Slot × Rec => θ.1) (fun _ => p) Finset.univ bad β

attribute [instance] PatchGadget.fintypeSlot PatchGadget.decEqSlot PatchGadget.fintypeRec
  PatchGadget.decEqRec

namespace PatchGadget

variable {n m : ℕ} {p β : ℝ} {W : Type} [Fintype W]

/-- The operators of a patch gadget on the register, divided by the square root of the mass,
are a complete Kraus family. -/
theorem lift_complete (g : PatchGadget n m p β) (F : Finset g.Slot) (Ψ : SurfReg n m → ℂ) :
    ∑ r, vecNormSq ((((Real.sqrt g.mass : ℝ) : ℂ)⁻¹ • g.pair.lift.op (F, r)) *ᵥ Ψ) =
      vecNormSq Ψ := by
  obtain ⟨C, hC, key⟩ : ∃ C : ℝ, 0 < C ∧ ∀ Φ : SurfReg n m → ℂ,
      ∑ x, vecNormSq (slice g.pair.i g.pair.j x Φ) = C * vecNormSq Φ :=
    ⟨_, Nat.cast_pos.2 Fintype.card_pos, PatchRegister.sum_vecNormSq_slice g.pair.ne⟩
  have hsum : ∑ r, vecNormSq (g.pair.lift.op (F, r) *ᵥ Ψ) = g.mass * vecNormSq Ψ := by
    refine mul_left_cancel₀ hC.ne' ?_
    rw [mul_sum]
    simp_rw [← key]
    change ∑ r, ∑ x, vecNormSq (slice _ _ x (lift _ _ (g.pair.step.op (F, r)) *ᵥ Ψ)) = _
    simp_rw [slice_lift g.pair.ne]
    rw [Finset.sum_comm]
    simp_rw [g.complete F, ← mul_sum, key]
    ring
  simp_rw [Matrix.smul_mulVec, vecNormSq_smul, ← mul_sum, hsum, Complex.normSq_inv,
    Complex.normSq_ofReal, Real.mul_self_sqrt g.mass_pos.le, ← mul_assoc,
    inv_mul_cancel₀ g.mass_pos.ne', one_mul]

/-- Outside the bad event a patch gadget acts on encoded states as a multiple of the encoded
Kraus operator, if its ideal operations do. -/
theorem lift_law (g : PatchGadget n m p β) (enc : (W → ℂ) →ₗ[ℂ] (SurfReg n m → ℂ))
    (K : F2 → Matrix W W ℂ) (hmem : ∀ φ, enc φ ∈ surfRegCode n m)
    (hact : ∀ θ, ¬ g.bad θ → ∃ c : ℂ, ∀ φ : W → ℂ,
      g.pair.lift.ideal θ *ᵥ enc φ = c • enc (K (g.bit θ.2) *ᵥ φ))
    (F : Finset g.Slot) (r : g.Rec) (h : ¬ g.bad (F, r)) :
    ∃ c : ℂ, ∀ φ : W → ℂ,
      (((Real.sqrt g.mass : ℝ) : ℂ)⁻¹ • g.pair.lift.op (F, r)) *ᵥ enc φ =
        c • enc (K (g.bit r) *ᵥ φ) := by
  obtain ⟨hf, hn⟩ := g.sound _ h
  obtain ⟨a, ha⟩ := g.pair.lift.law (F, r) hf hn
  obtain ⟨c, hc⟩ := hact (F, r) h
  refine ⟨((Real.sqrt g.mass : ℝ) : ℂ)⁻¹ * a * c, fun φ => ?_⟩
  rw [Matrix.smul_mulVec, ha _ (hmem φ), hc φ, smul_smul, smul_smul]

/-- **The gadget of a patch gadget** for a Kraus family `K`, through an encoding into the code
space of the register on which the ideal operations of the step act as `K`: the operators of
the step, normalized by the mass. -/
noncomputable def toGadget (g : PatchGadget n m p β) (enc : (W → ℂ) →ₗ[ℂ] (SurfReg n m → ℂ))
    (K : F2 → Matrix W W ℂ) (hmem : ∀ φ, enc φ ∈ surfRegCode n m)
    (hact : ∀ θ, ¬ g.bad θ → ∃ c : ℂ, ∀ φ : W → ℂ,
      g.pair.lift.ideal θ *ᵥ enc φ = c • enc (K (g.bit θ.2) *ᵥ φ)) : Gadget enc K p β where
  Slot := g.Slot
  Rec := g.Rec
  bit := g.bit
  op F r := ((Real.sqrt g.mass : ℝ) : ℂ)⁻¹ • g.pair.lift.op (F, r)
  complete := g.lift_complete
  fails := g.bad
  witnessed := g.witnessed
  law := g.lift_law enc K hmem hact

end PatchGadget

end SurfaceComputation
