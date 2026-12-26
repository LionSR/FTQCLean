/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRoughStep

/-!
# Single-patch operations on surface-code patches: Hadamard and destructive readout

`FTQCLean.FT.SurfaceRegister` and `FTQCLean.FT.SurfaceRoughStep` give the merges with split and
the memory of two `surfaceCode m` patches as gadgets with witnessed failures. This file adds the
operations on one patch.

## Main results

* `SurfaceUniversal.mem_sumBlock_iff`, `SurfaceUniversal.onL_mem`: a two-patch vector is encoded
  iff all its one-patch slices are; a single-patch operator that preserves the patch code
  preserves the two-patch code.
* `SurfaceUniversal.hadT`, `hadT_mem`, **`hadT_mulVec_logX`, `hadT_mulVec_logZ`**: the operator
  `U = H^{⊗ n} P_tr` (transversal Hadamard after the transpose `(a, b) ↦ (b, a)` of the patch)
  maps the code of one `surfaceCode m` patch to itself and is the logical Hadamard
  (`U X̄ = Z̄ U`, `U Z̄ = X̄ U` on code states). `FTQCLean.FT.SurfaceUniversalLogic` shows
  `U |ā⟩ = |+̄_a⟩` exactly.
* `SurfaceUniversal.read_apply`: a destructive `Z`-basis readout of a patch with `X` errors,
  decoded by a consistent decoder that does not fail, reads every code state at the
  representative `â X̄` of the announced logical outcome `â` (`readOutcome`).
* **`SurfaceComputation.readStep`**, `witnessed_readStep`: destructive logical `Z̄` readout of a
  patch with `X` errors and readout flips, followed by the replacement of the patch by a state
  `out`: Kraus operator `|out⟩⟨y| X^e`; ideal operation `|φ⟩⟨â X̄|` (the logical measurement with
  the decoded outcome followed by the preparation of `φ`); it fails when the readout decoder
  fails (cluster witness, distance `m + 1`, degree `≤ 6`) and needs `out` to be `φ`.

`FTQCLean.FT.SurfaceUniversalLogic` shows that the ideal operations realize the logical
Hadamard exactly and the `S` and `T` gates (with the conditional `S` correction) up to a Pauli
frame, and that the rough merge measures `X̄ X̄`; with the lattice-surgery `CNOT` this is a
universal set (`SurfaceUniversality.surfaceGadgets_universal`).

## Model

Phenomenological noise. The operator `hadT` contains the transpose of the lattice, a relabelling
of the qubits of the patch, and is used as the ideal logical Hadamard and as the change between
smooth and rough boundaries; the noisy rotation of the patch of Fig. 17.24 is
`SurfaceComputation.RotatedHadamard`, and the logical Hadamard of the threshold theorem is made
of merges (`FTQCLean.FT.SurfaceUniversal.HadGadget`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Hadamard and Lattice Surgery", "Magic State Injection", Protocol 17.7), §17.3.5.
-/

open Finset Matrix
open ComposableFT (clusterBound)

namespace SurfaceUniversal

/-! ### Code states of a CSS code, pointwise -/

section CodeStates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem toMatrix_ofX_mulVec_apply (v : ι → F2) (ψ : (ι → F2) → ℂ) (x : ι → F2) :
    (Pauli.toMatrix (Pauli.ofX v) *ᵥ ψ) x = ψ (x + v) := by
  simp only [mulVec, dotProduct, CodeDeformation.toMatrix_ofX_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (x + v)]
  · rw [ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
  · intro y _ hy
    rw [ite_eq_right (fun h => hy (by rw [h, add_assoc, F2.vec_add_self, add_zero]))]
  · simp

theorem toMatrix_ofZ_mulVec_apply (v : ι → F2) (ψ : (ι → F2) → ℂ) (x : ι → F2) :
    (Pauli.toMatrix (Pauli.ofZ v) *ᵥ ψ) x = CodeDeformation.sgn (v ⬝ᵥ x) * ψ x := by
  simp only [mulVec, dotProduct, CodeDeformation.toMatrix_ofZ_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    rw [ite_eq_right (Ne.symm hy)]
  · simp

variable {C : CSSCode ι} {ψ : (ι → F2) → ℂ}

/-- A code state is invariant under shifts by `X` stabilizers. -/
theorem apply_add_of_mem (hψ : ψ ∈ C.toStabCode.codeSpace) (y : ι → F2) {x : ι → F2}
    (hx : x ∈ C.C_X) : ψ (y + x) = ψ y := by
  have h := congrFun (hψ (Pauli.ofX x) (CSSCode.ofX_mem_toStabCode hx)) y
  rwa [toMatrix_ofX_mulVec_apply] at h

/-- A code state vanishes outside `C_Z^⊥`. -/
theorem apply_eq_zero_of_not_mem (hψ : ψ ∈ C.toStabCode.codeSpace) {y : ι → F2}
    (hy : y ∉ C.C_Z.dual) : ψ y = 0 := by
  rw [LinearCode.mem_dual] at hy
  push Not at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have h := congrFun (hψ (Pauli.ofZ z) (CSSCode.ofZ_mem_toStabCode hz)) y
  rw [toMatrix_ofZ_mulVec_apply, F2.eq_one_of_ne_zero hzy, CodeDeformation.sgn_one,
    neg_one_mul] at h
  exact CharZero.neg_eq_self_iff.1 h

omit [DecidableEq ι] in
/-- **`X`-type version of `CSSCode.mem_C_Z_of_numLogical_one`.** In a CSS code with one logical
qubit, an `X` logical candidate commuting with a fixed `Z̄` is an `X` stabilizer. -/
theorem mem_C_X_of_numLogical_one (C : CSSCode ι) (hk : C.toStabCode.numLogical = 1)
    {xb zb : ι → F2} (hxb : xb ∈ C.C_Z.dual) (hzb : zb ∈ C.C_X.dual) (hcross : xb ⬝ᵥ zb = 1)
    {x : ι → F2} (hx : x ∈ C.C_Z.dual) (h0 : x ⬝ᵥ zb = 0) : x ∈ C.C_X := by
  set K := C.C_Z.dual ⊓ LinearCode.dual (Submodule.span F2 {zb}) with hK
  have hle : C.C_X ≤ K := by
    intro y hy
    refine ⟨C.orth hy, LinearCode.mem_dual.2 fun z hz => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [smul_dotProduct, dotProduct_comm, LinearCode.mem_dual.1 hzb y hy, smul_zero]
  have hlt : K < C.C_Z.dual := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have hxK : xb ∈ K := h ▸ hxb
    have := LinearCode.mem_dual.1 hxK.2 zb (Submodule.mem_span_singleton_self zb)
    rw [dotProduct_comm, hcross] at this
    exact one_ne_zero this
  have h1 := C.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank C.C_Z
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  have heq : C.C_X = K := Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [heq]
  refine ⟨hx, LinearCode.mem_dual.2 fun z hz => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [smul_dotProduct, dotProduct_comm, h0, smul_zero]

end CodeStates

/-! ### Single-patch operators on a pair of patches -/

section Slices

open PatchRegister

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The left slice of a two-patch vector at the right word `r`. -/
def lslice (ψ : (α ⊕ α → F2) → ℂ) (r : α → F2) : (α → F2) → ℂ := fun w => ψ (Sum.elim w r)

/-- The right slice of a two-patch vector at the left word `l`. -/
def rslice (ψ : (α ⊕ α → F2) → ℂ) (l : α → F2) : (α → F2) → ℂ := fun w => ψ (Sum.elim l w)

theorem onL_mulVec (B : Matrix (α → F2) (α → F2) ℂ) (ψ : (α ⊕ α → F2) → ℂ)
    (u : α ⊕ α → F2) :
    (onL B *ᵥ ψ) u = (B *ᵥ lslice ψ (u ∘ Sum.inr)) (u ∘ Sum.inl) := by
  classical
  simp only [Matrix.mulVec, dotProduct, onL, lslice, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v => v ∘ Sum.inl) (fun w => Sum.elim w (u ∘ Sum.inr)) ?_ ?_ ?_ ?_
    ?_
  · intro v _
    exact mem_univ _
  · intro w _
    exact mem_filter.mpr ⟨mem_univ _, by rw [Sum.elim_comp_inr]⟩
  · intro v hv
    have h := (mem_filter.mp hv).2
    funext q
    rcases q with q | q
    · rfl
    · exact congrFun h q
  · intro w _
    exact Sum.elim_comp_inl _ _
  · intro v hv
    have h := (mem_filter.mp hv).2
    have hv' : Sum.elim (v ∘ Sum.inl) (u ∘ Sum.inr) = v := by
      funext q
      rcases q with q | q
      · rfl
      · exact congrFun h q
    rw [hv']

theorem onR_mulVec (B : Matrix (α → F2) (α → F2) ℂ) (ψ : (α ⊕ α → F2) → ℂ)
    (u : α ⊕ α → F2) :
    (onR B *ᵥ ψ) u = (B *ᵥ rslice ψ (u ∘ Sum.inl)) (u ∘ Sum.inr) := by
  classical
  simp only [Matrix.mulVec, dotProduct, onR, rslice, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v => v ∘ Sum.inr) (fun w => Sum.elim (u ∘ Sum.inl) w) ?_ ?_ ?_ ?_
    ?_
  · intro v _
    exact mem_univ _
  · intro w _
    exact mem_filter.mpr ⟨mem_univ _, by rw [Sum.elim_comp_inl]⟩
  · intro v hv
    have h := (mem_filter.mp hv).2
    funext q
    rcases q with q | q
    · exact congrFun h q
    · rfl
  · intro w _
    exact Sum.elim_comp_inr _ _
  · intro v hv
    have h := (mem_filter.mp hv).2
    have hv' : Sum.elim (u ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      funext q
      rcases q with q | q
      · exact congrFun h q
      · rfl
    rw [hv']

theorem lslice_onL (B : Matrix (α → F2) (α → F2) ℂ) (ψ : (α ⊕ α → F2) → ℂ) (r : α → F2) :
    lslice (onL B *ᵥ ψ) r = B *ᵥ lslice ψ r := by
  funext w
  simp only [lslice]
  rw [onL_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem rslice_onR (B : Matrix (α → F2) (α → F2) ℂ) (ψ : (α ⊕ α → F2) → ℂ) (l : α → F2) :
    rslice (onR B *ᵥ ψ) l = B *ᵥ rslice ψ l := by
  funext w
  simp only [rslice]
  rw [onR_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem rslice_onL (B : Matrix (α → F2) (α → F2) ℂ) (ψ : (α ⊕ α → F2) → ℂ) (l : α → F2) :
    rslice (onL B *ᵥ ψ) l = ∑ w, B l w • rslice ψ w := by
  funext v
  simp only [rslice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [onL_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rfl

variable {S1 : StabCode α}

/-- **A two-patch vector is encoded iff all its one-patch slices are.** -/
theorem mem_sumBlock_iff {ψ : (α ⊕ α → F2) → ℂ} :
    ψ ∈ (StabCode.sumBlock S1 S1).codeSpace ↔
      (∀ r, lslice ψ r ∈ S1.codeSpace) ∧ (∀ l, rslice ψ l ∈ S1.codeSpace) := by
  constructor
  · intro hψ
    rw [StabCode.mem_codeSpace] at hψ
    refine ⟨fun r => ?_, fun l => ?_⟩
    · rw [StabCode.mem_codeSpace]
      intro g hg
      have h := hψ _ (StabCode.tensor_mem_sumBlock hg (one_mem S1))
      rw [toMatrix_tensor_one] at h
      rw [← lslice_onL, h]
    · rw [StabCode.mem_codeSpace]
      intro g hg
      have h := hψ _ (StabCode.tensor_mem_sumBlock (one_mem S1) hg)
      rw [toMatrix_one_tensor] at h
      rw [← rslice_onR, h]
  · rintro ⟨hl, hr⟩
    rw [StabCode.mem_codeSpace]
    intro P hP
    obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := StabCode.mem_sumBlock.1 hP
    have eR : onR (Pauli.toMatrix g₂) *ᵥ ψ = ψ := by
      funext u
      rw [onR_mulVec, StabCode.mem_codeSpace.mp (hr _) g₂ h₂]
      simp only [rslice, Sum.elim_comp_inl_inr]
    have eL : onL (Pauli.toMatrix g₁) *ᵥ ψ = ψ := by
      funext u
      rw [onL_mulVec, StabCode.mem_codeSpace.mp (hl _) g₁ h₁]
      simp only [lslice, Sum.elim_comp_inl_inr]
    rw [toMatrix_tensor, ← Matrix.mulVec_mulVec, eR, eL]

/-- **A single-patch operator preserving the code preserves the two-patch code.** -/
theorem onL_mem {B : Matrix (α → F2) (α → F2) ℂ} (hB : ∀ φ ∈ S1.codeSpace, B *ᵥ φ ∈ S1.codeSpace)
    {ψ : (α ⊕ α → F2) → ℂ} (hψ : ψ ∈ (StabCode.sumBlock S1 S1).codeSpace) :
    onL B *ᵥ ψ ∈ (StabCode.sumBlock S1 S1).codeSpace := by
  rw [mem_sumBlock_iff] at hψ ⊢
  refine ⟨fun r => ?_, fun l => ?_⟩
  · rw [lslice_onL]
    exact hB _ (hψ.1 r)
  · rw [rslice_onL]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hψ.2 w)

end Slices

/-! ### Equivalent logical representatives act alike on code states -/

section Equivalent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : CSSCode ι} {ψ : (ι → F2) → ℂ}

theorem ofX_mulVec_eq (hψ : ψ ∈ C.toStabCode.codeSpace) {a b : ι → F2} (hab : a + b ∈ C.C_X) :
    Pauli.toMatrix (Pauli.ofX a) *ᵥ ψ = Pauli.toMatrix (Pauli.ofX b) *ᵥ ψ := by
  funext x
  rw [toMatrix_ofX_mulVec_apply, toMatrix_ofX_mulVec_apply]
  have e : x + a = x + b + (a + b) := by
    rw [add_assoc, ← add_assoc b, add_comm b a, add_assoc, F2.vec_add_self, add_zero]
  rw [e, apply_add_of_mem hψ _ hab]

theorem ofZ_mulVec_eq (hψ : ψ ∈ C.toStabCode.codeSpace) {a b : ι → F2} (hab : a + b ∈ C.C_Z) :
    Pauli.toMatrix (Pauli.ofZ a) *ᵥ ψ = Pauli.toMatrix (Pauli.ofZ b) *ᵥ ψ := by
  funext x
  rw [toMatrix_ofZ_mulVec_apply, toMatrix_ofZ_mulVec_apply]
  by_cases hx : x ∈ C.C_Z.dual
  · have h0 : (a + b) ⬝ᵥ x = 0 := by
      exact LinearCode.mem_dual.1 hx _ hab
    have e : a ⬝ᵥ x = b ⬝ᵥ x := by
      rw [add_dotProduct] at h0
      exact CharTwo.add_eq_zero.mp h0
    rw [e]
  · rw [apply_eq_zero_of_not_mem hψ hx, mul_zero, mul_zero]

end Equivalent

/-! ### The logical Hadamard of one patch: transversal `H` after the transpose -/

section Hadamard

open LatticeSurgery SurfaceDual

variable {m : ℕ}

/-- **The single-patch Hadamard gadget** `H^{⊗ n} P_tr` on one `surfaceCode m` patch: the
transpose `P_tr` (the qubit map `(a, b) ↦ (b, a)`, which exchanges the rough and smooth sides;
physically the patch rotation of Fig. 17.24) followed by the transversal Hadamard. -/
noncomputable def hadT (m : ℕ) : Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ :=
  hperm (trq (r := Fin m) (n := Fin (m + 1)))

theorem hadT_mul_self (m : ℕ) : hadT m * hadT m = 1 := hperm_mul_self trq_involutive

/-- `U P U` for a stabilizer `P` is the transposed, type-exchanged stabilizer `swapPauli P`. -/
theorem hadT_conj {g : Pauli (SurfaceQubit m)} (hg : g ∈ (surfaceCode m).toStabCode) :
    hadT m * Pauli.toMatrix g * hadT m = Pauli.toMatrix (swapPauli g) := by
  have h := CSSCode.mem_toStabCode.1 hg
  have hdot : g.x ⬝ᵥ g.z = 0 := by
    rw [dotProduct_comm]
    exact (surfaceCode m).dotProduct_eq_zero' h.1 h.2.1
  rw [toMatrix_eq_ofX_mul_ofZ _ h.2.2, hadT, hperm_conj_xz trq_involutive hdot,
    toMatrix_eq_ofX_mul_ofZ (swapPauli g) rfl]
  rfl

/-- **The gadget maps the code space of a patch to itself.** -/
theorem hadT_mem {φ : (SurfaceQubit m → F2) → ℂ} (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace) :
    hadT m *ᵥ φ ∈ (surfaceCode m).toStabCode.codeSpace := by
  rw [StabCode.mem_codeSpace] at hφ ⊢
  intro g hg
  have e : Pauli.toMatrix g * hadT m = hadT m * Pauli.toMatrix (swapPauli g) := by
    rw [← hadT_conj hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadT_mul_self, Matrix.one_mul]
  rw [mulVec_mulVec, e, ← mulVec_mulVec, hφ _ (swapPauli_mem _ hg)]

/-- The `X` string on the bottom row of the patch, the transpose of `Z̄` (right column). -/
def xBottom (m : ℕ) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.1 = Fin.last m then 1 else 0) 0

theorem surfaceZLogRight_comp_trq (m : ℕ) :
    surfaceZLogRight m ∘ trq = xBottom m := by
  funext q
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

theorem surfaceZLogLeft_comp_trq (m : ℕ) :
    surfaceZLogLeft m ∘ trq = surfaceXLog m := by
  funext q
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl

/-- The two `Z̄` columns differ by a `Z` stabilizer. -/
theorem zLeft_add_zRight_mem (m : ℕ) :
    surfaceZLogLeft m + surfaceZLogRight m ∈ (surfaceCode m).C_Z := by
  refine CSSCode.mem_C_Z_of_numLogical_one (surfaceCode m) (numLogical_surfaceCode m)
    (surfaceXLog_mem_dual_C_Z m) (surfaceZLogRight_mem_dual_C_X m)
    (surfaceXLog_dotProduct_surfaceZLogRight m)
    (add_mem (surfaceZLogLeft_mem_dual_C_X m) (surfaceZLogRight_mem_dual_C_X m)) ?_
  rw [dotProduct_add, surfaceXLog_dotProduct_surfaceZLogLeft,
    surfaceXLog_dotProduct_surfaceZLogRight]
  rfl

/-- The top and bottom `X̄` rows differ by an `X` stabilizer. -/
theorem xBottom_add_xTop_mem (m : ℕ) : xBottom m + surfaceXLog m ∈ (surfaceCode m).C_X := by
  have h := trq_mem_C_Z (openRepCheck m) (zLeft_add_zRight_mem m)
  have e : (surfaceZLogLeft m + surfaceZLogRight m) ∘ trq = xBottom m + surfaceXLog m := by
    rw [show (surfaceZLogLeft m + surfaceZLogRight m) ∘ trq =
      surfaceZLogLeft m ∘ trq + surfaceZLogRight m ∘ trq from rfl, surfaceZLogLeft_comp_trq,
      surfaceZLogRight_comp_trq]
    exact add_comm _ _
  rw [← e]
  exact h

/-- **The gadget is the logical Hadamard (`X̄ ↦ Z̄`).** On code states, `U X̄ = Z̄ U`. -/
theorem hadT_mulVec_logX {φ : (SurfaceQubit m → F2) → ℂ}
    (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace) :
    hadT m *ᵥ (Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ (hadT m *ᵥ φ) := by
  have hc := hperm_conj_ofZ (trq_involutive (r := Fin m) (n := Fin (m + 1)))
    (surfaceZLogLeft m)
  rw [surfaceZLogLeft_comp_trq] at hc
  have e : hadT m * Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) =
      Pauli.toMatrix (Pauli.ofZ (surfaceZLogLeft m)) * hadT m := by
    rw [← hc, hadT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hperm_mul_self trq_involutive,
      Matrix.one_mul]
  rw [mulVec_mulVec, e, ← mulVec_mulVec]
  exact ofZ_mulVec_eq (hadT_mem hφ) (zLeft_add_zRight_mem m)

/-- **The gadget is the logical Hadamard (`Z̄ ↦ X̄`).** On code states, `U Z̄ = X̄ U`. -/
theorem hadT_mulVec_logZ {φ : (SurfaceQubit m → F2) → ℂ}
    (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace) :
    hadT m *ᵥ (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ φ) =
      Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ (hadT m *ᵥ φ) := by
  have hc := hperm_conj_ofZ (trq_involutive (r := Fin m) (n := Fin (m + 1)))
    (surfaceZLogRight m)
  rw [surfaceZLogRight_comp_trq] at hc
  have e : hadT m * Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) =
      Pauli.toMatrix (Pauli.ofX (xBottom m)) * hadT m := by
    rw [← hc, hadT, Matrix.mul_assoc, Matrix.mul_assoc, hperm_mul_self trq_involutive,
      Matrix.mul_one]
  rw [mulVec_mulVec, e, ← mulVec_mulVec]
  exact ofX_mulVec_eq (hadT_mem hφ) (xBottom_add_xTop_mem m)

end Hadamard

/-! ### Destructive readout of one patch -/

section Readout

open LatticeSurgery

variable {m : ℕ}

/-- **The decoding problem of a destructive `Z`-basis readout** of one `surfaceCode m` patch:
the `Z` checks recomputed from the measured bits, `X` errors (data errors before the readout and
flips of the readout bits), observable the `X̄` class. -/
noncomputable abbrev readProblem (m : ℕ) :=
  (surfaceCode m).xDistProblem (hgpHZ (openRepCheck m) (openRepCheck m))

theorem mem_dual_iff_hgpHZ (v : SurfaceQubit m → F2) :
    v ∈ (surfaceCode m).C_Z.dual ↔ hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ v = 0 := by
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]

theorem readProblem_distGE (m : ℕ) : (readProblem m).DistGE (m + 1) := by
  refine ((surfaceCode m).distGE_xDistProblem_iff ?_ (m + 1)).mpr
    (CSSCode.le_xDistance_iff.mp (by rw [xDistance_surfaceCode]))
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z]

noncomputable instance (m : ℕ) : DecidableRel (readProblem m).adjGraph.Adj :=
  DistProblem.instDecidableRelAdjGraph _

theorem readProblem_degree_le (m : ℕ) (q : SurfaceQubit m) :
    ((readProblem m).adjGraph.neighborFinset q).card ≤ 6 := by
  simpa using (readProblem m).degree_adjGraph_le (r := 4) (c := 2)
    (rowWeightLe_hgpHZ_openRepCheck m) (colWeightLe_hgpHZ_openRepCheck m) q

/-- The logical outcome announced by the readout: `Z̄` on the measured bits after the decoder's
correction. -/
noncomputable def readOutcome (dec : Decoder (readProblem m)) (y : SurfaceQubit m → F2) : F2 :=
  surfaceZLogRight m ⬝ᵥ (y + dec.decode ((readProblem m).H *ᵥ y))

/-- **The readout reads the decoded logical value.** If the readout bits `y`, with the `X` errors
`e` undone, are a word of `C_Z^⊥` and a consistent decoder does not fail on `e`, then every code
state takes the same value at `y + e` as at the representative `â X̄` of the announced
outcome `â`. -/
theorem read_apply {dec : Decoder (readProblem m)} (hdec : dec.IsConsistent)
    {χ : (SurfaceQubit m → F2) → ℂ} (hχ : χ ∈ (surfaceCode m).toStabCode.codeSpace)
    (y e : SurfaceQubit m → F2)
    (hgood : (readProblem m).L *ᵥ (e + dec.decode ((readProblem m).H *ᵥ e)) = 0)
    (hsyn : hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ (y + e) = 0) :
    χ (y + e) = χ (readOutcome dec y • surfaceXLog m) := by
  set H := hgpHZ (openRepCheck m) (openRepCheck m) with hH
  have hHy : (readProblem m).H *ᵥ y = (readProblem m).H *ᵥ e := by
    change H *ᵥ y = H *ᵥ e
    rw [Matrix.mulVec_add] at hsyn
    funext k
    exact CharTwo.add_eq_zero.mp (congrFun hsyn k)
  set ê := dec.decode ((readProblem m).H *ᵥ y) with hê
  have hcons : H *ᵥ ê = H *ᵥ e := by
    rw [hê, hHy]
    exact hdec e
  have hres : e + ê ∈ (surfaceCode m).C_X := by
    rw [← CSSCode.xDistProblem_L_mulVec_eq_zero_iff (surfaceCode m) H, hê, hHy]
    exact hgood
  have e1 : y + e = (y + ê) + (e + ê) := by
    rw [add_assoc, ← add_assoc ê, add_comm ê e, add_assoc, F2.vec_add_self, add_zero]
  rw [e1, apply_add_of_mem hχ _ hres]
  have hv : y + ê ∈ (surfaceCode m).C_Z.dual := by
    rw [mem_dual_iff_hgpHZ, Matrix.mulVec_add, hcons, ← Matrix.mulVec_add]
    exact hsyn
  set a := readOutcome dec y with ha
  have hx : y + ê + a • surfaceXLog m ∈ (surfaceCode m).C_X := by
    refine mem_C_X_of_numLogical_one (surfaceCode m) (numLogical_surfaceCode m)
      (surfaceXLog_mem_dual_C_Z m) (surfaceZLogRight_mem_dual_C_X m)
      (surfaceXLog_dotProduct_surfaceZLogRight m)
      (add_mem hv (Submodule.smul_mem _ _ (surfaceXLog_mem_dual_C_Z m))) ?_
    rw [add_dotProduct, smul_dotProduct, surfaceXLog_dotProduct_surfaceZLogRight, smul_eq_mul,
      mul_one, dotProduct_comm, ha, readOutcome, ← hê]
    exact CharTwo.add_self_eq_zero _
  have e2 : y + ê = a • surfaceXLog m + (y + ê + a • surfaceXLog m) := by
    rw [add_comm (y + ê), ← add_assoc, F2.vec_add_self, zero_add]
  rw [e2, apply_add_of_mem hχ _ hx]

theorem vecMulVec_single_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ → ℂ) (y : κ)
    (χ : κ → ℂ) : vecMulVec a (Pi.single y 1) *ᵥ χ = χ y • a := by
  funext w
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single y]
  · simp [mul_comm]
  · intro b _ hb
    simp [hb]
  · simp

end Readout

end SurfaceUniversal

/-! ### The readout as a `Step` -/

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector ZFrame SurfaceUniversal PatchRegister

variable {Ω V : Type*} [Fintype V] [DecidableEq V] {S : Submodule ℂ (V → ℂ)}

/-- Pre-compose a `Step` with a code-preserving unitary `U`. -/
def Step.after (U : Matrix V V ℂ) (hU : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) : Step Ω V S where
  op ω := g.op ω * U
  ideal ω := g.ideal ω * U
  fails := g.fails
  needs := g.needs
  law ω hf hn := by
    obtain ⟨κ, h⟩ := g.law ω hf hn
    exact ⟨κ, fun ψ hψ => by rw [← mulVec_mulVec, ← mulVec_mulVec, h _ (hU ψ hψ)]⟩
  maps ω ψ hψ := by
    rw [← mulVec_mulVec]
    exact g.maps ω _ (hU ψ hψ)

@[simp] theorem Step.after_fails (U : Matrix V V ℂ) (hU : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) :
    (g.after U hU).fails = g.fails := rfl

@[simp] theorem Step.after_needs (U : Matrix V V ℂ) (hU : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) :
    (g.after U hU).needs = g.needs := rfl

@[simp] theorem Step.after_ideal (U : Matrix V V ℂ) (hU : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) :
    (g.after U hU).ideal = fun ω => g.ideal ω * U := rfl

variable {m T : ℕ} {Ω : Type*}

/-- **The logical Hadamard as a `Step`** on two `surfaceCode m` patches: the gadget
`U = H^{⊗ n} P_tr` on the left patch, followed by `T + 1` rounds of noisy memory of both patches
with `X` and `Z` faults (data errors before each round, report flips) and the two spacetime
decoders of `memoryStepXZ`. A faulty Hadamard gate is a perfect one followed by a Pauli error,
which is a data error of the first memory round. Ideal operation: `U` on the left patch, the
logical Hadamard (`hadT_mulVec_logX`, `hadT_mulVec_logZ`). -/
noncomputable def hadamardStep (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) :
    Step Ω (Early.Word m) (incoming m).codeSpace :=
  (memoryStepXZ dec decZ loc zloc o xo w wx).after (onL (hadT m))
    fun _ hψ => onL_mem (fun _ hφ => hadT_mem hφ) hψ

/-- **Destructive readout of the left patch and delivery of a new patch state, as a `Step`.**
On run `ω` the left patch suffers the `X` errors `e` on the faulty qubits `loc ω` (data errors
before the readout and flips of the readout bits), every qubit is measured in the `Z` basis with
outcome word `y ω`, and the patch is replaced by the state `out ω` delivered by a source (e.g.
a magic-state factory): the Kraus operator is `|out⟩⟨y| X^e` on the left patch. The decoder
computes the logical outcome `â = readOutcome dec y` from the bits. Ideal operation:
`|φ⟩⟨â X̄|` on the left patch (on code states, `⟨â X̄|` is a nonzero multiple of the bra of the
encoded basis state `|â⟩`), i.e. the logical `Z̄` measurement with outcome `â` followed by the
preparation of `φ`. It fails when the decoder fails on `e`; it needs the delivered state to be
`φ` up to a scalar. -/
noncomputable def readStep (dec : Decoder (readProblem m)) (hdec : dec.IsConsistent)
    (φ : (SurfaceQubit m → F2) → ℂ) (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace)
    (loc : Ω → Finset (SurfaceQubit m)) (y : Ω → SurfaceQubit m → F2)
    (out : Ω → (SurfaceQubit m → F2) → ℂ) : Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := onL (vecMulVec (out ω) (Pi.single (y ω) 1) *
    Pauli.toMatrix (Pauli.ofX (F2.indicator (loc ω))))
  ideal ω := onL (vecMulVec φ (Pi.single (readOutcome dec (y ω) • surfaceXLog m) 1))
  fails ω := (readProblem m).L *ᵥ (F2.indicator (loc ω) +
    dec.decode ((readProblem m).H *ᵥ F2.indicator (loc ω))) ≠ 0
  needs ω := ∃ κ : ℂ, out ω = κ • φ
  law ω hf hn := by
    obtain ⟨κ, hκ⟩ := hn
    have hgood := not_not.mp hf
    set e := F2.indicator (loc ω)
    refine ⟨if hgpHZ (openRepCheck m) (openRepCheck m) *ᵥ (y ω + e) = 0 then κ else 0,
      fun ψ hψ => ?_⟩
    funext u
    have hχ := (mem_sumBlock_iff.1 hψ).1 (u ∘ Sum.inr)
    rw [Pi.smul_apply, onL_mulVec, onL_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_single_mulVec,
      vecMulVec_single_mulVec, toMatrix_ofX_mulVec_apply, hκ]
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs with hs
    · rw [read_apply hdec hχ (y ω) e hgood hs]
      ring
    · have h0 : lslice ψ (u ∘ Sum.inr) (y ω + e) = 0 :=
        apply_eq_zero_of_not_mem hχ (fun h => hs ((mem_dual_iff_hgpHZ _).1 h))
      rw [h0]
      ring
  maps ω ψ hψ := by
    refine onL_mem (fun χ _ => ?_) hψ
    rw [vecMulVec_single_mulVec]
    exact Submodule.smul_mem _ _ hφ

variable {Loc : Type*} {path : Ω → Finset Loc}

/-- **The readout is witnessed**: with a cluster-halving (e.g. minimum-weight) decoder, it fails
with weight `clusterBound |SurfaceQubit m| 6 (m + 1) p`. -/
theorem witnessed_readStep (dec : Decoder (readProblem m)) (hdec : dec.IsClusterHalving)
    (φ : (SurfaceQubit m → F2) → ℂ) (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace)
    (emb : SurfaceQubit m ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 6 * Real.sqrt p < 1)
    (loc : Ω → Finset (SurfaceQubit m)) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (y : Ω → SurfaceQubit m → F2) (out : Ω → (SurfaceQubit m → F2) → ℂ) :
    Witnessed path (fun _ => p) (univ.map emb) (readStep dec hdec.1 φ hφ loc y out).fails
      (clusterBound (Fintype.card (SurfaceQubit m)) 6 (m + 1) p) := by
  classical
  exact witnessed_decoder (readProblem m) hdec (readProblem_degree_le m) (by norm_num)
    (readProblem_distGE m) (by omega) emb hp (by exact_mod_cast hr) loc hloc

/-- The minimum-weight decoder of the readout is consistent. -/
theorem readProblem_minWeight_consistent (m : ℕ) :
    (readProblem m).minWeightDecoder.IsConsistent :=
  (DistProblem.isMinWeight_minWeightDecoder _).1

/-- The number of physical qubits of a distance-`(m + 1)` surface patch. -/
theorem card_surfaceQubit (m : ℕ) : Fintype.card (SurfaceQubit m) = (m + 1) ^ 2 + m ^ 2 := by
  simp [SurfaceQubit, Fintype.card_sum, Fintype.card_prod, sq]

end SurfaceComputation
