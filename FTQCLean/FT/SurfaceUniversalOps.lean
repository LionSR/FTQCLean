/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRoughStep

/-!
# Single-patch gadgets on the surface-code register: Hadamard, readout and magic delivery

`FTQCLean.FT.SurfaceRegister` and `FTQCLean.FT.SurfaceRoughStep` prove the threshold theorem
for programs of smooth and rough merges-with-split and memory steps on a register of
`surfaceCode m` patches (`surgery_threshold_xx`). Single-qubit gates and magic-state injection
entered only as arbitrary witnessed gadgets. This file adds them as witnessed `Step`s of the
register and proves one threshold theorem for the resulting universal operation set.

## Main results

* `SurfaceUniversal.mem_sumBlock_iff`, `SurfaceUniversal.onL_mem`: a two-patch vector is encoded
  iff all its one-patch slices are; a single-patch operator that preserves the patch code
  preserves the two-patch code.
* `SurfaceUniversal.hadT`, `hadT_mem`, **`hadT_mulVec_logX`, `hadT_mulVec_logZ`**: the gadget
  `U = H^{⊗ n} P_tr` (transversal Hadamard after the transpose `(a, b) ↦ (b, a)` of the patch)
  maps the code of one `surfaceCode m` patch to itself and is the logical Hadamard
  (`U X̄ = Z̄ U`, `U Z̄ = X̄ U` on code states). `FTQCLean.FT.SurfaceUniversalLogic` shows
  `U |ā⟩ = |+̄_a⟩` exactly.
* `SurfaceUniversal.read_apply`: a destructive `Z`-basis readout of a patch with `X` errors,
  decoded by a consistent decoder that does not fail, reads every code state at the
  representative `â X̄` of the announced logical outcome `â` (`readOutcome`).
* `SurfaceComputation.hadamardStep`: the logical Hadamard as a `Step`: `U` on one patch, then
  noisy memory of the pair with `X` and `Z` faults (`memoryStepXZ`; a faulty Hadamard gate is a
  perfect one followed by a data error of the first memory round). Ideal operation `U`.
* **`SurfaceComputation.readStep`**, `witnessed_readStep`: destructive logical `Z̄` readout of a
  patch with `X` errors and readout flips, followed by the delivery of a new patch state `out`
  (e.g. a magic state): Kraus operator `|out⟩⟨y| X^e`; ideal operation `|φ⟩⟨â X̄|` (the logical
  measurement with the decoded outcome followed by the preparation of `φ`); it fails when the
  readout decoder fails (cluster witness, distance `m + 1`, degree `≤ 6`) and needs the
  delivered state to be `φ`.
* `SurfaceComputation.Step.after`, `Step.ite`, `PairStep.ite`: gadgets preceded by a
  code-preserving operation, and conditional gadgets (feed-forward on earlier outcomes).
* `SurfaceComputation.HadOp`, `ReadOp`, `BasicOp`, `CondOp`, **`SurgeryOpU`**: the operations of
  a universal computation: smooth and rough merges-with-split, memory, logical Hadamards,
  readouts with delivery of a factory state (`ReadOp.deliver`: a good factory slot delivers the
  intended state), and conditional versions of these. `SurgeryOpU.witnessed`: each is witnessed
  with `uniformBound (2 c) Δ p d`.
* **`SurfaceComputation.universal_surgery_threshold`**: §17.3.5 for universal programs: there
  are `a`, `b` such that for every `N`, `ε` some distance `d` and factory level `r`, both
  `O(log (N / ε))`, make every program of `≤ cG N` operations of `SurgeryOpU` on any `n`-patch
  register, with `≤ N` delivered states from level-`r` 15-to-1 factory slots, fail to implement
  the composite ideal operation selected by its record with probability `≤ ε`. Every gadget
  witness is proved.

`FTQCLean.FT.SurfaceUniversalLogic` shows that the ideal operations realize the logical
Hadamard exactly and the `S` and `T` gates (with the conditional `S` correction) up to a Pauli
frame, and that the rough merge measures `X̄ X̄`; with the lattice-surgery `CNOT` this is a
universal set (`SurfaceUniversality.surfaceGadgets_universal`).

## Model and restrictions

Phenomenological noise, as in `surgery_threshold_xx`. The transpose `P_tr` in the Hadamard
gadget stands for the patch rotation of Fig. 17.24: it is applied as a relabelling of the
qubits of the patch, not as the noisy lattice-surgery rounds of the rotation (whose Hilbert law
with Pauli faults is `PatchRotation.noisy_rotation_allL`, in the region model, and whose
decoding problems are witnessed in `FTQCLean.FT.RotationTransitions`). The meaning of a good
factory slot (the delivered patch is the encoded magic state) is the field `ReadOp.deliver`;
the factories' classical analysis is `IsFactorySlot`. Fresh stabilizer ancillas (`|0̄⟩`,
`|+̄⟩`) are inputs of the register or delivered states; their fault-tolerant preparation is not
modelled. Composing the three-patch `CNOT` gadget from register operations is not done here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.4 ("Hadamard and Lattice Surgery", "Magic State Injection", Protocol 17.7), §17.3.5.
-/

open Finset Matrix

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

/-! ### The single-patch gadgets as `Step`s -/

namespace SurfaceComputation.Step

variable {Ω V : Type*} [Fintype V] [DecidableEq V] {S : Submodule ℂ (V → ℂ)}

/-- **A gadget preceded by a code-preserving operation** `U` (applied first). -/
def after (U : Matrix V V ℂ) (hU : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) : Step Ω V S where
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

@[simp] theorem after_fails (U : Matrix V V ℂ) (hU : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) :
    (g.after U hU).fails = g.fails := rfl

@[simp] theorem after_needs (U : Matrix V V ℂ) (hU : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S) :
    (g.after U hU).needs = g.needs := rfl

@[simp] theorem after_ideal (U : Matrix V V ℂ) (hU : ∀ ψ ∈ S, U *ᵥ ψ ∈ S) (g : Step Ω V S)
    (ω : Ω) : (g.after U hU).ideal ω = g.ideal ω * U := rfl

end SurfaceComputation.Step

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Noise LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector ZFrame SurfaceUniversal PatchRegister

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

theorem hadamardStep_ideal (dec : Decoder (memProblem m T)) (decZ : Decoder (memZProblem m T))
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω) :
    (hadamardStep dec decZ loc zloc o xo w wx).ideal ω = onL (hadT m) := by
  simp [hadamardStep, memoryStepXZ]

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

theorem readStep_ideal (dec : Decoder (readProblem m)) (hdec : dec.IsConsistent)
    (φ : (SurfaceQubit m → F2) → ℂ) (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace)
    (loc : Ω → Finset (SurfaceQubit m)) (y : Ω → SurfaceQubit m → F2)
    (out : Ω → (SurfaceQubit m → F2) → ℂ) (ω : Ω) :
    (readStep dec hdec φ hφ loc y out).ideal ω =
      onL (vecMulVec φ (Pi.single (readOutcome dec (y ω) • surfaceXLog m) 1)) := rfl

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

/-! ### Conditional gadgets -/

namespace Step

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Submodule ℂ (V → ℂ)}

/-- **A conditional gadget**: run `g₁` on the runs where `c` holds (e.g. an earlier outcome
asks for a correction), `g₂` otherwise. -/
def ite (c : Ω → Prop) [DecidablePred c] (g₁ g₂ : Step Ω V S) : Step Ω V S where
  op ω := if c ω then g₁.op ω else g₂.op ω
  ideal ω := if c ω then g₁.ideal ω else g₂.ideal ω
  fails ω := if c ω then g₁.fails ω else g₂.fails ω
  needs ω := if c ω then g₁.needs ω else g₂.needs ω
  law ω hf hn := by
    by_cases h : c ω
    · simp only [h, ↓reduceIte] at hf hn ⊢
      exact g₁.law ω hf hn
    · simp only [h, ↓reduceIte] at hf hn ⊢
      exact g₂.law ω hf hn
  maps ω ψ hψ := by
    by_cases h : c ω
    · simp only [h, ↓reduceIte]
      exact g₁.maps ω ψ hψ
    · simp only [h, ↓reduceIte]
      exact g₂.maps ω ψ hψ

end Step

/-- A conditional gadget on a pair of patches: both branches act on the same pair. -/
def PairStep.ite {n m : ℕ} (c : Ω → Prop) [DecidablePred c] (g₁ g₂ : PairStep Ω n m) :
    PairStep Ω n m :=
  ⟨g₁.i, g₁.j, g₁.ne, Step.ite c g₁.step g₂.step⟩

/-! ### The universal operations of the register -/

/-- **A logical Hadamard on the patch `i` of the register**, with noisy memory of the pair
`(i, j)` after it (the data of a `MemOp`). -/
structure HadOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) where
  /-- The memory rounds after the transversal Hadamard, on the pair `(i, j)`. -/
  mem : MemOp Ω Loc n d path

/-- **A destructive logical `Z̄` readout of the patch `i` followed by the delivery of a new
patch state** (e.g. a magic state from the slot `k` of a factory). `deliver` is the meaning of a
good slot: when the slot `k` is good, the delivered state is `φ` up to a scalar. -/
structure ReadOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) {nT : ℕ}
    (slot : Fin nT → Ω → Distillation.Outcome) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  emb : SurfaceQubit (d - 1) ↪ Loc
  loc : Ω → Finset (SurfaceQubit (d - 1))
  hloc : ∀ ω, (loc ω).map emb ⊆ path ω
  y : Ω → SurfaceQubit (d - 1) → F2
  φ : (SurfaceQubit (d - 1) → F2) → ℂ
  hφ : φ ∈ (surfaceCode (d - 1)).toStabCode.codeSpace
  out : Ω → (SurfaceQubit (d - 1) → F2) → ℂ
  k : Fin nT
  deliver : ∀ ω, slot k ω = .good → ∃ κ : ℂ, out ω = κ • φ

variable {Loc : Type*} {path : Ω → Finset Loc} {n d nT : ℕ}
  {slot : Fin nT → Ω → Distillation.Outcome}

/-- `ReadOp` is inhabited whenever the delivery is perfect: its hypothesis `deliver` is
satisfiable. -/
def ReadOp.perfect (i j : Fin n) (ne : i ≠ j) (emb : SurfaceQubit (d - 1) ↪ Loc)
    (loc : Ω → Finset (SurfaceQubit (d - 1))) (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (y : Ω → SurfaceQubit (d - 1) → F2) (φ : (SurfaceQubit (d - 1) → F2) → ℂ)
    (hφ : φ ∈ (surfaceCode (d - 1)).toStabCode.codeSpace) (k : Fin nT) :
    ReadOp Ω Loc n d path slot :=
  ⟨i, j, ne, emb, loc, hloc, y, φ, hφ, fun _ => φ, k, fun _ _ => ⟨1, (one_smul ℂ φ).symm⟩⟩

/-- A basic operation of the register: a smooth or rough merge-and-split or memory
(`SurgeryOpXX`), a logical Hadamard, or a readout with delivery. -/
abbrev BasicOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc)
    (slot : Fin nT → Ω → Distillation.Outcome) :=
  SurgeryOpXX Ω Loc n d path ⊕ HadOp Ω Loc n d path ⊕ ReadOp Ω Loc n d path slot

theorem readProblem_minWeight_consistent (m : ℕ) :
    (readProblem m).minWeightDecoder.IsConsistent :=
  (DistProblem.isMinWeight_minWeightDecoder _).1

open scoped Classical in
/-- The gadget of a basic operation (minimum-weight decoders). -/
noncomputable def BasicOp.toPairStep : BasicOp Ω Loc n d path slot → PairStep Ω n (d - 1)
  | .inl g => g.toPairStep
  | .inr (.inl g) => ⟨g.mem.i, g.mem.j, g.mem.ne, hadamardStep (memProblem _ _).minWeightDecoder
      (memZProblem _ _).minWeightDecoder g.mem.loc g.mem.zloc g.mem.o g.mem.xo g.mem.w g.mem.wx⟩
  | .inr (.inr g) => ⟨g.i, g.j, g.ne, readStep (readProblem _).minWeightDecoder
      (readProblem_minWeight_consistent _) g.φ g.hφ g.loc g.y g.out⟩

open scoped Classical in
/-- The locations of a basic operation. -/
noncomputable def BasicOp.region : BasicOp Ω Loc n d path slot → Finset Loc
  | .inl g => g.region
  | .inr (.inl g) => univ.map g.mem.emb ∪ univ.map g.mem.embZ
  | .inr (.inr g) => univ.map g.emb

theorem card_surfaceQubit (m : ℕ) : Fintype.card (SurfaceQubit m) = (m + 1) ^ 2 + m ^ 2 := by
  simp [SurfaceQubit, Fintype.card_sum, Fintype.card_prod, sq]

theorem uniformBound_mono_c {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') {Δ : ℕ} (hΔ : 1 ≤ Δ) {p : ℝ}
    {d : ℕ} (hd : 1 ≤ d) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    uniformBound c Δ p d ≤ uniformBound c' Δ p d :=
  clusterBound_mono (by positivity) (by gcongr) hΔ le_rfl hd le_rfl hr

open scoped Classical in
/-- **Every basic operation at distance `d` is witnessed with the uniform bound** (`Δ ≥ 10`,
`c ≥ 36`). -/
theorem BasicOp.witnessed (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 36 ≤ c) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (g : BasicOp Ω Loc n d path slot) :
    Witnessed path (fun _ => p) g.region g.toPairStep.step.fails (uniformBound c Δ p d) := by
  rcases g with g | g | g
  · exact SurgeryOpXX.witnessed hd hΔ hc hp hr g
  · exact witnessed_memoryStepXZ_uniform hd _
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving _
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving g.mem.emb g.mem.embZ hΔ
      (by linarith) hp hr g.mem.loc g.mem.hloc g.mem.zloc g.mem.hzloc g.mem.o g.mem.xo
      g.mem.w g.mem.wx
  · have h := witnessed_readStep (path := path) (readProblem _).minWeightDecoder
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving g.φ g.hφ g.emb hp
      (rate_le_of_le (by omega : 6 ≤ Δ) hr) g.loc g.hloc g.y g.out
    refine h.mono subset_rfl (fun _ h => h) ?_
    refine clusterBound_mono (by positivity) ?_ (by norm_num) (by omega) hd (by omega) hr
    rw [card_surfaceQubit, Nat.sub_add_cancel hd]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hsub : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
    have hsub0 : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_le_mul hsub hsub hsub0 (by linarith), pow_le_pow_left₀ (by linarith) hd1 3]

/-- **A conditional operation**: `a` on the runs where `c` holds, `b` otherwise, on the same
pair of patches (e.g. the logical `S` correction of a `T` injection, applied when the outcome
of the injection asks for it). -/
structure CondOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc)
    (slot : Fin nT → Ω → Distillation.Outcome) where
  c : Ω → Prop
  dec : DecidablePred c
  a : BasicOp Ω Loc n d path slot
  b : BasicOp Ω Loc n d path slot
  hi : a.toPairStep.i = b.toPairStep.i
  hj : a.toPairStep.j = b.toPairStep.j

/-- **The operations of a universal surface-code computation**: basic operations and
conditional ones. -/
abbrev SurgeryOpU (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc)
    (slot : Fin nT → Ω → Distillation.Outcome) :=
  BasicOp Ω Loc n d path slot ⊕ CondOp Ω Loc n d path slot

/-- The gadget of an operation. -/
noncomputable def SurgeryOpU.toPairStep : SurgeryOpU Ω Loc n d path slot → PairStep Ω n (d - 1)
  | .inl g => g.toPairStep
  | .inr g => @PairStep.ite _ _ _ g.c g.dec g.a.toPairStep g.b.toPairStep

/-- The locations of an operation. -/
noncomputable def SurgeryOpU.region [DecidableEq Loc] :
    SurgeryOpU Ω Loc n d path slot → Finset Loc
  | .inl g => g.region
  | .inr g => g.a.region ∪ g.b.region

/-- **Every operation is witnessed with the uniform bound for `2 c`.** -/
theorem SurgeryOpU.witnessed [DecidableEq Loc] (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ}
    (hc : 36 ≤ c) {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (g : SurgeryOpU Ω Loc n d path slot) :
    Witnessed path (fun _ => p) g.region g.toPairStep.step.fails
      (uniformBound (2 * c) Δ p d) := by
  rcases g with g | g
  · exact (BasicOp.witnessed hd hΔ hc hp hr g).mono subset_rfl (fun _ h => h)
      (uniformBound_mono_c (by linarith) (by linarith) (by omega) hd hr)
  · have h := (BasicOp.witnessed hd hΔ hc hp hr g.a).or (fun _ => hp)
      (BasicOp.witnessed hd hΔ hc hp hr g.b)
    refine h.mono subset_rfl (fun ω hω => ?_) ?_
    · simp only [SurgeryOpU.toPairStep, PairStep.ite, Step.ite] at hω
      split_ifs at hω
      · exact Or.inl hω
      · exact Or.inr hω
    · rw [uniformBound, uniformBound, ← two_mul, two_mul_clusterBound, mul_assoc]

/-- The prerequisites of the operations hold when every slot is good. -/
theorem SurgeryOpU.needs_of_good (g : SurgeryOpU Ω Loc n d path slot) (ω : Ω)
    (hgood : ∀ j, slot j ω = .good) : g.toPairStep.step.needs ω := by
  have basic : ∀ b : BasicOp Ω Loc n d path slot, b.toPairStep.step.needs ω := by
    intro b
    rcases b with (b | b | b) | b | b
    · trivial
    · trivial
    · trivial
    · trivial
    · exact b.deliver ω (hgood b.k)
  rcases g with g | g
  · exact basic g
  · simp only [SurgeryOpU.toPairStep, PairStep.ite, Step.ite]
    split_ifs
    · exact basic g.a
    · exact basic g.b

open scoped Classical in
/-- **§17.3.5 for universal surface-code computations on a many-patch register.**
Under local stochastic noise of rate `p` below the cluster threshold, there are constants `a`,
`b` such that for every size `N` and target `ε` there are a code distance `d` and a factory
level `r`, both `O(log (N / ε))`, such that every program of at most `cG N` operations on an
`n`-patch register (any `n`) — smooth (`Z̄ Z̄`) and rough (`X̄ X̄`) merges-with-split, noisy
memory, logical Hadamards, destructive logical readouts with delivery of a new patch state,
and conditional versions of these — with at most `N` delivered states taken from level-`r`
15-to-1 factory slots, fails to implement the composite ideal operation selected by its record
on the register code with probability at most `ε`. Every gadget witness is proved; the only
assumption on a delivery is its meaning (`ReadOp.deliver`: a good slot delivers the intended
state). -/
theorem universal_surgery_threshold {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 36 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n nT : ℕ) (slotRegion : Fin nT → Finset Loc)
            (slot : Fin nT → Ω → Distillation.Outcome)
            (prog : List (SurgeryOpU Ω Loc n d path slot)),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀
            (cR * uniformBound (2 * c) Δ p d) r (slotRegion j) (slot j)) →
          ∑ ω with RunWrong ((prog.map SurgeryOpU.toPairStep).map PairStep.lift) ω,
            μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := register_threshold (Δ := Δ) (c := 2 * c) (cG := cG) (cR := cR) (ε₀ := ε₀)
    (by omega) (by linarith) hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hall⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n nT slotRegion slot prog hG hT hslot
  refine hall path μ hμ noise n (d - 1) (prog.map SurgeryOpU.toPairStep)
    (fun k => (prog.get (Fin.cast (List.length_map _) k)).region) nT slotRegion slot
    (fun g hg ω hω => ?_) (by simpa using hG) hT (fun k => ?_) hslot
  · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
    exact g'.needs_of_good ω hω
  · have := SurgeryOpU.witnessed hd hΔ hc hp.le hr (prog.get (Fin.cast (List.length_map _) k))
    simpa using this

end SurfaceComputation
