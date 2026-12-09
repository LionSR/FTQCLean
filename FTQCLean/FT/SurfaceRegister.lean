/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSplitStep

/-!
# Lattice surgery on a register of many surface-code patches

The gadgets of `FTQCLean.FT.SurfaceComputation` act on two patches (`α ⊕ α`). A computation of
§17.3 uses many patches; this file composes two-patch gadgets acting on arbitrary pairs of an
`n`-patch register and proves the threshold theorem for such programs.

## Main results

* `PatchRegister.lift`, `lift_mulVec`, `lift_mulVec_lift`: an operator on the patches `i ≠ j`
  lifted to the register `Fin n × α`, as identity on the other patches; `slice`, `ext_slice`,
  `slice_lift`: register states are determined by their two-patch slices, on which a lifted
  operator acts as the original one.
* `PatchRegister.onPatch`, `onPatch_lift_comm`, `onPatch_left`, `onPatch_right`: single-patch
  operators commute with gadgets on other patches and are the `⊗ 1` / `1 ⊗` factors on theirs.
* `PatchRegister.regCode`, `slice_mem`, `regCode_ne_bot`: the register code (every patch
  encoded in `S1`) is nonzero (it contains the product of encoded patches), and its slices are
  in the code of `StabCode.sumBlock S1 S1`.
* **`PatchRegister.liftStep`**: every two-patch `SurfaceComputation.Step` lifts to a `Step` on
  the register code with the same failure event and prerequisite.
* `SurfaceComputation.register_prob_runWrong_le`, `register_threshold`: the run and threshold
  theorems for programs of two-patch gadgets on any pairs of patches.
* **`SurfaceComputation.surgery_threshold`**: for programs of merges-with-split
  (`mergeSplitStep`) and two-patch memory steps (`memoryStepXZ`), with `X` and `Z` faults and
  minimum-weight decoders, the threshold holds with every gadget witness proved: a distance
  `d = O(log (N / ε))` makes any program of `≤ cG N` such operations on any register fail with
  probability `≤ ε`.

## Model and restrictions

The register is a tensor product of `n` copies of the patch; gadgets act on ordered pairs of
distinct patches and are composed sequentially (`SurfaceComputation.RunWrong`). Single-qubit
gates, magic-state injection and the rough merge are not included in `SurgeryOp` (they enter
`register_threshold` as arbitrary witnessed two-patch gadgets); the patch rotation and
unequal-size (growth) merges are not modelled.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3–§17.3.5.
-/

open Finset Matrix

namespace PatchRegister

variable {n : ℕ} {α : Type}

/-- Words of a register of `n` patches with qubits `α` each. -/
abbrev Reg (n : ℕ) (α : Type) := Fin n × α → F2

/-- The qubits of the patches `i` (left) and `j` (right) inside the register. -/
def pe (i j : Fin n) : α ⊕ α → Fin n × α := Sum.elim (fun q => (i, q)) (fun q => (j, q))

/-- The restriction of a register word to the patches `i`, `j`. -/
def pick (i j : Fin n) (x : Reg n α) : α ⊕ α → F2 := x ∘ pe i j

/-- The register word `x` with the patches `i`, `j` replaced by `v`. -/
def glue (i j : Fin n) (x : Reg n α) (v : α ⊕ α → F2) : Reg n α :=
  fun k => if k.1 = i then v (.inl k.2) else if k.1 = j then v (.inr k.2) else x k

/-- Two register words agree outside the patches `i`, `j`. -/
def Off (i j : Fin n) (x y : Reg n α) : Prop :=
  ∀ k : Fin n × α, k.1 ≠ i → k.1 ≠ j → x k = y k

variable {i j : Fin n}

theorem pick_glue (hij : i ≠ j) (x : Reg n α) (v : α ⊕ α → F2) :
    pick i j (glue i j x v) = v := by
  funext q
  rcases q with q | q
  · simp [pick, pe, glue]
  · simp [pick, pe, glue, Ne.symm hij]

theorem glue_pick (x : Reg n α) : glue i j x (pick i j x) = x := by
  funext ⟨a, q⟩
  by_cases hi : a = i
  · subst hi
    simp [glue, pick, pe]
  · by_cases hj : a = j
    · subst hj
      simp [glue, pick, pe, hi]
    · simp [glue, hi, hj]

theorem glue_glue (x : Reg n α) (v w : α ⊕ α → F2) :
    glue i j (glue i j x v) w = glue i j x w := by
  funext k
  by_cases hi : k.1 = i
  · simp [glue, hi]
  · by_cases hj : k.1 = j <;> simp [glue, hi, hj]

theorem off_glue (x : Reg n α) (v : α ⊕ α → F2) : Off i j x (glue i j x v) := by
  intro k hi hj
  simp [glue, hi, hj]

theorem glue_of_off {x y : Reg n α} (h : Off i j x y) : glue i j x (pick i j y) = y := by
  funext ⟨a, q⟩
  by_cases hi : a = i
  · subst hi
    simp [glue, pick, pe]
  · by_cases hj : a = j
    · subst hj
      simp [glue, pick, pe, hi]
    · simp [glue, hi, hj, h (a, q) hi hj]

variable [Fintype α] [DecidableEq α]

open scoped Classical in
/-- **A two-patch operator acting on the patches `i`, `j` of the register** (the identity on the
other patches). -/
noncomputable def lift (i j : Fin n) (A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ) :
    Matrix (Reg n α) (Reg n α) ℂ :=
  fun x y => A (pick i j x) (pick i j y) * if Off i j x y then 1 else 0

/-- The two-patch slice of a register vector at the word `x` (outside the patches `i`, `j`). -/
def slice (i j : Fin n) (x : Reg n α) (Ψ : Reg n α → ℂ) : (α ⊕ α → F2) → ℂ :=
  fun v => Ψ (glue i j x v)

/-- **A lifted operator acts slice by slice**: its value at `x` is the two-patch operator applied
to the slice of `x`. -/
theorem lift_mulVec (hij : i ≠ j) (A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ)
    (Ψ : Reg n α → ℂ) (x : Reg n α) :
    (lift i j A *ᵥ Ψ) x = (A *ᵥ slice i j x Ψ) (pick i j x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, lift, slice, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => pick i j y) (fun v => glue i j x v) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact mem_univ _
  · intro v _
    exact mem_filter.mpr ⟨mem_univ _, off_glue x v⟩
  · intro y hy
    exact glue_of_off (mem_filter.mp hy).2
  · intro v _
    exact pick_glue hij x v
  · intro y hy
    rw [glue_of_off (mem_filter.mp hy).2]

theorem slice_lift (hij : i ≠ j) (A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ)
    (Ψ : Reg n α → ℂ) (x : Reg n α) :
    slice i j x (lift i j A *ᵥ Ψ) = A *ᵥ slice i j x Ψ := by
  funext v
  change (lift i j A *ᵥ Ψ) (glue i j x v) = _
  have hs : slice i j (glue i j x v) Ψ = slice i j x Ψ := by
    funext w
    simp only [slice, glue_glue]
  rw [lift_mulVec hij, pick_glue hij, hs]

omit [Fintype α] [DecidableEq α] in
/-- Register vectors are determined by their slices. -/
theorem ext_slice {Ψ Φ : Reg n α → ℂ} (h : ∀ x, slice i j x Ψ = slice i j x Φ) : Ψ = Φ := by
  funext x
  have := congrFun (h x) (pick i j x)
  simpa [slice, glue_pick] using this

theorem lift_mulVec_lift (hij : i ≠ j) (A B : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ)
    (Ψ : Reg n α → ℂ) : lift i j A *ᵥ (lift i j B *ᵥ Ψ) = lift i j (A * B) *ᵥ Ψ :=
  ext_slice fun x => by
    rw [slice_lift hij, slice_lift hij, slice_lift hij, Matrix.mulVec_mulVec]

/-! ### Single-patch operators -/

/-- The register word `x` with patch `k` replaced by `w`. -/
def setP (k : Fin n) (x : Reg n α) (w : α → F2) : Reg n α :=
  fun l => if l.1 = k then w l.2 else x l

/-- The restriction of a register word to patch `k`. -/
def getP (k : Fin n) (x : Reg n α) : α → F2 := fun q => x (k, q)

/-- Two register words agree outside patch `k`. -/
def OffP (k : Fin n) (x y : Reg n α) : Prop := ∀ l : Fin n × α, l.1 ≠ k → x l = y l

open scoped Classical in
/-- **A single-patch operator acting on patch `k`** of the register. -/
noncomputable def onPatch (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ) :
    Matrix (Reg n α) (Reg n α) ℂ :=
  fun x y => B (getP k x) (getP k y) * if OffP k x y then 1 else 0

section SetGet

omit [Fintype α] [DecidableEq α]

variable {k : Fin n}

theorem getP_setP (x : Reg n α) (w : α → F2) : getP k (setP k x w) = w := by
  funext q
  simp [getP, setP]

theorem off_setP (x : Reg n α) (w : α → F2) : OffP k x (setP k x w) := by
  intro l hl
  simp [setP, hl]

theorem setP_of_off {x y : Reg n α} (h : OffP k x y) : setP k x (getP k y) = y := by
  funext ⟨a, q⟩
  by_cases ha : a = k
  · subst ha
    simp [setP, getP]
  · simp [setP, ha, h (a, q) ha]

theorem pick_setP (hki : k ≠ i) (hkj : k ≠ j) (x : Reg n α) (w : α → F2) :
    pick i j (setP k x w) = pick i j x := by
  funext q
  rcases q with q | q
  · simp [pick, pe, setP, Ne.symm hki]
  · simp [pick, pe, setP, Ne.symm hkj]

theorem getP_glue (hki : k ≠ i) (hkj : k ≠ j) (x : Reg n α) (v : α ⊕ α → F2) :
    getP k (glue i j x v) = getP k x := by
  funext q
  simp [getP, glue, hki, hkj]

theorem glue_setP (hki : k ≠ i) (hkj : k ≠ j) (x : Reg n α) (v : α ⊕ α → F2) (w : α → F2) :
    glue i j (setP k x w) v = setP k (glue i j x v) w := by
  funext ⟨a, q⟩
  by_cases ha : a = k
  · subst ha
    simp [glue, setP, hki, hkj]
  · simp [glue, setP, ha]

end SetGet

theorem onPatch_mulVec (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ) (Ψ : Reg n α → ℂ)
    (x : Reg n α) : (onPatch k B *ᵥ Ψ) x = ∑ w, B (getP k x) w * Ψ (setP k x w) := by
  classical
  simp only [Matrix.mulVec, dotProduct, onPatch, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => getP k y) (fun w => setP k x w) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact mem_univ _
  · intro w _
    exact mem_filter.mpr ⟨mem_univ _, off_setP x w⟩
  · intro y hy
    exact setP_of_off (mem_filter.mp hy).2
  · intro w _
    exact getP_setP x w
  · intro y hy
    rw [setP_of_off (mem_filter.mp hy).2]

/-- **Operators on different patches commute.** -/
theorem onPatch_lift_comm (hij : i ≠ j) {k : Fin n} (hki : k ≠ i) (hkj : k ≠ j)
    (B : Matrix (α → F2) (α → F2) ℂ) (A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ)
    (Ψ : Reg n α → ℂ) :
    onPatch k B *ᵥ (lift i j A *ᵥ Ψ) = lift i j A *ᵥ (onPatch k B *ᵥ Ψ) := by
  funext x
  have hL : ∀ w, (lift i j A *ᵥ Ψ) (setP k x w) =
      ∑ v, A (pick i j x) v * Ψ (setP k (glue i j x v) w) := by
    intro w
    rw [lift_mulVec hij, pick_setP hki hkj]
    simp only [Matrix.mulVec, dotProduct, slice, glue_setP hki hkj]
  have hR : ∀ v, (onPatch k B *ᵥ Ψ) (glue i j x v) =
      ∑ w, B (getP k x) w * Ψ (setP k (glue i j x v) w) := by
    intro v
    rw [onPatch_mulVec, getP_glue hki hkj]
  rw [onPatch_mulVec, lift_mulVec hij, show (A *ᵥ slice i j x (onPatch k B *ᵥ Ψ)) (pick i j x) =
    ∑ v, A (pick i j x) v * (onPatch k B *ᵥ Ψ) (glue i j x v) from rfl]
  simp only [hL, hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  ring

/-- A single-patch operator on the left patch of a pair. -/
noncomputable def onL (B : Matrix (α → F2) (α → F2) ℂ) : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ :=
  fun u v => B (u ∘ Sum.inl) (v ∘ Sum.inl) * if u ∘ Sum.inr = v ∘ Sum.inr then 1 else 0

/-- A single-patch operator on the right patch of a pair. -/
noncomputable def onR (B : Matrix (α → F2) (α → F2) ℂ) : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ :=
  fun u v => B (u ∘ Sum.inr) (v ∘ Sum.inr) * if u ∘ Sum.inl = v ∘ Sum.inl then 1 else 0

omit [DecidableEq α] in
theorem onPatch_left (hij : i ≠ j) (B : Matrix (α → F2) (α → F2) ℂ) :
    onPatch (n := n) i B = lift i j (onL B) := by
  classical
  ext x y
  simp only [onPatch, lift, onL, mul_assoc]
  congr 1
  have e : (pick i j x ∘ Sum.inr = pick i j y ∘ Sum.inr ∧ Off i j x y) ↔ OffP i x y := by
    constructor
    · rintro ⟨h1, h2⟩ ⟨a, q⟩ ha
      by_cases hj : a = j
      · subst hj
        exact congrFun h1 q
      · exact h2 (a, q) ha hj
    · intro h
      refine ⟨funext fun q => h (j, q) (Ne.symm hij), fun l hi _ => h l hi⟩
  by_cases h1 : pick i j x ∘ Sum.inr = pick i j y ∘ Sum.inr <;>
    by_cases h2 : Off i j x y <;> simp [h1, h2, ← e]

omit [DecidableEq α] in
theorem onPatch_right (hij : i ≠ j) (B : Matrix (α → F2) (α → F2) ℂ) :
    onPatch (n := n) j B = lift i j (onR B) := by
  classical
  ext x y
  simp only [onPatch, lift, onR, mul_assoc]
  congr 1
  have e : (pick i j x ∘ Sum.inl = pick i j y ∘ Sum.inl ∧ Off i j x y) ↔ OffP j x y := by
    constructor
    · rintro ⟨h1, h2⟩ ⟨a, q⟩ ha
      by_cases hi : a = i
      · subst hi
        exact congrFun h1 q
      · exact h2 (a, q) hi ha
    · intro h
      refine ⟨funext fun q => h (i, q) hij, fun l _ hj => h l hj⟩
  by_cases h1 : pick i j x ∘ Sum.inl = pick i j y ∘ Sum.inl <;>
    by_cases h2 : Off i j x y <;> simp [h1, h2, ← e]

/-- The matrix of `P ⊗ 1` is `onL` of the matrix of `P`. -/
theorem toMatrix_tensor_one (g : Pauli α) :
    Pauli.toMatrix (GenPauli.tensor (g, (1 : Pauli α))) = onL (Pauli.toMatrix g) := by
  ext u v
  rw [Pauli.toMatrix_apply, onL, Pauli.toMatrix_apply]
  simp only [GenPauli.tensor_x, GenPauli.tensor_z, GenPauli.tensor_phase, GenPauli.one_x,
    GenPauli.one_z, GenPauli.one_phase, add_zero]
  have hdot : Sum.elim g.z (0 : α → F2) ⬝ᵥ v = g.z ⬝ᵥ (v ∘ Sum.inl) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hc : u = v + Sum.elim g.x (0 : α → F2) ↔
      u ∘ Sum.inl = v ∘ Sum.inl + g.x ∧ u ∘ Sum.inr = v ∘ Sum.inr := by
    constructor
    · rintro rfl
      exact ⟨rfl, by funext q; simp⟩
    · rintro ⟨h1, h2⟩
      funext q
      rcases q with q | q
      · exact congrFun h1 q
      · simpa using congrFun h2 q
  rw [hdot]
  by_cases h1 : u ∘ Sum.inl = v ∘ Sum.inl + g.x <;>
    by_cases h2 : u ∘ Sum.inr = v ∘ Sum.inr <;> simp [hc, h1, h2]

/-- The matrix of `1 ⊗ P` is `onR` of the matrix of `P`. -/
theorem toMatrix_one_tensor (g : Pauli α) :
    Pauli.toMatrix (GenPauli.tensor ((1 : Pauli α), g)) = onR (Pauli.toMatrix g) := by
  ext u v
  rw [Pauli.toMatrix_apply, onR, Pauli.toMatrix_apply]
  simp only [GenPauli.tensor_x, GenPauli.tensor_z, GenPauli.tensor_phase, GenPauli.one_x,
    GenPauli.one_z, GenPauli.one_phase, zero_add]
  have hdot : Sum.elim (0 : α → F2) g.z ⬝ᵥ v = g.z ⬝ᵥ (v ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hc : u = v + Sum.elim (0 : α → F2) g.x ↔
      u ∘ Sum.inr = v ∘ Sum.inr + g.x ∧ u ∘ Sum.inl = v ∘ Sum.inl := by
    constructor
    · rintro rfl
      exact ⟨rfl, by funext q; simp⟩
    · rintro ⟨h1, h2⟩
      funext q
      rcases q with q | q
      · simpa using congrFun h2 q
      · exact congrFun h1 q
  rw [hdot]
  by_cases h1 : u ∘ Sum.inr = v ∘ Sum.inr + g.x <;>
    by_cases h2 : u ∘ Sum.inl = v ∘ Sum.inl <;> simp [hc, h1, h2]

/-! ### The register code and lifted gadgets -/

/-- **The code space of the register**: every patch is encoded in the single-patch code `S1`
(each element of `S1`, applied to any one patch, fixes the state). -/
def regCode (n : ℕ) (S1 : StabCode α) : Submodule ℂ (Reg n α → ℂ) where
  carrier := {Ψ | ∀ k, ∀ g ∈ S1, onPatch k (Pauli.toMatrix g) *ᵥ Ψ = Ψ}
  add_mem' {a b} ha hb k g hg := by rw [Matrix.mulVec_add, ha k g hg, hb k g hg]
  zero_mem' _ _ _ := Matrix.mulVec_zero _
  smul_mem' c Ψ h k g hg := by rw [Matrix.mulVec_smul, h k g hg]

variable {S1 : StabCode α}

theorem toMatrix_tensor (g₁ g₂ : Pauli α) :
    Pauli.toMatrix (GenPauli.tensor (g₁, g₂)) =
      onL (Pauli.toMatrix g₁) * onR (Pauli.toMatrix g₂) := by
  rw [← toMatrix_tensor_one, ← toMatrix_one_tensor, ← map_mul, ← map_mul]
  congr 2
  ext <;> simp

/-- **Slices of an encoded register are encoded pairs.** -/
theorem slice_mem (hij : i ≠ j) {Ψ : Reg n α → ℂ} (hΨ : Ψ ∈ regCode n S1) (x : Reg n α) :
    slice i j x Ψ ∈ (StabCode.sumBlock S1 S1).codeSpace := by
  rw [StabCode.mem_codeSpace]
  intro P hP
  obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := StabCode.mem_sumBlock.1 hP
  rw [toMatrix_tensor, ← Matrix.mulVec_mulVec, ← slice_lift hij, ← slice_lift hij,
    ← onPatch_right hij, ← onPatch_left hij, hΨ j g₂ h₂, hΨ i g₁ h₁]

/-- **A gadget on two patches lifted to the patches `i ≠ j` of the register.** The operator and
the ideal operation act on the two patches (and as the identity on the others); the failure
event and the prerequisite are unchanged. Its law holds on the register code. -/
noncomputable def liftStep {Ω : Type*} (S1 : StabCode α) (hij : i ≠ j)
    (s : SurfaceComputation.Step Ω (α ⊕ α → F2) (StabCode.sumBlock S1 S1).codeSpace) :
    SurfaceComputation.Step Ω (Reg n α) (regCode n S1) where
  op ω := lift i j (s.op ω)
  ideal ω := lift i j (s.ideal ω)
  fails := s.fails
  needs := s.needs
  law ω hf hn := by
    obtain ⟨κ, hκ⟩ := s.law ω hf hn
    refine ⟨κ, fun Ψ hΨ => ext_slice (i := i) (j := j) fun x => ?_⟩
    rw [slice_lift hij, hκ _ (slice_mem hij hΨ x)]
    funext v
    simp only [slice, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact (congrFun (slice_lift hij (s.ideal ω) Ψ x) v).symm
  maps ω Ψ hΨ := by
    intro k g hg
    have hin : ∀ x, s.ideal ω *ᵥ slice i j x Ψ ∈ (StabCode.sumBlock S1 S1).codeSpace :=
      fun x => s.maps ω _ (slice_mem hij hΨ x)
    by_cases hki : k = i
    · subst hki
      rw [onPatch_left hij, lift_mulVec_lift hij]
      refine ext_slice (i := k) (j := j) fun x => ?_
      rw [slice_lift hij, slice_lift hij, ← Matrix.mulVec_mulVec, ← toMatrix_tensor_one]
      exact StabCode.mem_codeSpace.mp (hin x) _ (StabCode.tensor_mem_sumBlock hg (one_mem S1))
    · by_cases hkj : k = j
      · subst hkj
        rw [onPatch_right hij, lift_mulVec_lift hij]
        refine ext_slice (i := i) (j := k) fun x => ?_
        rw [slice_lift hij, slice_lift hij, ← Matrix.mulVec_mulVec, ← toMatrix_one_tensor]
        exact StabCode.mem_codeSpace.mp (hin x) _ (StabCode.tensor_mem_sumBlock (one_mem S1) hg)
      · rw [onPatch_lift_comm hij hki hkj, hΨ k g hg]

@[simp] theorem liftStep_fails {Ω : Type*} (hij : i ≠ j)
    (s : SurfaceComputation.Step Ω (α ⊕ α → F2) (StabCode.sumBlock S1 S1).codeSpace) :
    (liftStep (n := n) S1 hij s).fails = s.fails := rfl

/-! ### The register code is not trivial -/

/-- The product state with `φ` on every patch. -/
def prodState (n : ℕ) (φ : (α → F2) → ℂ) : Reg n α → ℂ := fun x => ∏ k, φ (getP k x)

omit [Fintype α] [DecidableEq α] in
theorem getP_setP_ne {k l : Fin n} (h : l ≠ k) (x : Reg n α) (w : α → F2) :
    getP l (setP k x w) = getP l x := by
  funext q
  simp [getP, setP, h]

theorem onPatch_prodState (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ) {φ : (α → F2) → ℂ}
    (hφ : B *ᵥ φ = φ) : onPatch k B *ᵥ prodState n φ = prodState n φ := by
  funext x
  rw [onPatch_mulVec]
  simp only [prodState]
  have hsplit : ∀ y : Reg n α, ∏ l, φ (getP l y) =
      φ (getP k y) * ∏ l ∈ univ.erase k, φ (getP l y) :=
    fun y => (Finset.mul_prod_erase univ _ (mem_univ k)).symm
  have hrest : ∀ w, ∏ l ∈ univ.erase k, φ (getP l (setP k x w)) =
      ∏ l ∈ univ.erase k, φ (getP l x) :=
    fun w => prod_congr rfl fun l hl => by rw [getP_setP_ne (ne_of_mem_erase hl)]
  simp only [hsplit, hrest, getP_setP, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  exact congrFun hφ (getP k x)

/-- **The register code is nonzero** whenever the single-patch code is: it contains the product
of `n` encoded patches. -/
theorem regCode_ne_bot (S1 : StabCode α) : regCode n S1 ≠ ⊥ := by
  obtain ⟨φ, hφ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot S1.codeSpace_ne_bot
  rw [Submodule.ne_bot_iff]
  refine ⟨prodState n φ, fun k g hg => onPatch_prodState k _
    (StabCode.mem_codeSpace.mp hφ g hg), ?_⟩
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
  intro h
  have := congrFun h (fun l => w l.2)
  simp only [prodState, Pi.zero_apply] at this
  rw [Finset.prod_eq_zero_iff] at this
  obtain ⟨k, -, hk⟩ := this
  exact hw (by rwa [show getP k (fun l : Fin n × α => w l.2) = w from rfl] at hk)

end PatchRegister

/-! ### Lattice-surgery programs on a register of surface-code patches -/

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

/-- The register of `n` patches of `surfaceCode m`. -/
abbrev SurfReg (n m : ℕ) := PatchRegister.Reg n (SurfaceQubit m)

/-- The code space of the register: every patch encoded in `surfaceCode m`. -/
noncomputable abbrev surfRegCode (n m : ℕ) := PatchRegister.regCode n (surfaceCode m).toStabCode

theorem surfRegCode_ne_bot (n m : ℕ) : surfRegCode n m ≠ ⊥ :=
  PatchRegister.regCode_ne_bot _

/-- **A gadget on two named patches of the register**: a two-patch `Step` (on the code space
of `incoming m`) applied to the patches `i ≠ j`. -/
structure PairStep (Ω : Type*) (n m : ℕ) where
  /-- The left patch. -/
  i : Fin n
  /-- The right patch. -/
  j : Fin n
  ne : i ≠ j
  /-- The two-patch gadget. -/
  step : Step Ω (Early.Word m) (incoming m).codeSpace

variable {Ω : Type*} {n m : ℕ}

/-- The gadget lifted to the register. -/
noncomputable def PairStep.lift (g : PairStep Ω n m) : Step Ω (SurfReg n m) (surfRegCode n m) :=
  PatchRegister.liftStep _ g.ne g.step

@[simp] theorem PairStep.lift_fails (g : PairStep Ω n m) : g.lift.fails = g.step.fails := rfl

theorem PairStep.get_lift (prog : List (PairStep Ω n m)) (k : Fin (prog.map PairStep.lift).length) :
    ((prog.map PairStep.lift).get k).fails =
      (prog.get (Fin.cast (List.length_map _) k)).step.fails := by
  simp

variable {Loc : Type*} {path : Ω → Finset Loc}

open scoped Classical in
/-- **Long computations on a many-patch register.** A program of two-patch gadgets applied to
arbitrary pairs of patches of an `n`-patch register, each with a witnessed failure event of
weight `β` and every magic slot with slot bound `u`, fails to implement the composite ideal
operation on the register code with probability at most `|prog| β + nT u`. -/
theorem register_prob_runWrong_le [Fintype Loc] [DecidableEq Loc] [Fintype Ω] {ρ : Loc → ℝ}
    (hρ : ∀ l, 0 ≤ ρ l) {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (pathLaw path μ) ρ) (prog : List (PairStep Ω n m)) {nT : ℕ}
    (slotRegion : Fin nT → Finset Loc) (slot : Fin nT → Ω → Distillation.Outcome)
    (hneeds : ∀ g ∈ prog, ∀ ω, (∀ j, slot j ω = .good) → g.step.needs ω)
    (region : Fin prog.length → Finset Loc) {β u : ℝ}
    (hW : ∀ k, Witnessed path ρ (region k) (prog.get k).step.fails β)
    (hslot : ∀ j, SlotBound path ρ (slotRegion j) (slot j) u) :
    ∑ ω with RunWrong (prog.map PairStep.lift) ω, μ ω ≤ prog.length * β + nT * u := by
  have h := Step.prob_runWrong_le_of_witnessed hρ hμ noise (prog.map PairStep.lift) slotRegion
    slot (fun g hg ω hω => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact hneeds g' hg' ω hω)
    (fun k => region (Fin.cast (List.length_map _) k))
    (fun k => by rw [PairStep.get_lift]; exact hW _) hslot
  simpa using h

open scoped Classical in
/-- **The threshold theorem for long lattice-surgery computations on a many-patch register.**
Under the hypotheses of `steps_threshold`, there are constants `a`, `b` such that for every
size `N` and target `ε` there are a code distance `d` and a factory level `r`, both
`O(log (N / ε))`, such that every program of at most `cG N` two-patch gadgets on any pairs of
an `n`-patch register (any `n`), each witnessed with the uniform bound at distance `d`, with at
most `N` magic slots from level-`r` factories, fails to implement the composite ideal operation
on the register code with probability at most `ε`. -/
theorem register_threshold {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c) (hcG : 0 ≤ cG)
    (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀)
    (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n m : ℕ) (prog : List (PairStep Ω n m)) (region : Fin prog.length → Finset Loc)
            (nT : ℕ) (slotRegion : Fin nT → Finset Loc) (slot : Fin nT → Ω → Distillation.Outcome),
          (∀ g ∈ prog, ∀ ω, (∀ j, slot j ω = .good) → g.step.needs ω) →
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ k, Witnessed path (fun _ => p) (region k) (prog.get k).step.fails
            (uniformBound c Δ p d)) →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀
            (cR * uniformBound c Δ p d) r (slotRegion j) (slot j)) →
          ∑ ω with RunWrong (prog.map PairStep.lift) ω, μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := steps_threshold hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hall⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n m prog region nT slotRegion slot hneeds hG hT hW hslot
  exact hall path μ hμ noise (prog.map PairStep.lift)
    (fun k => region (Fin.cast (List.length_map _) k)) nT slotRegion slot
    (fun g hg ω hω => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact hneeds g' hg' ω hω)
    (by simpa using hG) hT (fun k => by rw [PairStep.get_lift]; exact hW _) hslot

/-! ### Concrete gadgets: merges with splits, and memory, with `X` and `Z` faults -/

/-- **A merge-and-split on two patches of the register**, at distance `d`
(`m = T = d - 1`), with minimum-weight spacetime decoders for both frames, its fault slots
embedded in the locations `Loc` of the computation. -/
structure MergeOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  alg : Selection
  emb : Slot (d - 1) (d - 1) ↪ Loc
  embZ : SplitSlot (d - 1) (d - 1) ↪ Loc
  loc : Ω → Finset (Slot (d - 1) (d - 1))
  hloc : ∀ ω, (loc ω).map emb ⊆ path ω
  zloc : Ω → Finset (SplitSlot (d - 1) (d - 1))
  hzloc : ∀ ω, (zloc ω).map embZ ⊆ path ω
  o : Ω → Tape (d - 1) (d - 1)
  xo : Ω → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2
  t : Ω → Fin (d - 1) → F2
  w : Ω → Early.OldWord (d - 1)
  wx : Ω → SurfaceMergeXCheck (d - 1) → F2

/-- **Noisy memory of two patches of the register** at distance `d`. -/
structure MemOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  emb : MemSlot (d - 1) (d - 1) ↪ Loc
  embZ : MemZSlot (d - 1) (d - 1) ↪ Loc
  loc : Ω → Finset (MemSlot (d - 1) (d - 1))
  hloc : ∀ ω, (loc ω).map emb ⊆ path ω
  zloc : Ω → Finset (MemZSlot (d - 1) (d - 1))
  hzloc : ∀ ω, (zloc ω).map embZ ⊆ path ω
  o : Ω → Fin (d - 1 + 1) → Early.OldWord (d - 1)
  xo : Ω → Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2
  w : Ω → Early.OldWord (d - 1)
  wx : Ω → SurfaceMergeXCheck (d - 1) → F2

/-- A lattice-surgery operation of the register: a merge-and-split or a memory step. -/
abbrev SurgeryOp (Ω Loc : Type*) (n d : ℕ) (path : Ω → Finset Loc) :=
  MergeOp Ω Loc n d path ⊕ MemOp Ω Loc n d path

variable {d : ℕ}

theorem splitProblem_minWeight_consistent (m T : ℕ) :
    (splitProblem m T).minWeightDecoder.IsConsistent :=
  (DistProblem.isMinWeight_minWeightDecoder _).1

open scoped Classical in
/-- The gadget of a surgery operation (minimum-weight decoders). -/
noncomputable def SurgeryOp.toPairStep :
    SurgeryOp Ω Loc n d path → PairStep Ω n (d - 1)
  | .inl g => ⟨g.i, g.j, g.ne, mergeSplitStep g.alg (outProblem _ _).minWeightDecoder
      (splitProblem _ _).minWeightDecoder (splitProblem_minWeight_consistent _ _) g.loc g.zloc
      g.o g.xo g.t g.w g.wx⟩
  | .inr g => ⟨g.i, g.j, g.ne, memoryStepXZ (memProblem _ _).minWeightDecoder
      (memZProblem _ _).minWeightDecoder g.loc g.zloc g.o g.xo g.w g.wx⟩

open scoped Classical in
/-- The locations of a surgery operation. -/
noncomputable def SurgeryOp.region : SurgeryOp Ω Loc n d path → Finset Loc
  | .inl g => univ.map g.emb ∪ univ.map g.embZ
  | .inr g => univ.map g.emb ∪ univ.map g.embZ

open scoped Classical in
/-- **Every surgery operation at distance `d` is witnessed with the uniform bound**
(`Δ ≥ 10`, `c ≥ 36`). -/
theorem SurgeryOp.witnessed (hd : 1 ≤ d) {Δ : ℕ} (hΔ : 10 ≤ Δ) {c : ℝ} (hc : 36 ≤ c) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (g : SurgeryOp Ω Loc n d path) :
    Witnessed path (fun _ => p) g.region g.toPairStep.step.fails (uniformBound c Δ p d) := by
  rcases g with g | g
  · exact witnessed_mergeSplitStep_uniform g.alg hd _
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving _
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving g.emb g.embZ hΔ hc hp hr
      g.loc g.hloc g.zloc g.hzloc g.o g.xo g.t g.w g.wx
  · exact witnessed_memoryStepXZ_uniform hd _
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving _
      (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving g.emb g.embZ hΔ
      (by linarith) hp hr g.loc g.hloc g.zloc g.hzloc g.o g.xo g.w g.wx

open scoped Classical in
/-- **§17.3.5 for lattice-surgery programs on a many-patch register, with `X` and `Z` faults.**
Under the hypotheses of `steps_threshold` (with `Δ ≥ 10`, `c ≥ 36`), for every `N` and `ε` there
is a distance `d = O(log (N / ε))` such that every program of at most `cG N` merges-with-split
and memory steps at distance `d` on any pairs of an `n`-patch register, under local stochastic
noise of rate `p` on the union of their fault slots (each gadget with its own `X` and `Z` slots,
decoded by minimum-weight spacetime decoders), fails to implement the composite ideal operation
on the register code (a product of `Z̄ Z̄` parity projectors for the decoded outcomes) with
probability at most `ε`. No hypothesis on the gadgets remains: their witnesses are proved. -/
theorem surgery_threshold {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG p : ℝ} (hc : 36 ≤ c) (hcG : 0 ≤ cG)
    (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n : ℕ) (prog : List (SurgeryOp Ω Loc n d path)),
          (prog.length : ℝ) ≤ cG * N →
          ∑ ω with RunWrong ((prog.map SurgeryOp.toPairStep).map PairStep.lift) ω, μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := register_threshold (Δ := Δ) (c := c) (cR := 0) (ε₀ := 1 / 1000) (by omega)
    (by linarith)
    hcG le_rfl hp hr (by norm_num) (by norm_num)
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, -, hall⟩ := h N ε hN hε hε1
  refine ⟨d, hd, hda, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n prog hG
  refine hall path μ hμ noise n (d - 1) (prog.map SurgeryOp.toPairStep)
    (fun k => (prog.get (Fin.cast (List.length_map _) k)).region) 0 Fin.elim0 Fin.elim0
    (fun g hg ω _ => ?_) (by simpa using hG) (Nat.zero_le _)
    (fun k => ?_) (fun j => Fin.elim0 j)
  · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
    rcases g' with g' | g' <;> trivial
  · have := SurgeryOp.witnessed hd hΔ hc hp.le hr (prog.get (Fin.cast (List.length_map _) k))
    simpa using this

end SurfaceComputation
