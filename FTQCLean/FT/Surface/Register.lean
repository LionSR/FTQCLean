/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.SplitStep

/-!
# Lattice surgery on a register of many surface-code patches

The gadgets of `FTQCLean.FT.Surface.Universal.Computation` act on two patches (`α ⊕ α`). A
computation of §17.3 uses many patches; this file composes two-patch gadgets acting on arbitrary
pairs of an `n`-patch register.

## Main results

* `PatchRegister.lift`, `lift_mulVec`, `lift_mulVec_lift`: an operator on the patches `i ≠ j`
  lifted to the register `Fin n × α`, as identity on the other patches; `slice`, `ext_slice`,
  `slice_lift`: register states are determined by their two-patch slices, on which a lifted
  operator acts as the original one.
* `PatchRegister.onPatch`, `onPatch_lift_comm`, `onPatch_left`, `onPatch_right`: single-patch
  operators commute with gadgets on other patches and are the `⊗ 1` / `1 ⊗` factors on theirs.
* `PatchRegister.regCode`, `slice_mem`: the register code (every patch encoded in `S1`), and its
  slices are in the code of `StabCode.sumBlock S1 S1`.
* **`PatchRegister.liftStep`**: every two-patch `SurfaceComputation.Step` lifts to a `Step` on
  the register code with the same failure event and prerequisite.
* `SurfaceComputation.PairStep`, `PairStep.lift`: a two-patch gadget on two named patches of a
  register of `surfaceCode m` patches.

## Model

The register is a tensor product of `n` copies of the patch; gadgets act on ordered pairs of
distinct patches.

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

omit [Fintype α] [DecidableEq α] in
/-- Replacing a patch twice keeps the second word. -/
theorem setP_setP (k : Fin n) (x : Reg n α) (w v : α → F2) :
    setP k (setP k x w) v = setP k x v := by
  funext l
  by_cases h : l.1 = k <;> simp [setP, h]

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

omit [Fintype α] [DecidableEq α] in
theorem getP_setP_ne {k l : Fin n} (h : l ≠ k) (x : Reg n α) (w : α → F2) :
    getP l (setP k x w) = getP l x := by
  funext q
  simp [getP, setP, h]

end PatchRegister

/-! ### Lattice-surgery programs on a register of surface-code patches -/

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector

/-- The register of `n` patches of `surfaceCode m`. -/
abbrev SurfReg (n m : ℕ) := PatchRegister.Reg n (SurfaceQubit m)

/-- The code space of the register: every patch encoded in `surfaceCode m`. -/
noncomputable abbrev surfRegCode (n m : ℕ) := PatchRegister.regCode n (surfaceCode m).toStabCode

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

variable {Loc : Type*} {path : Ω → Finset Loc}

/-! ### Concrete gadgets: merges with splits, and memory, with `X` and `Z` faults -/

variable {d : ℕ}

theorem splitProblem_minWeight_consistent (m T : ℕ) :
    (splitProblem m T).minWeightDecoder.IsConsistent :=
  (DistProblem.isMinWeight_minWeightDecoder _).1

end SurfaceComputation
