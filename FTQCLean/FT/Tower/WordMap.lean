/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.WordAncilla

/-!
# Words of gates on a part of a register

A word of Hadamard, `T`, `T†` and controlled-NOT gates on some qubits of a register acts as its
matrix on these qubits and as the identity on the others.

## Main statements

* `MagicRealize.liftMat`: an operator on some qubits, on the register.
  `MagicRealize.liftMat_commute`: operators on disjoint sets of qubits commute.
* `MagicRealize.wordMat_map`: a word on some qubits has the matrix `liftMat`.
* `MagicRealize.invWord`, `MagicRealize.wordMat_invWord_mul`: the inverse word.
* `MagicRealize.wordMat_mem`: the matrix of a word is unitary.
-/

open Finset Matrix

namespace MagicRealize

section Def

variable {A B : Type}

/-- The operator `M` on the qubits `j a` of the register `B`, with the identity on the others. -/
noncomputable def liftMat (j : A → B) (M : Matrix (A → F2) (A → F2) ℂ) :
    Matrix (B → F2) (B → F2) ℂ :=
  Matrix.of fun y x => @ite _ (∀ q, q ∉ Set.range j → y q = x q) (Classical.dec _)
    (M (y ∘ j) (x ∘ j)) 0

theorem liftMat_apply (j : A → B) (M : Matrix (A → F2) (A → F2) ℂ) (y x : B → F2)
    [Decidable (∀ q, q ∉ Set.range j → y q = x q)] :
    liftMat j M y x = if ∀ q, q ∉ Set.range j → y q = x q then M (y ∘ j) (x ∘ j) else 0 := by
  unfold liftMat
  exact @if_congr _ _ _ (Classical.dec _) _ _ _ _ _ Iff.rfl rfl rfl

theorem extend_comp_of_injective {j : A → B} (hj : Function.Injective j) (y : B → F2) :
    Function.extend j (y ∘ j) y = y := by
  funext q
  by_cases h : ∃ a, j a = q
  · obtain ⟨a, rfl⟩ := h
    rw [hj.extend_apply, Function.comp_apply]
  · rw [Function.extend_apply' _ _ _ h]

end Def

section Lift

variable {A B B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype B']
  [DecidableEq B']

theorem liftMat_mulVec {j : A → B} (hj : Function.Injective j) (M : Matrix (A → F2) (A → F2) ℂ)
    (Ψ : (B → F2) → ℂ) (y : B → F2) :
    (liftMat j M *ᵥ Ψ) y = ∑ a, M (y ∘ j) a * Ψ (Function.extend j a y) := by
  classical
  have hc : ∀ a : A → F2, Function.extend j a y ∘ j = a := fun a => funext fun i =>
    hj.extend_apply _ _ _
  refine (Finset.sum_of_injOn (fun a => Function.extend j a y) (fun a _ a' _ h => ?_)
    (fun a _ => mem_univ _) (fun x _ hx => ?_) fun a _ => ?_).symm
  · rw [← hc a, ← hc a']
    exact congrArg (· ∘ j) h
  · change liftMat j M y x * _ = 0
    rw [liftMat_apply, ite_eq_right, zero_mul]
    intro h
    refine hx ⟨x ∘ j, mem_coe.2 (mem_univ _), ?_⟩
    funext q
    by_cases hq : ∃ a, j a = q
    · obtain ⟨a, rfl⟩ := hq
      exact hj.extend_apply _ _ _
    · exact (Function.extend_apply' _ _ _ hq).trans (h q hq)
  · change _ = liftMat j M y _ * _
    rw [liftMat_apply, ite_eq_left, hc]
    exact fun q hq => (Function.extend_apply' _ _ _ hq).symm

omit [DecidableEq A] [DecidableEq B] in
theorem liftMat_one {j : A → B} (hj : Function.Injective j) :
    liftMat j (1 : Matrix (A → F2) (A → F2) ℂ) = 1 := by
  classical
  refine Matrix.mulVec_injective (funext fun Ψ => funext fun y => ?_)
  rw [liftMat_mulVec hj, sum_eq_single (y ∘ j) (fun a _ h => by
    rw [Matrix.one_apply_ne (Ne.symm h), zero_mul]) (fun h => (h (mem_univ _)).elim),
    Matrix.one_apply_eq, one_mul, extend_comp_of_injective hj, Matrix.one_mulVec]

theorem liftMat_mul {j : A → B} (hj : Function.Injective j) (M N : Matrix (A → F2) (A → F2) ℂ) :
    liftMat j (M * N) = liftMat j M * liftMat j N := by
  refine Matrix.mulVec_injective (funext fun Ψ => funext fun y => ?_)
  change _ = ((liftMat j M * liftMat j N) *ᵥ Ψ) y
  rw [← Matrix.mulVec_mulVec, liftMat_mulVec hj, liftMat_mulVec hj]
  simp only [liftMat_mulVec hj, Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have h1 : Function.extend j a y ∘ j = a := funext fun i => hj.extend_apply _ _ _
  have h2 : Function.extend j b (Function.extend j a y) = Function.extend j b y := by
    funext q
    by_cases hq : ∃ i, j i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [hj.extend_apply, hj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hq, Function.extend_apply' _ _ _ hq,
        Function.extend_apply' _ _ _ hq]
  rw [h1, h2, mul_assoc]

omit [Fintype A] [DecidableEq A] [Fintype B'] [DecidableEq B'] in
/-- Operators on disjoint sets of qubits commute. -/
theorem liftMat_commute [Finite A] [Finite B'] {j : A → B} (hj : Function.Injective j) {j' : B' → B}
    (hj' : Function.Injective j') (h : ∀ a b, j a ≠ j' b) (M : Matrix (A → F2) (A → F2) ℂ)
    (N : Matrix (B' → F2) (B' → F2) ℂ) : Commute (liftMat j M) (liftMat j' N) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B'
  refine Matrix.mulVec_injective (funext fun Ψ => funext fun y => ?_)
  change ((liftMat j M * liftMat j' N) *ᵥ Ψ) y = ((liftMat j' N * liftMat j M) *ᵥ Ψ) y
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, liftMat_mulVec hj, liftMat_mulVec hj']
  simp only [liftMat_mulVec hj, liftMat_mulVec hj', mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have h1 : Function.extend j a y ∘ j' = y ∘ j' :=
    funext fun i => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h a i ha
  have h2 : Function.extend j' b y ∘ j = y ∘ j :=
    funext fun i => Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => h i b hb.symm
  have h3 : Function.extend j' b (Function.extend j a y) =
      Function.extend j a (Function.extend j' b y) := by
    funext q
    by_cases hq : ∃ i, j i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [hj.extend_apply, Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => h i b hb.symm,
        hj.extend_apply]
    · rw [Function.extend_apply' (f := j) _ _ _ hq]
      by_cases hq' : ∃ i, j' i = q
      · obtain ⟨i, rfl⟩ := hq'
        rw [hj'.extend_apply, hj'.extend_apply]
      · rw [Function.extend_apply' _ _ _ hq', Function.extend_apply' _ _ _ hq',
          Function.extend_apply' _ _ _ hq]
  rw [h1, h2, h3]
  ring

/-- The gate on the qubits `j a`. -/
def RGate.map (j : A ↪ B) : RGate A → RGate B
  | .had a => .had (j a)
  | RGate.t a => .t (j a)
  | .tdg a => .tdg (j a)
  | .cx c u h => .cx (j c) (j u) fun e => h (j.injective e)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem forall_ne_iff (j : A ↪ B) (a : A) (y x : B → F2) :
    (∀ q ≠ j a, y q = x q) ↔
      (∀ q, q ∉ Set.range j → y q = x q) ∧ ∀ b ≠ a, (y ∘ j) b = (x ∘ j) b := by
  constructor
  · exact fun h => ⟨fun q hq => h q fun e => hq ⟨a, e.symm⟩, fun b hb => h _ (j.injective.ne hb)⟩
  · rintro ⟨h, h'⟩ q hq
    by_cases hr : q ∈ Set.range j
    · obtain ⟨b, rfl⟩ := hr
      exact h' b fun e => hq (congrArg j e)
    · exact h q hr

theorem liftMat_onSite (j : A ↪ B) (a : A) (K : Matrix F2 F2 ℂ) :
    liftMat j (Qubit.onSite a K) = Qubit.onSite (j a) K := by
  classical
  ext y x
  rw [liftMat_apply, Qubit.onSite_apply, Qubit.onSite_apply, ← ite_and]
  exact if_congr (forall_ne_iff j a y x).symm rfl rfl

theorem RGate.mat_map (j : A ↪ B) (g : RGate A) : (g.map j).mat = liftMat j g.mat := by
  cases g with
  | had a => exact (liftMat_onSite j a _).symm
  | t a => exact (liftMat_onSite j a _).symm
  | tdg a => exact (liftMat_onSite j a _).symm
  | cx c u h =>
    classical
    ext y x
    rw [liftMat_apply, RGate.mat, RGate.map, RGate.mat, Clifford.cnot, Clifford.cnot,
      Matrix.of_apply, Matrix.of_apply, ← ite_and]
    refine if_congr ⟨fun e => ?_, fun ⟨e, e'⟩ => ?_⟩ rfl rfl
    · subst e
      refine ⟨fun q hq => Function.update_of_ne (fun e => hq ⟨u, e.symm⟩) _ _, ?_⟩
      exact (Function.update_comp_eq_of_injective _ j.injective _ _)
    · funext q
      by_cases hr : q ∈ Set.range j
      · obtain ⟨b, rfl⟩ := hr
        rw [← Function.comp_apply (f := y), e',
          ← Function.update_comp_eq_of_injective _ j.injective]
        rfl
      · rw [Function.update_of_ne fun e => hr ⟨u, e.symm⟩]
        exact e q hr

theorem wordMat_nil : wordMat ([] : List (RGate A)) = 1 := by simp [wordMat]

theorem wordMat_cons (g : RGate A) (W : List (RGate A)) :
    wordMat (g :: W) = wordMat W * g.mat := by simp [wordMat]

theorem wordMat_append (W W' : List (RGate A)) : wordMat (W ++ W') = wordMat W' * wordMat W := by
  simp [wordMat]

/-- The matrix of a word is unitary. -/
theorem wordMat_mem (W : List (RGate A)) : wordMat W ∈ Matrix.unitaryGroup (A → F2) ℂ := by
  refine Submonoid.list_prod_mem (Matrix.unitaryGroup (A → F2) ℂ) fun M hM => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hM
  cases g with
  | had j => exact Clifford.hadamard_mem_unitaryGroup j
  | t j => exact Clifford.rot_mem_unitaryGroup _ j
  | tdg j => exact Clifford.rot_mem_unitaryGroup _ j
  | cx c u h => exact Clifford.cnot_mem_unitaryGroup h

/-- A word on a part of the register. -/
theorem wordMat_map (j : A ↪ B) (W : List (RGate A)) :
    wordMat (W.map (RGate.map j)) = liftMat j (wordMat W) := by
  induction W with
  | nil => rw [List.map_nil, wordMat_nil, wordMat_nil, liftMat_one j.injective]
  | cons g W ih =>
    rw [List.map_cons, wordMat_cons, wordMat_cons, ih, RGate.mat_map, liftMat_mul j.injective]

/-! ### Inverse words -/

/-- The inverse gate. -/
def RGate.inv : RGate A → RGate A
  | .had a => .had a
  | RGate.t a => .tdg a
  | .tdg a => .t a
  | .cx c u h => .cx c u h

theorem rot_mul_rot_neg (θ : ℝ) (a : A) : Clifford.rot θ a * Clifford.rot (-θ) a = 1 := by
  rw [Clifford.rot, Clifford.rot, Qubit.onSite_mul, Qubit.rot, Qubit.rot,
    Matrix.diagonal_mul_diagonal]
  convert Qubit.onSite_one a
  rw [← Matrix.diagonal_one]
  congr 1
  funext b
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem qubit_hadamard_mul_self : Qubit.hadamard * Qubit.hadamard = 1 := by
  ext a b
  rw [Qubit.hadamard, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, show ∀ f : F2 → ℂ, ∑ x : F2, f x = f 0 +
      f 1 from Fin.sum_univ_two]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl] <;>
    norm_num

theorem RGate.inv_mat_mul (g : RGate A) : g.inv.mat * g.mat = 1 := by
  cases g with
  | had a =>
    change Clifford.hadamard a * Clifford.hadamard a = 1
    rw [Clifford.hadamard, Qubit.onSite_mul, qubit_hadamard_mul_self,
      Qubit.onSite_one]
  | t a =>
    have h := rot_mul_rot_neg (-(Real.pi / 8)) a
    rwa [neg_neg] at h
  | tdg a => exact rot_mul_rot_neg _ a
  | cx c u h => exact Clifford.cnot_mul_cnot h

/-- The inverse word. -/
def invWord (W : List (RGate A)) : List (RGate A) := (W.map RGate.inv).reverse

omit [Fintype A] [DecidableEq A] in
theorem length_invWord (W : List (RGate A)) : (invWord W).length = W.length := by simp [invWord]

theorem wordMat_invWord_mul (W : List (RGate A)) : wordMat (invWord W) * wordMat W = 1 := by
  induction W with
  | nil => simp [invWord, wordMat]
  | cons g W ih =>
    rw [invWord, List.map_cons, List.reverse_cons, wordMat_append, wordMat_cons, wordMat_cons,
      wordMat_nil, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordMat _) (wordMat W)]
    rw [show wordMat (W.map RGate.inv).reverse * wordMat W = 1 from ih, Matrix.one_mul,
      g.inv_mat_mul]

theorem wordMat_mul_invWord (W : List (RGate A)) : wordMat W * wordMat (invWord W) = 1 :=
  mul_eq_one_comm.1 (wordMat_invWord_mul W)

end Lift

end MagicRealize
