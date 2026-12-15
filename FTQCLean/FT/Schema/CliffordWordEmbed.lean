/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.CliffordTCompile
import FTQCLean.FT.Schema.Law

/-!
# A circuit on `k` qubits embedded in a larger register

Gottesman (arXiv:1310.2984, Theorem 1, l.139–154) simulates a circuit on `k` qubits. The
simulations of this library run a circuit on a register of logical qubits that may be larger.
This file places a circuit on the qubits `ι` into a register `J` along an injection
`e : ι ↪ J`: every gate acts on the image qubits, and the qubits off the image start in `|0⟩`
and are not touched. Read out in the `Z` basis, the law of the image qubits is the law of the
original circuit, the idle qubits factoring out.

## Main definitions

* `CliffordWord.embOp e U`: the matrix `U` on the image of `e`, the identity off it.
* `CliffordWord.CliffStep.emb e`, `CliffordWord.CTStep.emb e`: a step of a Clifford or a
  Clifford+T circuit moved along `e`.
* `CliffordWord.zRestrict e`: the outcome of the image blocks, all read in the `Z` basis.

## Main statements

* `CliffordWord.pushforward_comp_embOp`: for every matrix `U` and injection `e` of finite types,
  the `Z`-basis law of `embOp e U` on `|0⟩`, restricted to the image of `e`, is the `Z`-basis law
  of `U` on `|0⟩`.
* `CliffordWord.pushforward_zRestrict_mixedBorn`: the same for the Born law of blocks
  `PhaseTeleport.mixedBorn`, every block read in the `Z` basis.
* `CliffordWord.pushforward_zRestrict_cliffLaw`, `CliffordWord.pushforward_zRestrict_ctLaw`: its
  instances for Clifford and Clifford+T circuits.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport ComposableFT

namespace CliffordWord

/-! ### Matrices on the image of an injection -/

section Embed

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

/-- **The matrix `U` on the image of `e`**, the identity off it: the entry at `(u, v)` is
`U (u ∘ e) (v ∘ e)` if `u` and `v` agree off the image of `e`, and `0` otherwise. -/
noncomputable def embOp (e : ι ↪ J) (U : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix (J → F2) (J → F2) ℂ :=
  Matrix.of fun u v => if ∀ j, (∀ a, e a ≠ j) → u j = v j then U (u ∘ e) (v ∘ e) else 0

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
/-- Two vectors are equal iff they agree off the image of `e` and on it. -/
theorem eq_iff_offRange (e : ι ↪ J) {u v : J → F2} :
    u = v ↔ (∀ j, (∀ a, e a ≠ j) → u j = v j) ∧ u ∘ e = v ∘ e := by
  refine ⟨fun h => ⟨fun _ _ => h ▸ rfl, h ▸ rfl⟩, fun ⟨h1, h2⟩ => funext fun j => ?_⟩
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a, rfl⟩ := hj
    exact congrFun h2 a
  · exact h1 j fun a ha => hj ⟨a, ha⟩

/-- Summing over the vectors that agree with `u` off the image of `e` is summing over their
restrictions to the image. -/
theorem sum_offRange (e : ι ↪ J) (u : J → F2) (f : (ι → F2) → ℂ) :
    ∑ v : J → F2, (if ∀ j, (∀ a, e a ≠ j) → v j = u j then f (v ∘ e) else 0) = ∑ x, f x := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun v => v ∘ e) (fun x => Function.extend e x u)
    (fun _ _ => mem_univ _) (fun x _ => ?_) (fun v hv => ?_) (fun x _ => ?_) (fun _ _ => rfl)
  · simp only [mem_filter, mem_univ, true_and]
    exact fun j hj => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha
  · simp only [mem_filter, mem_univ, true_and] at hv
    refine (eq_iff_offRange e).2 ⟨fun j hj => ?_, funext fun a => e.injective.extend_apply _ _ a⟩
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha]
    exact (hv j hj).symm
  · exact funext fun a => e.injective.extend_apply _ _ a

omit [DecidableEq ι] in
theorem embOp_one (e : ι ↪ J) : embOp e (1 : Matrix (ι → F2) (ι → F2) ℂ) = 1 := by
  ext u v
  simp only [embOp, of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · rw [ite_eq_right huv]
    have h := (eq_iff_offRange e).not.1 huv
    split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h1, h2⟩ h

/-- **Moving a matrix to the image of `e` is multiplicative.** -/
theorem embOp_mul (e : ι ↪ J) (U V : Matrix (ι → F2) (ι → F2) ℂ) :
    embOp e (U * V) = embOp e U * embOp e V := by
  ext u w
  simp only [embOp, of_apply, Matrix.mul_apply]
  by_cases huw : ∀ j, (∀ a, e a ≠ j) → u j = w j
  · rw [ite_eq_left huw, ← sum_offRange e u fun x => U (u ∘ e) x * V x (w ∘ e)]
    refine sum_congr rfl fun v _ => ?_
    by_cases huv : ∀ j, (∀ a, e a ≠ j) → v j = u j
    · have h1 : ∀ j, (∀ a, e a ≠ j) → u j = v j := fun j hj => (huv j hj).symm
      have h2 : ∀ j, (∀ a, e a ≠ j) → v j = w j := fun j hj => (huv j hj).trans (huw j hj)
      rw [ite_eq_left huv, ite_eq_left h1, ite_eq_left h2]
    · have h1 : ¬ ∀ j, (∀ a, e a ≠ j) → u j = v j := fun h => huv fun j hj => (h j hj).symm
      rw [ite_eq_right huv, ite_eq_right h1, zero_mul]
  · rw [ite_eq_right huw]
    refine (sum_eq_zero fun v _ => ?_).symm
    by_cases h1 : ∀ j, (∀ a, e a ≠ j) → u j = v j
    · have h2 : ¬ ∀ j, (∀ a, e a ≠ j) → v j = w j := fun h2 =>
        huw fun j hj => (h1 j hj).trans (h2 j hj)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **A one-qubit matrix on qubit `j`, moved to the image of `e`**, is the matrix on qubit
`e j`. -/
theorem embOp_onSite (e : ι ↪ J) (j : ι) (K : Matrix F2 F2 ℂ) :
    embOp e (Qubit.onSite j K) = Qubit.onSite (e j) K := by
  ext u v
  rw [embOp, of_apply, Qubit.onSite_apply, Qubit.onSite_apply]
  simp only [Function.comp_apply]
  by_cases h : ∀ i, i ≠ e j → u i = v i
  · have h1 : ∀ i, (∀ a, e a ≠ i) → u i = v i := fun i hi => h i (hi j).symm
    have h2 : ∀ a, a ≠ j → u (e a) = v (e a) := fun a ha => h _ (e.injective.ne ha)
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
  · rw [ite_eq_right h]
    by_cases h1 : ∀ i, (∀ a, e a ≠ i) → u i = v i
    · have h2 : ¬ ∀ a, a ≠ j → u (e a) = v (e a) := by
        refine fun h2 => h fun i hi => ?_
        by_cases hr : ∃ a, e a = i
        · obtain ⟨a, rfl⟩ := hr
          exact h2 a fun haj => hi (haj ▸ rfl)
        · exact h1 i fun a ha => hr ⟨a, ha⟩
      rw [ite_eq_left h1, ite_eq_right h2]
    · rw [ite_eq_right h1]

/-- **The CNOT from `c` to `t`, moved to the image of `e`**, is the CNOT from `e c` to
`e t`. -/
theorem embOp_cnot (e : ι ↪ J) (c t : ι) :
    embOp e (Clifford.cnot c t) = Clifford.cnot (e c) (e t) := by
  ext u v
  have h1 : (∀ i, (∀ a, e a ≠ i) → u i = Function.update v (e t) (v (e t) + v (e c)) i) ↔
      ∀ i, (∀ a, e a ≠ i) → u i = v i :=
    forall_congr' fun i => imp_congr_right fun hi => by rw [Function.update_of_ne (hi t).symm]
  have h2 : Function.update v (e t) (v (e t) + v (e c)) ∘ e =
      Function.update (v ∘ e) t ((v ∘ e) t + (v ∘ e) c) :=
    Function.update_comp_eq_of_injective v e.injective t _
  have key : u = Function.update v (e t) (v (e t) + v (e c)) ↔
      (∀ i, (∀ a, e a ≠ i) → u i = v i) ∧
        u ∘ e = Function.update (v ∘ e) t ((v ∘ e) t + (v ∘ e) c) := by
    rw [eq_iff_offRange e, h1, h2]
  simp only [embOp, Clifford.cnot, of_apply]
  by_cases hA : ∀ i, (∀ a, e a ≠ i) → u i = v i
  · by_cases hB : u ∘ e = Function.update (v ∘ e) t ((v ∘ e) t + (v ∘ e) c)
    · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left (key.2 ⟨hA, hB⟩)]
    · rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right fun h => hB (key.1 h).2]
  · rw [ite_eq_right hA, ite_eq_right fun h => hA (key.1 h).1]

/-- **The `Z`-basis law of a matrix moved to the image of `e`, restricted to the image**: for
every matrix `U`, the probability of the outcome `x` on the image qubits of the state
`embOp e U |0⟩`, read in the `Z` basis, is the probability of `x` for the state `U |0⟩`. The
qubits off the image stay in `|0⟩` and factor out. -/
theorem pushforward_comp_embOp (e : ι ↪ J) (U : Matrix (ι → F2) (ι → F2) ℂ) :
    pushforward (fun u : J → F2 => u ∘ e) (fun u => ‖(embOp e U *ᵥ Pi.single 0 1) u‖ ^ 2) =
      fun x => ‖(U *ᵥ Pi.single 0 1) x‖ ^ 2 := by
  funext x
  simp only [pushforward, mulVec_single_one, col_apply, embOp, of_apply, Pi.zero_apply]
  have hx : Function.extend e x 0 ∘ e = x := funext fun a => e.injective.extend_apply _ _ a
  have h0 : ∀ j, (∀ a, e a ≠ j) → Function.extend e x 0 j = 0 :=
    fun j hj => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha
  rw [sum_eq_single_of_mem (Function.extend e x 0) (by simp [hx]) fun u hu hne => ?_]
  · rw [ite_eq_left h0, hx]
    rfl
  · simp only [mem_filter, mem_univ, true_and] at hu
    rw [ite_eq_right fun h => hne ((eq_iff_offRange e).2 ⟨fun j hj => (h j hj).trans (h0 j hj).symm,
      hu.trans hx.symm⟩), norm_zero, zero_pow two_ne_zero]

end Embed

/-! ### Circuits on blocks moved along an injection -/

section Blocks

variable {Bd Bd' : ℕ} {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']

/-- **A step of a logical Clifford circuit moved along `e`**: the same gate on the images of its
qubits. -/
def CliffStep.emb (e : Fin Bd × K ↪ Fin Bd' × K') : CliffStep Bd K → CliffStep Bd' K'
  | .cnot c t h => .cnot (e c) (e t) (e.injective.ne h)
  | .had q => .had (e q)
  | .phase q => .phase (e q)

/-- **A step of a logical Clifford+T circuit moved along `e`**. -/
def CTStep.emb (e : Fin Bd × K ↪ Fin Bd' × K') : CTStep Bd K → CTStep Bd' K'
  | .cliff s => .cliff (s.emb e)
  | .t q => .t (e q)

/-- **The unitary of a Clifford circuit moved along `e`** is its unitary on the image of `e`. -/
theorem cliffWord_map_emb (e : Fin Bd × K ↪ Fin Bd' × K') (C : List (CliffStep Bd K)) :
    cliffWord (C.map (CliffStep.emb e)) = embOp e (cliffWord C) := by
  induction C with
  | nil => exact (embOp_one e).symm
  | cons s C ih =>
    simp only [List.map_cons, cliffWord, CliffordCircuit.toMatrix] at ih ⊢
    rw [ih, embOp_mul]
    congr 1
    cases s with
    | cnot c t h => exact (embOp_cnot e c t).symm
    | had q => exact (embOp_onSite e q _).symm
    | phase q => exact (embOp_onSite e q _).symm

/-- **The unitary of a Clifford+T circuit moved along `e`** is its unitary on the image of
`e`. -/
theorem ctWord_map_emb (e : Fin Bd × K ↪ Fin Bd' × K') (C : List (CTStep Bd K)) :
    ctWord (C.map (CTStep.emb e)) = embOp e (ctWord C) := by
  induction C with
  | nil => exact (embOp_one e).symm
  | cons s C ih =>
    rw [List.map_cons, ctWord_cons, ctWord_cons, ih, embOp_mul]
    congr 1
    cases s with
    | cliff s => exact (cliffWord_map_emb e [s]).trans rfl
    | t q => exact (embOp_onSite e q _).symm

/-- **The outcome of the image blocks**: the outcome on the blocks `Fin Bd` of qubits `K` read
from an outcome of the register `Fin Bd' × K'` at the images of the qubits under `e`, every block
read in the `Z` basis. -/
def zRestrict (e : Fin Bd × K ↪ Fin Bd' × K') (y : Fin Bd' → (K' → F2) × (K' → F2)) :
    Fin Bd → (K → F2) × (K → F2) :=
  fun i => (fun q => (y (e (i, q)).1).1 (e (i, q)).2, 0)

/-- **The `Z`-basis Born law of a pure state on blocks** is the law of the squared amplitudes,
the outcome of block `i` in its first component. -/
theorem mixedBorn_vecMulVec_false (ψ : (Fin Bd × K → F2) → ℂ) :
    mixedBorn (vecMulVec ψ (star ψ)) (fun _ => false) =
      pushforward (fun u i => (fun q => u (i, q), (0 : K → F2))) fun u => ‖ψ u‖ ^ 2 := by
  funext y
  rw [mixedBorn_vecMulVec]
  have hv : mixedVec (fun _ => false) y = Pi.single (fun p => (y p.1).1 p.2) 1 := by
    have hr : readZ (fun _ => false) y = 0 := funext fun _ => rfl
    funext u
    simp [mixedVec, hr, sg, Pi.single_apply, funext_iff]
  simp only [pushforward]
  by_cases hy : ∀ i, (y i).2 = 0
  · have hs : ∀ i, LogicalCSS.selPair false (y i) = y i := fun i =>
      Prod.ext rfl (hy i).symm
    rw [ite_eq_left hs, hv]
    have hf : univ.filter (fun u : Fin Bd × K → F2 =>
        (fun i => (fun q => u (i, q), (0 : K → F2))) = y) = {fun p => (y p.1).1 p.2} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff, Prod.ext_iff, hy,
        and_true, Prod.forall]
    rw [hf, sum_singleton]
    simp
  · rw [ite_eq_right fun hs => hy fun i => (congrArg Prod.snd (hs i)).symm]
    refine (sum_eq_zero fun u hu => absurd hu ?_).symm
    simp only [mem_filter, mem_univ, true_and]
    exact fun h => hy fun i => h ▸ rfl

omit [DecidableEq K] in
/-- The input with every qubit in `|0⟩` is the basis vector of `0`. -/
theorem inputVec_false : inputVec (fun (_ : Fin Bd) (_ : K) => false) = Pi.single 0 1 := by
  funext u
  simp [inputVec, Pi.single_apply, funext_iff]

/-- **The `Z`-basis law of a register matrix moved along `e`, restricted to the image blocks**:
for every matrix `U` of the blocks `Fin Bd` of qubits `K`, the Born law of `embOp e U` on the
input with every qubit in `|0⟩`, every block read in the `Z` basis, pushed forward along
`zRestrict e`, is the Born law of `U` on that input. -/
theorem pushforward_zRestrict_mixedBorn (e : Fin Bd × K ↪ Fin Bd' × K')
    (U : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ) :
    pushforward (zRestrict e) (mixedBorn
      (vecMulVec (embOp e U *ᵥ inputVec fun _ _ => false)
        (star (embOp e U *ᵥ inputVec fun _ _ => false))) fun _ => false) =
      mixedBorn (vecMulVec (U *ᵥ inputVec fun _ _ => false)
        (star (U *ᵥ inputVec fun _ _ => false))) fun _ => false := by
  rw [inputVec_false, inputVec_false, mixedBorn_vecMulVec_false, mixedBorn_vecMulVec_false,
    ← pushforward_comp, ← pushforward_comp_embOp e U, ← pushforward_comp]
  rfl

/-- **A Clifford circuit moved along `e`** (Gottesman arXiv:1310.2984, Theorem 1, l.139–154: a
circuit on `k` qubits run on a larger register): started with every qubit in `|0⟩` and read in
the `Z` basis, its law on the image blocks is the law of the circuit. -/
theorem pushforward_zRestrict_cliffLaw (e : Fin Bd × K ↪ Fin Bd' × K')
    (C : List (CliffStep Bd K)) :
    pushforward (zRestrict e)
        (cliffLaw (fun _ _ => false) (fun _ => false) (C.map (CliffStep.emb e))) =
      cliffLaw (fun _ _ => false) (fun _ => false) C := by
  rw [cliffLaw, cliffLaw, cliffWord_map_emb]
  exact pushforward_zRestrict_mixedBorn e (cliffWord C)

/-- **A Clifford+T circuit moved along `e`** (Gottesman arXiv:1310.2984, Theorem 1, l.139–154):
started with every qubit in `|0⟩` and read in the `Z` basis, its law on the image blocks is the
law of the circuit. -/
theorem pushforward_zRestrict_ctLaw (e : Fin Bd × K ↪ Fin Bd' × K')
    (C : List (CTStep Bd K)) :
    pushforward (zRestrict e)
        (ctLaw (fun _ _ => false) (fun _ => false) (C.map (CTStep.emb e))) =
      ctLaw (fun _ _ => false) (fun _ => false) C := by
  have h : ∀ {B : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] (C : List (CTStep B Q)),
      ctLaw (fun _ _ => false) (fun _ => false) C = mixedBorn
        (vecMulVec (ctWord C *ᵥ inputVec fun _ _ => false)
          (star (ctWord C *ᵥ inputVec fun _ _ => false))) fun _ => false := by
    intro B Q _ _ C
    rw [ctLaw, ctLawOn, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  rw [h, h, ctWord_map_emb]
  exact pushforward_zRestrict_mixedBorn e (ctWord C)

end Blocks

end CliffordWord
