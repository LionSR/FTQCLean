/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Noiseless.LocOp

/-!
# Local operators on factored states, and discarded registers

Two facts about states of a register `T → F2` are used to follow a circuit fragment by fragment.

**Factored matrices.** A matrix whose entries factor as `Ω (y ∘ e) (π x) * R y x`, where `R` does
not depend on the qubits in the image of `e`, is acted on by an operator placed along `e` through
its factor `Ω` only (`placeAlong_mul_apply_of_factor`); symmetrically on the right
(`mul_placeAlong_apply_of_factor`). This is the tensor-product structure `K ⊗ 1` without
reindexing the register.

**Discarded registers.** When a fragment ends, its ancillas (and the blocks it measures) are no
longer acted on. The state is then `junk a χ v : y ↦ χ (y ∘ a) * v (y with the qubits of a set to
0)`: the vector `χ` on the discarded qubits `a` tensored with a state `v` whose discarded qubits
are `0`. Operators acting away from the discarded qubits act on `v` only (`mulVec_junk`), and
squared norms multiply (`nsq_junk`). Together these give the step of the noiseless simulation
(`nsq_step`): if every operator acting away from the discarded qubits `D` sees the states `Ψ` and
`v` with the same squared norms up to the factor `w`, and an operator `K` acting away from `D`
maps `v` to `junk a χ v'`, then every operator acting away from `D` and `a` sees `K Ψ` and `v'`
with the same squared norms up to `w * ‖χ‖²`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (ancillas discarded at the end of a
gadget); Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3.

## Main statements

* `FTQCLean.Tower.Noiseless.placeAlong_mul_apply_of_factor`,
  `FTQCLean.Tower.Noiseless.mul_placeAlong_apply_of_factor`: placed operators act on factors.
* `FTQCLean.Tower.Noiseless.nsq_junk`, `FTQCLean.Tower.Noiseless.mulVec_junk`.
* `FTQCLean.Tower.Noiseless.nsq_step`: one step of the noiseless simulation.
-/

open Finset Matrix

namespace FTQCLean.Tower.Noiseless

variable {T : Type} [Fintype T] [DecidableEq T]

/-! ### Sums over configurations that agree off the image of an injection -/

/-- Summing over the configurations that agree with `y` off the image of `e` is summing over the
configurations of the domain of `e`. -/
theorem sum_agree_off {S : Type} [Fintype S] [DecidableEq S] (e : S ↪ T) (y : T → F2)
    (f : (S → F2) → ℂ) :
    ∑ y' : T → F2, (if ∀ v, (∀ u, e u ≠ v) → y v = y' v then f (y' ∘ e) else 0) = ∑ z, f z := by
  rw [← sum_filter]
  refine Finset.sum_nbij' (fun y' => y' ∘ e) (fun z => Function.extend e z y)
    (fun _ _ => mem_univ _) (fun z _ => mem_filter.2 ⟨mem_univ _, fun v hv => ?_⟩)
    (fun y' hy' => ?_) (fun z _ => ?_) fun _ _ => rfl
  · rw [Function.extend_apply' _ _ _ fun ⟨u, hu⟩ => hv u hu]
  · have hy'' := (mem_filter.1 hy').2
    funext v
    by_cases hv : ∃ u, e u = v
    · obtain ⟨u, rfl⟩ := hv
      simp [e.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hv]
      push Not at hv
      exact hy'' v hv
  · funext u
    simp [e.injective.extend_apply]

variable {S : Type} [Fintype S] [DecidableEq S]

/-- **An operator placed along `e` acts on the factor along `e`.** -/
theorem placeAlong_mul_apply_of_factor {X X' : Type*} (e : S ↪ T)
    (K : Matrix (S → F2) (S → F2) ℂ) (M : Matrix (T → F2) X ℂ) (Ω : Matrix (S → F2) X' ℂ)
    (π : X → X') (R : (T → F2) → X → ℂ)
    (hM : ∀ y x, M y x = Ω (y ∘ e) (π x) * R y x)
    (hR : ∀ y y' x, (∀ v, (∀ u, e u ≠ v) → y v = y' v) → R y' x = R y x) (y : T → F2) (x : X) :
    (ManyBody.placeAlong (X := fun _ : T => F2) e K * M) y x = (K * Ω) (y ∘ e) (π x) * R y x := by
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul, ← sum_agree_off e y]
  refine sum_congr rfl fun y' _ => ?_
  rw [ManyBody.placeAlong_apply, hM]
  split_ifs with h
  · rw [hR y y' x h]
    simp only [mul_assoc]
    rfl
  · rw [zero_mul]

/-- **An operator placed along `ι` acts on the factor along `ι`**, from the right. -/
theorem mul_placeAlong_apply_of_factor {Y Y' : Type*} (ι : S ↪ T)
    (A : Matrix (S → F2) (S → F2) ℂ) (M : Matrix Y (T → F2) ℂ) (Ω : Matrix Y' (S → F2) ℂ)
    (ρ : Y → Y') (R : Y → (T → F2) → ℂ)
    (hM : ∀ y x, M y x = Ω (ρ y) (x ∘ ι) * R y x)
    (hR : ∀ y x x', (∀ v, (∀ u, ι u ≠ v) → x v = x' v) → R y x' = R y x) (y : Y) (x : T → F2) :
    (M * ManyBody.placeAlong (X := fun _ : T => F2) ι A) y x =
      (Ω * A) (ρ y) (x ∘ ι) * R y x := by
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_mul, ← sum_agree_off ι x]
  refine sum_congr rfl fun x' _ => ?_
  rw [ManyBody.placeAlong_apply, hM]
  by_cases h : ∀ v, (∀ u, ι u ≠ v) → x v = x' v
  · rw [ite_eq_left fun v hv => (h v hv).symm, ite_eq_left h, hR y x x' h]
    simp only [Function.comp_def]
    ring
  · rw [ite_eq_right fun h' => h fun v hv => (h' v hv).symm, ite_eq_right h, mul_zero]

/-! ### Discarded registers -/

/-- The configuration `y` with the qubits of `R` set to `0`. -/
def zeroOn (R : Finset T) (y : T → F2) : T → F2 := fun t => if t ∈ R then 0 else y t

/-- The vector `χ` on the qubits of `a`, tensored with the vector `v` whose qubits of `a` are
`0`: the state after the qubits of `a` are discarded in the state `χ`. -/
noncomputable def junk {J : Type} [Fintype J] [DecidableEq J] (a : J ↪ T) (χ : (J → F2) → ℂ)
    (v : (T → F2) → ℂ) :
    (T → F2) → ℂ :=
  fun y => χ (y ∘ a) * v (zeroOn (univ.map a) y)

/-- The same for the columns of a matrix. -/
noncomputable def junkMat {J X : Type} [Fintype J] [DecidableEq J] (a : J ↪ T)
    (χ : (J → F2) → ℂ) (M : Matrix (T → F2) X ℂ) :
    Matrix (T → F2) X ℂ :=
  fun y x => χ (y ∘ a) * M (zeroOn (univ.map a) y) x

omit [Fintype T] in
theorem junkMat_mulVec {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] (a : J ↪ T)
    (χ : (J → F2) → ℂ)
    (M : Matrix (T → F2) X ℂ) (ψ : X → ℂ) :
    junkMat a χ M *ᵥ ψ = junk a χ (M *ᵥ ψ) := by
  funext y
  simp only [mulVec, dotProduct, junkMat, junk, mul_sum, mul_assoc]

/-- A vector *vanishes off* `R` if it vanishes at every configuration that is not `0` on `R`. -/
def VanishOff (R : Finset T) (v : (T → F2) → ℂ) : Prop := ∀ y, v y ≠ 0 → ∀ t ∈ R, y t = 0

/-- **Squared norms multiply** when a register is discarded. -/
theorem nsq_junk {J : Type} [Fintype J] [DecidableEq J] (a : J ↪ T) (χ : (J → F2) → ℂ)
    (v : (T → F2) → ℂ) (hv : VanishOff (univ.map a) v) :
    nsq (junk a χ v) = nsq χ * nsq v := by
  set R := univ.map a
  have hnot : ∀ t, t ∉ R → ¬∃ j, a j = t := fun t ht ⟨j, hj⟩ => ht (by simp [R, ← hj])
  let e : (T → F2) ≃ (J → F2) × {y : T → F2 // ∀ t ∈ R, y t = 0} :=
    { toFun := fun y => (y ∘ a, ⟨zeroOn R y, fun t ht => by simp [zeroOn, ht]⟩)
      invFun := fun p => Function.extend a p.1 p.2.val
      left_inv := fun y => by
        funext t
        change Function.extend a (y ∘ a) (zeroOn R y) t = y t
        by_cases ht : t ∈ R
        · obtain ⟨j, -, rfl⟩ := mem_map.1 ht
          exact a.injective.extend_apply _ _ _
        · rw [Function.extend_apply' _ _ _ (hnot t ht)]
          simp [zeroOn, ht]
      right_inv := fun p => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · funext j
          exact a.injective.extend_apply _ _ _
        · funext t
          change zeroOn R (Function.extend a p.1 p.2.val) t = p.2.val t
          simp only [zeroOn]
          split_ifs with ht
          · exact (p.2.property t ht).symm
          · rw [Function.extend_apply' _ _ _ (hnot t ht)] }
  have hsub : ∑ y : {y : T → F2 // ∀ t ∈ R, y t = 0}, Complex.normSq (v y) = nsq v := by
    rw [← Finset.sum_subtype (p := fun y : T → F2 => ∀ t ∈ R, y t = 0)
      (univ.filter fun y : T → F2 => ∀ t ∈ R, y t = 0) (by simp) (fun y => Complex.normSq (v y)),
      sum_filter_of_ne fun y _ hy => hv y fun h => hy (by simp [h]), nsq]
  calc nsq (junk a χ v) = ∑ p : (J → F2) × {y : T → F2 // ∀ t ∈ R, y t = 0},
        Complex.normSq (junk a χ v (e.symm p)) := (e.symm.sum_comp _).symm
    _ = ∑ c : J → F2, ∑ y : {y : T → F2 // ∀ t ∈ R, y t = 0},
        Complex.normSq (χ c) * Complex.normSq (v y) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun c _ => sum_congr rfl fun y _ => ?_
      have h := e.apply_symm_apply (c, y)
      simp only [junk, map_mul]
      congr 3
      · exact congrArg Prod.fst h
      · exact congrArg (fun p => p.2.val) h
    _ = nsq χ * nsq v := by
      rw [nsq, sum_mul]
      exact sum_congr rfl fun c _ => by rw [← mul_sum, hsub]

end FTQCLean.Tower.Noiseless
