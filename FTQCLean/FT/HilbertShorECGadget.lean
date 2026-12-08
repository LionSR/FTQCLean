/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertShorEC
import FTQCLean.FT.HierarchyTeleportation
import FTQCLean.FT.Gadget.BranchwiseEC

/-!
# The Shor EC circuit as a gadget: trace preservation, (EC-A) and (EC-B)
-/

open Finset Matrix

namespace PauliFrame

namespace AncCircuit

open ECCircuit

/-! ### Trace-preserving families -/

section Generic

variable {X Y Z I J : Type*} [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

/-- Following a family by a trace-preserving family keeps the total `∑ f† f`. -/
theorem sum_conj_mul_of_tp (f : I → Matrix Y X ℂ) (g : I → J → Matrix Z Y ℂ) [DecidableEq Y]
    (hg : ∀ i, ∑ j, (g i j)ᴴ * g i j = 1) :
    ∑ i, ∑ j, (g i j * f i)ᴴ * (g i j * f i) = ∑ i, (f i)ᴴ * f i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j, (g i j * f i)ᴴ * (g i j * f i) = (f i)ᴴ * (∑ j, (g i j)ᴴ * g i j) * f i := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (f i)ᴴ * f i := by rw [hg i, Matrix.mul_one]

/-- **Products of trace-preserving families.** The ordered product of one Kraus operator of a
trace-preserving family at each position is a trace-preserving family. -/
theorem sum_conj_listProd_ofFn {n' : Type*} [Fintype n'] [DecidableEq n'] :
    ∀ (n : ℕ) (B : Fin n → Type*) [∀ k, Fintype (B k)] (K : ∀ k, B k → Matrix n' n' ℂ),
      (∀ k, ∑ b, (K k b)ᴴ * K k b = 1) →
      ∑ b : (∀ k, B k), ((List.ofFn fun k => K k (b k)).prod)ᴴ *
        (List.ofFn fun k => K k (b k)).prod = 1
  | 0, B, _, K, _ => by simp
  | n + 1, B, _, K, hK => by
    rw [← (Fin.consEquiv B).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons]
    rw [sum_conj_mul_of_tp (fun y : (∀ i, B i.succ) => (List.ofFn fun k => K k.succ (y k)).prod)
      (fun _ x => K 0 x) (fun _ => hK 0)]
    exact sum_conj_listProd_ofFn n (fun i => B i.succ) (fun k => K k.succ) fun k => hK k.succ

/-- **A layer of trace-preserving faults is trace preserving.** -/
theorem sum_conj_prodML {L n' : Type*} [Fintype L] [DecidableEq L] [Fintype n'] [DecidableEq n']
    (A : L → Type*) [∀ l, Fintype (A l)] (K : ∀ l, A l → Matrix n' n' ℂ)
    (hK : ∀ l, ∑ a, (K l a)ᴴ * K l a = 1) :
    ∑ a : (∀ l, A l), (prodML L _ fun l => K l (a l))ᴴ * (prodML L _ fun l => K l (a l)) = 1 := by
  simp only [prodML_apply]
  rw [← (Equiv.piCongrLeft' A (Fintype.equivFin L)).symm.sum_comp]
  have he : ∀ (b : ∀ k, A ((Fintype.equivFin L).symm k)) k,
      (Equiv.piCongrLeft' A (Fintype.equivFin L)).symm b ((Fintype.equivFin L).symm k) = b k :=
    fun b k => Equiv.piCongrLeft'_symm_apply_apply A _ b k
  simp only [he]
  set e := Fintype.equivFin L
  exact sum_conj_listProd_ofFn _ (fun k => A (e.symm k)) (fun k => K (e.symm k))
    fun k => hK _

end Generic

/-! ### Restriction of trace-preserving faults to a sub-register -/

section Restrict

variable {Q Q₁ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁]
  {e : Q₁ → Q}

omit [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] in
theorem extendZero_apply (he : Function.Injective e) (u : Q₁ → F2) (a : Q₁) :
    extendZero e u (e a) = u a := by
  simp [extendZero, he.extend_apply]

omit [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] in
theorem extendZero_injective (he : Function.Injective e) :
    Function.Injective (extendZero e) := fun u v h => funext fun a => by
  rw [← extendZero_apply he u a, ← extendZero_apply he v a, h]

omit [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] in
theorem extendZero_apply_of_notMem (u : Q₁ → F2) {q : Q} (hq : q ∉ Set.range e) :
    extendZero e u q = 0 := by
  simp [extendZero, Function.extend_apply' _ _ _ (by simpa using hq)]

/-- **Restriction is multiplicative on operators supported on the sub-register.** -/
theorem restrictLin_mul (he : Function.Injective e) {D : Finset Q}
    (hD : ∀ q ∈ D, q ∈ Set.range e) {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : ManyBody.IsSupportedOn M D) (N : Matrix (Q → F2) (Q → F2) ℂ) :
    restrictLin e (M * N) = restrictLin e M * restrictLin e N := by
  ext u v
  simp only [restrictLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (extendZero e) (extendZero_injective he) _ _
    (fun w hw => ?_) fun w => rfl).symm
  have hq : ∃ q ∉ Set.range e, w q ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hw ⟨fun a => w (e a), funext fun q => ?_⟩
    by_cases hqe : q ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hqe
      exact extendZero_apply he _ a
    · rw [extendZero_apply_of_notMem _ hqe, hcon q hqe]
  obtain ⟨q, hqe, hwq⟩ := hq
  rw [hM.1 _ _ ⟨q, fun h => hqe (hD q h), by
    rw [extendZero_apply_of_notMem _ hqe]; exact fun h => hwq h.symm⟩, zero_mul]

omit [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁] in
theorem restrictLin_conjTranspose (M : Matrix (Q → F2) (Q → F2) ℂ) :
    restrictLin e Mᴴ = (restrictLin e M)ᴴ := by
  ext u v
  simp [restrictLin]

omit [DecidableEq Q] [DecidableEq Q₁] in
theorem restrictLin_one (he : Function.Injective e) :
    restrictLin e (1 : Matrix (Q → F2) (Q → F2) ℂ) = 1 := by
  ext u v
  simp only [restrictLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply,
    (extendZero_injective he).eq_iff]

/-- **The restriction of a trace-preserving family supported on the sub-register is trace
preserving.** -/
theorem sum_conj_restrictLin (he : Function.Injective e) {D : Finset Q}
    (hD : ∀ q ∈ D, q ∈ Set.range e) {A : Type*} [Fintype A]
    (K : A → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∑ a, (K a)ᴴ * K a = 1)
    (hsupp : ∀ a, ManyBody.IsSupportedOn (K a) D) :
    ∑ a, (restrictLin e (K a))ᴴ * restrictLin e (K a) = 1 := by
  simp only [← restrictLin_conjTranspose, ← restrictLin_mul he hD (hsupp _).conjTranspose,
    ← map_sum, hK, restrictLin_one he]

end Restrict

end AncCircuit

end PauliFrame
