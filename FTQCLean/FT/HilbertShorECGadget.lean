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

/-! ### Trace preservation of circuits with records -/

section Circuits

universe u

/-- Decidable equality of the locations of `n` circuits in a row. -/
@[instance_reducible] def SeqLoc.decEq (L : Type u) [DecidableEq L] :
    (n : ℕ) → DecidableEq (SeqLoc L n)
  | 0 => fun a => (show PEmpty from a).elim
  | n + 1 => @instDecidableEqSum _ _ (SeqLoc.decEq L n) _

instance (L : Type u) [DecidableEq L] (n : ℕ) : DecidableEq (SeqLoc L n) := SeqLoc.decEq L n

variable {Q ι : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]

/-- **A trace-preserving circuit with records.** For every choice of trace-preserving CP maps at
the locations, given by Kraus operators supported on the qubits of the locations, the Kraus
operators of the circuit, over all its records `r` and all choices `a` of a Kraus operator per
location, form a trace-preserving family. -/
def IsTPGadget {T L : Type*} [Fintype T] [Fintype L] [DecidableEq L]
    (G : T → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ)) : Prop :=
  ∀ (A : L → Type) [∀ l, Fintype (A l)] (K : ∀ l, A l → Matrix (Q → F2) (Q → F2) ℂ),
    (∀ l, ∑ a, (K l a)ᴴ * K l a = 1) →
    (∀ r l a, ManyBody.IsSupportedOn (K l a) ((G r).supp l)) →
    ∑ r, ∑ a : (∀ l, A l), ((G r).krausOp K a)ᴴ * (G r).krausOp K a = 1

theorem sum_conj_mul_of_tp₂ {X Y Z I J₁ J₂ : Type*} [Fintype Y] [Fintype Z] [Fintype I]
    [Fintype J₁] [Fintype J₂] [DecidableEq Y] (f : I → Matrix Y X ℂ)
    (g : I → J₁ → J₂ → Matrix Z Y ℂ) (hg : ∀ i, ∑ j₁, ∑ j₂, (g i j₁ j₂)ᴴ * g i j₁ j₂ = 1) :
    ∑ i, ∑ j₁, ∑ j₂, (g i j₁ j₂ * f i)ᴴ * (g i j₁ j₂ * f i) = ∑ i, (f i)ᴴ * f i := by
  have h := sum_conj_mul_of_tp f (fun i (p : J₁ × J₂) => g i p.1 p.2) fun i => by
    rw [Fintype.sum_prod_type]; exact hg i
  simpa only [Fintype.sum_prod_type] using h

/-- The Kraus operators of a circuit after another split into those of the two parts. -/
theorem sum_krausOp_then {L₁ L₂ : Type*} [Fintype L₁] [DecidableEq L₁] [Fintype L₂]
    [DecidableEq L₂] (A : LocGadget Q L₁ (Matrix (ι → F2) (ι → F2) ℂ))
    (B : LocGadget Q L₂ (Matrix (ι → F2) (ι → F2) ℂ)) (Aty : L₁ ⊕ L₂ → Type)
    [∀ l, Fintype (Aty l)] (K : ∀ l, Aty l → Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ a : (∀ l, Aty l), ((thenGadget A B).krausOp K a)ᴴ * (thenGadget A B).krausOp K a =
      ∑ a₁ : (∀ l, Aty (Sum.inl l)), ∑ a₂ : (∀ l, Aty (Sum.inr l)),
        (B.krausOp (fun l => K (Sum.inr l)) a₂ * A.krausOp (fun l => K (Sum.inl l)) a₁)ᴴ *
          (B.krausOp (fun l => K (Sum.inr l)) a₂ * A.krausOp (fun l => K (Sum.inl l)) a₁) := by
  rw [← (Equiv.sumPiEquivProdPi Aty).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Trace preservation of one circuit after another**, the second chosen from the records of
the first. -/
theorem IsTPGadget.then {T₁ T₂ L₁ L₂ : Type*} [Fintype T₁] [Fintype T₂] [Nonempty T₂]
    [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂]
    {A : T₁ → LocGadget Q L₁ (Matrix (ι → F2) (ι → F2) ℂ)}
    {B : T₁ → T₂ → LocGadget Q L₂ (Matrix (ι → F2) (ι → F2) ℂ)} (hA : IsTPGadget A)
    (hB : ∀ r, IsTPGadget (B r)) :
    IsTPGadget fun p : T₁ × T₂ => thenGadget (A p.1) (B p.1 p.2) := by
  intro Aty _ K hK hS
  rw [Fintype.sum_prod_type]
  simp only [sum_krausOp_then]
  have h1 : ∀ r₁, ∑ r₂ : T₂, ∑ a₁ : (∀ l, Aty (Sum.inl l)), ∑ a₂ : (∀ l, Aty (Sum.inr l)),
      ((B r₁ r₂).krausOp (fun l => K (Sum.inr l)) a₂ *
        (A r₁).krausOp (fun l => K (Sum.inl l)) a₁)ᴴ *
      ((B r₁ r₂).krausOp (fun l => K (Sum.inr l)) a₂ *
        (A r₁).krausOp (fun l => K (Sum.inl l)) a₁) =
      ∑ a₁ : (∀ l, Aty (Sum.inl l)), ((A r₁).krausOp (fun l => K (Sum.inl l)) a₁)ᴴ *
        (A r₁).krausOp (fun l => K (Sum.inl l)) a₁ := fun r₁ => by
    rw [Finset.sum_comm]
    exact sum_conj_mul_of_tp₂ _ (fun _ r₂ a₂ => (B r₁ r₂).krausOp (fun l => K (Sum.inr l)) a₂)
      fun _ => hB r₁ (fun l => Aty (Sum.inr l)) (fun l => K (Sum.inr l)) (fun l => hK _)
        fun r₂ l a => hS (r₁, r₂) (Sum.inr l) a
  simp only [h1]
  exact hA (fun l => Aty (Sum.inl l)) (fun l => K (Sum.inl l)) (fun l => hK _)
    fun r₁ l a => hS (r₁, Classical.arbitrary T₂) (Sum.inl l) a

end Circuits

end AncCircuit

end PauliFrame
