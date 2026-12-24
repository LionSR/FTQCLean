/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SafeSwap.Reach
import FTQCLean.FT.SafeSwap.View
import FTQCLean.FT.Universal.Translate

/-!
# Vectors on wires that hold data qubits and ancillas

Gottesman, Section 15.2.1: in a circuit with safe SWAPs the value of the ancillas is irrelevant. For
wires `W` that hold the data qubits `D` and the ancillas `A` as given by `e : W ≃ D ⊕ A`, `slc e R`
is the space of the vectors on the wires whose parts with the ancillas in any fixed configuration
lie in the subspace `R` of vectors on the data. Three operations keep a vector in such a space:

* an operator on some wires, if `R` is closed under the operators on the data qubits they hold
  (`mulVec_mem_slc`): nothing is required for the wires that hold ancillas;
* a SWAP gate, which moves the contents (`swap_mulVec_mem_slc`), here as three `CNOT`s;
* an operator on the data applied to the wires that hold them (`lift_mulVec_mem_slc`), which takes
  `slc e R` to `slc e R'` if it takes `R` to `R'`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC BlockCode Kit SafeSwap

namespace MemTower

/-! ### Locations on other wires -/

section At

variable {D W : Type}

/-- **A location acting on the wires that hold its qubits**: the qubit `q` is on the wire `ι q`, the
classical memory slot of `q` is that of the wire `hm q`. -/
def QK.at (ι hm : D → W) : QK D → QK W
  | .prep q => .prep (ι q)
  | .had q => .had (ι q)
  | .cx q q' => .cx (ι q) (ι q')
  | .measZ q => .measZ (ι q)
  | .measX q => .measX (ι q)
  | .pauli q f => .pauli (ι q) fun m => f (m ∘ hm)
  | .phase q f => .phase (ι q) fun m => f (m ∘ hm)
  | .inj q => .inj (ι q)

variable [DecidableEq D] [DecidableEq W]

theorem QK.supp_at (ι hm : D → W) (a : QK D) : (a.at ι hm).supp = a.supp.image ι := by
  cases a <;> simp [QK.at, QK.supp, QK.op, QOp.supp, image_insert]

theorem QK.isPlaced_at {ι : D ↪ W} {hm : D → W} (hhm : Function.Injective hm) {a : QK D}
    (h : a.wr.Nonempty → ∀ q ∈ a.supp, ι q = hm q) :
    a.op.IsPlaced ι (fun m : W → F2 => m ∘ hm) (a.at ι hm).op := by
  have key : ∀ q, ι q = hm q → ∀ (r : W → F2) (x : F2),
      Function.update r (ι q) x ∘ hm = Function.update (r ∘ hm) q x := by
    intro q hq r x
    rw [hq]
    funext q'
    by_cases hqq : q' = q
    · subst hqq
      simp
    · simp [Function.update_of_ne hqq, Function.update_of_ne (hhm.ne hqq)]
  cases a with
  | prep q => rfl
  | had q => rfl
  | cx q q' => exact ⟨rfl, rfl⟩
  | measZ q => exact ⟨rfl, key q (h (by simp [QK.wr]) q (by simp [QK.supp, QK.op, QOp.supp]))⟩
  | measX q => exact ⟨rfl, key q (h (by simp [QK.wr]) q (by simp [QK.supp, QK.op, QOp.supp]))⟩
  | pauli q f => exact ⟨rfl, fun _ => rfl⟩
  | phase q f => exact ⟨rfl, fun _ => rfl⟩
  | inj q => rfl

end At

/-! ### The bits of the outcomes -/

theorem _root_.HilbertMB.MemEC.QOp.IsPlaced.canShow {V V' R R' : Type} {ι : V ↪ V'} {ρ : R' → R}
    {a : QOp V R} {a' : QOp V' R'} (h : a.IsPlaced ι ρ a') {x : F2} (hx : a'.CanShow x) :
    a.CanShow x := by
  cases a <;> cases a' <;> first | exact False.elim h | exact hx

/-! ### Slices -/

variable {W D A : Type}

theorem contents_symm_apply (e : W ≃ D ⊕ A) (y : D → F2) (z : A → F2) (w : W) :
    (contents e).symm (y, z) w = Sum.elim y z (e w) := rfl

/-- **The vectors on the wires whose parts with the ancillas in a fixed configuration lie in `R`**,
the wire `w` holding `e w`. -/
def slc (e : W ≃ D ⊕ A) (R : Submodule ℂ ((D → F2) → ℂ)) : Submodule ℂ ((W → F2) → ℂ) where
  carrier := {v | ∀ z : A → F2, (fun y => v ((contents e).symm (y, z))) ∈ R}
  add_mem' h h' z := R.add_mem (h z) (h' z)
  zero_mem' _ := R.zero_mem
  smul_mem' c _ h z := R.smul_mem c (h z)

theorem mem_slc {e : W ≃ D ⊕ A} {R : Submodule ℂ ((D → F2) → ℂ)} {v : (W → F2) → ℂ} :
    v ∈ slc e R ↔ ∀ z : A → F2, (fun y => v ((contents e).symm (y, z))) ∈ R := Iff.rfl

theorem slc_mono (e : W ≃ D ⊕ A) {R R' : Submodule ℂ ((D → F2) → ℂ)} (h : R ≤ R') :
    slc e R ≤ slc e R' := fun _ hv z => h (hv z)

theorem slc_top (e : W ≃ D ⊕ A) : slc e ⊤ = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

variable [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]

/-- **An operator on one wire**: it acts on the data qubit on the wire, or it only combines the
parts with different ancillas. -/
theorem closedAt_slc {e : W ≃ D ⊕ A} {R : Submodule ℂ ((D → F2) → ℂ)} {w : W}
    (h : ∀ d, e w = Sum.inl d → ClosedAt R d) : ClosedAt (slc e R) w := by
  classical
  intro N hN v hv z
  rw [CompiledEC.eq_place1_res hN 0]
  set M := CompiledEC.res w 0 N
  rcases hw : e w with d | a
  · have h1 : (fun y => (place1 w M *ᵥ v) ((contents e).symm (y, z))) =
        place1 d M *ᵥ fun y => v ((contents e).symm (y, z)) := by
      funext y
      rw [place1_mulVec_apply, place1_mulVec_apply]
      refine sum_congr rfl fun b _ => ?_
      rw [contents_symm_apply, hw]
      congr 2
      funext w'
      by_cases hww : w' = w
      · subst hww
        rw [Function.update_self, contents_symm_apply, hw, Sum.elim_inl, Function.update_self]
      · rw [Function.update_of_ne hww, contents_symm_apply, contents_symm_apply]
        rcases hw' : e w' with d' | a'
        · have hd : d' ≠ d := fun hd => hww (e.injective (by rw [hw', hw, hd]))
          rw [Sum.elim_inl, Sum.elim_inl, Function.update_of_ne hd]
        · rfl
    rw [h1]
    exact h d hw _ (isSupportedOn_place1 d M) _ (hv z)
  · have h1 : (fun y => (place1 w M *ᵥ v) ((contents e).symm (y, z))) =
        ∑ b, M (z a) b • fun y => v ((contents e).symm (y, Function.update z a b)) := by
      funext y
      rw [place1_mulVec_apply, Finset.sum_apply]
      refine sum_congr rfl fun b _ => ?_
      rw [contents_symm_apply, hw, Pi.smul_apply, smul_eq_mul, Sum.elim_inr]
      congr 2
      funext w'
      by_cases hww : w' = w
      · subst hww
        rw [Function.update_self, contents_symm_apply, hw, Sum.elim_inr, Function.update_self]
      · rw [Function.update_of_ne hww, contents_symm_apply, contents_symm_apply]
        rcases hw' : e w' with d' | a'
        · rfl
        · have hd : a' ≠ a := fun hd => hww (e.injective (by rw [hw', hw, hd]))
          rw [Sum.elim_inr, Sum.elim_inr, Function.update_of_ne hd]
    rw [h1]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hv _)

/-- **An operator on wires damages only the data qubits they hold.** -/
theorem mulVec_mem_slc {e : W ≃ D ⊕ A} {R : Submodule ℂ ((D → F2) → ℂ)} {T : Finset W}
    (h : ∀ w ∈ T, ∀ d, e w = Sum.inl d → ClosedAt R d) {N : Matrix (W → F2) (W → F2) ℂ}
    (hN : Matrix.IsSupportedOn (X := fun _ : W => F2) N T) {v : (W → F2) → ℂ}
    (hv : v ∈ slc e R) : N *ᵥ v ∈ slc e R :=
  ClosedAt.mulVec_mem (fun w hw => closedAt_slc (h w hw)) hN hv

/-! ### SWAP gates -/

/-- The operator of a SWAP gate made of three `CNOT`s. -/
noncomputable def swapM (u v : W) : Matrix (W → F2) (W → F2) ℂ :=
  cxQ u v * (cxQ v u * cxQ u v)

theorem swapM_mulVec_apply {u v : W} (h : u ≠ v) (φ : (W → F2) → ℂ) (x : W → F2) :
    (swapM u v *ᵥ φ) x = φ (x ∘ Equiv.swap u v) := by
  rw [swapM, ← mulVec_mulVec, ← mulVec_mulVec, cxQ, cxQ,
    permM_mulVec_apply (cxMap_cxMap h), permM_mulVec_apply (cxMap_cxMap h.symm),
    permM_mulVec_apply (cxMap_cxMap h)]
  congr 1
  funext w
  have h2 : ∀ a b : F2, a + b + b = a := fun a b => by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  by_cases hu : w = u
  · subst hu
    simp only [cxMap, Function.comp_apply, Equiv.swap_apply_left, Function.update_self,
      Function.update_of_ne h, Function.update_of_ne h.symm]
    rw [add_comm (x v), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · by_cases hv : w = v
    · subst hv
      simp only [cxMap, Function.comp_apply, Equiv.swap_apply_right, Function.update_self,
        Function.update_of_ne h, Function.update_of_ne hu]
      generalize x w = a
      generalize x u = b
      revert a b
      decide
    · simp only [cxMap, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hu hv,
        Function.update_of_ne hu, Function.update_of_ne hv]

omit [Fintype D] [DecidableEq D] in
/-- **A SWAP gate moves the contents of its wires.** -/
theorem swapM_mulVec_mem_slc {e : W ≃ D ⊕ A} {R : Submodule ℂ ((D → F2) → ℂ)} {u v : W}
    (h : u ≠ v) {φ : (W → F2) → ℂ} (hφ : φ ∈ slc e R) :
    swapM u v *ᵥ φ ∈ slc ((Equiv.swap u v).trans e) R := by
  intro z
  refine (congrArg (· ∈ R) (funext fun y => ?_)).mp (hφ z)
  rw [swapM_mulVec_apply h]
  congr 1
  funext w
  rw [Function.comp_apply, contents_symm_apply, contents_symm_apply, Equiv.trans_apply,
    Equiv.swap_apply_self]

/-- The operator of a SWAP gate acts on its two wires. -/
theorem isSupportedOn_swapM (u v : W) :
    Matrix.IsSupportedOn (X := fun _ : W => F2) (swapM u v) {u, v} := by
  have h1 : ∀ a b : W, Matrix.IsSupportedOn (X := fun _ : W => F2) (cxQ a b) {a, b} := fun a b =>
    (QOp.cx a b : QOp W Unit).isSupportedOn_gate () ()
  refine (h1 u v).mul (Matrix.IsSupportedOn.mul ?_ (h1 u v))
  rw [Finset.pair_comm]
  exact h1 v u

theorem swapM_mul_self {u v : W} (h : u ≠ v) : swapM u v * swapM u v = 1 := by
  refine Matrix.mulVec_injective (funext fun φ => funext fun x => ?_)
  rw [← mulVec_mulVec, swapM_mulVec_apply h, swapM_mulVec_apply h, one_mulVec]
  congr 1
  funext w
  simp

/-! ### Locations on the data -/

/-- **An operator on the data applied to the wires that hold them** acts on the parts with fixed
ancillas. -/
theorem lift_mulVec_mem_slc [Finite A] {e : W ≃ D ⊕ A} {ι : D ↪ W} (hι : ∀ d, e (ι d) = Sum.inl d)
    {R R' : Submodule ℂ ((D → F2) → ℂ)} {N : Matrix (D → F2) (D → F2) ℂ}
    (hN : ∀ v ∈ R, N *ᵥ v ∈ R') {v : (W → F2) → ℂ} (hv : v ∈ slc e R) :
    lift ι N *ᵥ v ∈ slc e R' := by
  classical
  have := Fintype.ofFinite A
  intro z
  refine (congrArg (· ∈ R') (funext fun y => ?_)).mp (hN _ (hv z))
  rw [mulVec, mulVec, dotProduct, dotProduct, ← (contents e).symm.sum_comp, Fintype.sum_prod_type]
  have hι' : ∀ (y : D → F2) (z : A → F2), (contents e).symm (y, z) ∘ ι = y := by
    intro y z
    funext d
    rw [Function.comp_apply, contents_symm_apply, hι, Sum.elim_inl]
  refine sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single z]
  · rw [lift_apply, hι', hι', ite_eq_left]
    intro w hw
    rw [contents_symm_apply, contents_symm_apply]
    rcases hw' : e w with d | a
    · exact absurd (e.injective ((hι d).trans hw'.symm)) (hw d)
    · rfl
  · intro z' _ hz
    rw [lift_apply, ite_eq_right, zero_mul]
    intro hall
    refine hz (funext fun a => ?_)
    have h1 := hall (e.symm (Sum.inr a)) fun d hd => by
      have := hι d
      rw [hd, Equiv.apply_symm_apply] at this
      cases this
    rw [contents_symm_apply, contents_symm_apply, Equiv.apply_symm_apply] at h1
    exact h1.symm
  · exact fun h => absurd (mem_univ z) h

end MemTower

end HilbertMB
