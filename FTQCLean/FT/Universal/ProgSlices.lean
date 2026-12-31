/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ProgPrefix
import FTQCLean.FT.Generic.KitPrefix

/-!
# The resets of the program and the slices along a set of qubits

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 1: the
qubits are prepared before they are used) and Section 15.3.

The resets of the program of a circuit with feed-forward lead every vector, whatever the state
before them, to `|0⟩` on the prepared qubits and to the magic state `|T⟩` on the injected qubits
without fault (`FProg.runOps_resetSteps`).

A vector of the qubits `V` is cut along a set `X` of qubits into its slices: the vectors of the
qubits of `X` for the configurations of the qubits outside `X` (`MemTower.splitX`). An operator
supported on `X` acts on every slice by its block on `X` (`MemTower.slice_mulVec_of_isSupportedOn`),
and a vector with `|0⟩` and `|T⟩` on the qubits of `X` has all its slices proportional to the
product state (`MemTower.mem_sliceSub_zt`). These are the vectors of the decoded benign paths of
Section 15.3 at a cut: the state of the qubits of `X` is fixed, the rest is junk.

## Main definitions

* `MemTower.splitX`: the configurations on `X` and outside `X`.
* `MemTower.blockX`: the block on `X` of an operator.
* `MemTower.zt`: the product of `|T⟩` on the qubits of `T` and `|0⟩` on the other qubits of `X`.

## Main statements

* `FProg.runOps_resetSteps`: **the resets of the program.**
* `MemTower.mulVec_mem_sliceSub`: **an operator supported on `X` acts on the slices by its block.**
* `MemTower.mem_sliceSub_zt`: **`|0⟩` and `|T⟩` on the qubits of `X` is a product.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.3.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open MemEC DistillTower QDistill Kit GateTeleportation

/-! ### The resets -/

section Resets

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The resets of a list of distinct qubits**, faults only at injections: from every vector they
lead to `|0⟩` on the prepared qubits and to `|T⟩` on the injected qubits without fault. -/
theorem runOps_resets (J : Finset Q) (F : Q → Prop) (hF : ∀ u, F u → u ∈ J) :
    ∀ (U : List Q), U.Nodup → ∀ (r : Q → F2) (N : Matrix (Q → F2) (Q → F2) ℂ),
      N ∈ runOps (U.map fun u => ((resetK J u).op, F u, (0 : F2))) r → ∀ y : (Q → F2) → ℂ,
        (∀ u ∈ U, u ∉ J → ZeroAt (N *ᵥ y) u) ∧ (∀ u ∈ U, u ∈ J → ¬ F u → FacT (N *ᵥ y) u)
  | [], _, _, _, _, _ => ⟨fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | u :: U, hnd, r, N, hN, y => by
    rw [List.map_cons, runOps_cons] at hN
    rw [List.nodup_cons] at hnd
    have hsupp : ∀ s ∈ U.map fun u => ((resetK J u).op, F u, (0 : F2)),
        s.1.supp ⊆ U.toFinset := fun s hs => by
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hs
      change (resetK J u').supp ⊆ _
      rw [supp_resetK, Finset.singleton_subset_iff]
      exact List.mem_toFinset.2 hu'
    have hu : u ∉ U.toFinset := by simpa using hnd.1
    revert y
    refine Submodule.mul_induction_on hN (fun M hM K hK y => ?_) (fun N N' h h' y => ?_)
    · rw [← Matrix.mulVec_mulVec]
      obtain ⟨ih0, ihT⟩ := runOps_resets J F hF U hnd.2 _ M hM (K *ᵥ y)
      have hMs : M.IsSupportedOn (X := fun _ : Q => F2) U.toFinset :=
        isSupportedOn_of_mem_runOps hsupp hM
      refine ⟨fun u' hu' hJ => ?_, fun u' hu' hJ hFu => ?_⟩
      · rcases List.mem_cons.1 hu' with rfl | hu'
        · have hK' : K ∈ (QK.prep u').op.sp (F u') r 0 := by simpa [resetK, hJ] using hK
          exact zeroAt_mulVec hMs hu (zeroAt_of_mem_sp (fun h => hJ (hF _ h)) hK' y)
        · exact ih0 u' hu' hJ
      · rcases List.mem_cons.1 hu' with rfl | hu'
        · have hK' : K ∈ (QK.inj u').op.sp (F u') r 0 := by simpa [resetK, hJ] using hK
          exact facT_mulVec hMs hu (facT_of_mem_sp hFu hK' y)
        · exact ihT u' hu' hJ hFu
    · rw [Matrix.add_mulVec]
      exact ⟨fun u' hu' hJ => zeroAt_add ((h y).1 u' hu' hJ) ((h' y).1 u' hu' hJ),
        fun u' hu' hJ hFu => facT_add ((h y).2 u' hu' hJ hFu) ((h' y).2 u' hu' hJ hFu)⟩

end Resets

namespace FProg

open CSSTower HTower STower MTower SteaneCh

variable {Out : Type} (A : FCircuit Out)

/-- **The resets of the program before the step `c`**, faults only at injections: from every
vector they lead to `|0⟩` on the prepared qubits reset before `c` and to `|T⟩` on the injected
qubits reset before `c` without fault. -/
theorem runOps_resetSteps (J : Finset A.C.Q) (θ : A.C.L → ℕ) (c : ℕ) (F : UQ A → Prop)
    (hF : ∀ u, F u → u ∈ J.map ⟨Sum.inl, Sum.inl_injective⟩) {r : UQ A → F2}
    {N : Matrix (UQ A → F2) (UQ A → F2) ℂ} (hN : N ∈ runOps (resetSteps A J θ c F) r)
    (y : (UQ A → F2) → ℂ) :
    (∀ u, resetT A θ u < c → u ∉ J.map ⟨Sum.inl, Sum.inl_injective⟩ → ZeroAt (N *ᵥ y) u) ∧
      ∀ u, resetT A θ u < c → u ∈ J.map ⟨Sum.inl, Sum.inl_injective⟩ → ¬ F u →
        FacT (N *ᵥ y) u := by
  have hm : ∀ u, u ∈ (Finset.univ : Finset (UQ A)).toList.filter
      (fun u => decide (resetT A θ u < c)) ↔ resetT A θ u < c := fun u => by simp
  obtain ⟨h0, hT⟩ := runOps_resets _ F hF _ ((Finset.nodup_toList _).filter _) r N hN y
  exact ⟨fun u hu hJ => h0 u ((hm u).2 hu) hJ, fun u hu hJ hFu => hT u ((hm u).2 hu) hJ hFu⟩

end FProg

/-! ### The slices along a set of qubits -/

section Split

variable {V : Type} [DecidableEq V] (X : Finset V)

/-- **The configurations on `X` and outside `X`.** -/
def splitX : (V → F2) ≃ ({v // v ∈ X} → F2) × ({v // v ∉ X} → F2) :=
  Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => F2

theorem splitX_symm_of_mem (x : {v // v ∈ X} → F2) (z : {v // v ∉ X} → F2) {v : V}
    (h : v ∈ X) : (splitX X).symm (x, z) v = x ⟨v, h⟩ := by
  simp [splitX, h]

theorem splitX_symm_of_not_mem (x : {v // v ∈ X} → F2) (z : {v // v ∉ X} → F2) {v : V}
    (h : v ∉ X) : (splitX X).symm (x, z) v = z ⟨v, h⟩ := by
  simp [splitX, h]

/-- **The block on `X` of an operator**: its entries between configurations that are `0`
outside `X`. -/
def blockX (N : Matrix (V → F2) (V → F2) ℂ) : Matrix ({v // v ∈ X} → F2) ({v // v ∈ X} → F2) ℂ :=
  fun x x' => N ((splitX X).symm (x, 0)) ((splitX X).symm (x', 0))

variable [Fintype V]

/-- **An operator supported on `X` acts on every slice by its block on `X`.** -/
theorem slice_mulVec_of_isSupportedOn {N : Matrix (V → F2) (V → F2) ℂ}
    (hN : N.IsSupportedOn (X := fun _ : V => F2) X) (w : (V → F2) → ℂ)
    (z : {v // v ∉ X} → F2) :
    slice (splitX X) z (N *ᵥ w) = blockX X N *ᵥ slice (splitX X) z w := by
  funext x
  change (N *ᵥ w) ((splitX X).symm (x, z)) =
    ∑ x', blockX X N x x' * w ((splitX X).symm (x', z))
  rw [mulVec, dotProduct, ← (splitX X).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single z]
  · refine congrArg (· * _) (hN.apply_eq (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_)
    · rw [splitX_symm_of_mem X _ _ hv, splitX_symm_of_mem X _ _ hv]
    · rw [splitX_symm_of_mem X _ _ hv, splitX_symm_of_mem X _ _ hv]
    · simp only [splitX_symm_of_not_mem X _ _ hv]
  · intro z' _ hz'
    obtain ⟨v, hv⟩ := Function.ne_iff.1 (Ne.symm hz')
    rw [hN.apply_eq_zero (v := v.val) v.property (by
      rw [splitX_symm_of_not_mem X _ _ v.property, splitX_symm_of_not_mem X _ _ v.property]
      exact hv), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **An operator supported on `X` acts on the slices by its block**: the vectors whose slices
are multiples of `α` go to vectors whose slices are multiples of the block applied to `α`. -/
theorem mulVec_mem_sliceSub {N : Matrix (V → F2) (V → F2) ℂ}
    (hN : N.IsSupportedOn (X := fun _ : V => F2) X) {α : ({v // v ∈ X} → F2) → ℂ}
    {w : (V → F2) → ℂ} (hw : w ∈ sliceSub (splitX X) (ℂ ∙ α)) :
    N *ᵥ w ∈ sliceSub (splitX X) (ℂ ∙ (blockX X N *ᵥ α)) := by
  refine (mem_sliceSub _).2 fun z => ?_
  rw [slice_mulVec_of_isSupportedOn X hN]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((mem_sliceSub _).1 hw z)
  rw [← hc, Matrix.mulVec_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

/-- **The product of `|T⟩` on the qubits of `T` and `|0⟩` on the other qubits of `X`.** -/
noncomputable def zt (T : Finset V) (x : {v // v ∈ X} → F2) : ℂ :=
  ∏ v : {v // v ∈ X}, if v.val ∈ T then magicStateT (x v) else if x v = 0 then 1 else 0

omit [Fintype V] in
/-- **`|0⟩` and `|T⟩` on the qubits of `X` is a product**: the slices of a vector with `|T⟩` on
the qubits of `X ∩ T` and `|0⟩` on the other qubits of `X` are multiples of `zt X T`. -/
theorem mem_sliceSub_zt (T : Finset V) {w : (V → F2) → ℂ}
    (h0 : ∀ v ∈ X, v ∉ T → ZeroAt w v) (hT : ∀ v ∈ X, v ∈ T → FacT w v) :
    w ∈ sliceSub (splitX X) (ℂ ∙ zt X T) := by
  set S := X.filter (· ∈ T) with hS
  have hP : (∏ _q ∈ S, magicStateT 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => Distillation.magicStateT_apply_ne_zero 0
  refine (mem_sliceSub _).2 fun z => Submodule.mem_span_singleton.2
    ⟨w ((splitX X).symm (0, z)) / ∏ _q ∈ S, magicStateT 0, funext fun x => ?_⟩
  change _ * zt X T x = w ((splitX X).symm (x, z))
  by_cases hx : ∀ v : {v // v ∈ X}, v.val ∉ T → x v = 0
  · have hp := facT_prod S (fun q hq => by
      rw [hS, Finset.mem_filter] at hq
      exact hT q hq.1 hq.2) ((splitX X).symm (x, z))
    have hr : Finset.piecewise S 0 ((splitX X).symm (x, z)) = (splitX X).symm (0, z) := by
      funext v
      by_cases hv : v ∈ X
      · rw [splitX_symm_of_mem X _ _ hv]
        by_cases hvT : v ∈ T
        · simp [Finset.piecewise, hS, hv, hvT]
        · simp only [Finset.piecewise, Pi.zero_apply, hS, Finset.mem_filter, hv, hvT, and_false,
            ↓reduceIte]
          rw [splitX_symm_of_mem X _ _ hv]
          exact hx ⟨v, hv⟩ hvT
      · simp only [Finset.piecewise, Pi.zero_apply, hS, Finset.mem_filter, hv, false_and,
          ↓reduceIte]
        rw [splitX_symm_of_not_mem X _ _ hv, splitX_symm_of_not_mem X _ _ hv]
    have hz : zt X T x = ∏ q ∈ S, magicStateT ((splitX X).symm (x, z) q) := by
      rw [zt, hS, Finset.prod_filter, ← Finset.prod_coe_sort X]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [splitX_symm_of_mem X _ _ v.property]
      by_cases hvT : v.val ∈ T
      · simp [hvT]
      · simp [hvT, hx v hvT]
    rw [hr] at hp
    rw [hz, eq_div_of_mul_eq hP hp]
    ring
  · push Not at hx
    obtain ⟨v, hvT, hv⟩ := hx
    have hzt : zt X T x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hvT, hv])
    rw [hzt, mul_zero, h0 v.val v.property hvT _ (by rwa [splitX_symm_of_mem X _ _ v.property])]

end Split

end MemTower

end HilbertMB
