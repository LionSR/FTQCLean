/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.PatchCodeSpace

/-!
# Waiting patches

In the noise model of Section 17.3.5 every data qubit has an error with probability `p` in every
time step, also when no operation acts on it. While an operation of the library acts on one or two
patches, the other patches of the register therefore undergo noisy memory. This file provides it
as a gadget that realizes `skip`.

* `WaitSlot d`, `WaitRec d`: the fault slots and the records of one block of memory of one patch,
  that is of the `d` rounds of an operation: `X` and `Z` errors of the data qubits in every
  round, flips of the reported checks, the last round perfect. The memory of the library
  (`memoryStepXZ`) acts on two patches; the partner is an auxiliary patch in `|0̄⟩`, read out at
  the end, as in the preparation `prepZero`.
* `waitOp`, `sum_vecNormSq_waitOp`, `waitOp_mem`, `waitOp_law`: its operators on one patch are a
  complete Kraus family, they end in the code space, and unless a decoder fails they multiply every
  code state by a number.
* `waitGadget k`: one block of memory of the patch `k` of a register; `waitOn l`: one block of
  memory of every patch of the list `l`, with weight `|l|` uniform bounds.
* `Gadget.withIdle g S`: the gadget `g` while the patches of `S` wait.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (the error model before eq. (17.13)).
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector SurfaceUniversal

/-! ### One block of memory of one patch -/

/-- A one-patch vector next to the encoded `|0̄⟩` on a partner patch, as a matrix. -/
noncomputable def besideZero (m : ℕ) : Matrix (Early.Word m) (SurfaceQubit m → F2) ℂ :=
  Matrix.of fun u v => if u ∘ Sum.inl = v then (surfaceLogicalBlock m).ket 0 (u ∘ Sum.inr) else 0

theorem besideZero_mulVec {m : ℕ} (φ : (SurfaceQubit m → F2) → ℂ) (u : Early.Word m) :
    (besideZero m *ᵥ φ) u = (surfaceLogicalBlock m).ket 0 (u ∘ Sum.inr) * φ (u ∘ Sum.inl) := by
  simp [besideZero, Matrix.mulVec, dotProduct, ite_mul]

/-- The encoded `|0̄⟩` next to a patch preserves the squared norm. -/
theorem vecNormSq_besideZero_mulVec {m : ℕ} (φ : (SurfaceQubit m → F2) → ℂ) :
    vecNormSq (besideZero m *ᵥ φ) = vecNormSq φ := by
  have h0 : vecNormSq ((surfaceLogicalBlock m).ket 0) = 1 := by
    apply Complex.ofReal_injective
    rw [vecNormSq_eq_dotProduct, LogicalBlock.star_ket_dotProduct]
    simp
  simp only [vecNormSq] at h0 ⊢
  rw [sum_word_pair]
  simp only [besideZero_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Complex.normSq_mul,
    ← Finset.sum_mul, h0, one_mul]

/-- The encoded `|0̄⟩` next to a code state is a code state of the two patches. -/
theorem besideZero_mulVec_mem {m : ℕ} {φ : (SurfaceQubit m → F2) → ℂ}
    (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace) :
    besideZero m *ᵥ φ ∈ (incoming m).codeSpace := by
  refine mem_sumBlock_iff.2 ⟨fun r => ?_, fun l => ?_⟩
  · have h : lslice (besideZero m *ᵥ φ) r = (surfaceLogicalBlock m).ket 0 r • φ := by
      funext w
      simp only [lslice, besideZero_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.smul_apply,
        smul_eq_mul]
    rw [h]
    exact Submodule.smul_mem _ _ hφ
  · have h : rslice (besideZero m *ᵥ φ) l = φ l • (surfaceLogicalBlock m).ket 0 := by
      funext w
      simp only [rslice, besideZero_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    rw [h]
    exact Submodule.smul_mem _ _ ((surfaceLogicalBlock m).ket_mem_codeSpace 0)

/-- The fault slots of one block of memory of a patch at distance `d`: those of the `X` history
and of the `Z` history. -/
abbrev WaitSlot (d : ℕ) : Type := MemSlot (d - 1) (d - 1) ⊕ MemZSlot (d - 1) (d - 1)

/-- The records of one block of memory of a patch: the reported syndromes of the rounds, the final
perfect syndromes, and the word of the partner patch. -/
abbrev WaitRec (d : ℕ) : Type :=
  (Fin (d - 1 + 1) → Early.OldWord (d - 1)) × (Fin (d - 1 + 1) → SurfaceMergeXCheck (d - 1) → F2) ×
    Early.OldWord (d - 1) × (SurfaceMergeXCheck (d - 1) → F2) × (SurfaceQubit (d - 1) → F2)

instance (d : ℕ) : Fintype (WaitRec d) := instFintypeProd _ _

open scoped Classical in
/-- The memory of two patches on the explicit sample space of fault sets and records, with minimum
weight decoders. -/
noncomputable def waitStep (d : ℕ) :
    Step (Finset (WaitSlot d) × WaitRec d) (Early.Word (d - 1)) (incoming (d - 1)).codeSpace :=
  memoryStepXZ (memProblem _ _).minWeightDecoder (memZProblem _ _).minWeightDecoder
    (fun θ => θ.1.preimage Sum.inl Sum.inl_injective.injOn)
    (fun θ => θ.1.preimage Sum.inr Sum.inr_injective.injOn)
    (fun θ => θ.2.1) (fun θ => θ.2.2.1) (fun θ => θ.2.2.2.1) (fun θ => θ.2.2.2.2.1)

open scoped Classical in
/-- The operator of the memory of two patches does not depend on the word of the partner. -/
theorem waitStep_op (d : ℕ) (F : Finset (WaitSlot d)) (o xo w wx b) :
    (waitStep d).op (F, (o, xo, w, wx, b)) =
      zMemKraus (memZProblem (d - 1) (d - 1)).minWeightDecoder xo wx *
        (memKraus (memProblem (d - 1) (d - 1)).minWeightDecoder o w *
          (Persistent.shift (FrameDem.data (F2.indicator (F.preimage Sum.inl
              Sum.inl_injective.injOn)) (Fin.last (d - 1 + 1))) *
            (ZFrame.zph (FrameDem.data (F2.indicator (F.preimage Sum.inr
                Sum.inr_injective.injOn)) (Fin.last (d - 1 + 1))) *
              memRoundsXZ (F2.indicator (F.preimage Sum.inl Sum.inl_injective.injOn))
                (F2.indicator (F.preimage Sum.inr Sum.inr_injective.injOn)) o xo
                (Fin.last (d - 1))))) :=
  rfl

/-- **The operator of one block of memory of a patch**: the partner patch in `|0̄⟩`, the noisy
memory of the two patches, the readout of the partner. -/
noncomputable def waitOp (d : ℕ) (F : Finset (WaitSlot d)) (r : WaitRec d) :
    Matrix (SurfaceQubit (d - 1) → F2) (SurfaceQubit (d - 1) → F2) ℂ :=
  ((waitStep d).op (F, r) * besideZero (d - 1)).submatrix (fun w => Sum.elim w r.2.2.2.2) id

theorem waitOp_mulVec (d : ℕ) (F : Finset (WaitSlot d)) (r : WaitRec d)
    (φ : (SurfaceQubit (d - 1) → F2) → ℂ) :
    waitOp d F r *ᵥ φ =
      lslice ((waitStep d).op (F, r) *ᵥ (besideZero (d - 1) *ᵥ φ)) r.2.2.2.2 := by
  rw [Matrix.mulVec_mulVec]
  rfl

/-- **One block of memory is a complete instrument** on a patch, for every set of faulty slots. -/
theorem sum_vecNormSq_waitOp (d : ℕ) (F : Finset (WaitSlot d))
    (φ : (SurfaceQubit (d - 1) → F2) → ℂ) :
    ∑ r, vecNormSq (waitOp d F r *ᵥ φ) = vecNormSq φ := by
  classical
  rw [← vecNormSq_besideZero_mulVec φ]
  simp only [waitOp_mulVec, Fintype.sum_prod_type, waitStep_op, sum_vecNormSq_lslice,
    sum_vecNormSq_memoryOp]

/-- One block of memory ends in the code space of the patch. -/
theorem waitOp_mem (d : ℕ) (F : Finset (WaitSlot d)) (r : WaitRec d)
    (φ : (SurfaceQubit (d - 1) → F2) → ℂ) :
    waitOp d F r *ᵥ φ ∈ (surfaceCode (d - 1)).toStabCode.codeSpace := by
  rw [waitOp_mulVec]
  exact (mem_sumBlock_iff.1 (memoryStepXZ_op_mem (DistProblem.isMinWeight_minWeightDecoder _).1
    (DistProblem.isMinWeight_minWeightDecoder _).1 _ _ _ _ _ _ _ _)).1 _

/-- **Unless a decoder fails, one block of memory multiplies the code states by a number.** -/
theorem waitOp_law (d : ℕ) (F : Finset (WaitSlot d)) (r : WaitRec d)
    (h : ¬ (waitStep d).fails (F, r)) :
    ∃ c : ℂ, ∀ φ ∈ (surfaceCode (d - 1)).toStabCode.codeSpace, waitOp d F r *ᵥ φ = c • φ := by
  obtain ⟨c, hc⟩ := (waitStep d).law (F, r) h trivial
  refine ⟨c * (surfaceLogicalBlock (d - 1)).ket 0 r.2.2.2.2, fun φ hφ => ?_⟩
  rw [waitOp_mulVec, hc _ (besideZero_mulVec_mem hφ)]
  funext w
  simp only [waitStep, memoryStepXZ, Matrix.one_mulVec, lslice, Pi.smul_apply, besideZero_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, smul_eq_mul, mul_assoc]

section Wait

variable {d : ℕ} {Δ : ℕ} {c p : ℝ}

/-- **The failure of one block of memory is witnessed** by sets of its faulty slots, with the
uniform bound at distance `d`. -/
theorem witnessed_waitStep (hd : 1 ≤ d) (hΔ : 10 ≤ Δ) (hc : 36 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed (fun θ : Finset (WaitSlot d) × WaitRec d => θ.1) (fun _ => p) Finset.univ
      (waitStep d).fails (uniformBound c Δ p d) := by
  classical
  refine (witnessed_memoryStepXZ_uniform (path := fun θ : Finset (WaitSlot d) × WaitRec d => θ.1)
    hd _ (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving _
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving .inl .inr hΔ (by linarith) hp hr
    _ (fun θ s hs => ?_) _ (fun θ s hs => ?_) _ _ _ _).mono (subset_univ _) (fun _ h => h) le_rfl
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_preimage.mp ha
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    exact Finset.mem_preimage.mp ha

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}
  {enc : ((κ → F2) → ℂ) →ₗ[ℂ] (SurfReg n (d - 1) → ℂ)}
  (hmem : ∀ φ, enc φ ∈ surfRegCode n (d - 1))
  (hd : 1 ≤ d) (hΔ : 10 ≤ Δ) (hc : 36 ≤ c) (hp : 0 ≤ p)
  (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)

/-- **The waiting patch `k`**: one block of noisy memory of the patch `k` of the register, as a
gadget of `skip`. -/
noncomputable def waitGadget (k : Fin n) :
    Gadget enc (LInstr.skip : LInstr κ).kraus p (uniformBound c Δ p d) where
  Slot := WaitSlot d
  Rec := WaitRec d
  decEqSlot := Classical.decEq _
  decEqRec := Classical.decEq _
  bit _ := 0
  op F r := onPatch k (waitOp d F r)
  complete F := sum_vecNormSq_onPatch k (waitOp d F) (sum_vecNormSq_waitOp d F)
  fails := (waitStep d).fails
  witnessed := witnessed_waitStep hd hΔ hc hp hr
  law F r h := by
    obtain ⟨c, hc⟩ := waitOp_law d F r h
    refine ⟨c, fun φ => ?_⟩
    rw [onPatch_mulVec_eq_smul k hc (hmem φ)]
    simp [LInstr.kraus]

/-- **The waiting patches of the list `l`**: one block of noisy memory of every one of them. -/
noncomputable def waitOn : (l : List (Fin n)) →
    Gadget enc (LInstr.skip : LInstr κ).kraus p (l.length * uniformBound c Δ p d)
  | [] => (Gadget.trivial (by simp [LInstr.kraus]) le_rfl).weaken (by simp)
  | k :: l => ((waitGadget hmem hd hΔ hc hp hr k).seq (waitOn l)).weaken
      (le_of_eq (by rw [List.length_cons]; push_cast; ring))

/-- The waiting patches stay in the code space of the register. -/
theorem waitOn_op_mem : ∀ (l : List (Fin n)) (F : Finset (waitOn hmem hd hΔ hc hp hr l).Slot)
    (r : (waitOn hmem hd hΔ hc hp hr l).Rec), ∀ Ψ ∈ surfRegCode n (d - 1),
      (waitOn hmem hd hΔ hc hp hr l).op F r *ᵥ Ψ ∈ surfRegCode n (d - 1)
  | [], _, _, Ψ, hΨ => by
    change (1 : Matrix _ _ ℂ) *ᵥ Ψ ∈ _
    rwa [Matrix.one_mulVec]
  | k :: l, F, r, Ψ, hΨ => by
    change ((waitOn hmem hd hΔ hc hp hr l).op _ r.2 * onPatch k (waitOp d _ r.1)) *ᵥ Ψ ∈ _
    rw [← Matrix.mulVec_mulVec]
    exact waitOn_op_mem l _ _ _ (onPatch_mulVec_mem k (fun φ _ => waitOp_mem d _ _ φ) hΨ)

/-- **A gadget while other patches wait**: the gadget `g`, and one block of noisy memory of every
patch of `S`. Its weight is that of `g` plus one uniform bound for every patch of the register. -/
noncomputable def Gadget.withIdle {β : ℝ} {K : F2 → Matrix (κ → F2) (κ → F2) ℂ}
    (g : Gadget enc K p β) (S : Finset (Fin n)) :
    Gadget enc K p (β + n * uniformBound c Δ p d) :=
  (g.seq (waitOn hmem hd hΔ hc hp hr S.toList)).weaken <| by
    have hU : 0 ≤ uniformBound c Δ p d := by
      unfold uniformBound
      exact clusterBound_nonneg (by have : (0 : ℝ) ≤ c := by linarith
                                    positivity) hr
    have hS : (S.toList.length : ℝ) ≤ n := by
      rw [length_toList]
      exact_mod_cast card_finset_fin_le S
    gcongr

/-- A gadget that preserves the code space of the register preserves it while other patches
wait. -/
theorem Gadget.withIdle_op_mem {β : ℝ} {K : F2 → Matrix (κ → F2) (κ → F2) ℂ}
    (g : Gadget enc K p β) (S : Finset (Fin n))
    (hg : ∀ F r, ∀ Ψ ∈ surfRegCode n (d - 1), g.op F r *ᵥ Ψ ∈ surfRegCode n (d - 1))
    (F : Finset (g.withIdle hmem hd hΔ hc hp hr S).Slot)
    (r : (g.withIdle hmem hd hΔ hc hp hr S).Rec) (Ψ : SurfReg n (d - 1) → ℂ)
    (hΨ : Ψ ∈ surfRegCode n (d - 1)) :
    (g.withIdle hmem hd hΔ hc hp hr S).op F r *ᵥ Ψ ∈ surfRegCode n (d - 1) := by
  change ((waitOn hmem hd hΔ hc hp hr S.toList).op _ r.2 * g.op _ r.1) *ᵥ Ψ ∈ _
  rw [← Matrix.mulVec_mulVec]
  exact waitOn_op_mem hmem hd hΔ hc hp hr _ _ _ _ (hg _ _ _ hΨ)

end Wait

end SurfaceComputation
