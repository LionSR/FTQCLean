/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.CodeSurgery.CodeDeformationSpans
import FTQCLean.FT.Surface.LatticeSurgery
import FTQCLean.FT.Surface.LatticeSurgery.MultiStrip

/-!
# The ancilla merge of a Pauli product measurement as a certified code deformation

On data qubits `ι` and ancilla qubits `Fin k`: patch checks `X(gx p)`, `Z(gz q)`, merged `X`
checks `X(gx p ⊕ ax p)`, seam checks `Z(sz q ⊕ sa q)`, a tracked `X(xl)` with its merged
representative `X(xl ⊕ xa)`, a tracked `Z(zl)`. The two rounds of the merge measure the merged `Z`
checks, then every ancilla qubit in the `X` basis. They are a certified protocol of
`FTQCLean.FT.Gadget.CodeSurgery.CodeDeformation` as soon as the patch checks commute, the merged `X`
checks and `X(xl ⊕ xa)` commute with all merged `Z` checks, every ancilla qubit occurs in an even
number of seam checks, and the seam checks multiply to `Z(zP)`; then `Z(zP)` is measured.

Source: D. Litinski, *A Game of Surface Codes*, Quantum 3 (2019) 128, arXiv:1808.02892, §2
(Fig. 5, "Pauli product measurements") and App. A; C. Horsman et al., arXiv:1111.4022, §3.

## Main definitions

* `LatticeSurgery.mProtocol`: the two rounds, with the certificates found from the spans.

## Main results

* `LatticeSurgery.mProtocol_ok`: the protocol is certified.
* `LatticeSurgery.mProtocol_measurement`: it measures `Z(zP)` and carries the tracked logical
  operators through up to the frame.
-/

open Matrix FTQCLean.Cert

namespace LatticeSurgery

open CodeDeformation

/-- The list of the values of a family over a finite index type. -/
noncomputable def famList {P V : Type*} [Fintype P] (f : P → V) : List V :=
  Finset.univ.toList.map f

/-- Membership in `famList`. -/
theorem mem_famList {P V : Type*} [Fintype P] {f : P → V} {v : V} :
    v ∈ famList f ↔ ∃ p, f p = v := by
  simp [famList]

/-- The length of `famList`. -/
theorem length_famList {P V : Type*} [Fintype P] (f : P → V) :
    (famList f).length = Fintype.card P := by
  simp [famList]

section AncillaMerge

variable {ι : Type*} [Fintype ι] {k : ℕ}
  {PX PZ PS : Type*} [Fintype PX] [Fintype PZ] [Fintype PS]
  (gx : PX → ι → F2) (ax : PX → Fin k → F2) (gz : PZ → ι → F2)
  (sz : PS → ι → F2) (sa : PS → Fin k → F2) (xl : ι → F2) (xa : Fin k → F2) (zl zP : ι → F2)

/-- The `X` operators of the single ancilla qubits. -/
noncomputable def ancSingles : List (ι ⊕ Fin k → F2) :=
  famList fun a : Fin k => Sum.elim 0 (Pi.single a 1)

/-- The `X` generators of the patches and of the ancilla qubits. -/
noncomputable def splitX : List (ι ⊕ Fin k → F2) :=
  famList (fun p => Sum.elim (gx p) 0) ++ ancSingles (ι := ι)

/-- The `Z` generators of the patches. -/
noncomputable def patchZ : List (ι ⊕ Fin k → F2) := famList fun p => Sum.elim (gz p) 0

/-- The `Z` checks of the merged code: the patch checks and the seam checks. -/
noncomputable def mergedZ : List (ι ⊕ Fin k → F2) :=
  patchZ gz ++ famList fun p => Sum.elim (sz p) (sa p)

/-- The generators before an ancilla merge: the checks of the patches and `X` on every ancilla
qubit (prepared in `|+⟩`). -/
noncomputable def mGens0 (t : Bool) : List (ι ⊕ Fin k → F2) :=
  if t then splitX gx else patchZ gz

/-- The tracked logical representatives `X(xl)`, `Z(zl)` before the merge and after the split. -/
def mLogical0 (t : Bool) : ι ⊕ Fin k → F2 := if t then Sum.elim xl 0 else Sum.elim zl 0

/-- The generators after the merge: the merged `X` checks `X(gx ⊕ ax)`, the patch `Z` checks and
the seam checks `Z(sz ⊕ sa)`. -/
noncomputable def mGens1 (t : Bool) : List (ι ⊕ Fin k → F2) :=
  if t then famList fun p => Sum.elim (gx p) (ax p) else mergedZ gz sz sa

/-- The logical representatives after the merge: `X(xl)` is represented by `X(xl ⊕ xa)`. -/
def mLogical1 (t : Bool) : ι ⊕ Fin k → F2 := if t then Sum.elim xl xa else Sum.elim zl 0

/-- The generators after the split: the checks of the patches, `X` on every ancilla qubit, and the
measured product `Z(zP)` as the last `Z` generator. -/
noncomputable def mGens2 (t : Bool) : List (ι ⊕ Fin k → F2) :=
  if t then splitX gx else patchZ gz ++ [Sum.elim zP 0]

/-- The initial stage of an ancilla merge. -/
noncomputable abbrev mStage0 : Stage (Fintype.card (ι ⊕ Fin k)) :=
  stageOf (mGens0 gx gz) (mLogical0 xl zl)

/-- The stage after the merge. -/
noncomputable abbrev mStage1 : Stage (Fintype.card (ι ⊕ Fin k)) :=
  stageOf (mGens1 gx ax gz sz sa) (mLogical1 xl xa zl)

/-- The stage after the split. -/
noncomputable abbrev mStage2 : Stage (Fintype.card (ι ⊕ Fin k)) :=
  stageOf (mGens2 gx gz zP) (mLogical0 xl zl)

/-- **The two rounds of an ancilla merge**: measure the merged `Z` checks, then every ancilla
qubit in the `X` basis, with the certificates found from the spans. -/
noncomputable def mProtocol : Protocol (Fintype.card (ι ⊕ Fin k)) :=
  [(roundOf false (mergedZ gz sz sa), mStage1 gx ax gz sz sa xl xa zl,
      spanCert (roundOf false (mergedZ gz sz sa)) (mStage0 gx gz xl zl)
        (mStage1 gx ax gz sz sa xl xa zl)),
    (roundOf true ancSingles, mStage2 gx gz xl zl zP,
      spanCert (roundOf true ancSingles) (mStage1 gx ax gz sz sa xl xa zl)
        (mStage2 gx gz xl zl zP))]

omit [Fintype ι] in
/-- Addition of vectors on `ι ⊕ Fin k` is componentwise. -/
theorem sumElim_add_sumElim (a c : ι → F2) (b d : Fin k → F2) :
    Sum.elim a b + Sum.elim c d = Sum.elim (a + c) (b + d) := by
  funext q; cases q <;> rfl

omit [Fintype ι] in
/-- Every vector on the ancilla lies in the span of the single-qubit ancilla operators. -/
theorem sumElim_zero_mem_span {L : List (ι ⊕ Fin k → F2)} (hL : ∀ v ∈ ancSingles, v ∈ L)
    (w : Fin k → F2) : Sum.elim (0 : ι → F2) w ∈ Submodule.span F2 {u | u ∈ L} := by
  have hw : (Sum.elim (0 : ι → F2) w : ι ⊕ Fin k → F2) =
      ∑ a, w a • (Sum.elim (0 : ι → F2) (Pi.single a 1) : ι ⊕ Fin k → F2) := by
    funext q
    rcases q with q | q
    · simp [Finset.sum_apply]
    · simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact hL _ (mem_famList.2 ⟨a, rfl⟩)

/-- A vector on the data and a vector on the ancilla have even overlap. -/
theorem sumElim_dot_zero (u : ι → F2) (w : Fin k → F2) :
    Sum.elim u 0 ⬝ᵥ Sum.elim (0 : ι → F2) w = 0 := by
  rw [sumElim_dotProduct_sumElim]; simp

/-- **The ancilla merge is certified** from the commutation relations alone: the patch checks
commute (`hxz`), the merged `X` checks commute with the seam checks (`hxs`), the tracked `X`
representative commutes with the patch and seam checks (`hlz`, `hls`), every ancilla qubit
occurs in an even number of seam checks (`hsa`), and the seam checks multiply to `zP` on the
data (`hsz`). -/
theorem mProtocol_ok (hxz : ∀ p q, gx p ⬝ᵥ gz q = 0)
    (hxs : ∀ p q, gx p ⬝ᵥ sz q + ax p ⬝ᵥ sa q = 0) (hlz : ∀ q, xl ⬝ᵥ gz q = 0)
    (hls : ∀ q, xl ⬝ᵥ sz q + xa ⬝ᵥ sa q = 0) (hsa : ∑ q, sa q = 0) (hsz : ∑ q, sz q = zP) :
    ProtocolOK (mStage0 (k := k) gx gz xl zl) (mProtocol gx ax gz sz sa xl xa zl zP) := by
  have hsplit : ∀ v ∈ (ancSingles : List (ι ⊕ Fin k → F2)), v ∈ splitX gx :=
    fun v hv => List.mem_append_right _ hv
  refine ⟨stepOK_stageOf fun τ => ?_, stepOK_stageOf fun τ => ?_, trivial⟩
  · cases τ
    · -- `Z` type, measured in the merge
      refine ⟨fun y hy => ⟨?_, fun h => absurd rfl h⟩, ⟨?_, fun h => absurd rfl h⟩⟩
      · rw [add_zero]
        exact Submodule.subset_span (List.mem_append_right _ (by simpa [mGens1] using hy))
      · simp only [mLogical0, mLogical1, Bool.false_eq_true, ↓reduceIte, F2.vec_add_self]
        exact Submodule.zero_mem _
    · -- `X` type, commuting with the merged checks
      refine ⟨fun y hy => ⟨?_, fun _ m hm => ?_⟩, ⟨?_, fun _ m hm => ?_⟩⟩
      · simp only [mGens1, ↓reduceIte] at hy
        obtain ⟨p, rfl⟩ := mem_famList.1 hy
        rw [add_zero, show (Sum.elim (gx p) (ax p) : ι ⊕ Fin k → F2) =
          Sum.elim (gx p) 0 + Sum.elim (0 : ι → F2) (ax p) by rw [sumElim_add_sumElim]; simp]
        refine Submodule.add_mem _ (Submodule.subset_span ?_) (sumElim_zero_mem_span ?_ _)
        · simp only [mGens0, ↓reduceIte, Bool.true_eq_false, List.append_nil]
          exact List.mem_append_left _ (mem_famList.2 ⟨p, rfl⟩)
        · intro v hv
          simpa [mGens0] using hsplit v hv
      · simp only [mGens1, ↓reduceIte] at hy
        obtain ⟨p, rfl⟩ := mem_famList.1 hy
        rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨q, rfl⟩ := mem_famList.1 hm
        · rw [sumElim_dotProduct_sumElim, hxz]; simp
        · rw [sumElim_dotProduct_sumElim, hxs]
      · simp only [mLogical0, mLogical1, ↓reduceIte, sumElim_add_sumElim, F2.vec_add_self,
          add_zero]
        refine sumElim_zero_mem_span (fun v hv => ?_) _
        simpa [mGens0] using hsplit v hv
      · simp only [mLogical1, ↓reduceIte]
        rcases List.mem_append.1 hm with hm | hm <;> obtain ⟨q, rfl⟩ := mem_famList.1 hm
        · rw [sumElim_dotProduct_sumElim, hlz]; simp
        · rw [sumElim_dotProduct_sumElim, hls]
  · cases τ
    · -- `Z` type, commuting with the ancilla readout
      refine ⟨fun y hy => ⟨?_, fun _ m hm => ?_⟩, ⟨?_, fun _ m hm => ?_⟩⟩
      · simp only [mGens2, Bool.false_eq_true, ↓reduceIte] at hy
        rw [add_zero]
        rcases List.mem_append.1 hy with hy | hy
        · refine Submodule.subset_span ?_
          change y ∈ mergedZ gz sz sa ++ []
          exact List.mem_append_left _ (List.mem_append_left _ hy)
        · rw [List.mem_singleton.1 hy]
          have he : (Sum.elim zP 0 : ι ⊕ Fin k → F2) = ∑ q, Sum.elim (sz q) (sa q) := by
            funext x
            rcases x with x | x
            · simp [Finset.sum_apply, ← hsz]
            · simpa [Finset.sum_apply] using (congrFun hsa x).symm
          rw [he]
          refine Submodule.sum_mem _ fun q _ => Submodule.subset_span ?_
          simp only [mGens1, Bool.false_eq_true, ↓reduceIte, List.append_nil, Set.mem_ofPred_eq]
          exact List.mem_append_right _ (mem_famList.2 ⟨q, rfl⟩)
      · simp only [mGens2, Bool.false_eq_true, ↓reduceIte] at hy
        obtain ⟨a, rfl⟩ := mem_famList.1 hm
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨q, rfl⟩ := mem_famList.1 hy
          exact sumElim_dot_zero _ _
        · rw [List.mem_singleton.1 hy]
          exact sumElim_dot_zero _ _
      · simp only [mLogical0, mLogical1, Bool.false_eq_true, ↓reduceIte, F2.vec_add_self]
        exact Submodule.zero_mem _
      · obtain ⟨a, rfl⟩ := mem_famList.1 hm
        exact sumElim_dot_zero _ _
    · -- `X` type, measured in the split
      refine ⟨fun y hy => ⟨?_, fun h => absurd rfl h⟩, ⟨?_, fun h => absurd rfl h⟩⟩
      · simp only [mGens2, ↓reduceIte] at hy
        rw [add_zero]
        rcases List.mem_append.1 hy with hy | hy
        · obtain ⟨p, rfl⟩ := mem_famList.1 hy
          rw [show (Sum.elim (gx p) 0 : ι ⊕ Fin k → F2) =
            Sum.elim (gx p) (ax p) + Sum.elim (0 : ι → F2) (ax p) by
              rw [sumElim_add_sumElim, F2.vec_add_self]; simp]
          refine Submodule.add_mem _ (Submodule.subset_span ?_) (sumElim_zero_mem_span ?_ _)
          · simp only [mGens1, ↓reduceIte, Set.mem_ofPred_eq]
            exact List.mem_append_left _ (mem_famList.2 ⟨p, rfl⟩)
          · intro v hv
            simpa using List.mem_append_right _ hv
        · exact Submodule.subset_span (by simpa using List.mem_append_right _ hy)
      · simp only [mLogical0, mLogical1, ↓reduceIte, sumElim_add_sumElim, F2.vec_add_self,
          zero_add]
        refine sumElim_zero_mem_span (fun v hv => ?_) _
        simpa using List.mem_append_right _ hv

/-- **The ancilla merge measures `Z(zP)`.** For every frame of the initial stage and every record
of outcomes there are final signs `σ'` and frame bits `ε` such that every state of the initial
stage goes to a state of the final stage, on which `Z(zP)` acts by the sign `σ' false |PZ|` (the
measured value), and the tracked logical operators act after the protocol as before it, up to
the frame. -/
theorem mProtocol_measurement (hxz : ∀ p q, gx p ⬝ᵥ gz q = 0)
    (hxs : ∀ p q, gx p ⬝ᵥ sz q + ax p ⬝ᵥ sa q = 0) (hlz : ∀ q, xl ⬝ᵥ gz q = 0)
    (hls : ∀ q, xl ⬝ᵥ sz q + xa ⬝ᵥ sa q = 0) (hsa : ∑ q, sa q = 0) (hsz : ∑ q, sz q = zP)
    (σ : Bool → ℕ → F2) (o : ℕ → ℕ → F2) :
    ∃ (σ' : Bool → ℕ → F2) (ε : Bool → F2), ∀ ψ : (Fin (Fintype.card (ι ⊕ Fin k)) → F2) → ℂ,
      InStage (mStage0 (k := k) gx gz xl zl) σ ψ →
        InStage (mStage2 (k := k) gx gz xl zl zP) σ'
            (protoBranch (mProtocol gx ax gz sz sa xl xa zl zP) o *ᵥ ψ) ∧
        op false (tv (Sum.elim zP 0)) *ᵥ
            (protoBranch (mProtocol gx ax gz sz sa xl xa zl zP) o *ᵥ ψ) =
          F2.sign ℂ (σ' false (Fintype.card PZ)) •
            (protoBranch (mProtocol gx ax gz sz sa xl xa zl zP) o *ᵥ ψ) ∧
        ∀ τ, op τ (tv (mLogical0 xl zl τ)) *ᵥ
            (protoBranch (mProtocol gx ax gz sz sa xl xa zl zP) o *ᵥ ψ) =
          F2.sign ℂ (ε τ) • (protoBranch (mProtocol gx ax gz sz sa xl xa zl zP) o *ᵥ
              (op τ (tv (mLogical0 xl zl τ)) *ᵥ ψ)) := by
  obtain ⟨σ', ε, h⟩ := protocol_sound _ _
    (mProtocol_ok gx ax gz sz sa xl xa zl zP hxz hxs hlz hls hsa hsz) σ o
  refine ⟨σ', ε, fun ψ hψ => ⟨(h ψ hψ).1, ?_, (h ψ hψ).2⟩⟩
  have hlen : Fintype.card PZ < ((mStage2 (k := k) gx gz xl zl zP).gens false).length := by
    simp [stageOf, mGens2, patchZ, length_famList]
  have hg := (h ψ hψ).1 false (Fintype.card PZ) hlen
  have hidx : ((mStage2 (k := k) gx gz xl zl zP).gens false)[Fintype.card PZ] =
      tv (Sum.elim zP 0) := by
    simp only [stageOf, mGens2, Bool.false_eq_true, ↓reduceIte, List.getElem_map]
    rw [List.getElem_append_right (by simp [patchZ, length_famList])]
    simp [patchZ, length_famList]
  exact (congrArg (fun v => op false v *ᵥ _) hidx).symm.trans hg

end AncillaMerge

end LatticeSurgery
