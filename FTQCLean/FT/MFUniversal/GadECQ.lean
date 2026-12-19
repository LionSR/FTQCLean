/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadDef
/-!
# The EC gadget of a qubit is correct (Section 15.3.1, Figure 15.5)

The EC gadget of a block of a qubit (`MFGad.ecQ`: the measurement-free Steane EC gadget with
verified ancillas, from single-qubit preparations) satisfies the ECRP and the ECCP with at most
one fault.

## Main statements

* `MFGad.isECb_ecQ`.

## Implementation notes

The locations of `ecQ` are grouped by the location of the Steane EC gadget with verified ancillas
that they replace (`MFGad.qGrp`). A group without a faulty location composes to an ideal Kraus
operator of its location after a diagonal operator on the record bits the group writes
(`MFGad.idealSet`): the encoder of `|0̄⟩` composes to a multiple of the preparation of `|0̄⟩`, the
resets and copies replacing a measurement to the Kraus operators of the measurement, and the
reading of record bits by the corrections is such a diagonal operator. These diagonal operators
commute to the end of the gadget, where they are scalars on the environment slices
(`MFGad.prodSet_grpSet_subset`), so the ECRP and the ECCP of the gadget with measurements give
those of `ecQ` (`MFGad.isECb_of_grpSet`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figure 15.5), Definitions 10.10, 10.11.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFSteane

namespace BlockCode

variable {Y Y' Lb Lb' Rb Rb' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
  [Fintype Rb'] [DecidableEq Rb']

/-- **The ECRP and the ECCP along relabellings of the registers**: if the \*-decoder and the
filters of `Q'` are those of `Q` read along bijections of the physical, logical and syndrome
registers, an operator satisfies them for `Q'` when its relabelled operator does for `Q`. -/
theorem IsECb.of_equiv {Q : BlockCode Y Lb Rb} {Q' : BlockCode Y' Lb' Rb'} (eY : Y ≃ Y')
    (eL : Lb ≃ Lb') (eR : Rb ≃ Rb')
    (hD : ∀ l r y, Q'.D (eL l, eR r) (eY y) = Q.D (l, r) y)
    (hF : ∀ k r r', Q'.filt k (eR r) (eR r') = Q.filt k r r') {t s : ℕ} {N : Matrix Y' Y' ℂ}
    (h : Q.IsECb t (N.submatrix eY eY) s) : Q'.IsECb t N s := by
  set e : Lb × Rb ≃ Lb' × Rb' := Equiv.prodCongr eL eR
  have hD' : Q'.D = Q.D.submatrix e.symm eY.symm := by
    ext ⟨l, r⟩ y
    rw [submatrix_apply, ← hD]
    simp [e]
  have hF' : ∀ k, Q'.filt k = (Q.filt k).submatrix eR.symm eR.symm := by
    intro k
    ext r r'
    rw [submatrix_apply, ← hF]
    simp
  have hK : ∀ A : Matrix Rb Rb ℂ, (1 : Matrix Lb' Lb' ℂ) ⊗ₖ A.submatrix eR.symm eR.symm =
      ((1 : Matrix Lb Lb ℂ) ⊗ₖ A).submatrix e.symm e.symm := by
    intro A
    ext ⟨l, r⟩ ⟨l', r'⟩
    simp [e, Matrix.one_apply, eL.symm.injective.eq_iff]
  have hM : Q'.D * N * Q'.Dᴴ = (Q.D * N.submatrix eY eY * Q.Dᴴ).submatrix e.symm e.symm := by
    have hN : N = (N.submatrix eY eY).submatrix eY.symm eY.symm := by simp
    rw [hD', conjTranspose_submatrix]
    conv_lhs => rw [hN]
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [hM, hF', hK, submatrix_mul_equiv, h.ecrp hs]
  · obtain ⟨A, hA⟩ := h.eccp r hr
    refine ⟨A.submatrix eR.symm eR.symm, ?_⟩
    rw [hM, hF', hK, submatrix_mul_equiv, hA, hK]

end BlockCode

namespace MFGad

/-- The value of the wires `D` depends only on the wires `D`. -/
theorem labOf_congr {W : Type} [DecidableEq W] {D : Finset W} {σ τ : W → F2}
    (h : ∀ w ∈ D, σ w = τ w) : labOf D σ = labOf D τ := by
  refine Subtype.ext (funext fun w => ?_)
  by_cases hw : w ∈ D
  · simp [labOf, hw, h w hw]
  · simp [labOf, hw]

/-- The projection on the values of no wire is the identity. -/
theorem projOn_empty {W : Type} [Fintype W] [DecidableEq W] (s : Lab (∅ : Finset W)) :
    projOn ∅ s = 1 := by
  rw [projOn, ← diagonal_one]
  refine congrArg diagonal (funext fun σ => ite_eq_left ?_)
  exact Subtype.ext (funext fun w => by simp [labOf, s.property w (Finset.notMem_empty w)])

/-- A value of a single wire is determined by the value of that wire. -/
theorem labOf_singleton_val {W : Type} [DecidableEq W] (c : W) (x : Lab ({c} : Finset W)) :
    (labOf {c} fun _ => x.val c) = x := by
  refine Subtype.ext (funext fun w => ?_)
  by_cases h : w = c
  · subst h
    simp [labOf]
  · simp [labOf, h, x.property w (by simpa using h)]

/-- Products along two lists of locations, each location of the first having Kraus operators
among those of the corresponding location of the second, are products along the second. -/
theorem listProds_mono {X Q : Type} [Fintype X] [DecidableEq X] :
    ∀ {L L' : List (KFam X × Finset Q)},
      List.Forall₂ (fun g g' => Set.range g.1.op ⊆ Set.range g'.1.op) L L' →
        listProds L ⊆ listProds L'
  | [], [], _ => le_rfl
  | _ :: _, _ :: _, List.Forall₂.cons h hs => by
    rintro _ ⟨k, M', hM', rfl⟩
    obtain ⟨k', hk'⟩ := h ⟨k, rfl⟩
    exact ⟨k', M', listProds_mono hs hM', by rw [hk']⟩

/-- The Kraus operators of the reset of a record bit with classical wires are those of the
reset. -/
theorem range_resetK_subset (q : RIdx) :
    Set.range (resetK q).fam.op ⊆ Set.range (resetR q).op := by
  rintro _ ⟨x, rfl⟩
  have key : ∀ y : Lab ({Sum.inr q} : Finset ECQ), resetOp q (y.val (Sum.inr q)) =
      eraseOp {Sum.inr q} (fun s => if s.val (Sum.inr q) = 0 then 1 else 0) y := fun y => by
    rw [resetOp_eq, labOf_singleton_val]
  exact ⟨_, key x⟩

/-- The Kraus operator of a Hadamard gate with classical wires is the Hadamard gate. -/
theorem range_hadK_subset (s : Fin 3 × Fin 7) :
    Set.range (hadK s).fam.op ⊆ Set.range (KFam.unitFam (hadS s)).op := by
  rintro _ ⟨x, rfl⟩
  change Lab (∅ : Finset ECQ) at x
  refine ⟨(), ?_⟩
  change hadS s = on1 (Sum.inl s) hadM * projOn ∅ x
  rw [projOn_empty, Matrix.mul_one, hadS_eq_on1]

/-- **The copies of a qubit onto distinct record bits, each reading the two bits it acts on**,
compose to the copies after a diagonal operator depending only on the qubit and the record
bits. -/
theorem exists_eq_of_mem_listProds_copyK (s : Fin 3 × Fin 7) {l : List RIdx} (hl : l.Nodup)
    {M : Matrix Reg Reg ℂ}
    (hM : M ∈ listProds (l.map fun q => ((copyK s q).fam, (copyK s q).supp))) :
    ∃ δ : Reg → ℂ, (∀ σ τ : Reg, σ (Sum.inl s) = τ (Sum.inl s) →
      (∀ q ∈ l, σ (Sum.inr q) = τ (Sum.inr q)) → δ σ = δ τ) ∧
      M = DepthOne.permM (cpP s (· ∈ l)) * diagonal δ := by
  induction l generalizing M with
  | nil =>
    refine ⟨fun _ => 1, fun _ _ _ _ => rfl, ?_⟩
    rw [show M = 1 from hM, diagonal_one, Matrix.mul_one, ← DepthOne.permM_id]
    congr 1
    funext σ x
    rcases x with a | q <;> simp [cpP]
  | cons q l ih =>
    obtain ⟨k, M', hM', rfl⟩ := hM
    change Lab ({Sum.inl s, Sum.inr q} : Finset ECQ) at k
    have hq : q ∉ l := (List.nodup_cons.1 hl).1
    obtain ⟨δ, hδ, rfl⟩ := ih (List.nodup_cons.1 hl).2 hM'
    have hk : ((fun q => ((copyK s q).fam, (copyK s q).supp)) q).1.op k =
        DepthOne.permM (cnotMap (Sum.inl s) (Sum.inr q)) * projOn {Sum.inl s, Sum.inr q} k :=
      rfl
    rw [hk]
    refine ⟨fun σ => δ σ * (if labOf {Sum.inl s, Sum.inr q} σ = k then 1 else 0),
      fun σ τ hs hr => ?_, ?_⟩
    · dsimp only
      have hl : labOf ({Sum.inl s, Sum.inr q} : Finset ECQ) σ =
          labOf {Sum.inl s, Sum.inr q} τ := labOf_congr fun w hw => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hs
        · exact hr q List.mem_cons_self
      rw [hδ σ τ hs fun q' hq' => hr q' (List.mem_cons_of_mem _ hq'), hl]
    · have hc : diagonal δ * DepthOne.permM (cnotMap (Sum.inl s) (Sum.inr q)) =
          DepthOne.permM (cnotMap (Sum.inl s) (Sum.inr q)) * diagonal δ := by
        ext σ τ
        rw [diagonal_mul, mul_diagonal, DepthOne.permM_apply]
        by_cases h : σ = cnotMap (Sum.inl s) (Sum.inr q) τ
        · rw [ite_eq_left h, one_mul, mul_one, h]
          refine hδ _ _ ?_ fun q' hq' => ?_
          · simp [cnotMap]
          · have hne : q' ≠ q := fun h' => hq (h' ▸ hq')
            simp [cnotMap, hne]
        · rw [ite_eq_right h, mul_zero, zero_mul]
      rw [projOn, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal δ), hc, Matrix.mul_assoc,
        diagonal_mul_diagonal, ← Matrix.mul_assoc, ← copyOp_eq, copyOp, permM_mul]
      congr 2
      funext σ x
      rcases x with a | q'
      · simp [cpP, copyMap]
      · by_cases h : q' = q
        · subst h
          simp [cpP, copyMap, hq]
        · simp [cpP, copyMap, h]

/-- **A diagonal operator depending only on a qubit and some record bits, before the resets of
these record bits**, is the diagonal operator with the record bits set to `0`. -/
theorem diagonal_mul_reset {s : Fin 3 × Fin 7} {l : List RIdx} {δ : Reg → ℂ}
    (hδ : ∀ σ τ : Reg, σ (Sum.inl s) = τ (Sum.inl s) →
      (∀ q ∈ l, σ (Sum.inr q) = τ (Sum.inr q)) → δ σ = δ τ) (ρ : RIdx → F2) :
    diagonal δ * kr 1 (piKron fun q => if q ∈ l then wrF 0 (ρ q) else 1) =
      diagonal (fun σ => δ (Sum.elim (σ ∘ Sum.inl) 0)) *
        kr 1 (piKron fun q => if q ∈ l then wrF 0 (ρ q) else 1) := by
  ext σ τ
  rw [diagonal_mul, diagonal_mul]
  by_cases h : kr 1 (piKron fun q => if q ∈ l then wrF 0 (ρ q) else 1) σ τ = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hδ σ (Sum.elim (σ ∘ Sum.inl) 0) rfl fun q hq => ?_]
    rw [kr_apply, piKron_apply] at h
    have hq' := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) q (mem_univ q)
    rw [ite_eq_left hq] at hq'
    simp only [Sum.elim_inr, Pi.zero_apply]
    by_contra hne
    exact hq' (by simp [wrF, hne])

/-- A diagonal operator depending only on the qubits commutes with the copies of a qubit onto
record bits. -/
theorem permM_cpP_mul_diagonal (s : Fin 3 × Fin 7) (P : RIdx → Prop) [DecidablePred P]
    (δ : Reg → ℂ) :
    DepthOne.permM (cpP s P) * diagonal (fun σ => δ (Sum.elim (σ ∘ Sum.inl) 0)) =
      diagonal (fun σ => δ (Sum.elim (σ ∘ Sum.inl) 0)) * DepthOne.permM (cpP s P) := by
  ext σ τ
  rw [mul_diagonal, diagonal_mul, DepthOne.permM_apply]
  by_cases h : σ = cpP s P τ
  · rw [ite_eq_left h, one_mul, mul_one, h]
    rfl
  · rw [ite_eq_right h, zero_mul, mul_zero]

/-- **A diagonal operator depending only on the qubit `s` is a scalar after the projection of
`s` on `m`.** -/
theorem diagonal_mul_kr_onQ_hZ {s : Fin 3 × Fin 7} {l : List RIdx} {δ : Reg → ℂ}
    (hδ : ∀ σ τ : Reg, σ (Sum.inl s) = τ (Sum.inl s) →
      (∀ q ∈ l, σ (Sum.inr q) = τ (Sum.inr q)) → δ σ = δ τ) (m : F2) (B : Matrix Rg Rg ℂ) :
    diagonal (fun σ => δ (Sum.elim (σ ∘ Sum.inl) 0)) * kr (onQ s (hZ m)) B =
      δ (Sum.elim (fun _ => m) 0) • kr (onQ s (hZ m)) B := by
  ext σ τ
  rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul, kr_apply, onQ_hZ_apply]
  by_cases h : (σ ∘ Sum.inl) s = m
  · rw [hδ (Sum.elim (σ ∘ Sum.inl) 0) (Sum.elim (fun _ => m) 0) h fun q _ => rfl]
  · rw [ite_eq_right h, zero_mul, zero_mul, mul_zero, mul_zero]

/-- **The circuit with classical wires replacing a measurement composes to a combination of the
Kraus operators of the measurement**: the projection of the measured qubit on the outcome `m`,
the outcome written into the record bits of the measurement. -/
theorem prodUpTo_measK_mem (xb : Bool) {t : ℕ} (ht : t < 14) {Z : ℕ → Matrix Reg Reg ℂ}
    (hZm : ∀ i < (measK xb t).length,
      Z i ∈ Set.range ((measK xb t).getD i (WLoc.idle ∅)).fam.op) :
    prodUpTo Z (measK xb t).length ∈ Submodule.span ℂ (Set.range fun p : F2 × (Fin 7 → F2) =>
      kr (piKron (Function.update (fun _ => 1) (sV t) (if xb then hX p.1 else hZ p.1)))
        (piKron fun q => if idxR q = t then wrF p.1 (p.2 q.2.2) else 1)) := by
  have hL := prodUpTo_mem_listProds ((measK xb t).map fun k => (k.fam, k.supp)) Z
    fun i hi => by
      rw [List.length_map] at hi
      have h := hZm i hi
      rw [List.getElem_map]
      rwa [List.getD_eq_getElem _ _ hi] at h
  rw [List.length_map] at hL
  rw [MFSteane.measK, List.map_append, List.map_append] at hL
  obtain ⟨M₁, h₁, MC, hC, hM⟩ := listProds_append _ _ hL
  obtain ⟨MH, hH, MR, hR, rfl⟩ := listProds_append _ _ h₁
  rw [show prodUpTo Z (MFSteane.measK xb t).length = MC * (MR * MH) from hM]
  have hnd : ((List.finRange 7).map (regOf t)).Nodup :=
    (List.nodup_finRange 7).map (regOf_injective t)
  have eC : ((List.finRange 7).map fun i => copyK (sV t) (regOf t i)).map
      (fun k : WLoc ECQ => (k.fam, k.supp)) = ((List.finRange 7).map (regOf t)).map
        fun q => ((copyK (sV t) q).fam, (copyK (sV t) q).supp) := by
    simp only [List.map_map]
    rfl
  rw [eC] at hC
  have hR' : MR ∈ listProds (((List.finRange 7).map (regOf t)).map fun q =>
      (resetR q, (∅ : Finset (Fin 3 × Fin 7)).disjSum {q})) := by
    refine listProds_mono ?_ hR
    rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun i _ => range_resetK_subset (regOf t i)
  have hMH : MH = if xb then hadS (sV t) else 1 := by
    cases xb
    · exact hH
    · obtain ⟨k, M', hM', rfl⟩ := hH
      obtain ⟨u, hu⟩ := range_hadK_subset (sV t) ⟨k, rfl⟩
      rw [show M' = 1 from hM', Matrix.one_mul, ← hu]
      rfl
  obtain ⟨δ, hδ, rfl⟩ := exists_eq_of_mem_listProds_copyK (sV t) hnd hC
  obtain ⟨ρ, rfl⟩ := exists_eq_of_mem_listProds_reset _ hnd hR'
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (DepthOne.permM _), diagonal_mul_reset hδ,
    ← Matrix.mul_assoc, permM_cpP_mul_diagonal, Matrix.mul_assoc (diagonal _), permM_cpP_mul_kr,
    Matrix.mul_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [diagonal_mul_kr_onQ_hZ hδ, Matrix.smul_mul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, fun i => ρ (regOf t i)), ?_⟩)
  have hB : (piKron fun q => if q ∈ (List.finRange 7).map (regOf t) then wrF m (ρ q) else 1) =
      piKron fun q => if idxR q = t then wrF m (ρ (regOf t q.2.2)) else 1 := by
    congr 1
    funext q
    by_cases h : idxR q = t
    · rw [ite_eq_left ((mem_map_regOf ht q).2 h), ite_eq_left h, regOf_eq h]
    · rw [ite_eq_right (fun h' => h ((mem_map_regOf ht q).1 h')), ite_eq_right h]
  dsimp only
  rw [hB, hMH]
  cases xb
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Matrix.mul_one]
    rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, hadS, kr_mul, Matrix.mul_one, onQ_mul_onQ, ← hX_eq]
    rfl

/-! ### The groups of an encoder -/

/-- An operator on the qubits of the Steane EC gadget placed on its qubits is the operator
tensored with the identity on the record bits. -/
theorem liftI_inl_eq_kr (A : Matrix V V ℂ) :
    liftI (Sum.inl : Fin 3 × Fin 7 → ECQ) A = kr A 1 := by
  ext σ τ
  have h : OffImg (Sum.inl : Fin 3 × Fin 7 → ECQ) σ τ ↔ σ ∘ Sum.inr = τ ∘ Sum.inr := by
    constructor
    · intro h
      funext q
      exact h (Sum.inr q) fun _ => Sum.inl_ne_inr
    · intro h b hb
      rcases b with a | q
      · exact absurd rfl (hb a)
      · exact congrFun h q
  rw [liftI, Matrix.of_apply, kr_apply, Matrix.one_apply]
  by_cases h' : σ ∘ Sum.inr = τ ∘ Sum.inr
  · rw [ite_eq_left (h.2 h'), ite_eq_left h', mul_one]
  · rw [ite_eq_right (fun h'' => h' (h.1 h'')), ite_eq_right h', mul_zero]

/-- **The location with classical wires of a location of the encoder of `|0̄⟩`**, on the
qubits `b`. -/
def encW {W R : Type} [DecidableEq W] (b : Fin 7 → W) : MemEC.QOp (Fin 7) R → WLoc W
  | .prep q => prep0 (b q)
  | .had q => WLoc.had (b q)
  | .cx q q' => WLoc.cnot (b q) (b q')
  | _ => WLoc.idle ∅

/-- The encoder of `|0̄⟩` with classical wires is the encoder of `MemEC.encOp`. -/
theorem encL_eq {W : Type} [DecidableEq W] (b : Fin 7 → W) :
    encL b = (List.range 19).map fun n => encW (R := Unit) b (MemEC.encOp n) :=
  rfl

/-- The preparation of `|0⟩` with classical wires on the qubit `b q` is the preparation on the
qubit `q` placed on the qubits `b`. -/
theorem encW_prep {W : Type} [Fintype W] [DecidableEq W] {b : Fin 7 → W}
    (hb : Function.Injective b) (q : Fin 7) (k : (encW (R := Unit) b (.prep q)).fam.idx) :
    ∃ o, (encW b (.prep q)).fam.op k =
      liftI b ((MemEC.QOp.prep q : MemEC.QOp (Fin 7) Unit).gate () o) := by
  change Lab ({b q} : Finset W) at k
  refine ⟨k.val (b q), ?_⟩
  change eraseOp {b q} (fun s => if s.val (b q) = 0 then 1 else 0) k =
    liftI b (BlockCode.place1 q (MemEC.ket0bra (k.val (b q))))
  rw [MemEC.liftI_place1 hb]
  conv_lhs => rw [← labOf_singleton_val (b q) k, ← on1_wrF, ← piKron_update_one]
  rfl

/-- The Hadamard gate with classical wires on the qubit `b q` is the Hadamard gate on `q`
placed on the qubits `b`. -/
theorem encW_had {W : Type} [Fintype W] [DecidableEq W] {b : Fin 7 → W}
    (hb : Function.Injective b) (q : Fin 7) (k : (encW (R := Unit) b (.had q)).fam.idx) :
    ∃ o, (encW b (.had q)).fam.op k =
      liftI b ((MemEC.QOp.had q : MemEC.QOp (Fin 7) Unit).gate () o) := by
  change Lab (∅ : Finset W) at k
  refine ⟨(), ?_⟩
  change on1 (b q) hadM * projOn ∅ k = liftI b (BlockCode.place1 q hadM)
  rw [projOn_empty, Matrix.mul_one, MemEC.liftI_place1 hb, ← piKron_update_one]
  rfl

/-- The `CNOT` with classical wires on the qubits `b q`, `b q'` is the `CNOT` on `q`, `q'`
placed on the qubits `b`. -/
theorem encW_cx {W : Type} [Fintype W] [DecidableEq W] {b : Fin 7 → W}
    (hb : Function.Injective b) (q q' : Fin 7) (k : (encW (R := Unit) b (.cx q q')).fam.idx) :
    ∃ o, (encW b (.cx q q')).fam.op k =
      liftI b ((MemEC.QOp.cx q q' : MemEC.QOp (Fin 7) Unit).gate () o) := by
  change Lab (∅ : Finset W) at k
  refine ⟨(), ?_⟩
  change DepthOne.permM (cnotMap (b q) (b q')) * projOn ∅ k = liftI b (MemEC.cxQ q q')
  rw [projOn_empty, Matrix.mul_one, MemEC.liftI_cxQ hb]
  rfl

/-- The locations of the encoder of `|0̄⟩`: preparations, Hadamard gates and `CNOT`s. -/
def IsEncOp {R : Type} : MemEC.QOp (Fin 7) R → Prop
  | .prep _ => True
  | .had _ => True
  | .cx _ _ => True
  | _ => False

/-- The `19` locations of the encoder of `|0̄⟩` are preparations, Hadamard gates and `CNOT`s. -/
theorem isEncOp_encOp {R : Type} {n : ℕ} (hn : n < 19) :
    IsEncOp (MemEC.encOp n : MemEC.QOp (Fin 7) R) := by
  interval_cases n <;> trivial

/-- **Every Kraus operator of a location of the encoder with classical wires is a Kraus
operator of the location of the encoder placed on the qubits `b`.** -/
theorem exists_encW_op {W : Type} [Fintype W] [DecidableEq W] {b : Fin 7 → W}
    (hb : Function.Injective b) {a : MemEC.QOp (Fin 7) Unit} (ha : IsEncOp a)
    (k : (encW b a).fam.idx) : ∃ o, (encW b a).fam.op k = liftI b (a.gate () o) := by
  cases a with
  | prep q => exact encW_prep hb q k
  | had q => exact encW_had hb q k
  | cx q q' => exact encW_cx hb q q' k
  | _ => exact ha.elim

/-- **The encoder of `|0̄⟩` with classical wires composes to a multiple of the preparation of
`|0̄⟩`** on the block `c` of the verified preparation `κ`. -/
theorem prodUpTo_encL_mem (κ : Fin 2) (c : Fin 3) {Y : ℕ → Matrix Reg2 Reg2 ℂ}
    (hY : ∀ i < (encL fun i => ιV κ (Sum.inl (c, i))).length,
      Y i ∈ Set.range ((encL fun i => ιV κ (Sum.inl (c, i))).getD i (WLoc.idle ∅)).fam.op) :
    prodUpTo Y (encL fun i => ιV κ (Sum.inl (c, i))).length ∈
      Submodule.span ℂ (Set.range fun x => liftI (ιV κ) (prepOp c zeta0 x)) := by
  set b : Fin 7 → ECQ2 := fun i => ιV κ (Sum.inl (c, i)) with hbdef
  have hb : Function.Injective b := fun i j h => by
    have h' := ιV_injective κ h
    simpa using h'
  have hlen : (encL b).length = 19 := rfl
  have h : ∀ n < 19, ∃ M, Y n = liftI b M ∧
      ∃ o, M = (MemEC.encOp n : MemEC.QOp (Fin 7) Unit).gate () o := by
    intro n hn
    have hYn := hY n (by rw [hlen]; exact hn)
    rw [encL_eq, getD_map_of_lt _ (by simpa using hn) 0,
      List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_range] at hYn
    obtain ⟨k, hk⟩ := hYn
    obtain ⟨o, ho⟩ := exists_encW_op hb (isEncOp_encOp hn) k
    exact ⟨_, by rw [← hk, ho], o, rfl⟩
  choose! M hM ho using h
  obtain ⟨x, hx⟩ := MemEC.encGad_eq (fun _ => ()) M ho
  obtain ⟨κ0, hκ0, hz⟩ := zeta0_eq
  rw [hlen, prodUpTo_congr hM, MemEC.prodUpTo_liftI' hb, hx, liftI_smul]
  have hb' : b = ιV κ ∘ (Sum.inl ∘ MemEC.blkQ c) := rfl
  rw [hb', ← MemEC.liftI_liftI (ιV_injective κ), ← MemEC.liftI_liftI Sum.inl_injective,
    MemEC.liftI_blkQ_ketBra, liftI_inl_eq_kr]
  have he : liftI (ιV κ) (prepOp c zeta0 x) = κ0 • liftI (ιV κ) (kr (resetV c sxInd x) 1) := by
    rw [prepOp, hz, resetV_smul, kr_smul_left, liftI_smul]
  have hk : liftI (ιV κ) (kr (resetV c sxInd x) 1) = κ0⁻¹ • liftI (ιV κ) (prepOp c zeta0 x) := by
    rw [he, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
  rw [hk, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **The last group acting on a wire**: the group of the correction reading a record bit, `118`
for a qubit. -/
def lastGrp : ECQ2 → ℕ
  | Sum.inl (Sum.inl _) => 118
  | Sum.inl (Sum.inr q) => 111 + q.2.2.val
  | Sum.inr (_, Sum.inl _) => 118
  | Sum.inr (κ, Sum.inr q) => 31 + 38 * κ.val + q.2.2.val

/-- A function of the configurations of the wires depending only on the wires `P`. -/
def DiagOn (P : ECQ2 → Prop) (δ : Reg2 → ℂ) : Prop :=
  ∀ σ τ : Reg2, (∀ w, P w → σ w = τ w) → δ σ = δ τ

/-- A function depending only on the wires `P` depends only on any larger set of wires. -/
theorem DiagOn.mono {P Q : ECQ2 → Prop} {δ : Reg2 → ℂ} (h : ∀ w, P w → Q w) (hδ : DiagOn P δ) :
    DiagOn Q δ :=
  fun σ τ hστ => hδ σ τ fun w hw => hστ w (h w hw)

/-- A diagonal operator depending only on the wires `P` commutes with an operator whose nonzero
entries do not change the wires `P`. -/
theorem mul_diagonal_comm {P : ECQ2 → Prop} {δ : Reg2 → ℂ} (hδ : DiagOn P δ)
    {M : Matrix Reg2 Reg2 ℂ} (hM : ∀ σ τ, M σ τ ≠ 0 → ∀ w, P w → σ w = τ w) :
    M * diagonal δ = diagonal δ * M := by
  ext σ τ
  rw [mul_diagonal, diagonal_mul]
  by_cases h : M σ τ = 0
  · rw [h, zero_mul, mul_zero]
  · rw [hδ σ τ (hM σ τ h), mul_comm]

/-- The qubits of a verified preparation are read by no correction. -/
theorem lastGrp_ιV_inl (κ : Fin 2) (q : Fin 3 × Fin 7) : lastGrp (ιV κ (Sum.inl q)) = 118 := by
  by_cases h : q.1 = 0 <;> simp [ιV, h, lastGrp]

/-- The record bit `q` of the verified preparation `κ` is last read by the correction of the
data qubit `q.2.2` of that preparation. -/
theorem lastGrp_ιV_inr (κ : Fin 2) (q : RIdx) :
    lastGrp (ιV κ (Sum.inr q)) = 31 + 38 * κ.val + q.2.2.val :=
  rfl

/-- The record bits acted on by the location `t` of the verified preparation: written by its
measurements, read by the correction of their qubit. -/
theorem vSupp_inr {t : ℕ} {q : RIdx} (h : Sum.inr q ∈ vSupp t) :
    (17 ≤ t ∧ t < 31) ∨ t = 31 + q.2.2.val := by
  unfold vSupp at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 <;> simp only [Fin.isValue, disjSum_empty, mem_map,
    Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_const, map_insert, map_singleton,
    mem_insert, mem_singleton, or_self, inr_mem_disjSum, mem_filter, mem_univ, true_and,
    notMem_empty] at h
  · omega
  · rw [h, fin7_val_of_lt (by omega)]
    omega

/-- The record bits acted on by the location `t` of the Steane EC gadget. -/
theorem ecSupp_inr {t : ℕ} {q : RIdx} (h : Sum.inr q ∈ ecSupp t) :
    (16 ≤ t ∧ t < 30) ∨ t = 30 + q.2.2.val := by
  unfold ecSupp at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 <;> simp only [Fin.isValue, disjSum_empty, mem_map,
    Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_const, map_insert, map_singleton,
    mem_insert, mem_singleton, or_self, inr_mem_disjSum, mem_filter, mem_univ, true_and,
    notMem_empty] at h
  · omega
  · rw [h, fin7_val_of_lt (by omega)]
    omega

/-- **Every wire of the location `l` is acted on until the group `l` at least.** -/
theorem le_lastGrp {l : ℕ} (hl : l < 118) {w : ECQ2} (hw : w ∈ ftSupp l) : l ≤ lastGrp w := by
  by_cases h0 : l < 38
  · obtain ⟨t, rfl⟩ : ∃ t, l = 0 + t := ⟨l, by omega⟩
    rw [ftSupp_ver0 (by omega)] at hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
    rcases u with q | q
    · simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inl]
      omega
    · have := vSupp_inr hu
      simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inr]
      omega
  by_cases h1 : l < 76
  · obtain ⟨t, rfl⟩ : ∃ t, l = 38 + t := ⟨l - 38, by omega⟩
    rw [ftSupp_ver1 (by omega)] at hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
    rcases u with q | q
    · simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inl]
      omega
    · have := vSupp_inr hu
      simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inr, Fin.isValue, Fin.val_one]
      omega
  by_cases h2 : l < 83
  · obtain ⟨t, rfl⟩ : ∃ t, l = 76 + t := ⟨l - 76, by omega⟩
    rw [ftSupp_had (by omega)] at hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
    rcases u with q | q
    · simp only [Function.Embedding.coeFn_mk, lastGrp]
      omega
    · simp at hu
  · obtain ⟨t, rfl⟩ : ∃ t, l = 83 + t := ⟨l - 83, by omega⟩
    rw [ftSupp_ec (by omega)] at hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
    rcases u with q | q
    · simp only [Function.Embedding.coeFn_mk, lastGrp]
      omega
    · have := ecSupp_inr hu
      simp only [Function.Embedding.coeFn_mk, lastGrp]
      omega

/-- The nonzero entries of a placed controlled single-qubit operator change only its target. -/
theorem liftI_ctl1_apply_eq {W : Type} [Fintype W] [DecidableEq W] {ι : W → ECQ2}
    {S : Finset W} {q : W} {P : Lab S → Matrix F2 F2 ℂ} {σ τ : Reg2}
    (h : liftI ι (ctl1 S q P) σ τ ≠ 0) {w : ECQ2} (hw : w ≠ ι q) : σ w = τ w := by
  simp only [liftI, Matrix.of_apply] at h
  split_ifs at h with hoff
  · by_cases hw' : ∃ a, ι a = w
    · obtain ⟨a, rfl⟩ := hw'
      simp only [ctl1, Matrix.of_apply] at h
      split_ifs at h with hc
      · exact hc a fun e => hw (e ▸ rfl)
      · exact absurd rfl h
    · exact hoff w fun a ha => hw' ⟨a, ha⟩
  · exact absurd rfl h

set_option maxRecDepth 8000 in
/-- **The ideal operators of the group `l` leave the wires of the groups up to `l` unchanged**:
the corrections change only their target qubit. -/
theorem ftGate_apply_eq {l : ℕ} (hl : l < 118) {C : Matrix Reg2 Reg2 ℂ}
    (hC : C ∈ Set.range (ftGate l).op) {σ τ : Reg2} (h : C σ τ ≠ 0) {w : ECQ2}
    (hw : lastGrp w ≤ l) : σ w = τ w := by
  by_cases hs : w ∈ ftSupp l
  · have hle := le_lastGrp hl hs
    by_cases h0 : l < 38
    · obtain ⟨t, rfl⟩ : ∃ t, l = 0 + t := ⟨l, by omega⟩
      rw [ftSupp_ver0 (by omega)] at hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hs
      rcases u with q | q
      · simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inl] at hw
        omega
      · have hq := vSupp_inr hu
        simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inr] at hw hle ⊢
        obtain ⟨i, rfl⟩ : ∃ i, t = 31 + i := ⟨t - 31, by omega⟩
        rw [ftGate_ver0 (by omega), vGate_corr (by omega), vcorrOp_eq] at hC
        obtain ⟨_, rfl⟩ := hC
        exact liftI_ctl1_apply_eq (S := ctlSet (fin7 i)) (q := Sum.inl (0, fin7 i))
          (P := fun s => pauli1 (gbit (rgOf s) (fin7 i)) 0) h (by simp [ιV])
    by_cases h1 : l < 76
    · obtain ⟨t, rfl⟩ : ∃ t, l = 38 + t := ⟨l - 38, by omega⟩
      rw [ftSupp_ver1 (by omega)] at hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hs
      rcases u with q | q
      · simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inl] at hw
        omega
      · have hq := vSupp_inr hu
        simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inr, Fin.isValue, Fin.val_one]
          at hw hle ⊢
        obtain ⟨i, rfl⟩ : ∃ i, t = 31 + i := ⟨t - 31, by omega⟩
        rw [ftGate_ver1 (by omega), vGate_corr (by omega), vcorrOp_eq] at hC
        obtain ⟨_, rfl⟩ := hC
        exact liftI_ctl1_apply_eq (S := ctlSet (fin7 i)) (q := Sum.inl (0, fin7 i))
          (P := fun s => pauli1 (gbit (rgOf s) (fin7 i)) 0) h (by simp [ιV])
    by_cases h2 : l < 83
    · obtain ⟨t, rfl⟩ : ∃ t, l = 76 + t := ⟨l - 76, by omega⟩
      rw [ftSupp_had (by omega)] at hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hs
      rcases u with q | q
      · simp only [Function.Embedding.coeFn_mk, lastGrp] at hw
        omega
      · simp at hu
    · obtain ⟨t, rfl⟩ : ∃ t, l = 83 + t := ⟨l - 83, by omega⟩
      rw [ftSupp_ec (by omega)] at hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hs
      rcases u with q | q
      · simp only [Function.Embedding.coeFn_mk, lastGrp] at hw
        omega
      · have hq := ecSupp_inr hu
        simp only [Function.Embedding.coeFn_mk, lastGrp] at hw hle ⊢
        obtain ⟨i, hi⟩ : ∃ i, 2 + t = 30 + i := ⟨t - 28, by omega⟩
        rw [ftGate_ec (by omega), hi, ecGate_corr (by omega), corrOp_eq] at hC
        obtain ⟨_, rfl⟩ := hC
        exact liftI_ctl1_apply_eq (S := ctlSet (fin7 i)) (q := Sum.inl (0, fin7 i))
          (P := fun s => pauli1 (corrX (rgOf s) (fin7 i)) (corrZ (rgOf s) (fin7 i))) h (by simp)
  · obtain ⟨g, rfl⟩ := hC
    by_contra hne
    exact h ((ftGate_local hl g).1 σ τ ⟨w, hs, hne⟩)

/-- **The ideal operators of the group `l`** of the measurement-free gadget: an ideal operator of
the location `l` of the gadget with measurements after a projection on wires of the group `l`. -/
noncomputable def idealSet (l : ℕ) : Set (Matrix Reg2 Reg2 ℂ) :=
  {M | ∃ C ∈ Set.range (ftGate l).op, ∃ δ : Reg2 → ℂ,
    DiagOn (fun w => lastGrp w = l) δ ∧ M = C * diagonal δ}

/-- **The operators allowed at the group `l`** of the measurement-free gadget for the fault path
`G` of groups: an operator on the qubits of the location if `l ∈ G`, otherwise an ideal operator
of the location after a projection on wires of the group `l`. -/
noncomputable def grpSet (G : Finset ℕ) (l : ℕ) : Set (Matrix Reg2 Reg2 ℂ) :=
  if l ∈ G then faultSet2 (ftSupp l) else idealSet l

/-- Products of one allowed operator per location of the gadget with measurements after a
diagonal operator on the wires of the first `m` groups. -/
noncomputable def diagSet (G : Finset ℕ) (m : ℕ) : Set (Matrix Reg2 Reg2 ℂ) :=
  {M | ∃ Δ : Reg2 → ℂ, DiagOn (fun w => lastGrp w < m) Δ ∧
    ∃ P ∈ prodSet (ftLocSet G) m, M = diagonal Δ * P}

/-- An operator of `S m` times a product of one operator of `S l` for each of the first `m` steps
is such a product for the first `m + 1` steps. -/
theorem mul_mem_prodSet {L : Type} [Fintype L] [DecidableEq L] {S : ℕ → Set (Matrix L L ℂ)}
    {m : ℕ} {A B : Matrix L L ℂ} (hA : A ∈ S m) (hB : B ∈ prodSet S m) :
    A * B ∈ prodSet S (m + 1) := by
  obtain ⟨Y, hY, rfl⟩ := hB
  refine ⟨Function.update Y m A, fun l hl => ?_, ?_⟩
  · by_cases h : l = m
    · subst h
      simpa using hA
    · rw [Function.update_of_ne h]
      exact hY l (by omega)
  · rw [prodUpTo_succ, Function.update_self]
    congr 1
    exact prodUpTo_congr fun t ht => (Function.update_of_ne (Nat.ne_of_lt ht) _ _).symm

/-- The nonzero entries of an operator on the qubits `T` do not change the other qubits. -/
theorem faultSet2_apply_eq {T : Finset ECQ2} {M : Matrix Reg2 Reg2 ℂ} (hM : M ∈ faultSet2 T)
    {σ τ : Reg2} (h : M σ τ ≠ 0) {w : ECQ2} (hw : w ∉ T) : σ w = τ w := by
  obtain ⟨B, rfl⟩ := hM
  by_contra hne
  exact h ((Matrix.isSupportedOn_piKron_ite T B).1 σ τ ⟨w, hw, hne⟩)

/-- **The projections of the groups commute to the end**: every product of one allowed operator
per group is a diagonal operator on the wires of the groups times a product of one allowed
operator per location of the gadget with measurements. -/
theorem prodSet_grpSet_subset (G : Finset ℕ) : ∀ m ≤ 118, prodSet (grpSet G) m ⊆ diagSet G m
  | 0, _ => by
    rintro _ ⟨Y, -, rfl⟩
    refine ⟨1, fun _ _ _ => rfl, 1, ⟨Y, fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩, ?_⟩
    simp [prodUpTo_zero]
  | m + 1, hm => by
    rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨Δ, hΔ, P, hP, hPe⟩ :=
      prodSet_grpSet_subset G m (by omega) ⟨Y, fun l hl => hY l (by omega), rfl⟩
    rw [prodUpTo_succ, hPe]
    have hYm := hY m (by omega)
    by_cases hG : m ∈ G
    · rw [grpSet, ite_eq_left hG] at hYm
      refine ⟨Δ, hΔ.mono fun w hw => by omega, Y m * P,
        mul_mem_prodSet (by rwa [ftLocSet, ite_eq_left hG]) hP, ?_⟩
      have hc : Y m * diagonal Δ = diagonal Δ * Y m := mul_diagonal_comm hΔ fun σ τ h w hw =>
        faultSet2_apply_eq hYm h fun hs => by have := le_lastGrp (by omega) hs; omega
      rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
    · rw [grpSet, ite_eq_right hG, idealSet] at hYm
      obtain ⟨C, hC, δ, hδ, hYe⟩ := hYm
      refine ⟨fun σ => δ σ * Δ σ, fun σ τ hστ => ?_, C * P,
        mul_mem_prodSet (by rwa [ftLocSet, ite_eq_right hG]) hP, ?_⟩
      · dsimp only
        rw [hδ σ τ fun w hw => hστ w (by omega), hΔ σ τ fun w hw => hστ w (by omega)]
      · have hcomm := mul_diagonal_comm (M := C) (δ := fun σ => δ σ * Δ σ)
          (P := fun w => lastGrp w < m + 1)
          (fun σ τ hστ => by
            dsimp only
            rw [hδ σ τ fun w hw => hστ w (by omega), hΔ σ τ fun w hw => hστ w (by omega)])
          fun σ τ h w hw => ftGate_apply_eq (by omega) hC h (by omega)
        rw [hYe, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal δ), diagonal_mul_diagonal,
          ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]

/-- **A diagonal operator on the record bits is a scalar on a slice**: the slices fix every wire
but the data qubits. -/
theorem vsl_diagonal_mul {Δ : Reg2 → ℂ} (hΔ : DiagOn (fun w => lastGrp w < 118) Δ)
    (P : Matrix Reg2 Reg2 ℂ) (a b a' b' : Fin 7 → F2) (r r' : Rg) (x x' : XQ → F2) :
    vsl a b a' b' (rslR r r' (xsl x x' (diagonal Δ * P))) =
      Δ (Sum.elim (Sum.elim (gl 0 a b) r) x) • vsl a b a' b' (rslR r r' (xsl x x' P)) := by
  ext d d'
  simp only [vsl, rslR, xsl, Matrix.of_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  refine hΔ _ _ fun w hw => ?_
  rcases w with (q | q) | q
  · exact absurd hw (by simp [lastGrp])
  · rfl
  · rfl

/-! ### Locations placed on other wires -/

/-- **Every labelled Kraus operator of a placed location is a placed labelled Kraus operator of
the location.** -/
theorem _root_.WLoc.exists_liftI_op {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W']
    [DecidableEq W'] (ι : W ↪ W') (k : WLoc W) (b : (k.map ι).fam.idx) :
    ∃ a, liftI ι (k.fam.op a) = (k.map ι).fam.op b := by
  cases k with
  | idle S => exact exists_liftI_mul_projOn ι (liftI_one _) (Finset.map_empty ι) b
  | hold S => exact exists_liftI_mul_projOn ι (liftI_one _) rfl b
  | cnot x y =>
    exact exists_liftI_mul_projOn ι (liftI_permM ι (cnotMap_comp ι x y) (offImg_cnotMap ι x y))
      (Finset.map_empty ι) b
  | had x =>
    have hU : liftI ι (on1 x hadM) = on1 (ι x) hadM := by
      rw [on1_eq_ctl1, on1_eq_ctl1]
      exact liftI_ctl1 ι (Finset.map_empty ι) x fun _ => rfl
    exact exists_liftI_mul_projOn ι hU (Finset.map_empty ι) b
  | prep S ζ =>
    exact exists_liftI_eraseOp ι rfl (ζ := ζ) (ζ' := fun s => ζ (labPull ι S s))
      (fun σ => by simp only [labPull_labOf_map]) b
  | reset c =>
    exact exists_liftI_eraseOp ι (Finset.map_singleton ι c)
      (ζ := fun s => if s.val c = 0 then 1 else 0)
      (ζ' := fun s => if s.val (ι c) = 0 then 1 else 0) (fun σ => by simp [labOf]) b
  | copy q c =>
    exact exists_liftI_mul_projOn ι (liftI_permM ι (cnotMap_comp ι q c) (offImg_cnotMap ι q c))
      (by rw [Finset.map_insert, Finset.map_singleton]) b
  | bgate S g =>
    exact exists_liftI_mul_projOn ι (liftI_permM ι (bgMap_comp ι S g) (offImg_bgMap ι S _)) rfl b
  | cpauli S q x y =>
    exact exists_liftI_mul_projOn ι
      (liftI_ctl1 ι rfl q fun σ => by simp only [labPull_labOf_map]) rfl b
  | cphase c q j =>
    exact exists_liftI_mul_projOn ι (liftI_ctl1 ι (toFinset_optionMap ι c).symm q fun σ => by
      simp only [forall_toFinset_optionMap_iff]) (toFinset_optionMap ι c).symm b

/-- **Products along a placed list of locations are placed products along the list.** -/
theorem exists_prodUpTo_map_liftI (ι : ECQ ↪ ECQ2) (K : List (WLoc ECQ))
    {Y : ℕ → Matrix Reg2 Reg2 ℂ}
    (hY : ∀ i < K.length, Y i ∈ Set.range ((K.map (WLoc.map ι)).getD i (WLoc.idle ∅)).fam.op) :
    ∃ Z : ℕ → Matrix Reg Reg ℂ, (∀ i < K.length,
      Z i ∈ Set.range (K.getD i (WLoc.idle ∅)).fam.op) ∧
      prodUpTo Y K.length = liftI ι (prodUpTo Z K.length) := by
  have h : ∀ i < K.length, ∃ Z, Z ∈ Set.range (K.getD i (WLoc.idle ∅)).fam.op ∧
      Y i = liftI ι Z := by
    intro i hi
    have hYi := hY i hi
    rw [getD_map_of_lt _ hi (WLoc.idle ∅)] at hYi
    obtain ⟨b, hb⟩ := hYi
    obtain ⟨a, ha⟩ := WLoc.exists_liftI_op ι _ b
    exact ⟨_, ⟨a, rfl⟩, by rw [← hb, ← ha]⟩
  choose! Z hZ hYZ using h
  exact ⟨Z, hZ, (prodUpTo_congr hYZ).trans (MemEC.prodUpTo_liftI' ι.injective Z _)⟩

/-- **A placed gate reading wires of the group `l`** is an ideal operator of the group `l`. -/
theorem liftI_mul_projOn_mem_idealSet {l : ℕ} {ι : ECQ ↪ ECQ2} {U : Matrix Reg Reg ℂ}
    {D : Finset ECQ} (hU : liftI ι U ∈ Set.range (ftGate l).op)
    (hD : ∀ w ∈ D, lastGrp (ι w) = l) (s : Lab D) : liftI ι (U * projOn D s) ∈ idealSet l := by
  rw [liftI_mul ι.injective, liftI_projOn]
  refine ⟨_, hU, fun σ => if labOf (D.map ι) σ = labPush ι D s then 1 else 0,
    fun σ τ h => ?_, rfl⟩
  dsimp only
  rw [labOf_congr fun w hw => h w ?_]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hw
  exact hD u hu

/-- An ideal operator of the location `l` is an ideal operator of the group `l`. -/
theorem mem_idealSet_of_mem_range {l : ℕ} {C : Matrix Reg2 Reg2 ℂ}
    (hC : C ∈ Set.range (ftGate l).op) : C ∈ idealSet l :=
  ⟨C, hC, fun _ => 1, fun _ _ _ => rfl, by rw [diagonal_one, Matrix.mul_one]⟩

/-! ### The groups of one location -/

/-- The record bits read by the correction of the qubit `i`. -/
theorem mem_ctlSet {i : Fin 7} {w : ECQ} (hw : w ∈ ctlSet i) : ∃ q : RIdx, w = Sum.inr q ∧
    q.2.2 = i := by
  rcases w with q | q
  · simp [ctlSet] at hw
  · exact ⟨q, rfl, by simpa [ctlSet] using hw⟩

set_option maxRecDepth 8000 in
/-- **A location of the verified preparation other than a preparation or a measurement is a gate
reading the record bits of its group.** -/
theorem vK_fam {t : ℕ} (h3 : 3 ≤ t) (ht : t < 38) (hm : ¬(17 ≤ t ∧ t < 31)) :
    ∃ (U : Matrix Reg Reg ℂ) (D : Finset ECQ), (∀ a, ∃ s, (vK t).fam.op a = U * projOn D s) ∧
      U ∈ Set.range (vGate t).op ∧ ∀ w ∈ D, ∃ q : RIdx, w = Sum.inr q ∧ t = 31 + q.2.2.val := by
  by_cases h1 : t < 10
  · obtain ⟨u, rfl⟩ : ∃ u, t = 3 + u := ⟨t - 3, by omega⟩
    have hv : vK (3 + u) = cxK 0 1 (fin7 u) := by
      unfold vK
      split_ifs <;> first | (exfalso; omega) | simp
    rw [hv, vGate_cxB (by omega), cxOp_eq]
    exact ⟨_, ∅, fun a => ⟨a, rfl⟩, ⟨(), rfl⟩, by simp⟩
  by_cases h2 : t < 17
  · obtain ⟨u, rfl⟩ : ∃ u, t = 10 + u := ⟨t - 10, by omega⟩
    have hv : vK (10 + u) = cxK 0 2 (fin7 u) := by
      unfold vK
      split_ifs <;> first | (exfalso; omega) | simp
    rw [hv, vGate_cxC (by omega), cxOp_eq]
    exact ⟨_, ∅, fun a => ⟨a, rfl⟩, ⟨(), rfl⟩, by simp⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = 31 + u := ⟨t - 31, by omega⟩
    have hv : vK (31 + u) = vcorrK (fin7 u) := by
      unfold vK
      split_ifs <;> first | (exfalso; omega) | simp
    rw [hv, vGate_corr (by omega), vcorrOp_eq]
    refine ⟨_, ctlSet (fin7 u), fun a => ⟨a, rfl⟩, ⟨(), rfl⟩, fun w hw => ?_⟩
    obtain ⟨q, rfl, hq⟩ := mem_ctlSet hw
    exact ⟨q, rfl, by rw [hq, fin7_val_of_lt (by omega)]⟩

set_option maxRecDepth 8000 in
/-- **A location of the Steane EC gadget other than a preparation or a measurement is a gate
reading the record bits of its group.** -/
theorem ecK_fam {t : ℕ} (h2 : 2 ≤ t) (ht : t < 37) (hm : ¬(16 ≤ t ∧ t < 30)) :
    ∃ (U : Matrix Reg Reg ℂ) (D : Finset ECQ), (∀ a, ∃ s, (ecK t).fam.op a = U * projOn D s) ∧
      U ∈ Set.range (ecGate t).op ∧ ∀ w ∈ D, ∃ q : RIdx, w = Sum.inr q ∧ t = 30 + q.2.2.val := by
  by_cases h1 : t < 9
  · obtain ⟨u, rfl⟩ : ∃ u, t = 2 + u := ⟨t - 2, by omega⟩
    have hv : ecK (2 + u) = cxK 1 0 (fin7 u) := by
      rw [ecK, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    rw [hv, ecGate_cx1 (by omega), cxOp_eq]
    exact ⟨_, ∅, fun a => ⟨a, rfl⟩, ⟨(), rfl⟩, by simp⟩
  by_cases h2 : t < 16
  · obtain ⟨u, rfl⟩ : ∃ u, t = 9 + u := ⟨t - 9, by omega⟩
    have hv : ecK (9 + u) = cxK 0 2 (fin7 u) := by
      rw [ecK, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    rw [hv, ecGate_cx2 (by omega), cxOp_eq]
    exact ⟨_, ∅, fun a => ⟨a, rfl⟩, ⟨(), rfl⟩, by simp⟩
  · obtain ⟨u, rfl⟩ : ∃ u, t = 30 + u := ⟨t - 30, by omega⟩
    have hv : ecK (30 + u) = corrK (fin7 u) := by
      rw [ecK, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        Nat.add_sub_cancel_left]
    rw [hv, ecGate_corr (by omega), corrOp_eq]
    refine ⟨_, ctlSet (fin7 u), fun a => ⟨a, rfl⟩, ⟨(), rfl⟩, fun w hw => ?_⟩
    obtain ⟨q, rfl, hq⟩ := mem_ctlSet hw
    exact ⟨q, rfl, by rw [hq, fin7_val_of_lt (by omega)]⟩

/-- A labelled Kraus operator of a placed gate reading wires of the group `l`, whose gate is the
ideal operator of the location `l`, is an ideal operator of the group `l`. -/
theorem mem_idealSet_of_map {l : ℕ} {ι : ECQ ↪ ECQ2} {k : WLoc ECQ} {G : KFam Reg}
    (hk : ftK l = k.map ι) (hG : ftGate l = liftK ι G)
    (hfam : ∃ (U : Matrix Reg Reg ℂ) (D : Finset ECQ), (∀ a, ∃ s, k.fam.op a = U * projOn D s) ∧
      U ∈ Set.range G.op ∧ ∀ w ∈ D, lastGrp (ι w) = l)
    {M : Matrix Reg2 Reg2 ℂ} (hM : M ∈ Set.range (ftK l).fam.op) : M ∈ idealSet l := by
  obtain ⟨U, D, hfam, ⟨g, hg⟩, hD⟩ := hfam
  rw [hk] at hM
  obtain ⟨b, rfl⟩ := hM
  obtain ⟨a, ha⟩ := WLoc.exists_liftI_op ι k b
  obtain ⟨s, hs⟩ := hfam a
  rw [← ha, hs]
  exact liftI_mul_projOn_mem_idealSet (by rw [hG]; exact ⟨g, by rw [← hg]; rfl⟩) hD s

set_option maxRecDepth 8000 in
/-- **The group of a location that is neither a preparation of an encoded ancilla nor a
measurement**: its labelled Kraus operators are ideal operators of the group. -/
theorem ftK_mem_idealSet {l : ℕ} (hl : l < 118) (hm : ¬IsMeasLoc l)
    (he : ¬(l < 3 ∨ (38 ≤ l ∧ l < 41))) {M : Matrix Reg2 Reg2 ℂ}
    (hM : M ∈ Set.range (ftK l).fam.op) : M ∈ idealSet l := by
  simp only [IsMeasLoc, not_or] at hm
  by_cases h0 : l < 38
  · refine mem_idealSet_of_map (G := vGate l) (by rw [ftK, ite_eq_left h0])
      (by rw [ftGate, ite_eq_left h0]; rfl) ?_ hM
    obtain ⟨U, D, hfam, hU, hD⟩ := vK_fam (t := l) (by omega) h0 (by omega)
    refine ⟨U, D, hfam, hU, fun w hw => ?_⟩
    obtain ⟨q, rfl, hq⟩ := hD w hw
    simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inr]
    omega
  by_cases h1 : l < 76
  · refine mem_idealSet_of_map (G := vGate (l - 38)) (by rw [ftK, ite_eq_right h0, ite_eq_left h1])
      (by rw [ftGate, ite_eq_right h0, ite_eq_left h1]; rfl) ?_ hM
    obtain ⟨U, D, hfam, hU, hD⟩ := vK_fam (t := l - 38) (by omega) (by omega) (by omega)
    refine ⟨U, D, hfam, hU, fun w hw => ?_⟩
    obtain ⟨q, rfl, hq⟩ := hD w hw
    simp only [Function.Embedding.coeFn_mk, lastGrp_ιV_inr, Fin.isValue, Fin.val_one]
    omega
  by_cases h2 : l < 83
  · refine mem_idealSet_of_map (G := KFam.unitFam (hOp (fin7 (l - 76))))
      (by rw [ftK, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2])
      (by rw [ftGate, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; rfl) ?_ hM
    refine ⟨hOp (fin7 (l - 76)), ∅, fun a => ⟨a, ?_⟩, ⟨(), rfl⟩, by simp⟩
    rw [show hOp (fin7 (l - 76)) = hadS (2, fin7 (l - 76)) from rfl, hadS_eq_on1]
    rfl
  · refine mem_idealSet_of_map (G := ecGate (l - 81))
      (by rw [ftK, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2])
      (by rw [ftGate, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left hl]; rfl)
      ?_ hM
    obtain ⟨U, D, hfam, hU, hD⟩ := ecK_fam (t := l - 81) (by omega) (by omega) (by omega)
    refine ⟨U, D, hfam, hU, fun w hw => ?_⟩
    obtain ⟨q, rfl, hq⟩ := hD w hw
    simp only [Function.Embedding.coeFn_mk, lastGrp]
    omega

/-! ### The groups of the EC gadget of a qubit -/

/-- **The locations with classical wires replacing a measurement** are the circuit replacing the
measurement placed on `ι`, and the Kraus operators of the measurement placed on `ι` are Kraus
operators of the location. -/
theorem kSub_meas_gate {l : ℕ} (hm : IsMeasLoc l) :
    ∃ (ι : ECQ ↪ ECQ2) (xb : Bool) (t : ℕ), t < 14 ∧ kSub l = (measK xb t).map (WLoc.map ι) ∧
      ∀ (m : F2) (r : Fin 7 → F2), liftI ι (kr (piKron (Function.update (fun _ => 1) (sV t)
        (if xb then hX m else hZ m))) (piKron fun q => if idxR q = t then wrF m (r q.2.2) else 1))
        ∈ Set.range (ftGate l).op := by
  rcases hm with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, l = 17 + t := ⟨l - 17, by omega⟩
    refine ⟨⟨ιV 0, ιV_injective 0⟩, false, t, by omega, ?_, fun m r => ?_⟩
    · rw [kSub, ite_eq_left h, Nat.add_sub_cancel_left]
    · have e := ftGate_ver0 (t := 17 + t) (by omega)
      rw [zero_add, vGate_meas (by omega)] at e
      rw [e]
      exact ⟨(m, r), rfl⟩
  · obtain ⟨t, rfl⟩ : ∃ t, l = 55 + t := ⟨l - 55, by omega⟩
    refine ⟨⟨ιV 1, ιV_injective 1⟩, false, t, by omega, ?_, fun m r => ?_⟩
    · rw [kSub, ite_eq_right (by omega), ite_eq_left h, Nat.add_sub_cancel_left]
    · have e := ftGate_ver1 (t := 17 + t) (by omega)
      rw [show 38 + (17 + t) = 55 + t by omega, vGate_meas (by omega)] at e
      rw [e]
      exact ⟨(m, r), rfl⟩
  · obtain ⟨t, rfl⟩ : ∃ t, l = 97 + t := ⟨l - 97, by omega⟩
    refine ⟨⟨Sum.inl, Sum.inl_injective⟩, decide (t < 7), t, by omega, ?_, fun m r => ?_⟩
    · rw [kSub, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h,
        Nat.add_sub_cancel_left]
    · have e := ftGate_ec (t := 14 + t) (by omega)
      rw [show 83 + (14 + t) = 97 + t by omega, show 2 + (14 + t) = 16 + t by omega,
        ecGate_meas (by omega)] at e
      rw [e]
      refine ⟨(m, r), ?_⟩
      have hmF : mF t m = if decide (t < 7) = true then hX m else hZ m := by
        by_cases h7 : t < 7
        · rw [mF, ite_eq_left h7, ite_eq_left (decide_eq_true h7)]
        · rw [mF, ite_eq_right h7, ite_eq_right (fun h => h7 (of_decide_eq_true h))]
      have e2 : measOp t m r = kr (piKron (Function.update (fun _ => 1) (sV t)
          (if decide (t < 7) = true then hX m else hZ m)))
          (piKron fun q => if idxR q = t then wrF m (r q.2.2) else 1) := by
        rw [measOp, hmF]
      exact congrArg (liftI Sum.inl) e2

/-- **The locations with classical wires replacing a measurement compose to ideal operators of
the measurement.** -/
theorem prodUpTo_kSub_meas_mem {l : ℕ} (hm : IsMeasLoc l) {Y : ℕ → Matrix Reg2 Reg2 ℂ}
    (hY : ∀ i < (kSub l).length, Y i ∈ Set.range ((kSub l).getD i (WLoc.idle ∅)).fam.op) :
    prodUpTo Y (kSub l).length ∈ Submodule.span ℂ (idealSet l) := by
  obtain ⟨ι, xb, t, ht, hk, hg⟩ := kSub_meas_gate hm
  rw [hk, List.length_map] at hY ⊢
  obtain ⟨Z, hZ, hYZ⟩ := exists_prodUpTo_map_liftI ι (measK xb t) hY
  rw [hYZ]
  refine mem_of_span_of_linear (liftI ι) (liftI_add ι) (liftI_smul ι) (prodUpTo_measK_mem xb ht hZ)
    ?_
  rintro _ ⟨p, rfl⟩
  exact Submodule.subset_span (mem_idealSet_of_mem_range (hg p.1 p.2))

/-- The preparation of `|0̄⟩` on the block `c` of the verified preparation `κ` is an ideal
operator of its location. -/
theorem prepOp_mem_idealSet {κ : Fin 2} {c : Fin 3} {l : ℕ}
    (hl : ftGate l = liftK (ιV κ) (vGate c.val)) (x : Fin 7 → F2) :
    liftI (ιV κ) (prepOp c zeta0 x) ∈ idealSet l := by
  refine mem_idealSet_of_mem_range ?_
  rw [hl, vGate_prep]
  exact ⟨x, rfl⟩

/-- The encoder replacing the location `l` has `19` locations. -/
theorem length_encL {W : Type} (b : Fin 7 → W) : (encL b).length = 19 :=
  rfl

set_option maxRecDepth 8000 in
/-- **The locations replacing a location of the Steane EC gadget with verified ancillas compose
to ideal operators of the location.** -/
theorem prodUpTo_kSubE_mem {l : ℕ} (hl : l < 118) {Y : ℕ → Matrix Reg2 Reg2 ℂ}
    (hY : ∀ i < (kSubE l).length, Y i ∈ Set.range ((kSubE l).getD i (WLoc.idle ∅)).fam.op) :
    prodUpTo Y (kSubE l).length ∈ Submodule.span ℂ (idealSet l) := by
  by_cases h3 : l < 3
  · have hk : kSubE l = encL fun i => ιV 0 (Sum.inl (⟨l, h3⟩, i)) := by rw [kSubE, dite_eq_left h3]
    rw [hk] at hY ⊢
    refine Submodule.span_mono ?_ (prodUpTo_encL_mem 0 ⟨l, h3⟩ hY)
    rintro _ ⟨x, rfl⟩
    have e := ftGate_ver0 (t := l) (by omega)
    rw [zero_add] at e
    exact prepOp_mem_idealSet e x
  by_cases h38 : 38 ≤ l ∧ l < 41
  · have hk : kSubE l = encL fun i => ιV 1 (Sum.inl (⟨l - 38, by omega⟩, i)) := by
      rw [kSubE, dite_eq_right h3, dite_eq_left h38]
    rw [hk] at hY ⊢
    refine Submodule.span_mono ?_ (prodUpTo_encL_mem 1 ⟨l - 38, by omega⟩ hY)
    rintro _ ⟨x, rfl⟩
    have e := ftGate_ver1 (t := l - 38) (by omega)
    rw [show 38 + (l - 38) = l by omega] at e
    exact prepOp_mem_idealSet e x
  have hk : kSubE l = kSub l := by rw [kSubE, dite_eq_right h3, dite_eq_right h38]
  rw [hk] at hY ⊢
  by_cases hm : IsMeasLoc l
  · exact prodUpTo_kSub_meas_mem hm hY
  · rw [kSub_gate hm] at hY ⊢
    rw [List.length_singleton, prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
    exact Submodule.subset_span (ftK_mem_idealSet hl hm (by omega) (hY 0 (by simp)))

/-- The wires of a location of the encoder on the qubits `b` are among the qubits `b`. -/
theorem supp_encW_subset {W R : Type} [DecidableEq W] (b : Fin 7 → W)
    (a : MemEC.QOp (Fin 7) R) : (encW b a).supp ⊆ univ.image b := by
  cases a with
  | prep q => exact Finset.singleton_subset_iff.2 (mem_image_of_mem b (mem_univ q))
  | had q => exact Finset.singleton_subset_iff.2 (mem_image_of_mem b (mem_univ q))
  | cx q q' => exact Finset.insert_subset_iff.2 ⟨mem_image_of_mem b (mem_univ q),
      Finset.singleton_subset_iff.2 (mem_image_of_mem b (mem_univ q'))⟩
  | _ => exact Finset.empty_subset _

set_option maxRecDepth 8000 in
/-- **The locations replacing a location of the Steane EC gadget with verified ancillas act on
wires of the location.** -/
theorem supp_kSubE_subset {l : ℕ} (hl : l < 118) {i : ℕ} (hi : i < (kSubE l).length) :
    ((kSubE l).getD i (WLoc.idle ∅)).supp ⊆ ftSupp l := by
  have henc : ∀ (κ : Fin 2) (c : Fin 3), ftSupp l = (vSupp c.val).map ⟨ιV κ, ιV_injective κ⟩ →
      i < 19 → ((encL fun j => ιV κ (Sum.inl (c, j))).getD i (WLoc.idle ∅)).supp ⊆ ftSupp l := by
    intro κ c hs hi'
    rw [encL_eq, getD_map_of_lt _ (by simpa using hi') 0,
      List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_range, hs, vSupp_prep]
    refine (supp_encW_subset _ _).trans fun w hw => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_map.2 ⟨Sum.inl (c, j), by simp [blkSet], rfl⟩
  by_cases h3 : l < 3
  · rw [kSubE, dite_eq_left h3] at hi ⊢
    refine henc 0 ⟨l, h3⟩ ?_ (by rwa [length_encL] at hi)
    have e := ftSupp_ver0 (t := l) (by omega)
    rwa [zero_add] at e
  by_cases h38 : 38 ≤ l ∧ l < 41
  · rw [kSubE, dite_eq_right h3, dite_eq_left h38] at hi ⊢
    refine henc 1 ⟨l - 38, by omega⟩ ?_ (by rwa [length_encL] at hi)
    have e := ftSupp_ver1 (t := l - 38) (by omega)
    rwa [show 38 + (l - 38) = l by omega] at e
  rw [kSubE, dite_eq_right h3, dite_eq_right h38] at hi ⊢
  have hi' : i < (mfSub l).length := by rwa [length_mfSub, ← length_kSub]
  refine ((refines_getD (forall₂_kSub hl) hi' (KFam.one, ∅) (WLoc.idle ∅)).2.1).trans ?_
  refine mfSub_supp_subset hl ?_
  rw [List.getD_eq_getElem _ _ hi']
  exact List.getElem_mem hi'

/-! ### The grouping of the locations of the EC gadget of a qubit -/

/-- The number of locations replacing the location `l` of the Steane EC gadget with verified
ancillas. -/
noncomputable def qlen (l : ℕ) : ℕ := (kSubE l).length

/-- The first location of the EC gadget of a qubit replacing the location `l`. -/
noncomputable def qStart (l : ℕ) : ℕ := ((List.range l).map qlen).sum

/-- **The location of the Steane EC gadget with verified ancillas replaced by the location `p`
of the EC gadget of a qubit.** -/
noncomputable def qGrp (p : ℕ) : ℕ :=
  ((List.range 118).flatMap fun l => List.replicate (qlen l) l).getD p 0

/-- The location `qStart l + i` replaces the location `l`. -/
theorem qGrp_eq {l i : ℕ} (hl : l < 118) (hi : i < qlen l) : qGrp (qStart l + i) = l := by
  have h := getD_flatMap_range_sum (fun l => List.replicate (qlen l) l) qlen
    (fun l => List.length_replicate) 0 118 l hl i hi
  simp only [List.getD_replicate _ hi] at h
  exact h

/-- The EC gadget of a qubit has `qStart 118` locations. -/
theorem length_ecQ : ecQ.length = qStart 118 := by
  rw [ecQ, List.length_flatMap]
  rfl

/-- The EC gadget of a bit has `224` locations. -/
theorem length_ecB : ecB.length = 224 := by
  simp [ecB, ecB1]

/-- Every location of the Steane EC gadget with verified ancillas is replaced by at least as many
locations in the EC gadget of a qubit as in the measurement-free gadget. -/
theorem mlen_le_qlen (l : ℕ) : mlen l ≤ qlen l := by
  rw [qlen, kSubE]
  split_ifs with h1 h2
  · rw [length_encL]
    unfold mlen
    split_ifs <;> omega
  · rw [length_encL]
    unfold mlen
    split_ifs <;> omega
  · rw [length_kSub]

/-- **The EC gadget of a qubit is longer than the EC gadget of a bit.** -/
theorem length_ecB_le_length_ecQ : ecB.length ≤ ecQ.length := by
  have h : mfStart 118 ≤ qStart 118 := List.sum_le_sum fun l _ => mlen_le_qlen l
  rw [mfStart_eq_mfN, mfN_eq] at h
  rw [length_ecB, length_ecQ]
  omega

/-- **The operators allowed at the location `p` of the EC gadget of a qubit** for the fault path
`F`: an operator on its wires if `p ∈ F`, its Kraus operators otherwise. -/
noncomputable def ecqSet (F : Finset ℕ) (p : ℕ) : Set (Matrix Reg2 Reg2 ℂ) :=
  if p ∈ F then faultSet2 (ecQ.getD p (WLoc.idle ∅)).supp
  else Set.range (ecQ.getD p (WLoc.idle ∅)).fam.op

/-- **The locations replacing a location compose to an operator allowed at that location**: an
ideal operator if none of them is faulty, an operator on its wires otherwise. -/
theorem prodUpTo_ecqGroup_mem (F : Finset ℕ) {l : ℕ} (hl : l < 118)
    (Y : ℕ → Matrix Reg2 Reg2 ℂ) (hY : ∀ i < qlen l, Y i ∈ ecqSet F (qStart l + i)) :
    prodUpTo Y (qlen l) ∈ Submodule.span ℂ (grpSet (F.image qGrp) l) := by
  have hget : ∀ i < qlen l,
      ecQ.getD (qStart l + i) (WLoc.idle ∅) = (kSubE l).getD i (WLoc.idle ∅) :=
    fun i hi => getD_flatMap_range_sum kSubE qlen (fun _ => rfl) _ 118 l hl i hi
  by_cases hlF : l ∈ F.image qGrp
  · rw [grpSet, ite_eq_left hlF, faultSet2, ← supportedOperators_eq_span_piKron]
    refine isSupportedOn_prodUpTo fun i hi => ?_
    have hsub := supp_kSubE_subset hl hi
    have hYi := hY i hi
    by_cases hiF : qStart l + i ∈ F
    · rw [ecqSet, ite_eq_left hiF, hget i hi] at hYi
      obtain ⟨B, hB⟩ := hYi
      rw [← hB]
      exact (Matrix.isSupportedOn_piKron_ite _ B).mono hsub
    · rw [ecqSet, ite_eq_right hiF, hget i hi] at hYi
      obtain ⟨k, hk⟩ := hYi
      rw [← hk]
      exact (WLoc.fam_local _ k).mono hsub
  · have hnot : ∀ i < qlen l, qStart l + i ∉ F := fun i hi hF =>
      hlF (Finset.mem_image.2 ⟨_, hF, qGrp_eq hl hi⟩)
    rw [grpSet, ite_eq_right hlF]
    refine prodUpTo_kSubE_mem hl fun i hi => ?_
    have hYi := hY i hi
    rwa [ecqSet, ite_eq_right (hnot i hi), hget i hi] at hYi

set_option maxRecDepth 8000 in
/-- **The EC gadget of a qubit against the gadget with measurements**: every product of one
operator per location of the EC gadget of a qubit, ideal outside `F` and arbitrary on the wires
of the locations of `F`, is a combination of products of one allowed operator per group, for the
fault path `F.image qGrp` of groups. -/
theorem prodSet_ecqSet_subset (F : Finset ℕ) :
    prodSet (ecqSet F) (qStart 118) ⊆
      Submodule.span ℂ (prodSet (grpSet (F.image qGrp)) 118) := by
  let sub : ℕ → List (Set (Matrix Reg2 Reg2 ℂ)) := fun l =>
    (List.range (qlen l)).map fun i => ecqSet F (qStart l + i)
  have hlen : ∀ l, (sub l).length = qlen l := fun l => by simp [sub]
  have hflatLen : ((List.range 118).flatMap sub).length = qStart 118 := by
    rw [List.length_flatMap]
    simp only [hlen]
    rfl
  have hflat : ∀ p < qStart 118, ((List.range 118).flatMap sub).getD p ∅ = ecqSet F p := by
    intro p hp
    obtain ⟨l, i, hl, hi, rfl⟩ := exists_lt_sum_map_range qlen hp
    rw [getD_flatMap_range_sum sub qlen hlen ∅ 118 l hl i hi,
      List.getD_eq_getElem _ _ (by rwa [hlen])]
    simp only [sub, List.getElem_map, List.getElem_range]
    rfl
  have key := prodSet_flatMap_subset 118 sub (grpSet (F.image qGrp)) fun l hl Y hY => by
    rw [hlen]
    refine prodUpTo_ecqGroup_mem F hl Y fun i hi => ?_
    have h := hY i (by rwa [hlen])
    simpa [sub] using h
  rintro _ ⟨Y, hY, rfl⟩
  refine key ⟨Y, fun p hp => ?_, by rw [hflatLen]⟩
  rw [hflatLen] at hp
  dsimp only
  rw [hflat p hp]
  exact hY p hp

section Assembly

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 EnvSlice BlockCode Stab
  EnvCode DepthOne CompiledEC

/-- **Theorem 12.5 for products of one allowed operator per group** (`t = 1`): if every
environment slice of an operator is a combination of products of one allowed operator per group,
for a fault path of at most one group, the operator satisfies the ECRP and the ECCP of the Steane
code with the ancillas, the record bits, the verification qubits and the environments in the
syndrome register. -/
theorem isECb_of_grpSet {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EnvE2 Eb)
    {G : Finset ℕ} {s : ℕ} (hG1 : G.card ≤ 1) (hGs : G.card ≤ s)
    {N : Matrix (Reg2 × (ECQ2 → Eb)) (Reg2 × (ECQ2 → Eb)) ℂ}
    (hN : ∀ e e', esl e e' N ∈ Submodule.span ℂ (prodSet (grpSet G) 118)) :
    (sCode.envExt (EnvE2 Eb) e₀).IsECb 1 (blkOp2 N) s := by
  refine steaneEC_envExt_isECb sFrame_isMinWeight e₀ fun u u' => ?_
  obtain ⟨⟨a, b, r, x⟩, e⟩ := u
  obtain ⟨⟨a', b', r', x'⟩, e'⟩ := u'
  rw [esl_blkOp2]
  have h := hN e e'
  generalize esl e e' N = M at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨Δ, hΔ, P, ⟨Y, hY, rfl⟩, rfl⟩ := prodSet_grpSet_subset G 118 le_rfl hy
    rw [vsl_diagonal_mul hΔ]
    exact Submodule.smul_mem _ _ (Submodule.span_mono (steaneECOps_mono hGs)
      (ftSl_mem hG1 hY a b a' b' r r' x x'))
  | zero =>
    have : vsl a b a' b' (rslR r r' (xsl x x' 0)) = 0 := by ext; rfl
    rw [this]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [xsl_add, rslR_add, vsl_add]
    exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [xsl_smul, rslR_smul, vsl_smul]
    exact Submodule.smul_mem _ c hy

end Assembly

open MemTower in
/-- **The code of a qubit with the environments, against the Steane code with the workspace and
the environments in its syndrome register**: the two codes are the same code on two descriptions
of the register of a block, so the ECRP and the ECCP pass from one to the other. -/
theorem isECb_mfCode_of_blkOp2 {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : ECQ2 → Eb)
    (e₀' : EnvE2 Eb) {t s : ℕ} {N : Matrix (Reg2 × (ECQ2 → Eb)) (Reg2 × (ECQ2 → Eb)) ℂ}
    (h : (DepthOne.sCode.envExt (EnvE2 Eb) e₀').IsECb t (blkOp2 N) s) :
    ((mfCode.code false).envExt (ECQ2 → Eb) e₀).IsECb t N s := by
  refine h.of_equiv (blkEquiv2 Eb) eF.symm (Equiv.prodAssoc _ _ _).symm (fun l r y => ?_)
    (fun k r r' => ?_)
  · obtain ⟨d, w, e⟩ := y
    obtain ⟨σ, w', e'⟩ := r
    have hb : blkEquiv2 Eb (d, w, e) = (wkEquiv (d, w), e) := rfl
    rw [hb]
    simp only [BlockCode.envExt, BlockCode.onReg, mfCode, mfCodeOf, sCodeF, Bool.false_eq_true,
      ite_false, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all
  · obtain ⟨σ, w, e⟩ := r
    obtain ⟨σ', w', e'⟩ := r'
    simp [BlockCode.envExt, BlockCode.onReg, mfCode, mfCodeOf, sCodeF, Matrix.one_apply]
    split_ifs <;> simp_all

/-- The environment slices of a sum are the sums of the environment slices. -/
theorem esl_sum {α E I : Type} (s : Finset I) (N : I → Matrix (α × E) (α × E) ℂ) (e e' : E) :
    EnvSlice.esl e e' (∑ k ∈ s, N k) = ∑ k ∈ s, EnvSlice.esl e e' (N k) := by
  ext x y
  simp [EnvSlice.esl, Matrix.sum_apply]

set_option maxRecDepth 8000 in
/-- **The EC gadget of a block of a qubit satisfies the ECRP and the ECCP with at most one
fault** (Gottesman, Section 15.3.1, Figure 15.5, Definitions 10.10, 10.11). -/
theorem isECb_ecQ (W : Type) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : ECQ2 → Eb)
    (f : ℕ → KFam ((ECQ2 → F2) × (ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ)
    (hloc : ∀ l < (mfGad W).N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).ec false l).supp)
    (hid : ∀ l < (mfGad W).N, l ∉ F → KFam.CohIdealOn ((mfGad W).ec false l).fam (f (a0 + l)))
    (p : (KFam.chain f a0 (mfGad W).N).idx) :
    ((mfCode.code false).envExt (ECQ2 → Eb) e₀).IsECb 1
      ((KFam.chain f a0 (mfGad W).N).op p) F.card := by
  by_cases hF1 : F.card ≤ 1
  · have hN : (mfGad W).N = qStart 118 := by
      rw [← length_ecQ]
      exact max_eq_left length_ecB_le_length_ecQ
    refine isECb_mfCode_of_blkOp2 e₀ ((0, 0, 0, 0), e₀)
      (isECb_of_grpSet (G := F.image qGrp) _ (Finset.card_image_le.trans hF1)
        Finset.card_image_le fun e e' => ?_)
    refine Submodule.span_le.2 (prodSet_ecqSet_subset F) ?_
    rw [← hN]
    refine esl_chain_mem f a0 (ecqSet F) _ (fun l hl k e e' => ?_) _ le_rfl p e e'
    by_cases hF : l ∈ F
    · rw [ecqSet, ite_eq_left hF, faultSet2, ← supportedOperators_eq_span_piKron]
      exact DepthOne.isSupportedOn_esl (hloc l hl k) e e'
    · rw [ecqSet, ite_eq_right hF]
      obtain ⟨A, hA⟩ := hid l hl hF k
      rw [hA, esl_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [EnvSlice.esl_kron]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · exact isECb_of_lt _ (by omega) _

end MFGad

end HilbertMB
