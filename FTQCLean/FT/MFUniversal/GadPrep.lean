/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryVPrepOutput
import FTQCLean.FT.MFUniversal.GadECQ
import FTQCLean.FT.MFUniversal.GadSpec
/-!
# The preparation gadget is correct (Sections 13.1, 15.3.1)

The gadget of the preparation of a qubit in `|0⟩` is the verified preparation of `|0̄⟩` without
measurement, from single-qubit preparations: with at most one fault the kept block is within
one error of `|0̄⟩`.

## Main statements

* `MFGad.gadOK_prep0`.

## Implementation notes

The verified preparation is cut into groups: the encoding, then the measurement of each check.
Every product of one operator per group, each allowed by the faults of that group, maps the
preparation into the span of the states within one error of `|0̄⟩` after decoding
(`MFGad.vList_mem_slSub`). The chain of the gadget is the chain of the verified preparation on
the block of the qubit, and every environment slice of it lies in the span of these products.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFSteane

namespace MFGad

/-! ### The groups of the verified preparation, on its own wires -/

/-- **The last group of the verified preparation acting on a wire**: the correction reading a
record bit, `38` for a qubit. -/
def lastR : ECQ → ℕ
  | Sum.inl _ => 38
  | Sum.inr q => 31 + q.2.2.val

/-- A function of the configurations of the wires of the verified preparation depending only on
the wires `P`. -/
def DiagR (P : ECQ → Prop) (δ : Reg → ℂ) : Prop :=
  ∀ σ τ : Reg, (∀ w, P w → σ w = τ w) → δ σ = δ τ

/-- A function depending only on the wires `P` depends only on any larger set of wires. -/
theorem DiagR.mono {P Q : ECQ → Prop} {δ : Reg → ℂ} (h : ∀ w, P w → Q w) (hδ : DiagR P δ) :
    DiagR Q δ :=
  fun σ τ hστ => hδ σ τ fun w hw => hστ w (h w hw)

/-- A diagonal operator depending only on the wires `P` commutes with an operator whose nonzero
entries do not change the wires `P`. -/
theorem mul_diagonal_comm_R {P : ECQ → Prop} {δ : Reg → ℂ} (hδ : DiagR P δ)
    {M : Matrix Reg Reg ℂ} (hM : ∀ σ τ, M σ τ ≠ 0 → ∀ w, P w → σ w = τ w) :
    M * diagonal δ = diagonal δ * M := by
  ext σ τ
  rw [mul_diagonal, diagonal_mul]
  by_cases h : M σ τ = 0
  · rw [h, zero_mul, mul_zero]
  · rw [hδ σ τ (hM σ τ h), mul_comm]

/-- **Every wire of the location `l` of the verified preparation is acted on until the group `l`
at least.** -/
theorem le_lastR {l : ℕ} (hl : l < 38) {w : ECQ} (hw : w ∈ vSupp l) : l ≤ lastR w := by
  rcases w with q | q
  · simp only [lastR]
    omega
  · have := vSupp_inr hw
    simp only [lastR]
    omega

/-- **The ideal operators of the location `l` of the verified preparation leave the wires of the
groups up to `l` unchanged**: the corrections change only their target qubit. -/
theorem vGate_apply_eq {l : ℕ} (hl : l < 38) {C : Matrix Reg Reg ℂ}
    (hC : C ∈ Set.range (vGate l).op) {σ τ : Reg} (h : C σ τ ≠ 0) {w : ECQ}
    (hw : lastR w ≤ l) : σ w = τ w := by
  by_cases hs : w ∈ vSupp l
  · have hle := le_lastR hl hs
    rcases w with q | q
    · simp only [lastR] at hw
      omega
    · simp only [lastR] at hw hle
      obtain ⟨i, rfl⟩ : ∃ i, l = 31 + i := ⟨l - 31, by omega⟩
      rw [vGate_corr (by omega)] at hC
      obtain ⟨_, rfl⟩ := hC
      change vcorrOp (fin7 i) σ τ ≠ 0 at h
      simp only [vcorrOp, ctrl, Matrix.of_apply] at h
      split_ifs at h with hr
      · exact congrFun hr q
      · exact absurd rfl h
  · obtain ⟨g, rfl⟩ := hC
    by_contra hne
    exact h ((vGate_local hl g).1 σ τ ⟨w, hs, hne⟩)

/-- The nonzero entries of an operator on the wires `T` do not change the other wires. -/
theorem faultSet_apply_eq {T : Finset ECQ} {M : Matrix Reg Reg ℂ} (hM : M ∈ faultSet T)
    {σ τ : Reg} (h : M σ τ ≠ 0) {w : ECQ} (hw : w ∉ T) : σ w = τ w := by
  obtain ⟨B, rfl⟩ := hM
  by_contra hne
  exact h ((Matrix.isSupportedOn_piKron_ite T B).1 σ τ ⟨w, hw, hne⟩)

/-- **The ideal operators of the group `l` of the verified preparation**: an ideal operator of
the location `l` after a projection on record bits read by the group `l`. -/
noncomputable def vIdealSet (l : ℕ) : Set (Matrix Reg Reg ℂ) :=
  {M | ∃ C ∈ Set.range (vGate l).op, ∃ δ : Reg → ℂ,
    DiagR (fun w => lastR w = l) δ ∧ M = C * diagonal δ}

/-- **The operators allowed at the group `l` of the verified preparation** for the fault path `G`
of groups: an operator on the wires of the location if `l ∈ G`, otherwise an ideal operator of
the group. -/
noncomputable def vGrpSet (G : Finset ℕ) (l : ℕ) : Set (Matrix Reg Reg ℂ) :=
  if l ∈ G then faultSet (vSupp l) else vIdealSet l

/-- Products of one allowed operator per location of the verified preparation after a diagonal
operator on the record bits read by the first `m` groups. -/
noncomputable def vDiagSet (G : Finset ℕ) (m : ℕ) : Set (Matrix Reg Reg ℂ) :=
  {M | ∃ Δ : Reg → ℂ, DiagR (fun w => lastR w < m) Δ ∧
    ∃ P ∈ prodSet (vLocSet G) m, M = diagonal Δ * P}

/-- **The projections of the groups of the verified preparation commute to the end**: every
product of one allowed operator per group is a diagonal operator on the record bits times a
product of one allowed operator per location of the verified preparation. -/
theorem prodSet_vGrpSet_subset (G : Finset ℕ) :
    ∀ m ≤ 38, prodSet (vGrpSet G) m ⊆ vDiagSet G m
  | 0, _ => by
    rintro _ ⟨Y, -, rfl⟩
    refine ⟨1, fun _ _ _ => rfl, 1, ⟨Y, fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩, ?_⟩
    simp [prodUpTo_zero]
  | m + 1, hm => by
    rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨Δ, hΔ, P, hP, hPe⟩ :=
      prodSet_vGrpSet_subset G m (by omega) ⟨Y, fun l hl => hY l (by omega), rfl⟩
    rw [prodUpTo_succ, hPe]
    have hYm := hY m (by omega)
    by_cases hG : m ∈ G
    · rw [vGrpSet, ite_eq_left hG] at hYm
      refine ⟨Δ, hΔ.mono fun w hw => by omega, Y m * P,
        mul_mem_prodSet (by rwa [vLocSet, ite_eq_left hG]) hP, ?_⟩
      have hc : Y m * diagonal Δ = diagonal Δ * Y m := mul_diagonal_comm_R hΔ fun σ τ h w hw =>
        faultSet_apply_eq hYm h fun hs => by have := le_lastR (by omega) hs; omega
      rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc]
    · rw [vGrpSet, ite_eq_right hG, vIdealSet] at hYm
      obtain ⟨C, hC, δ, hδ, hYe⟩ := hYm
      have hδΔ : DiagR (fun w => lastR w < m + 1) fun σ => δ σ * Δ σ := fun σ τ hστ => by
        dsimp only
        rw [hδ σ τ fun w hw => hστ w (by omega), hΔ σ τ fun w hw => hστ w (by omega)]
      refine ⟨fun σ => δ σ * Δ σ, hδΔ, C * P,
        mul_mem_prodSet (by rwa [vLocSet, ite_eq_right hG]) hP, ?_⟩
      have hcomm := mul_diagonal_comm_R hδΔ (M := C)
        fun σ τ h w hw => vGate_apply_eq (by omega) hC h (by omega)
      rw [hYe, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal δ), diagonal_mul_diagonal,
        ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]

/-- **A diagonal operator on the record bits is a scalar on a slice of the record bits.** -/
theorem rslR_diagonal_mul {Δ : Reg → ℂ} (hΔ : DiagR (fun w => lastR w < 38) Δ)
    (P : Matrix Reg Reg ℂ) (r r' : Rg) :
    rslR r r' (diagonal Δ * P) = Δ (Sum.elim 0 r) • rslR r r' P := by
  ext v v'
  simp only [rslR, Matrix.of_apply, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  refine hΔ _ _ fun w hw => ?_
  rcases w with q | q
  · exact absurd hw (by simp [lastR])
  · rfl

/-- **The operators of a block whose slices have their columns in `P`**: those whose slices
between configurations of the ancilla blocks and of the record bits all have their columns
in `P`. -/
def slSub (P : Submodule ℂ ((Fin 7 → F2) → ℂ)) : Submodule ℂ (Matrix Reg Reg ℂ) where
  carrier := {M | ∀ a b a' b' r r', vsl a b a' b' (rslR r r' M) ∈ colSub P}
  add_mem' hM hN a b a' b' r r' := by
    rw [rslR_add, vsl_add]
    exact Submodule.add_mem _ (hM a b a' b' r r') (hN a b a' b' r r')
  zero_mem' a b a' b' r r' := by
    have h : vsl a b a' b' (rslR r r' (0 : Matrix Reg Reg ℂ)) = 0 := by
      ext
      rfl
    rw [h]
    exact Submodule.zero_mem _
  smul_mem' c M hM a b a' b' r r' := by
    rw [rslR_smul, vsl_smul]
    exact Submodule.smul_mem _ c (hM a b a' b' r r')

/-- **The verified preparation with at most one faulty group outputs single-qubit errors on
`|0̄⟩`, and `|0̄⟩` without fault** (`ver_mem`, for products of one allowed operator per group). -/
theorem span_prodSet_vGrpSet_le {G : Finset ℕ} (hG : G.card ≤ 1) :
    Submodule.span ℂ (prodSet (vGrpSet G) 38) ≤ slSub sxV1 ∧
      (G = ∅ → Submodule.span ℂ (prodSet (vGrpSet G) 38) ≤
        slSub (Submodule.span ℂ {sxInd})) := by
  have key : ∀ P0 : Submodule ℂ ((Fin 7 → F2) → ℂ),
      (∀ Y : ℕ → Matrix Reg Reg ℂ, (∀ l < 38, Y l ∈ vLocSet G l) →
        ∀ a b a' b' r r', vsl a b a' b' (rslR r r' (prodUpTo Y 38)) ∈ colSub P0) →
      Submodule.span ℂ (prodSet (vGrpSet G) 38) ≤ slSub P0 := by
    intro P0 hP0
    refine Submodule.span_le.2 fun M hM a b a' b' r r' => ?_
    obtain ⟨Δ, hΔ, P, ⟨Y, hY, rfl⟩, rfl⟩ := prodSet_vGrpSet_subset G 38 le_rfl hM
    rw [rslR_diagonal_mul hΔ, vsl_smul]
    exact Submodule.smul_mem _ _ (hP0 Y hY a b a' b' r r')
  refine ⟨key _ fun Y hY a b a' b' r r' => (ver_mem hG hY a b a' b' r r').1, fun h0 => ?_⟩
  refine key _ fun Y hY a b a' b' r r' => (ver_mem hG hY a b a' b' r r').2 fun l _ hl => ?_
  rw [h0] at hl
  exact Finset.notMem_empty _ hl

/-! ### The groups of the verified preparation with classical wires -/

/-- **The encoder of `|0̄⟩` with classical wires on the block `c` of the verified preparation
composes to a multiple of the preparation of `|0̄⟩` on the block `c`.** -/
theorem prodUpTo_encL_mem_vGate (c : Fin 3) {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ i < (encL fun i => (Sum.inl (c, i) : ECQ)).length,
      Y i ∈ Set.range ((encL fun i => (Sum.inl (c, i) : ECQ)).getD i (WLoc.idle ∅)).fam.op) :
    prodUpTo Y (encL fun i => (Sum.inl (c, i) : ECQ)).length ∈
      Submodule.span ℂ (Set.range (prepOp c zeta0)) := by
  set b : Fin 7 → ECQ := fun i => Sum.inl (c, i) with hbdef
  have hb : Function.Injective b := fun i j h => by simpa [b] using h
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
  have hb' : b = Sum.inl ∘ MemEC.blkQ c := rfl
  rw [hb', ← MemEC.liftI_liftI Sum.inl_injective, MemEC.liftI_blkQ_ketBra, liftI_inl_eq_kr]
  have hk : kr (resetV c sxInd x) 1 = κ0⁻¹ • prepOp c zeta0 x := by
    rw [prepOp, hz, resetV_smul, kr_smul_left, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
  rw [hk, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- **The circuit with classical wires replacing a measurement of the verified preparation
composes to ideal operators of the measurement.** -/
theorem prodUpTo_measK_mem_vGate {t : ℕ} (ht : t < 14) {Z : ℕ → Matrix Reg Reg ℂ}
    (hZ : ∀ i < (measK false t).length,
      Z i ∈ Set.range ((measK false t).getD i (WLoc.idle ∅)).fam.op) :
    prodUpTo Z (measK false t).length ∈ Submodule.span ℂ (Set.range (vGate (17 + t)).op) := by
  refine Submodule.span_mono ?_ (prodUpTo_measK_mem false ht hZ)
  rintro _ ⟨p, rfl⟩
  rw [vGate_meas ht]
  exact ⟨p, rfl⟩

/-- An ideal operator of the location `l` of the verified preparation is an ideal operator of
the group `l`. -/
theorem mem_vIdealSet_of_mem_range {l : ℕ} {C : Matrix Reg Reg ℂ}
    (hC : C ∈ Set.range (vGate l).op) : C ∈ vIdealSet l :=
  ⟨C, hC, fun _ => 1, fun _ _ _ => rfl, by rw [diagonal_one, Matrix.mul_one]⟩

/-- **A location of the verified preparation other than a preparation or a measurement**: its
labelled Kraus operators are ideal operators of its group. -/
theorem vK_mem_vIdealSet {l : ℕ} (h3 : 3 ≤ l) (hl : l < 38) (hm : ¬(17 ≤ l ∧ l < 31))
    {M : Matrix Reg Reg ℂ} (hM : M ∈ Set.range (vK l).fam.op) : M ∈ vIdealSet l := by
  obtain ⟨U, D, hfam, hU, hD⟩ := vK_fam h3 hl hm
  obtain ⟨a, rfl⟩ := hM
  obtain ⟨s, hs⟩ := hfam a
  refine ⟨U, hU, fun σ => if labOf D σ = s then 1 else 0, fun σ τ h => ?_, hs⟩
  dsimp only
  rw [labOf_congr fun w hw => h w ?_]
  obtain ⟨q, rfl, hq⟩ := hD w hw
  exact hq.symm

/-- The number of locations replacing the location `l` of the verified preparation. -/
noncomputable def vlen (l : ℕ) : ℕ := (vSubE l).length

/-- **The locations replacing a location of the verified preparation compose to ideal operators
of its group.** -/
theorem prodUpTo_vSubE_mem {l : ℕ} (hl : l < 38) {Y : ℕ → Matrix Reg Reg ℂ}
    (hY : ∀ i < vlen l, Y i ∈ Set.range ((vSubE l).getD i (WLoc.idle ∅)).fam.op) :
    prodUpTo Y (vlen l) ∈ Submodule.span ℂ (vIdealSet l) := by
  by_cases h3 : l < 3
  · have hk : vSubE l = encL fun i => (Sum.inl (⟨l, h3⟩, i) : ECQ) := by
      rw [vSubE, dite_eq_left h3]
    rw [vlen, hk] at hY ⊢
    refine Submodule.span_mono ?_ (prodUpTo_encL_mem_vGate ⟨l, h3⟩ hY)
    rintro _ ⟨x, rfl⟩
    refine mem_vIdealSet_of_mem_range ?_
    rw [show vGate l = ⟨Fin 7 → F2, prepOp ⟨l, h3⟩ zeta0⟩ from vGate_prep ⟨l, h3⟩]
    exact ⟨x, rfl⟩
  by_cases hm : 17 ≤ l ∧ l < 31
  · obtain ⟨t, rfl⟩ : ∃ t, l = 17 + t := ⟨l - 17, by omega⟩
    have hk : vSubE (17 + t) = measK false t := by
      rw [vSubE, dite_eq_right h3, ite_eq_left hm, Nat.add_sub_cancel_left]
    rw [vlen, hk] at hY ⊢
    exact Submodule.span_mono (fun C hC => mem_vIdealSet_of_mem_range hC)
      (prodUpTo_measK_mem_vGate (by omega) hY)
  · have hk : vSubE l = [vK l] := by rw [vSubE, dite_eq_right h3, ite_eq_right hm]
    rw [vlen, hk] at hY ⊢
    rw [List.length_singleton, prodUpTo_succ, prodUpTo_zero, Matrix.mul_one]
    exact Submodule.subset_span (vK_mem_vIdealSet (by omega) hl hm (hY 0 (by simp)))

/-- **The locations replacing a location of the verified preparation act on its wires.** -/
theorem supp_vSubE_subset {l : ℕ} (hl : l < 38) {i : ℕ} (hi : i < vlen l) :
    ((vSubE l).getD i (WLoc.idle ∅)).supp ⊆ vSupp l := by
  by_cases h3 : l < 3
  · rw [vlen, vSubE, dite_eq_left h3, length_encL] at hi
    rw [vSubE, dite_eq_left h3, encL_eq, getD_map_of_lt _ (by simpa using hi) 0,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range,
      show vSupp l = (blkSet ⟨l, h3⟩).disjSum ∅ from vSupp_prep ⟨l, h3⟩]
    refine (supp_encW_subset _ _).trans fun w hw => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    simp [blkSet]
  by_cases hm : 17 ≤ l ∧ l < 31
  · obtain ⟨t, rfl⟩ : ∃ t, l = 17 + t := ⟨l - 17, by omega⟩
    have hk : vSubE (17 + t) = measK false t := by
      rw [vSubE, dite_eq_right h3, ite_eq_left hm, Nat.add_sub_cancel_left]
    rw [vlen, hk] at hi
    rw [hk, vSupp_meas (by omega)]
    have hi' : i < (measSub false t).length := by
      rwa [(forall₂_measK false t).length_eq]
    refine (refines_getD (forall₂_measK false t) hi' (KFam.one, ∅) (WLoc.idle ∅)).2.1.trans ?_
    refine measSub_supp_subset (xb := false) (by omega) ?_
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  · have hk : vSubE l = [vK l] := by rw [vSubE, dite_eq_right h3, ite_eq_right hm]
    rw [vlen, hk] at hi
    rw [hk, show i = 0 by simpa using hi]
    exact (refines_vK hl hm).2.1

/-- The first location replacing the location `l` of the verified preparation. -/
noncomputable def vStart (l : ℕ) : ℕ := ((List.range l).map vlen).sum

/-- **The location of the verified preparation replaced by the location `p` of the verified
preparation with classical wires.** -/
noncomputable def vGrp (p : ℕ) : ℕ :=
  ((List.range 38).flatMap fun l => List.replicate (vlen l) l).getD p 0

/-- The location `vStart l + i` replaces the location `l`. -/
theorem vGrp_eq {l i : ℕ} (hl : l < 38) (hi : i < vlen l) : vGrp (vStart l + i) = l := by
  have h := getD_flatMap_range_sum (fun l => List.replicate (vlen l) l) vlen
    (fun l => List.length_replicate) 0 38 l hl i hi
  simp only [List.getD_replicate _ hi] at h
  exact h

/-- The verified preparation with classical wires has `vStart 38` locations. -/
theorem length_vList : vList.length = vStart 38 := by
  rw [vList, List.length_flatMap]
  rfl

/-- **The operators allowed at the location `p` of the verified preparation with classical
wires** for the fault path `F`: an operator on its wires if `p ∈ F`, its Kraus operators
otherwise. -/
noncomputable def vpSet (F : Finset ℕ) (p : ℕ) : Set (Matrix Reg Reg ℂ) :=
  if p ∈ F then faultSet (vList.getD p (WLoc.idle ∅)).supp
  else Set.range (vList.getD p (WLoc.idle ∅)).fam.op

/-- **The locations replacing a location of the verified preparation compose to an operator
allowed at its group**: an ideal operator if none of them is faulty, an operator on its wires
otherwise. -/
theorem prodUpTo_vGroup_mem (F : Finset ℕ) {l : ℕ} (hl : l < 38)
    (Y : ℕ → Matrix Reg Reg ℂ) (hY : ∀ i < vlen l, Y i ∈ vpSet F (vStart l + i)) :
    prodUpTo Y (vlen l) ∈ Submodule.span ℂ (vGrpSet (F.image vGrp) l) := by
  have hget : ∀ i < vlen l,
      vList.getD (vStart l + i) (WLoc.idle ∅) = (vSubE l).getD i (WLoc.idle ∅) :=
    fun i hi => getD_flatMap_range_sum vSubE vlen (fun _ => rfl) _ 38 l hl i hi
  by_cases hlF : l ∈ F.image vGrp
  · rw [vGrpSet, ite_eq_left hlF, faultSet, ← supportedOperators_eq_span_piKron]
    refine isSupportedOn_prodUpTo fun i hi => ?_
    have hsub := supp_vSubE_subset hl hi
    have hYi := hY i hi
    by_cases hiF : vStart l + i ∈ F
    · rw [vpSet, ite_eq_left hiF, hget i hi] at hYi
      obtain ⟨B, hB⟩ := hYi
      rw [← hB]
      exact (Matrix.isSupportedOn_piKron_ite _ B).mono hsub
    · rw [vpSet, ite_eq_right hiF, hget i hi] at hYi
      obtain ⟨k, hk⟩ := hYi
      rw [← hk]
      exact (WLoc.fam_local _ k).mono hsub
  · have hnot : ∀ i < vlen l, vStart l + i ∉ F := fun i hi hF =>
      hlF (Finset.mem_image.2 ⟨_, hF, vGrp_eq hl hi⟩)
    rw [vGrpSet, ite_eq_right hlF]
    refine prodUpTo_vSubE_mem hl fun i hi => ?_
    have hYi := hY i hi
    rwa [vpSet, ite_eq_right (hnot i hi), hget i hi] at hYi

/-- **The verified preparation with classical wires against the verified preparation**: every
product of one allowed operator per location is a combination of products of one allowed
operator per group, for the fault path `F.image vGrp` of groups. -/
theorem prodSet_vpSet_subset (F : Finset ℕ) :
    prodSet (vpSet F) (vStart 38) ⊆
      Submodule.span ℂ (prodSet (vGrpSet (F.image vGrp)) 38) := by
  let sub : ℕ → List (Set (Matrix Reg Reg ℂ)) := fun l =>
    (List.range (vlen l)).map fun i => vpSet F (vStart l + i)
  have hlen : ∀ l, (sub l).length = vlen l := fun l => by simp [sub]
  have hflatLen : ((List.range 38).flatMap sub).length = vStart 38 := by
    rw [List.length_flatMap]
    simp only [hlen]
    rfl
  have hflat : ∀ p < vStart 38, ((List.range 38).flatMap sub).getD p ∅ = vpSet F p := by
    intro p hp
    obtain ⟨l, i, hl, hi, rfl⟩ := exists_lt_sum_map_range vlen hp
    rw [getD_flatMap_range_sum sub vlen hlen ∅ 38 l hl i hi,
      List.getD_eq_getElem _ _ (by rwa [hlen])]
    simp only [sub, List.getElem_map, List.getElem_range]
    rfl
  have key := prodSet_flatMap_subset 38 sub (vGrpSet (F.image vGrp)) fun l hl Y hY => by
    rw [hlen]
    refine prodUpTo_vGroup_mem F hl Y fun i hi => ?_
    have h := hY i (by rwa [hlen])
    simpa [sub] using h
  rintro _ ⟨Y, hY, rfl⟩
  refine key ⟨Y, fun p hp => ?_, by rw [hflatLen]⟩
  rw [hflatLen] at hp
  dsimp only
  rw [hflat p hp]
  exact hY p hp

/-- **The verified preparation with classical wires and at most one fault outputs single-qubit
errors on `|0̄⟩`, and `|0̄⟩` without fault**, on every slice of the ancilla blocks and the
record bits. -/
theorem vList_mem_slSub {F : Finset ℕ} (hF : F.card ≤ 1) {M : Matrix Reg Reg ℂ}
    (hM : M ∈ Submodule.span ℂ (prodSet (vpSet F) vList.length)) :
    M ∈ slSub sxV1 ∧ (F = ∅ → M ∈ slSub (Submodule.span ℂ {sxInd})) := by
  rw [length_vList] at hM
  have hM' := Submodule.span_le.2 (prodSet_vpSet_subset F) hM
  have hG := span_prodSet_vGrpSet_le (G := F.image vGrp) (Finset.card_image_le.trans hF)
  refine ⟨hG.1 hM', fun h0 => hG.2 (by rw [h0, Finset.image_empty]) hM'⟩

/-! ### The verified preparation on the data wires of a block -/

/-- **The verified preparation with classical wires placed on the wires of a block**: its kept
block on the data wires. -/
noncomputable def pList : List (WLoc ECQ2) := vList.map (WLoc.map ⟨ιP, ιP_injective⟩)

/-- **The operators allowed at the location `l` of the placed verified preparation** for the
fault path `F`: an operator on its wires if `l ∈ F`, its Kraus operators otherwise. -/
noncomputable def pSet (F : Finset ℕ) (l : ℕ) : Set (Matrix Reg2 Reg2 ℂ) :=
  if l ∈ F then faultSet2 (pList.getD l (WLoc.idle ∅)).supp
  else Set.range (pList.getD l (WLoc.idle ∅)).fam.op

/-- An operator allowed at a location of the placed verified preparation is an allowed operator
of the verified preparation, placed. -/
theorem exists_liftI_of_mem_pSet {F : Finset ℕ} {l : ℕ} {M : Matrix Reg2 Reg2 ℂ}
    (hM : M ∈ pSet F l) : ∃ M' ∈ vpSet F l, M = liftI ιP M' := by
  have hg : pList.getD l (WLoc.idle ∅) = (vList.getD l (WLoc.idle ∅)).map ⟨ιP, ιP_injective⟩ :=
    getD_map_wlocMap _ _ _
  by_cases hF : l ∈ F
  · rw [pSet, ite_eq_left hF, hg, WLoc.supp_map] at hM
    obtain ⟨B, rfl⟩ := hM
    refine ⟨_, ?_, liftI_piKron_ite ιP_injective _ B⟩
    rw [vpSet, ite_eq_left hF]
    exact ⟨fun a => B (ιP a), rfl⟩
  · rw [pSet, ite_eq_right hF, hg] at hM
    obtain ⟨b, rfl⟩ := hM
    obtain ⟨a, ha⟩ := WLoc.exists_liftI_op ⟨ιP, ιP_injective⟩ _ b
    refine ⟨_, ?_, ha.symm⟩
    rw [vpSet, ite_eq_right hF]
    exact ⟨a, rfl⟩

/-- The operators allowed after the end of the verified preparation are the identity. -/
theorem eq_one_of_mem_vpSet {F : Finset ℕ} {l : ℕ} (hl : vList.length ≤ l)
    {M : Matrix Reg Reg ℂ} (hM : M ∈ vpSet F l) : M = 1 := by
  have hg : vList.getD l (WLoc.idle ∅) = WLoc.idle ∅ := List.getD_eq_default _ _ hl
  by_cases hF : l ∈ F
  · rw [vpSet, ite_eq_left hF, hg] at hM
    obtain ⟨B, rfl⟩ := hM
    change (piKron fun q => if q ∈ (∅ : Finset ECQ) then B q else 1) = 1
    simp only [Finset.notMem_empty, ite_false, piKron_one]
  · rw [vpSet, ite_eq_right hF, hg] at hM
    obtain ⟨s, rfl⟩ := hM
    exact (Matrix.one_mul _).trans (projOn_empty (W := ECQ) s)

/-- A product of operators equal to the identity from the step `n` on is the product of the
first `n` operators. -/
theorem prodUpTo_eq_of_eq_one {Y : ℕ → Matrix Reg Reg ℂ} {n : ℕ} :
    ∀ m, n ≤ m → (∀ l, n ≤ l → l < m → Y l = 1) → prodUpTo Y m = prodUpTo Y n
  | 0, h, _ => by rw [Nat.le_zero.1 h]
  | m + 1, h, hY => by
    rcases Nat.lt_or_ge m n with hm | hm
    · rw [show n = m + 1 by omega]
    · rw [prodUpTo_succ, hY m hm (by omega), Matrix.one_mul,
        prodUpTo_eq_of_eq_one m hm fun l h1 h2 => hY l h1 (by omega)]

/-- **Products of one allowed operator per location of the placed verified preparation**, over
at least its length, are the placed products of the verified preparation. -/
theorem mem_prodSet_pSet {F : Finset ℕ} {n : ℕ} (hn : vList.length ≤ n)
    {M : Matrix Reg2 Reg2 ℂ} (hM : M ∈ prodSet (pSet F) n) :
    ∃ M' ∈ prodSet (vpSet F) vList.length, M = liftI ιP M' := by
  obtain ⟨Y, hY, rfl⟩ := hM
  choose! Z hZ hYZ using fun l (hl : l < n) => exists_liftI_of_mem_pSet (hY l hl)
  refine ⟨prodUpTo Z vList.length, ⟨Z, fun l hl => hZ l (by omega), rfl⟩, ?_⟩
  rw [prodUpTo_congr hYZ, MemEC.prodUpTo_liftI' ιP_injective,
    prodUpTo_eq_of_eq_one n hn fun l h1 h2 => eq_one_of_mem_vpSet h1 (hZ l h2)]

/-! ### The decoded data wires -/

/-- **A code read on another description of its register, pulled back.** -/
theorem onReg_conj {Y Y' Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] (Q : BlockCode Y Lb Rb)
    (e : Y ≃ Y') (A : Matrix (Lb × Rb) (Lb × Rb) ℂ) :
    (Q.onReg e).Dᴴ * A * (Q.onReg e).D = (Q.Dᴴ * A * Q.D).submatrix e.symm e.symm := by
  ext y y'
  simp [BlockCode.onReg, Matrix.mul_apply]

/-- The projector of a qubit on `0`, read on the logical qubit of the Steane code. -/
theorem hZ_zero_submatrix_eF :
    (hZ 0).submatrix MemTower.eF.symm MemTower.eF.symm = AdaptiveCM.projL 0 := by
  ext x x'
  have hx : x = x' ↔ x 0 = x' 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => by
    rw [Fin.fin_one_eq_zero i, h]⟩
  rw [AdaptiveCM.projL_apply, submatrix_apply, hZ, of_apply]
  change (if x 0 = x' 0 ∧ x' 0 = 0 then (1 : ℂ) else 0) = if x = x' ∧ x 0 = 0 then 1 else 0
  by_cases h : x 0 = x' 0
  · simp [hx.2 h]
  · simp [h, mt hx.1 h]

/-- **The logical projector on `|0⟩` of the code of a qubit with the environments, pulled
back**, is the logical projector of the Steane code on the data wires. -/
theorem mfCode_conj_log {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : ECQ2 → Eb) :
    ((mfCodeOf false).envExt (ECQ2 → Eb) e₀).Dᴴ *
        (hZ 0 ⊗ₖ (1 : Matrix (MRb × (ECQ2 → Eb)) (MRb × (ECQ2 → Eb)) ℂ)) *
        ((mfCodeOf false).envExt (ECQ2 → Eb) e₀).D =
      (MemTower.phiL (AdaptiveCM.projL 0) ⊗ₖ (1 : Matrix Wk Wk ℂ)).submatrix wkEquiv.symm
        wkEquiv.symm ⊗ₖ (1 : Matrix (ECQ2 → Eb) (ECQ2 → Eb) ℂ) := by
  rw [MemTower.envExt_conj_log,
    show mfCodeOf false = (MemTower.sCodeF.envExt Wk wk0).onReg wkEquiv from rfl, onReg_conj,
    MemTower.envExt_conj_log, MemTower.sCodeF_conj_log, hZ_zero_submatrix_eF]
  rfl

/-- **The filter of the code of a qubit with the environments, pulled back**, is the filter of
the Steane code on the data wires. -/
theorem mfCode_conj_filt {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : ECQ2 → Eb) (s : ℕ) :
    ((mfCodeOf false).envExt (ECQ2 → Eb) e₀).Dᴴ *
        ((1 : Matrix F2 F2 ℂ) ⊗ₖ ((mfCodeOf false).envExt (ECQ2 → Eb) e₀).filt s) *
        ((mfCodeOf false).envExt (ECQ2 → Eb) e₀).D =
      (MemTower.phiF s ⊗ₖ (1 : Matrix Wk Wk ℂ)).submatrix wkEquiv.symm wkEquiv.symm ⊗ₖ
        (1 : Matrix (ECQ2 → Eb) (ECQ2 → Eb) ℂ) := by
  rw [MemTower.envExt_conj_filt]
  congr 1
  change ((MemTower.sCodeF.envExt Wk wk0).onReg wkEquiv).Dᴴ *
      ((1 : Matrix F2 F2 ℂ) ⊗ₖ (MemTower.sCodeF.envExt Wk wk0).filt s) *
      ((MemTower.sCodeF.envExt Wk wk0).onReg wkEquiv).D = _
  rw [onReg_conj, MemTower.envExt_conj_filt, MemTower.sCodeF_conj_filt]

/-- The wires of the verified preparation placed on the wires of a block, read from the data
wires and the workspace. -/
theorem wkEquiv_comp_ιP (d : Fin 7 → F2) (w : Wk) :
    wkEquiv (d, w) ∘ ιP = Sum.elim (gl d (fun i => w.2.2.2 (0, Sum.inl (1, i)))
      (fun i => w.2.2.2 (0, Sum.inl (2, i)))) fun q => w.2.2.2 (0, Sum.inr q) := by
  funext x
  rcases x with ⟨c, i⟩ | q
  · fin_cases c <;> rfl
  · rfl

/-- The wires of a block outside the placed verified preparation do not depend on the data
wires. -/
theorem wkEquiv_apply_of_offImg (d d' : Fin 7 → F2) (w : Wk) {b : ECQ2}
    (hb : ∀ a, ιP a ≠ b) : wkEquiv (d, w) b = wkEquiv (d', w) b := by
  rcases b with (⟨c, i⟩ | ρ) | x
  · have hc : c ≠ 0 := fun h => hb (Sum.inl (c, i)) (by simp [ιP, h])
    change gl d _ _ (c, i) = gl d' _ _ (c, i)
    simp [gl, hc]
  · rfl
  · rfl

/-- **The slices between configurations of the workspace of a placed operator of the verified
preparation** are multiples of its slices between configurations of the ancilla blocks and the
record bits. -/
theorem of_liftI_wkEquiv (M : Matrix Reg Reg ℂ) (w w' : Wk) :
    (Matrix.of fun d d' => liftI ιP M (wkEquiv (d, w)) (wkEquiv (d', w'))) =
      (if OffImg ιP (wkEquiv (0, w)) (wkEquiv (0, w')) then (1 : ℂ) else 0) •
        vsl (fun i => w.2.2.2 (0, Sum.inl (1, i))) (fun i => w.2.2.2 (0, Sum.inl (2, i)))
          (fun i => w'.2.2.2 (0, Sum.inl (1, i))) (fun i => w'.2.2.2 (0, Sum.inl (2, i)))
          (rslR (fun q => w.2.2.2 (0, Sum.inr q)) (fun q => w'.2.2.2 (0, Sum.inr q)) M) := by
  ext d d'
  have hoff : OffImg ιP (wkEquiv (d, w)) (wkEquiv (d', w')) ↔
      OffImg ιP (wkEquiv (0, w)) (wkEquiv (0, w')) := by
    unfold OffImg
    exact forall_congr' fun b => imp_congr_right fun hb => by
      rw [wkEquiv_apply_of_offImg d 0 w hb, wkEquiv_apply_of_offImg d' 0 w' hb]
  rw [liftI, of_apply, of_apply, Matrix.smul_apply, wkEquiv_comp_ιP, wkEquiv_comp_ιP]
  by_cases h : OffImg ιP (wkEquiv (0, w)) (wkEquiv (0, w'))
  · rw [ite_eq_left (hoff.2 h), ite_eq_left h, one_smul]
    rfl
  · rw [ite_eq_right (mt hoff.1 h), ite_eq_right h, zero_smul]

/-- An operator of the data wires fixing `P0` fixes every operator of the data wires and the
workspace whose slices between configurations of the workspace have their columns in `P0`. -/
theorem kron_one_mul_eq_of_colSub {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    {P0 : Submodule ℂ ((Fin 7 → F2) → ℂ)} (hΦ : ∀ v ∈ P0, Φ *ᵥ v = v)
    {X : Matrix ((Fin 7 → F2) × Wk) ((Fin 7 → F2) × Wk) ℂ}
    (hX : ∀ w w', (Matrix.of fun d d' => X (d, w) (d', w')) ∈ colSub P0) :
    (Φ ⊗ₖ (1 : Matrix Wk Wk ℂ)) * X = X := by
  ext ⟨d, w⟩ ⟨d', w'⟩
  have h := congrFun (congrFun (MemTower.mul_eq_of_mem_colSub hΦ (hX w w')) d) d'
  rw [Matrix.mul_apply] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [kroneckerMap_apply, Matrix.one_apply] using h

/-- **An operator of the data wires fixing `P0` fixes the placed operators of the verified
preparation whose slices have their columns in `P0`.** -/
theorem wk_mul_liftI {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    {P0 : Submodule ℂ ((Fin 7 → F2) → ℂ)} (hΦ : ∀ v ∈ P0, Φ *ᵥ v = v) {M : Matrix Reg Reg ℂ}
    (hM : M ∈ slSub P0) :
    (Φ ⊗ₖ (1 : Matrix Wk Wk ℂ)).submatrix wkEquiv.symm wkEquiv.symm * liftI ιP M =
      liftI ιP M := by
  have h := kron_one_mul_eq_of_colSub hΦ (X := (liftI ιP M).submatrix wkEquiv wkEquiv)
    fun w w' => by
      have e := of_liftI_wkEquiv M w w'
      simp only [submatrix_apply]
      rw [e]
      exact Submodule.smul_mem _ _ (hM _ _ _ _ _ _)
  have h2 := congrArg (fun Z => Z.submatrix wkEquiv.symm wkEquiv.symm) h
  simp only [← submatrix_mul_equiv _ _ _ wkEquiv.symm, submatrix_submatrix, Equiv.self_comp_symm,
    submatrix_id_id] at h2
  exact h2

/-- **The data wires of an operator whose environment slices refine the verified preparation
are fixed by every operator fixing the outputs of the verified preparation.** -/
theorem kron_mul_eq_of_esl {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ} {n : ℕ}
    (hn : vList.length ≤ n) {N0 : Matrix (Reg2 × (ECQ2 → Eb)) (Reg2 × (ECQ2 → Eb)) ℂ}
    (hsl : ∀ e e', EnvSlice.esl e e' N0 ∈ Submodule.span ℂ (prodSet (pSet F) n))
    {Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {P0 : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    (hΦ : ∀ v ∈ P0, Φ *ᵥ v = v)
    (hP0 : ∀ M ∈ Submodule.span ℂ (prodSet (vpSet F) vList.length), M ∈ slSub P0) :
    ((Φ ⊗ₖ (1 : Matrix Wk Wk ℂ)).submatrix wkEquiv.symm wkEquiv.symm ⊗ₖ
      (1 : Matrix (ECQ2 → Eb) (ECQ2 → Eb) ℂ)) * N0 = N0 := by
  refine EnvSlice.esl_ext fun e e' => ?_
  rw [EnvSlice.esl_kron_one_mul]
  have h := hsl e e'
  generalize EnvSlice.esl e e' N0 = M at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨M', hM', rfl⟩ := mem_prodSet_pSet hn hy
    exact wk_mul_liftI hΦ (hP0 _ (Submodule.subset_span hM'))
  | zero => exact Matrix.mul_zero _
  | add y z _ _ hy hz => rw [Matrix.mul_add, hy, hz]
  | smul c y _ hy => rw [Matrix.mul_smul, hy]

/-! ### The preparation gadget on one block -/

section Block

variable {B Y Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Rb]
  [DecidableEq Rb]

/-- An operator fixed by the pullback of `A` along the decoder has its decoded form fixed
by `A`. -/
theorem mul_D_conj_eq {Lb : Type} [Fintype Lb] [DecidableEq Lb] (Qb : BlockCode Y Lb Rb)
    {A : Matrix (Lb × Rb) (Lb × Rb) ℂ} {N : Matrix Y Y ℂ} (h : Qb.Dᴴ * A * Qb.D * N = N) :
    A * (Qb.D * N * Qb.Dᴴ) = Qb.D * N * Qb.Dᴴ := by
  conv_rhs => rw [← h]
  simp only [← Matrix.mul_assoc, Qb.D_unitary, Matrix.one_mul]

/-- **An operator of a block whose decoded output is `|0⟩`** is a sum over the logical input
values `m` of `|0⟩⟨m|` times operators on the syndrome register. -/
theorem eq_sum_wrF_kron {Y0 : Matrix (F2 × Rb) (F2 × Rb) ℂ}
    (h : (hZ 0 ⊗ₖ (1 : Matrix Rb Rb ℂ)) * Y0 = Y0) :
    Y0 = ∑ m : F2, wrF 0 m ⊗ₖ Matrix.of fun r r' => Y0 (0, r) (m, r') := by
  conv_lhs => rw [← h]
  ext ⟨l, r⟩ ⟨l', r'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, wrF, hZ, of_apply]
  by_cases hl : l = 0 <;> simp [hl, ite_and]

/-- The identity on the logical registers times the filters of the codes `Q` on the single
block `b`. -/
theorem one_kronecker_fFilt_singleton (Q : B → BlockCode Y F2 Rb) (b : B) (r : B → ℕ) :
    (1 : Matrix (B → F2) (B → F2) ℂ) ⊗ₖ BlockCode.fFilt Q {b} r =
      (BlockCode.place1 b ((1 : Matrix F2 F2 ℂ) ⊗ₖ (Q b).filt (r b))).submatrix
        (BlockCode.pairEquiv B F2 Rb).symm (BlockCode.pairEquiv B F2 Rb).symm := by
  rw [← BlockCode.place1_kronecker_place1, BlockCode.place1_one]
  congr 1
  rw [BlockCode.fFilt, BlockCode.place1]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

omit [Fintype Y] in
/-- Placing an operator on one block commutes with finite sums. -/
theorem place1_sum {ι : Type} (s : Finset ι) (b : B) (M : ι → Matrix Y Y ℂ) :
    BlockCode.place1 b (∑ i ∈ s, M i) = ∑ i ∈ s, BlockCode.place1 b (M i) :=
  map_sum (BlockCode.place1Hom (B := B) b) M s

/-- **A preparation of `|0⟩` on one block from its decoded output** (Gottesman, Definitions
10.10, 10.11): an operator on the block `q` whose decoded output is `|0⟩` on the logical qubit
and passes the filter `s`, for `s ≤ 1`, satisfies the gate propagation and correctness
properties of the preparation of `|0⟩` on `q` with `s` faults. -/
theorem isGaCoh_place1_prep0 (Q : B → BlockCode Y F2 Rb) (q : B) (N0 : Matrix Y Y ℂ) {s : ℕ}
    (h : s ≤ 1 → (Q q).Dᴴ * (hZ 0 ⊗ₖ (1 : Matrix Rb Rb ℂ)) * (Q q).D * N0 = N0 ∧
      (Q q).Dᴴ * ((1 : Matrix F2 F2 ℂ) ⊗ₖ (Q q).filt s) * (Q q).D * N0 = N0) :
    BlockCode.IsGaCoh Q 1 {q} (prep0 q).fam (BlockCode.place1 q N0) s := by
  set Y0 := (Q q).D * N0 * (Q q).Dᴴ with hY0
  have hX : BlockCode.fDec Q * BlockCode.place1 q N0 * (BlockCode.fDec Q)ᴴ =
      (BlockCode.place1 q Y0).submatrix (BlockCode.pairEquiv B F2 Rb).symm
        (BlockCode.pairEquiv B F2 Rb).symm := by
    rw [BlockCode.fDec_conj, BlockCode.piKron_place1_conj fun c => (Q c).D_unitary]
  let G' : KFam (B → F2) := ⟨F2, fun m => BlockCode.place1 q (wrF 0 m)⟩
  have key : BlockCode.IsGaCoh Q 1 {q} G' (BlockCode.place1 q N0) s := by
    refine ⟨BlockCode.isSupportedOn_place1 q N0, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [Finset.sum_singleton] at hr ⊢
      have hF' : ((1 : Matrix F2 F2 ℂ) ⊗ₖ (Q q).filt s) * Y0 = Y0 :=
        mul_D_conj_eq (Q q) (h (by omega)).2
      have hs : ((1 : Matrix F2 F2 ℂ) ⊗ₖ (Q q).filt (r q + s)) * Y0 = Y0 := by
        conv_lhs => rw [← hF']
        rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
          (Q q).filt_mono _ _ (by omega), hF']
      rw [hX, one_kronecker_fFilt_singleton, submatrix_mul_equiv, BlockCode.place1_mul, hs]
    · simp only [Finset.sum_singleton] at hr
      have hY : Y0 = ∑ m : F2, wrF 0 m ⊗ₖ Matrix.of fun r r' => Y0 (0, r) (m, r') :=
        eq_sum_wrF_kron (mul_D_conj_eq (Q q) (h (by omega)).1)
      refine ⟨fun m => BlockCode.place1 q (Matrix.of fun r r' => Y0 (0, r) (m, r')) *
        BlockCode.fFilt Q {q} r, ?_⟩
      rw [hX]
      conv_lhs => rw [hY, place1_sum, Matrix.submatrix_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← BlockCode.place1_kronecker_place1, ← mul_kronecker_mul, Matrix.mul_one]
  refine key.of_spanLE fun m => Submodule.subset_span ⟨labOf {q} fun _ => m, ?_⟩
  change eraseOp {q} (fun s => if s.val q = 0 then 1 else 0) (labOf {q} fun _ => m) =
    BlockCode.place1 q (wrF 0 m)
  rw [BlockCode.place1, piKron_update_one, on1_wrF]

end Block

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- **The gadget of the preparation of `|0⟩` on the qubit `q`** is the verified preparation
placed on the wires of the block of `q`. -/
theorem gad_prep0 (q : W) (l : ℕ) :
    (mfGad W).gad (prep0 q) l =
      (pList.getD l (WLoc.idle ∅)).map (Function.Embedding.sectR q ECQ2) := by
  change (gadL (prep0 q)).getD l (WLoc.idle ∅) = _
  rw [show gadL (prep0 q) = prepG q by simp [gadL, prep0]]
  exact getD_map_wlocMap _ _ _

/-- **The measurement-free verified preparation of `|0̄⟩` is correct with at most one fault**
(Gottesman, Section 13.1 with Section 15.3.1). -/
theorem gadOK_prep0 {bit : W → Bool} (q : W) (h : (prep0 q).Ok bit) :
    GadOK bit (prep0 q) := by
  intro Eb _ _ e f a0 F hloc hid p
  have hbit : bit q = false := h.1 q (Finset.mem_singleton_self q)
  set g0 : W → (ECQ2 → F2) × (ECQ2 → Eb) := fun c => (0, fun x => e (c, x))
  have hloc' : ∀ l ≤ (mfGad W).M, ∀ x, IsBlockLocal ((f (a0 + l)).op x)
      ({q} ×ˢ (pList.getD l (WLoc.idle ∅)).supp) := by
    intro l hl x
    have h1 := hloc l hl x
    rwa [gad_prep0, WLoc.supp_map, ← Finset.singleton_product] at h1
  have hsupp : ∀ i < (mfGad W).M + 1, ∀ x,
      Matrix.IsSupportedOn (X := fun _ : W => (ECQ2 → F2) × (ECQ2 → Eb))
        (CompiledEC.gOp ((f (a0 + i)).op x)) {q} := fun i hi x =>
    CompiledEC.isSupportedOn_gOp (hloc' i (by omega) x) fun y hy => (mem_product.1 hy).1
  obtain ⟨hs, p', hres⟩ := CompiledEC.res_chain q g0 f a0 _ hsupp _ le_rfl p
  have hsl : ∀ e1 e2, EnvSlice.esl e1 e2
      ((KFam.chain (fun l => CompiledEC.resK q g0 (f l)) a0 ((mfGad W).M + 1)).op p') ∈
        Submodule.span ℂ (prodSet (pSet F) ((mfGad W).M + 1)) := by
    refine esl_chain_mem (fun l => CompiledEC.resK q g0 (f l)) a0 (pSet F) ((mfGad W).M + 1)
      (fun l hl k e1 e2 => ?_) ((mfGad W).M + 1) le_rfl p'
    show EnvSlice.esl e1 e2 ((CompiledEC.resK q g0 (f (a0 + l))).op k) ∈ _
    by_cases hF : l ∈ F
    · rw [pSet, ite_eq_left hF, faultSet2, ← supportedOperators_eq_span_piKron]
      exact DepthOne.isSupportedOn_esl
        (CompiledEC.isBlockLocal_res_gOp (hloc' l (by omega) k) g0) e1 e2
    · have hc := hid l (by omega) hF
      rw [gad_prep0] at hc
      obtain ⟨A, hA⟩ := WSpec.cohIdealOn_resK q g0
        (KFam.CohIdealOn.of_spanLE hc (WLoc.spanLE_map_liftK _ _)) k
      rw [pSet, ite_eq_right hF, hA, esl_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [EnvSlice.esl_kron]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hn : vList.length ≤ (mfGad W).M + 1 := by
    change vList.length ≤ vList.length + 112 + 1
    omega
  have hQ : mfCode.codeE bit e q = (mfCodeOf false).envExt (ECQ2 → Eb) fun x => e (q, x) := by
    rw [WCode.codeE, hbit]
    rfl
  rw [(CompiledEC.eq_place1_res hs g0).trans (congrArg (BlockCode.place1 q) hres)]
  refine isGaCoh_place1_prep0 _ q _ fun hs1 => ⟨?_, ?_⟩
  · rw [hQ, mfCode_conj_log]
    exact kron_mul_eq_of_esl hn hsl (fun v hv => (MemTower.phiL_phiF_mulVec_of_mem_sxV1 hv).1)
      fun M hM => (vList_mem_slSub hs1 hM).1
  · rw [hQ, mfCode_conj_filt]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs1 with h0 | h1
    · rw [h0]
      refine kron_mul_eq_of_esl hn hsl (P0 := Submodule.span ℂ {sxInd}) (fun v hv => ?_)
        fun M hM => (vList_mem_slSub hs1 hM).2 (Finset.card_eq_zero.1 h0)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [mulVec_smul, MemTower.phiL_phiF_mulVec_sxInd.2]
    · rw [h1]
      exact kron_mul_eq_of_esl hn hsl (fun v hv => (MemTower.phiL_phiF_mulVec_of_mem_sxV1 hv).2)
        fun M hM => (vList_mem_slSub hs1 hM).1

end MFGad

end HilbertMB
