/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCompiledECLevel
import FTQCLean.FT.MFUniversal.Gadget
/-!
# Theorem 12.5 for the measurement-free Steane EC gadget (Section 15.3.1, Figure 15.5)

The measurement-free gadget of `FTQCLean.FT.MFUniversal.Gadget` refines the Steane EC gadget with
verified ancillas location by location: the locations replacing a location act on its qubits and
compose to combinations of its Kraus operators. Products of one operator per location of the
refined gadget, ideal outside a fault path `F` and arbitrary on the qubits of the faulty
locations, are therefore combinations of such products for the gadget with measurements, with
the fault path `F.image mfGrp`: a group of locations containing a fault composes to an operator
on the qubits of the refined location. The ECRP and ECCP of the gadget with measurements
(`SteaneCh.ftSl_mem`, `Stab.steaneEC_envExt_isECb`) are linear in the operator, so they pass to
the measurement-free gadget, with as many faults as faulty locations: a fault in a reset or in a
`CNOT` onto a copy of a record, which may also flip the qubit read by the later copies, counts
as one faulty measurement.

## Main statements

* `prodSet_flatMap_subset`: products along a refined list of locations.
* `prodSet_mfLocSet_subset`: the measurement-free gadget against the gadget with measurements.
* `isECb_mfChain` (**Theorem 12.5 for the measurement-free Steane EC gadget, arbitrary
  block-local CP faults, `t = 1`**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figure 15.5), Definitions 10.2, 10.3, 10.17, 10.18,
Theorem 12.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MFSteane

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 HilbertStrip EnvSlice SteaneCh
  BlockCode Stab EnvCode DepthOne CompiledEC

section Generic

variable {L : Type} [Fintype L] [DecidableEq L]

/-- A combination of operators of `S m` times a combination of products of one operator of `S l`
for each of the first `m` steps is a combination of such products for the first `m + 1` steps. -/
theorem mul_mem_span_prodSet {S : ℕ → Set (Matrix L L ℂ)} {m : ℕ} {A B : Matrix L L ℂ}
    (hA : A ∈ Submodule.span ℂ (S m)) (hB : B ∈ Submodule.span ℂ (prodSet S m)) :
    A * B ∈ Submodule.span ℂ (prodSet S (m + 1)) := by
  have h := Submodule.mul_mem_mul hA hB
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨X, hX, _, ⟨Y, hY, rfl⟩, rfl⟩
  refine ⟨Function.update Y m X, fun l hl => ?_, ?_⟩
  · by_cases h : l = m
    · subst h
      simpa using hX
    · rw [Function.update_of_ne h]
      exact hY l (by omega)
  · rw [prodUpTo_succ, Function.update_self]
    congr 1
    exact prodUpTo_congr fun t ht => (Function.update_of_ne (Nat.ne_of_lt ht) _ _).symm

/-- **Products along a refined list of locations**: if every product of one operator per
location of the group `sub l` is a combination of operators of `S l`, every product of one
operator per location of the concatenation of the groups is a combination of products of one
operator of `S l` per group. -/
theorem prodSet_flatMap_subset (N : ℕ) (sub : ℕ → List (Set (Matrix L L ℂ)))
    (S : ℕ → Set (Matrix L L ℂ))
    (h : ∀ l < N, ∀ Y : ℕ → Matrix L L ℂ, (∀ i, ∀ hi : i < (sub l).length, Y i ∈ (sub l)[i]) →
      prodUpTo Y (sub l).length ∈ Submodule.span ℂ (S l)) :
    prodSet (fun p => ((List.range N).flatMap sub).getD p ∅)
        ((List.range N).flatMap sub).length ⊆ Submodule.span ℂ (prodSet S N) := by
  induction N with
  | zero =>
    rintro _ ⟨Y, -, rfl⟩
    exact Submodule.subset_span ⟨Y, fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩
  | succ N ih =>
    rintro _ ⟨Y, hY, rfl⟩
    have hsplit : (List.range (N + 1)).flatMap sub = (List.range N).flatMap sub ++ sub N := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [hsplit] at hY ⊢
    rw [List.length_append, prodUpTo_add]
    refine mul_mem_span_prodSet (h N (by omega) _ fun i hi => ?_)
      (ih (fun l hl => h l (by omega)) ⟨Y, fun p hp => ?_, rfl⟩)
    · have hi' := hY (((List.range N).flatMap sub).length + i) (by
        rw [List.length_append]
        omega)
      rwa [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ hi] at hi'
    · have hp' := hY p (by
        rw [List.length_append]
        omega)
      rwa [List.getD_append _ _ _ _ hp] at hp'

/-- The total length of the first `a` groups is at most that of the first `b ≥ a` groups. -/
theorem sum_map_range_le (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map g).sum ≤ ((List.range b).map g).sum := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [List.sum_range_succ]
    omega

/-- **The entries of a concatenation of groups**: the entry `start l + i` of the concatenation of
the groups `sub 0, …, sub (N - 1)` is the entry `i` of the group `sub l`, where `start l` is the
total length of the groups before `l`. -/
theorem getD_flatMap_range_sum {α : Type} (sub : ℕ → List α) (len : ℕ → ℕ)
    (hlen : ∀ l, (sub l).length = len l) (d : α) :
    ∀ N, ∀ l < N, ∀ i < len l,
      ((List.range N).flatMap sub).getD (((List.range l).map len).sum + i) d = (sub l).getD i d
  | 0, _, hl, _, _ => absurd hl (Nat.not_lt_zero _)
  | N + 1, l, hl, i, hi => by
    have hflat : ((List.range N).flatMap sub).length = ((List.range N).map len).sum := by
      rw [List.length_flatMap]
      simp only [hlen]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · have hle := sum_map_range_le len (Nat.succ_le_of_lt hl)
      rw [List.sum_range_succ] at hle
      rw [List.getD_append _ _ _ _ (by omega)]
      exact getD_flatMap_range_sum sub len hlen d N l hl i hi
    · rw [List.getD_append_right _ _ _ _ (by omega), hflat, Nat.add_sub_cancel_left]

end Generic

/-- **A product of one Kraus operator per location of a list of locations**, the head acting
first, is one of the products `listProds` of the list. -/
theorem prodUpTo_mem_listProds {X Q : Type} [Fintype X] [DecidableEq X] :
    ∀ (G : List (KFam X × Finset Q)) (Y : ℕ → Matrix X X ℂ),
      (∀ i, ∀ hi : i < G.length, Y i ∈ Set.range G[i].1.op) → prodUpTo Y G.length ∈ listProds G
  | [], _, _ => rfl
  | g :: gs, Y, hY => by
    obtain ⟨k, hk⟩ := hY 0 (by simp)
    refine ⟨k, prodUpTo (fun t => Y (1 + t)) gs.length,
      prodUpTo_mem_listProds gs _ fun i hi => ?_, ?_⟩
    · have h := hY (i + 1) (by simp [hi])
      rw [List.getElem_cons_succ] at h
      simpa only [Nat.add_comm i 1] using h
    · rw [List.length_cons, Nat.add_comm, prodUpTo_add, prodUpTo_succ, prodUpTo_zero,
        Matrix.mul_one, ← hk]
      rfl

/-- A product of operators supported on `T` is supported on `T`. -/
theorem isSupportedOn_prodUpTo {ι : Type} [Fintype ι] [DecidableEq ι] {T : Finset ι}
    {Y : ℕ → Matrix (ι → F2) (ι → F2) ℂ} :
    ∀ {n : ℕ}, (∀ t < n, (Y t).IsSupportedOn T) → (prodUpTo Y n).IsSupportedOn T
  | 0, _ => Matrix.isSupportedOn_one T
  | n + 1, h => (h n (by omega)).mul (isSupportedOn_prodUpTo fun t ht => h t (by omega))

/-- The group of `l + 1` starts after the `mlen l` locations of the group of `l`. -/
theorem mfStart_succ (l : ℕ) : mfStart (l + 1) = mfStart l + mlen l :=
  List.sum_range_succ _ _

/-- The groups of the `118` locations of the gadget with measurements fill the `mfN` locations of
the measurement-free gadget. -/
theorem mfStart_eq_mfN : mfStart 118 = mfN := by
  have h := length_mfList
  rw [mfList, List.length_flatMap] at h
  simp only [length_mfSub] at h
  exact h

/-- The locations of the group of the location `l < 118` are locations of the measurement-free
gadget. -/
theorem mfStart_add_lt {l i : ℕ} (hl : l < 118) (hi : i < mlen l) : mfStart l + i < mfN := by
  have h : mfStart (l + 1) ≤ mfStart 118 := sum_map_range_le mlen (Nat.succ_le_of_lt hl)
  rw [mfStart_succ] at h
  rw [← mfStart_eq_mfN]
  omega

/-- The location `i < mlen l` of the group of `l` is the entry `i` of `mfSub l`. -/
theorem mfList_getD_mem {l i : ℕ} (hl : l < 118) (hi : i < mlen l) :
    mfList.getD (mfStart l + i) (KFam.one, ∅) ∈ mfSub l := by
  rw [(getD_mfList hl hi).1, List.getD_eq_getElem _ _ (by rwa [length_mfSub])]
  exact List.getElem_mem _

/-- **A group of locations of the measurement-free gadget composes to an operator allowed at the
location it refines**: a combination of ideal Kraus operators if no location of the group is
faulty, an operator on the qubits of the location otherwise. -/
theorem prodUpTo_group_mem (F : Finset ℕ) {l : ℕ} (hl : l < 118) (Y : ℕ → Matrix Reg2 Reg2 ℂ)
    (hY : ∀ i < mlen l, Y i ∈ mfLocSet F (mfStart l + i)) :
    prodUpTo Y (mlen l) ∈ Submodule.span ℂ (ftLocSet (F.image mfGrp) l) := by
  by_cases hlF : l ∈ F.image mfGrp
  · rw [ftLocSet, ite_eq_left hlF, faultSet2, ← supportedOperators_eq_span_piKron]
    refine isSupportedOn_prodUpTo fun i hi => ?_
    have hsub : mfSupp (mfStart l + i) ⊆ ftSupp l := mfSub_supp_subset hl (mfList_getD_mem hl hi)
    have hYi := hY i hi
    by_cases hiF : mfStart l + i ∈ F
    · rw [mfLocSet, ite_eq_left hiF] at hYi
      obtain ⟨B, hB⟩ := hYi
      rw [← hB]
      exact (Matrix.isSupportedOn_piKron_ite _ B).mono hsub
    · rw [mfLocSet, ite_eq_right hiF] at hYi
      obtain ⟨k, hk⟩ := hYi
      rw [← hk]
      exact (mfGate_local (mfStart_add_lt hl hi) k).mono hsub
  · have hnot : ∀ i < mlen l, mfStart l + i ∉ F := fun i hi hF =>
      hlF (Finset.mem_image.2 ⟨_, hF, (getD_mfList hl hi).2⟩)
    rw [ftLocSet, ite_eq_right hlF]
    refine listProds_mfSub hl ?_
    rw [← length_mfSub]
    refine prodUpTo_mem_listProds _ _ fun i hi => ?_
    have hi' : i < mlen l := by rwa [length_mfSub] at hi
    have hYi := hY i hi'
    rwa [mfLocSet, ite_eq_right (hnot i hi'), mfGate, (getD_mfList hl hi').1,
      List.getD_eq_getElem _ _ hi] at hYi

/-- **The measurement-free gadget against the gadget with measurements**: every product of one
operator per location of the measurement-free gadget, ideal outside `F` and arbitrary on the
qubits of the locations of `F`, is a combination of such products for the Steane EC gadget with
verified ancillas and the fault path `F.image mfGrp`. -/
theorem prodSet_mfLocSet_subset (F : Finset ℕ) :
    prodSet (mfLocSet F) mfN ⊆ Submodule.span ℂ (prodSet (ftLocSet (F.image mfGrp)) 118) := by
  let sub : ℕ → List (Set (Matrix Reg2 Reg2 ℂ)) := fun l =>
    (List.range (mlen l)).map fun i => mfLocSet F (mfStart l + i)
  have hlen : ∀ l, (sub l).length = mlen l := fun l => by simp [sub]
  have hflatLen : ((List.range 118).flatMap sub).length = mfN := by
    rw [List.length_flatMap, ← mfStart_eq_mfN]
    simp only [hlen]
    rfl
  have hflat : ∀ p < mfN, ((List.range 118).flatMap sub).getD p ∅ = mfLocSet F p := by
    intro p hp
    obtain ⟨l, i, hl, hi, rfl⟩ := exists_mfStart_add hp
    rw [show mfStart l = ((List.range l).map mlen).sum from rfl,
      getD_flatMap_range_sum sub mlen hlen ∅ 118 l hl i hi,
      List.getD_eq_getElem _ _ (by rwa [hlen])]
    simp only [sub, List.getElem_map, List.getElem_range]
    rfl
  have key := prodSet_flatMap_subset 118 sub (ftLocSet (F.image mfGrp)) fun l hl Y hY => by
    rw [hlen]
    refine prodUpTo_group_mem F hl Y fun i hi => ?_
    have h := hY i (by rwa [hlen])
    simpa [sub] using h
  rintro _ ⟨Y, hY, rfl⟩
  refine key ⟨Y, fun p hp => ?_, by rw [hflatLen]⟩
  rw [hflatLen] at hp
  dsimp only
  rw [hflat p hp]
  exact hY p hp

/-- The fault path of the gadget with measurements has at most as many locations as the fault
path of the measurement-free gadget. -/
theorem card_image_mfGrp_le (F : Finset ℕ) : (F.image mfGrp).card ≤ F.card :=
  Finset.card_image_le

/-- **Theorem 12.5 for the measurement-free Steane EC gadget, as any chain of maps on the qubits
of one block** (Gottesman, Section 15.3.1, Figure 15.5; Definitions 10.17, 10.18, `t = 1`, plain
location count): if the maps at the faulty locations `F` act on the qubits of their locations
and their environments and the others are ideal Kraus operators times environment operators,
every Kraus operator of the chain satisfies the decoded ECRP and ECCP of the Steane code, the
ancillas, the record bits, the verification qubits and the environments in the syndrome
register, with `#F` faults. -/
theorem isECb_mfChain {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EnvE2 Eb)
    (f : ℕ → KFam (Reg2 × (ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ)
    (hloc : ∀ l < mfN, l ∈ F → ∀ k, IsBlockLocal ((f (a0 + l)).op k) (mfSupp l))
    (hid : ∀ l < mfN, l ∉ F → ∀ k, ∃ g A, (f (a0 + l)).op k = (mfGate l).op g ⊗ₖ A)
    (p : (KFam.chain f a0 mfN).idx) :
    (sCode.envExt (EnvE2 Eb) e₀).IsECb 1 (blkOp2 ((KFam.chain f a0 mfN).op p)) F.card := by
  by_cases hF1 : F.card ≤ 1
  · have hG1 : (F.image mfGrp).card ≤ 1 := (card_image_mfGrp_le F).trans hF1
    refine steaneEC_envExt_isECb sFrame_isMinWeight e₀ fun u u' => ?_
    have hmem : ∀ e e' : ECQ2 → Eb, esl e e' ((KFam.chain f a0 mfN).op p) ∈
        Submodule.span ℂ (prodSet (ftLocSet (F.image mfGrp)) 118) := by
      intro e e'
      refine Submodule.span_le.2 (prodSet_mfLocSet_subset F) ?_
      refine esl_chain_mem f a0 (mfLocSet F) mfN (fun l hl k e e' => ?_) mfN le_rfl p e e'
      by_cases hF : l ∈ F
      · rw [mfLocSet, ite_eq_left hF, faultSet2, ← supportedOperators_eq_span_piKron]
        exact DepthOne.isSupportedOn_esl (hloc l hl hF k) e e'
      · rw [mfLocSet, ite_eq_right hF]
        obtain ⟨g, A, hK⟩ := hid l hl hF k
        rw [hK, esl_kron]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    obtain ⟨⟨a, b, r, x⟩, e⟩ := u
    obtain ⟨⟨a', b', r', x'⟩, e'⟩ := u'
    rw [esl_blkOp2]
    have h := hmem e e'
    generalize esl e e' ((KFam.chain f a0 mfN).op p) = M at h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      exact Submodule.span_mono (steaneECOps_mono (card_image_mfGrp_le F))
        (ftSl_mem hG1 hY a b a' b' r r' x x')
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
  · exact isECb_of_lt _ (t := 1) (by omega) _

end MFSteane

end HilbertMB
