/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.ECSim
import FTQCLean.FT.Tower.Codes.D5.SteaneEC
import FTQCLean.FT.Tower.Codes.D5.CertificateE

/-!
# Postselected fault tolerance of error correction for `[[17, 1, 5]]`

Every accepted branch of the error-correction fragment `D5.ecFrag` (both verified ancillas pass
their verification, `D5.ecAcc`) with at most `2` faults is simulated by a branch of the abstract
Steane error-correction gadget `PauliFrame.steaneEC` (Gottesman, Section 12.3.1) with at most as
many faults and the same output on every input, whose ancillas are the accepted branches of the
verified preparations. Those satisfy PPP and PCP for `2` errors by the kernel checks
`D5.zero_faultSetsPost`, `D5.plus_faultSetsPost`, so Gottesman's Theorem 12.5
(`D5.steaneEC_isFTEC`) gives ECRP and ECCP of the fragment on its accepted branches.

* `D5.ancZ`, `D5.ancP`: the accepted branches of the verified preparations as preparation
  gadgets of one block, with PPP and PCP for `2` errors (`D5.ancZ_isPPP`, `D5.ancZ_isPCP`,
  `D5.ancP_isPPP`, `D5.ancP_isPCP`);
* `D5.simFaults`: the branch of Steane error correction simulating an accepted branch of the
  fragment (the faults of the two preparations; the faults of the two transversal `CNOT`s on
  the data and the ancillas; the flips of the two transversal measurements);
* `D5.out_simFaults`, `D5.count_simFaults_le`: same output, at most as many faults;
* `D5.ec_isFTEC`: the hypothesis `hec` of `D5.levelReducesE` for `D5.ecFrag`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.3.1
(Table 12.1, eq. (12.40), Theorem 12.5), Section 13.1, Definitions 10.13–10.18;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.D5

open Reflect Tower.CSS ColorCode2D

/-! ### The accepted ancillas -/

/-- The accepted branches of the verified preparation of `|0̄⟩`. -/
abbrev Φ0 : Type := {φ : zeroFrag.Branch // accRule zeroDets (zeroFrag.flipIn 0 φ.val) = true}

/-- The accepted branches of the verified preparation of `|+̄⟩`. -/
abbrev Φp : Type := {φ : plusFrag.Branch // accRule plusDets (plusFrag.flipIn 0 φ.val) = true}

/-- **The accepted ancillas `|0̄⟩`** (Gottesman, Section 13.1): the preparation gadget of one
block given by the accepted branches of `zeroFrag`, with output the residual error on its block
and its number of faulty locations. -/
def ancZ : PrepGadget (Fin 17) Φ0 where
  out φ := blockFrame (restrictInl (zeroFrag.outFrame 0 φ.val.val)) 0
  faults φ := zeroFrag.nFaults φ.val.val

/-- **The accepted ancillas `|+̄⟩`** (Gottesman, Section 13.1). -/
def ancP : PrepGadget (Fin 17) Φp where
  out φ := blockFrame (restrictInl (plusFrag.outFrame 0 φ.val.val)) 0
  faults φ := plusFrag.nFaults φ.val.val

set_option maxRecDepth 4000 in
/-- The faults of an accepted ancilla `|0̄⟩`. -/
theorem ancZ_faults (φ : Φ0) : ancZ.faults φ = zeroFrag.nFaults φ.val.val := rfl

set_option maxRecDepth 4000 in
/-- The output of an accepted ancilla `|0̄⟩`. -/
theorem ancZ_out (φ : Φ0) :
    ancZ.out φ = blockFrame (restrictInl (zeroFrag.outFrame 0 φ.val.val)) 0 := rfl

set_option maxRecDepth 4000 in
/-- The faults of an accepted ancilla `|+̄⟩`. -/
theorem ancP_faults (φ : Φp) : ancP.faults φ = plusFrag.nFaults φ.val.val := rfl

set_option maxRecDepth 4000 in
/-- The output of an accepted ancilla `|+̄⟩`. -/
theorem ancP_out (φ : Φp) :
    ancP.out φ = blockFrame (restrictInl (plusFrag.outFrame 0 φ.val.val)) 0 := rfl

/-- The accepted branches of the preparation of `|0̄⟩` with at most `2` faults pass the
filter of the code and decode to `|0̄⟩` (the kernel check `D5.zero_faultSetsPost`, Gottesman,
Section 13.1). -/
theorem zero_post (F : zeroFrag.Loc → Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2)
    (hF : zeroFrag.Adm univ F) (ht : zeroFrag.nFaults F ≤ 2)
    (ha : accRule zeroDets (zeroFrag.flipIn 0 F) = true) :
    PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) (zeroFrag.nFaults F)
        (restrictInl (zeroFrag.outFrame 0 F)) ∧
      Decodes (blockHat 1 (zeroSpace tri17.toCSSCode)) 2 (restrictInl (zeroFrag.outFrame 0 F)) 0 :=
  (zeroFrag.forall_nFaults_le_iff (t := 2) (Pr := fun n F =>
    accRule zeroDets (zeroFrag.flipIn 0 F) = true →
      PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) n
          (restrictInl (zeroFrag.outFrame 0 F)) ∧
        Decodes (blockHat 1 (zeroSpace tri17.toCSSCode)) 2
          (restrictInl (zeroFrag.outFrame 0 F)) 0)).2 zero_faultSetsPost F hF ht ha

/-- The accepted branches of the preparation of `|+̄⟩` with at most `2` faults pass the
filter of the code and decode to `|+̄⟩` (the kernel check `D5.plus_faultSetsPost`). -/
theorem plus_post (F : plusFrag.Loc → Symp (Fin 1 × Fin 17 ⊕ Fin 51) F2)
    (hF : plusFrag.Adm univ F) (ht : plusFrag.nFaults F ≤ 2)
    (ha : accRule plusDets (plusFrag.flipIn 0 F) = true) :
    PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) (plusFrag.nFaults F)
        (restrictInl (plusFrag.outFrame 0 F)) ∧
      Decodes (blockHat 1 (plusSpace tri17.toCSSCode)) 2 (restrictInl (plusFrag.outFrame 0 F)) 0 :=
  (plusFrag.forall_nFaults_le_iff (t := 2) (Pr := fun n F =>
    accRule plusDets (plusFrag.flipIn 0 F) = true →
      PassesFilter (blockHat 1 tri17.toCSSCode.toStabCode.hat) n
          (restrictInl (plusFrag.outFrame 0 F)) ∧
        Decodes (blockHat 1 (plusSpace tri17.toCSSCode)) 2
          (restrictInl (plusFrag.outFrame 0 F)) 0)).2 plus_faultSetsPost F hF ht ha

/-- PPP of the accepted ancillas `|0̄⟩` for `2` errors (Gottesman, Definition 10.13 with
Section 13.1). -/
theorem ancZ_isPPP : ancZ.IsPPP tri17.toCSSCode.toStabCode.hat 2 := by
  intro φ hφ
  rw [ancZ_faults] at hφ
  rw [ancZ_faults, ancZ_out]
  exact passesFilter_blockFrame_of_one (zero_post φ.val.val φ.val.property hφ φ.property).1

/-- PCP of the accepted ancillas `|0̄⟩` for `2` errors (Gottesman, Definition 10.14 with
Section 13.1). -/
theorem ancZ_isPCP : ancZ.IsPCP (zeroHat tri17.toCSSCode) 2 := by
  intro φ hφ
  rw [ancZ_faults] at hφ
  rw [ancZ_out]
  have h := decodes_blockFrame_of_one (zero_post φ.val.val φ.val.property hφ φ.property).2
  rwa [blockFrame_zero] at h

/-- PPP of the accepted ancillas `|+̄⟩` for `2` errors. -/
theorem ancP_isPPP : ancP.IsPPP tri17.toCSSCode.toStabCode.hat 2 := by
  intro φ hφ
  rw [ancP_faults] at hφ
  rw [ancP_faults, ancP_out]
  exact passesFilter_blockFrame_of_one (plus_post φ.val.val φ.val.property hφ φ.property).1

/-- PCP of the accepted ancillas `|+̄⟩` for `2` errors. -/
theorem ancP_isPCP : ancP.IsPCP (plusHat tri17.toCSSCode) 2 := by
  intro φ hφ
  rw [ancP_faults] at hφ
  rw [ancP_out]
  have h := decodes_blockFrame_of_one (plus_post φ.val.val φ.val.property hφ φ.property).2
  rwa [blockFrame_zero] at h

/-! ### The simulating branch -/

/-- The faults of a moved operation, read back, sit on the operation. -/
theorem support_comap_subset {A : Type} [Fintype A] [DecidableEq A] {e : A ↪ EQ} {o : Op A}
    {w : Symp EQ F2} (h : Symp.support w ⊆ (o.map e).support) :
    Symp.support (Symp.comap e w) ⊆ o.support := by
  intro q hq
  have h' := h (Symp.mem_support.2 (by simpa using hq))
  rwa [Op.support_map, Finset.mem_map'] at h'

variable {F : ELoc → Symp EQ F2}

/-- The faults of the preparation of `|0̄⟩` inside error correction form a branch. -/
theorem adm_faultsZ (hF : ∀ l, Symp.support (F l) ⊆ (ecOp l).support) :
    zeroFrag.Adm univ (faultsZ F) :=
  ⟨fun l hl => absurd (mem_univ l) hl, fun y => support_comap_subset (hF (.inl y))⟩

/-- The faults of the preparation of `|+̄⟩` inside error correction form a branch. -/
theorem adm_faultsP (hF : ∀ l, Symp.support (F l) ⊆ (ecOp l).support) :
    plusFrag.Adm univ (faultsP F) :=
  ⟨fun l hl => absurd (mem_univ l) hl, fun y => support_comap_subset (hF (.inr (.inl y)))⟩

/-- **The branch of Steane error correction simulating a branch of the fragment** (Gottesman,
Table 12.1): the faults of the two verified preparations; the faults of the `CNOT`s of the
columns on the data (`c`, `d`) and on the ancillas (`c'`, `d'`); the flips of the `X` and `Z`
measurements (`f`, `g`); no faults of a final correction (the correction is tracked); the ideal
records `0`. -/
def simFaults (F : ELoc → Symp EQ F2) (hF : ∀ l, Symp.support (F l) ⊆ (ecOp l).support)
    (hz : accRule zeroDets (zeroFrag.flipIn 0 (faultsZ F)) = true)
    (hp : accRule plusDets (plusFrag.flipIn 0 (faultsP F)) = true) :
    SteaneECFaults tri17.toCSSCode Φ0 Φp where
  anc0 := ⟨⟨faultsZ F, adm_faultsZ hF⟩, hz⟩
  gate1Data := Symp.mk (fun i => colF F i 0 (.inl 0)) (fun i => colF F i 0 (.inr 0))
  gate1Anc := Symp.mk (fun i => colF F i 0 (.inl 1)) (fun i => colF F i 0 (.inr 1))
  flip1 i := colF F i 1 (.inr 1)
  ancP := ⟨⟨faultsP F, adm_faultsP hF⟩, hp⟩
  gate2Data := Symp.mk (fun i => colF F i 2 (.inl 0)) (fun i => colF F i 2 (.inr 0))
  gate2Anc := Symp.mk (fun i => colF F i 2 (.inl 2)) (fun i => colF F i 2 (.inr 2))
  flip2 i := colF F i 3 (.inl 2)
  corr := 0
  z₀ := 0
  x₀ := 0

/-! ### The column inputs -/

/-- An error on the data block does not touch the qubits of the preparation of `|0̄⟩`. -/
theorem comap_zEmb_extendInl (e : Symp (Fin 17) F2) :
    Symp.comap zEmb (extendInl e : Symp EQ F2) = 0 := by
  funext q
  rcases q with (p | a) | (p | a) <;> rfl

/-- An error on the data block does not touch the qubits of the preparation of `|+̄⟩`. -/
theorem comap_pEmb_extendInl (e : Symp (Fin 17) F2) :
    Symp.comap pEmb (extendInl e : Symp EQ F2) = 0 := by
  funext q
  rcases q with (p | a) | (p | a) <;> rfl

section Column

variable (hF : ∀ l, Symp.support (F l) ⊆ (ecOp l).support) (e : Symp (Fin 17) F2) (i : Fin 17)
include hF

/-- The `x` part of the data qubit entering a column is the input error. -/
theorem colIn_inl0 :
    Symp.comap (colE i) (prepFold F (extendInl e)) (.inl 0) = e (.inl i) :=
  congrFun (comap_inl_prepFold hF (extendInl e)) (.inl i)

/-- The `z` part of the data qubit entering a column is the input error. -/
theorem colIn_inr0 :
    Symp.comap (colE i) (prepFold F (extendInl e)) (.inr 0) = e (.inr i) :=
  congrFun (comap_inl_prepFold hF (extendInl e)) (.inr i)

/-- The `x` part of the `|0̄⟩` qubit entering a column is the ancilla error. -/
theorem colIn_inl1 : Symp.comap (colE i) (prepFold F (extendInl e)) (.inl 1) =
    zeroFrag.outFrame 0 (faultsZ F) (.inl (.inl (0, i))) := by
  have h := congrFun (comap_zEmb_prepFold hF (extendInl e)) (.inl (.inl (0, i)))
  rwa [comap_zEmb_extendInl] at h

/-- The `z` part of the `|0̄⟩` qubit entering a column is the ancilla error. -/
theorem colIn_inr1 : Symp.comap (colE i) (prepFold F (extendInl e)) (.inr 1) =
    zeroFrag.outFrame 0 (faultsZ F) (.inr (.inl (0, i))) := by
  have h := congrFun (comap_zEmb_prepFold hF (extendInl e)) (.inr (.inl (0, i)))
  rwa [comap_zEmb_extendInl] at h

/-- The `x` part of the `|+̄⟩` qubit entering a column is the ancilla error. -/
theorem colIn_inl2 : Symp.comap (colE i) (prepFold F (extendInl e)) (.inl 2) =
    plusFrag.outFrame 0 (faultsP F) (.inl (.inl (0, i))) := by
  have h := congrFun (comap_pEmb_prepFold hF (extendInl e)) (.inl (.inl (0, i)))
  rwa [comap_pEmb_extendInl] at h

/-- The `z` part of the `|+̄⟩` qubit entering a column is the ancilla error. -/
theorem colIn_inr2 : Symp.comap (colE i) (prepFold F (extendInl e)) (.inr 2) =
    plusFrag.outFrame 0 (faultsP F) (.inr (.inl (0, i))) := by
  have h := congrFun (comap_pEmb_prepFold hF (extendInl e)) (.inr (.inl (0, i)))
  rwa [comap_pEmb_extendInl] at h

end Column

/-! ### The simulation -/

/-- A filter by a weaker predicate has at least as many elements. -/
theorem card_le_of_imp {α : Type} [Fintype α] {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ a, p a → q a) : #{a | p a} ≤ #{a | q a} :=
  card_le_card fun a ha => by
    rw [mem_filter] at ha ⊢
    exact ⟨ha.1, h a ha.2⟩

/-- A qubit of a column that no qubit of the operation `tOp k` hits is outside its support. -/
theorem notMem_tOp {k : Fin 4} {c : Fin 3} (h : ∀ j, (tOp k).qubit j ≠ c) :
    c ∉ (tOp k).support := by
  rw [Op.support, Finset.mem_map]
  rintro ⟨j, -, hj⟩
  exact h j hj

/-- The first `CNOT` of a column does not act on the `|+̄⟩` ancilla (Gottesman, Table 12.1). -/
theorem two_notMem_tOp0 : (2 : Fin 3) ∉ (tOp 0).support := notMem_tOp (by decide)

/-- The `X` measurement of a column does not act on the `|+̄⟩` ancilla. -/
theorem two_notMem_tOp1 : (2 : Fin 3) ∉ (tOp 1).support := notMem_tOp (by decide)

/-- The `X` measurement of a column does not act on the data qubit. -/
theorem zero_notMem_tOp1 : (0 : Fin 3) ∉ (tOp 1).support := notMem_tOp (by decide)

/-- The `Z` measurement of a column does not act on the data qubit. -/
theorem zero_notMem_tOp3 : (0 : Fin 3) ∉ (tOp 3).support := notMem_tOp (by decide)

section Sim

variable (hF : ∀ l, Symp.support (F l) ⊆ (ecOp l).support)
  (hz : accRule zeroDets (zeroFrag.flipIn 0 (faultsZ F)) = true)
  (hp : accRule plusDets (plusFrag.flipIn 0 (faultsP F)) = true) (e : Symp (Fin 17) F2)
include hF

/-- **The phase record** (Gottesman, Table 12.1): the string of `X` outcomes of the fragment is
the record `recZ` of the simulating branch of Steane error correction. -/
theorem strX_flipIn :
    strX (ecFrag.flipIn (extendInl e) F) =
      (simFaults F hF hz hp).recZ (ancZ.out (simFaults F hF hz hp).anc0) e := by
  funext i
  simp only [strX]
  rw [flipIn_tl hF i 1, colFlipX, colIn_inr1 hF, colIn_inr0 hF]
  simp only [SteaneECFaults.recZ, simFaults, ancZ_out, Pi.add_apply, ZeroMemClass.coe_zero,
    zero_add, blockFrame, restrictInl, Symp.z_mk, Symp.z_apply, Symp.mk_inr]

/-- **The bit-flip record** (Gottesman, Table 12.1): the string of `Z` outcomes of the fragment
is the record `recX` of the simulating branch of Steane error correction. -/
theorem strZ_flipIn :
    strZ (ecFrag.flipIn (extendInl e) F) =
      (simFaults F hF hz hp).recX (ancZ.out (simFaults F hF hz hp).anc0)
        (ancP.out (simFaults F hF hz hp).ancP) e := by
  funext i
  simp only [strZ]
  rw [flipIn_tl hF i 3, colFlipZ, colIn_inl2 hF, colIn_inl0 hF, colIn_inl1 hF,
    (colF_eq_zero hF i 0 two_notMem_tOp0).1, (colF_eq_zero hF i 1 two_notMem_tOp1).1,
    (colF_eq_zero hF i 1 zero_notMem_tOp1).1]
  simp only [SteaneECFaults.recX, simFaults, ancZ_out, ancP_out, Pi.add_apply,
    ZeroMemClass.coe_zero, zero_add, add_zero, blockFrame, restrictInl,
    Symp.x_mk, Symp.x_apply, Symp.mk_inl]

/-- **Same output** (Gottesman, Section 12.3.1, eq. (12.40)): the effective output of a branch
of the fragment is the output of the simulating branch of Steane error correction. -/
theorem out_simFaults :
    restrictInl (ecFrag.outFrame (extendInl e) F) + ecTrack 0 (ecFrag.flipIn (extendInl e) F) =
      (steaneEC tri17.toCSSCode H H synDec synDec ancZ ancP).out e (simFaults F hF hz hp) := by
  rw [ecTrack_zero, ruleEC_eval, strX_flipIn hF hz hp, strZ_flipIn hF hz hp]
  dsimp only [steaneEC]
  generalize synDec _ = sx
  generalize synDec _ = sz
  funext q
  rcases q with i | i
  · have h := congrFun (comap_colE_outFrame hF i (extendInl e)) (.inl 0)
    rw [colOut_inl, colIn_inl0 hF, colIn_inl1 hF, (colF_eq_zero hF i 1 zero_notMem_tOp1).1,
      (colF_eq_zero hF i 3 zero_notMem_tOp3).1, Symp.comap_apply_inl, colE_zero] at h
    rw [Pi.add_apply, Pi.add_apply, Symp.mk_inl, Symp.mk_inl, restrictInl, Symp.mk_inl,
      Symp.x_apply, h, ancZ_out]
    simp only [Pi.add_apply, Symp.x_apply, add_zero, simFaults, Symp.mk_inl, Pi.zero_apply,
      blockFrame, restrictInl]
  · have h := congrFun (comap_colE_outFrame hF i (extendInl e)) (.inr 0)
    rw [colOut_inr, colIn_inr0 hF, colIn_inr2 hF, (colF_eq_zero hF i 1 zero_notMem_tOp1).2,
      (colF_eq_zero hF i 0 two_notMem_tOp0).2, (colF_eq_zero hF i 1 two_notMem_tOp1).2,
      (colF_eq_zero hF i 3 zero_notMem_tOp3).2, Symp.comap_apply_inr, colE_zero] at h
    rw [Pi.add_apply, Pi.add_apply, Symp.mk_inr, Symp.mk_inr, restrictInl, Symp.mk_inr,
      Symp.z_apply, h, ancP_out]
    simp only [Pi.add_apply, Symp.z_apply, add_zero, simFaults, Symp.mk_inr, Pi.zero_apply,
      blockFrame, restrictInl]

omit hF in
/-- The faulty locations of the fragment: those of the two preparations and those of the four
steps of the columns. -/
theorem nFaults_split :
    ecFrag.nFaults F = #{y : zeroFrag.Loc | F (.inl y) ≠ 0} +
      #{y : plusFrag.Loc | F (.inr (.inl y)) ≠ 0} +
      ∑ k : Fin 4, #{i : Fin 17 | F (tl i k) ≠ 0} := by
  simp only [Frag.nFaults, card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_comm,
    add_assoc]

omit hF in
/-- A nonzero fault of a column at a step comes from a faulty location. -/
theorem ne_zero_of_colF {i : Fin 17} {k : Fin 4} {c : Fin 3 ⊕ Fin 3} (h : colF F i k c ≠ 0) :
    F (tl i k) ≠ 0 := fun h0 => h (by simp [colF, h0])

/-- **At most as many faults** (Gottesman, Section 12.3.1): the simulating branch of Steane error
correction has at most as many faulty locations as the branch of the fragment. -/
theorem count_simFaults_le :
    (simFaults F hF hz hp).count ancZ ancP ≤ ecFrag.nFaults F := by
  rw [nFaults_split, Fin.sum_univ_four]
  have hZ : ancZ.faults (simFaults F hF hz hp).anc0 ≤ #{y : zeroFrag.Loc | F (.inl y) ≠ 0} := by
    rw [ancZ_faults]
    exact card_le_of_imp fun y hy h0 => hy (by simp [simFaults, faultsZ, h0])
  have hP : ancP.faults (simFaults F hF hz hp).ancP ≤
      #{y : plusFrag.Loc | F (.inr (.inl y)) ≠ 0} := by
    rw [ancP_faults]
    exact card_le_of_imp fun y hy h0 => hy (by simp [simFaults, faultsP, h0])
  have h0 : gateCount (simFaults F hF hz hp).gate1Data (simFaults F hF hz hp).gate1Anc ≤
      #{i : Fin 17 | F (tl i 0) ≠ 0} := by
    refine card_le_card fun i hi => ?_
    simp only [mem_union, Symp.mem_support, simFaults, Symp.mk_inl, Symp.mk_inr] at hi
    rw [mem_filter]
    exact ⟨mem_univ _, by rcases hi with (h | h) | (h | h) <;> exact ne_zero_of_colF h⟩
  have h2 : gateCount (simFaults F hF hz hp).gate2Data (simFaults F hF hz hp).gate2Anc ≤
      #{i : Fin 17 | F (tl i 2) ≠ 0} := by
    refine card_le_card fun i hi => ?_
    simp only [mem_union, Symp.mem_support, simFaults, Symp.mk_inl, Symp.mk_inr] at hi
    rw [mem_filter]
    exact ⟨mem_univ _, by rcases hi with (h | h) | (h | h) <;> exact ne_zero_of_colF h⟩
  have h1 : hammingNorm (simFaults F hF hz hp).flip1 ≤ #{i : Fin 17 | F (tl i 1) ≠ 0} :=
    card_le_of_imp fun i hi => ne_zero_of_colF hi
  have h3 : hammingNorm (simFaults F hF hz hp).flip2 ≤ #{i : Fin 17 | F (tl i 3) ≠ 0} :=
    card_le_of_imp fun i hi => ne_zero_of_colF hi
  have hc : Symp.weight (simFaults F hF hz hp).corr = 0 := by simp [simFaults, Symp.weight]
  unfold SteaneECFaults.count
  omega

end Sim

/-- An accepted branch passes both verifications (Gottesman, Section 13.1). -/
theorem ecAcc_eq_true {g : {e // ecSel e} → Symp EQ F2} (h : ecAcc g = true) :
    accRule zeroDets (zeroFrag.flipIn 0 (selZ g)) = true ∧
      accRule plusDets (plusFrag.flipIn 0 (selP g)) = true :=
  Bool.and_eq_true_iff.1 h

set_option maxRecDepth 4000 in
/-- The faults of a branch of the error-correction gadget of `D5.ecFrag` (Gottesman,
Definition 10.16). -/
theorem ecGadget_faults {A : ecFrag.Branch → Prop} (φ : {φ // A φ}) :
    ((gadgets (data ecFrag ecTrack)).ecGadget.restrict A).faults φ = ecFrag.nFaults φ.val.val := rfl

/-- The output of a branch of the error-correction gadget of `D5.ecFrag` (Gottesman,
Definition 10.16). -/
theorem ecGadget_out {A : ecFrag.Branch → Prop} (e : Symp (Fin 17) F2) (φ : {φ // A φ}) :
    ((gadgets (data ecFrag ecTrack)).ecGadget.restrict A).out e φ =
      restrictInl (ecFrag.outFrame (extendInl e) φ.val.val) +
        ecTrack 0 (ecFrag.flipIn (extendInl e) φ.val.val) := rfl

/-- **Postselected fault tolerance of error correction for `[[17, 1, 5]]`** (Gottesman,
Theorem 12.5 with Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7): ECRP and
ECCP for `2` errors of the error-correction gadget of `D5.ecFrag` on the branches accepted by
`D5.ecAcc`, by simulation to Steane error correction with the accepted ancillas `D5.ancZ`,
`D5.ancP`. This is the hypothesis `hec` of `D5.levelReducesE`. -/
theorem ec_isFTEC : ((gadgets (data ecFrag ecTrack)).ecGadget.restrict
    fun φ => ecAcc fun a => φ.val a.val).IsFTEC tri17.toCSSCode.toStabCode.hat 2 := by
  refine (steaneEC_isFTEC ancZ_isPPP ancZ_isPCP ancP_isPPP ancP_isPCP).of_simulation
    fun φ _ => ?_
  obtain ⟨hz, hp⟩ := ecAcc_eq_true φ.property
  replace hz : accRule zeroDets (zeroFrag.flipIn 0 (faultsZ φ.val.val)) = true := hz
  replace hp : accRule plusDets (plusFrag.flipIn 0 (faultsP φ.val.val)) = true := hp
  refine ⟨simFaults φ.val.val φ.val.property.2 hz hp, ?_, fun e => ?_⟩
  · exact (count_simFaults_le φ.val.property.2 hz hp).trans (ecGadget_faults φ).ge
  · exact (ecGadget_out e φ).trans (out_simFaults φ.val.property.2 hz hp e)

end FTQCLean.Tower.D5
