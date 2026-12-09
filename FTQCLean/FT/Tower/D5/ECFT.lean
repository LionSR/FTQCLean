/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.D5.ECSim
import FTQCLean.FT.Tower.D5.SteaneEC
import FTQCLean.FT.Tower.D5.Certificate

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
abbrev Φ0 : Type := {φ : zeroFrag.Branch // accRule zeroDets (zeroFrag.flipIn 0 φ.1) = true}

/-- The accepted branches of the verified preparation of `|+̄⟩`. -/
abbrev Φp : Type := {φ : plusFrag.Branch // accRule plusDets (plusFrag.flipIn 0 φ.1) = true}

/-- **The accepted ancillas `|0̄⟩`** (Gottesman, Section 13.1): the preparation gadget of one
block given by the accepted branches of `zeroFrag`, with output the residual error on its block
and its number of faulty locations. -/
def ancZ : PrepGadget (Fin 17) Φ0 where
  out φ := blockFrame (restrictInl (zeroFrag.outFrame 0 φ.1.1)) 0
  faults φ := zeroFrag.nFaults φ.1.1

/-- **The accepted ancillas `|+̄⟩`** (Gottesman, Section 13.1). -/
def ancP : PrepGadget (Fin 17) Φp where
  out φ := blockFrame (restrictInl (plusFrag.outFrame 0 φ.1.1)) 0
  faults φ := plusFrag.nFaults φ.1.1

set_option maxRecDepth 4000 in
theorem ancZ_faults (φ : Φ0) : ancZ.faults φ = zeroFrag.nFaults φ.1.1 := rfl

set_option maxRecDepth 4000 in
theorem ancZ_out (φ : Φ0) :
    ancZ.out φ = blockFrame (restrictInl (zeroFrag.outFrame 0 φ.1.1)) 0 := rfl

set_option maxRecDepth 4000 in
theorem ancP_faults (φ : Φp) : ancP.faults φ = plusFrag.nFaults φ.1.1 := rfl

set_option maxRecDepth 4000 in
theorem ancP_out (φ : Φp) :
    ancP.out φ = blockFrame (restrictInl (plusFrag.outFrame 0 φ.1.1)) 0 := rfl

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
  exact passesFilter_blockFrame_of_one (zero_post φ.1.1 φ.1.2 hφ φ.2).1

/-- PCP of the accepted ancillas `|0̄⟩` for `2` errors (Gottesman, Definition 10.14 with
Section 13.1). -/
theorem ancZ_isPCP : ancZ.IsPCP (zeroHat tri17.toCSSCode) 2 := by
  intro φ hφ
  rw [ancZ_faults] at hφ
  rw [ancZ_out]
  have h := decodes_blockFrame_of_one (zero_post φ.1.1 φ.1.2 hφ φ.2).2
  rwa [blockFrame_zero] at h

/-- PPP of the accepted ancillas `|+̄⟩` for `2` errors. -/
theorem ancP_isPPP : ancP.IsPPP tri17.toCSSCode.toStabCode.hat 2 := by
  intro φ hφ
  rw [ancP_faults] at hφ
  rw [ancP_faults, ancP_out]
  exact passesFilter_blockFrame_of_one (plus_post φ.1.1 φ.1.2 hφ φ.2).1

/-- PCP of the accepted ancillas `|+̄⟩` for `2` errors. -/
theorem ancP_isPCP : ancP.IsPCP (plusHat tri17.toCSSCode) 2 := by
  intro φ hφ
  rw [ancP_faults] at hφ
  rw [ancP_out]
  have h := decodes_blockFrame_of_one (plus_post φ.1.1 φ.1.2 hφ φ.2).2
  rwa [blockFrame_zero] at h

/-! ### The simulating branch -/

theorem support_comap_subset {A : Type} [Fintype A] [DecidableEq A] {e : A ↪ EQ} {o : Op A}
    {w : Symp EQ F2} (h : Symp.support w ⊆ (o.map e).support) :
    Symp.support (Symp.comap e w) ⊆ o.support := by
  intro q hq
  have h' := h (Symp.mem_support.2 (by simpa using hq))
  rwa [Op.support_map, Finset.mem_map'] at h'

variable {F : ELoc → Symp EQ F2}

theorem adm_faultsZ (hF : ∀ l, Symp.support (F l) ⊆ (ecOp l).support) :
    zeroFrag.Adm univ (faultsZ F) :=
  ⟨fun l hl => absurd (mem_univ l) hl, fun y => support_comap_subset (hF (.inl y))⟩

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

theorem comap_zEmb_extendInl (e : Symp (Fin 17) F2) :
    Symp.comap zEmb (extendInl e : Symp EQ F2) = 0 := by
  funext q
  rcases q with (p | a) | (p | a) <;> rfl

theorem comap_pEmb_extendInl (e : Symp (Fin 17) F2) :
    Symp.comap pEmb (extendInl e : Symp EQ F2) = 0 := by
  funext q
  rcases q with (p | a) | (p | a) <;> rfl

section Column

variable (hF : ∀ l, Symp.support (F l) ⊆ (ecOp l).support) (e : Symp (Fin 17) F2) (i : Fin 17)
include hF

theorem colIn_inl0 :
    Symp.comap (colE i) (prepFold F (extendInl e)) (.inl 0) = e (.inl i) :=
  congrFun (comap_inl_prepFold hF (extendInl e)) (.inl i)

theorem colIn_inr0 :
    Symp.comap (colE i) (prepFold F (extendInl e)) (.inr 0) = e (.inr i) :=
  congrFun (comap_inl_prepFold hF (extendInl e)) (.inr i)

theorem colIn_inl1 : Symp.comap (colE i) (prepFold F (extendInl e)) (.inl 1) =
    zeroFrag.outFrame 0 (faultsZ F) (.inl (.inl (0, i))) := by
  have h := congrFun (comap_zEmb_prepFold hF (extendInl e)) (.inl (.inl (0, i)))
  rwa [comap_zEmb_extendInl] at h

theorem colIn_inr1 : Symp.comap (colE i) (prepFold F (extendInl e)) (.inr 1) =
    zeroFrag.outFrame 0 (faultsZ F) (.inr (.inl (0, i))) := by
  have h := congrFun (comap_zEmb_prepFold hF (extendInl e)) (.inr (.inl (0, i)))
  rwa [comap_zEmb_extendInl] at h

theorem colIn_inl2 : Symp.comap (colE i) (prepFold F (extendInl e)) (.inl 2) =
    plusFrag.outFrame 0 (faultsP F) (.inl (.inl (0, i))) := by
  have h := congrFun (comap_pEmb_prepFold hF (extendInl e)) (.inl (.inl (0, i)))
  rwa [comap_pEmb_extendInl] at h

theorem colIn_inr2 : Symp.comap (colE i) (prepFold F (extendInl e)) (.inr 2) =
    plusFrag.outFrame 0 (faultsP F) (.inr (.inl (0, i))) := by
  have h := congrFun (comap_pEmb_prepFold hF (extendInl e)) (.inr (.inl (0, i)))
  rwa [comap_pEmb_extendInl] at h

end Column

end FTQCLean.Tower.D5
