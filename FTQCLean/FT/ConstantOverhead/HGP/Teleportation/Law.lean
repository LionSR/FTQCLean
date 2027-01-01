/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.CSS
import FTQCLean.FT.Gadget.LogicalCircuits.Law

/-!
# Chains of teleported logical CSS gates: the law of the corrected outcomes

`SingleShotCSS.TeleCSSBound` (`FTQCLean/FT/ConstantOverhead/HGP/Teleportation/CSS.lean`) bounds the
probability that a run of a chain of teleported logical CSS gates is not correct at the level of
Pauli frames (`SingleShotCSS.TeleFrameGood`). This file turns that bound into a bound in total
variation between two laws of the corrected final outcomes (Gottesman `arXiv:1310.2984v3`, Theorem
1):

* the law of the protocol: a sample of the joint noise and an independent ideal tape (the ideal
  Bell records, the ideal final records and the initial frame); the record actually read is the
  ideal record plus the decoded Pauli flips of the run, and every final read-out is corrected by
  the Pauli frame kept from the actual Bell records (`SingleShotCSS.teleOut`);
* the ideal law: the same read-outs of the ideal tape alone, corrected by the frame kept from the
  ideal Bell records (`SingleShotCSS.idealOut`).

On a run correct at the level of Pauli frames the two corrected outcomes agree under every
read-out that vanishes on the stabilizers (`SingleShotCSS.teleOut_eq_idealOut_of_good`), so the
two laws are within the failure probability, by the coupling of the noise sample and the tape
(`SingleShotCSS.TeleCSSBound.tvDist_le`).

## Main definitions

* `SingleShotCSS.teleOut`, `SingleShotCSS.idealOut`: the corrected outcome of a final read-out in
  a run and in the ideal run.
* `SingleShotCSS.teleErrX`, `SingleShotCSS.teleErrZ`: the sector errors of a sample of the joint
  noise, as in `SingleShotCSS.TeleCSSBound`.

## Main statements

* `SingleShotCSS.teleOut_eq_idealOut_of_good`.
* `SingleShotCSS.tvDist_le_of_failure_le`: the coupling for one chain from its failure bound.
* `SingleShotCSS.TeleCSSBound.tvDist_le`.

**Scope restriction (frame reading of the records; frame level; CSS gates; perfect initial
blocks; Pauli tower faults):** the law of the protocol is defined by the frame reading: the
record actually read is the ideal record plus the decoded Pauli flips of the run, and the ideal
tape is independent of the noise sample. The derivation of this reading from a physical
extraction circuit (`SingleShotBlocks.Phys.Spec.physOut_record_eq_teleOut`) and the
identification of the ideal law with the Born law of the logical circuit
(`SingleShotBlocks.TeleChain.logicalLaw_eq_born`) are made elsewhere. The remaining restrictions
are those of the hypothesis `SingleShotCSS.TeleCSSBound` (frame level, CSS gates, perfect initial
blocks, Pauli tower faults); see `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix ConstantOverheadCircuit

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {S T B Nt : ℕ}

section Outcome

variable {O : Type*} [AddCommGroup O] [Module F2 O]

/-- **The corrected outcome of a final read-out in a run of a chain.** The record read at `m` is
the ideal record `fid m` plus the decoded Pauli outcome `sympMeasDec` of the run at `m`; it is
corrected by the Pauli frame kept from the actual Bell records (the ideal records `c` plus the
decoded Bell outcomes of the run) and read out by `rd`. -/
def teleOut (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (F0 : Fin B → Symp (Qb κ ι) F2)
    (c : Fin Nt → Symp (Qb κ ι) F2) (fid : Fin (T + 1) × Fin B → Symp (Qb κ ι) F2)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)
    (m : Fin (T + 1) × Fin B) : O :=
  rd (fid m + sympMeasDec H C τX τZ decS decS₁ a b m m +
    C.frameRun TeleChain.linkSymp Γ F0 (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
      (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) Nt m.2)

/-- **The corrected outcome of a final read-out in the ideal run**: the ideal record `fid m`
corrected by the Pauli frame kept from the ideal Bell records `c`, read out by `rd`. -/
def idealOut (C : TeleChain B T Nt) (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (F0 : Fin B → Symp (Qb κ ι) F2)
    (c : Fin Nt → Symp (Qb κ ι) F2) (fid : Fin (T + 1) × Fin B → Symp (Qb κ ι) F2)
    (m : Fin (T + 1) × Fin B) : O :=
  rd (fid m + C.frameRun TeleChain.linkSymp Γ F0 c Nt m.2)

omit [Fintype κ] [Fintype ι] in
private theorem rd_add_eq_of_mem {H : Matrix κ ι F2} {rd : Symp (Qb κ ι) F2 →ₗ[F2] O}
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (f d X Y : Symp (Qb κ ι) F2)
    (h : d + X + Y ∈ hgpSympStab H) : rd (f + d + X) = rd (f + Y) := by
  have hY : Y + Y = 0 := by
    rw [← two_smul F2 Y, show (2 : F2) = 0 from rfl, zero_smul]
  have : f + d + X = f + Y + (d + X + Y) := by
    calc f + d + X = f + d + X + (Y + Y) := by rw [hY, add_zero]
      _ = f + Y + (d + X + Y) := by abel
  rw [this, map_add, hrd _ h, add_zero]

/-- **On a run correct at the level of Pauli frames, the corrected outcome of every final
read-out after the last step is the ideal one**, for every read-out `rd` vanishing on the
stabilizers of `hgp H H` (the second conjunct of `TeleFrameGood`). -/
theorem teleOut_eq_idealOut_of_good {H : Matrix κ ι F2} {C : TeleChain B T Nt}
    {fin : Finset (Fin (T + 1) × Fin B)}
    {τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S}
    {τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S}
    {decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)}
    {decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)}
    {Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2}
    {rd : Symp (Qb κ ι) F2 →ₗ[F2] O} (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    {a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T} {b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T}
    {p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2}
    (hgood : TeleFrameGood H C fin τX τZ decS decS₁ Γ a b p) (F0 : Fin B → Symp (Qb κ ι) F2)
    (c : Fin Nt → Symp (Qb κ ι) F2) (fid : Fin (T + 1) × Fin B → Symp (Qb κ ι) F2)
    {m : Fin (T + 1) × Fin B} (hm : m ∈ fin) (hlate : C.start + C.period * Nt ≤ m.1) :
    teleOut H C τX τZ decS decS₁ Γ rd F0 c fid a b m = idealOut C Γ rd F0 c fid m :=
  rd_add_eq_of_mem hrd _ _ _ _ ((hgood c F0).2 m hm hlate)

end Outcome

section Sample

-- `ExtLoc` is a nested sum of products.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The `X`-sector errors of a sample of the joint noise**, as in `TeleCSSBound`: the
extraction errors at the faulty locations of the effects `effX` plus the `X` parts of the
ancilla pairs prepared by the towers, injected along the chain, and the flips of the faulty
read-out locations. -/
noncomputable def teleErrX {H : Matrix κ ι F2} (C : TeleChain B T Nt) (G : Fin Nt → HGPCSSGate H)
    (ℓ : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (ω : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)) :
    SectorErr (Fin B) (Qb κ ι) (κ × ι) S T :=
  (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
      ∑ k, pairInjX (C.pl k) (towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k),
    readFlip ω.1.1.toLeft ω.1.2.1.1.2)

-- `ExtLoc` is a nested sum of products.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The `Z`-sector errors of a sample of the joint noise**, as in `TeleCSSBound`. -/
noncomputable def teleErrZ {H : Matrix κ ι F2} (C : TeleChain B T Nt) (G : Fin Nt → HGPCSSGate H)
    (ℓ : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (ω : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)) :
    SectorErr (Fin B) (Qb κ ι) (ι × κ) S T :=
  (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
      ∑ k, pairInjZ (C.pl k) (towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k),
    readFlip ω.1.1.toLeft ω.1.2.1.2.2)

end Sample

/-- The weight of the event "not `P`" under a product of a weight `jw` with a probability law
`ν` is the weight of that event under `jw`. -/
private theorem sum_filter_not_mul {Ω R : Type*} [Fintype Ω] [Fintype R] (P : Ω → Prop)
    [DecidablePred P] (jw : Ω → ℝ) {ν : R → ℝ} (hν : IsProbDist ν) :
    ∑ x : Ω × R with ¬ P x.1, jw x.1 * ν x.2 = ∑ ω with ¬ P ω, jw ω := by
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs
  · simp
  · simp only [← mul_sum, hν.sum_eq_one, mul_one]

/-- The law of a function of the second component under a product of a probability weight `jw`
with a law `ν` is its law under `ν`. -/
private theorem fiberWeight_snd {Ω R β : Type*} [Fintype Ω] [Fintype R] [DecidableEq β]
    (g : R → β) (jw : Ω → ℝ) (hjw : ∑ ω, jw ω = 1) (ν : R → ℝ) :
    fiberWeight g ν = fiberWeight (fun x : Ω × R => g x.2) fun x => jw x.1 * ν x.2 := by
  funext y
  simp only [fiberWeight]
  rw [sum_filter, sum_filter, Fintype.sum_prod_type]
  have : ∀ ω r, (if g r = y then jw ω * ν r else 0) = jw ω * if g r = y then ν r else 0 :=
    fun _ _ => by split_ifs <;> simp
  simp_rw [this, ← mul_sum, ← sum_mul, hjw, one_mul]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The law of the corrected outcomes of one chain is within its failure probability of the
ideal law in total variation.** The coupling argument of `TeleCSSBound.tvDist_le`, for one chain
`C` and one sequence of gates `G`, from the bound `hbound` on the probability that the run is
not correct at the level of Pauli frames. The scope restriction of `TeleCSSBound.tvDist_le`
(frame reading of the records) applies. -/
theorem tvDist_le_of_failure_le {H : Matrix κ ι F2} {ℓ : ℕ} {p ε : ℝ} (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (G : Fin Nt → HGPCSSGate H)
    (w : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      TowerRec (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κ' Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κ' Ψ r x = 1)
    (hbound : ∑ ω : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ¬ TeleFrameGood H C fin τX τZ decS decS₁ (fun k => (G k).frame)
          (teleErrX C G ℓ effX ω) (teleErrZ C G ℓ effZ ω)
          (fun k => towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k +
            supportedRep (G k).pairStab
              (towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k)
              (pairRegion (towerReg (fun k => cssState (G k).anc) (fun _ => ℓ) ω k))),
        jointWeightRec w κ' ω ≤ ε)
    {R : Type*} [Fintype R] (ν : R → ℝ) (hν : IsProbDist ν)
    {O : Type*} [AddCommGroup O] [Module F2 O] [Fintype O] [DecidableEq O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (F0 : R → Fin B → Symp (Qb κ ι) F2) (c : R → Fin Nt → Symp (Qb κ ι) F2)
    (fid : R → Fin (T + 1) × Fin B → Symp (Qb κ ι) F2)
    (hfin : ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1) :
    tvDist
      (fiberWeight
        (fun ωr : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              R =>
          fun m : fin => teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) rd (F0 ωr.2)
            (c ωr.2) (fid ωr.2) (teleErrX C G ℓ effX ωr.1) (teleErrZ C G ℓ effZ ωr.1) m.val)
        fun ωr => jointWeightRec w κ' ωr.1 * ν ωr.2)
      (fiberWeight
        (fun r => fun m : fin => idealOut C (fun k => (G k).frame) rd (F0 r) (c r) (fid r) m.val)
        ν) ≤ ε := by
  set P : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) →
        Prop := fun ω => TeleFrameGood H C fin τX τZ decS decS₁ (fun k => (G k).frame)
      (teleErrX C G ℓ effX ω) (teleErrZ C G ℓ effZ ω)
      (fun k => towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k +
        supportedRep (G k).pairStab
          (towerAnc (fun k => cssState (G k).anc) (fun _ => ℓ) ω k)
          (pairRegion (towerReg (fun k => cssState (G k).anc) (fun _ => ℓ) ω k))) with hP
  rw [fiberWeight_snd
    (fun r => fun m : fin => idealOut C (fun k => (G k).frame) rd (F0 r) (c r) (fid r) m.val)
    (jointWeightRec w κ') (sum_jointWeightRec hw hκ1) ν]
  have hw0 : ∀ ωr : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) × R,
        0 ≤ jointWeightRec w κ' ωr.1 * ν ωr.2 := fun ωr =>
    mul_nonneg (jointWeightRec_nonneg hw hκ0 _) (hν.nonneg _)
  refine (tvDist_fiberWeight_le_of_agree (α := fin → O) hw0 _ _).trans ?_
  refine le_trans ?_ ((sum_filter_not_mul P _ hν).trans_le hbound)
  refine sum_le_sum_of_subset_of_nonneg (fun ωr hωr => ?_) fun ωr _ _ => hw0 ωr
  rw [mem_filter] at hωr ⊢
  refine ⟨mem_univ _, fun hgood => hωr.2 (funext fun m => ?_)⟩
  exact teleOut_eq_idealOut_of_good hrd hgood _ _ _ m.property (hfin _ m.property)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The law of the corrected outcomes of a chain of teleported logical CSS gates is within `ε`
of the ideal law in total variation** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Sections
6–7, eqs. (28)–(29)). Under the hypotheses of `TeleCSSBound`, for every law `ν` of an ideal tape
`r` (ideal Bell records `c r`, ideal final records `fid r`, initial frame `F0 r`), every read-out
`rd` to an `F2`-module `O` vanishing on the stabilizers of `hgp H H`, and every set `fin` of
final read-outs after the last step: the law of the corrected outcomes `teleOut` of the read-outs
in `fin`, over the sample `ω` of the joint noise and an independent tape `r`, is within `ε` in
total variation of the law of the ideal corrected outcomes `idealOut` over the tape. The record
actually read is the ideal record plus the decoded Pauli flips of the run (`sympMeasDec` of the
sector errors `teleErrX ω`, `teleErrZ ω`). -/
theorem TeleCSSBound.tvDist_le {H : Matrix κ ι F2} {s K' ℓ : ℕ} {p ε : ℝ}
    (h : TeleCSSBound H S T B s K' ℓ Nt p ε) (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (G : Fin Nt → HGPCSSGate H)
    (w : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      TowerRec (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κ' Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κ' Ψ r x = 1)
    {R : Type*} [Fintype R] (ν : R → ℝ) (hν : IsProbDist ν)
    {O : Type*} [AddCommGroup O] [Module F2 O] [Fintype O] [DecidableEq O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (F0 : R → Fin B → Symp (Qb κ ι) F2) (c : R → Fin Nt → Symp (Qb κ ι) F2)
    (fid : R → Fin (T + 1) × Fin B → Symp (Qb κ ι) F2)
    (hfin : ∀ m ∈ fin, C.start + C.period * Nt ≤ m.1) :
    tvDist
      (fiberWeight
        (fun ωr : JointSampleOf (steaneTowers (fun k => cssState (G k).anc) fun _ => ℓ)
            (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
              R =>
          fun m : fin => teleOut H C τX τZ decS decS₁ (fun k => (G k).frame) rd (F0 ωr.2)
            (c ωr.2) (fid ωr.2) (teleErrX C G ℓ effX ωr.1) (teleErrZ C G ℓ effZ ωr.1) m.val)
        fun ωr => jointWeightRec w κ' ωr.1 * ν ωr.2)
      (fiberWeight
        (fun r => fun m : fin => idealOut C (fun k => (G k).frame) rd (F0 r) (c r) (fid r) m.val)
        ν) ≤ ε := by
  refine tvDist_le_of_failure_le C fin τX τZ decS decS₁ Λ effX effZ G w hw κ' hκ0 hκ1 ?_ ν hν
    rd hrd F0 c fid hfin
  refine (le_of_eq ?_).trans
    (h C fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ G w hw κ' hκ0 hκ1)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ω
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [mem_univ, true_and, teleErrX, teleErrZ]

end SingleShotCSS
