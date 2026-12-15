/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotAdaptiveRead
import FTQCLean.FT.HGPSingleShotTeleportMenu

/-!
# Adaptively chosen branches fed by a menu of towers

In the teleported gates of Gottesman `arXiv:1310.2984v3`, §6, l.441, the correction applied after
a logical Bell measurement depends on its result. Here the correction may also choose the tower
that prepares a pair. The noise is put on the locations of a family `Y` of `N` towers, a menu;
in branch `b` the pair of slot `c` of the engine is prepared by tower `pick b c` of the menu. A
sample of the joint noise of the menu read on the towers of branch `b` is the pulled sample
`ConstantOverheadJointNoise.JointSampleOf.pull`.

The law `Spec.physAdaptLawM` is the mixture, over the samples of the joint noise of the menu, of
the law with adaptively chosen branches (`Spec.adaptLawG`) in which the input of branch `b` is the
tensor product of its pair states, each conjugated by the residual error of the menu tower
`pick b c` that prepares it. It is an intermediate law, not the law of a composite physical
circuit: the towers enter only through their residual errors. With `N = Nt + Ni` and the identity
pick in every branch it is, by definition, the law `Spec.physAdaptLawG`.

On a sample good for every branch, the law at the read-outs `o` is the logical law of the branch
`χ o` (`Spec.adaptLawG_menu_eq_ppPush_of_good`): this is `Spec.adaptLawG_eq_ppPush_of_good`
applied to the sample pulled to the towers of the branch `χ o`. When at most `Vd` menu towers are
assigned to each slot, one failure event of the tower bound covers all branches
(`SingleShotCSS.TeleTowerBound.teleChain_menu`), and the mixture is within `ε` of the logical law
(`Spec.tvDist_physAdaptLawM_le`).

## Main results

* `SingleShotBlocks.Phys.Spec.engSample_pull`: the induced engine sample commutes with reading a
  sample on a subfamily of the towers.
* `SingleShotBlocks.Phys.Spec.physAdaptLawM`: the intermediate law with adaptively chosen
  branches fed by a menu of towers.
* `SingleShotBlocks.Phys.Spec.isProbDist_physAdaptLawM`: it is a probability law when the law
  with adaptively chosen branches is normalized on every sample.
* `SingleShotBlocks.Phys.Spec.tvDist_physAdaptLawM_le`: the bound of the engine with adaptively
  chosen branches and towers.

**Scope restriction:** as in `FTQCLean/FT/HGPSingleShotAdaptiveRead.lean`
(`docs/paper-gaps/gottesman_unencoding.tex`,
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`). The noise acts on the locations of every
tower of the menu, those not run in the chosen branch included; choosing a branch, and with it the
towers, takes no time step and no location, and the normalization of the law with adaptively
chosen branches is a hypothesis.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX]
  [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} {N : ℕ} (X : Fin N → OutCirc Ot (Q ⊕ Q)) (n : Fin N → ℕ)

/-- **The induced engine sample of a sample read on a subfamily of the towers** is the induced
engine sample read on that subfamily: the engine's choice reads only the faulty counted locations
and the cell faults, which reading on a subfamily keeps. -/
theorem engSample_pull {M : ℕ} (π : Fin M ↪ Fin N)
    (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    (E.engSample X n ω).pull π =
      E.engSample (fun c => X (π c)) (fun c => n (π c)) (ω.pull π) := by
  rw [engSample_eq, engSample_eq]
  unfold engChoice
  rw [toLeft_pull]
  rfl

end SingleShotBlocks.Phys.Spec

namespace SingleShotBlocks.Phys.Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law with adaptively chosen branches fed by a menu of towers** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §6, l.441): the mixture, over the samples `ω` of the joint
noise of the menu `Y` of towers with law `jointWeight w κP`, of the law with adaptively chosen
branches (`Spec.adaptLawG`) of the engine with the pairs as inputs, in which branch `b` has the
controller `Spec.branchCtrl` of the final bases `basb b` and the frame maps `Γb b`, and the branch
`sel r` is chosen on every record `r`. The input of branch `b` is the tensor product of its pair
states `ρb b c`, each conjugated by the residual error at the ideal records of `ω` of the menu
tower `pick b c`; the faults are the cell faults of `ω`. This is an intermediate law, not the law
of a composite physical circuit. With the identity pick it is `Spec.physAdaptLawG`. -/
noncomputable def physAdaptLawM
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (sel : (E.Lab → Bool) → β)
    {Ot : Type} {N : ℕ} (Y : Fin N → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin N → ℕ)
    (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (w : Finset (JointLoc (steaneTowers Y n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers Y n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers Y n) → ℝ)
    (o : (Fin Nt → O) × (fin → O)) : ℝ :=
  ∑ ω : JointSampleOf (steaneTowers Y n) E.Cells (E.Cells → Fault),
    jointWeight w κP ω * E.adaptLawG (E.branchCtrl decS decS₁ rd fin basb Γb) basb sel
      (fun b => outExt E.pairIn
        (conjSigma (fun c => E.towerRes Y n ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
      (fun l => E.faultOf (E.cellFault Y n ω.1.1 ω.1.2.1) 0 l.val) o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law fed by a menu of towers is a probability law** on density matrices,
for a fault-set law `w` local stochastic of some rate and a kernel `κP` of probability laws, when
the law with adaptively chosen branches is normalized on every sample (`hnorm`). -/
theorem isProbDist_physAdaptLawM
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] [Fintype O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (sel : (E.Lab → Bool) → β)
    {Ot : Type} {N : ℕ} (Y : Fin N → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin N → ℕ)
    (pick : β → Fin (Nt + Ni) ↪ Fin N)
    {ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hρ : ∀ b c, MTower.IsDensity (ρb b c)) {p : ℝ}
    {w : Finset (JointLoc (steaneTowers Y n) E.Cells) → ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κP : Finset (JointLoc (steaneTowers Y n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers Y n) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1)
    (hnorm : ∀ ω : JointSampleOf (steaneTowers Y n) E.Cells (E.Cells → Fault),
      ∑ o, E.adaptLawG (E.branchCtrl decS decS₁ rd fin basb Γb) basb sel
        (fun b => outExt E.pairIn
          (conjSigma (fun c => E.towerRes Y n ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
        (fun l => E.faultOf (E.cellFault Y n ω.1.1 ω.1.2.1) 0 l.val) o = 1) :
    IsProbDist (E.physAdaptLawM decS decS₁ rd fin basb Γb sel Y n pick ρb w κP) :=
  isProbDist_mixture ⟨jointWeight_nonneg hw hκ0, sum_jointWeight hw hκ1⟩ fun ω =>
    ⟨E.adaptLawG_nonneg _ basb sel
      (fun b => (isDensity_outExt E.pairIn (isDensity_conjSigma _ (hρ b))).psd) _, hnorm ω⟩

set_option maxHeartbeats 400000 in
-- Applying the single-branch law at the pulled sample unfolds the engine of a branch.
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **On a sample good for every branch, the law with adaptively chosen branches and towers is the
logical law of the branch of the read-outs** (Gottesman `arXiv:1310.2984v3`, §6, l.441, and
Theorem 1). Let the rule `χ` fix the branch `sel r` chosen on every record, let branch `b` read
the pair of slot `c` from the menu tower `pick b c` with residual subspace `SpY (pick b c)`, and
let the sample, pulled to the towers of every branch, be good for every family of frame maps
preserving the stabilizer. If the error of every menu tower `pick b c` plus its representative on
its region stabilizes the pair state `ρb b c`, then the law at the read-outs `o` is the signed
pushforward of the coefficients of the tensor product of the pair states of the branch `χ o`
along its carried frames and its shifted logical run, each final read-out reduced to the
component of the final basis of its block in that branch. This is
`Spec.adaptLawG_eq_ppPush_of_good` at the sample pulled to the towers of the branch `χ o`. -/
theorem adaptLawG_menu_eq_ppPush_of_good (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {β : Type}
    (basb : β → Fin B → Bool) (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [DecidableEq X0] [AddCommGroup Y0]
    [Module F2 Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : β → Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (rdx.prod rdz) (Γb b j v) = M b j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    {χ : (Fin Nt → X0 × Y0) × (fin → X0 × Y0) → β} {sel : (E.Lab → Bool) → β}
    (hχ : IsRuleFix (E.branchCtrl decS decS₁ (rdx.prod rdz) fin basb Γb) χ sel)
    {Ot : Type} {N : ℕ} (Y : Fin N → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin N → ℕ)
    (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (SpY : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpY : ∀ t, ∀ v ∈ SpY t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (ω : JointSampleOf (steaneTowers Y n) E.Cells (E.Cells → Fault))
    (hgood : ∀ b, TeleInitGoodAll H E.chain E.init_le fin (stagger E.slot E.τX)
      (stagger E.slot E.τZ) decS decS₁ E.effXE E.effZE (fun c => Y (pick b c))
      (fun c => n (pick b c)) (fun k => SpY (pick b (Fin.castAdd Ni k)))
      (fun j => SpY (pick b (Fin.natAdd Nt j))) E.init₁ E.init₂
      ((E.engSample Y n ω).pull (pick b)))
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hfix : ∀ b c, pairSymp.symm (towerAnc Y n ω (pick b c) + supportedRep (SpY (pick b c))
      (towerAnc Y n ω (pick b c)) (pairRegion (towerReg Y n ω (pick b c)))) ∈
        stateStab (ρb b c))
    (hsupp : ∀ b c x z, ppCoef (ρb b c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0) :
    E.adaptLawG (E.branchCtrl decS decS₁ (rdx.prod rdz) fin basb Γb) basb sel
        (fun b => outExt E.pairIn
          (conjSigma (fun c => E.towerRes Y n ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
        (fun l => E.faultOf (E.cellFault Y n ω.1.1 ω.1.2.1) 0 l.val) =
      fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
        (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z) m.val.2)))
        o := by
  funext o
  have hSp : Fin.append (fun k => SpY (pick (χ o) (Fin.castAdd Ni k)))
      (fun j => SpY (pick (χ o) (Fin.natAdd Nt j))) = fun c => SpY (pick (χ o) c) :=
    Fin.append_castAdd_natAdd (f := fun c => SpY (pick (χ o) c))
  have hres : E.towerRes (fun c => Y (pick (χ o) c)) (fun c => n (pick (χ o) c))
      (ω.pull (pick (χ o))).1.1 (ω.pull (pick (χ o))).1.2.2 (ω.pull (pick (χ o))).2 =
        fun c => E.towerRes Y n ω.1.1 ω.1.2.2 ω.2 (pick (χ o) c) :=
    funext fun c => E.towerRes_pull Y n (pick (χ o)) ω c
  have hgood' := hgood (χ o)
  rw [E.engSample_pull Y n (pick (χ o)) ω] at hgood'
  have key := congrFun (E.adaptLawG_eq_ppPush_of_good hHX hHZ hd hL hc decS decS₁ basb Γb hΓS
    hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL hχ (fun c => Y (pick (χ o) c))
    (fun c => n (pick (χ o) c)) _ _ (fun c => by rw [hSp]; exact hSpY _) (ω.pull (pick (χ o)))
    (fun b => hgood' (Γb b) (hΓS b)) (fun _ => ρb (χ o))
    (fun _ c => by
      simp only [hSp, towerAnc_pull, towerReg_pull]
      exact hfix (χ o) c)
    fun _ => hsupp (χ o)) o
  refine Eq.trans ?_ key
  rw [E.adaptLawG_eq hχ, E.adaptLawG_eq hχ, hres, E.cellFault_pull Y n (pick (χ o)) ω]
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The bound of the engine with adaptively chosen branches and towers** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7, and §6, l.441). The noise is on the locations of a
menu `Y` of `N` towers fit for a tower; tower `t` is assigned to the slot `slot t` of the
`Nt + Ni` pair slots, at most `Vd` towers to each slot, and has residual subspace `SpY t` with
halves of zero syndrome and the hypothesis `h0` of the tower bound. Branch `b` has final bases
`basb b`, frame maps `Γb b` preserving the stabilizer, gate actions `M b` of the read-out, pair
states `ρb b c`, density matrices whose phase-point coefficients live on points with halves of
zero syndrome (`hsupp`), and reads the pair of slot `c` from the menu tower `pick b c`, assigned
to slot `c`. The branch `sel r` is chosen on every record `r`, and the rule `χ` on the read-outs
of the controllers of the branches fixes it (`hχ`). One bad event, of weight at most `ε`
(`SingleShotCSS.TeleTowerBound.teleChain_menu`), serves all branches. Suppose that on every
sample of positive weight whose induced engine sample, pulled to the towers of every branch, is
in the good event `SingleShotCSS.TeleInitGoodAll`, the error of every menu tower `pick b c` plus
its representative on its region stabilizes `ρb b c` (`hfix`), and that for every sample the law
with adaptively chosen branches is normalized (`hnorm`). Then the intermediate law
`Spec.physAdaptLawM` is within `ε` in total variation of the law whose probability of the
read-outs `o` is the signed pushforward of the coefficients of the tensor product of the pair
states of the branch `χ o` along its carried frames `Spec.pairFrameOut` and its shifted logical
run `Spec.pairLogicalOut`, each final read-out reduced to the component of the final basis
`basb (χ o)` of its block; this law is a probability law. -/
theorem tvDist_physAdaptLawM_le {s K' Vd ℓ N : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd ℓ N p ε) (hε : ε < 1)
    (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive)
    (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (hsX : ∀ l, #(E.effXE l) ≤ s) (hsZ : ∀ l, #(E.effZE l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l => e ∈ E.effXE l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZE l) ≤ K') {β : Type}
    (basb : β → Fin B → Bool) (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : β → Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (rdx.prod rdz) (Γb b j v) = M b j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    {χ : (Fin Nt → X0 × Y0) × (fin → X0 × Y0) → β} {sel : (E.Lab → Bool) → β}
    (hχ : IsRuleFix (E.branchCtrl decS decS₁ (rdx.prod rdz) fin basb Γb) χ sel)
    (Y : Fin N → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hY : ∀ t, (Y t).IsTowerPrep)
    (SpY : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpY : ∀ t, ∀ v ∈ SpY t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (slot : Fin N → Fin (Nt + Ni)) (hslot : ∀ c, #(univ.filter fun t => slot t = c) ≤ Vd)
    (pick : β → Fin (Nt + Ni) ↪ Fin N) (hpick : ∀ b c, slot (pick b c) = c)
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρ : ∀ b c, MTower.IsDensity (ρb b c))
    (hsupp : ∀ b c x z, ppCoef (ρb b c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0)
    (w : Finset (JointLoc (steaneTowers Y fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers Y fun _ => ℓ) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers Y fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1)
    (h0 : ∀ t, (∀ v : Symp (Y t).circ.Q F2, Symp.x v = 0 →
        pairSymp (Symp.comap (Y t).out ((Y t).circ.frag.outFrame v 0)) ∈ SpY t) ∨
      ∀ ω : JointSampleOf (steaneTowers Y fun _ => ℓ) E.Cells (E.Cells → Fault),
        jointWeight w κP ω ≠ 0 →
          SmallSetFlip.IsSupportedMod (SpY t) (towerAnc Y (fun _ => ℓ) ω t)
            (pairRegion (towerReg Y (fun _ => ℓ) ω t)))
    (hfix : ∀ ω : JointSampleOf (steaneTowers Y fun _ => ℓ) E.Cells (E.Cells → Fault),
      jointWeight w κP ω ≠ 0 → (∀ b, TeleInitGoodAll H E.chain E.init_le fin
        (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ E.effXE E.effZE
        (fun c => Y (pick b c)) (fun _ => ℓ) (fun k => SpY (pick b (Fin.castAdd Ni k)))
        (fun j => SpY (pick b (Fin.natAdd Nt j))) E.init₁ E.init₂
        ((E.engSample Y _ ω).pull (pick b))) →
      ∀ b c, pairSymp.symm (towerAnc Y (fun _ => ℓ) ω (pick b c) +
        supportedRep (SpY (pick b c)) (towerAnc Y (fun _ => ℓ) ω (pick b c))
          (pairRegion (towerReg Y (fun _ => ℓ) ω (pick b c)))) ∈ stateStab (ρb b c))
    (hnorm : ∀ ω : JointSampleOf (steaneTowers Y fun _ => ℓ) E.Cells (E.Cells → Fault),
      ∑ o, E.adaptLawG (E.branchCtrl decS decS₁ (rdx.prod rdz) fin basb Γb) basb sel
        (fun b => outExt E.pairIn (conjSigma
          (fun c => E.towerRes Y (fun _ => ℓ) ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
        (fun l => E.faultOf (E.cellFault Y (fun _ => ℓ) ω.1.1 ω.1.2.1) 0 l.val) o = 1) :
    IsProbDist (fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
        (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z) m.val.2)))
        o) ∧
      tvDist (E.physAdaptLawM decS decS₁ (rdx.prod rdz) fin basb Γb sel Y (fun _ => ℓ) pick ρb w
          κP)
        (fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
          (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
            fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
              (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z)
                m.val.2))) o) ≤ ε := by
  have bound := h.teleChain_menu E.chain E.init_le fin (stagger E.slot E.τX)
    (stagger E.slot E.τZ) decS hdecS decS₁ hdecS₁ _ E.effXE E.effZE hsX hsZ hKX hKZ Y hY
    SpY hSpY E.init₁ E.init₂ E.init_ne slot hslot pick hpick w hw (E.engKernel Y _ κP)
    (E.engKernel_nonneg _ _ hκ0) (E.sum_engKernel _ _ hκ0 hκ1)
    (fun t => (h0 t).imp id fun h' _ hω' => by
      obtain ⟨ω, hω, rfl⟩ := E.exists_of_jointWeight_engKernel_ne_zero Y _ hω'
      exact h' ω hω)
  rw [← E.sum_jointWeight_filter_engSample Y _ w κP] at bound
  have hz : ∀ {α : Type} [Fintype α] (f : α → ℝ) (g : α → Prop)
      [DecidablePred fun a => ¬(f a ≠ 0 ∧ g a)] [DecidablePred fun a => ¬g a],
      ∑ a with ¬(f a ≠ 0 ∧ g a), f a = ∑ a with ¬g a, f a := fun f g _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : f a = 0 <;> simp [h]
  exact tvDist_mixture_le_of_exists_good ⟨jointWeight_nonneg hw hκ0, sum_jointWeight hw hκ1⟩
    (fun ω => ⟨E.adaptLawG_nonneg _ basb sel
      (fun b => (isDensity_outExt E.pairIn (isDensity_conjSigma _ (hρ b))).psd) _, hnorm ω⟩)
    (fun ω => jointWeight w κP ω ≠ 0 ∧ ∀ b, TeleInitGoodAll H E.chain E.init_le fin
      (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ E.effXE E.effZE
      (fun c => Y (pick b c)) (fun _ => ℓ) (fun k => SpY (pick b (Fin.castAdd Ni k)))
      (fun j => SpY (pick b (Fin.natAdd Nt j))) E.init₁ E.init₂
      ((E.engSample Y _ ω).pull (pick b)))
    (fun ω hg => E.adaptLawG_menu_eq_ppPush_of_good hHX hHZ hd hL hc decS decS₁ basb Γb hΓS
      hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL hχ Y _ pick SpY hSpY ω hg.2 ρb
      (hfix ω hg.1 hg.2) hsupp)
    ((hz _ _).le.trans bound) hε

end SingleShotBlocks.Phys.Spec
