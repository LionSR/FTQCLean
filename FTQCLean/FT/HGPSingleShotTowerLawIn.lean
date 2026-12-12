/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysPoint

/-!
# The bound of the engine fed by towers preparing arbitrary pair states

In Gottesman's protocol (`arXiv:1310.2984v3`, Theorem 1 and Sections 5–7) the ancilla pairs of
the teleported gates and the initial pairs are the outputs of preparation and unencoding towers,
which run under the same noise as the engine. This file proves the bound of Theorem 1 for towers
preparing any pair states `ρ c`: the law of the controller's final read-outs of the composite
(`SingleShotBlocks.Phys.Spec.towerLaw`) is within `ε` in total variation of the signed
pushforward `CSSInput.ppPush` of the phase-point coefficients of the tensor product of the pair
states along the shifted logical run of the read-outs (`Spec.pairLogicalOut`), and that signed
pushforward is a probability law.

The law of the composite is the mixture, over the samples of the joint noise, of the Born law of
the engine on the pair states conjugated by the residual errors of the towers
(`Spec.towerLaw_eq_physLawIn`). This mixture, the intermediate law `Spec.physLawIn`, is defined
for any pair states, prepared by the towers or not, and the bound holds for it directly. On a good
sample of positive weight whose tower errors stabilize the pair states, the Born law is the signed
pushforward (`Spec.bornLawI_circJ_eq_ppPush_of_good`), and the samples whose induced engine
sample is not good weigh at most `ε` (`SingleShotCSS.TeleTowerBound.teleChain_init`, with the
adversary's kernel pushed to the engine, `Spec.engKernel`).

## Main statements

* `SingleShotBlocks.Phys.Spec.sum_jointWeight_filter_engSample`: the weight of the samples whose
  induced engine sample has a property is the weight of the engine samples with that property
  under the pushed kernel.
* `SingleShotBlocks.Phys.Spec.tvDist_physLawIn_le`: the bound of the engine on arbitrary pair
  states, with the stabilizer condition required only on good samples of positive weight.
* `SingleShotBlocks.Phys.Spec.tvDist_towerLawIn_le`: the bound of the engine fed by towers
  preparing arbitrary pair states.
* `SingleShotBlocks.Phys.Spec.isProbDist_towerLaw`: the law of the read-outs of the composite is
  a probability law.
* `SingleShotBlocks.Phys.Spec.ppPush_cssRho_eq_born`: on the CSS states of the pair codes the
  signed pushforward is the logical Born law.
* `SingleShotBlocks.Phys.Spec.tvDist_towerLaw_le`: with the Steane towers of level `ℓ` of the
  CSS states of the pair codes, the law of the controller's final read-outs of the composite is
  within `ε` in total variation of the logical Born law, each final block measured in its basis
  `finalBasis`. On the CSS states the signed pushforward is the law of the logical run from a
  uniform logical point of the initial state (`CSSInput.ppPush_sigmaTensor_cssRho`).

**Scope restriction:** the composite is that of `FTQCLean.FT.HGPSingleShotTowerLaw`, with the
deviations from Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, listed there
(`docs/paper-gaps/gottesman_unencoding.tex`,
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`). In addition:

* Some conditions on the live blocks are hypotheses: the data block of every gate is live when
  the gate starts, and every read-out point is at the end, on a block live at the end and, in
  `Spec.tvDist_towerLaw_le`, live in the logical run.
* The initial blocks are prepared in pairs, by the codes of the initial pairs; in
  `Spec.tvDist_towerLaw_le` their logical state is the logical CSS state of the joint read-outs
  of the points of these codes (`initReadSpace`), which need not be a product over the blocks.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace SingleShotBlocks.Phys.Spec

open ComposableFT

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX]
  [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Q ⊕ Q)) (n : Fin (Nt + Ni) → ℕ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The weight of an event of the induced engine sample** (Gottesman `arXiv:1310.2984v3`, §7):
under the joint noise with the adversary's kernel `κP` on the cell faults, the weight of the
samples whose induced engine sample lies in an event `P` is the weight of `P` under the joint
noise with the kernel pushed to the engine (`Spec.engKernel`). -/
theorem sum_jointWeight_filter_engSample (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ)
    (P : JointSampleOf (steaneTowers X n) E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) → Prop)
    [DecidablePred P] :
    ∑ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault) with P (E.engSample X n ω),
        jointWeight w κP ω =
      ∑ ω with P ω, jointWeight w (E.engKernel X n κP) ω := by
  refine (Finset.sum_filter _ _).trans (Eq.trans ?_ (Finset.sum_filter _ _).symm)
  have e : ∀ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault),
      (if P (E.engSample X n ω) then jointWeight w κP ω else 0) = jointWeight w κP ω *
        (fun ω' : JointSampleOf (steaneTowers X n) E.Cells
          (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) =>
            if P ω' then (1 : ℝ) else 0) ((ω.1.1, (E.engChoice X n ω.1.1 ω.1.2.1, ω.1.2.2)), ω.2) :=
    fun ω => by
      rw [E.engSample_eq]
      dsimp only
      rw [mul_ite, mul_one, mul_zero]
  have e' : ∀ ω : JointSampleOf (steaneTowers X n) E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T),
      (if P ω then jointWeight w (E.engKernel X n κP) ω else 0) =
        jointWeight w (E.engKernel X n κP) ω * if P ω then 1 else 0 :=
    fun ω => by rw [mul_ite, mul_one, mul_zero]
  refine (sum_congr rfl fun ω _ => e ω).trans (Eq.trans ?_ (sum_congr rfl fun ω _ => e' ω).symm)
  exact sum_kernel_map w κP recWeight (fun Ψ x => (E.engChoice X n Ψ x.1, x.2))
    fun ω' : JointSampleOf (steaneTowers X n) E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) =>
        if P ω' then 1 else 0

end SingleShotBlocks.Phys.Spec

namespace SingleShotBlocks.Phys.Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The engine on arbitrary pair states is close to the signed logical law**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7). Let `X c` be preparations fit for a
tower, and let `ρ c` be any density matrices, which the towers need not prepare. Let the residual
subspaces `Sp k` of the ancilla pairs and `Sp0 j` of the initial pairs have halves of zero
syndrome and receive the `Z`-type input errors of the preparations (`h0`, `h00`), and let the
phase-point coefficients of every `ρ c` live on points with halves of zero syndrome (`hsupp`).
Let the fault-set law `w` be local stochastic of rate `p`, let the adversary's kernel `κP` choose
Pauli faults on the faulty locations from the fault set, and let the tower-and-extraction bound
`TeleTowerBound` hold with `ε < 1`. Suppose that on every sample of positive weight whose induced
engine sample is good (`SingleShotCSS.TeleInitGood`), the error of every tower `c` plus its
representative on the region of the tower stabilizes `ρ c` (`hfix`). Then the intermediate law
`Spec.physLawIn` on the states `ρ` is within `ε` in total variation of the signed pushforward of
the coefficients of the tensor product of the `ρ c` along the shifted logical run
`Spec.pairLogicalOut` of the read-outs at the points `fin`. Each final read-out is reduced to the
component of the final basis of its block, and this signed pushforward is a probability law. The
read-out `rdx.prod rdz` vanishes on the stabilizers and sees the links as `lk` and gate `j` as
`M j`. -/
theorem tvDist_physLawIn_le {s K' Vd ℓ : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd) (hε : ε < 1)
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
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZE l) ≤ K')
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (hΓ0 : ∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γ k v = 0)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → (rdx.prod rdz) (Γ j v) = M j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    (X : Fin (Nt + Ni) → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hX : ∀ c, (X c).IsTowerPrep)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρ : ∀ c, MTower.IsDensity (ρ c))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (h0 : ∀ k, ∀ v : Symp (X (Fin.castAdd Ni k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.castAdd Ni k)).out
        ((X (Fin.castAdd Ni k)).circ.frag.outFrame v 0)) ∈ Sp k)
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (h00 : ∀ j, ∀ v : Symp (X (Fin.natAdd Nt j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.natAdd Nt j)).out
        ((X (Fin.natAdd Nt j)).circ.frag.outFrame v 0)) ∈ Sp0 j)
    (hsupp : ∀ c x z, ppCoef (ρ c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0)
    (w : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1)
    (hfix : ∀ ω : JointSampleOf (steaneTowers X fun _ => ℓ) E.Cells (E.Cells → Fault),
      jointWeight w κP ω ≠ 0 → TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX)
        (stagger E.slot E.τZ) decS decS₁ Γ E.effXE E.effZE X (fun _ => ℓ) Sp Sp0 E.init₁ E.init₂
        (E.engSample X _ ω) → ∀ c, pairSymp.symm (towerAnc X (fun _ => ℓ) ω c +
          supportedRep (Fin.append Sp Sp0 c) (towerAnc X (fun _ => ℓ) ω c)
            (pairRegion (towerReg X (fun _ => ℓ) ω c))) ∈ stateStab (ρ c)) :
    IsProbDist (ppPush (sigmaTensor ρ) fun x z => fun m : fin =>
        LogicalCSS.selPair (E.finalBasis m.1.2)
          (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.1.2)) ∧
      tvDist (E.physLawIn X (fun _ => ℓ) (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin) ρ w κP)
        (ppPush (sigmaTensor ρ) fun x z => fun m : fin =>
          LogicalCSS.selPair (E.finalBasis m.1.2)
            (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.1.2)) ≤ ε := by
  have hSpA : ∀ c, ∀ v ∈ Fin.append Sp Sp0 c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := by
    intro c
    induction c using Fin.addCases with
    | left k => rw [Fin.append_left]; exact hSp k
    | right j => rw [Fin.append_right]; exact hSp0 j
  have bound := h.teleChain_init hVd E.chain E.init_le fin (stagger E.slot E.τX)
    (stagger E.slot E.τZ) decS hdecS decS₁ hdecS₁ _ E.effXE E.effZE hsX hsZ hKX hKZ Γ hΓS X hX
    Sp hSp h0 E.init₁ E.init₂ E.init_ne Sp0 hSp0 h00 w hw (E.engKernel X _ κP)
    (E.engKernel_nonneg _ _ hκ0) (E.sum_engKernel _ _ hκ0 hκ1)
  rw [← E.sum_jointWeight_filter_engSample X _ w κP] at bound
  have hz : ∀ {α : Type} [Fintype α] (f : α → ℝ) (g : α → Prop)
      [DecidablePred fun a => ¬(f a ≠ 0 ∧ g a)] [DecidablePred fun a => ¬g a],
      ∑ a with ¬(f a ≠ 0 ∧ g a), f a = ∑ a with ¬g a, f a := fun f g _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : f a = 0 <;> simp [h]
  exact tvDist_mixture_le_of_exists_good ⟨jointWeight_nonneg hw hκ0, sum_jointWeight hw hκ1⟩
    (fun ω => E.isProbDist_physLawIn_inner X _ _ ρ hρ ω.1.1 ω.1.2.2 ω.2 _)
    (fun ω => jointWeight w κP ω ≠ 0 ∧ TeleInitGood H E.chain E.init_le fin
      (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ Γ E.effXE E.effZE X (fun _ => ℓ)
      Sp Sp0 E.init₁ E.init₂ (E.engSample X _ ω))
    (fun ω hg => E.bornLawI_circJ_eq_ppPush_of_good hHX hHZ hd hL hc decS decS₁ Γ hΓS hΓ0 rdx
      rdz hrd hrdX hrdZ lk hlk M hM fin hfinL X _ Sp Sp0 hSpA ω hg.2 ρ (hfix ω hg.1 hg.2) hsupp)
    ((hz _ _).le.trans bound) hε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The engine fed by towers preparing arbitrary pair states is close to the signed logical
law** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7). Every pair `c` of the engine is the
output of a faulted Steane tower of level `ℓ` (`steaneUnenc.lev`) on a preparation `X c` fit for
a tower that prepares the density matrix `ρ c`. Let the residual subspaces `Sp k` of the ancilla
pairs and `Sp0 j` of the initial pairs have halves of zero syndrome, receive the `Z`-type input
errors of the preparations (`h0`, `h00`), and fix the pair states (`hfix`), and let the
phase-point coefficients of every `ρ c` live on points with halves of zero syndrome (`hsupp`).
Under the joint noise of the towers, the engine cells and the read-out cells, with a fault-set law
`w` local stochastic of rate `p` and an adversary's kernel `κP` choosing Pauli faults on the
faulty locations from the fault set, and under the tower-and-extraction bound `TeleTowerBound`
with `ε < 1`, the law of the controller's final read-outs at the points `fin` (`Spec.towerLaw`)
is within `ε` in total variation of the signed pushforward of the coefficients of the tensor
product of the `ρ c` along the shifted logical run `Spec.pairLogicalOut` of the read-outs, each
final read-out reduced to the component of the final basis of its block; this signed pushforward
is a probability law. The read-out `rdx.prod rdz` vanishes on the stabilizers and sees the links
as `lk` and gate `j` as `M j`. The law of the composite is the intermediate law on the states
`ρ` (`Spec.towerLaw_eq_physLawIn`), to which `Spec.tvDist_physLawIn_le` applies. -/
theorem tvDist_towerLawIn_le {s K' Vd ℓ : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd) (hε : ε < 1)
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
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZE l) ≤ K')
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (hΓ0 : ∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γ k v = 0)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → (rdx.prod rdz) (Γ j v) = M j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    (X : Fin (Nt + Ni) → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hX : ∀ c, (X c).IsTowerPrep)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρ : ∀ c, MTower.IsDensity (ρ c)) (hprep : ∀ c, (X c).Prepares 0 (ρ c))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (h0 : ∀ k, ∀ v : Symp (X (Fin.castAdd Ni k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.castAdd Ni k)).out
        ((X (Fin.castAdd Ni k)).circ.frag.outFrame v 0)) ∈ Sp k)
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (h00 : ∀ j, ∀ v : Symp (X (Fin.natAdd Nt j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.natAdd Nt j)).out
        ((X (Fin.natAdd Nt j)).circ.frag.outFrame v 0)) ∈ Sp0 j)
    (hfix : ∀ c, ∀ v ∈ Fin.append Sp Sp0 c, pairSymp.symm v ∈ stateStab (ρ c))
    (hsupp : ∀ c x z, ppCoef (ρ c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0)
    (w : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    IsProbDist (ppPush (sigmaTensor ρ) fun x z => fun m : fin =>
        LogicalCSS.selPair (E.finalBasis m.1.2)
          (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.1.2)) ∧
      tvDist (E.towerLaw X (fun _ => ℓ) (E.ctrl decS decS₁ Γ (rdx.prod rdz) fin) w κP)
        (ppPush (sigmaTensor ρ) fun x z => fun m : fin =>
          LogicalCSS.selPair (E.finalBasis m.1.2)
            (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.1.2)) ≤ ε := by
  have hprepL : ∀ c, (steaneUnenc.lev (X c) ℓ).Prepares
      (steaneUnenc.frLev (X c) decTrX decTrZ ℓ) (ρ c) := fun c =>
    steane_prepares_lev (hX c).wellFormed (hX c).out_mem (hX c).not_isMeas (hprep c) ℓ
  rw [E.towerLaw_eq_physLawIn X (fun _ => ℓ) _ ρ hprepL]
  exact E.tvDist_physLawIn_le h hVd hε hHX hHZ hd hL hc decS hdecS decS₁ hdecS₁ hsX hsZ hKX hKZ Γ
    hΓS hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL X hX ρ hρ Sp hSp h0 Sp0 hSp0 h00 hsupp w
    hw κP hκ0 hκ1 fun _ _ hg c => hfix c _ (hg.1 c)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The law of the controller's read-outs of the composite is a probability law** when every
pair is the output of a Steane tower of level `ℓ` on a preparation fit for a tower that prepares
a density matrix, under a fault-set law local stochastic of some rate and a kernel of probability
laws. -/
theorem isProbDist_towerLaw {ℓ : ℕ} {p : ℝ} {Out : Type} [DecidableEq Out] [Fintype Out]
    (rdo : (E.Lab → Bool) → Out) (X : Fin (Nt + Ni) → OutCirc Unit (Qb κ ι ⊕ Qb κ ι))
    (hX : ∀ c, (X c).IsTowerPrep)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρ : ∀ c, MTower.IsDensity (ρ c)) (hprep : ∀ c, (X c).Prepares 0 (ρ c))
    {w : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) → ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κP : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X fun _ => ℓ) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    IsProbDist (E.towerLaw X (fun _ => ℓ) rdo w κP) := by
  rw [E.towerLaw_eq_physLawIn X (fun _ => ℓ) _ ρ fun c =>
    steane_prepares_lev (hX c).wellFormed (hX c).out_mem (hX c).not_isMeas (hprep c) ℓ]
  exact isProbDist_mixture ⟨jointWeight_nonneg hw hκ0, sum_jointWeight hw hκ1⟩ fun ω =>
    E.isProbDist_physLawIn_inner _ _ _ _ hρ _ _ _ _

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **On the CSS states of the pair codes the signed pushforward is the logical Born law**
(Gottesman `arXiv:1310.2984v3`, §§5–7): when the codes of the ancilla pairs are those of the
logical CSS gates `G k` and the codes of the initial pairs are `V0 j`, the signed pushforward
`CSSInput.ppPush` of the coefficients of the tensor product of the CSS states of the pair codes
along the shifted logical run of the read-outs, with the Pauli frames of the gates and the actions
`Mx j`, `Mz j` of the gates on the two read-outs, is the Born law of the logical circuit
`logicalCirc false Mx Nt` on the logical CSS state of the read-outs of the initial pairs
(`initReadSpace`), measured block by block in the bases `E.finalBasis` (`LogicalCSS.mixedAmp`),
and that Born law is a probability law. The coefficients of the tensor product of the CSS states
are uniform on the phase-space points chosen pair by pair (`CSSInput.ppPush_sigmaTensor_cssRho`);
on the ancilla pairs the pair relation of the gate holds, so the shifted logical run is the
logical run, whose initial joint read-outs are uniform on the logical subspace of the initial
state (`initReadSpace_prod_le_jointSpace`, `exists_mem_initReadSpace_prod_eq`), and the identity
is `TeleChain.logicalLaw_eq_born`. -/
theorem ppPush_cssRho_eq_born (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hc : E.PairSynFree) (G : Fin Nt → HGPCSSGate H)
    (hA : ∀ k, E.code (Fin.castAdd Ni k) = (G k).anc)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrdx : ∀ s ∈ hgpSympStab H, rdx s = 0) (hrdz : ∀ s ∈ hgpSympStab H, rdz s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0)
    (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, β x y = 0) → y = 0)
    (hβ : ∀ u v, hgpSympCheck H *ᵥ u = 0 → hgpSympCheck H *ᵥ v = 0 →
      β (rdx u) (rdz v) = Symp.x u ⬝ᵥ Symp.z v)
    (hsurj : ∀ y, ∃ v, hgpSympCheck H *ᵥ v = 0 ∧ Symp.x v = 0 ∧ rdz v = y)
    (Mx : Fin Nt → X0 ≃ₗ[F2] X0) (Mz : Fin Nt → Y0 ≃ₗ[F2] Y0)
    (hadj : ∀ j x z, β (Mx j x) (Mz j z) = β x z)
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (hV0 : ∀ j, E.code (Fin.natAdd Nt j) = V0 j)
    (fin : Finset (Fin (T + 1) × Fin B))
    (hocc : ∀ m ∈ fin, E.chain.occRun (TeleChain.initOcc E.init₁ E.init₂) Nt m.2 = 1) :
    IsProbDist (pushforward (fun y : Fin B → X0 × Y0 => fun m : fin => y m.1.2)
      fun y => ‖LogicalCSS.mixedAmp β E.finalBasis
        (LogicalCSS.permVec (E.chain.logicalCirc false Mx Nt)
          (LogicalCSS.cssVec (initReadSpace rdx E.init₁ E.init₂ V0))) y‖ ^ 2) ∧
    ppPush (sigmaTensor fun c => CSSInput.cssRho (E.code c)) (fun x z => fun m : fin =>
      LogicalCSS.selPair (E.finalBasis m.1.2)
        (E.pairLogicalOut (fun k => (G k).frame) (rdx.prod rdz) TeleChain.linkXZ
          (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap) (bitPairVec x z) m.1.2)) =
      pushforward (fun y : Fin B → X0 × Y0 => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.mixedAmp β E.finalBasis
          (LogicalCSS.permVec (E.chain.logicalCirc false Mx Nt)
            (LogicalCSS.cssVec (initReadSpace rdx E.init₁ E.init₂ V0))) y‖ ^ 2 := by
  have hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0 := fun s hs =>
    Prod.ext (hrdx s hs) (hrdz s hs)
  have hphase : ∀ c x z, ppCoef (CSSInput.cssRho (E.code c)) x z ≠ 0 →
      Symp.mk (toF x) (toF z) ∈ BlockCSS.cssPhase (E.code c) := by
    intro c x z hxz
    rw [ppCoef_cssRho] at hxz
    split_ifs at hxz with h
    · exact BlockCSS.mem_cssPhase.2 ⟨by rw [Symp.x_mk]; exact h.1, by rw [Symp.z_mk]; exact h.2⟩
    · exact absurd rfl hxz
  -- the logical law of the initial state
  set Mp : Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0 :=
    fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap with hMp
  set sel : (fin → X0 × Y0) → fin → X0 × Y0 :=
    fun q m => LogicalCSS.selPair (E.finalBasis m.1.2) (q m) with hsel
  let gR : (Fin B → X0 × Y0) →+ (fin → X0 × Y0) := AddMonoidHom.mk'
    (fun p m => E.chain.logicalRun TeleChain.linkXZ Mp p Nt m.1.2)
    fun p q => funext fun m => E.chain.blockRun_add _ _ _ TeleChain.linkXZ_add p q _ _ _
      (fun k F G => by simp [map_add]) Nt m.1.2
  set J := initReadSpace (rdx.prod rdz) E.init₁ E.init₂ V0 with hJ_def
  let Sf : Submodule F2 (Symp (Qb κ ι) F2) := LinearMap.ker (hgpSympCheck H).mulVecLin
  have hβ' : ∀ u ∈ Sf, ∀ v ∈ Sf, β (rdx u) (rdz v) = Symp.x u ⬝ᵥ Symp.z v :=
    fun u hu v hv => hβ u v (LinearMap.mem_ker.1 hu) (LinearMap.mem_ker.1 hv)
  have hVf : ∀ j, ∀ q ∈ BlockCSS.cssPhase (V0 j), halfL q ∈ Sf ∧ halfR q ∈ Sf := by
    intro j q hq
    have hq' : q ∈ BlockCSS.cssPhase (E.code (Fin.natAdd Nt j)) := by
      rw [hV0 j]
      exact hq
    obtain ⟨h1, h2⟩ := E.hgpSympCheck_half_of_pairSynFree hHX hHZ hc _ hq'
    exact ⟨LinearMap.mem_ker.2 h1, LinearMap.mem_ker.2 h2⟩
  have hJ := initReadSpace_prod_le_jointSpace rdx rdz β Sf hβ' E.init_inj V0 hVf
  have hJD : ∀ q ∈ LogicalCSS.jointSpace β (initReadSpace rdx E.init₁ E.init₂ V0),
      ∃ q' ∈ J, gR q = gR q' := by
    intro q hq
    obtain ⟨q', hq', hqq⟩ := exists_mem_initReadSpace_prod_eq rdx rdz β Sf hβ' E.init_inj V0 hVf
      hrdX (fun y => by
        obtain ⟨v, hv, hvx, hvy⟩ := hsurj y
        exact ⟨v, LinearMap.mem_ker.2 hv, hvx, hvy⟩) hq
    refine ⟨q', hq', funext fun m => ?_⟩
    have h0 := E.chain.logicalRun_eq_zero_of_occRun TeleChain.linkXZ
      TeleChain.linkXZ_eq_zero_of_live Mp (F0 := TeleChain.initOcc E.init₁ E.init₂)
      (x0 := q - q') (fun i hi => by
        unfold TeleChain.initOcc at hi
        split_ifs at hi with hi'
        · rw [Pi.sub_apply, hqq i hi', sub_self]
        · exact absurd hi (by decide)) Nt m.1.2 (hocc m.1 m.2)
    let out : Fin Nt → (Fin B → X0 × Y0) → X0 × Y0 := fun j x => Mp j (x (E.chain.gate j).data)
    have hadd := E.chain.blockRun_add _ _ _ TeleChain.linkXZ_add q' (q - q') out out out
      (fun k F G => by simp only [out, Pi.add_apply, map_add]) Nt m.1.2
    rw [add_sub_cancel] at hadd
    simp only [gR, AddMonoidHom.mk'_apply, TeleChain.logicalRun]
    rw [hadd]
    simp only [TeleChain.logicalRun] at h0
    rw [h0, add_zero]
  have hJS := LogicalCSS.pushforward_unifOn_eq_of_le gR hJ hJD
  have hlog : pushforward (fun y : Fin B → X0 × Y0 => fun m : fin => y m.1.2)
      (fun y => ‖LogicalCSS.mixedAmp β E.finalBasis
        (LogicalCSS.permVec (E.chain.logicalCirc false Mx Nt)
          (LogicalCSS.cssVec (initReadSpace rdx E.init₁ E.init₂ V0))) y‖ ^ 2) =
      pushforward (sel ∘ gR) (LogicalCSS.unifOn J) := by
    rw [← E.chain.logicalLaw_eq_born β hl hr Mx Mz hadj _ E.finalBasis fin
      fun m hm => E.chain.liveRun_of_occRun (hocc m hm), pushforward_comp, hJS,
      ← pushforward_comp]
    rfl
  -- the signed pushforward of the CSS states is the logical law
  have hν : ppPush (sigmaTensor fun c => CSSInput.cssRho (E.code c)) (fun x z => fun m : fin =>
      LogicalCSS.selPair (E.finalBasis m.1.2)
        (E.pairLogicalOut (fun k => (G k).frame) (rdx.prod rdz) TeleChain.linkXZ Mp
          (bitPairVec x z) m.1.2)) =
      pushforward (sel ∘ gR) (LogicalCSS.unifOn J) := by
    let L : (Fin (Nt + Ni) → Symp (Qb κ ι ⊕ Qb κ ι) F2) →ₗ[F2] (Fin B → X0 × Y0) :=
      initReadMap (rdx.prod rdz) E.init₁ E.init₂ ∘ₗ
        LinearMap.pi fun j => LinearMap.proj (Fin.natAdd Nt j)
    rw [ppPush_congr_support (g' := fun x z => (sel ∘ gR) fun i => (rdx.prod rdz)
      (initErr E.init₁ E.init₂ (fun j => bitPairVec x z (Fin.natAdd Nt j)) i))]
    · rw [ppPush_sigmaTensor_cssRho]
      have hL : (fun p : Fin (Nt + Ni) → Symp (Qb κ ι ⊕ Qb κ ι) F2 =>
          (sel ∘ gR) fun i => (rdx.prod rdz) (initErr E.init₁ E.init₂ (fun j =>
            bitPairVec (fun q => ofF (Symp.x (p q.1)) q.2) (fun q => ofF (Symp.z (p q.1)) q.2)
              (Fin.natAdd Nt j)) i)) = (sel ∘ gR) ∘ ⇑L := by
        funext p
        simp only [Function.comp_apply, bitPairVec_ofF, initErr, fstBlock_pairSymp_eq_halfL,
          sndBlock_pairSymp_eq_halfR, L, LinearMap.comp_apply]
        congr 2
        funext i
        rw [initReadMap_apply]
        rfl
      have hproj : (Submodule.pi Set.univ fun c => BlockCSS.cssPhase (E.code c)).map
          (LinearMap.pi fun j => LinearMap.proj (Fin.natAdd Nt j)) =
            Submodule.pi Set.univ fun j => BlockCSS.cssPhase (V0 j) := by
        ext y
        simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, true_implies]
        constructor
        · rintro ⟨p, hp, rfl⟩ j
          rw [← hV0 j]
          exact hp _
        · intro hy
          refine ⟨Fin.append 0 y, fun c => ?_, funext fun j => ?_⟩
          · induction c using Fin.addCases with
            | left k => rw [Fin.append_left]; exact Submodule.zero_mem _
            | right j => rw [Fin.append_right, hV0 j]; exact hy j
          · simp only [LinearMap.pi_apply, LinearMap.proj_apply, Fin.append_right]
      rw [hL, pushforward_comp, LogicalCSS.pushforward_unifOn, Submodule.map_comp, hproj]
      rfl
    · intro x z hxz
      rw [ppCoef_sigmaTensor] at hxz
      have hk : ∀ c, Symp.mk (toF fun o => x ⟨c, o⟩) (toF fun o => z ⟨c, o⟩) ∈
          BlockCSS.cssPhase (E.code c) := fun c =>
        hphase c _ _ (Finset.prod_ne_zero_iff.1 hxz c (mem_univ c))
      have hsh : ∀ k, (rdx.prod rdz) ((G k).frame (fstBlock (bitPairVec x z (Fin.castAdd Ni k))) +
          sndBlock (bitPairVec x z (Fin.castAdd Ni k))) = 0 := fun k => by
        refine hrd _ ?_
        rw [bitPairVec, fstBlock_pairSymp_eq_halfL, sndBlock_pairSymp_eq_halfR]
        have hm := hk (Fin.castAdd Ni k)
        rw [hA k] at hm
        exact (G k).frame_halfL_add_halfR_mem hm
      funext m
      simp only [pairLogicalOut, TeleChain.pairLogicalRun, hsh, zero_add]
      rfl
  rw [hlog]
  exact ⟨isProbDist_pushforward _ (LogicalCSS.isProbDist_unifOn _), hν⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The engine fed by the towers is close to the logical Born law** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7). Every pair of the engine is the output of a faulted
Steane tower of level `ℓ` (`steaneUnenc.lev`) on the preparation of the CSS state of its pair
code: the ancilla codes of the gates `G` and the codes `V0` of the initial pairs. Under the joint
noise of these towers, the engine cells and the read-out cells, with a fault-set law `w` local
stochastic of rate `p` and an adversary's kernel `κP` choosing Pauli faults on the faulty
locations from the fault set, the law of the controller's final read-outs at the points `fin`,
each block `i` measured in the basis `E.finalBasis i` and read by `rdz` (its `Z` part) after an
`X` measurement and by `rdx` (its `X` part) after a `Z` measurement, with the Pauli frames of the
towers read from their records (`Spec.towerLaw`), is within `ε` in total variation of the Born law
of the logical circuit `logicalCirc false Mx Nt` on the logical CSS state of the logical subspace
of the initial state (the read-outs by `rdx` of the points of the CSS states of the initial pair
codes `V0 j` placed on their blocks, `initReadSpace`), measured block by block in the bases
`E.finalBasis` (`LogicalCSS.mixedAmp`). The hypotheses are the tower-and-extraction bound
`TeleTowerBound` over the `Nt + Ni` towers; the liveness of the data block of every gate when the
gate starts (`Spec.DataLive`) and of both blocks of every link in its round (`Spec.LinkLive`);
the read-out blocks occupied at the end from the blocks of the initial pairs (`hocc`); read-outs
vanishing on the stabilizers and on the other part, with logical outcomes paired by a
nondegenerate pairing `β` that is the dot product of the `X` and `Z` parts of syndrome-free
points (`hβ`), every `Z` value read from a syndrome-free point without `X` part (`hsurj`); and
gate actions `Mx j`, `Mz j` on the two read-outs adjoint to each other's inverses (`hadj`).

This is `Spec.tvDist_towerLawIn_le` for the CSS states of the pair codes, with the residual
subspaces the phase-space points of the pair codes, which fix the CSS states
(`CSSInput.mem_stateStab_cssRho`). The coefficients of the tensor product of the CSS states are
uniform on the phase-space points chosen pair by pair (`CSSInput.ppPush_sigmaTensor_cssRho`); on
the ancilla pairs the pair relation of the gate holds, so the shifted logical run is the logical
run, whose initial joint read-outs are uniform on the logical subspace of the initial state, and
the bound follows from `TeleChain.logicalLaw_eq_born` with the joint read-outs of the initial
state (`initReadSpace_prod_le_jointSpace`, `exists_mem_initReadSpace_prod_eq`). For `ε ≥ 1` both
laws are probability laws. -/
theorem tvDist_towerLaw_le {s K' Vd ℓ : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd)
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
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZE l) ≤ K')
    (G : Fin Nt → HGPCSSGate H) (hA : ∀ k, E.code (Fin.castAdd Ni k) = (G k).anc)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrdx : ∀ s ∈ hgpSympStab H, rdx s = 0) (hrdz : ∀ s ∈ hgpSympStab H, rdz s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (β : X0 →ₗ[F2] Y0 →ₗ[F2] F2) (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, β x y = 0) → y = 0)
    (hβ : ∀ u v, hgpSympCheck H *ᵥ u = 0 → hgpSympCheck H *ᵥ v = 0 →
      β (rdx u) (rdz v) = Symp.x u ⬝ᵥ Symp.z v)
    (hsurj : ∀ y, ∃ v, hgpSympCheck H *ᵥ v = 0 ∧ Symp.x v = 0 ∧ rdz v = y)
    (Mx : Fin Nt → X0 ≃ₗ[F2] X0) (Mz : Fin Nt → Y0 ≃ₗ[F2] Y0)
    (hadj : ∀ j x z, β (Mx j x) (Mz j z) = β x z)
    (hMx : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rdx ((G j).frame v) = Mx j (rdx v))
    (hMz : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rdz ((G j).frame v) = Mz j (rdz v))
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (hV0 : ∀ j, E.code (Fin.natAdd Nt j) = V0 j)
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    (hocc : ∀ m ∈ fin, E.chain.occRun (TeleChain.initOcc E.init₁ E.init₂) Nt m.2 = 1)
    (w : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers
        (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    tvDist
      (E.towerLaw (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) (fun _ => ℓ)
        (E.ctrl decS decS₁ (fun k => (G k).frame) (rdx.prod rdz) fin) w κP)
      (pushforward (fun y : Fin B → X0 × Y0 => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.mixedAmp β E.finalBasis
          (LogicalCSS.permVec (E.chain.logicalCirc false Mx Nt)
            (LogicalCSS.cssVec (initReadSpace rdx E.init₁ E.init₂ V0))) y‖ ^ 2) ≤ ε := by
  have hcode : ∀ c, E.code c = Fin.append (fun k => (G k).anc) V0 c := fun c => by
    induction c using Fin.addCases with
    | left k => rw [hA k, Fin.append_left]
    | right j => rw [hV0 j, Fin.append_right]
  have hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0 := fun s hs =>
    Prod.ext (hrdx s hs) (hrdz s hs)
  have hprep : ∀ c, (steaneUnenc.lev (cssState (Fin.append (fun k => (G k).anc) V0 c)) ℓ).Prepares
      (steaneUnenc.frLev (cssState (Fin.append (fun k => (G k).anc) V0 c)) decTrX decTrZ ℓ)
      (CSSInput.cssRho (E.code c)) := fun c => by
    rw [hcode c]
    exact Steane.steane_cssState_prepares_lev _ ℓ
  -- the residual subspaces: the phase-space points of the pair codes
  set Spc : Fin (Nt + Ni) → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :=
    fun c => (BlockCSS.cssPhase (E.code c)).map pairSymp.toLinearMap with hSpc_def
  have hSpc : ∀ c, ∀ v ∈ Spc c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := by
    rintro c _ ⟨q, hq, rfl⟩
    rw [LinearEquiv.coe_coe, fstBlock_pairSymp_eq_halfL, sndBlock_pairSymp_eq_halfR]
    exact E.hgpSympCheck_half_of_pairSynFree hHX hHZ hc c hq
  have h0c : ∀ c, ∀ v : Symp (cssState (Fin.append (fun k => (G k).anc) V0 c)).circ.Q F2,
      Symp.x v = 0 → pairSymp (Symp.comap (cssState (Fin.append (fun k => (G k).anc) V0 c)).out
        ((cssState (Fin.append (fun k => (G k).anc) V0 c)).circ.frag.outFrame v 0)) ∈ Spc c := by
    intro c v hv
    have hm : Symp.comap (cssState (Fin.append (fun k => (G k).anc) V0 c)).out
        ((cssState (Fin.append (fun k => (G k).anc) V0 c)).circ.frag.outFrame v 0) ∈
          BlockCSS.cssPhase (E.code c) := by
      rw [hcode c]
      exact cssState_mem _ v hv
    exact Submodule.mem_map.2 ⟨_, hm, rfl⟩
  have hfix : ∀ c, ∀ v ∈ Fin.append (fun k => Spc (Fin.castAdd Ni k))
      (fun j => Spc (Fin.natAdd Nt j)) c, pairSymp.symm v ∈ stateStab (CSSInput.cssRho (E.code c))
      := by
    rw [Fin.append_castAdd_natAdd]
    rintro c _ ⟨q, hq, rfl⟩
    rw [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact mem_stateStab_cssRho hq
  have hphase : ∀ c x z, ppCoef (CSSInput.cssRho (E.code c)) x z ≠ 0 →
      Symp.mk (toF x) (toF z) ∈ BlockCSS.cssPhase (E.code c) := by
    intro c x z hxz
    rw [ppCoef_cssRho] at hxz
    split_ifs at hxz with h
    · exact BlockCSS.mem_cssPhase.2 ⟨by rw [Symp.x_mk]; exact h.1, by rw [Symp.z_mk]; exact h.2⟩
    · exact absurd rfl hxz
  have hsupp : ∀ c x z, ppCoef (CSSInput.cssRho (E.code c)) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 := by
    intro c x z hxz
    rw [fstBlock_pairSymp_eq_halfL, sndBlock_pairSymp_eq_halfR]
    exact E.hgpSympCheck_half_of_pairSynFree hHX hHZ hc c (hphase c x z hxz)
  obtain ⟨hP, hν⟩ := E.ppPush_cssRho_eq_born hHX hHZ hc G hA rdx rdz hrdx hrdz hrdX β hl hr hβ hsurj
    Mx Mz hadj V0 hV0 fin hocc
  by_cases hε : ε < 1
  · rw [← hν]
    exact (E.tvDist_towerLawIn_le h hVd hε hHX hHZ hd hL hc decS hdecS decS₁ hdecS₁ hsX hsZ hKX
      hKZ (fun k => (G k).frame) (fun k => (G k).frame_mem_hgpSympStab)
      (fun k => (G k).hgpSympCheck_frame) rdx rdz hrd hrdX hrdZ TeleChain.linkXZ
      (TeleChain.prod_linkSymp rdx rdz hrdX hrdZ)
      (fun j => (Mx j).toLinearMap.prodMap (Mz j).toLinearMap)
      (fun j v hv => Prod.ext (hMx j v hv) (hMz j v hv)) fin hfinL _
      (fun c => cssState_isTowerPrep _) (fun c => CSSInput.cssRho (E.code c))
      (fun c => isDensity_cssRho _) (fun c => by rw [hcode c]; exact cssState_prepares _)
      (fun k => Spc (Fin.castAdd Ni k)) (fun k => hSpc _) (fun k => h0c _)
      (fun j => Spc (Fin.natAdd Nt j)) (fun j => hSpc _) (fun j => h0c _) hfix hsupp w hw κP hκ0
      hκ1).2
  · exact (tvDist_le_one (E.isProbDist_towerLaw _ _ (fun c => cssState_isTowerPrep _)
      (fun c => CSSInput.cssRho (E.code c)) (fun c => isDensity_cssRho _)
      (fun c => by rw [hcode c]; exact cssState_prepares _) hw hκ0 hκ1) hP).trans (not_lt.1 hε)

end SingleShotBlocks.Phys.Spec
