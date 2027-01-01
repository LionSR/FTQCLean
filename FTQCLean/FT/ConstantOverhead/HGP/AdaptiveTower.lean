/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.AdaptiveRead
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Menu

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
`pick b c` that prepares it. The adversary's kernel sees the fault path and the ideal records of
the towers; it chooses the faults of the towers and a causal strategy of the cell faults
(`Spec.Strategy`), which chooses the fault at a counted location from the outcomes of the engine
measured in strictly earlier rounds, and sees neither the outcomes of the same or later rounds nor
the quantum state. It is an intermediate law, not the law of a composite physical circuit: the
towers enter only through their residual errors. With fixed cell faults, through the kernel
`Spec.constKernel`, it is the mixture with these faults on every record
(`Spec.physAdaptLawM_constKernel`). With `N = Nt + Ni` and the identity pick in every branch it
is, by definition, the law `Spec.physAdaptLawG`.

On a sample good for every branch and every choice of the cell faults, the law at the read-outs
`o` is the logical law of the branch `χ o` (`Spec.adaptLawG_menu_eq_ppPush_of_good`): this is
`Spec.adaptLawG_eq_ppPush_of_good` applied to the sample pulled to the towers of the branch
`χ o`. When at most `Vd` menu towers are assigned to each slot, one failure event of the tower
bound covers all branches (`SingleShotCSS.TeleTowerBound.teleChain_menu`), and all choices of the
cell faults at once (`Spec.sum_exists_cellFault_not_good_le`): the event that some cell faults
spoil some branch has small weight, so every strategy of the cell faults is covered. If the
residual errors of a set of towers are supported in their bad regions outside an event of weight
at most `δ`, the mixture is within `ε + δ` of the logical law (`Spec.tvDist_physAdaptLawM_le`).

## Main results

* `SingleShotBlocks.Phys.Spec.engSample_pull`: the induced engine sample commutes with reading a
  sample on a subfamily of the towers.
* `SingleShotCSS.TeleTowerBound.teleChain_menu_exists`: the samples on which some engine errors
  spoil some branch of a run fed by a menu weigh at most `ε`, for an adversary with values in any
  finite type.
* `SingleShotBlocks.Phys.Spec.sum_exists_cellFault_not_good_le`: the samples on which some cell
  faults spoil some branch weigh at most `ε`.
* `SingleShotBlocks.Phys.Spec.physAdaptLawM`: the intermediate law with adaptively chosen
  branches fed by a menu of towers, under a causal strategy of the cell faults.
* `SingleShotBlocks.Phys.Spec.physAdaptLawM_constKernel`: with fixed cell faults, the mixture with
  these faults on every record.
* `SingleShotBlocks.Phys.Spec.isProbDist_physAdaptLawM`: it is a probability law when the law
  with adaptively chosen branches is normalized on every sample.
* `SingleShotBlocks.Phys.Spec.tvDist_physAdaptLawM_le`: the bound of the engine with adaptively
  chosen branches and towers, for every causal strategy of the cell faults.
* `SingleShotBlocks.Phys.Spec.physAdaptLawG`, `SingleShotBlocks.Phys.Spec.tvDist_physAdaptLawG_le`:
  the law and its bound when the menu is the family of towers of the pair slots, the pair of slot
  `c` prepared by tower `c` in every branch.
* `SingleShotBlocks.Phys.Spec.tvDist_physAdaptLawIn_le`: for final bases chosen by a causal rule
  `χ` on the controller's final read-outs and fixed cell faults chosen by a kernel that sees only
  the fault path, the mixture `Spec.physAdaptLawIn` is within `ε` in
  total variation of the law whose probability of the read-outs `o` is the signed pushforward of
  the coefficients of the pair states along the shifted logical run, each final read-out reduced
  to the component of the basis `χ o` of its block. The bound with the fixed final bases
  (`Spec.tvDist_physLawIn_le`, in `FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.Input`) is the case of
  the constant rule.

**Scope restriction:** as in `FTQCLean/FT/ConstantOverhead/HGP/AdaptiveRead.lean`
(`docs/paper-gaps/gottesman_unencoding.tex`,
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`). The noise acts on the locations of every
tower of the menu, those not run in the chosen branch included; choosing a branch, and with it the
towers, takes no time step and no location, and the normalization of the law with adaptively
chosen branches on the samples of positive weight is a hypothesis.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace ConstantOverheadJointNoise

/-- **Reading a sample on all the towers, in their order, gives the sample back.** -/
theorem JointSampleOf.pull_refl {N : ℕ} {Out : Type} {Y : Fin N → Circ Out} {α C : Type*}
    (ω : JointSampleOf Y α C) : ω.pull (Function.Embedding.refl _) = ω := by
  obtain ⟨⟨P, a, t⟩, r⟩ := ω
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  ext x
  exact (Finset.mem_preimage (hf := (pullLoc_injective _).injOn)).trans
    (by rcases x with x | ⟨k, l⟩ <;> rfl)

end ConstantOverheadJointNoise

namespace ComposableFT

/-- **A mixture equal to a law on its good components, with the components of positive weight
normalized**: as `ComposableFT.tvDist_mixture_le_of_exists_good`, with the components `μ f` only
of positive weight `w f` assumed to be probability laws and to equal `ν` when good. -/
theorem tvDist_mixture_le_of_exists_good_of_ne_zero {ι α : Type*} [Fintype ι] [Fintype α]
    {w : ι → ℝ} (hw : IsProbDist w) {μ : ι → α → ℝ} (hμ : ∀ f, w f ≠ 0 → IsProbDist (μ f))
    {ν : α → ℝ} (good : ι → Prop) [DecidablePred good]
    (hgood : ∀ f, w f ≠ 0 → good f → μ f = ν) {ε : ℝ} (hbad : ∑ f with ¬good f, w f ≤ ε)
    (hε : ε < 1) : IsProbDist ν ∧ tvDist (fun x => ∑ f, w f * μ f x) ν ≤ ε := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not univ good w
  rw [hw.sum_eq_one] at hsplit
  obtain ⟨f₀, hf₀, hw₀⟩ : ∃ f ∈ univ.filter good, w f ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by linarith)
  let μ' : ι → α → ℝ := fun f => if w f = 0 then μ f₀ else μ f
  have e : (fun x => ∑ f, w f * μ' f x) = fun x => ∑ f, w f * μ f x :=
    funext fun x => Finset.sum_congr rfl fun f _ => by
      by_cases h : w f = 0
      · rw [h, zero_mul, zero_mul]
      · simp only [μ', h, ↓reduceIte]
  have hbad' : ∑ f with ¬(w f ≠ 0 ∧ good f), w f ≤ ε := by
    refine le_of_eq_of_le ?_ hbad
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun f _ => by by_cases h : w f = 0 <;> simp [h]
  have key := tvDist_mixture_le_of_exists_good hw (μ := μ')
    (fun f => by
      by_cases h : w f = 0
      · simp only [μ', h, ↓reduceIte]
        exact hμ f₀ hw₀
      · simp only [μ', h, ↓reduceIte]
        exact hμ f h)
    (fun f => w f ≠ 0 ∧ good f) (fun f hf => by
      simp only [μ', hf.1, ↓reduceIte]
      exact hgood f hf.1 hf.2) hbad' hε
  rwa [e] at key

end ComposableFT

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower ComposableFT
  ConstantOverheadCircuit

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {S T B Nt Ni : ℕ}

/-- **Pushing a kernel along a map of the choice, on events**: if a sample has the property `P`
exactly when the sample with its choice `x` replaced by `f Ψ r x` has the property `Q`, the
weight of `P` under the kernel `κ` is the weight of `Q` under the kernel pushed along `f Ψ r`. -/
private theorem sum_filter_kernel_map {A X X' R : Type*} [Fintype A] [Fintype X] [Fintype X']
    [DecidableEq X'] [Fintype R] (w : A → ℝ) (κ : A → R → X → ℝ) (ρ : R → ℝ)
    (f : A → R → X → X') {P : (A × X) × R → Prop} {Q : (A × X') × R → Prop}
    {_ : DecidablePred P} {_ : DecidablePred Q}
    (hPQ : ∀ ω, P ω ↔ Q ((ω.1.1, f ω.1.1 ω.2 ω.1.2), ω.2)) :
    ∑ ω with P ω, w ω.1.1 * κ ω.1.1 ω.2 ω.1.2 * ρ ω.2 =
      ∑ ω with Q ω, w ω.1.1 * fiberWeight (f ω.1.1 ω.2) (κ ω.1.1 ω.2) ω.1.2 * ρ ω.2 := by
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (Finset.sum_congr rfl fun ω _ => ?_).trans ((Phys.Spec.sum_kernel_map w κ ρ f
    fun ω => if Q ω then (1 : ℝ) else 0).trans (Finset.sum_congr rfl fun ω _ => ?_))
  · rw [mul_ite, mul_one, mul_zero]
    exact if_congr (hPQ ω) rfl rfl
  · rw [mul_ite, mul_one, mul_zero]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The probability that some engine errors spoil some branch of a run fed by a menu of towers**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5; Section 2, l.95–125). As
`SingleShotCSS.TeleTowerBound.teleChain_menu`, for an adversary choosing a value in any finite
type `Ch` and the Pauli faults of the towers with a kernel `κ'` that sees the fault path and the
ideal records of the towers: the samples on which the residual error of every tower `t ∈ G` is
supported in its bad region modulo `SpY t` and **some** error vectors `x` of the engine make the
good event `TeleInitGoodAll` fail in some branch weigh at most `ε`. The event does not involve
the value in `Ch`, so it bounds the failure for engine errors that are any function of the
sample and of anything else, the records of the engine included. The proof applies the tower
bound to the kernel that puts on every fault path, ideal records and tower faults a failing
choice of the engine errors when there is one; that choice depends on the ideal records through
the residual errors of the towers. -/
theorem TeleTowerBound.teleChain_menu_exists {H : Matrix κ ι F2} {s K' Vd N : ℕ} {θ c p ε : ℝ}
    {φ : ℝ → ℝ} (h : TeleTowerBound H S T B s K' Vd N θ c φ p ε) (C : TeleChain B T Nt)
    (hNi : Ni ≤ C.off) (fin : Finset (Fin (T + 1) × Fin B))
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
    (Y : Fin N → PairTower Unit (Qb κ ι))
    (SpY : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpY : ∀ t, ∀ v ∈ SpY t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (i₁ i₂ : Fin Ni → Fin B) (hne : ∀ j, i₁ j ≠ i₂ j)
    (slot : Fin N → Fin (Nt + Ni)) (hslot : ∀ c, #(univ.filter fun t => slot t = c) ≤ Vd)
    {β : Type*} (pick : β → Fin (Nt + Ni) ↪ Fin N) (hpick : ∀ b c, slot (pick b c) = c)
    (w : Finset (JointLoc (towerCircs Y) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ)
    (hw : IsLocalStochastic w (fun _ => p)) {Ch : Type} [Fintype Ch]
    (κ' : Finset (JointLoc (towerCircs Y) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      TowerRec (towerCircs Y) → Ch × TowerChoice (towerCircs Y) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κ' Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κ' Ψ r x = 1) (G : Finset (Fin N))
    (fail : ∀ t, Finset (Y t).out.circ.Loc → Prop) [∀ t, DecidablePred (fail t)]
    (hQ : ∀ t, (Y t).Quality (if t ∈ G then ⊤ else SpY t) (fail t) θ c φ) :
    (∑ ω : JointSampleOf (towerCircs Y) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T) Ch with
        (∀ t ∈ G, IsSupportedMod (SpY t) (pairTowerAnc Y ω t)
          (pairRegion (pairTowerReg Y ω t))) ∧
        ∃ x : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T,
          ¬ ∀ b, TeleInitGoodAll H C hNi fin τX τZ decS decS₁ effX effZ (fun c => Y (pick b c))
            (fun k => SpY (pick b (Fin.castAdd Ni k)))
            (fun j => SpY (pick b (Fin.natAdd Nt j))) i₁ i₂
            ((ω.withChoice x).pull (pick b)),
        jointWeightRec w κ' ω) ≤ ε := by
  -- the event of the tower bound on a sample with engine errors
  let Q : JointSampleOf (towerCircs Y) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) →
      Prop := fun ω =>
    (∀ t ∈ G, IsSupportedMod (SpY t) (pairTowerAnc Y ω t) (pairRegion (pairTowerReg Y ω t))) ∧
      ¬ ∀ b, TeleInitGoodAll H C hNi fin τX τZ decS decS₁ effX effZ (fun c => Y (pick b c))
        (fun k => SpY (pick b (Fin.castAdd Ni k)))
        (fun j => SpY (pick b (Fin.natAdd Nt j))) i₁ i₂ (ω.pull (pick b))
  -- a failing choice of the engine errors, when there is one
  let f : Finset (JointLoc (towerCircs Y) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      TowerRec (towerCircs Y) → TowerChoice (towerCircs Y) →
      SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T :=
    fun Ψ r tc => if hx : ∃ x, Q ((Ψ, (x, tc)), r) then hx.choose else 0
  have hf : ∀ ω : JointSampleOf (towerCircs Y) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T) Ch,
      ((∀ t ∈ G, IsSupportedMod (SpY t) (pairTowerAnc Y ω t)
          (pairRegion (pairTowerReg Y ω t))) ∧
        ∃ x : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T,
          ¬ ∀ b, TeleInitGoodAll H C hNi fin τX τZ decS decS₁ effX effZ (fun c => Y (pick b c))
            (fun k => SpY (pick b (Fin.castAdd Ni k)))
            (fun j => SpY (pick b (Fin.natAdd Nt j))) i₁ i₂
            ((ω.withChoice x).pull (pick b))) ↔
        Q ((ω.1.1, (f ω.1.1 ω.2 ω.1.2.2, ω.1.2.2)), ω.2) := by
    intro ω
    constructor
    · rintro ⟨hG, x, hx⟩
      have hex : ∃ x, Q ((ω.1.1, (x, ω.1.2.2)), ω.2) := ⟨x, hG, hx⟩
      simp only [f]
      rw [dite_eq_left hex]
      exact hex.choose_spec
    · intro hq
      exact ⟨hq.1, _, hq.2⟩
  have key := h.teleChain_menu C hNi fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX
    hKZ Y SpY hSpY i₁ i₂ hne slot hslot pick hpick w hw
    (fun Ψ r => fiberWeight (fun y => (f Ψ r y.2, y.2)) (κ' Ψ r))
    (fun Ψ r _ => sum_nonneg fun y _ => hκ0 Ψ r y)
    (fun Ψ r => (isProbDist_fiberWeight _ ⟨hκ0 Ψ r, hκ1 Ψ r⟩).sum_eq_one) G fail hQ
  refine le_of_eq_of_le (sum_filter_kernel_map w κ' recWeight (fun Ψ r y => (f Ψ r y.2, y.2))
    ?_) key
  exact hf

end SingleShotCSS

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX]
  [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} {N : ℕ} {Y : Fin N → Circ Ot}

/-- **The induced engine sample of a sample read on a subfamily of the towers** is the induced
engine sample read on that subfamily: the engine's choice reads only the faulty counted locations
and the cell faults, which reading on a subfamily keeps, and reading on a subfamily commutes with
splitting the counted locations (`preimage_pullLoc_map_jointLocMap`). -/
theorem engSample_pull {M : ℕ} (π : Fin M ↪ Fin N)
    (ω : JointSampleOf Y E.Cells (E.Cells → Fault)) :
    (E.engSample ω).pull π = E.engSample (ω.pull π) := by
  rw [engSample_eq, engSample_eq]
  unfold engChoice
  rw [toLeft_pull]
  exact Prod.ext (Prod.ext (preimage_pullLoc_map_jointLocMap π E.cellSplit ω.1.1) rfl) rfl

end SingleShotBlocks.Phys.Spec

namespace SingleShotBlocks.Phys.Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law with adaptively chosen branches fed by a menu of towers** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §6, l.441; §2, l.95–125): the mixture, over the samples `ω` of
the joint noise of the menu `Z` of towers with law `jointWeightRec w κP`, of the law with
adaptively chosen branches (`Spec.adaptLawG`) of the engine with the pairs as inputs, in which
branch `b` has the controller `Spec.branchCtrl` of the final bases `basb b` and the frame maps
`Γb b`, and the branch `sel r` is chosen on every record `r`. The input of branch `b` is the
tensor product of its pair states `ρb b c`, each conjugated by the residual error at the ideal
records of `ω` of the menu tower `pick b c`. The adversary's kernel `κP` sees the fault path and
the ideal records of the towers and chooses the Pauli faults of the towers and a causal strategy
of the cell faults (`Spec.Strategy`); on the record `r` of the engine the cell faults are those
the strategy of `ω` chooses on `r`, so the fault at a counted location depends on the outcomes of
the engine measured in strictly earlier rounds, and on neither the outcomes of its own round and
of later rounds nor the quantum state. This is an intermediate law, not the law of a composite
physical circuit. With fixed cell faults it is `Spec.physAdaptLawM_constKernel`; with the identity
pick it is `Spec.physAdaptLawG`. -/
noncomputable def physAdaptLawM
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (sel : (E.Lab → Bool) → β)
    {Ot : Type} {N : ℕ} (Z : Fin N → PairTower Ot (Qb κ ι)) (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κP : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ)
    (o : (Fin Nt → O) × (fin → O)) : ℝ :=
  ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
    jointWeightRec w κP ω * E.adaptLawG (E.branchCtrl decS decS₁ rd fin basb Γb) basb sel
      (fun b => outExt E.pairIn
        (conjSigma (fun c => E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
      (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val) o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The kernel of fixed cell faults**: the kernel `κP` choosing the cell faults and the faults
of the towers, read as a kernel on strategies by taking each choice `Fe` of the cell faults to the
strategy `Spec.constStrat Fe` that does not read the record. -/
noncomputable def constKernel {L R TC : Type*} [Fintype TC]
    (κP : L → R → (E.Cells → Fault) × TC → ℝ) (Ψ : L) (r : R) : E.Strategy × TC → ℝ :=
  letI : DecidableEq (E.Strategy × TC) := Classical.decEq _
  fiberWeight (fun x => (E.constStrat x.1, x.2)) (κP Ψ r)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- The kernel of fixed cell faults is nonnegative. -/
theorem constKernel_nonneg {L R TC : Type*} [Fintype TC]
    {κP : L → R → (E.Cells → Fault) × TC → ℝ} (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (Ψ : L) (r : R)
    (x : E.Strategy × TC) : 0 ≤ E.constKernel κP Ψ r x := by
  unfold constKernel
  exact sum_nonneg fun y _ => hκ0 Ψ r y

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- The kernel of fixed cell faults is a kernel of probability laws. -/
theorem sum_constKernel {L R TC : Type*} [Fintype TC]
    {κP : L → R → (E.Cells → Fault) × TC → ℝ}
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1) (Ψ : L) (r : R) :
    ∑ x, E.constKernel κP Ψ r x = 1 := by
  let _ : DecidableEq (E.Strategy × TC) := Classical.decEq _
  unfold constKernel
  exact (isProbDist_fiberWeight _ ⟨hκ0 Ψ r, hκ1 Ψ r⟩).sum_eq_one

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **A sample of positive weight under the kernel of fixed cell faults** carries the strategy of
some fixed cell faults `Fe`, and the sample with the choice `Fe` has positive weight under the
kernel `κP`. -/
theorem exists_of_jointWeightRec_constKernel_ne_zero {Ot : Type} {N : ℕ}
    {Y : Fin N → FTQCLean.Tower.Circ Ot} {w : Finset (JointLoc Y E.Cells) → ℝ}
    {κP : Finset (JointLoc Y E.Cells) → TowerRec Y → (E.Cells → Fault) × TowerChoice Y → ℝ}
    {ω : JointSampleOf Y E.Cells E.Strategy} (hω : jointWeightRec w (E.constKernel κP) ω ≠ 0) :
    ∃ Fe, ω.1.2.1 = E.constStrat Fe ∧ jointWeightRec w κP (ω.withChoice Fe) ≠ 0 := by
  let _ : DecidableEq (E.Strategy × TowerChoice Y) := Classical.decEq _
  obtain ⟨⟨Ψ, S, tc⟩, r⟩ := ω
  simp only [jointWeightRec] at hω
  have hk : E.constKernel κP Ψ r (S, tc) ≠ 0 := fun h => hω (by rw [h, mul_zero, zero_mul])
  unfold constKernel fiberWeight at hk
  obtain ⟨⟨Fe, tc'⟩, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hx' : (E.constStrat Fe, tc') = (S, tc) := (Finset.mem_filter.1 hx).2
  obtain ⟨hS, htc⟩ := Prod.mk.inj hx'
  subst htc
  refine ⟨Fe, hS.symm, ?_⟩
  simp only [jointWeightRec, JointSampleOf.withChoice]
  refine mul_ne_zero (mul_ne_zero ?_ hne) ?_
  · exact fun h => hω (by rw [h, zero_mul, zero_mul])
  · exact fun h => hω (by rw [h, mul_zero])

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **An event of the samples not involving the cell faults has the same weight under the kernel
of fixed cell faults**: if the event `Q` on the samples with strategies holds at the strategy of
the fixed cell faults of a sample exactly when the event `P` holds at that sample, the two events
have the same weight. -/
theorem sum_filter_jointWeightRec_constKernel {Ot : Type} {N : ℕ}
    {Y : Fin N → FTQCLean.Tower.Circ Ot} (w : Finset (JointLoc Y E.Cells) → ℝ)
    (κP : Finset (JointLoc Y E.Cells) → TowerRec Y → (E.Cells → Fault) × TowerChoice Y → ℝ)
    {P : JointSampleOf Y E.Cells (E.Cells → Fault) → Prop}
    {Q : JointSampleOf Y E.Cells E.Strategy → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ ω, P ω ↔ Q (ω.withChoice (E.constStrat ω.1.2.1))) :
    ∑ ω with Q ω, jointWeightRec w (E.constKernel κP) ω =
      ∑ ω with P ω, jointWeightRec w κP ω := by
  let _ : DecidableEq (E.Strategy × TowerChoice Y) := Classical.decEq _
  unfold constKernel
  exact (SingleShotCSS.sum_filter_kernel_map w κP recWeight
    (fun _ _ x => (E.constStrat x.1, x.2)) hPQ).symm

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law fed by a menu of towers with fixed cell faults** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §6, l.441): under the kernel of fixed cell faults
(`Spec.constKernel`) the intermediate law `Spec.physAdaptLawM` is the mixture, over the samples
`ω` whose choice is the cell faults `ω.1.2.1` themselves, of the law with adaptively chosen
branches with these faults on every record. -/
theorem physAdaptLawM_constKernel
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (sel : (E.Lab → Bool) → β)
    {Ot : Type} {N : ℕ} (Z : Fin N → PairTower Ot (Qb κ ι)) (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κP : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      (E.Cells → Fault) × TowerChoice (towerCircs Z) → ℝ)
    (o : (Fin Nt → O) × (fin → O)) :
    E.physAdaptLawM decS decS₁ rd fin basb Γb sel Z pick ρb w (E.constKernel κP) o =
      ∑ ω : JointSampleOf (towerCircs Z) E.Cells (E.Cells → Fault),
        jointWeightRec w κP ω * E.adaptLawG (E.branchCtrl decS decS₁ rd fin basb Γb) basb sel
          (fun b => outExt E.pairIn
            (conjSigma (fun c => E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
          (fun _ l => E.faultOf (E.cellFault ω.1.1 ω.1.2.1) 0 l.val) o := by
  let _ : DecidableEq (E.Strategy × TowerChoice (towerCircs Z)) := Classical.decEq _
  unfold physAdaptLawM constKernel
  exact (sum_kernel_map w κP recWeight (fun _ _ x => (E.constStrat x.1, x.2))
    fun ω => E.adaptLawG (E.branchCtrl decS decS₁ rd fin basb Γb) basb sel
      (fun b => outExt E.pairIn
        (conjSigma (fun c => E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
      (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val) o).symm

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
    {Ot : Type} {N : ℕ} (Z : Fin N → PairTower Ot (Qb κ ι)) (pick : β → Fin (Nt + Ni) ↪ Fin N)
    {ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hρ : ∀ b c, MTower.IsDensity (ρb b c)) {p : ℝ}
    {w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κP : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ}
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1)
    (hnorm : ∀ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
      ∑ o, E.adaptLawG (E.branchCtrl decS decS₁ rd fin basb Γb) basb sel
        (fun b => outExt E.pairIn
          (conjSigma (fun c => E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
        (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val) o = 1) :
    IsProbDist (E.physAdaptLawM decS decS₁ rd fin basb Γb sel Z pick ρb w κP) :=
  isProbDist_mixture ⟨jointWeightRec_nonneg hw hκ0, sum_jointWeightRec hw hκ1⟩ fun ω =>
    ⟨E.adaptLawG_nonneg _ basb sel
      (fun b => (isDensity_outExt E.pairIn (isDensity_conjSigma _ (hρ b))).psd) _, hnorm ω⟩

set_option maxHeartbeats 400000 in
-- Applying the single-branch law at the pulled sample unfolds the engine of a branch.
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **On a sample good for every branch and every choice of the cell faults, the law with
adaptively chosen branches and towers and cell faults chosen by a causal strategy is the logical
law of the branch of the read-outs** (Gottesman `arXiv:1310.2984v3`, §6, l.441, Theorem 1, and
§2, l.95–125). Let the rule `χ` fix the branch `sel r` chosen on every record, let branch `b`
read the pair of slot `c` from the menu tower `pick b c` with residual subspace
`SpY (pick b c)`, let the cell faults be chosen on the record by a causal strategy `S`
(`Spec.CausalStrat`), and let the sample with the cell faults `S rec` chosen on any record `rec`,
pulled to the towers of every branch, be good for every family of frame maps preserving the
stabilizer. If the error of every menu tower `pick b c` plus its representative on its region
stabilizes the pair state `ρb b c`, then the law at the read-outs `o` is the signed pushforward
of the coefficients of the tensor product of the pair states of the branch `χ o` along its
carried frames and its shifted logical run, each final read-out reduced to the component of the
final basis of its block in that branch. This is `Spec.adaptLawG_eq_ppPush_of_good` at the
sample pulled to the towers of the branch `χ o`. -/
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
    {Ot : Type} {N : ℕ} (Z : Fin N → PairTower Ot (Qb κ ι)) (pick : β → Fin (Nt + Ni) ↪ Fin N)
    (SpY : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpY : ∀ t, ∀ v ∈ SpY t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0) {Ch : Type}
    (ω : JointSampleOf (towerCircs Z) E.Cells Ch) {S : (E.Lab → Bool) → E.Cells → Fault}
    (hS : E.CausalStrat S)
    (hgood : ∀ b rec, TeleInitGoodAll H E.chain E.init_le fin (stagger E.slot E.τX)
      (stagger E.slot E.τZ) decS decS₁ E.effXC E.effZC (fun c => Z (pick b c))
      (fun k => SpY (pick b (Fin.castAdd Ni k)))
      (fun j => SpY (pick b (Fin.natAdd Nt j))) E.init₁ E.init₂
      ((E.engSample (ω.withChoice (S rec))).pull (pick b)))
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hfix : ∀ b c, pairSymp.symm (pairTowerAnc Z ω (pick b c) + supportedRep (SpY (pick b c))
      (pairTowerAnc Z ω (pick b c)) (pairRegion (pairTowerReg Z ω (pick b c)))) ∈
        stateStab (ρb b c))
    (hsupp : ∀ b c x z, ppCoef (ρb b c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0) :
    E.adaptLawG (E.branchCtrl decS decS₁ (rdx.prod rdz) fin basb Γb) basb sel
        (fun b => outExt E.pairIn
          (conjSigma (fun c => E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
        (fun r l => E.faultOf (E.cellFault ω.1.1 (S r)) 0 l.val) =
      fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
        (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z) m.val.2)))
        o := by
  funext o
  have hSp : Fin.append (fun k => SpY (pick (χ o) (Fin.castAdd Ni k)))
      (fun j => SpY (pick (χ o) (Fin.natAdd Nt j))) = fun c => SpY (pick (χ o) c) :=
    Fin.append_castAdd_natAdd (f := fun c => SpY (pick (χ o) c))
  have hres : E.towerRes (fun c => Z (pick (χ o) c))
      (ω.pull (pick (χ o))).1.1 (ω.pull (pick (χ o))).1.2.2 (ω.pull (pick (χ o))).2 =
        fun c => E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick (χ o) c) :=
    funext fun c => E.towerRes_pull Z (pick (χ o)) ω c
  have hgood' : ∀ b rec, TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX)
      (stagger E.slot E.τZ) decS decS₁ (Γb b) E.effXC E.effZC
      (fun c => Z (pick (χ o) c))
      (fun k => SpY (pick (χ o) (Fin.castAdd Ni k))) (fun j => SpY (pick (χ o) (Fin.natAdd Nt j)))
      E.init₁ E.init₂ (E.engSample ((ω.pull (pick (χ o))).withChoice (S rec))) := fun b rec => by
    have hg := hgood (χ o) rec
    rw [E.engSample_pull (pick (χ o)) (ω.withChoice (S rec))] at hg
    exact hg (Γb b) (hΓS b)
  have key := congrFun (E.adaptLawG_eq_ppPush_of_good hHX hHZ hd hL hc decS decS₁ basb Γb hΓS
    hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL hχ (fun c => Z (pick (χ o) c)) _ _
    (fun c => by rw [hSp]; exact hSpY _) (ω.pull (pick (χ o)))
    hS hgood' (fun _ => ρb (χ o))
    (fun _ c => by
      simp only [hSp]
      rw [pairTowerAnc_pull Z (pick (χ o)) ω c, pairTowerReg_pull Z (pick (χ o)) ω c]
      exact hfix (χ o) c)
    fun _ => hsupp (χ o)) o
  refine Eq.trans ?_ key
  rw [E.adaptLawG_eq hχ, E.adaptLawG_eq hχ, hres]
  simp only [E.cellFault_pull (pick (χ o)) ω]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The samples on which some cell faults spoil some branch weigh at most `ε`** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7; §2, l.95–125). The noise is on the locations of a menu
`Z` of `N` towers; tower `t` is assigned to the slot `slot t` of the `Nt + Ni` pair slots, at
most `Vd` towers to each slot, and has residual subspace `SpY t` with halves of zero syndrome; a
tower outside a set `Mg` has the quality of the tower bound modulo `SpY t`, a tower of `Mg` modulo
the whole space. In branch `b` the pair of slot `c` is prepared by tower `pick b c`, assigned to
slot `c`. Under the joint noise with any kernel `κP` on a choice in a finite type `Ch` (such as
the cell faults, or a rule choosing them from the records) and on the tower faults, that sees
the fault path and the ideal records of the towers, the samples on which the residual
errors of the towers of `Mg` are supported in their bad regions modulo `SpY t` and **some** cell
faults `Fe` make the good event `SingleShotCSS.TeleInitGoodAll` of the induced engine sample fail
in some branch weigh at most `ε`. The event involves neither the choice in `Ch` nor the records
of the engine, so one event serves cell faults chosen in any way, for instance from the records
already measured. The tower bound is applied on the counted locations split by `Spec.cellSplit`
(the engine cells and the boundary waits as locations with effects, the other read-outs as
read-out locations), under the noise carried along the split, local stochastic of the same rate
(`ConstantOverheadJointNoise.exists_isLocalStochastic_mapLoc`); the spreads and multiplicities
are those of the effects `Spec.effXC`, `Spec.effZC` of the counted locations. -/
theorem sum_exists_cellFault_not_good_le {s K' Vd N : ℕ} {θ c p ε : ℝ} {φ : ℝ → ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd N θ c φ p ε)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (hsX : ∀ l, #(E.effXC l) ≤ s) (hsZ : ∀ l, #(E.effZC l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l => e ∈ E.effXC l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZC l) ≤ K')
    (fin : Finset (Fin (T + 1) × Fin B)) (Z : Fin N → PairTower Unit (Qb κ ι))
    (SpY : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpY : ∀ t, ∀ v ∈ SpY t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (slot : Fin N → Fin (Nt + Ni)) (hslot : ∀ c, #(univ.filter fun t => slot t = c) ≤ Vd)
    {β : Type} (pick : β → Fin (Nt + Ni) ↪ Fin N) (hpick : ∀ b c, slot (pick b c) = c)
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ) (hw : IsLocalStochastic w fun _ => p)
    {Ch : Type} [Fintype Ch]
    (κP : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      Ch × TowerChoice (towerCircs Z) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1) (Mg : Finset (Fin N))
    (fail : ∀ t, Finset (Z t).out.circ.Loc → Prop) [∀ t, DecidablePred (fail t)]
    (hQ : ∀ t, (Z t).Quality (if t ∈ Mg then ⊤ else SpY t) (fail t) θ c φ) :
    ∑ ω : JointSampleOf (towerCircs Z) E.Cells Ch with
        (∀ t ∈ Mg, SmallSetFlip.IsSupportedMod (SpY t) (pairTowerAnc Z ω t)
          (pairRegion (pairTowerReg Z ω t))) ∧
        ∃ Fe : E.Cells → Fault, ¬ ∀ b, TeleInitGoodAll H E.chain E.init_le fin
          (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ E.effXC E.effZC
          (fun c => Z (pick b c)) (fun k => SpY (pick b (Fin.castAdd Ni k)))
          (fun j => SpY (pick b (Fin.natAdd Nt j))) E.init₁ E.init₂
          ((E.engSample (ω.withChoice Fe)).pull (pick b)),
      jointWeightRec w κP ω ≤ ε := by
  -- the noise carried to the counted locations split by `cellSplit`
  obtain ⟨w', κ', hw', hκ0', hκ1', hle⟩ := exists_isLocalStochastic_mapLoc hw hκ0 hκ1
    E.cellSplit fun ⟨a⟩ => ⟨Sum.elim id Sum.inr a⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_)
    fun ω _ _ => jointWeightRec_nonneg hw hκ0 ω) (le_trans (hle _)
    (h.teleChain_menu_exists E.chain E.init_le fin (stagger E.slot E.τX) (stagger E.slot E.τZ)
      decS hdecS decS₁ hdecS₁ E.Cells E.effXC E.effZC hsX hsZ hKX hKZ Z SpY hSpY E.init₁
      E.init₂ E.init_ne slot hslot pick hpick w' hw' κ' hκ0' hκ1' Mg fail hQ))
  obtain ⟨hG, Fe, hF⟩ := (mem_filter.1 hω).2
  refine mem_filter.2 ⟨mem_univ _, fun t ht => ?_, E.engChoice ω.1.1 Fe, hF⟩
  rw [show pairTowerAnc Z ((ω.1.1.map (jointLocMap E.cellSplit), ω.1.2), ω.2) t =
      pairTowerAnc Z ω t from pairTowerAnc_mapLoc Z E.cellSplit ω t,
    show pairTowerReg Z ((ω.1.1.map (jointLocMap E.cellSplit), ω.1.2), ω.2) t =
      pairTowerReg Z ω t from pairTowerReg_mapLoc Z E.cellSplit ω t]
  exact hG t ht

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The bound of the engine with adaptively chosen branches and towers** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7, and §6, l.441). The noise is on the locations of a
menu `Z` of `N` towers delivering pairs; tower `t` is assigned to the slot `slot t` of the
`Nt + Ni` pair slots, at most `Vd` towers to each slot, and has residual subspace `SpY t` with
halves of zero syndrome. Every tower outside a set `Mg` has the quality of the tower bound
(threshold `θ`, constant `c`, failure bound `φ`) modulo `SpY t`, and every tower of `Mg` has it
modulo the whole space (`hQ`), which asks only for the enumerator bound of its gadget; for the
towers of `Mg` the support is an event instead: the samples on which the residual error of some
tower `t ∈ Mg` is not supported in its bad region modulo `SpY t` weigh at most `δ`
(`hδ`). Branch `b` has final bases
`basb b`, frame maps `Γb b` preserving the stabilizer, gate actions `M b` of the read-out, pair
states `ρb b c`, density matrices whose phase-point coefficients live on points with halves of
zero syndrome (`hsupp`), and reads the pair of slot `c` from the menu tower `pick b c`, assigned
to slot `c`. The branch `sel r` is chosen on every record `r`, and the rule `χ` on the read-outs
of the controllers of the branches fixes it (`hχ`). The adversary's kernel `κP` sees the fault
path and the ideal records of the towers, and chooses the faults of the towers and a causal
strategy of the cell faults (`Spec.Strategy`), which sees the outcomes of the engine of strictly
earlier rounds and neither the outcomes of the same or later rounds nor the quantum state. One
bad event, of weight at most `ε` (`Spec.sum_exists_cellFault_not_good_le`), in which some cell
faults spoil some branch, serves all branches and all strategies on the samples where the
towers of `Mg` are supported; with the event of `hδ` the bad samples weigh at most `ε + δ < 1`.
Suppose that on every sample of positive weight whose induced engine sample, for every choice
`Fe` of the cell faults and pulled to the towers of every branch, is in the good event
`SingleShotCSS.TeleInitGoodAll`, the error of every menu tower `pick b c` plus its representative
on its region stabilizes `ρb b c` (`hfix`), and that on every sample of positive weight the law
with adaptively chosen branches is normalized (`hnorm`). Then the intermediate law
`Spec.physAdaptLawM` is within `ε + δ` in total variation of the law whose probability of the
read-outs `o` is the signed pushforward of the coefficients of the tensor product of the pair
states of the branch `χ o` along its carried frames `Spec.pairFrameOut` and its shifted logical
run `Spec.pairLogicalOut`, each final read-out reduced to the component of the final basis
`basb (χ o)` of its block; this law is a probability law. -/
theorem tvDist_physAdaptLawM_le {s K' Vd N : ℕ} {θ c p ε δ : ℝ} {φ : ℝ → ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd N θ c φ p ε) (hε : ε + δ < 1)
    (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive)
    (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (hsX : ∀ l, #(E.effXC l) ≤ s) (hsZ : ∀ l, #(E.effZC l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l => e ∈ E.effXC l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZC l) ≤ K') {β : Type}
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
    (Z : Fin N → PairTower Unit (Qb κ ι))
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
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1) (Mg : Finset (Fin N))
    (fail : ∀ t, Finset (Z t).out.circ.Loc → Prop) [∀ t, DecidablePred (fail t)]
    (hQ : ∀ t, (Z t).Quality (if t ∈ Mg then ⊤ else SpY t) (fail t) θ c φ)
    (hδ : ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy with
        ¬ ∀ t ∈ Mg, SmallSetFlip.IsSupportedMod (SpY t) (pairTowerAnc Z ω t)
          (pairRegion (pairTowerReg Z ω t)),
      jointWeightRec w κP ω ≤ δ)
    (hfix : ∀ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
      jointWeightRec w κP ω ≠ 0 → (∀ (Fe : E.Cells → Fault) b, TeleInitGoodAll H E.chain
        E.init_le fin (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ E.effXC E.effZC
        (fun c => Z (pick b c))
        (fun k => SpY (pick b (Fin.castAdd Ni k)))
        (fun j => SpY (pick b (Fin.natAdd Nt j))) E.init₁ E.init₂
        ((E.engSample (ω.withChoice Fe)).pull (pick b))) →
      ∀ b c, pairSymp.symm (pairTowerAnc Z ω (pick b c) +
        supportedRep (SpY (pick b c)) (pairTowerAnc Z ω (pick b c))
          (pairRegion (pairTowerReg Z ω (pick b c)))) ∈ stateStab (ρb b c))
    (hnorm : ∀ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy,
      jointWeightRec w κP ω ≠ 0 →
        ∑ o, E.adaptLawG (E.branchCtrl decS decS₁ (rdx.prod rdz) fin basb Γb) basb sel
        (fun b => outExt E.pairIn (conjSigma
          (fun c => E.towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
        (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val) o = 1) :
    IsProbDist (fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
        (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z) m.val.2)))
        o) ∧
      tvDist (E.physAdaptLawM decS decS₁ (rdx.prod rdz) fin basb Γb sel Z pick ρb w κP)
        (fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
          (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
            fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
              (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z)
                m.val.2))) o) ≤ ε + δ := by
  have bound : ∑ ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy with
      (∀ t ∈ Mg, SmallSetFlip.IsSupportedMod (SpY t) (pairTowerAnc Z ω t)
        (pairRegion (pairTowerReg Z ω t))) ∧
      ¬ ∀ (Fe : E.Cells → Fault) b, TeleInitGoodAll H E.chain E.init_le fin
        (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ E.effXC E.effZC
        (fun c => Z (pick b c))
        (fun k => SpY (pick b (Fin.castAdd Ni k))) (fun j => SpY (pick b (Fin.natAdd Nt j)))
        E.init₁ E.init₂ ((E.engSample (ω.withChoice Fe)).pull (pick b)),
      jointWeightRec w κP ω ≤ ε :=
    le_trans (sum_le_sum_of_subset_of_nonneg (fun ω hω => by
        rw [mem_filter] at hω ⊢
        exact ⟨mem_univ _, hω.2.1, not_forall.1 hω.2.2⟩)
        fun ω _ _ => jointWeightRec_nonneg hw hκ0 ω)
      (E.sum_exists_cellFault_not_good_le h decS hdecS decS₁ hdecS₁ hsX hsZ hKX hKZ fin
        Z SpY hSpY slot hslot pick hpick w hw κP hκ0 hκ1 Mg fail hQ)
  have hsplit : ∀ {α : Type} [Fintype α] (f : α → ℝ) (P Q : α → Prop)
      [DecidablePred fun a => ¬Q a] [DecidablePred fun a => P a ∧ ¬Q a]
      [DecidablePred fun a => ¬P a], (∀ a, 0 ≤ f a) →
      ∑ a with ¬Q a, f a ≤ ∑ a with P a ∧ ¬Q a, f a + ∑ a with ¬P a, f a :=
    fun f P Q _ _ _ hf => by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have := hf a
      split_ifs <;> first | linarith | (exfalso; tauto)
  refine tvDist_mixture_le_of_exists_good_of_ne_zero
    ⟨jointWeightRec_nonneg hw hκ0, sum_jointWeightRec hw hκ1⟩
    (fun ω hω => ⟨E.adaptLawG_nonneg _ basb sel
      (fun b => (isDensity_outExt E.pairIn (isDensity_conjSigma _ (hρ b))).psd) _, hnorm ω hω⟩)
    (fun ω : JointSampleOf (towerCircs Z) E.Cells E.Strategy =>
      ∀ (Fe : E.Cells → Fault) b, TeleInitGoodAll H E.chain E.init_le fin (stagger E.slot E.τX)
      (stagger E.slot E.τZ) decS decS₁ E.effXC E.effZC
      (fun c => Z (pick b c))
      (fun k => SpY (pick b (Fin.castAdd Ni k)))
      (fun j => SpY (pick b (Fin.natAdd Nt j))) E.init₁ E.init₂
      ((E.engSample (ω.withChoice Fe)).pull (pick b)))
    (fun ω hω hg => E.adaptLawG_menu_eq_ppPush_of_good hHX hHZ hd hL hc decS decS₁ basb Γb hΓS
      hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL hχ Z pick SpY hSpY ω ω.1.2.1.property
      (fun b rec => hg _ b) ρb (hfix ω hω hg) hsupp)
    ((hsplit _ _ _ (jointWeightRec_nonneg hw hκ0)).trans (add_le_add bound hδ)) hε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law on the pair states of adaptively chosen branches** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §6, l.441): the intermediate law `Spec.physAdaptLawM` whose
menu is the family `Z` of the towers of the pair slots, the pair of slot `c` prepared by tower `c`
in every branch. It is the mixture, over the samples `ω` of the joint noise of law
`jointWeightRec w κP`, of the law with adaptively chosen branches (`Spec.adaptLawG`) in which the
input of branch `b` is the tensor product of its pair states `ρb b c`, each conjugated by the
residual error of its tower at the ideal records of `ω`. -/
noncomputable def physAdaptLawG
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (sel : (E.Lab → Bool) → β)
    {Ot : Type} (Z : Fin (Nt + Ni) → PairTower Ot (Qb κ ι))
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ)
    (κP : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      E.Strategy × TowerChoice (towerCircs Z) → ℝ)
    (o : (Fin Nt → O) × (fin → O)) : ℝ :=
  E.physAdaptLawM decS decS₁ rd fin basb Γb sel Z (fun _ => Function.Embedding.refl _) ρb w κP o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law with adaptive final bases is the marginal of the final read-outs** of
the intermediate law whose branches are the final bases, chosen on every record by the rule
(`Spec.adaptFinal`), with the controllers that also read out their frames. -/
theorem physAdaptLawIn_eq_fiberWeight
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type} [AddCommGroup O]
    [Module F2 O] [Fintype O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) (χ : (fin → O) → Fin B → Bool) {Ot : Type}
    (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) :
    E.physAdaptLawIn decS decS₁ Γ rd fin χ X n ρ w κP =
      fiberWeight Prod.snd (E.physAdaptLawG decS decS₁ rd fin id (fun _ => Γ)
        (E.adaptFinal decS decS₁ Γ rd fin χ) (fun c => steanePT (X c) (n c)) (fun _ => ρ) w
        (E.constKernel fun Ψ _ => κP Ψ)) := by
  funext o
  rw [fiberWeight_snd_apply]
  unfold physAdaptLawIn physAdaptLawG
  simp only [E.physAdaptLawM_constKernel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum, E.adaptLawI_eq_sum_adaptLawG]
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The bound of the engine with adaptively chosen branches** (Gottesman `arXiv:1310.2984v3`,
Theorem 1 and §§5–7, and §6, l.441). Branch `b` has final bases `basb b`, frame maps `Γb b`
preserving the stabilizer, gate actions `M b` of the read-out, and pair states `ρb b c`, density
matrices whose phase-point coefficients live on points with halves of zero syndrome (`hsupp`);
the branch `sel r` is chosen on every record `r`, and the rule `χ` on the read-outs of the
controllers of the branches (`Spec.branchCtrl`) fixes it (`hχ`). The towers `X c`, their
residual subspaces `Sp k`, `Sp0 j` and the hypotheses `h0`, `h00` on them are the same for all
branches. The adversary's kernel `κP` sees the fault path and the ideal records of the towers,
and chooses the faults of the towers and a causal strategy of the cell faults (`Spec.Strategy`),
which sees the outcomes of the engine of strictly earlier rounds only. Suppose that on every
sample of positive weight whose induced engine sample is, for every choice `Fe` of the cell
faults, in the good event `SingleShotCSS.TeleInitGoodAll`, the error of every tower `c` plus its
representative on the region of the tower stabilizes every pair state `ρb b c` (`hfix`), and that
on every sample of positive weight the law with adaptively chosen branches is normalized
(`hnorm`). Then the intermediate law
`Spec.physAdaptLawG` is within `ε` in total variation of the law whose probability of the
read-outs `o` is the signed pushforward of the coefficients of the tensor product of the pair
states of the branch `χ o` along its carried frames `Spec.pairFrameOut` and its shifted logical
run `Spec.pairLogicalOut`, each final read-out reduced to the component of the final basis
`basb (χ o)` of its block; this law is a probability law. This is `Spec.tvDist_physAdaptLawM_le`
with the towers of the pair slots as the menu, one assigned to each slot, and no towers in the
event of its hypothesis `hδ`. -/
theorem tvDist_physAdaptLawG_le {s K' Vd ℓ : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd (Nt + Ni) FTQCLean.Tower.Steane.pairThreshold
      FTQCLean.Tower.Steane.badConst (steaneTowerFail (Fintype.card (Qb κ ι)) ℓ) p ε)
    (hVd : 1 ≤ Vd) (hε : ε < 1)
    (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive)
    (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (hsX : ∀ l, #(E.effXC l) ≤ s) (hsZ : ∀ l, #(E.effZC l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l => e ∈ E.effXC l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZC l) ≤ K') {β : Type}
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
    (X : Fin (Nt + Ni) → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hX : ∀ c, (X c).IsTowerPrep)
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρ : ∀ b c, MTower.IsDensity (ρb b c))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (hsupp : ∀ b c x z, ppCoef (ρb b c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0)
    (w : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) →
      TowerRec (steaneTowers X fun _ => ℓ) →
      E.Strategy × TowerChoice (steaneTowers X fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1)
    (h0 : ∀ k, ∀ v : Symp (X (Fin.castAdd Ni k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.castAdd Ni k)).out
        ((X (Fin.castAdd Ni k)).circ.frag.outFrame v 0)) ∈ Sp k)
    (h00 : ∀ j, ∀ v : Symp (X (Fin.natAdd Nt j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.natAdd Nt j)).out
        ((X (Fin.natAdd Nt j)).circ.frag.outFrame v 0)) ∈ Sp0 j)
    (hfix : ∀ ω : JointSampleOf (steaneTowers X fun _ => ℓ) E.Cells E.Strategy,
      jointWeightRec w κP ω ≠ 0 → (∀ Fe : E.Cells → Fault, TeleInitGoodAll H E.chain E.init_le
        fin (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ E.effXC E.effZC
          (fun c => Steane.steanePT (X c) ℓ) Sp Sp0 E.init₁ E.init₂
        (E.engSample (ω.withChoice Fe))) → ∀ b c, pairSymp.symm (towerAnc X (fun _ => ℓ) ω c +
          supportedRep (Fin.append Sp Sp0 c) (towerAnc X (fun _ => ℓ) ω c)
            (pairRegion (towerReg X (fun _ => ℓ) ω c))) ∈ stateStab (ρb b c))
    (hnorm : ∀ ω : JointSampleOf (steaneTowers X fun _ => ℓ) E.Cells E.Strategy,
      jointWeightRec w κP ω ≠ 0 →
        ∑ o, E.adaptLawG (E.branchCtrl decS decS₁ (rdx.prod rdz) fin basb Γb) basb sel
        (fun b => outExt E.pairIn
          (conjSigma (E.towerRes (fun c => steanePT (X c) ℓ) ω.1.1 ω.1.2.2 ω.2) (ρb b)))
        (fun r l => E.faultOf (E.cellFault ω.1.1 (ω.1.2.1.val r)) 0 l.val) o = 1) :
    IsProbDist (fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
        (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z) m.val.2)))
        o) ∧
      tvDist (E.physAdaptLawG decS decS₁ (rdx.prod rdz) fin basb Γb sel
          (fun c => steanePT (X c) ℓ) ρb w κP)
        (fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
          (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
            fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
              (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z)
                m.val.2))) o) ≤ ε := by
  have hSpA : ∀ c, ∀ v ∈ Fin.append Sp Sp0 c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := by
    intro c
    induction c using Fin.addCases with
    | left k => rw [Fin.append_left]; exact hSp k
    | right j => rw [Fin.append_right]; exact hSp0 j
  have e1 : (fun k => Fin.append Sp Sp0 (Function.Embedding.refl (Fin (Nt + Ni))
      (Fin.castAdd Ni k))) = Sp := funext fun k => Fin.append_left Sp Sp0 k
  have e2 : (fun j => Fin.append Sp Sp0 (Function.Embedding.refl (Fin (Nt + Ni))
      (Fin.natAdd Nt j))) = Sp0 := funext fun j => Fin.append_right Sp Sp0 j
  have key := E.tvDist_physAdaptLawM_le (δ := 0) h (by rwa [add_zero]) hHX hHZ hd hL hc decS
    hdecS decS₁ hdecS₁ hsX hsZ hKX hKZ
    basb Γb hΓS hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL hχ (fun c => steanePT (X c) ℓ)
    (Fin.append Sp Sp0) hSpA
    id (fun c => (Finset.card_le_one.2 fun _ ha _ hb => by simp_all).trans hVd)
    (fun _ => Function.Embedding.refl _) (fun _ _ => rfl) ρb hρ hsupp w hw κP hκ0 hκ1 ∅
    (fun c => Steane.towerFail (X c) ℓ)
    (fun c => quality_steanePT (hX c) ℓ (by
      rw [ite_eq_right (Finset.notMem_empty c)]
      induction c using Fin.addCases with
      | left k => rw [Fin.append_left]; exact h0 k
      | right j => rw [Fin.append_right]; exact h00 j))
    (Finset.sum_eq_zero fun _ hω => by simp at hω).le
    (fun ω hω hg b c => hfix ω hω (fun Fe => by
      have hb := hg Fe b
      rw [e1, e2, JointSampleOf.pull_refl] at hb
      exact hb) b c)
    hnorm
  exact ⟨key.1, key.2.trans_eq (add_zero ε)⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The bound with adaptive final bases from the bound with branches**: if the intermediate law
whose branches are the final bases chosen by the rule `χ` (`Spec.adaptFinal`), with the frame
maps `Γ` and the pair states `ρ` in every branch, is within `ε` of its logical law, that law being
a probability law, then the intermediate law with adaptive final bases is within `ε` of the
marginal of the final read-outs, which is a probability law. -/
theorem tvDist_physAdaptLawIn_le_of_physAdaptLawG
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {X0 Y0 : Type} [AddCommGroup X0]
    [Module F2 X0] [Fintype X0] [DecidableEq X0] [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0]
    [DecidableEq Y0] (rd : Symp (Qb κ ι) F2 →ₗ[F2] X0 × Y0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (M : Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0) (fin : Finset (Fin (T + 1) × Fin B))
    (χ : (fin → X0 × Y0) → Fin B → Bool) {Ot : Type}
    (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) {ε : ℝ}
    (key : IsProbDist (fun o => ppPush (sigmaTensor ρ) (fun x z =>
        (fun k => E.pairFrameOut Γ rd (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (χ o.2 m.val.2)
            (E.pairLogicalOut Γ rd lk M (bitPairVec x z) m.val.2))) o) ∧
      tvDist (E.physAdaptLawG decS decS₁ rd fin id (fun _ => Γ)
          (E.adaptFinal decS decS₁ Γ rd fin χ) (fun c => steanePT (X c) (n c)) (fun _ => ρ) w
          (E.constKernel fun Ψ _ => κP Ψ))
        (fun o => ppPush (sigmaTensor ρ) (fun x z =>
          (fun k => E.pairFrameOut Γ rd (bitPairVec x z) k,
            fun m : fin => LogicalCSS.selPair (χ o.2 m.val.2)
              (E.pairLogicalOut Γ rd lk M (bitPairVec x z) m.val.2))) o) ≤ ε) :
    IsProbDist (fun o => ppPush (sigmaTensor ρ) (fun x z => fun m : fin =>
        LogicalCSS.selPair (χ o m.val.2) (E.pairLogicalOut Γ rd lk M (bitPairVec x z) m.val.2)) o) ∧
      tvDist (E.physAdaptLawIn decS decS₁ Γ rd fin χ X n ρ w κP)
        (fun o => ppPush (sigmaTensor ρ) (fun x z => fun m : fin =>
          LogicalCSS.selPair (χ o m.val.2) (E.pairLogicalOut Γ rd lk M (bitPairVec x z) m.val.2))
          o) ≤ ε := by
  have e : fiberWeight Prod.snd (fun o => ppPush (sigmaTensor ρ) (fun x z =>
      ((fun k => E.pairFrameOut Γ rd (bitPairVec x z) k : Fin Nt → X0 × Y0),
        fun m : fin => LogicalCSS.selPair (χ o.2 m.val.2)
          (E.pairLogicalOut Γ rd lk M (bitPairVec x z) m.val.2))) o) =
      fun o => ppPush (sigmaTensor ρ) (fun x z => fun m : fin =>
        LogicalCSS.selPair (χ o m.val.2) (E.pairLogicalOut Γ rd lk M (bitPairVec x z) m.val.2)) o :=
    funext fun o => by
      rw [fiberWeight_snd_apply]
      exact sum_ppPush_prod_mk (sigmaTensor ρ)
        (fun x z k => E.pairFrameOut Γ rd (bitPairVec x z) k)
        (fun x z (m : fin) => LogicalCSS.selPair (χ o m.val.2)
          (E.pairLogicalOut Γ rd lk M (bitPairVec x z) m.val.2)) o
  have h1 := isProbDist_fiberWeight Prod.snd key.1
  have h2 := (tvDist_fiberWeight_le Prod.snd _ _).trans key.2
  rw [e] at h1 h2
  rw [← E.physAdaptLawIn_eq_fiberWeight] at h2
  exact ⟨h1, h2⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The bound of the engine on arbitrary pair states with adaptive final bases** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7, and §6, l.441). Let `X c` be preparations fit for a
tower, and let `ρ c` be any density matrices, which the towers need not prepare. Let the residual
subspaces `Sp k` of the ancilla pairs and `Sp0 j` of the initial pairs have halves of zero
syndrome, and let the phase-point coefficients of every `ρ c` live on points with halves of zero
syndrome (`hsupp`). Let the fault-set law `w` be local stochastic of rate `p`, let the adversary's
kernel `κP` choose Pauli faults on the faulty locations from the fault set, and let the
tower-and-extraction bound `TeleTowerBound` hold with `ε < 1`. For every tower, its subspace
receives the `Z`-type input errors of its preparation (`h0`, `h00`).
Suppose that on every sample of positive weight whose induced engine sample is good
(`SingleShotCSS.TeleInitGood`), the error of every tower `c` plus its representative on the
region of the tower stabilizes `ρ c` (`hfix`). Let the final basis of every
block be chosen by a causal rule `χ` on the controller's read-outs: the basis of block `i`
depends only on the read-outs of the blocks of smaller rank `rk`. Then the intermediate law with
these adaptive final bases is within `ε` in total variation of the law whose probability of the
read-outs `o` is the signed pushforward of the coefficients of the tensor product of the `ρ c`
along the shifted logical run `Spec.pairLogicalOut` of the read-outs at the points `fin`, each
final read-out reduced to the component of the basis `χ o` of its block; this law is a
probability law. The read-out `rdx.prod rdz` vanishes on the stabilizers and sees the links as
`lk` and gate `j` as `M j`. This is the marginal of the final read-outs in
`Spec.tvDist_physAdaptLawG_le` whose branches are the final bases, with the frame maps `Γ` and the
states `ρ` in every branch, chosen by the rule (`Spec.adaptFinal`). -/
theorem tvDist_physAdaptLawIn_le {s K' Vd ℓ : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd (Nt + Ni) FTQCLean.Tower.Steane.pairThreshold
      FTQCLean.Tower.Steane.badConst (steaneTowerFail (Fintype.card (Qb κ ι)) ℓ) p ε)
    (hVd : 1 ≤ Vd) (hε : ε < 1)
    (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive)
    (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (hsX : ∀ l, #(E.effXC l) ≤ s) (hsZ : ∀ l, #(E.effZC l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l => e ∈ E.effXC l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZC l) ≤ K')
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
    {χ : (fin → X0 × Y0) → Fin B → Bool} {rk : Fin B → ℕ} (hχ : CausalRead χ rk)
    (X : Fin (Nt + Ni) → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hX : ∀ c, (X c).IsTowerPrep)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρ : ∀ c, MTower.IsDensity (ρ c))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (hsupp : ∀ c x z, ppCoef (ρ c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0)
    (w : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers X fun _ => ℓ) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1)
    (h0 : ∀ k, ∀ v : Symp (X (Fin.castAdd Ni k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.castAdd Ni k)).out
        ((X (Fin.castAdd Ni k)).circ.frag.outFrame v 0)) ∈ Sp k)
    (h00 : ∀ j, ∀ v : Symp (X (Fin.natAdd Nt j)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (X (Fin.natAdd Nt j)).out
        ((X (Fin.natAdd Nt j)).circ.frag.outFrame v 0)) ∈ Sp0 j)
    (hfix : ∀ ω : JointSampleOf (steaneTowers X fun _ => ℓ) E.Cells (E.Cells → Fault),
      jointWeightRec w (fun Ψ _ => κP Ψ) ω ≠ 0 →
        TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX)
        (stagger E.slot E.τZ) decS decS₁ Γ E.effXC E.effZC
          (fun c => Steane.steanePT (X c) ℓ) Sp Sp0 E.init₁ E.init₂
        (E.engSample ω) → ∀ c, pairSymp.symm (towerAnc X (fun _ => ℓ) ω c +
          supportedRep (Fin.append Sp Sp0 c) (towerAnc X (fun _ => ℓ) ω c)
            (pairRegion (towerReg X (fun _ => ℓ) ω c))) ∈ stateStab (ρ c)) :
    IsProbDist (fun o => ppPush (sigmaTensor ρ) (fun x z => fun m : fin =>
        LogicalCSS.selPair (χ o m.val.2)
          (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.val.2)) o) ∧
      tvDist (E.physAdaptLawIn decS decS₁ Γ (rdx.prod rdz) fin χ X (fun _ => ℓ) ρ w κP)
        (fun o => ppPush (sigmaTensor ρ) (fun x z => fun m : fin =>
          LogicalCSS.selPair (χ o m.val.2)
            (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.val.2)) o) ≤ ε :=
  E.tvDist_physAdaptLawIn_le_of_physAdaptLawG decS decS₁ Γ (rdx.prod rdz) lk M fin χ X _ ρ w κP
    (E.tvDist_physAdaptLawG_le h hVd hε hHX hHZ hd hL hc decS hdecS decS₁ hdecS₁ hsX hsZ hKX
      hKZ id (fun _ => Γ) (fun _ => hΓS) (fun _ => hΓ0) rdx rdz hrd hrdX hrdZ lk hlk
      (fun _ => M) (fun _ => hM) fin hfinL (χ := fun o => χ o.2)
      (E.isRuleFix_adaptFinal decS decS₁ Γ (rdx.prod rdz) fin hχ) X hX (fun _ => ρ)
      (fun _ => hρ) Sp hSp Sp0 hSp0 (fun _ => hsupp) w hw (E.constKernel fun Ψ _ => κP Ψ)
      (E.constKernel_nonneg fun Ψ _ => hκ0 Ψ) (E.sum_constKernel (fun Ψ _ => hκ0 Ψ)
        fun Ψ _ => hκ1 Ψ) h0 h00
      (fun ω hω hg _ => by
        obtain ⟨Fe, -, hFe⟩ := E.exists_of_jointWeightRec_constKernel_ne_zero hω
        exact hfix (ω.withChoice Fe) hFe (hg Fe Γ hΓS)) fun ω hω => by
        obtain ⟨Fe, hS, -⟩ := E.exists_of_jointWeightRec_constKernel_ne_zero hω
        rw [hS]
        exact E.sum_adaptLawG_adaptFinal decS decS₁ Γ _ fin hχ
          (isDensity_outExt E.pairIn (isDensity_conjSigma _ hρ))
          (fun l => E.faultOf (E.cellFault ω.1.1 Fe) 0 l.val))

end SingleShotBlocks.Phys.Spec
