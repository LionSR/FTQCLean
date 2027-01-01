/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordCompile
import FTQCLean.FT.ConstantOverhead.HGP.AdaptiveTower

/-!
# Supplied logical states at the pairs of a protocol

Gottesman (`arXiv:1310.2984v3`, §6, lines 441–449) teleports every logical gate `U` through an
encoded ancilla `(I ⊗ U)|Φ̄⟩`; for a non-Clifford `U` this ancilla is a magic state, not a
stabilizer state (line 447), and the `π/8` gate needs a further Clifford correction chosen by the
teleportation outcome (lines 573–583). This file feeds logical states that need not be stabilizer
states to the physical circuit of a protocol, at a chosen set `Mg` of its pairs (ancilla pairs of
gates as well as initial pairs), with the final read-out bases chosen from earlier read-outs, and
proves the bound of Theorem 1 for the resulting law. The end theorems for compiled logical Clifford
circuits are in `FTQCLean/FT/ConstantOverhead/HGP/AdaptiveCompile.lean`.

The delivered pair states (`SingleShotCSS.CSSProtocol.suppliedRho`) are the states of the
protocol, except at the pairs `c ∈ Mg`, which carry the encoding `cssPairInRho (σ c)` of an
arbitrary logical density matrix `σ c` of their two blocks. The law of the physical circuit is the
intermediate law with adaptive final bases `Phys.Spec.physAdaptLawIn` on these states: the engine
runs on the delivered states, each conjugated by the residual error of the tower of its pair.

The supply condition on a family of towers (`SingleShotCSS.TowerSupply`) is that, outside an
event of weight at most `δ` of the joint noise, the residual error of each supplied tower `t` is
supported, up to a subspace `Sp t` of its own, in the bad region of that tower; the bounds become
`ε + δ`. It is proved for towers with a quality (`SingleShotCSS.TowerSupply.of_quality`), with
`δ` the sum of their failure bounds, such as the towers of encoded magic pairs of
`FTQCLean/FT/ConstantOverhead/HGP/TowerLaw/MagicTower.lean`. The supply hypothesis of a protocol
(`SingleShotCSS.CSSProtocol.MagicSupply`) is this condition for the towers of the protocol at
the supplied pairs, up to the stabilizers of the code on both blocks
(`SingleShotCSS.pairCodeStab`). The bound
`Phys.Spec.tvDist_physAdaptLawM_le` is applied with these stabilizers as the residual subspace of
the supplied pairs, and in general with any subspaces `SpM t` whose elements have zero syndrome
on both blocks and fix the supplied states: its tower-and-extraction bound takes, for the other
towers, the `Z`-type input errors of the preparation, while the support of the supplied towers is
part of its good event, whose complement weighs at most `ε + δ`; on good samples it asks that the
error of every tower plus its representative on the bad region fix the state of its pair. For a
supplied pair that element is in `SpM t`; for the stabilizers of the code on both blocks it fixes
the encoding of every logical matrix (`SingleShotCSS.mem_stateStab_netRho_of_mem_pairCodeStab`).
A supplied tower need not be a Steane tower: it is any tower whose bad family has the enumerator
bound of the Steane towers. The residual subspaces of the
preparations of the protocol do not serve here: they receive the `Z`-type input errors of the
preparation and so contain logical operators fixing the scaffold state, such as a logical `X` on
a logical `|+⟩`, which do not fix a magic state. If the fault-set law gives no weight to fault
sets meeting the towers of the supplied pairs, those towers leave no error
(`SingleShotCirc.pairTowerAnc_eq_zero_of_forall_notMem`) and the supply hypothesis holds with
`δ = 0` (`SingleShotCSS.CSSProtocol.MagicSupply.of_quiet`).

## Main statements

* `SingleShotCirc.pairTowerAnc_eq_zero_of_forall_notMem`: a tower whose residual vanishes without
  faults and whose fault path is empty leaves no error.
* `FTQCLean.Tower.isDensity_cssPairInRho`: the encoding of a logical density matrix of a pair is
  a density matrix.
* `SingleShotBlocks.Phys.Spec.isProbDist_physAdaptLawIn`: on density matrices the intermediate
  law with adaptive final bases is a probability law.
* `SingleShotCSS.TowerSupply`: the supply condition on a set of towers of a family, each modulo
  its own subspace, with failure probability at most `δ`; `SingleShotCSS.TowerSupply.of_quiet`,
  its fault-free case, and `SingleShotCSS.TowerSupply.of_quality`, its proof for towers with a
  quality.
* `FTQCLean.Tower.PairTower.leastFail`, `FTQCLean.Tower.PairTower.Quality.least`,
  `FTQCLean.Tower.PairTower.Quality.top`: the least failure event of a tower, for which every
  quality holds, and the quality modulo the whole space.
* `SingleShotCSS.CSSProtocol.MagicSupply.of_quiet`: fault-free delivery satisfies the supply
  hypothesis with `δ = 0`.
* `SingleShotCSS.TowerSupply.constKernel`, `SingleShotCSS.CSSProtocol.MagicSupply.constKernel`:
  the supply condition for a kernel choosing fixed cell faults holds for the kernel of the
  strategies of these faults.
* `SingleShotCSS.CSSProtocol.tvDist_physAdaptLawM_supplied_le`: under the tower bound, the
  intermediate law of a menu of towers, Steane towers of preparations except at the supplied
  towers, which may be any towers with the enumerator bound, with supplied states and residual
  subspaces there, under the supply condition, with adaptively chosen branches and towers
  (`Phys.Spec.physAdaptLawM`), and cell faults chosen by a
  causal strategy of the adversary, is within `ε + δ` of the signed logical law of the pair states
  of the chosen branch.
* `SingleShotCSS.CSSProtocol.tvDist_physAdaptLawG_suppliedRho_le`: the case of the preparations
  of the protocol, with the towers fixed, under the supply hypothesis `MagicSupply`, with
  adaptively chosen branches (final bases, frame maps and supplied states), for a rule fixing
  the branch chosen on every record and a normalized law.
* `SingleShotCSS.CSSProtocol.tvDist_physAdaptLawIn_suppliedRho_le`: under the tower bound and the
  supply hypothesis, the intermediate law `Phys.Spec.physAdaptLawIn` on the delivered states, with
  final bases chosen by a causal rule, is within `ε + δ` of the signed logical law of the delivered
  states read in the chosen bases.

**Scope restriction:** the supplied states are assumed, not produced, unless the supplied towers
have a quality (`TowerSupply.of_quality`). The hypothesis `MagicSupply` assumes that each supplied
state `σ c` arrives encoded by the two networks of its pair at the output of the tower of its pair,
with a Pauli error supported, up to the stabilizers of the code on both blocks, in the bad region of
that tower, outside an event of weight at most `δ`. This is a condition on the fault-set law and the
adversary's kernel jointly. The fault-free delivery is the special case `MagicSupply.of_quiet`, with
`δ = 0`, and no other instance is exhibited. In Gottesman (`arXiv:1310.2984v3`, §6, lines 447–449,
and line 573) the magic ancilla is made by a noisy concatenated-code preparation unencoded level by
level, which fails with a small probability and otherwise leaves local stochastic noise on it; that
production is not formalised here. The towers of the supplied pairs are still counted in the space
and location bounds. The adaptive choices (final bases, frame maps and supplied states, with the set
of supplied pairs fixed) take no time step, location or noise. The restrictions of
`FTQCLean/FT/ConstantOverhead/HGP/AdaptiveRead.lean` otherwise apply. Documented in
`docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix

/-! ### A tower without faults leaves no error -/

namespace SingleShotCirc

open CircuitMemory ConstantOverheadJointNoise FTQCLean.Tower FTQCLean.Tower.Steane

variable {Out P : Type} {N : ℕ} {α C : Type*}

/-- **A tower without faults leaves no error**: if the residual of the tower `k` of a family `Z`
of towers vanishes without faults, and the fault path of a sample contains no location of that
tower, its residual error on the sample vanishes. -/
theorem pairTowerAnc_eq_zero_of_forall_notMem {Z : Fin N → PairTower Out P}
    {ω : JointSampleOf (towerCircs Z) α C} {k : Fin N} (h0 : ∀ s, (Z k).res 0 s = 0)
    (hk : ∀ l, (Sum.inr ⟨k, l⟩ : JointLoc (towerCircs Z) α) ∉ ω.1.1) :
    pairTowerAnc Z ω k = 0 := by
  have hp : towerPath ω.1.1 k = ∅ :=
    eq_empty_of_forall_notMem fun l hl => hk l (mem_towerPath.1 hl)
  have hF : towerFault ω.1.1 ω.1.2.2 k = 0 := funext fun l => by simp [towerFault, hp]
  rw [pairTowerAnc, hF, h0, map_zero]

end SingleShotCirc

/-! ### The encoding of a logical density matrix is a density matrix -/

namespace FTQCLean.Tower

open scoped ComplexOrder

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The encoding of a logical state of a pair is a state**: for a density matrix `σ` of the
logical qubits of the two blocks, `cssPairInRho C σ` is a density matrix. -/
theorem isDensity_cssPairInRho (C : CSSCode Q)
    {σ : Matrix (cssLogPiv C ⊕ cssLogPiv C → F2) (cssLogPiv C ⊕ cssLogPiv C → F2) ℂ}
    (hσ : MTower.IsDensity σ) : MTower.IsDensity (cssPairInRho C σ) where
  psd := ((posSemidef_submatrix_equiv _).2 hσ.psd).mul_mul_conjTranspose_same _
  trace_eq := by
    rw [cssPairInRho, trace_netRho _ _ _ (netSplit_cssPair C).sub, ← hσ.trace_eq]
    exact Equiv.sum_comp _ fun u => σ u u

/-! ### The least failure event of a tower -/

section LeastFail

open CircuitMemory

variable {Out P : Type} [Fintype P]

/-- **The least failure event of a tower modulo `Sp`**: the fault paths on which some admissible
faults and some record of positive probability leave a residual error of the output that is not
supported in the bad region of the gadget modulo `Sp`. -/
def PairTower.leastFail (Z : PairTower Out P) (Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2))
    (Φ : Finset Z.out.circ.Loc) : Prop :=
  ¬ ∀ F, Z.out.circ.frag.Adm Φ F → ∀ s, Z.out.circ.frag.recLaw s ≠ 0 →
    SmallSetFlip.IsSupportedMod (Sp.comap (pairSymp (Q := P)).toLinearMap)
      (Z.res F s) (sympRegion (Z.gadget.region Φ))

open Classical in
/-- **A quality holds for the least failure event**: the least failure event is contained in
every failure event for which the tower is sound, so its probability obeys the same bound. -/
theorem PairTower.Quality.least {Z : PairTower Out P}
    {Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)} {fail : Finset Z.out.circ.Loc → Prop}
    [DecidablePred fail] {θ c : ℝ} {φ : ℝ → ℝ} (h : Z.Quality Sp fail θ c φ) :
    Z.Quality Sp (Z.leastFail Sp) θ c φ where
  sound _ F hF hf s hs := by
    rw [PairTower.leastFail, not_not] at hf
    exact hf F hF s hs
  enumerator_bad_le := h.enumerator_bad_le
  fail_le {_} _ {μ} {Φ} _ hμ hp hθ hΦ := by
    refine (sum_le_sum_of_subset_of_nonneg (fun ω hω => mem_filter.2 ⟨mem_univ _, ?_⟩)
      fun ω _ _ => hμ ω).trans (h.fail_le hμ hp hθ hΦ)
    have h' := (mem_filter.1 hω).2
    rw [PairTower.leastFail] at h'
    by_contra hf
    exact h' fun F hF s hs => h.sound _ F hF hf s hs

open Classical in
/-- **The quality modulo the whole space**: every residual is supported in every region modulo
the whole space, so the least failure event is empty, and a tower has the quality modulo the
whole space as soon as the bad family of every output qubit has enumerator at most `c p` below
the threshold and the failure bound is nonnegative there. -/
theorem PairTower.Quality.top {Z : PairTower Out P} {θ c : ℝ} {φ : ℝ → ℝ}
    (henum : ∀ (o : P ⊕ P) {p : ℝ}, 0 ≤ p → p ≤ θ →
      (Z.gadget.bad o).enumerator (fun _ => p) ≤ c * p)
    (hφ : ∀ p, 0 ≤ p → p ≤ θ → 0 ≤ φ p) : Z.Quality ⊤ (Z.leastFail ⊤) θ c φ := by
  have hnf : ∀ Φ, ¬ Z.leastFail ⊤ Φ := fun Φ => by
    rw [PairTower.leastFail, not_not]
    exact fun F _ s _ => ⟨Z.res F s, Submodule.mem_top, fun q hq =>
      absurd (by rw [ZModModule.add_self]; rfl) hq⟩
  refine ⟨fun Φ F hF _ s hs => ?_, henum, fun {_} _ {μ} {Φ} {p} _ hp hθ _ => ?_⟩
  · have h := hnf Φ
    rw [PairTower.leastFail, not_not] at h
    exact h F hF s hs
  rw [filter_false_of_mem fun ω _ => hnf (Φ ω), sum_empty]
  exact hφ p hp hθ

end LeastFail

end FTQCLean.Tower

/-! ### The intermediate law with adaptive final bases is a probability law -/

namespace SingleShotBlocks.Phys.Spec

open CSSInput CSSTower ComposableFT ConstantOverheadJointNoise FTQCLean.Tower SingleShotCirc HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law with adaptive final bases on density matrices is a probability law**,
for a causal rule `χ`, a fault-set law `w` local stochastic of some rate and a kernel `κP` of
probability laws: it is a mixture of the adaptive laws of the engine on the residual-conjugated
pair states (`Spec.isProbDist_adaptLawI`). -/
theorem isProbDist_physAdaptLawIn
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] [Fintype O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {χ : (fin → O) → Fin B → Bool} {rk : Fin B → ℕ}
    (hχ : CausalRead χ rk) {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι))
    (n : Fin (Nt + Ni) → ℕ)
    {ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hρ : ∀ c, MTower.IsDensity (ρ c)) {p : ℝ}
    {w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ}
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    IsProbDist (E.physAdaptLawIn decS decS₁ Γ rd fin χ X n ρ w κP) :=
  isProbDist_mixture
    ⟨jointWeightRec_nonneg hw (fun Ψ _ => hκ0 Ψ), sum_jointWeightRec hw (fun Ψ _ => hκ1 Ψ)⟩ fun _ =>
    E.isProbDist_adaptLawI decS decS₁ Γ rd fin hχ
      (isDensity_outExt E.pairIn (isDensity_conjSigma _ hρ)) _

end SingleShotBlocks.Phys.Spec

/-! ### Supplied states at the pairs -/

namespace SingleShotCSS

open SingleShotBlocks SingleShotBlocks.Phys HGPSSF CircuitMemory FTQCLean FTQCLean.Tower
  ComposableFT ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc CSSInput

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

section TowerSupply

variable {Out : Type} {N : ℕ} {Z : Fin N → PairTower Out (Qb κ ι)} {M : Finset (Fin N)}
  {α C : Type} [Fintype α] [DecidableEq α] [Fintype C]

open Classical in
/-- **Supplied towers with failure probability at most `δ`**: the samples of the joint noise of
the family `Z` of towers, under the fault-set law `w` and the adversary's kernel `κP`, which sees
the records of the towers, on which the residual error of some tower `t ∈ M` is not supported in
the bad region of that tower modulo its subspace `Sp t` weigh at most `δ`. It constrains `w` and
`κP` jointly. With `δ = 0` the residual errors are so supported on every sample of nonzero
weight. It holds for towers with a quality modulo `Sp t` (`TowerSupply.of_quality`), and for
towers without faults (`TowerSupply.of_quiet`). -/
def TowerSupply (Sp : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Z : Fin N → PairTower Out (Qb κ ι)) (M : Finset (Fin N))
    (w : Finset (JointLoc (towerCircs Z) α) → ℝ)
    (κP : Finset (JointLoc (towerCircs Z) α) → TowerRec (towerCircs Z) →
      C × TowerChoice (towerCircs Z) → ℝ)
    (δ : ℝ) : Prop :=
  ∑ ω : JointSampleOf (towerCircs Z) α C with
      ¬ ∀ t ∈ M, SmallSetFlip.IsSupportedMod (Sp t) (pairTowerAnc Z ω t)
        (pairRegion (pairTowerReg Z ω t)),
    jointWeightRec w κP ω ≤ δ

omit [DecidableEq κ] [DecidableEq ι] in
open Classical in
/-- **Fault-free towers are supplied towers**: if the residual of every tower `t ∈ M` vanishes
without faults and the fault-set law `w` gives weight `0` to every fault set that contains a
location of such a tower, then on every sample of nonzero weight those towers leave no error
(`pairTowerAnc_eq_zero_of_forall_notMem`), and `TowerSupply` holds with `δ = 0` for every family
of subspaces and every kernel `κP`. -/
theorem TowerSupply.of_quiet
    (Sp : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (h0 : ∀ t ∈ M, ∀ s, (Z t).res 0 s = 0) {w : Finset (JointLoc (towerCircs Z) α) → ℝ}
    (κP : Finset (JointLoc (towerCircs Z) α) → TowerRec (towerCircs Z) →
      C × TowerChoice (towerCircs Z) → ℝ)
    (h : ∀ Φ : Finset (JointLoc (towerCircs Z) α), w Φ ≠ 0 → ∀ t ∈ M, ∀ l,
      (Sum.inr ⟨t, l⟩ : JointLoc (towerCircs Z) α) ∉ Φ) :
    TowerSupply Sp Z M w κP 0 := by
  unfold TowerSupply
  refine (Finset.sum_eq_zero fun ω hω => ?_).le
  by_contra hω0
  refine (mem_filter.1 hω).2 fun t ht => ?_
  rw [pairTowerAnc_eq_zero_of_forall_notMem (h0 t ht)
    (h _ (left_ne_zero_of_mul (left_ne_zero_of_mul hω0)) t ht)]
  exact ⟨0, zero_mem _, fun q hq => absurd (by simp) hq⟩

omit [DecidableEq κ] [DecidableEq ι] in
open Classical in
/-- **Towers with a quality are supplied towers** (Gottesman `arXiv:1310.2984v3`, Section 7,
l.573: the ancilla fails with a small probability and otherwise carries local stochastic noise).
Let every tower `t ∈ M` have the quality (`FTQCLean.Tower.PairTower.Quality`) modulo `Sp t` with
threshold `θ`, constant `c` and failure bound `φ t`, let the fault-set law `w` be local stochastic
of rate `0 ≤ p ≤ θ` and the kernel `κP` a kernel of probability laws. Then the towers of `M` are
supplied with failure probability at most `∑ t ∈ M, φ t p`: outside the failure event of a tower
its residual error is supported in its bad region modulo `Sp t` on every record of positive
probability, and the fault path of each tower is local stochastic of rate `p` under the joint
law (`isLocalStochasticSet_towerPath_jointWeightRec`). -/
theorem TowerSupply.of_quality
    {Sp : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)}
    {fail : ∀ t, Finset (Z t).out.circ.Loc → Prop} [∀ t, DecidablePred (fail t)]
    {θ c p : ℝ} {φ : Fin N → ℝ → ℝ} (hQ : ∀ t ∈ M, (Z t).Quality (Sp t) (fail t) θ c (φ t))
    (hp : 0 ≤ p) (hθ : p ≤ θ) {w : Finset (JointLoc (towerCircs Z) α) → ℝ}
    (hw : IsLocalStochastic w fun _ => p)
    {κP : Finset (JointLoc (towerCircs Z) α) → TowerRec (towerCircs Z) →
      C × TowerChoice (towerCircs Z) → ℝ}
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1) :
    TowerSupply Sp Z M w κP (∑ t ∈ M, φ t p) := by
  have hμ0 : ∀ ω : JointSampleOf (towerCircs Z) α C, 0 ≤ jointWeightRec w κP ω :=
    jointWeightRec_nonneg hw hκ0
  have hsub : ∀ ω : JointSampleOf (towerCircs Z) α C, (¬ ∀ t ∈ M,
      SmallSetFlip.IsSupportedMod (Sp t) (pairTowerAnc Z ω t) (pairRegion (pairTowerReg Z ω t))) →
      jointWeightRec w κP ω ≠ 0 → ω ∈ M.biUnion (fun t => univ.filter
        fun ω : JointSampleOf (towerCircs Z) α C => fail t (towerPath ω.1.1 t)) := by
    intro ω hω hne
    obtain ⟨t, ht, hns⟩ := not_forall₂.1 hω
    refine mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    by_contra hf
    exact hns (isSupportedMod_pairSymp ((hQ t ht).sound (towerPath ω.1.1 t)
      (towerFault ω.1.1 ω.1.2.2 t) (adm_towerFault ω.1.1 ω.1.2.2 t) hf (ω.2 t)
      fun hr => hne (jointWeightRec_eq_zero_of_rec t ω hr)))
  calc ∑ ω : JointSampleOf (towerCircs Z) α C with
        ¬ ∀ t ∈ M, SmallSetFlip.IsSupportedMod (Sp t) (pairTowerAnc Z ω t)
          (pairRegion (pairTowerReg Z ω t)), jointWeightRec w κP ω
      = ∑ ω ∈ (univ.filter fun ω : JointSampleOf (towerCircs Z) α C => ¬ ∀ t ∈ M,
          SmallSetFlip.IsSupportedMod (Sp t) (pairTowerAnc Z ω t)
            (pairRegion (pairTowerReg Z ω t))) with jointWeightRec w κP ω ≠ 0,
          jointWeightRec w κP ω := (sum_filter_ne_zero _).symm
    _ ≤ ∑ ω ∈ M.biUnion (fun t => univ.filter fun ω : JointSampleOf (towerCircs Z) α C =>
          fail t (towerPath ω.1.1 t)), jointWeightRec w κP ω :=
        sum_le_sum_of_subset_of_nonneg (fun ω h => hsub ω (mem_filter.1 (mem_filter.1 h).1).2
          (mem_filter.1 h).2) fun ω _ _ => hμ0 ω
    _ ≤ ∑ t ∈ M, ∑ ω with fail t (towerPath ω.1.1 t), jointWeightRec w κP ω :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hμ0
    _ ≤ ∑ t ∈ M, φ t p := sum_le_sum fun t ht =>
        (hQ t ht).fail_le hμ0 hp hθ (isLocalStochasticSet_towerPath_jointWeightRec hw hκ1 t)

end TowerSupply

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **Supplied towers under the kernel of fixed cell faults**: the event of `TowerSupply` does not
involve the cell faults, so it has the same weight under a kernel `κP` choosing the cell faults
and under the kernel `Phys.Spec.constKernel` of the strategies of these fixed cell faults. -/
theorem TowerSupply.constKernel {B T Nt Ni : ℕ}
    (E : Phys.Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ)) {Out : Type} {N : ℕ}
    {Sp : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)}
    {Z : Fin N → PairTower Out (Qb κ ι)} {M : Finset (Fin N)}
    {w : Finset (JointLoc (towerCircs Z) E.Cells) → ℝ}
    {κP : Finset (JointLoc (towerCircs Z) E.Cells) → TowerRec (towerCircs Z) →
      (E.Cells → Fault) × TowerChoice (towerCircs Z) → ℝ} {δ : ℝ}
    (hq : TowerSupply Sp Z M w κP δ) : TowerSupply Sp Z M w (E.constKernel κP) δ := by
  unfold TowerSupply at hq ⊢
  rw [E.sum_filter_jointWeightRec_constKernel w κP fun _ => Iff.rfl]
  exact hq

namespace CSSProtocol

variable {B Nt Ni : ℕ} (Pr : CSSProtocol H B Nt Ni)

/-- **The delivered pair states**: the states `(Pr.prep c).ρ` of the protocol, except at the
pairs `c ∈ M`, which receive the encoding `cssPairInRho (σ c)` of a supplied logical state `σ c`
of their two blocks. A pair `c` is either the ancilla pair `Fin.castAdd Ni k` of the gate `k` or
the initial pair `Fin.natAdd Nt j`; both kinds may be supplied. -/
noncomputable def suppliedRho (M : Finset (Fin (Nt + Ni)))
    (σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ) :
    Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ :=
  fun c => if c ∈ M then cssPairInRho (hgpEngineCode H) (σ c) else (Pr.prep c).ρ

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The supply hypothesis with failure probability at most `δ`** (Gottesman
`arXiv:1310.2984v3`, §6, l.573: the ancilla arrives with local stochastic noise): the towers of
the supplied pairs `c ∈ M` (gate pairs or initial pairs) are supplied towers (`TowerSupply`) for
the fault-set law `w` and the adversary's kernel `κP` read on the locations of the towers of the
protocol: outside an event of weight at most `δ`, the residual error of the tower of every
supplied pair is supported in the bad region of that tower modulo the stabilizers of the code on
both blocks. It constrains `w` and `κP` jointly. The fault-free delivery is the case
`MagicSupply.of_quiet`, with `δ = 0`. -/
structure MagicSupply {C : Type} [Fintype C] (M : Finset (Fin (Nt + Ni))) (w : Finset Pr.Loc → ℝ)
    (κP : Finset Pr.Loc → TowerRec Pr.jointTowers → C × TowerChoice Pr.jointTowers → ℝ)
    (δ : ℝ) : Prop where
  supported : TowerSupply (fun _ => pairCodeStab H)
    (fun k => Steane.steanePT (Pr.prep k).X Pr.level) M
    (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
    (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)) δ

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Fault-free delivery is a supply**: if the fault-set law `w` gives weight `0` to every fault
set that contains a location of the tower of a supplied pair `c ∈ M`, then the supply hypothesis
holds with `δ = 0` for every kernel `κP` (`TowerSupply.of_quiet`): the residual of a Steane tower
vanishes without faults. -/
theorem MagicSupply.of_quiet {C : Type} [Fintype C] {M : Finset (Fin (Nt + Ni))}
    {w : Finset Pr.Loc → ℝ}
    (κP : Finset Pr.Loc → TowerRec Pr.jointTowers → C × TowerChoice Pr.jointTowers → ℝ)
    (h : ∀ Φ : Finset (JointLoc Pr.jointTowers Pr.Cells),
      w (Pr.protocolLocEquiv.finsetCongr Φ) ≠ 0 → ∀ c ∈ M, ∀ l,
        (Sum.inr ⟨c, l⟩ : JointLoc Pr.jointTowers Pr.Cells) ∉ Φ) :
    Pr.MagicSupply M w κP 0 :=
  ⟨TowerSupply.of_quiet _ (fun c _ s => (by
    rw [OutCirc.residual, Frag.outFrame_zero_zero, Frag.flip_zero, add_zero, map_zero, zero_add,
      ZModModule.add_self] :
      (Steane.tower (Pr.prep c).X Pr.level).residual
        (Steane.towerFr (Pr.prep c).X Pr.level) 0 s = 0))
    _ h⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The supply hypothesis under the kernel of fixed cell faults**: the supply hypothesis for a
kernel `κP` choosing the cell faults holds, with the same `δ`, for the kernel
`Phys.Spec.constKernel` of the strategies of these fixed cell faults
(`TowerSupply.constKernel`). -/
theorem MagicSupply.constKernel {M : Finset (Fin (Nt + Ni))} {w : Finset Pr.Loc → ℝ}
    (hinj : Function.Injective (Sum.elim Pr.init₁ Pr.init₂)) (d : Pr.PhysData)
    {κP : Finset Pr.Loc → TowerRec Pr.jointTowers →
      (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ} {δ : ℝ}
    (hq : Pr.MagicSupply M w κP δ) : Pr.MagicSupply M w ((Pr.physSpec hinj d).constKernel κP) δ :=
  ⟨hq.supported.constKernel (Pr.physSpec hinj d)⟩

/-- The delivered states are density matrices when the supplied logical states are. -/
theorem isDensity_suppliedRho {M : Finset (Fin (Nt + Ni))}
    {σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ}
    (hσ : ∀ c ∈ M, MTower.IsDensity (σ c)) (c : Fin (Nt + Ni)) :
    MTower.IsDensity (Pr.suppliedRho M σ c) := by
  rw [suppliedRho]
  split_ifs with hc
  · exact isDensity_cssPairInRho _ (hσ c hc)
  · exact (Pr.prep _).isDensity

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot in
/-- **The physical circuit of a protocol fed by a menu of preparations, with supplied states at some
towers and adaptively chosen branches, is close to the signed logical law** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §§5–7, and §6, l.441–449, with the correction chosen from earlier
outcomes). The hypotheses on the protocol and the tower bound are those of
`tvDist_physAdaptLawIn_suppliedRho_le`. The noise is on the locations of a menu of `N ≤ 2 (Nt + Ni)`
towers `Z t`; outside a set `Mg` of supplied towers, `Z t` is the Steane tower of a preparation
`Y t` without syndrome, and a supplied tower is any tower whose bad family obeys the enumerator
bound `badConst p` of the Steane towers below `pairThreshold`. Tower `t` is assigned to the pair
slot `slot t`, at most two towers to each slot. Branch `b` has final bases `basb b`, frame maps
`Γb b` preserving the stabilizer with gate actions `M b` of the read-out, reads the pair of slot `c`
from the menu tower `pick b c`, assigned to slot `c`, and has pair states `ρb b c`: the state of the
preparation `Y (pick b c)` when that tower is not in the set `Mg` of supplied towers, and the
encoding `cssPairInRho σ` of a logical density matrix `σ` when it is. Each supplied tower `t` has a
residual subspace `SpM t`, whose elements have zero syndrome on both blocks and fix the pair states
read from that tower (`hfixM`). The supplied towers satisfy `TowerSupply` modulo `SpM` with failure
probability at most `δ`, where `ε + δ < 1`; this is a hypothesis, proved by `TowerSupply.of_quality`
for towers with a quality. The branch `sel r` is chosen on every record `r`, the rule `χ` on the
read-outs of the controllers of the branches fixes it (`hχ`), and the law with these branches is
normalized on every sample of positive weight (`hnorm`). The adversary's kernel `κP` sees the fault
path and the ideal records of the towers, and chooses the faults of the towers and a causal strategy
of the cell faults (`Phys.Spec.Strategy`), which sees the outcomes of the engine of strictly earlier
rounds and neither the outcomes of the same or later rounds nor the quantum state. Then the
intermediate law `Phys.Spec.physAdaptLawM` is within `ε + δ` in total variation of the law whose
probability of the read-outs `o` is the signed pushforward of the coefficients of the tensor product
of the pair states of the branch `χ o` along its carried frames `Phys.Spec.pairFrameOut` and its
shifted logical run `Phys.Spec.pairLogicalOut`, each final read-out reduced to the component of the
final basis of its block in that branch; that law is a probability law. This is
`Phys.Spec.tvDist_physAdaptLawM_le` with the residual subspaces `SpM t` at the supplied towers and
those of the preparations elsewhere, the supplied towers being the towers whose support is part of
the good event; their quality modulo the whole space and the quality of the Steane towers are taken
with the least failure events (`PairTower.leastFail`). -/
theorem tvDist_physAdaptLawM_supplied_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j)
    ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε δ : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε)
    (hε : ε + δ < 1)
    (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (hNt : 0 < Nt)
    (hsyn : ∀ c, (Pr.prep c).SynFree) (d : Pr.PhysData)
    (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (hfin : ∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1)
    {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    (M : β → Fin Nt → (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (logRead H).prod (logReadZ H) (Γb b j v) = M b j ((logRead H).prod (logReadZ H) v))
    {χ : (Fin Nt → LogX H × LogZ H) × (fin → LogX H × LogZ H) → β}
    {sel : ((Pr.physSpec hs.1 d).Lab → Bool) → β}
    (hχ : IsRuleFix ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B) (ssfDecS₁ H)
      ((logRead H).prod (logReadZ H)) fin basb Γb) χ sel)
    {N : ℕ} (hN : N ≤ 2 * (Nt + Ni)) (Y : Fin N → PairPrep H) (hY : ∀ t, (Y t).SynFree)
    (slot : Fin N → Fin (Nt + Ni)) (hslot : ∀ c, #(univ.filter fun t => slot t = c) ≤ 2)
    (pick : β → Fin (Nt + Ni) ↪ Fin N) (hpick : ∀ b c, slot (pick b c) = c)
    (Mg : Finset (Fin N)) (Z : Fin N → PairTower Unit (Qb κ ι))
    (hZ : ∀ t ∉ Mg, Z t = Steane.steanePT (Y t).X Pr.level)
    (SpM : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpM : ∀ t ∈ Mg, ∀ v ∈ SpM t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (hEM : ∀ t ∈ Mg, ∀ (o : Qb κ ι ⊕ Qb κ ι) {q : ℝ}, 0 ≤ q → q ≤ Steane.pairThreshold →
      ((Z t).gadget.bad o).enumerator (fun _ => q) ≤ Steane.badConst * q)
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρM : ∀ b c, pick b c ∈ Mg → ∃ σ : Matrix (cssLogPiv (hgpEngineCode H) ⊕
        cssLogPiv (hgpEngineCode H) → F2) (cssLogPiv (hgpEngineCode H) ⊕
          cssLogPiv (hgpEngineCode H) → F2) ℂ,
      MTower.IsDensity σ ∧ ρb b c = cssPairInRho (hgpEngineCode H) σ)
    (hρY : ∀ b c, pick b c ∉ Mg → ρb b c = (Y (pick b c)).ρ)
    (hfixM : ∀ b c, pick b c ∈ Mg → ∀ v ∈ SpM (pick b c), pairSymp.symm v ∈ stateStab (ρb b c))
    (w : Finset (JointLoc (towerCircs Z) Pr.Cells) → ℝ)
    (hw : IsLocalStochastic w (fun _ => p))
    (κP : Finset (JointLoc (towerCircs Z) Pr.Cells) → TowerRec (towerCircs Z) →
      (Pr.physSpec hs.1 d).Strategy × TowerChoice (towerCircs Z) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1)
    (hq : TowerSupply SpM Z Mg w κP δ)
    (hnorm : ∀ ω : JointSampleOf (towerCircs Z) Pr.Cells (Pr.physSpec hs.1 d).Strategy,
      jointWeightRec w κP ω ≠ 0 →
      ∑ o, (Pr.physSpec hs.1 d).adaptLawG ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B)
          (ssfDecS₁ H) ((logRead H).prod (logReadZ H)) fin basb Γb) basb sel
        (fun b => outExt (Pr.physSpec hs.1 d).pairIn (conjSigma
          (fun c => (Pr.physSpec hs.1 d).towerRes Z ω.1.1 ω.1.2.2 ω.2 (pick b c)) (ρb b)))
        (fun r l => (Pr.physSpec hs.1 d).faultOf ((Pr.physSpec hs.1 d).cellFault
          ω.1.1 (ω.1.2.1.val r)) 0 l.val) o = 1) :
    IsProbDist (fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
      (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
          (bitPairVec x z) k,
        fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
          ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ∧
    tvDist
      ((Pr.physSpec hs.1 d).physAdaptLawM (ssfDecS H B) (ssfDecS₁ H)
        ((logRead H).prod (logReadZ H)) fin basb Γb sel Z pick ρb w κP)
      (fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
        (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
              TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ≤ ε + δ := by
  have hd : (Pr.physSpec hs.1 d).DataLive :=
    (Pr.physSpec hs.1 d).dataLive_of_schedOcc fun k => (hs.2.1 k).1
  have hL : (Pr.physSpec hs.1 d).LinkLive :=
    (Pr.physSpec hs.1 d).linkLive_of_schedOcc hs.2.2
  -- The residual subspace of a menu tower: `SpM t` at a supplied tower, the residual subspace of
  -- its preparation otherwise.
  let SpY : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :=
    fun t => if t ∈ Mg then SpM t else (Y t).Sp
  have hSpY : ∀ t, ∀ v ∈ SpY t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := fun t => by
    simp only [SpY]
    split_ifs with ht
    · exact hSpM t ht
    · exact (hY t).halves
  have hρ : ∀ b c, MTower.IsDensity (ρb b c) := fun b c => by
    by_cases hc : pick b c ∈ Mg
    · obtain ⟨σ, hσ, e⟩ := hρM b c hc
      exact e ▸ isDensity_cssPairInRho _ hσ
    · exact hρY b c hc ▸ (Y _).isDensity
  have hsupp : ∀ b c x z, ppCoef (ρb b c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 := fun b c => by
    by_cases hc : pick b c ∈ Mg
    · obtain ⟨σ, -, e⟩ := hρM b c hc
      rw [e]
      exact fun x z hxz => halves_of_ppCoef_netRho_ne_zero _ hxz
    · rw [hρY b c hc]
      exact (hY _).2
  refine (Pr.physSpec hs.1 d).tvDist_physAdaptLawM_le (h N hN) hε rfl rfl hd hL
    (Pr.pairSynFree_physSpec hs.1 d hsyn) (ssfDecS H B) (ssfDecS_spec B)
    (ssfDecS₁ H) ssfDecS₁_spec
    (Pr.card_effXC_le hD hcn hrn hs.1 d) (Pr.card_effZC_le hD hcn hrn hs.1 d)
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effXC_le hs.1 d e))
    (fun e => (card_filter_univ_congr _ _ _ _ _).trans_le (Pr.mult_effZC_le hs.1 d e))
    basb Γb hΓS hΓ0 (logRead H) (logReadZ H)
    (fun s hs => Prod.ext (logRead_stab s hs) (logReadZ_stab s hs))
    (fun _ hv => logRead_eq_zero_of_x hv) (fun _ hv => logReadZ_eq_zero_of_z hv)
    TeleChain.linkXZ (TeleChain.prod_linkSymp _ _ (fun _ hv => logRead_eq_zero_of_x hv)
      (fun _ hv => logReadZ_eq_zero_of_z hv)) M hM fin
    (fun m hm => ⟨(hfin m hm).1, (Pr.physSpec hs.1 d).endLive_of_schedOcc (Nat.mul_add _ _ _) hNt
      (hfin m hm).2⟩) hχ Z SpY hSpY slot hslot pick hpick ρb hρ hsupp w hw κP hκ0 hκ1 Mg
    (fun t => (Z t).leastFail (if t ∈ Mg then ⊤ else SpY t)) (fun t => ?_) ?_ ?_ hnorm
  · split_ifs with ht
    · exact PairTower.Quality.top (hEM t ht) fun q hq _ => steaneTowerFail_nonneg _ _ hq
    · rw [hZ t ht, show SpY t = (Y t).Sp from ite_eq_right ht]
      exact (quality_steanePT (Y t).isTowerPrep Pr.level (Y t).h0).least
  · have hS : ∀ t ∈ Mg, SpY t = SpM t := fun t ht => ite_eq_left ht
    refine Eq.trans_le (sum_congr (filter_congr ?_) fun _ _ => rfl) hq
    exact fun ω _ => not_congr (forall₂_congr fun t ht => by rw [hS t ht]; exact Iff.rfl)
  intro ω hω hg b c
  have h1 := (hg (ω.1.2.1.val fun _ => false) b (Γb b) (hΓS b)).1 c
  rw [Fin.append_castAdd_natAdd (f := fun c => SpY (pick b c))] at h1
  rw [pairTowerAnc_pull Z (pick b), pairTowerReg_pull Z (pick b),
    SingleShotBlocks.Phys.Spec.pairTowerAnc_engSample,
    SingleShotBlocks.Phys.Spec.pairTowerReg_engSample] at h1
  simp only [SpY] at h1 ⊢
  by_cases hc : pick b c ∈ Mg
  · rw [ite_eq_left hc] at h1 ⊢
    exact hfixM b c hc _ h1
  · rw [ite_eq_right hc] at h1 ⊢
    rw [hρY b c hc]
    exact (Y _).fix _ h1

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Relation SingleShot in
/-- **The physical circuit of a protocol on supplied states with adaptively chosen branches is
close to the signed logical law** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, with the
states of the pairs `c ∈ Mg` supplied, and §6, l.441–449, with the correction chosen from earlier
outcomes). The hypotheses on the protocol, the tower bound and the supply, with failure
probability at most `δ` and `ε + δ < 1`, are those of `tvDist_physAdaptLawIn_suppliedRho_le`.
Branch `b` has final bases `basb b`, frame maps `Γb b`
preserving the stabilizer with gate actions `M b` of the read-out, and supplied logical density
matrices `σ b c` at the pairs `c ∈ Mg`; the set `Mg`, the towers and the states of the other
pairs are the same in every branch. The branch `sel r` is chosen on every record `r`, the rule
`χ` on the read-outs of the controllers of the branches (`Phys.Spec.branchCtrl`) fixes it
(`hχ`), and the law with these branches is normalized on every sample of positive weight
(`hnorm`). The adversary's kernel `κP` chooses the faults of the towers and a causal strategy of
the cell faults (`Phys.Spec.Strategy`), as in `tvDist_physAdaptLawM_supplied_le`. Then the
intermediate law `Phys.Spec.physAdaptLawG` on the delivered states `Pr.suppliedRho Mg (σ b)` is
within `ε + δ` in total variation of the law whose probability of the read-outs `o` is the signed
pushforward of the coefficients of the tensor product of the delivered states of the branch
`χ o` along its carried frames `Phys.Spec.pairFrameOut` and its shifted logical run
`Phys.Spec.pairLogicalOut`, each final read-out reduced to the component of the final basis of its
block in that branch; that law is a probability law. This is `tvDist_physAdaptLawM_supplied_le`
with the Steane towers of the preparations of the protocol as the menu, the identity pick in
every branch, the towers of the pairs of `Mg` as the supplied towers and the stabilizers of the
code on both blocks as their residual subspaces. -/
theorem tvDist_physAdaptLawG_suppliedRho_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j)
    ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε δ : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε)
    (hε : ε + δ < 1)
    (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (hNt : 0 < Nt)
    (hsyn : ∀ c, (Pr.prep c).SynFree) (d : Pr.PhysData)
    (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (hfin : ∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1)
    {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    (M : β → Fin Nt → (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (logRead H).prod (logReadZ H) (Γb b j v) = M b j ((logRead H).prod (logReadZ H) v))
    {χ : (Fin Nt → LogX H × LogZ H) × (fin → LogX H × LogZ H) → β}
    {sel : ((Pr.physSpec hs.1 d).Lab → Bool) → β}
    (hχ : IsRuleFix ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B) (ssfDecS₁ H)
      ((logRead H).prod (logReadZ H)) fin basb Γb) χ sel)
    (Mg : Finset (Fin (Nt + Ni)))
    (σ : β → Fin (Nt + Ni) →
      Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
        (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (hσ : ∀ b, ∀ c ∈ Mg, MTower.IsDensity (σ b c))
    (w : Finset Pr.Loc → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κP : Finset Pr.Loc → TowerRec Pr.jointTowers →
      (Pr.physSpec hs.1 d).Strategy × TowerChoice Pr.jointTowers → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1)
    (hq : Pr.MagicSupply Mg w κP δ)
    (hnorm : ∀ ω : JointSampleOf Pr.jointTowers Pr.Cells (Pr.physSpec hs.1 d).Strategy,
      jointWeightRec (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)) ω ≠ 0 →
      ∑ o, (Pr.physSpec hs.1 d).adaptLawG ((Pr.physSpec hs.1 d).branchCtrl (ssfDecS H B)
          (ssfDecS₁ H) ((logRead H).prod (logReadZ H)) fin basb Γb) basb sel
        (fun b => outExt (Pr.physSpec hs.1 d).pairIn (conjSigma
          ((Pr.physSpec hs.1 d).towerRes (fun k => Steane.steanePT (Pr.prep k).X Pr.level)
            ω.1.1 ω.1.2.2 ω.2) (Pr.suppliedRho Mg (σ b))))
        (fun r l => (Pr.physSpec hs.1 d).faultOf ((Pr.physSpec hs.1 d).cellFault
          ω.1.1 (ω.1.2.1.val r)) 0 l.val) o = 1) :
    IsProbDist (fun o => ppPush (sigmaTensor (Pr.suppliedRho Mg (σ (χ o)))) (fun x z =>
      (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
          (bitPairVec x z) k,
        fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
          ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ∧
    tvDist
      ((Pr.physSpec hs.1 d).physAdaptLawG (ssfDecS H B) (ssfDecS₁ H)
        ((logRead H).prod (logReadZ H)) fin basb Γb sel
        (fun k => Steane.steanePT (Pr.prep k).X Pr.level) (fun b => Pr.suppliedRho Mg (σ b))
        (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)))
      (fun o => ppPush (sigmaTensor (Pr.suppliedRho Mg (σ (χ o)))) (fun x z =>
        (fun k => (Pr.physSpec hs.1 d).pairFrameOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
            (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            ((Pr.physSpec hs.1 d).pairLogicalOut (Γb (χ o)) ((logRead H).prod (logReadZ H))
              TeleChain.linkXZ (M (χ o)) (bitPairVec x z) m.val.2))) o) ≤ ε + δ :=
  Pr.tvDist_physAdaptLawM_supplied_le hD hcn hrn h hε hs hNt hsyn d fin hfin basb Γb hΓS hΓ0 M hM
    hχ (by omega) Pr.prep hsyn id
    (fun c => by rw [show (univ.filter fun t => id t = c) = {c} by ext; simp]; simp)
    (fun _ => Function.Embedding.refl _) (fun _ _ => rfl) Mg _ (fun _ _ => rfl)
    (fun _ => pairCodeStab H) (fun _ _ _ hv => halves_of_mem_pairCodeStab hv)
    (fun t _ o _ hq hθ => (quality_steanePT (Pr.prep t).isTowerPrep Pr.level
      (Pr.prep t).h0).enumerator_bad_le o hq hθ) (fun b => Pr.suppliedRho Mg (σ b))
    (fun b c hc => ⟨σ b c, hσ b c hc, ite_eq_left hc⟩)
    (fun _ _ hc => ite_eq_right hc)
    (fun b c hc v hv => by
      rw [show Pr.suppliedRho Mg (σ b) c = _ from ite_eq_left hc]
      exact mem_stateStab_netRho_of_mem_pairCodeStab _ hv) _
    (Pr.isLocalStochastic_protocolLoc hw) _ (fun Ψ r x => hκ0 _ r x) (fun Ψ r => hκ1 _ r)
    hq.supported
    hnorm

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Relation SingleShot in
/-- **The physical circuit of a protocol on supplied states at some pairs, with adaptive final
bases, is close to the signed logical law** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7,
with the states of the pairs `c ∈ Mg`, gate pairs or initial pairs, supplied, and §6, l.441, with
the final bases chosen from earlier read-outs). Let the tower bound of the protocol hold at rate `p`
and target `ε`, every bit and check of `H` having degree at most `D ≥ 1`, and let the schedule
be well formed with at least one gate and the preparations without syndrome. Let the pair states be
the delivered states `Pr.suppliedRho Mg σ`, with density matrices `σ c` of the logical qubits of the
supplied pairs, and let the residual error of the tower of every supplied pair be supported, up to
the stabilizers of the code on both blocks, in the bad region of that tower outside an event of
weight at most `δ`, where `ε + δ < 1` (`MagicSupply`). Let the final basis of every block be
chosen by a rule `χ` on the controller's read-outs, causal for the ranks `rk` (`Phys.CausalRead`).
Then the intermediate law `Phys.Spec.physAdaptLawIn` of the physical circuit on the delivered
states, with the controller of the protocol and the final bases chosen by `χ`, is within `ε + δ` in
total variation of the law whose
probability of the read-outs `o` is the signed pushforward of the phase-point coefficients of the
tensor product of the delivered states along the shifted logical run of the read-outs
(`Phys.Spec.pairLogicalOut`), each final read-out reduced to the component of the basis `χ o` of its
block; that law is a probability law. With the constant rule of the final bases of `d` this is the
law `Phys.Spec.physLawIn` (`Phys.Spec.physAdaptLawIn_const`). The ordinary pairs are handled as in
`physBoundIn_of_towerBound`; a supplied pair has the stabilizers of the code on both blocks as
residual subspace, which fix the encoding of `σ c` (`mem_stateStab_netRho_of_mem_pairCodeStab`), and
the encoding of `σ c` has halves of zero syndrome on its support
(`halves_of_ppCoef_netRho_ne_zero`). This holds at a gate pair as at an initial pair: the general
bound treats the residual subspaces of both kinds of pairs alike. This is the marginal of the
final read-outs of `tvDist_physAdaptLawG_suppliedRho_le` whose branches are the final bases chosen
by the rule (`Phys.Spec.adaptFinal`). -/
theorem tvDist_physAdaptLawIn_suppliedRho_le {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j, #(FlipDecoder.nbr H j)
    ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) {p ε δ : ℝ} (h : Pr.TowerBound (2 * D) Pr.S₀ p ε)
    (hε : ε + δ < 1)
    (hs : IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂) (hNt : 0 < Nt)
    (hsyn : ∀ c, (Pr.prep c).SynFree) (d : Pr.PhysData)
    (fin : Finset (Fin (Pr.rounds + 1) × Fin B))
    (hfin : ∀ m ∈ fin, m.1 = Fin.last Pr.rounds ∧ schedOcc Pr.tele Pr.init₁ Pr.init₂ Nt m.2 = 1)
    {χ : (fin → LogX H × LogZ H) → Fin B → Bool} {rk : Fin B → ℕ} (hχ : CausalRead χ rk)
    (M : Fin Nt → (LogX H × LogZ H) →ₗ[F2] LogX H × LogZ H)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 →
      (logRead H).prod (logReadZ H) (Pr.frame j v) = M j ((logRead H).prod (logReadZ H) v))
    (Mg : Finset (Fin (Nt + Ni)))
    (σ : Fin (Nt + Ni) → Matrix (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2)
      (cssLogPiv (hgpEngineCode H) ⊕ cssLogPiv (hgpEngineCode H) → F2) ℂ)
    (hσ : ∀ c ∈ Mg, MTower.IsDensity (σ c))
    (w : Finset Pr.Loc → ℝ) (hw : IsLocalStochastic w (fun _ => p))
    (κP : Finset Pr.Loc → (Pr.Cells → Fault) × TowerChoice Pr.jointTowers → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1)
    (hq : Pr.MagicSupply Mg w (fun Φ _ => κP Φ) δ) :
    IsProbDist (fun o => ppPush (sigmaTensor (Pr.suppliedRho Mg σ)) (fun x z =>
      fun m : fin => LogicalCSS.selPair (χ o m.val.2)
        ((Pr.physSpec hs.1 d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
          TeleChain.linkXZ M (bitPairVec x z) m.val.2)) o) ∧
    tvDist
      ((Pr.physSpec hs.1 d).physAdaptLawIn (ssfDecS H B) (ssfDecS₁ H) Pr.frame
        ((logRead H).prod (logReadZ H)) fin χ (fun k => (Pr.prep k).X) (fun _ => Pr.level)
        (Pr.suppliedRho Mg σ)
        (fun Φ => w (Pr.protocolLocEquiv.finsetCongr Φ))
        (fun Φ => κP (Pr.protocolLocEquiv.finsetCongr Φ)))
      (fun o => ppPush (sigmaTensor (Pr.suppliedRho Mg σ)) (fun x z =>
        fun m : fin => LogicalCSS.selPair (χ o m.val.2)
          ((Pr.physSpec hs.1 d).pairLogicalOut Pr.frame ((logRead H).prod (logReadZ H))
            TeleChain.linkXZ M (bitPairVec x z) m.val.2)) o) ≤ ε + δ :=
  (Pr.physSpec hs.1 d).tvDist_physAdaptLawIn_le_of_physAdaptLawG (ssfDecS H B) (ssfDecS₁ H)
    Pr.frame ((logRead H).prod (logReadZ H)) TeleChain.linkXZ M fin χ (fun k => (Pr.prep k).X)
    (fun _ => Pr.level) (Pr.suppliedRho Mg σ) _ _
    (Pr.tvDist_physAdaptLawG_suppliedRho_le hD hcn hrn h hε hs hNt hsyn d fin hfin id
      (fun _ => Pr.frame) (fun _ => Pr.frame_mem) (fun _ => Pr.frame_check) (fun _ => M)
      (fun _ => hM) (χ := fun o => χ o.2)
      ((Pr.physSpec hs.1 d).isRuleFix_adaptFinal (ssfDecS H B) (ssfDecS₁ H) Pr.frame
        ((logRead H).prod (logReadZ H)) fin hχ) Mg (fun _ => σ) (fun _ => hσ) w hw
        ((Pr.physSpec hs.1 d).constKernel fun Φ _ => κP Φ)
        ((Pr.physSpec hs.1 d).constKernel_nonneg fun Ψ _ => hκ0 Ψ)
        ((Pr.physSpec hs.1 d).sum_constKernel (fun Ψ _ => hκ0 Ψ) fun Ψ _ => hκ1 Ψ)
        (MagicSupply.constKernel Pr hs.1 d hq) fun ω hω => by
      obtain ⟨Fe, hS, -⟩ := (Pr.physSpec hs.1 d).exists_of_jointWeightRec_constKernel_ne_zero
        (κP := fun Φ _ => κP (Pr.protocolLocEquiv.finsetCongr Φ)) hω
      rw [hS]
      exact (Pr.physSpec hs.1 d).sum_adaptLawG_adaptFinal (ssfDecS H B) (ssfDecS₁ H) Pr.frame
        _ fin hχ (isDensity_outExt _ (isDensity_conjSigma _ (Pr.isDensity_suppliedRho hσ)))
        (fun l => (Pr.physSpec hs.1 d).faultOf ((Pr.physSpec hs.1 d).cellFault ω.1.1 Fe) 0 l.val))

end CSSProtocol

end SingleShotCSS
