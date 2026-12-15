/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysPoint
import FTQCLean.FT.Tower.PhysFinalBasis
import FTQCLean.FT.Schema.AdaptiveReadLaw

/-!
# Final read-outs in adaptively chosen bases, and adaptively chosen branches

In the teleported gates of Gottesman `arXiv:1310.2984v3`, §6, l.441, the correction applied after
a logical Bell measurement depends on its result. For the engine of
`FTQCLean.FT.HGPSingleShotPhysPoint` the correction is a choice of a branch: the final bases of
the blocks, the frame maps of the steps and the states of the pairs. A branch `sel r` is chosen on
every record `r`, and a rule `χ` on the controller's frames and final read-outs fixes it
(`SingleShotBlocks.Phys.IsRuleFix`). The Pauli faults `F r` may also be chosen on the record. The
law of the read-outs (`Spec.adaptLawG`) adds the Born probabilities of the records read as `o` by
the controller of the branch chosen on them, each computed on the pair states of that branch with
the faults chosen on that record. At the read-outs `o` this is the Born law of the branch `χ o`
with the faults chosen on each record (`Spec.adaptLawG_eq`); for faults that do not depend on the
record it is the Born law of that branch (`Spec.adaptLawG_const_eq`), so on a good sample of the
joint noise it is the logical law of the branch `χ o` (`Spec.adaptLawG_eq_ppPush_of_good`).

The mixture of these laws over the samples of the joint noise, and its bound, are in
`FTQCLean.FT.HGPSingleShotAdaptiveTower`, where the towers preparing the pairs may also depend on
the branch.

The first instance chooses only the final bases, by a rule `χ` on the controller's final
read-outs, causal for an order of ranks of the blocks (`SingleShotBlocks.Phys.CausalRead`): the
basis of block `i` depends only on the read-outs of the blocks of smaller rank. On a record the
final bases are then the unique fixed point of the rule (`Spec.adaptFinal`); the law of the final
read-outs (`Spec.adaptLawI`) is the marginal of the law with these branches
(`Spec.adaptLawI_eq_sum_adaptLawG`); its mixture over the joint noise is `Spec.physAdaptLawIn`.

## Main results

* `SingleShotBlocks.Phys.Spec.sum_jointWeightRec_filter_engSample`: the weight of the samples
  whose induced engine sample has a property is the weight of the engine samples with that
  property under the pushed kernel.
* `SingleShotBlocks.Phys.Spec.adaptLawG_eq`: for a rule fixing the branch chosen on every record,
  the law with adaptively chosen branches at the read-outs `o` is the Born law of the branch
  `χ o`, with the faults chosen on each record; `Spec.adaptLawG_const_eq` is its case of faults
  that do not depend on the record.
* `SingleShotBlocks.Phys.Spec.isProbDist_adaptLawI`: for a causal rule and a density matrix, the
  law of the read-outs with adaptive final bases is a probability law.
* `SingleShotBlocks.Phys.Spec.adaptLawI_eq`: at the read-outs `o` it is the Born law with the
  final bases `χ o`.
* `SingleShotBlocks.Phys.Spec.physAdaptLawIn`: the mixture over the joint noise, on pair states.
  With the constant rule `finalBasis` it is `Spec.physLawIn` (`Spec.physAdaptLawIn_const`).

**Scope restriction:** the composite is that of `FTQCLean.FT.HGPSingleShotTowerLaw`, with the
deviations from Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, listed there
(`docs/paper-gaps/gottesman_unencoding.tex`,
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`). In addition, the data block of every
gate is live when the gate starts, every read-out point is at the end, on a block live at the
end, and the initial blocks are prepared in pairs, by the codes of the initial pairs. Every block
is read once, after the last round. The adaptive choices are the final bases, the frame maps of
the steps and the states of the pairs; the towers preparing the pairs, the noise and the circuit
do not depend on them. Choosing a branch takes no time step and no location, so no noise acts
while the rule is computed; for the final bases the law with these branches is normalized by the
causality of the rule (Gottesman `arXiv:1310.2984v3`, §6, l.441;
`docs/paper-gaps/gottesman_unencoding.tex`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

/-- Summing an indicator of `p = (a, o)` over the first components `a`. -/
private theorem sum_ite_eq_prod_mk {α γ M : Type*} [Fintype α] [DecidableEq α] [DecidableEq γ]
    [AddCommMonoid M] (p : α × γ) (o : γ) (x : M) :
    ∑ a, (if p = (a, o) then x else 0) = if p.2 = o then x else 0 := by
  obtain ⟨a, c⟩ := p
  simp only [Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

namespace ComposableFT

/-- **The marginal of the second component**: the pushforward of a law on pairs along the second
projection, at `o`, is the sum of its values at the pairs `(a, o)`. -/
theorem pushforward_snd_apply {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    (μ : α × γ → ℝ) (o : γ) : pushforward Prod.snd μ o = ∑ a, μ (a, o) := by
  rw [pushforward, Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => by simp

end ComposableFT

namespace CSSInput

/-- **The marginal of the second component of a signed pushforward** along a map of pairs is the
signed pushforward along its second component. -/
theorem sum_ppPush_prod_mk {O : Type} [Fintype O] [DecidableEq O] {α γ : Type} [Fintype α]
    [DecidableEq α] [DecidableEq γ] (ρ : Matrix (O → F2) (O → F2) ℂ)
    (g₁ : (O → Bool) → (O → Bool) → α) (g₂ : (O → Bool) → (O → Bool) → γ) (o : γ) :
    ∑ a, ppPush ρ (fun x z => (g₁ x z, g₂ x z)) (a, o) = ppPush ρ g₂ o := by
  simp only [ppPush, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => sum_ite_eq_prod_mk _ _ _

end CSSInput

namespace SingleShotBlocks.Phys.Spec

open ComposableFT

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX]
  [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} {N : ℕ} {Y : Fin N → Circ Ot}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The weight of an event of the induced engine sample** (Gottesman `arXiv:1310.2984v3`, §7):
under the joint noise with the adversary's kernel `κP` on the cell faults, given the fault path
and the ideal records of the towers, the weight of the samples whose induced engine sample lies
in an event `P` is the weight of `P` under the joint noise with the kernel pushed to the engine
(`Spec.engKernel`). -/
theorem sum_jointWeightRec_filter_engSample (w : Finset (JointLoc Y E.Cells) → ℝ)
    (κP : Finset (JointLoc Y E.Cells) → TowerRec Y → (E.Cells → Fault) × TowerChoice Y → ℝ)
    (P : JointSampleOf Y E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) → Prop)
    [DecidablePred P] :
    ∑ ω : JointSampleOf Y E.Cells (E.Cells → Fault) with P (E.engSample ω),
        jointWeightRec w κP ω =
      ∑ ω with P ω, jointWeightRec w (E.engKernel κP) ω := by
  refine (Finset.sum_filter _ _).trans (Eq.trans ?_ (Finset.sum_filter _ _).symm)
  have e : ∀ ω : JointSampleOf Y E.Cells (E.Cells → Fault),
      (if P (E.engSample ω) then jointWeightRec w κP ω else 0) = jointWeightRec w κP ω *
        (fun ω' : JointSampleOf Y E.Cells
          (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) =>
            if P ω' then (1 : ℝ) else 0) ((ω.1.1, (E.engChoice ω.1.1 ω.1.2.1, ω.1.2.2)), ω.2) :=
    fun ω => by
      rw [E.engSample_eq]
      dsimp only
      rw [mul_ite, mul_one, mul_zero]
  have e' : ∀ ω : JointSampleOf Y E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T),
      (if P ω then jointWeightRec w (E.engKernel κP) ω else 0) =
        jointWeightRec w (E.engKernel κP) ω * if P ω then 1 else 0 :=
    fun ω => by rw [mul_ite, mul_one, mul_zero]
  refine (sum_congr rfl fun ω _ => e ω).trans (Eq.trans ?_ (sum_congr rfl fun ω _ => e' ω).symm)
  exact sum_kernel_map w κP recWeight (fun Ψ x => (E.engChoice Ψ x.1, x.2))
    fun ω' : JointSampleOf Y E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) =>
        if P ω' then 1 else 0

end SingleShotBlocks.Phys.Spec

namespace SingleShotBlocks.Phys

/-- **A causal rule of final bases on the controller's read-outs**: the basis `χ o i` of block
`i` depends only on the read-outs `o m` at the points `m` of the blocks of strictly smaller rank
`rk m.2 < rk i` (Gottesman `arXiv:1310.2984v3`, Section 6, l.441: the correction depends on the
result of an earlier measurement). -/
def CausalRead {B T : ℕ} {fin : Finset (Fin (T + 1) × Fin B)} {O : Type*}
    (χ : (fin → O) → Fin B → Bool) (rk : Fin B → ℕ) : Prop :=
  ∀ o o' i, (∀ m : fin, rk m.val.2 < rk i → o m = o' m) → χ o i = χ o' i

/-- **A rule fixing the branch chosen on every record** (Gottesman `arXiv:1310.2984v3`, §6,
l.441): for controllers `ctl b` indexed by branches `b`, the rule `χ` on the read-outs assigns
the branch `b` to the read-outs of a record `rec` by the controller of `b` exactly when `b` is the
branch `sel rec` chosen on that record. -/
def IsRuleFix {β Out R : Type*} (ctl : β → R → Out) (χ : Out → β) (sel : R → β) : Prop :=
  ∀ rec b, χ (ctl b rec) = b ↔ b = sel rec

namespace Spec

open SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
  (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
  (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type} [AddCommGroup O]
  [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (fin : Finset (Fin (T + 1) × Fin B))

/-! ### The controller's read-outs with other final bases -/

-- The controllers with other final bases agree with that of `E` once the recursion on the rounds
-- is unfolded.
set_option smartUnfolding false in
/-- **What a read-out of the controller reads**: with the final bases `b`, the read-out at the
point `m` depends on the final bases only through the basis `b m.2` of its block, and on the
record only at the labels before the final read-outs and at the final read-outs of its block. -/
theorem ctrl_withFinal_congr {b b' : Fin B → Bool} {rec rec' : E.Lab → Bool} (m : fin)
    (hb : b m.val.2 = b' m.val.2) (hr : ∀ l, (∀ i q, l ≠ E.lR (Fin.last T) i q) → rec l = rec' l)
    (hr' : ∀ q, rec (E.lR (Fin.last T) m.val.2 q) = rec' (E.lR (Fin.last T) m.val.2 q)) :
    (E.withFinal b).ctrl decS decS₁ Γ rd fin rec m =
      (E.withFinal b').ctrl decS decS₁ Γ rd fin rec' m := by
  have hA : ∀ t i a j, rec (E.cellA t i a j) = rec' (E.cellA t i a j) := fun t i a j =>
    hr _ fun i' q h => by simp [cellA, lR] at h
  have hsX : E.synX rec = E.synX rec' := by
    funext t ic
    simp only [synX, hA]
  have hsZ : E.synZ rec = E.synZ rec' := by
    funext t ic
    simp only [synZ, hA]
  have hraw : ∀ m' : Fin (T + 1) × Fin B, (m'.1 = Fin.last T → m'.2 = m.val.2) →
      E.rawR rec m' = E.rawR rec' m' := by
    rintro ⟨t, j⟩ hm'
    funext q
    simp only [rawR]
    by_cases ht : t = Fin.last T
    · subst ht
      have hj : j = m.val.2 := hm' rfl
      subst hj
      exact congrArg bf (hr' q)
    · refine congrArg bf (hr _ fun i q' h => ht ?_)
      simp only [lR, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.1
  have hmeas : ∀ k : Fin Nt, E.chain.measTime k ≠ Fin.last T := fun k h => by
    have := E.period_mul_add_two_lt k
    have h' := congrArg Fin.val h
    simp only [TeleChain.measTime, Fin.val_last] at h'
    omega
  have hm : E.rawR rec m.val = E.rawR rec' m.val := hraw m.val fun _ => rfl
  have hk : ∀ k j, E.rawR rec (E.chain.measTime k, j) = E.rawR rec' (E.chain.measTime k, j) :=
    fun k j => hraw _ fun h => absurd h (hmeas k)
  simp only [ctrl, physOut, finalBasis_withFinal, hb]
  change rd (basisPart (b' m.val.2) (Symp.mk (E.decX decS decS₁ rec m.val) (E.decZ (zDecS decS)
      (zDecS₁ decS₁) rec m.val) + E.chain.frameRun TeleChain.linkSymp Γ 0 (fun k =>
        Symp.mk (E.decX decS decS₁ rec (E.chain.measTime k, (E.chain.gate k).anc₁))
          (E.decZ (zDecS decS) (zDecS₁ decS₁) rec (E.chain.measTime k, (E.chain.gate k).data)))
        Nt m.val.2)) = rd (basisPart (b' m.val.2) (Symp.mk (E.decX decS decS₁ rec' m.val)
      (E.decZ (zDecS decS) (zDecS₁ decS₁) rec' m.val) + E.chain.frameRun TeleChain.linkSymp Γ 0
        (fun k => Symp.mk (E.decX decS decS₁ rec' (E.chain.measTime k, (E.chain.gate k).anc₁))
          (E.decZ (zDecS decS) (zDecS₁ decS₁) rec'
            (E.chain.measTime k, (E.chain.gate k).data))) Nt m.val.2))
  simp only [decX, decZ, hsX, hsZ, hm, hk]

/-! ### The law of the read-outs with adaptively chosen branches -/

/-- **The Born probabilities of the engine do not depend on its read-out.** -/
theorem recDistI_rebase_circJ {Out Out' : Type} (rdo : (E.Lab → Bool) → Out)
    (rdo' : (E.Lab → Bool) → Out') (b : E.labsJ → Bool) (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ)
    (F : E.labsJ → Fault) (r : E.labsJ → Bool) :
    recDistI (rebase (E.circJ rdo) b) σ F r = recDistI (rebase (E.circJ rdo') b) σ F r :=
  rfl

/-- **The Born law of the read-outs with adaptively chosen branches and faults** (Gottesman
`arXiv:1310.2984v3`, Section 6, l.441, and Section 2, l.95–125): for controllers `ctl b`, final
bases `basb b` and inputs `σ b` indexed by branches `b`, the branch `sel r` and the Pauli faults
`F r` chosen on every record `r`, the probability of the read-outs `o` of the engine with the
pairs as inputs is the total Born probability of the records `r` read as `o` by the controller of
the branch chosen on `r`, each computed on the input of that branch, with the faults chosen on
`r`, and read with the final bases of that branch. Faults that do not depend on the record are
the constant family `fun _ => F`. -/
noncomputable def adaptLawG {β Out : Type} [DecidableEq Out] (ctl : β → (E.Lab → Bool) → Out)
    (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (σ : β → Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : (E.Lab → Bool) → E.labsJ → Fault)
    (o : Out) : ℝ :=
  ∑ r : E.labsJ → Bool,
    if ctl (sel (CSSLine.ext r)) (CSSLine.ext r) = o then
      recDistI (rebase (E.circJ (ctl (sel (CSSLine.ext r)))) fun l =>
        (E.withFinal (basb (sel (CSSLine.ext r)))).basis l.val) (σ (sel (CSSLine.ext r)))
        (F (CSSLine.ext r)) r
    else 0

open scoped ComplexOrder in
/-- **The law with adaptively chosen branches is nonnegative** on positive semidefinite inputs. -/
theorem adaptLawG_nonneg {β Out : Type} [DecidableEq Out] (ctl : β → (E.Lab → Bool) → Out)
    (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    {σ : β → Matrix (E.Name → F2) (E.Name → F2) ℂ} (hσ : ∀ b, (σ b).PosSemidef)
    (F : (E.Lab → Bool) → E.labsJ → Fault) (o : Out) : 0 ≤ E.adaptLawG ctl basb sel σ F o := by
  refine Finset.sum_nonneg fun r _ => ?_
  split_ifs
  · exact recDistI_nonneg (rebase (E.circJ (ctl (sel (CSSLine.ext r)))) fun l =>
      (E.withFinal (basb (sel (CSSLine.ext r)))).basis l.val) (hσ _) _ r
  · exact le_rfl

/-- **The total mass of the law with adaptively chosen branches** is the total Born probability
of the records, each computed on the input of the branch chosen on it, with the faults chosen on
it. -/
theorem sum_adaptLawG {β Out : Type} [Fintype Out] [DecidableEq Out]
    (ctl : β → (E.Lab → Bool) → Out) (basb : β → Fin B → Bool) (sel : (E.Lab → Bool) → β)
    (σ : β → Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : (E.Lab → Bool) → E.labsJ → Fault) :
    ∑ o, E.adaptLawG ctl basb sel σ F o =
      ∑ r : E.labsJ → Bool, recDistI (rebase (E.circJ (ctl (sel (CSSLine.ext r)))) fun l =>
        (E.withFinal (basb (sel (CSSLine.ext r)))).basis l.val) (σ (sel (CSSLine.ext r)))
        (F (CSSLine.ext r)) r := by
  unfold adaptLawG
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The law with adaptively chosen branches at the read-outs `o` is the Born law of the branch
`χ o` with the faults chosen on each record**, for a rule `χ` fixing the branch chosen on every
record: a record is read as `o` by the controller of the branch chosen on it exactly when it is
read as `o` by the controller of the branch `χ o`, and then the chosen branch is `χ o`. For faults
that do not depend on the record the right side is the Born law `bornLawI` of the branch `χ o`
(`Spec.adaptLawG_const_eq`). -/
theorem adaptLawG_eq {β Out : Type} [DecidableEq Out] {ctl : β → (E.Lab → Bool) → Out}
    {χ : Out → β} {sel : (E.Lab → Bool) → β} (hfix : IsRuleFix ctl χ sel)
    (basb : β → Fin B → Bool) (σ : β → Matrix (E.Name → F2) (E.Name → F2) ℂ)
    (F : (E.Lab → Bool) → E.labsJ → Fault) (o : Out) :
    E.adaptLawG ctl basb sel σ F o =
      ∑ r : E.labsJ → Bool,
        if (rebase (E.circJ (ctl (χ o))) fun l =>
            (E.withFinal (basb (χ o))).basis l.val).readout r = o then
          recDistI (rebase (E.circJ (ctl (χ o))) fun l => (E.withFinal (basb (χ o))).basis l.val)
            (σ (χ o)) (F (CSSLine.ext r)) r
        else 0 := by
  unfold adaptLawG
  refine Finset.sum_congr rfl fun r _ => ?_
  have key : ∀ b, b = sel (CSSLine.ext r : E.Lab → Bool) →
      (if ctl b (CSSLine.ext r) = o then
        recDistI (rebase (E.circJ (ctl b)) fun l => (E.withFinal (basb b)).basis l.val) (σ b)
          (F (CSSLine.ext r)) r
        else 0) =
      if (rebase (E.circJ (ctl (χ o))) fun l => (E.withFinal (basb (χ o))).basis l.val).readout r =
          o then
        recDistI (rebase (E.circJ (ctl (χ o))) fun l => (E.withFinal (basb (χ o))).basis l.val)
          (σ (χ o)) (F (CSSLine.ext r)) r
      else 0 := by
    intro b hb
    by_cases hr : ctl b (CSSLine.ext r) = o
    · have h2 : χ o = b := hr ▸ (hfix _ b).2 hb
      subst h2
      exact (ite_eq_left hr).trans (ite_eq_left hr).symm
    · refine (ite_eq_right hr).trans (ite_eq_right ?_).symm
      intro ho
      have ho' : ctl (χ o) (CSSLine.ext r) = o := ho
      have hb' : χ o = b := ((hfix _ (χ o)).1 (congrArg χ ho')).trans hb.symm
      rw [hb'] at ho'
      exact hr ho'
  exact key _ rfl

/-- **With faults that do not depend on the record, the law with adaptively chosen branches at
the read-outs `o` is the Born law of the branch `χ o`** (`Spec.adaptLawG_eq` for the constant
family of faults). -/
theorem adaptLawG_const_eq {β Out : Type} [DecidableEq Out] {ctl : β → (E.Lab → Bool) → Out}
    {χ : Out → β} {sel : (E.Lab → Bool) → β} (hfix : IsRuleFix ctl χ sel)
    (basb : β → Fin B → Bool) (σ : β → Matrix (E.Name → F2) (E.Name → F2) ℂ)
    (F : E.labsJ → Fault) (o : Out) :
    E.adaptLawG ctl basb sel σ (fun _ => F) o =
      bornLawI (rebase (E.circJ (ctl (χ o))) fun l => (E.withFinal (basb (χ o))).basis l.val)
        (σ (χ o)) F o :=
  E.adaptLawG_eq hfix basb σ _ o

/-! ### The final bases chosen on a record -/

/-- **The final bases chosen on a record** by a rule `χ` on the controller's read-outs: the
bases `b` that the rule assigns to the read-outs of the record with the final bases `b`. For a
causal rule there is exactly one such `b` (`Spec.existsUnique_adaptFinal`): the blocks are
measured in the order of their ranks, each in the basis that the rule assigns to the read-outs
of the blocks measured before it. -/
noncomputable def adaptFinal (χ : (fin → O) → Fin B → Bool) (rec : E.Lab → Bool) :
    Fin B → Bool :=
  if h : ∃ b, χ ((E.withFinal b).ctrl decS decS₁ Γ rd fin rec) = b then h.choose
  else E.finalBasis

variable {χ : (fin → O) → Fin B → Bool} {rk : Fin B → ℕ}

theorem existsUnique_adaptFinal (hχ : CausalRead χ rk) (rec : E.Lab → Bool) :
    ∃! b, χ ((E.withFinal b).ctrl decS decS₁ Γ rd fin rec) = b :=
  ATower.existsUnique_fix_of_rank rk _ fun _ _ i h => hχ _ _ i fun m hm =>
    E.ctrl_withFinal_congr decS decS₁ Γ rd fin m (h _ hm) (fun _ _ => rfl) fun _ => rfl

theorem adaptFinal_spec (hχ : CausalRead χ rk) (rec : E.Lab → Bool) :
    χ ((E.withFinal (E.adaptFinal decS decS₁ Γ rd fin χ rec)).ctrl decS decS₁ Γ rd fin rec) =
      E.adaptFinal decS decS₁ Γ rd fin χ rec := by
  have h := (E.existsUnique_adaptFinal decS decS₁ Γ rd fin hχ rec).exists
  rw [adaptFinal, dite_eq_left h]
  exact h.choose_spec

theorem adaptFinal_eq_of_fix (hχ : CausalRead χ rk) {rec : E.Lab → Bool} {b : Fin B → Bool}
    (hb : χ ((E.withFinal b).ctrl decS decS₁ Γ rd fin rec) = b) :
    E.adaptFinal decS decS₁ Γ rd fin χ rec = b :=
  (E.existsUnique_adaptFinal decS decS₁ Γ rd fin hχ rec).unique
    (E.adaptFinal_spec decS decS₁ Γ rd fin hχ rec) hb

/-- **The chosen final bases are causal on the record**: the basis of block `i` depends only on
the record at the labels before the final read-outs and at the final read-outs of the blocks of
smaller rank. -/
theorem adaptFinal_congr (hχ : CausalRead χ rk) {rec rec' : E.Lab → Bool} (i : Fin B)
    (h : ∀ l, E.finalRank rk l ≤ rk i → rec l = rec' l) :
    E.adaptFinal decS decS₁ Γ rd fin χ rec i = E.adaptFinal decS decS₁ Γ rd fin χ rec' i := by
  have key : ∀ k, ∀ i, rk i = k → (∀ l, E.finalRank rk l ≤ rk i → rec l = rec' l) →
      E.adaptFinal decS decS₁ Γ rd fin χ rec i = E.adaptFinal decS decS₁ Γ rd fin χ rec' i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi hag
      rw [← E.adaptFinal_spec decS decS₁ Γ rd fin hχ rec,
        ← E.adaptFinal_spec decS decS₁ Γ rd fin hχ rec']
      refine hχ _ _ i fun m hm => E.ctrl_withFinal_congr decS decS₁ Γ rd fin m
        (ih _ (hi ▸ hm) _ rfl fun l hl => hag l (by omega)) (fun l hl => hag l ?_)
        fun q => hag _ ?_
      · rw [E.finalRank_of_ne rk hl]
        exact Nat.zero_le _
      · rw [finalRank_lR_last]
        omega
  exact key _ i rfl h

/-- **A causal rule fixes the final bases chosen on every record**: with the controllers of `E`
with the final bases `b`, the rule `χ` fixes the bases `Spec.adaptFinal` chosen on a record. -/
theorem isRuleFix_adaptFinal (hχ : CausalRead χ rk) :
    IsRuleFix (fun b (rec : E.Lab → Bool) => (E.withFinal b).ctrl decS decS₁ Γ rd fin rec)
      χ (E.adaptFinal decS decS₁ Γ rd fin χ) := fun rec b =>
  ⟨fun h => (E.adaptFinal_eq_of_fix decS decS₁ Γ rd fin hχ h).symm, fun h => by
    subst h
    exact E.adaptFinal_spec decS decS₁ Γ rd fin hχ rec⟩

/-! ### The law of the read-outs with adaptive final bases -/

variable (χ)

/-- **The Born law of the read-outs with adaptive final bases** (Gottesman `arXiv:1310.2984v3`,
Section 6, l.441): the probability of the read-outs `o` of the engine with the pairs as inputs
on the input `σ`, with the Pauli faults `F`, is the total Born probability of the records `r`
read as `o`, each computed with the final bases chosen on `r` (`Spec.adaptFinal`) and read with
those bases. -/
noncomputable def adaptLawI [DecidableEq O] (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ)
    (F : E.labsJ → Fault) (o : fin → O) : ℝ :=
  ∑ r : E.labsJ → Bool,
    if (E.withFinal (E.adaptFinal decS decS₁ Γ rd fin χ (CSSLine.ext r : E.Lab → Bool))).ctrl
        decS decS₁ Γ rd fin (CSSLine.ext r : E.Lab → Bool) = o then
      recDistI (rebase (E.circJ (E.ctrl decS decS₁ Γ rd fin)) fun l =>
        (E.withFinal (E.adaptFinal decS decS₁ Γ rd fin χ (CSSLine.ext r : E.Lab → Bool))).basis
          l.val) σ F r
    else 0

/-- **A constant rule is a fixed read-out**: with the final bases of `E` on every read-out, the
adaptive law is the Born law of the engine with the pairs as inputs. -/
theorem adaptLawI_const [DecidableEq O] (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ)
    (F : E.labsJ → Fault) :
    E.adaptLawI decS decS₁ Γ rd fin (fun _ => E.finalBasis) σ F =
      bornLawI (E.circJ (E.ctrl decS decS₁ Γ rd fin)) σ F := by
  have h : ∀ rec, E.adaptFinal decS decS₁ Γ rd fin (fun _ => E.finalBasis) rec = E.finalBasis :=
    fun rec => by
      have hx : ∃ b, (fun _ => E.finalBasis) ((E.withFinal b).ctrl decS decS₁ Γ rd fin rec) = b :=
        ⟨_, rfl⟩
      rw [adaptFinal, dite_eq_left hx]
      exact hx.choose_spec.symm
  have e : ∀ (o : fin → O) (r : E.labsJ → Bool) (b : Fin B → Bool), b = E.finalBasis →
      (if (E.withFinal b).ctrl decS decS₁ Γ rd fin (CSSLine.ext r) = o then
        recDistI (rebase (E.circJ (E.ctrl decS decS₁ Γ rd fin)) fun l =>
          (E.withFinal b).basis l.val) σ F r else 0) =
      if (E.circJ (E.ctrl decS decS₁ Γ rd fin)).readout r = o then
        recDistI (E.circJ (E.ctrl decS decS₁ Γ rd fin)) σ F r else 0 := by
    rintro o r b rfl
    rfl
  funext o
  exact Finset.sum_congr rfl fun r _ => e o r _ (h _)

/-- **The adaptive law is the law with adaptively chosen branches** whose branches are the final
bases, with the controllers of `E` with these final bases and the bases chosen on the record. -/
theorem adaptLawI_eq_adaptLawG [DecidableEq O] (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ)
    (F : E.labsJ → Fault) :
    E.adaptLawI decS decS₁ Γ rd fin χ σ F =
      E.adaptLawG (fun b (rec : E.Lab → Bool) => (E.withFinal b).ctrl decS decS₁ Γ rd fin rec)
        id (E.adaptFinal decS decS₁ Γ rd fin χ) (fun _ => σ) (fun _ => F) :=
  rfl

variable {χ}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The adaptive law has total mass the trace** of the input, for a causal rule. -/
theorem sum_adaptLawI [DecidableEq O] [Fintype O] (hχ : CausalRead χ rk)
    (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) :
    ∑ o, E.adaptLawI decS decS₁ Γ rd fin χ σ F o = (trace σ).re := by
  rw [adaptLawI_eq_adaptLawG, sum_adaptLawG]
  refine (Finset.sum_congr rfl fun r _ => E.recDistI_rebase_circJ _ (E.ctrl decS decS₁ Γ rd fin)
    _ _ _ r).trans (E.sum_adaptive_recDistI_circJ (E.ctrl decS decS₁ Γ rd fin)
      (fun r => E.adaptFinal decS decS₁ Γ rd fin χ (CSSLine.ext r)) rk (fun r r' i h =>
    E.adaptFinal_congr decS decS₁ Γ rd fin hχ i
    fun l hl => ?_) σ F)
  unfold CSSLine.ext
  split_ifs with hlJ
  · exact h ⟨l, hlJ⟩ hl
  · rfl

set_option synthInstance.maxSize 4096 in
/-- **On a density matrix the adaptive law is a probability law**, for a causal rule. -/
theorem isProbDist_adaptLawI [DecidableEq O] [Fintype O] (hχ : CausalRead χ rk)
    {σ : Matrix (E.Name → F2) (E.Name → F2) ℂ} (hσ : MTower.IsDensity σ) (F : E.labsJ → Fault) :
    IsProbDist (E.adaptLawI decS decS₁ Γ rd fin χ σ F) where
  nonneg o := by
    rw [adaptLawI_eq_adaptLawG]
    exact E.adaptLawG_nonneg _ id _ (fun _ => hσ.psd) _ o
  sum_eq_one := by rw [E.sum_adaptLawI decS decS₁ Γ rd fin hχ, hσ.trace_eq, Complex.one_re]

/-- **The adaptive law at the read-outs `o` is the Born law with the final bases `χ o`**, for a
causal rule: a record is read as `o` with the bases chosen on it exactly when it is read as `o`
with the bases `χ o`, and then the chosen bases are `χ o`. -/
theorem adaptLawI_eq [DecidableEq O] (hχ : CausalRead χ rk)
    (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) (o : fin → O) :
    E.adaptLawI decS decS₁ Γ rd fin χ σ F o =
      bornLawI (rebase (E.circJ ((E.withFinal (χ o)).ctrl decS decS₁ Γ rd fin)) fun l =>
        (E.withFinal (χ o)).basis l.val) σ F o := by
  rw [adaptLawI_eq_adaptLawG]
  exact E.adaptLawG_const_eq (E.isRuleFix_adaptFinal decS decS₁ Γ rd fin hχ) id _ F o

/-! ### The controllers of branches -/

/-- **The controller of a branch** `b`: the controller's frames and final read-outs
(`Spec.ctrlF`) of the run `E` with the final bases `basb b` and the frame maps `Γb b`. -/
def branchCtrl {β : Type} (basb : β → Fin B → Bool)
    (Γb : β → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (b : β) :
    (E.Lab → Bool) → (Fin Nt → O) × (fin → O) :=
  (E.withFinal (basb b)).ctrlF decS decS₁ (Γb b) rd fin

/-- **The adaptive law is the marginal of the final read-outs** of the law with adaptively chosen
final bases of the controllers that also read out their frames. -/
theorem adaptLawI_eq_sum_adaptLawG [DecidableEq O] [Fintype O]
    (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) (o : fin → O) :
    E.adaptLawI decS decS₁ Γ rd fin χ σ F o =
      ∑ f, E.adaptLawG (E.branchCtrl decS decS₁ rd fin id fun _ => Γ) id
        (E.adaptFinal decS decS₁ Γ rd fin χ) (fun _ => σ) (fun _ => F) (f, o) := by
  rw [adaptLawI_eq_adaptLawG]
  unfold adaptLawG
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (sum_ite_eq_prod_mk (E.branchCtrl decS decS₁ rd fin id (fun _ => Γ)
    (E.adaptFinal decS decS₁ Γ rd fin χ (CSSLine.ext r)) (CSSLine.ext r)) o _).symm

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law with final bases chosen by a causal rule is normalized** on a density matrix: the
law whose branches are the final bases chosen on the record (`Spec.adaptFinal`), with the frame
maps `Γ` and the input `σ` in every branch, has total mass `1`. -/
theorem sum_adaptLawG_adaptFinal [DecidableEq O] [Fintype O] (hχ : CausalRead χ rk)
    {σ : Matrix (E.Name → F2) (E.Name → F2) ℂ} (hσ : MTower.IsDensity σ) (F : E.labsJ → Fault) :
    ∑ f, E.adaptLawG (E.branchCtrl decS decS₁ rd fin id fun _ => Γ) id
      (E.adaptFinal decS decS₁ Γ rd fin χ) (fun _ => σ) (fun _ => F) f = 1 := by
  rw [Fintype.sum_prod_type_right]
  refine (Finset.sum_congr rfl fun o _ =>
    (E.adaptLawI_eq_sum_adaptLawG decS decS₁ Γ rd fin (χ := χ) σ F o).symm).trans ?_
  exact (E.isProbDist_adaptLawI decS decS₁ Γ rd fin hχ hσ F).sum_eq_one

end Spec

namespace Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-! ### The intermediate law with adaptive final bases -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The intermediate law on the pair states `ρ` with adaptive final bases** (Gottesman
`arXiv:1310.2984v3`, Theorem 1 and §6, l.441): the mixture, over the samples `ω` of the joint
noise of law `jointWeightRec w (fun Ψ _ => κP Ψ)`, of the adaptive law (`Spec.adaptLawI`) of the
engine with the pairs as inputs, with the final bases chosen by the rule `χ` on the controller's
read-outs, on the tensor product of the states `ρ c` of the pairs, each conjugated by the residual
error of its tower at the ideal records of `ω`, with the cell faults of `ω`. -/
noncomputable def physAdaptLawIn
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) (χ : (fin → O) → Fin B → Bool) {Ot : Type}
    (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) (o : fin → O) : ℝ :=
  ∑ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault),
    jointWeightRec w (fun Ψ _ => κP Ψ) ω * E.adaptLawI decS decS₁ Γ rd fin χ
      (outExt E.pairIn
        (conjSigma (E.towerRes (fun c => steanePT (X c) (n c)) ω.1.1 ω.1.2.2 ω.2) ρ))
      (fun l => E.faultOf (E.cellFault ω.1.1 ω.1.2.1) 0 l.val) o

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **A constant rule is the intermediate law**: with the final bases of `E` on every read-out,
the intermediate law with adaptive final bases is the intermediate law `Spec.physLawIn`. -/
theorem physAdaptLawIn_const
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (fin : Finset (Fin (T + 1) × Fin B)) {Ot : Type}
    (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) :
    E.physAdaptLawIn decS decS₁ Γ rd fin (fun _ => E.finalBasis) X n ρ w κP =
      E.physLawIn X n (E.ctrl decS decS₁ Γ rd fin) ρ w κP := by
  funext o
  exact Finset.sum_congr rfl fun ω _ =>
    congrArg _ (congrFun (E.adaptLawI_const decS decS₁ Γ rd fin _ _) o)

/-! ### On a good sample -/

set_option maxHeartbeats 400000 in
-- The engine with the final bases of a branch agrees with that of `E` once the recursion on the
-- rounds is unfolded; comparing the two takes more than the default limit.
set_option smartUnfolding false in
-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **On a good sample the law with adaptively chosen branches is the logical law of the branch
of the read-outs** (Gottesman `arXiv:1310.2984v3`, §6, l.441, and Theorem 1). Let the rule `χ`
fix the branch `sel r` chosen on every record (`Phys.IsRuleFix`), and let the sample be good for
the frame maps of every branch. Then the law at the read-outs `o` is the signed pushforward of
the coefficients of the tensor product of the pair states `ρb (χ o) c` of the branch `χ o` along
its carried frames `Spec.pairFrameOut` and its shifted logical run `Spec.pairLogicalOut`, each
final read-out reduced to the component of the final basis of its block in that branch. -/
theorem adaptLawG_eq_ppPush_of_good (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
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
    {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ c, ∀ v ∈ Fin.append Sp Sp0 c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault))
    (hgood : ∀ b, TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX)
      (stagger E.slot E.τZ) decS decS₁ (Γb b) E.effXE E.effZE
      (fun c => steanePT (X c) (n c)) Sp Sp0 E.init₁ E.init₂
      (E.engSample ω))
    (ρb : β → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hfix : ∀ b c, pairSymp.symm (towerAnc X n ω c + supportedRep (Fin.append Sp Sp0 c)
      (towerAnc X n ω c) (pairRegion (towerReg X n ω c))) ∈ stateStab (ρb b c))
    (hsupp : ∀ b c x z, ppCoef (ρb b c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0) :
    E.adaptLawG (E.branchCtrl decS decS₁ (rdx.prod rdz) fin basb Γb) basb sel
        (fun b => outExt E.pairIn
          (conjSigma (E.towerRes (fun c => steanePT (X c) (n c)) ω.1.1 ω.1.2.2 ω.2) (ρb b)))
        (fun _ l => E.faultOf (E.cellFault ω.1.1 ω.1.2.1) 0 l.val) =
      fun o => ppPush (sigmaTensor (ρb (χ o))) (fun x z =>
        (fun k => E.pairFrameOut (Γb (χ o)) (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (basb (χ o) m.val.2)
            (E.pairLogicalOut (Γb (χ o)) (rdx.prod rdz) lk (M (χ o)) (bitPairVec x z) m.val.2)))
        o := by
  funext o
  rw [E.adaptLawG_const_eq hχ]
  have hd' : (E.withFinal (basb (χ o))).DataLive := hd
  have hL' : (E.withFinal (basb (χ o))).LinkLive := hL
  have hc' : (E.withFinal (basb (χ o))).PairSynFree := hc
  have hfinL' : ∀ m ∈ fin, m.1 = Fin.last T ∧ (E.withFinal (basb (χ o))).EndLive m.2 := hfinL
  have hgood' : TeleInitGood H (E.withFinal (basb (χ o))).chain
      (E.withFinal (basb (χ o))).init_le fin (stagger E.slot E.τX) (stagger E.slot E.τZ) decS
      decS₁ (Γb (χ o)) E.effXE E.effZE
      (fun c => steanePT (X c) (n c)) Sp Sp0 E.init₁ E.init₂
      ((E.withFinal (basb (χ o))).engSample ω) := hgood (χ o)
  have key := congrFun ((E.withFinal (basb (χ o))).bornLawI_circJ_ctrlF_eq_ppPush_of_good hHX
    hHZ hd' hL' hc' decS decS₁ (Γb (χ o)) (hΓS _) (hΓ0 _) rdx rdz hrd hrdX hrdZ lk hlk (M (χ o))
    (hM _) fin hfinL' X n Sp Sp0 hSp ω hgood' (ρb (χ o)) (hfix _) (hsupp _)) o
  have h := congrFun (E.bornLawI_circJ_withFinal (basb (χ o))
    ((E.withFinal (basb (χ o))).ctrlF decS decS₁ (Γb (χ o)) (rdx.prod rdz) fin)
    (outExt (E.withFinal (basb (χ o))).pairIn
      (conjSigma ((E.withFinal (basb (χ o))).towerRes (fun c => steanePT (X c) (n c))
        ω.1.1 ω.1.2.2 ω.2) (ρb (χ o))))
    (fun l => (E.withFinal (basb (χ o))).faultOf
      ((E.withFinal (basb (χ o))).cellFault ω.1.1 ω.1.2.1) 0 l.val)) o
  exact h.symm.trans key

end Spec

end SingleShotBlocks.Phys
