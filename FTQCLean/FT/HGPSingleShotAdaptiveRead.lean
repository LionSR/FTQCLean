/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTowerLawIn
import FTQCLean.FT.Tower.PhysFinalBasis
import FTQCLean.FT.Schema.AdaptiveReadLaw

/-!
# Final read-outs in adaptively chosen bases

UNDER CONSTRUCTION
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace SingleShotBlocks.Phys

/-- **A causal rule of final bases on the controller's read-outs**: the basis `χ o i` of block
`i` depends only on the read-outs `o m` at the points `m` of the blocks of strictly smaller rank
`rk m.2 < rk i` (Gottesman `arXiv:1310.2984v3`, Section 6, l.441: the correction depends on the
result of an earlier measurement). -/
def CausalRead {B T : ℕ} {fin : Finset (Fin (T + 1) × Fin B)} {O : Type*}
    (χ : (fin → O) → Fin B → Bool) (rk : Fin B → ℕ) : Prop :=
  ∀ o o' i, (∀ m : fin, rk m.1.2 < rk i → o m = o' m) → χ o i = χ o' i

namespace Spec

open SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
  (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
  (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type} [AddCommGroup O]
  [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (fin : Finset (Fin (T + 1) × Fin B))

/-! ### The controller's read-outs with other final bases -/

set_option smartUnfolding false in
/-- **What a read-out of the controller reads**: with the final bases `b`, the read-out at the
point `m` depends on the final bases only through the basis `b m.2` of its block, and on the
record only at the labels before the final read-outs and at the final read-outs of its block. -/
theorem ctrl_withFinal_congr {b b' : Fin B → Bool} {rec rec' : E.Lab → Bool} (m : fin)
    (hb : b m.1.2 = b' m.1.2) (hr : ∀ l, (∀ i q, l ≠ E.lR (Fin.last T) i q) → rec l = rec' l)
    (hr' : ∀ q, rec (E.lR (Fin.last T) m.1.2 q) = rec' (E.lR (Fin.last T) m.1.2 q)) :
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
  have hraw : ∀ m' : Fin (T + 1) × Fin B, (m'.1 = Fin.last T → m'.2 = m.1.2) →
      E.rawR rec m' = E.rawR rec' m' := by
    rintro ⟨t, j⟩ hm'
    funext q
    simp only [rawR]
    by_cases ht : t = Fin.last T
    · subst ht
      have hj : j = m.1.2 := hm' rfl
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
  have hm : E.rawR rec m.1 = E.rawR rec' m.1 := hraw m.1 fun _ => rfl
  have hk : ∀ k j, E.rawR rec (E.chain.measTime k, j) = E.rawR rec' (E.chain.measTime k, j) :=
    fun k j => hraw _ fun h => absurd h (hmeas k)
  simp only [ctrl, physOut, finalBasis_withFinal, hb]
  change rd (basisPart (b' m.1.2) (Symp.mk (E.decX decS decS₁ rec m.1) (E.decZ (zDecS decS)
      (zDecS₁ decS₁) rec m.1) + E.chain.frameRun TeleChain.linkSymp Γ 0 (fun k =>
        Symp.mk (E.decX decS decS₁ rec (E.chain.measTime k, (E.chain.gate k).anc₁))
          (E.decZ (zDecS decS) (zDecS₁ decS₁) rec (E.chain.measTime k, (E.chain.gate k).data)))
        Nt m.1.2)) = rd (basisPart (b' m.1.2) (Symp.mk (E.decX decS decS₁ rec' m.1)
      (E.decZ (zDecS decS) (zDecS₁ decS₁) rec' m.1) + E.chain.frameRun TeleChain.linkSymp Γ 0
        (fun k => Symp.mk (E.decX decS decS₁ rec' (E.chain.measTime k, (E.chain.gate k).anc₁))
          (E.decZ (zDecS decS) (zDecS₁ decS₁) rec'
            (E.chain.measTime k, (E.chain.gate k).data))) Nt m.1.2))
  simp only [decX, decZ, hsX, hsZ, hm, hk]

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
  PhaseTeleport.existsUnique_fix_of_rank rk _ fun _ _ i h => hχ _ _ i fun m hm =>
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
          l.1) σ F r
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
          (E.withFinal b).basis l.1) σ F r else 0) =
      if (E.circJ (E.ctrl decS decS₁ Γ rd fin)).readout r = o then
        recDistI (E.circJ (E.ctrl decS decS₁ Γ rd fin)) σ F r else 0 := by
    rintro o r b rfl
    rfl
  funext o
  exact Finset.sum_congr rfl fun r _ => e o r _ (h _)

variable {χ}

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The adaptive law has total mass the trace** of the input, for a causal rule. -/
theorem sum_adaptLawI [DecidableEq O] [Fintype O] (hχ : CausalRead χ rk)
    (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) :
    ∑ o, E.adaptLawI decS decS₁ Γ rd fin χ σ F o = (trace σ).re := by
  unfold adaptLawI
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine E.sum_adaptive_recDistI_circJ _ _ rk (fun r r' i h =>
    E.adaptFinal_congr decS decS₁ Γ rd fin hχ i
    fun l hl => ?_) σ F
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
    unfold adaptLawI
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact recDistI_nonneg (rebase (E.circJ (E.ctrl decS decS₁ Γ rd fin)) fun l =>
        (E.withFinal (E.adaptFinal decS decS₁ Γ rd fin χ (CSSLine.ext r : E.Lab → Bool))).basis
          l.1) hσ.psd F r
    · exact le_rfl
  sum_eq_one := by rw [E.sum_adaptLawI decS decS₁ Γ rd fin hχ, hσ.trace_eq, Complex.one_re]

set_option synthInstance.maxSize 4096 in
/-- **The adaptive law at the read-outs `o` is the Born law with the final bases `χ o`**, for a
causal rule: a record is read as `o` with the bases chosen on it exactly when it is read as `o`
with the bases `χ o`, and then the chosen bases are `χ o`. -/
theorem adaptLawI_eq [DecidableEq O] (hχ : CausalRead χ rk)
    (σ : Matrix (E.Name → F2) (E.Name → F2) ℂ) (F : E.labsJ → Fault) (o : fin → O) :
    E.adaptLawI decS decS₁ Γ rd fin χ σ F o =
      bornLawI (rebase (E.circJ ((E.withFinal (χ o)).ctrl decS decS₁ Γ rd fin)) fun l =>
        (E.withFinal (χ o)).basis l.1) σ F o := by
  unfold adaptLawI bornLawI
  refine Finset.sum_congr rfl fun r _ => ?_
  have key : ∀ b, b = E.adaptFinal decS decS₁ Γ rd fin χ (CSSLine.ext r : E.Lab → Bool) →
      (if (E.withFinal b).ctrl decS decS₁ Γ rd fin (CSSLine.ext r : E.Lab → Bool) = o then
        recDistI (rebase (E.circJ (E.ctrl decS decS₁ Γ rd fin)) fun l =>
          (E.withFinal b).basis l.1) σ F r else 0) =
      if (rebase (E.circJ ((E.withFinal (χ o)).ctrl decS decS₁ Γ rd fin)) fun l =>
          (E.withFinal (χ o)).basis l.1).readout r = o then
        recDistI (rebase (E.circJ ((E.withFinal (χ o)).ctrl decS decS₁ Γ rd fin)) fun l =>
          (E.withFinal (χ o)).basis l.1) σ F r else 0 := by
    intro b hb
    by_cases hr : (E.withFinal b).ctrl decS decS₁ Γ rd fin (CSSLine.ext r : E.Lab → Bool) = o
    · have h1 : χ ((E.withFinal b).ctrl decS decS₁ Γ rd fin (CSSLine.ext r : E.Lab → Bool)) =
          b := by
        rw [hb]
        exact E.adaptFinal_spec decS decS₁ Γ rd fin hχ _
      have h2 : χ o = b := hr ▸ h1
      subst h2
      refine (ite_eq_left hr).trans ?_
      exact (ite_eq_left hr).symm
    · refine (ite_eq_right hr).trans (ite_eq_right ?_).symm
      intro ho
      apply hr
      have hb' : b = χ o := hb.trans (E.adaptFinal_eq_of_fix decS decS₁ Γ rd fin hχ
        (congrArg χ ho))
      rw [hb']
      exact ho
  exact key _ rfl

end Spec

namespace Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-! ### On a good sample -/

-- The location spaces are nested sums of products of `Fin` types; the engines with other final
-- bases agree with `E` up to unfolding the recursion on the rounds.
set_option smartUnfolding false in
set_option synthInstance.maxSize 4096 in
/-- **On a good sample the adaptive law is the logical law read in the chosen bases**
(Gottesman `arXiv:1310.2984v3`, §6, l.441, and Theorem 1): for a causal rule `χ`, on a good
sample of the joint noise the adaptive law at the read-outs `o` is the signed pushforward of the
coefficients of the tensor product of the `ρ c` along the shifted logical run, each final
read-out reduced to the component of the basis `χ o` of its block. -/
theorem adaptLawI_eq_ppPush_of_good (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hL : E.LinkLive) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (hΓ0 : ∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γ k v = 0)
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [DecidableEq X0] [AddCommGroup Y0]
    [Module F2 Y0] [DecidableEq Y0]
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
    {Ot : Type} (X : Fin (Nt + Ni) → OutCirc Ot (Qb κ ι ⊕ Qb κ ι)) (n : Fin (Nt + Ni) → ℕ)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ c, ∀ v ∈ Fin.append Sp Sp0 c,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault))
    (hgood : TeleInitGood H E.chain E.init_le fin (stagger E.slot E.τX) (stagger E.slot E.τZ)
      decS decS₁ Γ E.effXE E.effZE X n Sp Sp0 E.init₁ E.init₂ (E.engSample X n ω))
    (ρ : Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hfix : ∀ c, pairSymp.symm (towerAnc X n ω c + supportedRep (Fin.append Sp Sp0 c)
      (towerAnc X n ω c) (pairRegion (towerReg X n ω c))) ∈ stateStab (ρ c))
    (hsupp : ∀ c x z, ppCoef (ρ c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0) :
    E.adaptLawI decS decS₁ Γ (rdx.prod rdz) fin χ
        (outExt E.pairIn (conjSigma (E.towerRes X n ω.1.1 ω.1.2.2 ω.2) ρ))
        (fun l => E.faultOf (E.cellFault X n ω.1.1 ω.1.2.1) 0 l.1) =
      fun o => ppPush (sigmaTensor ρ) (fun x z => fun m : fin => LogicalCSS.selPair (χ o m.1.2)
        (E.pairLogicalOut Γ (rdx.prod rdz) lk M (bitPairVec x z) m.1.2)) o := by
  funext o
  rw [E.adaptLawI_eq decS decS₁ Γ _ fin hχ]
  have hd' : (E.withFinal (χ o)).DataLive := hd
  have hL' : (E.withFinal (χ o)).LinkLive := hL
  have hc' : (E.withFinal (χ o)).PairSynFree := hc
  have hfinL' : ∀ m ∈ fin, m.1 = Fin.last T ∧ (E.withFinal (χ o)).EndLive m.2 := hfinL
  have hgood' : TeleInitGood H (E.withFinal (χ o)).chain (E.withFinal (χ o)).init_le fin
      (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ Γ E.effXE E.effZE X n Sp Sp0
      E.init₁ E.init₂ ((E.withFinal (χ o)).engSample X n ω) := hgood
  have key := congrFun ((E.withFinal (χ o)).bornLawI_circJ_eq_ppPush_of_good hHX hHZ hd' hL' hc'
    decS decS₁ Γ hΓS hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL' X n Sp Sp0 hSp ω hgood' ρ
    hfix hsupp) o
  have e1 : (E.withFinal (χ o)).pairIn = E.pairIn := rfl
  have e2 : (E.withFinal (χ o)).towerRes X n = E.towerRes X n := rfl
  have e3 : (E.withFinal (χ o)).cellFault X n = E.cellFault X n := rfl
  sorry

end Spec

end SingleShotBlocks.Phys
