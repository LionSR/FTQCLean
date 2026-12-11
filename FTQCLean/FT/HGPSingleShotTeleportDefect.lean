/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTeleportIdeal

/-!
# Frame-level correctness of chains of teleported gates, with defects

`SingleShotCSS.teleChain_frame_of_not_fail` (`FTQCLean/FT/HGPSingleShotTeleportFrame.lean`)
assumes that the difference `p k` between the ancilla error of step `k` and its injected
representative lies in the graph subspace of the correction `Γ k`: its second half is `Γ k` of its
first half up to a stabilizer. For an ancilla supplied by a tower this holds when the difference
is a stabilizer of the prepared state that is carried through the teleportation by `Γ k`, but not
for every state stabilizer: for a step that prepares a fresh logical state the second half of a
state stabilizer is a logical operator fixing that state (Gottesman `arXiv:1310.2984v3`,
Section 5: the outcome of a good run is correct up to an operator acting trivially on the state,
not up to a code stabilizer). This file drops the graph-subspace hypothesis. The failure of the
pair relation, the defect `Γ k (p₁ k) + p₂ k` of step `k`, is carried along the chain by the
frame corrections of the later steps, and the corrected final read-outs agree with the ideal ones
up to the carried defects (`SingleShotCSS.TeleFrameGoodDefect`).

The predicate also carries errors `e0` present on the blocks at the start, which are read like the
carried second halves and whose frame image joins the defects; for the runs of this file `e0 = 0`.
`FTQCLean/FT/HGPSingleShotTeleportPrep.lean` supplies `e0` from towers preparing the initial
blocks.

## Main definitions

* `SingleShotCSS.TeleFrameGoodDefect`: frame-level correctness up to carried defects.
* `SingleShotCSS.TeleFrameDefectBound`: the bound on the probability that a run is not correct
  up to carried defects, for pair subspaces whose elements have halves of zero syndrome.

## Main statements

* `SingleShotBlocks.TeleChain.blockRun_add`: a carried quantity with additive outputs is
  additive in its initial values.
* `SingleShotCSS.teleChain_frame_defect_of_not_fail`: a run whose representatives do not fail
  is correct up to carried defects.
* `SingleShotCSS.TeleFrameGoodDefect.teleFrameGood`: with the pair relation (defects in the
  stabilizers) and no initial errors this is `TeleFrameGood`.
* `SingleShotCSS.TeleTowerBound.teleFrameDefectBound`: the failure bound of the chain gives the
  bound up to carried defects.

**Scope restriction (sequential steps; frame level; zero-syndrome pair halves):** as for
`SingleShotCSS.teleChain_frame_of_not_fail`, except that `Sp k` need not lie in the graph subspace
of `Γ k`: only the zero syndromes of both halves of its elements are used. The statements are
about error vectors and Pauli frames, not states. See `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset Matrix ConstantOverheadCircuit

private theorem f2_add_self'' {V : Type*} [AddCommGroup V] [Module F2 V] (v : V) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

/-- `a + c + d + e = (a + b) + (c + d + b + e)` over `F2`. -/
private theorem f2_regroup₂ {V : Type*} [AddCommGroup V] [Module F2 V] (a b c d e : V) :
    a + c + d + e = (a + b) + (c + d + b + e) := by
  calc a + c + d + e = a + c + d + e + (b + b) := by rw [f2_add_self'', add_zero]
    _ = (a + b) + (c + d + b + e) := by abel

namespace SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt)

/-- **A carried quantity with additive outputs is additive**: if `out k (F + G)` is
`out₁ k F + out₂ k G`, the run of `out` from `init₁ + init₂` is the sum of the runs of `out₁`
from `init₁` and of `out₂` from `init₂`. -/
theorem blockRun_add {V : Type*} [AddCommGroup V] (init₁ init₂ : Fin B → V)
    (out out₁ out₂ : Fin Nt → (Fin B → V) → V)
    (h : ∀ k F G, out k (F + G) = out₁ k F + out₂ k G) :
    ∀ n i, C.blockRun (init₁ + init₂) out n i =
      C.blockRun init₁ out₁ n i + C.blockRun init₂ out₂ n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · rw [blockRun_succ _ _ _ hn, blockRun_succ _ _ _ hn, blockRun_succ _ _ _ hn]
      have hF : C.blockRun (init₁ + init₂) out n =
          C.blockRun init₁ out₁ n + C.blockRun init₂ out₂ n := funext ih
      split_ifs
      · rw [hF, h]
      · rw [add_zero]
      · exact ih i
    · simp only [blockRun, hn, dite_false]
      exact ih i

end SingleShotBlocks.TeleChain

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {S T B Nt : ℕ}

/-- **A run of the chain is correct at the level of Pauli frames up to carried defects.** For
the pair errors `p k` relative to their representatives and errors `e0` on the blocks at the
start: for every choice of ideal Bell records `c` and initial frame `F0`, the frame kept from the
decoded records and the frame kept from the ideal records differ, on every block after every
step, by the carried second halves of `p` and the initial errors
(`blockRun e0 fun k _ => sndBlock (p k)`) plus the carried defects, up to a stabilizer; and the
decoded outcome of every final read-out after the last step, corrected by the kept frame, equals
the ideal correction plus the carried defects of its block, up to a stabilizer. The defect of
step `k` is `Γ k (fstBlock (p k)) + sndBlock (p k)`, the failure of the pair relation; the
carried defects start from `e0` and step `k` writes on its output block its defect plus `Γ k` of
the carried defect of its data block (Gottesman `arXiv:1310.2984v3`, Section 5 and Section 6,
eqs. (28)–(29)). With `e0 = 0` and defects in the stabilizers this is `TeleFrameGood`
(`TeleFrameGoodDefect.teleFrameGood`). -/
def TeleFrameGoodDefect (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)
    (p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (e0 : Fin B → Symp (Qb κ ι) F2) : Prop :=
  ∀ (c : Fin Nt → Symp (Qb κ ι) F2) (F0 : Fin B → Symp (Qb κ ι) F2),
    (∀ n i, C.frameRun Γ F0 (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) n i +
      C.frameRun Γ F0 c n i + C.blockRun e0 (fun k _ => sndBlock (p k)) n i +
      C.blockRun e0 (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) +
        Γ k (F (C.gate k).data)) n i ∈ hgpSympStab H) ∧
    ∀ m ∈ fin, C.period * Nt ≤ m.1 → sympMeasDec H C τX τZ decS decS₁ a b m m +
      C.frameRun Γ F0 (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) Nt m.2 +
      C.frameRun Γ F0 c Nt m.2 +
      C.blockRun e0 (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) +
        Γ k (F (C.gate k).data)) Nt m.2 ∈ hgpSympStab H

/-- **Frame-level correctness of one run of a chain up to carried defects** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, Section 5 and Section 6, eqs. (28)–(29)). Let the corrections
`Γ k` preserve the stabilizers of `hgp H H`, and let the pair errors `A k` differ from the
representatives `R k` by elements of subspaces `Sp k` both halves of whose elements have zero
syndrome. If the block circuit with the representatives injected does not fail, the run with the
pair errors `A k` injected is correct at the level of Pauli frames up to the carried defects
(`TeleFrameGoodDefect`, with no initial errors). No relation between the halves of `Sp k` and
`Γ k` is assumed. -/
theorem teleChain_frame_defect_of_not_fail (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (xX : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T → F2)
    (rX : RLoc (Fin B) (Qb κ ι) T → F2)
    (xZ : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T → F2)
    (rZ : RLoc (Fin B) (Qb κ ι) T → F2)
    (A R : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) (hAR : ∀ k, A k + R k ∈ Sp k)
    (hfail : ¬ BlockCircFail H τX τZ (C.mat false) (C.meas ∪ fin) decS decS₁
      (xX + ∑ j, pairInjX (C.pl j) (R j), rX) (xZ + ∑ j, pairInjZ (C.pl j) (R j), rZ)) :
    TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ (xX + ∑ j, pairInjX (C.pl j) (A j), rX)
      (xZ + ∑ j, pairInjZ (C.pl j) (A j), rZ) (fun j => A j + R j) 0 := by
  obtain ⟨h1, h2⟩ := teleChain_records_of_syndrome H C fin τX τZ decS decS₁ xX rX xZ rZ A R
    (fun k => (hSp k _ (hAR k)).1) (fun k => (hSp k _ (hAR k)).2) hfail
  intro c F0
  have hfr := C.frameRun_add_defect (hgpSympStab H) Γ hΓS F0
    (c + fun k => sympMeasDec H C τX τZ decS decS₁ (xX + ∑ j, pairInjX (C.pl j) (A j), rX)
      (xZ + ∑ j, pairInjZ (C.pl j) (A j), rZ) (C.measTime k, (C.gate k).anc₁)
      (C.measTime k, (C.gate k).data)) c (fun k => fstBlock (A k + R k))
    (fun k => sndBlock (A k + R k)) (fun k => by
      rw [Pi.add_apply, add_comm (c k), add_assoc _ (c k) (c k), f2_add_self'', add_zero]
      exact h1 k)
  refine ⟨hfr, fun m hm hT => ?_⟩
  have hs := (hgpSympStab H).add_mem (h2 m hm hT) (hfr Nt m.2)
  convert hs using 1
  exact f2_regroup₂ _ _ _ _ _

/-- **With the pair relation, correctness up to carried defects is frame-level correctness**: if
the defects `Γ k (fstBlock (p k)) + sndBlock (p k)` are stabilizers and there are no initial
errors, the carried defects are stabilizers (`TeleChain.defectRun_mem`) and
`TeleFrameGoodDefect` gives `TeleFrameGood`. -/
theorem TeleFrameGoodDefect.teleFrameGood {H : Matrix κ ι F2} {C : TeleChain B T Nt}
    {fin : Finset (Fin (T + 1) × Fin B)}
    {τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S}
    {τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S}
    {decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)}
    {decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)}
    {Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2}
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    {a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T} {b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T}
    {p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2}
    (h : TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ a b p 0)
    (hpair : ∀ k, Γ k (fstBlock (p k)) + sndBlock (p k) ∈ hgpSympStab H) :
    TeleFrameGood H C fin τX τZ decS decS₁ Γ a b p := by
  have hD := C.defectRun_mem (hgpSympStab H) Γ hΓS _ hpair
  intro c F0
  obtain ⟨h1, h2⟩ := h c F0
  exact ⟨fun n i => ((hgpSympStab H).add_mem_iff_left (hD n i)).1 (h1 n i),
    fun m hm hT => ((hgpSympStab H).add_mem_iff_left (hD Nt m.2)).1 (h2 m hm hT)⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The frame-level bound up to carried defects for chains of teleported gates** (Gottesman
`arXiv:1310.2984v3`, Theorem 1, Section 5 and Sections 6–7, eqs. (28)–(29)). The statement of
`TeleFrameBound` with the graph-subspace hypothesis on `Sp k` replaced by zero syndromes of both
halves of its elements, the hypothesis on the zero-syndrome vectors dropped, and the good event
`TeleFrameGood` replaced by: every pair error differs from its representative by an element of
`Sp k`, and the run is correct up to carried defects (`TeleFrameGoodDefect`). -/
def TeleFrameDefectBound (H : Matrix κ ι F2) (S T B s K' ℓ Nt : ℕ) (p ε : ℝ) : Prop :=
  ∀ (C : TeleChain B T Nt) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2),
    (∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H) →
  ∀ (V : Fin Nt → LinearCode F2 (Qb κ ι ⊕ Qb κ ι))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)),
    (∀ k, ∀ v ∈ Sp k, hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0) →
    (∀ k, ∀ v : Symp (cssState (V k)).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (cssState (V k)).out ((cssState (V k)).circ.frag.outFrame v 0)) ∈
        Sp k) →
  ∀ (w : Finset (JointLoc (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers (fun k => cssState (V k)) fun _ => ℓ) → ℝ),
    (∀ Ψ x, 0 ≤ κ' Ψ x) → (∀ Ψ, ∑ x, κ' Ψ x = 1) →
    (∑ ω : JointSampleOf (steaneTowers (fun k => cssState (V k)) fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ¬ ((∀ k, towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k +
            supportedRep (Sp k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k)
              (pairRegion (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω k)) ∈ Sp k) ∧
          TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ
            (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 +
                ∑ k, pairInjX (C.pl k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k),
              readFlip ω.1.1.toLeft ω.1.2.1.1.2)
            (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 +
                ∑ k, pairInjZ (C.pl k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k),
              readFlip ω.1.1.toLeft ω.1.2.1.2.2)
            (fun k => towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k +
              supportedRep (Sp k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k)
                (pairRegion (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω k))) 0),
        jointWeight w κ' ω) ≤ ε

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The failure bound gives the frame-level bound up to carried defects**: outside the event
bounded by `TeleTowerBound.teleChain`, the pair errors differ from their representatives by
elements of `Sp k` (`add_supportedRep_mem`) and the run is correct up to carried defects
(`teleChain_frame_defect_of_not_fail`). -/
theorem TeleTowerBound.teleFrameDefectBound {H : Matrix κ ι F2} {S T B s K' Vd ℓ Nt : ℕ}
    {p ε : ℝ} (h : TeleTowerBound H S T B s K' Vd ℓ Nt p ε) (hVd : 1 ≤ Vd) :
    TeleFrameDefectBound H S T B s K' ℓ Nt p ε := by
  intro C fin τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ Γ hΓS V Sp hSp h0
    w hw κ' hκ0 hκ1
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => jointWeight_nonneg hw hκ0 ω)
    (h.teleChain hVd C fin τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ V Sp h0 w hw
      κ' hκ0 hκ1)
  intro ω hω
  rw [mem_filter] at hω ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hc
  obtain ⟨ht, hf⟩ := not_or.1 hc
  have hmem := fun k => add_supportedRep_mem (not_exists_not.1 ht k)
  exact hω.2 ⟨hmem, teleChain_frame_defect_of_not_fail H C fin τX τZ decS decS₁ Γ hΓS Sp hSp _ _ _
    _ (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω)
    (fun k => supportedRep (Sp k) (towerAnc (fun k => cssState (V k)) (fun _ => ℓ) ω k)
      (pairRegion (towerReg (fun k => cssState (V k)) (fun _ => ℓ) ω k))) hmem hf⟩

end SingleShotCSS
