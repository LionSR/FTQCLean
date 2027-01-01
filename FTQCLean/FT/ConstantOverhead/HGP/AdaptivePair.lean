/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.AdaptiveTower
import FTQCLean.FT.Tower.SingleShotEngine.TimeRank
import FTQCLean.FT.Tower.CSS.Inputs.AdaptiveInput

/-!
# Pair states and frame maps chosen from the frames of earlier gates

In the teleported gates of Gottesman `arXiv:1310.2984v3`, §6, l.441–449, the correction of a
teleported gate is chosen from the outcome of its logical Bell measurement: for the `π/8` gate the
next gate is teleported through a Clifford ancilla chosen from that outcome. For the engine of
`FTQCLean.FT.ConstantOverhead.HGP.AdaptiveRead` this is the instance of the law with adaptively
chosen branches whose branch is the whole history of the controller's frames after the gates: a
branch `h` fixes the frame maps `Γb h k` of the gates and the states `ρb h c` of the pairs, the
final bases are those of the engine, and the rule reads off the frames.

The choice is causal (`SingleShotBlocks.Phys.CausalSteps`): the frame map of gate `k` and the
state of the ancilla pair of gate `k` depend only on the frames after the gates `i < k`, and the
states of the initial pairs not at all. On every record the history is then the unique fixed
point of the controller (`Spec.adaptFrames`, by recursion along the gates), and the frame after
gate `i` chosen on a record reads only the records of rounds up to the measurement time of gate
`i` (`Spec.adaptFrames_congr`). That time is before the round in which the ancilla pair of every
later gate is injected, since a step lasts at least four rounds; so the state of every pair is
chosen on records written before any location acts on it, and the law with these branches is
normalized (`Spec.sum_adaptLawG_adaptFrames`, from
`CSSInput.sum_recDistI_outExt_adaptive_causalFault`), also when the Pauli faults are chosen on
the records of earlier rounds.
The same holds when the tower preparing a pair is also chosen from the history, as its state is
(`Spec.sum_adaptLawG_adaptFrames_conj`): the residual error of that tower then conjugates the
state chosen with it (`CSSInput.conjSigma_eq_conjSigma_zero`).

## Main statements

* `SingleShotBlocks.Phys.Spec.isRuleFix_adaptFrames`: reading off the frames fixes the history
  chosen on every record.
* `SingleShotBlocks.Phys.Spec.sum_adaptLawG_adaptFrames`: the law with causally chosen frame
  maps, pair states and Pauli faults is normalized.
* `SingleShotBlocks.Phys.Spec.sum_adaptLawG_adaptFrames_conj`: the same with residual errors
  chosen causally with the pair states.
* `SingleShotBlocks.Phys.Spec.tvDist_physAdaptFramesM_le`: the bound of the engine with causally
  chosen frame maps, pair states and towers of a menu (`Spec.physAdaptLawM`).
* `SingleShotBlocks.Phys.Spec.tvDist_physAdaptFrames_le`: its case with the towers of the pair
  slots, one per slot (`Spec.physAdaptLawG`).

**Scope restriction:** the restrictions of `FTQCLean.FT.ConstantOverhead.HGP.AdaptiveRead` and
`FTQCLean.FT.ConstantOverhead.HGP.AdaptiveTower` apply; the final bases are fixed. Choosing a branch
takes no time step and no location (`docs/paper-gaps/gottesman_unencoding.tex`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CSSTower SingleShotBlocks.Phys CSSInput ConstantOverheadJointNoise
  SingleShotCirc FTQCLean.Tower FTQCLean.Tower.Steane CircuitMemory

namespace CSSInput

/-- **A Pauli conjugate of a tensor product is the tensor product of the conjugated states**: the
conjugate by the Pauli operators `v i` of the tensor product of the states `ρ i` is the conjugate
by the identity of the tensor product of the states `ρ i` conjugated by `v i`. -/
theorem conjSigma_eq_conjSigma_zero {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, Fintype (B i)]
    [∀ i, DecidableEq (B i)] (v : ∀ i, Symp (B i) F2) (ρ : ∀ i, Matrix (B i → F2) (B i → F2) ℂ) :
    conjSigma v ρ = conjSigma 0 fun i => pmat (Symp.x (v i)) (Symp.z (v i)) * ρ i *
      (pmat (Symp.x (v i)) (Symp.z (v i)))ᴴ := by
  simp only [conjSigma, Pi.zero_apply, map_zero, CSSTower.pmat_zero_zero, conjTranspose_one,
      one_mul,
    mul_one]

end CSSInput

namespace SingleShotBlocks.Phys

/-- **A family chosen causally from the frames after the gates** (Gottesman `arXiv:1310.2984v3`,
§6, l.441: the correction depends on the result of an earlier measurement): the value `D h k`
for gate `k` depends on the history `h` of the frames only through the frames `h i` after the
gates `i < k`. -/
def CausalSteps {Nt : ℕ} {O α : Type*} (D : (Fin Nt → O) → Fin Nt → α) : Prop :=
  ∀ h h' k, (∀ i < k, h i = h' i) → D h k = D h' k

namespace Spec

open SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))
  (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
  (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) {O : Type} [AddCommGroup O]
  [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
  (Γb : (Fin Nt → O) → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)

/-! ### The history of frames chosen on a record -/

open Classical in
/-- **The history of frames chosen on a record**: a history `h` of the frames after the gates
that the controller with the frame maps `Γb h` reproduces on the record. For a causal family of
frame maps there is exactly one (`Spec.existsUnique_adaptFrames`): the frame after gate `k` is
computed with the frame maps chosen from the frames after the earlier gates. -/
noncomputable def adaptFrames (rec : E.Lab → Bool) : Fin Nt → O :=
  if h : ∃ f, (fun k => E.physFrame decS decS₁ (zDecS decS) (zDecS₁ decS₁) (Γb f) rd rec k) = f
  then h.choose else 0

variable {Γb}

theorem existsUnique_adaptFrames (hΓ : CausalSteps Γb) (rec : E.Lab → Bool) :
    ∃! f, (fun k => E.physFrame decS decS₁ (zDecS decS) (zDecS₁ decS₁) (Γb f) rd rec k) = f :=
  ATower.existsUnique_fix_of_rank (fun k : Fin Nt => (k : ℕ)) _ fun y y' i h =>
    E.physFrame_congr _ _ _ _ rd i (fun j hj => hΓ y y' j fun m hm => h m (lt_of_lt_of_le hm hj))
      fun _ _ => rfl

theorem adaptFrames_spec (hΓ : CausalSteps Γb) (rec : E.Lab → Bool) :
    (fun k => E.physFrame decS decS₁ (zDecS decS) (zDecS₁ decS₁)
      (Γb (E.adaptFrames decS decS₁ rd Γb rec)) rd rec k) = E.adaptFrames decS decS₁ rd Γb rec := by
  have h := (E.existsUnique_adaptFrames decS decS₁ rd hΓ rec).exists
  rw [adaptFrames, dite_eq_left h]
  exact h.choose_spec

/-- **Reading off the frames fixes the history chosen on every record**: with the controllers of
the branches `h` with the final bases of `E` and the frame maps `Γb h`, the rule reading off the
frames fixes the history `Spec.adaptFrames` chosen on a record. -/
theorem isRuleFix_adaptFrames {fin : Finset (Fin (T + 1) × Fin B)} (hΓ : CausalSteps Γb) :
    IsRuleFix (E.branchCtrl decS decS₁ rd fin (fun _ => E.finalBasis) Γb) Prod.fst
      (E.adaptFrames decS decS₁ rd Γb) := fun rec b => by
  change (fun k => E.physFrame decS decS₁ (zDecS decS) (zDecS₁ decS₁) (Γb b) rd rec k) = b ↔ _
  refine ⟨fun h => (E.existsUnique_adaptFrames decS decS₁ rd hΓ rec).unique h
    (E.adaptFrames_spec decS decS₁ rd hΓ rec), fun h => ?_⟩
  subst h
  exact E.adaptFrames_spec decS decS₁ rd hΓ rec

/-- **The frame after gate `i` chosen on a record is known at the measurement time of gate `i`**:
it depends only on the records of rounds up to that time. -/
theorem adaptFrames_congr (hΓ : CausalSteps Γb) {rec rec' : E.Lab → Bool} (i : Fin Nt)
    (h : ∀ l, E.timeRank l ≤ E.chain.measTime i → rec l = rec' l) :
    E.adaptFrames decS decS₁ rd Γb rec i = E.adaptFrames decS decS₁ rd Γb rec' i := by
  have key : ∀ n, ∀ i : Fin Nt, (i : ℕ) = n →
      (∀ l, E.timeRank l ≤ E.chain.measTime i → rec l = rec' l) →
      E.adaptFrames decS decS₁ rd Γb rec i = E.adaptFrames decS decS₁ rd Γb rec' i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hag
      rw [← E.adaptFrames_spec decS decS₁ rd hΓ rec, ← E.adaptFrames_spec decS decS₁ rd hΓ rec']
      refine E.physFrame_congr _ _ _ _ rd i (fun j hj => hΓ _ _ j fun m hm => ?_) hag
      have hmi : (m : ℕ) < i := lt_of_lt_of_le hm hj
      refine ih m (hi ▸ hmi) m rfl fun l hl => hag l (hl.trans ?_)
      have e1 : (E.chain.measTime m : ℕ) = E.chain.start + E.chain.period * m + 2 := rfl
      have e2 : (E.chain.measTime i : ℕ) = E.chain.start + E.chain.period * i + 2 := rfl
      have := Nat.mul_le_mul_left E.chain.period hmi.le
      omega
  exact key _ i rfl h

/-! ### The law with causally chosen branches is normalized -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law with causally chosen frame maps, pair states and Pauli faults is normalized**
(Gottesman `arXiv:1310.2984v3`, §6, l.441, and §2, l.95–125). Let the frame maps `Γb h k` and
the states `ρb h` of the ancilla pairs of the gates `k` depend only on the frames after the gates
before `k`, and let the states of the initial pairs not depend on the history. Let the Pauli
fault `F r l` at every location `l` depend on the record `r` only through the labels of earlier
rounds (`hF`), as for an adversary choosing the faults from the outcomes already measured. Then on
the density matrices `ρb h c`, each conjugated by a Pauli operator `v c`, the law of the engine
whose branch is the history chosen on the record (`Spec.adaptFrames`), with the final bases of
`E` and the faults chosen on the record, has total mass `1`. Faults that do not depend on the
record are the case `F = fun _ => F₀`. -/
theorem sum_adaptLawG_adaptFrames [Fintype O] [DecidableEq O] (fin : Finset (Fin (T + 1) × Fin B))
    (hΓ : CausalSteps Γb)
    {ρb : (Fin Nt → O) → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hρ : ∀ h c, MTower.IsDensity (ρb h c))
    (hρc : CausalSteps fun h k => ρb h (Fin.castAdd Ni k))
    (hρ0 : ∀ h h' j, ρb h (Fin.natAdd Nt j) = ρb h' (Fin.natAdd Nt j))
    (v : Fin (Nt + Ni) → Symp (Qb κ ι ⊕ Qb κ ι) F2) {F : (E.Lab → Bool) → E.labsJ → Fault}
    (hF : ∀ r r' l, (∀ j, E.timeRank j < E.timeRank l.val → r j = r' j) → F r l = F r' l) :
    ∑ o, E.adaptLawG (E.branchCtrl decS decS₁ rd fin (fun _ => E.finalBasis) Γb)
      (fun _ => E.finalBasis) (E.adaptFrames decS decS₁ rd Γb)
      (fun h => outExt E.pairIn (conjSigma v (ρb h))) F o = 1 := by
  rw [sum_adaptLawG]
  let sel := E.adaptFrames decS decS₁ rd Γb
  let C := rebase (E.circJ fun _ => ()) fun l => (E.withFinal E.finalBasis).basis l.val
  have hext : ∀ (r r' : E.labsJ → Bool) (n : ℕ),
      (∀ j : E.labsJ, E.timeRank j.val < n → r j = r' j) →
      ∀ j : E.Lab, E.timeRank j < n → (CSSLine.ext r : E.Lab → Bool) j = CSSLine.ext r' j := by
    intro r r' n hr j hj
    unfold CSSLine.ext
    split_ifs with hlJ
    · exact hr ⟨j, hlJ⟩ hj
    · rfl
  have key := sum_recDistI_outExt_adaptive_causalFault (C := C) (bas := fun _ => C.basis)
    (F := fun r => F (CSSLine.ext r)) (rk := fun l => E.timeRank l.val)
    ⟨⟨E.pairwise_circProgJ, fun _ _ _ _ => rfl⟩, fun r r' l hr =>
      hF _ _ l (hext r r' _ hr)⟩ E.pairIn E.prepFirst_circProgJ
    (fun r c => pmat (Symp.x (v c)) (Symp.z (v c)) * ρb (sel (CSSLine.ext r)) c *
      (pmat (Symp.x (v c)) (Symp.z (v c)))ᴴ) (fun _ => 1)
    (fun r c => (isDensity_pmat_conj (hρ _ c) _ _).trace_eq) E.pairRound ?_
    (fun _ _ _ hx h => E.pairRound_le_timeRank_of_mem_supp hx h)
  · rw [Finset.prod_const_one, Complex.one_re] at key
    exact key
  · intro r r' c hr
    refine congrArg (fun M => pmat (Symp.x (v c)) (Symp.z (v c)) * M *
      (pmat (Symp.x (v c)) (Symp.z (v c)))ᴴ) ?_
    induction c using Fin.addCases with
    | left k =>
      refine hρc (sel (CSSLine.ext r)) (sel (CSSLine.ext r')) k fun i hi =>
        E.adaptFrames_congr decS decS₁ rd hΓ i fun l hl => ?_
      unfold CSSLine.ext
      split_ifs with hlJ
      · refine hr ⟨l, hlJ⟩ (lt_of_le_of_lt hl ?_)
        rw [E.pairRound_castAdd]
        have h4 := E.chain.four_le_period
        have := Nat.mul_le_mul_left E.chain.period (Nat.succ_le_of_lt hi)
        have e1 : (E.chain.measTime i : ℕ) = E.chain.start + E.chain.period * i + 2 := rfl
        rw [Nat.mul_succ] at this
        omega
      · rfl
    | right j => exact hρ0 (sel (CSSLine.ext r)) (sel (CSSLine.ext r')) j

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The law with causally chosen frame maps, pair states, residual errors and Pauli faults is
normalized** (Gottesman `arXiv:1310.2984v3`, §6, l.441, and §2, l.95–125). As
`Spec.sum_adaptLawG_adaptFrames`, with the Pauli operator `R h c` conjugating the state of pair
`c` chosen from the history `h` as the state is: for the ancilla pair of gate `k` it depends only
on the frames after the gates before `k`, for the initial pairs not at all. -/
theorem sum_adaptLawG_adaptFrames_conj [Fintype O] [DecidableEq O]
    (fin : Finset (Fin (T + 1) × Fin B)) (hΓ : CausalSteps Γb)
    {ρb : (Fin Nt → O) → Fin (Nt + Ni) → Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hρ : ∀ h c, MTower.IsDensity (ρb h c))
    (hρc : CausalSteps fun h k => ρb h (Fin.castAdd Ni k))
    (hρ0 : ∀ h h' j, ρb h (Fin.natAdd Nt j) = ρb h' (Fin.natAdd Nt j))
    {R : (Fin Nt → O) → Fin (Nt + Ni) → Symp (Qb κ ι ⊕ Qb κ ι) F2}
    (hRc : CausalSteps fun h k => R h (Fin.castAdd Ni k))
    (hR0 : ∀ h h' j, R h (Fin.natAdd Nt j) = R h' (Fin.natAdd Nt j))
    {F : (E.Lab → Bool) → E.labsJ → Fault}
    (hF : ∀ r r' l, (∀ j, E.timeRank j < E.timeRank l.val → r j = r' j) → F r l = F r' l) :
    ∑ o, E.adaptLawG (E.branchCtrl decS decS₁ rd fin (fun _ => E.finalBasis) Γb)
      (fun _ => E.finalBasis) (E.adaptFrames decS decS₁ rd Γb)
      (fun h => outExt E.pairIn (conjSigma (R h) (ρb h))) F o = 1 := by
  have e : (fun h => outExt E.pairIn (conjSigma (R h) (ρb h))) = fun h =>
      outExt E.pairIn (conjSigma 0 fun c => pmat (Symp.x (R h c)) (Symp.z (R h c)) * ρb h c *
        (pmat (Symp.x (R h c)) (Symp.z (R h c)))ᴴ) :=
    funext fun h => by rw [conjSigma_eq_conjSigma_zero]
  rw [e]
  refine E.sum_adaptLawG_adaptFrames decS decS₁ rd fin hΓ
    (fun h c => isDensity_pmat_conj (hρ h c) _ _) (fun h h' k hk => ?_) (fun h h' j => ?_) 0 hF
  · have h1 : R h (Fin.castAdd Ni k) = R h' (Fin.castAdd Ni k) := hRc h h' k hk
    have h2 : ρb h (Fin.castAdd Ni k) = ρb h' (Fin.castAdd Ni k) := hρc h h' k hk
    beta_reduce
    rw [h1, h2]
  · rw [hR0 h h' j, hρ0 h h' j]

end Spec

namespace Spec

open CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace ConstantOverheadCircuit
  SingleShotBlocks SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The bound of the engine with frame maps, pair states and towers chosen from the frames of
earlier gates** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, and §6, l.441–449). The
noise is on the locations of a menu `Y` of `N` towers fit for a tower; tower `t` is assigned to
the slot `slot t` of the `Nt + Ni` pair slots, at most `Vd` towers to each slot, and has residual
subspace `SpY t` with halves of zero syndrome and the hypothesis `h0` of the tower bound. The
branch is a history `h` of the controller's frames after the gates; it fixes the frame maps
`Γb h`, preserving the stabilizer, with gate actions `M h` of the read-out, the pair states
`ρb h c`, density matrices whose phase-point coefficients live on points with halves of zero
syndrome, and the menu tower `pick h c`, assigned to slot `c`, that prepares the pair of slot `c`.
The choice is causal: the frame map of gate `k`, the state of its ancilla pair and the tower
preparing it depend only on the frames after the gates before `k` (`Phys.CausalSteps`), and the
states and towers of the initial pairs not at all. On every record the history is the one the
controller reproduces (`Spec.adaptFrames`), and the final bases are those of `E`. The adversary's
kernel `κP` sees the fault path and the ideal records of the towers, and chooses the faults of
the towers and a causal strategy of the cell faults (`Spec.Strategy`), which sees the outcomes of
the engine of strictly earlier rounds and neither the outcomes of the same or later rounds nor
the quantum state. Suppose that on every sample of positive weight whose induced engine sample,
for every choice `Fe` of the cell faults and pulled to the towers of every history, is in the
good event `SingleShotCSS.TeleInitGoodAll`, the error of every menu tower `pick h c` plus its
representative on its region stabilizes `ρb h c` (`hfix`). Then the
intermediate law `Spec.physAdaptLawM` is within `ε` in total variation of the law whose
probability of the read-outs `o` is the signed pushforward of the coefficients of the tensor
product of the pair states of the history `o.1` along its carried frames `Spec.pairFrameOut` and
its shifted logical run `Spec.pairLogicalOut`, each final read-out reduced to the component of
the final basis of its block; this law is a probability law. The normalization of the law with
these branches is `Spec.sum_adaptLawG_adaptFrames_conj`: the residual error conjugating the
ancilla pair of gate `k` is that of the tower `pick h k`, chosen with the state of the pair, and
the cell faults are causal (`Spec.faultOf_cellFault_congr`). -/
theorem tvDist_physAdaptFramesM_le {s K' Vd ℓ N : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd N FTQCLean.Tower.Steane.pairThreshold
      FTQCLean.Tower.Steane.badConst (steaneTowerFail (Fintype.card (Qb κ ι)) ℓ) p ε)
    (hε : ε < 1)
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
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (Γb : (Fin Nt → X0 × Y0) → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓc : CausalSteps Γb)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : (Fin Nt → X0 × Y0) → Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (rdx.prod rdz) (Γb b j v) = M b j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    (Y : Fin N → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hY : ∀ t, (Y t).IsTowerPrep)
    (SpY : Fin N → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSpY : ∀ t, ∀ v ∈ SpY t,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (slot : Fin N → Fin (Nt + Ni)) (hslot : ∀ c, #(univ.filter fun t => slot t = c) ≤ Vd)
    (pick : (Fin Nt → X0 × Y0) → Fin (Nt + Ni) ↪ Fin N) (hpick : ∀ b c, slot (pick b c) = c)
    (hpc : CausalSteps fun b k => pick b (Fin.castAdd Ni k))
    (hp0 : ∀ b b' j, pick b (Fin.natAdd Nt j) = pick b' (Fin.natAdd Nt j))
    (ρb : (Fin Nt → X0 × Y0) → Fin (Nt + Ni) →
      Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρ : ∀ b c, MTower.IsDensity (ρb b c))
    (hρc : CausalSteps fun b k => ρb b (Fin.castAdd Ni k))
    (hρ0 : ∀ b b' j, ρb b (Fin.natAdd Nt j) = ρb b' (Fin.natAdd Nt j))
    (hsupp : ∀ b c x z, ppCoef (ρb b c) x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0)
    (w : Finset (JointLoc (steaneTowers Y fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers Y fun _ => ℓ) E.Cells) →
      TowerRec (steaneTowers Y fun _ => ℓ) →
      E.Strategy × TowerChoice (steaneTowers Y fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ r x, 0 ≤ κP Ψ r x) (hκ1 : ∀ Ψ r, ∑ x, κP Ψ r x = 1)
    (h0 : ∀ t, ∀ v : Symp (Y t).circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap (Y t).out ((Y t).circ.frag.outFrame v 0)) ∈ SpY t)
    (hfix : ∀ ω : JointSampleOf (steaneTowers Y fun _ => ℓ) E.Cells E.Strategy,
      jointWeightRec w κP ω ≠ 0 → (∀ (Fe : E.Cells → Fault) b, TeleInitGoodAll H E.chain
        E.init_le fin (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ E.effXC E.effZC
        (fun c => Steane.steanePT (Y (pick b c)) ℓ)
        (fun k => SpY (pick b (Fin.castAdd Ni k)))
        (fun j => SpY (pick b (Fin.natAdd Nt j))) E.init₁ E.init₂
        ((E.engSample (ω.withChoice Fe)).pull (pick b))) →
      ∀ b c, pairSymp.symm (towerAnc Y (fun _ => ℓ) ω (pick b c) +
        supportedRep (SpY (pick b c)) (towerAnc Y (fun _ => ℓ) ω (pick b c))
          (pairRegion (towerReg Y (fun _ => ℓ) ω (pick b c)))) ∈ stateStab (ρb b c)) :
    IsProbDist (fun o => ppPush (sigmaTensor (ρb o.1)) (fun x z =>
        (fun k => E.pairFrameOut (Γb o.1) (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (E.finalBasis m.val.2)
            (E.pairLogicalOut (Γb o.1) (rdx.prod rdz) lk (M o.1) (bitPairVec x z) m.val.2)))
        o) ∧
      tvDist (E.physAdaptLawM decS decS₁ (rdx.prod rdz) fin (fun _ => E.finalBasis) Γb
          (E.adaptFrames decS decS₁ (rdx.prod rdz) Γb) (fun t => Steane.steanePT (Y t) ℓ)
          pick ρb w κP)
        (fun o => ppPush (sigmaTensor (ρb o.1)) (fun x z =>
          (fun k => E.pairFrameOut (Γb o.1) (rdx.prod rdz) (bitPairVec x z) k,
            fun m : fin => LogicalCSS.selPair (E.finalBasis m.val.2)
              (E.pairLogicalOut (Γb o.1) (rdx.prod rdz) lk (M o.1) (bitPairVec x z) m.val.2)))
          o) ≤ ε := by
  have key := E.tvDist_physAdaptLawM_le (δ := 0) h (by rwa [add_zero]) hHX hHZ hd hL hc decS
    hdecS decS₁ hdecS₁ hsX hsZ hKX hKZ
    (fun _ => E.finalBasis) Γb hΓS hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL
    (E.isRuleFix_adaptFrames decS decS₁ (rdx.prod rdz) hΓc) (fun t => Steane.steanePT (Y t) ℓ)
    SpY hSpY slot hslot pick hpick ρb hρ hsupp w hw κP hκ0 hκ1 ∅
    (fun t => Steane.towerFail (Y t) ℓ)
    (fun t => quality_steanePT (hY t) ℓ (by rw [ite_eq_right (Finset.notMem_empty t)]; exact h0 t))
    (Finset.sum_eq_zero fun _ hω => by simp at hω).le hfix fun ω _ =>
      E.sum_adaptLawG_adaptFrames_conj decS decS₁ (rdx.prod rdz) fin hΓc hρ hρc hρ0
        (R := fun b c => E.towerRes (fun c => Steane.steanePT (Y c) ℓ) ω.1.1 ω.1.2.2 ω.2 (pick b c))
        (fun b b' k hk => congrArg (E.towerRes (fun c => Steane.steanePT (Y c) ℓ) ω.1.1 ω.1.2.2 ω.2)
          (hpc b b' k hk))
        (fun b b' j => congrArg (E.towerRes (fun c => Steane.steanePT (Y c) ℓ) ω.1.1 ω.1.2.2 ω.2)
          (hp0 b b' j)) fun _ _ l h => E.faultOf_cellFault_congr ω.1.1 ω.1.2.1.property l.val h
  exact ⟨key.1, key.2.trans_eq (add_zero ε)⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The bound of the engine with frame maps and pair states chosen from the frames of earlier
gates** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, and §6, l.441–449). The branch is a
history `h` of the controller's frames after the gates; it fixes the frame maps `Γb h`,
preserving the stabilizer, with gate actions `M h` of the read-out, and the pair states `ρb h c`,
density matrices whose phase-point coefficients live on points with halves of zero syndrome. The
choice is causal: the frame map of gate `k` and the state of its ancilla pair depend only on the
frames after the gates before `k` (`Phys.CausalSteps`), and the states of the initial pairs not
at all. On every record the history is the one the controller reproduces
(`Spec.adaptFrames`), the final bases are those of `E`, and the remaining hypotheses are those of
`Spec.tvDist_physAdaptLawG_le`. Then the intermediate law `Spec.physAdaptLawG` is within `ε` in
total variation of the law whose probability of the read-outs `o` is the signed pushforward of
the coefficients of the tensor product of the pair states of the history `o.1` along its carried
frames `Spec.pairFrameOut` and its shifted logical run `Spec.pairLogicalOut`, each final read-out
reduced to the component of the final basis of its block; this law is a probability law. This
is `Spec.tvDist_physAdaptFramesM_le` with the towers of the pair slots as the menu, the pair of
slot `c` prepared by tower `c` in every history. -/
theorem tvDist_physAdaptFrames_le {s K' Vd ℓ : ℕ} {p ε : ℝ}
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
    {X0 Y0 : Type} [AddCommGroup X0] [Module F2 X0] [Fintype X0] [DecidableEq X0]
    [AddCommGroup Y0] [Module F2 Y0] [Fintype Y0] [DecidableEq Y0]
    (Γb : (Fin Nt → X0 × Y0) → Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓc : CausalSteps Γb)
    (hΓS : ∀ b k, ∀ v ∈ hgpSympStab H, Γb b k v ∈ hgpSympStab H)
    (hΓ0 : ∀ b k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γb b k v = 0)
    (rdx : Symp (Qb κ ι) F2 →ₗ[F2] X0) (rdz : Symp (Qb κ ι) F2 →ₗ[F2] Y0)
    (hrd : ∀ s ∈ hgpSympStab H, (rdx.prod rdz) s = 0)
    (hrdX : ∀ v, Symp.x v = 0 → rdx v = 0) (hrdZ : ∀ v, Symp.z v = 0 → rdz v = 0)
    (lk : Fin B × Fin B → (Fin B → X0 × Y0) → Fin B → X0 × Y0)
    (hlk : ∀ e F i, (rdx.prod rdz) (TeleChain.linkSymp e F i) =
      lk e (fun j => (rdx.prod rdz) (F j)) i)
    (M : (Fin Nt → X0 × Y0) → Fin Nt → (X0 × Y0) →ₗ[F2] X0 × Y0)
    (hM : ∀ b j v, hgpSympCheck H *ᵥ v = 0 →
      (rdx.prod rdz) (Γb b j v) = M b j ((rdx.prod rdz) v))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    (X : Fin (Nt + Ni) → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)) (hX : ∀ c, (X c).IsTowerPrep)
    (ρb : (Fin Nt → X0 × Y0) → Fin (Nt + Ni) →
      Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ)
    (hρ : ∀ b c, MTower.IsDensity (ρb b c))
    (hρc : CausalSteps fun b k => ρb b (Fin.castAdd Ni k))
    (hρ0 : ∀ b b' j, ρb b (Fin.natAdd Nt j) = ρb b' (Fin.natAdd Nt j))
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
            (pairRegion (towerReg X (fun _ => ℓ) ω c))) ∈ stateStab (ρb b c)) :
    IsProbDist (fun o => ppPush (sigmaTensor (ρb o.1)) (fun x z =>
        (fun k => E.pairFrameOut (Γb o.1) (rdx.prod rdz) (bitPairVec x z) k,
          fun m : fin => LogicalCSS.selPair (E.finalBasis m.val.2)
            (E.pairLogicalOut (Γb o.1) (rdx.prod rdz) lk (M o.1) (bitPairVec x z) m.val.2)))
        o) ∧
      tvDist (E.physAdaptLawG decS decS₁ (rdx.prod rdz) fin (fun _ => E.finalBasis) Γb
          (E.adaptFrames decS decS₁ (rdx.prod rdz) Γb) (fun c => Steane.steanePT (X c) ℓ)
          ρb w κP)
        (fun o => ppPush (sigmaTensor (ρb o.1)) (fun x z =>
          (fun k => E.pairFrameOut (Γb o.1) (rdx.prod rdz) (bitPairVec x z) k,
            fun m : fin => LogicalCSS.selPair (E.finalBasis m.val.2)
              (E.pairLogicalOut (Γb o.1) (rdx.prod rdz) lk (M o.1) (bitPairVec x z) m.val.2)))
          o) ≤ ε := by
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
  exact E.tvDist_physAdaptFramesM_le h hε hHX hHZ hd hL hc decS hdecS decS₁ hdecS₁ hsX hsZ hKX
    hKZ Γb hΓc hΓS hΓ0 rdx rdz hrd hrdX hrdZ lk hlk M hM fin hfinL X hX (Fin.append Sp Sp0) hSpA
    id (fun c => (Finset.card_le_one.2 fun _ ha _ hb => by simp_all).trans hVd)
    (fun _ => Function.Embedding.refl _) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) ρb hρ hρc hρ0 hsupp w hw κP hκ0 hκ1
    (fun c => by
      induction c using Fin.addCases with
      | left k => rw [Fin.append_left]; exact h0 k
      | right j => rw [Fin.append_right]; exact h00 j)
    fun ω hω hg b c => hfix ω hω (fun Fe => by
      have hb := hg Fe b
      rw [e1, e2, JointSampleOf.pull_refl] at hb
      exact hb) b c

end Spec

end SingleShotBlocks.Phys
