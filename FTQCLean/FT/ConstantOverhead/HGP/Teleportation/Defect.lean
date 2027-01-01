/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Prep

/-!
# Chains of teleported gates without the pair relation

Gottesman `arXiv:1310.2984v3`, Section 6 (lines 441–445), performs a logical gate `U` by
teleporting the data through the state `(I ⊗ Ū)|Φ̄⟩` and correcting by a Pauli operator. The
corrected output of a good run is the logical run for an ideal tape whose ancilla pairs
`(u₁ k, u₂ k)` satisfy the pair relation `Γ k (u₁ k) + u₂ k ∈ hgpSympStab H` of the correction
`Γ k`, and for pair errors in the residual subspace of the correction
(`SingleShotCSS.pairLogicalRun_eq_logicalRun`). Here neither relation is assumed, and `Γ k` is
any linear frame map preserving the points of zero syndrome. The corrected output is again a
logical run, in which step `k` writes on its output block the logical action of the step on its
data block plus a logical shift `d k`: the read-out of the failure `Γ k (u₁ k) + u₂ k` of the pair
relation of the ideal tape plus that of the failure `Γ k (fstBlock (p k)) + sndBlock (p k)` of
the pair error. When both failures are stabilizers the shift vanishes and the run is the logical
run of `FTQCLean/FT/ConstantOverhead/HGP/Teleportation/LogicalLaw.lean`.

## Main definitions

* `SingleShotBlocks.TeleChain.pairLogicalRun`: the logical run with a logical shift per step.

## Main statements

* `SingleShotBlocks.TeleChain.idealRun_add_frameRun`: the noiseless point plus the frame of the
  noiseless records is exactly a carried quantity whose step `k` writes `Γ k (u₁ k) + u₂ k` plus
  `Γ k` of its data block.
* `SingleShotCSS.teleOut_eq_pairLogicalRun_of_good`: on a run correct up to carried defects, the
  corrected outcome is the shifted logical run, with no pair relation.
* `SingleShotCSS.pairLogicalRun_eq_logicalRun`: with both pair relations the shift vanishes.
-/

open Finset Matrix

namespace SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt)

section Ideal

variable {V : Type*} [AddCommGroup V] [Module F2 V]
  (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)

/-- **The corrected noiseless point, exactly** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–445, state-level reading of teleportation through `(I ⊗ Ū)|Φ̄⟩`): when the links act
additively, the point of every block plus the Pauli frame kept from the noiseless records equals
the carried quantity which starts at the initial points `π0` and whose step `k` writes on its
output block the failure `Γ k (u₁ k) + u₂ k` of the pair relation plus `Γ k` of its data block.
No relation between the halves `u₁ k`, `u₂ k` of the ancilla pairs is assumed. -/
theorem idealRun_add_frameRun (hadd : ∀ e F G, lk e (F + G) = lk e F + lk e G)
    (Γ : Fin Nt → V →ₗ[F2] V) (π0 : Fin B → V) (u₁ u₂ : Fin Nt → V) :
    ∀ n i, C.idealRun lk π0 u₂ n i + C.frameRun lk Γ 0 (C.idealRec lk π0 u₁ u₂) n i =
      C.blockRun lk π0 (fun k F => Γ k (u₁ k) + u₂ k + Γ k (F (C.gate k).data)) n i := by
  intro n
  induction n with
  | zero => intro i; simp [idealRun, frameRun, blockRun]
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · simp only [idealRun, idealRec, frameRun] at ih ⊢
      rw [blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn, blockRun_succ _ _ _ _ hn,
        ← Pi.add_apply (C.linkApply lk _ _), ← C.linkApply_add lk hadd]
      refine congrArg (fun F => C.linkApply lk ⟨n, hn⟩ F i) (funext fun j => ?_)
      simp only [Pi.add_apply]
      split_ifs
      · rw [← ih, map_add, map_add, map_add]
        abel
      · rw [add_zero]
      · exact ih j
    · simp only [idealRun, frameRun, blockRun, hn, dite_false] at ih ⊢
      exact ih i

end Ideal

section Logical

variable {O : Type*} [AddCommGroup O] [Module F2 O]

/-- **The logical run with logical shifts** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–445): block `i` starts with the logical value `x0 i`, step `k` writes on its output
block the shift `d k` plus `M k` of the value of its data block and clears its data block and its
first ancilla block; the link of step `k` acts on the values by `lk`. With `d = 0` this is
`logicalRun`. -/
def pairLogicalRun (lk : Fin B × Fin B → (Fin B → O) → Fin B → O) (M : Fin Nt → O →ₗ[F2] O)
    (x0 : Fin B → O) (d : Fin Nt → O) : ℕ → Fin B → O :=
  C.blockRun lk x0 fun k x => d k + M k (x (C.gate k).data)

end Logical

end SingleShotBlocks.TeleChain

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {S T B Nt : ℕ}

section Readout

variable {O : Type*} [AddCommGroup O] [Module F2 O]

private theorem f2_out_defect {V : Type*} [AddCommGroup V] [Module F2 V] (a b c d e : V) :
    a + b + c = (a + d) + e + (b + c + d + e) := by
  have hd : d + d = 0 := by rw [← two_smul F2 d, show (2 : F2) = 0 from rfl, zero_smul]
  have he : e + e = 0 := by rw [← two_smul F2 e, show (2 : F2) = 0 from rfl, zero_smul]
  calc a + b + c = a + b + c + (d + d) + (e + e) := by rw [hd, he, add_zero, add_zero]
    _ = _ := by abel

omit [Fintype κ] [Fintype ι] in
private theorem rd_eq_add_of_mem {H : Matrix κ ι F2} {rd : Symp (Qb κ ι) F2 →ₗ[F2] O}
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) {f b c d e : Symp (Qb κ ι) F2}
    (h : b + c + d + e ∈ hgpSympStab H) : rd (f + b + c) = rd (f + d + e) := by
  rw [f2_out_defect f b c d e, map_add (f := rd) (f + d + e), hrd _ h, add_zero]

/-- **On a run correct up to carried defects, the corrected outcome is a shifted logical run,
with no pair relation** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–445: teleportation
through `(I ⊗ Ū)|Φ̄⟩` with a Pauli correction). Let the frame maps `Γ k` be linear and preserve
the points of zero syndrome, let the halves of the pair errors `p k` and the initial errors `e0`
and initial points `π0` have zero syndrome, and let the ideal ancilla pairs `(u₁ k, u₂ k)` be
arbitrary except that the failure `Γ k (u₁ k) + u₂ k` of their pair relation has zero syndrome.
Let `rd` vanish on the stabilizers, see the links as `lk`, and act after `Γ k` as `M k` on points
of zero syndrome. Then the corrected outcome of every final read-out after the last step is the
logical run of the read-outs of `π0 i + e0 i` in which step `k` is shifted by the read-out of the
failure of the pair relation of the ideal pair plus that of the pair error. -/
theorem teleOut_eq_pairLogicalRun_of_good {H : Matrix κ ι F2} {C : TeleChain B T Nt}
    {fin : Finset (Fin (T + 1) × Fin B)}
    {τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S}
    {τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S}
    {decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)}
    {decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)}
    {Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2}
    {a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T} {b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T}
    {p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2} {e0 : Fin B → Symp (Qb κ ι) F2}
    (hgood : TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ a b p e0)
    (hΓ0 : ∀ k v, hgpSympCheck H *ᵥ v = 0 → hgpSympCheck H *ᵥ Γ k v = 0)
    (hp : ∀ k, hgpSympCheck H *ᵥ fstBlock (p k) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (p k) = 0)
    (he0 : ∀ i, hgpSympCheck H *ᵥ e0 i = 0)
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (lk : Fin B × Fin B → (Fin B → O) → Fin B → O)
    (hlk : ∀ e F i, rd (TeleChain.linkSymp e F i) = lk e (fun j => rd (F j)) i)
    (M : Fin Nt → O →ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd (Γ j v) = M j (rd v))
    (π0 : Fin B → Symp (Qb κ ι) F2) (hπ0 : ∀ i, hgpSympCheck H *ᵥ π0 i = 0)
    (u₁ u₂ : Fin Nt → Symp (Qb κ ι) F2) (hu : ∀ k, hgpSympCheck H *ᵥ (Γ k (u₁ k) + u₂ k) = 0)
    {m : Fin (T + 1) × Fin B} (hm : m ∈ fin) (hlate : C.start + C.period * Nt ≤ m.1) :
    teleOut H C τX τZ decS decS₁ Γ rd 0 (C.idealRec TeleChain.linkSymp π0 u₁ u₂)
        (fun m => C.idealRun TeleChain.linkSymp π0 u₂ Nt m.2) a b m =
      C.pairLogicalRun lk M (fun i => rd (π0 i) + rd (e0 i))
        (fun k => rd (Γ k (u₁ k) + u₂ k) + rd (Γ k (fstBlock (p k)) + sndBlock (p k))) Nt m.2 := by
  have h2 := (hgood (C.idealRec TeleChain.linkSymp π0 u₁ u₂) 0).2 m hm hlate
  have hδ : ∀ k, hgpSympCheck H *ᵥ (Γ k (fstBlock (p k)) + sndBlock (p k)) = 0 := fun k => by
    rw [mulVec_add, hΓ0 k _ (hp k).1, (hp k).2, add_zero]
  have hA := C.idealRun_add_frameRun TeleChain.linkSymp TeleChain.linkSymp_add Γ π0 u₁ u₂ Nt m.2
  have hsum := C.blockRun_add TeleChain.linkSymp TeleChain.linkSymp TeleChain.linkSymp
    TeleChain.linkSymp_add π0 e0
    (fun k F => Γ k (u₁ k) + u₂ k + (Γ k (fstBlock (p k)) + sndBlock (p k)) +
      Γ k (F (C.gate k).data))
    (fun k F => Γ k (u₁ k) + u₂ k + Γ k (F (C.gate k).data))
    (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) + Γ k (F (C.gate k).data))
    (fun k F G => by
      simp only [Pi.add_apply, map_add]
      abel) Nt m.2
  have hrun := C.blockRun_comp_of_inv (fun v => hgpSympCheck H *ᵥ v = 0) (mulVec_zero _) rd
    (map_zero rd) TeleChain.linkSymp lk (fun e F hF => hgpSympCheck_linkSymp e F hF)
    (fun e F _ => hlk e F) (π0 + e0)
    (fun i => by rw [Pi.add_apply, mulVec_add, hπ0, he0, add_zero])
    (fun k F => Γ k (u₁ k) + u₂ k + (Γ k (fstBlock (p k)) + sndBlock (p k)) +
      Γ k (F (C.gate k).data))
    (fun k x => rd (Γ k (u₁ k) + u₂ k) + rd (Γ k (fstBlock (p k)) + sndBlock (p k)) +
      M k (x (C.gate k).data))
    (fun k F hF => by
      rw [mulVec_add, mulVec_add (hgpSympCheck H) (Γ k (u₁ k) + u₂ k), hu, hδ, hΓ0 k _ (hF _)]
      simp)
    (fun k F hF => by rw [map_add, map_add, hM k _ (hF _)]) Nt m.2
  unfold teleOut
  beta_reduce
  rw [rd_eq_add_of_mem hrd h2, hA, ← hsum, hrun]
  simp only [Pi.add_apply, map_add]
  rfl

omit [Fintype κ] [Fintype ι] in
/-- **With both pair relations the shift vanishes** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–445): if the ideal ancilla pairs satisfy the pair relation
`Γ k (u₁ k) + u₂ k ∈ hgpSympStab H` and the pair errors satisfy
`Γ k (fstBlock (p k)) + sndBlock (p k) ∈ hgpSympStab H` (as for pair errors in the residual
subspace `HGPCSSGate.pairStab` of a logical CSS gate), and `rd` vanishes on the stabilizers, then
the shifted logical run of `teleOut_eq_pairLogicalRun_of_good` is the logical run. With this,
`teleOut_eq_pairLogicalRun_of_good` gives the logical run as the corrected output. -/
theorem pairLogicalRun_eq_logicalRun {H : Matrix κ ι F2} (C : TeleChain B T Nt)
    {Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2} {rd : Symp (Qb κ ι) F2 →ₗ[F2] O}
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (lk : Fin B × Fin B → (Fin B → O) → Fin B → O)
    (M : Fin Nt → O →ₗ[F2] O) (x0 : Fin B → O) {u₁ u₂ : Fin Nt → Symp (Qb κ ι) F2}
    (hpair : ∀ k, Γ k (u₁ k) + u₂ k ∈ hgpSympStab H)
    {p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2}
    (hδ : ∀ k, Γ k (fstBlock (p k)) + sndBlock (p k) ∈ hgpSympStab H) (n : ℕ) (i : Fin B) :
    C.pairLogicalRun lk M x0
        (fun k => rd (Γ k (u₁ k) + u₂ k) + rd (Γ k (fstBlock (p k)) + sndBlock (p k))) n i =
      C.logicalRun lk M x0 n i := by
  simp only [TeleChain.pairLogicalRun, TeleChain.logicalRun, hrd _ (hpair _), hrd _ (hδ _),
    zero_add]

end Readout

end SingleShotCSS
