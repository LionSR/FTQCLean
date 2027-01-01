/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.IdealRun
import FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Law

/-!
# The physical circuit of the single-shot engine without faults: the corrected output

The corrected outcome of a final read-out (`SingleShotCSS.idealOut`, `SingleShotCSS.teleOut`)
corrects the record by the Pauli frame kept from the Bell records. Gottesman
(`arXiv:1310.2984v3`, Sections 5–6) uses that the stabilizers of the code do not change it: the
frame propagates stabilizer shifts of the Bell records into stabilizers, and the read-out ignores
stabilizers. This file proves that invariance and deduces that, without faults, the corrected
output of the physical circuit is the noiseless one.

## Main statements

* `SingleShotBlocks.TeleChain.frameRun_zero_mem`: a frame kept from records in a submodule `Sv`
  preserved by the frame maps lies in `Sv`.
* `SingleShotCSS.idealOut_congr`, `SingleShotCSS.teleOut_congr`: **the corrected outcome is
  invariant under stabilizer shifts** of the Bell records (in `Sv`) and of the final record (in a
  submodule `W ⊇ Sv` on which the read-out vanishes).
* `SingleShotBlocks.Phys.Spec.idealOut_phys_eq`: **the corrected output of the physical circuit
  without faults is the noiseless corrected output** of the tape quantities `Spec.tapeInit`,
  `Spec.tapeAncL`, `Spec.tapeAncR`, for every block live at the end; the final record enters
  only through its part read in the final basis of the block, as for a read-out with
  `rd v = rd (basisPart (finalBasis i) v)`.

This file adds no restriction beyond the scope restriction of
`FTQCLean.FT.Tower.SingleShotEngine.Circuit`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–6.
-/

open Finset

namespace SingleShotBlocks.TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt) {V : Type*} [AddCommGroup V] [Module F2 V]

/-- **A frame kept from stabilizer records is a stabilizer**: if the frame maps and the links
preserve `Sv` and every record lies in `Sv`, the frame started from zero lies in `Sv`. -/
theorem frameRun_zero_mem (lk : Fin B × Fin B → (Fin B → V) → Fin B → V)
    (Sv : Submodule F2 V) (hlk : ∀ e F, (∀ i, F i ∈ Sv) → ∀ i, lk e F i ∈ Sv)
    (Γ : Fin Nt → V →ₗ[F2] V) (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv) (e : Fin Nt → V)
    (he : ∀ k, e k ∈ Sv) : ∀ n i, C.frameRun lk Γ 0 e n i ∈ Sv :=
  C.blockRun_inv (· ∈ Sv) Sv.zero_mem lk hlk 0 (fun _ => Sv.zero_mem) _
    fun k _ hF => hΓ k _ (Sv.add_mem (he k) (hF _))

end SingleShotBlocks.TeleChain

namespace SingleShotCSS

open SingleShotBlocks HGPSSF SingleShotCirc

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {S T B Nt : ℕ}
  {O : Type*} [AddCommGroup O] [Module F2 O]

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
theorem f2_eq_add_add {V : Type*} [AddCommGroup V] [Module F2 V] (a b : V) :
    a = b + (a + b) := by
  have hb : b + b = 0 := by rw [← two_smul F2 b, show (2 : F2) = 0 from rfl, zero_smul]
  rw [add_comm a b, ← add_assoc, hb, zero_add]

omit [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] in
/-- **The noiseless corrected outcome is invariant under stabilizer shifts**: Bell records
shifted by elements of `Sv`, preserved by the frame maps and the links, and a final record
shifted by an
element of `W ⊇ Sv`, on which the read-out vanishes, give the same corrected outcome. -/
theorem idealOut_congr (C : TeleChain B T Nt)
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (F0 : Fin B → Symp (Qb κ ι) F2) (Sv W : Submodule F2 (Symp (Qb κ ι) F2))
    (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv)
    (hlk : ∀ (e : Fin B × Fin B) (F : Fin B → Symp (Qb κ ι) F2), (∀ i, F i ∈ Sv) →
      ∀ i, TeleChain.linkSymp e F i ∈ Sv) (hSW : Sv ≤ W)
    (hrd : ∀ s ∈ W, rd s = 0)
    {c c' : Fin Nt → Symp (Qb κ ι) F2} {fid fid' : Fin (T + 1) × Fin B → Symp (Qb κ ι) F2}
    (hc : ∀ k, c' k + c k ∈ Sv) {m : Fin (T + 1) × Fin B} (hfid : fid' m + fid m ∈ W) :
    idealOut C Γ rd F0 c' fid' m = idealOut C Γ rd F0 c fid m := by
  have hcc : c' = c + (c' + c) := funext fun k => f2_eq_add_add (c' k) (c k)
  have he := C.frameRun_zero_mem TeleChain.linkSymp Sv hlk Γ hΓ (c' + c) hc Nt m.2
  unfold idealOut
  rw [hcc, C.frameRun_add TeleChain.linkSymp TeleChain.linkSymp_add,
    f2_eq_add_add (fid' m) (fid m)]
  set f := C.frameRun TeleChain.linkSymp Γ
  have h : fid m + (fid' m + fid m) + (f F0 c Nt m.2 + f 0 (c' + c) Nt m.2)
      = fid m + f F0 c Nt m.2 + ((fid' m + fid m) + f 0 (c' + c) Nt m.2) := by
    abel
  rw [h, map_add, hrd _ (W.add_mem hfid (hSW he)), add_zero]

/-- **The corrected outcome of a run is invariant under stabilizer shifts** of the ideal Bell
records (in `Sv`, preserved by the frame maps) and of the ideal final record (in `W ⊇ Sv`, on
which the read-out vanishes). -/
theorem teleOut_congr (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (F0 : Fin B → Symp (Qb κ ι) F2)
    (Sv W : Submodule F2 (Symp (Qb κ ι) F2))
    (hΓ : ∀ k, ∀ s ∈ Sv, Γ k s ∈ Sv)
    (hlk : ∀ (e : Fin B × Fin B) (F : Fin B → Symp (Qb κ ι) F2), (∀ i, F i ∈ Sv) →
      ∀ i, TeleChain.linkSymp e F i ∈ Sv) (hSW : Sv ≤ W)
    (hrd : ∀ s ∈ W, rd s = 0)
    {c c' : Fin Nt → Symp (Qb κ ι) F2} {fid fid' : Fin (T + 1) × Fin B → Symp (Qb κ ι) F2}
    (hc : ∀ k, c' k + c k ∈ Sv)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T)
    {m : Fin (T + 1) × Fin B} (hfid : fid' m + fid m ∈ W) :
    teleOut H C τX τZ decS decS₁ Γ rd F0 c' fid' a b m =
      teleOut H C τX τZ decS decS₁ Γ rd F0 c fid a b m := by
  have he := C.frameRun_zero_mem TeleChain.linkSymp Sv hlk Γ hΓ (c' + c) hc Nt m.2
  unfold teleOut
  generalize (fun k => sympMeasDec H C τX τZ decS decS₁ a b
    (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) = D
  generalize sympMeasDec H C τX τZ decS decS₁ a b m m = d
  have hcc : c' + D = (c + D) + (c' + c) := funext fun k => by
    simp only [Pi.add_apply]
    conv_lhs => rw [f2_eq_add_add (c' k) (c k)]
    abel
  rw [hcc, C.frameRun_add TeleChain.linkSymp TeleChain.linkSymp_add,
    f2_eq_add_add (fid' m) (fid m)]
  set f := C.frameRun TeleChain.linkSymp Γ
  have h : fid m + (fid' m + fid m) + d + (f F0 (c + D) Nt m.2 + f 0 (c' + c) Nt m.2) =
      fid m + d + f F0 (c + D) Nt m.2 + ((fid' m + fid m) + f 0 (c' + c) Nt m.2) := by
    abel
  rw [h, map_add, hrd _ (W.add_mem hfid (hSW he)), add_zero]

end SingleShotCSS

namespace SingleShotBlocks.Phys

namespace Spec

open SingleShotCSS HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {B T Nt Ni : ℕ} {CX CZ : Type} (E : Spec B T Nt Ni (Qb κ ι) CX CZ)
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]
  {O : Type*} [AddCommGroup O] [Module F2 O]

/-- **The corrected output of the physical circuit without faults is the noiseless one**
(Gottesman `arXiv:1310.2984v3`, Sections 5–6): for frame maps preserving the stabilizer group
`Spec.stab` and a read-out vanishing on it and reading only the part of a point read in the
final basis of block `m.2` (`basisPart`), the corrected outcome of the physical Bell records
(`Spec.physBellRec`) and final records (`Spec.physFinalRec`) of a block live at the end is
`idealOut` of the noiseless Bell records and final points of the tape quantities. -/
theorem idealOut_phys_eq (hL : E.LinkLive)
    (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (ω : E.Lab → Bool) (hcnot : ∀ k : Fin Nt, E.CnotAt (E.chain.start + E.chain.period * k + 1) k)
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓ : ∀ k, ∀ s ∈ E.stab, Γ k s ∈ E.stab) (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ E.stab, rd s = 0) (F0 : Fin B → Symp (Qb κ ι) F2) {m : Fin (T + 1) × Fin B}
    (hrdb : ∀ v, rd v = rd (basisPart (E.finalBasis m.2) v)) (hr : E.EndLive m.2) :
    idealOut E.chain Γ rd F0 (E.physBellRec ω) (fun m => E.physFinalRec ω m.2) m =
      idealOut E.chain Γ rd F0
        (E.chain.idealRec TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncL ω) (E.tapeAncR ω))
        (fun m => E.chain.idealRun TeleChain.linkSymp (E.tapeInit ω) (E.tapeAncR ω) Nt m.2) m := by
  refine idealOut_congr E.chain Γ rd F0 E.stab
    (E.stab.comap (basisPart (E.finalBasis m.2))) hΓ
    (fun e F hF i => TeleChain.linkSymp_mem_sumStab _ _ e F hF i)
    (fun s hs => E.basisPart_mem_stab _ hs) (fun s hs => by rw [hrdb]; exact hrd _ hs)
    (fun k => E.physBellRec_add_idealRec_mem hL hcomm ω (hcnot k)) ?_
  have h := E.physFinalRec_add_idealRun_mem hL hcomm ω hr
  rw [Submodule.mem_comap, map_add]
  convert h using 2
  unfold physFinalRec
  split_ifs with hb <;> simp only [hb, basisPart_true, basisPart_false, Symp.x_mk, Symp.z_mk]

end Spec

end SingleShotBlocks.Phys
