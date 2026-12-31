/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysIdealRec

/-!
# The physical circuit of the single-shot engine without faults: the read-outs

Gottesman (`arXiv:1310.2984v3`, Sections 5–6) reads the logical Bell measurement of a teleported
gate from the transversal measurements of its data block (in the `X` basis) and of its first
ancilla block (in the `Z` basis), and the output of the computation from the final transversal
measurements, each block in the `Z` or in the `X` basis. This file computes these records for
the physical circuit `SingleShotBlocks.Phys.Spec.circ` with all faults zero: each equals the
corresponding part of the ideal point `Spec.idealPt` up to a stabilizer.

## Main statements

* `Spec.run_prog_r_read`, `Spec.run_prog_r_final`: a transversal measurement in the picture in
  which it records records the bits of the measured block before it.
* `Spec.bellRec_anc_add_mem`, `Spec.bellRec_data_add_mem`: **the Bell records of gate `k`**: the
  `Z` measurement of the first ancilla block records the `X` part of `idealPt (t₀ + 1) anc₁`,
  and the `X` measurement of the data block records the `Z` part of `idealPt (t₀ + 1) data`, at
  the start `t₀ = start + period k` of gate `k`, each up to a stabilizer of its type. By
  `Spec.idealPt_cnot_anc₁` and `Spec.idealPt_cnot_data` these are the `X` part of
  `idealPt t₀ anc₁ + idealPt t₀ data` and the `Z` part of `idealPt t₀ data + idealPt t₀ anc₁`.
* `Spec.finalRec_add_mem`, `Spec.finalRecZ_add_mem`: **the final records** of a block live at
  the end, measured in the `Z` (in the `X`) basis, are the `X` (the `Z`) part of its ideal
  point after the last round, up to a stabilizer.
* `Spec.record_circ_noFault`: the records of the circuit `Spec.circ` without faults are the records
  of these runs, with the tape extended by `0`.

The hypotheses are those of the state invariant of `FTQCLean.FT.Tower.PhysIdealRec`
(`HX HZᵀ = 0` in the `Z` picture), together with the transversal `CNOT` of
gate `k` acting (`Spec.CnotAt`), which is what makes its blocks measured. This file adds
no restriction beyond the scope restriction of `FTQCLean.FT.Tower.PhysCircuit`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–6.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc
open scoped Matrix

namespace SingleShotBlocks.Phys

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ) [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-! ### Read-outs in the picture in which they record -/

/-- **A transversal read-out of round `t`**, in a picture in which it is a `Z` measurement,
records the bits of the block after the first `t` rounds. -/
theorem run_prog_r_read (γ ω : E.Lab → Bool) (t : Fin T) {i : Fin B} (hr : E.ReadAt t i)
    (hγ : ∀ q, γ (E.lR t.castSucc i q) = false) (q : Q) :
    (run γ E.prog 0 ω 0).r (E.lR t.castSucc i q) =
      (run γ (E.initSeg ++ E.roundsUpTo t) 0 ω 0).v (.inl (i, q)) := by
  have hq : q ∈ (univ : Finset Q).toList := Finset.mem_toList.2 (mem_univ q)
  have hmi : E.lR t.castSucc i q ∈ (if E.ReadAt t i then
      measProg (fun q => E.lR t.castSucc i q) (fun q => (.inl (i, q) : Qubit B T Q CX CZ))
        (univ : Finset Q).toList
      else []).map Prod.fst := by
    rw [ite_eq_left_iff.2 fun h => absurd hr h, map_fst_measProg]
    exact List.mem_map_of_mem hq
  have hm₀ : E.lR t.castSucc i q ∈ (E.measSeg t).map Prod.fst := by
    rw [measSeg, List.map_flatMap]
    exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, hmi⟩
  have hm : E.lR t.castSucc i q ∈ (E.readSeg t).map Prod.fst := by
    rw [readSeg, List.map_append]
    exact List.mem_append_right _ hm₀
  have hm' : E.lR t.castSucc i q ∈ (E.initSeg ++ E.roundsUpTo (t + 1)).map Prod.fst := by
    rw [roundsUpTo_succ]
    simp only [t.isLt, ↓reduceDIte, roundProg, List.map_append, List.mem_append, hm, true_or,
      or_true]
  rw [E.run_prog_r_of_mem _ ω t.isLt hm', E.run_initSeg_roundsUpTo_succ _ _ t.isLt]
  have hnd := E.nodup_roundProg t
  have he : E.roundProg t = E.readSeg t ++
      (E.injSeg t ++ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t ++ E.extSeg t) := by
    simp only [roundProg, List.append_assoc]
  rw [he] at hnd ⊢
  rw [run_append, BlockProg.run_r_of_notMem _ _ _ _ _ fun h => by
    rw [List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 _ hm _ h rfl]
  rw [run_readSeg_zero, measSeg]
  obtain ⟨-, h2⟩ := run_flatMap_local γ (List.nodup_finRange B) _
    (fun j r => ∃ q, r = .inl (j, q)) (fun j _ x hx r hr => by
      split_ifs at hx
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
        simp only [Op.supp, List.mem_singleton] at hr
        exact ⟨q, hr⟩
      · simp at hx)
    (fun a _ b _ hab r ⟨q, hq⟩ ⟨q', hq'⟩ => hab (Prod.mk.inj (Sum.inl.inj (hq.symm.trans hq'))).1)
    (E.nodup_measSeg t) 0 ω (run γ (E.initSeg ++ E.roundsUpTo t) 0 ω 0) (List.mem_finRange i)
  rw [h2 _ hmi, ite_eq_left_iff.2 fun h => absurd hr h]
  exact run_measProg_r_of_false γ ω _ _ (fun q _ => hγ q)
    (nodup_map_toList fun a b h => by simpa [lR] using h) _ hq

/-- **A final read-out**, in a picture in which it is a `Z` measurement, records the bits of the
block after the last round. -/
theorem run_prog_r_final (γ ω : E.Lab → Bool) {i : Fin B} (hr : E.EndLive i)
    (hγ : ∀ q, γ (E.lR (Fin.last T) i q) = false) (q : Q) :
    (run γ E.prog 0 ω 0).r (E.lR (Fin.last T) i q) =
      (run γ (E.initSeg ++ E.roundsUpTo T) 0 ω 0).v (.inl (i, q)) := by
  have hq : q ∈ (univ : Finset Q).toList := Finset.mem_toList.2 (mem_univ q)
  have hmi : E.lR (Fin.last T) i q ∈ (if E.EndLive i then
      measProg (fun q => E.lR (Fin.last T) i q) (fun q => (.inl (i, q) : Qubit B T Q CX CZ))
        (univ : Finset Q).toList
      else []).map Prod.fst := by
    rw [ite_eq_left_iff.2 fun h => absurd hr h, map_fst_measProg]
    exact List.mem_map_of_mem hq
  have hnd := E.nodup_finalSeg
  rw [prog, run_append, finalSeg]
  rw [finalSeg, List.map_flatMap] at hnd
  obtain ⟨-, h2⟩ := run_flatMap_local γ (List.nodup_finRange B) (fun j => if E.EndLive j then
      measProg (fun q => E.lR (Fin.last T) j q) (fun q => (.inl (j, q) : Qubit B T Q CX CZ))
        (univ : Finset Q).toList else [])
    (fun j r => ∃ q, r = .inl (j, q)) (fun j _ x hx r hr => by
      split_ifs at hx
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
        simp only [Op.supp, List.mem_singleton] at hr
        exact ⟨q, hr⟩
      · simp at hx)
    (fun a _ b _ hab r ⟨q, hq⟩ ⟨q', hq'⟩ => hab (Prod.mk.inj (Sum.inl.inj (hq.symm.trans hq'))).1)
    (by rw [List.map_flatMap]; exact hnd) 0 ω (run γ (E.initSeg ++ E.roundsUpTo T) 0 ω 0)
    (List.mem_finRange i)
  rw [h2 _ hmi, ite_eq_left_iff.2 fun h => absurd hr h]
  exact run_measProg_r_of_false γ ω _ _ (fun q _ => hγ q)
    (nodup_map_toList fun a b h => by simpa [lR] using h) _ hq

/-! ### The Bell records of a gate -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The Bell measurement of gate `k` happens in a round of the run. -/
theorem bellRound_lt (k : Fin Nt) : E.chain.start + E.chain.period * k + 2 < T := by
  have h1 := E.chain.three_le_period
  have h2 := E.chain.start_add_le
  have h3 := Nat.mul_le_mul_left E.chain.period (show (k : ℕ) + 1 ≤ Nt from k.isLt)
  rw [mul_add, mul_one] at h3
  omega

/-- The round of the Bell measurement of gate `k`. -/
def bellRound (k : Fin Nt) : Fin T :=
  ⟨E.chain.start + E.chain.period * k + 2, E.bellRound_lt k⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The first ancilla block of gate `k` is read out in the `Z` basis. -/
theorem basis_lR_anc₁ (k : Fin Nt) (q : Q) :
    E.basis (E.lR (E.bellRound k).castSucc (E.chain.gate k).anc₁ q) = false := by
  rw [E.basis_lR_of_lt (E.bellRound k).isLt, decide_eq_false_iff_not]
  simp only [bellRound, Fin.val_castSucc, not_exists, not_and]
  intro k' hk' hd
  have h3 := E.chain.three_le_period
  have := E.eq_of_period_mul_add (a := k') (b := k) (r := 2) (r' := 2) (by omega) (by omega)
    (by omega)
  rw [Fin.ext this.2] at hd
  exact (E.chain.gate k).data_ne_anc₁ hd

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The data block of gate `k` is read out in the `X` basis. -/
theorem basis_lR_data (k : Fin Nt) (q : Q) :
    E.basis (E.lR (E.bellRound k).castSucc (E.chain.gate k).data q) = true := by
  rw [E.basis_lR_of_lt (E.bellRound k).isLt, decide_eq_true_iff]
  exact ⟨k, rfl, rfl⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The transversal `CNOT` of gate `k` on the ideal point of its first ancilla block. -/
theorem idealPt_cnot_anc₁ (ω : E.Lab → Bool) {k : Fin Nt}
    (hc : E.CnotAt (E.chain.start + E.chain.period * k + 1) k) :
    E.idealPt ω (E.chain.start + E.chain.period * k + 1) (E.chain.gate k).anc₁ =
      E.idealPt ω (E.chain.start + E.chain.period * k) (E.chain.gate k).anc₁ +
        Symp.mk (Symp.x (E.idealPt ω (E.chain.start + E.chain.period * k) (E.chain.gate k).data))
          0 := by
  rw [E.idealPt_succ_of_not_bornAt ω (E.not_bornAt_of_cnotAt hc _), E.cnotAdd_of_cnotAt hc]
  simp [(E.chain.gate k).data_ne_anc₁]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The transversal `CNOT` of gate `k` on the ideal point of its data block. -/
theorem idealPt_cnot_data (ω : E.Lab → Bool) {k : Fin Nt}
    (hc : E.CnotAt (E.chain.start + E.chain.period * k + 1) k) :
    E.idealPt ω (E.chain.start + E.chain.period * k + 1) (E.chain.gate k).data =
      E.idealPt ω (E.chain.start + E.chain.period * k) (E.chain.gate k).data +
        Symp.mk 0
          (Symp.z (E.idealPt ω (E.chain.start + E.chain.period * k) (E.chain.gate k).anc₁)) := by
  rw [E.idealPt_succ_of_not_bornAt ω (E.not_bornAt_of_cnotAt hc _), E.cnotAdd_of_cnotAt hc]
  simp [Ne.symm (E.chain.gate k).data_ne_anc₁]

/-- **The `Z` measurement of the first ancilla block of gate `k`** (Gottesman
`arXiv:1310.2984v3`, Section 6) records, without faults, the `X` part of the ideal point of that
block after the transversal `CNOT`, up to a stabilizer. -/
theorem bellRec_anc_add_mem (ω : E.Lab → Bool) {k : Fin Nt}
    (hc : E.CnotAt (E.chain.start + E.chain.period * k + 1) k) :
    (fun q => F2.ofBool ((run E.basis E.prog 0 ω 0).r
      (E.lR (E.bellRound k).castSucc (E.chain.gate k).anc₁ q))) +
      Symp.x (E.idealPt ω (E.chain.start + E.chain.period * k + 1) (E.chain.gate k).anc₁) ∈
        LinearCode.ofGenerator E.HZ := by
  have h := E.blockBits_xSt_add_mem ω (E.chain.start + E.chain.period * k + 1)
    (by have := E.bellRound_lt k; omega) _ hc.2.2
  convert h using 2
  funext q
  rw [E.run_prog_r_read _ ω (E.bellRound k) ⟨k, hc, rfl, Or.inr rfl⟩ (E.basis_lR_anc₁ k) q]
  rfl

/-- **The `X` measurement of the data block of gate `k`** (Gottesman `arXiv:1310.2984v3`,
Section 6) records, without faults, the `Z` part of the ideal point of that block after the
transversal `CNOT`, up to a stabilizer. -/
theorem bellRec_data_add_mem (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (ω : E.Lab → Bool) {k : Fin Nt} (hc : E.CnotAt (E.chain.start + E.chain.period * k + 1) k) :
    (fun q => F2.ofBool ((run (fun l => !E.basis l) E.prog 0 ω 0).r
      (E.lR (E.bellRound k).castSucc (E.chain.gate k).data q))) +
      Symp.z (E.idealPt ω (E.chain.start + E.chain.period * k + 1) (E.chain.gate k).data) ∈
        LinearCode.ofGenerator E.HX := by
  have h := E.blockBits_zSt_add_mem hcomm ω (E.chain.start + E.chain.period * k + 1)
    (by have := E.bellRound_lt k; omega) _ hc.2.1
  convert h using 2
  funext q
  rw [E.run_prog_r_read _ ω (E.bellRound k) ⟨k, hc, rfl, Or.inl rfl⟩
    (fun q => by rw [E.basis_lR_data k q]; rfl) q]
  rfl

/-- **The final `Z` measurement of a block live at the end** (Gottesman `arXiv:1310.2984v3`,
Section 6) records, without faults, the `X` part of its ideal point after the last round, up to
a stabilizer. -/
theorem finalRec_add_mem (ω : E.Lab → Bool) {i : Fin B} (hr : E.EndLive i)
    (hb : E.finalBasis i = false) :
    (fun q => F2.ofBool ((run E.basis E.prog 0 ω 0).r (E.lR (Fin.last T) i q))) +
      Symp.x (E.idealPt ω (T - 1) i) ∈ LinearCode.ofGenerator E.HZ := by
  have h := E.blockBits_xSt_add_mem ω (T - 1) (by have := hr.1; omega) i hr.2
  rw [Nat.sub_add_cancel hr.1] at h
  convert h using 2
  funext q
  rw [E.run_prog_r_final _ ω hr (fun q => by rw [E.basis_lR_last, hb]) q]
  rfl

/-- **The final `X` measurement of a block live at the end** (Gottesman `arXiv:1310.2984v3`,
Section 6) records, without faults, the `Z` part of its ideal point after the last round, up to
a stabilizer. -/
theorem finalRecZ_add_mem (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (ω : E.Lab → Bool)
    {i : Fin B} (hr : E.EndLive i) (hb : E.finalBasis i = true) :
    (fun q => F2.ofBool ((run (fun l => !E.basis l) E.prog 0 ω 0).r (E.lR (Fin.last T) i q))) +
      Symp.z (E.idealPt ω (T - 1) i) ∈ LinearCode.ofGenerator E.HX := by
  have h := E.blockBits_zSt_add_mem hcomm ω (T - 1) (by have := hr.1; omega) i hr.2
  rw [Nat.sub_add_cancel hr.1] at h
  convert h using 2
  funext q
  rw [E.run_prog_r_final _ ω hr (fun q => by rw [E.basis_lR_last, hb]; rfl) q]
  rfl

/-- **The records of the circuit without faults** are the records of the run of its program in
the picture in which each read-out is a `Z` measurement. -/
theorem record_circ_noFault {Out : Type} (rdo : (E.Lab → Bool) → Out)
    (ω : (E.circ rdo).L → Bool) (l : (E.circ rdo).L) :
    (E.circ rdo).record 0 ω l = if E.basis l.val then
      (run (fun l => !E.basis l) E.prog 0 (CSSLine.ext ω) 0).r l.val
    else (run E.basis E.prog 0 (CSSLine.ext ω) 0).r l.val := by
  rw [E.record_circ, E.ext_zero_fst rdo, E.ext_zero_snd rdo]

end Spec

end SingleShotBlocks.Phys
