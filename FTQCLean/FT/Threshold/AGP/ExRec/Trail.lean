/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.Run
import FTQCLean.FT.Threshold.CSSCircuit.Restrict

/-!
# The trailing EC gadgets of an exRec of `FT(C)` in the order of the links

The part of `FT(C)` replacing a location `j` that is not a measurement is its gadget followed by
the EC gadgets of its outgoing links, in the order of the qubits of `j`
(`AGP.Compile.blockProg`). Its exRec lists them in the order of the data blocks of the
certificate (`AGP.Compile.trailProg`), which for a `CNOT` of the other basis is the reverse one.
The two EC gadgets act on disjoint qubits and sites, so they commute
(`CSSTower.run_append_comm`), and the two orders give the same run
(`AGP.Compile.run_trailingECs_eq`). So the part replacing `j` runs as the gadget of `j` followed by
the trailing EC gadgets of its exRec (`AGP.Compile.run_prefixProg_succ_eq`).

## Main statements

* `AGP.Compile.run_trailingECs_eq`: the trailing EC gadgets in either order.
* `AGP.Compile.run_prefixProg_succ_eq`: the part replacing `j`, in the order of its exRec.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6.
-/

namespace AGP

namespace Compile

open CSSTower OneBlock

variable {Out : Type} {C : CSSTower.Circuit Out} {j : C.L} (hPI : C.PrepInitAt j)
  (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)

/-- The EC gadgets of two links on different qubits are apart: distinct sites, disjoint
qubits. -/
theorem apart_ecProg {k k' : C.Link} (hk : k.val.2 ≠ k'.val.2) :
    Apart (ecProg C.prog C.basis (fun _ => true) k) (ecProg C.prog C.basis (fun _ => true) k') := by
  intro x hx y hy
  refine ⟨fun h => ?_, fun q hq hq' => ?_⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hy
    simp only [DagExRec.Site.ec, Sum.inl.injEq, Prod.mk.injEq] at h
    exact hk (by rw [h.1])
  · have h1 := ecQubits_ecProg C.basis (fun _ => true) hx hq
    have h2 := ecQubits_ecProg_of_ne C.basis (fun _ => true) (k := k) (k' := k') (Ne.symm hk) hy hq'
    rw [h1] at h2
    simp at h2

/-- **The trailing EC gadgets of `j` in either order**: for `j` not a measurement, the EC gadgets
of its outgoing links in the order of its qubits run as those of its exRec, in the order of the
data blocks of the certificate. -/
theorem run_trailingECs_eq (hm : op.isMeas = false) (β : Site C.prog → Bool)
    (G : Site C.prog → PF) (ω : Site C.prog → Bool)
    (R : List (Site C.prog × CSSTower.Op (FQ C.prog))) (s : PSt (FQ C.prog) (Site C.prog)) :
    run β (DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j op.supp ++ R) G ω s =
      run β (trailProg hPI hMF hj ++ R) G ω s := by
  have hlink : ∀ q ∈ op.supp, BitTower.IsLink (skel C.prog) (j, q) := fun q hq =>
    C.isLink_of_measFinalAt hMF hj (by rw [isMeasAt_of_mem hj, hm]) hq
  have hex : ∀ t < nOut op, exLink hPI hMF hj (nIn op + t) =
      ⟨(j, blkQ (C.basis j) op t), hlink _ (blkQ_mem_supp _ _ _)⟩ := fun t ht => by
    apply Subtype.ext
    rw [exLink_of_le hPI hMF hj (by omega) (by omega), Nat.add_sub_cancel_left]
  have hdite : ∀ q (hq : q ∈ op.supp),
      (if h : BitTower.IsLink (skel C.prog) (j, q) then
        ecProg C.prog C.basis (fun _ => true) ⟨(j, q), h⟩ else []) =
        ecProg C.prog C.basis (fun _ => true) ⟨(j, q), hlink q hq⟩ := fun q hq => by
    simp only [hlink q hq, ↓reduceDIte]
  cases op with
  | cnot a c hac =>
    have h0 := hex 0 (by simp [nOut, arity])
    have h1 := hex 1 (by simp [nOut, arity])
    have ha : a ∈ (CSSTower.Op.cnot a c hac).supp := by simp [CSSTower.Op.supp]
    have hc : c ∈ (CSSTower.Op.cnot a c hac).supp := by simp [CSSTower.Op.supp]
    have htr : DagExRec.trailingECs (ecProg C.prog C.basis (fun _ => true)) j
        (CSSTower.Op.cnot a c hac).supp =
        ecProg C.prog C.basis (fun _ => true) ⟨(j, a), hlink a ha⟩ ++
          ecProg C.prog C.basis (fun _ => true) ⟨(j, c), hlink c hc⟩ := by
      simp only [DagExRec.trailingECs, CSSTower.Op.supp, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hdite a ha, hdite c hc]
    have hout : trailProg hPI hMF hj =
        ecProg C.prog C.basis (fun _ => true)
            (exLink hPI hMF hj (nIn (CSSTower.Op.cnot a c hac) + 0)) ++
          ecProg C.prog C.basis (fun _ => true)
            (exLink hPI hMF hj (nIn (CSSTower.Op.cnot a c hac) + 1)) := by
      simp only [trailProg, show nOut (CSSTower.Op.cnot a c hac) = 2 from rfl]
      rfl
    rw [htr, hout, h0, h1, List.append_assoc, List.append_assoc]
    cases C.basis j
    · simp only [blkQ, Bool.false_eq_true, ↓reduceIte, one_ne_zero]
    · simp only [blkQ, ↓reduceIte, one_ne_zero]
      exact run_append_comm β G ω (apart_ecProg (by simpa using hac)) R s
  | meas q => simp [CSSTower.Op.isMeas] at hm
  | prep q | wait q =>
    have h0 := hex 0 (by simp [nOut, arity])
    simp only [blkQ] at h0
    simp only [DagExRec.trailingECs, CSSTower.Op.supp, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hdite q (by simp [CSSTower.Op.supp]), trailProg, nOut, arity,
      List.range_one, h0]

/-- **The part of `FT(C)` replacing `j` in the order of its exRec**: for `j` at position `i` and not
a measurement, the parts replacing the first `i + 1` locations run as those replacing the first
`i`, the gadget of `j` and the trailing EC gadgets of its exRec. -/
theorem run_prefixProg_succ_eq {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i] = (j, op))
    (hm : op.isMeas = false) (β : Site C.prog → Bool) (G : Site C.prog → PF)
    (ω : Site C.prog → Bool) (R : List (Site C.prog × CSSTower.Op (FQ C.prog)))
    (s : PSt (FQ C.prog) (Site C.prog)) :
    run β (prefixProg C.prog C.basis (fun _ => true) (i + 1) ++ R) G ω s =
      run β (prefixProg C.prog C.basis (fun _ => true) i ++
        (gadProg C.prog C.basis (fun _ => true) j ++ (trailProg hPI hMF hj ++ R))) G ω s := by
  rw [prefixProg_succ C.prog C.basis _ hi, hji, blockProg]
  dsimp only
  simp only [List.append_assoc, CSSTower.run_append]
  have h := run_trailingECs_eq hPI hMF hj hm β G ω []
  simp only [List.append_nil] at h
  rw [h]

end Compile

end AGP
