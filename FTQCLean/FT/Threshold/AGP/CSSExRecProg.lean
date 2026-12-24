/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSExRecLinks

/-!
# The exRec of a location of `FT(C)` is its certificate placed on its blocks

The exRec of a location `j` of a CSS circuit `C` in the simulation `FT(C)` (`AGP.Compile.ft`,
with every EC gadget coupling its `|0̄⟩` ancilla first) consists of the EC gadgets of its links
into `j`, the gadget of `j`, and the EC gadgets of its links out of `j`
(`AGP.Compile.exProg`). This file shows that this list is the certificate of the exRec
(`AGP.Compile.exSpec`) placed on the blocks of the exRec (`AGP.Compile.exI`) and labelled by the
sites of `FT(C)` (`AGP.Compile.exLab`): `AGP.Compile.exProg_eq`. With
`AGP.OneBlock.Spec.run_circuit_agree`, the run of this list is the run of the CSS circuit of the
certificate.

## Main definitions

* `AGP.Compile.exI`: the qubits of `FT(C)` of the exRec of `j`.
* `AGP.Compile.exLab`: the sites of `FT(C)` of the locations of the exRec of `j`.
* `AGP.Compile.exProg`: the exRec of `j` in `FT(C)`.

## Main statements

* `AGP.Compile.opAt_exSpec_ecIn`, `AGP.Compile.opAt_exSpec_gad`, `AGP.Compile.opAt_exSpec_ecOut`:
  the locations of a certificate.
* `AGP.Compile.exProg_eq`: the exRec of `j` in `FT(C)` is its certificate placed on its blocks.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.7.4.
-/

namespace AGP

namespace Compile

open CSSTower OneBlock

/-- A list of `c m` entries is the list of its `m` blocks of `c` entries. -/
theorem map_range_mul_eq_flatMap {α : Type*} (c m : ℕ) (G : ℕ → α) :
    (List.range (c * m)).map G =
      (List.range m).flatMap fun e => (List.range c).map fun i => G (c * e + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append,
      List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl

/-- An EC gadget has `156` locations. -/
theorem length_ecS (D k : ℕ) : (ecS D k true).length = 156 := by
  rw [ecS_eq_map, List.length_map]
  decide +kernel

/-- One more EC gadget in a row. -/
theorem ecRow_succ (s m : ℕ) : ecRow s (m + 1) = ecRow s m ++ ecS (7 * m) (s + m) true := by
  simp [ecRow, List.range_succ, List.flatMap_append]

/-- A row of `m` EC gadgets has `156 m` locations. -/
theorem length_ecRow (s m : ℕ) : (ecRow s m).length = 156 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [ecRow_succ, List.length_append, ih, length_ecS, Nat.mul_succ]

/-- The location `i` of the EC gadget `e` of a row. -/
theorem getD_ecRow (s : ℕ) {m e i : ℕ} (he : e < m) (hi : i < 156) (d : Op) :
    (ecRow s m).getD (156 * e + i) d = (ecS (7 * e) (s + e) true).getD i d := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [ecRow_succ]
    by_cases hem : e < m
    · rw [List.getD_append _ _ _ _ (by rw [length_ecRow]; omega), ih hem]
    · obtain rfl : e = m := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [length_ecRow]; omega), length_ecRow,
        Nat.add_sub_cancel_left]

/-- The location `i` of the EC gadget of index `0` on the block `0`, relabelled to the index `e`
on the data block `t`. -/
theorem getD_ecS (t e : ℕ) {i : ℕ} (hi : i < 156) (d : Op) :
    (ecS (7 * t) e true).getD i d =
      ((ecS 0 0 true)[i]'(by rw [length_ecS]; exact hi)).relabel (ecShift (7 * t) e) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_ecS]; exact hi)]
  simp only [ecS_eq_map (7 * t) e true, List.getElem_map]

variable {Q : Type} (b : Bool) (op : CSSTower.Op Q)

/-- **The locations of a leading EC gadget of a certificate.** -/
theorem opAt_exSpec_ecIn {e i : ℕ} (he : e < nIn op) (hi : i < 156) :
    (exSpec b op).opAt (156 * e + i) =
      ((ecS 0 0 true)[i]'(by rw [length_ecS]; exact hi)).relabel (ecShift (7 * e) e) := by
  rw [Spec.opAt, exSpec_ops, List.append_assoc,
    List.getD_append _ _ _ _ (by rw [length_ecRow]; omega), getD_ecRow 0 he hi, Nat.zero_add,
    getD_ecS e e hi]

/-- **The locations of the gadget of a certificate.** -/
theorem opAt_exSpec_gad {i : ℕ} (hi : i < (gadOps b op).length) :
    (exSpec b op).opAt (156 * nIn op + i) = (gadOps b op)[i] := by
  rw [Spec.opAt, exSpec_ops, List.append_assoc,
    List.getD_append_right _ _ _ _ (by rw [length_ecRow]; omega), length_ecRow,
    Nat.add_sub_cancel_left, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]

/-- **The locations of a trailing EC gadget of a certificate.** -/
theorem opAt_exSpec_ecOut {t i : ℕ} (ht : t < nOut op) (hi : i < 156) :
    (exSpec b op).opAt (156 * nIn op + (gadOps b op).length + (156 * t + i)) =
      ((ecS 0 0 true)[i]'(by rw [length_ecS]; exact hi)).relabel
        (ecShift (7 * t) (nIn op + t)) := by
  rw [Spec.opAt, exSpec_ops,
    List.getD_append_right _ _ _ _ (by rw [List.length_append, length_ecRow]; omega),
    List.length_append, length_ecRow, Nat.add_sub_cancel_left, getD_ecRow _ ht hi,
    getD_ecS t _ hi]

/-- The number of locations of a certificate. -/
theorem n_exSpec : (exSpec b op).n =
    156 * nIn op + (gadOps b op).length + 156 * nOut op := by
  rw [← Spec.length_ops, exSpec_ops]
  simp [length_ecRow, Nat.add_assoc]

variable {Out : Type} {C : CSSTower.Circuit Out} {j : C.L} (hPI : C.PrepInitAt j)
  (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)

/-- **The qubits of the exRec of `j`** in `FT(C)`: the data blocks of the gadget of `j` and the
ancilla blocks of the EC gadgets of its links. -/
noncomputable def exI : ℕ → CSSTower.FQ C.prog :=
  at7 (exBlk (gadBlkAt C.prog C.basis j)
    fun e => ecBlk (exLink hPI hMF hj e).val.2 (exLink hPI hMF hj e))

/-- **The sites of the exRec of `j`** in `FT(C)`, by the number of the location in the
certificate: the EC gadgets of the links into `j`, the gadget of `j`, the EC gadgets of the links
out of `j`. -/
noncomputable def exLab (a : ℕ) : Site C.prog :=
  if a < 156 * nIn op then DagExRec.Site.ec (exLink hPI hMF hj (a / 156)) (Fin.ofNat 156 a)
  else if h : a - 156 * nIn op < gadLen (C.prog.lookup j) then
    DagExRec.Site.gad j ⟨a - 156 * nIn op, h⟩
  else DagExRec.Site.ec
    (exLink hPI hMF hj (nIn op + (a - 156 * nIn op - gadLen (C.prog.lookup j)) / 156))
    (Fin.ofNat 156 (a - 156 * nIn op - gadLen (C.prog.lookup j)))

/-- The site of a location of a leading EC gadget. -/
theorem exLab_ecIn {e i : ℕ} (he : e < nIn op) (hi : i < 156) :
    exLab hPI hMF hj (156 * e + i) = DagExRec.Site.ec (exLink hPI hMF hj e) ⟨i, hi⟩ := by
  have h0 : 156 * e + i < 156 * nIn op := by omega
  simp only [exLab, h0, ↓reduceIte]
  congr 1
  · congr 1
    omega
  · ext
    simp only [Fin.val_ofNat]
    omega

/-- The site of a location of the gadget. -/
theorem exLab_gad {i : ℕ} (hi : i < gadLen (C.prog.lookup j)) :
    exLab hPI hMF hj (156 * nIn op + i) = DagExRec.Site.gad j ⟨i, hi⟩ := by
  have h1 : ¬ 156 * nIn op + i < 156 * nIn op := by omega
  have h2 : 156 * nIn op + i - 156 * nIn op = i := by omega
  simp only [exLab, h1, ↓reduceIte, h2, hi, ↓reduceDIte]

/-- The site of a location of a trailing EC gadget. -/
theorem exLab_ecOut {g t i : ℕ} (hg : gadLen (C.prog.lookup j) = g) (hi : i < 156) :
    exLab hPI hMF hj (156 * nIn op + g + (156 * t + i)) =
      DagExRec.Site.ec (exLink hPI hMF hj (nIn op + t)) ⟨i, hi⟩ := by
  subst hg
  have h1 : ¬ 156 * nIn op + gadLen (C.prog.lookup j) + (156 * t + i) < 156 * nIn op := by
    omega
  have h2 : ¬ 156 * nIn op + gadLen (C.prog.lookup j) + (156 * t + i) - 156 * nIn op <
      gadLen (C.prog.lookup j) := by omega
  simp only [exLab, h1, ↓reduceIte, h2, ↓reduceDIte]
  congr 1
  · congr 2
    omega
  · ext
    simp only [Fin.val_ofNat]
    omega

/-- **The exRec of `j`** in `FT(C)`: the EC gadgets of the links into `j`, the gadget of `j`, and
the EC gadgets of the links out of `j`. -/
noncomputable def exProg : List (Site C.prog × CSSTower.Op (CSSTower.FQ C.prog)) :=
  (List.range (nIn op)).flatMap
      (fun e => ecProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj e)) ++
    gadProg C.prog C.basis (fun _ => true) j ++
    (List.range (nOut op)).flatMap
      (fun t => ecProg C.prog C.basis (fun _ => true) (exLink hPI hMF hj (nIn op + t)))

/-- An EC gadget of `FT(C)` as a map over the numbers of its locations. -/
theorem ecProg_eq_map (k : CSSTower.Lnk C.prog)
    (G : ℕ → Site C.prog × CSSTower.Op (CSSTower.FQ C.prog))
    (hG : ∀ i (hi : i < 156), G i = (DagExRec.Site.ec k ⟨i, hi⟩,
      ((ecS 0 0 true)[i]'(by rw [length_ecS]; exact hi)).place (at7 (ecBlk k.val.2 k)))) :
    ecProg C.prog C.basis (fun _ => true) k = (List.range 156).map G := by
  refine List.ext_getElem (by simp [ecProg]) fun i h1 h2 => ?_
  have hi : i < 156 := by simpa using h2
  rw [List.getElem_map, List.getElem_range, hG i hi]
  simp only [ecProg, List.getElem_map, List.getElem_finRange, siteLoc, siteOp, siteBlk, ecOpAt,
    DagExRec.Site.ec, Fin.cast_mk]
  rw [List.getD_eq_getElem _ _ (by rw [length_ecS]; exact hi)]

/-- The gadget of `j` in `FT(C)` as a map over the numbers of its locations. -/
theorem gadProg_eq_map {j : C.L} {op : CSSTower.Op C.Q} (hl : C.prog.lookup j = some op)
    (G : ℕ → Site C.prog × CSSTower.Op (CSSTower.FQ C.prog))
    (hG : ∀ i (hi : i < gadLen (C.prog.lookup j)), G i = (DagExRec.Site.gad j ⟨i, hi⟩,
      ((gadOps (C.basis j) op).getD i (.restG 0)).place (at7 (gadBlk j (C.basis j) op)))) :
    gadProg C.prog C.basis (fun _ => true) j = (List.range (gadLen (C.prog.lookup j))).map G := by
  refine List.ext_getElem (by simp [gadProg]) fun i h1 h2 => ?_
  have hi : i < gadLen (C.prog.lookup j) := by simpa using h2
  rw [List.getElem_map, List.getElem_range, hG i hi]
  simp only [gadProg, List.getElem_map, List.getElem_finRange, siteLoc, siteOp, siteBlk, gadOpAt,
    gadBlkAt, DagExRec.Site.gad, Fin.cast_mk, hl]

/-- **The exRec of `j` in `FT(C)` is its certificate placed on its blocks.** -/
theorem exProg_eq : exProg hPI hMF hj = (List.range (exSpec (C.basis j) op).n).map fun a =>
    (exLab hPI hMF hj a, ((exSpec (C.basis j) op).opAt a).place (exI hPI hMF hj)) := by
  have hl : C.prog.lookup j = some op := lookup_eq_of_mem C.nodup hj
  have hg : (gadOps (C.basis j) op).length = gadLen (C.prog.lookup j) := by
    rw [hl, length_gadOps]
  have hin := nIn_le_arity op
  have hout := nOut_le_arity op
  have har : arity op ≤ 2 := by cases op <;> simp [arity]
  have hd : gadBlkAt C.prog C.basis j = gadBlk j (C.basis j) op := by
    simp only [gadBlkAt, hl]
  rw [n_exSpec, List.range_add, List.range_add, List.map_append, List.map_append, List.map_map,
    List.map_map, map_range_mul_eq_flatMap, map_range_mul_eq_flatMap, hg]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · refine List.flatMap_congr fun e he => ecProg_eq_map _ _ fun i hi => ?_
    have he : e < nIn op := List.mem_range.mp he
    obtain ⟨-, hq⟩ := exLink_of_lt hPI hMF hj he
    simp only [exLab_ecIn hPI hMF hj he hi, opAt_exSpec_ecIn _ op he hi, exI]
    refine Prod.ext rfl ?_
    dsimp only
    refine place_ecS_exBlk (d := gadBlkAt C.prog C.basis j)
      (ec := fun e => ecBlk (exLink hPI hMF hj e).val.2 (exLink hPI hMF hj e)) (t := e) (e := e)
      (by omega) ?_ rfl (List.getElem_mem _)
    rw [hd, gadBlk_eq_inl _ _ _ (by omega), hq]
  · refine gadProg_eq_map hl _ fun i hi => ?_
    have hi' : i < (gadOps (C.basis j) op).length := hg ▸ hi
    simp only [Function.comp, exLab_gad hPI hMF hj hi, opAt_exSpec_gad _ op hi', exI]
    refine Prod.ext rfl ?_
    rw [List.getD_eq_getElem _ _ hi', place_gadOps_exBlk _ _ (List.getElem_mem _), hd]
  · refine List.flatMap_congr fun t ht => ecProg_eq_map _ _ fun i hi => ?_
    have ht : t < nOut op := List.mem_range.mp ht
    have hv := exLink_of_le hPI hMF hj (e := nIn op + t) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hv
    have hop := opAt_exSpec_ecOut (C.basis j) op ht hi
    rw [hg] at hop
    simp only [Function.comp, exLab_ecOut hPI hMF hj rfl hi, hop, exI]
    refine Prod.ext rfl ?_
    dsimp only
    refine place_ecS_exBlk (d := gadBlkAt C.prog C.basis j)
      (ec := fun e => ecBlk (exLink hPI hMF hj e).val.2 (exLink hPI hMF hj e)) (t := t)
      (e := nIn op + t) (by omega) ?_ rfl (List.getElem_mem _)
    rw [hd, gadBlk_eq_inl _ _ _ (by omega), hv]

end Compile

end AGP
