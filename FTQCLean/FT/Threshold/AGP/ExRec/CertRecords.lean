/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.CertWords
import FTQCLean.FT.Threshold.AGP.Compiled.TrackLocal

/-!
# The certificate of an exRec of `FT(C)` reads the records of `FT(C)`

The certificate of the exRec of a location `j` (`AGP.Compile.exists_certY`) reads its measured
bits from the run of `FT(C)` up to the part replacing `j`. Those bits are the records of `FT(C)`
itself (`AGP.Compile.exists_certY_record`): every site of the exRec has the basis of its location
in the certificate, and its record does not change after the part that writes it. So the words of
the certificate are words of `FT(C)`:

* the syndrome words of its EC gadgets are those recorded by the EC gadgets of the links of `j`
  (`AGP.Compile.wd_ancBase_eq_ecWord`);
* its verifier words are the verifier words of the ancillas of these EC gadgets and of the
  gadget of a preparation (`AGP.Compile.wd_verBase_eq_verWord`, `AGP.Compile.wd_seven_eq_verWord`);
* the word measured by the gadget of a measurement is its record
  (`AGP.Compile.wd_zero_eq_measWord`).

When every verifier word is accepted, the certificate accepts (`AGP.Compile.accepts_exSpec`).

## Main statements

* `AGP.Compile.run_r_exLab`: the records of the exRec after the parts up to `j`.
* `AGP.Compile.exists_certY_record`: the certificate reads the records of `FT(C)`.
* `AGP.Compile.accepts_exSpec`: acceptance from the verifier words.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Theorem 14.1.
-/

namespace AGP

namespace Compile

open CSSTower OneBlock

/-- A location read in the picture `p` has the basis that `p` sees. -/
theorem readPic_basis_of_measuredIn {p : Pic} {o : AGP.Op} {q : ℕ}
    (h : o.measuredIn p = some q) : readPic o.basis = p := by
  cases p <;> cases o <;> simp_all [AGP.Op.measuredIn, readPic, AGP.Op.basis]

/-- **The certificate accepts** when every verifier word of its EC gadgets is accepted and, for a
preparation read in its own picture, the verifier word of the preparation gadget. -/
theorem accepts_exSpec {Q : Type} (b : Bool) (op : CSSTower.Op Q) {p : Pic} {y : ℕ}
    (hv : ∀ e < nIn op + nOut op, accW (wd y (AGP.verBase p e)) = true)
    (hg : op.isPrep = true → p = readPic b → accW (wd y 7) = true) :
    (exSpec b op).Accepts p y := by
  cases op with
  | prep q => exact accepts_prepSpec (hg rfl) (hv 0 (by simp [nIn, nOut, arity]))
  | cnot a c h =>
    exact accepts_cnotASpec fun k hk => hv k (by simp [nIn, nOut, arity, Op.isPrep]; omega)
  | meas q => exact accepts_measSpec (hv 0 (by simp [nIn, nOut, arity, Op.isPrep]))
  | wait q =>
    exact accepts_restSpec (hv 0 (by simp [nIn, nOut, arity, Op.isPrep]))
      (hv 1 (by simp [nIn, nOut, arity, Op.isPrep]))

variable {Out : Type} {C : CSSTower.Circuit Out} {j : C.L} (hPI : C.PrepInitAt j)
  (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)

include hj in
/-- The gadget of `j` has the length of its gadget in the certificate. -/
theorem gadLen_lookup : gadLen (C.prog.lookup j) = (gadOps (C.basis j) op).length := by
  rw [lookup_eq_of_mem C.nodup hj, length_gadOps]

/-- The sites of the exRec past its leading EC gadgets are sites of the part replacing `j`. -/
theorem exLab_mem_blockProg {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i] = (j, op)) {a : ℕ}
    (ha : a < (exSpec (C.basis j) op).n) (ha' : 142 * nIn op ≤ a) :
    exLab hPI hMF hj a ∈
      (blockProg C.prog C.basis (fun _ => true) C.prog[i]).map Prod.fst := by
  rw [n_exSpec] at ha
  have hg := gadLen_lookup hj
  by_cases h2 : a - 142 * nIn op < (gadOps (C.basis j) op).length
  · rw [show a = 142 * nIn op + (a - 142 * nIn op) by omega,
      exLab_gad hPI hMF hj (hg ▸ h2), hji, blockProg, List.map_append]
    exact List.mem_append_left _ (mem_gadProg_fst C.basis _ j _)
  · set g := (gadOps (C.basis j) op).length
    have ht : (a - 142 * nIn op - g) / 142 < nOut op := by omega
    have hc : (a - 142 * nIn op - g) % 142 < 142 := Nat.mod_lt _ (by omega)
    rw [show a = 142 * nIn op + g + (142 * ((a - 142 * nIn op - g) / 142) +
      (a - 142 * nIn op - g) % 142) by omega, exLab_ecOut hPI hMF hj hg hc]
    have hk := exLink_of_le hPI hMF hj (e := nIn op + (a - 142 * nIn op - g) / 142) (by omega)
      (by omega)
    obtain ⟨y, hy, he⟩ := List.mem_map.mp (mem_ecProg_fst C.basis (fun _ => true)
      (exLink hPI hMF hj (nIn op + (a - 142 * nIn op - g) / 142)) ⟨_, hc⟩)
    rw [← he]
    exact List.mem_map_of_mem (ecProg_subset_blockProg C.basis _ C.nodup hi _
      (by rw [hji, hk]) hy)

/-- **The records of the exRec of `j`** after the parts replacing the locations before `j`, its
gadget and its trailing EC gadgets are those after all of `FT(C)`. -/
theorem run_r_exLab {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i] = (j, op))
    (β' : Site C.prog → Bool) (G : Site C.prog → PF) (ω : Site C.prog → Bool)
    (s : PSt (FQ C.prog) (Site C.prog)) {a : ℕ} (ha : a < (exSpec (C.basis j) op).n) :
    (run β' (prefixProg C.prog C.basis (fun _ => true) i ++
      (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj)) G ω s).r
        (exLab hPI hMF hj a) =
      (run β' (ftProg C.prog C.basis (fun _ => true)) G ω s).r (exLab hPI hMF hj a) := by
  have hj1 : C.prog[i].1 = j := by rw [hji]
  by_cases h1 : a < 142 * nIn op
  · have he : a / 142 < nIn op := by omega
    have hc : a % 142 < 142 := Nat.mod_lt _ (by omega)
    obtain ⟨hkc, -⟩ := exLink_of_lt hPI hMF hj he
    rw [show a = 142 * (a / 142) + a % 142 by omega, exLab_ecIn hPI hMF hj he hc]
    set k := exLink hPI hMF hj (a / 142) with hkdef
    obtain ⟨i', hi', hk', hl⟩ := exists_getElem_link C k
    have hcons : BitTower.lpos C.prog k.cons = i := by rw [hkc, ← hj1, lpos_getElem C.nodup hi]
    have hlt := lpos_lt_cons C k
    rw [hl, hcons] at hlt
    have hnot : DagExRec.Site.ec k ⟨a % 142, hc⟩ ∉
        (gadProg C.prog C.basis (fun _ => true) j ++ trailProg hPI hMF hj).map Prod.fst := by
      rw [List.map_append, List.mem_append, not_or]
      refine ⟨ec_notMem_gadProg C.basis _ k _ j, fun hm => ?_⟩
      rw [trailProg, List.map_flatMap, List.mem_flatMap] at hm
      obtain ⟨t, ht, hm⟩ := hm
      rw [ecProg_fst] at hm
      obtain ⟨e', -, he'⟩ := List.mem_map.mp hm
      rw [List.mem_range] at ht
      have h2 := injOn_exLink hPI hMF hj (show nIn op + t < nIn op + nOut op by omega)
        (show a / 142 < nIn op + nOut op by omega) (DagExRec.Site.ec_injective2 he').1
      omega
    have e1 := (run_prefixProg_ecQubits C.basis (fun _ => true) C.nodup k hi' hk' (t := i) hlt
      hcons.ge β' G ω s).2 ⟨a % 142, hc⟩
    have e2 := (run_prefixProg_ecQubits C.basis (fun _ => true) C.nodup k hi' hk' (t := i' + 1)
      (by omega) (by rw [hcons]; omega) β' G ω s).2 ⟨a % 142, hc⟩
    have hsb : DagExRec.Site.ec k ⟨a % 142, hc⟩ ∈
        (blockProg C.prog C.basis (fun _ => true) C.prog[i']).map Prod.fst := by
      obtain ⟨y, hy, hye⟩ := List.mem_map.mp
        (mem_ecProg_fst C.basis (fun _ => true) k ⟨a % 142, hc⟩)
      rw [← hye]
      exact List.mem_map_of_mem (ecProg_subset_blockProg C.basis _ C.nodup hi' k hk' hy)
    rw [CSSTower.run_append, CSSTower.run_r_of_notMem hnot, e1, ← e2]
    exact (run_r_ftProg C.basis _ C.nodup hi' hsb β' G ω s).symm
  · have hsb := exLab_mem_blockProg hPI hMF hj hi hji ha (by omega)
    rw [run_r_ftProg C.basis (fun _ => true) C.nodup hi hsb β' G ω s]
    cases hm : op.isMeas
    · have h := run_prefixProg_succ_eq hPI hMF hj hi hji hm β' G ω [] s
      simp only [List.append_nil] at h
      rw [h]
    · have hn0 : nOut op = 0 := by cases op <;> simp_all [nOut, CSSTower.Op.isMeas]
      have htr : trailProg hPI hMF hj = [] := by simp [trailProg, hn0]
      have hg := gadLen_lookup hj
      rw [n_exSpec, hn0] at ha
      have h2 : a - 142 * nIn op < gadLen (C.prog.lookup j) := by rw [hg]; omega
      rw [show a = 142 * nIn op + (a - 142 * nIn op) by omega, exLab_gad hPI hMF hj h2, htr,
        List.append_nil, prefixProg_succ (P := C.prog) (β := C.basis) (zf := fun _ => true) hi,
        hji, blockProg, ← List.append_assoc, CSSTower.run_append _ (_ ++ _)]
      refine (CSSTower.run_r_of_notMem (fun hm' => ?_) _).symm
      obtain ⟨k, e, -, -, -, he⟩ := (DagExRec.mem_trailingECs
        (ecProg_fst C.basis (fun _ => true))).mp hm'
      simp [DagExRec.Site.ec, DagExRec.Site.gad] at he

/-- **The certificate of the exRec of `j` reads the records of `FT(C)`**: the number `y` of
`AGP.Compile.exists_certY`, whose output blocks are the data blocks after the part replacing `j`
and whose measured bits are the records of their sites in `FT(C)`. -/
theorem exists_certY_record {i : ℕ} (hi : i < C.prog.length) (hji : C.prog[i] = (j, op))
    (p : Pic) (F : Site C.prog → Fault) (ω : Site C.prog → Bool) :
    ∃ y : ℕ,
      (∀ S : Finset ℕ, ¬ (exSpec (C.basis j) op).IsMalignant S →
        (∀ a < (exSpec (C.basis j) op).n, F (exLab hPI hMF hj a) ≠ 0 → a ∈ S) →
        ¬ ((exSpec (C.basis j) op).Accepts p y ∧ (exSpec (C.basis j) op).Fails p y)) ∧
      (∀ t < nOut op, wd y (7 * t) = blockWord C.prog (picRun C (fun _ => true) p F ω
        (prefixProg C.prog C.basis (fun _ => true) (i + 1))) (blkQ (C.basis j) op t)) ∧
      (∀ t < nIn op, wd y (126 + 7 * t) = blockWord C.prog (picRun C (fun _ => true) p F ω
        (prefixProg C.prog C.basis (fun _ => true) i)) (blkQ (C.basis j) op t)) ∧
      ∀ a < (exSpec (C.basis j) op).n, ∀ q,
        ((exSpec (C.basis j) op).opAt a).measuredIn p = some q →
        y.testBit q = (ft C (fun _ => true)).record F ω (exLab hPI hMF hj a) := by
  obtain ⟨y, h1, h2, h3, h4⟩ := exists_certY hPI hMF hj hi (by rw [hji]) p F ω
  refine ⟨y, h1, fun t ht => ?_, h3, fun a ha q hq => ?_⟩
  · have e := run_prefixProg_succ_eq hPI hMF hj hi hji (isMeas_false_of_lt_nOut ht)
      (fun s => p.basis ((ft C (fun _ => true)).basis s)) (fun s => pic p (F s)) ω [] 0
    simp only [List.append_nil] at e
    exact (h2 t ht).trans (congrArg (fun st => blockWord C.prog st (blkQ (C.basis j) op t)) e.symm)
  · have hr : readPic ((ft C (fun _ => true)).basis (exLab hPI hMF hj a)) = p :=
      (congrArg readPic (basis_siteOp_exLab hPI hMF hj ha)).trans
        (readPic_basis_of_measuredIn hq)
    have e := record_eq_picRun C (fun _ => true) F ω (exLab hPI hMF hj a)
    rw [hr] at e
    exact (h4 a ha q hq).trans ((run_r_exLab hPI hMF hj hi hji _ _ ω 0 ha).trans e.symm)

/-! ### The words of the certificate -/

section Words

variable {y : ℕ} {r : Site C.prog → Bool} {p : Pic}
  (hy : ∀ a < (exSpec (C.basis j) op).n, ∀ q,
    ((exSpec (C.basis j) op).opAt a).measuredIn p = some q → y.testBit q = r (exLab hPI hMF hj a))
include hy

/-- **The syndrome words of the certificate** are those recorded by the EC gadgets of the links of
`j`. -/
theorem wd_ancBase_eq_ecWord {e : ℕ} (he : e < nIn op + nOut op) :
    wd y (ancBase p e) = ecWord p r (exLink hPI hMF hj e) := by
  funext c
  have hg := gadLen_lookup hj
  have hsyn : synBase p + c < 142 := by cases p <;> simp only [synBase] <;> omega
  have hm := measuredIn_exSpec_ec (C.basis j) op p e he c c.isLt
  have ha : ecStart op (gadOps (C.basis j) op).length e + synBase p + c <
      (exSpec (C.basis j) op).n := by
    rw [n_exSpec]
    unfold ecStart
    split_ifs <;> omega
  simp only [wd, ecWord, ecRec, hsyn, ↓reduceDIte]
  rw [hy _ ha _ hm]
  congr 1
  unfold ecStart
  split_ifs with h
  · rw [Nat.add_assoc, exLab_ecIn hPI hMF hj h hsyn]
  · rw [show 142 * nIn op + (gadOps (C.basis j) op).length + 142 * (e - nIn op) + synBase p + c =
        142 * nIn op + (gadOps (C.basis j) op).length + (142 * (e - nIn op) + (synBase p + c)) by
        omega, exLab_ecOut hPI hMF hj hg hsyn, show nIn op + (e - nIn op) = e by omega]

/-- **The word measured by the gadget of a measurement** in the picture that sees its basis is
its record. -/
theorem wd_zero_eq_measWord {q : C.Q} (hop : op = .meas q) (hb : p.basis (C.basis j) = false) :
    wd y 0 = measWord r j := by
  subst hop
  funext c
  have hg := gadLen_lookup hj
  have hc : c.val < gadLen (C.prog.lookup j) := by
    rw [hg]
    have := c.isLt
    cases C.basis j <;> simp [gadOps, tr]
  have hm := measuredIn_exSpec_meas (C.basis j) q p hb c c.isLt
  have ha : 142 + c.val < (exSpec (C.basis j) (CSSTower.Op.meas q)).n := by
    rw [n_exSpec]
    have := c.isLt
    cases C.basis j <;> simp [gadOps, tr, nIn, nOut, arity, CSSTower.Op.isPrep] <;> omega
  simp only [wd, measWord, gadRec, hc, ↓reduceDIte, Nat.zero_add]
  rw [hy _ ha _ hm]
  congr 1
  have h1 : nIn (CSSTower.Op.meas q) = 1 := rfl
  have := exLab_gad hPI hMF hj (op := CSSTower.Op.meas q) hc
  rw [h1, Nat.mul_one] at this
  exact this

end Words

variable {p : Pic} {F : Site C.prog → Fault} {ω : Site C.prog → Bool} {y : ℕ}
  (hy : ∀ a < (exSpec (C.basis j) op).n, ∀ q,
    ((exSpec (C.basis j) op).opAt a).measuredIn p = some q →
      y.testBit q = (ft C (fun _ => true)).record F ω (exLab hPI hMF hj a))
include hy

/-- **The verifier words of the certificate** are the verifier words of the ancillas of the EC
gadgets of the links of `j`. -/
theorem wd_verBase_eq_verWord {e : ℕ} (he : e < nIn op + nOut op) (h : Bool) (hp : readPic h = p) :
    wd y (AGP.verBase p e) =
      verWord C.prog C.basis (fun _ => true) (Sum.inl (exLink hPI hMF hj e, h)) F ω := by
  subst hp
  funext c
  have hg := gadLen_lookup hj
  have hv : verLoc h + c < 142 := by
    have := c.isLt
    cases h <;> simp only [verLoc, Bool.false_eq_true, ↓reduceIte] <;> omega
  have hm := measuredIn_exSpec_ver (C.basis j) op h e he c c.isLt
  have ha : ecStart op (gadOps (C.basis j) op).length e + verLoc h + c <
      (exSpec (C.basis j) op).n := by
    rw [n_exSpec]
    unfold ecStart
    split_ifs <;> omega
  simp only [wd]
  rw [hy _ ha _ hm, ← record_verSite C (fun _ => true) _ c F ω]
  congr 1
  have hs : verSite (Sum.inl (exLink hPI hMF hj e, h)) c =
      DagExRec.Site.ec (exLink hPI hMF hj e) ⟨verLoc h + c, hv⟩ := by
    cases h <;> rfl
  rw [hs]
  unfold ecStart
  split_ifs with h'
  · rw [Nat.add_assoc, exLab_ecIn hPI hMF hj h' hv]
  · rw [show 142 * nIn op + (gadOps (C.basis j) op).length + 142 * (e - nIn op) + verLoc h + c =
        142 * nIn op + (gadOps (C.basis j) op).length + (142 * (e - nIn op) + (verLoc h + c)) by
        omega, exLab_ecOut hPI hMF hj hg hv, show nIn op + (e - nIn op) = e by omega]

/-- **The verifier word of a preparation certificate** is the verifier word of the ancilla of the
preparation gadget. -/
theorem wd_seven_eq_verWord {q : C.Q} (hop : op = .prep q) (hp : p = readPic (C.basis j))
    (u : PrepAt C.prog j) :
    wd y 7 = verWord C.prog C.basis (fun _ => true) (Sum.inr ⟨j, u⟩) F ω := by
  subst hop hp
  funext c
  have hg := gadLen_lookup hj
  have hc : 43 + c.val < gadLen (C.prog.lookup j) := by
    rw [hg]
    have := c.isLt
    cases C.basis j <;> simp [gadOps, OneBlock.prepGadget, tr, encoder] <;> omega
  have hm := measuredIn_exSpec_prepVer (C.basis j) q c c.isLt
  have ha : 43 + c.val < (exSpec (C.basis j) (CSSTower.Op.prep q)).n := by
    rw [n_exSpec]
    have := c.isLt
    cases C.basis j <;> simp [gadOps, OneBlock.prepGadget, tr, encoder, nIn, nOut, arity,
      CSSTower.Op.isPrep] <;> omega
  simp only [wd]
  rw [hy _ ha _ hm, ← record_verSite C (fun _ => true) _ c F ω]
  congr 1
  have h0 : nIn (CSSTower.Op.prep q) = 0 := rfl
  have := exLab_gad hPI hMF hj (op := CSSTower.Op.prep q) hc
  rw [h0, Nat.mul_zero, Nat.zero_add] at this
  exact this

end Compile

end AGP
