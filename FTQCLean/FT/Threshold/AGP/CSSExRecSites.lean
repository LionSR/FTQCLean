/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSExRecProg

/-!
# The qubits and sites of an exRec of `FT(C)`

The exRec of a location `j` of `C` in `FT(C)` is its certificate `AGP.Compile.exSpec` placed on
the qubits `AGP.Compile.exI` and labelled by the sites `AGP.Compile.exLab`
(`AGP.Compile.exProg_eq`). This file collects what `AGP.OneBlock.Spec.run_circuit_agree` needs to
compare the two runs: the qubits of the certificate lie in the blocks of the exRec
(`AGP.Compile.exQubits`), on which `AGP.Compile.exI` is injective; the sites are distinct; and a
location of the certificate has the basis of its site.

## Main definitions

* `AGP.Compile.exQubits`: the qubits of the certificate of a location in the blocks of its exRec.

## Main statements

* `AGP.Compile.mem_exQubits_of_opAt`: the certificate acts inside these qubits.
* `AGP.Compile.injOn_exI`, `AGP.Compile.injOn_exLab`: its qubits and its sites in `FT(C)` are
  distinct.
* `AGP.Compile.basis_siteOp_exLab`: a location of the certificate has the basis of its site.
* `AGP.Compile.Q_exSpec`: a certificate has `126` qubits.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.7.4.
-/

namespace AGP

/-- The qubits of a relabelled location. -/
theorem Op.qubits_relabel (σ : ℕ → ℕ) (o : Op) : (o.relabel σ).qubits = o.qubits.map σ := by
  cases o <;> rfl

namespace Compile

open CSSTower OneBlock

section Layout

variable {Q : Type}

/-- **The qubits of the certificate of `op` in the blocks of its exRec**: the data blocks of its
gadget and the ancilla blocks of its EC gadgets. -/
def exQubits (op : CSSTower.Op Q) : Set ℕ :=
  {n | n / 7 ∈ ({c | c < nData op} ∪ {c | 2 ≤ c ∧ (c - 2) / 4 < nIn op + nOut op})}

/-- A leading EC gadget acts on a data block of the gadget. -/
theorem nIn_le_nData (op : CSSTower.Op Q) : nIn op ≤ nData op := by
  cases op <;> simp [nIn, nData, arity, CSSTower.Op.isPrep]

/-- A trailing EC gadget acts on a data block of the gadget. -/
theorem nOut_le_nData (op : CSSTower.Op Q) : nOut op ≤ nData op := by
  cases op <;> simp [nOut, nData, arity]

/-- The gadget of `op` acts on its data blocks. -/
theorem qubits_gadOps_lt (b : Bool) (op : CSSTower.Op Q) :
    ∀ o ∈ gadOps b op, ∀ n ∈ o.qubits, n < 7 * nData op := by
  cases op <;> cases b <;> simp only [gadOps, nData] <;> decide +kernel

/-- The qubits of the certificate lie below `126`. -/
theorem lt_of_mem_exQubits {op : CSSTower.Op Q} {n : ℕ} (hn : n ∈ exQubits op) : n < 126 := by
  have h1 := nIn_le_arity op
  have h2 := nOut_le_arity op
  have h3 : arity op ≤ 2 := by cases op <;> simp [arity]
  have h4 : nData op ≤ 2 := by cases op <;> simp [nData]
  simp only [exQubits, Set.mem_union, Set.mem_ofPred_eq] at hn
  omega

/-- An EC gadget of index `e` on the data block `t` acts on the data block `t` and the ancilla
blocks of index `e`. -/
theorem mem_exQubits_ecShift {op : CSSTower.Op Q} {t e : ℕ} (ht : t < nData op)
    (he : e < nIn op + nOut op) {n : ℕ} (hn : n ∈ (ecS 0 0 true).flatMap Op.qubits) :
    ecShift (7 * t) e n ∈ exQubits op := by
  obtain ⟨o, ho, hn⟩ := List.mem_flatMap.mp hn
  simp only [exQubits, Set.mem_union, Set.mem_ofPred_eq, ecShift, ancA0]
  rcases qubits_ecS true o ho n hn with h | ⟨h1, h2⟩
  · have h14 : n < 14 := by omega
    simp only [h14, ↓reduceIte]
    omega
  · have h14 : ¬ n < 14 := by omega
    simp only [h14, ↓reduceIte]
    omega

/-- **The certificate of `op` acts inside the blocks of its exRec.** -/
theorem mem_exQubits_of_opAt (b : Bool) (op : CSSTower.Op Q) {a : ℕ} (ha : a < (exSpec b op).n)
    {n : ℕ} (hn : n ∈ ((exSpec b op).opAt a).qubits) : n ∈ exQubits op := by
  have hin := nIn_le_nData op
  have hout := nOut_le_nData op
  rw [n_exSpec] at ha
  by_cases h1 : a < 156 * nIn op
  · have he : a / 156 < nIn op := by omega
    have hi : a % 156 < 156 := Nat.mod_lt _ (by omega)
    rw [show a = 156 * (a / 156) + a % 156 by omega, opAt_exSpec_ecIn b op he hi,
      Op.qubits_relabel] at hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact mem_exQubits_ecShift (by omega) (by omega)
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hm⟩)
  by_cases h2 : a - 156 * nIn op < (gadOps b op).length
  · rw [show a = 156 * nIn op + (a - 156 * nIn op) by omega, opAt_exSpec_gad b op h2] at hn
    have := qubits_gadOps_lt b op _ (List.getElem_mem _) n hn
    simp only [exQubits, Set.mem_union, Set.mem_ofPred_eq]
    omega
  · set g := (gadOps b op).length
    have ht : (a - 156 * nIn op - g) / 156 < nOut op := by omega
    have hi : (a - 156 * nIn op - g) % 156 < 156 := Nat.mod_lt _ (by omega)
    rw [show a = 156 * nIn op + g + (156 * ((a - 156 * nIn op - g) / 156) +
      (a - 156 * nIn op - g) % 156) by omega, opAt_exSpec_ecOut b op ht hi,
      Op.qubits_relabel] at hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact mem_exQubits_ecShift (by omega) (by omega)
      (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hm⟩)

/-- A certificate has the `126` qubits of AGP's exRecs. -/
theorem Q_exSpec (b : Bool) (op : CSSTower.Op Q) : (exSpec b op).Q = 126 := by
  cases op <;> rfl

/-- A certificate has qubits. -/
instance (b : Bool) (op : CSSTower.Op Q) : NeZero (exSpec b op).Q :=
  ⟨by rw [Q_exSpec]; decide⟩

/-- A certificate has locations: an EC gadget at least. -/
instance (b : Bool) (op : CSSTower.Op Q) : NeZero (exSpec b op).n :=
  ⟨by rw [n_exSpec]; cases op <;> simp [nIn, nOut, arity, CSSTower.Op.isPrep]⟩

end Layout

variable {Out : Type} {C : CSSTower.Circuit Out} {j : C.L} (hPI : C.PrepInitAt j)
  (hMF : C.MeasFinalAt j) {op : CSSTower.Op C.Q} (hj : (j, op) ∈ C.prog)

/-- **The qubits of the exRec of `j` in `FT(C)` are distinct.** -/
theorem injOn_exI : Set.InjOn (exI hPI hMF hj) (exQubits op) :=
  injOn_at7 (injOn_exBlk_ft hPI hMF hj)

/-- **The sites of the exRec of `j` in `FT(C)` are distinct.** -/
theorem injOn_exLab : Set.InjOn (exLab hPI hMF hj) {a | a < (exSpec (C.basis j) op).n} := by
  have hl : C.prog.lookup j = some op := lookup_eq_of_mem C.nodup hj
  have hg : (gadOps (C.basis j) op).length = gadLen (C.prog.lookup j) := by
    rw [hl, length_gadOps]
  intro a ha a' ha' h
  simp only [Set.mem_ofPred_eq, n_exSpec, hg] at ha ha'
  have hlink : ∀ {e e'}, e < nIn op + nOut op → e' < nIn op + nOut op →
      ∀ {i i' : Fin 156}, (DagExRec.Site.ec (exLink hPI hMF hj e) i : Site C.prog) =
        DagExRec.Site.ec (exLink hPI hMF hj e') i' → e = e' ∧ (i : ℕ) = i' := by
    intro e e' he he' i i' h
    simp only [DagExRec.Site.ec, Sum.inl.injEq, Prod.mk.injEq] at h
    exact ⟨injOn_exLink hPI hMF hj he he' h.1, congrArg Fin.val h.2⟩
  have hecgad : ∀ {k : C.Link} {i : Fin 156} {j' : C.L} {i'},
      (DagExRec.Site.ec k i : Site C.prog) ≠ DagExRec.Site.gad j' i' := by
    intro k i j' i' h
    simp [DagExRec.Site.ec, DagExRec.Site.gad] at h
  have hgad : ∀ {i i' : ℕ} {hi : i < gadLen (C.prog.lookup j)}
      {hi' : i' < gadLen (C.prog.lookup j)},
      (DagExRec.Site.gad j ⟨i, hi⟩ : Site C.prog) = DagExRec.Site.gad j ⟨i', hi'⟩ → i = i' := by
    intro i i' hi hi' h
    simp only [DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq,
      true_and] at h
    exact h
  simp only [exLab] at h
  by_cases h1 : a < 156 * nIn op <;> by_cases h1' : a' < 156 * nIn op
  · simp only [h1, h1', ↓reduceIte] at h
    obtain ⟨he, hi⟩ := hlink (by omega) (by omega) h
    simp only [Fin.val_ofNat] at hi
    omega
  · by_cases h2' : a' - 156 * nIn op < gadLen (C.prog.lookup j)
    · simp only [h1, h1', h2', ↓reduceIte, ↓reduceDIte] at h
      exact absurd h hecgad
    · simp only [h1, h1', h2', ↓reduceIte, ↓reduceDIte] at h
      obtain ⟨he, -⟩ := hlink (by omega) (by omega) h
      omega
  · by_cases h2 : a - 156 * nIn op < gadLen (C.prog.lookup j)
    · simp only [h1, h1', h2, ↓reduceIte, ↓reduceDIte] at h
      exact absurd h.symm hecgad
    · simp only [h1, h1', h2, ↓reduceIte, ↓reduceDIte] at h
      obtain ⟨he, -⟩ := hlink (by omega) (by omega) h
      omega
  · by_cases h2 : a - 156 * nIn op < gadLen (C.prog.lookup j) <;>
      by_cases h2' : a' - 156 * nIn op < gadLen (C.prog.lookup j) <;>
      simp only [h1, h1', h2, h2', ↓reduceIte, ↓reduceDIte] at h
    · have := hgad h
      omega
    · exact absurd h.symm hecgad
    · exact absurd h hecgad
    · obtain ⟨he, hi⟩ := hlink (by omega) (by omega) h
      simp only [Fin.val_ofNat] at hi
      omega

/-- **A location of the certificate has the basis of its site** in `FT(C)`. -/
theorem basis_siteOp_exLab {a : ℕ} (ha : a < (exSpec (C.basis j) op).n) :
    (siteOp C.prog C.basis (fun _ => true) (exLab hPI hMF hj a)).basis =
      ((exSpec (C.basis j) op).opAt a).basis := by
  have hl : C.prog.lookup j = some op := lookup_eq_of_mem C.nodup hj
  have hg : gadLen (C.prog.lookup j) = (gadOps (C.basis j) op).length := by
    rw [hl, length_gadOps]
  rw [n_exSpec] at ha
  by_cases h1 : a < 156 * nIn op
  · have he : a / 156 < nIn op := by omega
    have hi : a % 156 < 156 := Nat.mod_lt _ (by omega)
    rw [show a = 156 * (a / 156) + a % 156 by omega, exLab_ecIn hPI hMF hj he hi,
      opAt_exSpec_ecIn _ op he hi, Op.basis_relabel]
    simp only [DagExRec.Site.ec, siteOp, ecOpAt]
    rw [List.getD_eq_getElem]
  by_cases h2 : a - 156 * nIn op < (gadOps (C.basis j) op).length
  · rw [show a = 156 * nIn op + (a - 156 * nIn op) by omega, exLab_gad hPI hMF hj (hg ▸ h2),
      opAt_exSpec_gad _ op h2]
    simp only [DagExRec.Site.gad, siteOp, gadOpAt, hl]
    rw [List.getD_eq_getElem]
  · set g := (gadOps (C.basis j) op).length
    have ht : (a - 156 * nIn op - g) / 156 < nOut op := by omega
    have hi : (a - 156 * nIn op - g) % 156 < 156 := Nat.mod_lt _ (by omega)
    rw [show a = 156 * nIn op + g + (156 * ((a - 156 * nIn op - g) / 156) +
      (a - 156 * nIn op - g) % 156) by omega, exLab_ecOut hPI hMF hj hg hi,
      opAt_exSpec_ecOut _ op ht hi, Op.basis_relabel]
    simp only [DagExRec.Site.ec, siteOp, ecOpAt]
    rw [List.getD_eq_getElem]

end Compile

end AGP
