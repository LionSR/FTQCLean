/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP.LineAmplitude
import FTQCLean.FT.Tower.BaconShor5InjectTower

/-!
# The `[[25, 1, 5]]` tower on a single line acts on prepared qubits

Gottesman, Section 15.2.2 (p. 284): a fault-tolerant computer on a single line of qubits with a
distance-5 code. The threshold for completely positive or coherent noise (Theorem 15.5) is a
statement on the quantum circuit started in `|0…0⟩`, whereas the level reduction of
`FTQCLean.FT.Tower.BaconShor5Line` is proved in the sampling model of Pauli faults. The two agree
on circuits whose qubits are prepared before they are used (`CSSTower.Circuit.bornLaw_eq_lawOf`).
This file proves that every level of the line tower is such a circuit when the logical circuit
is: in the compact `FT(C)` the data sites of a block are prepared by the transversal preparation
and the ancilla site by the first check of the block, and the SWAP gates of the line conversion
cross only sites of the two blocks of a gate, which are prepared by then.

## Main statements

* `BS5Line.prepFirst_of_firstPrep`: a program in which the first location on every qubit is a
  preparation has its `CNOT`s and measurements on prepared qubits.
* `BS5Line.firstPrep_ftC`, `BS5Line.firstPrep_step`, `BS5Line.firstPrep_lineTower`: the property
  is kept by the compact `FT`, by one level of the line tower, and holds at every level.
* `BS5Line.bornLaw_eq_of_cbadLine_eq_empty` (**Lemma 14.5 and Theorem 14.6 iterated on the line,
  in the Born rule**): Pauli faults confined to a fault path of the level `m` whose level-`0`
  fault path is empty give the ideal Born law of the logical circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Lemma 14.5, Theorem 14.6, Section 15.8.3.
-/

open Finset BS5Tower CSSLine BS5Inj
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg

set_option synthInstance.maxSize 1024

namespace BS5Line

section Prog

variable {Q L : Type} [DecidableEq Q]

/-- **Qubits prepared first, outside a set, are prepared before use**: if the first location on
every qubit outside `S` is a preparation, every `CNOT` and every measurement of the program acts
on qubits of `S` or prepared earlier. -/
theorem prepFirst_of_forall_notMem {S : Set Q} {P : List (L × Op Q)}
    (h : ∀ q ∉ S, FirstPrep P q) : PrepFirst S P := by
  induction P generalizing S with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    have hin : ∀ q ∈ op.supp, op ≠ .prep q → q ∈ S := fun q hq hne => by
      by_contra hS
      have := h q hS
      simp only [FirstPrep, hq, ↓reduceIte] at this
      exact hne this
    have htl : ∀ q ∉ S, q ∉ op.supp → FirstPrep P q := fun q hS hq =>
      (firstPrep_cons_of_notMem (x := (l, op)) hq).mp (h q hS)
    cases op with
    | prep q =>
      refine ih fun q' hq' => htl q' (fun hS => hq' (Set.mem_insert_of_mem _ hS)) ?_
      simp only [Op.supp, List.mem_singleton]
      exact fun he => hq' (he ▸ Set.mem_insert q S)
    | cnot a b hab =>
      have ha := hin a (by simp [Op.supp]) (by simp)
      have hb := hin b (by simp [Op.supp]) (by simp)
      refine ⟨ha, hb, ih fun q hq => htl q hq ?_⟩
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl) <;> contradiction
    | meas q =>
      have hq := hin q (by simp [Op.supp]) (by simp)
      refine ⟨hq, ih fun q' hq' => htl q' hq' ?_⟩
      simp only [Op.supp, List.mem_singleton]
      rintro rfl
      exact hq' hq
    | wait q =>
      have hq := hin q (by simp [Op.supp]) (by simp)
      refine ih fun q' hq' => htl q' hq' ?_
      simp only [Op.supp, List.mem_singleton]
      rintro rfl
      exact hq' hq

/-- **Qubits prepared first are prepared before use**: if the first location on every qubit is
a preparation, every `CNOT` and every measurement of the program acts on prepared qubits. -/
theorem prepFirst_of_firstPrep {P : List (L × Op Q)} (h : ∀ q, FirstPrep P q) :
    PrepFirst (∅ : Set Q) P :=
  prepFirst_of_forall_notMem fun q _ => h q

end Prog

section Cmap

variable {A B L : Type} [DecidableEq A] [DecidableEq B]

/-- **Moving a program to fewer sites keeps a qubit prepared first**, when no other qubit of
the program lands on its site. -/
theorem firstPrep_map_cmap (σ : A → B) {P : List (L × Op A)} {a : A} (ha : FirstPrep P a)
    (hσ : ∀ x ∈ P, ∀ u ∈ x.2.supp, σ u = σ a → u = a) :
    FirstPrep (P.map fun x => (x.1, cmap σ x.2)) (σ a) := by
  induction P with
  | nil => trivial
  | cons x P ih =>
    rw [List.map_cons]
    by_cases hx : σ a ∈ (cmap σ x.2).supp
    · obtain ⟨u, hu, hue⟩ := supp_cmap_subset σ hx
      have hu' := hσ x List.mem_cons_self u hu hue
      subst hu'
      simp only [FirstPrep, hu, ↓reduceIte] at ha
      obtain ⟨l, op⟩ := x
      simp only at ha
      subst ha
      simp [FirstPrep, cmap, Op.supp]
    · rw [firstPrep_cons_of_notMem hx]
      exact ih ((firstPrep_cons_of_notMem fun h => hx (mem_supp_cmap σ h)).mp ha)
        fun y hy => hσ y (List.mem_cons_of_mem _ hy)

end Cmap

section Compact

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The ancilla site of a block is prepared by the first check acting on it**, in the EC gadget
of a link. -/
theorem firstPrep_ecProg (k : Lnk P) (q : Q) :
    FirstPrep ((BS5Tower.ecProg P k).map (gC P)) ((q, 0) : Q × Fin 26) := by
  rw [BS5Tower.ecProg, List.map_map]
  refine ecOpsL_ind (fun A => FirstPrep (A.map _) ((q, 0) : Q × Fin 26)) trivial
    (fun A B hA hB => by rw [List.map_append]; exact firstPrep_append hA (Or.inl hB))
    (fun c => ?_)
  by_cases hq : q = k.val.2
  · subst hq
    simp [FirstPrep, chkProg_eq, chkOp, Op.map, ιE, cmap, σB, Op.supp]
  · refine firstPrep_of_notMem fun z hz => ?_
    simp only [chkProg_eq, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp [chkOp, Op.map, ιE, cmap, σB, Op.supp, hq]

/-- **The ancilla site of a block is prepared first** in the compact `FT(C)`: every check
acting on it starts by preparing it, and the transversal gadgets do not act on it. -/
theorem firstPrep_ftProg_anc (q : Q) :
    FirstPrep ((BS5Tower.ftProg P).map (gC P)) ((q, 0) : Q × Fin 26) :=
  ftProg_ind (fun A => FirstPrep (A.map (gC P)) ((q, 0) : Q × Fin 26)) trivial
    (fun A B hA hB => by rw [List.map_append]; exact firstPrep_append hA (Or.inl hB))
    (fun _ _ => firstPrep_of_notMem fun _ hz => notMem_supp_gad hz q)
    (fun k => firstPrep_ecProg k q) P

end Compact

section Level

variable {Out : Type} {N : ℕ}

/-- **The compact `FT(C)` prepares its sites first**: if the first location on every qubit of
`C` is a preparation, so is the first location on every site of the compact `FT(C)` (the data
sites by the transversal preparation, the ancilla site by the first check of the block). -/
theorem firstPrep_ftC (o : Bool) (C : Circuit Out) (hC : ∀ q, FirstPrep C.prog q)
    (s : (ftC o C).Q) : FirstPrep (ftC o C).prog s := by
  obtain ⟨q, i⟩ := s
  change FirstPrep ((BS5Tower.ftProg C.prog).map (gC C.prog)) (q, i)
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact firstPrep_ftProg_anc q
  · have e : ((q, j.succ) : C.Q × Fin 26) = σB C.prog (.inl (q, idx.symm j)) := by
      simp [σB]
    rw [e]
    refine firstPrep_map_cmap _ (firstPrep_ft C.prog (hC q) _) fun _ _ u _ hu => ?_
    rcases u with ⟨q', p'⟩ | ⟨k, c⟩
    · simp only [σB, Prod.mk.injEq, Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq] at hu
      rw [hu.1, hu.2]
    · exact absurd (congrArg Prod.snd hu) (Fin.succ_ne_zero _).symm

-- SKEL unit=g15.l5_prep size=L route=sites of a walk are prepared earlier in ftC (cnot_cases)
/-- **One level of the line tower prepares its sites first.** If the first location on every
qubit of `C` is a preparation and the `CNOT`s of `C` act on neighbours of the line, the first
location on every site of the line conversion of the compact `FT(C)` is a preparation: the SWAP
gates of a walk cross only sites of the blocks of the gate, which are prepared earlier. -/
theorem firstPrep_step (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (hC : ∀ q, FirstPrep C.prog q) (s : (lineConv (ftC false C) (e26 e)).Q) :
    FirstPrep (lineConv (ftC false C) (e26 e)).prog s := by
  sorry

end Level

section Tower

variable {Out : Type}

/-- **Every level of the line tower prepares its sites first**, given that the logical circuit
does and acts on neighbours of the line. -/
theorem firstPrep_lineTower (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) :
    ∀ (m : ℕ) (s : (lineTower X m).C.Q), FirstPrep (lineTower X m).C.prog s
  | 0 => hP
  | m + 1 => firstPrep_step (lineTower X m).C (lineTower X m).e (lineNN_lineTower X h0 m)
      (firstPrep_lineTower X h0 hP m)

variable [Fintype Out] [DecidableEq Out]

/-- **Lemma 14.5 and Theorem 14.6 iterated on the line, in the Born rule**: for a logical
circuit whose qubits are prepared first, Pauli faults `F` of the level `m` of the line tower
confined to a fault path whose level-`0` fault path is empty give, from `|0…0⟩`, the Born law of
the ideal logical circuit. -/
theorem bornLaw_eq_of_cbadLine_eq_empty (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) (m : ℕ) (Φ : Finset (lineTower X m).C.L)
    (F : (lineTower X m).C.L → Fault) (hF : ∀ l, l ∉ Φ → F l = 0)
    (h : cbadLine X h0 m Φ = ∅) : (lineTower X m).C.bornLaw F = X.C.bornLaw 0 := by
  rw [Circuit.bornLaw_eq_lawOf _ (prepFirst_of_firstPrep (firstPrep_lineTower X h0 hP m)) F,
    Circuit.bornLaw_zero _ (prepFirst_of_firstPrep hP)]
  exact out_eq_of_cbadLine_eq_empty X h0 m Φ ⟨F, hF⟩ h

end Tower

end BS5Line
