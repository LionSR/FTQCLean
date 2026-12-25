/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.FactoryNoise
import FTQCLean.FT.Tower.InjectedNoise

/-!
# The waits of a circuit in layers

A program is given in layers: the locations of one layer act on different qubits. A layer takes five
time steps. In the first four steps nothing happens, so that the classical computer can process the
outcomes of the earlier layers; the locations of the layer act in the fifth step. This file adds all
waits of all qubits to the program, as locations.

## Main statements

* `STower.fillP`: the program with all its waits, and `STower.fillT` its schedule.
* `STower.gaps_fillP`: there are no unlisted waits. Every qubit has a location in every time step
  from its first to its last location.
* `STower.InjCircuit.Layers`: the layers of a circuit with an input, outputs and feed-forward.
* `STower.InjCircuit.Layers.fill`: the circuit with all its waits.
* `STower.InjCircuit.Layers.sum_outValI_fill`: if no added wait has a fault, the output is that of
  the circuit without the waits.

## Restrictions

A qubit is in use from its first to its last location. The four steps before a layer are a choice.
The time that a classical computer needs is not analysed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Chapters 10 and 13 and Theorem 14.6; *Fault-Tolerant Quantum Computation with
Constant Overhead*, `arXiv:1310.2984v3`, Section 5. The sources do not write out these statements.
-/

open Finset Matrix

open scoped ComplexOrder

namespace STower

open CSSTower HTower ATower MTower MInj OutCircuit OutCircuit.Flags

/-! ### Programs with plain waits inserted -/

section Erase

variable {Q L K : Type}

/-- A location of the program without the inserted waits. -/
def keep (x : (L ⊕ K) × Op Q) : Option (L × Op Q) := x.1.elim (fun l => some (l, x.2)) fun _ => none

/-- The program without the inserted locations `K`. -/
def erase (P : List ((L ⊕ K) × Op Q)) : List (L × Op Q) := P.filterMap keep

/-- The inserted locations are waits. -/
def OnlyWaits (P : List ((L ⊕ K) × Op Q)) : Prop :=
  ∀ x ∈ P, ∀ k, x.1 = Sum.inr k → ∃ q, x.2 = .wait q

theorem erase_append (P P' : List ((L ⊕ K) × Op Q)) : erase (P ++ P') = erase P ++ erase P' :=
  List.filterMap_append

theorem erase_flatMap {α : Type} (l : List α) (f : α → List ((L ⊕ K) × Op Q)) :
    erase (l.flatMap f) = l.flatMap fun a => erase (f a) :=
  List.filterMap_flatMap

theorem erase_map_inl (P : List (L × Op Q)) :
    erase (P.map fun x => ((Sum.inl x.1 : L ⊕ K), x.2)) = P := by
  rw [erase, List.filterMap_map]
  exact List.filterMap_some

theorem erase_eq_nil {P : List ((L ⊕ K) × Op Q)} (h : ∀ x ∈ P, ∃ k, x.1 = Sum.inr k) :
    erase P = [] := by
  refine List.filterMap_eq_nil_iff.2 fun x hx => ?_
  obtain ⟨k, hk⟩ := h x hx
  rw [keep, hk]
  rfl

theorem mem_erase {P : List ((L ⊕ K) × Op Q)} {x : L × Op Q} :
    x ∈ erase P ↔ (Sum.inl x.1, x.2) ∈ P := by
  refine List.mem_filterMap.trans ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  obtain ⟨l | k, op⟩ := y
  · obtain rfl : (l, op) = x := Option.some_injective _ h
    exact hy
  · cases h

/-- A location of the program without waits splits the program with waits. -/
theorem exists_split_of_erase {P : List ((L ⊕ K) × Op Q)} {A B : List (L × Op Q)} {x : L × Op Q}
    (h : erase P = A ++ x :: B) : ∃ A' B', P = A' ++ (Sum.inl x.1, x.2) :: B' ∧ erase A' = A ∧
      erase B' = B := by
  obtain ⟨A₁, P₁, rfl, h1, h2⟩ := List.filterMap_eq_append_iff.1 h
  obtain ⟨A₂, y, B', rfl, h3, h4, h5⟩ := List.filterMap_eq_cons_iff.1 h2
  obtain ⟨l | k, op⟩ := y
  · obtain rfl : (l, op) = x := Option.some_injective _ h4
    refine ⟨A₁ ++ A₂, B', by simp, ?_, h5⟩
    rw [erase_append, erase, h1, erase, List.filterMap_eq_nil_iff.2 h3, List.append_nil]
  · cases h4

variable [Fintype Q] [DecidableEq Q]

/-- **Inserted waits without faults change nothing.** -/
theorem sback_erase (β had ph dg a : L → Bool) (F : L ⊕ K → Fault)
    (hF : ∀ k, F (Sum.inr k) = 0) :
    ∀ (P : List ((L ⊕ K) × Op Q)), OnlyWaits P → ∀ W : PW Q,
      sback (Sum.elim β fun _ => false) (Sum.elim had fun _ => false) (Sum.elim ph fun _ => false)
        (Sum.elim dg fun _ => false) (Sum.elim a fun _ => false) F P W =
      sback β had ph dg a (F ∘ Sum.inl) (erase P) W
  | [], _, _ => rfl
  | (Sum.inl l, op) :: P, h, W => by
    rw [sback_cons, sback_erase β had ph dg a F hF P (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl
  | (Sum.inr k, op) :: P, h, W => by
    rw [sback_cons, sback_erase β had ph dg a F hF P (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    obtain ⟨q, rfl⟩ := h _ List.mem_cons_self k rfl
    change _ = sback β had ph dg a (F ∘ Sum.inl) (erase P) W
    cases sback β had ph dg a (F ∘ Sum.inl) (erase P) W with
    | none => rfl
    | some w =>
      change sstep false false false false false (.wait q) (F (Sum.inr k)) w = some w
      rw [hF]
      simp [sstep, hstep, hbase, fsgn_zero, liftW, sgn4]

omit [Fintype Q] [DecidableEq Q] in
theorem prepFirstH_of_erase (had : L → Bool) : ∀ {S : Set Q} {P : List ((L ⊕ K) × Op Q)},
    OnlyWaits P → PrepFirstH had S (erase P) →
      PrepFirstH (Sum.elim had fun _ => false : L ⊕ K → Bool) S P
  | _, [], _, _ => trivial
  | S, (Sum.inr k, op) :: P, h, h' => by
    obtain ⟨q, rfl⟩ := h _ List.mem_cons_self k rfl
    exact ⟨fun h => absurd h Bool.false_ne_true,
      prepFirstH_of_erase had (fun x hx => h x (List.mem_cons_of_mem _ hx)) h'⟩
  | S, (Sum.inl l, op) :: P, h, h' => by
    have ih := fun S => prepFirstH_of_erase had (S := S)
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases op with
    | prep q => exact ih _ h'
    | cnot a b _ => exact ⟨h'.1, h'.2.1, ih _ h'.2.2⟩
    | meas q => exact ⟨h'.1, ih _ h'.2⟩
    | wait q => exact ⟨h'.1, ih _ h'.2⟩

end Erase

/-! ### The waits of a program in layers -/

section Fill

variable {Q L : Type}

/-- A location of the layer `j` acts on the qubit `q`. -/
def Touched (Ls : List (List (L × Op Q))) (j : ℕ) (q : Q) : Prop :=
  ∃ x ∈ Ls.getD j [], q ∈ x.2.supp

/-- The qubit `q` is in use when the layer `j` begins: earlier locations act on it, and the layer
`j` or a later one. -/
def Live (Ls : List (List (L × Op Q))) (j : ℕ) (q : Q) : Prop :=
  (∃ i < j, Touched Ls i q) ∧ ∃ i, j ≤ i ∧ Touched Ls i q

open scoped Classical in
/-- Layer `j` takes five steps. A qubit in use waits in the first four, and in the fifth if no
location of the layer acts on it. -/
noncomputable def fillN (Ls : List (List (L × Op Q))) (x : Fin Ls.length × Fin 5 × Q) : ℕ :=
  if Live Ls x.1 x.2.2 ∧ (x.2.1 = 4 → ¬ Touched Ls x.1 x.2.2) then 1 else 0

/-- The waits of a program in layers. -/
abbrev FillLab (Ls : List (List (L × Op Q))) : Type := Σ x, Fin (fillN Ls x)

theorem FillLab.live {Ls : List (List (L × Op Q))} (k : FillLab Ls) :
    Live Ls k.1.1 k.1.2.2 ∧ (k.1.2.1 = 4 → ¬ Touched Ls k.1.1 k.1.2.2) := by
  by_contra h
  have h1 := k.2.pos
  rw [fillN, ite_eq_right h] at h1
  exact lt_irrefl _ h1

variable [Fintype Q]

/-- The waits in the step `i` of the layer `j`. -/
noncomputable def fillRound (Ls : List (List (L × Op Q))) (j : Fin Ls.length) (i : Fin 5) :
    List ((L ⊕ FillLab Ls) × Op Q) :=
  (univ : Finset Q).toList.flatMap fun q => (List.finRange (fillN Ls (j, i, q))).map fun e =>
    (Sum.inr ⟨(j, i, q), e⟩, .wait q)

/-- The layer `j` with its waits. -/
noncomputable def fillSlot (Ls : List (List (L × Op Q))) (j : Fin Ls.length) :
    List ((L ⊕ FillLab Ls) × Op Q) :=
  ([0, 1, 2, 3] : List (Fin 5)).flatMap (fillRound Ls j) ++
    ((Ls.get j).map (fun x => (Sum.inl x.1, x.2)) ++ fillRound Ls j 4)

/-- **The program with all its waits**, layer after layer. -/
noncomputable def fillP (Ls : List (List (L × Op Q))) : List ((L ⊕ FillLab Ls) × Op Q) :=
  (List.finRange Ls.length).flatMap (fillSlot Ls)

variable {Ls : List (List (L × Op Q))}

theorem mem_fillRound {j : Fin Ls.length} {i : Fin 5} {y : (L ⊕ FillLab Ls) × Op Q} :
    y ∈ fillRound Ls j i ↔ ∃ q e, y = (Sum.inr ⟨(j, i, q), e⟩, .wait q) := by
  simp only [fillRound, List.mem_flatMap, mem_toList, mem_univ, true_and, List.mem_map,
    List.mem_finRange, eq_comm]

theorem mem_fillSlot {j : Fin Ls.length} {y : (L ⊕ FillLab Ls) × Op Q} :
    y ∈ fillSlot Ls j ↔ (∃ x ∈ Ls.get j, y = (Sum.inl x.1, x.2)) ∨
      ∃ i q e, y = (Sum.inr ⟨(j, i, q), e⟩, .wait q) := by
  simp only [fillSlot, List.mem_append, List.mem_flatMap, mem_fillRound, List.mem_map]
  constructor
  · rintro (⟨i, -, q, e, h⟩ | ⟨x, hx, h⟩ | ⟨q, e, h⟩)
    · exact Or.inr ⟨i, q, e, h⟩
    · exact Or.inl ⟨x, hx, h.symm⟩
    · exact Or.inr ⟨4, q, e, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨i, q, e, h⟩)
    · exact Or.inr (Or.inl ⟨x, hx, h.symm⟩)
    · by_cases hi : i = 4
      · subst hi
        exact Or.inr (Or.inr ⟨q, e, h⟩)
      · refine Or.inl ⟨i, ?_, q, e, h⟩
        exact (by decide : ∀ i : Fin 5, i ≠ 4 → i ∈ ([0, 1, 2, 3] : List (Fin 5))) i hi

theorem mem_fillP {y : (L ⊕ FillLab Ls) × Op Q} :
    y ∈ fillP Ls ↔ ∃ j, y ∈ fillSlot Ls j := by
  simp [fillP]

theorem onlyWaits_fillP : OnlyWaits (fillP Ls) := fun y hy k hk => by
  obtain ⟨j, hy⟩ := mem_fillP.1 hy
  rcases mem_fillSlot.1 hy with ⟨x, -, rfl⟩ | ⟨i, q, e, rfl⟩
  · cases hk
  · exact ⟨q, rfl⟩

theorem erase_fillP : erase (fillP Ls) = Ls.flatten := by
  have h1 : ∀ j i, erase (fillRound Ls j i) = [] := fun j i => erase_eq_nil fun y hy => by
    obtain ⟨q, e, rfl⟩ := mem_fillRound.1 hy
    exact ⟨_, rfl⟩
  have h2 : ∀ j, erase (fillSlot Ls j) = Ls.get j := fun j => by
    rw [fillSlot, erase_append, erase_append, h1, erase_map_inl, List.append_nil, erase_flatMap]
    simp [h1]
  rw [fillP, erase_flatMap]
  simp only [h2]
  rw [List.flatMap_def]
  congr 1
  exact List.ext_get (by simp) fun n _ _ => by simp


/-! ### The schedule of the program with its waits -/

omit [Fintype Q] in
/-- The labels of a program in layers are in one layer only. -/
theorem layer_unique (hP : (Ls.flatten.map Prod.fst).Nodup) {i j : Fin Ls.length}
    {x y : L × Op Q} (hx : x ∈ Ls.get i) (hy : y ∈ Ls.get j) (h : x.1 = y.1) : i = j := by
  rw [List.map_flatten, List.nodup_flatten] at hP
  have h1 := List.pairwise_iff_getElem.1 hP.2
  by_contra hne
  have key : ∀ i j : Fin Ls.length, i < j → ∀ x ∈ Ls.get i, ∀ y ∈ Ls.get j, x.1 ≠ y.1 :=
    fun i j hij x hx y hy h => by
      have h2 := h1 i.val j.val (by simp) (by simp) hij
      simp only [List.getElem_map] at h2
      exact h2 (List.mem_map_of_mem hx) (h ▸ List.mem_map_of_mem hy)
  rcases lt_or_gt_of_ne hne with h2 | h2
  · exact key i j h2 x hx y hy h
  · exact key j i h2 y hy x hx h.symm

variable [DecidableEq L]

/-- The layer of a location. -/
def layerOf (Ls : List (List (L × Op Q))) (l : L) : ℕ :=
  Ls.findIdx fun A => decide (l ∈ A.map Prod.fst)

omit [Fintype Q] in
theorem layerOf_eq (hP : (Ls.flatten.map Prod.fst).Nodup) {j : Fin Ls.length} {x : L × Op Q}
    (hx : x ∈ Ls.get j) : layerOf Ls x.1 = j := by
  have h1 : ∃ A ∈ Ls, decide (x.1 ∈ A.map Prod.fst) = true :=
    ⟨_, List.get_mem _ _, decide_eq_true (List.mem_map_of_mem hx)⟩
  have h2 := List.findIdx_lt_length_of_exists h1
  have h3 := of_decide_eq_true (List.findIdx_getElem (w := h2))
  obtain ⟨y, hy, he⟩ := List.mem_map.1 h3
  exact congrArg Fin.val (layer_unique hP (i := ⟨_, h2⟩) hy hx he)

/-- **The schedule**: the layer `j` acts in the step `5 j + 4`, after four steps of waits. -/
def fillT (Ls : List (List (L × Op Q))) : L ⊕ FillLab Ls → ℕ :=
  Sum.elim (fun l => 5 * layerOf Ls l + 4) fun k => 5 * k.1.1.val + k.1.2.1.val

theorem fillT_slot (hP : (Ls.flatten.map Prod.fst).Nodup) {j : Fin Ls.length}
    {y : (L ⊕ FillLab Ls) × Op Q} (hy : y ∈ fillSlot Ls j) :
    5 * j.val ≤ fillT Ls y.1 ∧ fillT Ls y.1 < 5 * j.val + 5 := by
  rcases mem_fillSlot.1 hy with ⟨x, hx, rfl⟩ | ⟨i, q, e, rfl⟩
  · simp only [fillT, Sum.elim_inl, layerOf_eq hP hx]
    omega
  · have := i.isLt
    simp only [fillT, Sum.elim_inr]
    omega

omit [Fintype Q] [DecidableEq L] in
theorem fillN_le (x : Fin Ls.length × Fin 5 × Q) : fillN Ls x ≤ 1 := by
  unfold fillN
  split_ifs <;> omega

/-- The program is in the order of time, strictly on every qubit. -/
theorem pairwise_fillP (hP : (Ls.flatten.map Prod.fst).Nodup)
    (hd : ∀ A ∈ Ls, A.Pairwise fun x y => ∀ z ∈ x.2.supp, z ∉ y.2.supp) :
    (fillP Ls).Pairwise fun x y => fillT Ls x.1 ≤ fillT Ls y.1 ∧
      ∀ z, z ∈ x.2.supp → z ∈ y.2.supp → fillT Ls x.1 < fillT Ls y.1 := by
  have hr : ∀ j i, (fillRound Ls j i).Pairwise fun x y => fillT Ls x.1 ≤ fillT Ls y.1 ∧
      ∀ z, z ∈ x.2.supp → z ∈ y.2.supp → fillT Ls x.1 < fillT Ls y.1 := fun j i => by
    refine List.pairwise_flatMap.2 ⟨fun q _ => ?_, (nodup_toList _).imp fun {q q'} hq x hx y hy =>
      ?_⟩
    · refine List.pairwise_map.2 ((List.nodup_finRange _).imp fun {e e'} he => absurd ?_ he)
      have := fillN_le (Ls := Ls) (j, i, q)
      exact Fin.ext (by omega)
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨e', -, rfl⟩ := List.mem_map.1 hy
      refine ⟨le_rfl, fun z h h' => absurd ?_ hq⟩
      exact (List.mem_singleton.1 h).symm.trans (List.mem_singleton.1 h')
  have hlt : ∀ (R R' : List ((L ⊕ FillLab Ls) × Op Q)), (∀ x ∈ R, ∀ y ∈ R',
      fillT Ls x.1 < fillT Ls y.1) → ∀ x ∈ R, ∀ y ∈ R', fillT Ls x.1 ≤ fillT Ls y.1 ∧
        ∀ z, z ∈ x.2.supp → z ∈ y.2.supp → fillT Ls x.1 < fillT Ls y.1 :=
    fun R R' h x hx y hy => ⟨(h x hx y hy).le, fun _ _ _ => h x hx y hy⟩
  refine List.pairwise_flatMap.2 ⟨fun j _ => ?_, (List.pairwise_lt_finRange _).imp
    fun {j j'} hj => hlt _ _ fun x hx y hy => ?_⟩
  · refine List.pairwise_append.2 ⟨List.pairwise_flatMap.2 ⟨fun i _ => hr j i, ?_⟩,
      List.pairwise_append.2 ⟨List.pairwise_map.2 ?_, hr j 4, fun x hx y hy => ?_⟩,
      hlt _ _ fun x hx y hy => ?_⟩
    · refine (by decide : ([0, 1, 2, 3] : List (Fin 5)).Pairwise (· < ·)).imp fun {i i'} hi =>
        hlt _ _ fun x hx y hy => ?_
      obtain ⟨q, e, rfl⟩ := mem_fillRound.1 hx
      obtain ⟨q', e', rfl⟩ := mem_fillRound.1 hy
      exact Nat.add_lt_add_left hi _
    · refine (hd _ (List.get_mem Ls j)).imp_of_mem fun {x y} hx hy h => ?_
      refine ⟨?_, fun z h1 h2 => absurd h2 (h z h1)⟩
      simp only [fillT, Sum.elim_inl, layerOf_eq hP hx, layerOf_eq hP hy, le_refl]
    · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, e, rfl⟩ := mem_fillRound.1 hy
      refine ⟨?_, fun z h1 h2 => ?_⟩
      · simp only [fillT, Sum.elim_inl, Sum.elim_inr, layerOf_eq hP hx']
        exact le_rfl
      · obtain rfl : z = q := List.mem_singleton.1 h2
        refine absurd ⟨x, ?_, h1⟩ ((FillLab.live ⟨(j, 4, z), e⟩).2 rfl)
        rw [List.getD_eq_getElem _ _ j.isLt]
        exact hx'
    · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨q, e, rfl⟩ := mem_fillRound.1 hx
      have hi : i.val < 4 := (by decide : ∀ i ∈ ([0, 1, 2, 3] : List (Fin 5)), i.val < 4) i hi
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
        simp only [fillT, Sum.elim_inl, Sum.elim_inr, layerOf_eq hP hy']
        omega
      · obtain ⟨q', e', rfl⟩ := mem_fillRound.1 hy
        exact Nat.add_lt_add_left hi _
  · have h1 := (fillT_slot hP hx).2
    have h2 := (fillT_slot hP hy).1
    have h3 : j.val + 1 ≤ j'.val := hj
    omega

omit [DecidableEq L] in
theorem mem_fill_wait {j : Fin Ls.length} {i : Fin 5} {q : Q}
    (h : Live Ls j q ∧ (i = 4 → ¬ Touched Ls j q)) :
    ∃ e, ((Sum.inr ⟨(j, i, q), e⟩, .wait q) : (L ⊕ FillLab Ls) × Op Q) ∈ fillP Ls := by
  have h1 : 0 < fillN Ls (j, i, q) := by
    rw [fillN, ite_eq_left h]
    exact one_pos
  exact ⟨⟨0, h1⟩, mem_fillP.2 ⟨j, mem_fillSlot.2 (Or.inr ⟨i, q, _, rfl⟩)⟩⟩

omit [Fintype Q] [DecidableEq L] in
theorem touched_lt {j : ℕ} {q : Q} (h : Touched Ls j q) : j < Ls.length := by
  obtain ⟨x, hx, -⟩ := h
  by_contra hj
  rw [List.getD_eq_default _ _ (not_lt.1 hj)] at hx
  exact List.not_mem_nil hx

/-- A location of the program acts on `q`: the qubit is in use, or a location of the layer acts on
it. -/
theorem fill_cases (hP : (Ls.flatten.map Prod.fst).Nodup) {y : (L ⊕ FillLab Ls) × Op Q}
    (hy : y ∈ fillP Ls) {q : Q} (hq : q ∈ y.2.supp) : ∃ j : Fin Ls.length,
      (Live Ls j q ∧ 5 * j.val ≤ fillT Ls y.1 ∧ fillT Ls y.1 < 5 * j.val + 5) ∨
        (Touched Ls j q ∧ fillT Ls y.1 = 5 * j.val + 4) := by
  obtain ⟨j, hy⟩ := mem_fillP.1 hy
  refine ⟨j, ?_⟩
  have h1 := fillT_slot hP hy
  rcases mem_fillSlot.1 hy with ⟨x, hx, rfl⟩ | ⟨i, q', e, rfl⟩
  · refine Or.inr ⟨⟨x, ?_, hq⟩, ?_⟩
    · rw [List.getD_eq_getElem _ _ j.isLt]
      exact hx
    · simp only [fillT, Sum.elim_inl, layerOf_eq hP hx]
  · obtain rfl : q = q' := List.mem_singleton.1 hq
    exact Or.inl ⟨(FillLab.live ⟨(j, i, q), e⟩).1, h1⟩

omit [DecidableEq L] in
/-- A list of increasing numbers without holes is a list of consecutive numbers. -/
theorem isChain_of_convex : ∀ {l : List ℕ}, l.Pairwise (· < ·) →
    (∀ a ∈ l, ∀ b ∈ l, ∀ c, a ≤ c → c ≤ b → c ∈ l) →
      l.IsChain fun a b => a < b ∧ b ≤ a + 0 + 1
  | [], _, _ => List.isChain_nil
  | [a], _, _ => List.isChain_singleton a
  | a :: b :: l, h, hc => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have hab := h1 b List.mem_cons_self
    refine List.isChain_cons_cons.2 ⟨⟨hab, ?_⟩, isChain_of_convex h2 fun x hx y hy c h3 h4 => ?_⟩
    · by_contra h3
      rcases List.mem_cons.1 (hc a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
        (a + 1) (by omega) (by omega)) with h4 | h4
      · omega
      · rcases List.mem_cons.1 h4 with h5 | h5
        · omega
        · have := (List.pairwise_cons.1 h2).1 _ h5
          omega
    · rcases List.mem_cons.1 (hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) c h3
        h4) with h5 | h5
      · have := h1 x hx
        omega
      · exact h5

/-- **The program with its waits has no unlisted waits.** -/
theorem gaps_fillP [DecidableEq Q] (hP : (Ls.flatten.map Prod.fst).Nodup)
    (hd : ∀ A ∈ Ls, A.Pairwise fun x y => ∀ z ∈ x.2.supp, z ∉ y.2.supp) :
    Gaps 0 (fillT Ls) (fillP Ls) := by
  intro z
  refine isChain_of_convex (pairwise_times ((pairwise_fillP hP hd).imp fun h => h.2 z))
    fun a ha b hb c hac hcb => ?_
  obtain ⟨x, hx, hxz, rfl⟩ := mem_times ha
  obtain ⟨y, hy, hyz, rfl⟩ := mem_times hb
  obtain ⟨i, hi⟩ := fill_cases hP hx hxz
  obtain ⟨k, hk⟩ := fill_cases hP hy hyz
  have hi' : 5 * i.val ≤ fillT Ls x.1 := by rcases hi with h | h <;> omega
  have hk' : fillT Ls y.1 < 5 * k.val + 5 := by rcases hk with h | h <;> omega
  have hlt : c / 5 < Ls.length := by have := k.isLt; omega
  let j : Fin Ls.length := ⟨c / 5, hlt⟩
  have hj : j.val = c / 5 := rfl
  have hlate : ∃ m, j.val ≤ m ∧ Touched Ls m z := by
    rcases hk with ⟨⟨-, m, h1, h2⟩, -⟩ | ⟨h1, -⟩
    · exact ⟨m, by omega, h2⟩
    · exact ⟨k, by omega, h1⟩
  have hfin : ∀ y ∈ fillP Ls, z ∈ y.2.supp → fillT Ls y.1 = c →
      c ∈ times (fillT Ls) (fillP Ls) z := fun y hy hz he => by
    rw [← he]
    exact List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, by simpa using hz⟩, rfl⟩
  have hwait : Live Ls j z → (c % 5 = 4 → ¬ Touched Ls j z) →
      c ∈ times (fillT Ls) (fillP Ls) z := fun h1 h2 => by
    obtain ⟨e, he⟩ := mem_fill_wait (i := ⟨c % 5, Nat.mod_lt _ (by norm_num)⟩) (q := z)
      ⟨h1, fun h => h2 (congrArg Fin.val h)⟩
    refine hfin _ he (List.mem_singleton_self _) ?_
    simp only [fillT, Sum.elim_inr]
    omega
  have htouch : c % 5 = 4 → Touched Ls j z → c ∈ times (fillT Ls) (fillP Ls) z :=
    fun h1 ⟨x, hx, hz⟩ => by
      rw [List.getD_eq_getElem _ _ hlt] at hx
      refine hfin (Sum.inl x.1, x.2) (mem_fillP.2 ⟨j, mem_fillSlot.2 (Or.inl ⟨x, hx, rfl⟩)⟩) hz ?_
      simp only [fillT, Sum.elim_inl, layerOf_eq hP (j := j) hx]
      omega
  by_cases h4 : c % 5 = 4 ∧ Touched Ls j z
  · exact htouch h4.1 h4.2
  · refine hwait ⟨?_, hlate⟩ fun h h' => h4 ⟨h, h'⟩
    rcases hi with ⟨⟨⟨m, h1, h2⟩, -⟩, h3, -⟩ | ⟨h1, h2⟩
    · exact ⟨m, by omega, h2⟩
    · refine ⟨i, ?_, h1⟩
      by_contra h5
      have h6 : i = j := Fin.ext (by omega)
      exact h4 ⟨by omega, h6 ▸ h1⟩

end Fill

namespace InjCircuit

variable {R I J : Type} {rJ : J → ℕ}

/-- **The layers of a circuit**: the locations of a layer act at the same time on different qubits,
and they have the same rank. The last locations on the outputs are in the last layer. -/
structure Layers (X : InjCircuit R I rJ) where
  /-- The layers. -/
  Ls : List (List (X.C.L × Op X.C.Q))
  flat : Ls.flatten = X.C.prog
  disj : ∀ A ∈ Ls, A.Pairwise fun x y => ∀ z ∈ x.2.supp, z ∉ y.2.supp
  /-- The rank of a layer. -/
  ρ : ℕ → ℕ
  rk : ∀ j : Fin Ls.length, ∀ x ∈ Ls.get j, X.rk x.1 = ρ j
  mono : Monotone ρ
  le_top : ∀ j, ρ j ≤ X.top
  minr : ∀ r j, X.rk (X.wl r) ≤ ρ j
  last : ∀ i, layerOf Ls (X.regs.last i) + 1 = Ls.length

namespace Layers

variable {X : InjCircuit R I rJ} (Y : X.Layers)

theorem nodup : (Y.Ls.flatten.map Prod.fst).Nodup := Y.flat ▸ X.C.nodup

/-- **The circuit with all its waits listed.** -/
noncomputable abbrev fillC : Circuit Unit where
  Q := X.C.Q
  L := X.C.L ⊕ FillLab Y.Ls
  prog := fillP Y.Ls
  nodup := by
    refine List.pairwise_map.2 ?_
    have hs : ∀ y ∈ fillP Y.Ls, y.2.supp ≠ [] := fun y _ => by cases y.2 <;> simp [Op.supp]
    refine (pairwise_fillP Y.nodup Y.disj).imp_of_mem fun {x y} hx hy h he => ?_
    have h1 : x.2 = y.2 := by
      obtain ⟨l | k, op⟩ := x <;> obtain ⟨l' | k', op'⟩ := y
      · obtain rfl : l = l' := Sum.inl_injective he
        have h2 : (l, op) ∈ erase (fillP Y.Ls) := mem_erase.2 hx
        have h3 : (l, op') ∈ erase (fillP Y.Ls) := mem_erase.2 hy
        rw [erase_fillP, Y.flat] at h2 h3
        have h4 : (l, op) = (l, op') := List.inj_on_of_nodup_map X.C.nodup h2 h3 rfl
        exact (Prod.ext_iff.1 h4).2
      · cases he
      · cases he
      · obtain rfl : k = k' := Sum.inr_injective he
        obtain ⟨j, hx⟩ := mem_fillP.1 hx
        obtain ⟨j', hy⟩ := mem_fillP.1 hy
        rcases mem_fillSlot.1 hx with ⟨_, -, h⟩ | ⟨i, q, e, h⟩
        · cases h
        rcases mem_fillSlot.1 hy with ⟨_, -, h'⟩ | ⟨i', q', e', h'⟩
        · cases h'
        cases h
        cases h'
        rfl
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (hs x hx)
    exact absurd (h.2 z hz (h1 ▸ hz)) (he ▸ lt_irrefl _)
  complete := by
    rintro (l | ⟨⟨j, i, q⟩, e⟩)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (X.C.complete l)
      rw [← Y.flat, ← erase_fillP] at hx
      exact List.mem_map.2 ⟨_, mem_erase.1 hx, rfl⟩
    · exact List.mem_map.2 ⟨_, mem_fillP.2 ⟨j, mem_fillSlot.2 (Or.inr ⟨i, q, e, rfl⟩)⟩, rfl⟩
  basis := Sum.elim X.C.basis fun _ => false
  readout _ := ()
  had := Sum.elim X.C.had fun _ => false
  ph := Sum.elim X.C.ph fun _ => false
  dg := Sum.elim X.C.dg fun _ => false

theorem erase_prog : erase Y.fillC.prog = X.C.prog := erase_fillP.trans Y.flat

/-- An earlier location of the program comes first. -/
theorem mem_before {A B : List (Y.fillC.L × Op Y.fillC.Q)} {x y : Y.fillC.L × Op Y.fillC.Q}
    (h : fillP Y.Ls = A ++ y :: B) (hx : x ∈ fillP Y.Ls) (ht : fillT Y.Ls x.1 < fillT Y.Ls y.1) :
    x ∈ A := by
  have h1 := pairwise_fillP Y.nodup Y.disj
  rw [h] at h1 hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hx
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd ht (lt_irrefl _)
    · have := ((List.pairwise_cons.1 (List.pairwise_append.1 h1).2.1).1 x hx).1
      omega

theorem mem_after {A B : List (Y.fillC.L × Op Y.fillC.Q)} {x y : Y.fillC.L × Op Y.fillC.Q}
    (h : fillP Y.Ls = A ++ y :: B) (hx : x ∈ fillP Y.Ls) (ht : fillT Y.Ls y.1 < fillT Y.Ls x.1) :
    x ∈ B := by
  have h1 := pairwise_fillP Y.nodup Y.disj
  rw [h] at h1 hx
  rcases List.mem_append.1 hx with hx | hx
  · have := ((List.pairwise_append.1 h1).2.2 x hx y List.mem_cons_self).1
    omega
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact absurd ht (lt_irrefl _)
    · exact hx

theorem fillT_touched {j : ℕ} {q : X.C.Q} (h : Touched Y.Ls j q) :
    ∃ x : X.C.L × Op X.C.Q, x ∈ X.C.prog ∧ (Sum.inl x.1, x.2) ∈ fillP Y.Ls ∧ q ∈ x.2.supp ∧
      fillT Y.Ls (Sum.inl x.1) = 5 * j + 4 := by
  have hj := touched_lt h
  obtain ⟨x, hx, hq⟩ := h
  rw [List.getD_eq_getElem _ _ hj] at hx
  refine ⟨x, Y.flat ▸ List.mem_flatten.2 ⟨_, List.getElem_mem hj, hx⟩,
    mem_fillP.2 ⟨⟨j, hj⟩, mem_fillSlot.2 (Or.inl ⟨x, hx, rfl⟩)⟩, hq, ?_⟩
  simp only [fillT, Sum.elim_inl, layerOf_eq Y.nodup (j := ⟨j, hj⟩) hx]

/-- Two locations on one qubit act at different times. -/
theorem eq_of_time {x y : Y.fillC.L × Op Y.fillC.Q} (hx : x ∈ fillP Y.Ls) (hy : y ∈ fillP Y.Ls)
    {z : X.C.Q} (hz : z ∈ x.2.supp) (hz' : z ∈ y.2.supp)
    (h : fillT Y.Ls x.1 = fillT Y.Ls y.1) : x = y := by
  obtain ⟨A, B, h1⟩ := List.append_of_mem hx
  have h2 := pairwise_fillP Y.nodup Y.disj
  rw [h1] at h2 hy
  rcases List.mem_append.1 hy with hy | hy
  · exact absurd h ((List.pairwise_append.1 h2).2.2 y hy x List.mem_cons_self |>.2 z hz' hz).ne'
  · rcases List.mem_cons.1 hy with hy | hy
    · exact hy.symm
    · exact absurd h (((List.pairwise_cons.1 (List.pairwise_append.1 h2).2.1).1 y hy).2 z hz hz').ne

/-- No location acts later than the last ones on the outputs. -/
theorem fillT_le (i : I) {y : Y.fillC.L × Op Y.fillC.Q} (hy : y ∈ fillP Y.Ls) :
    fillT Y.Ls y.1 ≤ fillT Y.Ls (Sum.inl (X.regs.last i)) := by
  obtain ⟨j, hy⟩ := mem_fillP.1 hy
  have h1 := (fillT_slot Y.nodup hy).2
  have h2 := Y.last i
  have h3 := j.isLt
  simp only [fillT, Sum.elim_inl] at h1 ⊢
  omega

theorem exists_last (i : I) : ∃ A B, A ++ (Sum.inl (X.regs.last i), .wait (X.o i)) :: B =
    fillP Y.Ls ∧ (∀ y ∈ B, X.o i ∉ y.2.supp) ∧ X.o i ∈ prepSet A := by
  obtain ⟨A, B, h1, -, l, h3⟩ := X.regs.last_spec i
  obtain ⟨A', B', h4, h5, -⟩ := exists_split_of_erase (Y.erase_prog.trans h1.symm)
  change fillP Y.Ls = _ at h4
  refine ⟨A', B', h4.symm, fun y hy h => ?_, Sum.inl l, mem_erase.1 (h5.symm ▸ h3)⟩
  have h6 := pairwise_fillP Y.nodup Y.disj
  have h7 := Y.fillT_le i (y := y) (h4 ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  rw [h4] at h6
  have h8 := ((List.pairwise_cons.1 (List.pairwise_append.1 h6).2.1).1 y hy).2 _
    (List.mem_singleton_self _) h
  exact absurd h7 (not_le.2 h8)

theorem last_op (i : I) {x : Y.fillC.L × Op Y.fillC.Q} (hx : x ∈ fillP Y.Ls)
    (h : x.1 = Sum.inl (X.regs.last i)) : x.2 = .wait (X.o i) := by
  obtain ⟨A, B, h1, -⟩ := Y.exists_last i
  exact congrArg Prod.snd (List.inj_on_of_nodup_map Y.fillC.nodup hx
    (h1 ▸ List.mem_append_right _ List.mem_cons_self) h)

theorem first_fill (r : R) : FirstOn (X.ι r) (Sum.inl (X.wl r)) (fillP Y.Ls) := by
  obtain ⟨A, B, h1, h2⟩ := X.first r
  obtain ⟨A', B', h4, h5, -⟩ := exists_split_of_erase (Y.erase_prog.trans h1)
  change fillP Y.Ls = _ at h4
  have key : ∀ x ∈ A', ∀ l, x.1 = Sum.inl l → X.ι r ∉ x.2.supp := fun x hx l hl =>
    h2 (l, x.2) (h5 ▸ mem_erase.2 (hl ▸ hx))
  refine ⟨A', B', h4, fun x hx h => ?_⟩
  obtain ⟨l | k, op⟩ := x
  · exact key _ hx l rfl h
  · have hx' : (Sum.inr k, op) ∈ fillP Y.Ls := h4 ▸ List.mem_append_left _ hx
    obtain ⟨j, hj⟩ := mem_fillP.1 hx'
    rcases mem_fillSlot.1 hj with ⟨_, -, he⟩ | ⟨i, q, e, he⟩
    · cases he
    cases he
    obtain rfl : X.ι r = q := List.mem_singleton.1 h
    obtain ⟨⟨a, ha, ht⟩, -⟩ := (FillLab.live ⟨(j, i, X.ι r), e⟩).1
    obtain ⟨x₀, -, h6, h7, h8⟩ := Y.fillT_touched ht
    have h9 : (Sum.inl x₀.1, x₀.2) ∈ A' := by
      refine Y.mem_before h4 h6 (lt_of_lt_of_le (b := fillT Y.Ls
        (Sum.inr ⟨(j, i, X.ι r), e⟩)) ?_ ?_)
      · rw [h8]
        simp only [fillT, Sum.elim_inr]
        have ha' : a < j.val := ha
        omega
      · have h10 := pairwise_fillP Y.nodup Y.disj
        rw [h4] at h10
        exact ((List.pairwise_append.1 h10).2.2 _ hx _ List.mem_cons_self).1
    exact key _ h9 _ rfl h7

/-- The rank of a wait is that of its layer. -/
noncomputable def fillRk : Y.fillC.L → ℕ := Sum.elim X.rk fun k => Y.ρ k.1.1

theorem fillRk_slot {j : Fin Y.Ls.length} {y : Y.fillC.L × Op Y.fillC.Q}
    (hy : y ∈ fillSlot Y.Ls j) : Y.fillRk y.1 = Y.ρ j := by
  rcases mem_fillSlot.1 hy with ⟨x, hx, rfl⟩ | ⟨i, q, e, rfl⟩
  · exact Y.rk j x hx
  · rfl

/-- **The circuit with all its waits listed**, with its input, its outputs and its gates. The region
of an output is its last location. -/
noncomputable def fill : InjCircuit R I rJ where
  C := Y.fillC
  o := X.o
  oinj := X.oinj
  regs :=
    { reg := fun i => {Sum.inl (X.regs.last i)}
      closed := fun i => by
        refine (pairwise_fillP Y.nodup Y.disj).imp_of_mem fun {x y} hx hy h he ⟨z, hz, hz'⟩ => ?_
        have h1 := h.2 z hz hz'
        rw [show x.1 = Sum.inl (X.regs.last i) from he] at h1
        exact absurd (Y.fillT_le i hy) (not_le.2 h1)
      disjoint := fun i j hij => by
        refine Set.disjoint_singleton.2 fun h => hij ?_
        by_contra
        exact Set.disjoint_left.1 (X.regs.disjoint i j hij) (X.regs.last_mem i)
          (Sum.inl_injective h ▸ X.regs.last_mem j)
      only := fun i j y hy hr ho => by
        rw [Y.last_op i hy hr] at ho
        exact X.oinj (List.mem_singleton.1 ho)
      last := fun i => Sum.inl (X.regs.last i)
      last_mem := fun i => rfl
      last_spec := Y.exists_last
      plain := X.regs.plain }
  ι := X.ι
  inj := X.inj
  sep := X.sep
  wl r := Sum.inl (X.wl r)
  first := Y.first_fill
  had κ := Sum.elim (X.had κ) fun _ => false
  ph κ := Sum.elim (X.ph κ) fun _ => false
  ro κ r := X.ro κ (r ∘ Sum.inl)
  cor κ r := X.cor κ (r ∘ Sum.inl)
  rk := Y.fillRk
  top := X.top
  le_top l := by
    rcases l with l | k
    · exact X.le_top l
    · exact Y.le_top _
  pf κ := by
    have h := prepFirstH_of_erase _ onlyWaits_fillP ((Y.erase_prog).symm ▸ X.pf κ)
    have e : (fun l : Y.fillC.L => (Sum.elim (X.had κ) fun _ => false : Y.fillC.L → Bool) l ||
        (Sum.elim (X.ph κ) fun _ => false : Y.fillC.L → Bool) l) =
          Sum.elim (fun l => X.had κ l || X.ph κ l) fun _ => false :=
      funext fun s => by cases s <;> rfl
    exact e ▸ h
  wlf κ r := X.wlf κ r
  minr r l := by
    rcases l with l | k
    · exact X.minr r l
    · exact Y.minr r _
  plain κ i := X.plain κ i
  sorted := by
    refine List.pairwise_flatMap.2 ⟨fun j _ => List.pairwise_of_forall_mem_list fun x hx y hy =>
      ?_, (List.pairwise_lt_finRange _).imp fun {j j'} hj x hx y hy => ?_⟩
    · rw [Y.fillRk_slot hx, Y.fillRk_slot hy]
    · rw [Y.fillRk_slot hx, Y.fillRk_slot hy]
      exact Y.mono hj.le
  flags κ κ' s h := by
    rcases s with s | s
    · exact X.flags κ κ' s h
    · exact ⟨rfl, rfl⟩
  causal κ κ' r r' j hκ hr := X.causal κ κ' _ _ j hκ fun t ht => hr (Sum.inl t) ht

/-- **On a logical record the added waits change nothing, if they have no faults.** -/
theorem sum_outValI_fill (κ : J → Bool) (ρ : Matrix (X.C.Q → F2) (X.C.Q → F2) ℂ)
    {F : Y.fill.C.L → Fault} (hF : ∀ k, F (Sum.inr k) = 0) (w : PV X.C.Q) (r : X.C.L → Bool) :
    ∑ r' : Y.fill.C.L → Bool, (if r' ∘ Sum.inl = r then (Y.fill.slice κ).outValI ρ F w r' else 0) =
      (X.slice κ).outValI ρ (F ∘ Sum.inl) w r := by
  refine congrFun (eq_of_sum_chiR_eq (μ := fun r => ∑ r' : Y.fill.C.L → Bool,
    (if r' ∘ Sum.inl = r then (Y.fill.slice κ).outValI ρ F w r' else 0)) fun a => ?_) r
  have h1 := (Y.fill.slice κ).fourier_outValI ρ F w (Sum.elim a fun _ => false)
  have h2 := sback_erase X.C.basis (X.had κ) (X.ph κ) X.C.dg a F hF (fillP Y.Ls) onlyWaits_fillP
    (some w)
  rw [show erase (fillP Y.Ls) = X.C.prog from Y.erase_prog] at h2
  rw [(X.slice κ).fourier_outValI]
  refine Eq.trans ?_ (congrArg (fun W => trace (ρ * pmatO W)) h2)
  refine Eq.trans ?_ h1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => ?_
  have h3 : chiR (Sum.elim a fun _ => false) r' = chiR a (r' ∘ Sum.inl) := by
    refine (Fintype.prod_sum_type _).trans ((congrArg (_ * ·) (prod_eq_one fun x _ => ?_)).trans
      (mul_one _))
    simp
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  exact congrArg (fun x : ℝ => (x : ℂ) * _) h3.symm

/-- The corrected output on a logical record, if no added wait has a fault. -/
theorem sum_corrected_fill (κ : J → Bool) (ρ : Matrix (X.C.Q → F2) (X.C.Q → F2) ℂ)
    {F : Y.fill.C.L → Fault} (hF : ∀ k, F (Sum.inr k) = 0) (w : PV X.C.Q)
    (g : (X.C.L → Bool) → ℂ) :
    ∑ r : Y.fill.C.L → Bool, g (r ∘ Sum.inl) * (Y.fill.slice κ).outValI ρ F w r =
      ∑ r, g r * (X.slice κ).outValI ρ (F ∘ Sum.inl) w r := by
  refine Eq.trans ?_ (sum_congr rfl fun r _ =>
    congrArg (g r * ·) (Y.sum_outValI_fill κ ρ hF w r))
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun r' _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

theorem flatten_map_singleton {α : Type} : ∀ P : List α, (P.map fun x => [x]).flatten = P
  | [] => rfl
  | x :: P => congrArg (x :: ·) (flatten_map_singleton P)

/-- **One location in each layer**, but all last waits on the outputs in the last layer. -/
noncomputable def ofWaits [Fintype I] (X : InjCircuit R I rJ) (P : List (X.C.L × Op X.C.Q))
    (hP : P ++ (univ : Finset I).toList.map (fun i => (X.regs.last i, .wait (X.o i))) = X.C.prog)
    (hr : ∀ i, X.rk (X.regs.last i) = X.top) : X.Layers := by
  have hs : ∀ i (hi : i < P.length) j (hj : j < P.length), i ≤ j →
      X.rk (P[i]).1 ≤ X.rk (P[j]).1 := fun i hi j hj hij => by
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · have h1 := X.sorted
      rw [← hP] at h1
      exact List.pairwise_iff_getElem.1 (List.pairwise_append.1 h1).1 i j hi hj hij
  let Ls := P.map (fun x => [x]) ++
    [(univ : Finset I).toList.map fun i => (X.regs.last i, Op.wait (X.o i))]
  have hlen : Ls.length = P.length + 1 := by simp [Ls]
  have hflat : Ls.flatten = X.C.prog := by
    rw [← hP]
    simp only [Ls, List.flatten_append, List.flatten_singleton]
    exact congrArg (· ++ _) (flatten_map_singleton P)
  refine
    { Ls := Ls
      flat := hflat
      disj := fun A hA => ?_
      ρ := fun j => if h : j < P.length then X.rk (P[j]).1 else X.top
      rk := fun j x hx => ?_
      mono := fun i j hij => ?_
      le_top := fun j => ?_
      minr := fun r j => ?_
      last := fun i => ?_ }
  · rcases List.mem_append.1 hA with hA | hA
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hA
      exact List.pairwise_singleton _ _
    · rw [List.mem_singleton.1 hA, List.pairwise_map]
      refine (nodup_toList _).imp fun {i j} hij z hz hz' => hij (X.oinj ?_)
      exact (List.mem_singleton.1 hz).symm.trans (List.mem_singleton.1 hz')
  · obtain ⟨j, hj⟩ := j
    by_cases h : j < P.length
    · have h1 : Ls[j] = [P[j]] := by simp [Ls, h]
      rw [List.get_eq_getElem, h1] at hx
      rw [dite_eq_left h, List.mem_singleton.1 hx]
    · obtain rfl : j = P.length := by omega
      have h1 : Ls[P.length] = (univ : Finset I).toList.map
        fun i => (X.regs.last i, Op.wait (X.o i)) := by simp [Ls]
      rw [List.get_eq_getElem, h1] at hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      rw [dite_eq_right h]
      exact hr i
  · dsimp only
    split_ifs with h1 h2 h2
    · exact hs i h1 j h2 hij
    · exact X.le_top _
    · omega
    · exact le_rfl
  · split_ifs
    · exact X.le_top _
    · exact le_rfl
  · split_ifs
    · exact X.minr r _
    · exact X.le_top _
  · have hn : (Ls.flatten.map Prod.fst).Nodup := hflat ▸ X.C.nodup
    have h1 : Ls.get ⟨P.length, by omega⟩ = (univ : Finset I).toList.map
      fun i => (X.regs.last i, Op.wait (X.o i)) := by simp [Ls]
    have h2 := layerOf_eq hn (j := ⟨P.length, by omega⟩)
      (x := (X.regs.last i, Op.wait (X.o i))) (h1 ▸ List.mem_map.2 ⟨i, by simp, rfl⟩)
    rw [show layerOf Ls (X.regs.last i) = P.length from h2, hlen]

/-- **The number of added waits**: five for each layer and each qubit in use, at most. -/
theorem card_fillLab_le : Fintype.card (FillLab Y.Ls) ≤
    Y.Ls.length * 5 * (2 * Fintype.card X.C.L) := by
  classical
  have h1 : ∀ x : Fin Y.Ls.length × Fin 5 × X.C.Q,
      fillN Y.Ls x ≤ if x.2.2 ∈ X.C.used then 1 else 0 := fun x => by
    by_cases h : x.2.2 ∈ X.C.used
    · rw [ite_eq_left h]
      exact fillN_le x
    · rw [ite_eq_right h, fillN, ite_eq_right]
      rintro ⟨⟨⟨i, -, ht⟩, -⟩, -⟩
      obtain ⟨y, hy, -, hq, -⟩ := Y.fillT_touched ht
      exact h (mem_filter.2 ⟨mem_univ _, y, hy, hq⟩)
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  refine (sum_le_sum fun x _ => h1 x).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  rw [← mul_assoc]
  exact Nat.mul_le_mul_left _ X.C.card_used_le

theorem length_ofWaits [Fintype I] (X : InjCircuit R I rJ) (P : List (X.C.L × Op X.C.Q))
    (hP : P ++ (univ : Finset I).toList.map (fun i => (X.regs.last i, .wait (X.o i))) = X.C.prog)
    (hr : ∀ i, X.rk (X.regs.last i) = X.top) :
    (ofWaits X P hP hr).Ls.length ≤ Fintype.card X.C.L + 1 := by
  have h1 : (ofWaits X P hP hr).Ls.length = P.length + 1 := by simp [ofWaits]
  have h2 : (X.C.prog.map Prod.fst).length ≤ Fintype.card X.C.L := X.C.nodup.length_le_card
  rw [List.length_map, ← hP, List.length_append] at h2
  omega

end Layers

end InjCircuit

end STower
