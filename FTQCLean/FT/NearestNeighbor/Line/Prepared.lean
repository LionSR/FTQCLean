/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Line.LineAmplitude
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5InjectTower

/-!
# The `[[25, 1, 5]]` tower on a single line acts on prepared qubits

Gottesman, Section 15.2.2 (p. 284): a fault-tolerant computer on a single line of qubits with a
distance-5 code. The threshold for completely positive or coherent noise (Theorem 15.5) is a
statement on the quantum circuit started in `|0…0⟩`, whereas the level reduction of
`FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Line` is proved in the sampling model of Pauli faults.
The two agree on circuits whose qubits are prepared before they are used
(`CSSTower.Circuit.bornLaw_eq_lawOf`). This file proves that every level of the line tower is such a
circuit when the logical circuit is: in the compact `FT(C)` the data sites of a block are prepared
by the transversal preparation and the ancilla site by the first check of the block, and the SWAP
gates of the line conversion cross only sites of the two blocks of a gate, which are prepared by
then.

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

section Conv

variable {Q L : Type} [DecidableEq Q]

/-- **The qubits of a routed block** lie on the control, the target and the walk. -/
theorem mem_supp_routed {a : Q} : ∀ {qs : List Q} {p : Q} {y : Op Q × Option Q},
    y ∈ routed a p qs → ∀ w ∈ y.1.supp, w ∈ a :: p :: qs
  | [], p, y, h, w, hw => by
    simp only [routed, List.mem_singleton] at h
    subst h
    unfold cnotTo at hw
    split_ifs at hw with hap <;> simp_all [Op.supp]
  | q :: qs, p, y, h, w, hw => by
    have hsw : ∀ o ∈ swapOps p q, w ∈ o.supp → w ∈ a :: p :: q :: qs := by
      intro o ho hwo
      unfold swapOps at ho
      split_ifs at ho with hpq
      · simp at ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> simp only [Op.supp, List.mem_cons,
          List.not_mem_nil, or_false] at hwo <;> rcases hwo with rfl | rfl <;> simp
    simp only [routed, List.mem_append, List.mem_map] at h
    rcases h with (⟨o, ho, rfl⟩ | h) | ⟨o, ho, rfl⟩
    · exact hsw o ho hw
    · have := mem_supp_routed h w hw
      simp only [List.mem_cons] at this ⊢
      tauto
    · exact hsw o ho hw

/-- **Whether a qubit is prepared first depends only on the operations**, not on the labels. -/
theorem firstPrep_congr_snd {L' : Type} {P : List (L × Op Q)} {P' : List (L' × Op Q)}
    (h : P.map Prod.snd = P'.map Prod.snd) (q : Q) : FirstPrep P q ↔ FirstPrep P' q := by
  induction P generalizing P' with
  | nil =>
    rw [List.map_nil, eq_comm, List.map_eq_nil_iff] at h
    subst h
    exact Iff.rfl
  | cons x P ih =>
    rcases P' with _ | ⟨x', P'⟩
    · simp at h
    · simp only [List.map_cons, List.cons.injEq] at h
      simp only [FirstPrep, h.1]
      split_ifs
      · exact Iff.rfl
      · exact ih h.2

/-- **The conversion along walks keeps a qubit prepared first**, if every walk through it comes
after a location acting on it. -/
theorem firstPrep_rawProg (path : Q → Q → List Q) {P : List (L × Op Q)} {s : Q}
    (hP : FirstPrep P s)
    (hw : ∀ A x B, P = A ++ x :: B → ∀ a b h, x.2 = .cnot a b h → s ∈ path a b →
      ∃ y ∈ A, s ∈ y.2.supp) : FirstPrep (rawProg path P) s := by
  induction P with
  | nil => trivial
  | cons x P ih =>
    rw [rawProg_cons]
    obtain ⟨l, op⟩ := x
    have htl : s ∉ op.supp → FirstPrep (rawProg path P) s := fun hs =>
      ih ((firstPrep_cons_of_notMem hs).mp hP) fun A y B hPe a b h hy hsp => by
        obtain ⟨z, hz, hzs⟩ := hw ((l, op) :: A) y B (by rw [hPe]; rfl) a b h hy hsp
        rcases List.mem_cons.mp hz with rfl | hz
        · exact absurd hzs hs
        · exact ⟨z, hz, hzs⟩
    cases op with
    | cnot a b h =>
      have hs : s ∉ (Op.cnot a b h).supp := fun hs => by
        simp [FirstPrep, hs] at hP
      have hsp : s ∉ path a b := fun hsp => by
        obtain ⟨z, hz, -⟩ := hw [] (l, .cnot a b h) P rfl a b h rfl hsp
        simp at hz
      refine firstPrep_append_of_notMem (fun z hz hzs => ?_) (htl hs)
      have := mem_supp_routed (mem_labB hz).2.1 s hzs
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hs this
      tauto
    | _ q =>
      simp only [blockOf, labB_cons, labB_nil, List.singleton_append]
      by_cases hs : s = q
      · subst hs
        simp [FirstPrep, Op.supp] at hP ⊢
      · have hs' : s ∉ [q] := by simpa using hs
        rw [firstPrep_cons_of_notMem hs']
        exact htl hs'

/-- **A qubit prepared first in the converted program**, read on the program before labelling. -/
theorem firstPrep_lineConv {Out : Type} {M : ℕ} (D : Circuit Out) (e : D.Q ≃ Fin M) (s : D.Q) :
    FirstPrep (lineConv D e).prog s ↔ FirstPrep (rawProg (LineBitTower.linePath e) D.prog) s :=
  firstPrep_congr_snd (by simp [lineConv, conv, List.map_pmap, List.pmap_eq_map]) s

end Conv

section Before

/-- **An element of a list without repetitions before another**: if the list is `A ++ x :: B`
and also `U ++ V` with `y ∈ U` and `x ∈ V`, then `y ∈ A`. -/
theorem mem_of_append_eq_append {α : Type} {A B U V : List α} {x y : α} (hL : (U ++ V).Nodup)
    (h : A ++ x :: B = U ++ V) (hy : y ∈ U) (hx : x ∈ V) : y ∈ A := by
  rcases List.append_eq_append_iff.mp h with ⟨as, hU, hB⟩ | ⟨bs, hA, -⟩
  · rcases as with _ | ⟨z, as⟩
    · rwa [hU, List.append_nil] at hy
    · simp only [List.cons_append, List.cons.injEq] at hB
      have hxU : x ∈ U := by rw [hU, hB.1]; simp
      exact absurd hx (List.disjoint_of_nodup_append hL hxU)
  · rw [hA]
    exact List.mem_append_left _ hy

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

omit [DecidableEq L] in
/-- **A qubit prepared first and used again** is acted on by an earlier location. -/
theorem exists_first_of_firstPrep {q : Q} (hq : FirstPrep P q) {x₀ : L × Op Q} (hx₀ : x₀ ∈ P)
    (hq₀ : q ∈ x₀.2.supp) (hne : x₀.2 ≠ .prep q) :
    ∃ Pre x₁ Mid, P = Pre ++ x₁ :: Mid ∧ q ∈ x₁.2.supp ∧ x₀ ∈ Mid := by
  induction P with
  | nil => simp at hx₀
  | cons z P ih =>
    by_cases hz : q ∈ z.2.supp
    · refine ⟨[], z, P, rfl, hz, ?_⟩
      rcases List.mem_cons.mp hx₀ with rfl | h
      · simp only [FirstPrep, hz, ↓reduceIte] at hq
        exact absurd hq hne
      · exact h
    · rw [firstPrep_cons_of_notMem hz] at hq
      have hx : x₀ ∈ P := by
        rcases List.mem_cons.mp hx₀ with rfl | h
        · exact absurd hq₀ hz
        · exact h
      obtain ⟨Pre, x₁, Mid, rfl, h1, h2⟩ := ih hq hx
      exact ⟨z :: Pre, x₁, Mid, rfl, h1, h2⟩

omit [DecidableEq L] in
/-- A qubit acted on by a program has a first use in it. -/
theorem isSome_firstUse {Mid : List (L × Op Q)} {x₀ : L × Op Q} (hx₀ : x₀ ∈ Mid) {q : Q}
    (hq : q ∈ x₀.2.supp) : (BitTower.firstUse (skel Mid) q).isSome := by
  induction Mid with
  | nil => simp at hx₀
  | cons z Mid ih =>
    rw [skel_cons, BitTower.firstUse_cons, Op.supp_toBit]
    split_ifs with h
    · rfl
    · rcases List.mem_cons.mp hx₀ with rfl | h'
      · exact absurd hq h
      · exact ih h'

/-- **A qubit used again makes a link** from the location acting on it. -/
theorem isLink_of_mem (hP : (P.map Prod.fst).Nodup) {Pre Mid : List (L × Op Q)}
    {x₁ x₀ : L × Op Q} (h : P = Pre ++ x₁ :: Mid) {q : Q} (hq₁ : q ∈ x₁.2.supp)
    (hx₀ : x₀ ∈ Mid) (hq₀ : q ∈ x₀.2.supp) : BitTower.IsLink (skel P) (x₁.1, q) := by
  have hl : x₁.1 ∉ (skel Pre).map Prod.fst := by
    rw [map_fst_skel]
    intro hm
    rw [h, List.map_append, List.map_cons] at hP
    exact List.disjoint_of_nodup_append hP hm List.mem_cons_self
  have hs : skel P = skel Pre ++ (x₁.1, x₁.2.toBit) :: skel Mid := by
    rw [h, skel_append, skel_cons]
  refine ⟨?_, ?_⟩
  · change q ∈ BitTower.outs (skel P) x₁.1
    rw [hs, BitTower.outs_append _ hl, Op.supp_toBit]
    exact hq₁
  · change (BitTower.nextUse (skel P) x₁.1 q).isSome = true
    rw [hs, BitTower.nextUse_append _ hl]
    exact isSome_firstUse hx₀ hq₀

/-- **The EC gadget of a link lies in the block of its location.** -/
theorem mem_ecsOf_of_mem_ecProg {l : L} {qs : List Q} {k : Lnk P} (hk : k.val.1 = l)
    (hq : k.val.2 ∈ qs) {y : Site P × Op (BQ P)} (hy : y ∈ BS5Tower.ecProg P k) :
    y ∈ BS5Tower.ecsOf P l qs := by
  obtain ⟨⟨l', q⟩, hkl⟩ := k
  simp only at hk hq
  subst hk
  exact List.mem_flatMap.mpr ⟨q, hq, by rw [dite_eq_left hkl]; exact hy⟩

/-- **A transversal gadget acts on the data site of every qubit of its location.** -/
theorem mem_supp_gC_gad {op : Op Q} {q : Q} (hq : q ∈ op.supp) (l : L) (p : Pos) :
    ((q, (idx p).succ) : Q × Fin 26) ∈ (gC P (gs P l p, BS5Tower.gadOp P op p)).2.supp := by
  have : (Sum.inl (q, p) : BQ P) ∈ (BS5Tower.gadOp P op p).supp := by
    cases op <;> simp_all [BS5Tower.gadOp, Op.supp]
  exact mem_supp_cmap (σB P) this

/-- **The EC gadget of a link acts on the ancilla site of its block.** -/
theorem exists_mem_ecProg_anc (k : Lnk P) :
    ∃ y ∈ (BS5Tower.ecProg P k).map (gC P), ((k.val.2, 0) : Q × Fin 26) ∈ y.2.supp := by
  obtain ⟨z, hz, hz1⟩ := List.mem_map.mp
    (mem_ecOpsL (((0 : Fin 9), false, (0 : Fin 4), (0 : Fin 5)), (0 : Fin 4)))
  have hz2 := eq_chkOp_of_mem_ecOpsL hz
  rw [hz1] at hz2
  refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem hz), ?_⟩
  simp [hz2, chkOp, Op.map, ιE, cmap, σB, Op.supp]

/-- **The compact `FT(C)` around the block of a location**: the blocks before it, its gadget, the
EC gadgets of its links and the blocks after it. -/
theorem ftProg_map_eq {Pre Post : List (L × Op Q)} {x₀ : L × Op Q} (h : P = Pre ++ x₀ :: Post) :
    (BS5Tower.ftProg P).map (gC P) = (Pre.flatMap (blockProg P)).map (gC P) ++
      ((BS5Tower.gadProg P x₀.1 x₀.2).map (gC P) ++
        ((BS5Tower.ecsOf P x₀.1 x₀.2.supp).map (gC P) ++
          (Post.flatMap (blockProg P)).map (gC P))) := by
  have e1 : BS5Tower.ftProg P = (Pre ++ x₀ :: Post).flatMap (blockProg P) :=
    congrArg (fun P' => P'.flatMap (blockProg P)) h
  rw [e1, List.flatMap_append, List.flatMap_cons, blockProg]
  simp only [List.map_append, List.append_assoc]

/-- The locations of the compact `FT(C)` are pairwise distinct. -/
theorem nodup_ftProg_map (hP : (P.map Prod.fst).Nodup) :
    ((BS5Tower.ftProg P).map (gC P)).Nodup := by
  refine List.Nodup.of_map Prod.fst ?_
  rw [List.map_map]
  exact nodup_ftProg hP

/-- **A block before a later block** of the compact `FT(C)`. -/
theorem mem_of_before_block (hP : (P.map Prod.fst).Nodup) {Pre Mid : List (L × Op Q)}
    {x₁ x₀ : L × Op Q} (h : P = Pre ++ x₁ :: Mid) (hx₀ : x₀ ∈ Mid)
    {y x : Site P × Op (Q × Fin 26)}
    (hy : y ∈ (BS5Tower.gadProg P x₁.1 x₁.2).map (gC P) ++
      (BS5Tower.ecsOf P x₁.1 x₁.2.supp).map (gC P))
    (hx : x ∈ (BS5Tower.gadProg P x₀.1 x₀.2).map (gC P) ++
      (BS5Tower.ecsOf P x₀.1 x₀.2.supp).map (gC P))
    {A B : List (Site P × Op (Q × Fin 26))}
    (hD : (BS5Tower.ftProg P).map (gC P) = A ++ x :: B) : y ∈ A := by
  have e := ftProg_map_eq h
  rw [← List.append_assoc, ← List.append_assoc] at e
  refine mem_of_append_eq_append (e ▸ nodup_ftProg_map hP) (hD.symm.trans e) ?_ ?_
  · rw [List.append_assoc]
    exact List.mem_append_right _ hy
  · rw [← List.map_append] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨x₀, hx₀, hx'⟩)

/-- **The gadget of a location before the EC gadgets of its links** in the compact `FT(C)`. -/
theorem mem_of_gad_before_ecs (hP : (P.map Prod.fst).Nodup) {x₀ : L × Op Q} (hx₀ : x₀ ∈ P)
    {y x : Site P × Op (Q × Fin 26)} (hy : y ∈ (BS5Tower.gadProg P x₀.1 x₀.2).map (gC P))
    (hx : x ∈ (BS5Tower.ecsOf P x₀.1 x₀.2.supp).map (gC P))
    {A B : List (Site P × Op (Q × Fin 26))}
    (hD : (BS5Tower.ftProg P).map (gC P) = A ++ x :: B) : y ∈ A := by
  obtain ⟨Pre, Post, h⟩ := List.append_of_mem hx₀
  have e := ftProg_map_eq h
  rw [← List.append_assoc] at e
  refine mem_of_append_eq_append (e ▸ nodup_ftProg_map hP) (hD.symm.trans e)
    (List.mem_append_right _ hy) (List.mem_append_left _ hx)

/-- **Every site of a block is acted on before a later location on the block**: if the first
location of `C` on `q` is a preparation, every site of the block of `q` is acted on before the
gadget of a later location `x₀` on `q` and before the EC gadgets of its links. -/
theorem exists_before_of_firstPrep (hP : (P.map Prod.fst).Nodup) {q : Q} (hq : FirstPrep P q)
    {x₀ : L × Op Q} (hx₀ : x₀ ∈ P) (hq₀ : q ∈ x₀.2.supp) (hne : x₀.2 ≠ .prep q)
    {x : Site P × Op (Q × Fin 26)}
    (hx : x ∈ (BS5Tower.gadProg P x₀.1 x₀.2).map (gC P) ++
      (BS5Tower.ecsOf P x₀.1 x₀.2.supp).map (gC P))
    {A B : List (Site P × Op (Q × Fin 26))}
    (hD : (BS5Tower.ftProg P).map (gC P) = A ++ x :: B) (i : Fin 26) :
    ∃ y ∈ A, ((q, i) : Q × Fin 26) ∈ y.2.supp := by
  obtain ⟨Pre, x₁, Mid, h, hq₁, hx₀'⟩ := exists_first_of_firstPrep hq hx₀ hq₀ hne
  have key : ∀ y ∈ (BS5Tower.gadProg P x₁.1 x₁.2).map (gC P) ++
      (BS5Tower.ecsOf P x₁.1 x₁.2.supp).map (gC P), y ∈ A :=
    fun y hy => mem_of_before_block hP h hx₀' hy hx hD
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · obtain ⟨y, hy, hys⟩ :=
      exists_mem_ecProg_anc (⟨(x₁.1, q), isLink_of_mem hP h hq₁ hx₀' hq₀⟩ : Lnk P)
    refine ⟨y, key y (List.mem_append_right _ ?_), hys⟩
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (mem_ecsOf_of_mem_ecProg rfl hq₁ hy')
  · have hj : idx (idx.symm j) = j := idx.apply_symm_apply j
    refine ⟨gC P (gs P x₁.1 (idx.symm j), BS5Tower.gadOp P x₁.2 (idx.symm j)),
      key _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_map.mpr ⟨_, mem_posList _, rfl⟩))), ?_⟩
    have := mem_supp_gC_gad (P := P) hq₁ x₁.1 (idx.symm j)
    rwa [hj] at this

/-- **The data sites of a block are acted on before the EC gadgets of a link**: the gadget of
the location of the link acts on every data site of the block. -/
theorem exists_gad_before_ecs (hP : (P.map Prod.fst).Nodup) {x₀ : L × Op Q} (hx₀ : x₀ ∈ P)
    {q : Q} (hq₀ : q ∈ x₀.2.supp) {x : Site P × Op (Q × Fin 26)}
    (hx : x ∈ (BS5Tower.ecsOf P x₀.1 x₀.2.supp).map (gC P))
    {A B : List (Site P × Op (Q × Fin 26))}
    (hD : (BS5Tower.ftProg P).map (gC P) = A ++ x :: B) (j : Fin 25) :
    ∃ y ∈ A, ((q, j.succ) : Q × Fin 26) ∈ y.2.supp := by
  have hj : idx (idx.symm j) = j := idx.apply_symm_apply j
  refine ⟨gC P (gs P x₀.1 (idx.symm j), BS5Tower.gadOp P x₀.2 (idx.symm j)),
    mem_of_gad_before_ecs hP hx₀
      (List.mem_map_of_mem (List.mem_map.mpr ⟨_, mem_posList _, rfl⟩)) hx hD, ?_⟩
  have := mem_supp_gC_gad (P := P) hq₀ x₀.1 (idx.symm j)
  rwa [hj] at this

end Before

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

/-- **One level of the line tower prepares its sites first.** If the first location on every
qubit of `C` is a preparation and the `CNOT`s of `C` act on neighbours of the line, the first
location on every site of the line conversion of the compact `FT(C)` is a preparation: the SWAP
gates of a walk cross only sites of the blocks of the gate, which are prepared earlier. -/
theorem firstPrep_step (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (hC : ∀ q, FirstPrep C.prog q) (s : (lineConv (ftC false C) (e26 e)).Q) :
    FirstPrep (lineConv (ftC false C) (e26 e)).prog s := by
  refine (firstPrep_lineConv (ftC false C) (e26 e) s).mpr ?_
  refine firstPrep_rawProg _ (firstPrep_ftC false C hC s) fun A x B hD a b h hx hs => ?_
  change (BS5Tower.ftProg C.prog).map (gC C.prog) = A ++ x :: B at hD
  obtain ⟨q, i⟩ := s
  have hxm : x ∈ (BS5Tower.ftProg C.prog).map (gC C.prog) := by
    rw [hD]
    exact List.mem_append_right _ List.mem_cons_self
  have hi := i.isLt
  rcases cnot_cases hxm hx with ⟨x₀, hx₀, a₀, b₀, hab, p, hop, rfl, rfl, rfl⟩ |
    ⟨x₀, hx₀, k, hk1, hk2, y, hy, pp, rfl, rfl, rfl⟩ <;>
  have hm := LineBitTower.mem_linePath (e := e26 e) h hs <;>
  rw [val_e26, val_e26, val_e26] at hm
  · have hadj := hNN x₀ hx₀ a₀ b₀ hab hop
    unfold Geometry.LineAdj at hadj
    simp only [Fin.val_succ] at hm
    have hp := (idx p).isLt
    have hq : q ∈ x₀.2.supp := by
      have : (e q : ℕ) = e a₀ ∨ (e q : ℕ) = e b₀ := by omega
      rw [hop]
      rcases this with h' | h' <;> simp [Op.supp, e.injective (Fin.ext h')]
    exact exists_before_of_firstPrep C.nodup (hC q) hx₀ hq (by rw [hop]; simp)
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map.mpr ⟨p, mem_posList p, rfl⟩)))
      hD i
  · simp only [Fin.val_succ, Fin.val_zero] at hm
    have hpp := (idx pp).isLt
    have hq : q = k.val.2 := fst_eq_of_between e (w := (q, i)) (i := (idx pp) + 1) (j := 0)
      (by simpa using hm.1) (by simpa using hm.2) (by omega) (by omega)
    subst hq
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hm
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    refine exists_gad_before_ecs C.nodup hx₀ hk2 ?_ hD j
    exact List.mem_map_of_mem (mem_ecsOf_of_mem_ecProg hk1 hk2 (List.mem_map_of_mem hy))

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
