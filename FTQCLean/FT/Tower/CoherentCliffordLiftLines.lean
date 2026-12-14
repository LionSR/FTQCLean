/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftWalk
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The lifting step of Lemma 15.7: the choice of lines, and Theorem 15.5 for Clifford circuits

`FTQCLean.FT.Tower.CoherentCliffordLiftWalk` lifts the binary symplectic paths of a Clifford
circuit `D` to `FT(D')` given an admissible choice of lines (`QCoh.LineOK`). This file shows that
such a choice exists whenever the bad locations of two fault paths `Φ`, `Φ'` lie in `Ψ`, which
proves the binary lifting step `QCoh.LiftSymp` for every Clifford circuit whose locations act on
prepared qubits, hence Theorem 15.5 as a statistical distance for every such Clifford circuit.

## The counting (global counting for blocked EC gadgets)

A good exRec (Procedure 14.1, Definition 14.4 with `t = 1`) holds at most one fault of `Φ` and
one of `Φ'`, so at most two faulty locations `X l` (`QCoh.card_X_le`). An EC gadget whose
ancilla meets `Φ ∪ Φ'` is *blocked*: it cannot inject a change of line, so both its ends must use
the same line; it spends one faulty location of each of the two exRecs it belongs to. Join the
good locations by their blocked EC gadgets (a graph). In a connected component with `n` locations
and at least `n - 1` blocked EC gadgets (Mathlib's `Connected.card_vert_le_card_edgeSet_add_one`),
the blocked gadgets spend `2 (n - 1)` of the at most `2 n` faulty locations (each twice), so at
most two faulty locations with a position remain (`QCoh.card_comp_le_two`): one line of the Fano
plane avoids them (`QCoh.exists_line_avoid_two`) and serves the whole component.

## Main statements

* `QCoh.exists_line_choice`: the abstract choice of lines, from the counting.
* `QCoh.exists_lineOK` (**an admissible choice of lines exists**).
* `QCoh.liftSymp_of_prepFirstH` (**the binary lifting step of Lemma 15.7**) and
  `QCoh.liftSymp_towerS`: `QCoh.LiftSymp` for every Clifford circuit acting on prepared qubits and
  for every level of its tower.
* `QCoh.exists_level_statDist_le_clifford` (**Theorem 15.5 as a statistical distance for every
  Clifford circuit**, unconditionally): below the threshold `1 / 10484640` on the coherent noise
  strength, the outcome distribution of a high enough level of the tower is `ε`-close to the
  ideal one in statistical distance, for isometric bath-independent noise.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7), Section 14.4 (Procedure 14.1, Definition 14.4).
-/

open Finset

namespace QCoh

open CSSTower HTower STower SimpleGraph

/-! ### A line avoiding two positions -/

/-- **A line of the Fano plane avoids any two positions.** -/
theorem exists_line_avoid_two : ∀ s : Finset (Fin 7), s.card ≤ 2 →
    ∃ k : Fin 7, ∀ i ∈ s, line k i = false := by
  decide +kernel

/-! ### The counting in a component -/

section Count

open Classical in
/-- **At most two positional faulty locations in a component of blocked EC gadgets**: in a graph
of good locations joined by edges each witnessed by a faulty location shared by its two ends
(distinct edges by distinct witnesses), with at most two faulty locations per good location, the
constraint locations of a connected component (faulty, but no witness) number at most two. -/
theorem card_comp_le_two {V S : Type} [Fintype V] (G : SimpleGraph V) (good : V → Prop)
    (hG : ∀ u v, G.Adj u v → good u ∧ good v) (X con : V → Finset S)
    (hX : ∀ v, good v → (X v).card ≤ 2) (hcon : ∀ v, good v → con v ⊆ X v)
    (wit : S → V → V → Prop) (hw1 : ∀ u v, G.Adj u v → ∃ s, wit s u v)
    (hw2 : ∀ s u v u' v', wit s u v → wit s u' v' → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u'))
    (hw3 : ∀ s u v, wit s u v → s ∈ X u ∧ s ∈ X v) (hw4 : ∀ s u v w, wit s u v → s ∉ con w)
    (c : G.ConnectedComponent) :
    ((univ.filter fun v => good v ∧ G.connectedComponentMk v = c).biUnion con).card ≤ 2 := by
  set Pos := (univ.filter fun v => good v ∧ G.connectedComponentMk v = c).biUnion con
  by_cases hall : ∀ v, G.connectedComponentMk v = c → good v
  swap
  · -- a component with a bad location is that location alone
    push Not at hall
    obtain ⟨v, hv, hnv⟩ := hall
    have : Pos = ∅ := by
      refine eq_empty_of_forall_notMem fun s hs => ?_
      obtain ⟨u, hu, -⟩ := mem_biUnion.mp hs
      obtain ⟨hgu, hcu⟩ := (mem_filter.mp hu).2
      have hr : G.Reachable v u := ConnectedComponent.exact (hv.trans hcu.symm)
      obtain ⟨p⟩ := hr
      cases p with
      | nil => exact hnv hgu
      | cons h _ => exact hnv (hG _ _ h).1
    simp [this]
  -- every location of the component is good
  set K := univ.filter fun v => G.connectedComponentMk v = c
  set T := c.toSimpleGraph
  have hT : T.Connected := c.connected_toSimpleGraph
  have hcard := hT.card_vert_le_card_edgeSet_add_one
  have hKc : Nat.card c = K.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  have hdart : Fintype.card T.Dart = 2 * Nat.card T.edgeSet := by
    rw [SimpleGraph.dart_card_eq_twice_card_edges, Nat.card_eq_fintype_card,
      SimpleGraph.edgeFinset_card]
  -- the injection of the constraint locations and the darts into the faulty locations
  have hsum : (K.sigma X).card ≤ 2 * K.card := by
    rw [card_sigma]
    calc ∑ v ∈ K, (X v).card ≤ ∑ _v ∈ K, 2 :=
          sum_le_sum fun v hv => hX v (hall v (mem_filter.mp hv).2)
      _ = 2 * K.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hvs : ∀ s ∈ Pos, ∃ v, good v ∧ G.connectedComponentMk v = c ∧ s ∈ con v := fun s hs => by
    obtain ⟨v, hv, hs⟩ := mem_biUnion.mp hs
    exact ⟨v, (mem_filter.mp hv).2.1, (mem_filter.mp hv).2.2, hs⟩
  let vs : Pos → V := fun s => (hvs s.val s.property).choose
  have hadj : ∀ d : T.Dart, G.Adj d.fst.val d.snd.val := fun d => d.adj
  let ws : T.Dart → S := fun d => (hw1 _ _ (hadj d)).choose
  have hws : ∀ d, wit (ws d) d.fst.val d.snd.val := fun d => (hw1 _ _ (hadj d)).choose_spec
  let f : Pos ⊕ T.Dart → (Σ _v : V, S) := fun x => match x with
    | Sum.inl s => ⟨vs s, s.val⟩
    | Sum.inr d => ⟨d.fst.val, ws d⟩
  have hf : Function.Injective f := by
    rintro (s | d) (s' | d') h
    · simp only [f, Sigma.mk.injEq] at h
      exact congrArg Sum.inl (Subtype.ext (eq_of_heq h.2))
    · simp only [f, Sigma.mk.injEq] at h
      exact absurd (eq_of_heq h.2 ▸ (hvs s.val s.property).choose_spec.2.2)
        (hw4 _ _ _ (vs s) (hws d'))
    · simp only [f, Sigma.mk.injEq] at h
      exact absurd (eq_of_heq h.2 ▸ (hvs s'.val s'.property).choose_spec.2.2)
        (hw4 _ _ _ (vs s') (hws d))
    · simp only [f, Sigma.mk.injEq] at h
      have e := eq_of_heq h.2
      rcases hw2 _ _ _ _ _ (hws d) (e ▸ hws d') with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · congr 1
        exact SimpleGraph.Dart.ext _ _ (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      · exact absurd (h.1.trans h2.symm) (G.ne_of_adj (hadj d))
  have hfr : ∀ x, f x ∈ K.sigma X := fun x => by
    rcases x with s | d
    · obtain ⟨hg, hc, hs⟩ := (hvs s.val s.property).choose_spec
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hc⟩, hcon _ hg hs⟩
    · refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (hw3 _ _ _ (hws d)).1⟩
      exact (ConnectedComponent.mem_supp_iff c _).mp d.fst.property
  have hinj : Fintype.card (Pos ⊕ T.Dart) ≤ (K.sigma X).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun x => ⟨f x, hfr x⟩) fun x y h =>
      hf (congrArg Subtype.val h)
  rw [Fintype.card_sum, Fintype.card_coe, hdart] at hinj
  omega

open Classical in
/-- **The choice of lines**: one line per connected component of the graph of blocked EC
gadgets, avoiding the positions of all its constraint locations. -/
theorem exists_line_choice {V S : Type} [Finite V] (G : SimpleGraph V) (good : V → Prop)
    (hG : ∀ u v, G.Adj u v → good u ∧ good v) (X con : V → Finset S)
    (hX : ∀ v, good v → (X v).card ≤ 2) (hcon : ∀ v, good v → con v ⊆ X v)
    (wit : S → V → V → Prop) (hw1 : ∀ u v, G.Adj u v → ∃ s, wit s u v)
    (hw2 : ∀ s u v u' v', wit s u v → wit s u' v' → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u'))
    (hw3 : ∀ s u v, wit s u v → s ∈ X u ∧ s ∈ X v) (hw4 : ∀ s u v w, wit s u v → s ∉ con w)
    (pos : S → Fin 7) :
    ∃ ln : V → Fin 7, (∀ v, good v → ∀ s ∈ con v, line (ln v) (pos s) = false) ∧
      ∀ u v, G.Adj u v → ln u = ln v := by
  have := Fintype.ofFinite V
  have hk : ∀ c : G.ConnectedComponent, ∃ k : Fin 7,
      ∀ i ∈ ((univ.filter fun v => good v ∧ G.connectedComponentMk v = c).biUnion con).image pos,
        line k i = false := fun c =>
    exists_line_avoid_two _ ((card_image_le).trans
      (card_comp_le_two G good hG X con hX hcon wit hw1 hw2 hw3 hw4 c))
  refine ⟨fun v => (hk (G.connectedComponentMk v)).choose, fun v hv s hs => ?_, fun u v h => ?_⟩
  · refine (hk (G.connectedComponentMk v)).choose_spec _ (mem_image_of_mem _ ?_)
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv, rfl⟩, hs⟩
  · simp only [ConnectedComponent.connectedComponentMk_eq_of_adj h]

end Count

/-! ### The exRecs of `FT(D')` -/

section ExRec

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}

/-- The sites of the exRec of `l` counted by the choice of lines: its gadget, its leading EC
gadgets, and its trailing EC gadgets whose consumer is outside `Ψ`. -/
def InY (Ψ : Finset L) (l : L) : Site P → Prop
  | Sum.inr ⟨l', _⟩ => l' = l
  | Sum.inl (k, _) => k.cons = l ∨ (k.val.1 = l ∧ k.cons ∉ Ψ)

/-- The constraint sites of `l`: the sites of its gadget with a position, and the transversal
sites of the EC gadgets of its links whose other end is outside `Ψ`. -/
def IsCon (Ψ : Finset L) (l : L) : Site P → Prop
  | Sum.inr ⟨l', g⟩ => l' = l ∧ (hpos g).isSome
  | Sum.inl (k, (_, Sum.inr _)) => (k.val.1 = l ∧ k.cons ∉ Ψ) ∨ (k.cons = l ∧ k.val.1 ∉ Ψ)
  | Sum.inl (_, (_, Sum.inl _)) => False

/-- The position of a site of a gadget or EC gadget (`0` if it has none). -/
def spos : Site P → Fin 7
  | Sum.inr ⟨_, g⟩ => (hpos g).getD 0
  | Sum.inl (_, (_, Sum.inr (_, i))) => i
  | Sum.inl (_, (_, Sum.inl _)) => 0

omit [Fintype L] in
theorem ne_cons (hP : (P.map Prod.fst).Nodup) (k : Lnk P) : k.val.1 ≠ k.cons := fun e => by
  have := BitTower.lpos_lt_of_nextUse (P := skel P) (by rwa [map_fst_skel]) k.nextUse_eq
  rw [e] at this
  exact lt_irrefl _ this

open Classical in
/-- **A good exRec has at most two faulty sites of `Φ ∪ Φ'`** among those counted. -/
theorem card_X_le (hP : (P.map Prod.fst).Nodup) {Ψ : Finset L} {Φ Φ' : Finset (Site P)}
    (hΨ : badX hP Φ ∪ badX hP Φ' ⊆ Ψ) {l : L} (hl : l ∉ Ψ) :
    ((Φ ∪ Φ').filter (InY Ψ l)).card ≤ 2 := by
  have hb : l ∉ badX hP Φ := fun h => hl (hΨ (mem_union_left _ h))
  have hb' : l ∉ badX hP Φ' := fun h => hl (hΨ (mem_union_right _ h))
  have hin : ∀ {Φ₀ : Finset (Site P)}, badX hP Φ₀ ⊆ Ψ → ∀ s, InY Ψ l s → InX hP Φ₀ l s :=
    fun {Φ₀} h0 s hs => by
      rcases s with ⟨k, a⟩ | ⟨l', g⟩
      · rcases hs with hs | ⟨h1, h2⟩
        · exact inX_lead hs a
        · exact inX_trail h1 (fun h => h2 (h0 h)) a
      · change l' = l at hs
        subst hs
        exact inX_gad l' g
  have hsub : (Φ ∪ Φ').filter (InY Ψ l) ⊆ (wir hP).faultsIn Φ l ((wir hP).cutOf 1 Φ l) ∪
      (wir hP).faultsIn Φ' l ((wir hP).cutOf 1 Φ' l) := fun s hs => by
    obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
    rcases mem_union.mp hs1 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨h,
        hin (fun x hx => hΨ (mem_union_left _ hx)) s hs2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,
        hin (fun x hx => hΨ (mem_union_right _ hx)) s hs2⟩)
  have h1 := (wir hP).card_faultsIn_le_of_notMem_bad hb
  have h2 := (wir hP).card_faultsIn_le_of_notMem_bad hb'
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

end ExRec

/-! ### An admissible choice of lines -/

section Choice

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}

open Classical in
/-- **An admissible choice of lines exists** whenever the bad locations of the two fault paths
lie in `Ψ` (the global counting for blocked EC gadgets). -/
theorem exists_lineOK (hP : (P.map Prod.fst).Nodup) (Ψ : Finset L) (Φ Φ' : Finset (Site P))
    (hΨ : badX hP Φ ∪ badX hP Φ' ⊆ Ψ) : ∃ ln : L → Fin 7, LineOK P (Φ ∪ Φ') Ψ ln := by
  set A := Φ ∪ Φ'
  let X : L → Finset (Site P) := fun l => A.filter (InY Ψ l)
  let con : L → Finset (Site P) := fun l => A.filter (IsCon Ψ l)
  let wit : Site P → L → L → Prop := fun s u v => ∃ (k : Lnk P) (b : Bool) (q : PLoc),
    s = es P k b (Sum.inl q) ∧ s ∈ A ∧ ((k.val.1 = u ∧ k.cons = v) ∨ (k.val.1 = v ∧ k.cons = u)) ∧
      u ∉ Ψ ∧ v ∉ Ψ
  let G : SimpleGraph L := {
    Adj := fun u v => u ≠ v ∧ ∃ s, wit s u v
    symm := ⟨fun u v ⟨h, s, k, b, q, h1, h2, h3, h4, h5⟩ =>
      ⟨Ne.symm h, s, k, b, q, h1, h2, h3.symm, h5, h4⟩⟩
    loopless := ⟨fun u h => h.1 rfl⟩ }
  have hX : ∀ l, l ∉ Ψ → (X l).card ≤ 2 := fun l hl => card_X_le hP hΨ hl
  have hcon : ∀ l, l ∉ Ψ → con l ⊆ X l := fun l hl s hs => by
    obtain ⟨hA, hc⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨hA, ?_⟩
    rcases s with ⟨k, b, q | ⟨b', i⟩⟩ | ⟨l', g⟩
    · exact hc.elim
    · rcases hc with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl h1
    · exact hc.1
  obtain ⟨ln, hln, hadj⟩ := exists_line_choice G (fun l => l ∉ Ψ)
    (fun u v ⟨_, s, k, b, q, h1, h2, h3, h4, h5⟩ => ⟨h4, h5⟩) X con hX hcon wit
    (fun u v h => h.2)
    (fun s u v u' v' ⟨k, b, q, h1, _, h3, _⟩ ⟨k', b', q', h1', _, h3', _⟩ => by
      have e := (DagExRec.Site.ec_injective2 (h1.symm.trans h1')).1
      subst e
      rcases h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h3' with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Or.inl ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · exact Or.inr ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · exact Or.inr ⟨a2.symm.trans b2, a1.symm.trans b1⟩
      · exact Or.inl ⟨a2.symm.trans b2, a1.symm.trans b1⟩)
    (fun s u v ⟨k, b, q, h1, h2, h3, h4, h5⟩ => by
      subst h1
      refine ⟨mem_filter.mpr ⟨h2, ?_⟩, mem_filter.mpr ⟨h2, ?_⟩⟩
      · rcases h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inr ⟨a1, a2 ▸ h5⟩
        · exact Or.inl a2
      · rcases h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact Or.inl a2
        · exact Or.inr ⟨a1, a2 ▸ h4⟩)
    (fun s u v w ⟨k, b, q, h1, _⟩ hs => by
      subst h1
      exact (mem_filter.mp hs).2)
    spos
  refine ⟨ln, ⟨fun l hl g i hg hA => ?_, fun l hl => ?_, fun k h1 h2 b b' i hA => ?_,
    fun k h1 h2 ⟨b, q, hA⟩ => ?_⟩⟩
  · have := hln l hl (gs P l g) (mem_filter.mpr ⟨hA, rfl, by rw [hg]; rfl⟩)
    simpa [spos, gs, DagExRec.Site.gad, hg] using this
  · -- one of the three encoders of the gadget avoids `A`
    by_contra hc
    push Not at hc
    choose j hj using hc
    let f : Fin 3 → Site P := fun c => gs P l (Sum.inl (Sum.inl (c, Sum.inr (j c))))
    have hf : Function.Injective f := fun c c' e => by
      have := DagExRec.Site.gad_injective (Lk := Lnk P) (Le := Bool × HLoc)
        (Lg := fun _ : L => HLoc) l e
      simp only [Sum.inl.injEq, Prod.mk.injEq] at this
      exact this.1
    have hsub : univ.image f ⊆ X l := fun s hs => by
      obtain ⟨c, -, rfl⟩ := mem_image.mp hs
      exact mem_filter.mpr ⟨hj c, rfl⟩
    have := (card_le_card hsub).trans (hX l hl)
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin] at this
    omega
  · have e1 := hln k.val.1 h1 (es P k b (Sum.inr (b', i)))
      (mem_filter.mpr ⟨hA, Or.inl ⟨rfl, h2⟩⟩)
    have e2 := hln k.cons h2 (es P k b (Sum.inr (b', i)))
      (mem_filter.mpr ⟨hA, Or.inr ⟨rfl, h1⟩⟩)
    exact ⟨e1, e2⟩
  · exact hadj _ _ ⟨ne_cons hP k, _, k, b, q, rfl, hA, Or.inl ⟨rfl, rfl⟩, h1, h2⟩

end Choice

/-! ### The lifting step and Theorem 15.5 -/

section Final

variable {Out : Type}

/-- **The binary lifting step of Lemma 15.7** for every Clifford circuit whose locations act on
prepared qubits. -/
theorem liftSymp_of_prepFirstH (D : STower.Circuit Out) (hD : PrepFirstH D.gates ∅ D.prog) :
    LiftSymp D := by
  intro Ψ z₀ w F hpath Φ Φ' hΨ
  obtain ⟨ln, hok⟩ := exists_lineOK D.fixC.nodup Ψ Φ Φ' hΨ
  exact lift_of_lineOK D hD Ψ z₀ w F hpath (Φ ∪ Φ') ln hok

/-- **The binary lifting step holds at every level of the tower.** -/
theorem liftSymp_towerS (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (k : ℕ) :
    LiftSymp (towerS C k) :=
  liftSymp_of_prepFirstH _ (prepFirstH_towerS C hC k)

/-- **Theorem 15.5 as a statistical distance, the threshold, for every Clifford circuit**
(unconditionally): for a Clifford circuit `C` whose locations act on prepared qubits and
isometric, bath-independent coherent noise of strength `q₀ < 1 / 10484640`, the outcome
distribution of a high enough level of the tower is within `ε` of the ideal outcome distribution of
`C` in statistical distance. -/
theorem exists_level_statDist_le_clifford {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype Out] [DecidableEq Out] [Nontrivial H]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hlt : q₀ < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → N.BathIndep →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        totalVariationDistance (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ ε :=
  exists_level_statDist_le_of_liftSymp C hC (liftSymp_towerS C hC) hq₀ hlt hε

end Final

end QCoh
