/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.DualEC
import FTQCLean.FT.Threshold.AGP.Grid.Tower

/-!
# The placed simulation with other bases

The gadgets of a preparation and of a measurement in the two bases have the same locations on the
same qubits; they differ in the bases only. So the simulations `FT(C)` (`AGP.Grid.ftProg`) for two
choices `β`, `β'` of the bases of the locations of `C` are one program with two choices of bases:
the bijection `AGP.Grid.recast` of their locations keeps the operations, the places, the kinds and
the exRecs, and a run of one is a run of the other (`AGP.Grid.run_recast`). This describes the
simulation of a circuit whose bases are chosen on earlier outcomes.

A location of `C` is *free* if its basis is chosen: a measurement, or a state that arrives, whose
basis has no meaning. The free locations of the gadget of a free measurement are its measurements,
and the free location of the gadget of a state that arrives is that where the raw state arrives
(`AGP.Grid.frS`).

## Main definitions

* `AGP.Grid.recast`: the locations of `FT(C)` for the bases `β` as those for the bases `β'`.
* `AGP.Grid.freeB`: the bases with the free locations in the other basis.
* `AGP.Grid.frS`: the free locations of the simulation.

## Main statements

* `AGP.Grid.ftProg_recast`, `AGP.Grid.run_recast`.
* `AGP.Grid.basis_recast`: the simulation for the bases `freeB β fr` has the bases of the simulation
  for `β`, with its free locations in the other basis.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, Sections 13.2 and 15.2.2; K. M. Svore, D. P. DiVincenzo and
B. M. Terhal, arXiv:quant-ph/0604090, Section 3.
-/

open Finset

namespace AGP

namespace Grid

variable {Q L : Type}

/-! ### Entries up to the basis -/

/-- An operation with the basis `Z`. -/
def flatO : Op → Op
  | .prepP q => .prep0 q
  | .measX q => .measZ q
  | o => o

/-- An entry of a gadget with the basis `Z`. -/
def flat (e : Ent) : Ent := (flatO e.1, e.2)

theorem place_flatO {X : Type} [DecidableEq X] (o : Op) (ι : ℕ → X) :
    (flatO o).place ι = o.place ι := by
  cases o <;> rfl

theorem place_eq_of_flat {X : Type} [DecidableEq X] {e e' : Ent} (h : flat e = flat e')
    (ι : ℕ → X) : e.1.place ι = e'.1.place ι := by
  rw [← place_flatO e.1, ← place_flatO e'.1, show flatO e.1 = flatO e'.1 from congrArg Prod.fst h]

theorem lkind_eq_of_flat {e e' : Ent} (h : flat e = flat e') : lkind e = lkind e' := by
  have h0 : ∀ e : Ent, lkind (flat e) = lkind e := fun e => by
    obtain ⟨o, r⟩ := e
    cases o <;> rfl
  rw [← h0, h, h0]

instance : DecidableEq (List Ent) :=
  letI : DecidableEq Ent := inferInstance
  inferInstance

theorem flat_check : ∀ tw b b' : Bool,
    (∀ d, (prepG tw b d).map flat = (prepG tw b' d).map flat) ∧
      (measL tw b).map flat = (measL tw b').map flat := by
  decide +kernel

theorem flat_gadE (tw b b' : Bool) (g : Option (Fin 4) × Bool) (op : CSSTower.Op Q) :
    (gadE tw b g op).map flat = (gadE tw b' g op).map flat := by
  cases op with
  | prep q => exact (flat_check tw b b').1 g.1
  | meas q => exact (flat_check tw b b').2
  | _ => rfl

section Recast

variable [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β β' : L → Bool) {g : L → Option (Fin 4) × Bool} {tw : Bool}

omit [DecidableEq Q] in
theorem flat_gadAt (j : L) :
    (gadAt P β g tw j).map flat = (gadAt P β' g tw j).map flat := by
  unfold gadAt
  cases P.lookup j with
  | some op => exact flat_gadE tw _ _ _ _
  | none => rfl

omit [DecidableEq Q] in
theorem length_gadAt_eq (j : L) :
    (gadAt P β g tw j).length = (gadAt P β' g tw j).length := by
  have h := congrArg List.length (flat_gadAt (P := P) (g := g) (tw := tw) β β' j)
  simpa using h

/-- **The locations of the simulation for the bases `β` as those for the bases `β'`.** -/
def recast : Site P β g tw ≃ Site P β' g tw :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun j => finCongr (length_gadAt_eq β β' j))

@[simp]
theorem recast_ec (k : CSSTower.Lnk P) (e : Fin (ecL tw).length) :
    recast (g := g) β β' (DagExRec.Site.ec k e) = DagExRec.Site.ec k e := rfl

@[simp]
theorem recast_gad (j : L) (i : Fin (gadAt P β g tw j).length) :
    recast β β' (DagExRec.Site.gad j i) =
      DagExRec.Site.gad j (i.cast (length_gadAt_eq β β' j)) := rfl

theorem recast_self : recast (P := P) (g := g) (tw := tw) β β = Equiv.refl _ := by
  ext s
  rcases s with ⟨k, e⟩ | ⟨j, i⟩ <;> rfl

/-- The entries of the two simulations agree up to the basis. -/
theorem flat_siteEnt (s : Site P β g tw) :
    flat (siteEnt P β' g tw (recast β β' s)) = flat (siteEnt P β g tw s) := by
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · rfl
  · have h := flat_gadAt (P := P) (g := g) (tw := tw) β β' j
    have h1 : ((gadAt P β g tw j).map flat)[i.val]? = ((gadAt P β' g tw j).map flat)[i.val]? := by
      rw [h]
    have hi : i.val < (gadAt P β' g tw j).length := length_gadAt_eq β β' j ▸ i.isLt
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem hi] at h1
    exact (Option.some.inj h1).symm

theorem siteBlk_recast (s : Site P β g tw) :
    siteBlk P β' g tw (recast β β' s) = siteBlk P β g tw s := by
  rcases s with ⟨k, e⟩ | ⟨j, i⟩ <;> rfl

theorem siteLoc_recast (s : Site P β g tw) :
    siteLoc P β' g tw (recast β β' s) = siteLoc P β g tw s := by
  rw [siteLoc, siteLoc, siteBlk_recast]
  exact place_eq_of_flat (X := CSSTower.FQ P) (flat_siteEnt β β' s) _

theorem lkind_recast (s : Site P β g tw) :
    lkind (siteEnt P β' g tw (recast β β' s)) = lkind (siteEnt P β g tw s) :=
  lkind_eq_of_flat (flat_siteEnt β β' s)

/-- **The program of the simulation does not depend on the bases**, up to the names of its
locations. -/
theorem ftProg_recast :
    ftProg P β' g tw = (ftProg P β g tw).map fun x => (recast β β' x.1, x.2) := by
  have h1 : ∀ k, ecProg P β' g tw k = (ecProg P β g tw k).map fun x => (recast β β' x.1, x.2) :=
    fun k => by
      rw [ecProg, ecProg, List.map_map]
      rfl
  have h2 : ∀ j, gadProg P β' g tw j = (gadProg P β g tw j).map fun x => (recast β β' x.1, x.2) :=
    fun j => by
      have hn := length_gadAt_eq (P := P) (g := g) (tw := tw) β β' j
      rw [gadProg, gadProg, List.map_map]
      refine List.ext_getElem (by simp [hn]) fun i h3 h4 => ?_
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, recast_gad]
      refine Prod.ext rfl ?_
      exact siteLoc_recast β β' (DagExRec.Site.gad j ⟨i, by simpa using h4⟩)
  rw [ftProg, ftProg, List.map_flatMap]
  refine congrArg (fun f => P.flatMap f) (funext fun x => ?_)
  rw [blkProg, blkProg, List.map_append, h2]
  congr 1
  rw [DagExRec.trailingECs, DagExRec.trailingECs, List.map_flatMap]
  refine congrArg (fun f => x.2.supp.flatMap f) (funext fun q => ?_)
  split_ifs
  · exact h1 _
  · rfl

/-- **A run of the simulation for the bases `β'`** is the run of the simulation for `β` with the
bases of the other one. -/
theorem run_recast (b : Site P β' g tw → Bool) (φ : Site P β' g tw → CSSTower.PF)
    (ω : Site P β' g tw → Bool) (v : CSSTower.FQ P → Bool) (s : Site P β g tw) :
    (CSSTower.run b (ftProg P β' g tw) φ ω ⟨v, 0⟩).r (recast β β' s) =
      (CSSTower.run (b ∘ recast β β') (ftProg P β g tw) (φ ∘ recast β β') (ω ∘ recast β β')
        ⟨v, 0⟩).r s := by
  rw [ftProg_recast β β']
  exact congrFun (congrArg CSSTower.PSt.r (CSSTower.run_relab (recast β β')
    (recast β β').injective b (ftProg P β g tw) φ ω ⟨v, 0⟩)) s

theorem inExRec_recast (W : DagExRec.Wiring L (CSSTower.Lnk P)) (l : L)
    (cut : CSSTower.Lnk P → Bool) (s : Site P β g tw) :
    W.inExRec l cut (recast β β' s) = W.inExRec l cut s := by
  rcases s with ⟨k, e⟩ | ⟨j, i⟩ <;> rfl

end Recast

/-! ### Free locations and arriving states -/

/-- The entry of a gadget at which a state arrives. -/
def arrE (e : Ent) : Bool :=
  match e.1 with
  | .prep0 _ | .prepP _ => e.2.2.1.isSome
  | _ => false

/-- An entry of a gadget whose basis may be free: a measurement or the arrival of a state. -/
def freeE (e : Ent) : Bool :=
  match e.1 with
  | .measZ _ | .measX _ => true
  | _ => arrE e

/-- **The bases with the free locations `fr` in the other basis**; the free locations have the
basis `false` in `β`. -/
def freeB (β fr : L → Bool) (l : L) : Bool := β l || fr l

theorem free_check : ∀ tw : Bool,
    (∀ d, d ≠ none → (prepG tw true d).map (fun e => e.1.basis) =
        (prepG tw false d).map (fun e => e.1.basis || freeE e) ∧
      (prepG tw false d).all (fun e => !(freeE e && e.1.basis)) = true ∧
      (prepG tw false d).all (fun e => freeE e == arrE e) = true) ∧
    (measL tw true).map (fun e => e.1.basis) =
        (measL tw false).map (fun e => e.1.basis || freeE e) ∧
      (measL tw false).all (fun e => !(freeE e && e.1.basis)) = true := by
  decide +kernel

theorem arrE_eq (e : Ent) : arrE e = !inPlace e := by
  obtain ⟨o, m, d, r⟩ := e
  cases o <;> cases d <;> rfl

section Free

variable [DecidableEq Q] [DecidableEq L]

variable {P : List (L × CSSTower.Op Q)} {β fr : L → Bool} {g : L → Option (Fin 4) × Bool}
  {tw : Bool}

/-- The location of `C` to which a location of the simulation belongs. -/
def ownS : Site P β g tw → L := Sum.elim (fun a => a.1.val.1) fun a => a.1

/-- **The free locations of the simulation**: the measurements of the gadgets of the free
measurements, and the arrivals of the raw states in the gadgets of the free arrivals. -/
def frS (fr : L → Bool) : Site P β g tw → Bool
  | Sum.inl _ => false
  | Sum.inr ⟨j, i⟩ => fr j && freeE ((gadAt P β g tw j).get i)

/-- **Free locations**: they are measurements or arriving states with the basis bit `false`, and
all arriving states are free. -/
def Free (P : List (L × CSSTower.Op Q)) (β : L → Bool) (g : L → Option (Fin 4) × Bool)
    (fr : L → Bool) : Prop :=
  ∀ l op, (l, op) ∈ P →
    (fr l = true → β l = false ∧ ((∃ q, op = .meas q) ∨ arrives (g l).1 op = true)) ∧
      (arrives (g l).1 op = true → fr l = true)

theorem basis_get {l l' : List Ent} {f : Ent → Bool} (h : l'.map (fun e => e.1.basis) = l.map f)
    {i : ℕ} (hi : i < l.length) (hi' : i < l'.length) : l'[i].1.basis = f l[i] := by
  have h1 : (l'.map fun e => e.1.basis)[i]? = (l.map f)[i]? := by rw [h]
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi'] at h1
  exact Option.some.inj h1

/-- **The bases of the simulation for `freeB β fr`** are those of the simulation for `β`, with its
free locations in the other basis; these have the basis `false` in the latter. -/
theorem basis_recast (hP : (P.map Prod.fst).Nodup) (hc : ∀ l : L, l ∈ P.map Prod.fst)
    (hf : Free P β g fr) (s : Site P β g tw) :
    (siteEnt P (freeB β fr) g tw (recast β (freeB β fr) s)).1.basis =
        ((siteEnt P β g tw s).1.basis || frS fr s) ∧
      (frS fr s = true → (siteEnt P β g tw s).1.basis = false) := by
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · exact ⟨(Bool.or_false _).symm, fun h => absurd h (by simp [frS])⟩
  · obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (hc j)
    have hA : ∀ b : L → Bool, gadAt P b g tw l = gadE tw (b l) (g l) op := fun b => gadAt_eq hP hx
    have hi1 : i.val < (gadE tw (β l) (g l) op).length := hA β ▸ i.isLt
    have hi2 : i.val < (gadE tw (freeB β fr l) (g l) op).length := by
      rw [← hA (freeB β fr), ← length_gadAt_eq β (freeB β fr)]
      exact i.isLt
    have e1 : siteEnt P β g tw (DagExRec.Site.gad l i) = (gadE tw (β l) (g l) op)[i.val] := by
      change (gadAt P β g tw l)[i.val] = _
      simp only [hA β]
    have e2 : siteEnt P (freeB β fr) g tw (recast β (freeB β fr) (DagExRec.Site.gad l i)) =
        (gadE tw (freeB β fr l) (g l) op)[i.val] := by
      change (gadAt P (freeB β fr) g tw l)[i.val]'_ = _
      simp only [hA (freeB β fr)]
    have e3 : frS fr (DagExRec.Site.gad l i : Site P β g tw) =
        (fr l && freeE (gadE tw (β l) (g l) op)[i.val]) := by
      change (fr l && freeE ((gadAt P β g tw l)[i.val])) = _
      simp only [hA β]
    change (siteEnt P (freeB β fr) g tw (recast β (freeB β fr) (DagExRec.Site.gad l i))).1.basis =
        ((siteEnt P β g tw (DagExRec.Site.gad l i)).1.basis || frS fr (DagExRec.Site.gad l i)) ∧
      (frS fr (DagExRec.Site.gad l i) = true →
        (siteEnt P β g tw (DagExRec.Site.gad l i)).1.basis = false)
    simp only [e1, e2, e3]
    cases hfr : fr l with
    | false =>
      have : freeB β fr l = β l := by simp [freeB, hfr]
      simp [this]
    | true =>
      obtain ⟨hb, hop⟩ := (hf l op hx).1 hfr
      have hu : freeB β fr l = true := by simp [freeB, hfr]
      simp only [hu, hb, Bool.true_and]
      have key : ∀ {l₀ l₁ : List Ent}, l₁.map (fun e => e.1.basis) =
          l₀.map (fun e => e.1.basis || freeE e) →
          l₀.all (fun e => !(freeE e && e.1.basis)) = true →
          ∀ (h0 : i.val < l₀.length) (h1 : i.val < l₁.length),
          l₁[i.val].1.basis = (l₀[i.val].1.basis || freeE l₀[i.val]) ∧
            (freeE l₀[i.val] = true → l₀[i.val].1.basis = false) := fun h1 h2 h3 h4 => by
        refine ⟨basis_get h1 h3 h4, fun h5 => ?_⟩
        have h6 := List.all_eq_true.mp h2 _ (List.getElem_mem h3)
        simpa [h5] using h6
      simp only [hb] at hi1
      simp only [hu] at hi2
      cases op with
      | meas q => exact key (free_check tw).2.1 (free_check tw).2.2 hi1 hi2
      | prep q =>
        have hd : (g l).1 ≠ none := by
          rcases hop with ⟨q', h⟩ | h
          · cases h
          · simpa [arrives, Option.isSome_iff_ne_none] using h
        have h1 := (free_check tw).1 _ hd
        exact key h1.1 h1.2.1 hi1 hi2
      | _ => rcases hop with ⟨q', h⟩ | h <;> simp [arrives] at h

/-- The arrivals of the raw states are the free locations of the gadgets of the arriving states. -/
theorem arrE_siteEnt (hP : (P.map Prod.fst).Nodup) (hf : Free P β g fr) {l : L}
    {op : CSSTower.Op Q} (hx : (l, op) ∈ P) (i : Fin (gadAt P β g tw l).length) :
    (arrE ((gadAt P β g tw l).get i) = true →
      arrives (g l).1 op = true ∧ frS fr (DagExRec.Site.gad l i : Site P β g tw) = true) ∧
      (arrives (g l).1 op = true → freeE ((gadAt P β g tw l).get i) =
        arrE ((gadAt P β g tw l).get i)) := by
  have hm : (gadAt P β g tw l).get i ∈ gadE tw (β l) (g l) op := by
    rw [← gadAt_eq hP hx]
    exact List.get_mem _ i
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have ha : arrives (g l).1 op = true := by
      by_contra hn
      have h1 := List.all_eq_true.mp (all_inPlace tw (β l) (by simpa using hn)) _ hm
      rw [arrE_eq, h1] at h
      exact absurd h (by simp)
    refine ⟨ha, ?_⟩
    change (fr l && freeE _) = true
    rw [(hf l op hx).2 ha, Bool.true_and]
    revert h
    unfold freeE
    split <;> simp [arrE, *]
  · cases op with
    | prep q =>
      have hd : (g l).1 ≠ none := by simpa [arrives, Option.isSome_iff_ne_none] using h
      have hb := ((hf l _ hx).1 ((hf l _ hx).2 h)).1
      rw [hb] at hm
      exact beq_iff_eq.mp (List.all_eq_true.mp ((free_check tw).1 _ hd).2.2 _ hm)
    | _ => simp [arrives] at h

end Free

/-! ### Free locations of the levels -/

section Level

open CSSTower (Sch)

variable {Out : Type} {tw : Bool} {C : CSSTower.Circuit Out} {σ : C.L → Sch} {fr : C.L → Bool}

/-- The direction of a location of the simulation is that of its entry. -/
theorem liftC_dir (s : (ft C (tags σ) tw).L) :
    (liftC tw C σ s).1 = (siteEnt C.prog C.basis (tags σ) tw s).2.2.1 := by
  rcases s with ⟨k, e⟩ | ⟨j, i⟩ <;> rfl

theorem arrives_place {X : Type} [DecidableEq X] {ι : ℕ → X} {n : ℕ}
    (hι : Set.InjOn ι (Set.Iio n)) {e : Ent} (he : e.1.IsCSSOn n) :
    arrives e.2.2.1 (e.1.place ι) = arrE e ∧
      (freeE e = true → (∃ q, e.1.place ι = .meas q) ∨ arrives e.2.2.1 (e.1.place ι) = true) := by
  obtain ⟨o, m, d, t, p⟩ := e
  cases o with
  | cnot c a =>
    obtain ⟨h1, h2⟩ := he
    simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true] at h1 h2
    have hne : ι c ≠ ι a := fun h => h2 (hι h1.1 h1.2 h)
    simp only [Op.place, dite_eq_right hne]
    exact ⟨rfl, fun h => absurd h (by simp [freeE, arrE])⟩
  | measZ q | measX q => exact ⟨rfl, fun _ => Or.inl ⟨_, rfl⟩⟩
  | prep0 q | prepP q => exact ⟨rfl, fun h => Or.inr h⟩
  | restG q | restM q => exact ⟨rfl, fun h => absurd h (by simp [freeE, arrE])⟩

/-- The operation of a location of the simulation, from its entry. -/
theorem arrives_ft {s : (ft C (tags σ) tw).L}
    {op : CSSTower.Op (ft C (tags σ) tw).Q} (hx : (s, op) ∈ (ft C (tags σ) tw).prog) :
    arrives (liftC tw C σ s).1 op = arrE (siteEnt C.prog C.basis (tags σ) tw s) ∧
      (freeE (siteEnt C.prog C.basis (tags σ) tw s) = true →
        (∃ q, op = .meas q) ∨ arrives (liftC tw C σ s).1 op = true) := by
  rw [liftC_dir, eq_siteLoc hx]
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · exact arrives_place (at7_injOn (ecBlk_injOn k.val.2 k))
      (of_decide_eq_true (List.all_eq_true.mp (ec_check tw).1 _ (List.get_mem _ e)))
  · obtain ⟨⟨l, op'⟩, hj, rfl⟩ := List.mem_map.mp (C.complete j)
    have hB : gadBlkAt C.prog l = gadBlk op' := gadBlkAt_eq C.nodup hj
    have hm : (gadAt C.prog C.basis (tags σ) tw l).get i ∈
        gadE tw (C.basis l) (tags σ l) op' := by
      rw [← gadAt_eq C.nodup hj]
      exact List.get_mem _ i
    have key := fun n hι he => arrives_place (n := n) (ι := Compile.at7 (gadBlkAt C.prog l))
      (e := (gadAt C.prog C.basis (tags σ) tw l).get i) hι he
    cases op' with
    | prep q =>
      exact key 7 (at7_injOn (injOn_one _))
        (of_decide_eq_true (List.all_eq_true.mp (prep_check tw _ _).1 _ hm))
    | meas q =>
      exact key 7 (at7_injOn (injOn_one _))
        (of_decide_eq_true (List.all_eq_true.mp (meas_check tw _).1 _ hm))
    | wait q =>
      exact key 7 (at7_injOn (injOn_one _))
        (of_decide_eq_true (List.all_eq_true.mp (wait_check tw _ _).1 _ hm))
    | cnot a c hac =>
      exact key 14 (at7_injOn (hB ▸ gadBlk_cnot_injOn hac))
        (of_decide_eq_true (List.all_eq_true.mp (cnot_check tw _ _).1 _ hm))

theorem freeE_of_frS {s : Site C.prog C.basis (tags σ) tw} (h : frS fr s = true) :
    freeE (siteEnt C.prog C.basis (tags σ) tw s) = true := by
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · exact absurd h (by simp [frS])
  · exact (Bool.and_eq_true_iff.mp h).2

/-- **The free locations of the simulation are free locations.** -/
theorem Free.ft (hf : Free C.prog C.basis (tags σ) fr) :
    Free (ft C (tags σ) tw).prog (ft C (tags σ) tw).basis (tags (liftC tw C σ)) (frS fr) := by
  intro s op hx
  obtain ⟨h1, h2⟩ := arrives_ft hx
  refine ⟨fun hs => ⟨(basis_recast C.nodup C.complete hf s).2 hs, h2 (freeE_of_frS hs)⟩,
    fun ha => ?_⟩
  have h3 : arrE (siteEnt C.prog C.basis (tags σ) tw s) = true := h1.symm.trans ha
  rcases s with ⟨k, e⟩ | ⟨j, i⟩
  · rw [arrE_eq] at h3
    have h4 := List.all_eq_true.mp (inPlace_check.1 tw) _ (List.get_mem (ecL tw) e)
    exact absurd h3 (by rw [show inPlace (siteEnt C.prog C.basis (tags σ) tw
      (Sum.inl (k, e))) = true from h4]; simp)
  · obtain ⟨⟨l, op'⟩, hj, rfl⟩ := List.mem_map.mp (C.complete j)
    exact ((arrE_siteEnt C.nodup hf hj i).1 h3).2

end Level

end Grid

end AGP
