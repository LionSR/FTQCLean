/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.SelectCompile
import FTQCLean.FT.Threshold.AGP.Attempts.Local
import FTQCLean.FT.Threshold.Postselection.PostSelectWiring

/-!
# The simulation with several attempts per verified ancilla

In the simulation `FT(D)` of Aliferis, Gottesman and Preskill (arXiv:quant-ph/0504218, §8.3),
every verified ancilla is prepared by up to `M + 1` attempts, and the first attempt whose verifier
accepts is used, the last one if none does. The simulation with one attempt per ancilla
(`AGP.Compile.ftS`) prepares each verified ancilla once, in place. This file builds the simulation
with `M + 1` attempts (`AGP.Compile.ftN`) as a circuit with selected attempts
(`CSSTower.SelectCircuit`).

## The attempts

The ancilla instances (`PSWiring.Inst`) are the `|0̄⟩` and `|+̄⟩` ancillas of the EC gadget of every
link and the ancilla of the gadget of every preparation. The locations of an attempt
(`AGP.Compile.ecAnc`, `AGP.Compile.gadAnc`) are those of AGP's preparation and verification of the
ancilla: the two encoders, the transversal `CNOT` from the ancilla to its verifier and the
measurement of the verifier; `50` locations per attempt. The sites of `FT(D)` with attempts are
`PSWiring.SN`, those of the sites with one attempt per ancilla, every location of an attempt
repeated once per attempt, so that Procedure 14.1 and the witness families of
`PSWiring.liftFam` apply unchanged.

Every location of an attempt of the instance `x` becomes `M + 1` locations, the attempt `a` on
qubits of its own (`AGP.Compile.attQ`): the attempts are prepared side by side and never read each
other. After the last location of the attempts of an EC gadget (local location `99`) or of a
preparation gadget (local location `49`), the choice of every instance there
(`AGP.Compile.attSel`) moves the ancilla block of the first attempt whose verifier word lies in the
simplex code (zero syndrome and even parity; `AGP.Compile.accW`), the last one if none does, into
the block that the gadget uses afterwards: the ancilla block of the EC gadget, or the data block of
the preparation. The choices of `FT(D)` with one attempt (`AGP.Compile.ftSel`) are kept
(`AGP.Compile.liftSel`); the decoder reads the records of the attempt `0`, and it reads no record
of an attempt.

The rules of circuits with selected attempts (`CSSTower.SelectCircuit.IsSwitched`) ask for a wait
on every qubit of the block of every attempt after the choice, after which the qubit is not used.
These placeholders (`AGP.Compile.phOf`) come at the end of the program. They are overhead of the
circuit model, not locations of AGP's `FT(D)`: no witness family contains them, and the outcome
does not depend on their faults (`AGP.Compile.outcome_ftN_congr`).

## Main definitions

* `AGP.Compile.ecAnc`, `AGP.Compile.gadAnc`: the ancilla of a local location.
* `AGP.Compile.attQ`, `AGP.Compile.expand`: the attempts of a location on qubits of their own.
* `AGP.Compile.accW`, `AGP.Compile.attSel`, `AGP.Compile.liftSel`: the choices.
* `AGP.Compile.ftN`: **the simulation with `M + 1` attempts per verified ancilla**.

## Main statements

* `AGP.Compile.nodup_progN`, `AGP.Compile.mem_progN`: every site of `FT(D)` with attempts is
  one location, exactly once.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.5.2.
-/

namespace AGP

namespace Compile

open CSSTower (Select FQ Lnk SelectCircuit)

section Attempts

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × CSSTower.Op Q))

/-! ### The ancillas of the local locations -/

/-- **The ancilla of a local location of the EC gadget**: the `|0̄⟩` ancilla (`false`) at the
locations `0–35`, `72–78` and `86–92` (its encoder, that of its verifier, the `CNOT`s into the
verifier and the measurement of the verifier), the `|+̄⟩` ancilla (`true`) at `36–71`, `79–85` and
`93–99`, none at the others (`AGP.ec`). -/
def ecAnc (e : Fin 142) : Option Bool :=
  ecAncN e.val

/-- Whether the location `j` of `C` is a preparation. -/
def isPrepAt (j : L) : Bool :=
  match P.lookup j with
  | some (.prep _) => true
  | _ => false

/-- The ancilla of the gadget of a preparation, a single one. -/
abbrev PrepAt (j : L) : Type :=
  {_u : Unit // isPrepAt P j = true}

omit [DecidableEq Q] in
/-- The gadget of a preparation has `57` locations. -/
theorem gadLen_of_isPrepAt {j : L} (h : isPrepAt P j = true) : gadLen (P.lookup j) = 57 := by
  unfold isPrepAt at h
  rcases hl : P.lookup j with _ | (_ | _ | _ | _) <;> simp_all [gadLen]

/-- **The ancilla of a local location of the gadget of `j`**: the locations `0–49` of the gadget of
a preparation (the encoders of the block and of its verifier, the `CNOT`s into the verifier and
the measurement of the verifier, `OneBlock.prepGadget`); none otherwise. -/
def gadAnc (j : L) (g : Fin (gadLen (P.lookup j))) : Option (PrepAt P j) :=
  if h : isPrepAt P j = true ∧ g.val < 50 then some ⟨(), h.1⟩ else none

/-- **The ancilla instances** of `FT(C)`: the two ancillas of the EC gadget of every link, and
the ancilla of the gadget of every preparation. -/
abbrev AInst : Type :=
  PSWiring.Inst (Lnk P) Bool (PrepAt P)

/-- **The sites of `FT(C)` with `M + 1` attempts per ancilla.** -/
abbrev SiteN (M : ℕ) : Type :=
  PSWiring.SN (Lnk P) ecAnc (gadAnc P) (M + 1)

/-- The ancilla instance of a site of `FT(C)`, if any. -/
abbrev instOf (s : Site P) : Option (AInst P) :=
  PSWiring.inst1 ecAnc (gadAnc P) s

/-- **The qubits of `FT(C)` with attempts**: those of `FT(C)`, and for every attempt of every
instance a copy of them. -/
abbrev QN (M : ℕ) : Type :=
  FQ P ⊕ (AInst P × Fin (M + 1) × FQ P)

/-- **The sites of `FT(C)` with attempts**, and seven placeholders for every attempt of every
instance. -/
abbrev LN (M : ℕ) : Type :=
  SiteN P M ⊕ (AInst P × Fin (M + 1) × Fin 7)

/-- Equality of ancilla instances is decidable. -/
instance instDecEqAInst : DecidableEq (AInst P) :=
  inferInstance

/-- Equality of qubits with attempts is decidable. -/
instance instDecEqQN (M : ℕ) : DecidableEq (QN P M) :=
  have : DecidableEq (FQ P) := inferInstance
  have : DecidableEq (Fin (M + 1) × FQ P) := instDecidableEqProd
  have : DecidableEq (AInst P × Fin (M + 1) × FQ P) := instDecidableEqProd
  instDecidableEqSum

/-- Equality of sites with attempts is decidable. -/
instance instDecEqLN (M : ℕ) : DecidableEq (LN P M) :=
  have : DecidableEq (SiteN P M) := inferInstance
  have : DecidableEq (Fin (M + 1) × Fin 7) := instDecidableEqProd
  have : DecidableEq (AInst P × Fin (M + 1) × Fin 7) := instDecidableEqProd
  instDecidableEqSum

/-- There are finitely many ancilla instances. -/
instance instFintypeAInst [Fintype Q] [Fintype L] : Fintype (AInst P) :=
  inferInstance

/-- There are finitely many qubits with attempts. -/
instance instFintypeQN [Fintype Q] [Fintype L] (M : ℕ) : Fintype (QN P M) :=
  have : Fintype (FQ P) := inferInstance
  have : Fintype (Fin (M + 1) × FQ P) := instFintypeProd _ _
  have : Fintype (AInst P × Fin (M + 1) × FQ P) := instFintypeProd _ _
  instFintypeSum _ _

/-- There are finitely many sites with attempts. -/
instance instFintypeLN [Fintype Q] [Fintype L] (M : ℕ) : Fintype (LN P M) :=
  have : Fintype (SiteN P M) := inferInstance
  have : Fintype (Fin (M + 1) × Fin 7) := instFintypeProd _ _
  have : Fintype (AInst P × Fin (M + 1) × Fin 7) := instFintypeProd _ _
  instFintypeSum _ _

variable {P} {M : ℕ}

/-- **The qubits of the attempt `a` of the instance `x`.** -/
def attQ (x : AInst P) (a : Fin (M + 1)) (q : FQ P) : QN P M :=
  Sum.inr (x, a, q)

theorem attQ_injective (x : AInst P) (a : Fin (M + 1)) : Function.Injective (attQ x a) := by
  intro q q' h
  simp only [attQ, Sum.inr.injEq, Prod.mk.injEq] at h
  exact h.2.2

variable (M) in
/-- A site of `FT(C)` placed in the attempt `a` (the attempt `0` outside the ancillas). -/
abbrev embA (a : Fin (M + 1)) (s : Site P) : SiteN P M :=
  PSWiring.emb ecAnc (gadAnc P) (fun _ => a) s

variable (M) in
/-- **The locations of `FT(C)` with attempts replacing a location**: the location itself outside
the ancillas; for a location of the instance `x`, one copy in every attempt `a`, on the qubits of
that attempt. -/
def expand (y : Site P × CSSTower.Op (FQ P)) : List (LN P M × CSSTower.Op (QN P M)) :=
  match instOf P y.1 with
  | none => [(Sum.inl (embA M 0 y.1), y.2.map Sum.inl Sum.inl_injective)]
  | some x => (List.finRange (M + 1)).map fun a =>
      (Sum.inl (embA M a y.1), y.2.map (attQ x a) (attQ_injective x a))

/-! ### The choices -/

/-- The local location `n` of the gadget of a preparation. -/
def prepLoc {j : L} (u : PrepAt P j) (n : ℕ) (hn : n < 57) : Fin (gadLen (P.lookup j)) :=
  ⟨n, by rw [gadLen_of_isPrepAt P u.property]; exact hn⟩

/-- **The verifier of an instance**: the measurement of its verifier block, at the local locations
`86–92` (`|0̄⟩`) and `93–99` (`|+̄⟩`) of the EC gadget and `43–49` of the preparation gadget. -/
def verSite : AInst P → Fin 7 → Site P
  | Sum.inl (k, h), i => DagExRec.Site.ec k ⟨(if h then 93 else 86) + i.val, by
      cases h <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
  | Sum.inr ⟨_, u⟩, i => DagExRec.Site.gad _ (prepLoc u (43 + i.val) (by omega))

variable (β : L → Bool)

/-- **The block that an instance fills**: the ancilla block of the EC gadget, or the data block of
the preparation. -/
def mvQ : AInst P → Fin 7 → FQ P
  | Sum.inl (k, h), i => (CSSTower.eb k h 0, i)
  | Sum.inr ⟨j, _⟩, i => (gadBlkAt P β j 0, i)

/-- **The instances chosen after a site**: both ancillas of the EC gadget of `k` after its local
location `99`, the ancilla of a preparation gadget after its local location `49`. -/
def chInst : Site P → List (AInst P)
  | Sum.inl (k, e) => if e.val = 99 then [Sum.inl (k, false), Sum.inl (k, true)] else []
  | Sum.inr ⟨j, g⟩ =>
    if h : isPrepAt P j = true ∧ g.val = 49 then [Sum.inr ⟨j, ⟨(), h.1⟩⟩] else []

/-- **Acceptance of a verifier word**: it lies in the simplex code, with zero syndrome and even
parity (the verifier fields of `AGP.OneBlock.Spec.Accepts`). -/
def accW (w : CSSTower.W7) : Bool :=
  decide (CSSTower.syn w = 0) && !CSSTower.par w

variable (M) in
/-- **The choice of the instance `x`**: the attempts are its blocks in the attempts, the slot the
block it fills, and an attempt is accepted when the word recorded by its verifier is. -/
def attSel (x : AInst P) : Select (QN P M) (LN P M) where
  N := M
  blk a := (List.finRange 7).map fun i => attQ x a (mvQ β x i)
  checks := (List.finRange (M + 1)).flatMap fun a =>
    (List.finRange 7).map fun i => Sum.inl (embA M a (verSite x i))
  acc a r := accW fun i => r (Sum.inl (embA M a (verSite x i)))
  acc_congr a r r' h := by
    have e : (fun i => r (Sum.inl (embA M a (verSite x i)))) =
        fun i => r' (Sum.inl (embA M a (verSite x i))) :=
      funext fun i => h _ (List.mem_flatMap.mpr
        ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)
    simp only [e]
  slot := (List.finRange 7).map fun i => Sum.inl (mvQ β x i)

variable (M) in
/-- **A choice of `FT(D)` with one attempt per ancilla, with attempts**: the same blocks, read on
the records of the attempt `0`. -/
def liftSel (g : Select (FQ P) (Site P)) : Select (QN P M) (LN P M) where
  N := g.N
  blk i := (g.blk i).map Sum.inl
  checks := g.checks.map fun s => Sum.inl (embA M 0 s)
  acc i r := g.acc i fun s => r (Sum.inl (embA M 0 s))
  acc_congr i _ _ h := g.acc_congr i _ _ fun _ hs => h _ (List.mem_map_of_mem hs)
  slot := g.slot.map Sum.inl

/-- Whether a site with attempts is the last copy of its location: the attempt `M`, or a location
outside the ancillas. -/
def isLastCopy (t : SiteN P M) : Bool :=
  match PSWiring.attOf ecAnc (gadAnc P) t with
  | none => true
  | some p => p.2 == M

variable (M) in
/-- **The choices with attempts made after a site**: after the last copy of a location, the
choices of the instances chosen there and the choices of `FT(D)` with one attempt made there. -/
def selN (sel : Site P → List (Select (FQ P) (Site P))) : LN P M → List (Select (QN P M) (LN P M))
  | Sum.inl t =>
    if isLastCopy t then
      (chInst (PSWiring.proj ecAnc (gadAnc P) t)).map (attSel M β) ++
        (sel (PSWiring.proj ecAnc (gadAnc P) t)).map (liftSel M)
    else []
  | Sum.inr _ => []

variable (M) in
/-- **The placeholders of the instance `x`**: a wait on every qubit of the block of every attempt,
after which the qubit is not used. -/
def phOf (x : AInst P) : List (LN P M × CSSTower.Op (QN P M)) :=
  (List.finRange (M + 1)).flatMap fun a => (List.finRange 7).map fun i =>
    (Sum.inr (x, a, i), .wait (attQ x a (mvQ β x i)))

variable (M) in
/-- **The program with attempts**: the program of `FT(C)` with every location replaced by its
attempts, followed by the placeholders. -/
def progN (xs : List (Site P × CSSTower.Op (FQ P))) : List (LN P M × CSSTower.Op (QN P M)) :=
  xs.flatMap (expand M) ++ xs.flatMap fun y => (chInst y.1).flatMap (phOf M β)

/-! ### Every site with attempts is one location -/

/-- The attempt of a site with attempts (`0` outside the ancillas). -/
def attIdxOf : SiteN P M → Fin (M + 1)
  | Sum.inl (_, p) => p.val.2
  | Sum.inr ⟨_, p⟩ => p.val.2

/-- A site with attempts is its location placed in its attempt. -/
theorem embA_proj (t : SiteN P M) :
    embA M (attIdxOf t) (PSWiring.proj ecAnc (gadAnc P) t) = t := by
  rcases t with ⟨k, ⟨⟨e, a⟩, h⟩⟩ | ⟨j, ⟨⟨g, a⟩, h⟩⟩
  · simp only [embA, PSWiring.emb, PSWiring.proj, attIdxOf, Sum.inl.injEq, Prod.mk.injEq,
      Subtype.mk.injEq, true_and]
    cases he : ecAnc e with
    | none =>
      simp only [he, Option.isSome_none, Bool.false_eq_true, false_or] at h
      exact (Fin.ext h).symm
    | some b => rfl
  · simp only [embA, PSWiring.emb, PSWiring.proj, attIdxOf, Sum.inr.injEq, Sigma.mk.injEq,
      heq_eq_eq, true_and, Subtype.mk.injEq, Prod.mk.injEq]
    cases hg : gadAnc P j g with
    | none =>
      simp only [hg, Option.isSome_none, Bool.false_eq_true, false_or] at h
      simp only [PSWiring.attIdx, Option.elim_none]
      exact (Fin.ext h).symm
    | some b => rfl

/-- The attempt of a site outside the ancillas is `0`. -/
theorem attIdxOf_eq_zero {t : SiteN P M}
    (h : instOf P (PSWiring.proj ecAnc (gadAnc P) t) = none) : attIdxOf t = 0 := by
  rcases t with ⟨k, ⟨⟨e, a⟩, h'⟩⟩ | ⟨j, ⟨⟨g, a⟩, h'⟩⟩
  · simp only [instOf, PSWiring.inst1, PSWiring.proj, Option.map_eq_none_iff] at h
    simp only [h, Option.isSome_none, Bool.false_eq_true, false_or] at h'
    exact Fin.ext h'
  · simp only [instOf, PSWiring.inst1, PSWiring.proj, Option.map_eq_none_iff] at h
    simp only [h, Option.isSome_none, Bool.false_eq_true, false_or] at h'
    exact Fin.ext h'

/-- Placing a site in an attempt and forgetting it gives the site back. -/
theorem proj_embA (a : Fin (M + 1)) (s : Site P) :
    PSWiring.proj ecAnc (gadAnc P) (embA M a s) = s :=
  PSWiring.proj_emb _ _ _ s

/-- The attempt of a site of an ancilla placed in the attempt `a` is `a`. -/
theorem attIdxOf_embA {a : Fin (M + 1)} {s : Site P} {x : AInst P} (hs : instOf P s = some x) :
    attIdxOf (embA M a s) = a := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · simp only [instOf, PSWiring.inst1, Option.map_eq_some_iff] at hs
    obtain ⟨b, hb, -⟩ := hs
    simp [embA, PSWiring.emb, attIdxOf, PSWiring.attIdx, hb]
  · simp only [instOf, PSWiring.inst1, Option.map_eq_some_iff] at hs
    obtain ⟨b, hb, -⟩ := hs
    simp [embA, PSWiring.emb, attIdxOf, PSWiring.attIdx, hb]

/-- **The labels of the locations replacing a location.** -/
theorem mem_expand_fst {y : Site P × CSSTower.Op (FQ P)} {l : LN P M}
    (hl : l ∈ (expand M y).map Prod.fst) :
    ∃ a : Fin (M + 1), l = Sum.inl (embA M a y.1) ∧ (instOf P y.1 = none → a = 0) := by
  unfold expand at hl
  split at hl
  · next h =>
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
    exact ⟨0, hl, fun _ => rfl⟩
  · next x h =>
    simp only [List.map_map, List.mem_map, List.mem_finRange, true_and, Function.comp_apply] at hl
    obtain ⟨a, rfl⟩ := hl
    exact ⟨a, rfl, fun h' => by rw [h] at h'; cases h'⟩

theorem embA_mem_expand_fst (y : Site P × CSSTower.Op (FQ P)) (a : Fin (M + 1))
    (ha : instOf P y.1 = none → a = 0) : Sum.inl (embA M a y.1) ∈ (expand M y).map Prod.fst := by
  unfold expand
  split
  · next h =>
    rw [ha h]
    simp
  · simp

/-- The labels of the locations replacing a location are distinct. -/
theorem nodup_expand_fst (y : Site P × CSSTower.Op (FQ P)) :
    ((expand M y).map Prod.fst).Nodup := by
  unfold expand
  split
  · simp
  · next x h =>
    rw [List.map_map]
    refine (List.nodup_finRange _).map fun a a' e => ?_
    simp only [Function.comp_apply, Sum.inl.injEq] at e
    rw [← attIdxOf_embA (M := M) (a := a) h, e, attIdxOf_embA h]

/-- The site after which the instance `x` is chosen. -/
def chSite : AInst P → Site P
  | Sum.inl (k, _) => DagExRec.Site.ec k ⟨99, by omega⟩
  | Sum.inr ⟨_, u⟩ => DagExRec.Site.gad _ (prepLoc u 49 (by omega))

theorem eq_chSite_of_mem_chInst {s : Site P} {x : AInst P} (h : x ∈ chInst s) :
    s = chSite x := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · simp only [chInst] at h
    split_ifs at h with he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;>
        simp [chSite, DagExRec.Site.ec, Fin.ext_iff, he]
    · simp at h
  · simp only [chInst] at h
    split_ifs at h with he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      simp [chSite, DagExRec.Site.gad, prepLoc, Fin.ext_iff, he.2]
    · simp at h

theorem mem_chInst_chSite (x : AInst P) : x ∈ chInst (chSite x) := by
  rcases x with ⟨k, h⟩ | ⟨j, ⟨⟨⟩, u⟩⟩
  · cases h <;> simp [chSite, chInst, DagExRec.Site.ec]
  · simp [chSite, chInst, DagExRec.Site.gad, prepLoc, u]

theorem nodup_chInst (s : Site P) : (chInst s).Nodup := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · simp only [chInst]
    split_ifs <;> simp
  · simp only [chInst]
    split_ifs <;> simp

theorem mem_phOf_fst {x : AInst P} {l : LN P M} (hl : l ∈ (phOf M β x).map Prod.fst) :
    ∃ a i, l = Sum.inr (x, a, i) := by
  simp only [phOf, List.map_flatMap, List.mem_flatMap, List.map_map, List.mem_map,
    List.mem_finRange, true_and, Function.comp_apply] at hl
  obtain ⟨a, i, rfl⟩ := hl
  exact ⟨a, i, rfl⟩

theorem nodup_phOf_fst (x : AInst P) : ((phOf M β x).map Prod.fst).Nodup := by
  simp only [phOf, List.map_flatMap, List.map_map]
  refine List.nodup_flatMap.mpr ⟨fun a _ => (List.nodup_finRange _).map fun i i' e => ?_, ?_⟩
  · simp only [Function.comp_apply, Sum.inr.injEq, Prod.mk.injEq] at e
    exact e.2.2
  · refine (List.nodup_finRange _).pairwise_of_forall_ne fun a _ a' _ hne => ?_
    simp only [List.disjoint_iff_ne, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply]
    rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩ e
    simp only [Sum.inr.injEq, Prod.mk.injEq] at e
    exact hne e.2.1

variable (M) in
/-- **The labels of the program with attempts are distinct.** -/
theorem nodup_progN {xs : List (Site P × CSSTower.Op (FQ P))} (hxs : (xs.map Prod.fst).Nodup) :
    ((progN M β xs).map Prod.fst).Nodup := by
  have hpw : xs.Pairwise fun y y' => y.1 ≠ y'.1 := List.pairwise_map.mp hxs
  rw [progN, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun y _ => nodup_expand_fst y, hpw.imp fun {y y'} hne => ?_⟩
    simp only [List.disjoint_iff_ne]
    intro l hl l' hl' e
    obtain ⟨a, rfl, -⟩ := mem_expand_fst hl
    obtain ⟨a', rfl, -⟩ := mem_expand_fst hl'
    simp only [Sum.inl.injEq] at e
    exact hne (by rw [← proj_embA (M := M) a y.1, e, proj_embA])
  · rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨fun y _ => ?_, hpw.imp fun {y y'} hne => ?_⟩
    · rw [List.map_flatMap]
      refine List.nodup_flatMap.mpr ⟨fun x _ => nodup_phOf_fst β x,
        (nodup_chInst y.1).pairwise_of_forall_ne fun x _ x' _ hne => ?_⟩
      simp only [List.disjoint_iff_ne]
      intro l hl l' hl' e
      obtain ⟨a, i, rfl⟩ := mem_phOf_fst β hl
      obtain ⟨a', i', rfl⟩ := mem_phOf_fst β hl'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at e
      exact hne e.1
    · simp only [List.disjoint_iff_ne, List.map_flatMap, List.mem_flatMap]
      rintro l ⟨x, hx, hl⟩ l' ⟨x', hx', hl'⟩ e
      obtain ⟨a, i, rfl⟩ := mem_phOf_fst β hl
      obtain ⟨a', i', rfl⟩ := mem_phOf_fst β hl'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at e
      rw [e.1] at hx
      exact hne ((eq_chSite_of_mem_chInst hx).trans (eq_chSite_of_mem_chInst hx').symm)
  · intro l hl l' hl' e
    rw [List.map_flatMap, List.mem_flatMap] at hl hl'
    obtain ⟨y, -, hl⟩ := hl
    obtain ⟨y', -, hl'⟩ := hl'
    obtain ⟨a, rfl, -⟩ := mem_expand_fst hl
    rw [List.map_flatMap, List.mem_flatMap] at hl'
    obtain ⟨x, -, hl'⟩ := hl'
    obtain ⟨a', i, rfl⟩ := mem_phOf_fst β hl'
    cases e

variable (M) in
/-- **Every site with attempts is a location of the program with attempts.** -/
theorem mem_progN {xs : List (Site P × CSSTower.Op (FQ P))} (hxs : ∀ s, s ∈ xs.map Prod.fst)
    (l : LN P M) : l ∈ (progN M β xs).map Prod.fst := by
  rw [progN, List.map_append, List.mem_append, List.map_flatMap, List.map_flatMap]
  rcases l with t | ⟨x, a, i⟩
  · obtain ⟨y, hy, hyt⟩ := List.mem_map.mp (hxs (PSWiring.proj ecAnc (gadAnc P) t))
    refine Or.inl (List.mem_flatMap.mpr ⟨y, hy, ?_⟩)
    have h := embA_mem_expand_fst (M := M) y (attIdxOf t) fun h => attIdxOf_eq_zero (hyt ▸ h)
    rwa [hyt, embA_proj] at h
  · obtain ⟨y, hy, hyt⟩ := List.mem_map.mp (hxs (chSite x))
    refine Or.inr (List.mem_flatMap.mpr ⟨y, hy, ?_⟩)
    rw [List.map_flatMap, List.mem_flatMap]
    refine ⟨x, hyt ▸ mem_chInst_chSite x, ?_⟩
    simp [phOf, List.map_flatMap]

end Attempts

/-! ### The simulation with attempts -/

variable {Out : Type}

/-- **The simulation `FT(D)` with `M + 1` attempts per verified ancilla** (AGP §8.3), with AGP's
gadgets and the order `zf k` of the coupling of the ancillas in the EC gadget of the link `k`: the
locations of `FT(D)` with every location of an attempt repeated once per attempt, the placeholders
of the attempts, the choices of the attempts and those of `FT(D)` with one attempt, and the
readout of `FT(D)` on the records of the attempt `0`. -/
noncomputable def ftN (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ) :
    SelectCircuit Out where
  Q := QN D.prog M
  L := LN D.prog M
  prog := progN M D.basis (ftProg D.prog D.basis zf)
  nodup := nodup_progN M D.basis (nodup_ftProg D.basis zf D.nodup)
  complete := mem_progN M D.basis (mem_ftProg D.basis zf D.complete)
  basis l := Sum.elim (fun t => (ftS D zf).basis (PSWiring.proj ecAnc (gadAnc D.prog) t))
    (fun _ => false) l
  readout r := (ftS D zf).readout fun s => r (Sum.inl (embA M 0 s))
  sel := selN M D.basis (ftS D zf).sel

theorem ftN_prog (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ) :
    (ftN D zf M).prog = progN M D.basis (ftProg D.prog D.basis zf) :=
  rfl

end Compile

end AGP
