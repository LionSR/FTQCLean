/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSAttemptsPrep

/-!
# The qubits of the sites of the gadgets, inside and after the verified ancillas

`AGP.Compile.ftN` repeats the locations of a verified ancilla in every attempt and keeps the other
locations of `FT(C)`. This file lists, for the sites of one gadget and in the order of the gadget,
where a qubit is acted on: first the sites of one ancilla, then the sites outside the ancillas.

* **An attempt** begins with a preparation of each of its qubits, does not act on a qubit after its
  measurement, and ends on each qubit with a measurement (the verifier) or on the block that it
  fills.
* **Outside the ancillas** the EC gadget of `k` acts on the block of its data qubit and on the two
  blocks that its attempts fill: first the switch location of the qubit, last its measurement. The
  gadget of a location acts there on the data blocks of its qubits, once on each qubit: the
  transversal gate, or the switch location of a preparation.

## Main definitions

* `AGP.Compile.gadPos`: the position of a site in its gadget.
* `AGP.Compile.swLoc`: the position of the first location of the EC gadget on the block that an
  ancilla fills.

## Main statements

* `AGP.Compile.attempt_prep`, `AGP.Compile.attempt_meas`, `AGP.Compile.attempt_last`,
  `AGP.Compile.attempt_uses`: the qubits of an attempt.
* `AGP.Compile.supp_ec`, `AGP.Compile.siteLoc_ec_switch`, `AGP.Compile.siteLoc_ec_meas`: the EC
  gadget outside its ancillas.
* `AGP.Compile.exists_gad`, `AGP.Compile.supp_gad`: the gadget of a location outside its ancilla.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§2, 7.2.2, 8.3,
Figs. 7, 11, 12.
-/

namespace AGP

/-- Whether a placed location measures does not depend on the placement. -/
theorem Op.isMeas_place {X Y : Type} [DecidableEq X] [DecidableEq Y] (ι : ℕ → X) (κ : ℕ → Y)
    (o : Op) : (o.place ι).isMeas = (o.place κ).isMeas := by
  cases o with
  | cnot c t =>
    simp only [Op.place]
    split_ifs <;> rfl
  | _ => rfl

/-- Whether a placed location prepares does not depend on the placement. -/
theorem Op.isPrep_place {X Y : Type} [DecidableEq X] [DecidableEq Y] (ι : ℕ → X) (κ : ℕ → Y)
    (o : Op) : (o.place ι).isPrep = (o.place κ).isPrep := by
  cases o with
  | cnot c t =>
    simp only [Op.place]
    split_ifs <;> rfl
  | _ => rfl

/-- **The qubit `n` at the location `e` of an attempt**, `anc e` the ancilla of the location `e`,
among the first `m` locations of the gadget `os`: within the locations of the ancilla the first one
on `n` is a preparation, none follows the measurement of `n`, and the last one on `n` is a
measurement unless `n` is in a block of even number, those which the attempts fill. -/
def IsAttemptAt (os : List Op) (m : ℕ) (anc : ℕ → Option Bool) (e n : ℕ) : Prop :=
  (((os.getD e (.restG 0)).place id).isPrep = true ∨
    ∃ e' < e, anc e' = anc e ∧ n ∈ (os.getD e' (.restG 0)).qubits) ∧
  (((os.getD e (.restG 0)).place id).isMeas = true → n / 7 % 2 = 1 ∧
    ∀ e' < m, anc e' = anc e → n ∈ (os.getD e' (.restG 0)).qubits → e' ≤ e) ∧
  (((os.getD e (.restG 0)).place id).isMeas = true ∨ n / 7 % 2 = 0 ∨
    ∃ e' < m, e < e' ∧ anc e' = anc e ∧ n ∈ (os.getD e' (.restG 0)).qubits)

/-- `AGP.IsAttemptAt` is decidable. -/
instance (os : List Op) (m : ℕ) (anc : ℕ → Option Bool) (e n : ℕ) :
    Decidable (IsAttemptAt os m anc e n) :=
  @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)

/-- **The first `m` locations of a gadget are attempts of ancillas**, `anc` the ancilla of a
location. -/
def IsAttempts (os : List Op) (m : ℕ) (anc : ℕ → Option Bool) : Prop :=
  ∀ e < m, ∀ n ∈ (os.getD e (.restG 0)).qubits, IsAttemptAt os m anc e n

/-- `AGP.IsAttempts` is decidable. -/
instance (os : List Op) (m : ℕ) (anc : ℕ → Option Bool) : Decidable (IsAttempts os m anc) :=
  inferInstanceAs (Decidable (∀ _ < _, _))

namespace Compile

open CSSTower (FQ Lnk)

/-- The locations `0–99` of the EC gadget are the attempts of its two ancillas. -/
theorem isAttempts_ecS (z : Bool) : IsAttempts (ecS 0 0 z) 100 ecAncN := by
  cases z <;> decide +kernel

/-- The locations `0–49` of the preparation gadget are the attempt of its ancilla. -/
theorem isAttempts_prepOps (b : Bool) : IsAttempts (prepOps b) 50 fun _ => none := by
  cases b <;> decide +kernel

/-- The attempts of the EC gadget act on every qubit of the blocks that they fill. -/
theorem uses_ecS (z h : Bool) : ∀ i < 7, ∃ e < 100, ecAncN e = some h ∧
    (if h then 28 else 14) + i ∈ ((ecS 0 0 z).getD e (.restG 0)).qubits := by
  cases z <;> cases h <;> decide +kernel

/-- The attempt of the preparation gadget acts on every qubit of the data block. -/
theorem uses_prepOps (b : Bool) : ∀ i < 7, ∃ e < 50,
    i ∈ ((prepOps b).getD e (.restG 0)).qubits := by
  cases b <;> decide +kernel

/-- The position of the first switch location of the ancilla `h` of the EC gadget. -/
def swLoc (h : Bool) : ℕ :=
  if h then 107 else 100

/-- **The EC gadget after its attempts**: it acts on the data qubits and on the two blocks which
the attempts fill, on a qubit of these from its switch location to its measurement. -/
theorem late_ecS (z : Bool) : ∀ e < 156, 100 ≤ e → ∀ n ∈ ((ecS 0 0 z).getD e (.restG 0)).qubits,
    (n < 7 ∧ (((ecS 0 0 z).getD e (.restG 0)).place id).isMeas = false) ∨
    ∃ h : Bool, (if h then 28 else 14) ≤ n ∧ n < (if h then 35 else 21) ∧
      swLoc h + (n - if h then 28 else 14) ≤ e ∧ e ≤ swLoc h + 42 + (n - if h then 28 else 14) ∧
      ((((ecS 0 0 z).getD e (.restG 0)).place id).isMeas = true →
        e = swLoc h + 42 + (n - if h then 28 else 14)) := by
  cases z <;> decide +kernel

/-- The switch locations of the EC gadget. -/
theorem getD_ecS_switch (z h : Bool) : ∀ i < 7,
    (ecS 0 0 z).getD (swLoc h + i) (.restG 0) = .restM ((if h then 28 else 14) + i) ∨
    (ecS 0 0 z).getD (swLoc h + i) (.restG 0) = .restG ((if h then 28 else 14) + i) := by
  cases z <;> cases h <;> decide +kernel

/-- The measurements of the ancillas of the EC gadget. -/
theorem getD_ecS_meas (z h : Bool) : ∀ i < 7,
    (ecS 0 0 z).getD (swLoc h + 42 + i) (.restG 0) = .measZ ((if h then 28 else 14) + i) ∨
    (ecS 0 0 z).getD (swLoc h + 42 + i) (.restG 0) = .measX ((if h then 28 else 14) + i) := by
  cases z <;> cases h <;> decide +kernel

/-- **The preparation gadget after its attempt**: a wait on every data qubit, then the switch
locations. -/
theorem late_prepOps (b : Bool) : ∀ i < 7,
    ((prepOps b).getD (50 + i) (.restG 0) = .restG i ∨
      (prepOps b).getD (50 + i) (.restG 0) = .restM i) ∧
    (prepOps b).getD (57 + i) (.restG 0) = .restG i := by
  cases b <;> decide +kernel

section Sites

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  {β : L → Bool} {zf : Lnk P → Bool}

/-- **The position of a site in its gadget.** -/
def gadPos : Site P → ℕ
  | Sum.inl (_, e) => e.val
  | Sum.inr ⟨_, g⟩ => g.val

theorem siteLoc_ec (k : Lnk P) (e : Fin 156) : siteLoc P β zf (DagExRec.Site.ec k e) =
    ((ecS 0 0 (zf k)).getD e (.restG 0)).place (at7 (ecBlk k.val.2 k)) :=
  rfl

theorem siteLoc_gad {j : L} {op : CSSTower.Op Q} (hj : P.lookup j = some op)
    (g : Fin (gadLen (P.lookup j))) : siteLoc P β zf (DagExRec.Site.gad j g) =
      ((gadOps (β j) op).getD g (.restG 0)).place (at7 (gadBlk j (β j) op)) := by
  simp only [siteLoc, siteOp, siteBlk, DagExRec.Site.gad, gadOpAt, gadBlkAt, hj]

theorem instOf_ec (k : Lnk P) (e : Fin 156) :
    instOf P (DagExRec.Site.ec k e) = (ecAncN e).map fun h => Sum.inl (k, h) := by
  simp [instOf, DagExRec.Site.ec, PSWiring.inst1, ecAnc]

theorem instOf_gad (j : L) (g : Fin (gadLen (P.lookup j))) :
    instOf P (DagExRec.Site.gad j g) = (gadAnc P j g).map fun u => Sum.inr ⟨j, u⟩ := by
  simp [instOf, DagExRec.Site.gad, PSWiring.inst1]

/-- A site of the EC gadget is outside its ancillas from the location `100` on. -/
theorem instOf_ec_eq_none {k : Lnk P} {e : Fin 156} :
    instOf P (DagExRec.Site.ec k e) = none ↔ 100 ≤ e.val := by
  rw [instOf_ec, Option.map_eq_none_iff]
  unfold ecAncN
  split_ifs <;> simp <;> omega

/-- A site of the gadget of a location is outside the ancillas unless it is one of the first `50`
locations of a preparation gadget. -/
theorem instOf_gad_eq_none {j : L} {op : CSSTower.Op Q} (hj : P.lookup j = some op)
    {g : Fin (gadLen (P.lookup j))} :
    instOf P (DagExRec.Site.gad j g) = none ↔ (op.isPrep = true → 50 ≤ g.val) := by
  rw [instOf_gad, Option.map_eq_none_iff]
  have hp : isPrepAt P j = op.isPrep := by
    simp only [isPrepAt, hj]
    cases op <;> rfl
  unfold gadAnc
  rw [← hp]
  by_cases h : isPrepAt P j = true ∧ g.val < 50
  · simp only [h, and_self, dite_true, reduceCtorEq, false_iff]
    simp only [forall_const]
    omega
  · simp only [h, dite_false, true_iff]
    intro h1
    by_contra h2
    exact h ⟨h1, by omega⟩

/-- The sites of the ancillas of an EC gadget are among its first `100` locations. -/
theorem exists_ec_of_instOf {s : Site P} {k : Lnk P} {h : Bool}
    (hs : instOf P s = some (Sum.inl (k, h))) :
    ∃ e : Fin 156, s = DagExRec.Site.ec k e ∧ e.val < 100 := by
  rcases s with ⟨k', e⟩ | ⟨j, g⟩
  · obtain ⟨h', -, hx⟩ := Option.map_eq_some_iff.mp ((instOf_ec k' e).symm.trans hs)
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    refine ⟨e, rfl, ?_⟩
    by_contra h100
    exact absurd (hs.symm.trans (instOf_ec_eq_none (k := k') (e := e) |>.mpr (by omega))) (by simp)
  · obtain ⟨u, -, hx⟩ := Option.map_eq_some_iff.mp ((instOf_gad j g).symm.trans hs)
    cases hx

/-- The sites of the ancilla of a preparation gadget are among its first `50` locations. -/
theorem exists_gad_of_instOf {s : Site P} {j : L} {u : PrepAt P j}
    (hs : instOf P s = some (Sum.inr ⟨j, u⟩)) :
    ∃ g : Fin (gadLen (P.lookup j)), s = DagExRec.Site.gad j g ∧ g.val < 50 := by
  rcases s with ⟨k', e⟩ | ⟨j', g⟩
  · obtain ⟨u, -, hx⟩ := Option.map_eq_some_iff.mp ((instOf_ec k' e).symm.trans hs)
    cases hx
  · obtain ⟨u', hg, hx⟩ := Option.map_eq_some_iff.mp ((instOf_gad j' g).symm.trans hs)
    obtain ⟨rfl, -⟩ : j' = j ∧ HEq u' u := by
      simpa only [Sum.inr.injEq, Sigma.mk.injEq] using hx
    unfold gadAnc at hg
    split_ifs at hg with hc
    exact ⟨g, rfl, hc.2⟩

/-! ### One attempt -/

/-- **The chart of an attempt**: the sites of the instance `x` are the locations of the ancilla
`c` among the first `m` locations of its gadget `os`, placed along `ι`; the blocks of even number
among its qubits are the block which `x` fills. -/
theorem exists_chart (x : AInst P) : ∃ (os : List Op) (m : ℕ) (anc : ℕ → Option Bool)
    (c : Option Bool) (site : ℕ → Site P) (ι : ℕ → FQ P) (U : Set ℕ),
    IsAttempts os m anc ∧
    (∀ s, instOf P s = some x ↔ ∃ e < m, anc e = c ∧ s = site e) ∧
    (∀ e < m, siteLoc P β zf (site e) = (os.getD e (.restG 0)).place ι ∧ gadPos (site e) = e) ∧
    Set.InjOn ι U ∧ (∀ e < m, ∀ n ∈ (os.getD e (.restG 0)).qubits, n ∈ U) ∧
    (∀ i, ∃ n, ι n = mvQ β x i ∧ ∃ e < m, anc e = c ∧ n ∈ (os.getD e (.restG 0)).qubits) ∧
    ∀ e < m, anc e = c → ∀ n ∈ (os.getD e (.restG 0)).qubits,
      (n / 7 % 2 = 0 ↔ ∃ i, ι n = mvQ β x i) := by
  rcases x with ⟨k, h⟩ | ⟨j, u⟩
  · have hU : ∀ e < 156, ∀ n ∈ ((ecS 0 0 (zf k)).getD e (.restG 0)).qubits,
        n ∈ {n | ecU n = true} := by
      intro e he n hn
      have hlen : e < (ecS 0 0 (zf k)).length := by rw [AGP.length_ecS]; exact he
      rw [List.getD_eq_getElem _ _ hlen] at hn
      have := qubits_ecS (zf k) _ (List.getElem_mem hlen) n hn
      simp only [Set.mem_ofPred_eq, ecU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
    refine ⟨ecS 0 0 (zf k), 100, ecAncN, some h, ecSiteN P k, at7 (ecBlk k.val.2 k),
      {n | ecU n = true}, isAttempts_ecS _, fun s => ⟨fun hs => ?_, ?_⟩, fun e he => ⟨?_, ?_⟩,
      injOn_ecι P k, fun e he n hn => hU e (by omega) n hn, fun i => ?_, fun e he hc n hn => ?_⟩
    · rcases s with ⟨k', e⟩ | ⟨j', g⟩
      · have hs' := (instOf_ec k' e).symm.trans hs
        obtain ⟨h', he, hx⟩ := Option.map_eq_some_iff.mp hs'
        simp only [Sum.inl.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        refine ⟨e.val, ?_, he, ?_⟩
        · by_contra h100
          have := instOf_ec_eq_none (k := k') (e := e) |>.mpr (by omega)
          exact absurd (hs.symm.trans this) (by simp)
        · simp [ecSiteN, DagExRec.Site.ec]
      · have hs' := (instOf_gad j' g).symm.trans hs
        obtain ⟨u, -, hx⟩ := Option.map_eq_some_iff.mp hs'
        cases hx
    · rintro ⟨e, he, hc, rfl⟩
      rw [instOf_ecSiteN P k (by omega), hc]
      rfl
    · have h1 : (Fin.ofNat 156 e).val = e := Nat.mod_eq_of_lt (by omega)
      rw [ecSiteN, siteLoc_ec, h1]
    · simp only [ecSiteN, DagExRec.Site.ec, gadPos]
      exact Nat.mod_eq_of_lt (by omega)
    · obtain ⟨e, he, hc, hn⟩ := uses_ecS (zf k) h i.val i.isLt
      exact ⟨_, at7_ecBlk_anc P k h i, e, he, hc, hn⟩
    · have hq := List.all_eq_true.mp (ecSegA_inst (zf k) e he) n hn
      rw [hc, beq_iff_eq] at hq
      constructor
      · intro hev
        have hn' : ∃ i : Fin 7, n = (if h then 28 else 14) + i.val := by
          refine ⟨Fin.ofNat 7 n, ?_⟩
          simp only [ecQAnc] at hq
          cases h <;> simp only [Fin.val_ofNat, Bool.false_eq_true, ↓reduceIte] <;>
            split_ifs at hq <;> simp_all <;> omega
        obtain ⟨i, rfl⟩ := hn'
        exact ⟨i, at7_ecBlk_anc P k h i⟩
      · rintro ⟨i, hi⟩
        have hi' : at7 (ecBlk (L := L) k.val.2 k) n =
            at7 (ecBlk k.val.2 k) ((if h then 28 else 14) + i.val) :=
          hi.trans (at7_ecBlk_anc P k h i).symm
        have h2 := injOn_ecι P k (hU e (by omega) n hn) (by
          have := i.isLt
          simp only [Set.mem_ofPred_eq, ecU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          cases h <;> simp <;> omega) hi'
        have := i.isLt
        rw [h2]
        cases h <;> simp <;> omega
  · obtain ⟨q, hq⟩ := exists_prep P u
    have hU : ∀ e < 50, ∀ n ∈ ((prepOps (β j)).getD e (.restG 0)).qubits,
        n ∈ {n | n < 14} := by
      intro e he n hn
      have hlen : e < (prepOps (β j)).length := by
        rw [← gadOps_prep (β j) q, length_gadOps]
        simp only [gadLen]
        omega
      rw [List.getD_eq_getElem _ _ hlen] at hn
      exact (isCSSOn_prepOps (β j) _ (List.getElem_mem hlen)).1 n hn
    have hb : gadBlkAt P β j = gadBlk j (β j) (.prep q) := by simp only [gadBlkAt, hq]
    have hmv : ∀ i : Fin 7, at7 (gadBlk (Lk := Lnk P) j (β j) (.prep q)) i.val =
        mvQ β (Sum.inr ⟨j, u⟩ : AInst P) i := by
      intro i
      simp only [mvQ, hb]
      have := at7_add (gadBlk (Lk := Lnk P) j (β j) (.prep q)) 0 i
      simpa using this
    refine ⟨prepOps (β j), 50, fun _ => none, none, prepSiteN P u,
      at7 (gadBlk j (β j) (.prep q)), {n | n < 14}, isAttempts_prepOps _,
      fun s => ⟨fun hs => ?_, ?_⟩, fun e he => ⟨?_, ?_⟩,
      injOn_prepι P j (β j) q, hU, fun i => ?_, fun e he _ n hn => ?_⟩
    · rcases s with ⟨k', e⟩ | ⟨j', g⟩
      · have hs' := (instOf_ec k' e).symm.trans hs
        obtain ⟨u, -, hx⟩ := Option.map_eq_some_iff.mp hs'
        cases hx
      · have hs' := (instOf_gad j' g).symm.trans hs
        obtain ⟨u', hg, hx⟩ := Option.map_eq_some_iff.mp hs'
        obtain ⟨rfl, rfl⟩ : j' = j ∧ HEq u' u := by
          simpa only [Sum.inr.injEq, Sigma.mk.injEq] using hx
        unfold gadAnc at hg
        split_ifs at hg with hc
        refine ⟨g.val, hc.2, rfl, ?_⟩
        simp only [prepSiteN, DagExRec.Site.gad, prepLoc]
        congr 2
        exact Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    · rintro ⟨e, he, -, rfl⟩
      exact instOf_prepSiteN P u he
    · have h1 : e % 64 = e := Nat.mod_eq_of_lt (by omega)
      rw [prepSiteN, siteLoc_gad hq]
      simp only [prepLoc, h1]
      rfl
    · simp only [prepSiteN, DagExRec.Site.gad, gadPos, prepLoc]
      exact Nat.mod_eq_of_lt (by omega)
    · obtain ⟨e, he, hn⟩ := uses_prepOps (β j) i.val i.isLt
      exact ⟨i.val, hmv i, e, he, rfl, hn⟩
    · have hn14 : n < 14 := hU e he n hn
      constructor
      · intro hev
        have h7 : n < 7 := by omega
        exact ⟨⟨n, h7⟩, hmv ⟨n, h7⟩⟩
      · rintro ⟨i, hi⟩
        have h2 := injOn_prepι P j (β j) q (hU e he n hn)
          (show i.val < 14 by omega) (hi.trans (hmv i).symm)
        omega

/-- **An attempt begins with preparations.** -/
theorem attempt_prep {x : AInst P} {s : Site P} (hs : instOf P s = some x) {q : FQ P}
    (hq : q ∈ (siteLoc P β zf s).supp) : (siteLoc P β zf s).isPrep = true ∨
      ∃ s', instOf P s' = some x ∧ q ∈ (siteLoc P β zf s').supp ∧ gadPos s' < gadPos s := by
  obtain ⟨os, m, anc, c, site, ι, U, h1, h2, h3, -⟩ := exists_chart (β := β) (zf := zf) x
  obtain ⟨e, he, hc, rfl⟩ := (h2 s).mp hs
  rw [(h3 e he).1] at hq ⊢
  obtain ⟨n, hn, rfl⟩ := (mem_supp_place ι _).mp hq
  refine (h1 e he n hn).1.imp (fun h => by rw [Op.isPrep_place ι id]; exact h) ?_
  rintro ⟨e', he', hc', hn'⟩
  refine ⟨site e', (h2 _).mpr ⟨e', by omega, hc'.trans hc, rfl⟩, ?_, ?_⟩
  · rw [(h3 e' (by omega)).1]
    exact (mem_supp_place ι _).mpr ⟨n, hn', rfl⟩
  · rw [(h3 e' (by omega)).2, (h3 e he).2]
    exact he'

/-- **An attempt does not act on a measured qubit again**, and a measured qubit is not in the block
that the attempt fills. -/
theorem attempt_meas {x : AInst P} {s : Site P} (hs : instOf P s = some x) {q : FQ P}
    (hq : q ∈ (siteLoc P β zf s).supp) (hm : (siteLoc P β zf s).isMeas = true) :
    (∀ i, q ≠ mvQ β x i) ∧ ∀ s', instOf P s' = some x → q ∈ (siteLoc P β zf s').supp →
      gadPos s' ≤ gadPos s := by
  obtain ⟨os, m, anc, c, site, ι, U, h1, h2, h3, h4, h5, -, h7⟩ :=
    exists_chart (β := β) (zf := zf) x
  obtain ⟨e, he, hc, rfl⟩ := (h2 s).mp hs
  rw [(h3 e he).1] at hq hm
  obtain ⟨n, hn, rfl⟩ := (mem_supp_place ι _).mp hq
  obtain ⟨hodd, hlast⟩ := (h1 e he n hn).2.1 (by rwa [Op.isMeas_place ι id] at hm)
  refine ⟨fun i hi => ?_, fun s' hs' hq' => ?_⟩
  · have := (h7 e he hc n hn).mpr ⟨i, hi⟩
    omega
  · obtain ⟨e', he', hc', rfl⟩ := (h2 s').mp hs'
    rw [(h3 e' he').1] at hq'
    obtain ⟨n', hn', hnn⟩ := (mem_supp_place ι _).mp hq'
    obtain rfl := h4 (h5 e' he' n' hn') (h5 e he n hn) hnn
    rw [(h3 e' he').2, (h3 e he).2]
    exact hlast e' he' (hc'.trans hc.symm) hn'

/-- **An attempt ends with measurements and on the block that it fills.** -/
theorem attempt_last {x : AInst P} {s : Site P} (hs : instOf P s = some x) {q : FQ P}
    (hq : q ∈ (siteLoc P β zf s).supp) : (siteLoc P β zf s).isMeas = true ∨
      (∃ i, q = mvQ β x i) ∨
      ∃ s', instOf P s' = some x ∧ q ∈ (siteLoc P β zf s').supp ∧ gadPos s < gadPos s' := by
  obtain ⟨os, m, anc, c, site, ι, U, h1, h2, h3, -, -, -, h7⟩ :=
    exists_chart (β := β) (zf := zf) x
  obtain ⟨e, he, hc, rfl⟩ := (h2 s).mp hs
  rw [(h3 e he).1] at hq ⊢
  obtain ⟨n, hn, rfl⟩ := (mem_supp_place ι _).mp hq
  refine (h1 e he n hn).2.2.imp (fun h => by rw [Op.isMeas_place ι id]; exact h)
    (Or.imp (h7 e he hc n hn).mp ?_)
  rintro ⟨e', he', hee, hc', hn'⟩
  refine ⟨site e', (h2 _).mpr ⟨e', he', hc'.trans hc, rfl⟩, ?_, ?_⟩
  · rw [(h3 e' he').1]
    exact (mem_supp_place ι _).mpr ⟨n, hn', rfl⟩
  · rw [(h3 e' he').2, (h3 e he).2]
    exact hee

/-- **An attempt acts on every qubit of the block that it fills.** -/
theorem attempt_uses (x : AInst P) (i : Fin 7) :
    ∃ s, instOf P s = some x ∧ mvQ β x i ∈ (siteLoc P β zf s).supp := by
  obtain ⟨os, m, anc, c, site, ι, U, -, h2, h3, -, -, h6, -⟩ := exists_chart (β := β) (zf := zf) x
  obtain ⟨n, hn, e, he, hc, hne⟩ := h6 i
  refine ⟨site e, (h2 _).mpr ⟨e, he, hc, rfl⟩, ?_⟩
  rw [(h3 e he).1]
  exact (mem_supp_place ι _).mpr ⟨n, hne, hn⟩

/-! ### The EC gadget after its attempts -/

/-- **The qubits of the EC gadget after its attempts**: the qubits of the data block, not measured,
and those of the two blocks that the attempts fill, each from its switch location to its
measurement. -/
theorem supp_ec {k : Lnk P} {e : Fin 156} (he : 100 ≤ e.val) {q : FQ P}
    (hq : q ∈ (siteLoc P β zf (DagExRec.Site.ec k e)).supp) :
    ((∃ i, q = (Sum.inl k.val.2, i)) ∧
      (siteLoc P β zf (DagExRec.Site.ec k e)).isMeas = false) ∨
    ∃ (h : Bool) (i : Fin 7), q = (CSSTower.eb k h 0, i) ∧ swLoc h + i.val ≤ e.val ∧
      e.val ≤ swLoc h + 42 + i.val ∧
      ((siteLoc P β zf (DagExRec.Site.ec k e)).isMeas = true → e.val = swLoc h + 42 + i.val) := by
  rw [siteLoc_ec] at hq ⊢
  obtain ⟨n, hn, rfl⟩ := (mem_supp_place _ _).mp hq
  rw [Op.isMeas_place _ id]
  refine (late_ecS (zf k) e e.isLt he n hn).imp (fun h => ⟨⟨Fin.ofNat 7 n, ?_⟩, h.2⟩) ?_
  · simp only [at7, Nat.div_eq_of_lt h.1]
    rfl
  · rintro ⟨h, h1, h2, h3, h4, h5⟩
    have h7 : n - (if h then 28 else 14) < 7 := by
      cases h <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega
    refine ⟨h, ⟨n - (if h then 28 else 14), h7⟩, ?_, h3, h4, h5⟩
    rw [← at7_ecBlk_anc P k h]
    congr 1
    simp only
    omega

/-- The position of a switch location or a measurement is a location of the EC gadget. -/
theorem swLoc_add_lt (h : Bool) (i : Fin 7) : swLoc h + 42 + i.val < 156 := by
  cases h <;> simp [swLoc] <;> omega

theorem le_swLoc (h : Bool) : 100 ≤ swLoc h := by
  cases h <;> simp [swLoc]

/-- **The first location of the EC gadget on a filled block after the attempts** is a wait: the
switch of the qubit follows it. -/
theorem siteLoc_ec_switch (k : Lnk P) (h : Bool) (i : Fin 7) :
    siteLoc P β zf (DagExRec.Site.ec k ⟨swLoc h + i.val, by have := swLoc_add_lt h i; omega⟩) =
      .wait (CSSTower.eb k h 0, i) := by
  rw [siteLoc_ec, ← at7_ecBlk_anc P k h i]
  rcases getD_ecS_switch (zf k) h i i.isLt with e | e <;> simp only [e] <;> rfl

/-- The last location of the EC gadget on a filled block is its measurement. -/
theorem siteLoc_ec_meas (k : Lnk P) (h : Bool) (i : Fin 7) :
    siteLoc P β zf (DagExRec.Site.ec k ⟨swLoc h + 42 + i.val, swLoc_add_lt h i⟩) =
      .meas (CSSTower.eb k h 0, i) := by
  rw [siteLoc_ec, ← at7_ecBlk_anc P k h i]
  rcases getD_ecS_meas (zf k) h i i.isLt with e | e <;> simp only [e] <;> rfl

/-! ### The gadget of a location after its attempt -/

/-- The first location of the gadget of a location after its attempt: `50` for a preparation, `0`
for the other locations, whose gadgets have no attempt. -/
def gadOff (op : CSSTower.Op Q) : ℕ :=
  if op.isPrep then 50 else 0

/-- The qubit of a local number of the first block. -/
theorem at7_of_lt {X : Type} (B : ℕ → X) {n : ℕ} (hn : n < 7) : at7 B n = (B 0, ⟨n, hn⟩) :=
  Prod.ext (congrArg B (Nat.div_eq_of_lt hn)) (Fin.ext (Nat.mod_eq_of_lt hn))

/-- The qubit of a local number of the second block. -/
theorem at7_seven_add {X : Type} (B : ℕ → X) {n : ℕ} (hn : n < 7) :
    at7 B (7 + n) = (B 1, ⟨n, hn⟩) :=
  Prod.ext (congrArg B (show (7 + n) / 7 = 1 by omega)) (Fin.ext (show (7 + n) % 7 = n by omega))

/-- The location `n` of a transversal gadget. -/
theorem getD_tr (f : ℕ → Op) {n : ℕ} (hn : n < 7) : (tr f).getD n (.restG 0) = f n := by
  simp [tr, hn]

/-- **The gadget of a location after its attempt, on a qubit of the location**: it acts on every
qubit of its data block, first with the transversal gate, or with a wait for a preparation. -/
theorem exists_gad {j : L} {op : CSSTower.Op Q} (hj : P.lookup j = some op) {a : Q}
    (ha : a ∈ op.supp) (i : Fin 7) : ∃ g : Fin (gadLen (P.lookup j)),
      g.val = gadOff op + i.val ∧ (Sum.inl a, i) ∈ (siteLoc P β zf (DagExRec.Site.gad j g)).supp ∧
      (op.isPrep = true ∨ op = .wait a →
        siteLoc P β zf (DagExRec.Site.gad j g) = .wait (Sum.inl a, i)) ∧
      (op.isMeas = true → (siteLoc P β zf (DagExRec.Site.gad j g)).isMeas = true) := by
  cases op with
  | prep q =>
    obtain rfl : a = q := by simpa [CSSTower.Op.supp] using ha
    have hlen : gadLen (P.lookup j) = 64 := by rw [hj]; rfl
    refine ⟨⟨50 + i.val, by omega⟩, rfl, ?_⟩
    have e : siteLoc P β zf (DagExRec.Site.gad j ⟨50 + i.val, by omega⟩) =
        .wait (Sum.inl a, i) := by
      rw [siteLoc_gad hj, gadOps_prep]
      rcases (late_prepOps (β j) i.val i.isLt).1 with e | e <;> simp only [e] <;>
        simp [Op.place, at7_of_lt _ i.isLt, gadBlk]
    simp [e, CSSTower.Op.supp, CSSTower.Op.isMeas]
  | cnot c t hct =>
    have hlen : gadLen (P.lookup j) = 7 := by rw [hj]; rfl
    refine ⟨⟨i.val, by omega⟩, by simp [gadOff, CSSTower.Op.isPrep], ?_, ?_, ?_⟩
    · rw [siteLoc_gad hj, gadOps_cnot, cnotOps, getD_tr _ i.isLt, mem_supp_place]
      simp only [CSSTower.Op.supp, List.mem_cons, List.not_mem_nil, or_false] at ha
      simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, at7_of_lt _ i.isLt, at7_seven_add _ i.isLt, gadBlk,
        Prod.mk.injEq, and_true, Sum.inl.injEq, ↓reduceIte, one_ne_zero]
      rcases ha with rfl | rfl <;> cases β j <;> simp
    · simp [CSSTower.Op.isPrep]
    · simp [CSSTower.Op.isMeas]
  | meas q =>
    obtain rfl : a = q := by simpa [CSSTower.Op.supp] using ha
    have hlen : gadLen (P.lookup j) = 7 := by rw [hj]; rfl
    refine ⟨⟨i.val, by omega⟩, by simp [gadOff, CSSTower.Op.isPrep], ?_⟩
    have e : siteLoc P β zf (DagExRec.Site.gad j ⟨i.val, by omega⟩) = .meas (Sum.inl a, i) := by
      rw [siteLoc_gad hj, gadOps_meas, measOps, getD_tr _ i.isLt]
      cases β j <;> simp [Op.place, at7_of_lt _ i.isLt, gadBlk]
    simp [e, CSSTower.Op.supp, CSSTower.Op.isMeas, CSSTower.Op.isPrep]
  | wait q =>
    obtain rfl : a = q := by simpa [CSSTower.Op.supp] using ha
    have hlen : gadLen (P.lookup j) = 7 := by rw [hj]; rfl
    refine ⟨⟨i.val, by omega⟩, by simp [gadOff, CSSTower.Op.isPrep], ?_⟩
    have e : siteLoc P β zf (DagExRec.Site.gad j ⟨i.val, by omega⟩) = .wait (Sum.inl a, i) := by
      rw [siteLoc_gad hj, gadOps_wait, waitOps, getD_tr _ i.isLt]
      simp [Op.place, at7_of_lt _ i.isLt, gadBlk]
    simp [e, CSSTower.Op.supp, CSSTower.Op.isMeas, CSSTower.Op.isPrep]

/-- **The qubits of the gadget of a location after its attempt** are those of its data blocks; the
gadgets without attempt act once on each. -/
theorem supp_gad {j : L} {op : CSSTower.Op Q} (hj : P.lookup j = some op)
    {g : Fin (gadLen (P.lookup j))} (hg : op.isPrep = true → 50 ≤ g.val) {q : FQ P}
    (hq : q ∈ (siteLoc P β zf (DagExRec.Site.gad j g)).supp) :
    ∃ a ∈ op.supp, ∃ i : Fin 7, q = (Sum.inl a, i) ∧ gadOff op + i.val ≤ g.val ∧
      (op.isPrep = false → g.val = i.val) ∧
      ((siteLoc P β zf (DagExRec.Site.gad j g)).isMeas = true → op.isMeas = true) := by
  rw [siteLoc_gad hj] at hq ⊢
  obtain ⟨n, hn, rfl⟩ := (mem_supp_place _ _).mp hq
  have hg' := g.isLt
  cases op with
  | prep q =>
    have hlen : gadLen (P.lookup j) = 64 := by rw [hj]; rfl
    have hg1 := hg rfl
    refine ⟨q, by simp [CSSTower.Op.supp], ?_⟩
    simp only [gadOps_prep] at hn ⊢
    obtain ⟨i, hi, e⟩ : ∃ i : Fin 7, 50 + i.val ≤ g.val ∧
        ((prepOps (β j)).getD g (.restG 0) = .restG i ∨
          (prepOps (β j)).getD g (.restG 0) = .restM i) := by
      by_cases h : g.val < 57
      · refine ⟨⟨g.val - 50, by omega⟩, by simp only; omega, ?_⟩
        have := (late_prepOps (β j) (g.val - 50) (by omega)).1
        rwa [show 50 + (g.val - 50) = g.val by omega] at this
      · refine ⟨⟨g.val - 57, by omega⟩, by simp only; omega, Or.inl ?_⟩
        have := (late_prepOps (β j) (g.val - 57) (by omega)).2
        rwa [show 57 + (g.val - 57) = g.val by omega] at this
    refine ⟨i, ?_, hi, by simp [CSSTower.Op.isPrep], ?_⟩
    · obtain rfl : n = i.val := by
        rcases e with e | e <;> rw [e] at hn <;> simpa [Op.qubits] using hn
      simp [at7_of_lt _ i.isLt, gadBlk]
    · rcases e with e | e <;> rw [e] <;> simp [Op.place, CSSTower.Op.isMeas]
  | cnot c t hct =>
    have hlen : gadLen (P.lookup j) = 7 := by rw [hj]; rfl
    have hg7 : g.val < 7 := by omega
    simp only [gadOps_cnot, cnotOps, getD_tr _ hg7, Op.qubits, List.mem_cons, List.not_mem_nil,
      or_false] at hn ⊢
    have hm : ((Op.cnot g.val (7 + g.val)).place (at7 (gadBlk (Lk := Lnk P) j (β j)
        (.cnot c t hct)))).isMeas = false := by
      simp only [Op.place]
      split_ifs <;> rfl
    rw [hm]
    rcases hn with rfl | rfl
    · refine ⟨if β j then t else c, by cases β j <;> simp [CSSTower.Op.supp], ⟨g.val, hg7⟩, ?_,
        by simp [gadOff, CSSTower.Op.isPrep], by simp, by simp⟩
      simp [at7_of_lt _ hg7, gadBlk]
    · refine ⟨if β j then c else t, by cases β j <;> simp [CSSTower.Op.supp], ⟨g.val, hg7⟩, ?_,
        by simp [gadOff, CSSTower.Op.isPrep], by simp, by simp⟩
      simp [at7_seven_add _ hg7, gadBlk]
  | meas q =>
    have hlen : gadLen (P.lookup j) = 7 := by rw [hj]; rfl
    have hg7 : g.val < 7 := by omega
    obtain rfl : n = g.val := by
      rw [gadOps_meas, measOps, getD_tr _ hg7] at hn
      cases hb : β j <;> simpa [hb, Op.qubits] using hn
    refine ⟨q, by simp [CSSTower.Op.supp], ⟨g.val, hg7⟩, by simp [at7_of_lt _ hg7, gadBlk],
      by simp [gadOff, CSSTower.Op.isPrep], by simp, fun _ => rfl⟩
  | wait q =>
    have hlen : gadLen (P.lookup j) = 7 := by rw [hj]; rfl
    have hg7 : g.val < 7 := by omega
    rw [gadOps_wait, waitOps, getD_tr _ hg7] at hn ⊢
    obtain rfl : n = g.val := by simpa [Op.qubits] using hn
    refine ⟨q, by simp [CSSTower.Op.supp], ⟨g.val, hg7⟩, by simp [at7_of_lt _ hg7, gadBlk],
      by simp [gadOff, CSSTower.Op.isPrep], by simp, by simp [Op.place, CSSTower.Op.isMeas]⟩

end Sites

end Compile

end AGP
