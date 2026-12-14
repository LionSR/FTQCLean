/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSLine
import FTQCLean.FT.Tower.BaconShor5Threshold

/-!
# The `[[25, 1, 5]]` tower on a single line

This file proves a threshold theorem for CSS circuits on a single line of qubits, with
nearest-neighbour `CNOT`s and plain SWAP gates. It follows Gottesman, Section 15.2.2, p. 284:
"give up on the safe SWAP … a single faulty SWAP gate can create two errors in a block … a
distance 5 code". It is the quantum analogue of `LineBitTower.line_toleratesRate_five`. Every level
is the line conversion (`CSSLine.lineConv`) of `FT(C)` for the `[[25, 1, 5]]` Bacon–Shor code
(`FTQCLean.FT.Tower.BaconShor5Tower`).

## Main results

* `ftC`, `ftC_outcome`, `levelReduction'`: the *compact* `FT(C)`. Each block has 26 sites: 25
  data qubits and one ancilla site, which every check of the EC gadgets of the block prepares,
  uses and measures. It has the same locations, outcome function and level reduction as
  `BS5Tower.ft`. The occupancy relation `RelO` tracks this moving to fewer qubits.
* `e26`: the line placement. The site `i` of block `q` goes to `i + 26 e(q)`.
* `attOK`: if the `CNOT`s of `C` act on neighbours of the line, every SWAP fault can be charged
  inside one cell. Moving a transversal `CNOT` passes data qubits of the same gadget, and the
  next or previous location acting on them belongs to that gadget. It also passes ancilla sites,
  whose errors are erased by the next preparation. Moving a check `CNOT` passes data qubits of
  its own block, and rounds 0 and 8 of the same EC gadget act on them. No idle locations are
  needed.
* `card_fiber_le`: a location of `FT(C)` is a parent of at most `1440 · 151` line locations. A
  cell has at most 1440 locations (`card_cellOf_le`), and a routed block at most 151
  (walks of at most 25 sites).
* `lineLevelReduction`, `enumerator_lineLevelReduction_le`: one level reduces the rate `q ≤ 1` to
  `c q²` with `c = C(5785, 3) · (1440 · 151)³`. A malignant triple needs `⌈3/2⌉ = 2` faults.
* `lineTower`, `lineNN_lineTower`, `noisy_lineTower_ideal`: the tower on a single line. Every
  level acts on neighbours of the line and computes the ideal outcome distribution of the logical
  circuit.
* `lineTower_statDist_le`: for `p ≤ 1/c`, the level `l` is within `T (c p)^(2^l) / c` of the ideal
  outcome distribution.
* `lineTower_toleratesRate`, `lineTower_toleratesRate'`: every rate with `c p < 1` is tolerated,
  in particular every `p ≤ 10⁻²⁷`.
* `lineLocalize_toleratesRate`: every CSS circuit, laid out on a line by SWAPs, is tolerated.
  `bell_line_toleratesRate` is the concrete instance for the Bell circuit.

## Model and restrictions

The model is CSS circuits (prepare, `CNOT`, measure, wait) under adversarial local stochastic
Pauli noise. Each of the three `CNOT`s of a SWAP is a faulty location. The gadgets are the
transversal ones of `BS5Tower` and the 9-round EC gadget with a window decoder. The constant
`c ≈ 3.3 · 10²⁶` is far from optimal: it comes from the crude count `C(#exRec, 3) B³` with the
fiber bound `B = 1440 · 151`.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.2.2 (p. 284) and
  Section 16.3 (gadgets with a spread); Lemma 14.5, Theorem 14.6 and eqs. (14.55)–(14.58) for the
  tower.
-/

open Finset BS5Tower CSSLine
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg
  blockProg_fst bw card_exRec_le card_ft_le card_tower_le ecProg ecProg_fst ec_ne_of_snd_ne
  ec_x ecsOf ecs_x es es_injective exists_sim fR finish_bad finish_good ft ftBasis ftBasis_dual
  ftProg ft_basis ft_outcome ft_prog ft_readout gadOp gadProg good_cnot good_meas good_prep
  good_wait gs gs_injective ideal_ft inv_init inv_step levelReduction mem_dite_ecProg mem_ecProg
  mem_ecsOf mem_ecsOf_of mem_ftProg nodup_blockProg nodup_ecProg nodup_ecsOf nodup_ftProg
  noisy_tower_ideal owner owner_of_mem_block piHom piHom_surjective sim_pic tower towerThreshold
  tower_statDist_le tower_succ tower_toleratesRate tower_zero trEC trEC_rel trEcs trEcs_rel trGad
  trGad_reg_ne trGad_reg_self trGad_rel trStep track track_add track_congr

set_option synthInstance.maxSize 1024

namespace BS5Line

/-! ### Moving a program to fewer qubits -/

section Occ

variable {A B L : Type} [DecidableEq B] (σ : A → B)

/-- **A location moved to the sites `B`** by the map `σ` (a `CNOT` whose two qubits land on the
same site, which the occupancy condition excludes, becomes a wait). -/
def cmap : Op A → Op B
  | .prep q => .prep (σ q)
  | .cnot a b _ => if h : σ a = σ b then .wait (σ a) else .cnot (σ a) (σ b) h
  | .meas q => .meas (σ q)
  | .wait q => .wait (σ q)

/-- The occupants after a location: a preparation makes its qubit the occupant of its site. -/
def nextOcc (o : B → Option A) : Op A → B → Option A
  | .prep q => Function.update o (σ q) (some q)
  | _ => o

/-- **A location acts on occupants**: the qubits of a location other than a preparation occupy
their sites. -/
def OpOK (o : B → Option A) : Op A → Prop
  | .prep _ => True
  | .cnot a b _ => o (σ a) = some a ∧ o (σ b) = some b
  | .meas q => o (σ q) = some q
  | .wait q => o (σ q) = some q

/-- Every location of a list acts on occupants. -/
def OKList : (B → Option A) → List (Op A) → Prop
  | _, [] => True
  | o, op :: ops => OpOK σ o op ∧ OKList (nextOcc σ o op) ops

/-- The occupants after a list of locations. -/
def occAfter : (B → Option A) → List (Op A) → B → Option A
  | o, [] => o
  | o, op :: ops => occAfter (nextOcc σ o op) ops

/-- **A state on the sites read as a state on the qubits**: the same record, and every occupant
on its site with its bit. -/
def RelO (o : B → Option A) (s' : PSt B L) (s : PSt A L) : Prop :=
  s'.r = s.r ∧ ∀ b a, o b = some a → σ a = b ∧ s'.v b = s.v a

theorem okList_append (o : B → Option A) :
    ∀ ops ops' : List (Op A), OKList σ (occAfter σ o ops) ops' → OKList σ o ops →
      OKList σ o (ops ++ ops')
  | [], _, h', _ => h'
  | _ :: ops, ops', h', h => ⟨h.1, okList_append _ ops ops' h' h.2⟩

theorem occAfter_append (o : B → Option A) :
    ∀ ops ops' : List (Op A),
      occAfter σ o (ops ++ ops') = occAfter σ (occAfter σ o ops) ops'
  | [], _ => rfl
  | _ :: ops, ops' => occAfter_append _ ops ops'

theorem relO_step [DecidableEq A] [DecidableEq L] {o : B → Option A} {op : Op A}
    (hok : OpOK σ o op) (b : Bool) (l : L) (f : PF) (w : Bool) {s' : PSt B L} {s : PSt A L}
    (h : RelO σ o s' s) :
    RelO σ (nextOcc σ o op) (step b l (cmap σ op) f w s') (step b l op f w s) := by
  obtain ⟨hr, hv⟩ := h
  have hne : ∀ {b' a' q}, o b' = some a' → b' ≠ σ q → a' ≠ q := fun hb hq ha =>
    hq (ha ▸ (hv _ _ hb).1.symm)
  cases op with
  | prep q =>
    refine ⟨hr, fun b' a' hb' => ?_⟩
    simp only [nextOcc, Function.update_apply] at hb'
    split_ifs at hb' with hq
    · cases hb'
      subst hq
      cases b <;> simp [step, cmap]
    · obtain ⟨h1, h2⟩ := hv b' a' hb'
      have ha := hne hb' hq
      cases b <;> simp [step, cmap, hq, ha, h1, h2]
  | cnot a c hac =>
    obtain ⟨ha, hc⟩ := hok
    have hσ : σ a ≠ σ c := fun he => hac (Option.some_injective _ (ha.symm.trans (he ▸ hc)))
    have hva := (hv _ _ ha).2
    have hvc := (hv _ _ hc).2
    refine ⟨?_, fun b' a' hb' => ?_⟩
    · cases b <;> simp [step, cmap, hσ, hr]
    · obtain ⟨h1, h2⟩ := hv b' a' hb'
      refine ⟨h1, ?_⟩
      by_cases hba : b' = σ a
      · subst hba
        have : a' = a := Option.some_injective _ (hb'.symm.trans ha)
        subst this
        cases b <;> simp [step, cmap, hσ, hva, hvc, hac]
      · by_cases hbc : b' = σ c
        · subst hbc
          have : a' = c := Option.some_injective _ (hb'.symm.trans hc)
          subst this
          cases b <;> simp [step, cmap, hσ, hva, hvc]
        · have h3 := hne hb' hba
          have h4 := hne hb' hbc
          cases b <;> simp [step, cmap, hσ, hba, hbc, h3, h4, h2]
  | meas q =>
    have hq : o (σ q) = some q := hok
    have hvq := (hv _ _ hq).2
    refine ⟨?_, fun b' a' hb' => ?_⟩
    · cases b <;> simp [step, cmap, hr, hvq]
    · obtain ⟨h1, h2⟩ := hv b' a' hb'
      refine ⟨h1, ?_⟩
      by_cases hbq : b' = σ q
      · subst hbq
        have : a' = q := Option.some_injective _ (hb'.symm.trans hq)
        subst this
        cases b <;> simp [step, cmap, hvq]
      · have h3 := hne hb' hbq
        cases b <;> simp [step, cmap, hbq, h3, h2]
  | wait q =>
    have hq : o (σ q) = some q := hok
    have hvq := (hv _ _ hq).2
    refine ⟨?_, fun b' a' hb' => ?_⟩
    · cases b <;> simp [step, cmap, hr]
    · obtain ⟨h1, h2⟩ := hv b' a' hb'
      refine ⟨h1, ?_⟩
      by_cases hbq : b' = σ q
      · subst hbq
        have : a' = q := Option.some_injective _ (hb'.symm.trans hq)
        subst this
        cases b <;> simp [step, cmap, hvq]
      · have h3 := hne hb' hbq
        cases b <;> simp [step, cmap, hbq, h3, h2]

/-- **A program moved along `σ` acts as the program**, as long as it acts on occupants. -/
theorem relO_run [DecidableEq A] [DecidableEq L] (β : L → Bool) (F : L → PF) (ω : L → Bool) :
    ∀ (P : List (L × Op A)) {o : B → Option A}, OKList σ o (P.map Prod.snd) →
      ∀ {s' : PSt B L} {s : PSt A L}, RelO σ o s' s →
        RelO σ (occAfter σ o (P.map Prod.snd))
          (run β (P.map fun x => (x.1, cmap σ x.2)) F ω s') (run β P F ω s)
  | [], _, _, _, _, h => h
  | x :: P, _, hok, _, _, h => by
    simp only [List.map_cons, run_cons]
    exact relO_run β F ω P hok.2 (relO_step σ hok.1 _ _ _ _ h)

theorem mem_supp_cmap {op : Op A} {q : A} (h : q ∈ op.supp) : σ q ∈ (cmap σ op).supp := by
  cases op with
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [cmap]
    split_ifs with he
    · rcases h with rfl | rfl
      · simp [Op.supp]
      · simp [Op.supp, he]
    · rcases h with rfl | rfl <;> simp [Op.supp]
  | _ =>
    simp only [Op.supp, List.mem_singleton] at h
    subst h
    simp [cmap, Op.supp]

theorem supp_cmap_subset {op : Op A} {b : B} (h : b ∈ (cmap σ op).supp) :
    ∃ q ∈ op.supp, σ q = b := by
  cases op with
  | cnot a c hac =>
    simp only [cmap] at h
    split_ifs at h with he
    · simp only [Op.supp, List.mem_singleton] at h
      exact ⟨a, by simp [Op.supp], h.symm⟩
    · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨a, by simp [Op.supp], rfl⟩
      · exact ⟨c, by simp [Op.supp], rfl⟩
  | _ =>
    simp only [cmap, Op.supp, List.mem_singleton] at h
    subst h
    exact ⟨_, by simp [Op.supp], rfl⟩

end Occ

/-! ### The structure of `FT(C)` -/

section Struct

theorem chkProg_eq (c : Chk) : chkProg c = [((c, 0), chkOp c 0), ((c, 1), chkOp c 1),
    ((c, 2), chkOp c 2), ((c, 3), chkOp c 3)] := rfl

/-- **The EC gadget is a sequence of gauge checks**: a property of lists closed under
concatenation and true for every check holds for the EC gadget. -/
theorem ecOpsL_ind (Pr : List (ELab × Op EQ) → Prop) (h0 : Pr [])
    (happ : ∀ A B, Pr A → Pr B → Pr (A ++ B)) (hc : ∀ c, Pr (chkProg c)) : Pr ecOpsL := by
  have hflat : ∀ cs : List Chk, Pr (cs.flatMap chkProg) := by
    intro cs
    induction cs with
    | nil => exact h0
    | cons c cs ih => rw [List.flatMap_cons]; exact happ _ _ (hc c) ih
  have hup : ∀ n, Pr (ecUpTo n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact happ _ _ ih (happ _ _ (hflat _) (hflat _))
  exact hup 9

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **`FT(C)` is a sequence of gadgets and EC gadgets.** -/
theorem ftProg_ind (Pr : List (Site P × Op (BQ P)) → Prop) (h0 : Pr [])
    (happ : ∀ A B, Pr A → Pr B → Pr (A ++ B)) (hgad : ∀ l op, Pr (gadProg P l op))
    (hec : ∀ k, Pr (ecProg P k)) : ∀ P' : List (L × Op Q), Pr (P'.flatMap (blockProg P)) := by
  have hecs : ∀ (l : L) (qs : List Q), Pr (ecsOf P l qs) := by
    intro l qs
    induction qs with
    | nil => exact h0
    | cons q qs ih =>
      rw [ecsOf, List.flatMap_cons]
      refine happ _ _ ?_ ih
      split_ifs
      · exact hec _
      · exact h0
  intro P'
  induction P' with
  | nil => exact h0
  | cons x P' ih => rw [List.flatMap_cons]; exact happ _ _ (happ _ _ (hgad _ _) (hecs _ _)) ih

end Struct

/-! ### `FT(C)` with one ancilla site per block -/

section Compact

/-- The positions of a block, numbered. -/
def idx : Pos ≃ Fin 25 := finProdFinEquiv

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **The sites of a block**: the ancilla site `0` and the data sites `1, …, 25`. Every check of
every EC gadget of the block uses the ancilla site. -/
def σB : BQ P → Q × Fin 26
  | .inl (q, p) => (q, (idx p).succ)
  | .inr (k, _) => (k.val.2, 0)

variable {P}

/-- Every data qubit occupies its site. -/
def InvD (o : Q × Fin 26 → Option (BQ P)) : Prop :=
  ∀ q p, o (q, (idx p).succ) = some (.inl (q, p))

/-- **A list of locations keeps the data on their sites** and acts on occupants. -/
def GoodOps (ops : List (Op (BQ P))) : Prop :=
  ∀ o, InvD o → OKList (σB P) o ops ∧ InvD (occAfter (σB P) o ops)

theorem goodOps_nil : GoodOps (P := P) [] := fun _ h => ⟨trivial, h⟩

theorem goodOps_append {A B : List (Op (BQ P))} (hA : GoodOps A) (hB : GoodOps B) :
    GoodOps (A ++ B) := by
  intro o ho
  obtain ⟨h1, h2⟩ := hA o ho
  obtain ⟨h3, h4⟩ := hB _ h2
  exact ⟨okList_append _ o A B h3 h1, by rw [occAfter_append]; exact h4⟩

theorem goodOps_gadOp (op : Op Q) (p : Pos) : GoodOps [gadOp P op p] := by
  intro o ho
  cases op with
  | prep q =>
    refine ⟨⟨trivial, trivial⟩, fun q' p' => ?_⟩
    simp only [gadOp, occAfter, nextOcc, σB, Function.update_apply, Prod.mk.injEq]
    split_ifs with h
    · obtain ⟨rfl, h2⟩ := h
      rw [Fin.succ_inj, idx.injective.eq_iff] at h2
      rw [h2]
    · exact ho q' p'
  | cnot a c h => exact ⟨⟨⟨ho a p, ho c p⟩, trivial⟩, ho⟩
  | meas q => exact ⟨⟨ho q p, trivial⟩, ho⟩
  | wait q => exact ⟨⟨ho q p, trivial⟩, ho⟩

theorem goodOps_map_gadOp (op : Op Q) : ∀ ps : List Pos, GoodOps (ps.map (gadOp P op))
  | [] => goodOps_nil
  | p :: ps => goodOps_append (goodOps_gadOp op p) (goodOps_map_gadOp op ps)

theorem goodOps_chk (k : Lnk P) (q : Q) (c : Chk) :
    GoodOps ((chkProg c).map fun x => x.2.map (ιE P q k) (ιE_injective P q k)) := by
  intro o ho
  have hd : ∀ (q' : Q) (p : Pos), Function.update o (k.val.2, 0) (some (.inr (k, c)))
      (q', (idx p).succ) = some (.inl (q', p)) := fun q' p => by
    rw [Function.update_of_ne fun h => Fin.succ_ne_zero _ (congrArg Prod.snd h)]
    exact ho q' p
  have ha : Function.update o (k.val.2, 0) (some (.inr (k, c))) (k.val.2, 0) = some (.inr (k, c)) :=
    Function.update_self _ _ _
  exact ⟨⟨trivial, ⟨hd _ _, ha⟩, ⟨hd _ _, ha⟩, ha, trivial⟩, hd⟩

theorem goodOps_ecProg (k : Lnk P) : GoodOps ((ecProg P k).map Prod.snd) := by
  rw [ecProg, List.map_map]
  refine ecOpsL_ind (fun A => GoodOps (A.map _)) goodOps_nil (fun A B hA hB => ?_)
    (goodOps_chk k k.val.2)
  rw [List.map_append]
  exact goodOps_append hA hB

theorem goodOps_ftProg : GoodOps ((ftProg P).map Prod.snd) := by
  refine ftProg_ind (fun A => GoodOps (A.map Prod.snd)) goodOps_nil (fun A B hA hB => ?_)
    (fun l op => ?_) goodOps_ecProg P
  · rw [List.map_append]
    exact goodOps_append hA hB
  · rw [gadProg, List.map_map]
    exact goodOps_map_gadOp op posList

/-- The initial occupants: every data qubit on its site, the ancilla sites empty. -/
def occ₀ (x : Q × Fin 26) : Option (BQ P) :=
  if h : x.2 = 0 then none else some (.inl (x.1, idx.symm (x.2.pred h)))

theorem invD_occ₀ : InvD (occ₀ (P := P)) := by
  intro q p
  simp [occ₀, Fin.succ_ne_zero]

theorem relO_occ₀ : RelO (σB P) (occ₀ (P := P)) (0 : PSt (Q × Fin 26) (Site P))
    (0 : PSt (BQ P) (Site P)) := by
  refine ⟨rfl, fun b a h => ⟨?_, rfl⟩⟩
  simp only [occ₀] at h
  split_ifs at h with h0
  cases h
  simp [σB, Fin.succ_pred]

variable {Out : Type}

/-- **`FT(C)` with one ancilla site per block** (Gottesman, Section 15.2: the ancillas of the EC
gadgets reuse the site next to their data block). The locations, bases and readout are those of
`FT(C)`; every check prepares the ancilla site anew. -/
noncomputable def ftC (o : Bool) (C : Circuit Out) : Circuit Out where
  Q := C.Q × Fin 26
  L := Site C.prog
  prog := (ftProg C.prog).map fun x => (x.1, cmap (σB C.prog) x.2)
  nodup := by
    rw [List.map_map]
    exact nodup_ftProg C.nodup
  complete := by
    intro s
    rw [List.map_map]
    exact mem_ftProg C.complete s
  basis := (ft o C).basis
  readout := (ft o C).readout

theorem ftC_record (o : Bool) (C : Circuit Out) (F : Site C.prog → Fault)
    (ω : Site C.prog → Bool) : (ftC o C).record F ω = (ft o C).record F ω := by
  funext s
  have h := fun β F' => (relO_run (σB C.prog) β F' ω (ftProg C.prog)
    ((goodOps_ftProg (P := C.prog)) _ invD_occ₀).1 relO_occ₀).1
  have hx : ((ftC o C).xRun F ω).r = ((ft o C).xRun F ω).r := h _ _
  have hz : ((ftC o C).zRun F ω).r = ((ft o C).zRun F ω).r := h _ _
  simp only [Circuit.record, hx, hz]
  rfl

theorem ftC_outcome (o : Bool) (C : Circuit Out) (F : Site C.prog → Fault)
    (ω : Site C.prog → Bool) : (ftC o C).outcome F ω = (ft o C).outcome F ω := by
  unfold Circuit.outcome
  rw [ftC_record]
  rfl

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for the compact `FT(C)`**: that of `FT(C)` (`BS5Tower.levelReduction`), the
outcome distributions being equal. -/
noncomputable def levelReduction' (o : Bool) (C : Circuit Out) :
    LevelReduction (noisy (ftC o C)) (noisy C) where
  bad Φ := badS C.nodup Φ
  malignant j :=
    ((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => Pos) j fun _ => false).powersetCard 3
  sim {Φ} F := by
    obtain ⟨G, hG, h, hout⟩ := exists_sim o C (Φ := Φ) F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change lawOf (C.outcome G) = lawOf ((ftC o C).outcome F.val)
    have e : (ftC o C).outcome F.val = fun ω : Site C.prog → Bool =>
        C.outcome G (piHom C.prog C.basis o ω + h) := funext fun ω =>
      (ftC_outcome o C _ ω).trans (hout ω)
    rw [e]
    exact (lawOf_comp_add (piHom C.prog C.basis o) (piHom_surjective C.basis o) h
      (C.outcome G)).symm
  exists_disjoint_witness Φ := (wir C.nodup).exists_disjoint_witness_full (t := 2) Φ

theorem ideal_ftC (o : Bool) (C : Circuit Out) : (noisy (ftC o C)).ideal = (noisy C).ideal := by
  obtain ⟨G, hG, h, hout⟩ := exists_sim o C (Φ := ∅) (F := 0) fun _ _ => rfl
  have hbad : badS C.nodup (∅ : Finset (ft o C).L) = ∅ := badS_empty C.nodup
  have hG0 : G = 0 := funext fun l => hG l (by rw [hbad]; exact Finset.notMem_empty l)
  change lawOf ((ftC o C).outcome 0) = lawOf (C.outcome 0)
  have e : (ftC o C).outcome 0 = fun ω : Site C.prog → Bool =>
      C.outcome G (piHom C.prog C.basis o ω + h) := funext fun ω =>
    (ftC_outcome o C _ ω).trans (hout ω)
  rw [e, ← hG0]
  exact lawOf_comp_add (piHom C.prog C.basis o) (piHom_surjective C.basis o) h (C.outcome G)

end Compact

/-! ### The structure of the compact `FT(C)` -/

section Place

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

variable (P) in
/-- A location of `FT(C)` moved to the sites of its block. -/
abbrev gC (x : Site P × Op (BQ P)) : Site P × Op (Q × Fin 26) :=
  (x.1, cmap (σB P) x.2)

theorem mem_supp_map {A B : Type} {ι : A → B} {hι : Function.Injective ι} {op : Op A} {q : A}
    (h : q ∈ op.supp) : ι q ∈ (op.map ι hι).supp := by
  cases op with
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Op.map, Op.supp]
  | _ =>
    simp only [Op.supp, List.mem_singleton] at h
    subst h
    simp [Op.map, Op.supp]

theorem eq_chkOp_of_mem_ecOpsL {y : ELab × Op EQ} (hy : y ∈ ecOpsL) : y.2 = chkOp y.1.1 y.1.2 :=
  ecOpsL_ind (fun A => ∀ y ∈ A, y.2 = chkOp y.1.1 y.1.2) (by simp)
    (fun _ _ hA hB y hy => (List.mem_append.mp hy).elim (hA y) (hB y))
    (fun c y hy => by
      rw [chkProg_eq] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> rfl) y hy

theorem mem_ecUpTo_of_mem_roundOps : ∀ (n : ℕ) {r : Fin 9} {y : ELab × Op EQ}, (r : ℕ) < n →
    n ≤ 9 → y ∈ roundOps r → y ∈ ecUpTo n
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, r, y, h, hn, hy => by
    rw [ecUpTo, List.mem_append]
    by_cases hr : (r : ℕ) = n
    · right
      have : rd n = r := Fin.ext (by rw [rd_val (by omega), hr])
      rw [this]
      exact hy
    · exact Or.inl (mem_ecUpTo_of_mem_roundOps n (by omega) (by omega) hy)

theorem mem_ecOpsL_of_mem_roundOps {r : Fin 9} {y : ELab × Op EQ} (hy : y ∈ roundOps r) :
    y ∈ ecOpsL :=
  mem_ecUpTo_of_mem_roundOps 9 r.isLt le_rfl hy

/-- **Every round of the EC gadget acts on every data qubit.** -/
theorem touch_roundOps (r : Fin 9) (p : Pos) : ∃ y ∈ roundOps r, Sum.inl p ∈ y.2.supp := by
  obtain ⟨i, m⟩ := p
  have hc : ∀ kk : Fin 4, ((r, false, kk, m) : Chk) ∈ halfList r false := fun kk =>
    List.mem_map.mpr ⟨(kk, m), List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩,
      rfl⟩
  have hmem : ∀ (c : Chk) (j : Fin 4), c ∈ halfList r false → ((c, j), chkOp c j) ∈ roundOps r :=
    fun c j h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, h, by
      rw [chkProg_eq]; fin_cases j <;> simp⟩)
  by_cases hi : (i : ℕ) < 4
  · refine ⟨_, hmem _ 1 (hc ⟨i, hi⟩), ?_⟩
    simp only [chkOp, Op.supp, p1, cell, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      Sum.inl.injEq, Prod.mk.injEq, and_true, reduceCtorEq, List.not_mem_nil, or_false]
    exact Fin.ext rfl
  · refine ⟨_, hmem _ 2 (hc 3), ?_⟩
    simp only [chkOp, Op.supp, p2, cell, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      Sum.inl.injEq, Prod.mk.injEq, and_true, reduceCtorEq, List.not_mem_nil, or_false]
    exact Fin.ext (by simp; omega)

theorem ecsOf_ind (Pr : List (Site P × Op (BQ P)) → Prop) (h0 : Pr [])
    (happ : ∀ A B, Pr A → Pr B → Pr (A ++ B)) (hec : ∀ k, Pr (ecProg P k)) (l : L) :
    ∀ qs : List Q, Pr (ecsOf P l qs)
  | [] => h0
  | q :: qs => by
    rw [ecsOf, List.flatMap_cons]
    refine happ _ _ ?_ (ecsOf_ind Pr h0 happ hec l qs)
    split_ifs
    · exact hec _
    · exact h0

/-- **The locations of the compact `FT(C)`**: a location of the gadget of a location `x₀` of `C`,
or of the EC gadget of an outgoing link of `x₀`. -/
theorem mem_ftProgC {x : Site P × Op (Q × Fin 26)} (hx : x ∈ (ftProg P).map (gC P)) :
    ∃ x₀ ∈ P, (∃ p, x = gC P (gs P x₀.1 p, gadOp P x₀.2 p)) ∨
      ∃ k : Lnk P, k.val.1 = x₀.1 ∧ k.val.2 ∈ x₀.2.supp ∧ ∃ y ∈ ecOpsL,
        x = gC P (es P k y.1, y.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k)) := by
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
  obtain ⟨x₀, hx₀, hb⟩ := List.mem_flatMap.mp hx'
  refine ⟨x₀, hx₀, ?_⟩
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hb
    exact Or.inl ⟨p, rfl⟩
  · obtain ⟨q, hq, hb⟩ := List.mem_flatMap.mp hb
    split_ifs at hb with hl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact Or.inr ⟨⟨(x₀.1, q), hl⟩, rfl, hq, y, hy, rfl⟩
    · simp at hb

theorem notMem_supp_gad {l : L} {op : Op Q} {z : Site P × Op (Q × Fin 26)}
    (hz : z ∈ (gadProg P l op).map (gC P)) (q : Q) : ((q, 0) : Q × Fin 26) ∉ z.2.supp := by
  intro h
  obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hz'
  obtain ⟨u, hu, hue⟩ := supp_cmap_subset (σB P) h
  have : ∃ q' p', u = .inl (q', p') := by
    cases op <;> simp only [gadOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu <;>
      rcases hu with rfl | rfl <;>
      exact ⟨_, _, rfl⟩
  obtain ⟨q', p', rfl⟩ := this
  exact Fin.succ_ne_zero _ (congrArg Prod.snd hue)

/-- **An error on an ancilla site is erased by the next check of its block.** -/
theorem kills_ecProg (k : Lnk P) (q : Q) :
    Kills ((q, 0) : Q × Fin 26) ((ecProg P k).map (gC P)) := by
  rw [ecProg, List.map_map]
  refine ecOpsL_ind (fun A => Kills ((q, 0) : Q × Fin 26) (A.map _)) trivial
    (fun A B hA hB => by rw [List.map_append]; exact kills_append hA hB) (fun c => ?_)
  have hs : ∀ (p : Pos), ((k.val.2, (idx p).succ) : Q × Fin 26) ≠ (k.val.2, 0) :=
    fun p h => Fin.succ_ne_zero _ (congrArg Prod.snd h)
  by_cases hq : q = k.val.2
  · subst hq
    simp [Kills, chkProg_eq, chkOp, Op.map, ιE, cmap, σB, Op.supp]
  · have hq' : ∀ i : Fin 26, ((q, 0) : Q × Fin 26) ≠ (k.val.2, i) :=
      fun i h => hq (congrArg Prod.fst h)
    refine kills_of_notMem fun z hz => ?_
    simp only [chkProg_eq, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      simp [chkOp, Op.map, ιE, cmap, σB, Op.supp, hs, hq']

theorem kills_ecsOf (l : L) (qs : List Q) (q : Q) :
    Kills ((q, 0) : Q × Fin 26) ((ecsOf P l qs).map (gC P)) :=
  ecsOf_ind (fun A => Kills ((q, 0) : Q × Fin 26) (A.map (gC P))) trivial
    (fun A B hA hB => by rw [List.map_append]; exact kills_append hA hB)
    (fun k => kills_ecProg k q) l qs

theorem kills_blocks (q : Q) (P' : List (L × Op Q)) :
    Kills ((q, 0) : Q × Fin 26) ((P'.flatMap (blockProg P)).map (gC P)) :=
  ftProg_ind (fun A => Kills ((q, 0) : Q × Fin 26) (A.map (gC P))) trivial
    (fun A B hA hB => by rw [List.map_append]; exact kills_append hA hB)
    (fun _ _ => kills_of_notMem fun _ hz => notMem_supp_gad hz q) (fun k => kills_ecProg k q) P'

/-- **The gadget of a location as a segment** of the compact `FT(C)`, followed by locations after
which an error on an ancilla site is erased. -/
theorem seg_gad {x₀ : L × Op Q} (hx₀ : x₀ ∈ P) : ∃ A B, (ftProg P).map (gC P) =
    A ++ (gadProg P x₀.1 x₀.2).map (gC P) ++ B ∧ ∀ q, Kills ((q, 0) : Q × Fin 26) B := by
  obtain ⟨Pre, Post, hP⟩ := List.append_of_mem hx₀
  refine ⟨(Pre.flatMap (blockProg P)).map (gC P), (ecsOf P x₀.1 x₀.2.supp).map (gC P) ++
    (Post.flatMap (blockProg P)).map (gC P), ?_, fun q =>
      kills_append (kills_ecsOf _ _ q) (kills_blocks q Post)⟩
  rw [ftProg, hP, List.flatMap_append, List.flatMap_cons, blockProg]
  simp

/-- **The EC gadget of a link as a segment** of the compact `FT(C)`. -/
theorem seg_ec {x₀ : L × Op Q} (hx₀ : x₀ ∈ P) (k : Lnk P) (hk : k.val.1 = x₀.1)
    (hq : k.val.2 ∈ x₀.2.supp) :
    ∃ A B, (ftProg P).map (gC P) = A ++ (ecProg P k).map (gC P) ++ B := by
  obtain ⟨Pre, Post, hP⟩ := List.append_of_mem hx₀
  obtain ⟨Q₁, Q₂, hQ⟩ := List.append_of_mem hq
  have hk' : BitTower.IsLink (skel P) (x₀.1, k.val.2) := hk ▸ k.property
  have hkk : (⟨(x₀.1, k.val.2), hk'⟩ : Lnk P) = k := Subtype.ext (Prod.ext hk.symm rfl)
  refine ⟨(Pre.flatMap (blockProg P)).map (gC P) ++ (gadProg P x₀.1 x₀.2).map (gC P) ++
    (ecsOf P x₀.1 Q₁).map (gC P), (ecsOf P x₀.1 Q₂).map (gC P) ++
    (Post.flatMap (blockProg P)).map (gC P), ?_⟩
  have e1 : ftProg P = (Pre ++ x₀ :: Post).flatMap (blockProg P) :=
    congrArg (fun P' => P'.flatMap (blockProg P)) hP
  have e2 : ecsOf P x₀.1 x₀.2.supp = ecsOf P x₀.1 Q₁ ++ ecProg P k ++ ecsOf P x₀.1 Q₂ := by
    rw [hQ, ecsOf, List.flatMap_append, List.flatMap_cons, dite_eq_left_of_eq_true (eq_true hk'),
      hkk, List.append_assoc]
    rfl
  rw [e1, List.flatMap_append, List.flatMap_cons, blockProg, e2]
  simp

end Place

/-! ### The `CNOT`s of the compact `FT(C)` and their walks on the line -/

section Walks

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The `CNOT`s of the compact `FT(C)`**: a transversal `CNOT` between the positions `p` of two
blocks, or a `CNOT` of a check from a data site of a block to its ancilla site. -/
theorem cnot_cases {x : Site P × Op (Q × Fin 26)} (hx : x ∈ (ftProg P).map (gC P))
    {a b : Q × Fin 26} {h : a ≠ b} (hc : x.2 = .cnot a b h) :
    (∃ x₀ ∈ P, ∃ (a₀ b₀ : Q) (hab : a₀ ≠ b₀) (p : Pos), x₀.2 = .cnot a₀ b₀ hab ∧
      x = gC P (gs P x₀.1 p, gadOp P x₀.2 p) ∧ a = (a₀, (idx p).succ) ∧
        b = (b₀, (idx p).succ)) ∨
    (∃ x₀ ∈ P, ∃ k : Lnk P, k.val.1 = x₀.1 ∧ k.val.2 ∈ x₀.2.supp ∧ ∃ y ∈ ecOpsL, ∃ pp : Pos,
      x = gC P (es P k y.1, y.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k)) ∧
        a = (k.val.2, (idx pp).succ) ∧ b = (k.val.2, 0)) := by
  obtain ⟨x₀, hx₀, ⟨p, rfl⟩ | ⟨k, hk1, hk2, y, hy, rfl⟩⟩ := mem_ftProgC hx
  · left
    obtain ⟨l₀, op⟩ := x₀
    cases op with
    | cnot a₀ b₀ hab =>
      have hne : ((a₀, (idx p).succ) : Q × Fin 26) ≠ (b₀, (idx p).succ) :=
        fun he => hab (congrArg Prod.fst he)
      simp only [gadOp, cmap, σB, hne, ↓reduceDIte, Op.cnot.injEq] at hc
      exact ⟨_, hx₀, a₀, b₀, hab, p, rfl, rfl, hc.1.symm, hc.2.symm⟩
    | prep q => simp [gadOp, cmap] at hc
    | meas q => simp [gadOp, cmap] at hc
    | wait q => simp [gadOp, cmap] at hc
  · right
    refine ⟨x₀, hx₀, k, hk1, hk2, y, hy, ?_⟩
    have hy2 := eq_chkOp_of_mem_ecOpsL hy
    obtain ⟨⟨c, i⟩, op⟩ := y
    simp only at hy2
    subst hy2
    have hs : ∀ (p : Pos), ((k.val.2, (idx p).succ) : Q × Fin 26) ≠ (k.val.2, 0) :=
      fun p h => Fin.succ_ne_zero _ (congrArg Prod.snd h)
    fin_cases i
    · simp [chkOp, Op.map, cmap] at hc
    · simp only [chkOp, Op.map, ιE, cmap, σB, hs, ↓reduceDIte, Op.cnot.injEq] at hc
      exact ⟨p1 c, rfl, hc.1.symm, hc.2.symm⟩
    · simp only [chkOp, Op.map, ιE, cmap, σB, hs, ↓reduceDIte, Op.cnot.injEq] at hc
      exact ⟨p2 c, rfl, hc.1.symm, hc.2.symm⟩
    · simp [chkOp, Op.map, cmap] at hc

variable {N : ℕ}

/-- **The line placement of the compact `FT(C)`**: the site `i` of the block `q` at
`i + 26 e(q)`. -/
def e26 (e : Q ≃ Fin N) : Q × Fin 26 ≃ Fin (N * 26) :=
  (e.prodCongr (Equiv.refl _)).trans finProdFinEquiv

omit [DecidableEq Q] in
theorem val_e26 (e : Q ≃ Fin N) (x : Q × Fin 26) : (e26 e x : ℕ) = x.2 + 26 * e x.1 := by
  simp [e26, finProdFinEquiv_apply_val]

/-- **The walks of the compact `FT(C)` on the line are short**: at most `25` sites. -/
theorem length_linePath_le (e : Q ≃ Fin N) (hNN : LineNN e P)
    {x : Site P × Op (Q × Fin 26)} (hx : x ∈ (ftProg P).map (gC P)) {a b : Q × Fin 26}
    {h : a ≠ b} (hc : x.2 = .cnot a b h) : (LineBitTower.linePath (e26 e) a b).length ≤ 25 := by
  rw [LineBitTower.length_linePath _ h, val_e26, val_e26]
  rcases cnot_cases hx hc with ⟨x₀, hx₀, a₀, b₀, hab, p, hop, -, rfl, rfl⟩ |
    ⟨x₀, -, k, -, -, y, -, pp, -, rfl, rfl⟩
  · have hadj := hNN x₀ hx₀ a₀ b₀ hab hop
    unfold Geometry.LineAdj at hadj
    simp only
    omega
  · have := (idx pp).isLt
    simp only [Fin.val_succ, Fin.val_zero]
    omega

/-- **The blocks of the line conversion of the compact `FT(C)`** have at most `151` locations. -/
theorem length_blockOf_le (e : Q ≃ Fin N) (hNN : LineNN e P)
    {x : Site P × Op (Q × Fin 26)} (hx : x ∈ (ftProg P).map (gC P)) :
    (blockOf (LineBitTower.linePath (e26 e)) x.2).length ≤ 151 := by
  obtain ⟨l, op⟩ := x
  cases op with
  | cnot a b h =>
    have h1 := length_linePath_le e hNN hx (h := h) rfl
    have h2 := length_routed_le a (LineBitTower.linePath (e26 e) a b) b
    simp only [blockOf]
    omega
  | _ => simp [blockOf]

omit [DecidableEq Q] in
/-- The sites strictly between two sites of one block lie in that block. -/
theorem fst_eq_of_between (e : Q ≃ Fin N) {q : Q} {i j : ℕ} {w : Q × Fin 26}
    (h1 : min (i + 26 * (e q : ℕ)) (j + 26 * e q) < w.2 + 26 * e w.1)
    (h2 : w.2 + 26 * (e w.1 : ℕ) < max (i + 26 * (e q : ℕ)) (j + 26 * e q)) (hi : i < 26)
    (hj : j < 26) : w.1 = q := by
  have := w.2.isLt
  exact e.injective (Fin.ext (by omega))

/-- **Every walk of the line conversion of the compact `FT(C)` can be charged within its cell**:
the walk of a transversal `CNOT` passes data qubits of the same gadget and ancilla sites, whose
next use prepares them; the walk of a `CNOT` of a check passes data qubits of its block, used by
the other rounds of the same EC gadget. -/
theorem attOK (e : Q ≃ Fin N) (hNN : LineNN e P) :
    AttOK (LineBitTower.linePath (e26 e)) ((ftProg P).map (gC P)) SameCell := by
  intro x hx a b h hc w hw
  have hm := LineBitTower.mem_linePath (e := e26 e) h hw
  rw [val_e26, val_e26, val_e26] at hm
  have hw26 := w.2.isLt
  rcases cnot_cases hx hc with ⟨x₀, hx₀, a₀, b₀, hab, p, hop, rfl, rfl, rfl⟩ |
    ⟨x₀, hx₀, k, hk1, hk2, y, hy, pp, rfl, rfl, rfl⟩
  · -- a transversal `CNOT`
    have hadj := hNN x₀ hx₀ a₀ b₀ hab hop
    unfold Geometry.LineAdj at hadj
    simp only [Fin.val_succ] at hm
    have hp := (idx p).isLt
    obtain ⟨A, B, hD, hB⟩ := seg_gad hx₀
    have hxS : gC P (gs P x₀.1 p, gadOp P x₀.2 p) ∈ (gadProg P x₀.1 x₀.2).map (gC P) :=
      List.mem_map_of_mem (List.mem_map.mpr ⟨p, mem_posList p, rfl⟩)
    have hw1 : w.1 = a₀ ∨ w.1 = b₀ := by
      have : (e w.1 : ℕ) = e a₀ ∨ (e w.1 : ℕ) = e b₀ := by omega
      rcases this with h' | h'
      · exact Or.inl (e.injective (Fin.ext h'))
      · exact Or.inr (e.injective (Fin.ext h'))
    by_cases hw0 : w.2 = 0
    · right
      have hw' : w = (w.1, 0) := Prod.ext rfl hw0
      obtain ⟨S₁, S₂, hS⟩ := List.append_of_mem hxS
      refine ⟨A ++ S₁, _, S₂ ++ B, rfl, by rw [hD, hS]; simp, ?_⟩
      rw [hw']
      refine kills_append (kills_of_notMem fun z hz =>
        notMem_supp_gad (l := x₀.1) (op := x₀.2) ?_ w.1) (hB w.1)
      rw [hS]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
    · left
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hw0
      have hj' : idx (idx.symm j) = j := idx.apply_symm_apply j
      have hyS : gC P (gs P x₀.1 (idx.symm j), gadOp P x₀.2 (idx.symm j)) ∈
          (gadProg P x₀.1 x₀.2).map (gC P) :=
        List.mem_map_of_mem (List.mem_map.mpr ⟨_, mem_posList _, rfl⟩)
      have hwy : w ∈ (gC P (gs P x₀.1 (idx.symm j), gadOp P x₀.2 (idx.symm j))).2.supp := by
        obtain ⟨w1, w2⟩ := w
        simp only at hj hw1
        subst hj
        rcases hw1 with rfl | rfl <;> simp [hop, gadOp, cmap, σB, Op.supp, hj', hab]
      have hne : gC P (gs P x₀.1 (idx.symm j), gadOp P x₀.2 (idx.symm j)) ≠
          gC P (gs P x₀.1 p, gadOp P x₀.2 p) := by
        intro he
        have h1 := gs_injective P x₀.1 (congrArg Prod.fst he)
        rw [← h1, hj'] at hm
        rw [← hj] at hm
        simp only [Fin.val_succ] at hm
        rcases hw1 with h' | h' <;> rw [h'] at hm <;> omega
      obtain ⟨y', hy'S, hadj'⟩ := exists_adj_of_seg hD hxS hyS hne hwy
      refine ⟨y', by rw [hD]; simp [hy'S], ?_, hadj'⟩
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'S
      obtain ⟨p'', -, rfl⟩ := List.mem_map.mp hz
      exact (rfl : x₀.1 = x₀.1)
  · -- a `CNOT` of a check
    obtain ⟨A, B, hD⟩ := seg_ec hx₀ k hk1 hk2
    have hpp := (idx pp).isLt
    simp only [Fin.val_succ, Fin.val_zero] at hm
    have hw1 : w.1 = k.val.2 := fst_eq_of_between e (i := (idx pp) + 1) (j := 0)
      (by simpa using hm.1) (by simpa using hm.2) (by omega) (by omega)
    have hw0 : w.2 ≠ 0 := by
      intro h0
      rw [h0, hw1] at hm
      simp at hm
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hw0
    have hxS : gC P (es P k y.1, y.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k)) ∈
        (ecProg P k).map (gC P) := List.mem_map_of_mem (List.mem_map_of_mem hy)
    let r' : Fin 9 := if y.1.1.1 = 0 then 8 else 0
    have hr' : r' ≠ y.1.1.1 := by
      simp only [r']
      split_ifs with h0
      · rw [h0]; decide
      · exact Ne.symm h0
    obtain ⟨z, hz, hzw⟩ := touch_roundOps r' (idx.symm j)
    have hzE := mem_ecOpsL_of_mem_roundOps hz
    have hyS : gC P (es P k z.1, z.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k)) ∈
        (ecProg P k).map (gC P) := List.mem_map_of_mem (List.mem_map_of_mem hzE)
    have hwy :
        w ∈ (gC P (es P k z.1, z.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))).2.supp := by
      have := mem_supp_cmap (σB P) (mem_supp_map (ι := ιE P k.val.2 k)
        (hι := ιE_injective P k.val.2 k) hzw)
      have hw' : σB P (ιE P k.val.2 k (.inl (idx.symm j))) = w := by
        simp only [ιE, σB, Equiv.apply_symm_apply]
        exact Prod.ext hw1.symm hj
      rw [hw'] at this
      exact this
    have hne : gC P (es P k z.1, z.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k)) ≠
        gC P (es P k y.1, y.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k)) := by
      intro he
      have h1 := es_injective P k (congrArg Prod.fst he)
      exact hr' (by rw [← mem_roundOps hz, h1])
    obtain ⟨y', hy'S, hadj'⟩ := exists_adj_of_seg hD hxS hyS hne hwy
    left
    refine ⟨y', by rw [hD]; simp [hy'S], ?_, hadj'⟩
    obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hy'S
    obtain ⟨z'', -, rfl⟩ := List.mem_map.mp hz'
    exact (rfl : k = k)

end Walks

/-! ### One level of the tower on a single line -/

section Level

variable {Out : Type}

section Cell

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The locations of `FT(C)` in the cell of a location: its EC gadget or its gadget. -/
def cellOf : Site P → Finset (Site P)
  | Sum.inl (k, _) => univ.map ⟨fun e : ELab => (Sum.inl (k, e) : Site P), fun _ _ h => by
      simpa using h⟩
  | Sum.inr ⟨j, _⟩ => univ.map ⟨fun p : Pos => (Sum.inr ⟨j, p⟩ : Site P), fun _ _ h => by
      simpa using h⟩

set_option maxRecDepth 4000 in
theorem mem_cellOf {s l : Site P} (h : SameCell s l) : s ∈ cellOf l := by
  rcases s with ⟨k, a⟩ | ⟨i, a⟩ <;> rcases l with ⟨k', a'⟩ | ⟨i', a'⟩ <;>
    simp only [SameCell] at h
  · subst h
    rw [cellOf]
    exact mem_map_of_mem _ (mem_univ a)
  · subst h
    rw [cellOf]
    exact mem_map_of_mem _ (mem_univ a)

set_option maxRecDepth 4000 in
theorem self_mem_cellOf (l : Site P) : l ∈ cellOf l := by
  rcases l with ⟨k, a⟩ | ⟨i, a⟩ <;> rw [cellOf] <;> exact mem_map_of_mem _ (mem_univ a)

/-- **A cell of `FT(C)` has at most `1440` locations** (an EC gadget: 9 rounds of 40 checks of 4
locations). -/
theorem card_cellOf_le (l : Site P) : #(cellOf l) ≤ 1440 := by
  rcases l with ⟨k, a⟩ | ⟨i, a⟩
  · exact (card_map _).trans_le (by rw [card_univ, card_ELab])
  · exact (card_map _).trans_le (by rw [card_univ, card_Pos]; norm_num)

end Cell

variable [Fintype Out] [DecidableEq Out] {N : ℕ}

/-- **The line conversion of the compact `FT(C)` as a spread refinement**: a SWAP location is
charged to the location of its occupant in the same cell (`attOK`). -/
noncomputable def lineRefinement (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog) :
    LineBitTower.SpreadRefinement (noisy (lineConv (ftC false C) (e26 e)))
      (noisy (ftC false C)) :=
  refinement (ftC false C) SameCell (pathOK_linePath (e26 e) _) (attOK e hNN)

/-- **The parents of a location of the line circuit lie in one cell**, hence in the same
exRecs. -/
theorem inExRec_parents (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (x : (lineConv (ftC false C) (e26 e)).L) :
    ∀ l ∈ (lineRefinement C e hNN).parents x, ∀ l' ∈ (lineRefinement C e hNN).parents x,
      ∀ j cut, (wir C.nodup).inExRec (Le := ELab) (Lg := fun _ => Pos) j cut l =
        (wir C.nodup).inExRec j cut l' := by
  have key : ∀ m ∈ (lineRefinement C e hNN).parents x, ∀ j cut,
      (wir C.nodup).inExRec (Le := ELab) (Lg := fun _ => Pos) j cut m =
        (wir C.nodup).inExRec j cut x.val.1 := by
    intro m hm j cut
    rcases mem_parents hm with h | ⟨h, -⟩
    · rw [h]
    · exact (inExRec_of_sameCell _ h j cut).symm
  intro l hl l' hl' j cut
  rw [key l hl, key l' hl']

/-- **A location of the compact `FT(C)` is a parent of at most `1440 · 151` locations of the line
circuit**: those of the blocks (at most `151` locations each) of the locations of its cell. -/
theorem card_fiber_le (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (l : Site C.prog) : #((lineRefinement C e hNN).fiber l) ≤ 1440 * 151 := by
  have hsub : (lineRefinement C e hNN).fiber l ⊆ (cellOf l).biUnion fun s : (ftC false C).L =>
      univ.filter fun y : (lineConv (ftC false C) (e26 e)).L => y.val.1 = s := by
    intro y hy
    have hp := (LineBitTower.SpreadRefinement.mem_fiber _).mp hy
    rcases mem_parents hp with h | ⟨h, -⟩
    · exact mem_biUnion.mpr ⟨y.val.1, by rw [← h]; exact self_mem_cellOf _,
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · exact mem_biUnion.mpr ⟨y.val.1, mem_cellOf h, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul (cellOf l) _ 151 fun s _ =>
    card_filter_lab_le (ftC false C) (LineBitTower.linePath (e26 e))
      (fun x hx => length_blockOf_le e hNN hx) s).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_cellOf_le l)

/-- **One level of the `[[25, 1, 5]]` tower on a single line**: the line circuit of the compact
`FT(C)` reduces to `C`, with the bad locations of Procedure 14.1 for the faults' parents and the
lifts of the triples of an exRec as malignant sets. -/
noncomputable def lineLevelReduction (C : Circuit Out) (e : C.Q ≃ Fin N)
    (hNN : LineNN e C.prog) : LevelReduction (noisy (lineConv (ftC false C) (e26 e))) (noisy C) :=
  refineW (lineRefinement C e hNN) (levelReduction' false C) (wir C.nodup) 2 (fun _ => rfl)
    (inExRec_parents C e hNN)

/-- The constant of the line tower: `c = C(5785, 3) · (1440 · 151)³`. -/
noncomputable abbrev lineConstQ : ℝ := ((5785 : ℕ).choose 3 : ℝ) * ((1440 * 151 : ℕ) : ℝ) ^ 3

/-- **The enumerator of one level of the line tower**: for `0 ≤ q ≤ 1` the rate after reduction
is at most `c q²` (Gottesman, Section 15.2.2: a malignant triple is reached by at least
`⌈3 / 2⌉ = 2` faults of the line circuit, since a SWAP fault has at most two parents). -/
theorem enumerator_lineLevelReduction_le (C : Circuit Out) (e : C.Q ≃ Fin N)
    (hNN : LineNN e C.prog) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (j : C.L) :
    (lineLevelReduction C e hNN).enumerator j q ≤ lineConstQ * q ^ 2 := by
  have h := enumerator_refineW_le (lineRefinement C e hNN) (levelReduction' false C)
    (wir C.nodup) 2 (fun _ => rfl) (inExRec_parents C e hNN) (B := 1440 * 151)
    (card_fiber_le C e hNN) (fun x => card_parents_le _ _ _) hq0 hq1 j
  have hc : (((#((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => Pos) j fun _ => false)).choose
      3 : ℕ) : ℝ) ≤ ((5785 : ℕ).choose 3 : ℕ) := by
    exact_mod_cast Nat.choose_le_choose _ (card_exRec_le C j _)
  have hq : 0 ≤ ((1440 * 151 : ℕ) : ℝ) ^ 3 * q ^ 2 := by positivity
  refine h.trans ?_
  change _ * ((1440 * 151 : ℕ) : ℝ) ^ 3 * q ^ 2 ≤ _
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hq

end Level

/-! ### The tower on a single line and the threshold theorem -/

section Tower

variable {Out : Type}

/-- A CSS circuit with its qubits identified with the sites `Fin N` of a line. -/
structure LinePlaced (Out : Type) where
  /-- The circuit. -/
  C : Circuit Out
  /-- The number of sites. -/
  N : ℕ
  /-- The site of a qubit. -/
  e : C.Q ≃ Fin N

/-- **One level of the line tower**: the compact `FT(C)` (`[[25, 1, 5]]` Bacon–Shor code, one
ancilla site per block), the site `i` of the block `q` at `i + 26 e(q)`, converted to the single
line by SWAP gates. -/
noncomputable def LinePlaced.step (X : LinePlaced Out) : LinePlaced Out where
  C := lineConv (ftC false X.C) (e26 X.e)
  N := X.N * 26
  e := e26 X.e

/-- **The `[[25, 1, 5]]` tower on a single line** (Gottesman, Section 15.2.2): the logical
circuit at level `0`, and at level `k + 1` the line conversion of `FT` of the level `k`. -/
noncomputable def lineTower (X : LinePlaced Out) : ℕ → LinePlaced Out
  | 0 => X
  | k + 1 => (lineTower X k).step

/-- **Every level of the line tower acts on neighbours of the line**, given that the logical
circuit does. -/
theorem lineNN_lineTower (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) :
    ∀ k, LineNN (lineTower X k).e (lineTower X k).C.prog
  | 0 => h0
  | k + 1 => isNN_lineConv (ftC false (lineTower X k).C) (e26 (lineTower X k).e)

variable [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Every level of the line tower computes the ideal outcome distribution** of the logical
circuit. -/
theorem noisy_lineTower_ideal (X : LinePlaced Out) :
    ∀ k, (noisy (lineTower X k).C).ideal = (noisy X.C).ideal
  | 0 => rfl
  | k + 1 => (noisy_conv_ideal (ftC false (lineTower X k).C)
      (pathOK_linePath (e26 (lineTower X k).e) _)).trans
        ((ideal_ftC false (lineTower X k).C).trans (noisy_lineTower_ideal X k))

/-- The value of the constant: `c = 32250287420 · 217440³`. -/
theorem lineConstQ_eq : lineConstQ = 32250287420 * 217440 ^ 3 := by
  rw [lineConstQ, choose_5785]
  norm_num

theorem one_le_lineConstQ : 1 ≤ lineConstQ := by
  rw [lineConstQ_eq]
  norm_num

/-- **One level of the line tower reduces the rate `q ≤ 1` to `c q²`.** -/
theorem lineTower_levelReduces (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) (k : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    LevelReduces I (noisy (lineTower X (k + 1)).C) (noisy (lineTower X k).C) q
      (lineConstQ * q ^ 2) :=
  (lineLevelReduction (lineTower X k).C (lineTower X k).e (lineNN_lineTower X h0 k)).levelReduces
    fun j => enumerator_lineLevelReduction_le _ _ _ hq0 hq1 j

/-- **The threshold theorem for CSS circuits on a single line** (Gottesman, Section 15.2.2, with
the `[[25, 1, 5]]` Bacon–Shor code, `t = 2`). Let `X` be a CSS circuit whose `CNOT`s act on
neighbours of a line. In the tower whose every level is the line conversion of `FT` of the level
below, under every adversarial local stochastic noise of rate at most `p ≤ 1 / c`,
`c = C(5785, 3) · (1440 · 151)³`, the level `l` has an outcome distribution within
`T (c p)^(2^l) / c` of the ideal outcome distribution of `X`, `T` the number of locations of
`X`. -/
theorem lineTower_statDist_le (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / lineConstQ) (l : ℕ)
    (ν : AdvNoise (noisy (lineTower X l).C) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (noisy X.C).ideal ≤
      Fintype.card X.C.L * ((lineConstQ * p) ^ (2 ^ l) / lineConstQ) := by
  have hc : 0 < lineConstQ := zero_lt_one.trans_le one_le_lineConstQ
  have hp1 : p ≤ 1 := hp.trans ((div_le_one hc).mpr one_le_lineConstQ)
  exact totalVariationDistance_out_ideal_le_of_levelReduces_sq (Loc := fun k => (lineTower X k).C.L)
    (fun k => noisy (lineTower X k).C) hc hp0 hp
    (fun k q hq hqp => lineTower_levelReduces X h0 k hq (hqp.trans hp1)) l ν hν

/-- **Every rate `p` with `c p < 1` is tolerated by the line tower**, `c = C(5785, 3) ·
(1440 · 151)³`. -/
theorem lineTower_toleratesRate (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hθ : lineConstQ * p < 1) :
    ToleratesRate (Loc := fun k => (lineTower X k).C.L) I (fun k => noisy (lineTower X k).C) p := by
  have hp1 : p ≤ 1 := by nlinarith [one_le_lineConstQ]
  refine toleratesRate_of_levelReduces (Loc := fun k => (lineTower X k).C.L)
    (fun k => noisy (lineTower X k).C) (c := lineConstQ) (t := 1)
    (zero_le_one.trans one_le_lineConstQ) hp0 (by rwa [pow_one]) fun k q hq hqp => ?_
  exact lineTower_levelReduces X h0 k hq (hqp.trans hp1)

/-- **The single-line threshold with a number**: every rate `p ≤ 10⁻²⁷` is tolerated by the
`[[25, 1, 5]]` line tower of a CSS circuit acting on neighbours of a line. -/
theorem lineTower_toleratesRate' (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10 ^ 27) :
    ToleratesRate (Loc := fun k => (lineTower X k).C.L) I (fun k => noisy (lineTower X k).C) p := by
  refine lineTower_toleratesRate X h0 hp0 ?_
  rw [lineConstQ_eq]
  have : (32250287420 * 217440 ^ 3 : ℝ) * p ≤ 32250287420 * 217440 ^ 3 * (1 / 10 ^ 27) :=
    mul_le_mul_of_nonneg_left hp (by norm_num)
  refine this.trans_lt ?_
  norm_num

/-- A CSS circuit converted to the line by SWAP gates (any enumeration `e` of its qubits), as the
logical level of the line tower. -/
noncomputable def lineLocalized {N : ℕ} (C : Circuit Out) (e : C.Q ≃ Fin N) : LinePlaced Out where
  C := lineConv C e
  N := N
  e := e

/-- **Fault tolerance on a single line for every CSS circuit** (Gottesman, Section 15.2.2): lay
the CSS circuit `C` out on a line (any enumeration `e` of its qubits, `CNOT`s routed by SWAP
gates), and build the `[[25, 1, 5]]` line tower on it. For every rate `p ≤ 10⁻²⁷` and every
`ε > 0`, all high enough levels, under every adversarial local stochastic noise of rate at most
`p`, have an outcome distribution within `ε` of the ideal outcome distribution of `C`. Every
`CNOT` of every level acts on neighbours of the line (`lineNN_lineTower`). -/
theorem lineLocalize_toleratesRate {N : ℕ} (C : Circuit Out) (e : C.Q ≃ Fin N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10 ^ 27) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (noisy (lineTower (lineLocalized C e) l).C) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (noisy C).ideal ≤ ε := by
  have h := lineTower_toleratesRate' (I := I) (lineLocalized C e) (isNN_lineConv C e) hp0 hp
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  have := hl₀ l hl ν hν
  rwa [show (noisy (lineTower (lineLocalized C e) 0).C).ideal = (noisy C).ideal from
    noisy_conv_ideal C (pathOK_linePath e _)] at this

/-- **The Bell circuit on a single line** (non-vacuity): laid out on a line and concatenated with
the `[[25, 1, 5]]` code, every level of whose tower acts on neighbours of the line, it outputs
`(0, 0)` and `(1, 1)` with probability `1 / 2` each, up to an error tending to `0` with the level,
at every rate `p ≤ 10⁻²⁷`. -/
theorem bell_line_toleratesRate {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10 ^ 27) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (noisy (lineTower (lineLocalized bell (Fintype.equivFin bell.Q)) l).C) I,
        (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (fun x : Bool × Bool => if x.1 = x.2 then 1 / 2 else 0) ≤ ε :=
            by
  have h := lineLocalize_toleratesRate (I := I) bell (Fintype.equivFin bell.Q) hp0 hp
  rwa [bell_ideal] at h

end Tower

end BS5Line
