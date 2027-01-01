/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.CircuitEnds
import FTQCLean.FT.Threshold.CSSCircuit.LiftRun

/-!
# A fresh qubit after every measurement

In the circuits of Aliferis, Gottesman and Preskill a measured qubit is "discarded and replaced by
fresh qubits" (arXiv:quant-ph/0504218, §1, source line 131). In a CSS circuit of the shared model
(`CSSTower.Circuit`) with destructive measurements (`CSSTower.Circuit.IsMeasDestructive`) a measured
qubit may be used again, starting with a preparation. This file replaces every measured qubit by a
fresh one (`CSSTower.Circuit.freshMeas`): the qubit `q` at the location `l` becomes `(q, m)`, where
`m` is the last measurement of `q` before `l`, if any. The locations, their bases and the readout
stay the same.

The noisy circuit is the same (`CSSTower.Circuit.noisy_freshMeas`): the first location on a fresh
qubit is a preparation, which overwrites the state of its qubit. Every qubit still begins with a
preparation and ends with a measurement, and a measured qubit is never used again
(`CSSTower.Circuit.nextUse_freshMeas_of_isMeasAt`), so that no link of the circuit starts at a
measurement.

## Main definitions

* `CSSTower.freshProg`: a program with a fresh qubit after every measurement, from given names of
  the qubits.
* `CSSTower.Circuit.freshMeas`: the circuit with a fresh qubit after every measurement.

## Main statements

* `CSSTower.Circuit.outcome_freshMeas`, `CSSTower.Circuit.noisy_freshMeas`: the outcomes and the
  noisy circuit do not change.
* `CSSTower.Circuit.isPrepInit_freshMeas`, `CSSTower.Circuit.isMeasFinal_freshMeas`: the end
  conditions are kept.
* `CSSTower.Circuit.nextUse_freshMeas_of_isMeasAt`,
  `CSSTower.Circuit.isMeasDestructive_freshMeas`: a measured qubit is not used again.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§1–2 (source lines 131,
182, 186, 315); D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1.
-/

namespace CSSTower

open BitTower (firstUse nextUse outs)

section Program

variable {Q L : Type} [DecidableEq Q]

/-- **The names of the qubits after a location**: a measured qubit gets the label of the
measurement, the others keep their names. -/
def nameAfter (m : Q → Option L) (l : L) : Op Q → Q → Option L
  | .meas q => Function.update m q (some l)
  | _ => m

omit [DecidableEq Q] in
theorem name_injective (m : Q → Option L) : Function.Injective fun q => (q, m q) :=
  fun _ _ h => congrArg Prod.fst h

/-- **A program with a fresh qubit after every measurement**, in which the qubit `q` has the name
`(q, m q)` at the beginning. -/
def freshProg : (Q → Option L) → List (L × Op Q) → List (L × Op (Q × Option L))
  | _, [] => []
  | m, (l, op) :: P =>
    (l, op.map (fun q => (q, m q)) (name_injective m)) :: freshProg (nameAfter m l op) P

theorem map_fst_freshProg (m : Q → Option L) (P : List (L × Op Q)) :
    (freshProg m P).map Prod.fst = P.map Prod.fst := by
  induction P generalizing m with
  | nil => rfl
  | cons x P ih => simp [freshProg, ih]

/-- A property of the shapes of the locations labelled `j` does not change. -/
theorem any_filter_freshProg [DecidableEq L] {p : Op Q → Bool} {p' : Op (Q × Option L) → Bool}
    (hp : ∀ ι hι op, p' (op.map ι hι) = p op) (m : Q → Option L) (P : List (L × Op Q)) (j : L) :
    ((freshProg m P).filter fun x => x.1 = j).any (fun x => p' x.2) =
      (P.filter fun x => x.1 = j).any fun x => p x.2 := by
  induction P generalizing m with
  | nil => rfl
  | cons x P ih =>
    by_cases h : x.1 = j <;> simp [freshProg, h, ih, hp]

/-- A location that does not act on `q` keeps its name. -/
theorem nameAfter_of_notMem (m : Q → Option L) (l : L) {op : Op Q} {q : Q} (hq : q ∉ op.supp) :
    nameAfter m l op q = m q := by
  cases op <;> simp_all [nameAfter, Op.supp]

/-- A location that is not a measurement keeps the names. -/
theorem nameAfter_of_isMeas_eq_false (m : Q → Option L) (l : L) {op : Op Q}
    (h : op.isMeas = false) : nameAfter m l op = m := by
  cases op <;> simp_all [nameAfter, Op.isMeas]

/-- A name after a location is an old name or the label of the location. -/
theorem nameAfter_eq (m : Q → Option L) (l : L) (op : Op Q) (q : Q) :
    nameAfter m l op q = m q ∨ nameAfter m l op q = some l := by
  cases op <;> simp only [nameAfter, true_or]
  rw [Function.update_apply]
  split_ifs <;> simp

omit [DecidableEq Q] in
/-- The qubits of a renamed location. -/
theorem mem_supp_map_name {m : Q → Option L} {op : Op Q} {q : Q} {t : Option L} :
    (q, t) ∈ (op.map (fun q => (q, m q)) (name_injective m)).supp ↔ t = m q ∧ q ∈ op.supp := by
  rw [CSSTower.Op.supp_map, List.mem_map]
  constructor
  · rintro ⟨q', hq', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, hq'⟩
  · rintro ⟨rfl, hq⟩
    exact ⟨q, hq, rfl⟩

/-! ### The run -/

/-- **The first location of a program acting on `q`, if any, prepares it.** -/
def FirstUseIsPrep (q : Q) : List (L × Op Q) → Prop
  | [] => True
  | (_, op) :: P => if q ∈ op.supp then op.isPrep = true else FirstUseIsPrep q P

/-- **After every measurement of a program its qubit is next used by a preparation, if at all.** -/
def MeasThenPrep : List (L × Op Q) → Prop
  | [] => True
  | (_, op) :: P => (∀ q, op = .meas q → FirstUseIsPrep q P) ∧ MeasThenPrep P

variable [DecidableEq L]

/-- **The record of a program with fresh qubits is that of the program**: the qubits agree, but
for those whose next use prepares them. -/
theorem run_freshProg_r (β : L → Bool) (F : L → PF) (ω : L → Bool) {P : List (L × Op Q)}
    (hP : MeasThenPrep P) (m : Q → Option L) (s : PSt Q L) (s' : PSt (Q × Option L) L)
    (hv : ∀ q, FirstUseIsPrep q P ∨ s'.v (q, m q) = s.v q) (hr : s'.r = s.r) :
    (run β (freshProg m P) F ω s').r = (run β P F ω s).r := by
  induction P generalizing m s s' with
  | nil => exact hr
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    obtain ⟨hm, hP⟩ := hP
    simp only [freshProg, run_cons]
    have hread : op.isPrep = false → ∀ q ∈ op.supp, s'.v (q, m q) = s.v q := by
      intro hop q hq
      rcases hv q with h | h
      · simp only [FirstUseIsPrep, hq, ↓reduceIte, hop, Bool.false_eq_true] at h
      · exact h
    have hkeep : ∀ q ∉ op.supp, FirstUseIsPrep q P ∨ s'.v (q, m q) = s.v q := by
      intro q hq
      simpa only [FirstUseIsPrep, hq, ↓reduceIte] using hv q
    refine ih hP _ _ _ (fun q => ?_) ?_
    · by_cases hq : q ∈ op.supp
      · cases op with
        | prep a =>
          obtain rfl : q = a := by simpa [Op.supp] using hq
          exact Or.inr (by simp [step, Op.map, nameAfter])
        | meas a =>
          obtain rfl : q = a := by simpa [Op.supp] using hq
          exact Or.inl (hm q rfl)
        | wait a =>
          obtain rfl : q = a := by simpa [Op.supp] using hq
          exact Or.inr (by simp [step, Op.map, nameAfter, hread rfl q hq])
        | cnot a b hab =>
          have ha := hread rfl a (by simp [Op.supp])
          have hb := hread rfl b (by simp [Op.supp])
          have hq' : q = a ∨ q = b := by simpa [Op.supp] using hq
          right
          rcases hq' with rfl | rfl <;> cases β l <;>
            simp [step, Op.map, nameAfter, ha, hb, hab]
      · rcases hkeep q hq with h | h
        · exact Or.inl h
        · right
          cases op <;> cases β l <;>
            simp_all [step, Op.map, nameAfter, Op.supp]
    · cases op with
      | meas a =>
        have ha := hread rfl a (by simp [Op.supp])
        cases β l <;> simp [step, Op.map, hr, ha]
      | _ => cases β l <;> simp [step, Op.map, hr]

/-! ### The uses of the fresh qubits -/

/-- The first use of a qubit under its name at the beginning is its first use. -/
theorem firstUse_freshProg_self (m : Q → Option L) (P : List (L × Op Q)) (q : Q) :
    firstUse (skel (freshProg m P)) (q, m q) = firstUse (skel P) q := by
  induction P generalizing m with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [freshProg, skel_cons, firstUse, Op.supp_toBit, mem_supp_map_name, true_and]
    split_ifs with hq
    · rfl
    · have h := ih (nameAfter m l op)
      rwa [nameAfter_of_notMem m l hq] at h

/-- A name used in a program with fresh qubits is a name at the beginning or a label of the
program. -/
theorem name_of_firstUse_freshProg {m : Q → Option L} {P : List (L × Op Q)} {q : Q}
    {t : Option L} {j : L} (h : firstUse (skel (freshProg m P)) (q, t) = some j) :
    t = m q ∨ ∃ l ∈ P.map Prod.fst, t = some l := by
  induction P generalizing m with
  | nil => simp [freshProg, firstUse] at h
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [freshProg, skel_cons, firstUse, Op.supp_toBit, mem_supp_map_name] at h
    split_ifs at h with hq
    · exact Or.inl hq.1
    · rcases ih h with h' | ⟨l', hl', h'⟩
      · rcases nameAfter_eq m l op q with e | e
        · exact Or.inl (h'.trans e)
        · exact Or.inr ⟨l, by simp, h'.trans e⟩
      · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl', h'⟩

omit [DecidableEq L] in
/-- The first use of a qubit that is prepared first is a preparation. -/
theorem FirstUseIsPrep.exists_isPrep {P : List (L × Op Q)} {q : Q} (hP : FirstUseIsPrep q P) {j : L}
    (h : firstUse (skel P) q = some j) : ∃ op, (j, op) ∈ P ∧ op.isPrep = true := by
  induction P with
  | nil => simp [firstUse] at h
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [skel_cons, firstUse, Op.supp_toBit] at h
    simp only [FirstUseIsPrep] at hP
    split_ifs at h hP with hq
    · obtain rfl := Option.some.inj h
      exact ⟨op, by simp, hP⟩
    · obtain ⟨op', h1, h2⟩ := ih hP h
      exact ⟨op', List.mem_cons_of_mem _ h1, h2⟩

/-- **The first use of a fresh qubit prepares it**, if it is not the first use of the qubit under
its name at the beginning. -/
theorem exists_isPrep_of_firstUse_freshProg {m : Q → Option L} {P : List (L × Op Q)}
    (hP : MeasThenPrep P) {q : Q} {t : Option L} {j : L}
    (h : firstUse (skel (freshProg m P)) (q, t) = some j) :
    t = m q ∨ ∃ op, (j, op) ∈ P ∧ op.isPrep = true := by
  induction P generalizing m with
  | nil => simp [freshProg, firstUse] at h
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [freshProg, skel_cons, firstUse, Op.supp_toBit, mem_supp_map_name] at h
    split_ifs at h with hq
    · exact Or.inl hq.1
    · rcases ih hP.2 h with h' | ⟨op', h1, h2⟩
      · by_cases hq' : ∃ a, op = .meas a ∧ q = a
        · obtain ⟨a, rfl, rfl⟩ := hq'
          rw [h', firstUse_freshProg_self] at h
          obtain ⟨op', h1, h2⟩ := (hP.1 q rfl).exists_isPrep h
          exact Or.inr ⟨op', List.mem_cons_of_mem _ h1, h2⟩
        · refine Or.inl (h'.trans ?_)
          cases op with
          | meas a =>
            have : q ≠ a := fun e => hq' ⟨a, rfl, e⟩
            simp [nameAfter, this]
          | _ => rfl
      · exact Or.inr ⟨op', List.mem_cons_of_mem _ h1, h2⟩

/-- **The last use of a fresh qubit** is a measurement or the last use of the qubit. -/
theorem isMeas_or_nextUse_of_freshProg {m : Q → Option L} {P : List (L × Op Q)} {q : Q}
    {t : Option L} {j : L} (hq : (q, t) ∈ outs (skel (freshProg m P)) j)
    (h : nextUse (skel (freshProg m P)) j (q, t) = none) :
    (∃ op, (j, op) ∈ P ∧ op.isMeas = true) ∨
      (q ∈ outs (skel P) j ∧ nextUse (skel P) j q = none) := by
  induction P generalizing m with
  | nil => simp [freshProg, outs] at hq
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    simp only [freshProg, skel_cons, outs, nextUse, Op.supp_toBit] at hq h ⊢
    by_cases hl : l = j
    · subst hl
      simp only [↓reduceIte, mem_supp_map_name] at hq h ⊢
      cases hop : op.isMeas with
      | true => exact Or.inl ⟨op, by simp, hop⟩
      | false =>
        rw [nameAfter_of_isMeas_eq_false m l hop, hq.1, firstUse_freshProg_self] at h
        exact Or.inr ⟨hq.2, h⟩
    · simp only [hl, ↓reduceIte] at hq h ⊢
      rcases ih hq h with ⟨op', h1, h2⟩ | h'
      · exact Or.inl ⟨op', List.mem_cons_of_mem _ h1, h2⟩
      · exact Or.inr h'

/-- **A measured qubit is not used again** in a program with fresh qubits, if the names at the
beginning are not labels of the program. -/
theorem nextUse_freshProg_of_isMeas {m : Q → Option L} {P : List (L × Op Q)}
    (hP : (P.map Prod.fst).Nodup) (hm : ∀ q, ∀ l ∈ P.map Prod.fst, m q ≠ some l) {q : Q}
    {t : Option L} {j : L} {op : Op Q} (hj : (j, op) ∈ P) (hop : op.isMeas = true)
    (hq : (q, t) ∈ outs (skel (freshProg m P)) j) :
    nextUse (skel (freshProg m P)) j (q, t) = none := by
  induction P generalizing m with
  | nil => simp at hj
  | cons x P ih =>
    obtain ⟨l, op'⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hP
    simp only [freshProg, skel_cons, outs, nextUse, Op.supp_toBit] at hq ⊢
    by_cases hl : l = j
    · subst hl
      simp only [↓reduceIte, mem_supp_map_name] at hq ⊢
      obtain rfl : op = op' := by
        rcases List.mem_cons.mp hj with h | h
        · exact (Prod.mk.inj h).2
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h) hP.1
      cases op with
      | meas a =>
        obtain rfl : q = a := by simpa [Op.supp] using hq.2
        rw [Option.eq_none_iff_forall_ne_some]
        intro j' h
        rcases name_of_firstUse_freshProg h with h' | ⟨l', hl', h'⟩
        · rw [hq.1] at h'
          exact hm q l (by simp) (by simpa [nameAfter] using h')
        · exact hm q l' (List.mem_cons_of_mem _ hl') (hq.1 ▸ h')
      | _ => simp [Op.isMeas] at hop
    · simp only [hl, ↓reduceIte] at hq ⊢
      have hj' : (j, op) ∈ P := by
        rcases List.mem_cons.mp hj with h | h
        · exact absurd (Prod.mk.inj h).1.symm hl
        · exact h
      refine ih hP.2 (fun q' l' hl' e => ?_) hj' hq
      rcases nameAfter_eq m l op' q' with e' | e'
      · exact hm q' l' (List.mem_cons_of_mem _ hl') (e'.symm.trans e)
      · obtain rfl := Option.some.inj (e'.symm.trans e)
        exact hP.1 hl'

end Program

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-! ### The circuit with fresh qubits -/

/-- **The circuit with a fresh qubit after every measurement**: the qubit `q` at the location `l`
becomes `(q, m)`, where `m` is the last measurement of `q` before `l` in the program (`none` if
there is none). This is AGP's circuit model, in which a measured qubit is "discarded and replaced
by fresh qubits" (arXiv:quant-ph/0504218, §1, source line 131) after a measurement that
"destructively measures a qubit" (§2, source line 182). The labels, the bases and the readout are
those of `C`. -/
noncomputable def freshMeas : Circuit Out where
  Q := C.Q × Option C.L
  L := C.L
  prog := freshProg (fun _ => none) C.prog
  nodup := by rw [map_fst_freshProg]; exact C.nodup
  complete l := by rw [map_fst_freshProg]; exact C.complete l
  basis := C.basis
  readout := C.readout

theorem freshMeas_basis : (C.freshMeas).basis = C.basis := rfl

theorem freshMeas_readout : (C.freshMeas).readout = C.readout := rfl

theorem map_fst_freshMeas_prog : C.freshMeas.prog.map Prod.fst = C.prog.map Prod.fst :=
  map_fst_freshProg _ _

theorem isPrepAt_freshMeas (j : C.L) : C.freshMeas.isPrepAt j = C.isPrepAt j :=
  any_filter_freshProg (fun _ _ op => by cases op <;> rfl) _ _ j

theorem isMeasAt_freshMeas (j : C.L) : C.freshMeas.isMeasAt j = C.isMeasAt j :=
  any_filter_freshProg (fun _ _ op => by cases op <;> rfl) _ _ j

variable {C}

/-- **The program of a circuit with destructive measurements**: after every measurement its qubit
is next used by a preparation, if at all. -/
theorem IsMeasDestructive.measThenPrep (hMD : C.IsMeasDestructive) : MeasThenPrep C.prog := by
  suffices h : ∀ pre P, C.prog = pre ++ P → MeasThenPrep P from h [] _ rfl
  intro pre P
  induction P generalizing pre with
  | nil => exact fun _ => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    intro hsplit
    refine ⟨?_, ih (pre ++ [(l, op)]) (by simpa using hsplit)⟩
    rintro q rfl
    have hpre := (notMem_of_split hsplit).1
    have hskel : skel C.prog = skel pre ++ (l, (Op.meas q).toBit) :: skel P := by
      rw [hsplit, skel_append, skel_cons]
    have hnext : nextUse (skel C.prog) l q = firstUse (skel P) q := by
      rw [hskel]
      exact BitTower.nextUse_append _ (by rwa [map_fst_skel]) q
    have hkey : ∀ j, firstUse (skel P) q = some j → C.isPrepAt j = true := by
      intro j hj
      have hlink : BitTower.IsLink (skel C.prog) (l, q) := by
        refine ⟨?_, by simp [hnext, hj]⟩
        rw [hskel, BitTower.outs_append _ (by rwa [map_fst_skel]), Op.supp_toBit]
        simp [Op.supp]
      have h := hMD ⟨(l, q), hlink⟩ (by rw [isMeasAt_eq hsplit]; rfl)
      have hc := BitTower.Link.nextUse_eq (P := skel C.prog) ⟨(l, q), hlink⟩
      rwa [← Option.some.inj ((hnext.trans hj).symm.trans hc)] at h
    have hsub : ∀ j op, (j, op) ∈ P → (j, op) ∈ C.prog := fun j op h => by simp [hsplit, h]
    clear hsplit ih hpre hskel hnext
    induction P with
    | nil => trivial
    | cons y P ihP =>
      obtain ⟨l', op'⟩ := y
      simp only [skel_cons, firstUse, Op.supp_toBit] at hkey
      simp only [FirstUseIsPrep]
      split_ifs at hkey ⊢ with hq
      · obtain ⟨z, hz, hz'⟩ := List.any_eq_true.mp (hkey l' rfl)
        obtain ⟨pre', rest', hs⟩ := List.append_of_mem (hsub l' op' (by simp))
        rw [locProg_eq hs, List.mem_singleton] at hz
        rwa [hz] at hz'
      · exact ihP hkey fun j op h => hsub j op (List.mem_cons_of_mem _ h)

/-- **The outcomes do not change**: the first location on a fresh qubit prepares it, which
overwrites its state. -/
theorem outcome_freshMeas (hMD : C.IsMeasDestructive) : C.freshMeas.outcome = C.outcome := by
  have key : ∀ (β : C.L → Bool) (F : C.L → PF) (ω : C.L → Bool),
      (run β (freshProg (fun _ => none) C.prog) F ω 0).r = (run β C.prog F ω 0).r :=
    fun β F ω => run_freshProg_r β F ω hMD.measThenPrep _ _ _ (fun _ => Or.inr rfl) rfl
  funext F ω
  refine congrArg C.readout (funext fun l => ?_)
  change (if C.basis l then _ else _) = if C.basis l then _ else _
  exact congrArg₂ (fun a b => if C.basis l then a else b)
    (congrFun (key (fun l => !C.basis l) (fun l => (F l).2) ω) l)
    (congrFun (key C.basis (fun l => (F l).1) ω) l)

/-- **The noisy circuit does not change.** -/
theorem noisy_freshMeas [Fintype Out] [DecidableEq Out] (hMD : C.IsMeasDestructive) :
    CSSTower.noisy C.freshMeas = CSSTower.noisy C := by
  unfold CSSTower.noisy
  simp only [outcome_freshMeas hMD]
  rfl

/-- **Every qubit still begins with a preparation.** -/
theorem isPrepInit_freshMeas (hPI : C.IsPrepInit) (hMD : C.IsMeasDestructive) :
    C.freshMeas.IsPrepInit := by
  rintro ⟨q, t⟩ j h
  refine (isPrepAt_freshMeas C j).trans ?_
  rcases exists_isPrep_of_firstUse_freshProg hMD.measThenPrep h with rfl | ⟨op, h1, h2⟩
  · exact hPI q j ((firstUse_freshProg_self (fun _ => none) C.prog q).symm.trans h)
  · exact List.any_eq_true.mpr ⟨_, mem_locProg h1, h2⟩

/-- **Every qubit still ends with a measurement.** -/
theorem isMeasFinal_freshMeas (hMF : C.IsMeasFinal) : C.freshMeas.IsMeasFinal := by
  rintro j ⟨q, t⟩ hq h
  refine (isMeasAt_freshMeas C j).trans ?_
  rcases isMeas_or_nextUse_of_freshProg hq h with ⟨op, h1, h2⟩ | ⟨h1, h2⟩
  · exact List.any_eq_true.mpr ⟨_, mem_locProg h1, h2⟩
  · exact hMF j q h1 h2

/-- **A measured qubit is not used again.** -/
theorem nextUse_freshMeas_of_isMeasAt {j : C.L} {q : C.freshMeas.Q}
    (hj : C.freshMeas.isMeasAt j = true) (hq : q ∈ outs (skel C.freshMeas.prog) j) :
    nextUse (skel C.freshMeas.prog) j q = none := by
  rw [isMeasAt_freshMeas] at hj
  obtain ⟨⟨j', op⟩, hz, hop⟩ := List.any_eq_true.mp hj
  obtain ⟨hz', e⟩ := List.mem_filter.mp hz
  obtain rfl : j' = j := of_decide_eq_true e
  exact nextUse_freshProg_of_isMeas (P := C.prog) C.nodup (fun _ _ _ => by simp) hz' hop hq

variable (C) in
/-- The measurements of the circuit with fresh qubits are destructive: no link starts at one. -/
theorem isMeasDestructive_freshMeas : C.freshMeas.IsMeasDestructive := by
  intro k hk
  have h := k.property.2
  rw [nextUse_freshMeas_of_isMeasAt hk k.property.1] at h
  cases h

end Circuit

end CSSTower
