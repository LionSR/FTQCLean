/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Correct
import FTQCLean.FT.Tower.AGP.Rigid

/-!
# The simulation as a faulty run of the simulated program

`AGP.sim`: a run of the simulation with the faults `F` decodes to a run of the simulated program
with faults `G`, where `G l ≠ 0` only if the extended rectangle of `l` contains a malignant set
of faulty locations; the sets of different locations are disjoint. The proof goes from the end of
the program to its beginning: if a rectangle is incorrect, the error corrections which precede it
belong to it and are removed from the rectangles before it (`K` is the set of the qubits whose
last error correction is removed).

`AGP.pair`: the runs with two tapes `ω` and `ω'` decode to runs with the same faults `G` whose
tapes differ by a linear function of `ω + ω'`, and they make the same choices.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 3.2 (level
reduction, Lemma 5).
-/

open Finset

namespace AGP

open CSSTower

section Base

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool} {G : L → Fault}
  {h : L → Bool} {t : St Q L (L × Bool)} {l : L} {op : Op Q}

/-- The run of the simulated program. -/
abbrev brun (β : L → Bool) (G : L → Fault) (h : L → Bool) (P : List (AStep Q L))
    (t : St Q L (L × Bool)) : St Q L (L × Bool) :=
  arun Prod.mk β G h P t

/-- The faults of a location on its output `k` in the picture `p`. -/
def oF (f : Fault) (p k : Bool) : Bool :=
  if k then (fpic p f).1.2 else (fpic p f).1.1

theorem base_out {k : Bool} {u : Q} (hu : outW op k = some u) (p : Bool) :
    (exec Prod.mk β G h t (.loc l op)).pic p u = idl (β l) (fun p q => t.pic p q) p op k +
      oF (G l) p k + if isPrep op = true ∧ p ≠ β l then h l else 0 := by
  cases op with
  | prep q =>
    cases k <;> simp only [outW, Option.some.injEq, reduceCtorEq] at hu
    subst hu
    cases p <;> cases hb : β l <;>
      simp [St.pic, exec, step, kill, hb, idl, oF, fpic, isPrep, add_comm]
  | cnot a c hac =>
    cases k <;> simp only [outW, Option.some.injEq] at hu <;> subst hu <;>
      cases p <;> cases hb : β l <;>
        simp [St.pic, exec, step, kill, hb, idl, oF, fpic, isPrep, hac]
  | meas q => cases k <;> simp [outW] at hu
  | wait q =>
    cases k <;> simp only [outW, Option.some.injEq, reduceCtorEq] at hu
    subst hu
    cases p <;> simp [St.pic, exec, step, kill, idl, oF, fpic, isPrep]

theorem base_other {u : Q} (hu : u ∉ op.supp) (p : Bool) :
    (exec Prod.mk β G h t (.loc l op)).pic p u = t.pic p u :=
  w_pic (exec_loc_w_of_notMem hu) p

theorem base_dead {q : Q} (p : Bool) :
    (exec Prod.mk β G h t (.loc l (.meas q))).pic p q = 0 := by
  cases p <;> simp [St.pic, exec, kill]

theorem base_meas {q : Q} : (exec Prod.mk β G h t (.loc l (.meas q))).r =
    Function.update t.r l (t.pic (β l) q + (fpic (β l) (G l)).2) := by
  cases hb : β l <;> simp [St.pic, exec, step, hb, fpic]

theorem base_rec (hm : ∀ q, op ≠ .meas q) : (exec Prod.mk β G h t (.loc l op)).r = t.r := by
  cases op with
  | meas q => exact absurd rfl (hm q)
  | cnot a c hac => cases hb : β l <;> simp [exec, step, hb]
  | _ => rfl

omit [DecidableEq Q] in
theorem mem_supp_cases {u : Q} (hu : u ∈ op.supp) :
    (∃ k, outW op k = some u) ∨ op = .meas u := by
  cases op with
  | prep q => exact .inl ⟨false, by simpa [Op.supp, outW, eq_comm] using hu⟩
  | cnot a c h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    exacts [.inl ⟨false, rfl⟩, .inl ⟨true, rfl⟩]
  | meas q => exact .inr (by simpa [Op.supp, eq_comm] using hu)
  | wait q => exact .inl ⟨false, by simpa [Op.supp, outW, eq_comm] using hu⟩

omit [DecidableEq L] in
/-- The last locations after a location. -/
theorem after_out {k : Bool} {u : Q} (hu : outW op k = some u) (f : Q → Option (L × Bool)) :
    after (Prod.mk l) op f u = some (l, k) := by
  cases op with
  | cnot a c h =>
    cases k <;> simp only [outW, Option.some.injEq] at hu <;> subst hu <;> simp [after, h]
  | meas q => cases k <;> simp [outW] at hu
  | _ =>
    cases k <;> simp only [outW, Option.some.injEq, reduceCtorEq] at hu
    subst hu
    simp [after]

omit [DecidableEq L] in
theorem after_other {u : Q} (hu : u ∉ op.supp) (f : Q → Option (L × Bool)) :
    after (Prod.mk l) op f u = f u := by
  cases op <;> simp_all [after, Op.supp]

omit [DecidableEq L] in
theorem after_cases {q : Q} {e : L × Bool} {f : Q → Option (L × Bool)}
    (h : after (Prod.mk l) op f q = some e) :
    (∃ k, outW op k = some q ∧ e = (l, k)) ∨ (q ∉ op.supp ∧ f q = some e) := by
  by_cases hq : q ∈ op.supp
  · rcases mem_supp_cases hq with ⟨k, hk⟩ | rfl
    · rw [after_out hk] at h
      exact .inl ⟨k, hk, (Option.some.inj h).symm⟩
    · simp [after] at h
  · rw [after_other hq] at h
    exact .inr ⟨hq, h⟩

omit [DecidableEq Q] in
/-- **Faults of a location which give prescribed outputs.** -/
theorem exists_fault (op : Op Q) (b : Bool) (v : Bool → Bool → Bool) (m : Bool) :
    ∃ f : Fault, (∀ p k, (∃ u, outW op k = some u) → oF f p k = v p k) ∧
      ((∃ q, op = .meas q) → (fpic b f).2 = m) :=
  ⟨(((v false false, v false true), m), ((v true false, v true true), m)),
    fun p k _ => by cases p <;> cases k <;> rfl, fun _ => by cases b <;> rfl⟩

end Base

section Sim

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool} {F : FL L → Fault}
  {ω ω' : FL L → Bool} {pr : L → Bool}

/-- The state of a run of the simulation before the program `P`; `lst` gives the last location
on every qubit of the simulated program. -/
structure Inv (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (P : List (AStep Q L))
    (s : St (FQ Q L) (FL L) (FL L × Bool)) (lst : Q → Option (L × Bool)) : Prop where
  nodup : (labels P).Nodup
  fresh : ∀ x, homeL x ∈ labels P → fresh s x
  last : ∀ q i, s.last (.inl q, i) = lE (lst q) i
  inj : ∀ q q' e, lst q = some e → lst q' = some e → q = q'
  done : ∀ q e, lst q = some e → e.1 ∉ labels P
  hist : ∀ q e, lst q = some e → Hist β F ω s e
  res : ∀ q p, ∃ κ, syn κ = 0 ∧ bl s p q = κ + eres p (fO F s.r (lst q))

omit [DecidableEq Q] [DecidableEq L] in
theorem homeL_eq {x : FL L} {e : L × Bool} (h : home x = .inr e) : homeL x = e.1 := by
  rw [homeL, h]
  rfl

omit [DecidableEq Q] [DecidableEq L] in
theorem fO_congr' {s s' : St (FQ Q L) (FL L) (FL L × Bool)} {o : Option (L × Bool)}
    (h : ∀ e, o = some e → ∀ x, home x = .inr e → s'.o x = s.o x) :
    fO F s'.r o = fO F s.r o := by
  cases o with
  | none => rfl
  | some e => exact fO_congr fun x hx => (o_eq_iff.mp (h e rfl x hx)).1

theorem o_ft {P : List (AStep Q L)} {s : St (FQ Q L) (FL L) (FL L × Bool)} {x : FL L}
    (h : homeL x ∉ labels P) : (frun β F ω (ft P) s).o x = s.o x :=
  arun_o_of_notMem (fun hx => h (homeL_mem_of_mem_labels_ft hx)) s

theorem o_ftStep {l : L} {op : Op Q} {s : St (FQ Q L) (FL L) (FL L × Bool)} {x : FL L}
    (h : homeL x ≠ l) : (frun β F ω (ftStep (.loc l op)) s).o x = s.o x :=
  arun_o_of_notMem (fun hx => h (by
    rw [labels_ftStep] at hx
    simpa [AStep.lab?, eq_comm] using homeL_of_mem_stepL hx)) s

theorem ft_cons (t : AStep Q L) (P : List (AStep Q L)) (s : St (FQ Q L) (FL L) (FL L × Bool)) :
    frun β F ω (ft (t :: P)) s = frun β F ω (ft P) (frun β F ω (ftStep t) s) := by
  rw [ft, List.flatMap_cons, frun, arun_append]
  rfl

/-- The surroundings of the first location of a program. -/
theorem Inv.env {l : L} {op : Op Q} {P : List (AStep Q L)}
    {s : St (FQ Q L) (FL L) (FL L × Bool)} {lst : Q → Option (L × Bool)}
    (I : Inv β F ω (.loc l op :: P) s lst) {y : Bool → Bool → W7}
    (hy : StepOK β F ω l op s (frun β F ω (ftStep (.loc l op)) s) y) :
    Env β F ω l op s (frun β F ω (ftStep (.loc l op)) s) (frun β F ω (ft (.loc l op :: P)) s) y
      lst := by
  have hP : l ∉ labels P := (List.nodup_cons.mp I.nodup).1
  have ho : ∀ q e, lst q = some e → ∀ x, home x = .inr e →
      (frun β F ω (ft (.loc l op :: P)) s).o x = s.o x := fun q e he x hx =>
    o_ft (by rw [homeL_eq hx]; exact I.done q e he)
  refine ⟨hy, fun x hx => ?_, fun q e he => (I.hist q e he).congr (ho q e he), fun q p => ?_,
    I.last, I.inj, fun q e he hl => I.done q e he (by simp [hl])⟩
  · rw [ft_cons, o_ft (by rwa [hx])]
  · rw [fO_congr' (s := s) fun e he => ho q e he]
    exact I.res q p

theorem Inv.next {l : L} {op : Op Q} {P : List (AStep Q L)}
    {s : St (FQ Q L) (FL L) (FL L × Bool)} {lst : Q → Option (L × Bool)}
    (I : Inv β F ω (.loc l op :: P) s lst) {y : Bool → Bool → W7}
    (hy : StepOK β F ω l op s (frun β F ω (ftStep (.loc l op)) s) y) :
    Inv β F ω P (frun β F ω (ftStep (.loc l op)) s) (after (Prod.mk l) op lst) := by
  have hP : l ∉ labels P := (List.nodup_cons.mp I.nodup).1
  have ho : ∀ q e, lst q = some e → ∀ x, home x = .inr e →
      (frun β F ω (ftStep (.loc l op)) s).o x = s.o x := fun q e he x hx =>
    o_ftStep fun h => I.done q e he (by rw [← homeL_eq hx, h]; simp)
  refine ⟨(List.nodup_cons.mp I.nodup).2, fun x hx => ?_, fun q i => ?_, fun q q' e h h' => ?_,
    fun q e h => ?_, fun q e h => ?_, fun q p => ?_⟩
  · refine (o_ftStep fun h : homeL x = l => hP (h ▸ hx)).trans (I.fresh x ?_)
    simp [hx]
  · by_cases hq : q ∈ op.supp
    · rcases mem_supp_cases hq with ⟨k, hk⟩ | rfl
      · rw [after_out hk]
        exact (hy.out k q hk).2.1 i
      · rw [(w_eq_iff (s' := (⟨0, 0, 0, fun _ => none, fun _ => (none, none)⟩ :
          St Q L (FL L × Bool))) (v := q)).mp (hy.dead q rfl i) |>.2.2]
        simp [after, lE]
    · rw [after_other hq, (w_eq_iff.mp (hy.other q hq i)).2.2, I.last]
  · rcases after_cases h with ⟨k, hk, rfl⟩ | ⟨hq, h1⟩ <;>
      rcases after_cases h' with ⟨k', hk', he⟩ | ⟨hq', h1'⟩
    · obtain rfl : k = k' := (Prod.mk.inj he).2
      exact Option.some.inj (hk.symm.trans hk')
    · exact absurd (by simp) (I.done q' _ h1')
    · subst he
      exact absurd (by simp) (I.done q _ h1)
    · exact I.inj q q' e h1 h1'
  · rcases after_cases h with ⟨k, hk, rfl⟩ | ⟨hq, h1⟩
    · exact hP
    · exact fun h2 => I.done q e h1 (by simp [h2])
  · rcases after_cases h with ⟨k, hk, rfl⟩ | ⟨hq, h1⟩
    · exact (hy.out k q hk).1
    · exact (I.hist q e h1).congr (ho q e h1)
  · by_cases hq : q ∈ op.supp
    · rcases mem_supp_cases hq with ⟨k, hk⟩ | rfl
      · rw [after_out hk]
        obtain ⟨κ, h1, -, h2⟩ := (hy.out k q hk).2.2 p
        exact ⟨κ, h1, h2⟩
      · refine ⟨0, by decide, ?_⟩
        rw [after, Function.update_self, fO, eres_zero, add_zero]
        funext i
        have := w_eq_iff (s' := (⟨0, 0, 0, fun _ => none, fun _ => (none, none)⟩ :
          St Q L (FL L × Bool))) (v := q) |>.mp (hy.dead q rfl i)
        cases p
        exacts [this.1, this.2.1]
    · rw [after_other hq, fO_congr' (s := s) fun e he => ho q e he]
      have : bl (frun β F ω (ftStep (.loc l op)) s) p q = bl s p q :=
        funext fun i => w_pic (hy.other q hq i) p
      rw [this]
      exact I.res q p

omit [DecidableEq Q] [DecidableEq L] in
/-- Only a measurement writes to the record. -/
theorem StepOK.rec_gad {l : L} {op : Op Q} {s s' : St (FQ Q L) (FL L) (FL L × Bool)}
    {y : Bool → Bool → W7} (hy : StepOK β F ω l op s s' y) (hm : ∀ q, op ≠ .meas q) (i : Fin 7) :
    s'.r (gad l i) = s.r (gad l i) := by
  have h2 := hy.spec
  cases op with
  | prep q =>
    have h3 := h2.2.2 i
    simp only [St.o, Prod.mk.injEq] at h3
    exact h3.1
  | cnot a c h =>
    have h3 := h2.2.2 i
    simp only [St.o, Prod.mk.injEq] at h3
    exact h3.1
  | meas q => exact absurd rfl (hm q)
  | wait q =>
    have h3 := h2.2 i
    simp only [St.o, Prod.mk.injEq] at h3
    exact h3.1

/-- **One location of the program from the outputs**: the run of the location from `t` decodes to
the simulation when the outputs and the measured bit do, and `t` decodes to it off `K`. -/
theorem loc_red {l : L} {op : Op Q} {s : St (FQ Q L) (FL L) (FL L × Bool)}
    {y : Bool → Bool → W7} (hy : StepOK β F ω l op s (frun β F ω (ftStep (.loc l op)) s) y)
    {K K' : Q → Prop} {t : St Q L (L × Bool)} (htr : t.r = drec s.r)
    (htp : ∀ q p, ¬K q → t.pic p q = dec (bl s p q)) (hK2 : ∀ q, ¬K' q → q ∉ op.supp → ¬K q)
    {g : Fault} {a : Bool}
    (h1 : ∀ k u p, outW op k = some u → ¬K' u → idl (β l) (fun p q => t.pic p q) p op k +
      oF g p k + (if isPrep op = true ∧ p ≠ β l then a else 0) =
        dec (bl (frun β F ω (ftStep (.loc l op)) s) p u))
    (h2 : ∀ q, op = .meas q →
      t.pic (β l) q + (fpic (β l) g).2 = drec (frun β F ω (ftStep (.loc l op)) s).r l)
    (G : L → Fault) (h : L → Bool) (hG : G l = g) (hh : h l = a) :
    (exec Prod.mk β G h t (.loc l op)).r = drec (frun β F ω (ftStep (.loc l op)) s).r ∧
      ∀ q p, ¬K' q → (exec Prod.mk β G h t (.loc l op)).pic p q =
        dec (bl (frun β F ω (ftStep (.loc l op)) s) p q) := by
  set s' := frun β F ω (ftStep (.loc l op)) s with hs'
  have hro : ∀ l', l' ≠ l → drec s'.r l' = drec s.r l' := fun l' hl => by
    have : ∀ i, s'.r (gad l' i) = s.r (gad l' i) := fun i =>
      (o_eq_iff.mp (o_ftStep (x := gad l' i) hl)).1
    simp only [drec, this]
  have hrl : (∀ q, op ≠ .meas q) → drec s'.r l = drec s.r l := fun hm => by
    have : ∀ i, s'.r (gad l i) = s.r (gad l i) := fun i => hy.rec_gad hm i
    simp only [drec, this]
  refine ⟨?_, fun q p hq => ?_⟩
  · by_cases hm : ∃ q, op = .meas q
    · obtain ⟨q, rfl⟩ := hm
      rw [base_meas, hG, h2 q rfl, htr]
      funext l'
      by_cases hl : l' = l
      · subst hl; simp
      · simp [hl, hro l' hl]
    · have hm' : ∀ q, op ≠ .meas q := fun q hq => hm ⟨q, hq⟩
      rw [base_rec hm', htr]
      funext l'
      by_cases hl : l' = l
      · subst hl; exact (hrl hm').symm
      · exact (hro l' hl).symm
  · by_cases hs : q ∈ op.supp
    · rcases mem_supp_cases hs with ⟨k, hk⟩ | rfl
      · rw [base_out hk, hG, hh]
        exact h1 k q p hk hq
      · have : bl s' p q = 0 := by
          funext i
          have := w_eq_iff (s' := (⟨0, 0, 0, fun _ => none, fun _ => (none, none)⟩ :
            St Q L (FL L × Bool))) (v := q) |>.mp (hy.dead q rfl i)
          cases p
          exacts [this.1, this.2.1]
        rw [base_dead, this, dec_zero]
    · rw [base_other hs, show bl s' p q = bl s p q from funext fun i => w_pic (hy.other q hs i) p]
      exact htp q p (hK2 q hq hs)

/-- **The first location of a program.** `K'` is the set of the qubits whose last error correction
after this location belongs to a later rectangle, `K` the one before it. -/
theorem Inv.loc {l : L} {op : Op Q} {P : List (AStep Q L)}
    {s : St (FQ Q L) (FL L) (FL L × Bool)} {lst : Q → Option (L × Bool)}
    (I : Inv β F ω (.loc l op :: P) s lst) {y : Bool → Bool → W7}
    (hy : StepOK β F ω l op s (frun β F ω (ftStep (.loc l op)) s) y) (K' : Q → Prop) :
    ∃ K : Q → Prop, (∀ q, K' q → q ∉ op.supp → K q) ∧ ∀ t : St Q L (L × Bool),
      t.r = drec s.r → (∀ q p, ¬K q → t.pic p q = dec (bl s p q)) →
      ∃ (g : Fault) (a : Bool) (S : Finset (FL L × Cx (FL L))),
        (∀ (G : L → Fault) (h : L → Bool), G l = g → h l = a →
          (exec Prod.mk β G h t (.loc l op)).r =
              drec (frun β F ω (ftStep (.loc l op)) s).r ∧
            ∀ q p, ¬K' q → (exec Prod.mk β G h t (.loc l op)).pic p q =
              dec (bl (frun β F ω (ftStep (.loc l op)) s) p q)) ∧
        (g ≠ 0 → S ∈ mal (isPrep op) (β l) l (inputs op lst) ∧
          ∀ z ∈ S, F z.1 ≠ 0 ∧ z.2 = (frun β F ω (ft (.loc l op :: P)) s).ctx z.1 ∧
            (home z.1 = .inl l ∨ (∃ k, ownO op K' k ∧ home z.1 = .inr (l, k)) ∨
              ∃ q e, q ∈ op.supp ∧ K q ∧ lst q = some e ∧ home z.1 = .inr e)) := by
  set s' := frun β F ω (ftStep (.loc l op)) s with hs'
  have E := I.env hy
  rcases E.fine K' with ⟨S, hS, hSz⟩ | hgood
  · refine ⟨fun q => q ∈ op.supp ∨ K' q, fun q hq _ => .inr hq, fun t htr htp => ?_⟩
    classical
    obtain ⟨g, g1, g2⟩ := exists_fault op (β l)
      (fun p k => idl (β l) (fun p q => t.pic p q) p op k +
        ((outW op k).elim 0 fun u => dec (bl s' p u)))
      ((∑ q ∈ op.supp.toFinset, t.pic (β l) q) + drec s'.r l)
    refine ⟨g, 0, S, loc_red (K := fun q => q ∈ op.supp ∨ K' q) hy htr htp
      (fun q h1 h2 h3 => h3.elim h2 h1) (fun k u p hu _ => ?_) (fun q hq => ?_), fun _ =>
      ⟨hS, fun z hz => ?_⟩⟩
    · rw [g1 p k ⟨u, hu⟩, hu, ite_self, add_zero, Option.elim_some, ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
    · rw [g2 ⟨q, hq⟩]
      subst hq
      simp only [Op.supp, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, sum_singleton]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · obtain ⟨h1, h2, h3⟩ := hSz z hz
      refine ⟨h1, h2, h3.imp id (Or.imp id ?_)⟩
      rintro ⟨e, he, hh⟩
      obtain ⟨q, hq, hl⟩ := Env.input he
      exact ⟨q, e, hq, .inl hq, hl, hh⟩
  · refine ⟨fun q => q ∉ op.supp ∧ K' q, fun q h1 h2 => ⟨h2, h1⟩, fun t htr htp => ?_⟩
    have hv : ∀ q ∈ op.supp, ∀ p, t.pic p q = dec (bl s p q) := fun q hq p =>
      htp q p fun h => h.1 hq
    refine ⟨0, (outW op false).elim 0 fun u => dec (bl s' (!β l) u), ∅,
      loc_red (K := fun q => q ∉ op.supp ∧ K' q) hy htr htp (fun q h1 h2 h3 => h1 h3.2)
        (fun k u p hu hK => ?_)
        (fun q hq => ?_), fun h => absurd rfl h⟩
    · have h0 : oF 0 p k = 0 := by cases p <;> cases k <;> rfl
      rw [h0, add_zero]
      by_cases hp : isPrep op = true ∧ p ≠ β l
      · rw [ite_eq_left hp]
        obtain rfl : p = !β l := by
          have := hp.2
          revert this
          cases p <;> cases β l <;> simp
        cases op with
        | prep q =>
          cases k <;> simp only [outW, reduceCtorEq] at hu
          rw [outW, hu]
          exact zero_add _
        | _ => simp [isPrep] at hp
      · rw [ite_eq_right hp, add_zero, hgood.1 k u hu hK p fun h => by_contra fun h' => hp ⟨h, h'⟩]
        cases op with
        | cnot a c h =>
          have ha := hv a (by simp [Op.supp]) p
          have hc := hv c (by simp [Op.supp]) p
          cases k <;> simp only [idl, ha, hc]
        | wait q =>
          have ha := hv q (by simp [Op.supp]) p
          simp only [idl, ha]
        | _ => rfl
    · rw [show (fpic (β l) 0).2 = 0 by cases β l <;> rfl, add_zero, hv q (by simp [hq, Op.supp])]
      exact (hgood.2 q hq).symm

/-! ### The classical steps -/

/-- The classical steps relabel and correct the blocks as they relabel and correct the qubits. -/
theorem ftStep_sel (q : Q) (c : (L → Bool) → Q) (s : St (FQ Q L) (FL L) (FL L × Bool)) :
    let s' := frun β F ω (ftStep (.sel q c)) s
    (∀ u i, s'.w (.inl u, i) = s.w (.inl (Equiv.swap q (c (drec s.r)) u), i)) ∧
      ∀ x, s'.o x = s.o x := by
  obtain ⟨g1, g2, g3⟩ := arun_tsel (mk := (Prod.mk : FL L → Bool → _)) (β := ftB β) (F := F)
    (ω := ω) (.inl q : FB Q L) (fun r => .inl (c (drec r))) s
  refine ⟨fun u i => (g1 _ i).trans ?_, fun x => o_eq_iff.mpr ⟨congrFun g2 x, congrFun g3 x⟩⟩
  congr 2
  simp only [Equiv.swap_apply_def, Sum.inl.injEq]
  split_ifs <;> rfl

theorem ftStep_fix (q : Q) (f g : (L → Bool) → Bool)
    (s : St (FQ Q L) (FL L) (FL L × Bool)) :
    let s' := frun β F ω (ftStep (.fix q f g)) s
    (∀ u p, bl s' p u = bl s p u + if u = q ∧ (if p then g (drec s.r) else f (drec s.r)) = true
        then 1 else 0) ∧ (∀ x, s'.o x = s.o x) ∧ s'.last = s.last := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := arun_tfix (mk := (Prod.mk : FL L → Bool → _))
    (β := ftB β) (F := F) (ω := ω) (.inl q : FB Q L) (fun r _ => f (drec r))
    (fun r _ => g (drec r)) s
  refine ⟨fun u p => funext fun i => ?_,
    fun x => o_eq_iff.mpr ⟨congrFun g4 x, congrFun g6 x⟩, g5⟩
  by_cases hu : u = q
  · subst hu
    cases p
    · refine (g1 i).trans ?_
      cases f (drec s.r) <;> simp [bl, St.pic] <;> rfl
    · refine (g2 i).trans ?_
      cases g (drec s.r) <;> simp [bl, St.pic] <;> rfl
  · have : bl s p u i = _ := (w_pic (g3 (.inl u) i (by simpa using hu)) p).symm
    simp only [hu, false_and, ite_false, add_zero]
    exact this.symm

omit [DecidableEq L] in
theorem base_sel (q : Q) (c : (L → Bool) → Q) (t : St Q L (L × Bool)) [DecidableEq L]
    {G : L → Fault} {h : L → Bool} (p : Bool) (u : Q) :
    (exec Prod.mk β G h t (.sel q c)).pic p u = t.pic p (Equiv.swap q (c t.r) u) := by
  cases p <;> rfl

theorem base_fix (q : Q) (f g : (L → Bool) → Bool) (t : St Q L (L × Bool))
    {G : L → Fault} {h : L → Bool} (p : Bool) (u : Q) :
    (exec Prod.mk β G h t (.fix q f g)).pic p u =
      t.pic p u + if u = q ∧ (if p then g t.r else f t.r) = true then 1 else 0 := by
  by_cases hu : u = q
  · subst hu
    cases p
    · cases hf : f t.r <;> simp [St.pic, exec, hf] <;> rfl
    · cases hf : g t.r <;> simp [St.pic, exec, hf] <;> rfl
  · cases p <;> simp [St.pic, exec, hu]

theorem syn_one_ite (b : Prop) [Decidable b] : syn (if b then (1 : W7) else 0) = 0 := by
  split_ifs <;> decide

theorem par_one_ite (b : Prop) [Decidable b] :
    par (if b then (1 : W7) else 0) = if b then 1 else 0 := by
  split_ifs <;> decide

theorem Inv.sel {q : Q} {c : (L → Bool) → Q} {P : List (AStep Q L)}
    {s : St (FQ Q L) (FL L) (FL L × Bool)} {lst : Q → Option (L × Bool)}
    (I : Inv β F ω (.sel q c :: P) s lst) :
    Inv β F ω P (frun β F ω (ftStep (.sel q c)) s) (lst ∘ Equiv.swap q (c (drec s.r))) := by
  obtain ⟨h1, h2⟩ := ftStep_sel (β := β) (F := F) (ω := ω) q c s
  refine ⟨I.nodup, fun x hx => (h2 x).trans (I.fresh x hx), fun u i =>
    (w_eq_iff.mp (h1 u i)).2.2.trans (I.last _ i), fun u u' e h h' =>
    (Equiv.swap q _).injective (I.inj _ _ e h h'), fun u e h => I.done _ e h,
    fun u e h => (I.hist _ e h).congr fun x _ => h2 x, fun u p => ?_⟩
  rw [fO_congr' (s := s) fun e _ x _ => h2 x,
    show bl (frun β F ω (ftStep (.sel q c)) s) p u = _ from funext fun i => w_pic (h1 u i) p]
  exact I.res _ p

theorem Inv.fix {q : Q} {f g : (L → Bool) → Bool} {P : List (AStep Q L)}
    {s : St (FQ Q L) (FL L) (FL L × Bool)} {lst : Q → Option (L × Bool)}
    (I : Inv β F ω (.fix q f g :: P) s lst) :
    Inv β F ω P (frun β F ω (ftStep (.fix q f g)) s) lst := by
  obtain ⟨h1, h2, h3⟩ := ftStep_fix (β := β) (F := F) (ω := ω) q f g s
  refine ⟨I.nodup, fun x hx => (h2 x).trans (I.fresh x hx), fun u i =>
    (congrFun h3 _).trans (I.last _ i), I.inj, I.done,
    fun u e h => (I.hist _ e h).congr fun x _ => h2 x, fun u p => ?_⟩
  rw [fO_congr' (s := s) fun e _ x _ => h2 x, h1]
  obtain ⟨κ, h, hκ⟩ := I.res u p
  exact ⟨κ + if u = q ∧ (if p then g (drec s.r) else f (drec s.r)) = true then 1 else 0,
    by rw [syn_add, h, syn_one_ite, add_zero], by rw [hκ, add_right_comm]⟩

/-! ### The induction -/

/-- The records of the run of the program are the decoded records of the simulation, before every
step. -/
def Trk (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (G : L → Fault) (h : L → Bool) :
    List (AStep Q L) → St (FQ Q L) (FL L) (FL L × Bool) → St Q L (L × Bool) → Prop
  | [], s, t => t.r = drec s.r
  | a :: P, s, t => t.r = drec s.r ∧
      Trk β F ω G h P (frun β F ω (ftStep a) s) (exec Prod.mk β G h t a)

theorem Trk.congr {G G' : L → Fault} {h h' : L → Bool} {P : List (AStep Q L)}
    (hP : ∀ l ∈ labels P, G l = G' l ∧ h l = h' l) {s : St (FQ Q L) (FL L) (FL L × Bool)}
    {t : St Q L (L × Bool)} (H : Trk β F ω G h P s t) : Trk β F ω G' h' P s t := by
  induction P generalizing s t with
  | nil => exact H
  | cons a P ih =>
    refine ⟨H.1, ?_⟩
    have h1 : exec Prod.mk β G h t a = exec Prod.mk β G' h' t a :=
      arun_congr (P := [a]) (fun l hl => hP l (by cases a <;> simp_all)) t
    rw [← h1]
    exact ih (fun l hl => hP l (by cases a <;> simp [hl])) H.2

theorem Trk.final {G : L → Fault} {h : L → Bool} {P : List (AStep Q L)}
    {s : St (FQ Q L) (FL L) (FL L × Bool)} {t : St Q L (L × Bool)}
    (H : Trk β F ω G h P s t) : (brun β G h P t).r = drec (frun β F ω (ft P) s).r := by
  induction P generalizing s t with
  | nil => exact H
  | cons a P ih =>
    rw [ft_cons]
    exact ih H.2

/-- **The malignant sets of the faults `G`**: `W l` is malignant for `l` in its context and
consists of faulty locations in their contexts, in the simulation of the program `P` or in an
error correction before it on a qubit in `K`; the sets are disjoint. -/
def Wit (β : L → Bool) (F : FL L → Fault) (pr : L → Bool) (P : List (AStep Q L))
    (lst : Q → Option (L × Bool)) (K : Q → Prop) (se : St (FQ Q L) (FL L) (FL L × Bool))
    (te : St Q L (L × Bool)) (G : L → Fault) (W : L → Finset (FL L × Cx (FL L))) : Prop :=
  (∀ l, G l ≠ 0 → l ∈ labels P ∧ W l ∈ mal (pr l) (β l) l (te.ctx l) ∧
    ∀ z ∈ W l, F z.1 ≠ 0 ∧ z.2 = se.ctx z.1 ∧
      (homeL z.1 ∈ labels P ∨ ∃ q e, K q ∧ lst q = some e ∧ home z.1 = .inr e)) ∧
  ∀ l l', l ≠ l' → G l ≠ 0 → G l' ≠ 0 → Disjoint (W l) (W l')

omit [DecidableEq L] in
/-- **The witnesses of a location and those of the rest of the program are disjoint**: the first
sit in the gadget of the location, in the error corrections of its outputs which are not followed,
or in the last error corrections of the followed qubits of its support; the others in the gadgets
of the rest, or in the last error corrections of the qubits followed after the location. -/
theorem Inv.disj {l : L} {op : Op Q} {P : List (AStep Q L)}
    {s : St (FQ Q L) (FL L) (FL L × Bool)} {lst : Q → Option (L × Bool)}
    (I : Inv β F ω (.loc l op :: P) s lst) {K K' : Q → Prop}
    {S W : Finset (FL L × Cx (FL L))}
    (hS : ∀ z ∈ S, home z.1 = .inl l ∨ (∃ k, ownO op K' k ∧ home z.1 = .inr (l, k)) ∨
      ∃ q e, q ∈ op.supp ∧ K q ∧ lst q = some e ∧ home z.1 = .inr e)
    (hW : ∀ z ∈ W, homeL z.1 ∈ labels P ∨
      ∃ q e, K' q ∧ after (Prod.mk l) op lst q = some e ∧ home z.1 = .inr e) :
    Disjoint S W := by
  have hlP : l ∉ labels P := (List.nodup_cons.mp I.nodup).1
  rw [Finset.disjoint_left]
  intro z hz hz'
  have z3 := hS z hz
  have z3' := hW z hz'
  rcases z3 with z3 | ⟨k, ⟨u, hu, hKu⟩, z3⟩ | ⟨q, e, hq, -, h5, h6⟩
  · rcases z3' with z3' | ⟨q', e', -, -, h6'⟩
    · exact hlP (by simpa [homeL, z3] using z3')
    · rw [z3] at h6'
      cases h6'
  · rcases z3' with z3' | ⟨q', e', h4', h5', h6'⟩
    · exact hlP (by simpa [homeL, z3] using z3')
    · obtain rfl : (l, k) = e' := by simpa using z3.symm.trans h6'
      rcases after_cases h5' with ⟨k', hk', he⟩ | ⟨-, h5'⟩
      · obtain rfl : k = k' := (Prod.mk.inj he).2
        obtain rfl : u = q' := Option.some.inj (hu.symm.trans hk')
        exact hKu h4'
      · exact I.done q' _ h5' (by simp)
  · have hel := I.done q e h5
    rcases z3' with z3' | ⟨q', e', -, h5', h6'⟩
    · exact hel (by rw [homeL_eq h6] at z3'; simp [z3'])
    · obtain rfl : e = e' := by simpa using h6.symm.trans h6'
      rcases after_cases h5' with ⟨k', hk', rfl⟩ | ⟨hq', h5'⟩
      · exact hel (by simp)
      · exact hq' (I.inj q q' e h5 h5' ▸ hq)

/-- **The level reduction** for a program. -/
theorem sim (P : List (AStep Q L)) : ∀ (s : St (FQ Q L) (FL L) (FL L × Bool))
    (lst : Q → Option (L × Bool)), Inv β F ω P s lst →
    (∀ l op, .loc l op ∈ P → pr l = isPrep op) →
    ∃ K : Q → Prop, ∀ t : St Q L (L × Bool), t.last = lst → t.r = drec s.r →
      (∀ q p, ¬K q → t.pic p q = dec (bl s p q)) →
      ∃ G h W, Trk β F ω G h P s t ∧
        Wit β F pr P lst K (frun β F ω (ft P) s) (brun β G h P t) G W := by
  induction P with
  | nil =>
    intro s lst I _
    exact ⟨fun _ => False, fun t _ hr _ => ⟨0, 0, fun _ => ∅, hr, fun l hl => absurd rfl hl,
      fun l _ _ hl => absurd rfl hl⟩⟩
  | cons a P ih =>
    intro s lst I hpr
    cases a with
    | sel q c =>
      obtain ⟨K', hK'⟩ := ih _ _ I.sel fun l op h => hpr l op (List.mem_cons_of_mem _ h)
      obtain ⟨h1, h2⟩ := ftStep_sel (β := β) (F := F) (ω := ω) q c s
      set π := Equiv.swap q (c (drec s.r)) with hπ
      have hr : (frun β F ω (ftStep (.sel q c)) s).r = s.r :=
        funext fun x => (o_eq_iff.mp (h2 x)).1
      refine ⟨K' ∘ π, fun t hl ht hp => ?_⟩
      obtain ⟨G, h, W, H, hW⟩ := hK' (exec Prod.mk β 0 0 t (.sel q c))
        (by simp only [exec, hl, ht]; rfl) (by rw [hr]; exact ht) fun u p hu => by
          rw [base_sel, ht, show bl (frun β F ω (ftStep (.sel q c)) s) p u = _ from
            funext fun i => w_pic (h1 u i) p]
          exact hp _ p (by simpa [hπ] using hu)
      refine ⟨G, h, W, ⟨ht, H⟩, fun l hG => ?_, hW.2⟩
      obtain ⟨w1, w2, w3⟩ := hW.1 l hG
      refine ⟨w1, w2, fun z hz => ?_⟩
      obtain ⟨z1, z2, z3⟩ := w3 z hz
      refine ⟨z1, by rw [ft_cons]; exact z2, z3.imp id ?_⟩
      rintro ⟨u, e, hu, he, hh⟩
      exact ⟨π u, e, by simpa [hπ] using hu, he, hh⟩
    | fix q f g =>
      obtain ⟨K, hK⟩ := ih _ _ I.fix fun l op h => hpr l op (List.mem_cons_of_mem _ h)
      obtain ⟨h1, h2, h3⟩ := ftStep_fix (β := β) (F := F) (ω := ω) q f g s
      have hr : (frun β F ω (ftStep (.fix q f g)) s).r = s.r :=
        funext fun x => (o_eq_iff.mp (h2 x)).1
      refine ⟨K, fun t hl ht hp => ?_⟩
      obtain ⟨G, h, W, H, hW⟩ := hK (exec Prod.mk β 0 0 t (.fix q f g))
        hl (by rw [hr]; exact ht) fun u p hu => by
          rw [base_fix, ht, h1, hp u p hu, add_comm (bl s p u), dec_add_of_syn (syn_one_ite _),
            par_one_ite, add_comm]
      refine ⟨G, h, W, ⟨ht, H⟩, fun l hG => ?_, hW.2⟩
      obtain ⟨w1, w2, w3⟩ := hW.1 l hG
      exact ⟨w1, w2, fun z hz => by rw [ft_cons]; exact w3 z hz⟩
    | loc l op =>
      obtain ⟨y, hy⟩ := stepOK (β := β) (F := F) (ω := ω) (s := s) l op fun x hx =>
        I.fresh x (by simp [hx])
      have hlP : l ∉ labels P := (List.nodup_cons.mp I.nodup).1
      obtain ⟨K', hK'⟩ := ih _ _ (I.next hy) fun l op h => hpr l op (List.mem_cons_of_mem _ h)
      obtain ⟨K, hKK, hK⟩ := I.loc hy K'
      refine ⟨K, fun t hl ht hp => ?_⟩
      obtain ⟨g, a, S, h1, h2⟩ := hK t ht hp
      -- the run after the location
      set t' := exec Prod.mk β (fun _ => g) (fun _ => a) t (.loc l op) with ht'
      obtain ⟨r1, r2⟩ := h1 (fun _ => g) (fun _ => a) rfl rfl
      obtain ⟨G', h', W', H, hW1, hW2⟩ := hK' t' (by rw [ht', ← hl]; rfl) r1 r2
      classical
      have hne : ∀ l' ∈ labels P, l' ≠ l := fun l' h h' => hlP (h' ▸ h)
      set G := Function.update G' l g with hG
      set h := Function.update h' l a with hh
      have hc : ∀ l' ∈ labels P, G' l' = G l' ∧ h' l' = h l' := fun l' hl' => by
        simp [hG, hh, hne l' hl']
      have hG0 : ∀ l', l' ≠ l → G l' = G' l' := fun l' hl' => by simp [hG, hl']
      have ht1 : exec Prod.mk β G h t (.loc l op) = t' := by
        simp only [ht', exec, hG, hh, Function.update_self]
      have hrun : brun β G h (.loc l op :: P) t = brun β G' h' P t' := by
        rw [brun, arun_cons, ht1, brun]
        exact (arun_congr hc t').symm
      refine ⟨G, h, Function.update W' l S, ⟨ht, ?_⟩, ?_, ?_⟩
      · rw [ht1]
        exact H.congr hc
      · intro l' hl'
        by_cases hll : l' = l
        · subst hll
          obtain ⟨w1, w2⟩ := h2 (by simpa [hG] using hl')
          have hctx : (brun β G h (.loc l' op :: P) t).ctx l' = inputs op lst := by
            rw [hrun, (o_eq_iff.mp (arun_o_of_notMem hlP t')).2, ht', ← hl]
            simp [exec]
          rw [Function.update_self, hctx, hpr l' op (by simp)]
          refine ⟨by simp, w1, fun z hz => ?_⟩
          obtain ⟨z1, z2, z3⟩ := w2 z hz
          refine ⟨z1, z2, ?_⟩
          rcases z3 with z3 | ⟨k, -, z3⟩ | ⟨q, e, -, h4, h5, h6⟩
          · exact .inl (by rw [homeL, z3]; simp)
          · exact .inl (by rw [homeL, z3]; simp)
          · exact .inr ⟨q, e, h4, h5, h6⟩
        · obtain ⟨w1, w2, w3⟩ := hW1 l' (by rwa [hG0 l' hll] at hl')
          rw [Function.update_of_ne hll, hrun]
          refine ⟨by simp [w1], w2, fun z hz => ?_⟩
          obtain ⟨z1, z2, z3⟩ := w3 z hz
          refine ⟨z1, by rw [ft_cons]; exact z2, ?_⟩
          rcases z3 with z3 | ⟨q, e, h4, h5, h6⟩
          · exact .inl (by simp [z3])
          · rcases after_cases h5 with ⟨k, -, rfl⟩ | ⟨hq, h5⟩
            · exact .inl (by rw [homeL_eq h6]; simp)
            · exact .inr ⟨q, e, hKK q h4 hq, h5, h6⟩
      · -- disjointness
        have key : ∀ l', l' ≠ l → G l ≠ 0 → G l' ≠ 0 → Disjoint S (W' l') :=
          fun l' hll hl0 hl0' => I.disj (fun z hz => ((h2 (by simpa [hG] using hl0)).2 z hz).2.2)
            fun z hz => ((hW1 l' (by rwa [hG0 l' hll] at hl0')).2.2 z hz).2.2
        intro l₁ l₂ h12 hl₁ hl₂
        by_cases e1 : l₁ = l
        · subst e1
          rw [Function.update_self, Function.update_of_ne h12.symm]
          exact key l₂ h12.symm hl₁ hl₂
        · by_cases e2 : l₂ = l
          · subst e2
            rw [Function.update_self, Function.update_of_ne h12]
            exact (key l₁ h12 hl₂ hl₁).symm
          · rw [Function.update_of_ne e1, Function.update_of_ne e2]
            exact hW2 l₁ l₂ h12 (by rwa [hG0 l₁ e1] at hl₁) (by rwa [hG0 l₂ e2] at hl₂)

/-! ### Two tapes -/

/-- **The bit of the tape of the simulated program** at a preparation, as a function of the tape
of the simulation: the logical value of the conjugate picture of the attempt which is used. -/
def tp (β : L → Bool) (F : FL L → Fault) (ω : FL L → Bool) (l : L) : Bool :=
  par (aw (β l) (!β l) 0 fun x => ω (att (.inl l) (pickT β F (.inl l)) x))

/-- The states of two runs differ by codewords and by their logical values. -/
def Dif (s s' : St (FQ Q L) (FL L) (FL L × Bool)) (t t' : St Q L (L × Bool)) : Prop :=
  ∀ q p, ∃ κ, syn κ = 0 ∧ bl s' p q = bl s p q + κ ∧ t'.pic p q = t.pic p q + par κ

theorem w7_add_self (x : W7) : x + x = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (x i)

omit [DecidableEq L] in
theorem awE_two (σ : Slot L) (t : Fin 3) (p : Bool) : awE β F ω' σ t p = awE β F ω σ t p +
    (aw (pol β σ) p 0 (fun x => ω (att σ t x)) + aw (pol β σ) p 0 fun x => ω' (att σ t x)) := by
  rw [awE, awE, aw_tape _ _ _ fun x => ω' (att σ t x), aw_tape _ _ _ fun x => ω (att σ t x),
    ← add_assoc, add_assoc (aw _ _ _ 0), w7_add_self, add_zero]

omit [DecidableEq Q] [DecidableEq L] in
theorem Hist.fO_eq {s : St (FQ Q L) (FL L) (FL L × Bool)} {e : L × Bool} (h : Hist β F ω s e) :
    fO F s.r (some e) = fun u => F (labE e (fun h => pickT β F (.inr (e, h))) u) := by
  have : (fun h => pick s.r (.inr (e, h))) = fun h => pickT β F (.inr (e, h)) :=
    funext fun h' => pick_eq_pickT fun t x => (o_eq_iff.mp (h.1 h' t x)).1
  rw [fO, this]

omit [DecidableEq Q] [DecidableEq L] in
/-- **The words of one location of two runs**, before the error correction: they differ by a
codeword, and the logical values of the program by its parity. -/
theorem dif_words {l : L} {op : Op Q} {s s' s₁ s₁' : St (FQ Q L) (FL L) (FL L × Bool)}
    {t t' : St Q L (L × Bool)} {h h' : L → Bool} {y y' : Bool → Bool → W7}
    (hy : StepOK β F ω l op s s₁ y) (hy' : StepOK β F ω' l op s' s₁' y')
    (hd : Dif s s' t t') (hh : h' l = h l + (tp β F ω l + tp β F ω' l)) :
    ∀ k u, outW op k = some u → ∀ p, ∃ δ, syn δ = 0 ∧ y' k p = y k p + δ ∧
      idl (β l) (fun p q => t'.pic p q) p op k +
        (if isPrep op = true ∧ p ≠ β l then h' l else 0) =
      idl (β l) (fun p q => t.pic p q) p op k +
        (if isPrep op = true ∧ p ≠ β l then h l else 0) + par δ := by
  intro k u hu p
  have e := hy.spec
  have e' := hy'.spec
  cases op with
  | meas q => cases k <;> simp [outW] at hu
  | wait q =>
    cases k <;> simp only [outW, Option.some.injEq, reduceCtorEq] at hu
    obtain ⟨κ, k1, k2, k3⟩ := hd q p
    refine ⟨κ, k1, ?_, ?_⟩
    · rw [e.1, e'.1, k2, add_right_comm]
    · simp [idl, isPrep, k3]
  | cnot a c hac =>
    obtain ⟨κ, k1, k2, k3⟩ := hd a p
    obtain ⟨κ', k1', k2', k3'⟩ := hd c p
    cases k
    · refine ⟨κ + if β l ^^ p then κ' else 0, ?_, ?_, ?_⟩
      · split_ifs <;> simp [syn_add, k1, k1']
      · rw [e.1, e'.1, k2, k2']
        split_ifs
        · abel
        · simp only [add_zero]; exact add_right_comm _ _ _
      · simp only [idl, isPrep, k3, k3', Bool.false_eq_true, false_and, ite_false, add_zero]
        split_ifs
        · rw [par_add]; abel
        · simp only [add_zero]
    · refine ⟨κ' + if β l ^^ p then 0 else κ, ?_, ?_, ?_⟩
      · split_ifs <;> simp [syn_add, k1, k1']
      · rw [e.2.1, e'.2.1, k2, k2']
        split_ifs
        · simp only [add_zero]; exact add_right_comm _ _ _
        · abel
      · simp only [idl, isPrep, k3, k3', Bool.false_eq_true, false_and, ite_false, add_zero]
        split_ifs
        · simp only [add_zero]
        · rw [par_add]; abel
  | prep q =>
    cases k <;> simp only [outW, Option.some.injEq, reduceCtorEq] at hu
    have p1 : pick s₁.r (.inl l) = pickT β F (.inl l) :=
      pick_eq_pickT fun t x => (o_eq_iff.mp (e.2.1 t x)).1
    have p2 : pick s₁'.r (.inl l) = pickT β F (.inl l) :=
      pick_eq_pickT fun t x => (o_eq_iff.mp (e'.2.1 t x)).1
    have t1 := att_tape (β l) fun x => ω (att (.inl l) (pickT β F (.inl l)) x)
    have t2 := att_tape (β l) fun x => ω' (att (.inl l) (pickT β F (.inl l)) x)
    refine ⟨aw (pol β (.inl l)) p 0 (fun x => ω (att (.inl l) (pickT β F (.inl l)) x)) +
      aw (pol β (.inl l)) p 0 fun x => ω' (att (.inl l) (pickT β F (.inl l)) x), ?_, ?_, ?_⟩
    rotate_left
    · rw [e.1, e'.1, p1, p2, awE_two (ω := ω) (ω' := ω'), add_right_comm]
    · rw [par_add]
      by_cases hp : p = β l
      · subst hp
        rw [show pol β (.inl l) = β l from rfl, t1.1.2, t2.1.2]
        simp [idl]
      · obtain rfl : p = !β l := by revert hp; cases p <;> cases β l <;> simp
        rw [ite_eq_left ⟨rfl, hp⟩, ite_eq_left ⟨rfl, hp⟩, hh]
        exact (zero_add _).trans (congrArg (· + _) (zero_add _).symm)
    · rw [syn_add]
      by_cases hp : p = β l
      · subst hp
        rw [show pol β (.inl l) = β l from rfl, t1.1.1, t2.1.1, add_zero]
      · obtain rfl : p = !β l := by revert hp; cases p <;> cases β l <;> simp
        rw [show pol β (.inl l) = β l from rfl, t1.2.2, t2.2.2, add_zero]

/-- One location of two runs. -/
theorem dif_loc {l : L} {op : Op Q} {s s' : St (FQ Q L) (FL L) (FL L × Bool)}
    {t t' : St Q L (L × Bool)} {G : L → Fault} {h h' : L → Bool}
    (hf : ∀ x, homeL x = l → fresh s x) (hf' : ∀ x, homeL x = l → fresh s' x)
    (hd : Dif s s' t t') (hh : h' l = h l + (tp β F ω l + tp β F ω' l))
    (hr' : t'.r = drec s'.r)
    (h1 : (exec Prod.mk β G h t (.loc l op)).r = drec (frun β F ω (ftStep (.loc l op)) s).r) :
    Dif (frun β F ω (ftStep (.loc l op)) s) (frun β F ω' (ftStep (.loc l op)) s')
        (exec Prod.mk β G h t (.loc l op)) (exec Prod.mk β G h' t' (.loc l op)) ∧
      (exec Prod.mk β G h' t' (.loc l op)).r =
        drec (frun β F ω' (ftStep (.loc l op)) s').r := by
  obtain ⟨y, hy⟩ := stepOK (β := β) (F := F) (ω := ω) (s := s) l op hf
  obtain ⟨y', hy'⟩ := stepOK (β := β) (F := F) (ω := ω') (s := s') l op hf'
  set s₁ := frun β F ω (ftStep (.loc l op)) s with hs₁
  set s₁' := frun β F ω' (ftStep (.loc l op)) s' with hs₁'
  constructor
  · -- the words before the error correction
    have key := dif_words (β := β) (F := F) (ω := ω) (ω' := ω') hy hy' hd hh
    intro q p
    by_cases hq : q ∈ op.supp
    · rcases mem_supp_cases hq with ⟨k, hk⟩ | rfl
      · obtain ⟨δ, d1, d2, d3⟩ := key k q hk p
        obtain ⟨o1, -, o2⟩ := hy.out k q hk
        obtain ⟨o1', -, o2'⟩ := hy'.out k q hk
        obtain ⟨κ, a1, a2, a3⟩ := o2 p
        obtain ⟨κ', a1', a2', a3'⟩ := o2' p
        rw [o1.fO_eq] at a2 a3
        rw [o1'.fO_eq] at a2' a3'
        refine ⟨κ + κ', by rw [syn_add, a1, a1', add_zero], ?_, ?_⟩
        · rw [a3, a3', add_right_comm, ← add_assoc κ, w7_add_self, zero_add]
        · rw [base_out hk, base_out hk, add_right_comm, d3, par_add, a2, a2', d2,
            add_right_comm (y k p) δ, add_comm _ δ, dec_add_of_syn d1]
          have : ∀ A B C D E : Bool, C + E + B + D = C + D + E + (A + (B + A)) := by decide
          exact this _ _ _ _ _
      · have z : ∀ {s₂ : St (FQ Q L) (FL L) (FL L × Bool)},
            (∀ i, s₂.w (.inl q, i) = (false, false, none)) → bl s₂ p q = 0 := by
          intro s₂ h
          funext i
          have := w_eq_iff (s' := (⟨0, 0, 0, fun _ => none, fun _ => (none, none)⟩ :
            St Q L (FL L × Bool))) (v := q) |>.mp (h i)
          cases p
          exacts [this.1, this.2.1]
        refine ⟨0, by decide, ?_, ?_⟩
        · rw [z (hy.dead q rfl), z (hy'.dead q rfl), add_zero]
        · rw [base_dead, base_dead]
          decide
    · obtain ⟨κ, k1, k2, k3⟩ := hd q p
      refine ⟨κ, k1, ?_, ?_⟩
      · rw [show bl s₁ p q = bl s p q from funext fun i => w_pic (hy.other q hq i) p,
          show bl s₁' p q = bl s' p q from funext fun i => w_pic (hy'.other q hq i) p, k2]
      · rw [base_other hq, base_other hq, k3]
  · funext l'
    have ho : ∀ {ω} {s : St (FQ Q L) (FL L) (FL L × Bool)}, l' ≠ l →
        drec (frun β F ω (ftStep (.loc l op)) s).r l' = drec s.r l' := fun {ω s} hl => by
      have : ∀ i, (frun β F ω (ftStep (.loc l op)) s).r (gad l' i) = s.r (gad l' i) := fun i =>
        (o_eq_iff.mp (o_ftStep (x := gad l' i) hl)).1
      simp only [drec, this]
    by_cases hm : ∃ q, op = .meas q
    · obtain ⟨q, rfl⟩ := hm
      by_cases hl : l' = l
      · subst hl
        obtain ⟨κ, k1, k2, k3⟩ := hd q (β l')
        have a1 := congrFun h1 l'
        rw [base_meas, Function.update_self] at a1 ⊢
        have e1 : drec s₁'.r l' = drec s₁.r l' + par κ := by
          have : (fun i => s₁'.r (gad l' i)) = κ + fun i => s₁.r (gad l' i) := funext fun i => by
            have b1 := (o_eq_iff.mp (show s₁'.o (gad l' i) = (⟨0, 0, fun _ => _, fun _ => none,
              fun _ => _⟩ : St Q L (FL L × Bool)).o l' from hy'.spec i)).1
            have b2 := (o_eq_iff.mp (show s₁.o (gad l' i) = (⟨0, 0, fun _ => _, fun _ => none,
              fun _ => _⟩ : St Q L (FL L × Bool)).o l' from hy.spec i)).1
            rw [Pi.add_apply, b1, b2, k2, Pi.add_apply]
            ring
          rw [drec, this, dec_add_of_syn k1, add_comm]
          rfl
        rw [e1, ← a1, k3, add_right_comm]
      · rw [base_meas, Function.update_of_ne hl, hr', ho hl]
    · have hm' : ∀ q, op ≠ .meas q := fun q hq => hm ⟨q, hq⟩
      rw [base_rec hm', hr']
      by_cases hl : l' = l
      · subst hl
        exact congrArg dec (funext fun i => (hy'.rec_gad hm' i).symm)
      · rw [ho hl]

/-- **Two tapes**: the run of the simulation with the tape `ω'` decodes to the run of the program
with the same faults `G`, and the choices are the same as for the tape `ω`. -/
theorem pair {G : L → Fault} {h h' : L → Bool} {P : List (AStep Q L)}
    {s s' : St (FQ Q L) (FL L) (FL L × Bool)} {t t' : St Q L (L × Bool)}
    (hn : (labels P).Nodup) (hf : ∀ x, homeL x ∈ labels P → fresh s x)
    (hf' : ∀ x, homeL x ∈ labels P → fresh s' x) (hd : Dif s s' t t')
    (hh : ∀ l ∈ labels P, h' l = h l + (tp β F ω l + tp β F ω' l))
    (hT : Trk β F ω G h P s t) (hr' : t'.r = drec s'.r) (hA : Agree Prod.mk β G h h' P t t') :
    Trk β F ω' G h' P s' t' ∧ Agree Prod.mk (ftB β) F ω ω' (ft P) s s' := by
  have hsyn : ∀ p q, syn (bl s p q) = syn (bl s' p q) := fun p q => by
    obtain ⟨κ, k1, k2, -⟩ := hd q p
    rw [k2, syn_add, k1, add_zero]
  induction P generalizing s s' t t' with
  | nil => exact ⟨hr', trivial⟩
  | cons a P ih =>
    have hr : t.r = drec s.r := hT.1
    have hs : ∀ {s s' : St (FQ Q L) (FL L) (FL L × Bool)} {t t'}, Dif s s' t t' →
        ∀ p q, syn (bl s p q) = syn (bl s' p q) := fun hd p q => by
      obtain ⟨κ, k1, k2, -⟩ := hd q p
      rw [k2, syn_add, k1, add_zero]
    have hft : ft (a :: P) = ftStep a ++ ft P := List.flatMap_cons
    rw [hft, agree_append]
    obtain ⟨hA1, hA2⟩ := hA
    cases a with
    | loc l op =>
      have hlP : l ∉ labels P := (List.nodup_cons.mp hn).1
      have hf1 : ∀ x, homeL x = l → fresh s x := fun x hx => hf x (by simp [hx])
      have hf1' : ∀ x, homeL x = l → fresh s' x := fun x hx => hf' x (by simp [hx])
      have hT2 : (exec Prod.mk β G h t (.loc l op)).r =
          drec (frun β F ω (ftStep (.loc l op)) s).r := by
        have := hT.2
        cases P with
        | nil => exact this
        | cons b P => exact this.1
      obtain ⟨d1, d2⟩ := dif_loc (ω' := ω') (h' := h') hf1 hf1' hd (hh l (by simp)) hr' hT2
      obtain ⟨i1, i2⟩ := ih (List.nodup_cons.mp hn).2
        (fun x hx => (o_ftStep fun e : homeL x = l => hlP (e ▸ hx)).trans (hf x (by simp [hx])))
        (fun x hx => (o_ftStep fun e : homeL x = l => hlP (e ▸ hx)).trans (hf' x (by simp [hx])))
        d1 (fun l hl => hh l (by simp [hl])) hT.2 d2 hA2 (hs d1)
      exact ⟨⟨hr', i1⟩, agree_ftStep hf1 hf1' hsyn, i2⟩
    | sel q c =>
      obtain ⟨g1, g2⟩ := ftStep_sel (β := β) (F := F) (ω := ω) q c s
      obtain ⟨g1', g2'⟩ := ftStep_sel (β := β) (F := F) (ω := ω') q c s'
      have hc : c (drec s.r) = c (drec s'.r) := by rw [← hr, ← hr']; exact hA1
      have d1 : Dif (frun β F ω (ftStep (.sel q c)) s) (frun β F ω' (ftStep (.sel q c)) s')
          (exec Prod.mk β G h t (.sel q c)) (exec Prod.mk β G h' t' (.sel q c)) := fun u p => by
        rw [show bl (frun β F ω (ftStep (.sel q c)) s) p u = _ from
          funext fun i => w_pic (g1 u i) p, show bl (frun β F ω' (ftStep (.sel q c)) s') p u = _
          from funext fun i => w_pic (g1' u i) p, base_sel, base_sel, hr, hr', ← hc]
        exact hd _ p
      obtain ⟨i1, i2⟩ := ih hn (fun x hx => (g2 x).trans (hf x hx))
        (fun x hx => (g2' x).trans (hf' x hx)) d1 hh hT.2
        (hr'.trans (congrArg drec (funext fun x => ((o_eq_iff.mp (g2' x)).1).symm))) hA2 (hs d1)
      exact ⟨⟨hr', i1⟩, agree_map_sel _ _ _ fun i => by rw [hc], i2⟩
    | fix q f g =>
      obtain ⟨g1, g2, -⟩ := ftStep_fix (β := β) (F := F) (ω := ω) q f g s
      obtain ⟨g1', g2', -⟩ := ftStep_fix (β := β) (F := F) (ω := ω') q f g s'
      have hc : f (drec s.r) = f (drec s'.r) ∧ g (drec s.r) = g (drec s'.r) := by
        rw [← hr, ← hr']; exact hA1
      have d1 : Dif (frun β F ω (ftStep (.fix q f g)) s) (frun β F ω' (ftStep (.fix q f g)) s')
          (exec Prod.mk β G h t (.fix q f g)) (exec Prod.mk β G h' t' (.fix q f g)) :=
        fun u p => by
          obtain ⟨κ, k1, k2, k3⟩ := hd u p
          refine ⟨κ, k1, ?_, ?_⟩
          · rw [g1, g1', k2, hc.1, hc.2, add_right_comm]
          · rw [base_fix, base_fix, hr, hr', ← hc.1, ← hc.2, k3, add_right_comm]
      obtain ⟨i1, i2⟩ := ih hn (fun x hx => (g2 x).trans (hf x hx))
        (fun x hx => (g2' x).trans (hf' x hx)) d1 hh hT.2
        (hr'.trans (congrArg drec (funext fun x => ((o_eq_iff.mp (g2' x)).1).symm))) hA2 (hs d1)
      exact ⟨⟨hr', i1⟩, agree_map_fix _ _ _ _ fun i => hc, i2⟩

end Sim

end AGP
