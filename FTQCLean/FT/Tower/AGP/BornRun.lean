/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Born

/-!
# The Born rule of circuits with classical control is their two-bit model

The run `AGP.arun` of a program of `AGP.AStep` is a two-bit sampling model, taken in
`FTQCLean.FT.Tower.AGP.Adaptive` as a definition. This file proves that it is quantum
mechanics: the Born probability of every record (`AGP.arecDist`, with the controls `AGP.ctlM`)
is the probability that the run over a uniform tape ends with this record
(`AGP.arecDist_eq_lawOf`). This extends `CSSTower.Circuit.bornLaw_eq_lawOf` from static circuits
to circuits with classical control.

## The proof

* **Freezing** (`AGP.freeze`, `AGP.arun_freeze`). On the event that the run ends with the record
  `ρ`, it is the run of the program whose control reads `ρ` on the labels before it, and `0` on
  the others. The frozen program has constant controls, and its Kraus operators are those of
  the program on `ρ` (`AGP.akprod_freeze`).
* **The invariant** (`AGP.inv_progA`). As in `CSSTower.inv_prog`, the Kraus evolution of the
  phase-point operator `A(0, z₀)`, summed over the branches, is the mixture of the phase-point
  operators of the two-bit run in both pictures. An exchange of wires and a Pauli correction act
  on phase-point operators as on points (`AGP.swapM_conj_ppoB`, `CSSTower.pmat_conj_ppoB`).
* **Erasure** (`AGP.rel_run`). The two-bit model starts at `(0, 0)` and discards measured qubits;
  the invariant starts at `(0, z₀)` and keeps them. If every location other than a preparation
  acts on qubits prepared before and not measured since (`AGP.PrepFirstA`), the two give the same
  record.

## Main statements

* `AGP.arecDist_eq_lawOf`: the Born rule is the two-bit model.
* `AGP.inv_progA`: the operator identity along a program with classical control.
* `AGP.arun_freeze`, `AGP.akprod_freeze`, `AGP.rel_run`.

## Restrictions

* The faults are Pauli faults fixed in advance, as in `CSSTower.Circuit.bornLaw_eq_lawOf`.
* The initial state is `|0…0⟩`, and every location other than a preparation acts on prepared
  qubits (`AGP.PrepFirstA`), whatever wire the record chooses.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3 (the Born rule) and 12.3 (CSS circuits); P. Aliferis,
D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8 (the classical control of the
gadgets).
-/

namespace AGP

open Matrix CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- The program with its control frozen to the record `ρ`, the labels `S` being already seen. -/
def freezeAux (ρ : L → Bool) : List L → List (AStep Q L) → List (AStep Q L)
  | _, [] => []
  | S, .loc l op :: P => .loc l op :: freezeAux ρ (S ++ [l]) P
  | S, .sel q c :: P => .sel q (fun _ => c (mask S ρ)) :: freezeAux ρ S P
  | S, .fix q f g :: P => .fix q (fun _ => f (mask S ρ)) (fun _ => g (mask S ρ)) :: freezeAux ρ S P

/-- **The program with its control frozen to the record `ρ`**: a step of the control reads `ρ`
on the labels of the locations before it and `0` on the others. -/
def freeze (ρ : L → Bool) (P : List (AStep Q L)) : List (AStep Q L) :=
  freezeAux ρ [] P

omit [DecidableEq Q] in
theorem labels_freezeAux (ρ : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)),
    labels (freezeAux ρ S P) = labels P
  | _, [] => rfl
  | S, .loc l op :: P => by rw [freezeAux, labels_loc, labels_loc, labels_freezeAux]
  | S, .sel q c :: P => by rw [freezeAux, labels_sel, labels_sel, labels_freezeAux]
  | S, .fix q f g :: P => by rw [freezeAux, labels_fix, labels_fix, labels_freezeAux]

omit [DecidableEq Q] in
theorem labels_freeze (ρ : L → Bool) (P : List (AStep Q L)) : labels (freeze ρ P) = labels P :=
  labels_freezeAux ρ [] P

omit [DecidableEq Q] in
theorem opsOf_freezeAux (ρ : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)),
    opsOf (freezeAux ρ S P) = opsOf P
  | _, [] => rfl
  | S, .loc l op :: P => by rw [freezeAux, opsOf, opsOf, opsOf_freezeAux]
  | S, .sel q c :: P => by simp only [freezeAux, opsOf, opsOf_freezeAux]
  | S, .fix q f g :: P => by simp only [freezeAux, opsOf, opsOf_freezeAux]

omit [DecidableEq Q] in
theorem opsOf_freeze (ρ : L → Bool) (P : List (AStep Q L)) : opsOf (freeze ρ P) = opsOf P :=
  opsOf_freezeAux ρ [] P

omit [DecidableEq Q] in
theorem mask_append_of_ne {S : List L} {l j : L} (ρ : L → Bool) (h : j ≠ l) :
    mask (S ++ [l]) ρ j = mask S ρ j := by
  simp [mask, h]

section Run

variable {K : Type} {mk : L → Bool → K} {β : L → Bool} {F : L → Fault} {ω : L → Bool}

/-- **What the control of a run reads is the mask of the final record**: if the labels are
distinct, the record after the part `P₁` of the program `P₁ ++ P₂` is the final record on the
labels of `P₁`, and `0` on the others. This is why the Born semantics reads `AGP.mask`. -/
theorem arun_r_mask (P₁ P₂ : List (AStep Q L)) (hn : (labels (P₁ ++ P₂)).Nodup) :
    (arun mk β F ω P₁ St.init).r = mask (labels P₁) (arun mk β F ω (P₁ ++ P₂) St.init).r := by
  rw [labels_append] at hn
  funext l
  unfold mask
  split_ifs with hl
  · rw [arun_append]
    exact ((o_eq_iff.mp (arun_o_of_notMem (fun h => (List.nodup_append.mp hn).2.2 l hl l h rfl)
      _)).1).symm
  · exact (o_eq_iff.mp (arun_o_of_notMem hl St.init)).1

/-- The invariant of the frozen run: on the event that one of the two runs ends with the record
`ρ`, the runs agree. -/
theorem arun_freezeAux (ρ : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)) (s : St Q L K),
    (S ++ labels P).Nodup → s.r = mask S ρ →
    ((arun mk β F ω P s).r = ρ ∨ (arun mk β F ω (freezeAux ρ S P) s).r = ρ) →
    arun mk β F ω (freezeAux ρ S P) s = arun mk β F ω P s
  | _, [], _, _, _, _ => rfl
  | S, .loc l op :: P, s, hn, hs, hρ => by
    rw [labels_loc] at hn
    have hl : l ∉ labels P := fun h =>
      (List.nodup_cons.mp (List.nodup_middle.mp hn)).1 (List.mem_append_right _ h)
    have hn' : (S ++ [l] ++ labels P).Nodup := by simpa using hn
    simp only [freezeAux, arun_cons] at hρ ⊢
    have hr : (exec mk β F ω s (.loc l op)).r = mask (S ++ [l]) ρ := by
      funext j
      by_cases hj : j = l
      · subst hj
        have hS : j ∉ S := fun h => (List.nodup_cons.mp (List.nodup_middle.mp hn)).1
          (List.mem_append_left _ h)
        have e : ∀ P' : List (AStep Q L), j ∉ labels P' → ∀ s',
            (arun mk β F ω P' s').r j = s'.r j := fun P' h s' =>
          (o_eq_iff.mp (arun_o_of_notMem h s')).1
        have hm : mask (S ++ [j]) ρ j = ρ j := by simp [mask]
        rw [hm]
        rcases hρ with hρ | hρ
        · rw [← hρ, e P hl]
        · rw [← hρ, e _ (by rwa [labels_freezeAux])]
      · rw [mask_append_of_ne ρ hj, ← hs]
        exact (o_eq_iff.mp (exec_loc_o_of_ne hj)).1
    exact arun_freezeAux ρ (S ++ [l]) P _ hn' hr hρ
  | S, .sel q c :: P, s, hn, hs, hρ => by
    rw [labels_sel] at hn
    simp only [freezeAux, arun_cons] at hρ ⊢
    have e : exec mk β F ω s (.sel q fun _ => c (mask S ρ)) = exec mk β F ω s (.sel q c) := by
      simp only [exec, hs]
    rw [e] at hρ ⊢
    exact arun_freezeAux ρ S P _ hn hs hρ
  | S, .fix q f g :: P, s, hn, hs, hρ => by
    rw [labels_fix] at hn
    simp only [freezeAux, arun_cons] at hρ ⊢
    have e : exec mk β F ω s (.fix q (fun _ => f (mask S ρ)) fun _ => g (mask S ρ)) =
        exec mk β F ω s (.fix q f g) := by
      simp only [exec, hs]
    rw [e] at hρ ⊢
    exact arun_freezeAux ρ S P _ hn hs hρ

/-- **On the event that the run ends with the record `ρ`, it is the run of the frozen
program.** -/
theorem arun_freeze (ρ : L → Bool) (P : List (AStep Q L)) (hn : (labels P).Nodup)
    (h : (arun mk β F ω P St.init).r = ρ ∨ (arun mk β F ω (freeze ρ P) St.init).r = ρ) :
    arun mk β F ω (freeze ρ P) St.init = arun mk β F ω P St.init :=
  arun_freezeAux ρ [] P St.init hn (funext fun _ => by simp [mask, St.init]; rfl) h

/-- The two runs end with the record `ρ` together. -/
theorem arun_freeze_r_iff (ρ : L → Bool) (P : List (AStep Q L)) (hn : (labels P).Nodup) :
    (arun mk β F ω (freeze ρ P) St.init).r = ρ ↔ (arun mk β F ω P St.init).r = ρ :=
  ⟨fun h => arun_freeze ρ P hn (Or.inr h) ▸ h, fun h => (arun_freeze ρ P hn (Or.inl h)).symm ▸ h⟩

end Run

section Born

variable [Fintype Q] {β : L → Bool} {F : L → Fault}

theorem akfold_freezeAux (ρ ρ' m : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)) M,
    (freezeAux ρ S P).foldl (akfold β F ctlM ρ' m) (S, M) =
      P.foldl (akfold β F ctlM ρ m) (S, M)
  | _, [], _ => rfl
  | S, .loc l op :: P, M => by
    simp only [freezeAux, List.foldl_cons, akfold, akstep, AStep.lab?, Option.toList_some]
    exact akfold_freezeAux ρ ρ' m (S ++ [l]) P _
  | S, .sel q c :: P, M => by
    simp only [freezeAux, List.foldl_cons, akfold, akstep, ctlM, AStep.lab?, Option.toList_none,
      List.append_nil]
    exact akfold_freezeAux ρ ρ' m S P _
  | S, .fix q f g :: P, M => by
    simp only [freezeAux, List.foldl_cons, akfold, akstep, ctlM, AStep.lab?, Option.toList_none,
      List.append_nil]
    exact akfold_freezeAux ρ ρ' m S P _

/-- **The Kraus operators of the frozen program** do not depend on the record, and are those of
the program on the record `ρ`. -/
theorem akprod_freeze (ρ ρ' m : L → Bool) (P : List (AStep Q L)) :
    akprod β F ctlM ρ' m (freeze ρ P) = akprod β F ctlM ρ m P := by
  rw [akprod, akprod, freeze, akfold_freezeAux]

end Born

/-! ### Erasing the initial frame and the discarded qubits -/

section Erase

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- What a location needs to be prepared: the qubits it acts on, unless it is a preparation. -/
def Req (S : Set Q) : Op Q → Prop
  | .prep _ => True
  | .cnot a c _ => a ∈ S ∧ c ∈ S
  | .meas q => q ∈ S
  | .wait q => q ∈ S

/-- The prepared qubits after a location: a preparation adds its qubit, a measurement
discards its qubit. -/
def nextS (S : Set Q) : Op Q → Set Q
  | .prep q => insert q S
  | .meas q => S \ {q}
  | _ => S

/-- **Every qubit is prepared before it is used**, whatever the record: `PrepFirstA S P` says
that in the program `P`, run after the qubits of `S` are prepared, every location other than a
preparation acts on qubits prepared before and not measured since. An exchange
of wires carries the prepared qubits along, for every wire that the record may choose.

The Born rule (`AGP.arecDist_eq_lawOf`) needs this only for `CNOT`s and measurements. A rest is
included, since a rest of an unprepared qubit has no physical meaning, and the simulation
`AGP.ft` replaces a rest by an error correction, which needs the block prepared: so `AGP.ft`
keeps the condition (`AGP.prepFirstA_ft`). -/
def PrepFirstA : Set Q → List (AStep Q L) → Prop
  | _, [] => True
  | S, .loc _ op :: P => Req S op ∧ PrepFirstA (nextS S op) P
  | S, .sel q c :: P => ∀ r, PrepFirstA (Equiv.swap q (c r) ⁻¹' S) P
  | S, .fix _ _ _ :: P => PrepFirstA S P

/-- The controls of a program are constant. -/
def ConstCtl : List (AStep Q L) → Prop
  | [] => True
  | .loc _ _ :: P => ConstCtl P
  | .sel _ c :: P => (∀ r, c r = c 0) ∧ ConstCtl P
  | .fix _ f g :: P => (∀ r, f r = f 0 ∧ g r = g 0) ∧ ConstCtl P

omit [DecidableEq Q] in
theorem constCtl_freezeAux (ρ : L → Bool) : ∀ (S : List L) (P : List (AStep Q L)),
    ConstCtl (freezeAux ρ S P)
  | _, [] => trivial
  | S, .loc l _ :: P => constCtl_freezeAux ρ (S ++ [l]) P
  | S, .sel _ _ :: P => ⟨fun _ => rfl, constCtl_freezeAux ρ S P⟩
  | S, .fix _ _ _ :: P => ⟨fun _ => ⟨rfl, rfl⟩, constCtl_freezeAux ρ S P⟩

theorem prepFirstA_freezeAux (ρ : L → Bool) : ∀ (S : List L) (T : Set Q) (P : List (AStep Q L)),
    PrepFirstA T P → PrepFirstA T (freezeAux ρ S P)
  | _, _, [], _ => trivial
  | S, _, .loc l _ :: P, ⟨h1, h2⟩ => ⟨h1, prepFirstA_freezeAux ρ (S ++ [l]) _ P h2⟩
  | S, _, .sel _ _ :: P, h => fun _ => prepFirstA_freezeAux ρ S _ P (h _)
  | S, _, .fix _ _ _ :: P, h => prepFirstA_freezeAux ρ S _ P h

/-- The two-bit run in both pictures and the run of `AGP.exec` agree on the prepared qubits and
on the record. -/
structure Rel {K : Type} (β : L → Bool) (S : Set Q) (s : PSt Q L × PSt Q L) (t : St Q L K) :
    Prop where
  x : ∀ q ∈ S, s.1.v q = t.x q
  z : ∀ q ∈ S, s.2.v q = t.z q
  r : ∀ l, t.r l = if β l then s.2.r l else s.1.r l

variable {K : Type} {mk : L → Bool → K} {β : L → Bool} {F : L → Fault} {ω : L → Bool}

theorem step_v_agree {S : Set Q} {op : Op Q} (hr : Req S op) (b : Bool) (l : L) (f : PF)
    (w : Bool) {v v' : Q → Bool} (r r' : L → Bool) (hS : ∀ q ∈ S, v q = v' q) {u : Q}
    (hu : u ∈ nextS S op) : (step b l op f w ⟨v, r⟩).v u = (step b l op f w ⟨v', r'⟩).v u := by
  cases op with
  | prep q =>
    by_cases e : u = q
    · subst e; simp [step]
    · have : u ∈ S := by simpa [nextS, e] using hu
      simp [step, Function.update_of_ne e, hS u this]
  | cnot a c hac =>
    obtain ⟨ha, hc⟩ := hr
    have hu' : u ∈ S := hu
    cases b <;> simp only [step, Bool.false_eq_true, ↓reduceIte, Function.update_apply] <;>
      split_ifs <;> simp [hS a ha, hS c hc, hS u hu']
  | meas q =>
    obtain ⟨hu', e⟩ : u ∈ S ∧ u ≠ q := by simpa [nextS] using hu
    cases b <;> simp [step, Function.update_of_ne e, hS u hu']
  | wait q =>
    have hu' : u ∈ S := hu
    simp only [step, Function.update_apply]
    split_ifs with e
    · subst e; rw [hS u hu']
    · exact hS u hu'

theorem kill_of_mem {S : Set Q} {op : Op Q} (v : Q → Bool) {u : Q} (hu : u ∈ nextS S op) :
    kill op v u = v u := by
  cases op with
  | meas q =>
    obtain ⟨-, e⟩ : u ∈ S ∧ u ≠ q := by simpa [nextS] using hu
    exact Function.update_of_ne e _ _
  | _ => rfl

theorem rel_loc {S : Set Q} {s : PSt Q L × PSt Q L} {t : St Q L K} (h : Rel β S s t) (l : L)
    (op : Op Q) (hr : Req S op) :
    Rel β (nextS S op) (pstep (β l) l op (F l) (ω l) s) (exec mk β F ω t (.loc l op)) := by
  obtain ⟨hx, hz, hrr⟩ := h
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun j => ?_⟩
  · simp only [pstep, exec]
    rw [kill_of_mem _ hu]
    exact step_v_agree hr _ _ _ _ _ _ hx hu
  · simp only [pstep, exec]
    rw [kill_of_mem _ hu]
    exact step_v_agree hr _ _ _ _ _ _ hz hu
  · have e1 := hrr j
    simp only [pstep, exec, step_r]
    cases op with
    | meas q =>
      have hq : s.1.v q = t.x q ∧ s.2.v q = t.z q := ⟨hx q hr, hz q hr⟩
      by_cases e : j = l
      · subst e
        cases β j <;> simp [hq.1, hq.2]
      · cases β l <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true, Function.update_of_ne e] <;> exact e1
    | _ => exact e1

/-- **The erasure**: if every location other than a preparation acts on prepared qubits, the
record of the two-bit run in both pictures, without discarding the measured qubits, is that of
the run of `AGP.exec`. -/
theorem rel_run : ∀ (S : Set Q) (P : List (AStep Q L)) (s : PSt Q L × PSt Q L) (t : St Q L K),
    PrepFirstA S P → ConstCtl P → Rel β S s t →
    ∀ l, (arun mk β F ω P t).r l = if β l then (P.foldl (pexec β F ω) s).2.r l
      else (P.foldl (pexec β F ω) s).1.r l
  | _, [], _, _, _, _, h => h.r
  | S, .loc l op :: P, s, t, ⟨h1, h2⟩, hc, h => rel_run _ P _ _ h2 hc (rel_loc h l op h1)
  | S, .sel q c :: P, s, t, hp, ⟨hc1, hc2⟩, h => by
    refine rel_run _ P _ _ (hp 0) hc2 ⟨fun u hu => ?_, fun u hu => ?_, fun j => ?_⟩
    · simp only [pexec, exec, Function.comp_apply, hc1 t.r]; exact h.x _ hu
    · simp only [pexec, exec, Function.comp_apply, hc1 t.r]; exact h.z _ hu
    · exact h.r j
  | S, .fix q f g :: P, s, t, hp, ⟨hc1, hc2⟩, h => by
    refine rel_run _ P _ _ hp hc2 ⟨fun u hu => ?_, fun u hu => ?_, fun j => ?_⟩
    · simp only [pexec, exec, (hc1 t.r).1, Pi.add_apply]
      by_cases e : u = q
      · subst e; simp [h.x _ hu]
      · simp [e, h.x _ hu]
    · simp only [pexec, exec, (hc1 t.r).2, Pi.add_apply]
      by_cases e : u = q
      · subst e; simp [h.z _ hu]
      · simp [e, h.z _ hu]
    · exact h.r j

end Erase

/-! ### The Born rule is the two-bit model -/

section Assembly

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

theorem trace_conj_single' (K : Matrix (Q → F2) (Q → F2) ℂ) :
    (K * Matrix.single 0 0 1 * Kᴴ).trace = ((∑ u, Complex.normSq (K u 0) : ℝ) : ℂ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.single_apply_same, mul_one, conjTranspose_apply, Complex.star_def,
        Complex.mul_conj]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb], zero_mul]
  · simp

variable {K : Type} (mk : L → Bool → K) (β : L → Bool) (F : L → Fault)

omit [Fintype Q] [Fintype L] in
/-- The record of the two-bit run in both pictures from `(0, z₀)` is that of the run of
`AGP.exec` from the initial state. -/
theorem precA_eq_arun {P : List (AStep Q L)} (hp : PrepFirstA ∅ P) (hc : ConstCtl P)
    (ω : L → Bool) (z₀ : Q → Bool) : precA β F P ω z₀ = (arun mk β F ω P St.init).r :=
  funext fun l => (rel_run ∅ P _ St.init hp hc ⟨fun _ h => h.elim, fun _ h => h.elim,
    fun _ => by simp only [St.init]; split_ifs <;> rfl⟩ l).symm

/-- **The Born rule of a circuit with classical control is its two-bit model**: if distinct
locations have distinct labels and every location other than a preparation acts on prepared
qubits, the Born probability of every record, on `|0…0⟩` with the Pauli faults `F`, is the
probability that the run of `AGP.exec` over a uniform tape ends with this record.

The hypothesis `AGP.PrepFirstA ∅ P` is the convention of the circuits of the source: every qubit
is prepared before it is used, and a measured qubit is discarded. The two-bit model starts every
qubit at the point `(0, 0)` and sets a measured qubit to `0`; neither is a quantum state, and the
hypothesis says that the record never sees them. -/
theorem arecDist_eq_lawOf (P : List (AStep Q L)) (hn : (labels P).Nodup) (hp : PrepFirstA ∅ P)
    (ρ : L → Bool) :
    arecDist β F ctlM P ρ = lawOf (fun ω => (arun mk β F ω P St.init).r) ρ := by
  set P' := freeze ρ P
  have hn' : (labels P').Nodup := by rw [labels_freeze]; exact hn
  have hp' : PrepFirstA ∅ P' := prepFirstA_freezeAux ρ [] ∅ P hp
  have hc' : ConstCtl P' := constCtl_freezeAux ρ [] P
  set g : (L → Bool) → ℂ := fun r => if r = ρ then 1 else 0
  set N : ℂ := ((Finset.univ.filter fun ω : L → Bool =>
    (arun mk β F ω P St.init).r = ρ).card : ℂ)
  -- the operator identity, traced
  have hz : ∀ z₀ : Q → Bool, (2 : ℂ) ^ (labels P).length * ∑ m, g (arec β F P m) *
      (akprod β F ctlM ρ m P * ppoB 0 z₀ * (akprod β F ctlM ρ m P)ᴴ).trace = N := by
    intro z₀
    have h := congrArg Matrix.trace (inv_progA β F z₀ P' hn' g)
    rw [Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sum] at h
    simp only [Matrix.trace_smul, trace_ppo, smul_eq_mul, mul_one,
      precA_eq_arun mk β F hp' hc'] at h
    simp only [P', arec, opsOf_freeze, akprod_freeze, labels_freeze] at h
    simp only [arec]
    rw [h]
    simp only [g, N, Finset.sum_boole, Nat.cast_inj]
    congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact arun_freeze_r_iff ρ P hn
  have h0 : (Matrix.single 0 0 1 : Matrix (Q → F2) (Q → F2) ℂ) =
      ((2 : ℂ) ^ Fintype.card Q)⁻¹ • ∑ z₀ : Q → Bool, ppoB 0 z₀ := by
    rw [sum_ppoB_zero, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  have hm : ∀ m, ((∑ u, Complex.normSq (akprod β F ctlM ρ m P u 0) : ℝ) : ℂ) =
      ((2 : ℂ) ^ Fintype.card Q)⁻¹ * ∑ z₀ : Q → Bool,
        (akprod β F ctlM ρ m P * ppoB 0 z₀ * (akprod β F ctlM ρ m P)ᴴ).trace := by
    intro m
    rw [← trace_conj_single', h0, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul]
  have key : ((2 : ℂ) ^ (labels P).length) * ∑ m, g (arec β F P m) *
      ((∑ u, Complex.normSq (akprod β F ctlM ρ m P u 0) : ℝ) : ℂ) = N := by
    simp only [hm, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ z₀ : Q → Bool, ∑ m, (2 : ℂ) ^ (labels P).length * (g (arec β F P m) *
        (((2 : ℂ) ^ Fintype.card Q)⁻¹ * (akprod β F ctlM ρ m P * ppoB 0 z₀ *
          (akprod β F ctlM ρ m P)ᴴ).trace)) = ((2 : ℂ) ^ Fintype.card Q)⁻¹ * N := by
      intro z₀
      rw [← hz z₀, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl fun z₀ _ => this z₀, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  rw [arecDist, lawOf, div_mul_eq_mul_div]
  congr 1
  apply Complex.ofReal_injective
  push_cast
  refine Eq.trans ?_ key
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [g]
  split_ifs <;> simp

end Assembly

end AGP
