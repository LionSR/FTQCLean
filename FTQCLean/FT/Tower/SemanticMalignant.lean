/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CliffordMalignant

/-!
# Semantic malignant sets for the CSS Steane tower: Procedure 14.1 with inert fault components

Definition 14.7 calls a set of locations of an exRec *malignant* when some faults on it make the
exRec incorrect, and Theorem 14.7 counts only the malignant pairs. The level reductions of the
CSS Steane towers (`CSSTower.levelReduction`, `CSSTower.levelReductionQ`) use instead the
criterion of Definition 14.4: every pair of locations of an exRec is a witness of badness. This
file proves, for the CSS circuits of `FTQCLean.FT.Tower.PauliCircuit` and their Steane
simulations, a level reduction whose bad locations and malignant pairs are decided **by what the
faults can actually do** to the two Pauli-frame pictures, and the threshold theorem for it, at
every level of the tower.

## The certificate

In the X picture (`CSSTower.step`), a fault after a preparation of `|+⟩` or after an `X`
measurement only flips a bit that the location has just randomized: it is the same as flipping
the fresh bit of the random tape at that location (`CSSTower.SemMal.run_tape_shift`).
Symmetrically in the Z picture for `|0⟩` and `Z` measurements. A fault at an idle label of a
gadget (a wait on the idle qubit, `STower.IdleSite`) acts on a qubit that nothing reads
(`CSSTower.SemMal.run_idle_r`).
These components are **inert**: removing them and shifting the tape does not change the record of
`FT(C)` (`CSSTower.SemMal.run_r_effF`), hence not its outcome distribution. A site is *effective* in
a picture (`CSSTower.SemMal.eff`) when its component there is not inert.

Every preparation and measurement of `FT(C)` is inert in one picture, so a pair made of a site
effective only in the X picture and a site effective only in the Z picture puts at most one
effective fault in each picture: it is **benign** in the sense of Definition 14.7, although it is a
witness of Definition 14.4.

## Main statements

1. **Procedure 14.1 with phantom faults** (`DagExRec.Wiring.flagBy_phantom`,
   `DagExRec.Wiring.bad_phantom`): for a criterion that implies at most `t` faults of a class `E`,
   the bad locations of Procedure 14.1 are those of the count criterion of Definition 14.4 for the
   faults of `E`, completed by `t + 1` faultless *phantom* locations in the gadget of every bad
   location. This turns the count-based Lemma 14.5 into a Lemma 14.5 for the new criterion.
2. **Inertness** (`CSSTower.SemMal.run_r_effF`): the record of a picture of `FT(C)` is that of the
   faults without their inert components, on a shifted tape.
3. **Lemma 14.5 with semantic badness** (`CSSTower.SemMal.sim_pic_eff`,
   `CSSTower.SemMal.exists_sim_sem`): the outcome of `FT(C)` is that of `C` with faults at the
   locations that are bad for the criterion `CSSTower.SemMal.semCrit` (at least two effective faults
   in one picture, Procedure 14.1).
4. **The semantic level reduction** (`CSSTower.SemMal.levelReductionSem`,
   `CSSTower.SemMal.levelReductionSemQ`), with malignant family `CSSTower.SemMal.semPairs`: the
   pairs of an exRec that are effective in a common picture and do not both lie in one trailing EC.

The count of `CSSTower.SemMal.semPairs` and the tower theorems are in
`FTQCLean.FT.Tower.SemanticMalignantCount`.

## Restrictions

* **The malignant family is certified, not exact.** `CSSTower.SemMal.semPairs` contains every pair
  that some Pauli faults can make malignant (every other pair is proved benign), but it is not the
  exact set of Definition 14.7: a pair of faults effective in one picture can still be harmless
  for the Steane exRec, and deciding which would need the exRec simulated for every pair and every
  Pauli fault, which is out of reach of kernel `decide`. The criterion is semantic only through the
  certificate of inert components.
* **CSS circuits** (no Hadamard and no phase gate): the certificate needs the two pictures to be
  decoupled. In an exRec of a transversal `H` or `S`, an `X`-only fault of the leading EC and a
  `Z`-only fault of the trailing EC do combine, so the pair is malignant there.
* Pauli faults chosen by the adversary but not as functions of the random tape, as in
  `FTQCLean.FT.Tower.QuantumThreshold`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.4 and 14.7, Procedure 14.1, Lemma 14.5, Theorems 14.6 and 14.7.
-/

open Finset

/-! ### Procedure 14.1 with phantom faults -/

namespace DagExRec.Wiring

variable {Loc Lk Le : Type*} {Lg : Loc → Type*} (W : Wiring Loc Lk) [DecidableEq Loc]
  [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]

/-- **The phantom locations** of a set `B` of locations: the labels `ph j` of the gadget of every
location `j` of `B`. -/
def phantoms (ph : ∀ j, Finset (Lg j)) (B : Finset Loc) : Finset (Site Lk Le Lg) :=
  B.biUnion fun j => (ph j).map ⟨Site.gad j, Site.gad_injective j⟩

theorem mem_phantoms {ph : ∀ j, Finset (Lg j)} {B : Finset Loc} {x : Site Lk Le Lg} :
    x ∈ phantoms ph B ↔ ∃ j ∈ B, ∃ g ∈ ph j, x = Site.gad j g := by
  simp only [phantoms, mem_biUnion, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, g, hg, rfl⟩
    exact ⟨j, hj, g, hg, rfl⟩
  · rintro ⟨j, hj, g, hg, rfl⟩
    exact ⟨j, hj, g, hg, rfl⟩

variable [Fintype Loc]

/-- **Procedure 14.1 with phantom faults.** Let `Bad` be a criterion such that a good exRec
(truncated or not) has at most `t` faults of the class `E`. Then Procedure 14.1 with `Bad` flags
the same locations as Procedure 14.1 with the count criterion of Definition 14.4 applied to the
faults of `Φ` in `E` together with `t + 1` phantom locations in the gadget of every location that
`Bad` flags. -/
theorem flagBy_phantom (Bad : Loc → (Lk → Bool) → Finset (Site Lk Le Lg) → Prop)
    [∀ j cut S, Decidable (Bad j cut S)] (E : Site Lk Le Lg → Prop) [DecidablePred E] {t : ℕ}
    (hBad : ∀ j cut S, ¬ Bad j cut S → #(S.filter E) ≤ t)
    (ph : ∀ j, Finset (Lg j)) (hph : ∀ j, t + 1 ≤ #(ph j)) (Φ : Finset (Site Lk Le Lg))
    (j : Loc) :
    W.flagBy (countBad t) (Φ.filter E ∪ phantoms ph (W.badBy Bad Φ)) j = W.flagBy Bad Φ j := by
  set Φ' := Φ.filter E ∪ phantoms ph (W.badBy Bad Φ)
  induction h : W.depth - W.rk j using Nat.strong_induction_on generalizing j with
  | _ n ih =>
  have hcut : W.cutBy (countBad t) Φ' j = W.cutBy Bad Φ j := by
    funext k
    unfold cutBy
    split_ifs with hk
    · refine ih (W.depth - W.rk (W.cons k)) ?_ (W.cons k) rfl
      have h1 := W.rk_lt k
      have h2 := W.rk_lt_depth (W.cons k)
      rw [hk] at h1
      omega
    · rfl
  rw [W.flagBy_eq, W.flagBy_eq (Bad := Bad), hcut]
  by_cases hb : Bad j (W.cutBy Bad Φ j) (W.faultsIn Φ j (W.cutBy Bad Φ j))
  · rw [decide_eq_true hb, decide_eq_true_iff]
    have hjB : j ∈ W.badBy Bad Φ := W.mem_badBy_iff.mpr hb
    calc t + 1 ≤ #(ph j) := hph j
      _ = #((ph j).map ⟨Site.gad (Lk := Lk) (Le := Le) j, Site.gad_injective j⟩) :=
        (card_map _).symm
      _ ≤ #(W.faultsIn Φ' j (W.cutBy Bad Φ j)) := card_le_card fun x hx => by
        obtain ⟨g, hg, rfl⟩ := mem_map.mp hx
        refine mem_filter.mpr ⟨mem_union_right _ (mem_phantoms.mpr ⟨j, hjB, g, hg, rfl⟩), ?_⟩
        exact (W.inExRec_gad (Le := Le) j _ j g).mpr rfl
  · rw [decide_eq_false hb, decide_eq_false_iff_not, not_le, Nat.lt_succ_iff]
    refine (card_le_card fun x hx => ?_).trans (hBad _ _ _ hb)
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    rcases mem_union.mp hx1 with hx1 | hx1
    · obtain ⟨hxΦ, hxE⟩ := mem_filter.mp hx1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxΦ, hx2⟩, hxE⟩
    · obtain ⟨j', hj', g, -, rfl⟩ := mem_phantoms.mp hx1
      have hjj : j' = j := (W.inExRec_gad (Le := Le) j _ j' g).mp hx2
      subst hjj
      exact absurd (W.mem_badBy_iff.mp hj') hb

/-- **The bad locations with phantom faults** (`DagExRec.Wiring.flagBy_phantom`, as sets). -/
theorem bad_phantom (Bad : Loc → (Lk → Bool) → Finset (Site Lk Le Lg) → Prop)
    [∀ j cut S, Decidable (Bad j cut S)] (E : Site Lk Le Lg → Prop) [DecidablePred E] {t : ℕ}
    (hBad : ∀ j cut S, ¬ Bad j cut S → #(S.filter E) ≤ t)
    (ph : ∀ j, Finset (Lg j)) (hph : ∀ j, t + 1 ≤ #(ph j)) (Φ : Finset (Site Lk Le Lg)) :
    W.bad t (Φ.filter E ∪ phantoms ph (W.badBy Bad Φ)) = W.badBy Bad Φ := by
  ext j
  rw [W.mem_badBy_iff_flagBy, W.mem_badBy_iff_flagBy, W.flagBy_phantom Bad E hBad ph hph]

end DagExRec.Wiring

namespace CSSTower

namespace SemMal

/-! ### Inert fault components -/

section Runs

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- A preparation or a measurement. -/
def isPM : Op Q → Bool
  | .prep _ => true
  | .meas _ => true
  | _ => false

/-- **A fault after a randomizing location is a shift of the tape.** If the faults `D` sit only
at preparations and measurements of basis `true` in the picture (a preparation of `|+⟩` or an `X`
measurement in the X picture), the run with these faults is the run without faults whose tape
has the flipped bits of `D` at these locations. -/
theorem run_tape_shift (β : L → Bool) (P : List (L × Op Q)) (D : L → PF)
    (hD : ∀ x ∈ P, D x.1 ≠ 0 → isPM x.2 = true ∧ β x.1 = true) (s : PSt Q L) :
    run β P D 0 s = run β P 0 (fun l => (D l).1.1) s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, run_cons, ih (fun y hy => hD y (List.mem_cons_of_mem _ hy))]
    congr 1
    by_cases h0 : D x.1 = 0
    · simp only [h0, Pi.zero_apply]
      rfl
    · obtain ⟨hpm, hb⟩ := hD x List.mem_cons_self h0
      obtain ⟨l, op⟩ := x
      simp only at hb hpm ⊢
      rw [hb]
      cases op with
      | prep q =>
        ext y
        · simp [step]
        · rfl
      | meas q =>
        ext y
        · simp [step]
        · rfl
      | cnot a c h => simp [isPM] at hpm
      | wait q => simp [isPM] at hpm

/-- **Faults at waits on unread qubits leave no record.** If the faults `D` sit at locations `S`
that are waits on qubits of `X`, and the other locations do not act on `X`, the run of `D` from a
state without record and with bits only on `X` has no record. -/
theorem run_idle_r (β : L → Bool) (X : Q → Prop) (S : L → Prop) (D : L → PF)
    (hD : ∀ l, ¬ S l → D l = 0) :
    ∀ (P : List (L × Op Q)), (∀ x ∈ P, S x.1 → ∃ q, X q ∧ x.2 = .wait q) →
      (∀ x ∈ P, ¬ S x.1 → ∀ q ∈ x.2.supp, ¬ X q) →
      ∀ s : PSt Q L, s.r = 0 → (∀ q, ¬ X q → s.v q = false) → (run β P D 0 s).r = 0
  | [], _, _, s, hr, _ => hr
  | x :: P, hS, hX, s, hr, hv => by
    rw [run_cons]
    refine run_idle_r β X S D hD P (fun y hy => hS y (List.mem_cons_of_mem _ hy))
      (fun y hy => hX y (List.mem_cons_of_mem _ hy)) _ ?_ ?_
    · by_cases hs : S x.1
      · obtain ⟨q, -, he⟩ := hS x List.mem_cons_self hs
        obtain ⟨l, op⟩ := x
        simp only at he
        subst he
        exact hr
      · obtain ⟨l, op⟩ := x
        have hD0 : D l = 0 := hD l hs
        have hXo := hX (l, op) List.mem_cons_self hs
        simp only [hD0, Pi.zero_apply] at hXo ⊢
        cases op with
        | meas q =>
          have hq : ¬ X q := hXo q (by simp [Op.supp])
          cases hb : β l <;> simp only [step, Bool.false_eq_true, ↓reduceIte, hr]
          · funext y
            simp only [Function.update_apply, Pi.zero_apply]
            split_ifs
            · rw [hv q hq]
              rfl
            · rfl
        | _ => cases β l <;> simp [step, hr]
    · intro q hq
      by_cases hs : S x.1
      · obtain ⟨q', hq', he⟩ := hS x List.mem_cons_self hs
        obtain ⟨l, op⟩ := x
        simp only at he
        subst he
        have hne : q ≠ q' := fun h => hq (h ▸ hq')
        simp [step, Function.update_of_ne hne, hv q hq]
      · obtain ⟨l, op⟩ := x
        have hD0 : D l = 0 := hD l hs
        have hXo := hX (l, op) List.mem_cons_self hs
        simp only [hD0, Pi.zero_apply] at hXo ⊢
        have hz : ∀ u ∈ op.supp, s.v u = false := fun u hu => hv u (hXo u hu)
        by_cases hqs : q ∈ op.supp
        · cases op with
          | prep q₀ =>
            simp only [Op.supp, List.mem_singleton] at hqs
            subst hqs
            cases β l <;> simp [step] <;> rfl
          | cnot a c hac =>
            have ha := hz a (by simp [Op.supp])
            have hc := hz c (by simp [Op.supp])
            simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hqs
            cases β l <;> rcases hqs with rfl | rfl <;>
              simp [step, Function.update_apply, ha, hc]
          | meas q₀ =>
            simp only [Op.supp, List.mem_singleton] at hqs
            subst hqs
            have h0 := hz q (by simp [Op.supp])
            cases β l <;> simp [step, h0]
          | wait q₀ =>
            simp only [Op.supp, List.mem_singleton] at hqs
            subst hqs
            have h0 := hz q (by simp [Op.supp])
            simp [step, h0]
        · rw [step_v_of_notMem hqs]
          exact hv q hq

end Runs

/-! ### The inert sites of `FT(C)` -/

section Sites

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The labels of a coupling gadget (`CSSTower.hOp`) that are preparations or measurements: the
preparations of the encoders, the measurements of the comparisons and the measurement of the
ancilla. -/
def hPM : HLoc → Bool
  | Sum.inl (Sum.inl (_, Sum.inl _)) => true
  | Sum.inl (Sum.inr (_, true, _)) => true
  | Sum.inr (true, _) => true
  | _ => false

theorem isPM_hOp {B : Type} (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (hd : ∀ c, d ≠ blk c) (g : HLoc) : isPM (hOp d blk hblk hd g) = hPM g := by
  rcases g with ((⟨c, i | j⟩) | ⟨j, _ | _, i⟩) | ⟨_ | _, i⟩ <;> rfl

variable (P) in
/-- **The sites whose fault in a picture is a shift of the tape**: the preparations and
measurements of basis `true` in the picture with bases `βp` (in the X picture: the preparations
of `|+⟩` and the `X` measurements). For an EC site this is read off its label. -/
def TapeSite (βp : Site P → Bool) : Site P → Prop
  | Sum.inl (k, (h, g)) => hPM g = true ∧ βp (Sum.inl (k, (h, g))) = true
  | Sum.inr s => ∃ x ∈ ftProg P, x.1 = Sum.inr s ∧ isPM x.2 = true ∧ βp (Sum.inr s) = true

/-- At a location of `FT(C)` whose site is a tape site, the operation is a preparation or a
measurement of basis `true`. -/
theorem tape_entry (hP : (P.map Prod.fst).Nodup) (βp : Site P → Bool)
    {x : Site P × Op (FQ P)} (hx : x ∈ ftProg P) (h : TapeSite P βp x.1) :
    isPM x.2 = true ∧ βp x.1 = true := by
  rcases STower.mem_ftProg_cases hx with ⟨l, op, g, hl, rfl⟩ | ⟨k, hh, g, rfl⟩
  · obtain ⟨y, hy, hy1, hy2, hy3⟩ := h
    have hyx : y = (Sum.inr ⟨l, g⟩, gadOp l op g) :=
      List.inj_on_of_nodup_map (nodup_ftProg hP) hy hx hy1
    subst hyx
    exact ⟨hy2, hy3⟩
  · obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [ecOp, isPM_hOp]; exact h1, h2⟩

variable (P) in
/-- **The inert sites of a picture**: the tape sites and the idle sites. -/
def Inert (βp : Site P → Bool) (s : Site P) : Prop :=
  TapeSite P βp s ∨ STower.IdleSite P s

variable (P) in
open Classical in
/-- **The effective sites of a picture**: those that are not inert. -/
noncomputable def eff (βp : Site P → Bool) (s : Site P) : Bool :=
  !decide (Inert P βp s)

theorem eff_eq_true {βp : Site P → Bool} {s : Site P} : eff P βp s = true ↔ ¬ Inert P βp s := by
  classical
  simp [eff]

variable (P) in
open Classical in
/-- The faults of a picture without their inert components. -/
noncomputable def effF (βp : Site P → Bool) (F : Site P → PF) (s : Site P) : PF :=
  if Inert P βp s then 0 else F s

variable (P) in
open Classical in
/-- The tape shift that replaces the faults at the tape sites. -/
noncomputable def tapeShift (βp : Site P → Bool) (F : Site P → PF) (s : Site P) : Bool :=
  if TapeSite P βp s then (F s).1.1 else false

/-- **Inertness**: the record of a picture of `FT(C)` with the faults `F` is the record with the
faults without their inert components, on the tape shifted by the faults at the tape sites. -/
theorem run_r_effF (hP : (P.map Prod.fst).Nodup) (βp : Site P → Bool) (F : Site P → PF)
    (ω : Site P → Bool) :
    (run βp (ftProg P) F ω 0).r =
      (run βp (ftProg P) (effF P βp F) (ω + tapeShift P βp F) 0).r := by
  classical
  set Dt : Site P → PF := fun s => if TapeSite P βp s then F s else 0
  set Di : Site P → PF := fun s => if ¬ TapeSite P βp s ∧ STower.IdleSite P s then F s else 0
  have hF : F = effF P βp F + Dt + Di := by
    funext s
    simp only [effF, Inert, Pi.add_apply, Dt, Di]
    by_cases ht : TapeSite P βp s <;> by_cases hi : STower.IdleSite P s <;> simp [ht, hi]
  have e1 := run_add βp (ftProg P) (effF P βp F + Dt) Di ω 0 0 0
  have e2 := run_add βp (ftProg P) (effF P βp F) Dt ω 0 0 0
  have e4 := run_add βp (ftProg P) (effF P βp F) 0 ω (tapeShift P βp F) 0 0
  simp only [add_zero, pst_zero_add_zero] at e1 e2 e4
  have e3 : run βp (ftProg P) Dt 0 0 = run βp (ftProg P) 0 (tapeShift P βp F) 0 := by
    rw [run_tape_shift βp (ftProg P) Dt (fun x hx h0 => tape_entry hP βp hx (by
      by_contra ht
      exact h0 (by simp [Dt, ht])))]
    congr 1
    funext s
    simp only [Dt, tapeShift]
    split_ifs <;> rfl
  have e5 : (run βp (ftProg P) Di 0 0).r = 0 :=
    run_idle_r βp (STower.IdleQ P) (STower.IdleSite P) Di
      (fun l hl => by simp [Di, hl]) (ftProg P)
      (fun x hx hs => (STower.idle_structure hP hx).1 hs)
      (fun x hx hs => (STower.idle_structure hP hx).2 hs) 0 rfl fun _ _ => rfl
  conv_lhs => rw [hF, e1, e2, e3]
  rw [e4]
  simp only [PSt.add_r, e5, add_zero]

end Sites

/-! ### Lemma 14.5 with the semantic criterion -/

section Sim

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- Two labels of every gadget, for the phantom faults. -/
def phLab : Finset HLoc :=
  {Sum.inr (true, 0), Sum.inr (true, 1)}

theorem card_phLab : #phLab = 2 := rfl

variable (P) in
/-- The phantom sites of a set of locations of `C`. -/
abbrev phS (B : Finset L) : Finset (Site P) :=
  DagExRec.Wiring.phantoms (Lk := Lnk P) (Le := Bool × HLoc) (fun _ : L => phLab) B

variable [Fintype L]

/-- **Lemma 14.5 in one picture with phantom faults**: if the bad locations of Procedure 14.1
(Definition 14.4) for the effective faults of `Φ` and the phantom sites of `B` are the locations
of `B`, the decoded record of the picture of `FT(C)` is the record of `C` with faults at `B` only,
on the tape `piT ω + h`. -/
theorem sim_pic_eff (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    {Φ : Finset (Site P)} {F : Site P → PF} (hF : ∀ s, s ∉ Φ → F s = 0) {B : Finset L}
    (hB : badX hP (Φ.filter (fun s => eff P (ftBasis P β o) s = true) ∪ phS P B) = B) :
    ∃ (G : L → PF) (h : L → Bool), (∀ l, l ∉ B → G l = 0) ∧
      ∀ (ω : Site P → Bool) (l : L), β l = false →
        (track P β o (run (ftBasis P β o) (ftProg P) F ω 0).r).reg l =
          (run β P G (piT P ω + h) 0).r l := by
  classical
  set βp := ftBasis P β o
  have hF' : ∀ s, s ∉ Φ.filter (fun s => eff P βp s = true) ∪ phS P B → effF P βp F s = 0 := by
    intro s hs
    by_contra h0
    have hi : ¬ Inert P βp s := fun hi => h0 (by simp [effF, hi])
    have hFs : F s ≠ 0 := fun hz => h0 (by simp [effF, hi, hz])
    exact hs (mem_union_left _ (mem_filter.mpr ⟨by_contra fun hm => hFs (hF s hm),
      eff_eq_true.mpr hi⟩))
  obtain ⟨G, h, hG, heq⟩ := sim_pic hP β o hF'
  refine ⟨G, piT P (tapeShift P βp F) + h, fun l hl => hG l (by rw [hB]; exact hl),
    fun ω l hl => ?_⟩
  rw [run_r_effF hP βp F ω, heq _ l hl]
  have e : piT P (ω + tapeShift P βp F) = piT P ω + piT P (tapeShift P βp F) :=
    (piHom P).map_add ω (tapeShift P βp F)
  rw [e, add_assoc]

variable (P) in
/-- **The semantic criterion** of badness of an exRec: at least two faults effective in one of the
two pictures. -/
noncomputable abbrev semCrit (β : L → Bool) (o : Bool) :
    L → (Lnk P → Bool) → Finset (Site P) → Prop :=
  fun _ _ S => 2 ≤ #(S.filter fun s => eff P (ftBasis P β o) s = true) ∨
    2 ≤ #(S.filter fun s => eff P (ftBasis P (fun l => !β l) (!o)) s = true)

/-- **The semantically bad locations** of a fault path: Procedure 14.1 with the criterion
`CSSTower.SemMal.semCrit`. -/
noncomputable abbrev semBad (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    (Φ : Finset (Site P)) : Finset L :=
  (wir hP).badBy (semCrit P β o) Φ

theorem bad_phantom_x (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    (Φ : Finset (Site P)) :
    badX hP (Φ.filter (fun s => eff P (ftBasis P β o) s = true) ∪ phS P (semBad hP β o Φ)) =
      semBad hP β o Φ :=
  (wir hP).bad_phantom (semCrit P β o) _ (fun _ _ _ h => by simp only [not_or] at h; omega)
    _ (fun _ => card_phLab.ge) Φ

theorem bad_phantom_z (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (o : Bool)
    (Φ : Finset (Site P)) :
    badX hP (Φ.filter (fun s => eff P (ftBasis P (fun l => !β l) (!o)) s = true) ∪
      phS P (semBad hP β o Φ)) = semBad hP β o Φ :=
  (wir hP).bad_phantom (semCrit P β o) _ (fun _ _ _ h => by simp only [not_or] at h; omega)
    _ (fun _ => card_phLab.ge) Φ

end Sim

section Circ

variable {Out : Type}

/-- **Lemma 14.5 for CSS circuits with semantic badness** (both pictures, with the frame
decomposition): for every fault path `Φ` of `FT(C)` and Pauli faults `F` confined to it, there are
Pauli faults `G` of `C` confined to the semantically bad locations (`CSSTower.SemMal.semBad`) and a
tape shift `h` such that the outcome of `FT(C)` is that of `C` with `G` on the tape
`piHom ω + h`. -/
theorem exists_sim_sem (o : Bool) (C : Circuit Out) {Φ : Finset (ft o C).L}
    {F : (ft o C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ semBad C.nodup C.basis o Φ → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ ω, (ft o C).outcome F ω = C.outcome G (piHom C.prog ω + h) := by
  obtain ⟨Gx, hx, cx, ex⟩ := sim_pic_eff C.nodup C.basis o (Φ := Φ) (F := fun s => (F s).1)
    (fun s hs => by rw [hF s hs]; rfl) (bad_phantom_x C.nodup C.basis o Φ)
  obtain ⟨Gz, hz, cz, ez⟩ := sim_pic_eff C.nodup (fun l => !C.basis l) (!o) (Φ := Φ)
    (F := fun s => (F s).2) (fun s hs => by rw [hF s hs]; rfl)
    (bad_phantom_z C.nodup C.basis o Φ)
  refine ⟨fun l => (Gx l, Gz l), fun l hl => by simp only [cx l hl, cz l hl]; rfl,
    fun l => if C.basis l then hx l else hz l, fun ω => ?_⟩
  rw [ft_outcome]
  unfold Circuit.outcome
  congr 1
  funext l
  simp only [Circuit.record, Circuit.xRun, Circuit.zRun]
  split_ifs with hb
  · rw [ez ω l (by simp [hb])]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) 0
    have : C.basis x.1 = false := by simpa using hx'
    simp [piHom, this]
  · rw [ex ω l (by simpa using hb)]
    congr 1
    refine run_congr_w (fun x _ hx' => ?_) 0
    simp [piHom, hx']

open Classical in
/-- **The semantic malignant pairs of a location `j`**: the pairs of locations of its exRec that
are both effective in the X picture or both effective in the Z picture, and do not both lie in the
EC gadget of one output link of `j`. Every other pair is benign: some picture sees at most one
effective fault (`CSSTower.SemMal.exists_disjoint_witness_sem`). -/
noncomputable def semPairs (o : Bool) (C : Circuit Out) (j : C.L) :
    Finset (Finset (Site C.prog)) :=
  ((wir C.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j fun _ => false).powersetCard 2
    |>.filter fun S =>
      ((∀ s ∈ S, eff C.prog (ftBasis C.prog C.basis o) s = true) ∨
        ∀ s ∈ S, eff C.prog (ftBasis C.prog (fun l => !C.basis l) (!o)) s = true) ∧
      ∀ k : Lnk C.prog, (wir C.nodup).prod k = j → ¬ S ⊆ ecSites k

theorem mem_semPairs {o : Bool} {C : Circuit Out} {j : C.L} {S : Finset (Site C.prog)} :
    S ∈ semPairs o C j ↔
      S ∈ ((wir C.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
        fun _ => false).powersetCard 2 ∧
      ((∀ s ∈ S, eff C.prog (ftBasis C.prog C.basis o) s = true) ∨
        ∀ s ∈ S, eff C.prog (ftBasis C.prog (fun l => !C.basis l) (!o)) s = true) ∧
      ∀ k : Lnk C.prog, (wir C.nodup).prod k = j → ¬ S ⊆ ecSites k := by
  classical
  unfold semPairs
  rw [mem_filter]

theorem card_two_of_mem_semPairs {o : Bool} {C : Circuit Out} {j : C.L}
    {S : Finset (Site C.prog)} (hS : S ∈ semPairs o C j) : #S = 2 :=
  (mem_powersetCard.mp (mem_semPairs.mp hS).1).2

/-- **The semantically bad exRecs have semantic malignant pairs as disjoint witnesses**
(Procedure 14.1, Section 14.4.1): a bad location has two faults of the fault path effective in a
common picture in its exRec as truncated by Procedure 14.1; they cannot both lie in a trailing EC,
since then the next location would be bad and the EC cut. -/
theorem exists_disjoint_witness_sem (o : Bool) (C : Circuit Out) (Φ : Finset (Site C.prog)) :
    ∃ g : C.L → Finset (Site C.prog),
      (∀ j ∈ semBad C.nodup C.basis o Φ, g j ∈ semPairs o C j ∧ g j ⊆ Φ) ∧
        ∀ j ∈ semBad C.nodup C.basis o Φ, ∀ j' ∈ semBad C.nodup C.basis o Φ, j ≠ j' →
          Disjoint (g j) (g j') := by
  classical
  set W := wir C.nodup
  set B := semBad C.nodup C.basis o Φ
  have key : ∀ (E : Site C.prog → Bool) (j : C.L),
      (∀ j' S, 2 ≤ #(S.filter fun s => E s = true) → semCrit C.prog C.basis o j'
        (W.cutBy (semCrit C.prog C.basis o) Φ j') S) →
      2 ≤ #((W.faultsIn Φ j (W.cutBy (semCrit C.prog C.basis o) Φ j)).filter
        fun s => E s = true) →
      ∃ U ⊆ W.faultsIn Φ j (W.cutBy (semCrit C.prog C.basis o) Φ j), #U = 2 ∧
        (∀ s ∈ U, E s = true) ∧ U ∈ (W.exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
          (fun _ => false)).powersetCard 2 ∧
        ∀ k : Lnk C.prog, W.prod k = j → ¬ U ⊆ ecSites k := by
    intro E j hE h2
    obtain ⟨U, hU, hc⟩ := exists_subset_card_eq h2
    have hU' : U ⊆ W.faultsIn Φ j _ := hU.trans (filter_subset _ _)
    refine ⟨U, hU', hc, fun s hs => (mem_filter.mp (hU hs)).2, mem_powersetCard.mpr
      ⟨fun x hx => W.mem_exRec.mpr (W.inExRec_mono (mem_filter.mp (hU' hx)).2), hc⟩,
      fun k hk hS => ?_⟩
    obtain ⟨x, hx⟩ : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, -, rfl⟩ := mem_map.mp (hS hx)
    have hin := (mem_filter.mp (hU' hx)).2
    change W.inExRec j _ (DagExRec.Site.ec k a) = true at hin
    rw [DagExRec.Wiring.inExRec_ec] at hin
    rcases hin with hc' | ⟨-, hcut⟩
    · have := W.rk_lt k
      rw [hk, hc'] at this
      exact lt_irrefl _ this
    · have hbad : W.cons k ∈ B := by
        refine W.mem_badBy_iff.mpr (hE _ _ ?_)
        refine hc.symm.le.trans (card_le_card fun y hy => mem_filter.mpr
          ⟨?_, (mem_filter.mp (hU hy)).2⟩)
        obtain ⟨b, -, rfl⟩ := mem_map.mp (hS hy)
        exact mem_filter.mpr ⟨(mem_filter.mp (hU' hy)).1,
          (W.inExRec_ec _ _ k b).mpr (Or.inl rfl)⟩
      have : W.cutBy (semCrit C.prog C.basis o) Φ j k = true :=
        W.cutBy_eq_true_iff.mpr ⟨hk, hbad⟩
      rw [this] at hcut
      exact Bool.noConfusion hcut
  have hex : ∀ j ∈ B, ∃ U ∈ semPairs o C j,
      U ⊆ W.faultsIn Φ j (W.cutBy (semCrit C.prog C.basis o) Φ j) := by
    intro j hj
    rcases W.mem_badBy_iff.mp hj with h2 | h2
    · obtain ⟨U, hU, -, hE, hpw, htr⟩ := key _ j (fun _ _ h => Or.inl h) h2
      exact ⟨U, mem_semPairs.mpr ⟨hpw, Or.inl hE, htr⟩, hU⟩
    · obtain ⟨U, hU, -, hE, hpw, htr⟩ := key _ j (fun _ _ h => Or.inr h) h2
      exact ⟨U, mem_semPairs.mpr ⟨hpw, Or.inr hE, htr⟩, hU⟩
  let g : C.L → Finset (Site C.prog) := fun j => if hj : j ∈ B then (hex j hj).choose else ∅
  have hg : ∀ j (hj : j ∈ B), g j ∈ semPairs o C j ∧
      g j ⊆ W.faultsIn Φ j (W.cutBy (semCrit C.prog C.basis o) Φ j) :=
    fun j hj => by simpa only [g, dite_eq_left hj] using (hex j hj).choose_spec
  exact ⟨g, fun j hj => ⟨(hg j hj).1, (hg j hj).2.trans (W.faultsIn_subset _ _ _)⟩,
    fun j hj j' hj' hne => (W.disjoint_faultsIn_of_mem_badBy hj hj' hne).mono (hg j hj).2
      (hg j' hj').2⟩

variable [Fintype Out] [DecidableEq Out]

/-- **The semantic level reduction for CSS circuits and the Steane code** (Lemma 14.5,
Theorem 14.6 and Definition 14.7, `t = 1`): `FT(C)` and `C` form a `LevelReduction` whose bad
locations are those of Procedure 14.1 with the semantic criterion (two faults effective in one
picture) and whose malignant sets are the semantic malignant pairs `CSSTower.SemMal.semPairs`. -/
noncomputable def levelReductionSem (o : Bool) (C : Circuit Out) :
    LevelReduction (noisy (ft o C)) (noisy C) where
  bad Φ := semBad C.nodup C.basis o Φ
  malignant := semPairs o C
  sim {Φ} F := by
    obtain ⟨G, hG, h, hout⟩ := exists_sim_sem o C (Φ := Φ) F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change lawOf (C.outcome G) = lawOf ((ft o C).outcome F.val)
    have e : (ft o C).outcome F.val = fun ω : Site C.prog → Bool =>
        C.outcome G (piHom C.prog ω + h) := funext hout
    rw [e]
    exact (lawOf_comp_add (piHom C.prog) piHom_surjective h (C.outcome G)).symm
  exists_disjoint_witness Φ := exists_disjoint_witness_sem o C Φ

/-- **The semantic level reduction for the quantum tower**: `FT(D')` and `D` (`D'` the circuit with
its waits on unprepared qubits turned into preparations, `CSSTower.fixC`). -/
noncomputable def levelReductionSemQ (D : Circuit Out) (hD : PrepFirst ∅ D.prog) :
    LevelReduction (noisy (ft false (fixC D))) (noisy D) where
  bad := (levelReductionSem false (fixC D)).bad
  malignant := (levelReductionSem false (fixC D)).malignant
  sim r := by
    obtain ⟨r', h⟩ := (levelReductionSem false (fixC D)).sim r
    refine ⟨r', ?_⟩
    rw [← h]
    change lawOf (D.outcome r'.val) = lawOf ((fixC D).outcome r'.val)
    rw [outcome_fixC D hD]
    rfl
  exists_disjoint_witness := (levelReductionSem false (fixC D)).exists_disjoint_witness

end Circ

end SemMal

end CSSTower
