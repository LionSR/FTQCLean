/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.AttemptFrame

/-!
# The compiled attempts of the verified ancillas inside error correction

The analogue of `FTQCLean.FT.Tower.Post.AttemptFrame` for the sites of error correction
(Gottesman, Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§7). An attempt of the site of an error correction consists of the selected locations `sel` of
the error-correction fragment, in time order (`Frag.restrict`). Two data, absent from the
certificate interface `Gadgets.CertificatePE`, make it an attempt of its own
(`Gadgets.ECSelRec`):

* the selected locations form a well-formed fragment (the verified ancillas are prepared before
  they are used, Gottesman, Definition 10.1);
* the acceptance rule `ecAcc` on their faults is a rule `accFlip` on the record flip of that
  fragment, for faults on the qubits of their locations (verification reads the syndromes and
  logical outcomes of the record, Gottesman, Section 13.1).

A well-formed fragment followed by locations that are not selected gives the first datum
(`Frag.restrict_wellFormed`): it suffices that every selected location comes before every other
one, and that the fragment be well formed on the qubits that a selected location touches.

With these data, (a) every compiled attempt is simulated from its own rectangles
(`Gadgets.CertificatePE.frame_ecAttempt`), and (b) for a rule on records reading parities that
vanish on the fault-free records, the acceptance of the decoded record of a compiled attempt is
`ecAcc` of its simulated fault (`Gadgets.CertificatePE.accRec_decode_ecAttempt`); a good
attempt is accepted after decoding (`Gadgets.CertificatePE.accRec_decode_ecAttempt_of_good`).
Both rest on the statement for any well-formed circuit and any acceptance rule on flips
(`Gadgets.CertificatePE.accRec_decode_of_wellFormed`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1,
Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9.

## Main definitions

* `FTQCLean.Tower.Frag.restrict`: the locations of a fragment satisfying a predicate.
* `FTQCLean.Tower.Gadgets.ECSelRec`: the selected locations of error correction as a
  well-formed fragment, with their acceptance rule on records.

## Main statements

* `FTQCLean.Tower.Frag.restrict_wellFormed`.
* `FTQCLean.Tower.Gadgets.CertificatePE.accRec_decode_of_wellFormed`.
* `FTQCLean.Tower.Gadgets.CertificatePE.frame_ecAttempt`,
  `FTQCLean.Tower.Gadgets.CertificatePE.accRec_decode_ecAttempt`,
  `FTQCLean.Tower.Gadgets.CertificatePE.accRec_decode_ecAttempt_of_good`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [DecidableEq Q]

/-- **The locations of `P` satisfying `S`**, in time order, as a fragment. -/
abbrev restrict (P : Frag Q) (S : P.Loc → Prop) [DecidablePred S] : Frag Q where
  Loc := {l // S l}
  op l := P.op l.val
  order := P.order.filterMap fun l => if h : S l then some ⟨l, h⟩ else none
  nodup := P.nodup.filterMap fun a a' b ha ha' => by
    split_ifs at ha ha' with h1 h2
    · exact congrArg Subtype.val ((Option.some.inj (Option.mem_def.1 ha)).trans
        (Option.some.inj (Option.mem_def.1 ha')).symm)
    all_goals simp at ha ha'
  mem_order l := List.mem_filterMap.2 ⟨l.val, P.mem_order _, by simp [l.property]⟩

theorem map_val_filterMap {α : Type*} (S : α → Prop) [DecidablePred S] (l : List α) :
    (l.filterMap fun a => if h : S a then some (⟨a, h⟩ : {a // S a}) else none).map
      Subtype.val = l.filter fun a => decide (S a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : S a
    · simp [h, ih]
    · simp [h, ih]

omit [DecidableEq Q] in
theorem restrict_order_map_val (P : Frag Q) (S : P.Loc → Prop) [DecidablePred S] :
    (P.restrict S).order.map Subtype.val = P.order.filter fun a => decide (S a) :=
  map_val_filterMap S P.order

theorem map_val_touching (P : Frag Q) (S : P.Loc → Prop) [DecidablePred S] (q : Q) :
    ((P.restrict S).touching q).map Subtype.val =
      (P.touching q).filter fun a => decide (S a) := by
  unfold touching
  change List.map Subtype.val (List.filter ((fun l => decide (q ∈ (P.op l).support)) ∘
    Subtype.val) _) = _
  rw [← List.filter_map, map_val_filterMap, List.filter_comm]

theorem head?_filter_of_pairwise {α : Type*} (S : α → Prop) [DecidablePred S] :
    ∀ {l : List α}, l.Pairwise (fun x y => S y → S x) →
      ∀ b ∈ (l.filter fun a => decide (S a)).head?, b ∈ l.head?
  | [], _, b, hb => by simp at hb
  | a :: t, hp, b, hb => by
    by_cases h : S a
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.head?_cons,
        Option.mem_def, Option.some.injEq] at hb
      simp [hb]
    · exfalso
      have ht : t.filter (fun a => decide (S a)) = [] :=
        List.filter_eq_nil_iff.2 fun y hy hs => h ((List.pairwise_cons.1 hp).1 y hy
          (of_decide_eq_true hs))
      simp [h, ht] at hb

/-- **A selected prefix of a well-formed fragment is well formed** (Gottesman,
Definition 10.1): if every location satisfying `S` comes before every other location, and `P`
is well formed on the qubits that a location satisfying `S` touches, the locations satisfying
`S` form a well-formed fragment. -/
theorem restrict_wellFormed (P : Frag Q) (S : P.Loc → Prop) [DecidablePred S]
    (hpre : P.order.Pairwise fun l l' => S l' → S l)
    (hq : ∀ q, (∃ l, S l ∧ q ∈ (P.op l).support) → P.QubitWF q) :
    (P.restrict S).WellFormed := by
  rw [wellFormed_iff]
  intro q
  by_cases hT : ∃ l, S l ∧ q ∈ (P.op l).support
  · have hP := (qubitWF_iff_touching P q).1 (hq q hT)
    rw [qubitWF_iff_touching]
    have hmap : ((P.restrict S).touching q).map (fun l => ((P.restrict S).op l).kind) =
        ((P.touching q).filter fun a => decide (S a)).map fun l => (P.op l).kind := by
      rw [← map_val_touching, List.map_map]
      rfl
    refine ⟨fun l hl => ?_, ?_⟩
    · have hl' : l.val ∈ ((P.touching q).filter fun a => decide (S a)).head? := by
        rw [← map_val_touching, List.head?_map]
        simp only [Option.map_subtype, Option.map_id_fun', id_eq, Option.mem_def] at hl ⊢
        rw [hl]
        rfl
      exact hP.1 _ (head?_filter_of_pairwise S (hpre.sublist List.filter_sublist) _ hl')
    · rw [hmap]
      exact hP.2.sublist (List.filter_sublist.map _)
  · simp only [not_exists, not_and] at hT
    have h0 : (P.restrict S).touching q = [] := by
      refine List.filter_eq_nil_iff.2 fun l _ hl => hT l.val l.property ?_
      exact of_decide_eq_true hl
    rw [qubitWF_iff_touching, h0]
    simp

end Frag

namespace Gadgets

/-- **The verified ancillas of error correction as attempts of their own** (Gottesman,
Definition 10.1 and Section 13.1; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7): the
selected locations `sel` of the error-correction fragment form a well-formed fragment, and the
acceptance rule `ecAcc` on their faults is a rule `accFlip` on the record flip of that fragment,
for faults on the qubits of their locations. -/
structure ECSelRec (G : Gadgets) (sel : G.ec.Loc → Prop) [DecidablePred sel]
    (ecAcc : ({e // sel e} → Symp (G.B ⊕ G.EAnc) F2) → Bool) where
  /-- The selected locations form a well-formed fragment. -/
  wellFormed : (G.ec.restrict sel).WellFormed
  /-- The acceptance rule on the record flip of the selected locations. -/
  accFlip : ({e // sel e} → F2) → Bool
  /-- The acceptance rule on faults is the rule on their record flip. -/
  ecAcc_eq : ∀ φ : {e // sel e} → Symp (G.B ⊕ G.EAnc) F2,
    (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      ecAcc φ = accFlip ((G.ec.restrict sel).flipIn 0 φ)

namespace CertificatePE

variable {G : Gadgets} {t m : ℕ} (Γ : G.CertificatePE t) [DecidablePred Γ.ecSel]
  (hsizeG : ∀ k, k.IsPrep → t + 1 ≤ Fintype.card (G.gate k).Loc)
  (hsizeE : t + 1 ≤ Fintype.card {e // Γ.ecSel e})
include hsizeG hsizeE

/-- **The acceptance of the decoded record of a compiled well-formed circuit** (the argument of
`Gadgets.CertificatePE.accRec_decode_attempt` for any circuit; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7): for a rule `accR` on the records of a well-formed circuit `C` with
`accR (s + f) = a f` on the fault-free records `s`, and faults `F` of `selModelE C`, there is a
fault `F₀` of `C` confined to the bad truncated exRecs such that on every record of the
fault-free `G.compile C` the decoded record is accepted by `accR` exactly when
`a (flipIn 0 F₀)`. -/
theorem accRec_decode_of_wellFormed {Out : Type} {C : Circ Out} (hC : C.frag.WellFormed)
    (a accR : (C.Loc → F2) → Bool)
    (hdet : ∀ s f, C.frag.recLaw s ≠ 0 → accR (s + f) = a f)
    {Φ : Finset (G.SelLocE C m Γ.ecSel)}
    {F : G.SelLocE C m Γ.ecSel → Symp (G.EncQ C) F2} (hF0 : ∀ x ∉ Φ, F x = 0)
    (hF : ∀ x, Symp.support (F x) ⊆ (G.selOpE C m Γ.ecSel x).support) :
    ∃ F₀, C.frag.Adm (_root_.FT.truncBad (G.exRec C) t C.frag.order (selPathE Φ)) F₀ ∧
      ∀ s₁ : G.EncLoc C → F2, (G.compile C).frag.recLaw s₁ ≠ 0 →
        accR (G.decode C (s₁ + encFlip (effFaultE Γ.acc Γ.ecAcc F))) =
          a (C.frag.flipIn 0 F₀) := by
  obtain ⟨F₀, v, hadm, hv, hcov⟩ := Γ.frame_selModelE hsizeG hsizeE hC hF0 hF
  refine ⟨F₀, hadm, fun s₁ hs₁ => ?_⟩
  have hsplit : C.frag.flipIn v F₀ = C.frag.flipIn v 0 + C.frag.flipIn 0 F₀ := by
    rw [← Frag.flipIn_add, add_zero, zero_add]
  have hlaw : C.frag.recLaw (G.decode C s₁ + C.frag.flipIn v 0) ≠ 0 := by
    rw [C.frag.recLaw_add_flipIn hv]
    exact Γ.recLaw_decode_ne_zero hC hs₁
  rw [hcov s₁ hs₁, hsplit, ← add_assoc]
  exact hdet _ _ hlaw

variable {Γ} (E : G.ECSelRec Γ.ecSel Γ.ecAcc)

include E in
/-- **(a) The frame simulation of one compiled attempt of the verified ancillas of error
correction** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9; Gottesman,
Section 14.5.2): the selected locations of error correction as a circuit, compiled with their
own selected slots and spare attempts, are simulated by a fault `F₀` confined to their bad
truncated exRecs and an input error `v` of `Z` type. This holds for every attempt, used or
discarded. -/
theorem frame_ecAttempt
    {Φ : Finset (G.SelLocE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel)}
    {F : G.SelLocE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel →
      Symp (G.EncQ (G.ec.restrict Γ.ecSel).circ) F2}
    (hF0 : ∀ x ∉ Φ, F x = 0)
    (hF : ∀ x, Symp.support (F x) ⊆
      (G.selOpE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel x).support) :
    ∃ F₀ v, (G.ec.restrict Γ.ecSel).Adm (_root_.FT.truncBad
        (G.exRec (G.ec.restrict Γ.ecSel).circ) t (G.ec.restrict Γ.ecSel).order (selPathE Φ))
        F₀ ∧
      Symp.x v = 0 ∧ ∀ s₁ : G.EncLoc (G.ec.restrict Γ.ecSel).circ → F2,
        (G.compile (G.ec.restrict Γ.ecSel).circ).frag.recLaw s₁ ≠ 0 →
        G.decode (G.ec.restrict Γ.ecSel).circ (s₁ + encFlip (effFaultE Γ.acc Γ.ecAcc F)) =
          G.decode (G.ec.restrict Γ.ecSel).circ s₁ + (G.ec.restrict Γ.ecSel).flipIn v F₀ :=
  Γ.frame_selModelE hsizeG hsizeE (C := (G.ec.restrict Γ.ecSel).circ) E.wellFormed hF0 hF

/-- **(b) The acceptance of the decoded record of a compiled attempt of the verified ancillas
of error correction is `ecAcc` of its simulated fault** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7; Gottesman, Section 13.1 and Section 14.5.2): for a rule `accR` on the
records of the selected locations with `accR (s + f) = accFlip f` on their fault-free records,
there is a fault `F₀` of the attempt, confined to its bad truncated exRecs and arbitrary there,
such that on every record of the fault-free compiled attempt the decoded record is accepted
exactly when `ecAcc F₀` holds. -/
theorem accRec_decode_ecAttempt (accR : ({e // Γ.ecSel e} → F2) → Bool)
    (hdet : ∀ s f, (G.ec.restrict Γ.ecSel).recLaw s ≠ 0 → accR (s + f) = E.accFlip f)
    {Φ : Finset (G.SelLocE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel)}
    {F : G.SelLocE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel →
      Symp (G.EncQ (G.ec.restrict Γ.ecSel).circ) F2}
    (hF0 : ∀ x ∉ Φ, F x = 0)
    (hF : ∀ x, Symp.support (F x) ⊆
      (G.selOpE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel x).support) :
    ∃ F₀, (G.ec.restrict Γ.ecSel).Adm (_root_.FT.truncBad
        (G.exRec (G.ec.restrict Γ.ecSel).circ) t (G.ec.restrict Γ.ecSel).order (selPathE Φ))
        F₀ ∧
      ∀ s₁ : G.EncLoc (G.ec.restrict Γ.ecSel).circ → F2,
        (G.compile (G.ec.restrict Γ.ecSel).circ).frag.recLaw s₁ ≠ 0 →
        accR (G.decode (G.ec.restrict Γ.ecSel).circ (s₁ + encFlip (effFaultE Γ.acc Γ.ecAcc F))) =
          Γ.ecAcc F₀ := by
  obtain ⟨F₀, hadm, h⟩ := Γ.accRec_decode_of_wellFormed hsizeG hsizeE
    (C := (G.ec.restrict Γ.ecSel).circ) E.wellFormed E.accFlip accR hdet hF0 hF
  exact ⟨F₀, hadm, fun s₁ hs₁ => (h s₁ hs₁).trans (E.ecAcc_eq F₀ hadm.2).symm⟩

/-- **A good compiled attempt of the verified ancillas of error correction is accepted after
decoding** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7). -/
theorem accRec_decode_ecAttempt_of_good (accR : ({e // Γ.ecSel e} → F2) → Bool)
    (hdet : ∀ s f, (G.ec.restrict Γ.ecSel).recLaw s ≠ 0 → accR (s + f) = E.accFlip f)
    {Φ : Finset (G.SelLocE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel)}
    {F : G.SelLocE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel →
      Symp (G.EncQ (G.ec.restrict Γ.ecSel).circ) F2}
    (hF0 : ∀ x ∉ Φ, F x = 0)
    (hF : ∀ x, Symp.support (F x) ⊆
      (G.selOpE (G.ec.restrict Γ.ecSel).circ m Γ.ecSel x).support)
    (hgood : _root_.FT.truncBad (G.exRec (G.ec.restrict Γ.ecSel).circ) t
      (G.ec.restrict Γ.ecSel).order (selPathE Φ) = ∅)
    {s₁ : G.EncLoc (G.ec.restrict Γ.ecSel).circ → F2}
    (hs₁ : (G.compile (G.ec.restrict Γ.ecSel).circ).frag.recLaw s₁ ≠ 0) :
    accR (G.decode (G.ec.restrict Γ.ecSel).circ (s₁ + encFlip (effFaultE Γ.acc Γ.ecAcc F))) =
      true := by
  obtain ⟨F₀, hadm, hacc⟩ := accRec_decode_ecAttempt hsizeG hsizeE E accR hdet hF0 hF
  rw [hgood] at hadm
  rw [hacc s₁ hs₁, hadm.eq_zero]
  exact Γ.ecAcc_zero

end CertificatePE

end Gadgets

end FTQCLean.Tower
