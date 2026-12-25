/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.AttemptFrame

/-!
# The level `k` model with repeat-until-success ancillas at every level

The circuit `C` encoded `k` times, `G.compile^[k] C`, in which every verified ancilla of every
level is made by `m + 1` ordered attempts, the first accepted one being used (Gottesman,
Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7: "a verified ancilla is
always available"). The design is the one of `FTQCLean.FT.Tower.Post.SelTower`; the case of one
level is `Gadgets.selModelE` of `FTQCLean.FT.Tower.Post.SelectEC`.

**Sites and attempts.** A *site* of `C` is a preparation of `C`, or the error correction of one
block of a rectangle of `C`; its *slots* in `G.compile C` are the locations of the preparation
fragment, or the selected locations `sel e` of that error correction (`Gadgets.IsSelSlot`). A
location `z` of `G.compile^[k] C` descends from one location of `G.compile^[j + 1] C` for every
`j < k` (its ancestor at level `j + 1`, `Gadgets.topLoc`); the sites of level `j + 1` are the
sites of `G.compile^[j] C`.

**Locations.** A location of the level `k` model (`Gadgets.SLoc`) is a pair `(z, a)` of a
location `z` of `G.compile^[k] C` and an attempt index `a j ∈ {0, …, m}` for every level
`j < k`, with `a j = 0` unless the ancestor of `z` at level `j + 1` is a slot. The locations
with a fixed index `b ≠ 0` at the outermost level and a fixed site form a copy of the locations
of the site in the model of `G.compile C` of level `k - 1`: every attempt, used or discarded, is
encoded `k - 1` more times, with its own attempts at the inner levels. The attempt `0` copies
form the circuit `G.compile^[k] C` itself. The attempts act on the qubits of the attempt `0`
(the operation of `(z, a)` is the one of `z`): the attempts are copies of one fragment, and the
used one is relabelled onto the qubits of attempt `0`.

**The effective fault** (`Gadgets.effT`), by recursion on `k`. At level `0` it is the given
fault. At level `k + 1` over `C`, the attempt used at a site `s` of `C` is the first accepted
one (the last one if none is), where the attempt `b` is judged on the effective fault, at level
`k` over `G.compile C`, of the realization in which the copies with index `b` are placed at `s`
(`Gadgets.placeAt`); the effective fault at level `k + 1` is the effective fault at level `k`
of the realization in which the used copy is placed at every site (`Gadgets.placeUsed`).

**Acceptance** (`Gadgets.SiteAcc`). An attempt that is physical (`k = 0`) is judged by the
rule of the certificate on its faults, `acc` at a preparation and `ecAcc` at an error
correction, as in `Gadgets.selModelE`. An attempt encoded `d + 1` more times is judged on its
record decoded through the `d + 1` levels (`Gadgets.decIter`) by record rules `accRec` and
`ecAccRec` (verification reads syndromes and logical outcomes; Gottesman, Section 13.1); it is
accepted when the decoded record passes on every record of the fault-free circuit.

**Scope restriction (deterministic acceptance):** the acceptance of an attempt is a function of
the faults, on every fault-free record; the discarded attempts do not act on the rest of the
circuit, and the used one is relabelled onto the qubits of attempt `0`. As for
`Gadgets.selModelE`; documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

**One level** (`Gadgets.selLevelOneEquiv`, `Gadgets.effT_one_toSelE`,
`Gadgets.levelReduces_selLevel_one_selModelE`, `Gadgets.levelReduces_selModelE_selLevel_one`):
the level `1` model is `Gadgets.selModelE C m sel acc ecAcc`, through an equivalence of the
locations that preserves the outcome distribution of every fault.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1,
Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9.

## Main definitions

* `FTQCLean.Tower.Gadgets.SelRules`: the selected locations of error correction and the
  acceptance rules.
* `FTQCLean.Tower.Gadgets.SLoc`: the locations of the level `k` model.
* `FTQCLean.Tower.Gadgets.effT`: the effective fault.
* `FTQCLean.Tower.Gadgets.selLevel`: the level `k` model, a `NoisyCircuit`.

## Main statements

* `FTQCLean.Tower.Gadgets.effT_zero`, `FTQCLean.Tower.Gadgets.exists_effT_eq`: the
  effective fault is the fault of one copy at every location.
* `FTQCLean.Tower.Gadgets.effT_one_toSelE`: at level `1` the effective fault is that of
  `selModelE`.
* `FTQCLean.Tower.Gadgets.levelReduces_selLevel_one_selModelE`,
  `FTQCLean.Tower.Gadgets.levelReduces_selModelE_selLevel_one`: the level `1` model and
  `selModelE` reduce to each other at every rate.
-/

open Finset PauliFrame

noncomputable section

namespace FTQCLean.Tower

namespace Gadgets

/-- **The selection data** of a family of gadgets (Gottesman, Section 13.1 and Section 14.5.2):
the selected locations `sel` of error correction (its verified ancillas), the acceptance rules
`acc`, `ecAcc` on the faults of a physical attempt, and the record rules `accRec`, `ecAccRec`
on the decoded record of an encoded attempt. -/
structure SelRules (G : Gadgets) where
  /-- The selected locations of error correction. -/
  sel : G.ec.Loc → Prop
  [decSel : DecidablePred sel]
  /-- The acceptance of a physical attempt of a preparation, on its record flip. -/
  acc : (k : Kind) → ((G.gate k).Loc → F2) → Bool
  /-- The acceptance of a physical attempt of the verified ancillas of error correction. -/
  ecAcc : ({e // sel e} → Symp (G.B ⊕ G.EAnc) F2) → Bool
  /-- The acceptance of an encoded attempt of a preparation, on its decoded record. -/
  accRec : (k : Kind) → ((G.gate k).Loc → F2) → Bool
  /-- The acceptance of an encoded attempt of the verified ancillas, on their decoded record. -/
  ecAccRec : ({e // sel e} → F2) → Bool

attribute [instance] SelRules.decSel

/-- The selection data of a postselected certificate, with record rules `accRec` and
`ecAccRec` for the encoded attempts. -/
def CertificatePE.selRules {G : Gadgets} {t : ℕ} (Γ : G.CertificatePE t)
    [DecidablePred Γ.ecSel] (accRec : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
    (ecAccRec : ({e // Γ.ecSel e} → F2) → Bool) : G.SelRules where
  sel := Γ.ecSel
  acc := Γ.acc
  ecAcc := Γ.ecAcc
  accRec := accRec
  ecAccRec := ecAccRec

variable (G : Gadgets) {Out : Type}

/-! ### Levels of encoding -/

/-- **The ancestor in `X`** of a location of `X` encoded `k` times. -/
def topLoc : (k : ℕ) → (X : Circ Out) → (G.compile^[k] X).Loc → X.Loc
  | 0, _, z => z
  | k + 1, X, z => Sigma.fst (topLoc k (G.compile X) z)

/-- The location of `G.compile X` above a location of `G.compile X` encoded `k` times. -/
def slotAt (k : ℕ) (X : Circ Out) (z : (G.compile^[k] (G.compile X)).Loc) :
    G.EncLoc X :=
  topLoc G k (G.compile X) z

/-- **The record of `X` decoded** from a record of `X` encoded `k` times: the decoders of the
levels, from the innermost one (Gottesman, Section 10.1.3). -/
def decIter : (k : ℕ) → (X : Circ Out) → ((G.compile^[k] X).Loc → F2) →
    X.Loc → F2
  | 0, _, r => r
  | k + 1, X, r => G.decode X (decIter k (G.compile X) r)

/-- The sites of a circuit: its preparations, and the error correction of every block of every
rectangle (Gottesman, Section 13.1 and Section 14.5.2). -/
abbrev Site (C : Circ Out) : Type := C.Loc ⊕ Σ L : C.Loc, Fin (C.frag.op L).kind.outArity

/-- The site of a location of `G.compile C`. -/
def siteOf (C : Circ Out) : G.EncLoc C → Site C
  | ⟨L, .inl _⟩ => .inl L
  | ⟨L, .inr (j, _)⟩ => .inr ⟨L, j⟩

variable (R : G.SelRules) (m : ℕ)

/-- **Admissible attempt indices** of a location `z` of `X` encoded `k` times: the index at the
level `j + 1` is `0` unless the ancestor of `z` there is a selected slot. -/
def AttOK : (k : ℕ) → (X : Circ Out) → (G.compile^[k] X).Loc → (Fin k → Fin (m + 1)) → Prop
  | 0, _, _, _ => True
  | k + 1, X, z, a => (a 0 ≠ 0 → IsSelSlot G X R.sel (slotAt G k X z)) ∧
      AttOK k (G.compile X) z (Fin.tail a)

/-- Admissibility is decidable. -/
instance decAttOK : (k : ℕ) → (X : Circ Out) → (z : (G.compile^[k] X).Loc) →
    (a : Fin k → Fin (m + 1)) → Decidable (AttOK G R m k X z a)
  | 0, _, _, _ => isTrue trivial
  | k + 1, X, z, a =>
    haveI := decAttOK k (G.compile X) z (Fin.tail a)
    inferInstanceAs (Decidable (_ ∧ _))

/-- **The locations of the level `k` model** over `C`: a location of `G.compile^[k] C` and an
admissible attempt index at every level. -/
abbrev SLoc (k : ℕ) (C : Circ Out) : Type :=
  {p : (G.compile^[k] C).Loc × (Fin k → Fin (m + 1)) // AttOK G R m k C p.1 p.2}

/-! ### Acceptance -/

/-- The record rule of a site, on a decoded record of `G.compile C`. -/
def RecRule (C : Circ Out) : Site C → (G.EncLoc C → F2) → Prop
  | .inl L, ρ => (C.frag.op L).kind.IsPrep → R.accRec _ (fun g => ρ ⟨L, .inl g⟩) = true
  | .inr ⟨L, j⟩, ρ => R.ecAccRec (fun e => ρ ⟨L, .inr (j, e.val)⟩) = true

/-- **The acceptance of an attempt at a site of `C`**, judged on its effective fault `X` on
`G.compile C` encoded `k` more times (Gottesman, Section 13.1 and Section 14.5.2): for `k = 0`
the rule of the certificate on the faults of the slots; for `k = d + 1` the record rule on the
record decoded through `d + 1` levels, on every record of the fault-free circuit. -/
def SiteAcc (C : Circ Out) : (k : ℕ) → Site C →
    ((G.compile^[k] (G.compile C)).Loc → Symp (G.compile^[k] (G.compile C)).Q F2) → Prop
  | 0, .inl L, X => ∀ h : (C.frag.op L).kind.IsPrep, SlotAcc R.acc ⟨L, h⟩ fun g => X ⟨L, .inl g⟩
  | 0, .inr ⟨L, j⟩, X => ECSlotAcc R.ecAcc L j fun a => X ⟨L, .inr (j, a.val)⟩
  | d + 1, s, X => ∀ r, (G.compile^[d + 1] (G.compile C)).frag.recLaw r ≠ 0 →
      RecRule G R C s (decIter G (d + 1) (G.compile C)
        (r + (G.compile^[d + 1] (G.compile C)).frag.flip X))

/-! ### The effective fault -/

variable {G R m}

/-- The slot of `G.compile C` above a location of `G.compile C` encoded `k` times. -/
abbrev slotOf {k : ℕ} {C : Circ Out} (y : G.SLoc R m k (G.compile C)) :
    G.EncLoc C :=
  slotAt G k C y.val.1

/-- A location of the level `k` model of `G.compile C` with the attempt index `b` at the
outermost level, as a location of the level `k + 1` model of `C`. -/
def liftLoc {k : ℕ} {C : Circ Out} (y : G.SLoc R m k (G.compile C)) (b : Fin (m + 1))
    (hb : b ≠ 0 → IsSelSlot G C R.sel (slotOf y)) : G.SLoc R m (k + 1) C :=
  ⟨(y.val.1, Fin.cons b y.val.2), ⟨fun h => hb (by simpa using h), by simpa using y.property⟩⟩

@[simp] theorem liftLoc_fst {k : ℕ} {C : Circ Out} (y : G.SLoc R m k (G.compile C))
    (b : Fin (m + 1)) (hb : b ≠ 0 → IsSelSlot G C R.sel (slotOf y)) :
    (liftLoc y b hb).val.1 = y.val.1 := rfl

variable {V : Type} {k : ℕ} {C : Circ Out}

/-- **The attempt `b` placed at the site `s`**: the copies with index `b` at the outermost level
at the slots of `s`, and the copies with index `0` elsewhere. -/
def placeAt (F : G.SLoc R m (k + 1) C → V) (s : Site C) (b : Fin (m + 1)) :
    G.SLoc R m k (G.compile C) → V := fun y =>
  F (liftLoc y (if IsSelSlot G C R.sel (slotOf y) ∧ siteOf G C (slotOf y) = s then b else 0)
    fun h => by split_ifs at h with h' <;> [exact h'.1; exact absurd rfl h])

variable (T : (G.SLoc R m k (G.compile C) → Symp (G.compile^[k] (G.compile C)).Q F2) →
  (G.compile^[k] (G.compile C)).Loc → Symp (G.compile^[k] (G.compile C)).Q F2)

open Classical in
/-- **The attempt used at a site** (Gottesman, Section 14.5.2): the first attempt whose placed
effective fault `T (placeAt F s b)` is accepted, the last one if none is. -/
def useAt (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k] (G.compile C)).Q F2)
    (s : Site C) : Fin (m + 1) :=
  PrepGadget.select (SiteAcc G R C k s) fun b => T (placeAt F s b)

/-- **The used attempt placed at every site.** -/
def placeUsed (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k] (G.compile C)).Q F2) :
    G.SLoc R m k (G.compile C) → Symp (G.compile^[k] (G.compile C)).Q F2 := fun y =>
  F (liftLoc y (if IsSelSlot G C R.sel (slotOf y) then useAt T F (siteOf G C (slotOf y)) else 0)
    fun h => by split_ifs at h with h' <;> [exact h'; exact absurd rfl h])

variable (G R m) in
/-- **The effective fault** on `G.compile^[k] C` of a fault of the level `k` model: at level
`k + 1` over `C`, the effective fault at level `k` over `G.compile C` of the realization in which
the used attempt is placed at every site of `C` (Gottesman, Section 14.5.2). -/
def effT : (k : ℕ) → (C : Circ Out) →
    (G.SLoc R m k C → Symp (G.compile^[k] C).Q F2) → (G.compile^[k] C).Loc →
      Symp (G.compile^[k] C).Q F2
  | 0, _, F, z => F ⟨(z, Fin.elim0), trivial⟩
  | k + 1, C, F, z => effT k (G.compile C) (placeUsed (effT k (G.compile C)) F) z

theorem effT_succ (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2) :
    effT G R m (k + 1) C F = effT G R m k (G.compile C) (placeUsed (effT G R m k _) F) := rfl

/-- Without faults the effective fault vanishes. -/
theorem effT_zero : ∀ (k : ℕ) (C : Circ Out), effT G R m k C 0 = 0
  | 0, _ => rfl
  | k + 1, C => by
    rw [effT_succ]
    exact effT_zero k (G.compile C)

/-- **The effective fault is the fault of one copy** at every location. -/
theorem exists_effT_eq : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m k C → Symp (G.compile^[k] C).Q F2) (z : (G.compile^[k] C).Loc),
    ∃ y : G.SLoc R m k C, y.val.1 = z ∧ effT G R m k C F z = F y
  | 0, _, F, z => ⟨⟨(z, Fin.elim0), trivial⟩, rfl, rfl⟩
  | k + 1, C, F, z => by
    obtain ⟨y, hy, he⟩ := exists_effT_eq k (G.compile C) (placeUsed (effT G R m k _) F) z
    exact ⟨_, hy, he⟩

/-! ### The model -/

variable (G R m) in
/-- **The level `k` model with repeat-until-success ancillas at every level** (Gottesman,
Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7):
realizations are Pauli faults on the locations `SLoc` (all attempts of all levels), confined to
the fault path and acting on the qubits of the location of `G.compile^[k] C` they are a copy
of; the outcome distribution is that of `G.compile^[k] C` with the effective fault.

**Scope restriction (deterministic acceptance):** see the module docstring and
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
def selLevel [Fintype Out] [DecidableEq Out] (k : ℕ) (C : Circ Out) :
    NoisyCircuit (G.SLoc R m k C) Out where
  Real Φ := {F : G.SLoc R m k C → Symp (G.compile^[k] C).Q F2 // (∀ y ∉ Φ, F y = 0) ∧
    ∀ y, Symp.support (F y) ⊆ ((G.compile^[k] C).frag.op y.val.1).support}
  out r := (G.compile^[k] C).out (effT G R m k C r.val)
  ideal := (G.compile^[k] C).out 0
  isProbDist_out r := (G.compile^[k] C).isProbDist_out _
  isProbDist_ideal := (G.compile^[k] C).isProbDist_out 0
  out_empty r := by
    have h0 : r.val = 0 := funext fun y => r.property.1 y (notMem_empty y)
    change (G.compile^[k] C).out (effT G R m k C r.val) = _
    rw [h0, effT_zero]

/-- A realization of the level `k` model has an effective fault confined to the projection of
its fault path, on the qubits of the locations. -/
theorem effT_adm [Fintype Out] [DecidableEq Out] {Φ : Finset (G.SLoc R m k C)}
    (r : (selLevel G R m k C).Real Φ) :
    (G.compile^[k] C).frag.Adm (Φ.image fun y => y.val.1) (effT G R m k C r.val) := by
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨y, hy, he⟩ := exists_effT_eq k C r.val z
    rw [he]
    refine r.property.1 y fun hyΦ => hz ?_
    exact mem_image.2 ⟨y, hyΦ, hy⟩
  · obtain ⟨y, hy, he⟩ := exists_effT_eq k C r.val z
    rw [he, ← hy]
    exact r.property.2 y

/-! ### One level -/

section One

variable {C : Circ Out}

/-- The location of `G.compile C` of a location of the level `1` model. -/
abbrev encOne (y : G.SLoc R m 1 C) : G.EncLoc C := y.val.1

/-- The location of `selModelE` standing for a location of the level `1` model: the attempt
`a 0` of its slot. -/
def toSelE (y : G.SLoc R m 1 C) : G.SelLocE C m R.sel :=
  if h : IsSelSlot G C R.sel (encOne y) then attE G C m R.sel (encOne y) h (y.val.2 0)
  else .inl (encOne y)

/-- The location of the level `1` model standing for a location of `selModelE`. -/
def ofSelE : G.SelLocE C m R.sel → G.SLoc R m 1 C
  | .inl x => ⟨(x, fun _ => 0), ⟨fun h => absurd rfl h, trivial⟩⟩
  | .inr (x, i) => ⟨(x.val, fun _ => i.succ), ⟨fun _ => x.property, trivial⟩⟩

theorem toSelE_ofSelE (w : G.SelLocE C m R.sel) : toSelE (ofSelE w) = w := by
  rcases w with x | ⟨⟨x, hx⟩, i⟩
  · by_cases h : IsSelSlot G C R.sel x
    · simp only [toSelE, ofSelE, encOne, h, ↓reduceDIte]
      rfl
    · simp only [toSelE, ofSelE, encOne, h, ↓reduceDIte]
  · simp only [toSelE, ofSelE, encOne, hx, ↓reduceDIte]
    rfl

theorem ofSelE_toSelE (y : G.SLoc R m 1 C) : ofSelE (toSelE y) = y := by
  obtain ⟨⟨z, a⟩, h1, -⟩ := y
  have ha : a = fun _ => a 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  simp only [toSelE, encOne]
  split_ifs with hz
  · cases h : a 0 using Fin.cases with
    | zero =>
      simp only [attE, Fin.cases_zero, ofSelE]
      congr
      rw [ha, h]
    | succ i =>
      simp only [attE, Fin.cases_succ, ofSelE]
      congr
      rw [ha, h]
  · have h0 : a 0 = 0 := by
      by_contra h0
      exact hz (h1 h0)
    simp only [ofSelE]
    congr
    rw [ha, h0]

variable (G R m C) in
/-- **The locations of the level `1` model are those of `selModelE`.** -/
def selLevelOneEquiv : G.SLoc R m 1 C ≃ G.SelLocE C m R.sel where
  toFun := toSelE
  invFun := ofSelE
  left_inv := ofSelE_toSelE
  right_inv := toSelE_ofSelE

/-- At level `0` over `G.compile C`, the attempt `b` placed at the site of a selected slot is
the fault of the attempt `b` of that slot. -/
theorem effT_placeAt_toSelE (F : G.SelLocE C m R.sel → V) (b : Fin (m + 1))
    {x : G.EncLoc C} (hx : IsSelSlot G C R.sel x) :
    placeAt (F ∘ toSelE) (siteOf G C x) b ⟨(x, Fin.elim0), trivial⟩ =
      F (attE G C m R.sel x hx b) := by
  have hs : slotAt G 0 C x = x := rfl
  simp only [placeAt, Function.comp_apply, toSelE, encOne, liftLoc_fst, hx, ↓reduceDIte]
  congr
  simp only [liftLoc, slotOf, hs, hx, true_and, ↓reduceIte, Fin.cons_zero]

open Classical in
/-- The attempt used at a selected slot is the one of `selModelE`. -/
theorem useAt_toSelE (F : G.SelLocE C m R.sel → Symp (G.EncQ C) F2) {x : G.EncLoc C}
    (hx : IsSelSlot G C R.sel x) :
    useAt (effT G R m 0 (G.compile C)) (F ∘ toSelE) (siteOf G C x) =
      useIdx R.acc R.ecAcc F x hx := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · refine PrepGadget.select_congr _ _ _ _ fun b => ?_
    have hφ : (fun g' => effT G R m 0 (G.compile C)
        (placeAt (V := Symp (G.compile^[0] (G.compile C)).Q F2) (F ∘ toSelE) (.inl L) b)
        ⟨L, .inl g'⟩) = fun g' => F (attE G C m R.sel ⟨L, .inl g'⟩ hx b) :=
      funext fun g' => effT_placeAt_toSelE F b (x := ⟨L, .inl g'⟩) hx
    change (∀ h, SlotAcc R.acc ⟨L, h⟩ fun g' => effT G R m 0 (G.compile C)
        (placeAt (V := Symp (G.compile^[0] (G.compile C)).Q F2) (F ∘ toSelE) (.inl L) b)
        ⟨L, .inl g'⟩) ↔ _
    simp only [hφ]
    exact ⟨fun h => h hx, fun h _ => h⟩
  · refine PrepGadget.select_congr _ _ _ _ fun b => ?_
    have hφ : (fun a : {e // R.sel e} => effT G R m 0 (G.compile C)
        (placeAt (V := Symp (G.compile^[0] (G.compile C)).Q F2) (F ∘ toSelE) (.inr ⟨L, j⟩) b)
        ⟨L, .inr (j, a.val)⟩) = fun a => F (attE G C m R.sel ⟨L, .inr (j, a.val)⟩ a.property b) :=
      funext fun a => effT_placeAt_toSelE F b (x := ⟨L, .inr (j, a.val)⟩) a.property
    change ECSlotAcc R.ecAcc L j (fun a => effT G R m 0 (G.compile C)
        (placeAt (V := Symp (G.compile^[0] (G.compile C)).Q F2) (F ∘ toSelE) (.inr ⟨L, j⟩) b)
        ⟨L, .inr (j, a.val)⟩) ↔ _
    simp only [hφ]

/-- **The effective fault of the level `1` model is that of `selModelE`.** -/
theorem effT_one_toSelE (F : G.SelLocE C m R.sel → Symp (G.EncQ C) F2) :
    effT G R m 1 C (F ∘ toSelE) = effFaultE R.acc R.ecAcc F := by
  funext (x : G.EncLoc C)
  change F (toSelE (liftLoc (⟨(x, Fin.elim0), trivial⟩ : G.SLoc R m 0 (G.compile C)) _ _)) = _
  by_cases hx : IsSelSlot G C R.sel x
  · simp only [toSelE, encOne, liftLoc_fst, effFaultE, hx, ↓reduceDIte]
    congr
    change Fin.cons (α := fun _ => Fin (m + 1))
      (if IsSelSlot G C R.sel x then _ else 0) Fin.elim0 0 = _
    simp only [hx, ↓reduceIte, Fin.cons_zero]
    exact useAt_toSelE F hx
  · simp only [toSelE, encOne, liftLoc_fst, effFaultE, hx, ↓reduceDIte]

theorem selProjE_toSelE (y : G.SLoc R m 1 C) : G.selProjE C m R.sel (toSelE y) = y.val.1 := by
  simp only [toSelE]
  split_ifs with h
  · exact selProjE_attE _ _ _
  · rfl

variable [Fintype Out] [DecidableEq Out]

/-- A realization of `selModelE` is a realization of the level `1` model with the same outcome
distribution. -/
theorem exists_selLevel_one_real {Φ : Finset (G.SelLocE C m R.sel)}
    (r : (G.selModelE C m R.sel R.acc R.ecAcc).Real Φ) :
    ∃ r' : (selLevel G R m 1 C).Real (Φ.map (selLevelOneEquiv G R m C).symm.toEmbedding),
      (selLevel G R m 1 C).out r' = (G.selModelE C m R.sel R.acc R.ecAcc).out r := by
  refine ⟨⟨r.val ∘ toSelE, fun y hy => r.property.1 _ fun h => hy ?_, fun y => ?_⟩, ?_⟩
  · exact mem_map.2 ⟨_, h, ofSelE_toSelE y⟩
  · have := r.property.2 (toSelE y)
    rwa [selOpE, selProjE_toSelE] at this
  · change (G.compile C).out (effT G R m 1 C (r.val ∘ toSelE)) = _
    rw [effT_one_toSelE]
    rfl

/-- A realization of the level `1` model is a realization of `selModelE` with the same outcome
distribution. -/
theorem exists_selModelE_real {Φ : Finset (G.SLoc R m 1 C)} (r : (selLevel G R m 1 C).Real Φ) :
    ∃ r' : (G.selModelE C m R.sel R.acc R.ecAcc).Real
        (Φ.map (selLevelOneEquiv G R m C).toEmbedding),
      (G.selModelE C m R.sel R.acc R.ecAcc).out r' = (selLevel G R m 1 C).out r := by
  refine ⟨⟨r.val ∘ ofSelE, fun x hx => r.property.1 _ fun h => hx ?_, fun x => ?_⟩, ?_⟩
  · exact mem_map.2 ⟨_, h, toSelE_ofSelE x⟩
  · have h2 : G.selProjE C m R.sel x = (ofSelE x).val.1 := by
      rw [← selProjE_toSelE, toSelE_ofSelE]
    change _ ⊆ (G.encOp C (G.selProjE C m R.sel x)).support
    rw [h2]
    exact r.property.2 (ofSelE x)
  · change (G.compile C).out (effFaultE R.acc R.ecAcc (r.val ∘ ofSelE)) =
      (G.compile C).out (effT G R m 1 C r.val)
    rw [← effT_one_toSelE]
    congr 2
    funext y
    exact congrArg r.val (ofSelE_toSelE y)

end One

namespace NoisyCircuit

variable {Loc₁ Loc₀ O : Type*} [Fintype O] [DecidableEq Loc₁] [DecidableEq Loc₀] [Finite Loc₁]
  {N₁ : NoisyCircuit Loc₁ O} {N₀ : NoisyCircuit Loc₀ O}

/-- **Isomorphic noisy circuits reduce to each other at the same rate**: if an equivalence of
the locations carries every realization of `N₁` to a realization of `N₀` with the same outcome
distribution, adversarial noise of rate `q` on `N₁` is simulated by noise of rate `q` on
`N₀`. -/
theorem levelReduces_of_equiv (I : Type*) [Fintype I] (e : Loc₁ ≃ Loc₀)
    (h : ∀ {Φ : Finset Loc₁} (r : N₁.Real Φ),
      ∃ r' : N₀.Real (Φ.map e.toEmbedding), N₀.out r' = N₁.out r) (q : ℝ) :
    LevelReduces I N₁ N₀ q q := by
  let R : LevelReduction N₁ N₀ :=
    { bad := fun Φ => Φ.map e.toEmbedding
      malignant := fun L => {{e.symm L}}
      sim := h
      exists_disjoint_witness := fun Φ => ⟨fun L => {e.symm L}, fun L hL => ⟨mem_singleton_self _,
        singleton_subset_iff.2 (by
          obtain ⟨x, hx, rfl⟩ := mem_map.1 hL
          simpa using hx)⟩, fun L _ L' _ hne => disjoint_singleton.2 fun h' => hne (by
            simpa using congrArg e h')⟩ }
  exact R.levelReduces fun L => by simp [LevelReduction.enumerator, R]

end NoisyCircuit

section One

variable {C : Circ Out} [Fintype Out] [DecidableEq Out] (I : Type*) [Fintype I]

/-- **The level `1` model reduces to `selModelE` at the same rate** (they are isomorphic). -/
theorem levelReduces_selLevel_one_selModelE (q : ℝ) :
    LevelReduces I (selLevel G R m 1 C) (G.selModelE C m R.sel R.acc R.ecAcc) q q :=
  NoisyCircuit.levelReduces_of_equiv I (selLevelOneEquiv G R m C) exists_selModelE_real q

/-- **`selModelE` reduces to the level `1` model at the same rate** (they are isomorphic). -/
theorem levelReduces_selModelE_selLevel_one (q : ℝ) :
    LevelReduces I (G.selModelE C m R.sel R.acc R.ecAcc) (selLevel G R m 1 C) q q :=
  NoisyCircuit.levelReduces_of_equiv I (selLevelOneEquiv G R m C).symm
    exists_selLevel_one_real q

end One

end Gadgets

end FTQCLean.Tower

end
