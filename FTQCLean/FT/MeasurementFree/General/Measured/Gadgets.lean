/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Measured.SimulationRuns
import FTQCLean.FT.MeasurementFree.General.Kit.EC
import FTQCLean.FT.MeasurementFree.General.BitLayer
import FTQCLean.FT.MeasurementFree.General.Kit.Tower
/-!
# Fault-tolerant gadgets with measurements (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291), replaces the measurements and the classical processing
of a fault-tolerant protocol by quantum circuits. The protocol of departure is a kit of gadgets
with measurements `MeasKit t`: a code for one qubit, and for every elementary location a program
of measurements, gates, and Pauli and phase gates that depend on the earlier outcomes, which
satisfies the GPP and the GCP with at most `t` faults, together with an EC program which
satisfies the ECRP and the ECCP (Definitions 10.10, 10.11, 10.17, 10.18, Chapters 12 and 13).
This file defines these kits and the gadgets without measurement made of them.

## Main definitions

* `MLoc.logSet`: the ideal logical operators of a location with a given outcome.
* `MeasKit t`: a fault-tolerant kit with measurements.
* `MeasKit.gadBody`, `MeasKit.ecL`: the gadgets without measurement.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11, 10.17, 10.18.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire WRun KitCode

namespace MLoc

variable {A Bc : Type}

/-- The two qubits of a `CNOT` differ. -/
def Ok : MLoc A Bc → Prop
  | cnot a b => a ≠ b
  | _ => True

/-- **The ideal logical operators of a location** with the parameters `θ`, whose outcome is `b`
if it is a measurement. -/
def logSet [Fintype A] [DecidableEq A] (k : MLoc A Bc) (θ : Bc → F2) (b : F2) :
    Set (Matrix (A → F2) (A → F2) ℂ) :=
  {K | ∃ r : ℕ → F2, k.Ideal θ 0 0 r K ∧ (k.isMeas = true → r 0 = b)}

end MLoc

/-- **A kit of fault-tolerant gadgets with measurements tolerating `t` faults** (Gottesman,
Section 15.3.1 with Chapters 12 and 13): a code of one qubit on the qubits `A` of a block, which
contain the ancillas of the gadgets, and programs of at most `L` locations with measurements
and classical processing.

The gadget `prog k` of a location `k` of a circuit on any logical qubits `B` satisfies the GPP
and the GCP (Definitions 10.10, 10.11) with at most `t` faults, that of the preparation of the
magic state `T|+⟩` without fault; its classical output is `out`. The EC gadget `ecP` satisfies
the ECRP and the ECCP (Definitions 10.17, 10.18). Qubits that wait do not spread errors. -/
structure MeasKit (t : ℕ) where
  /-- The qubits of a block: those of the code and the ancillas. -/
  A : Type
  /-- The syndrome register of a block. -/
  Rq : Type
  /-- A block has finitely many qubits. -/
  [finA : Fintype A]
  /-- The qubits of a block have decidable equality. -/
  [decA : DecidableEq A]
  /-- There are finitely many syndromes. -/
  [finRq : Fintype Rq]
  /-- The syndromes have decidable equality. -/
  [decRq : DecidableEq Rq]
  /-- The code of a qubit. -/
  code : BlockCode (A → F2) F2 Rq
  /-- The syndromes that the filter `r` accepts. -/
  pass : ℕ → Rq → Prop
  /-- The filters are decidable. -/
  [decPass : ∀ r x, Decidable (pass r x)]
  /-- The filters accept the syndromes `pass`. -/
  filt_eq : ∀ r, code.filt r = diagonal fun x => if pass r x then 1 else 0
  /-- A weaker filter accepts more syndromes. -/
  pass_mono : ∀ r r' x, r ≤ r' → pass r x → pass r' x
  /-- The number of processors and of copies of a bit. -/
  L : ℕ
  /-- The number of copies is odd. -/
  L_odd : Odd L
  /-- The faults are fewer than half of the copies. -/
  two_mul_lt : 2 * t < L
  /-- **Waiting qubits do not spread errors**: any operator on the same `s` qubits of several
  blocks maps encoded states with errors `r` to encodings of the same states with errors
  `r + s`. -/
  waits : ∀ {B : Type} [Fintype B] [DecidableEq B] (r : B → ℕ) (F : Finset A),
    (∀ b, r b + F.card ≤ t) → ∀ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) →
      ∀ M : Matrix (B × A → F2) (B × A → F2) ℂ,
        Matrix.IsSupportedOn (X := fun _ : B × A => F2) M (univ ×ˢ F) →
          M * encCol code ρ ∈ outs code pass (fun b => r b + F.card) {1}
  /-- The program of the gadget of a location on the logical qubits `B`, with the parameters
  `Bc`. -/
  prog : ∀ {B Bc : Type}, MLoc B Bc → List (MLoc (B × A) Bc)
  /-- A gadget has at most `L` locations. -/
  prog_length : ∀ {B Bc : Type} (k : MLoc B Bc), (prog k).length ≤ L
  /-- The locations of a gadget are well formed. -/
  prog_ok : ∀ {B Bc : Type} (k : MLoc B Bc), k.Ok → ∀ m ∈ prog k, m.Ok
  /-- Only the gadget of the preparation of a magic state prepares a magic state. -/
  prog_prepT : ∀ {B Bc : Type} (k : MLoc B Bc), (∀ b, k ≠ .prepT b) → ∀ a, .prepT a ∉ prog k
  /-- The gadget of the preparation of a magic state prepares at most one magic state. -/
  prog_unique : ∀ {B Bc : Type} (b : B) (i j : ℕ) (a a' : B × A),
    (prog (Bc := Bc) (.prepT b))[i]? = some (.prepT a) →
      (prog (Bc := Bc) (.prepT b))[j]? = some (.prepT a') → i = j
  /-- The gadget of a Pauli gate measures nothing. -/
  prog_pauli : ∀ {B Bc : Type} (b : B) (f g : (ℕ → F2) → (Bc → F2) → F2),
    ∀ m ∈ prog (.pauli b f g), m.isMeas = false
  /-- The logical outcome of a measurement gadget. -/
  out : (ℕ → F2) → F2
  /-- **GPP and GCP of the gadgets with measurements** (Gottesman, Definitions 10.10, 10.11). -/
  sim : ∀ {B Bc : Type} [Fintype B] [DecidableEq B] (k : MLoc B Bc), k.Ok → (∀ b, k ≠ .idle b) →
    k.wires = univ → ∀ (θ : Bc → F2) (r : B → ℕ) (s : ℕ), ((∃ b, k = .prepT b) → s = 0) →
      ∑ b, r b + s ≤ t → ∀ ρ : B → Rq, (∀ b, pass (r b) (ρ b)) →
        ∀ (r' : ℕ → F2) (M : Matrix (B × A → F2) (B × A → F2) ℂ), MRun id θ 0 (prog k) s 0 r' M →
          M * encCol code ρ ∈ outs code pass (fun _ => ∑ b, r b + s) (k.logSet θ (out r'))
  /-- The EC program. -/
  ecP : List (MLoc A Empty)
  /-- The EC program has at most `L` locations. -/
  ecP_length : ecP.length ≤ L
  /-- The locations of the EC program are well formed. -/
  ecP_ok : ∀ m ∈ ecP, m.Ok
  /-- The EC program prepares no magic state. -/
  ecP_prepT : ∀ a, .prepT a ∉ ecP
  /-- **ECRP and ECCP of the EC program** (Gottesman, Definitions 10.17, 10.18). -/
  ec_sim : ∀ (θ : Empty → F2) (s : ℕ), s ≤ t → ∀ (r' : ℕ → F2) (M : Matrix (A → F2) (A → F2) ℂ),
    MRun id θ 0 ecP s 0 r' M → ∀ ρ, M * enc1 code ρ ∈ outs1 code pass s Set.univ ∧
      ∀ r, r + s ≤ t → pass r ρ → M * enc1 code ρ ∈ outs1 code pass s {1}

attribute [instance] MeasKit.finA MeasKit.decA MeasKit.finRq MeasKit.decRq MeasKit.decPass

namespace MeasKit

/-- **The bits of a block** for programs with at most `L` locations: `L` copies of a bit, the
bits of the processors `Fin L ⊕ Fin L` for the outcomes of the locations, and the bits of the
votes. -/
abbrev Bt (L : ℕ) : Type :=
  Fin L ⊕ (Fin L × (Fin L ⊕ Fin L)) ⊕ ((Fin L ⊕ Fin L) × (Fin L ⊕ Fin L))

/-- The copies of the bit of a block. -/
abbrev cpB (L : ℕ) : Fin L ↪ Bt L := Function.Embedding.inl

variable {t : ℕ} (K : MeasKit t)

/-- The wires of a block. -/
abbrev X : Type := K.A ⊕ Bt K.L

/-- The syndromes of a block. -/
abbrev Rb : Type := K.Rq × (Bt K.L → F2)

/-- A block has finitely many wires. -/
instance : Fintype K.X := instFintypeSum _ _

/-- The wires of a block have decidable equality. -/
instance : DecidableEq K.X := instDecidableEqSum

/-- There are finitely many syndromes of a block. -/
instance : Fintype K.Rb := instFintypeProd _ _

/-- The syndromes of a block have decidable equality. -/
instance : DecidableEq K.Rb := instDecidableEqProd

/-- The number of copies is odd. -/
theorem odd_card : Odd (Fintype.card (Fin K.L)) := by
  rw [Fintype.card_fin]
  exact K.L_odd

/-- The faults are fewer than half of the copies. -/
theorem two_mul_lt_card : 2 * t < Fintype.card (Fin K.L) := by
  rw [Fintype.card_fin]
  exact K.two_mul_lt

variable {W : Type}

/-- **The wires of the program of a gadget** on the qubits of the blocks `qs`, with the copies of
the bits of the blocks `ps` as parameters and the bits of the block `w₀` for the outcomes. -/
def emb (qs ps : Finset W) (w₀ : W) :
    GWire ({w // w ∈ qs} × K.A) {w // w ∈ ps} (Fin K.L) K.L ↪ W × K.X where
  toFun
    | .q p => (p.1.val, .inl p.2)
    | .o l p => (w₀, .inr (.inr (.inl (l, p))))
    | .v x => (w₀, .inr (.inr (.inr x)))
    | .c b m => (b.val, .inr (.inl m))
  inj' x y h := by
    rcases x with ⟨b, a⟩ | ⟨l, p⟩ | x | ⟨b, m⟩ <;> rcases y with ⟨b', a'⟩ | ⟨l', p'⟩ | x' | ⟨b', m'⟩
    all_goals have h1 := congrArg Prod.fst h
    all_goals have h2 := congrArg Prod.snd h
    all_goals simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h1 h2
    · rw [Subtype.ext h1, h2]
    · rw [h2.1, h2.2]
    · rw [h2]
    · rw [Subtype.ext h1, h2]

/-- The qubits of the program are the qubits of its blocks. -/
theorem qw_emb (qs ps : Finset W) (w₀ : W) :
    Prog.qw (K.emb qs ps w₀) = qwB (A := K.A) (Bt K.L) qs :=
  rfl

/-- **The wires of the EC program** in a block. -/
def embE : GWire K.A Empty (Fin K.L) K.L ↪ K.X where
  toFun
    | .q a => .inl a
    | .o l p => .inr (.inr (.inl (l, p)))
    | .v x => .inr (.inr (.inr x))
    | .c b _ => b.elim
  inj' x y h := by
    rcases x with a | ⟨l, p⟩ | x | ⟨b, m⟩ <;> rcases y with a' | ⟨l', p'⟩ | x' | ⟨b', m'⟩
    all_goals first
      | exact b.elim
      | exact b'.elim
      | simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    · rw [h]
    · rw [h.1, h.2]
    · rw [h]

/-- The qubits of the EC program are the qubits of the block. -/
theorem qw_embE : Prog.qw K.embE = qwX K.A (Bt K.L) :=
  rfl

/-- The measurements of a program. -/
def meas {A Bc : Type} (P : List (MLoc A Bc)) (i : ℕ) : Bool :=
  (P[i]?.map MLoc.isMeas).getD false

/-- The measurements of a program. -/
theorem meas_eq {A Bc : Type} {P : List (MLoc A Bc)} {i : ℕ} {k : MLoc A Bc}
    (h : P[i]? = some k) : meas P (0 + i) = k.isMeas := by
  rw [Nat.zero_add, meas, h]
  rfl

variable [DecidableEq W]

/-- **The gadget of a location without measurement** (Gottesman, Section 15.3.1): the
translation of the program, with `t + 1` rounds of votes for every outcome. -/
noncomputable def runs (qs ps : Finset W) (w₀ : W) (k : MLoc {w // w ∈ qs} {w // w ∈ ps}) :
    List (WLoc (W × K.X)) :=
  Prog.compileP (K.emb qs ps w₀) (meas (K.prog k)) (t + 1) 0 (K.prog k)

/-- The wire `x` of every block. -/
def wx {Y : Type} (x : Y) : W ↪ W × Y := Function.Embedding.sectL W x

/-- The bits of the output processor `i` in the block `q` for the outcomes of a gadget. -/
def outBits (q : W) (i : Fin K.L) : Finset (W × K.X) :=
  univ.image fun j : Fin K.L => (q, .inr (.inr (.inl (j, .inr i))))

/-- The output bits differ from the copies of a bit. -/
theorem disjoint_outBits (q c : W) (i : Fin K.L) :
    Disjoint (K.outBits q i) {(c, (.inr (.inl i) : K.X))} := by
  refine disjoint_singleton_right.2 fun h => ?_
  obtain ⟨j, -, hj⟩ := mem_image.1 h
  exact Sum.inr_ne_inl (Sum.inr.inj (congrArg Prod.snd hj))

/-- **The outcome is added to a copy of a bit** (Gottesman, Section 15.3.1): the output processor
`i` computes the logical outcome of the measurement of the block `q` from its bits and adds it
to the copy `i` of the bit `c`. -/
noncomputable def write (q c : W) (k : MLoc {w // w ∈ ({q} : Finset W)} {w // w ∈ (∅ : Finset W)})
    (i : Fin K.L) : WLoc (W × K.X) :=
  WLoc.bgate (K.outBits q i ∪ {(c, .inr (.inl i))}) (addPerm (K.disjoint_outBits q c i)
    fun σ _ => K.out (Prog.view (K.emb {q} ∅ q) (meas (K.prog k)) (.inr i) (K.prog k).length σ))

open Classical in
/-- **The gadgets without measurement** (Gottesman, Section 15.3.1): waiting qubits and gates on
bits act transversally, the gates on the copies `i` of the bits; the other gadgets are
translations of the programs of the kit; the outcome of a measurement is added to the copies of
a bit by independent processors. -/
noncomputable def gadBody : WLoc W → List (WLoc (W × K.X))
  | .idle S => (univ : Finset K.A).toList.map fun a => (WLoc.idle S).map (wx (.inl a))
  | .hold S => (univ : Finset (Fin K.L)).toList.map fun i =>
      (WLoc.hold S).map (wx (.inr (.inl i)))
  | .reset c => (univ : Finset (Fin K.L)).toList.map fun i =>
      (WLoc.reset c).map (wx (.inr (.inl i)))
  | .bgate S g => (univ : Finset (Fin K.L)).toList.map fun i =>
      (WLoc.bgate S g).map (wx (.inr (.inl i)))
  | .cnot a b => K.runs {a, b} ∅ a (.cnot ⟨a, mem_insert_self _ _⟩
      ⟨b, mem_insert_of_mem (mem_singleton_self _)⟩)
  | .had a => K.runs {a} ∅ a (.had ⟨a, mem_singleton_self _⟩)
  | .prep S ζ => if h : ∃ a, WLoc.prep S ζ = MFGad.prepT a then
        K.runs {h.choose} ∅ h.choose (.prepT ⟨h.choose, mem_singleton_self _⟩)
      else if h : S.Nonempty then
        K.runs {h.choose} ∅ h.choose (.prep0 ⟨h.choose, mem_singleton_self _⟩)
      else []
  | .copy q c => K.runs {q} ∅ q (.meas ⟨q, mem_singleton_self _⟩) ++
      (univ : Finset (Fin K.L)).toList.map (K.write q c (.meas ⟨q, mem_singleton_self _⟩))
  | .cpauli S q a b => K.runs {q} S q (.pauli ⟨q, mem_singleton_self _⟩
      (fun _ θ => a (labOf S fun w => if h : w ∈ S then θ ⟨w, h⟩ else 0))
      fun _ θ => b (labOf S fun w => if h : w ∈ S then θ ⟨w, h⟩ else 0))
  | .cphase none q j => K.runs {q} ∅ q (.phase ⟨q, mem_singleton_self _⟩ j)
  | .cphase (some c) q j => K.runs {q} {c} q
      (.cphase ⟨c, mem_singleton_self _⟩ ⟨q, mem_singleton_self _⟩ j)

/-- **The votes of the copies of a bit.** -/
def votesE : VoteWires (Fin K.L) (qwE K.X) where
  o := ⟨fun i => .inr (.inl i), fun i i' h => by simpa using h⟩
  v := ⟨fun x => .inr (.inr (.inr (.inl x.1, .inl x.2))), fun x x' h => by
    simpa [Prod.ext_iff] using h⟩
  ne i x h := Sum.inl_ne_inr (Sum.inr.inj h)
  qo a := a.elim
  qv a := a.elim

/-- **The EC gadgets without measurement** (Gottesman, Section 15.3.1): the translation of the EC
program for a qubit, `t + 1` rounds of votes of the copies for a bit. -/
noncomputable def ecL (b : Bool) : List (WLoc K.X) :=
  if b then K.votesE.rounds (t + 1)
  else Prog.compileP K.embE (meas K.ecP) (t + 1) 0 K.ecP

end MeasKit

end HilbertMB
