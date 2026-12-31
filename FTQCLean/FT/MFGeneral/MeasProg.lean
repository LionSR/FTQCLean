/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.Agree
/-!
# Programs with measurements and their translation without measurement (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291). A gadget of Chapters 10 to 13 measures qubits, and
applies Pauli gates that depend on the outcomes. Here such a gadget is a list of locations
(`MLoc`): Clifford gates, preparations, measurements of single qubits, Pauli gates that are
functions of the earlier outcomes and of some parameter bits, and powers of the phase gate
controlled by a parameter bit. `MRun` describes its runs with a given number of faults.

The translation `Prog.compile` has one processor for each location. A measurement becomes the
copies of the qubit onto the bits of all processors followed by `n` rounds of majority votes; a
Pauli gate controlled by the outcomes becomes a Pauli gate controlled by the bits of the
processor of the location.

## Main definitions

* `MLoc A Bc`: the locations of a program with measurements on the qubits `A` with the
  parameter bits `Bc`; `MLoc.Ideal`, `MStep`, `MRun`: its runs.
* `GWire A Bc O L`: the wires of the translation of a program with at most `L` locations, with
  one more processor for every element of `O`.
* `Prog.compile`, `Prog.compileP`: the translation of a location and of a program.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definitions 10.10, 10.11.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

/-- **The locations of a program with measurements** (Gottesman, Sections 10.2, 12.2, 13.3) on
the qubits `A`, with the parameter bits `Bc`. -/
inductive MLoc (A Bc : Type)
  /-- The qubit `a` waits. -/
  | idle (a : A)
  /-- The `CNOT` from the qubit `a` to the qubit `b`. -/
  | cnot (a b : A)
  /-- The Hadamard gate on the qubit `a`. -/
  | had (a : A)
  /-- The preparation of the qubit `a` in `|0⟩`. -/
  | prep0 (a : A)
  /-- The preparation of the qubit `a` in the magic state `T|+⟩`. -/
  | prepT (a : A)
  /-- The power `S^j` of the phase gate on the qubit `a`. -/
  | phase (a : A) (j : ZMod 4)
  /-- The power `S^j` of the phase gate on the qubit `a` if the parameter `c` is `1`. -/
  | cphase (c : Bc) (a : A) (j : ZMod 4)
  /-- The measurement of the qubit `a` in the computational basis. -/
  | meas (a : A)
  /-- The Pauli `X^f Z^g` on the qubit `a`, for functions `f`, `g` of the earlier outcomes and
  of the parameters. -/
  | pauli (a : A) (f g : (ℕ → F2) → (Bc → F2) → F2)

namespace MLoc

variable {A Bc : Type}

/-- The qubits of a location. -/
def wires [DecidableEq A] : MLoc A Bc → Finset A
  | idle a => {a}
  | cnot a b => {a, b}
  | had a => {a}
  | prep0 a => {a}
  | prepT a => {a}
  | phase a _ => {a}
  | cphase _ a _ => {a}
  | meas a => {a}
  | pauli a _ _ => {a}

/-- The location is a measurement. -/
def isMeas : MLoc A Bc → Bool
  | meas _ => true
  | _ => false

/-- The operator `|ψ⟩⟨x|` on a qubit. -/
def ketbra (ψ : F2 → ℂ) (x : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun y y' => if y' = x then ψ y else 0

/-- The amplitudes of the magic state `T|+⟩`. -/
noncomputable def tAmp (y : F2) : ℂ :=
  (if y = 1 then Complex.exp (↑(Real.pi / 4) * Complex.I) else 1) / ((√2 : ℝ) : ℂ)

variable [Fintype A] [DecidableEq A]

/-- **The location `l` of a program without fault**: with the outcomes `r` of the earlier
measurements and the parameters `θ`, the outcomes after the location are `r'` and the operator
on the qubits is `B`. -/
def Ideal (θ : Bc → F2) (l : ℕ) (r r' : ℕ → F2) (B : Matrix (A → F2) (A → F2) ℂ) :
    MLoc A Bc → Prop
  | idle _ => r' = r ∧ B = 1
  | cnot a b => r' = r ∧ B = DepthOne.permM (cnotMap a b)
  | had a => r' = r ∧ B = on1 a hadM
  | prep0 a => r' = r ∧ ∃ x, B = on1 a (ketbra (fun y => if y = 0 then 1 else 0) x)
  | prepT a => r' = r ∧ ∃ x, B = on1 a (ketbra tAmp x)
  | phase a j => r' = r ∧ B = on1 a (phaseM j)
  | cphase c a j => r' = r ∧ B = on1 a (phaseM (if θ c = 1 then j else 0))
  | meas a => ∃ b, r' = Function.update r l b ∧ B = on1 a (Matrix.single b b 1)
  | pauli a f g => r' = r ∧ B = on1 a (pauli1 (f r θ) (g r θ))

end MLoc

/-- **The wires held by the same registers as the wires `S`**, where `p` gives the register of each
wire. For `p = id` these are the wires `S`. -/
def spread {A C : Type} [Fintype A] [DecidableEq C] (p : A → C) (S : Finset A) : Finset A :=
  univ.filter fun v => ∃ a ∈ S, p a = p v

theorem mem_spread {A C : Type} [Fintype A] [DecidableEq C] {p : A → C} {S : Finset A} {v : A} :
    v ∈ spread p S ↔ ∃ a ∈ S, p a = p v := by
  rw [spread, mem_filter, and_iff_right (mem_univ v)]

/-- With one wire in each register, the wires held by the registers of `S` are `S`. -/
theorem spread_id {A : Type} [Fintype A] [DecidableEq A] (S : Finset A) : spread id S = S := by
  ext v
  simp [mem_spread]

theorem subset_spread {A C : Type} [Fintype A] [DecidableEq C] (p : A → C) (S : Finset A) :
    S ⊆ spread p S := fun v hv => mem_spread.2 ⟨v, hv, rfl⟩

theorem spread_mono {A C : Type} [Fintype A] [DecidableEq C] (p : A → C) {S T : Finset A}
    (h : S ⊆ T) : spread p S ⊆ spread p T := fun v hv => by
  obtain ⟨a, ha, h'⟩ := mem_spread.1 hv
  exact mem_spread.2 ⟨a, h ha, h'⟩

/-- **The location `l` of a program with at most one fault**, on wires held by registers, where `p`
gives the register of each wire: a faulty location applies an arbitrary operator to the registers
of its wires, a faulty measurement has an arbitrary outcome. For `p = id` the wires are qubits
with independent faults. -/
inductive MStep {A Bc C : Type} [Fintype A] [DecidableEq A] [DecidableEq C] (p : A → C)
    (θ : Bc → F2) (l : ℕ) (k : MLoc A Bc) :
    ℕ → (ℕ → F2) → (ℕ → F2) → Matrix (A → F2) (A → F2) ℂ → Prop
  /-- A location without fault. -/
  | ok {r r' : ℕ → F2} {B : Matrix (A → F2) (A → F2) ℂ} (h : k.Ideal θ l r r' B) :
      MStep p θ l k 0 r r' B
  /-- A faulty location. -/
  | fault {r r' : ℕ → F2} {B : Matrix (A → F2) (A → F2) ℂ}
      (hB : Matrix.IsSupportedOn (X := fun _ : A => F2) B (spread p k.wires))
      (hr : r' = r ∨ k.isMeas = true ∧ ∃ b, r' = Function.update r l b) : MStep p θ l k 1 r r' B

/-- A step changes the outcome of its own location only. -/
theorem MStep.agree {A Bc C : Type} [Fintype A] [DecidableEq A] [DecidableEq C] {p : A → C}
    {θ : Bc → F2} {l : ℕ} {k : MLoc A Bc} {s : ℕ} {r r' : ℕ → F2}
    {B : Matrix (A → F2) (A → F2) ℂ} (h : MStep p θ l k s r r' B) {i : ℕ} (hi : i ≠ l) :
    r' i = r i := by
  have h1 : ∀ b, Function.update r l b i = r i := fun b => Function.update_of_ne hi _ _
  cases h with
  | ok h =>
    cases k <;> simp only [MLoc.Ideal] at h
    case meas a =>
      obtain ⟨b, rfl, -⟩ := h
      exact h1 b
    all_goals rw [h.1]
  | fault _ hr =>
    rcases hr with rfl | ⟨-, b, rfl⟩
    · rfl
    · exact h1 b

/-- **A run of a program with measurements** (Gottesman, Definitions 10.10, 10.11) on wires held by
registers, where `p` gives the register of each wire: the
locations are numbered from `l`; the run has `s` faults, starts with the outcomes `r`, ends with
the outcomes `r'`, and applies the operator `B` to the qubits. -/
inductive MRun {A Bc C : Type} [Fintype A] [DecidableEq A] [DecidableEq C] (p : A → C)
    (θ : Bc → F2) :
    ℕ → List (MLoc A Bc) → ℕ → (ℕ → F2) → (ℕ → F2) → Matrix (A → F2) (A → F2) ℂ → Prop
  /-- The run of no location. -/
  | nil (l : ℕ) (r : ℕ → F2) : MRun p θ l [] 0 r r 1
  /-- A location followed by a run. -/
  | cons {l : ℕ} {k : MLoc A Bc} {L : List (MLoc A Bc)} {s₁ s₂ : ℕ} {r r₁ r' : ℕ → F2}
      {B₁ B₂ : Matrix (A → F2) (A → F2) ℂ} (h : MStep p θ l k s₁ r r₁ B₁)
      (hr : MRun p θ (l + 1) L s₂ r₁ r' B₂) : MRun p θ l (k :: L) (s₁ + s₂) r r' (B₂ * B₁)

/-- **The wires of the translation of a program** with at most `L` locations on the qubits `A`,
with parameter bits `Bc`: the processors are `Fin L ⊕ O`. -/
inductive GWire (A Bc O : Type) (L : ℕ)
  /-- A qubit of the program. -/
  | q (a : A)
  /-- The bit of the processor `p` for the outcome of the location `l`. -/
  | o (l : Fin L) (p : Fin L ⊕ O)
  /-- The bit on which the first processor receives a bit of the second. -/
  | v (x : (Fin L ⊕ O) × (Fin L ⊕ O))
  /-- The copy of the parameter `b` for the processor of the location `m`. -/
  | c (b : Bc) (m : Fin L)

namespace Prog

variable {A Bc O V : Type} {L : ℕ} (w : GWire A Bc O L ↪ V)

/-- The qubits of the program among the wires. -/
def qw : A ↪ V where
  toFun a := w (.q a)
  inj' a b h := by simpa using w.injective h

/-- **The bits of the votes on the outcome of the location `l`.** -/
def votes (l : Fin L) : WRun.VoteWires (Fin L ⊕ O) (qw w) where
  o := ⟨fun p => w (.o l p), fun p p' h => by simpa using w.injective h⟩
  v := ⟨fun x => w (.v x), fun x x' h => by simpa using w.injective h⟩
  ne p x h := by simpa using w.injective h
  qo a p h := by simpa using w.injective h
  qv a x h := by simpa using w.injective h

/-- The outcomes of the measurements `i` before `l` (those with `μ i`), read from the bits of
the processor `p`. -/
def view (μ : ℕ → Bool) (p : Fin L ⊕ O) (l : ℕ) (σ : V → F2) (i : ℕ) : F2 :=
  if h : i < L then if i < l ∧ μ i = true then σ (w (.o ⟨i, h⟩ p)) else 0 else 0

/-- The parameters read from the copies of the processor of the location `m`. -/
def par (m : Fin L) (σ : V → F2) (b : Bc) : F2 :=
  σ (w (.c b m))

variable [DecidableEq V] [Fintype Bc]

/-- The bits read by the processor of the location `l`: its bits for the outcomes of the
earlier measurements, and its copies of the parameters. -/
def reads (μ : ℕ → Bool) (l : Fin L) : Finset V :=
  (univ.filter fun i : Fin L => i.val < l.val ∧ μ i = true).image (fun i => w (.o i (.inl l))) ∪
    univ.image fun b => w (.c b l)

variable [Fintype O]

/-- **The translation of a location** (Gottesman, Section 15.3.1) with `n` rounds of votes: a
measurement becomes the reset of the bits of the processors for its outcome, the copies of the
qubit onto them, and the votes; a Pauli gate is controlled by the bits of the processor of the
location. The measurements of the program are the locations `i` with `μ i`. -/
noncomputable def compile (μ : ℕ → Bool) (n : ℕ) (l : Fin L) : MLoc A Bc → List (WLoc V)
  | .idle a => [WLoc.idle {w (.q a)}]
  | .cnot a b => [WLoc.cnot (w (.q a)) (w (.q b))]
  | .had a => [WLoc.had (w (.q a))]
  | .prep0 a => [MFGad.prep0 (w (.q a))]
  | .prepT a => [MFGad.prepT (w (.q a))]
  | .phase a j => [WLoc.cphase none (w (.q a)) j]
  | .cphase c a j => [WLoc.cphase (some (w (.c c l))) (w (.q a)) j]
  | .meas a => (univ : Finset (Fin L ⊕ O)).toList.map (fun p => WLoc.reset (w (.o l p))) ++
      ((univ : Finset (Fin L ⊕ O)).toList.map (fun p => WLoc.copy (w (.q a)) (w (.o l p))) ++
        (votes w l).rounds n)
  | .pauli a f g => [WLoc.cpauli (reads w μ l) (w (.q a))
      (fun s => f (view w μ (.inl l) l s.val) (par w l s.val))
      fun s => g (view w μ (.inl l) l s.val) (par w l s.val)]

/-- **The translation of a program** whose first location has the number `l` and whose
measurements are the locations `i` with `μ i`. -/
noncomputable def compileP (μ : ℕ → Bool) (n : ℕ) : ℕ → List (MLoc A Bc) → List (WLoc V)
  | _, [] => []
  | l, k :: ks => (if h : l < L then compile w μ n ⟨l, h⟩ k else []) ++
      compileP μ n (l + 1) ks

end Prog

end HilbertMB
