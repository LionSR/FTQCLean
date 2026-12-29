/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/


import FTQCLean.Machine.Transport.RailExposure

/-!
# Controlled fields on the physical moving register

An arbitrary controlled diagonal field acts on every active and
parked atom at each rigid flight slot. The exact round is recast
as a certified device with only differential dephasing billed.
No smoothness is needed for this identity. Smoothness is one
sufficient condition for its budget.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve)
open PersistentEnv (Joint envBlock envBlockLM)
open scoped MatrixOrder Kronecker ComplexOrder

namespace AtomArray.Transport.Rail

noncomputable section

open Cat Cat.Contacts Cat.Cells
open Cat.Timeline (Tag label charges shot)
open Cat.Perturbations (Raw read)

variable {Q P M E : Type} [Fintype M] [DecidableEq M] [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] [Fintype Q] [DecidableEq Q]
  {s k : ℕ}

set_option synthInstance.maxSize 2048

namespace Cycle

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def exposure (θ : E → A ⊕ B → ℝ) : Cycle A B → Joint (A ⊕ B) E
  | .flight => FieldBath.field θ
  | .wait => 1 ⊗ₖ 1
  | .pulse m => zeroOp m ⊗ₖ 1

def billed (ε : ℝ) : Cycle A B → ℝ
  | .flight => ε
  | _ => 0

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem billed_le (x : Cycle A B) {ε : ℝ} (he : 0 ≤ ε) : x.billed ε ≤ ε := by
  cases x <;> simp [billed, he]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem billed_nonneg (x : Cycle A B) {ε : ℝ} (he : 0 ≤ ε) : 0 ≤ x.billed ε := by
  cases x <;> simp [billed, he]

end Cycle

namespace Stencil

local notation "R" => Stack.Atoms Q P s M

variable (S : Stencil M (s + 3) k) (t : Fin (s + 3))

def cost (θ : E → R → ℝ) : Cycle (Q ⊕ W P s) (M × Stock Q P s) → E → Q ⊕ W P s → ℝ
  | .flight => fun e => S.defect t (θ e)
  | _ => 0

omit [Fintype E] [Fintype Q] [Fintype P] [DecidableEq E] [DecidableEq Q] [DecidableEq P]
  [DecidableEq M] in
theorem cost_le (θ : E → R → ℝ) {x : Cycle (Q ⊕ W P s) (M × Stock Q P s)}
    {ε : ℝ} (h : x = .flight → ∀ i a, ‖S.defect t (θ i) a‖ ≤ ε) (i : E) (a : Q ⊕ W P s) :
    ‖S.cost t θ x i a‖ ≤ x.billed ε := by
  cases x with
  | flight => exact h rfl i a
  | wait | pulse => simp [cost, Cycle.billed]

theorem exposure (θ : E → R → ℝ) (x : Cycle (Q ⊕ W P s) (M × Stock Q P s)) :
    FieldBath.field (FieldBath.primary (M × Stock Q P s) (S.cost t θ x)) *
      (S.response t θ).op x = x.exposure θ := by
  have hz : FieldBath.primary (M × Stock Q P s) (0 : E → Q ⊕ W P s → ℝ) = 0 := by
    funext _ b
    cases b <;> rfl
  cases x with
  | flight => exact (S.factor_field t θ).symm
  | wait | pulse =>
    simp [cost, hz, FieldBath.field_zero, Collective.Response.op, Cycle.exposure]

end Stencil

namespace Exposure

variable {J K V : Type} {nx nz : ℕ}
  [Fintype J] [Fintype K] [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq V]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)} {v₀ : V} {t : Fin (s + 3)}
  (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))
  (S : Stencil M (s + 3) k)

local notation "A" => Register J K Q V s
local notation "B" => M × Stock Q (Tips J K V) s
local notation "R" => Stack.Atoms Q (Tips J K V) s M
local notation "I" => Tag J K Q V s

variable {L : List (Quantum.Op (Stack.Atoms Q (Tips J K V) s M))}
  (P : Noise L (cell (Stack.SupplyOf Q (Tips J K V) s S.word) D v₀ t) E)
  (x : Fin L.length → Cycle (Register J K Q V s) (M × Stock Q (Tips J K V) s))
  (θ : ℕ → E → Stack.Atoms Q (Tips J K V) s M → ℝ)
  {w : Fin L.length → ℝ} {ε : ℝ} (hw : ∀ i, 0 ≤ w i)
  (hb : ∀ i l, P.w i l ≤ w i) (he : 0 ≤ ε)
  (hd : ∀ i, x i = .flight → ∀ e a, ‖S.defect t (θ i e) a‖ ≤ ε)

abbrev billRate (s nx nz : ℕ) (ε : ℝ) := (max (s + 2) (1 + nx + nz) : ℕ) * ε

include hw hb he hd in
def add : Noise L (cell (Stack.SupplyOf Q (Tips J K V) s S.word) D v₀ t) E where
  w i _ := w i + billRate s nx nz ((x i).billed ε)
  act i :=
    (P.act i).combine (collect D v₀ t cx cz _ ((x i).billed_nonneg he)
      (S.cost_le t (θ i) (hd i)))
      (add_nonneg (hw i) (mul_nonneg (Nat.cast_nonneg _) ((x i).billed_nonneg he)))
      (fun l => add_le_add_left (hb i l) _)

include hw hb he hd in
theorem add_actual :
    (add cx cz S P x θ hw hb he hd).applyTo
      (fun i => (S.response t (θ i)).op (x i)) (fun _ => .actual) =
    P.applyTo (fun i => (x i).exposure (θ i)) (fun _ => .actual) := by
  unfold Noise.applyTo
  refine congrArg evolve (funext fun i => ?_)
  simp only [add]
  rw [PersistentEnv.Burst.combine_actual, actual, Matrix.mul_assoc, S.exposure]

end Exposure

variable {J K V : Type} {nx nz u : ℕ}
  [Fintype J] [Fintype K] [Fintype V] [DecidableEq J] [DecidableEq K] [DecidableEq V]
  {C : CSSCode Q} {D : Quantum.Design C J K V (s + 1)} {v₀ : V}
  {τ : Perm (Fin s)} {cx : Ports D.Aᵀ (Fin nx)} {cz : Ports D.Bᵀ (Fin nz)}
  {params : Params} {F : ℕ → ℕ} {Z : Finset Point}
  {r : Stack.Atoms Q (Tips J K V) s M → Stack.Atoms Q (Tips J K V) s M → Prop}
  {p : Stack.Atoms Q (Tips J K V) s M → Point}
  {S : Stencil M (s + 3) k}

local notation "A" => Register J K Q V s
local notation "B" => M × Stock Q (Tips J K V) s
local notation "R" => Stack.Atoms Q (Tips J K V) s M
local notation "I" => Tag J K Q V s
local notation "X" => Reading (W (Tips J K V) s) B
local notation "tLast" => Fin.last (s + 2)


/-- The actual errors and controlled phase integrals in a round.
The nominal program only fixes the types indexing the time slices.
Each return may depend on the measured primary word. -/
structure Exposure (S : Stencil M (s + 3) k)
    (L : Compiled (Stack.scheme Q (Tips J K V) s S.word) D τ cx cz params u F Z r p)
    (v₀ : V) (E : Type) [Fintype E] [DecidableEq E] where
  pre : ∀ t, Noise ((L.program 0 0).stage t)
    (cell (Stack.SupplyOf Q (Tips J K V) s S.word) D v₀ t) E
  post : Raw J K V s → Noise (L.program 0 0).back
    (cell (Stack.SupplyOf Q (Tips J K V) s S.word) D v₀ tLast) E
  same : ∀ y, (post y).w = (post 0).w
  outbound : Fin (s + 3) → ℕ → E → R → ℝ
  inbound : Raw J K V s → ℕ → E → R → ℝ

namespace Exposure

variable {L : Compiled (Stack.scheme Q (Tips J K V) s S.word) D τ cx cz params u F Z r p}
  (P : Exposure S L v₀ E)


def row : X → Joint Q E :=
  Rail.finish
    (evolve fun t => (P.pre t).applyTo
      (fun i => (L.cycle 0 0 (.inl ⟨t, i⟩)).exposure (P.outbound t i))
      (fun _ => .actual))
    (fun y => (P.post y).applyTo
      (fun i => (L.cycle 0 0 (.inr i)).exposure (P.inbound y i))
      (fun _ => .actual)) (Stack.fresh S.word)

def rate : (L.program 0 0).Slot → ℝ
  | (.inl ⟨t, i⟩, l) => (P.pre t).w i l
  | (.inr i, l) => (P.post 0).w i l

structure Bound (w : (L.program 0 0).Tick → ℝ) (ε : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  rates : ∀ i l, P.rate (i, l) ≤ w i
  positive : 0 ≤ ε
  before : ∀ t i, L.cycle 0 0 (.inl ⟨t, i⟩) = .flight →
    ∀ e a, ‖S.defect t (P.outbound t i e) a‖ ≤ ε
  after : ∀ y i, L.cycle 0 0 (.inr i) = .flight →
    ∀ e a, ‖S.defect tLast (P.inbound y i e) a‖ ≤ ε

variable {w : (L.program 0 0).Tick → ℝ} {ε : ℝ} (h : P.Bound w ε)

def device : Device (L.program 0 0) v₀ E where
  pre t := add cx cz S (P.pre t)
    (fun i => L.cycle 0 0 (.inl ⟨t, i⟩)) (P.outbound t)
    (fun i => h.nonneg (.inl ⟨t, i⟩))
    (fun i => h.rates (.inl ⟨t, i⟩)) h.positive (h.before t)
  post y := add cx cz S (P.post y)
    (fun i => L.cycle 0 0 (.inr i)) (P.inbound y)
    (fun i => h.nonneg (.inr i))
    (fun i l => by rw [P.same y]; exact h.rates (.inr i) l) h.positive (h.after y)
  same _ := by simp only [add]
  drive := L.collective 0 0
    (fun t i => S.response t (P.outbound t i))
    (fun y i => S.response tLast (P.inbound y i))

theorem price (i) (l) :
    (P.device h).rates (i, l) =
      w i + billRate s nx nz ((L.cycle 0 0 i).billed ε) := by
  rcases i with ⟨t,i⟩ | i <;> simp only [Device.rates, device, add]

theorem stage (t) :
    (P.device h).stage (fun _ => .actual) t =
    (P.pre t).applyTo (fun i => (L.cycle 0 0 (.inl ⟨t, i⟩)).exposure (P.outbound t i))
      (fun _ => .actual) :=
  add_actual cx cz S (P.pre t)
    (fun i => L.cycle 0 0 (.inl ⟨t, i⟩)) (P.outbound t)
    (fun i => h.nonneg (.inl ⟨t, i⟩))
    (fun i => h.rates (.inl ⟨t, i⟩)) h.positive (h.before t)

theorem returning (y) :
    (P.device h).after (fun _ => .actual) y =
    (P.post y).applyTo (fun i => (L.cycle 0 0 (.inr i)).exposure (P.inbound y i))
      (fun _ => .actual) :=
  add_actual cx cz S (P.post y)
    (fun i => L.cycle 0 0 (.inr i)) (P.inbound y)
    (fun i => h.nonneg (.inr i))
    (fun i l => by rw [P.same y]; exact h.rates (.inr i) l) h.positive (h.after y)

theorem device_row : (P.device h).row (fun _ => .actual) = P.row := by
  unfold Device.row Device.before row
  rw [funext (P.stage h), funext (P.returning h)]

theorem budget {η : ℝ} (hb : (∑ i, (w i + billRate s nx nz ((L.cycle 0 0 i).billed ε))) ≤ η) :
    (P.device h).Budget η :=
  fun l => le_trans (sum_le_sum fun i _ => (P.price h i l).le) hb

theorem fixed {d e j q : ℕ} {γ δ ι η : ℝ}
    (he : 0 < e) (hd : d ≤ e * q + 1) (hd' : 2 ≤ d)
    (hs : L.SizedFor (Transport.ticks e j) (e * q) d)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (ha : ∀ i, w i ≤ L.profile 0 0 (γ / 2 ^ q) δ ι i)
    (hw : (tickScale params e j s nx nz d (Fintype.card M) : ℝ) *
      (γ + billRate s nx nz ε * 2 ^ q) +
      localLimit params (Transport.ticks e j) d s nx nz (Fintype.card M) * δ +
        unitaryCount s nx nz (Fintype.card M) * ι ≤ η) :
    (P.device h).Budget η := by
  refine L.fixed_local_budget (P.device h) he hd hd' hs
    (γ := γ + billRate s nx nz ε * 2 ^ q) ?_ hδ ?_ hw
  · have hp := h.positive
    unfold billRate
    positivity
  intro i l
  rw [price]
  have hl : billRate s nx nz ((L.cycle 0 0 i).billed ε) ≤ billRate s nx nz ε :=
    mul_le_mul_of_nonneg_left (Cycle.billed_le _ h.positive) (Nat.cast_nonneg _)
  refine (add_le_add (ha i) hl).trans_eq ?_
  rw [Compiled.profile, Compiled.profile, add_div, mul_div_cancel_right₀ _
    (by positivity : (2 : ℝ) ^ q ≠ 0)]
  ring

section Memory

variable {T : ℕ} {η : ℝ} (P : Fin T → Exposure S L v₀ E)
  {w : Fin T → (L.program 0 0).Tick → ℝ} {ε : Fin T → ℝ}
  (h : ∀ t, (P t).Bound (w t) (ε t)) (ξ : E → ℂ)
  (hξ : star ξ ⬝ᵥ ξ = 1) (hη : 0 ≤ η) (hw : ∀ t, ((P t).device (h t)).Budget η)

/-- A physical branch uses all actual interactions and the unmodified
field on every atom. Both the fields and the interactions can change
with the round, slot and detector outcome. -/
def run (y : (Fin T → X) × E) :=
  PersistentEnv.exit ξ y.2 (evolve fun t => (P t).row (y.1 t))

theorem run_eq : Device.run (fun t => (P t).device (h t)) ξ = run P ξ := by
  funext y
  simp only [Device.run, device_row, run]

/-- The process entering the two trace-distance bounds has exactly
the physical Kraus operators, also before discarding the partner words. -/
theorem branch (y : (Fin T → X) × E) :
    (Device.process (fun t => (P t).device (h t)) ξ hξ L.staggered hη hw).branch
      (fun _ => .actual) y = run P ξ y := by
  rw [Device.branch]
  simp only [device_row, run]

end Memory

end Exposure

end

end AtomArray.Transport.Rail
