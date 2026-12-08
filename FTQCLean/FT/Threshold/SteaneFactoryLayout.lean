/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneSyndromeRounds

/-!
# Fixed wires and clocks for two-attempt Steane extraction

There are five seven-wire blocks. Each candidate has its own verifier. Data site `i`
has fixed CNOT connections to site `i` in each candidate. Classical feed-forward enables
exactly one of two successive coupling clocks. At the disabled clock all three surviving
blocks wait. Both verifiers end at clock 18. The unused candidate is measured in Z at
clock 22, retaining a Kraus index for the discarded block. The same wires can be
prepared afresh for each of the four sequential extractions.
-/

open Finset Matrix Steane713.Ancilla

namespace Steane713.Syndrome.Layout

inductive Block | data | candidate (bank : Bool) | verifier (bank : Bool)
  deriving DecidableEq, Fintype

abbrev Pin := Block × Wire

inductive Lane | data | candidate (bank : Bool)
  deriving DecidableEq, Fintype

def Lane.block : Lane → Block | .data => .data | .candidate b => .candidate b

private def factoryBlock (bank verifier : Bool) : Block :=
  if verifier then .verifier bank else .candidate bank

def factoryClock : Ancilla.Location → Nat
  | .encode _ (.prep _) => 0
  | .encode _ (.hadamardOrWait _) => 1
  | .encode _ (.cnotOrWait step _) => 2 + step.val
  | .check (.gate step) | .check (.wait step ..) => 11 + step.val
  | .check (.readOrWait ..) => 18

def factoryPins (bank : Bool) : Ancilla.Location → Finset Pin
  | .encode v l => l.sites.image (fun i => (factoryBlock bank v, i))
  | .check (.gate i) => {(.candidate bank, i), (.verifier bank, i)}
  | .check (.wait step other v) => {(factoryBlock bank v, step.succAbove other)}
  | .check (.readOrWait i v) => {(factoryBlock bank v, i)}

/-- Every live physical operation in an extraction, including a separate idle on each
endpoint of an inactive CNOT. Factory bank names are absolute even before selection. -/
inductive Site
  | factory (bank : Bool) (site : Ancilla.Location)
  | factoryWait (step : Fin 19) (i : Wire)
  | convert (lane : Lane) (i : Wire)
  | enabled (i : Wire)
  | enabledSpareWait (i : Wire)
  | disabledWait (lane : Lane) (i : Wire)
  | read (lane : Lane) (i : Wire)
  deriving DecidableEq, Fintype

def couplingClock (bank : Bool) : Nat := if bank then 21 else 20

def Site.clock (selected : Bool) : Site → Nat
  | .factory _ l => factoryClock l
  | .factoryWait k _ => k.val
  | .convert .. => 19
  | .enabled _ | .enabledSpareWait _ => couplingClock selected
  | .disabledWait .. => couplingClock (!selected)
  | .read .. => 22

def Site.pins (selected : Bool) : Site → Finset Pin
  | .factory b l => factoryPins b l
  | .factoryWait _ i => {(.data, i)}
  | .convert t i | .disabledWait t i | .read t i => {(t.block, i)}
  | .enabled i => {(.data, i), (.candidate selected, i)}
  | .enabledSpareWait i => {(.candidate (!selected), i)}

def Site.Error : Site → Type
  | .factory _ l => l.Error
  | .enabled _ => Matrix Cell Cell ℂ
  | _ => Matrix F2 F2 ℂ

def live (clock : Nat) : Finset Pin :=
  univ.filter fun p => (match p.1 with | .verifier _ => decide (clock ≤ 18) | _ => true) = true

/-- Equality of multisets checks coverage and exclusivity simultaneously. A repeated
endpoint or an omitted idle changes its multiplicity at the corresponding clock. -/
def occupied (bank : Bool) (clock : Nat) : Multiset Pin :=
  ∑ l : Site, if l.clock bank = clock then (l.pins bank).val else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
-- Kernel-check both control schedules over the 692 locations at each of the 23 clocks.
theorem clock_partition : ∀ b : Bool, ∀ k : Fin 23, occupied b k.val = (live k.val).val := by
  decide

set_option maxRecDepth 100000 in
theorem location_count : Fintype.card Site = 692 := by decide

set_option maxRecDepth 100000 in
theorem arity_count : ∀ b : Bool,
    (univ.filter (fun l : Site => (l.pins b).card = 1)).card = 635 ∧
    (univ.filter (fun l : Site => (l.pins b).card = 2)).card = 57 := by decide

/-- Undirected hardware edges. Within a factory block only the nine encoder edges are
needed. The other edges are same-index candidate-verifier and data-candidate pairs. -/
def adjacent (p q : Pin) : Bool :=
  match p.1, q.1 with
  | .candidate a, .candidate b | .verifier a, .verifier b =>
    a == b && (encoderGates.contains (p.2, q.2) || encoderGates.contains (q.2, p.2))
  | .candidate a, .verifier b | .verifier a, .candidate b => a == b && p.2 == q.2
  | .data, .candidate _ | .candidate _, .data => p.2 == q.2
  | _, _ => false

private def illegal (b : Bool) (l : Site) : Finset (Pin × Pin) :=
  ((l.pins b) ×ˢ (l.pins b)).filter fun e => e.1 ≠ e.2 ∧ adjacent e.1 e.2 = false

set_option maxRecDepth 100000 in
theorem hardware_edges (b : Bool) (l : Site) : l.clock b < 23 ∧
    ∀ p ∈ l.pins b, ∀ q ∈ l.pins b, p ≠ q → adjacent p q = true := by
  have cert : ∀ (s : Bool) (k : Site), k.clock s < 23 ∧ illegal s k = ∅ := by decide
  refine ⟨(cert b l).1, ?_⟩
  intro p hp q hq hn
  cases h : adjacent p q
  · have hm : (p,q) ∈ illegal b l := mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩, hn, h⟩
    simp [(cert b l).2] at hm
  · rfl

/-- The four half-rounds reuse the same 35 physical wires. -/
theorem gadget_size : Fintype.card Pin = 35 ∧ Fintype.card (Fin 4 × Site) = 2768 ∧
    4 * 23 = 92 := by rw [Fintype.card_prod (α := Fin 4), location_count]; decide

structure Record where
  verifier : Bool → Word
  raw : Word
  discarded : Word

/-- A total hardware control bit. The backup slot is enabled if the primary rejected,
even on the formally possible classical transcript on which both verifiers rejected. -/
def Record.port (r : Record) : Bool := !accepts (r.verifier false)
def Record.used (r : Record) : Word := r.verifier r.port
def Record.spare (r : Record) : Word := r.verifier (!r.port)

theorem Record.first_success (r : Record) (h : accepts r.used = true) :
    firstAccepted (r.verifier false) (r.verifier true) = some r.port := by
  cases hp : accepts (r.verifier false) <;> simp_all [firstAccepted, Record.port, Record.used]

theorem Record.both_reject (r : Record) (h : accepts r.used = false) :
    accepts r.spare = false := by
  cases hp : accepts (r.verifier false) <;> simp_all [Record.port, Record.used, Record.spare]

/-- Convert a local two-by-two matrix into the one-wire operator used by the syndrome API. -/
noncomputable def onWire (i : Wire) (F : Matrix F2 F2 ℂ) : Local i :=
  ⟨Qubit.onSite i F, by
    have eq : Function.update (fun _ : Wire => (1 : Matrix F2 F2 ℂ)) i F =
        fun j => if j ∈ ({i} : Finset Wire) then F else 1 := by
      funext j
      by_cases hj : j = i <;> simp [hj, Function.update_of_ne]
    rw [Qubit.onSite, eq]
    exact Matrix.isSupportedOn_piKron_ite {i} (fun _ => F)⟩

/-- Relative positions inside the resident circuit. Only one component carries a fault. -/
inductive Event
  | ideal
  | usedFault (site : FaultSite) (F : site.Error)
  | spareFactory (site : Ancilla.Location) (F : site.Error)
  | spareWire (i : Wire) (F : Matrix F2 F2 ℂ)

private noncomputable def laneFault (selected after : Bool) (t : Lane) (i : Wire)
    (F : Matrix F2 F2 ℂ) : Event :=
  let onActive (anc : Bool) := if after then Event.usedFault (.readout anc i) F
    else Event.usedFault (.conversion anc i) (onWire i F)
  match t with
  | .data => onActive false
  | .candidate bank => if bank = selected then onActive true else .spareWire i F

/-- At the disabled clock, waits occur before the enabled gate if the backup is selected
and after it if the primary is selected. The idle wires carry independent one-site faults. -/
noncomputable def Site.event (selected : Bool) : (l : Site) → l.Error → Event
  | .factory bank l, F =>
    if bank = selected then .usedFault (.factory l) F else .spareFactory l F
  | .factoryWait k i, F => .usedFault (.dataWait k i) (onWire i F)
  | .convert t i, F => laneFault selected false t i F
  | .enabled i, F => .usedFault (.coupling i) F
  | .enabledSpareWait i, F => .spareWire i F
  | .disabledWait t i, F => laneFault selected (!selected) t i F
  | .read t i, F => laneFault selected true t i F

end Steane713.Syndrome.Layout
