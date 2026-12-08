/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneFactoryLayout

/-!
# Raw branches of first-success factory consumption

The data and the two surviving candidates keep their wire addresses throughout the
coupling slots. A computational-basis measurement of the unused candidate refines the
partial trace into its actual Kraus branches. This keeps the amplitude of a faulty,
possibly rejected, unused attempt.
-/

open Matrix Finset Steane713.Ancilla
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.Layout

abbrev Banks := Bool → Word
abbrev ThreeKet := Word → Banks → ℂ

/-- Insert a data-candidate joint ket at the indicated bank, preserving the other bank. -/
def place (b : Bool) (u : JointKet) (v : Ket) : ThreeKet := fun x s =>
  u (config x (s b)) * v (s (!b))

private def address (x y : Word) : Registers := fun j => if j.1 then y j.2 else x j.2

/-- Apply a matrix to the data and a fixed resident bank in the three-block coordinates. -/
noncomputable def liftPair (b : Bool) (U : Matrix Registers Registers ℂ) (v : ThreeKet) :
    ThreeKet := fun x s => ∑ t : Registers, U (address x (s b)) t *
      v (fun i => t (false, i)) (Function.update s b (fun i => t (true, i)))

/-- The two-bank wiring realizes the ordinary data-candidate matrix on either fixed
edge family. Neither the data nor the unused bank is permuted. -/
theorem fixed_pair (b : Bool) (U : Matrix Registers Registers ℂ) (d v w : Ket) :
    liftPair b U (place b (cells (tensorBlock d v)) w) =
      place b (cells (U *ᵥ tensorBlock d v)) w := by
  funext x s
  have h : (!b) ≠ b := by cases b <;> decide
  simp only [liftPair, place, cells, config, Function.update_self,
    Function.update_of_ne h, tensorBlock, Bool.false_eq_true, ↓reduceIte,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  exact (mul_assoc (U (address x (s b)) t) _ (w (s (!b)))).symm

/-- Raw branch on the original data wires, contracting the chosen candidate in its
syndrome basis and the unused candidate at its own Z record. -/
noncomputable def observe (a : Axis) (b : Bool) (m junk : Word) (w : ThreeKet) : Ket :=
  ∑ y : Word, bra a m y • fun x => w x (Function.update (fun _ => junk) b y)

theorem observe_place (a : Axis) (b : Bool) (m junk : Word) (u : JointKet) (v : Ket) :
    observe a b m junk (place b u v) = v junk • measure a m u := by
  funext x
  have h : (!b) ≠ b := by cases b <;> decide
  simp only [observe, place, Function.update_self, Function.update_of_ne h, measure,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Ancilla.read, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The unselected ideal factory, with both of its raw measurement records summed
in squared norm, has total weight one. -/
theorem unused_factory_mass :
    ∑ r : Word, ∑ y : Word, star (idealBranch r y) * idealBranch r y = 1 := by
  have hs (r : Word) :
      ∑ y : Word, star (idealBranch r y) * idealBranch r y = star (zeroKet r) * zeroKet r := by
    change star (idealBranch r) ⬝ᵥ idealBranch r = _
    rw [idealBranch_eq, star_smul, smul_dotProduct, dotProduct_smul, zeroKet_norm]
    simp
  simp_rw [hs]
  exact zeroKet_norm

inductive Used
  | ideal
  | fault (site : FaultSite) (F : site.Error)

noncomputable def Used.run : Used → Axis → Word → Word → Ket → Ket
  | .ideal, a, r, m, d => idealCheck a r m d
  | .fault l F, a, r, m, d => faulty a r m d l F

theorem Used.run_smul (q : Used) (a : Axis) (r m : Word) (c : ℂ) (d : Ket) :
    q.run a r m (c • d) = c • q.run a r m d := by
  cases q <;> simp only [Used.run, map_smul, faulty_smul]

private noncomputable def coupled (a : Axis) (d v : Ket) : JointKet :=
  cells (gate a *ᵥ tensorBlock d v)

open Kronecker in
/-- Joint ket on the enabled bank before its raw measurement. A post-CNOT wait acts on
the same pair after the CNOT. A pre-CNOT wait acts before the interaction. -/
noncomputable def Used.joint : Used → Axis → Word → Ket → JointKet
  | .ideal, a, r, d => coupled a d (basis a (idealBranch r))
  | .fault (.factory l) F, a, r, d => coupled a d (basis a (faultBranch r l F))
  | .fault (.dataWait _ _) F, a, r, d | .fault (.conversion false _) F, a, r, d =>
    zeroKet r • coupled a (F.val *ᵥ d) (ancilla a)
  | .fault (.conversion true _) F, a, r, d => zeroKet r • coupled a d (F.val *ᵥ ancilla a)
  | .fault (.coupling i) F, a, r, d => zeroKet r • pairAt i F (coupled a d (ancilla a))
  | .fault (.readout false i) F, a, r, d =>
    zeroKet r • pairAt i (F ⊗ₖ 1) (coupled a d (ancilla a))
  | .fault (.readout true i) F, a, r, d =>
    zeroKet r • pairAt i (1 ⊗ₖ F) (coupled a d (ancilla a))

private theorem measure_smul (a : Axis) (m : Word) (c : ℂ) (u : JointKet) :
    measure a m (c • u) = c • measure a m u := by
  have hr (y : Word) : Ancilla.read y (c • u) = c • Ancilla.read y u := rfl
  simp only [measure, hr, smul_comm (bra a m _) c, ← Finset.smul_sum]

theorem Used.measure_joint (q : Used) (a : Axis) (r m : Word) (d : Ket) :
    measure a m (q.joint a r d) = q.run a r m d := by
  cases q with
  | ideal => exact idealCheck_physical a r m d
  | fault l F =>
    cases l with
    | factory => rfl
    | dataWait => exact measure_smul ..
    | conversion b i => cases b <;> exact measure_smul ..
    | coupling => exact measure_smul ..
    | readout b i => cases b <;> exact measure_smul ..

def Event.used : Event → Used
  | .usedFault l F => .fault l F
  | _ => .ideal

/-- The attempt on each absolute bank at the end of the factory clocks, before the
data couples. Later faults leave both factory outputs ideal. -/
def Event.attempt (b j : Bool) : Event → Attempt
  | .usedFault (.factory l) F => if j = b then .faulty l F else .ideal
  | .spareFactory l F => if j = b then .ideal else .faulty l F
  | _ => .ideal

/-- A factory fault belongs to its original bank independently of the subsequent
selection bit, even when that fault changes the primary's acceptance record. -/
theorem factory_address (b j bank : Bool) (l : Ancilla.Location) (F : l.Error) :
    ((Site.factory bank l).event b F).attempt b j =
      if j = bank then .faulty l F else .ideal := by
  cases b <;> cases j <;> cases bank <;> rfl

private theorem Event.factory_budget (e : Event) (b : Bool) :
    e.attempt b false = .ideal ∨ e.attempt b true = .ideal := by
  cases e with
  | usedFault l F => cases l <;> cases b <;> simp [Event.attempt]
  | _ => cases b <;> simp [Event.attempt]

/-- On nonzero joint factory output the control bit already points at an accepted,
verified resident candidate. This is independent of all later syndrome/discard records. -/
theorem Event.ready_before_coupling (e : Event) (r : Record)
    (h : product ((e.attempt r.port false).output (r.verifier false))
      ((e.attempt r.port true).output (r.verifier true)) ≠ 0) :
    firstAccepted (r.verifier false) (r.verifier true) = some r.port ∧
      (e.attempt r.port r.port).output r.used ∈ oneError := by
  have hh := two_attempts_first_success _ _ _ _ (e.factory_budget r.port) h
  cases hp : accepts (r.verifier false) <;>
    simp_all [firstAccepted, Record.port, Record.used, ite_eq_iff]

noncomputable def Event.spectator : Event → Word → Ket
  | .spareFactory l F, r => faultBranch r l F
  | .spareWire i F, r => (onWire i F).val *ᵥ idealBranch r
  | _, r => idealBranch r

/-- Evaluate even double-rejection transcripts by executing the fallback slot. -/
noncomputable def Event.consume (e : Event) (a : Axis) (r : Record) (d : Ket) : Ket :=
  observe a r.port r.raw r.discarded
    (place r.port (e.used.joint a r.used d) (e.spectator r.spare))

noncomputable def Event.coeff (e : Event) (r : Record) : ℂ := e.spectator r.spare r.discarded

/-- With a fault in either factory, the absolute bank carrying the fault is fixed.
Contracting the circuit is exactly applying the CNOT matrix on the enabled physical
edges to the two actual factory outputs, followed by their two measurements. -/
theorem factory_circuit (bank : Bool) (l : Ancilla.Location) (F : l.Error)
    (a : Axis) (r : Record) (d : Ket) :
    let prep (j : Bool) := if j = bank then faultBranch (r.verifier j) l F
      else idealBranch (r.verifier j)
    ((Site.factory bank l).event r.port F).consume a r d =
      observe a r.port r.raw r.discarded (liftPair r.port (gate a)
        (place r.port (cells (tensorBlock d (basis a (prep r.port)))) (prep (!r.port)))) := by
  dsimp only
  rw [fixed_pair]
  cases hp : r.port <;> cases bank <;> simp [Site.event, Event.consume, Event.used,
    Used.joint, Event.spectator, coupled, Record.used, Record.spare, hp]

theorem Event.refines (e : Event) (a : Axis) (r : Record) (d : Ket) :
    e.consume a r d = e.coeff r • e.used.run a r.used r.raw d := by
  rw [Event.consume, observe_place, Used.measure_joint, Event.coeff]

private theorem rejected_amplitude {r : Word} (hr : accepts r = false) : zeroKet r = 0 := by
  classical
  have hn : r ∉ S := by simp [← accepts_iff, hr]
  simp [zeroKet_apply, hn]

/-- At most one physical fault makes genuine exhaustion a zero branch. If the sole
fault hits the unused attempt its amplitude is arbitrary, but the rejected selected
factory is then ideal. All other fault placements leave the rejected unused attempt ideal. -/
theorem Event.exhausted (e : Event) (a : Axis) {r : Record} (hr : accepts r.used = false)
    (d : Ket) : e.consume a r d = 0 := by
  have hu := rejected_amplitude hr
  have hs := r.both_reject hr
  rw [e.refines]
  cases e <;> simp [Event.coeff, Event.spectator, Event.used, Used.run, idealCheck,
    ideal_records, hs, hu]

theorem Event.first_success_of_nonzero (e : Event) (a : Axis) {r : Record} {d : Ket}
    (hne : e.consume a r d ≠ 0) :
    firstAccepted (r.verifier false) (r.verifier true) = some r.port := by
  apply r.first_success
  cases h : accepts r.used
  · exact False.elim (hne (e.exhausted a h d))
  · rfl

theorem Event.consume_smul (e : Event) (a : Axis) (r : Record) (c : ℂ) (d : Ket) :
    e.consume a r (c • d) = c • e.consume a r d := by
  rw [e.refines, Used.run_smul, smul_comm (e.coeff r) c, ← e.refines]

theorem Event.consume_zero (e : Event) (a : Axis) (r : Record) : e.consume a r 0 = 0 := by
  simpa using e.consume_smul a r 0 (0 : Ket)

end Steane713.Syndrome.Layout
