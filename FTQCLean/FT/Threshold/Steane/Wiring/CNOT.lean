/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.Filtered
import FTQCLean.FT.Threshold.Steane.Wiring.Sites

/-!
# Consuming the physical CNOT with independently owned output ECs

The reverse flags select the two optional EC records. A good vertex obtains its
physical path from the faults in its retained region. A delegated edge remains
a physical input EC at its unique flagged consumer.
-/

open Matrix Finset ExRecWiring Steane713.Ancilla
open Steane713.Syndrome.Layout.ThreeRound (Address)

namespace Steane713.Syndrome

def CNOT.Path.ofSite (o : Option CNOT.Site) (F : ∀ l : CNOT.Site, l.Error) : CNOT.Path :=
  match o with
  | none => .ideal
  | some l => .fault l (F l)

namespace Wiring.Schedule

variable {Edge : Type*} [DecidableEq Edge] [Fintype Edge] {n : ℕ} (s : Schedule Edge n)

def outputMask (B : Finset (Fin n)) (i : Fin n) (c d : Edge) (bank : Bool) : Bool :=
  decide ((if bank then d else c) ∈ s.kept B i)

/-- The local address and the record mask are taken from the same global fault support. -/
theorem good_cnot_path (Φ : Finset (Site Edge n)) {i : Fin n} {a b c d : Edge}
    {hab : a ≠ b} {hcd : c ≠ d} (hp : s.ports i = .cnot a b c d hab hcd)
    (good : i ∉ bad s.wire Φ) (logs : CNOT.Boundary) :
    ∃ o : Option CNOT.Site, o.toFinset.image (placeCNOT i a b c d) =
      Φ ∩ region s.wire (bad s.wire Φ) i ∧ ∀ F : ∀ l : CNOT.Site, l.Error,
        (CNOT.Suffix.select (s.outputMask (bad s.wire Φ) i c d) logs).allowed
          (CNOT.Path.ofSite o F) := by
  obtain ⟨o, ho⟩ := s.good_cnot_address Φ hp good
  refine ⟨o, ho, fun F => ?_⟩
  cases o with
  | none => trivial
  | some l =>
    have hm : placeCNOT i a b c d l ∈ Φ ∩ region s.wire (bad s.wire Φ) i := by
      rw [← ho]
      simp
    have hr := (s.cnot_retained _ hp l).mp (mem_inter.mp hm).2
    rcases l with ⟨t, x⟩ | j | ⟨t, x⟩
    · trivial
    · trivial
    · cases t <;> simp_all [CNOT.Path.ofSite, CNOT.Suffix.allowed, CNOT.Suffix.accepts,
        CNOT.Suffix.record, CNOT.Suffix.select, outputMask]

/-- A good scheduled CNOT supplies one transcript-level residual for every joint
continuation on encoded data and an arbitrary reference. Its optional fault address
is exactly the support selected by the layout, including when both outputs are cut. -/
theorem good_cnot_transfer {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (Φ : Finset (Site Edge n)) {i : Fin n} {a b c d : Edge} {hab : a ≠ b} {hcd : c ≠ d}
    (hp : s.ports i = .cnot a b c d hab hcd) (good : i ∉ bad s.wire Φ) (r t : CNOT.Boundary) :
    let tail := CNOT.Suffix.select (s.outputMask (bad s.wire Φ) i c d) t
    ∃ o : Option CNOT.Site, o.toFinset.image (placeCNOT i a b c d) =
      Φ ∩ region s.wire (bad s.wire Φ) i ∧ ∀ F : ∀ l : CNOT.Site, l.Error,
      ∃ path : tail.AllowedPath, path.val = CNOT.Path.ofSite o F ∧ ∃ coeff : CNOT.Coeff,
        ∀ q : I → State, (∀ j, q j ∈ CNOT.Encoded) → ∀ next : (I → State) →ₗ[ℂ] V,
          next (fun j => tail.branch r path (q j)) =
            ∑ e, coeff e • next (fun j => CNOT.errorOp e.1.pauli e.2.pauli (CNOT.U *ᵥ q j)) := by
  obtain ⟨o, support, allowed⟩ := s.good_cnot_path Φ hp good t
  refine ⟨o, support, fun F => ?_⟩
  let path := Subtype.mk _ (allowed F)
  obtain ⟨coeff, eq⟩ := CNOT.Suffix.transfer _ r path
  exact ⟨path, rfl, coeff, fun q hq next => eq q hq next⟩

/-- Every omitted output EC address is present at the successor. Its unique
global owner is that consumer, independently of the direction of the other port. -/
theorem delegated_edge {B : Finset (Fin n)} {i j : Fin n} {e : Edge} {later : i < j}
    (shared : s.wire e = .shared i j later) (claimed : j ∈ B) (x : Address) :
    e ∉ s.kept B i ∧ e ∈ (s.ports j).inputs ∧
      ((.inl (e, x) : Site Edge n) ∉ region s.wire B i) ∧
      ((.inl (e, x) : Site Edge n) ∈ region s.wire B j) ∧
      ∀ k, owns s.wire B k (.inl (e, x) : Site Edge n) ↔ k = j := by
  have ne := later.ne
  simp [kept, s.input_iff, shared, Link.target, claimed, retained, Link.retained, ne.symm,
    owns_iff, owner, Link.owner, eq_comm]

end Wiring.Schedule

end Steane713.Syndrome
