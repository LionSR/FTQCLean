/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Shift

/-!
# A report port with no queue, raw word or backpointer in its state

The live state is a committed data frame and a table of scalar
cost differences. The identity H frame + carry = previous report
folds both terms of the temporal handoff into one spatial syndrome.
The physical port accepts a single fresh check word. At the last
cut it returns the frame directly, with no further minimization.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

variable {P Q : Type} [Fintype P] [Fintype Q] {T : ℕ}

abbrev Saved (P Q : Type) [Fintype P] [Fintype Q] := Word P × Table P Q

def save (s : Cut P Q) : Saved P Q := (s.frame, s.scores)

variable (H : Matrix Q P F2)

/-- Scalar objective for a single new slice, in coordinates relative
to the committed frame. No time or previous report is an argument. -/
noncomputable def objective (s : Saved P Q) (y : Word Q) :=
  extend H (values s.2) (y + H *ᵥ s.1)

noncomputable def pulse (s : Saved P Q) (y : Word Q) : Saved P Q :=
  let c := objective H s y
  (s.1 + pick c, center Q c)

theorem handoff {s : Cut P Q} (h : H *ᵥ s.frame + s.carry = s.prior) (y : Word Q) :
    y + H *ᵥ (save s).1 = y + s.prior + s.carry := by
  rw [← h, add_assoc, add_assoc, F2.vec_add_self, add_zero]
  rfl

theorem advance {s : Cut P Q} (h : H *ᵥ s.frame + s.carry = s.prior) (y : Word Q) :
    pulse H (save s) y = save (step H s y) := by
  have eq : objective H (save s) y = localCost H s y := by
    rw [objective, handoff H h]
    rfl
  rw [pulse, eq]
  rfl

variable (A : Checks P Q) (known : Bool) (r : Trace Q T)

noncomputable def startRegister (y : Word Q) := save (boot A known y)

noncomputable def feed (i : Fin (T + 1)) : Saved P Q :=
  Fin.induction (motive := fun _ => Saved P Q) (startRegister A known (r 0))
    (fun t s => pulse A.H s (r t.succ)) i

theorem executes (i : Fin (T + 1)) :
    feed A known r i = save (run A known r i) := by
  induction i using Fin.induction with
  | zero => simp only [feed, Fin.induction_zero, startRegister, run_zero]
  | succ i ih =>
    have e : feed A known r i.succ =
        pulse A.H (feed A known r i.castSucc) (r i.succ) := by
      simp only [feed, Fin.induction_succ]
    rw [e, run_succ, ih, advance A.H (fits A known r i.castSucc).2]

noncomputable def answer := (feed A known r (Fin.last _)).1

theorem answer_eq : answer A known r = output A known r := by
  rw [answer, executes]
  rfl

theorem no_future (q : Trace Q T) (i : Fin (T + 1)) (h : ∀ j ≤ i, r j = q j) :
    feed A known r i = feed A known q i := by
  rw [executes, executes, causal _ _ _ _ _ h]

theorem capacity [DecidableEq P] :
    Fintype.card (Saved P Q) = 2 ^ Fintype.card P *
      (Fintype.card P + Fintype.card Q + 1) ^ (2 ^ Fintype.card P) := by
  simp only [Saved, Table, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card F2 = 2 from rfl]

def bits (p q : ℕ) := p + (p + q) * 2 ^ p

theorem fits_bits [DecidableEq P] :
    Fintype.card (Saved P Q) ≤ 2 ^ bits (Fintype.card P) (Fintype.card Q) := by
  rw [capacity, bits, pow_add, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self) _)

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
