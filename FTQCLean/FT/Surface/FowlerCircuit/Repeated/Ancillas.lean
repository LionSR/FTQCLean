/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.TimedParity
import FTQCLean.FT.Surface.FowlerCircuit.Links

/-!
# Syndrome extraction with ancillas that are measured and not reset

In the circuit of Wang, Fowler, Hollenberg (`1009.3686`, Fig. 1) every check has one ancilla. The
ancilla of an `X`-check is prepared in `|+⟩` and measured in the basis `X`, the ancilla of a
`Z`-check is prepared in `|0⟩` and measured in the basis `Z`. The measurements do not destroy the
ancillas. They are used in the next round without a new preparation. While they are measured, the
data qubits wait.

The outcome of a check in a round is the change of the measured value from the round before. A
detector compares two consecutive outcomes, so it is the parity of the values measured in the
rounds `t - 2` and `t`.

The steps are numbered as in `Circuit.lean`: a round has eight steps, the `CNOT` gates act in the
steps `2, …, 5` and the measurements in step `7`. In the steps `0`, `1` and `6` nothing happens, and
the qubits have no errors there, except that all qubits are prepared in step `0` of the first round.
With this numbering the regions of the detectors are those of `Links.lean`
(`isStepRegion_repeated`): an ancilla in round `r` has the region that the fresh ancilla of round
`r` has in the circuit of `Circuit.lean`.

The qubits are those of a single round, `Qubit m 0`.

## Main definitions

* `repeatedCircuit b m T`: the timed circuit of the memory experiment in the basis `b`.
* `wireLink`, `reportLink`: the lines of the wires and of the wrong reports.

## Main statements

* `isStepRegion_repeated`: the regions of all parities.
-/

open Finset Matrix TimedCircuit

namespace FowlerCircuit

variable {m T n : ℕ} {b : CheckBasis}

/-! ### The circuit -/

/-- The basis in which a qubit is prepared and measured: the basis `b` of the memory experiment for
the data qubits, and the type of the check for an ancilla. -/
def checkBasis (b : CheckBasis) : Qubit m T → CheckBasis
  | .h _ _ | .v _ _ => b
  | .xa _ _ _ => .X
  | .za _ _ _ => .Z

/-- The qubit is measured in step `n`: the ancillas at the end of every round, the data qubits at
the end of the last round. -/
def IsRead (T n : ℕ) : Qubit m 0 → Prop
  | .h _ _ | .v _ _ => n = 8 * T + 7
  | .xa _ _ _ | .za _ _ _ => n % 8 = 7

instance : DecidablePred (IsRead (m := m) T n) := fun q => by
  cases q <;> unfold IsRead <;> infer_instance

/-- The qubit waits in step `n`: the data qubits during the measurements of the ancillas, and the
qubits at the sides of the patch in the `CNOT` steps. -/
def RepeatedWaits (T n : ℕ) : Qubit m 0 → Prop
  | .h X Y => (n % 8 = 7 ∧ n < 8 * T + 7) ∨ (n % 8 = 2 ∧ Y.val = m) ∨ (n % 8 = 3 ∧ X.val = m) ∨
      (n % 8 = 4 ∧ X.val = 0) ∨ (n % 8 = 5 ∧ Y.val = 0)
  | .v _ _ => n % 8 = 7 ∧ n < 8 * T + 7
  | .xa _ X _ => (n % 8 = 3 ∧ X.val = 0) ∨ (n % 8 = 4 ∧ X.val = m)
  | .za _ _ Y => (n % 8 = 2 ∧ Y.val = 0) ∨ (n % 8 = 5 ∧ Y.val = m)

/-- The operations of step `n`. -/
def RepeatedOp (b : CheckBasis) (T n : ℕ) : TimedOp (Qubit m 0) → Prop
  | .prep b' q => b' = checkBasis b q ∧ n = 0
  | .had _ => False
  | .cnot c t => HasCNOT (n % 8) c t
  | .idle q => RepeatedWaits T n q
  | .meas b' q => b' = checkBasis b q ∧ IsRead T n q

/-- **Two operations of a step that share a qubit are equal.** -/
theorem RepeatedOp.eq_of_mem_support {op op' : TimedOp (Qubit m 0)} (h : RepeatedOp b T n op)
    (h' : RepeatedOp b T n op') {q : Qubit m 0} (hq : q ∈ op.support) (hq' : q ∈ op'.support) :
    op = op' := by
  cases op <;> cases op' <;>
    simp only [TimedOp.support, mem_singleton, mem_insert] at hq hq' <;>
    (rcases hq with rfl | rfl) <;>
    (rcases hq' with rfl | rfl) <;>
    (casesm* Qubit _ _ <;>
      simp only [RepeatedOp, HasCNOT, RepeatedWaits, IsRead, checkBasis] at h h' <;>
      first
      | (exfalso; omega)
      | (simp only [TimedOp.cnot.injEq, Qubit.h.injEq, Qubit.v.injEq, Qubit.xa.injEq,
          Qubit.za.injEq, Fin.ext_iff, true_and, and_true] at *; omega)
      | rfl
      | (obtain ⟨rfl, -⟩ := h; obtain ⟨rfl, -⟩ := h'; rfl))

open Classical in
/-- **The timed circuit** with `T + 1` rounds in which the ancillas are measured and not reset. -/
noncomputable def repeatedCircuit (b : CheckBasis) (m T : ℕ) : TimedCircuit (Qubit m 0) where
  N := 8 * T + 8
  ops n := univ.filter (RepeatedOp b T n)
  disjoint _ _ h _ h' hne := disjoint_left.2 fun _ hq hq' =>
    hne ((mem_filter.1 h).2.eq_of_mem_support (mem_filter.1 h').2 hq hq')
  cnot_ne n _ _ h := HasCNOT.ne (n := n % 8) (mem_filter.1 h).2

@[simp] theorem mem_repeatedCircuit_ops {op : TimedOp (Qubit m 0)} :
    op ∈ (repeatedCircuit b m T).ops n ↔ RepeatedOp b T n op := by
  simp [repeatedCircuit]

@[simp] theorem repeatedCircuit_N : (repeatedCircuit b m T).N = 8 * T + 8 := rfl

/-! ### The ancillas of a round -/

/-- The ancillas of the round of step `n`, as qubits of the circuit with fresh ancillas. -/
def fresh (T n : ℕ) : Qubit m 0 → Qubit m T
  | .h X Y => .h X Y
  | .v i Y => .v i Y
  | .xa _ X Y => .xa ⟨min (n / 8) T, by omega⟩ X Y
  | .za _ i Y => .za ⟨min (n / 8) T, by omega⟩ i Y

/-- The qubit without its round. -/
def Qubit.base : Qubit m T → Qubit m 0
  | .h X Y => .h X Y
  | .v i Y => .v i Y
  | .xa _ X Y => .xa 0 X Y
  | .za _ i Y => .za 0 i Y

theorem fresh_base {q : Qubit m T} (h : Present n q) : fresh T n q.base = q := by
  cases q <;> simp only [Present] at h <;> simp only [Qubit.base, fresh] <;> congr <;> omega

theorem base_fresh (q : Qubit m 0) : (fresh T n q).base = q := by
  cases q <;> simp only [Qubit.base, fresh, Qubit.xa.injEq, Qubit.za.injEq, and_true] <;>
    exact Fin.ext (by omega)

theorem fresh_injective : Function.Injective (fresh T n : Qubit m 0 → Qubit m T) :=
  Function.LeftInverse.injective base_fresh

theorem fresh_role (q : Qubit m 0) : (fresh T n q).role b = fresh T n (q.role b) := by
  cases b <;> cases q <;> rfl

/-- The gates between the ancillas of round `n / 8` and the data qubits. -/
theorem hasCNOT_fresh (hn : n < 8 * T + 8) {c t : Qubit m 0} :
    HasCNOT n (fresh T n c) (fresh T n t) ↔ HasCNOT (n % 8) c t := by
  cases c <;> cases t <;> simp only [HasCNOT, fresh] <;> omega

theorem HasCNOT.present {c t : Qubit m T} (h : HasCNOT n c t) : Present n c ∧ Present n t := by
  cases c <;> cases t <;> simp only [HasCNOT] at h <;> simp only [Present, true_and, and_true] <;>
    omega

/-- A step without measurement of `q` does not change the round. -/
theorem fresh_succ (hn : n < 8 * T + 8) {q : Qubit m 0} (hq : ¬ IsRead T n q) :
    fresh T (n + 1) q = fresh T n q := by
  cases q <;> simp only [IsRead] at hq <;> simp only [fresh] <;> congr 2 <;> omega

/-! ### Lines -/

/-- The line of an error on the qubit with the role `q` at the start of step `n`. It is the line of
the fresh ancilla of the same round. -/
def wireLink (b : CheckBasis) (T n : ℕ) (q : Qubit m 0) : Option (Sym2 (ℤ × ℤ × ℤ)) :=
  if n < 8 * T + 8 then link b n (fresh T n q) else none

/-- The line of a wrong report of the measurement of the qubit with the role `q` in step `n`: from
the round `r` of the measurement to the round `r + 2`, or to the end of the experiment. -/
def reportLink (b : CheckBasis) (T n : ℕ) : Qubit m 0 → Option (Sym2 (ℤ × ℤ × ℤ))
  | .h X Y => link b n (.h X Y : Qubit m T)
  | .v i Y => link b n (.v i Y : Qubit m T)
  | .xa _ _ _ => none
  | .za _ i Y => some s(((n / 8 : ℕ), (i : ℕ) + 1, (Y : ℕ)),
      ((min (n / 8 + 2) (T + 1) : ℕ), (i : ℕ) + 1, (Y : ℕ)))

/-- The region of the qubits before step `n` for a function `f` on the vertices. -/
def repeatedRegion (b : CheckBasis) (T : ℕ) (f : ℤ × ℤ × ℤ → F2) (n : ℕ) (q : Qubit m 0) : F2 :=
  (wireLink b T n (q.role b)).elim 0 (endSum f)

/-- The weight of the outcome of the qubit `q` in step `n` for a function `f` on the vertices. -/
def repeatedWeight (b : CheckBasis) (T : ℕ) (f : ℤ × ℤ × ℤ → F2) (n : ℕ) (q : Qubit m 0) : F2 :=
  if IsRead T n q then (reportLink b T n (q.role b)).elim 0 (endSum f) else 0

variable {f : ℤ × ℤ × ℤ → F2}

theorem repeatedRegion_eq (hn : n < 8 * T + 8) (q : Qubit m 0) :
    repeatedRegion b T f n q = potential b f n (fresh T n (q.role b)) := by
  rw [repeatedRegion, wireLink, ite_eq_left hn, potential]

theorem repeatedRegion_eq_zero (hn : 8 * T + 8 ≤ n) (q : Qubit m 0) :
    repeatedRegion b T f n q = 0 := by
  rw [repeatedRegion, wireLink, ite_eq_right (by omega), Option.elim_none]

theorem isRead_role {q : Qubit m 0} : IsRead T n (q.role b) ↔ IsRead T n q := by
  cases b <;> cases q <;> rfl

/-- **Without a gate or a measurement the region does not change.** -/
theorem repeatedRegion_stay {a a' : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = a') (hn : n < 8 * T + 8) {q : Qubit m 0}
    (hcnot : ∀ c t, HasCNOT (n % 8) c t → q ∉ (TimedOp.cnot c t).support)
    (hme : ¬ IsRead T n q) :
    repeatedRegion b T f n q = repeatedRegion b T f (n + 1) q := by
  have hme' : ¬ IsRead T n (q.role b) := mt isRead_role.1 hme
  by_cases hlast : n + 1 < 8 * T + 8
  swap
  · rw [repeatedRegion_eq_zero (n := n + 1) (by omega)]
    exfalso
    apply hme
    cases q <;> simp only [IsRead] <;> omega
  rw [repeatedRegion_eq hn, repeatedRegion_eq hlast, fresh_succ hn hme']
  refine potential_stay ha hb hn (fun t ht => ?_) fun h => hme' ?_
  · rw [← Qubit.role_role b t, ← fresh_role] at ht
    have key : ∀ {c t : Qubit m T}, HasCNOT n c t →
        HasCNOT (n % 8) c.base t.base := fun {c t} h => by
      rw [← hasCNOT_fresh hn, fresh_base h.present.1, fresh_base h.present.2]
      exact h
    cases b
    · have h1 := key (interacts_X.1 ht)
      rw [base_fresh] at h1
      exact hcnot _ _ h1 (by simp [TimedOp.support])
    · have h1 := key (interacts_Z.1 ht)
      rw [base_fresh] at h1
      exact hcnot _ _ h1 (by simp [TimedOp.support])
  · generalize q.role b = q at h
    cases q <;> simp only [fresh, measStep] at h <;> simp only [IsRead] <;> omega

/-- **The value of a measured qubit belongs to the parity** as given by the line of a wrong
report. -/
theorem repeatedRegion_of_isRead (hn : n < 8 * T + 8) {q : Qubit m 0} (hq : IsRead T n q) :
    repeatedRegion b T f n q = repeatedRegion b T f (n + 1) q + repeatedWeight b T f n q := by
  have hq' : IsRead T n (q.role b) := isRead_role.2 hq
  have key : ∀ x y z : F2, x + y = y + z + (x + z) := by decide
  rw [repeatedWeight, ite_eq_left hq, repeatedRegion_eq hn]
  generalize hr : q.role b = q' at hq'
  have hdata : (n = 8 * T + 7) → reportLink b T n q' = link b n (fresh T n q') →
      potential b f n (fresh T n q') = repeatedRegion b T f (n + 1) q +
        (reportLink b T n q').elim 0 (endSum f) := by
    rintro rfl h
    rw [repeatedRegion_eq_zero (by omega), h, zero_add, potential]
  cases q' with
  | h X Y => exact hdata hq' rfl
  | v i Y => exact hdata hq' rfl
  | xa r X Y =>
    simp only [IsRead] at hq'
    rw [reportLink, Option.elim_none, add_zero, fresh,
      potential_xa_eq_zero f (by simp only; omega) (by simp only; omega) (by simp only; omega)]
    by_cases hlast : n + 1 < 8 * T + 8
    · rw [repeatedRegion_eq hlast, hr, fresh,
        potential_xa_eq_zero f (by simp only; omega) (by simp only; omega) (by simp only; omega)]
    · rw [repeatedRegion_eq_zero (by omega)]
  | za r i Y =>
    simp only [IsRead] at hq'
    rw [reportLink, Option.elim_some, endSum_mk, fresh, potential_za f (by simp only; omega)]
    by_cases hlast : n + 1 < 8 * T + 8
    · rw [repeatedRegion_eq hlast, hr, fresh, potential_za f (by simp only; omega)]
      have h1 : min (n / 8) T = n / 8 := by omega
      have h2 : min ((n + 1) / 8) T = n / 8 + 1 := by omega
      have h3 : min (n / 8 + 2) (T + 1) = n / 8 + 1 + 1 := by omega
      simp only [h1, h2, h3]
      push_cast
      exact key _ _ _
    · rw [repeatedRegion_eq_zero (by omega), zero_add]
      have h1 : min (n / 8) T = n / 8 := by omega
      have h3 : min (n / 8 + 2) (T + 1) = n / 8 + 1 := by omega
      simp only [h1, h3]
      push_cast
      rfl

/-- **The region of every parity at once.** Let `f` be a function on the vertices that is constant
on each boundary. The parity with the weights `repeatedWeight b T f` has the regions
`repeatedRegion b T f`, which consist of operators of the type `b`. -/
theorem isStepRegion_repeated {a a' : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = a') :
    (repeatedCircuit b m T).IsStepRegion (fun _ _ => b) (repeatedWeight b T f)
      (repeatedRegion b T f) := by
  refine ⟨funext fun q => repeatedRegion_eq_zero le_rfl q, fun n hn op hop => ?_,
    fun n hn q hq => ⟨rfl, ?_⟩⟩
  swap
  · simp only [mem_repeatedCircuit_ops] at hq
    exact repeatedRegion_stay ha hb hn (fun c t h => hq _ h) fun h =>
      hq (.meas (checkBasis b q) q) ⟨rfl, h⟩ (mem_singleton_self _)
  rw [mem_repeatedCircuit_ops] at hop
  have hR : ∀ q ∈ op.support, (∀ c t, op ≠ .cnot c t) → (∀ b' q', op ≠ .meas b' q') →
      repeatedRegion b T f n q = repeatedRegion b T f (n + 1) q :=
    fun q hq h1 h2 => repeatedRegion_stay ha hb hn
      (fun c t h hq' => h1 c t (hop.eq_of_mem_support (op' := .cnot c t) h hq hq'))
      fun h => h2 _ _ (hop.eq_of_mem_support (op' := .meas (checkBasis b q) q) ⟨rfl, h⟩ hq
        (mem_singleton_self _))
  cases op with
  | prep b' q | idle q => exact ⟨rfl, hR q (mem_singleton_self _) (by simp) (by simp)⟩
  | had q => exact hop.elim
  | cnot c t =>
    have hop' : HasCNOT (n % 8) c t := hop
    have h5 : n % 8 ≤ 5 := by
      cases c <;> cases t <;> simp only [HasCNOT] at hop' <;> omega
    have hlast : n + 1 < 8 * T + 8 := by
      have : n < 8 * T + 8 := hn
      omega
    have hc : ¬ IsRead T n (c.role b) := by
      rw [isRead_role]; cases c <;> simp only [IsRead] <;> omega
    have ht : ¬ IsRead T n (t.role b) := by
      rw [isRead_role]; cases t <;> simp only [IsRead] <;> omega
    have hop'' := (hasCNOT_fresh hn).2 hop'
    have hkey : potential b f n (fresh T n ((if b = .Z then c else t).role b)) =
          potential b f (n + 1) (fresh T n ((if b = .Z then c else t).role b)) +
            potential b f (n + 1) (fresh T n ((if b = .Z then t else c).role b)) ∧
        potential b f n (fresh T n ((if b = .Z then t else c).role b)) =
          potential b f (n + 1) (fresh T n ((if b = .Z then t else c).role b)) := by
      cases b
      · refine potential_interacts hn ?_
        simp only [reduceCtorEq, ite_false, ← fresh_role]
        exact interacts_X.2 hop''
      · refine potential_interacts hn ?_
        simp only [ite_true, ← fresh_role]
        exact interacts_Z.2 hop''
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [repeatedRegion_eq hn, repeatedRegion_eq hlast, fresh_succ hn hc, fresh_succ hn ht]
    cases b
    · simp only [reduceCtorEq, ite_false] at hkey ⊢
      exact ⟨hkey.2.trans (add_zero _).symm, hkey.1⟩
    · simp only [ite_true] at hkey ⊢
      exact ⟨hkey.1, hkey.2.trans (add_zero _).symm⟩
  | meas b' q =>
    obtain ⟨rfl, hq⟩ := hop
    refine ⟨rfl, repeatedRegion_of_isRead hn hq, fun h => ?_⟩
    have hxa : ∃ r X Y, q.role b = .xa r X Y := by
      cases b <;> cases q <;> simp only [checkBasis, ne_eq, not_true] at h <;>
        exact ⟨_, _, _, rfl⟩
    obtain ⟨r, X, Y, hxa⟩ := hxa
    have hn8 : n % 8 = 7 := by
      have := isRead_role (b := b).2 hq
      rwa [hxa] at this
    refine ⟨?_, ?_⟩
    · rw [repeatedWeight, hxa, reportLink, Option.elim_none, ite_self]
    · by_cases hlast : n + 1 < 8 * T + 8
      · rw [repeatedRegion_eq hlast, hxa, fresh]
        exact potential_xa_eq_zero f (by simp only; omega) (by simp only; omega)
          (by simp only; omega) _ _
      · exact repeatedRegion_eq_zero (by omega) q

end FowlerCircuit
