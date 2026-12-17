/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillTopComputation

/-!
# Knill's `C4/C6` scheme: adaptive computations, magic-state injection and universality

`FTQCLean.FT.KnillTopComputation` proves that a computation fed by the nested Bell-pair factories
of Knill's scheme (Knill, Nature 434, 39 (2005); Gottesman, Section 16.1, titled only; book lines
L8921, L13867, L15313) fails rarely: some physical record does not decode correctly with
probability at most `2 T k X_n`. This file proves what the complementary event gives: **every
decoded value is the ideal one**, hence every classically controlled choice of the computation
is the ideal one. This is the frame part of universality: logical Clifford gates by gate
teleportation chosen adaptively, mid-circuit logical measurements, fresh preparations, and the
`T` gate by magic-state injection (Gottesman, Sections 13.1–13.2; Protocol 13.1).

## The model

The Pauli-frame model of `FTQCLean.FT.KnillComputation`, with the reference state taken to be
the **actual logical state** of the computation: every block is the encoded actual logical state
with a physical Pauli error (its frame). The logical state need not be a stabilizer state (after
`T` gates it is not); only the errors are Pauli. A Bell measurement or a transversal readout of a
block then gives the ideal record of the actual logical state (an arbitrary normalizer frame:
`ρ₀ t b` for the main record of step `t` and slot `b`, `π₀ t b` for the readout of the first Bell
block), plus the record fault of `KnillConcat.Top.recU`.

* `KnillConcat.Top.recV`: the records. `KnillConcat.Top.dv`: their flagged decoding.
* `KnillConcat.Top.outF`: the block of a slot after a step: for a teleportation through a Bell
  pair twisted by the logical Clifford `C`, the output of `KnillConcat.tpOut` (the second Bell
  block, the by-product `C (L ρ₀)` and the decoded correction `C ℓ̂` in software); for a measured
  slot, the second block of the Bell pair with the logical `X` correction of the decoded readout
  of its first block (a fresh `|0̄⟩`).
* `KnillConcat.Top.Ada`: **adaptive gates**: the logical Clifford of every teleportation may
  depend on the decoded readouts of the measured slots of the previous steps
  (`KnillConcat.Top.Hist`).
* `KnillConcat.Top.run`: the run, the blocks and the history of decoded readouts after every
  step. `KnillConcat.Top.ideal`: the ideal history, the actual logical outcomes `L (ρ₀ s b)`.

## Main results

* `KnillConcat.Top.recV_eq`: every record is its ideal record plus its record fault.
* `KnillConcat.Top.run_eq` (**correctness of the adaptive run**): if every physical record of the
  steps before `t` decodes correctly, every block after step `t - 1` is the encoded actual logical
  state with exactly the errors of the second blocks of the Bell pairs of step `t - 1`, and the
  history of decoded readouts is the ideal one. `KnillConcat.Top.dv_eq`: every decoded record is
  the actual logical outcome. `KnillConcat.Top.choice_eq`: every adaptive choice is the ideal one.
* `KnillConcat.Top.knill_scheme_threshold` (**the threshold theorem of Knill's scheme for
  adaptive computations fed by the nested factories**): under local stochastic noise of rate at
  most `q` per location, with probability at least `1 - 2 T k X_n` every physical record decodes
  correctly, and then the run is correct and every adaptive choice is the ideal one;
  `KnillConcat.Top.knill_scheme_threshold_odd`: at `n = 2 K + 1`,
  `X_n ≤ (κ (4 + d) r) ^ (2 ^ K) / κ` when `κ (4 + d) r ≤ 1`;
  `KnillConcat.Top.knill_scheme_threshold_e2`: for three-step encoders, below the explicit
  threshold `q ≤ 10 ^ (-42)`.
* `KnillConcat.Top.success_zero`, `KnillConcat.Top.run_zero`: a fault-free run succeeds and is
  correct (by the threshold theorem at rate `0`, `KnillConcat.Top.kb_zero_rate`), so the event
  of the theorem is not empty.
* **Magic-state injection.** `KnillConcat.Top.sAct`: the frame action of the logical phase gate
  `S` on one logical qubit of a block (`X ↦ X Z`, `Z ↦ Z`). `KnillConcat.Top.TInj`: the
  injection gadget of `GateTeleportation.tGate_teleportation`: a transversal `CNOT` from the
  data slot to a slot holding the encoded magic state, the readout of the magic slot, and the
  logical `S` on the data slot at the next step exactly when the decoded outcome is `1`.
  `KnillConcat.Top.tInj_correct`: on a successful run the correction applied is `S` exactly when
  the actual logical outcome is `1` (the choice of `GateTeleportation.tGateCorr`), and the data
  block carries no logical error; with the exact identity `GateTeleportation.tGate_teleportation`
  the logical gate is `T`. With the Clifford gates this gives a universal gate set
  (`PauliFrame.logicalGates_universal`).
* `KnillConcat.Top.postselect_eq`: any classical function of the decoded readouts (the
  acceptance of a logical verification or distillation round, Gottesman's Protocols 13.3–13.4)
  takes on a successful run the value it takes on the actual logical outcomes: magic-state
  verification and distillation run at the logical level as in the ideal logical circuit.
* `KnillConcat.Top.instance_run`: the hypotheses are satisfiable (an injection gadget exists).

## Restrictions

* **The frame part only.** The statements are about the decoded values and the Pauli errors of
  the blocks; the logical content (the outcome statistics of the actual logical circuit, the
  identity of the `T` teleportation, the output fidelity of distillation) is the Hilbert-space
  statement at the logical level, in `FTQCLean.FT.GateTeleportation` and
  `FTQCLean.FT.EncodedDistillation`, not composed formally with the frame model here.
* **The magic states.** The model prepares fresh blocks in `|0̄⟩` (the readout of the first block
  of a delivered Bell pair). The encoded magic state of an injection slot is prepared by the same
  physical circuit (the frame part is identical) followed by the injection of a lower-level magic
  state, whose logical fidelity (`O(q)` for Knill's injection) and its improvement by logical
  verification or distillation are not derived: in the frame model they are part of the actual
  logical state.
* The restrictions of `FTQCLean.FT.KnillTopComputation` and of the nested factories.
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

namespace Top

open Nested

variable {σ : Sched} {n T k : ℕ}

/-! ### The adaptive run -/

/-- **A history** of decoded readouts: a logical frame for every step and slot (the decoded
readout of the measured slots, `0` otherwise and for the steps not yet run). -/
abbrev Hist (n T k : ℕ) : Type := Fin T → Fin k → Symp (KA n) F2

/-- **Adaptive logical Clifford gates**: the logical Clifford (its action on logical frames)
applied by the gate teleportation of every step and slot, as a function of the history. -/
abbrev Ada (n T k : ℕ) : Type :=
  Fin T → Fin k → Hist n T k → (Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2)

section Run

variable (P : Sch T k) (εp : TP n T k → V) (S : FI T k → Del n)
  (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) (ρ₀ π₀ : Fin T → Fin k → Symp (Pos n) F2)
  (C : Ada n T k)

/-- **The records of a step** from the blocks `f` at its start: the ideal record of the actual
logical state (`ρ₀` for the main record, `π₀` for the readout of the first Bell block) plus the
errors of the blocks through the `CNOT` layer, the `CNOT` faults, the first Bell block and the
measurement faults (only their `X` part for a transversal `Z` readout). -/
def recV (f : Fin k → Symp (Pos n) F2) : TRc T k → Symp (Pos n) F2
  | (t, b, false) => if P.kd t b then
        ρ₀ t b + px (layer (P.cn t) f b + inj (P.cn t) (cfr εp t) b + mfr εp (t, b, false))
      else ρ₀ t b + (layer (P.cn t) f b + inj (P.cn t) (cfr εp t) b) + (S (t, b)).dA +
        mfr εp (t, b, false)
  | (t, b, true) => π₀ t b + px ((S (t, b)).dA + mfr εp (t, b, true))

/-- **The flagged decoding of a record** from the blocks `f`. -/
noncomputable def dv (f : Fin k → Symp (Pos n) F2) (r : TRc T k) : Option (Symp (KA n) F2) :=
  decF knillCorr n (recE P S r) (recV P εp S ρ₀ π₀ f r)

/-- **The block of slot `b` after step `t`**: for a teleportation, Knill's output through the Bell
pair twisted by the adaptive Clifford `C t b h` (`KnillConcat.tpOut`); for a measured slot, the
second block of its Bell pair with the logical `X` correction of the decoded readout of the first
block (the by-product `px (L π₀)` of the actual outcome cancelled by the correction). -/
noncomputable def outF (f : Fin k → Symp (Pos n) F2) (h : Hist n T k) (t : Fin T) (b : Fin k) :
    Symp (Pos n) F2 :=
  if P.kd t b then (S (t, b)).dB + rep (px (L n (π₀ t b))) +
      rep (px ((dv P εp S ρ₀ π₀ f (t, b, true)).getD 0))
  else tpOut rep (decF knillCorr n (recE P S (t, b, false))) (C t b h) (ρ₀ t b)
    (recV P εp S ρ₀ π₀ f (t, b, false)) (S (t, b)).dB

/-- **The history after step `t`**: the decoded readouts of the slots measured at step `t` are
recorded. -/
noncomputable def updH (f : Fin k → Symp (Pos n) F2) (h : Hist n T k) (t : Fin T) : Hist n T k :=
  fun s b => if s = t ∧ P.kd t b = true then (dv P εp S ρ₀ π₀ f (t, b, false)).getD 0 else h s b

/-- **The run**: the blocks and the history after `t` steps, from error-free blocks. -/
noncomputable def run : ℕ → (Fin k → Symp (Pos n) F2) × Hist n T k
  | 0 => (0, 0)
  | t + 1 => if h : t < T then
      (outF P εp S rep ρ₀ π₀ C (run t).1 (run t).2 ⟨t, h⟩,
        updH P εp S ρ₀ π₀ (run t).1 (run t).2 ⟨t, h⟩)
    else run t

/-- **The ideal history after `t` steps**: the actual logical outcomes of the slots measured
before `t`. -/
noncomputable def ideal (t : ℕ) : Hist n T k :=
  fun s b => if (s : ℕ) < t ∧ P.kd s b = true then L n (ρ₀ s b) else 0

/-- **The errors after `t` steps**: the second blocks of the Bell pairs of step `t - 1`. -/
def prevN (t : ℕ) : Fin k → Symp (Pos n) F2 := fun b =>
  if h : 0 < t ∧ t ≤ T then (S (⟨t - 1, by omega⟩, b)).dB else 0

theorem prevN_eq_prevT {t : ℕ} (ht : t < T) : prevN S t = prevT S ⟨t, ht⟩ := by
  funext b
  unfold prevN prevT prevStep
  by_cases h0 : t = 0
  · simp [h0]
  · rw [dite_eq_left ⟨Nat.pos_of_ne_zero h0, ht.le⟩, ite_eq_right h0]

/-- **Every record is its ideal record plus its record fault**, from the blocks with the errors
of the previous step. -/
theorem recV_eq (t : Fin T) (b : Fin k) (s : Bool) :
    recV P εp S ρ₀ π₀ (prevT S t) (t, b, s) =
      (if s then π₀ t b else ρ₀ t b) + recU P εp S (t, b, s) := by
  cases s
  · simp only [recV, recU, preT, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> abel
  · simp only [recV, recU, ↓reduceIte]

variable {P εp S ρ₀ π₀}

/-- **A correctly decoded record gives the actual logical outcome.** -/
theorem dv_of_decR (hρ : ∀ t b, ρ₀ t b ∈ N n) (hπ : ∀ t b, π₀ t b ∈ N n) (t : Fin T) (b : Fin k)
    (s : Bool) (h : decR P εp S (t, b, s) = some 0) :
    dv P εp S ρ₀ π₀ (prevT S t) (t, b, s) = some (L n (if s then π₀ t b else ρ₀ t b)) := by
  have hm : (if s then π₀ t b else ρ₀ t b) ∈ N n := by
    cases s
    · exact hρ t b
    · exact hπ t b
  unfold dv
  rw [recV_eq, decF_add knillCorr n _ hm]
  change Option.map _ (decR P εp S (t, b, s)) = _
  rw [h]
  simp

/-- **The step is correct**: if the physical records of step `t` decode correctly, every block
after the step carries exactly the errors of the second block of its Bell pair. -/
theorem outF_eq (hρ : ∀ t b, ρ₀ t b ∈ N n) (hπ : ∀ t b, π₀ t b ∈ N n) (hist : Hist n T k)
    (t : Fin T) (b : Fin k) (h0 : decR P εp S (t, b, false) = some 0)
    (h1 : P.kd t b = true → decR P εp S (t, b, true) = some 0) :
    outF P εp S rep ρ₀ π₀ C (prevT S t) hist t b = (S (t, b)).dB := by
  unfold outF
  split_ifs with hk
  · rw [dv_of_decR hρ hπ t b true (h1 hk)]
    simp only [↓reduceIte, Option.getD_some]
    rw [add_assoc, f2_add_self, add_zero]
  · have hd := dv_of_decR (S := S) (εp := εp) hρ hπ t b false h0
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    unfold dv at hd
    simp only [tpOut, hd, Option.getD_some]
    rw [add_assoc, f2_add_self, add_zero]

/-- **The history is updated with the actual outcomes.** -/
theorem updH_eq (hρ : ∀ t b, ρ₀ t b ∈ N n) (hπ : ∀ t b, π₀ t b ∈ N n) {t : ℕ} (ht : t < T)
    (h0 : ∀ b, decR P εp S (⟨t, ht⟩, b, false) = some 0) :
    updH P εp S ρ₀ π₀ (prevT S ⟨t, ht⟩) (ideal P ρ₀ t) ⟨t, ht⟩ = ideal P ρ₀ (t + 1) := by
  funext s b
  unfold updH ideal
  by_cases hs : s = ⟨t, ht⟩
  · subst hs
    by_cases hk : P.kd ⟨t, ht⟩ b = true
    · rw [ite_eq_left ⟨rfl, hk⟩, ite_eq_left ⟨Nat.lt_succ_self t, hk⟩,
        dv_of_decR hρ hπ ⟨t, ht⟩ b false (h0 b)]
      rfl
    · rw [ite_eq_right (fun h => hk h.2), ite_eq_right (fun h => hk h.2),
        ite_eq_right (fun h => hk h.2)]
  · have hne : (s : ℕ) ≠ t := fun e => hs (Fin.ext e)
    rw [ite_eq_right (fun h => hs h.1)]
    by_cases hk : P.kd s b = true
    · by_cases hlt : (s : ℕ) < t
      · rw [ite_eq_left ⟨hlt, hk⟩, ite_eq_left ⟨by omega, hk⟩]
      · rw [ite_eq_right (fun h => hlt h.1), ite_eq_right (fun h => by omega)]
    · rw [ite_eq_right (fun h => hk h.2), ite_eq_right (fun h => hk h.2)]

variable (P εp S ρ₀ π₀)

/-- **Correctness of the adaptive run.** If every physical record of the steps before `t ≤ T`
decodes correctly, then after `t` steps every block is the encoded actual logical state with
exactly the errors of the second block of the Bell pair of its last step, and the history of
decoded readouts is the history of actual logical outcomes. -/
theorem run_eq (hρ : ∀ t b, ρ₀ t b ∈ N n) (hπ : ∀ t b, π₀ t b ∈ N n) :
    ∀ t ≤ T, (∀ r : TRc T k, (r.1 : ℕ) < t → Phys P r → decR P εp S r = some 0) →
      run P εp S rep ρ₀ π₀ C t = (prevN S t, ideal P ρ₀ t)
  | 0, _, _ => by
    refine Prod.ext ?_ ?_
    · funext b
      simp [run, prevN]
    · funext s b
      simp [run, ideal]
  | t + 1, ht, h => by
    have ht' : t < T := by omega
    have ih := run_eq hρ hπ t ht'.le fun r hr hp => h r (by omega) hp
    simp only [run, dite_eq_left ht', ih, prevN_eq_prevT S ht']
    refine Prod.ext ?_ ?_
    · funext b
      refine (outF_eq (C := C) (rep := rep) hρ hπ _ ⟨t, ht'⟩ b
        (h _ (Nat.lt_succ_self t) (Or.inl rfl)) fun hk =>
          h _ (Nat.lt_succ_self t) (Or.inr hk)).trans ?_
      simp only [prevN]
      rw [dite_eq_left ⟨Nat.succ_pos t, ht⟩]
      rfl
    · exact updH_eq hρ hπ ht' fun b => h _ (Nat.lt_succ_self t) (Or.inl rfl)

/-- **Every decoded record of a successful run is the actual logical outcome.** -/
theorem dv_eq (hρ : ∀ t b, ρ₀ t b ∈ N n) (hπ : ∀ t b, π₀ t b ∈ N n)
    (hs : ∀ r, Phys P r → decR P εp S r = some 0) (r : TRc T k) (hr : Phys P r) :
    dv P εp S ρ₀ π₀ (run P εp S rep ρ₀ π₀ C r.1).1 r =
      some (L n (if r.2.2 then π₀ r.1 r.2.1 else ρ₀ r.1 r.2.1)) := by
  obtain ⟨t, b, s⟩ := r
  rw [run_eq P εp S rep ρ₀ π₀ C hρ hπ t t.isLt.le fun r _ hp => hs r hp, prevN_eq_prevT S t.isLt]
  exact dv_of_decR hρ hπ t b s (hs _ hr)

/-- **Every adaptive choice of a successful run is the ideal one**: the logical Clifford applied
at step `t` to slot `b` is the one chosen from the actual logical outcomes. -/
theorem choice_eq (hρ : ∀ t b, ρ₀ t b ∈ N n) (hπ : ∀ t b, π₀ t b ∈ N n)
    (hs : ∀ r, Phys P r → decR P εp S r = some 0) (t : Fin T) (b : Fin k) :
    C t b (run P εp S rep ρ₀ π₀ C t).2 = C t b (ideal P ρ₀ t) := by
  rw [run_eq P εp S rep ρ₀ π₀ C hρ hπ t t.isLt.le fun r _ hp => hs r hp]

/-- **Classically controlled decisions are the ideal ones**: any function of the decoded
history (for instance the acceptance of a logical verification or distillation round) takes on a
successful run, after `t ≤ T` steps, the value it takes on the actual logical outcomes. -/
theorem postselect_eq {α : Type*} (F : Hist n T k → α) (hρ : ∀ t b, ρ₀ t b ∈ N n)
    (hπ : ∀ t b, π₀ t b ∈ N n) (hs : ∀ r, Phys P r → decR P εp S r = some 0) {t : ℕ}
    (ht : t ≤ T) :
    F (run P εp S rep ρ₀ π₀ C t).2 = F (ideal P ρ₀ t) := by
  rw [run_eq P εp S rep ρ₀ π₀ C hρ hπ t ht fun r _ hp => hs r hp]

end Run

/-! ### The threshold theorem of the scheme -/

section Scheme

variable {w : Finset (TL σ n T k) → ℝ} {p : TL σ n T k → ℝ} {q : ℝ}
  {real : Finset (TL σ n T k) → (TL σ n T k → V) × (FI T k → Adv σ n)}

open scoped Classical in
/-- **The threshold theorem of Knill's scheme for adaptive computations fed by the nested
factories.** Under local stochastic noise of rate at most `q` per location (of all the factories
of all levels and of the computation), every physical record of a run of `T` steps on `k` slots of
level-`n` blocks decodes correctly except with probability at most `2 T k X_n`,
`X_n = (kb c d r n).1`, `c = 6 recB`, `d = 6 recB ^ 2`, `r = (6 physB + 2) q`; and on that event,
for all actual logical outcomes `ρ₀`, `π₀`, after every step every block is the encoded actual
logical state with only the errors of the second block of its last Bell pair, the history of
decoded readouts is that of the actual logical outcomes, and every adaptive logical Clifford is
the ideal one. -/
theorem knill_scheme_threshold (P : Sch T k) (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2)
    (C : Ada n T k) {ρ₀ π₀ : Fin T → Fin k → Symp (Pos n) F2} (hρ : ∀ t b, ρ₀ t b ∈ N n)
    (hπ : ∀ t b, π₀ t b ∈ N n) (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
        2 * T * k * (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) n).1 ∧
      ∀ Ψ, Success P (real Ψ).1 (real Ψ).2 →
        (∀ t ≤ T, run P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t =
          (prevN (dl (real Ψ).1 (real Ψ).2) t, ideal P ρ₀ t)) ∧
        ∀ (t : Fin T) (b : Fin k),
          C t b (run P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t).2 =
            C t b (ideal P ρ₀ t) :=
  ⟨prob_fail_le P hw hq hq0 hreal, fun _ hs =>
    ⟨fun t ht => run_eq P _ _ rep ρ₀ π₀ C hρ hπ t ht fun r _ hp => hs r hp,
      choice_eq P _ _ rep ρ₀ π₀ C hρ hπ hs⟩⟩

open scoped Classical in
/-- **The threshold of Knill's scheme at odd levels**: with `κ = kκ c d`, if `κ (4 + d) r ≤ 1`, a
run on level-`(2 K + 1)` blocks fails with probability at most
`2 T k (κ (4 + d) r) ^ (2 ^ K) / κ`, and otherwise it is correct (`knill_scheme_threshold`). -/
theorem knill_scheme_threshold_odd (K : ℕ) (hn : n = 2 * K + 1) (P : Sch T k)
    (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ)
    (hr1 : kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) *
      ((4 + (6 * recB σ ^ 2 : ℕ)) * ((6 * physB σ + 2) * q)) ≤ 1) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
      2 * T * k * ((kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) *
        ((4 + (6 * recB σ ^ 2 : ℕ)) * ((6 * physB σ + 2) * q))) ^ (2 ^ K) /
        kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ)) :=
  prob_fail_odd_le P K hn hw hq hq0 hreal hr1

open scoped Classical in
/-- **The threshold theorem of Knill's scheme with an explicit threshold** (three-step encoders,
`e = 2`): for every rate `q ≤ 10 ^ (-42)` per location, a run on level-`(2 K + 1)` blocks fails
with probability at most `2 T k (κ (4 + d) r) ^ (2 ^ K) / κ`, and on the complementary event it
is correct and every adaptive choice is the ideal one. -/
theorem knill_scheme_threshold_e2 (K : ℕ) (hn : n = 2 * K + 1) (he : σ.e = 2) (P : Sch T k)
    (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2) (C : Ada n T k)
    {ρ₀ π₀ : Fin T → Fin k → Symp (Pos n) F2} (hρ : ∀ t b, ρ₀ t b ∈ N n)
    (hπ : ∀ t b, π₀ t b ∈ N n) (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1 / 10 ^ 42) (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
        2 * T * k * ((kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) *
          ((4 + (6 * recB σ ^ 2 : ℕ)) * ((6 * physB σ + 2) * q))) ^ (2 ^ K) /
          kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ)) ∧
      ∀ Ψ, Success P (real Ψ).1 (real Ψ).2 →
        (∀ t ≤ T, run P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t =
          (prevN (dl (real Ψ).1 (real Ψ).2) t, ideal P ρ₀ t)) ∧
        ∀ (t : Fin T) (b : Fin k),
          C t b (run P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) rep ρ₀ π₀ C t).2 =
            C t b (ideal P ρ₀ t) :=
  ⟨knill_scheme_threshold_odd K hn P hw hq hq0 hreal (threshold_e2 σ he hq1),
    (knill_scheme_threshold P rep C hρ hπ hw hq hq0 hreal).2⟩

end Scheme

/-! ### Magic-state injection -/

section Magic

open scoped Classical in
/-- **The frame action of the logical phase gate `S` on the logical qubit `a`** of a block:
`X_a ↦ X_a Z_a`, `Z_a ↦ Z_a`, the other qubit fixed. -/
noncomputable def sAct (a : KA n) : Symp (KA n) F2 →ₗ[F2] Symp (KA n) F2 where
  toFun v := Sum.elim (fun a' => v (.inl a'))
    (fun a' => v (.inr a') + if a' = a then v (.inl a) else 0)
  map_add' v w := by
    funext s
    rcases s with a' | a'
    · rfl
    · simp only [Sum.elim_inr, Pi.add_apply]
      split_ifs <;> abel
  map_smul' c v := by
    funext s
    rcases s with a' | a'
    · rfl
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring

theorem sAct_inl (a a' : KA n) (v : Symp (KA n) F2) : sAct a v (.inl a') = v (.inl a') := rfl

theorem sAct_inr_self (a : KA n) (v : Symp (KA n) F2) :
    sAct a v (.inr a) = v (.inr a) + v (.inl a) := by
  simp [sAct]

/-- **A `T` injection** (the gadget of `GateTeleportation.tGate_teleportation`) on the logical
qubit `a` of the data slot `d`, with the slot `m` holding the encoded magic state: at step `t`
the transversal `CNOT` `d → m`, the data slot teleported and the magic slot read out; at step
`t'= t + 1` the data slot teleported through the Bell pair twisted by the logical `S` on qubit
`a` exactly when the decoded readout of qubit `a` of the magic slot is `1`. -/
structure TInj (P : Sch T k) (C : Ada n T k) (t t' : Fin T) (d m : Fin k) (a : KA n) : Prop where
  succ : (t' : ℕ) = t + 1
  cn : P.cn t = some (d, m)
  kd_d : P.kd t d = false
  kd_m : P.kd t m = true
  kd_d' : P.kd t' d = false
  corr : ∀ h : Hist n T k, C t' d h = if h t m (.inl a) = 1 then sAct a else LinearMap.id

variable {P : Sch T k} {εp : TP n T k → V} {S : FI T k → Del n}
  {rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2} {ρ₀ π₀ : Fin T → Fin k → Symp (Pos n) F2}
  {C : Ada n T k}

/-- **Magic-state injection is correct on a successful run.** The decoded readout of the magic
slot is its actual logical outcome; the correction applied to the data slot is the logical `S`
on qubit `a` exactly when the actual outcome of qubit `a` is `1`, the choice of
`GateTeleportation.tGateCorr`; and after the correction the data block is the encoded actual
logical state with only the errors of its Bell pair. With the exact identity
`GateTeleportation.tGate_teleportation`, the logical gate performed is `T`. -/
theorem tInj_correct {t t' : Fin T} {d m : Fin k} {a : KA n} (hT : TInj P C t t' d m a)
    (hρ : ∀ t b, ρ₀ t b ∈ N n) (hπ : ∀ t b, π₀ t b ∈ N n)
    (hs : ∀ r, Phys P r → decR P εp S r = some 0) :
    dv P εp S ρ₀ π₀ (run P εp S rep ρ₀ π₀ C t).1 (t, m, false) = some (L n (ρ₀ t m)) ∧
      C t' d (run P εp S rep ρ₀ π₀ C t').2 =
        (if L n (ρ₀ t m) (.inl a) = 1 then sAct a else LinearMap.id) ∧
      (run P εp S rep ρ₀ π₀ C (t' + 1)).1 d = (S (t', d)).dB := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using dv_eq P εp S rep ρ₀ π₀ C hρ hπ hs (t, m, false) (Or.inl rfl)
  · rw [choice_eq P εp S rep ρ₀ π₀ C hρ hπ hs, hT.corr]
    have hi : ideal P ρ₀ t' t m = L n (ρ₀ t m) := by
      simp only [ideal, hT.kd_m, and_true]
      rw [ite_eq_left (by rw [hT.succ]; exact Nat.lt_succ_self _)]
    rw [hi]
  · have ht : (t' : ℕ) + 1 ≤ T := t'.isLt
    rw [run_eq P εp S rep ρ₀ π₀ C hρ hπ _ ht fun r _ hp => hs r hp]
    simp only [prevN]
    rw [dite_eq_left ⟨Nat.succ_pos _, ht⟩]
    rfl

/-- **The hypotheses are satisfiable**: a `T` injection exists on two slots and two steps, for
every logical qubit. -/
theorem instance_run (a : KA n) : ∃ (P : Sch 2 2) (C : Ada n 2 2), TInj P C 0 1 0 1 a :=
  ⟨⟨fun t => if t = 0 then some (0, 1) else none, fun t b => decide (t = 0 ∧ b = 1)⟩,
    fun t b h => if t = 1 ∧ b = 0 then (if h 0 1 (.inl a) = 1 then sAct a else LinearMap.id)
      else LinearMap.id,
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩

end Magic

/-! ### A fault-free run succeeds -/

section FaultFree

/-- Without physical faults the failure rates vanish at every level. -/
theorem kb_zero_rate (c d : ℝ) : ∀ m, kb c d 0 m = (0, 0)
  | 0 => rfl
  | m + 1 => by
    rw [kb_succ]
    have hX : kX c d 0 m = 0 := by
      unfold kX
      split_ifs
      · rfl
      · rw [kb_zero_rate c d m, mul_zero]
    have hZ : kZ c d 0 m = 0 := by
      unfold kZ
      split_ifs
      · rfl
      · rw [kb_zero_rate c d m, mul_zero]
    rw [hX, hZ]
    rcases m with _ | m <;> simp [topE]

open scoped Classical in
/-- **A fault-free run succeeds**: with no physical fault and zero adversarial data, every record
of the computation (and so every physical record) decodes correctly. In particular the event of
`KnillConcat.Top.knill_scheme_threshold` on which the run is correct is not empty. The proof is
the threshold theorem at rate `0`. -/
theorem success_zero (σ : Sched) (n : ℕ) (P : Sch T k) :
    Success P (0 : TL σ n T k → V) (fun _ => advZero (σ := σ) n) := by
  by_contra hns
  have hw := isLocalStochastic_faultWeight (fun _ : TL σ n T k => le_refl (0 : ℝ))
    (fun _ => zero_le_one)
  have h := prob_fail_le P (real := realZero σ n T k) hw (fun _ => le_refl _) le_rfl
    (fun _ _ h => absurd rfl h)
  rw [mul_zero, kb_zero_rate] at h
  have hall : (univ.filter fun Ψ : Finset (TL σ n T k) =>
      ¬ Success P (realZero σ n T k Ψ).1 (realZero σ n T k Ψ).2) = univ :=
    filter_true_of_mem fun _ _ => hns
  rw [hall, hw.sum_eq_one] at h
  norm_num at h

/-- **The fault-free run is correct**: after every step every block carries exactly the (zero)
errors of its Bell pair and the history of decoded readouts is that of the actual logical
outcomes. -/
theorem run_zero (σ : Sched) (n : ℕ) (P : Sch T k) (rep : Symp (KA n) F2 →ₗ[F2] Symp (Pos n) F2)
    (C : Ada n T k) {ρ₀ π₀ : Fin T → Fin k → Symp (Pos n) F2} (hρ : ∀ t b, ρ₀ t b ∈ N n)
    (hπ : ∀ t b, π₀ t b ∈ N n) {t : ℕ} (ht : t ≤ T) :
    run P (εP (0 : TL σ n T k → V)) (dl (0 : TL σ n T k → V) fun _ => advZero (σ := σ) n)
        rep ρ₀ π₀ C t =
      (prevN (dl (0 : TL σ n T k → V) fun _ => advZero (σ := σ) n) t, ideal P ρ₀ t) :=
  run_eq P _ _ rep ρ₀ π₀ C hρ hπ t ht fun r _ hp => success_zero σ n P r hp

end FaultFree

end Top

end KnillConcat
