/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftStep

/-!
# The lifting step of Lemma 15.7: first tools for binary symplectic paths

`FTQCLean.FT.Tower.CoherentCliffordLiftStep` reduces the lifting step of Lemma 15.7 to
`QCoh.LiftSymp`, a statement about binary symplectic paths (`QCoh.SPath`) on the Steane gadgets.
This file collects the first general tools for constructing such paths.

## Main statements

* `QCoh.spath_append`: paths compose along concatenated programs.
* `QCoh.spath_of_zero` (**the trivial frame passes everywhere**): bits vanishing on the qubits of
  every location of a program pass through it unchanged with no flip, whatever locations are
  avoided. This is the lift inside the blocks of the bad locations of `D` (where the stabilizer
  of `D` is trivial) and on idle qubits.
* `QCoh.spath_frame`: a path changes no bit outside the qubits of its locations.
* `QCoh.exists_level_statDist_le_of_liftSymp` (**Theorem 15.5 as a statistical distance for
  every Clifford circuit from the binary lifting step** `∀ k, QCoh.LiftSymp (towerS C k)`), with
  `QCoh.liftSymp_of_prog_eq_nil` (the hypothesis is satisfiable).
* `QCoh.line`, `QCoh.two_lines_avoid`, `QCoh.exists_line_avoid` (**two Fano lines avoid any two
  positions**): for any two positions of a Steane block, two distinct Hamming codewords of
  weight three (lines of the Fano plane, representatives of the logical operators) vanish on
  both; this is how a representative is chosen to avoid the faults of the two fault paths in a
  good exRec.

## What remains

`QCoh.LiftSymp (towerS C k)` for every `k` (under `PrepFirstH`, which the tower satisfies): a
statement about binary vectors on the ideal Steane gadgets. The intended construction: one Fano
line per good exRec (`QCoh.two_lines_avoid`), used as the representative of both `X̄` and `Z̄`
on all its blocks (so that the transversal `CNOT`, `H`, `S`, `S†` gadgets map encoded bits to
encoded bits); the data frame of a preparation sourced from a copy of `P0` with a fault-free
encoder (one of the three); the change of line between consecutive exRecs injected at the EC
gadget between them (`Z` simplex words from the `|+̄⟩` ancilla of the first half, `X` simplex
words from the `|0̄⟩` ancilla of the second half, each from the copy `A` of its `P0` only), and
no change where that encoder is faulty: the exRecs joined by such ECs form paths (each blocking
fault spends one fault of a good exRec), whose union carries at most two positional faults, so
one line serves the whole path. The bad locations of `D` lie in `Ψ`, where the path of `D` is
trivial and `QCoh.spath_of_zero` applies.
Record flips are then codeword shaped: Hamming codewords of the lines on the transversal
measurements, simplex words of the injections on the comparisons.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7), Section 13.1.2 (the Steane code and its transversal gates).
-/

open Finset

namespace QCoh

open CSSTower HTower STower

section Kit

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **Paths compose** along concatenated programs. -/
theorem spath_append (β h p : L → Bool) (A : Finset L) (F : L → Bool) :
    ∀ (P P' : List (L × Op Q)) (w w' w'' : (Q → F2) × (Q → F2)),
      SPath β h p A P w w' F → SPath β h p A P' w' w'' F → SPath β h p A (P ++ P') w w'' F
  | [], P', w, w', w'', h1, h2 => by
    change w' = w at h1
    subst h1
    exact h2
  | y :: P, P', w, w', w'', h1, h2 => by
    rw [List.cons_append]
    by_cases hy : y.1 ∈ A
    · simp only [SPath, hy, ↓reduceIte] at h1 ⊢
      exact ⟨h1.1, h1.2.1, spath_append β h p A F P P' w w' w'' h1.2.2 h2⟩
    · simp only [SPath, hy, ↓reduceIte] at h1 ⊢
      obtain ⟨w₁, hs, hP⟩ := h1
      exact ⟨w₁, hs, spath_append β h p A F P P' w₁ w' w'' hP h2⟩

/-- The bits vanish on the qubits of a location. -/
def ZeroOn (w : (Q → F2) × (Q → F2)) (op : Op Q) : Prop :=
  ∀ q ∈ opSupp op, w.1 q = 0 ∧ w.2 q = 0

/-- **A symplectic step of bits vanishing on the qubits of the location**: no flip, no change. -/
theorem sstep_of_zero (β h p : Bool) (op : Op Q) (w : (Q → F2) × (Q → F2))
    (hw : ZeroOn w op) : SStep β h p op w w false := by
  cases op with
  | prep q =>
    obtain ⟨h1, h2⟩ := hw q (by simp [opSupp])
    refine ⟨?_, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    · cases β <;> simp [h1, h2] <;> rfl
    · cases β <;> simp [h1, h2]
  | meas q =>
    obtain ⟨h1, h2⟩ := hw q (by simp [opSupp])
    refine ⟨?_, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    · cases β <;> simp [h1, h2] <;> rfl
    · cases β <;> simp
  | cnot c t hct =>
    obtain ⟨c1, c2⟩ := hw c (by simp [opSupp])
    obtain ⟨t1, t2⟩ := hw t (by simp [opSupp])
    refine ⟨rfl, ?_⟩
    obtain ⟨x, z⟩ := w
    simp only at c1 c2 t1 t2
    cases β <;> simp [cxz, c1, c2, t1, t2]
  | wait q =>
    obtain ⟨h1, h2⟩ := hw q (by simp [opSupp])
    refine ⟨rfl, ?_⟩
    obtain ⟨x, z⟩ := w
    simp only at h1 h2
    cases p
    · cases h
      · rfl
      · simp [hxz, h1, h2]
    · simp [sxz, h1]

/-- **The trivial frame passes everywhere**: bits vanishing on the qubits of every location of a
program pass through it unchanged, with no flip, whatever locations are avoided. -/
theorem spath_of_zero (β h p : L → Bool) (A : Finset L) (F : L → Bool) :
    ∀ (P : List (L × Op Q)) (w : (Q → F2) × (Q → F2)), (∀ y ∈ P, ZeroOn w y.2) →
      (∀ y ∈ P, F y.1 = false) → SPath β h p A P w w F
  | [], _, _, _ => rfl
  | y :: P, w, hw, hF => by
    unfold SPath
    have ih := spath_of_zero β h p A F P w (fun z hz => hw z (List.mem_cons_of_mem _ hz))
      (fun z hz => hF z (List.mem_cons_of_mem _ hz))
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte]
      exact ⟨hF y List.mem_cons_self, hw y List.mem_cons_self, ih⟩
    · simp only [hy, ↓reduceIte]
      refine ⟨w, ?_, ih⟩
      rw [hF y List.mem_cons_self]
      exact sstep_of_zero _ _ _ _ w (hw y List.mem_cons_self)

/-- A symplectic step changes no bit outside the qubits of its location. -/
theorem sstep_frame {β h p : Bool} {op : Op Q} {w w' : (Q → F2) × (Q → F2)}
    {a : Bool} (hs : SStep β h p op w w' a) (j : Q) (hj : j ∉ opSupp op) :
    w'.1 j = w.1 j ∧ w'.2 j = w.2 j := by
  cases op with
  | prep q => exact hs.2.1 j fun e => hj (by simp [opSupp, e])
  | meas q => exact hs.2.1 j fun e => hj (by simp [opSupp, e])
  | cnot c t hct =>
    obtain ⟨-, rfl⟩ := hs
    have hc : j ≠ c := fun e => hj (by simp [opSupp, e])
    have ht : j ≠ t := fun e => hj (by simp [opSupp, e])
    cases β <;> simp [cxz, hc, ht]
  | wait q =>
    obtain ⟨-, rfl⟩ := hs
    have hq : j ≠ q := fun e => hj (by simp [opSupp, e])
    cases p
    · cases h
      · exact ⟨rfl, rfl⟩
      · simp [hxz, hq]
    · simp [sxz, hq]

/-- **A path changes no bit outside the qubits of its locations.** -/
theorem spath_frame (β h p : L → Bool) (A : Finset L) (F : L → Bool) (j : Q) :
    ∀ (P : List (L × Op Q)) (w w' : (Q → F2) × (Q → F2)), SPath β h p A P w w' F →
      (∀ y ∈ P, j ∉ opSupp y.2) → w'.1 j = w.1 j ∧ w'.2 j = w.2 j
  | [], w, w', hP, _ => by
    change w' = w at hP
    subst hP
    exact ⟨rfl, rfl⟩
  | y :: P, w, w', hP, hj => by
    unfold SPath at hP
    have hj' : ∀ z ∈ P, j ∉ opSupp z.2 := fun z hz => hj z (List.mem_cons_of_mem _ hz)
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at hP
      exact spath_frame β h p A F j P w w' hP.2.2 hj'
    · simp only [hy, ↓reduceIte] at hP
      obtain ⟨w₁, hs, hP⟩ := hP
      obtain ⟨e1, e2⟩ := spath_frame β h p A F j P w₁ w' hP hj'
      obtain ⟨f1, f2⟩ := sstep_frame hs j (hj y List.mem_cons_self)
      exact ⟨e1.trans f1, e2.trans f2⟩

end Kit

/-! ### Representatives avoiding two positions -/

/-- **The seven lines of the Fano plane**: the Hamming codewords of weight three. -/
def line : Fin 7 → W7 :=
  ![![true, true, true, false, false, false, false],
    ![true, false, false, true, true, false, false],
    ![true, false, false, false, false, true, true],
    ![false, true, false, true, false, true, false],
    ![false, true, false, false, true, false, true],
    ![false, false, true, true, false, false, true],
    ![false, false, true, false, true, true, false]]

/-- The lines are Hamming codewords of odd parity: representatives of the logical operators. -/
theorem line_exact : ∀ k, Exact (line k) true := by
  decide

theorem line_injective : Function.Injective line := by
  intro k k' h
  revert k k'
  decide

/-- **Two Fano lines avoid any two positions**: for any two positions of a Steane block, two
distinct lines (Hamming codewords of weight three, representatives of the logical operators)
vanish on both. -/
theorem two_lines_avoid : ∀ i j : Fin 7, ∃ k k', k ≠ k' ∧ line k i = false ∧ line k j = false ∧
    line k' i = false ∧ line k' j = false := by
  decide

/-- **A representative of the logical operators avoiding any two positions.** -/
theorem exists_line_avoid (i j : Fin 7) : ∃ u : W7, Exact u true ∧ u i = false ∧ u j = false := by
  obtain ⟨k, -, -, h1, h2, -, -⟩ := two_lines_avoid i j
  exact ⟨line k, line_exact k, h1, h2⟩

/-! ### Theorem 15.5 from the binary lifting step -/

section Final

variable {Out : Type}

/-- **Theorem 15.5 as a statistical distance, the threshold, for every Clifford circuit, from the
lifting step of binary symplectic paths through the Steane gadgets** (`QCoh.LiftSymp`, a
statement about binary vectors only). -/
theorem exists_level_statDist_le_of_liftSymp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype Out] [DecidableEq Out] [Nontrivial H]
    (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (hL : ∀ k, LiftSymp (towerS C k)) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (N : QNoise (towerS C L) H q₀), N.IsIsometric → N.BathIndep →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (N.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ ε :=
  exists_level_statDist_le_of_liftStab C hC (fun k => liftStab_of_liftSymp _ (hL k)) hq₀ hlt hε

/-- **The binary lifting step is satisfiable**: it holds for a circuit without locations. -/
theorem liftSymp_of_prog_eq_nil {D : STower.Circuit Out} (hD : D.prog = []) : LiftSymp D := by
  intro Ψ z₀ w F _ Φ Φ' _
  have hfix : D.fixC.prog = [] := by
    rw [STower.Circuit.fixC_prog, hD]
    rfl
  have hL : ∀ l : D.fixC.L, False := fun l => by
    have := D.fixC.complete l
    rw [hfix] at this
    exact List.not_mem_nil this
  have hK : ∀ k : Lnk D.fixC.prog, False := fun k => hL k.1.1
  refine ⟨(0, 0), 0, ?_, ⟨fun k => (hK k).elim, fun k => (hK k).elim, fun l => (hL l).elim,
    fun l => (hL l).elim, fun l => (hL l).elim⟩⟩
  rw [sft_fixC_prog_eq_nil hD]
  rfl

theorem liftSymp_towerS_of_prog_eq_nil {C : STower.Circuit Out} (hC : C.prog = []) (k : ℕ) :
    LiftSymp (towerS C k) :=
  liftSymp_of_prog_eq_nil (towerS_prog_eq_nil hC k)

end Final

end QCoh
