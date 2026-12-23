/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Selection

/-!
# A single arbitrary bad source on the clean verification path

The observed record is fixed by the physical release operators. It
therefore determines a common support even if different records would
have located different erroneous sites.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

local notation "Pairs" => (I → κ × κ)
local notation "Records" => (I → TripleField p)
local notation "Words" => (I → FiveField p)
local notation "χ" => QuditPauli.phaseChar p

variable {C : LinearCode (ZMod p) I} {a : Lot I p}

theorem kept_product {s : Finset I} {A : SeedColumn I p}
    (ha : A ∈ Window s (uniformColumn C)) (B : SeedColumn I p) (v : Wd) :
    rows (zipped A B) v ∈ Window s (uniformColumn C) := by
  have he : rows (zipped A B) v = B v () • A := by
    ext x j
    exact mul_comm _ _
  rw [he]
  exact Submodule.smul_mem _ _ ha

theorem selected_rows (h : AtMostOne C a) (r : Records) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ y, rows (decided (selectPair C) r *
      rows (examined a.state) r) y ∈ Window s (uniformColumn C) := by
  rw [examined_rows]
  by_cases hr : Accepted C r
  · obtain ⟨s, hs, ha⟩ := accepted_candidate h hr
    rw [accept_map hr]
    exact ⟨s, hs, fun y => kept_product ha _ y⟩
  rw [reject_map hr]
  refine ⟨∅, by simp, ?_⟩
  rcases h with ⟨hm, hc⟩ | ⟨hf, _⟩
  · have hz : candidate a r = 0 :=
      of_not_not fun hn => hr (accept_view hm hc hn (s := ∅) (by simp) (fun _ _ => rfl))
    intro y
    rw [hz]
    convert (Window ∅ (uniformColumn C)).zero_mem using 1
    ext
    simp [rows, zipped]
  obtain ⟨c, he⟩ := hf
  rw [he]
  exact kept_product (Submodule.smul_mem _ _ (window_unit _ _)) _

variable [Nonempty I]

def validate (C : LinearCode κ I) :
    Program G₁ ((five p).many I) ((duo p).many I) :=
  (testColumns I p).seq (feed (duo p) (triple p) (selectPair C))

theorem validated_rows (h : AtMostOne C a) {M} (hm : (validate C).act 0 M) :
    ∃ s : Finset I, s.card ≤ 1 ∧ ∀ y,
      rows (M * a.state) y ∈ Window s (uniformColumn C) := by
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean hm
  obtain ⟨u, hu⟩ := Moves.line (test_moves a.state 1) ha
  obtain ⟨r, v, hv⟩ := feed_resolved (duo p) (triple p) (selectPair C) hb (examined a.state)
  obtain ⟨s, hs, ht⟩ := selected_rows h r
  rw [Matrix.mul_assoc, hu, Matrix.mul_smul, hv]
  exact ⟨s, hs, fun y => Submodule.smul_mem _ u (Submodule.smul_mem _ v (ht y))⟩

theorem validate_moves :
    Moves (validate C) 1 (idealLot C)
      (besideFresh (uniformColumn C) (uniformColumn C)) :=
  Moves.seq (test_moves _ _) (feed_moves _ _ _ (checks_effective C))

end

end FTQCLean.AharonovBenOr.PolynomialMachine
