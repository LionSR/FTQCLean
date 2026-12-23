/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Feed

/-!
# Resolution of a clean feed-forward instrument

A clean physical branch fixes a particular input report. This matters
when the position of a remaining error depends on the syndrome. A
sum over reports could lose that information.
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

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M] [Fintype I] [DecidableEq I]
  [DecidableEq X] [DecidableEq Y] (f : Decision I X Y)

omit [DecidableEq X] [DecidableEq Y] in
theorem private_letter (i : I) {B : Matrix X (X × Bundle I Y) ℂ}
    (h : (decisionLane L M f i).act 0 B) :
    ∃ v, ∀ (x z : X) (t : Bundle I Y), t.1 ≠ v → B x (z, t) = 0 := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  let := L.unpack.symm.decidableEq
  let := M.unpack.symm.decidableEq
  obtain ⟨A, D, ha, hd, rfl⟩ := Program.seq_clean h
  obtain ⟨c, rfl⟩ := wait_line (applyPrivate L M f i)
    (reversible_line _ (moveData f i)) _ A ha
  obtain ⟨t, rfl⟩ := release_matrix _ _ hd
  refine ⟨t.1, ?_⟩
  intro x z u hne
  rw [Matrix.mul_smul, Matrix.smul_apply, post_perm]
  have he : t ≠ u := fun h => hne (congrArg Prod.fst h.symm)
  change c * (if x = f i u.2 z ∧ t = u then (1 : ℂ) else 0) = _
  rw [ite_eq_right (fun h => he h.2), mul_zero]

variable [Nonempty I]

omit [Occupied L] [Occupied M] [Nonempty I] [DecidableEq I] in
theorem fork_tensor : Matrix.piKron (fun _ : I =>
    columnsOf fun z : X × Y => (z.1, identical I z.2)) =
    columnsOf (fun z : I → X × Y => fun i => ((z i).1, identical I (z i).2)) := by
  ext x y
  exact delta_product x (fun i => ((y i).1, identical I (y i).2))

omit [DecidableEq X] in
theorem feed_support {V : Matrix (I → X) (I → X × Y) ℂ}
    (h : (feed L M f).act 0 V) : ∃ r, ∀ v ≠ r, cols V v = 0 := by
  let := L.unpack.symm.decidableEq
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨B, hb', rfl⟩ := Program.route_act hb
  obtain ⟨z, rfl⟩ := (forkBank L M I).line_all (fun _ => fork_line L M I) A ha
  obtain ⟨D, hd, rfl⟩ := (privateBank L M f).quiet hb'
  choose r hr using fun i => private_letter L M f i (hd i)
  refine ⟨r, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  ext x y
  rw [fork_tensor, Matrix.mul_smul, cols, Matrix.submatrix_apply, Matrix.smul_apply,
    post_map, Matrix.submatrix_apply, Matrix.piKron_apply]
  refine (congrArg (fun w => z • w) (prod_eq_zero (mem_univ i) ?_)).trans (smul_zero _)
  exact hr i (x i) (y i) (v i, v) hi

theorem feed_resolved [Fintype X] [Fintype Y]
    {V : Matrix (I → X) (I → X × Y) ℂ} (h : (feed L M f).act 0 V)
    (U : Matrix (I → X × Y) J ℂ) :
    ∃ (r : I → Y) (c : ℂ), V * U = c • (decided f r * rows U r) := by
  obtain ⟨r, hr⟩ := feed_support L M f h
  obtain ⟨s, hs, hu⟩ := feed_spread L M f h
  have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
  subst s
  have ht := response_reliable (t := ∅) (hu r) (by simpa using reliable_empty f r)
    (r := r) (fun _ _ => rfl) (E := fun _ => 1) (fun _ _ => rfl) (rows U r)
  rw [Finset.empty_union, Matrix.piKron_one, Matrix.one_mul] at ht
  obtain ⟨c, hc⟩ := empty_window ht
  refine ⟨r, c, ?_⟩
  rw [resolve, Finset.sum_eq_single r]
  · exact hc
  · intro v _ hv
    rw [hr v hv, Matrix.zero_mul]
  simp

end

end FTQCLean.AharonovBenOr.PolynomialMachine
