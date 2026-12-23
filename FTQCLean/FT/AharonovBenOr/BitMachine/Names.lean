/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Theorem
import FTQCLean.FT.AharonovBenOr.Gates.Names.TheoremEight

/-!
# Retokenizing the finite address book over a specified alphabet
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

open FinitePrecision

variable {m n d : ℕ} {H : Fin n → Matrix.unitaryGroup N ℂ} {e : Fin d ≃ N}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup N ℂ} {on : Fin m → Bool}

theorem tokens (ha : Addresses (Set.range H) e g A on) :
    ∃ f : List (Fin m) → List (Fin n), Primrec f ∧
      ∀ w, ((f w).map H).prod = (w.map A).prod := by
  have aux (i : Fin m) : ∃ t : List (Fin n), (t.map H).prod = A i := by
    cases hi : on i with
    | false => exact ⟨[], (ha.idle i hi).symm⟩
    | true =>
      obtain ⟨j, hj⟩ := ha.active i hi
      exact ⟨[j], by simp [hj]⟩
  choose f hf using aux
  refine ⟨fun w => w.flatMap f, ?_, ?_⟩
  · apply Primrec.list_flatMap Primrec.id
    apply Primrec₂.mk
    exact (Primrec.dom_finite f).comp Primrec.snd
  intro w
  change ((w.flatMap f).map H).prod = _
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, hf, ih, List.map_cons,
      List.prod_cons]

theorem radius_recip (k : ℕ) : radius k ≤ 1 / (k + 1 : ℝ) := by
  rw [radius, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show k + 1 ≤ 2 ^ k from Nat.lt_two_pow_self)

theorem computable_of_description {V : Un} (hq : Ready q g)
    (ha : Addresses (Set.range H) e g A on) {u : ℕ → Tape m d} (hc : Computable u)
    (h : ∀ k, (u k).1 = k ∧ ValidFor q e g V (u k)) :
    ∃ w : ℕ → List (Fin n), Computable w ∧ Approximates H V w := by
  obtain ⟨f, hf, he⟩ := tokens ha
  refine ⟨fun k => f (emit q on (u k)), hf.to_comp.comp ((emit_primrec q on).to_comp.comp hc),
    fun k => ?_⟩
  obtain ⟨z, hz, ha⟩ := ha.correct hq (h k).2
  rw [(h k).1] at ha
  exact ⟨z, hz, by rw [he]; exact ha.trans_le (radius_recip _)⟩

end

end FTQCLean.AharonovBenOr.GateNames
