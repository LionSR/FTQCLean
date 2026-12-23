/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ParallelRuns
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Naming

/-!
# The affected output lane is fixed by the occurrence labels before the noise choices
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

def Fixed (u : Script G S S) (v : Script G (grid A S) (grid A S)) :=
  ∀ {m : ℕ} (e : (Script.tag v).keys → Fin m) (a : Fin m → Bool),
    let z := Script.name v e
    ∃ w : A → ℕ, (∑ i, w i) = z.fired a ∧
      ∀ (d : Hardware G (Fin m)) (j : (z.run a d).Index),
        ∃ H : A → Act Q S S, (∀ i, Branch u (w i) (H i)) ∧
          blocks ((z.run a d).op j) = bank H

variable {u : Net G (Fin m) S S}

theorem fixed_one (u : Net G (Fin m) S S) :
    Fixed u.forget (Panel.single u (fun _ _ => ())).net := by
  intro r e a z
  refine ⟨fun _ => z.fired a, ?_, ?_⟩
  · change (∑ _ : Unit, z.fired a) = _
    rw [Fintype.sum_unique]
  intro d j
  have hh := z.run_branch a d j
  rw [show z.forget = _ from Script.name_forget _ _] at hh
  obtain ⟨M, hm, he⟩ := hh
  refine ⟨fun _ => M, fun _ => hm, ?_⟩
  rw [he]
  exact (one_bank (Q := words S Q) (X := words S Q) M).symm

theorem Fixed.pair
    {v : Panel u (B := A) (J := Unit) (fun _ _ => ())}
    {z : Panel u (B := B) (J := Unit) (fun _ _ => ())}
    (hv : Fixed u.forget v.net) (hz : Fixed u.forget z.net) :
    Fixed u.forget (Panel.pair (B := A) (C := B) (fun _ _ => ()) v z).net := by
  intro r e a
  let a₁ := Script.name v.net (fun i => e (.inl i))
  let a₂ := Script.name z.net (fun i => e (.inr i))
  have he : Script.name (Panel.pair (B := A) (C := B) (fun _ _ => ()) v z).net e =
      (a₁.both a₂).wires (splitGrid A B S) (splitGrid A B S) :=
    congrArg (fun t => Net.wires t (splitGrid A B S) (splitGrid A B S))
      (Script.name_pair v.net z.net e)
  rw [he]
  obtain ⟨w, hw, hL⟩ := hv (fun i => e (.inl i)) a
  obtain ⟨t, ht, hR⟩ := hz (fun i => e (.inr i)) a
  refine ⟨Sum.elim w t, ?_, ?_⟩
  · change (∑ i : A ⊕ B, Sum.elim w t i) = _
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) hw ht).trans (by
      simp only [a₁, a₂, Net.fired, Net.events, List.filter_append, List.length_append])
  intro d j
  obtain ⟨L, hl, h₁⟩ := hL d j.1
  obtain ⟨R, hr, h₂⟩ := hR d j.2
  refine ⟨Sum.elim L R, ?_, ?_⟩
  · rintro (i | i)
    · exact hl i
    exact hr i
  exact (congrArg₂ beside h₁ h₂).trans (beside_bank (Q := words S Q) (X := words S Q) L R)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
