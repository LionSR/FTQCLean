/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerMenu

/-!
# One cost polynomial for an infinite family of gates

The finite maximum is over pairs of arities. The gates themselves
can be parametrized by an infinite set.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Script

open Program

def Complete (G : Alphabet Q) := ∀ A B : Ports, ∃ w d : ℕ, Menu G A B w d

theorem uniform_nat {I : Type} [Finite I] {p : I → ℕ → ℕ → Prop}
    (h : ∀ i, ∃ w d, p i w d)
    (hm : ∀ i w d w' d', p i w d → w ≤ w' → d ≤ d' → p i w' d') :
    ∃ w d, ∀ i, p i w d := by
  let := Fintype.ofFinite I
  choose w d hh using h
  refine ⟨∑ i, w i, ∑ i, d i, fun i => hm i _ _ _ _ (hh i) ?_ ?_⟩
  · exact Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def ports (n : ℕ) : Ports := .of (Fin n)

theorem Complete.uniform (h : Complete G) (b : ℕ) :
    ∃ w d : ℕ, 0 < w ∧ ∀ {A B : Ports}, arity A B ≤ b → Menu G A B w d := by
  let p := fun i : Fin (b + 1) × Fin (b + 1) => Menu G (ports i.1) (ports i.2)
  obtain ⟨w, d, hwd⟩ := uniform_nat (p := p)
    (fun i => h _ _) (fun _ _ _ _ _ h => h.mono)
  refine ⟨w, d, (hwd (0, 0)).work, fun {A B} hab => ?_⟩
  let a : Fin (b + 1) := ⟨Fintype.card A, Nat.lt_succ_of_le (max_le_iff.mp hab).1⟩
  let c : Fin (b + 1) := ⟨Fintype.card B, Nat.lt_succ_of_le (max_le_iff.mp hab).2⟩
  exact (hwd (a, c)).wires (Fintype.equivFin A) (Fintype.equivFin B)

theorem place_ideal (u : Script G A B) (h : u.events.length ≤ s) :
    (u.place h).ideal = u.ideal := by
  calc
    _ = (u.place h).forget.ideal := (Net.ideal_index _ _).symm
    _ = _ := congrArg Net.ideal (u.place_forget h)

theorem Menu.clocked (h : Menu G A B w d) (ha : 0 < arity A B)
    (T : Device Q A B) (ht : T.IsTP) (hp : 0 < ε) (hb : ε ≤ 1) :
    let t := budget w d ε
    ∃ v : Net G (Fin (slots w t)) A B, v.events.Nodup ∧ v.Timed ∧
      v.ticks = t ∧ v.space ≤ w ∧ Diamond (v.ideal.map - T.map) ε := by
  intro t
  obtain ⟨v, hv, he⟩ := h.gates T ht ε hp hb
  obtain ⟨u, hu, hu', hm⟩ := hv.pad (h.rest ha)
  refine ⟨u.place hu.size, u.place_once _, (u.place_timed _).mpr hu.timed,
    (u.place_ticks _).trans hu', (u.place_space _).trans_le hu.space, ?_⟩
  rw [place_ideal, hm]
  exact he

end Script

end

end FTQCLean.AharonovBenOr.LevelReduction
