/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerPad

/-!
# Cost bounds uniform over bounded fan-in

Layouts with equivalent input and output wire sets can use the
same implementation and clock after relabelling the ports.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

def arity (A B : Ports) := max (Fintype.card A) (Fintype.card B)

def Alphabet.Bounded (G : Alphabet Q) (b : ℕ) :=
  ∀ g : G.Symbol, 0 < arity (G.input g) (G.output g) ∧ arity (G.input g) (G.output g) ≤ b

namespace Script

open Program

def Offers (G : Alphabet Q) (T : Device Q A B) (w d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ v : Script G A B, v.Charge w (budget w d ε) ∧
    Diamond (v.ideal.map - T.map) ε

structure Menu (G : Alphabet Q) (A B : Ports) (w d : ℕ) : Prop where
  work : 0 < w
  gates : ∀ T : Device Q A B, T.IsTP → Offers G T w d
  rest : 0 < arity A B → Pulse G A w ∨ Pulse G B w

theorem Offers.mono {T : Device Q A B} (h : Offers G T w d) (hw : w ≤ s)
    (hd : d ≤ t) : Offers G T s t := by
  intro ε hp hb
  obtain ⟨v, hv, he⟩ := h ε hp hb
  exact ⟨v, hv.mono hw (budget_mono hw hd hp le_rfl), he⟩

theorem Menu.mono (h : Menu G A B w d) (hw : w ≤ s) (hd : d ≤ t) :
    Menu G A B s t :=
  ⟨h.work.trans_le hw, fun T ht => (h.gates T ht).mono hw hd,
    fun hp => (h.rest hp).imp (fun u => u.mono hw) (fun u => u.mono hw)⟩

theorem Charge.wires {v : Script G A B} (h : v.Charge w t) (i : C ≃ A) (o : D ≃ B) :
    Charge (v.wires i o) w t := ⟨h.timed, h.space, h.time, h.size⟩

theorem Pulse.wires (h : Pulse G A w) (i : C ≃ A) : Pulse G C w := by
  obtain ⟨v, hv, ht, he⟩ := h
  refine ⟨v.wires i i, hv.wires i i, ht, ?_⟩
  change (v.ideal.reindex (move Q i) (move Q i)).map = _
  rw [← forward_route, he]
  apply LinearMap.ext
  intro M
  ext x y
  change M ((move Q i).symm ((move Q i) x)) ((move Q i).symm ((move Q i) y)) = M x y
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem Offers.wires {T : Device Q A B} (h : Offers G T w d) (i : C ≃ A) (o : D ≃ B) :
    Offers G (T.reindex (move Q i) (move Q o)) w d := by
  intro ε hp hb
  obtain ⟨v, hv, he⟩ := h ε hp hb
  exact ⟨v.wires i o, hv.wires i o, he.ports _ _ hp.le⟩

theorem Menu.wires (h : Menu G A B w d) (i : C ≃ A) (o : D ≃ B) : Menu G C D w d := by
  refine ⟨h.work, fun T ht => ?_, ?_⟩
  · have hh := (h.gates _ (ht.reindex (move Q i).symm (move Q o).symm)).wires i o
    have he : ((T.reindex (move Q i).symm (move Q o).symm).reindex
        (move Q i) (move Q o)) = T := by
      obtain ⟨I, p⟩ := T
      simp only [KrausFamily.reindex, Matrix.submatrix_submatrix, Equiv.symm_comp_self,
        Matrix.submatrix_id_id]
      rfl
    rwa [he] at hh
  rw [arity, Fintype.card_congr i, Fintype.card_congr o]
  exact fun hp => (h.rest hp).imp (fun a => a.wires i) (fun a => a.wires o)

end Script

end

end FTQCLean.AharonovBenOr.LevelReduction
