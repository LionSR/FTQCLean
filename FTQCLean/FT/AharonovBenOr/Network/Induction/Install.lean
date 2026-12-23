/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.CleanCut

/-!
# Joining two choices of local channels on disjoint occurrences

These choices are witnesses inside the proof of a linear-span fact.
The actual device still uses the one global replacement table chosen
for the observed physical fault record.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {J : Type}

namespace Hardware

open scoped Classical in
def setGate (g : G.Symbol) (T : Device Q (G.input g) (G.output g))
    (ht : T.IsTP) : Hardware G J where
  replace _ a := if e : a = g then e.symm ▸ T else G.gate a
  complete _ a := by
    split
    · subst a
      exact ht
    exact G.complete a

theorem setGate_here (j : J) (g : G.Symbol) (T : Device Q (G.input g) (G.output g))
    (ht : T.IsTP) : (setGate g T ht).replace j g = T := by
  classical
  simp [setGate]

open scoped Classical in
def splice (d e : Hardware G J) (s : List J) : Hardware G J where
  replace j a := if j ∈ s then d.replace j a else e.replace j a
  complete j a := by
    split
    · exact d.complete j a
    exact e.complete j a

end Hardware

namespace Net

variable {h : J → Bool} {d e : Hardware G J}

theorem run_congr (u : Net G J A B) (he : ∀ j ∈ u.events, ∀ g,
    d.replace j g = e.replace j g) : u.run h d = u.run h e := by
  induction u with
  | gate j g => rw [run, run, he j (List.mem_singleton_self j)]
  | thenDo u v a b =>
    rw [run, run, a (fun j hj => he j (List.mem_append_left _ hj)),
      b (fun j hj => he j (List.mem_append_right _ hj))]
  | both u v a b =>
    rw [run, run, a (fun j hj => he j (List.mem_append_left _ hj)),
      b (fun j hj => he j (List.mem_append_right _ hj))]
  | wires u i o a => rw [run, run, a he]

theorem joint_installation (h : J → Bool) (u : Net G J A B) (v : Net G J C D)
    (hn : (u.events ++ v.events).Nodup) (d e : Hardware G J) :
    ∃ w, u.run h w = u.run h d ∧ v.run h w = v.run h e := by
  classical
  refine ⟨d.splice e u.events, u.run_congr ?_, v.run_congr ?_⟩
  · intro j hj g
    simp [Hardware.splice, hj]
  intro j hj g
  have hi : j ∉ u.events := fun he => (List.nodup_append.mp hn).2.2 j he j hj rfl
  simp [Hardware.splice, hi]

/-- All physical histories, allowing an arbitrary complete replacement
table at the marked locations. -/
def histories (u : Net G J A B) (h : J → Bool) : Set (Act Q B A) :=
  {M | ∃ d : Hardware G J, ∃ i, (u.run h d).op i = M}

theorem history_mem {u : Net G J A B} (i : (u.run h d).Index) :
    (u.run h d).op i ∈ u.histories h := ⟨d, i, rfl⟩

theorem histories_le (u : Net G J A B) (h : J → Bool) :
    Submodule.span ℂ (u.histories h) ≤ u.path h := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, i, rfl⟩
  exact u.run_mem h d i

theorem gate_basis (j : J) (g : G.Symbol) (hj : h j = true)
    (x : Wire (G.input g) Q) (y : Wire (G.output g) Q) :
    Matrix.single y x (1 : ℂ) ∈ (gate (G := G) j g).histories h := by
  let K := SupportedChannel.compute (fun _ : Wire (G.input g) Q => y)
  let d : Hardware G J := .setGate g K.channel K.tp
  have he : (gate (G := G) j g).run h d = K.channel := by
    rw [run, ite_eq_left hj]
    exact Hardware.setGate_here _ _ _ _
  refine ⟨d, ?_⟩
  rw [he]
  exact ⟨x, rfl⟩

theorem gate_generated (h : J → Bool) (j : J) (g : G.Symbol) :
    (gate (G := G) j g).path h ≤ Submodule.span ℂ ((gate (G := G) j g).histories h) := by
  by_cases hj : h j = true
  · intro M _
    rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun y _ => Submodule.sum_mem _ fun x _ => ?_
    have hu := Submodule.smul_mem (Submodule.span ℂ _)
      (M y x) (Submodule.subset_span (gate_basis j g hj x y))
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using hu
  rw [path, ite_eq_right hj]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨G.intact J, ?_⟩
  rw [run, ite_eq_right hj]
  exact ⟨i, rfl⟩

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
