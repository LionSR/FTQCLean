/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Network

/-!
# A source circuit of isometries

Only source vertices need a pure ideal action. A recipe for such
a vertex can include arbitrary trace-preserving measurements,
preparations, private work registers and discards. Its altered
paths are handled by the one-step rule.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

/-- This is a test on individual ideal labels. A unitary, a delay
and a basis preparation each use one ideal Kraus operator. -/
def SingleLine {I J : Type} (K : KrausFamily I J) : Prop :=
  ∃ T : Matrix J I ℂ, ∀ i, ∃ c : ℂ, K.op i = c • T

theorem single_line {I J : Type} (T : Matrix J I ℂ) :
    SingleLine (KrausFamily.single T) :=
  ⟨T, fun _ => ⟨1, (one_smul _ T).symm⟩⟩

def Thin (U : Space Q B A) : Prop :=
  ∃ T : Act Q B A, ∀ M ∈ U, ∃ c : ℂ, M = c • T

theorem thin_span (R : Set (Act Q B A)) (T : Act Q B A)
    (h : ∀ M ∈ R, ∃ c : ℂ, M = c • T) : Thin (Submodule.span ℂ R) := by
  have he : Submodule.span ℂ R ≤ Submodule.span ℂ {T} := by
    refine Submodule.span_le.mpr ?_
    intro M hm
    obtain ⟨c, rfl⟩ := h _ hm
    exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  refine ⟨T, ?_⟩
  intro M hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (he hm)
  exact ⟨_, hc.symm⟩

theorem thin_serial {U : Space Q C B} {V : Space Q B A} (u : Thin U) (v : Thin V) :
    Thin (serial U V) := by
  obtain ⟨M, hm⟩ := u
  obtain ⟨N, hn⟩ := v
  refine thin_span _ (M * N) ?_
  rintro _ ⟨S, hs, T, ht, rfl⟩
  obtain ⟨a, rfl⟩ := hm S hs
  obtain ⟨d, rfl⟩ := hn T ht
  exact ⟨a * d, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

theorem thin_parallel {U : Space Q B A} {V : Space Q D C} (u : Thin U) (v : Thin V) :
    Thin (parallel U V) := by
  obtain ⟨M, hm⟩ := u
  obtain ⟨N, hn⟩ := v
  refine thin_span _ (beside M N) ?_
  rintro _ ⟨S, hs, T, ht, rfl⟩
  obtain ⟨a, rfl⟩ := hm S hs
  obtain ⟨d, rfl⟩ := hn T ht
  refine ⟨a * d, ?_⟩
  rw [beside, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rfl

theorem thin_route {U : Space Q B A} (e : D ≃ B) (d : C ≃ A) (u : Thin U) :
    Thin (route e d U) := by
  obtain ⟨M, hm⟩ := u
  refine ⟨rename e d M, ?_⟩
  rintro _ ⟨S, hs, rfl⟩
  obtain ⟨c, rfl⟩ := hm S hs
  exact ⟨c, rfl⟩

namespace Net

variable {G : Alphabet Q} {J : Type}

def Simple : {A B : Ports} → Net G J A B → Prop
  | _, _, .gate _ g => SingleLine (G.gate g)
  | _, _, .thenDo u v => u.Simple ∧ v.Simple
  | _, _, .both u v => u.Simple ∧ v.Simple
  | _, _, .wires u _ _ => u.Simple

def ideal (u : Net G J A B) := u.run (fun _ => false) (G.intact J)

theorem ideal_tp (u : Net G J A B) : u.ideal.IsTP := u.run_tp _ _

theorem ideal_mem (u : Net G J A B) (i : u.ideal.Index) :
    u.ideal.op i ∈ u.path (fun _ => false) := u.run_mem _ _ i

theorem simple_thin (u : Net G J A B) (h : u.Simple) : Thin (u.path (fun _ => false)) := by
  induction u with
  | gate j g =>
    obtain ⟨T, ht⟩ := h
    refine thin_span (Set.range (G.gate g).op) T ?_
    rintro _ ⟨i, rfl⟩
    exact ht i
  | thenDo u v hu hv => exact thin_serial (hv h.2) (hu h.1)
  | both u v hu hv => exact thin_parallel (hu h.1) (hv h.2)
  | wires u i o hu => exact thin_route o i (hu h)

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
