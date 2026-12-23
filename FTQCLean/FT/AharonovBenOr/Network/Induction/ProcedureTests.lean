/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.RecoveryTests

/-!
# One-level computation-code tests on whole channels

A standalone recovery is tested only on its one-block inputs.
A fresh procedure and a rectangle use the exact encoded Choi
input. No internal Kraus label, decoder factor, recursive fault
tree or estimate of success occurs in these tests.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {S : Ports} {m ℓ : ℕ} {c : Coding Q S}

namespace Stage

def grouped (u : Stage G m S A B) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : Device (words S Q) A B :=
  (u.run h d).reindex (collect A S Q).symm (collect B S Q).symm

theorem grouped_tp (u : Stage G m S A B) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : (grouped u h d).IsTP :=
  (u.run_tp h d).reindex _ _

def encodedRun (c : Coding Q S) (u : Stage G m S A B) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : KrausFamily (Wire A Q) (Wire B (words S Q)) :=
  (grouped u h d).comp (KrausFamily.single (bank (fun _ : A => c.encode)))

theorem encodedRun_tp (c : Coding Q S) (u : Stage G m S A B) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : (encodedRun c u h d).IsTP := by
  refine (grouped_tp u h d).comp ?_
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, bank,
    Matrix.piKron_conjTranspose, Matrix.piKron_mul, c.gram, Matrix.piKron_one]

def Deviates (c : Coding Q S) (ℓ : ℕ) (u : Stage G m S A B) (V : Device Q A B) :=
  ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ d,
    Deviated ℓ (encodedRun c u h d) (idealOutput c V)

def Exact (c : Coding Q S) (u : Stage G m S A B) (V : Device Q A B) :=
  ∀ d, (encodedRun c u (fun _ => false) d).map = (idealOutput c V).map

theorem physical_spread {u : Stage G m S A B} {V : Device Q A B}
    (hc : Covers c ℓ) (hu : Deviates c ℓ u V) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    spread c u h (Submodule.span ℂ (Set.range V.op)) :=
  fun d i => hc.support (hu h ht d) (i, ())

theorem exact_spread {u : Stage G m S A B} {V : Device Q A B}
    (hu : Exact c u V) :
    spread c u (fun _ => false) (Submodule.span ℂ (Set.range V.op)) := by
  intro d i
  refine channel_span (hu d) ?_ (i, ())
  intro j
  exact Submodule.subset_span ⟨fun _ => c.encode, V.op j.2, fun _ => c.writes,
    Submodule.subset_span ⟨j.2, rfl⟩, rfl⟩

end Stage

/-- The arms of a recovery bank can have different physical circuits. -/
inductive PhysicalRepair (p : Probes c ℓ) :
    {A : Ports} → Stage G m S A A → Prop where
  | single (u : Stage G m S one one)
      (quiet : ∀ d, p.Corrects (Stage.singleRun u (fun _ => false) d))
      (noisy : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ d, p.Confines (Stage.singleRun u h d)) :
      PhysicalRepair p u
  | pair {A B : Ports} {u : Stage G m S A A} {v : Stage G m S B B}
      (hu : PhysicalRepair p u) (hv : PhysicalRepair p v) : PhysicalRepair p (pairStages u v)
  | move {A B : Ports} {u : Stage G m S A A} (e : B ≃ A)
      (hu : PhysicalRepair p u) : PhysicalRepair p (moveStage e u)

theorem PhysicalRepair.repair {p : Probes c ℓ} {u : Stage G m S A A}
    (h : PhysicalRepair p u) (hd : u.events.Nodup) : Repair c u := by
  induction h with
  | single u quiet noisy => exact .of_marginals hd p quiet noisy
  | pair _ _ a b =>
    have hs := List.nodup_append.mp hd
    exact .pair (a hs.1) (b hs.2.1)
  | move e _ a => exact .move e (a hd)

inductive PhysicalProcedure (p : Probes c ℓ) (V : Device Q A B) : Stage G m S A B → Prop where
  | fresh (u : Stage G m S A B) (empty : IsEmpty A)
      (noisy : Stage.Deviates c ℓ u V) : PhysicalProcedure p V u
  | repaired (x y : Stage G m S A A) (u : Stage G m S A B)
      (first : PhysicalRepair p x) (second : PhysicalRepair p y)
      (ideal : Stage.Exact c u V)
      (noisy : Stage.Deviates c ℓ (y.thenDo u) V) :
      PhysicalProcedure p V (x.thenDo (y.thenDo u))

theorem PhysicalProcedure.procedure {p : Probes c ℓ} {V : Device Q A B} {u : Stage G m S A B}
    (h : PhysicalProcedure p V u) (hd : u.events.Nodup) :
    Procedure c (Submodule.span ℂ (Set.range V.op)) u := by
  cases h with
  | fresh u he hu => exact .of_fresh hd he (Stage.physical_spread p.covers hu)
  | repaired x y u hx hy hi hu =>
    have hs := List.nodup_append.mp hd
    have hs' := List.nodup_append.mp hs.2.1
    exact .of_repaired (hx.repair hs.1) (hy.repair hs'.1) hs.2.1
      (Stage.exact_spread hi) (Stage.physical_spread p.covers hu)

end

end FTQCLean.AharonovBenOr.LevelReduction
