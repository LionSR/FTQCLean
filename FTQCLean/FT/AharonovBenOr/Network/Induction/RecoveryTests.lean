/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Patches
import FTQCLean.FT.AharonovBenOr.Network.Induction.CodedRange

/-!
# One-block density tests for correction

Probe an explicit generating set of correctable isometries. The
tests use one common reference for the entire logical letter.
They impose no arbitrary-input requirement on noisy correction.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports}

structure Probes (c : Coding Q S) (ℓ : ℕ) where
  tests : Set (Mat (words S Q) Q)
  normalized : ∀ M ∈ tests, Mᴴ * M = 1
  sector : ∀ M, c.cut.write M ↔ M ∈ Submodule.span ℂ tests
  covers : Covers c ℓ

namespace Probes

variable {c : Coding Q S} {ℓ : ℕ} (p : Probes c ℓ)
    {K : KrausFamily (words S Q) (words S Q)}

def Corrects (K : KrausFamily (words S Q) (words S Q)) : Prop :=
  (∃ ρ : Mat Q Q, K.map 1 = c.encode * ρ * c.encodeᴴ) ∧
  ∀ R ∈ p.tests, (K.comp (KrausFamily.single R)).map = (KrausFamily.single c.encode).map

def Confines (K : KrausFamily (words S Q) (words S Q)) : Prop :=
  ∀ R ∈ p.tests, ∃ s : Finset S, s.card ≤ ℓ ∧ SameOutside (apart Q s)
    (K.comp (KrausFamily.single R)) (KrausFamily.single c.encode)

theorem on_sector {T : Mat (words S Q) (words S Q)}
    {U : Submodule ℂ (Mat (words S Q) Q)} (ht : ∀ R ∈ p.tests, T * R ∈ U)
    {R : Mat (words S Q) Q} (h : c.cut.write R) : T * R ∈ U := by
  refine Submodule.span_induction (p := fun (M : Mat (words S Q) Q) _ => T * M ∈ U) ht ?_ ?_ ?_
    ((p.sector R).mp h)
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.mul_add]
    exact U.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.mul_smul]
    exact U.smul_mem a hm

theorem reset (h : p.Corrects K) (i : K.Index) :
    Reset c.cut c.encode (K.op i) := by
  obtain ⟨⟨ρ, hρ⟩, he⟩ := h
  refine ⟨codedRange_of_mixed hρ i, ?_⟩
  intro R hr
  have hw : K.op i * R ∈ Submodule.span ℂ ({c.encode} : Set (Mat (words S Q) Q)) := by
    refine p.on_sector ?_ hr
    intro T ht
    obtain ⟨a, ha⟩ := restores_one (he T ht) i
    exact Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a, ha.symm⟩

theorem confined (h : p.Confines K) (i : K.Index) : ContainsErrors c.cut (K.op i) := by
  intro R hr
  refine (p.sector _).mpr (p.on_sector ?_ hr)
  intro T ht
  obtain ⟨s, hs, he⟩ := h T ht
  exact marginal_support _ he (fun d b _ => (p.sector _).mp (p.covers s hs d b)) (i, ())

end Probes

variable {G : Alphabet Q} {m ℓ : ℕ} {c : Coding Q S}

def Stage.singleRun (u : Stage G m S one one) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : KrausFamily (words S Q) (words S Q) where
  Index := (u.run h d).Index
  op i := stripOne (blocks ((u.run h d).op i))

theorem Stage.singleRun_tp (u : Stage G m S one one) (h : Fin m → Bool)
    (d : Hardware G (Fin m)) : (Stage.singleRun u h d).IsTP :=
  ((u.run_tp h d).reindex (collect one S Q).symm (collect one S Q).symm).reindex
    (oneBasis (words S Q)).symm (oneBasis (words S Q)).symm

theorem Repair.of_marginals {u : Stage G m S one one} (hd : u.events.Nodup)
    (p : Probes c ℓ)
    (hq : ∀ d, p.Corrects (Stage.singleRun u (fun _ => false) d))
    (hn : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ d, p.Confines (Stage.singleRun u h d)) :
    Repair c u :=
  .of_channels hd (fun d => p.reset (hq d)) (fun h ht d => p.confined (hn h ht d))

end

end FTQCLean.AharonovBenOr.LevelReduction
