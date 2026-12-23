/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Program

/-!
# Clean and single-fault branch rules for register programs

Clean programs may have multiple proportional Kraus operators, as
when zero work wires are discarded at the end. Their common scalar
does not have to be fixed in advance.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

namespace Program

variable {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {U : Layout Q T} {V : Layout Q W}

theorem seq_clean [Fintype Y] {P : Program G L M} {R : Program G M N}
    {F : Matrix Z X ℂ} (h : (P.seq R).act 0 F) :
    ∃ A B, P.act 0 A ∧ R.act 0 B ∧ F = B * A := by
  obtain ⟨a, b, A, B, e, ha, hb, rfl⟩ := seq_act h
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
  exact ⟨_, _, ha, hb, rfl⟩

theorem par_clean {P : Program G L M} {R : Program G U V}
    {e : P.time = R.time} {F : Matrix (Y × W) (X × T) ℂ}
    (h : (P.par R e).act 0 F) :
    ∃ A B, P.act 0 A ∧ R.act 0 B ∧ F = A ⊗ₖ B := by
  obtain ⟨a, b, A, B, hc, ha, hb, rfl⟩ := par_act h
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hc
  exact ⟨_, _, ha, hb, rfl⟩

theorem Exact.seq [Fintype Y] {P : Program G L M} {R : Program G M N}
    {A : Matrix Y X ℂ} {B : Matrix Z Y ℂ} (ha : P.Exact A) (hb : R.Exact B) :
    (P.seq R).Exact (B * A) := by
  intro F h
  obtain ⟨a, b, ea, eb, rfl⟩ := seq_clean h
  rw [ha _ ea, hb _ eb]

theorem Line.seq [Fintype Y] {P : Program G L M} {R : Program G M N}
    {A : Matrix Y X ℂ} {B : Matrix Z Y ℂ} (ha : P.Line A) (hb : R.Line B) :
    (P.seq R).Line (B * A) := by
  intro F h
  obtain ⟨a, b, ea, eb, rfl⟩ := seq_clean h
  obtain ⟨z, rfl⟩ := ha _ ea
  obtain ⟨w, rfl⟩ := hb _ eb
  exact ⟨w * z, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩

theorem Exact.par {P : Program G L M} {R : Program G U V}
    {A : Matrix Y X ℂ} {B : Matrix W T ℂ} (ha : P.Exact A) (hb : R.Exact B)
    (e : P.time = R.time) : (P.par R e).Exact (A ⊗ₖ B) := by
  intro F h
  obtain ⟨a, b, ea, eb, rfl⟩ := par_clean h
  rw [ha _ ea, hb _ eb]

theorem Line.par {P : Program G L M} {R : Program G U V}
    {A : Matrix Y X ℂ} {B : Matrix W T ℂ} (ha : P.Line A) (hb : R.Line B)
    (e : P.time = R.time) : (P.par R e).Line (A ⊗ₖ B) := by
  intro F h
  obtain ⟨a, b, ea, eb, rfl⟩ := par_clean h
  obtain ⟨z, rfl⟩ := ha _ ea
  obtain ⟨w, rfl⟩ := hb _ eb
  exact ⟨z * w, by rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]⟩

theorem Line.left_fault [Fintype Y] {P : Program G L M} {R : Program G M N}
    {B : Matrix Z Y ℂ} (hb : R.Line B) {F : Matrix Z X ℂ}
    (h : (P.seq R).act 1 F) :
    (∃ A w, P.act 1 A ∧ F = (w : ℂ) • (B * A)) ∨
    (∃ A C, P.act 0 A ∧ R.act 1 C ∧ F = C * A) := by
  obtain ⟨a, b, A, C, e, ha, hc, rfl⟩ := seq_act h
  by_cases h0 : b = 0
  · subst b
    obtain ⟨w, rfl⟩ := hb C hc
    have h' : a = 1 := by omega
    exact Or.inl ⟨A, w, h' ▸ ha, Matrix.smul_mul _ _ _⟩
  have h' : a = 0 := by omega
  have h'' : b = 1 := by omega
  subst a b
  exact Or.inr ⟨_, _, ha, hc, rfl⟩

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
