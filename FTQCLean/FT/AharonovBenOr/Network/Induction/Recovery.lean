/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Comparison

/-!
# From recovery on good inputs to a rule for arbitrary inputs

A clean recovery must have coded range on arbitrary inputs, and it
must restore the logical data on correctable inputs. A noisy recovery
only needs to preserve the correctable sector. In particular no noisy
arbitrary-input reset is assumed.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

/-- Include every linear decoder that is scalar on the sector.
No extra decoding operation is inserted at an internal cut. -/
def Boundary.full (b : Boundary Q X) : Boundary Q X where
  read L := ∀ E, b.write E → Scalar (L * E)
  write := b.write
  pair h g := h _ g

variable {S : Ports}

def Coding.full (c : Coding Q S) : Coding Q S where
  letter := c.letter
  cut := c.cut.full
  encode := c.encode
  gram := c.gram
  writes := c.writes
  decode := c.decode
  tp := c.tp
  reads i _ he := c.cut.pair (c.reads i) he
  report := c.report
  support := c.support

/-- The clean range condition from Definition 20. -/
def CodedRange (E : Mat X Q) (T : Mat X X) : Prop :=
  ∃ L : Mat Q X, T = E * L

/-- A clean correction restores logical data on correctable inputs. -/
def Restores (b : Boundary Q X) (E : Mat X Q) (T : Mat X X) : Prop :=
  ∀ R, b.write R → ∃ c : ℂ, T * R = c • E

/-- A faulty correction on a correctable input has correctable output. -/
def ContainsErrors (b : Boundary Q X) (T : Mat X X) : Prop :=
  ∀ R, b.write R → b.write (T * R)

def Reset (b : Boundary Q X) (E : Mat X Q) (T : Mat X X) : Prop :=
  CodedRange E T ∧ Restores b E T

theorem reset_reader {b : Boundary Q X} {E : Mat X Q} {T : Mat X X}
    (hg : Eᴴ * E = 1) (ht : Reset b E T) :
    ∃ L, b.full.read L ∧ T = E * L := by
  obtain ⟨⟨L, rfl⟩, hr⟩ := ht
  refine ⟨L, ?_, rfl⟩
  intro R hR
  obtain ⟨a, ha⟩ := hr _ hR
  have he := congrArg (fun M => Eᴴ * M) ha
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.one_mul, Matrix.mul_smul, hg] at he
  exact ⟨a, he⟩

theorem contains_reader {b : Boundary Q X} {T : Mat X X} (ht : ContainsErrors b T)
    {L : Mat Q X} (hl : b.full.read L) : b.full.read (L * T) := by
  intro E he
  rw [Matrix.mul_assoc]
  exact hl _ (ht _ he)

/-- Correctable output on an exactly encoded input. The incoming
encoder is fixed, in contrast to the full arbitrary-input rule. -/
def Boundary.sent (b : Boundary Q X) (U : Space Q B A) :
    Submodule ℂ (Matrix (Wire B X) (Wire A Q) ℂ) :=
  Submodule.span ℂ {Y | ∃ (R : B → Mat X Q) (G : Act Q B A),
    (∀ j, b.write (R j)) ∧ G ∈ U ∧ Y = bank R * G}

def Boundary.onCode (b : Boundary Q X) (E : Mat X Q) (U : Space Q B A) (V : Space X B A) :
    Prop := ∀ T ∈ V, T * bank (fun _ : A => E) ∈ b.sent U

def onBlocks (P : Mat X X → Prop) (A : Ports) : Space X A A :=
  Submodule.span ℂ {T | ∃ R : A → Mat X X, (∀ i, P (R i)) ∧ T = bank R}

theorem sent_decoder {b : Boundary Q X} {U : Space Q B A}
    {Y : Matrix (Wire B X) (Wire A Q) ℂ} (hy : Y ∈ b.sent U)
    {L : A → Mat Q X} (hl : ∀ i, b.full.read (L i)) :
    Y * bank L ∈ b.full.through (Clean A) (Clean B) U := by
  let W := b.full.through (Clean A) (Clean B) U
  refine Submodule.span_induction (p := fun M _ => M * bank L ∈ W) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨R, G, hr, hg, rfl⟩
    exact b.full.factor (Allows.clean hl) (Allows.clean hr) hg
  · simp
  · intro T V _ _ ht hv
    rw [Matrix.add_mul]
    exact W.add_mem ht hv
  · intro a T _ ht
    rw [Matrix.smul_mul]
    exact W.smul_mem a ht

theorem clean_pass {b : Boundary Q X} {U : Space Q B A} {V : Space X B A} {E : Mat X Q}
    (hg : Eᴴ * E = 1) (hv : b.onCode E U V) {M : Act X B A} (hm : M ∈ V)
    {T : Act X A A} (ht : T ∈ onBlocks (Reset b E) A) :
    M * T ∈ b.full.through (Clean A) (Clean B) U := by
  let W := b.full.through (Clean A) (Clean B) U
  refine Submodule.span_induction (p := fun N _ => M * N ∈ W) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨R, hr, rfl⟩
    choose L hl he using fun i => reset_reader hg (hr i)
    have hh : bank R = bank (fun _ : A => E) * bank L := by rw [bank_mul, funext he]
    rw [hh, ← Matrix.mul_assoc]
    exact sent_decoder (hv _ hm) hl
  · simp
  · intro T V _ _ ht hv
    rw [Matrix.mul_add]
    exact W.add_mem ht hv
  · intro a T _ ht
    rw [Matrix.mul_smul]
    exact W.smul_mem a ht

end

end FTQCLean.AharonovBenOr.LevelReduction
