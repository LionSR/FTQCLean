/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.Decoder
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.PrimeExchange
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Threshold

/-!
# One level of a computation code over a universal gate set

The polynomial library, its recovery circuit and the exact decoder are transported from the gates on
one, two and three sites to the clocked target hardware of `primeSetUp`, whose letters all act on
five sites and form a universal set. Together with the preparation of a blank and the single gates
of the letters these are the data from which a computation code of Definition 20 is built by
concatenation. The last section fixes the block of thirteen sites over the field of 17 elements.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q X A B S : Ports} {G H : Alphabet Q}

/-- The correction clause depends only on the channel. -/
theorem Corrects.transfer {c : Code Q S} {q : ℕ} {u : Script G S S} {v : Script H S S}
    (h : Corrects c q u) (he : v.ideal.map = u.ideal.map) : Corrects c q v := by
  unfold Corrects at h ⊢
  rwa [he]

/-- The range clause depends only on the channel. -/
theorem RecoveryRange.transfer {c : Code Q S} {u : Script G S S} {v : Script H S S}
    (h : RecoveryRange c u) (he : v.ideal.map = u.ideal.map) : RecoveryRange c v := by
  unfold RecoveryRange at h ⊢
  rwa [he]

/-- The action on encoded operators depends only on the channel. -/
theorem Performs.transfer {E : Act Q A X} {V : Act Q B X} {u : Script G A B} {v : Script H A B}
    (h : Performs u E V) (he : v.ideal.map = u.ideal.map) : Performs v E V := by
  unfold Performs at h ⊢
  rwa [he]

namespace PolynomialBase

open Target TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame

/-! ### The gate set -/

section Gates

variable (p : ℕ) [Fact p.Prime]

/-- The clocked target hardware whose letters are `letters p`. -/
abbrev hardware : Alphabet (fieldPorts p) := (alphabet (primeSetUp p)).clocked

/-- The common number of slots of the library gates over the target hardware. -/
def physicalSlots : ℕ := (exists_physical (p := p)).choose

/-- The common width factor of the library gates over the target hardware. -/
def physicalWidth : ℕ := (exists_physical (p := p)).choose_spec.choose

/-- The library gates as circuits over the target hardware. -/
def physical : Implementation (polynomialAlphabet p) (hardware p) (physicalSlots p) :=
  (exists_physical (p := p)).choose_spec.choose_spec.choose

theorem physical_exact : (physical p).Exact :=
  (exists_physical (p := p)).choose_spec.choose_spec.choose_spec.1

theorem physical_fits : (physical p).Fits 3 (physicalWidth p) :=
  (exists_physical (p := p)).choose_spec.choose_spec.choose_spec.2

/-- The common number of slots of the letters over the library gates. -/
def logicalSlots : ℕ := (exists_logical (p := p)).choose

/-- The common width factor of the letters over the library gates. -/
def logicalWidth : ℕ := (exists_logical (p := p)).choose_spec.choose

/-- The instructions of the target hardware as circuits over the library gates. -/
def logical : Implementation (hardware p) (polynomialAlphabet p) (logicalSlots p) :=
  (exists_logical (p := p)).choose_spec.choose_spec.choose

theorem logical_exact : (logical p).Exact :=
  (exists_logical (p := p)).choose_spec.choose_spec.choose_spec.1

theorem logical_fits : (logical p).Fits 3 (logicalWidth p) :=
  (exists_logical (p := p)).choose_spec.choose_spec.choose_spec.2

/-- Prepare one site in the blank letter. -/
def fresh : Script (hardware p) start one := Net.gate (G := hardware p) () (some .fresh)

theorem fresh_timed : (fresh p).Timed := trivial

/-- The channel of `fresh` prepares the basis state of the blank letter `0`. -/
theorem fresh_ideal (M : Act (fieldPorts p) start start) :
    (fresh p).ideal.map M = loadWord (A := one) (fun _ => (primeSetUp p).blank) * M *
      (loadWord (A := one) (fun _ => (primeSetUp p).blank))ᴴ :=
  KrausFamily.map_single _ _

variable {p}

/-- The single gate of a letter. -/
def play (g : (primeSetUp p).letters) :
    Script (hardware p) (primeSetUp p).arity (primeSetUp p).arity :=
  Net.gate (G := hardware p) () (some (.apply g))

theorem play_timed (g : (primeSetUp p).letters) : (play g).Timed := trivial

/-- The channel of a letter is conjugation by its unitary. -/
theorem play_ideal (g : (primeSetUp p).letters)
    (M : Act (fieldPorts p) (primeSetUp p).arity (primeSetUp p).arity) :
    (play g).ideal.map M = g.val.val * M * (g.val.val)ᴴ :=
  KrausFamily.map_single _ _

end Gates

/-! ### Recovery, decoding and the library -/

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (f : PolynomialFrame I p)

/-- The recovery circuit over the target hardware. -/
def recoverBlock : Script (hardware p) (positionsOf I) (positionsOf I) :=
  (physical p).script (recovery f)

theorem recoverBlock_timed : (recoverBlock f).Timed :=
  (physical_fits p).script_timed (recovery_timed f)

/-- Fault-free recovery corrects an arbitrary channel on at most `budget` sites. -/
theorem recoverBlock_corrects (hd : 0 < f.degree) (hk : 0 < f.budget) :
    Corrects (polynomialCode f hd) f.budget (recoverBlock f) :=
  (recovery_corrects f hd hk).transfer ((physical_exact p).script_ideal _)

/-- Fault-free recovery sends every state to a code word. -/
theorem recoverBlock_range (hd : 0 < f.degree) :
    RecoveryRange (polynomialCode f hd) (recoverBlock f) :=
  (recovery_range f hd).transfer ((physical_exact p).script_ideal _)

/-- The coherent reader over the target hardware. -/
def readBlock : Script (hardware p) (positionsOf I) (positionsOf I) :=
  (physical p).script (reader f)

theorem readBlock_timed : (readBlock f).Timed :=
  (physical_fits p).script_timed (reader_timed f)

/-- The reader decodes a block exactly and copies the letter to all sites, coherently. -/
theorem readBlock_performs (hd : 0 < f.degree) :
    Performs (readBlock f) (polynomialCode f hd).embed
      (Code.repeat (fieldPorts p) (positionsOf I)) :=
  (reader_performs f hd).transfer ((physical_exact p).script_ideal _)

section Library

variable (hd : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

/-- The library of gadgets for the target hardware over the target hardware. -/
def hardwareBook := (f.physicalLibrary hd hk hb).book.convert (logical p) (physical p)

/-- A gadget with at most one fault acts as its gate between blocks with at most one arbitrary
error each. -/
theorem hardwareBook_rule :
    (hardwareBook f hd hk hb).LocalRule (cut (polynomialCode f hd) 1) 1 :=
  (library_cut_rule f hd hk hb).convert (logical_exact p) (logical_fits p) (physical_exact p)
    (physical_fits p)

/-- All gadgets have the same duration, bounded width and distinct locations. -/
theorem hardwareBook_schedule :
    (hardwareBook f hd hk hb).Schedule (3 * f.machineTime * 3)
      (logicalWidth p * (f.physicalLibrary hd hk hb).capacity * physicalWidth p) :=
  (f.library_schedule hd hk hb).convert (logical_fits p) (physical_fits p)

include hd hb in
/-- The one-level data for the polynomial code with error budget one: a timed recovery which
corrects one arbitrary error, a library of gadgets which tolerates one fault, and a timed coherent
reader, all over the target hardware. -/
theorem one_level : ∃ (m t w : ℕ) (c : Code (fieldPorts p) (positionsOf I))
    (v d : Script (hardware p) (positionsOf I) (positionsOf I))
    (P : Book (hardware p) (positionsOf I) m),
      v.Timed ∧ Corrects c 1 v ∧ RecoveryRange c v ∧ d.Timed ∧
        Performs d c.embed (Code.repeat (fieldPorts p) (positionsOf I)) ∧
          P.LocalRule (cut c 1) 1 ∧ P.Schedule t w :=
  have hk : 0 < f.budget := hb ▸ Nat.one_pos
  ⟨_, _, _, polynomialCode f hd, recoverBlock f, readBlock f, hardwareBook f hd hk hb,
    recoverBlock_timed f, hb ▸ recoverBlock_corrects f hd hk, recoverBlock_range f hd,
    readBlock_timed f, readBlock_performs f hd, hardwareBook_rule f hd hk hb,
    hardwareBook_schedule f hd hk hb⟩

end Library

/-! ### Thirteen sites over the field of 17 elements -/

namespace Thirteen

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] prime

theorem setUp_valid : (primeSetUp 17).Valid := primeSetUp_valid (by decide)

/-- The one-level data on blocks of thirteen sites over the field of 17 elements. -/
theorem one_level : ∃ (m t w : ℕ) (c : Code (fieldPorts 17) (positionsOf (Fin 13)))
    (v d : Script (hardware 17) (positionsOf (Fin 13)) (positionsOf (Fin 13)))
    (P : Book (hardware 17) (positionsOf (Fin 13)) m),
      v.Timed ∧ Corrects c 1 v ∧ RecoveryRange c v ∧ d.Timed ∧
        Performs d c.embed (Code.repeat (fieldPorts 17) (positionsOf (Fin 13))) ∧
          P.LocalRule (cut c 1) 1 ∧ P.Schedule t w :=
  PolynomialBase.one_level frame positive single

end Thirteen

end PolynomialBase

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
