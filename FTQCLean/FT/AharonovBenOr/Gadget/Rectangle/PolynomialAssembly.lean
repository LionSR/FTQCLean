/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialTransverse
import FTQCLean.FT.AharonovBenOr.Network.Release.Discard

/-!
# Threshold from physical tests and checked native interpretations

Each symbol must have a flat circuit over the original alphabet.
A symbol may use direct physical marginal checks, two translated
native corrections and a tested or semitransversal body,
or the full protected SUM
interpreter. No global correctness statement is required. This is
a criterion for a library, not a construction of every recipe.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {G : Alphabet (fieldPorts p)} {m : ℕ}

/-- The remaining obligations for an actual circuit library. -/
inductive Assembly :
    {A B : Ports} → Device Σp A B → Stage G m Γi A B → Prop where
  | direct {A B : Ports} {V : Device Σp A B} {u : Stage G m Γi A B}
      (a : PhysicalProcedure (f.polynomialProbes hp hk) V u) : Assembly V u
  | corrected {A B : Ports} {V : Device Σp A B}
      (x y : Stage G m Γi A A) (u : Stage G m Γi A B)
      (hx : f.RoutedRepair hp x) (hy : f.RoutedRepair hp y)
      (ideal : Stage.Exact (f.polynomialCoding hp hk) u V)
      (noisy : Stage.Deviates (f.polynomialCoding hp hk) f.budget (y.thenDo u) V) :
      Assembly V (x.thenDo (y.thenDo u))
  | transverse {A B : Ports} {V : Act Σp B A}
      {x y : Stage G m Γi A A} {u : Stage G m Γi A B}
      {j : Γi ↪ Fin m} {L : Γi → Act Σp B A}
      (hx : f.RoutedRepair hp x) (hy : f.RoutedRepair hp y)
      (body : Transverse j L u) (clean : Encodes (f.polynomialCoding hp hk) L V) :
      Assembly (KrausFamily.single V) (x.thenDo (y.thenDo u))
  | discard {A : Ports} {x y : Stage G m Γi A A}
      (hx : f.RoutedRepair hp x) (hy : f.RoutedRepair hp y)
      (v : Stage G m Γi A LevelReduction.start) :
      Assembly (traceWord Σp A) (x.thenDo (y.thenDo v))
  | sum {u : Stage G m Γi two two} {w : Waits I p} {e : f.GuardClock (withTurns w) ↪ Fin m}
      (a : f.SumWiring hp u e) : Assembly (KrausFamily.single (sumOnWires p)) u

theorem assembly_step {A B : Ports} {V : Device Σp A B} {u : Stage G m Γi A B}
    (a : f.Assembly hp hk V u) (hd : u.events.Nodup)
    (h : Fin m → Bool) (ht : tally h ≤ 1) :
    grouping (u.path h) ≤ f.nativeBoundary.through (Clean A) (Clean B)
      (Submodule.span ℂ (Set.range V.op)) := by
  cases a with
  | direct a => exact (a.procedure hd).local_inclusion hd h ht
  | corrected x y v hx hy hi hn =>
    have hs := List.nodup_append.mp hd
    have hs' := List.nodup_append.mp hs.2.1
    have hh := Procedure.of_repaired (f.routed_repair hp hk hx hs.1)
      (f.routed_repair hp hk hy hs'.1) hs.2.1 (Stage.exact_spread hi)
      (Stage.physical_spread (f.polynomialProbes hp hk).covers hn)
    exact hh.local_inclusion hd h ht
  | transverse hx hy body clean =>
    refine (f.native_transverse hp hk ?_ clean hx hy body hd).local_inclusion hd h ht
    exact Submodule.subset_span ⟨(), rfl⟩
  | discard hx hy v =>
    have hs := List.nodup_append.mp hd
    exact (discard_procedure (f.routed_repair hp hk hx hs.1)
      (f.routed_repair hp hk hy (List.nodup_append.mp hs.2.1).1) v).local_inclusion hd h ht
  | sum a =>
    have he : Set.range (KrausFamily.single (sumOnWires p)).op = {sumOnWires p} := by
      ext T
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), Eq.symm h⟩⟩
    rw [he]
    exact f.sum_from_wiring hp hk a hd h ht

open PhysicalClock

variable {w b : ℕ} (P : Book G (positionsOf I) m) (hs : P.Schedule w b)
    (ha : ∀ g, f.Assembly hp hk (G.gate g) (P.recipe g))

include hs ha in
theorem assembly_rule : P.LocalRule f.nativeBoundary 1 :=
  fun g => f.assembly_step hp hk (ha g) (hs.once g)

include hs ha in
theorem assembly_threshold {J O : Type} {Y : Ports}
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (hw : 1 ≤ w) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (u : Net G J LevelReduction.start Y) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (read : LevelReduction.Wire Y Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 u.events.length ε
    0 < cap m 1 ∧ P.Overhead w b 1 ε r u ∧
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
    P.Accurate (f.polynomialCoding hp hk) r u read (cap m 1) ε :=
  ⟨cap_pos _ _, Book.LocalRule.physical_threshold (c := f.polynomialCoding hp hk)
    (f.assembly_rule hp hk P hs ha) hs hw hb hm (by decide) u hu hn ht read hε⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
