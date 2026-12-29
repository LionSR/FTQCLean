/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Perform
import FTQCLean.Quantum.Channel.BornTest

/-!
# Protocols driven only by observed outcomes

After each chosen operation, independent dephasing acts on the atoms.
The next operation may depend on the outcome of the chosen instrument
but has no access to the dephasing environment. A legal protocol has
a realization as a valid instrument with extra outcomes ignored.
-/

open Finset Matrix

namespace AtomArray.Transport.PhaseNoise

/-- An adaptive experiment with certified hardware constraints.
Only the observed index of the controlled instrument is available
for future decisions. Controllers may forget any part of it. -/
inductive Protocol {A : Type} [Fintype A] [DecidableEq A]
    (params : Params) (Ω : Type) (r u : ℕ) (H : ℕ → ℕ) : Conf A → Type 1 where
  | stop {c : Conf A} (out : Ω) : Protocol params Ω r u H c
  | act {c : Conf A} (o : Op A) (K : KrausFamily (A → F2) (A → F2))
      (hv : (Machine params A).valid c o = true) (hm : MoveLimit u H c o)
      (hk : Implements r (matchingPairs o) K)
      (next : K.Index → Protocol params Ω r u H ((Machine params A).next c o)) :
      Protocol params Ω r u H c

namespace Protocol

open InstrumentTree (Result)

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {o : Op A} {r u : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}
  {T : List (Op A) → Result f I → ℝ}

local notation "Mat" => Matrix (A → F2) I ℂ

/-- Use the ordinary circuit emitted by the checker. The continuation
receives the actual measurement bits in their original order. -/
noncomputable def emit (hv : (Machine params A).valid c o = true) (hm : MoveLimit u H c o)
    (next : (Fin (FlatCircuit.numMeas ((Machine params A).emit c o)) → F2) →
      Protocol params Ω 1 u H ((Machine params A).next c o)) :
    Protocol params Ω 1 u H c :=
  .act o _ hv hm (.emit hv) next

/-- Independent dephasing with the given off-diagonal visibilities. -/
noncomputable def dephase (κ : SiteLaw A) (c : Conf A) (o : Op A) :=
  KrausFamily.pi fun i => dephasingChannel ((1 - κ.keep c o i) / 2)

/-- Sum the unnormalized test on the standard dephasing channel.
The environmental index `b` affects the quantum state but is absent
from the control flow. The test can also see the command log. -/
noncomputable def mass (κ : SiteLaw A) (f : Ω → δ ↪ A)
    (T : List (Op A) → Result f I → ℝ) :
    {c : Conf A} → Protocol params Ω r u H c → List (Op A) → Mat → ℝ
  | _, .stop ω, s, X =>
    ∑ a : Outside (f ω), T s ⟨ω, a, (outsideReadout (f ω)).op a * X⟩
  | c, .act o K _ _ _ next, s, X =>
    ∑ i, ∑ b, mass κ f T (next i) (s ++ [o])
      ((dephase κ c o).op b * (K.op i * X))

/-- The controller is unchanged when the environment is refined. -/
noncomputable def refineFlags :
    {c : Conf A} → Protocol params Ω r u H c → InstrumentTree A Ω
  | _, .stop ω => .stop ω
  | _, .act o K _ _ _ next => .perform o K fun i _ _ => refineFlags (next i)

theorem valid (p : Protocol params Ω r u H c) :
    InstrumentTree.Valid params r u H c p.refineFlags := by
  induction p with
  | stop ω => rw [refineFlags]; exact .stop ..
  | act o K hv hm hk _ ih =>
    rw [refineFlags]
    exact .perform hv hm hk fun i _ _ => ih i

variable [Fintype I] [DecidableEq δ]

theorem born (p : Protocol params Ω r u H c) (κ : SiteLaw A)
    (ht : ∀ s ω a, BornTest (fun Y => T s ⟨ω, a, Y⟩)) (s : List (Op A)) :
    BornTest (mass κ f T p s) := by
  change BornTest (fun X => mass κ f T p s X)
  induction p generalizing s with
  | stop ω =>
    simp only [mass]
    exact .sum fun a => (ht s ω a).pre _
  | act o K hv hm hk next ih =>
    simp only [mass]
    exact .sum fun i => .sum fun b => ((ih i _).pre _).pre _

end Protocol

end AtomArray.Transport.PhaseNoise
