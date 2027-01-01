/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.PinchLaw
import FTQCLean.Machine.Transport.Adaptive.InstrumentTree

/-!
# Performing an instrument with a phase-noise mask

Apply a trace-preserving instrument on a matching, then dephase.
In this refinement the controller may see both the movement flags and
the measured bits. The atom-array machine's actual emitted operations
fit with a charge of one. Local instruments surrounding a matching can
be combined by composition, using arbitrary two-site gates at charge two.
-/

open Matrix Finset

namespace AtomArray.Transport.PhaseNoise

variable {A Ω : Type} [Fintype A] [DecidableEq A]
  {params : Params} {c : Conf A} {o : Op A} {r u : ℕ} {H : ℕ → ℕ}
  {ps qs : List (A × A)} {K L : KrausFamily (A → F2) (A → F2)}

/-- An instrument with a certified communication cost per pair. -/
structure Implements (r : ℕ) (ps : List (A × A))
    (K : KrausFamily (A → F2) (A → F2)) : Prop where
  tp : K.IsTP
  charge : ∀ i ψ, ContactRank r ps ψ (K.op i *ᵥ ψ)

namespace Implements

theorem comp (hK : Implements r ps K) (hL : Implements r qs L) :
    Implements r (ps ++ qs) (L.comp K) := by
  refine ⟨hL.tp.comp hK.tp, ?_⟩
  rintro ⟨i, j⟩ ψ
  rw [KrausFamily.comp_op, ← Matrix.mulVec_mulVec]
  exact (hK.charge j ψ).append (hL.charge i _)

/-- General single-atom measurement, feedforward rotations or resets. -/
theorem site (ht : K.IsTP) (i : A) (h : ∀ a, (K.op a).IsSupportedOn {i}) :
    Implements r [] K :=
  ⟨ht, fun a ψ => ContactRank.sites_only (SiteStep.single (h a) ψ) _⟩

theorem pair (ht : K.IsTP) (i j : A) (h : ∀ a, (K.op a).IsSupportedOn {i, j}) :
    Implements 2 [(i, j)] K :=
  ⟨ht, fun a => ContactRank.pair (h a)⟩

/-- The checked operations retain their actual measurement records. -/
theorem emit (hv : (Machine params A).valid c o = true) :
    Implements 1 (matchingPairs o) (FlatCircuit.recordFamily ((Machine params A).emit c o)) := by
  refine ⟨FlatCircuit.recordFamily_isTP (Machine.emit_measHermitian c o), ?_⟩
  intro i ψ p U
  rw [one_mul]
  exact emitted_branches hv p i U ψ

end Implements

namespace InstrumentTree

/-- Refine the usual noisy implementation by revealing local breaks. -/
noncomputable def perform (o : Op A) (K : KrausFamily (A → F2) (A → F2))
    (next : K.Index → ∀ j : A → F2, (resolve j).Index → InstrumentTree A Ω) :
    InstrumentTree A Ω :=
  .act o (fun j => (resolve j).comp K) fun j i => next i.2 j i.1

theorem Valid.perform
    {next : K.Index → ∀ j : A → F2, (resolve j).Index → InstrumentTree A Ω}
    (hv : (Machine params A).valid c o = true) (hm : MoveLimit u H c o)
    (hk : Implements r (matchingPairs o) K)
    (hn : ∀ a j b, Valid params r u H ((Machine params A).next c o) (next a j b)) :
    Valid params r u H c (InstrumentTree.perform o K next) := by
  refine .act hv hm (fun j => (resolve_tp j).comp hk.tp) ?_ fun j i => hn i.2 j i.1
  rintro j ⟨b, a⟩ ψ
  rw [KrausFamily.comp_op, ← Matrix.mulVec_mulVec]
  exact ⟨_, hk.charge a ψ, resolve_step j b _⟩

end InstrumentTree

end AtomArray.Transport.PhaseNoise
