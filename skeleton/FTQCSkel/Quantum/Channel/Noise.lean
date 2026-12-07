/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Channel.Operations
import FTQCSkel.Quantum.Code.Erasure
import Mathlib.Data.ZMod.Basic

/-!
# Noise channels

The standard noise channels on one qubit, as Kraus families: the Pauli channels, with the
dephasing and depolarizing channels as special cases, the amplitude damping channel and the
erasure channel. For a register, the channels all of whose Kraus operators are errors on at
most `t` sites, and the erasure channels, are singled out by predicates on Kraus families.
The independent channel on a register is `KrausFamily.pi`.

A qubit has the basis type `ZMod 2`. The erasure channel maps a system with basis `α` to the
system with basis `Option α`, where `none` is the flag state of an erased system.

Source: Gottesman, Section 1.2, Definitions 1.2-1.5 and equation (1.27) (pp. 12-16);
Section 1.3, Definitions 1.6-1.10 (pp. 17-19).

## Main definitions

* `pauliChannel p`, `dephasingChannel p`, `depolarizingChannel p`: Definitions 1.4, 1.2, 1.3.
* `amplitudeDampingChannel p`: Definition 1.5.
* `erasureChannel α p`: the channel that erases the system with probability `p`.
* `KrausFamily.IsSiteErrors K t`: all Kraus operators are errors on at most `t` sites
  (Definition 1.9).
* `KrausFamily.IsErasures K t`: all Kraus operators erase a definite set of at most `t` sites
  (Definition 1.10).

## Main statements

* `isTP_pauliChannel`, `isTP_dephasingChannel`, `isTP_depolarizingChannel`,
  `isTP_amplitudeDampingChannel`, `isTP_erasureChannel`: these are quantum channels.
* `map_dephasingChannel`, `map_depolarizingChannel`: the formulas (1.11) and (1.20).
* `QCode.DistGE.corrects_of_isSiteErrors`, `QCode.DistGE.corrects_of_isErasures`: a code of
  distance at least `2 t + 1`, respectively `t + 1`, corrects the Kraus operators of every such
  channel.
-/

open Matrix

-- STAND-IN for the Pauli representation layer: the three Pauli matrices of one qubit on the
-- basis type `ZMod 2`. Assumed: `X` flips the basis state, `Z` is diagonal with entries `1`
-- and `-1`, `Y = i X Z`, and all three are unitary.
section StandIn

namespace Matrix

/-- The Pauli matrix `X` of one qubit: the bit flip. -/
def pauliX : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = b + 1 then 1 else 0

/-- The Pauli matrix `Z` of one qubit: the phase flip. -/
def pauliZ : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a ↦ if a = 0 then 1 else -1

/-- The Pauli matrix `Y = i X Z` of one qubit. -/
def pauliY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Complex.I • (pauliX * pauliZ)

end Matrix

end StandIn

section Qubit

/-- The Pauli channel on one qubit with probabilities `p 0`, `p 1`, `p 2`, `p 3` for the
identity, `X`, `Y`, `Z` (Gottesman, Definition 1.4, p. 15). The channels on several qubits
whose Kraus operators are tensor products of Pauli matrices, Definition 1.7, are built from
the Pauli group. -/
noncomputable def pauliChannel (p : Fin 4 → ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  KrausFamily.mixture p ![1, pauliX, pauliY, pauliZ]

/-- The dephasing channel with probability `p` of a phase flip
(Gottesman, Definition 1.2, p. 12). -/
noncomputable def dephasingChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  KrausFamily.mixture ![1 - p, p] ![1, pauliZ]

/-- The depolarizing channel: each of `X`, `Y`, `Z` with probability `p / 3`
(Gottesman, Definition 1.3, p. 13). -/
noncomputable def depolarizingChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  pauliChannel ![1 - p, p / 3, p / 3, p / 3]

/-- The amplitude damping channel with decay probability `p`
(Gottesman, Definition 1.5, p. 15): the Kraus operators are the diagonal matrix with entries
`1` and `√(1 - p)`, and `√p` times the matrix unit that sends the basis state `1` to the
basis state `0`. -/
noncomputable def amplitudeDampingChannel (p : ℝ) : KrausFamily (ZMod 2) (ZMod 2) :=
  ⟨Fin 2, ![Matrix.diagonal fun a ↦ if a = 0 then 1 else ((√(1 - p) : ℝ) : ℂ),
    ((√p : ℝ) : ℂ) • Matrix.single 0 1 1]⟩

-- SKEL unit=quantum.noise size=S route=`KrausFamily.isTP_mixture`; the four matrices are
--   unitary (from the Pauli representation layer; by cases on the two basis states here)
/-- A Pauli channel whose weights form a probability distribution is a quantum channel
(Gottesman, Definition 1.4, p. 15). -/
theorem isTP_pauliChannel {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (pauliChannel p).IsTP := by
  sorry

-- SKEL unit=quantum.noise size=S route=`KrausFamily.isTP_mixture` with `Fin.sum_univ_two`
/-- The dephasing channel with `0 ≤ p ≤ 1` is a quantum channel
(Gottesman, Definition 1.2, p. 12). -/
theorem isTP_dephasingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (dephasingChannel p).IsTP := by
  sorry

-- SKEL unit=quantum.noise size=S route=`KrausFamily.map_mixture` with `Fin.sum_univ_two`
/-- The dephasing channel maps `ρ` to `(1 - p) ρ + p Z ρ Zᴴ`
(Gottesman, equation (1.11), p. 12). -/
theorem map_dephasingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (dephasingChannel p).map ρ =
      ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • (pauliZ * ρ * pauliZᴴ) := by
  sorry

-- SKEL unit=quantum.noise size=S route=`isTP_pauliChannel` with `Fin.sum_univ_four`
/-- The depolarizing channel with `0 ≤ p ≤ 1` is a quantum channel
(Gottesman, Definition 1.3, p. 13). -/
theorem isTP_depolarizingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (depolarizingChannel p).IsTP := by
  sorry

-- SKEL unit=quantum.noise size=S route=`KrausFamily.map_mixture` with `Fin.sum_univ_four`
/-- The depolarizing channel maps `ρ` to
`(1 - p) ρ + (p / 3) (X ρ Xᴴ + Y ρ Yᴴ + Z ρ Zᴴ)` (Gottesman, equation (1.20), p. 13). -/
theorem map_depolarizingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ = ((1 - p : ℝ) : ℂ) • ρ +
      ((p / 3 : ℝ) : ℂ) • (pauliX * ρ * pauliXᴴ + pauliY * ρ * pauliYᴴ + pauliZ * ρ * pauliZᴴ) := by
  sorry

-- SKEL unit=quantum.noise size=S route=the effect is `diagonal (1, 1 - p) + p • single 1 1 1`,
--   computed entrywise on the two basis states with `Real.mul_self_sqrt`
/-- The amplitude damping channel with `0 ≤ p ≤ 1` is a quantum channel
(Gottesman, Definition 1.5, p. 15). -/
theorem isTP_amplitudeDampingChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (amplitudeDampingChannel p).IsTP := by
  sorry

end Qubit

section Erasure

/-- The erasure channel on a system with basis `α`: with probability `1 - p` the system is
kept, and with probability `p` it is replaced by the flag state `none`
(Gottesman, equation (1.27), p. 16, for photon loss; Definition 1.6, p. 17). The Kraus
operators are `√(1 - p)` times the inclusion and, for each basis state `a`, `√p` times the
operator that sends `a` to the flag.

**Book erratum:** equation (1.27) prints the Kraus operators with the factors `1 - p` and
`p`; they are not trace preserving for `0 < p < 1`. The factors are `√(1 - p)` and `√p`, as
here.

**Book ambiguity:** Definition 1.6 calls an erasure error an operator that maps all states of
the qubit to the flag state. A single such operator is not trace preserving; the channel that
erases with certainty is this one at `p = 1`, with one Kraus operator for each basis state. -/
noncomputable def erasureChannel (α : Type) [Fintype α] [DecidableEq α] (p : ℝ) :
    KrausFamily α (Option α) :=
  ⟨Option α, fun j ↦ j.elim
    (((√(1 - p) : ℝ) : ℂ) • Matrix.of fun (a : Option α) (b : α) ↦ if a = some b then 1 else 0)
    fun x ↦ ((√p : ℝ) : ℂ) • Matrix.single none x 1⟩

-- SKEL unit=quantum.noise size=S route=`Fintype.sum_option`; the inclusion `V` has
--   `Vᴴ * V = 1`, and `∑ x, (single none x 1)ᴴ * single none x 1 = 1`; the weights add to `1`
--   by `Real.mul_self_sqrt`
/-- The erasure channel with `0 ≤ p ≤ 1` is a quantum channel
(Gottesman, equation (1.27), p. 16, with the corrected factors). -/
theorem isTP_erasureChannel (α : Type) [Fintype α] [DecidableEq α] {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) : (erasureChannel α p).IsTP := by
  sorry

end Erasure

section Register

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- All Kraus operators of the family are errors on at most `t` sites: sums of operators each
supported on at most `t` sites (Gottesman, Definition 1.9, p. 18). A trace-preserving family
of this kind is a `t`-site error channel, and a general one a `t`-site error map. The
property belongs to the family; a map has it when some Kraus family of the map does. -/
def KrausFamily.IsSiteErrors (K : KrausFamily (∀ i, X i) (∀ i, X i)) (t : ℕ) : Prop :=
  ∀ j, K.op j ∈ siteErrors X t

omit [∀ i, Fintype (X i)] in
/-- Every Kraus operator of the family erases a definite set of at most `t` sites: it is a
linear combination of the erasure errors on one such set
(Gottesman, Definition 1.10, p. 18). The set may differ from one Kraus operator to
another, but no Kraus operator is a superposition of erasures of different sets. -/
def KrausFamily.IsErasures (K : KrausFamily (∀ i, X i) (∀ i, Option (X i))) (t : ℕ) : Prop :=
  ∀ j, ∃ S : Finset ι, S.card ≤ t ∧ K.op j ∈ Submodule.span ℂ (Set.range (erasureOp (X := X) S))

/-- A code of distance at least `2 t + 1` corrects the Kraus operators of every channel made
of errors on at most `t` sites (Gottesman, Corollary 2.8, p. 37, for Definition 1.9). -/
theorem QCode.DistGE.corrects_of_isSiteErrors {Q : QCode (∀ i, X i)} {t : ℕ}
    (h : QCode.DistGE Q (2 * t + 1)) {K : KrausFamily (∀ i, X i) (∀ i, X i)}
    (hK : K.IsSiteErrors t) : QCode.Corrects Q (Set.range K.op) :=
  (QCode.distGE_iff_corrects_siteErrors.mp h).mono (Set.range_subset_iff.mpr hK)

-- SKEL unit=quantum.erasure size=M route=for two Kraus operators with erased sets `S ≠ S'`
--   the product `(K.op i)ᴴ * K.op j` is `0`, since a flag is orthogonal to the basis states;
--   for `S = S'` it is supported on `S`, of size at most `t`, so detectable; this is
--   `QCode.distGE_succ_iff_corrects_erasureErrors` extended to spans set by set
/-- A code of distance at least `t + 1` corrects the Kraus operators of every erasure channel
on at most `t` sites (Gottesman, Theorem 2.10, p. 39, for Definition 1.10). -/
theorem QCode.DistGE.corrects_of_isErasures {Q : QCode (∀ i, X i)} {t : ℕ}
    (h : QCode.DistGE Q (t + 1)) {K : KrausFamily (∀ i, X i) (∀ i, Option (X i))}
    (hK : K.IsErasures t) : QCode.Corrects Q (Set.range K.op) := by
  sorry

end Register
