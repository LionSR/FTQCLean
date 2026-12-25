/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertLocalNoise
import FTQCLean.FT.ExRec.SimLevel

/-!
# The multi-level threshold under arbitrary CP faults, from one-level compilation data

Theorem 10.4 of Gottesman for Hilbert-space towers under **arbitrary block-local CP faults**
(Definitions 10.2, 10.3): every faulty location applies any trace-preserving completely positive
map to its blocks and their environments (`HilbertStrip.StripCircuit.noisyLocalAny`). Using the
closure of block-local noise under level reduction (`FTQCLean.FT.ExRec.HilbertLocalNoise`), the
multi-level theorem is reduced to one hypothesis per level: the circuit of the next level, with
block-local faults, *is* a compiled `FT(C)` of the circuit of this level.

## Main definitions

* `HilbertMB.HilbertLevel C' blk' C Λ t Le Lg`: one level of a tower. The locations of `C'` embed
  into the locations of `FT(C)` (`e`), the gates of `C` act on their blocks, and every realization
  of `C'` with block-local faults confined to `F'` is a realization of the noisy `FT(C)` confined
  to `e(F')` of a simulation of `C` by a block code with a product \*-decoder whose good exRecs
  are correct with local filters (`LevelWitness`), with the same outcome distribution.

## Main results

* `HilbertMB.HilbertLevel.toSimLevel`, `HilbertLevel.levelReduces`: a level reduction from
  the noisy `C'` with block-local faults to the noisy `C` with block-local faults, with malignant
  sets the sets of `t + 1` locations of `C'` in an exRec of `FT(C)`.
* `HilbertMB.toleratesRate_hilbertTower` (**Theorem 10.4 under arbitrary CP faults,
  multi-level**): a tower of `HilbertLevel`s with exRecs of at most `A` locations tolerates every
  rate below `A.choose (t + 1) ^ (-1 / t)`; `statDist_le_hilbertTower` gives the doubly exponential
  accuracy of eq. (14.57).
* `HilbertMB.Stab.hilbertLevelUnit`, `toleratesRate_hilbertTower_unit`, `toleratesRate_htCnotUnit`:
  non-vacuity, with the Steane code (`A = 224`, `t = 1`), for circuits with a trivial readout.
* `HilbertMB.exists_smul_of_coherentEC`, `not_coherentEC_of_not_scalar`: an isometry that
  propagates errors to product operators (as Clifford unitaries do with Pauli errors) and corrects
  three of them coherently with a fixed ancilla state forces their product to act as a scalar on
  the code. Hence the EC gadgets of a compiled Steane `FT(C)` cannot be unitary Clifford
  circuits.

## What remains

* The hypothesis `HilbertLevel.sim` is not discharged for a real code: the compiled `FT(C)` of
  the Steane code needs EC gadgets, which use measurement and classically controlled corrections
  (Chapter 12), while `HilbertStrip.StripCircuit` has unitary locations only and reads out only at
  the end; by `not_coherentEC_of_not_scalar` the EC gadgets cannot be Clifford unitaries, and
  coherent (Toffoli) EC needs fault-tolerant Toffoli gadgets at the next level, which again use
  measurement or magic states. Discharging it needs a circuit model with mid-circuit measurement
  and classical feed-forward, and the gadget properties of the Steane gadgets with environments
  attached to their qubits.
* The non-vacuity instances have a trivial readout (`Out = Unit`), for which the outcome
  distribution of every realization is the ideal one.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, Theorem 10.4, Section 14.3 (Lemma 14.5,
Theorems 14.6, 14.7, eqs. (14.49), (14.50), (14.57)), Section 15.3 and Figure 15.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

/-! ### The level reduction of a compiled `FT(C)` -/

section OfEmbedding

variable {Out : Type*} [Fintype Out] {n n' : ℕ} {B Lk Le Lg : Type} [Fintype B] [DecidableEq B]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  (Λ : Layout n B Lk) (e : Fin (n' + 2) ↪ Site n Lk Le Lg)

/-- The locations of a circuit in the exRec of the location `j` of `C`, if `e` sends its locations
to locations of `FT(C)`. -/
def Layout.exRecPre (j : Fin (n + 2)) : Finset (Fin (n' + 2)) :=
  univ.filter fun x => e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false

omit [Fintype B] [DecidableEq B] in
theorem Layout.card_exRecPre_le (j : Fin (n + 2)) :
    #(Λ.exRecPre e j) ≤ #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) :=
  card_le_card_of_injOn e (fun _ hx => (mem_filter.1 hx).2) e.injective.injOn

/-- **The level reduction from an embedding of the locations** (Gottesman, Lemma 14.5,
Theorem 14.6, Procedure 14.1): the locations of `N₁` are locations of `FT(C)`, and a realization
of `N₁` confined to `F'` has the outcome distribution of a realization of `N₀` confined to the bad
locations of the image of `F'` (`sim`). The malignant sets of a location of `C` are the sets of
`t + 1` locations of `N₁` in its exRec. -/
def Layout.levelReductionOfEmb {N₁ : NoisyCircuit (Fin (n' + 2)) Out}
    {N₀ : NoisyCircuit (Fin (n + 2)) Out} (t : ℕ)
    (sim : ∀ {F' : Finset (Fin (n' + 2))} (r : N₁.Real F'), ∃ r0 : N₀.Real
      (Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map e)),
      N₀.out r0 = N₁.out r) : LevelReduction N₁ N₀ where
  bad F' := Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map e)
  malignant j := (Λ.exRecPre e j).powersetCard (t + 1)
  sim r := sim r
  exists_disjoint_witness F' := by
    obtain ⟨g, hg, hd⟩ := Λ.W.exists_disjoint_witness_full (Le := Le) (Lg := fun _ => Lg)
      (t := t) (F'.map e)
    refine ⟨fun j => F'.filter fun x => e x ∈ g j, fun j hj => ⟨?_, filter_subset _ _⟩,
      fun j hj j' hj' hne => ?_⟩
    · obtain ⟨hgm, hgs⟩ := hg j hj
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hgm
      have hmap : (F'.filter fun x => e x ∈ g j).map e = g j := by
        ext y
        simp only [mem_map, mem_filter]
        constructor
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩
          exact hx
        · intro hy
          obtain ⟨x, hx, rfl⟩ := mem_map.1 (hgs hy)
          exact ⟨x, ⟨hx, hy⟩, rfl⟩
      refine mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩
      · exact mem_filter.2 ⟨mem_univ _, hsub (mem_filter.1 hx).2⟩
      · rw [← card_map e, hmap, hcard]
    · rw [disjoint_left]
      intro x hx hx'
      exact disjoint_left.1 (hd j hj j' hj' hne) (mem_filter.1 hx).2 (mem_filter.1 hx').2

end OfEmbedding

/-! ### One level of a Hilbert-space tower -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

/-- **A simulation of a realization of the next level by `FT(C)`**: a block code `Q` (whose
syndrome register `Rb` may hold the environments of the physical qubits), a simulation `P` of `C`
by `Q` with the product \*-decoder whose good exRecs (those without the criterion `Bad`) are correct
with local filters, and a realization of the noisy `FT(C)` confined to `Φ` with the outcome
distribution `out`. -/
structure LevelWitness (C : StripCircuit n (B → Lb) Out) (Λ : Layout n B Lk)
    (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop)
    (Φ : Finset (Site n Lk Le Lg)) (out : Out → ℝ) : Type 1 where
  /-- The physical system of a block. -/
  Y : Type
  /-- The syndrome register of a block. -/
  Rb : Type
  [instFintypeY : Fintype Y]
  [instDecEqY : DecidableEq Y]
  [instFintypeRb : Fintype Rb]
  [instDecEqRb : DecidableEq Rb]
  /-- The block code. -/
  Q : BlockCode Y Lb Rb
  /-- The simulation `FT(C)`. -/
  P : MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg
  /-- Its \*-decoder is the product of the decoders of the blocks. -/
  dec_eq : P.dec = Q.gDec B
  /-- Theorem 14.1 with local filters. -/
  correct : P.CorrectFL Bad
  /-- The realization of the noisy `FT(C)`. -/
  real : P.Realization Φ
  /-- It has the outcome distribution `out`. -/
  out_eq : real.out = out

attribute [instance] LevelWitness.instFintypeY LevelWitness.instDecEqY
  LevelWitness.instFintypeRb LevelWitness.instDecEqRb

/-- **One level of a Hilbert-space tower, for a criterion of bad exRecs** (Gottesman, Section 14.3
and Definition 10.5): the circuit `C'` with block-local faults is a compiled `FT(C)`. Its locations
are locations of the noisy `FT(C)` (`e`, injective), the gates of `C` act on their blocks, and every
realization of `C'` with block-local faults confined to `F'`, with environments of any type, is a
realization of the noisy `FT(C)` confined to the image of `F'`, for a simulation of `C` by a block
code whose exRecs without the criterion `Bad` are correct (`LevelWitness`), with the same outcome
distribution. -/
structure HilbertLevelBy {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] (C' : StripCircuit n' (B' → Lb') Out) (blk' : Fin (n' + 2) → Finset B')
    (C : StripCircuit n (B → Lb) Out) (Λ : Layout n B Lk)
    (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop) where
  /-- The location of `FT(C)` of each location of `C'`. -/
  e : Fin (n' + 2) ↪ Site n Lk Le Lg
  /-- The gates of `C` act on their blocks. -/
  gate_local : ∀ j, Matrix.IsSupportedOn (X := fun _ : B => Lb) (C.gate j) (Λ.blk j)
  /-- Every realization of `C'` with block-local faults is a realization of `FT(C)`. -/
  sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyLocalRealization blk' F'),
    Nonempty (LevelWitness C Λ Bad (F'.map e) r.real.toRealization.out)

/-- **One level of a Hilbert-space tower** (Gottesman, Section 14.3 and Definition 10.5): the
exRecs with at most `t` faults are correct. -/
abbrev HilbertLevel {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
    [DecidableEq Lb'] (C' : StripCircuit n' (B' → Lb') Out) (blk' : Fin (n' + 2) → Finset B')
    (C : StripCircuit n (B → Lb) Out) (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) [Fintype Le]
    [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] :=
  HilbertLevelBy C' blk' C Λ (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)

section

variable {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C' : StripCircuit n' (B' → Lb') Out} {blk' : Fin (n' + 2) → Finset B'}
  {C : StripCircuit n (B → Lb) Out} {Λ : Layout n B Lk}

/-- **One level of a Hilbert-space tower as a level of simulations** (Gottesman, Lemma 14.5): the
noisy `C'` with block-local faults is simulated by the noisy `C` with block-local faults at the bad
locations of Procedure 14.1 with the criterion `Bad`. The simulated faults are again block-local
(`MBSim.levelReductionLocal`): the noise class is closed under the level reduction. -/
noncomputable def HilbertLevelBy.toSimLevel
    {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    [∀ j cut S, Decidable (Bad j cut S)] (H : HilbertLevelBy C' blk' C Λ Bad)
    {R : BadRule Λ.W Le Lg} (hR : R.bad = Λ.W.badBy Bad) :
    SimLevel (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) R where
  e := H.e
  sim {F'} (r : C'.AnyLocalRealization blk' F') := by
    obtain ⟨w⟩ := H.sim r
    rw [hR]
    exact ⟨(w.real.simRealLocal _ w.Q w.dec_eq H.gate_local w.correct).toAny,
      (w.real.simRealLocal_out w.Q w.dec_eq H.gate_local w.correct).trans w.out_eq⟩

namespace HilbertLevel

variable {t : ℕ}

/-- One level of a Hilbert-space tower is a level of simulations for Procedure 14.1 with at most `t`
faults per exRec. -/
noncomputable def toSimLevel (H : HilbertLevel C' blk' C Λ t Le Lg) :
    SimLevel (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) (BadRule.count Λ.W t Le Lg) :=
  HilbertLevelBy.toSimLevel H rfl

/-- **One level of the threshold theorem under arbitrary CP faults** (Gottesman, Theorem 14.6,
eq. (14.49)): adversarial local stochastic noise of rate at most `q` with block-local faults on
`C'` is simulated by adversarial local stochastic noise of rate at most `A.choose (t + 1) *
q ^ (t + 1)` with block-local faults on `C`. -/
theorem levelReduces (H : HilbertLevel C' blk' C Λ t Le Lg) {A : ℕ}
    (hA : ∀ j, #(Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (C'.noisyLocalAny blk') (C.noisyLocalAny Λ.blk) q
      (A.choose (t + 1) * q ^ (t + 1)) :=
  H.toSimLevel.levelReduces hA I hq

end HilbertLevel

end

end Level

/-! ### The tower -/

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ} {B Lb Lk Le Lg : ℕ → Type}
  [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (Lk k)] [∀ k, DecidableEq (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]

/-- **Theorem 10.4 under arbitrary CP faults, multi-level, from one-level compilation data**
(Gottesman, Theorem 10.4 with Definitions 10.2, 10.3, Theorem 14.7 and eq. (14.50)). Let
`C k` be circuits laid out in blocks `Λ k`, each level `C (k + 1)` with block-local faults a
compiled `FT(C k)` (`HilbertLevel`) whose good exRecs (at most `t ≥ 1` faults) are correct, with
exRecs of at most `A ≥ t + 1` locations. Then the tower of the noisy `C k` **with arbitrary
block-local CP faults** (every faulty location applies any trace-preserving CP map to its blocks
and their environments) tolerates every rate below `A.choose (t + 1) ^ (-1 / t)`: its high levels
compute the ideal outcome distribution of `C 0` to every accuracy. -/
theorem toleratesRate_hilbertTower (C : ∀ k, StripCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, HilbertLevel (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate (A.choose (t + 1)) t) :
    ToleratesRate I (fun k => (C k).noisyLocalAny (Λ k).blk) p :=
  SimLevel.toleratesRate (fun k => (H k).toSimLevel) ht hAt hA I hp0 hp

/-- **The accuracy of the level `l`** of a Hilbert-space tower under arbitrary block-local CP
faults below the threshold (Gottesman, Theorem 14.7, eq. (14.57)): the outcome distribution of
the level `l` under noise of rate `p ≤ p_th` is within `T * p_th * (p / p_th) ^ ((t + 1) ^ l)` of
the ideal outcome distribution of `C 0`, `T` the number of locations of `C 0`. -/
theorem statDist_le_hilbertTower (C : ∀ k, StripCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, HilbertLevel (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ thresholdRate (A.choose (t + 1)) t) (l : ℕ)
    (ν : AdvNoise ((C l).noisyLocalAny (Λ l).blk) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (C 0).ideal ≤ (n 0 + 2 : ℕ) *
      (thresholdRate (A.choose (t + 1)) t * (p / thresholdRate (A.choose (t + 1)) t) ^
        ((t + 1) ^ l)) :=
  SimLevel.statDist_le (N := fun k => (C k).noisyLocalAny (Λ k).blk) (W := fun k => (Λ k).W)
    (fun k => (H k).toSimLevel) ht hAt hA hp0 hp l ν hν

end Tower

/-! ### Non-vacuity: a tower with trivial readout -/

namespace Stab

section TrivialReadout

open Steane713 Hamming743 HilbertStrip HilbertStrip.CodeSim BlockCode

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ}

/-- Two probability distributions on `Unit` are equal. -/
theorem eq_of_isProbDist_unit {d d' : Unit → ℝ} (hd : IsProbDist d) (hd' : IsProbDist d') :
    d = d' := by
  have h := hd.sum_eq_one
  have h' := hd'.sum_eq_one
  rw [Fintype.sum_unique] at h h'
  funext u
  rw [Subsingleton.elim u default, h, h']

/-- The gadget location `0` of every location: an embedding of the locations of `C` into those of
`FT(C)`. -/
def gadEmb (Lk : Type) : Fin (n + 2) ↪ Site n Lk SteaneLe SteaneLg where
  toFun j := DagExRec.Site.gad j (Sum.inl 0 : PauliFrame.TInjection.TLoc (Fin 7) (Fin 7))
  inj' a b h := by
    simp only [DagExRec.Site.gad, Sum.inr.injEq] at h
    exact congrArg Sigma.fst h

/-- **Non-vacuity of `HilbertLevel`** (for circuits with a trivial readout): a circuit of
Clifford+`T` locations with readout in `Unit` is a level of a Hilbert-space tower over itself with
the Steane code, `t = 1`. The compiled `FT(C)` is not that of a real compilation: with a trivial
readout every outcome distribution is the ideal one, so the realization of `FT(C)` may be any. -/
noncomputable def hilbertLevelUnit (C : StripCircuit n (B → Fin 1 → F2) Unit)
    (blk : Fin (n + 2) → Finset B) (hC : ∀ j, IsCliffordTLoc C (Layout.ofUses blk) j) :
    HilbertLevel C (Layout.ofUses blk).blk C (Layout.ofUses blk) 1 SteaneLe SteaneLg where
  e := gadEmb _
  gate_local j := (hC j).isSupportedOn
  sim {F'} r := by
    obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
    obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
    have hff := Layout.ofUses_fedOrFresh blk
    obtain ⟨rr⟩ := steaneMBP_nonempty hZ hX hMin hC (F'.map (gadEmb _))
    have hP := steaneMBP_correctL (C := C) (F := F) (z := z) hff
    exact ⟨{ Y := (Fin 7 → F2), Rb := (Fin Steane713.code.rank → F2), Q := blockCode F z,
              P := steaneMBP C (Layout.ofUses blk) F z, dec_eq := rfl, correct := hP,
              real := rr,
              out_eq := eq_of_isProbDist_unit
                (((steaneMBP C (Layout.ofUses blk) F z).ftNoisyF _ hP.correctF
                  MBSim.not_countBad_empty).isProbDist_out rr)
                r.real.toRealization.isProbDist_out }⟩

/-- **Non-vacuity of `toleratesRate_hilbertTower`**: the constant tower of a circuit of
Clifford+`T` locations on at most two blocks with readout in `Unit` tolerates every rate below
`C(224, 2)⁻¹`. -/
theorem toleratesRate_hilbertTower_unit (C : StripCircuit n (B → Fin 1 → F2) Unit)
    (blk : Fin (n + 2) → Finset B) (hblk : ∀ j, (blk j).card ≤ 2)
    (hC : ∀ j, IsCliffordTLoc C (Layout.ofUses blk) j) (I : Type) [Fintype I] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < thresholdRate ((224 : ℕ).choose 2) 1) :
    ToleratesRate I (fun _ : ℕ => C.noisyLocalAny (Layout.ofUses blk).blk) p :=
  toleratesRate_hilbertTower (n := fun _ => n) (B := fun _ => B) (Lb := fun _ => Fin 1 → F2)
    (Lk := fun _ => _) (Le := fun _ => SteaneLe) (Lg := fun _ => SteaneLg) (fun _ => C)
    (fun _ => Layout.ofUses blk) (fun _ => hilbertLevelUnit C blk hC) one_ne_zero (by norm_num)
    (fun _ j => by
      rw [← steanePBA_eq]
      exact (Layout.ofUses blk).card_exRec_le_of_card_blk hblk j _) I hp0 hp

/-- `H`, `T` and `CNOT` on two qubits, with a trivial readout. -/
noncomputable def htCnotUnit : StripCircuit 3 (Fin 2 → Fin 1 → F2) Unit :=
  { Example.htCnot with read := fun _ => () }

/-- **A concrete instance of the multi-level theorem under arbitrary block-local CP faults**: the
constant tower of `H`, `T` and `CNOT` on two Steane-encoded qubits with a trivial readout. -/
theorem toleratesRate_htCnotUnit (I : Type) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate ((224 : ℕ).choose 2) 1) :
    ToleratesRate I (fun _ : ℕ => htCnotUnit.noisyLocalAny (Layout.ofUses Example.htCnotBlkP).blk)
      p :=
  toleratesRate_hilbertTower_unit htCnotUnit Example.htCnotBlkP Example.htCnotBlkP_card
    Example.htCnot_isCliffordTLocP I hp0 hp

end TrivialReadout

end Stab

/-! ### Why the EC gadgets of a compiled `FT(C)` need more than Pauli-propagating unitaries -/

section NoGo

variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]

/-- The product vector `ψ ⊗ a` of a data register and an ancilla register. -/
def prodVec (ψ : X → ℂ) (a : A → ℂ) : X × A → ℂ :=
  fun p => ψ p.1 * a p.2

omit [DecidableEq X] [DecidableEq A] in
theorem kronecker_mulVec_prodVec (M : Matrix X X ℂ) (N : Matrix A A ℂ) (ψ : X → ℂ)
    (a : A → ℂ) : (M ⊗ₖ N) *ᵥ prodVec ψ a = prodVec (M *ᵥ ψ) (N *ᵥ a) := by
  ext ⟨x, α⟩
  simp only [mulVec, dotProduct, prodVec, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] in
/-- If `u ⊗ v = u' ⊗ w` with `v ≠ 0`, then `u` is a multiple of `u'`. -/
theorem exists_smul_of_prodVec_eq {u u' : X → ℂ} {v w : A → ℂ}
    (h : prodVec u v = prodVec u' w) (hv : v ≠ 0) : ∃ c : ℂ, u = c • u' := by
  obtain ⟨α, hα⟩ : ∃ α, v α ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext hc)
  refine ⟨w α / v α, funext fun x => ?_⟩
  have hx := congrFun h (x, α)
  simp only [prodVec] at hx
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hα, hx]
  ring

omit [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] in
theorem prodVec_eq_zero_iff {u : X → ℂ} {v : A → ℂ} (hv : v ≠ 0) : prodVec u v = 0 ↔ u = 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_smul_of_prodVec_eq (u' := 0) (w := v)
      (h.trans (funext fun p => by simp [prodVec])) hv
    rw [hc, smul_zero]
  · rintro rfl
    funext p
    simp [prodVec]

/-- **Coherent error correction by Pauli-propagating unitaries is impossible** (the obstruction to
compiling the EC gadgets of `FT(C)` into Clifford locations without measurement; Gottesman,
Chapter 12 and Section 15.3). Let `U` be an isometry of a data register `X` and an ancilla register
`A`, the ancilla prepared in the state `a₀ ≠ 0`, and `E₀, E₁, E₂` unitary errors on the data that
`U` propagates to product operators, `U (Eᵢ ⊗ 1) = (Pᵢ ⊗ Qᵢ) U` (as every Clifford unitary does
with Pauli errors). If `U` corrects coherently the errors `1, E₀, E₁, E₂` on the code
(`U (Eᵢ ψ ⊗ a₀) = ψ ⊗ aᵢ`, the ancilla output independent of the code state `ψ`), then the product
`L = E₀ E₁ E₂`, if it preserves the code, acts on every code state as a scalar: it is not a
nontrivial logical operator. For the Steane code and three single-qubit `X` errors on the support
of a weight-`3` logical `X̄`, this contradicts the correction of single-qubit errors: Steane EC
needs a measurement and a classically controlled correction, or a coherent classical syndrome
decoding with non-Clifford (Toffoli) gates (Section 15.3, Figure 15.5). -/
theorem exists_smul_of_coherentEC (U : Matrix (X × A) (X × A) ℂ) (hU : Uᴴ * U = 1)
    {a₀ : A → ℂ} (ha₀ : a₀ ≠ 0) (E P : Fin 3 → Matrix X X ℂ) (Qm : Fin 3 → Matrix A A ℂ)
    (hEu : ∀ i, (E i)ᴴ * E i = 1) (hprop : ∀ i, U * (E i ⊗ₖ 1) = (P i ⊗ₖ Qm i) * U)
    (code : Set (X → ℂ)) (aout : Option (Fin 3) → A → ℂ)
    (hcorr0 : ∀ ψ ∈ code, U *ᵥ prodVec ψ a₀ = prodVec ψ (aout none))
    (hcorr : ∀ i, ∀ ψ ∈ code, U *ᵥ prodVec (E i *ᵥ ψ) a₀ = prodVec ψ (aout (some i)))
    (hL : ∀ ψ ∈ code, (E 0 * E 1 * E 2) *ᵥ ψ ∈ code) :
    ∀ ψ ∈ code, ∃ c : ℂ, (E 0 * E 1 * E 2) *ᵥ ψ = c • ψ := by
  intro ψ hψ
  by_cases hψ0 : ψ = 0
  · exact ⟨0, by rw [hψ0, mulVec_zero, smul_zero]⟩
  -- `U` and the errors are injective
  have hUinj : ∀ v, U *ᵥ v = 0 → v = 0 := fun v hv => by
    rw [← one_mulVec v, ← hU, ← mulVec_mulVec, hv, mulVec_zero]
  have hEinj : ∀ i v, E i *ᵥ v = 0 → v = 0 := fun i v hv => by
    rw [← one_mulVec v, ← hEu i, ← mulVec_mulVec, hv, mulVec_zero]
  have hzero : ∀ u : X → ℂ, prodVec u (0 : A → ℂ) = 0 := fun u => funext fun p => by
    simp [prodVec]
  have hk : ∀ i w, prodVec (E i *ᵥ w) a₀ = (E i ⊗ₖ 1) *ᵥ prodVec w a₀ := fun i w => by
    rw [kronecker_mulVec_prodVec, one_mulVec]
  have hstep : ∀ i v, U *ᵥ ((E i ⊗ₖ 1) *ᵥ v) = (P i ⊗ₖ Qm i) *ᵥ (U *ᵥ v) := fun i v => by
    rw [mulVec_mulVec, hprop i, ← mulVec_mulVec]
  -- every propagated error acts on `ψ` as a scalar
  have hP : ∀ i, ∃ c : ℂ, P i *ᵥ ψ = c • ψ := by
    intro i
    have h1 : U *ᵥ prodVec (E i *ᵥ ψ) a₀ = prodVec (P i *ᵥ ψ) (Qm i *ᵥ aout none) := by
      rw [hk, hstep, hcorr0 ψ hψ, kronecker_mulVec_prodVec]
    have hQ : Qm i *ᵥ aout none ≠ 0 := by
      intro h0
      rw [h0, hzero] at h1
      have h2 := hUinj _ h1
      rw [prodVec_eq_zero_iff ha₀] at h2
      exact hψ0 (hEinj i ψ h2)
    rw [hcorr i ψ hψ] at h1
    exact exists_smul_of_prodVec_eq h1.symm hQ
  obtain ⟨c₀, h₀⟩ := hP 0
  obtain ⟨c₁, h₁⟩ := hP 1
  obtain ⟨c₂, h₂⟩ := hP 2
  -- the ancilla output of a corrected code state is nonzero
  have ha1 : aout none ≠ 0 := by
    intro h0
    have h := hcorr0 ψ hψ
    rw [h0, hzero] at h
    exact hψ0 ((prodVec_eq_zero_iff ha₀).1 (hUinj _ h))
  -- the logical operator, propagated through `U`
  have hLψ : (E 0 * E 1 * E 2) *ᵥ ψ = E 0 *ᵥ (E 1 *ᵥ (E 2 *ᵥ ψ)) := by
    rw [mulVec_mulVec, mulVec_mulVec]
  have hprop3 : U *ᵥ prodVec ((E 0 * E 1 * E 2) *ᵥ ψ) a₀ =
      prodVec ((c₀ * c₁ * c₂) • ψ) (Qm 0 *ᵥ (Qm 1 *ᵥ (Qm 2 *ᵥ aout none))) := by
    rw [hLψ, hk, hstep, hk, hstep, hk, hstep, hcorr0 ψ hψ, kronecker_mulVec_prodVec,
      kronecker_mulVec_prodVec, kronecker_mulVec_prodVec]
    simp only [h₀, h₁, h₂, mulVec_smul, smul_smul]
    congr 2
    ring
  rw [hcorr0 _ (hL ψ hψ)] at hprop3
  obtain ⟨d, hd⟩ := exists_smul_of_prodVec_eq hprop3 ha1
  exact ⟨d * (c₀ * c₁ * c₂), by rw [hd, smul_smul]⟩

/-- **No Pauli-propagating coherent EC for a code with a nontrivial weight-3 logical** (the
contrapositive of `exists_smul_of_coherentEC`): if the product `E₀ E₁ E₂` of three correctable
unitary errors preserves the code and does not act on some code state as a scalar, no isometry
propagating the errors to product operators corrects them coherently with a fixed ancilla
state. -/
theorem not_coherentEC_of_not_scalar (U : Matrix (X × A) (X × A) ℂ) (hU : Uᴴ * U = 1)
    {a₀ : A → ℂ} (ha₀ : a₀ ≠ 0) (E P : Fin 3 → Matrix X X ℂ) (Qm : Fin 3 → Matrix A A ℂ)
    (hEu : ∀ i, (E i)ᴴ * E i = 1) (hprop : ∀ i, U * (E i ⊗ₖ 1) = (P i ⊗ₖ Qm i) * U)
    (code : Set (X → ℂ)) (hL : ∀ ψ ∈ code, (E 0 * E 1 * E 2) *ᵥ ψ ∈ code)
    (hnt : ∃ ψ ∈ code, ∀ c : ℂ, (E 0 * E 1 * E 2) *ᵥ ψ ≠ c • ψ) :
    ¬ ∃ aout : Option (Fin 3) → A → ℂ,
      (∀ ψ ∈ code, U *ᵥ prodVec ψ a₀ = prodVec ψ (aout none)) ∧
        ∀ i, ∀ ψ ∈ code, U *ᵥ prodVec (E i *ᵥ ψ) a₀ = prodVec ψ (aout (some i)) := by
  rintro ⟨aout, h0, h⟩
  obtain ⟨ψ, hψ, hne⟩ := hnt
  obtain ⟨c, hc⟩ := exists_smul_of_coherentEC U hU ha₀ E P Qm hEu hprop code aout h0 h hL ψ hψ
  exact hne c hc

end NoGo

end HilbertMB
