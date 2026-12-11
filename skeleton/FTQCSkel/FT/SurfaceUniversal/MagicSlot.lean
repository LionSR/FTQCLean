/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.Program

/-!
# Magic-state slots with their delivered states

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.5 (Protocol 13.2,
Protocol 13.4) and §17.3.5.

`SurfaceComputation.IsFactorySlot` records the outcomes of a 15-to-1 factory as labels, with a
bad input treated as `Z|T⟩`; the state actually delivered is tied to the label only by the
hypothesis `ReadOp.deliver`. Here a slot carries the logical state it delivers on every run,
and "good" means that this state is a multiple of `|T⟩`. A bad input is then an arbitrary
state, and a round is sound because a product of fifteen states of which at most two are not
multiples of `|T⟩` is taken by every Kraus operator of Protocol 13.2 to a multiple of `|T⟩`.

## Main definitions

* `tensorVec χ`: the product state of fifteen one-qubit states.
* `IsMagicSlot path ρ K ε₀ δ k R out st`: a level-`k` slot with outcome `out` and delivered
  logical state `st`.
* `encLogical m`: the encoding of a one-qubit state in `surfaceCode m`.
* `ReadOp.ofMagicSlot`: the readout-with-delivery operation whose delivered state is the
  encoded state of a slot; its field `deliver` is proved.

## Main statements

* `protocol132Kraus_mulVec_tensorVec`: at most two inputs that are not multiples of `|T⟩` give
  an output that is a multiple of `|T⟩` (the code of Protocol 13.2 detects two errors).
* `IsMagicSlot.deliver`, `IsMagicSlot.slotBound`: a good slot delivers a multiple of `|T⟩`, and
  the slot has the factory bound `factoryBound 15 3 K ε₀ δ k` of `IsFactorySlot`.
* `surface_threshold_numbers`: the choice of the distance and of the factory level.
* `universal_surgery_threshold_magic`: the threshold statement of
  `universal_surgery_threshold_prepared` with `IsMagicSlot` in place of `IsFactorySlot`.

## Restrictions

The delivered state of a slot is a logical state on every run, also when the slot is bad
(gadget laws in the library speak about code states only). A round is given by its Kraus
operator on the fifteen logical inputs, a multiple of a Kraus operator of Protocol 13.2 when
the round does not fail (`law`), and a round on good inputs that does not fail is accepted
(`hacc`, as in `IsFactorySlot.step`). The register program that implements the round, and the
level-`0` slots from `SurfaceGrowth.NoisyGrowth`, are not constructed here.
-/

open Finset Matrix

namespace SurfaceComputation

open Distillation DistillationHilbert GateTeleportation MagicTwirl LatticeSurgery

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- The product state of fifteen one-qubit states. -/
def tensorVec (χ : Q15 → F2 → ℂ) : (Q15 → F2) → ℂ := fun x => ∏ i, χ i (x i)

open Classical in
/-- **Protocol 13.2 on arbitrary bad inputs.** If at most two of the fifteen inputs are not
multiples of `|T⟩`, every Kraus operator of the protocol gives a multiple of `|T⟩` (possibly
zero): the components of the input with a `Z` on a nonempty set of at most two qubits are
rejected. -/
theorem protocol132Kraus_mulVec_tensorVec (b : Q15 → F2) (χ : Q15 → F2 → ℂ)
    (h : (univ.filter fun i => ¬ ∃ κ : ℂ, χ i = κ • magicStateT).card ≤ 2) :
    ∃ c : ℂ, protocol132Kraus b *ᵥ tensorVec χ = c • magicStateT := by
  -- SKEL unit=g17.surface_magic size=L route=expand bad factors in T, ZT; see unit
  sorry

variable {Loc : Type*} [DecidableEq Loc] {Ω : Type*}

/-- **A level-`k` magic-state slot with its delivered state** (`K` candidates per slot,
injection weight `ε₀`, round-failure weight `δ`).

* `leaf`: an injected state never rejects, is bad only on a witnessed event of weight `ε₀`, and
  when good is a multiple of `|T⟩`.
* `step`: candidate `c` takes fifteen level-`k` slots in pairwise disjoint regions and applies
  the Kraus operator `noisy c ω` to the product of their states; if its gadgets do not fail
  (`nodeFail c`, witnessed with weight `δ`) this is a multiple of a Kraus operator of
  Protocol 13.2. The candidate is accepted on `acc c` (never with a rejected input, always
  without failure on good inputs); an accepted candidate is good when its output is a multiple
  of `|T⟩`. The slot outputs the first accepted candidate and delivers its state. -/
inductive IsMagicSlot (path : Ω → Finset Loc) (ρ : Loc → ℝ) (K : ℕ) (ε₀ δ : ℝ) :
    ℕ → Finset Loc → (Ω → Outcome) → (Ω → F2 → ℂ) → Prop
  | leaf {R : Finset Loc} {out : Ω → Outcome} {st : Ω → F2 → ℂ}
      (never : ∀ ω, out ω ≠ .reject)
      (inj : Witnessed path ρ R (fun ω => out ω = .bad) ε₀)
      (good : ∀ ω, out ω = .good → ∃ κ : ℂ, st ω = κ • magicStateT) :
      IsMagicSlot path ρ K ε₀ δ 0 R out st
  | step {k : ℕ} {child : Fin K → Q15 → Ω → Outcome} {cst : Fin K → Q15 → Ω → F2 → ℂ}
      {Rc : Fin K → Q15 → Finset Loc} {nodeFail : Fin K → Ω → Prop} {Rn : Fin K → Finset Loc}
      {acc : Fin K → Ω → Prop} {noisy : Fin K → Ω → Matrix F2 (Q15 → F2) ℂ}
      {cand : Fin K → Ω → Outcome} {out : Ω → Outcome} {st : Ω → F2 → ℂ}
      (hchild : ∀ c i, IsMagicSlot path ρ K ε₀ δ k (Rc c i) (child c i) (cst c i))
      (hnode : ∀ c, Witnessed path ρ (Rn c) (nodeFail c) δ)
      (disjChild : ∀ c i j, i ≠ j → Disjoint (Rc c i) (Rc c j))
      (disjCand : ∀ c c', c ≠ c' →
        Disjoint (Rn c ∪ univ.biUnion (Rc c)) (Rn c' ∪ univ.biUnion (Rc c')))
      (law : ∀ c ω, ¬ nodeFail c ω →
        ∃ (κ : ℂ) (b : Q15 → F2), noisy c ω = κ • protocol132Kraus b)
      (hacc : ∀ c ω, ¬ nodeFail c ω → (∀ i, child c i ω = .good) → acc c ω)
      (hrej : ∀ c ω, acc c ω → ∀ i, child c i ω ≠ .reject)
      (candReject : ∀ c ω, cand c ω = .reject ↔ ¬ acc c ω)
      (candGood : ∀ c ω, cand c ω = .good ↔ acc c ω ∧
        ∃ κ : ℂ, noisy c ω *ᵥ tensorVec (fun i => cst c i ω) = κ • magicStateT)
      (first : ∀ ω, out ω = firstAccepted (List.ofFn fun c => cand c ω))
      (hst : ∀ ω c, acc c ω → (∀ c', c' < c → ¬ acc c' ω) →
        st ω = noisy c ω *ᵥ tensorVec (fun i => cst c i ω)) :
      IsMagicSlot path ρ K ε₀ δ (k + 1) (univ.biUnion fun c => Rn c ∪ univ.biUnion (Rc c))
        out st

variable {path : Ω → Finset Loc} {ρ : Loc → ℝ} {K : ℕ} {ε₀ δ : ℝ}

/-- **A good slot delivers a multiple of `|T⟩`**, at every level. -/
theorem IsMagicSlot.deliver {k : ℕ} {R : Finset Loc} {out : Ω → Outcome} {st : Ω → F2 → ℂ}
    (h : IsMagicSlot path ρ K ε₀ δ k R out st) (ω : Ω) (hω : out ω = .good) :
    ∃ κ : ℂ, st ω = κ • magicStateT := by
  -- SKEL unit=g17.surface_magic size=M route=cases h; first accepted candidate; candGood, hst
  sorry

/-- **The factory bound for slots with delivered states**: the bound of
`IsFactorySlot.slotBound` for the 15-to-1 protocol, which detects two bad inputs. -/
theorem IsMagicSlot.slotBound (hρ : ∀ l, 0 ≤ ρ l) {k : ℕ} {R : Finset Loc} {out : Ω → Outcome}
    {st : Ω → F2 → ℂ} (h : IsMagicSlot path ρ K ε₀ δ k R out st) :
    SlotBound path ρ R out (factoryBound 15 3 K ε₀ δ k) := by
  -- SKEL unit=g17.surface_magic size=L route=induction; Witnessed.atLeast, slot_witnessed
  sorry

/-- The encoding of a one-qubit state in `surfaceCode m`. -/
noncomputable def encLogical (m : ℕ) (v : F2 → ℂ) : (SurfaceQubit m → F2) → ℂ :=
  v 0 • (surfaceLogicalBlock m).ket 0 + v 1 • (surfaceLogicalBlock m).ket 1

/-- The encoding commutes with scalars. -/
theorem encLogical_smul (m : ℕ) (κ : ℂ) (v : F2 → ℂ) :
    encLogical m (κ • v) = κ • encLogical m v := by
  simp [encLogical, smul_add, smul_smul]

/-- An encoded state is a code state. -/
theorem encLogical_mem (m : ℕ) (v : F2 → ℂ) :
    encLogical m v ∈ (surfaceCode m).toStabCode.codeSpace := by
  -- SKEL unit=g17.surface_magic size=S route=the two encoded basis states are code states
  sorry

/-- **A readout with delivery from a slot with a delivered state**: the delivered state is the
encoded state of the slot, the intended state is the encoded `|T⟩`, and `ReadOp.deliver` holds
because a good slot delivers a multiple of `|T⟩`. -/
noncomputable def ReadOp.ofMagicSlot {n d nT : ℕ} {slot : Fin nT → Ω → Outcome} (i j : Fin n)
    (ne : i ≠ j) (emb : SurfaceQubit (d - 1) ↪ Loc) (loc : Ω → Finset (SurfaceQubit (d - 1)))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) (y : Ω → SurfaceQubit (d - 1) → F2) (k : Fin nT)
    (st : Ω → F2 → ℂ) (hk : ∀ ω, slot k ω = .good → ∃ κ : ℂ, st ω = κ • magicStateT) :
    ReadOp Ω Loc n d path slot :=
  ⟨i, j, ne, emb, loc, hloc, y, encLogical (d - 1) magicStateT, encLogical_mem _ _,
    fun ω => encLogical (d - 1) (st ω), k, fun ω hω => by
      obtain ⟨κ, hκ⟩ := hk ω hω
      exact ⟨κ, by rw [hκ, encLogical_smul]⟩⟩

/-- **The choice of the distance and of the factory level** (the arithmetic of
`surface_threshold`, which does not depend on the computation). Below the threshold there are
constants `a`, `b` such that for all `N` and `ε` a distance `d` and a level `r` with
`d, 3 ^ r ≤ a log (N / ε) + b` make the union bound of `cG N` gadgets of weight
`uniformBound c Δ p d` and `N` slots of level `r` at most `ε`. -/
theorem surface_threshold_numbers {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        cG * N * uniformBound c Δ p d +
          N * factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r ≤ ε := by
  -- SKEL unit=g17.surface_magic size=L route=the proof of surface_threshold up to hfin; see unit
  sorry

open scoped Classical in
/-- **§17.3.5 with magic states that carry their delivered states.** The statement of
`universal_surgery_threshold_prepared` with every slot an `IsMagicSlot` of level `r`: no
hypothesis on the labels of a factory beyond its construction, and the delivery of every
readout built by `ReadOp.ofMagicSlot` is a theorem (`IsMagicSlot.deliver`). -/
theorem universal_surgery_threshold_magic {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG cR ε₀ p : ℝ}
    (hc : 36 ≤ c) (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n nT : ℕ) (slotRegion : Fin nT → Finset Loc)
            (slot : Fin nT → Ω → Distillation.Outcome) (st : Fin nT → Ω → F2 → ℂ)
            (prog : List (SurgeryOpV Ω Loc n d path slot p (uniformBound (2 * c) Δ p d))),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ j, IsMagicSlot path (fun _ => p) 3 ε₀
            (cR * uniformBound (2 * c) Δ p d) r (slotRegion j) (slot j) (st j)) →
          ∑ ω with RunWrong ((prog.map SurgeryOpV.toPairStep).map PairStep.lift) ω,
            μ ω ≤ ε := by
  -- SKEL unit=g17.surface_magic size=M route=numbers at 2 c; register_prob_runWrong_le; slotBound
  sorry

end SurfaceComputation
