/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.RealGadget

/-!
# The run of a program by gadgets is a realization

Given one `Gadget` for every instruction of a program, `Realization.ofGadgets` is the noisy
run of the program: the coordinate of step `t` carries a set of faulty slots and either the
mark that the step was skipped or a record of one of the gadgets; the operator of step `t` is
the identity on the skipped mark when the guard fails, the operator of the gadget of `t` on its
own records when the guard holds, and zero otherwise. Completeness, causality, the scalars and
their unbiasedness, and the law of every step follow from the fields of the gadgets, and the
event that a step is not good is witnessed by fault sets among the slots of its gadget.

`surface_threshold_gadgets` is the threshold statement of Section 17.3.5 for the run of the
compiled program of a word by any gadgets of the instructions: no realization is assumed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (eq. (17.13)) and Theorem 10.4.
-/

open Finset Matrix

namespace SurfaceComputation

variable {κ : Type} [Fintype κ] [DecidableEq κ] {V : Type} [Fintype V] [DecidableEq V]
  {enc : ((κ → F2) → ℂ) →ₗ[ℂ] (V → ℂ)} {p β : ℝ} {P : List (GInstr κ)}

/-- The fault locations of the run of a program by gadgets: the slots of the gadgets of all
steps. -/
abbrev RunLoc (G : ∀ t : Fin P.length, Gadget enc (P.get t).instr.kraus p β) : Type :=
  Σ t : Fin P.length, (G t).Slot

/-- The coordinate of a step of the run: a set of faulty locations and either the mark `none`
of a skipped step or a record of the gadget of some step. -/
abbrev RunCoord (G : ∀ t : Fin P.length, Gadget enc (P.get t).instr.kraus p β) : Type :=
  Finset (RunLoc G) × Option (Σ t : Fin P.length, (G t).Rec)

namespace Run

variable (G : ∀ t : Fin P.length, Gadget enc (P.get t).instr.kraus p β)

/-- The recorded bit of a coordinate: that of its record, and `0` for a skipped step. -/
def bit (θ : RunCoord G) : F2 := θ.2.elim 0 fun x => (G x.fst).bit x.snd

/-- The slots of the gadget of step `t` among a set of faulty locations. -/
def slots (t : Fin P.length) (F : Finset (RunLoc G)) : Finset (G t).Slot :=
  univ.filter fun s => (⟨t, s⟩ : RunLoc G) ∈ F

/-- Whether the guard of step `t` holds on the bits recorded before `t`. -/
def guard (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Bool :=
  (P.get t).guard (pastRec t fun s => bit G (ω s))

/-- The fault path of a run: the location `(t, s)` is faulty if it is in the fault set of the
coordinate of step `t`. -/
def path (ω : Fin P.length → RunCoord G) : Finset (RunLoc G) :=
  univ.filter fun l => l ∈ (ω l.fst).1

/-- **The operator of step `t` of the run.** On the mark of a skipped step: the identity if the
guard fails and zero if it holds. On a record of the gadget of step `t` when the guard holds:
the operator of that gadget for the faulty slots of step `t`. Zero otherwise. -/
def A (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Matrix V V ℂ :=
  (ω t).2.elim (if guard G t ω then 0 else 1) fun x =>
    if x.fst = t ∧ guard G t ω = true then (G x.fst).op (slots G x.fst (ω t).1) x.snd else 0

/-- Step `t` is good on a run unless it is executed and its gadget fails. -/
def Good (t : Fin P.length) (ω : Fin P.length → RunCoord G) : Prop :=
  ∀ x, (ω t).2 = some x → x.fst = t → guard G t ω = true →
    ¬ (G x.fst).fails (slots G x.fst (ω t).1, x.snd)

/-- The scalar of step `t` of the run: one on a rightly skipped step, the scalar of the gadget
on an executed step, zero otherwise. -/
noncomputable def c (t : Fin P.length) (ω : Fin P.length → RunCoord G) : ℂ :=
  (ω t).2.elim (if guard G t ω then 0 else 1) fun x =>
    if x.fst = t ∧ guard G t ω = true then (G x.fst).scalar (slots G x.fst (ω t).1) x.snd
    else 0

-- SKEL unit=g17.su4_run size=S route=the guard reads coordinates before t only (pastRec_congr)
/-- The operator of a step depends on the coordinates up to its own only. -/
theorem A_causal (t : Fin P.length) (ω ω' : Fin P.length → RunCoord G)
    (h : ∀ s ≤ t, ω s = ω' s) : A G t ω = A G t ω' := by
  sorry

open Classical in
-- SKEL unit=g17.su4_run size=M route=split the sum over Option and Sigma; Gadget.complete of G t
/-- For every past and every fault set the operators of a step are a complete Kraus family. -/
theorem A_complete (t : Fin P.length) (ω : Fin P.length → RunCoord G)
    (f : Finset (RunLoc G)) (ψ : V → ℂ) :
    ∑ θ : RunCoord G with θ.1 = f, vecNormSq (A G t (Function.update ω t θ) *ᵥ ψ) =
      vecNormSq ψ := by
  sorry

-- SKEL unit=g17.su4_run size=S route=as A_causal
/-- The scalar and the good event of a step depend on the coordinates up to its own only. -/
theorem c_causal (t : Fin P.length) (ω ω' : Fin P.length → RunCoord G)
    (h : ∀ s ≤ t, ω s = ω' s) : c G t ω = c G t ω' ∧ (Good G t ω ↔ Good G t ω') := by
  sorry

open Classical in
-- SKEL unit=g17.su4_run size=M route=Gadget.sum_normSq_scalar_le with LInstr.kraus_eq_zero_or_unit
/-- The scalars of a step are unbiased. -/
theorem c_unbiased (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ) (t : Fin P.length)
    (ω : Fin P.length → RunCoord G) (f : Finset (RunLoc G)) (l : F2) :
    ∑ θ : RunCoord G with θ.1 = f ∧ bit G θ = l ∧ Good G t (Function.update ω t θ),
      Complex.normSq (c G t (Function.update ω t θ)) ≤ 1 := by
  sorry

-- SKEL unit=g17.su4_run size=M route=cases on the coordinate of t; Gadget.scalar_spec; progOp
/-- **The law of a step of the run**: on a good run it acts on encoded states as its scalar
times the encoded operator of the program for the recorded bits. -/
theorem A_law (t : Fin P.length) (ω : Fin P.length → RunCoord G) (h : Good G t ω)
    (φ : (κ → F2) → ℂ) :
    A G t ω *ᵥ enc φ = c G t ω • enc (progOp P t (fun s => bit G (ω s)) *ᵥ φ) := by
  sorry

-- SKEL unit=g17.su4_run size=M route=image of the bad family of G t under Sigma.mk t
/-- **The event that step `t` is not good is witnessed** by sets of faulty slots of the gadget
of `t`, with the weight of that gadget. -/
theorem witnessed_not_good (t : Fin P.length) :
    Witnessed (path G) (fun _ => p) (univ.map ⟨Sigma.mk t, sigma_mk_injective⟩)
      (fun ω => ¬ Good G t ω) β := by
  sorry

end Run

/-- **The run of a program by gadgets**, one for every instruction, as a realization: no
hypothesis beyond the fields of the gadgets and the norm preservation of the encoding. -/
noncomputable def Realization.ofGadgets (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
    (G : ∀ t : Fin P.length, Gadget enc (P.get t).instr.kraus p β) :
    Realization P (RunLoc G) (RunCoord G) (Finset (RunLoc G)) V where
  path := Run.path G
  flt := Prod.fst
  bit := Run.bit G
  A := Run.A G
  causal := Run.A_causal G
  complete t ω f ψ := by classical convert Run.A_complete G t ω f ψ
  enc := enc
  enc_norm := henc
  good := Run.Good G
  c := Run.c G
  causal_c := Run.c_causal G
  unbiased t ω f l := by classical convert Run.c_unbiased G henc t ω f l
  law := Run.A_law G

open Classical in
-- SKEL unit=g17.su4_run size=M route=proof of surface_threshold_words with P := prog gl
/-- **The threshold for surface-code computation, for the run of a word by gadgets**
(Section 17.3.5, in the form of Theorem 10.4). Below the threshold there are constants `a`,
`b` such that for every size `N` and every `ε` a distance `d` and a factory level `r` with
`d, 3 ^ r ≤ a log (N / ε) + b` suffice: for every word `gl` with `6 |gl| + 2 |ι| ≤ N`, every
norm-preserving encoding and every choice of gadgets for the instructions of the compiled
program, each failing only on fault sets witnessed with the bound of `cG` operations at
distance `d` and one factory of level `r`, under every local stochastic noise of strength `p`
on the slots of the gadgets the law of the output of the run is within `ε` in statistical
distance of the Born distribution of the circuit `gl` applied to `|0…0⟩`. -/
theorem surface_threshold_gadgets {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1)
    (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (MagicRealize.RGate ι)),
          6 * gl.length + 2 * Fintype.card ι ≤ N →
          ∀ {V : Type} [Fintype V] [DecidableEq V]
            {enc : ((Option ι → F2) → ℂ) →ₗ[ℂ] (V → ℂ)}
            (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
            (G : ∀ t : Fin (LogicalCompile.prog gl).length,
              Gadget enc ((LogicalCompile.prog gl).get t).instr.kraus p
                (cG * uniformBound c Δ p d +
                  factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r))
            (ν : (Fin (LogicalCompile.prog gl).length → Finset (RunLoc G)) → ℝ)
            (φ : (Option ι → F2) → ℂ),
            (∀ f, 0 ≤ ν f) → ∑ f, ν f = 1 → vecNormSq φ = 1 →
            IsLocalStochastic (pathLaw (Realization.ofGadgets henc G).path
              ((Realization.ofGadgets henc G).μ ν φ)) (fun _ => p) →
            statDist ((Realization.ofGadgets henc G).outputLaw ν (LogicalCompile.outFn gl) φ)
              (CompilingBudget.born (CompilingBudget.circuitOut
                (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1))) ≤ ε := by
  sorry

end SurfaceComputation
