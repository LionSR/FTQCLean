/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertChannelLevel
import FTQCSkel.FT.MFUniversal.WireLevel

/-!
# Lemma 14.5 into noise with coherently ideal locations (Section 15.3.1)

`FTQCLean.FT.ExRec.HilbertChannelLevel` proves Lemma 14.5 for channel circuits: a good exRec of
`FT(C)` whose rectangle acts on the filtered inputs as *one* Kraus operator of the ideal channel
times an operator on the syndromes is simulated by an ideal location. With classical data in a
classical code a good rectangle acts as a *sum over the labels* `∑ₐ G a ⊗ A a` of the Kraus
operators of the ideal channel (Gottesman, Section 15.3.1, p. 287: the classical code does not
correct phase errors), and the simulated location is coherently ideal (`KFam.CohIdealOn`).

## Main definitions

* `HilbertStrip.goodFamCoh G P A`: the simulated good location, `∑ₐ G a ⊗ A k a P` completed
  by `G a ⊗ (1 - P)`.
* `HilbertMB.MBSim.CohGoodData`, `MBSim.CorrectCohL`: the data of a good exRec correct up to
  the labels, and correctness of all good exRecs.
* `HilbertMB.MBSim.Realization.simRealCoh`: the realization of the noisy `C` with block-local
  faults and coherently ideal locations simulating a realization of the noisy `FT(C)`.
* `HilbertMB.CohWitness`, `HilbertMB.CohLevel.ofWitness`: one level of a tower from simulations.

## Main statements

* `HilbertStrip.goodFamCoh_spec`.
* `HilbertMB.MBSim.Realization.simRealCoh_out` (**Lemma 14.5 into noise with coherently ideal
  locations**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 14.5, 14.6, 14.8, Theorems 14.1,
14.2, Lemma 14.5, Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

section Algebra

variable {L R X : Type}

/-- **The map applied at a good location in the simulation, up to the labels**: for every Kraus
operator `k` of the rectangle the sum over the labels `∑ₐ G a ⊗ A k a P` of the Kraus operators
of the ideal channel times the syndrome operators, completed by `G a ⊗ (1 - P)` to a
trace-preserving map. -/
def goodFamCoh [Fintype R] [DecidableEq R] (G : KFam L) (P : Matrix R R ℂ) {ι : Type} [Fintype ι]
    (A : ι → G.idx → Matrix R R ℂ) : KFam (L × R) :=
  ⟨ι ⊕ G.idx, Sum.elim (fun k => ∑ a, G.op a ⊗ₖ (A k a * P)) fun a => G.op a ⊗ₖ (1 - P)⟩

/-- **The simulated good location is coherently ideal.** -/
theorem goodFamCoh_cohIdealOn [Fintype R] [DecidableEq R] (G : KFam L) (P : Matrix R R ℂ)
    {ι : Type} [Fintype ι] (A : ι → G.idx → Matrix R R ℂ) :
    KFam.CohIdealOn G (goodFamCoh G P A) := by
  classical
  rintro (k | a)
  · exact ⟨fun a => A k a * P, rfl⟩
  · refine ⟨fun b => if b = a then 1 - P else 0, ?_⟩
    rw [Finset.sum_eq_single a (fun b _ hb => by simp only [hb, ↓reduceIte, kronecker_zero])
      (fun h => absurd (mem_univ _) h)]
    simp only [↓reduceIte]
    rfl

-- SKEL unit=g15.mt_sim size=M route=as goodFamCh_spec, without projectivity: K' k = D K D†(1⊗P)
/-- **The step at a good location, up to the labels** (Gottesman, Theorem 14.2 and Lemma 14.5,
with Section 15.3.1). Let every Kraus operator `k` of the trace-preserving rectangle `K`, in
decoded coordinates, act on the inputs filtered by `1 ⊗ P` as the sum over the labels
`∑ₐ G a ⊗ A k a` of the Kraus operators of the trace-preserving channel `G`. Then
`goodFamCoh G P A` is trace preserving and acts on every input filtered by `1 ⊗ P` as the
decoded rectangle. -/
theorem goodFamCoh_spec [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype X]
    [DecidableEq X] {D : Matrix (L × R) X ℂ} (hD : Dᴴ * D = 1) (hD' : D * Dᴴ = 1) {G : KFam L}
    (hG : G.IsTP) {P : Matrix R R ℂ} (hP : P.IsHermitian) (hPP : P * P = P) {K : KFam X}
    (hK : K.IsTP) {A : K.idx → G.idx → Matrix R R ℂ}
    (hA : ∀ k, D * K.op k * Dᴴ * ((1 : Matrix L L ℂ) ⊗ₖ P) = ∑ a, G.op a ⊗ₖ A k a) :
    (goodFamCoh G P A).IsTP ∧ ∀ σ : Matrix (L × R) (L × R) ℂ,
      ((1 : Matrix L L ℂ) ⊗ₖ P) * σ = σ → σ * ((1 : Matrix L L ℂ) ⊗ₖ P) = σ →
      (goodFamCoh G P A).app σ = (K.conj D).app σ := by
  sorry

end Algebra

end HilbertStrip

namespace HilbertMB

open HilbertStrip

namespace MBSim

variable {n : ℕ} {B Lb Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : ChCircuit n (B → Lb) Out} {Lk : Type} {Λ : Layout n B Lk} {Y Rb Le Lg : Type}
  [Fintype Y] [DecidableEq Y] [Fintype Rb] [DecidableEq Rb]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {P : MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg}

variable (P) in
/-- **The data of a good exRec correct up to the labels** (Gottesman, Definitions 14.5, 14.6
and 14.8, with Section 15.3.1): as `MBSim.GoodDataCh`, every Kraus operator `a` of the
rectangle acting on the range of the syndrome filter, in decoded coordinates, as the sum over
the labels `g` of the Kraus operators of the ideal channel times the syndrome operators
`A a g`. -/
structure CohGoodData {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) where
  /-- The syndrome filter. -/
  Pf : Matrix (B → Rb) (B → Rb) ℂ
  /-- The filters of the leading EC gadgets. -/
  Q : Lk → Matrix (B → Y) (B → Y) ℂ
  /-- The fresh filters. -/
  Qi : B → Matrix (B → Y) (B → Y) ℂ
  /-- The syndrome operators of the rectangle, for every label. -/
  A : (r.rectK j cut).idx → (C.gate j).idx → Matrix (B → Rb) (B → Rb) ℂ
  Pf_herm : Pf.IsHermitian
  Pf_idem : Pf * Pf = Pf
  Pf_local : Matrix.IsSupportedOn (X := fun _ : B => Rb) Pf (Λ.blk j)
  lead : ∀ k, Λ.W.cons k = j → (Q k).IsHermitian ∧ (Q k).IsSupportedOn {Λ.lblk k} ∧
    ∀ a, Q k * (r.ec k).op a = (r.ec k).op a
  fresh : ∀ b ∈ Λ.blk j, Λ.Fresh j b → (Qi b).IsHermitian ∧ (Qi b).IsSupportedOn {b} ∧
    Qi b * P.initState = P.initState
  filt : ∀ σ : Matrix (B → Y) (B → Y) ℂ, (∀ k, Λ.W.cons k = j → Q k * σ = σ) →
    (∀ b ∈ Λ.blk j, Λ.Fresh j b → Qi b * σ = σ) →
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Pf) * (P.dec * σ * P.decᴴ) = P.dec * σ * P.decᴴ
  rect : ∀ a, P.dec * (r.rectK j cut).op a * P.decᴴ *
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Pf) = ∑ g, (C.gate j).op g ⊗ₖ A a g

variable (P) in
/-- **Correctness up to the labels of the good exRecs, with local filters**, for the badness
criterion `Bad`: every exRec not satisfying it has the data of `CohGoodData`. -/
def CorrectCohL (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop) : Prop :=
  ∀ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ) (j : Fin (n + 2)) (cut : Lk → Bool),
    ¬ Bad j cut (Λ.W.faultsIn Φ j cut) → Nonempty (CohGoodData P r j cut)

section Simulation

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ)
  {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

/-- The data of a good location, chosen. -/
noncomputable def Realization.cohGoodData (hP : P.CorrectCohL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) : CohGoodData P r j (Λ.W.cutBy Bad Φ j) :=
  (hP Φ r j (Λ.W.cutBy Bad Φ j) fun hb => hj (Λ.W.mem_badBy_iff.mpr hb)).some

variable (Bad) in
/-- **The map of the location `j` of `C` in the simulation** (Lemma 14.5): at a bad location,
the piece of `FT(C)` assigned to it, in decoded coordinates; at a good location, the ideal
channel up to the labels with the syndrome operators of its exRec (`goodFamCoh`). -/
noncomputable def Realization.simLocCoh (hP : P.CorrectCohL Bad) (j : Fin (n + 2)) :
    KFam ((B → Lb) × (B → Rb)) :=
  if hj : j ∈ Λ.W.badBy Bad Φ then
    (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec
  else
    goodFamCoh (C.gate j) (r.cohGoodData hP hj).Pf (r.cohGoodData hP hj).A

theorem Realization.simLocCoh_of_bad (hP : P.CorrectCohL Bad) {j : Fin (n + 2)}
    (hj : j ∈ Λ.W.badBy Bad Φ) :
    r.simLocCoh Bad hP j = (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec := by
  rw [Realization.simLocCoh, dite_eq_left hj]

theorem Realization.simLocCoh_of_not_bad (hP : P.CorrectCohL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) :
    r.simLocCoh Bad hP j =
      goodFamCoh (C.gate j) (r.cohGoodData hP hj).Pf (r.cohGoodData hP hj).A := by
  rw [Realization.simLocCoh, dite_eq_right hj]

/-- **A good location of the simulation is a coherently ideal location of its channel.** -/
theorem Realization.simLocCoh_ideal (hP : P.CorrectCohL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) : KFam.CohIdealOn (C.gate j) (r.simLocCoh Bad hP j) := by
  rw [r.simLocCoh_of_not_bad hP hj]
  exact goodFamCoh_cohIdealOn _ _ _

-- SKEL unit=g15.mt_sim size=M route=as simLocCh_spec with dstate_filterCh for CohGoodData
/-- The simulated location is trace preserving and acts on the decoded state of the simulation
as the piece of `FT(C)` assigned to it. -/
theorem Realization.simLocCoh_spec (hP : P.CorrectCohL Bad) (j : Fin (n + 2)) :
    (r.simLocCoh Bad hP j).IsTP ∧
      (r.simLocCoh Bad hP j).app (r.dstate (Bad := Bad) j.val) =
        r.dstate (Bad := Bad) (j.val + 1) := by
  sorry

-- SKEL unit=g15.mt_sim size=M route=as simLocCh_local; the sum by IsSupportedOn of each term
/-- **The simulated faults are block-local**: if decoding keeps operators on the blocks they act
on, and the ideal channels act on the blocks of their locations, every location of the
simulation acts on its blocks and their syndrome registers only. -/
theorem Realization.simLocCoh_local
    (hdec : ∀ (S : Finset B) (M : Matrix (B → Y) (B → Y) ℂ),
      Matrix.IsSupportedOn (X := fun _ : B => Y) M S → IsBlockLocal (P.dec * M * P.decᴴ) S)
    (hgate : C.GateLocal Λ.blk) (hP : P.CorrectCohL Bad) (j : Fin (n + 2))
    (k : (r.simLocCoh Bad hP j).idx) :
    IsBlockLocal ((r.simLocCoh Bad hP j).op k) (Λ.blk j) := by
  sorry

variable (Bad) in
/-- **The realization of the noisy `C` with block-local faults and coherently ideal locations
that simulates `r`** (Lemma 14.5 with Section 15.3.1): bad locations are the decoded pieces of
`FT(C)`, good locations coherently ideal locations of their channels. -/
noncomputable def Realization.simRealCoh
    (hdec : ∀ (S : Finset B) (M : Matrix (B → Y) (B → Y) ℂ),
      Matrix.IsSupportedOn (X := fun _ : B => Y) M S → IsBlockLocal (P.dec * M * P.decᴴ) S)
    (hgate : C.GateLocal Λ.blk) (hP : P.CorrectCohL Bad) :
    C.CohLocalRealization Λ.blk Rb (Λ.W.badBy Bad Φ) where
  env := P.initEnv
  env_psd := P.initEnv_psd
  env_trace := P.initEnv_trace
  loc := r.simLocCoh Bad hP
  loc_tp j := (r.simLocCoh_spec hP j).1
  loc_ideal _ hj := r.simLocCoh_ideal hP hj
  loc_local := r.simLocCoh_local hdec hgate hP

-- SKEL unit=g15.mt_sim size=M route=as simRealCh_state and simRealCh_out: induction, simState_last
/-- **Lemma 14.5 into block-local noise with coherently ideal locations** (Gottesman, p. 266,
with Procedure 14.1 and Section 15.3.1): the simulating realization of the noisy `C` has the
outcome distribution of the noisy `FT(C)`. -/
theorem Realization.simRealCoh_out [DecidableEq Out]
    (hdec : ∀ (S : Finset B) (M : Matrix (B → Y) (B → Y) ℂ),
      Matrix.IsSupportedOn (X := fun _ : B => Y) M S → IsBlockLocal (P.dec * M * P.decᴴ) S)
    (hgate : C.GateLocal Λ.blk) (hP : P.CorrectCohL Bad) :
    (r.simRealCoh Bad hdec hgate hP).toCohRealization.out = r.out := by
  sorry

end Simulation

end MBSim

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

/-- **A simulation of a realization of the next level by `FT(C)`, correct up to the labels**:
a simulation `P` of the channel circuit `C` whose \*-decoder keeps operators on the blocks they
act on and whose good exRecs are correct up to the labels with local filters, and a
realization of the noisy `FT(C)` confined to `Φ` with the outcome distribution `out`. -/
structure CohWitness (C : ChCircuit n (B → Lb) Out) (Λ : Layout n B Lk) (t : ℕ)
    (Le Lg : Type) [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
    (Φ : Finset (Site n Lk Le Lg)) (out : Out → ℝ) : Type 1 where
  /-- The physical system of a block. -/
  Y : Type
  /-- The syndrome register of a block. -/
  Rb : Type
  [instFintypeY : Fintype Y]
  [instDecEqY : DecidableEq Y]
  [instFintypeRb : Fintype Rb]
  [instDecEqRb : DecidableEq Rb]
  /-- The simulation `FT(C)`. -/
  P : MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg
  /-- Decoding keeps operators on the blocks they act on. -/
  dec_local : ∀ (S : Finset B) (M : Matrix (B → Y) (B → Y) ℂ),
    Matrix.IsSupportedOn (X := fun _ : B => Y) M S → IsBlockLocal (P.dec * M * P.decᴴ) S
  /-- Theorem 14.1 up to the labels, with local filters. -/
  correct : P.CorrectCohL (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
  /-- The realization of the noisy `FT(C)`. -/
  real : P.Realization Φ
  /-- It has the outcome distribution `out`. -/
  out_eq : real.out = out

attribute [instance] CohWitness.instFintypeY CohWitness.instDecEqY CohWitness.instFintypeRb
  CohWitness.instDecEqRb

/-- **One level of a tower of circuits with coherently ideal locations from simulations by
codes** (Gottesman, Lemma 14.5 and Theorem 14.6, with Section 15.3.1): if every realization of
`C'` with block-local faults and coherently ideal locations is a realization of a simulation
`FT(C)` whose good exRecs are correct up to the labels (`CohWitness`), then `C'` and `C` form a
level of a tower. -/
noncomputable def CohLevel.ofWitness {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B']
    [Fintype Lb'] [DecidableEq Lb'] {C' : ChCircuit n' (B' → Lb') Out}
    {blk' : Fin (n' + 2) → Finset B'} {C : ChCircuit n (B → Lb) Out} {Λ : Layout n B Lk}
    {t : ℕ} (e : Fin (n' + 2) ↪ Site n Lk Le Lg) (hgate : C.GateLocal Λ.blk)
    (sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyCohRealization blk' F'),
      Nonempty (CohWitness C Λ t Le Lg (F'.map e) r.real.toCohRealization.out)) :
    CohLevel C' blk' C Λ t Le Lg where
  e := e
  sim r := by
    obtain ⟨w⟩ := sim r
    exact ⟨⟨w.Rb, w.real.simRealCoh _ w.dec_local hgate w.correct⟩,
      (w.real.simRealCoh_out w.dec_local hgate w.correct).trans w.out_eq⟩

end Level

end HilbertMB
