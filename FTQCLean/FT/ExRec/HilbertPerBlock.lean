/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertBlockCode

/-!
# Per-block preparation and measurement in the Hilbert multi-block simulation

`FTQCLean.FT.ExRec.HilbertMultiBlock` proves Lemma 14.5, Theorem 14.2 and Theorem 14.6 for
multi-block circuits in Hilbert space, assuming that good exRecs are correct
(`HilbertMB.MBSim.Correct`). There the preparation is the location `0` and acts on all blocks, and
every later location must receive each of its blocks through a link (`HilbertMB.Layout.Fed`). So
the exRec of the preparation holds the EC gadgets of all blocks, and so does the exRec of the final
measurement: the bound `A` on the sizes of exRecs in Theorem 14.6 grows with the number of blocks
(`A = 98 |B| + 28` for the Steane code).

This file removes the all-block preparation and measurement. A block may be **prepared lazily**:
its first location, the one at which no earlier location has acted on it (the block is *fresh*,
`HilbertMB.Layout.Fresh`), receives it in its input state, filtered by a *fresh filter* instead of
the output filter of a leading EC gadget. A block may be **measured as soon as it is no longer
used**: the link of a block leaves a location only if a later location acts on the block
(`HilbertMB.Layout.ofUses`). Then the locations `0` and `n + 1` of the circuit may act on no block
at all, and an exRec holds at most two EC gadgets per block of its own location
(`HilbertMB.Layout.card_exRec_le_blk`).

## The model

* **Fresh blocks** (`Layout.Fresh j b`): no location before `j` acts on `b`. A layout is
  `Layout.FedOrFresh` if every block of every location is fed by a link or fresh there; the
  layout `Layout.ofUses blk` of the blocks of the locations always is
  (`Layout.ofUses_fedOrFresh`).
* **Correctness of good exRecs with fresh blocks** (`MBSim.CorrectF`, the hypothesis): as
  `MBSim.Correct`, with two changes. The logical input filter `Pi` of a good exRec is part of the
  data (for a lazily prepared block: the projector on its input state), and the states the exRec
  may receive are those passing the filters of the leading EC gadgets of its fed blocks **and the
  fresh filters `Qi b` of its fresh blocks**, Hermitian operators supported on `b` that fix the
  physical initial state. The location `0` is no longer special.

## The argument

A fresh filter `Qi b` fixes the initial state, and every piece of Procedure 14.1 assigned to a
location before `j` acts on other blocks (`MBSim.Realization.suppOn_pieceK`), so the state of the
simulation before `j` is still filtered by `Qi b` (`MBSim.Realization.simState_fresh`). The
reordering of `FT(C)` into pieces (`MBSim.Realization.ftState_eq`) and the filters of the leading
EC gadgets (`MBSim.Realization.simState_filter`) are those of `HilbertMultiBlock`.

## Main statements

* `HilbertMB.MBSim.Realization.simRealF`, `simRealF_out` (**Lemma 14.5 with per-block
  preparation**), `MBSim.Realization.out_eq_idealF` (**Theorem 14.2**).
* `HilbertMB.MBSim.ftNoisyF`, `levelReductionF`, `exists_reduced_noiseF` (**Theorem 14.6**,
  eq. (14.42)), `levelReduces_countF` (eq. (14.49)), `statDist_out_leF` (eq. (14.59)).
* `HilbertMB.Layout.ofUses`, `Layout.ofUses_fedOrFresh`: the layout with per-block preparation
  and measurement; `Layout.Fed.fedOrFresh`: the old layouts are covered.
* `HilbertMB.Layout.deg_le_blk`, `Layout.card_exRec_le_blk`, `Layout.card_exRec_le_of_card_blk`:
  **an exRec has at most `2 |blk j|` EC gadgets**, so `A ≤ 2 m |Le| + |Lg|` when every location
  acts on at most `m` blocks, independently of the number of blocks.
* `HilbertMB.Layout.card_ulink_le`: `FT(C)` on `ofUses blk` has at most `∑ j, |blk j|` links.

## Restrictions

* As in `HilbertMultiBlock`: one persistent environment per block, and the correctness of good
  exRecs is a hypothesis here; it is discharged for codes in
  `FTQCLean.FT.ExRec.HilbertPerBlockCode`.
* A lazily prepared block is in its input state from the start of `C`; the preparation location is
  the first location acting on it, whose faults in the noisy `C` are arbitrary maps (so a faulty
  preparation prepares an arbitrary state). Likewise the final readout reads every block at the
  end, which for a block no longer acted on is its measurement after its last location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2–14.8, Theorem 14.1, Procedure 14.1, Lemma 14.5
(p. 266), Theorem 14.2 (p. 253), Theorem 14.6 (p. 267), eqs. (14.42), (14.49), (14.59).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

/-! ### Fresh blocks -/

namespace Layout

variable {n : ℕ} {B Lk : Type} (Λ : Layout n B Lk)

/-- **The block `b` is fresh at the location `j`**: no location before `j` acts on it, so the
location `j` receives it in its input state (lazy preparation). -/
def Fresh (j : Fin (n + 2)) (b : B) : Prop :=
  ∀ u : Fin (n + 2), u.val < j.val → b ∉ Λ.blk u

instance [DecidableEq B] (j : Fin (n + 2)) (b : B) : Decidable (Λ.Fresh j b) := by
  unfold Fresh
  infer_instance

/-- **Every block of every location is fed by a link or fresh.** -/
def FedOrFresh : Prop :=
  ∀ j : Fin (n + 2), ∀ b ∈ Λ.blk j, (∃ k, Λ.W.cons k = j ∧ Λ.lblk k = b) ∨ Λ.Fresh j b

/-- The block of a link entering `j` is not fresh at `j`. -/
theorem not_fresh_lblk {k : Lk} {j : Fin (n + 2)} (hk : Λ.W.cons k = j) :
    ¬ Λ.Fresh j (Λ.lblk k) :=
  fun h => h (Λ.W.prod k) (hk ▸ Λ.prod_lt_cons k) (Λ.lblk_prod k)

/-- Every block is fresh at the location `0`. -/
theorem fresh_zero (b : B) : Λ.Fresh 0 b :=
  fun _ hu => absurd hu (Nat.not_lt_zero _)

/-- **The layouts with an all-block preparation are covered**: a fed layout is fed or fresh. -/
theorem Fed.fedOrFresh {Λ : Layout n B Lk} (h : Λ.Fed) : Λ.FedOrFresh := by
  intro j b hb
  by_cases hj : j.val = 0
  · right
    intro _ hu
    omega
  · exact Or.inl (h j hj b hb)

end Layout

/-! ### Correctness of good exRecs with fresh blocks -/

namespace MBSim

variable {n : ℕ} {L Out : Type} [Fintype L] [DecidableEq L] {C : StripCircuit n L Out}
  {B Lk : Type} {Λ : Layout n B Lk} {Xb : B → Type} [Fintype B] [DecidableEq B]
  [∀ b, Fintype (Xb b)] [∀ b, DecidableEq (Xb b)] {R Le Lg : Type} [Fintype R] [DecidableEq R]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {P : MBSim C Λ Xb R Le Lg}

namespace Realization

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (Bs : Finset (Fin (n + 2)))

/-- **A fresh block is still filtered by its fresh filter** before the location at which it is
fresh: the filter fixes the initial state, and the pieces of the earlier locations act on other
blocks. -/
theorem simState_fresh {j : Fin (n + 2)} {b : B} (hb : Λ.Fresh j b)
    {Q : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ} (hQh : Q.IsHermitian) (hQs : ManyBody.IsSupportedOn Q
        {b})
    (hQ : Q * P.initState = P.initState) :
    ∀ v, v ≤ j.val → Q * r.simState Bs v = r.simState Bs v ∧
      r.simState Bs v * Q = r.simState Bs v
  | 0, _ => by
    refine ⟨hQ, ?_⟩
    have h := congrArg conjTranspose hQ
    rwa [conjTranspose_mul, hQh.eq, P.posSemidef_initState.isHermitian.eq] at h
  | v + 1, hv => by
    have hv' : v < n + 2 := by have := j.isLt; omega
    rw [r.simState_succ Bs v hv']
    obtain ⟨h1, h2⟩ := simState_fresh hb hQh hQs hQ v (by omega)
    refine filter_app_of_commute hQh (fun a => ?_) h1 h2
    exact hQs.commute_of_disjoint (r.suppOn_pieceK Bs _ a)
      (Finset.disjoint_singleton_left.2 (hb ⟨v, hv'⟩ (by simp only; omega)))

end Realization

variable (P) in
/-- **The data of a correct good exRec with fresh blocks** (Gottesman, Definitions 14.5, 14.6
and 14.8, the conclusion of Theorem 14.1): a logical input filter `Pi` and a syndrome filter `Pf`
(Hermitian projectors, `Pi ≠ 0`), a Hermitian filter `Q k` on the block of every input link `k`
absorbed by its EC gadget, and a fresh filter `Qi b` on every block `b` fresh at `j`, Hermitian,
supported on `b` and fixing the initial state, such that the states passing all these filters
decode into the range of `Pi ⊗ Pf`, and the rectangle acts on that range, in decoded
coordinates, as `C.gate j` times the operators `A a` on the syndromes and environments. -/
structure GoodData {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) where
  /-- The logical input filter. -/
  Pi : Matrix L L ℂ
  /-- The syndrome filter. -/
  Pf : Matrix R R ℂ
  /-- The filters of the leading EC gadgets. -/
  Q : Lk → Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ
  /-- The fresh filters. -/
  Qi : B → Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ
  /-- The syndrome operators of the rectangle. -/
  A : (r.rectK j cut).idx → Matrix R R ℂ
  Pi_herm : Pi.IsHermitian
  Pi_idem : Pi * Pi = Pi
  Pi_ne : Pi ≠ 0
  Pf_herm : Pf.IsHermitian
  Pf_idem : Pf * Pf = Pf
  lead : ∀ k, Λ.W.cons k = j → (Q k).IsHermitian ∧ ManyBody.IsSupportedOn (Q k) {Λ.lblk k} ∧
    ∀ a, Q k * (r.ec k).op a = (r.ec k).op a
  fresh : ∀ b ∈ Λ.blk j, Λ.Fresh j b → (Qi b).IsHermitian ∧ ManyBody.IsSupportedOn (Qi b) {b} ∧
    Qi b * P.initState = P.initState
  filt : ∀ σ : Matrix (∀ b, Xb b) (∀ b, Xb b) ℂ, (∀ k, Λ.W.cons k = j → Q k * σ = σ) →
    (∀ b ∈ Λ.blk j, Λ.Fresh j b → Qi b * σ = σ) →
    (Pi ⊗ₖ Pf) * (P.dec * σ * P.decᴴ) = P.dec * σ * P.decᴴ
  rect : ∀ a, P.dec * (r.rectK j cut).op a * P.decᴴ * (Pi ⊗ₖ Pf) = (C.gate j * Pi) ⊗ₖ A a

variable (P) in
/-- **Correctness of good exRecs with lazily prepared blocks**, for the badness criterion `Bad`:
every exRec not satisfying the criterion has the data of `GoodData`. -/
def CorrectF (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop) : Prop :=
  ∀ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ) (j : Fin (n + 2)) (cut : Lk → Bool),
    ¬ Bad j cut (Λ.W.faultsIn Φ j cut) → Nonempty (GoodData P r j cut)

/-! ### Lemma 14.5 with per-block preparation -/

section Simulation

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ)
  {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

/-- The data of a good location, chosen. -/
noncomputable def Realization.goodData (hP : P.CorrectF Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) : GoodData P r j (Λ.W.cutBy Bad Φ j) :=
  (hP Φ r j (Λ.W.cutBy Bad Φ j) fun hb => hj (Λ.W.mem_badBy_iff.mpr hb)).some

variable (Bad) in
/-- **The map of the location `j` of `C` in the simulation** (Lemma 14.5): at a bad location, the
piece of `FT(C)` assigned to it, in decoded coordinates; at a good location, the ideal gate times
the syndrome operators of its correct exRec. -/
noncomputable def Realization.simLocF (hP : P.CorrectF Bad) (j : Fin (n + 2)) : KFam (L × R) :=
  if hj : j ∈ Λ.W.badBy Bad Φ then
    (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec
  else
    goodFam (C.gate j) (r.goodData hP hj).Pf (r.goodData hP hj).A

theorem Realization.simLocF_of_bad (hP : P.CorrectF Bad) {j : Fin (n + 2)}
    (hj : j ∈ Λ.W.badBy Bad Φ) :
    r.simLocF Bad hP j = (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec := by
  rw [Realization.simLocF, dite_eq_left hj]

theorem Realization.simLocF_of_not_bad (hP : P.CorrectF Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) :
    r.simLocF Bad hP j = goodFam (C.gate j) (r.goodData hP hj).Pf (r.goodData hP hj).A := by
  rw [Realization.simLocF, dite_eq_right hj]

/-- **The decoded state before a good location is filtered**, by the leading EC gadgets of its fed
blocks and the fresh filters of its fresh blocks. -/
theorem Realization.dstate_filterF {j : Fin (n + 2)} (hj : j ∉ Λ.W.badBy Bad Φ)
    (d : GoodData P r j (Λ.W.cutBy Bad Φ j)) :
    (d.Pi ⊗ₖ d.Pf) * r.dstate (Bad := Bad) j.val = r.dstate (Bad := Bad) j.val ∧
      r.dstate (Bad := Bad) j.val * (d.Pi ⊗ₖ d.Pf) = r.dstate (Bad := Bad) j.val := by
  have hQP : (d.Pi ⊗ₖ d.Pf).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, d.Pi_herm.eq, d.Pf_herm.eq]
  have hherm : (r.dstate (Bad := Bad) j.val).IsHermitian := by
    have hpsd := (r.posSemidef_simState (Λ.W.badBy Bad Φ) j.val).conjTranspose_mul_mul_same
      P.decᴴ
    rw [conjTranspose_conjTranspose] at hpsd
    exact hpsd.isHermitian
  have hleft : (d.Pi ⊗ₖ d.Pf) * r.dstate (Bad := Bad) j.val = r.dstate (Bad := Bad) j.val :=
    d.filt _ (fun k hk => (r.simState_filter _ hj hk (d.lead k hk).1 (d.lead k hk).2.1
      (d.lead k hk).2.2).1) fun b hb hfr => (r.simState_fresh _ hfr (d.fresh b hb hfr).1
        (d.fresh b hb hfr).2.1 (d.fresh b hb hfr).2.2 j.val le_rfl).1
  refine ⟨hleft, ?_⟩
  have := congrArg conjTranspose hleft
  rwa [conjTranspose_mul, hQP.eq, hherm.eq] at this

/-- The simulated location is trace preserving and acts on the decoded state of the simulation as
the piece of `FT(C)` assigned to it. -/
theorem Realization.simLocF_spec (hP : P.CorrectF Bad) (j : Fin (n + 2)) :
    (r.simLocF Bad hP j).IsTP ∧
      (r.simLocF Bad hP j).app (r.dstate (Bad := Bad) j.val) =
        r.dstate (Bad := Bad) (j.val + 1) := by
  rw [r.dstate_succ j.val j.isLt]
  by_cases hj : j ∈ Λ.W.badBy Bad Φ
  · rw [r.simLocF_of_bad hP hj]
    exact ⟨KFam.IsTP.conj P.dec_isometry P.dec_unitary (r.isTP_pieceK _ j), rfl⟩
  · set d := r.goodData hP hj
    have hspec := goodFam_spec P.dec_isometry P.dec_unitary (C.gate_isometry j) d.Pi_herm
      d.Pi_idem d.Pi_ne d.Pf_herm d.Pf_idem ((r.isTP_listK _).comp (r.gad_tp j)) d.rect
    obtain ⟨hf1, hf2⟩ := r.dstate_filterF hj d
    rw [r.simLocF_of_not_bad hP hj, r.pieceK_of_not_bad hj]
    exact ⟨hspec.1, hspec.2 _ hf1 hf2⟩

theorem Realization.simLocF_ideal (hP : P.CorrectF Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) (k : (r.simLocF Bad hP j).idx) :
    ∃ A : Matrix R R ℂ, (r.simLocF Bad hP j).op k = C.gate j ⊗ₖ A := by
  revert k
  rw [r.simLocF_of_not_bad hP hj]
  exact goodFam_op_ideal _ _ _

variable (Bad) in
/-- **The realization of the noisy `C` that simulates `r`** (Lemma 14.5 with per-block
preparation). -/
noncomputable def Realization.simRealF (hP : P.CorrectF Bad) :
    C.Realization R (Λ.W.badBy Bad Φ) where
  env := P.initEnv
  env_psd := P.initEnv_psd
  env_trace := P.initEnv_trace
  loc := r.simLocF Bad hP
  loc_tp j := (r.simLocF_spec hP j).1
  loc_ideal _ hj k := r.simLocF_ideal hP hj k

theorem Realization.simRealF_state (hP : P.CorrectF Bad) :
    ∀ m, m ≤ n + 2 → (r.simRealF Bad hP).state m = r.dstate (Bad := Bad) m
  | 0, _ => by
    rw [StripCircuit.Realization.state, HilbertStrip.KFam.chain, KFam.app_one,
      Realization.dstate]
    change _ = P.dec * P.initState * P.decᴴ
    rw [P.dec_initState]
    rfl
  | m + 1, hm => by
    rw [StripCircuit.Realization.state_succ, Realization.simRealF_state hP m (by omega)]
    have hloc : (r.simRealF Bad hP).locN m = r.simLocF Bad hP ⟨m, by omega⟩ := by
      simp only [StripCircuit.Realization.locN, show m < n + 2 by omega, dite_true]
      rfl
    rw [hloc]
    exact (r.simLocF_spec hP ⟨m, by omega⟩).2

/-- **Lemma 14.5 in Hilbert space for multi-block circuits with per-block preparation and
measurement** (Gottesman, p. 266, with Section 14.4.3 and Procedure 14.1). Let every good exRec of
the multi-block `FT(C)` be correct with fresh blocks (`MBSim.CorrectF`). For every fault path `Φ`
and every realization of the noisy `FT(C)` confined to it, the output of `FT(C)` has the
distribution of the output of `C` in which the bad locations of `Φ` are noisy locations and every
other location is ideal. -/
theorem Realization.simRealF_out (hP : P.CorrectF Bad) [DecidableEq Out] :
    (r.simRealF Bad hP).out = r.out := by
  funext o
  rw [StripCircuit.Realization.out, r.simRealF_state hP (n + 2) le_rfl, Realization.dstate,
    r.simState_last]
  rfl

end Simulation

/-! ### Theorem 14.2, the noisy `FT(C)`, and level reduction (Theorem 14.6) -/

section LevelReduction

variable {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

/-- **Theorem 14.2 with per-block preparation** (Gottesman, p. 253): if no exRec is bad for the
fault path `Φ`, the output of `FT(C)` has the ideal outcome distribution of `C`. -/
theorem Realization.out_eq_idealF (hP : P.CorrectF Bad) [DecidableEq Out]
    {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (h : Λ.W.badBy Bad Φ = ∅) :
    r.out = C.ideal := by
  rw [← r.simRealF_out hP]
  exact (r.simRealF Bad hP).out_eq_ideal_of_eq_empty h

variable (P Bad)

/-- **The noisy multi-block `FT(C)` with per-block preparation** as a `NoisyCircuit` on the
locations of `FT(C)`. -/
noncomputable def ftNoisyF [Fintype Out] [DecidableEq Out] (hP : P.CorrectF Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) : NoisyCircuit (Site n Lk Le Lg) Out where
  Real Φ := P.Realization Φ
  out r := r.out
  ideal := C.ideal
  isProbDist_out r := by
    rw [← r.simRealF_out hP]
    exact StripCircuit.Realization.isProbDist_out _
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.out_eq_idealF hP (badBy_empty hBad)

/-- **Level reduction with per-block preparation** (Gottesman, Lemma 14.5 and Theorem 14.6, with
Procedure 14.1). -/
noncomputable def levelReductionF [Fintype Out] [DecidableEq Out] (hP : P.CorrectF Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) (mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg)))
    (hwit : ∀ Φ : Finset (Site n Lk Le Lg), ∃ g : Fin (n + 2) → Finset (Site n Lk Le Lg),
      (∀ j ∈ Λ.W.badBy Bad Φ, g j ∈ mal j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ Λ.W.badBy Bad Φ, ∀ j' ∈ Λ.W.badBy Bad Φ, j ≠ j' → Disjoint (g j) (g j')) :
    LevelReduction (P.ftNoisyF Bad hP hBad) (C.noisy R) where
  bad := Λ.W.badBy Bad
  malignant := mal
  sim r := ⟨r.simRealF Bad hP, r.simRealF_out hP⟩
  exists_disjoint_witness := hwit

variable {P Bad}

/-- **Theorem 14.6 with per-block preparation** (Gottesman, p. 267, eq. (14.42)). -/
theorem exists_reduced_noiseF [Fintype Out] [DecidableEq Out] (hP : P.CorrectF Bad)
    (hBad : ∀ j cut, ¬ Bad j cut ∅) {mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg))}
    (hfam : ∀ j cut S, Bad j cut S → ∃ U ∈ mal j, U ⊆ S) {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftNoisyF Bad hP hBad) I) :
    ∃ ν' : AdvNoise (C.noisy R) I, ν'.out = ν.out ∧
      ∀ j, ν'.rate j = ∑ S ∈ mal j, ∏ l ∈ S, ν.rate l :=
  ⟨(P.levelReductionF Bad hP hBad mal (exists_disjoint_witness_of_fam hfam)).reduce ν,
    LevelReduction.reduce_out _ ν, fun _ => rfl⟩

end LevelReduction

section Count

variable {t : ℕ}

variable (P) [Fintype Out] [DecidableEq Out]

/-- The level reduction with per-block preparation for the criterion of Definition 14.4. -/
noncomputable def countLevelReductionF
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) :
    LevelReduction (P.ftNoisyF _ hP not_countBad_empty) (C.noisy R) :=
  P.levelReductionF _ hP not_countBad_empty
    (fun j => (Λ.W.exRec j fun _ => false).powersetCard (t + 1))
    fun Φ => Λ.W.exists_disjoint_witness_full Φ

variable {P}

/-- **Theorem 14.6 with per-block preparation** (Gottesman, p. 267, eqs. (14.42) and (14.49)):
if the good exRecs (at most `t` faults) are correct and every exRec has at most `A` locations,
adversarial local stochastic noise of rate at most `q` on `FT(C)` is simulated by adversarial local
stochastic noise of rate at most `A.choose (t + 1) * q ^ (t + 1)` on `C`. -/
theorem levelReduces_countF
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (P.ftNoisyF _ hP not_countBad_empty) (C.noisy R) q
      (A.choose (t + 1) * q ^ (t + 1)) :=
  (P.countLevelReductionF hP).levelReduces_choose (fun j => Λ.W.exRec j fun _ => false)
    (fun _ => subset_rfl) hA hq

/-- **One level of the threshold theorem with per-block preparation** (Gottesman, Theorem 10.4
and eq. (14.59), one level). -/
theorem statDist_out_leF
    (hP : P.CorrectF (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    {I : Type*} [Fintype I] (ν : AdvNoise (P.ftNoisyF _ hP not_countBad_empty) I) {q : ℝ}
    (hq : 0 ≤ q) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out C.ideal ≤ (n + 2) * (A.choose (t + 1) * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := levelReduces_countF hP hA I hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  exact_mod_cast h

end Count

end MBSim

/-! ### The layout with per-block preparation and measurement -/

namespace Layout

section OfUses

variable {n : ℕ} {B : Type} [DecidableEq B] (blk : Fin (n + 2) → Finset B)

/-- Some location after the time `v` acts on the block `b`. -/
def HasNext (v : ℕ) (b : B) : Prop :=
  ∃ u : Fin (n + 2), v < u.val ∧ b ∈ blk u

instance (v : ℕ) (b : B) : Decidable (HasNext blk v b) := by
  unfold HasNext
  infer_instance

/-- **The links of a circuit with per-block measurement**: a location and a block it acts on,
provided a later location acts on the block (after its last location a block has no link: it is
measured). -/
abbrev ULink : Type :=
  {p : Fin (n + 2) × B // p.2 ∈ blk p.1 ∧ HasNext blk p.1.val p.2}

omit [DecidableEq B] in
theorem hasNext_iff (v : ℕ) (b : B) :
    HasNext blk v b ↔ ∃ u, v < u ∧ ∃ h : u < n + 2, b ∈ blk ⟨u, h⟩ :=
  ⟨fun ⟨u, h1, h2⟩ => ⟨u.val, h1, u.isLt, h2⟩, fun ⟨u, h1, h2, h3⟩ => ⟨⟨u, h2⟩, h1, h3⟩⟩

/-- The first time after `v` at which a location acts on the block `b`. -/
def nextUse (v : ℕ) (b : B) (h : HasNext blk v b) : ℕ :=
  Nat.find (p := fun u => v < u ∧ ∃ h : u < n + 2, b ∈ blk ⟨u, h⟩) ((hasNext_iff blk v b).1 h)

theorem nextUse_spec (v : ℕ) (b : B) (h : HasNext blk v b) :
    v < nextUse blk v b h ∧ ∃ h' : nextUse blk v b h < n + 2, b ∈ blk ⟨nextUse blk v b h, h'⟩ :=
  Nat.find_spec (p := fun u => v < u ∧ ∃ h : u < n + 2, b ∈ blk ⟨u, h⟩) _

theorem nextUse_lt (v : ℕ) (b : B) (h : HasNext blk v b) : nextUse blk v b h < n + 2 :=
  (nextUse_spec blk v b h).2.1

theorem notMem_of_lt_nextUse (v : ℕ) (b : B) (h : HasNext blk v b) {u : ℕ} (hvu : v < u)
    (hu : u < nextUse blk v b h) (hu2 : u < n + 2) : b ∉ blk ⟨u, hu2⟩ :=
  fun hb => Nat.find_min (p := fun u => v < u ∧ ∃ h : u < n + 2, b ∈ blk ⟨u, h⟩) _ hu
    ⟨hvu, hu2, hb⟩

/-- **The layout with per-block preparation and measurement**: the link of a location `j` and a
block `b ∈ blk j` enters the next location acting on `b`, if there is one. The locations `0` and
`n + 1` may act on no block. -/
def ofUses : Layout n B (ULink blk) where
  W :=
    { prod := fun p => p.val.1
      cons := fun p => ⟨nextUse blk p.val.1.val p.val.2 p.property.2, nextUse_lt blk _ _ _⟩
      rk := fun j => j.val
      rk_lt := fun p => (nextUse_spec blk p.val.1.val p.val.2 p.property.2).1
      depth := n + 2
      rk_lt_depth := fun j => j.isLt }
  rk_eq _ := rfl
  blk := blk
  lblk p := p.val.2
  lblk_prod p := p.property.1
  lblk_cons p := by
    obtain ⟨_, h, hb⟩ := nextUse_spec blk p.val.1.val p.val.2 p.property.2
    exact hb
  lblk_between p j h1 h2 :=
    notMem_of_lt_nextUse blk p.val.1.val p.val.2 p.property.2 h1 h2 j.isLt
  lblk_inj p p' h1 h2 := Subtype.ext (Prod.ext h1 h2)

@[simp]
theorem ofUses_blk : (ofUses blk).blk = blk := rfl

/-- **The layout with per-block preparation is fed or fresh**: a block of a location is entered by
the link leaving the last earlier location acting on it, or no earlier location acts on it. -/
theorem ofUses_fedOrFresh : (ofUses blk).FedOrFresh := by
  intro j b hb
  set T := univ.filter fun u : Fin (n + 2) => u.val < j.val ∧ b ∈ blk u with hT
  by_cases hne : T.Nonempty
  · left
    set u := T.max' hne with hu
    have huT : u ∈ T := T.max'_mem hne
    obtain ⟨huj, hub⟩ := (Finset.mem_filter.1 huT).2
    have hnext : HasNext blk u.val b := ⟨j, huj, hb⟩
    refine ⟨⟨(u, b), hub, hnext⟩, Fin.ext ?_, rfl⟩
    change nextUse blk u.val b hnext = j.val
    refine le_antisymm (Nat.find_min' (p := fun v => u.val < v ∧ ∃ h : v < n + 2,
      b ∈ blk ⟨v, h⟩) _ ⟨huj, j.isLt, hb⟩) ?_
    obtain ⟨h1, h2, h3⟩ := nextUse_spec blk u.val b hnext
    by_contra hlt
    push Not at hlt
    have hmem : (⟨nextUse blk u.val b hnext, h2⟩ : Fin (n + 2)) ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h3⟩
    have h4 : (⟨nextUse blk u.val b hnext, h2⟩ : Fin (n + 2)) ≤ u := T.le_max' _ hmem
    have h5 : nextUse blk u.val b hnext ≤ u.val := h4
    omega
  · right
    intro u hu hbu
    exact hne ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, hbu⟩⟩

/-- **The number of links of the layout with per-block preparation**: at most one per block of
each location. -/
theorem card_ulink_le [Fintype B] :
    Fintype.card (ULink blk) ≤ ∑ j, (blk j).card := by
  classical
  have h : Fintype.card (ULink blk) ≤ Fintype.card (Σ j : Fin (n + 2), {b // b ∈ blk j}) :=
    Fintype.card_le_of_injective (fun p => ⟨p.val.1, ⟨p.val.2, p.property.1⟩⟩)
      fun ⟨⟨j, b⟩, hp⟩ ⟨⟨j', b'⟩, hp'⟩ h => by
        simp only [Sigma.mk.injEq] at h
        obtain ⟨rfl, h2⟩ := h
        simp only [heq_eq_eq, Subtype.mk.injEq] at h2
        subst h2
        rfl
  rw [Fintype.card_sigma] at h
  simpa using h

end OfUses

/-! ### The size of an exRec depends on the blocks of its location only -/

section Deg

variable {n : ℕ} {B Lk : Type} [Fintype Lk] (Λ : Layout n B Lk)

/-- **A location has at most two links per block it acts on**: one entering and one leaving
each of its blocks. -/
theorem deg_le_blk (j : Fin (n + 2)) : Λ.W.deg j ≤ 2 * (Λ.blk j).card := by
  classical
  have hin : (univ.filter fun k => Λ.W.cons k = j).card ≤ (Λ.blk j).card :=
    Finset.card_le_card_of_injOn Λ.lblk (fun k hk => by
      have := Λ.lblk_cons k
      rwa [(Finset.mem_filter.1 hk).2] at this) fun k hk k' hk' h => by
      by_contra hne
      exact Λ.lblk_ne_of_live (Λ.live_of_cons_eq (Finset.mem_filter.1 hk).2)
        (Λ.live_of_cons_eq (Finset.mem_filter.1 hk').2) hne h
  have hout : (univ.filter fun k => Λ.W.prod k = j).card ≤ (Λ.blk j).card :=
    Finset.card_le_card_of_injOn Λ.lblk (fun k hk => by
      have := Λ.lblk_prod k
      rwa [(Finset.mem_filter.1 hk).2] at this) fun k hk k' hk' h =>
      Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hk').2.symm) h
  rw [DagExRec.Wiring.deg, Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (by omega)

/-- **The size of an exRec**: at most two EC gadgets per block of its location, and its gadget. -/
theorem card_exRec_le_blk {Le Lg : Type} [Fintype Le] [Fintype Lg] (j : Fin (n + 2))
    (cut : Lk → Bool) :
    (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j cut).card ≤
      2 * (Λ.blk j).card * Fintype.card Le + Fintype.card Lg :=
  (Λ.W.card_exRec_le j cut).trans (by
    have := Nat.mul_le_mul_right (Fintype.card Le) (Λ.deg_le_blk j)
    omega)

/-- **The exRec size bound `A` is independent of the number of blocks**: if every location acts on
at most `m` blocks, every exRec has at most `2 m |Le| + |Lg|` locations. -/
theorem card_exRec_le_of_card_blk {Le Lg : Type} [Fintype Le] [Fintype Lg] {m : ℕ}
    (hm : ∀ j, (Λ.blk j).card ≤ m) (j : Fin (n + 2)) (cut : Lk → Bool) :
    (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j cut).card ≤
      2 * m * Fintype.card Le + Fintype.card Lg :=
  (Λ.card_exRec_le_blk j cut).trans (by
    have := Nat.mul_le_mul_right (Fintype.card Le) (Nat.mul_le_mul_left 2 (hm j))
    omega)

end Deg

end Layout

end HilbertMB
