/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertChannelCircuit

/-!
# Lemma 14.5 and Theorem 14.1 for circuits with channel locations

`FTQCLean.FT.ExRec.HilbertChannelCircuit` introduces circuits `ChCircuit` whose ideal locations
are projective instruments (unitaries, preparations, measurements into dephased classical
registers, classically controlled unitaries), and a tower of such circuits under block-local CP
faults from one-level data `HilbertMB.ChLevel`. This file proves the level reduction itself for
channel locations: the noisy `FT(C)` of a channel circuit `C`, simulated by a block code with
gadgets satisfying the gadget properties for the *Kraus operators* of the ideal channels, is
simulated by the noisy `C` with block-local faults, good locations being ideal locations of
their channels (Lemma 14.5); and the good exRecs of such an `FT(C)` are correct (Theorem 14.1).

The \*-decoder argument (Gottesman, proof of Theorem 14.1, eqs. (14.9)–(14.14)) is applied to
each Kraus operator of a gadget separately: a Kraus operator of the gadget of a location acts on
the filtered inputs, in decoded coordinates, as one Kraus operator `G a` of the ideal channel
(the *label* of the Kraus operator, for a measurement the recorded outcome) times an operator on
the syndromes and environments. Trace preservation of the gadget and orthogonality of the
projections `G a† G a` of the instrument (`KFam.IsProj.eq_of_sum_kronecker`) make the
syndrome operators of every label a trace-preserving family on the filtered syndromes: the
simulated good location is an ideal location of the channel (`KFam.IdealOn`).

## Main definitions

* `HilbertStrip.goodFamCh G P lab A`: the simulated good location, `G (lab k) ⊗ A k P` completed
  by `G a ⊗ (1 - P)`.
* `HilbertMB.MBSim.GoodDataCh`, `MBSim.CorrectChL`: the data of a correct good exRec of a
  channel location (labels, syndrome operators, local filters), and correctness of all good
  exRecs.
* `HilbertMB.MBSim.Realization.simRealCh`: the realization of the noisy `C` with block-local
  faults simulating a realization of the noisy `FT(C)`.
* `HilbertMB.ChWitness`: a simulation of a realization of the next level by `FT(C)`.
* `HilbertMB.BlockCode.mbSimCh`: the per-block simulation of a channel circuit by a block code,
  with gadgets whose Kraus operators each satisfy the multi-block GPP and GCP for one Kraus
  operator of the ideal channel.

## Main results

* `HilbertStrip.goodFamCh_spec`: a rectangle correct for the projective instrument `G` on the
  filtered inputs acts on them as `goodFamCh`, an ideal location of `G`.
* `HilbertMB.MBSim.Realization.simRealCh_out` (**Lemma 14.5 for channel locations, into
  block-local noise**): the simulating realization has the outcome distribution of `FT(C)`.
* `HilbertMB.ChLevel.ofWitness`: one level of a tower of channel circuits from witnesses.
* `HilbertMB.BlockCode.mbSimCh_correctL` (**Theorem 14.1 for channel gadgets**): every exRec with
  at most `t` faults of the simulation by a block code is correct, with local filters.
* `HilbertMB.BlockCode.realizationToCh`, `realizationToCh_out`: realizations of the simulation of a
  unitary circuit are realizations of the channel simulation of its channel circuit.
* `HilbertMB.DepthOne.chLevel`, `DepthOne.toleratesRate_towerSpecW` (non-vacuity): the levels of
  the depth-one Steane tower with arbitrary block-local CP faults, obtained through `ChWitness`,
  `mbSimCh_correctL` and `ChLevel.ofWitness`, and the multi-level threshold `1 / 21`.

## Restrictions

* The physical noise of `FT(C)` is that of `MBSim.Realization`: gadgets satisfying the gadget
  properties of the code. That a compiled `FT(C)` with block-local physical faults is such a
  realization is the hypothesis `ChWitness`, as `HilbertLevel.sim` for unitary circuits.
* Blocks are prepared by the encoded input (`pin = 1`): no lazily prepared logical projector.
* The concrete instance has unitary locations only. A compiled circuit with error correction
  between its locations needs the Steane EC gadget (ancilla preparation, measurements into
  classical registers, classically controlled correction) written as channel locations of the
  lower level, with its ancillas and classical registers in the syndrome register of the block
  (`BlockCode.envExt`), and the environment slices of its Kraus operators shown to be Kraus
  operators of `steaneEC` (the hypothesis of `Stab.steaneEC_envExt_isECb`); and fault-tolerant
  (verified) ancilla preparation inside the tower. Neither is done here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 10.10–10.14, 14.5, 14.6, Theorems 14.1, 14.6,
Lemma 14.5, Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

/-! ### The simulated good location of a channel -/

section Algebra

variable {L R X : Type}

/-- **The map applied at a good channel location in the simulation**: the Kraus operator
`G (lab k)` of the ideal channel times the syndrome operator `A k P` for every Kraus operator `k`
of the rectangle, completed by `G a ⊗ (1 - P)` to a trace-preserving map. -/
def goodFamCh [Fintype R] [DecidableEq R] (G : KFam L) (P : Matrix R R ℂ) {ι : Type} [Fintype ι]
    (lab : ι → G.idx) (A : ι → Matrix R R ℂ) : KFam (L × R) :=
  ⟨ι ⊕ G.idx, Sum.elim (fun k => G.op (lab k) ⊗ₖ (A k * P)) fun a => G.op a ⊗ₖ (1 - P)⟩

/-- **The step at a good channel location** (Gottesman, Theorem 14.2 and Lemma 14.5 for
measurement and preparation locations). Let every Kraus operator `k` of the trace-preserving
rectangle `K`, in decoded coordinates, act on the inputs filtered by `1 ⊗ P` as the Kraus operator
`G (lab k)` of the projective instrument `G` times `A k`. Then `goodFamCh G P lab A` is an ideal
location of `G` (the syndrome operators of every label form a trace-preserving family on the
range of `P`), and it acts on every input filtered by `1 ⊗ P` as the decoded rectangle. -/
theorem goodFamCh_spec [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype X]
    [DecidableEq X] {D : Matrix (L × R) X ℂ} (hD : Dᴴ * D = 1) (hD' : D * Dᴴ = 1) {G : KFam L}
    (hG : G.IsProj) {P : Matrix R R ℂ} (hP : P.IsHermitian) (hPP : P * P = P) {K : KFam X}
    (hK : K.IsTP) {lab : K.idx → G.idx} {A : K.idx → Matrix R R ℂ}
    (hA : ∀ k, D * K.op k * Dᴴ * ((1 : Matrix L L ℂ) ⊗ₖ P) = G.op (lab k) ⊗ₖ A k) :
    KFam.IdealOn G (goodFamCh G P lab A) ∧ ∀ σ : Matrix (L × R) (L × R) ℂ,
      ((1 : Matrix L L ℂ) ⊗ₖ P) * σ = σ → σ * ((1 : Matrix L L ℂ) ⊗ₖ P) = σ →
      (goodFamCh G P lab A).app σ = (K.conj D).app σ := by
  classical
  have h𝒬 : ((1 : Matrix L L ℂ) ⊗ₖ P).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hP.eq]
  have h𝒬𝒬 : ((1 : Matrix L L ℂ) ⊗ₖ P) * ((1 : Matrix L L ℂ) ⊗ₖ P) = (1 : Matrix L L ℂ) ⊗ₖ P := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hPP]
  have hW : ∀ k, D * K.op k * Dᴴ * ((1 : Matrix L L ℂ) ⊗ₖ P) = G.op (lab k) ⊗ₖ (A k * P) := by
    intro k
    rw [← h𝒬𝒬, ← Matrix.mul_assoc, hA k, ← mul_kronecker_mul, Matrix.mul_one]
  -- the rectangle restricted to the filter
  have hsum : ∑ k, ((G.op (lab k))ᴴ * G.op (lab k)) ⊗ₖ ((A k)ᴴ * A k) =
      (1 : Matrix L L ℂ) ⊗ₖ P := by
    have hTP : ∑ k, (D * K.op k * Dᴴ)ᴴ * (D * K.op k * Dᴴ) = 1 := KFam.IsTP.conj hD hD' hK
    have h1 : ((1 : Matrix L L ℂ) ⊗ₖ P) * (∑ k, (D * K.op k * Dᴴ)ᴴ * (D * K.op k * Dᴴ)) *
        ((1 : Matrix L L ℂ) ⊗ₖ P) = (1 : Matrix L L ℂ) ⊗ₖ P := by
      rw [hTP, Matrix.mul_one, h𝒬𝒬]
    rw [Matrix.mul_sum, Matrix.sum_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : ((1 : Matrix L L ℂ) ⊗ₖ P) * ((D * K.op k * Dᴴ)ᴴ * (D * K.op k * Dᴴ)) *
        ((1 : Matrix L L ℂ) ⊗ₖ P) = (D * K.op k * Dᴴ * ((1 : Matrix L L ℂ) ⊗ₖ P))ᴴ *
          (D * K.op k * Dᴴ * ((1 : Matrix L L ℂ) ⊗ₖ P)) := by
      rw [conjTranspose_mul (D * K.op k * Dᴴ), h𝒬.eq]
      simp only [Matrix.mul_assoc]
    rw [e, hA k, conjTranspose_kronecker, ← mul_kronecker_mul]
  -- grouped by label, the syndrome operators of every label sum to `P`
  have hs : ∑ a, ((G.op a)ᴴ * G.op a) ⊗ₖ (∑ k with lab k = a, (A k)ᴴ * A k) =
      (1 : Matrix L L ℂ) ⊗ₖ P := by
    rw [← hsum, ← Finset.sum_fiberwise univ lab]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [HilbertExRec.kronecker_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
  have hfib := hG.eq_of_sum_kronecker hs
  refine ⟨⟨Sum.elim lab id, Sum.elim (fun k => A k * P) fun _ => 1 - P, fun k => ?_,
    fun a => ?_⟩, fun σ h1 h2 => ?_⟩
  · rcases k with k | a <;> rfl
  · rw [Finset.sum_filter]
    refine (Fintype.sum_sum_type _).trans ?_
    simp only [Sum.elim_inl, Sum.elim_inr, id]
    have e1 : ∀ k, (A k * P)ᴴ * (A k * P) = P * ((A k)ᴴ * A k) * P := fun k => by
      rw [conjTranspose_mul, hP.eq]
      simp only [Matrix.mul_assoc]
    simp only [e1]
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.mul_sum, hfib a, hPP, hPP,
      conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · exact fun h => absurd (mem_univ a) h
  · have hfil := mul_mul_conjTranspose_eq_of_filter h𝒬 h1 h2
    change ∑ o : K.idx ⊕ G.idx, (Sum.elim (fun k => G.op (lab k) ⊗ₖ (A k * P))
        (fun a => G.op a ⊗ₖ (1 - P)) o) * σ * (Sum.elim (fun k => G.op (lab k) ⊗ₖ (A k * P))
        (fun a => G.op a ⊗ₖ (1 - P)) o)ᴴ = ∑ k, (D * K.op k * Dᴴ) * σ * (D * K.op k * Dᴴ)ᴴ
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hz : ∑ a : G.idx, (G.op a ⊗ₖ (1 - P)) * σ * (G.op a ⊗ₖ (1 - P))ᴴ = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [hfil, ← mul_kronecker_mul, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self,
          kronecker_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfil, hfil (D * K.op k * Dᴴ), hW k, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_assoc (A k) P P, hPP]

end Algebra

end HilbertStrip

namespace HilbertMB

open HilbertStrip

/-! ### Lemma 14.5 for channel locations, into block-local noise -/

namespace MBSim

variable {n : ℕ} {B Lb Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : ChCircuit n (B → Lb) Out} {Lk : Type} {Λ : Layout n B Lk} {Y Rb Le Lg : Type}
  [Fintype Y] [DecidableEq Y] [Fintype Rb] [DecidableEq Rb]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {P : MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg}

variable (P) in
/-- **The data of a correct good exRec of a channel location** (Gottesman, Definitions 14.5, 14.6
and 14.8 for measurement and preparation locations): a syndrome filter `Pf` (a Hermitian
projector on the syndromes of the blocks of the location), the filters `Q k` of the leading EC
gadgets and `Qi b` of the fresh blocks as in `MBSim.GoodData`, such that the states passing them
decode into the range of `1 ⊗ Pf`, and every Kraus operator `a` of the rectangle acts on that
range, in decoded coordinates, as the Kraus operator `lab a` of the ideal channel times the
syndrome operator `A a`. -/
structure GoodDataCh {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ) (j : Fin (n + 2))
    (cut : Lk → Bool) where
  /-- The syndrome filter. -/
  Pf : Matrix (B → Rb) (B → Rb) ℂ
  /-- The filters of the leading EC gadgets. -/
  Q : Lk → Matrix (B → Y) (B → Y) ℂ
  /-- The fresh filters. -/
  Qi : B → Matrix (B → Y) (B → Y) ℂ
  /-- The label of each Kraus operator of the rectangle: a Kraus operator of the ideal channel. -/
  lab : (r.rectK j cut).idx → (C.gate j).idx
  /-- The syndrome operators of the rectangle. -/
  A : (r.rectK j cut).idx → Matrix (B → Rb) (B → Rb) ℂ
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
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Pf) = (C.gate j).op (lab a) ⊗ₖ A a

variable (P) in
/-- **Correctness of the good exRecs of a channel circuit with local filters**, for the badness
criterion `Bad`: every exRec not satisfying it has the data of `GoodDataCh`. -/
def CorrectChL (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop) : Prop :=
  ∀ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ) (j : Fin (n + 2)) (cut : Lk → Bool),
    ¬ Bad j cut (Λ.W.faultsIn Φ j cut) → Nonempty (GoodDataCh P r j cut)

section Simulation

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ)
  {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

/-- The data of a good channel location, chosen. -/
noncomputable def Realization.goodDataCh (hP : P.CorrectChL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) : GoodDataCh P r j (Λ.W.cutBy Bad Φ j) :=
  (hP Φ r j (Λ.W.cutBy Bad Φ j) fun hb => hj (Λ.W.mem_badBy_iff.mpr hb)).some

variable (Bad) in
/-- **The map of the location `j` of the channel circuit `C` in the simulation** (Lemma 14.5): at
a bad location, the piece of `FT(C)` assigned to it, in decoded coordinates; at a good location,
the ideal channel with the syndrome operators of its correct exRec (`goodFamCh`). -/
noncomputable def Realization.simLocCh (hP : P.CorrectChL Bad) (j : Fin (n + 2)) :
    KFam ((B → Lb) × (B → Rb)) :=
  if hj : j ∈ Λ.W.badBy Bad Φ then
    (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec
  else
    goodFamCh (C.gate j) (r.goodDataCh hP hj).Pf (r.goodDataCh hP hj).lab
      (r.goodDataCh hP hj).A

theorem Realization.simLocCh_of_bad (hP : P.CorrectChL Bad) {j : Fin (n + 2)}
    (hj : j ∈ Λ.W.badBy Bad Φ) :
    r.simLocCh Bad hP j = (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec := by
  rw [Realization.simLocCh, dite_eq_left hj]

theorem Realization.simLocCh_of_not_bad (hP : P.CorrectChL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) :
    r.simLocCh Bad hP j = goodFamCh (C.gate j) (r.goodDataCh hP hj).Pf
      (r.goodDataCh hP hj).lab (r.goodDataCh hP hj).A := by
  rw [Realization.simLocCh, dite_eq_right hj]

/-- **The decoded state before a good channel location is filtered** by `1 ⊗ Pf`. -/
theorem Realization.dstate_filterCh {j : Fin (n + 2)} (hj : j ∉ Λ.W.badBy Bad Φ)
    (d : GoodDataCh P r j (Λ.W.cutBy Bad Φ j)) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ d.Pf) * r.dstate (Bad := Bad) j.val =
        r.dstate (Bad := Bad) j.val ∧
      r.dstate (Bad := Bad) j.val * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ d.Pf) =
        r.dstate (Bad := Bad) j.val := by
  have hQP : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ d.Pf).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, d.Pf_herm.eq]
  have hherm : (r.dstate (Bad := Bad) j.val).IsHermitian := by
    have hpsd := (r.posSemidef_simState (Λ.W.badBy Bad Φ) j.val).conjTranspose_mul_mul_same
      P.decᴴ
    rw [conjTranspose_conjTranspose] at hpsd
    exact hpsd.isHermitian
  have hleft : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ d.Pf) * r.dstate (Bad := Bad) j.val =
      r.dstate (Bad := Bad) j.val :=
    d.filt _ (fun k hk => (r.simState_filter _ hj hk (d.lead k hk).1 (d.lead k hk).2.1
      (d.lead k hk).2.2).1) fun b hb hfr => (r.simState_fresh _ hfr (d.fresh b hb hfr).1
        (d.fresh b hb hfr).2.1 (d.fresh b hb hfr).2.2 j.val le_rfl).1
  refine ⟨hleft, ?_⟩
  have := congrArg conjTranspose hleft
  rwa [conjTranspose_mul, hQP.eq, hherm.eq] at this

/-- **A good channel location of the simulation is an ideal location of its channel.** -/
theorem Realization.simLocCh_ideal (hP : P.CorrectChL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) : KFam.IdealOn (C.gate j) (r.simLocCh Bad hP j) := by
  set d := r.goodDataCh hP hj
  have hspec := goodFamCh_spec P.dec_isometry P.dec_unitary (C.gate_proj j) d.Pf_herm
    d.Pf_idem ((r.isTP_listK _).comp (r.gad_tp j)) d.rect
  rw [r.simLocCh_of_not_bad hP hj]
  exact hspec.1

/-- The simulated location is trace preserving and acts on the decoded state of the simulation as
the piece of `FT(C)` assigned to it. -/
theorem Realization.simLocCh_spec (hP : P.CorrectChL Bad) (j : Fin (n + 2)) :
    (r.simLocCh Bad hP j).IsTP ∧
      (r.simLocCh Bad hP j).app (r.dstate (Bad := Bad) j.val) =
        r.dstate (Bad := Bad) (j.val + 1) := by
  rw [r.dstate_succ j.val j.isLt]
  by_cases hj : j ∈ Λ.W.badBy Bad Φ
  · rw [r.simLocCh_of_bad hP hj]
    exact ⟨KFam.IsTP.conj P.dec_isometry P.dec_unitary (r.isTP_pieceK _ j), rfl⟩
  · set d := r.goodDataCh hP hj
    have hspec := goodFamCh_spec P.dec_isometry P.dec_unitary (C.gate_proj j) d.Pf_herm
      d.Pf_idem ((r.isTP_listK _).comp (r.gad_tp j)) d.rect
    obtain ⟨hf1, hf2⟩ := r.dstate_filterCh hj d
    rw [r.simLocCh_of_not_bad hP hj, r.pieceK_of_not_bad hj]
    exact ⟨hspec.1.isTP (C.gate_proj j).tp, hspec.2 _ hf1 hf2⟩

/-- **The simulated faults are block-local**: with the product \*-decoder of a block code and
ideal channels acting on the blocks of their locations, every location of the simulation acts on
its blocks and their syndrome registers only. -/
theorem Realization.simLocCh_local (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : C.GateLocal Λ.blk) (hP : P.CorrectChL Bad) (j : Fin (n + 2))
    (k : (r.simLocCh Bad hP j).idx) :
    IsBlockLocal ((r.simLocCh Bad hP j).op k) (Λ.blk j) := by
  revert k
  by_cases hj : j ∈ Λ.W.badBy Bad Φ
  · rw [r.simLocCh_of_bad hP hj]
    intro k
    change IsBlockLocal (P.dec * (r.pieceK (Λ.W.badBy Bad Φ) j).op k * P.decᴴ) (Λ.blk j)
    rw [hdec]
    exact isBlockLocal_gDec_conj Q (r.suppOn_pieceK _ j k)
  · rw [r.simLocCh_of_not_bad hP hj]
    set d := r.goodDataCh hP hj
    rintro (k | a)
    · change IsBlockLocal ((C.gate j).op (d.lab k) ⊗ₖ (d.A k * d.Pf)) (Λ.blk j)
      -- the decoded rectangle on the filtered inputs is `G (lab k) ⊗ A k Pf`
      have hW : P.dec * (r.rectK j (Λ.W.cutBy Bad Φ j)).op k * P.decᴴ *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ d.Pf) =
          (C.gate j).op (d.lab k) ⊗ₖ (d.A k * d.Pf) := by
        have hPP : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ d.Pf) *
            ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ d.Pf) =
            (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ d.Pf := by
          rw [← mul_kronecker_mul, Matrix.one_mul, d.Pf_idem]
        rw [← hPP, ← Matrix.mul_assoc, d.rect k, ← mul_kronecker_mul, Matrix.mul_one]
      rw [← hW, hdec]
      refine IsBlockLocal.mul (isBlockLocal_gDec_conj Q ?_)
        (isBlockLocal_kronecker (Matrix.isSupportedOn_one _) d.Pf_local)
      have h := r.suppOn_pieceK (Λ.W.badBy Bad Φ) j
      rw [r.pieceK_of_not_bad hj] at h
      exact h k
    · exact isBlockLocal_kronecker (hgate j a) ((Matrix.isSupportedOn_one _).sub d.Pf_local)

variable (Bad) in
/-- **The realization of the noisy channel circuit `C` with block-local faults that simulates
`r`** (Lemma 14.5 for channel locations): bad locations are the decoded pieces of `FT(C)`, good
locations ideal locations of their channels. -/
noncomputable def Realization.simRealCh (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : C.GateLocal Λ.blk) (hP : P.CorrectChL Bad) :
    C.LocalRealization Λ.blk Rb (Λ.W.badBy Bad Φ) where
  env := P.initEnv
  env_psd := P.initEnv_psd
  env_trace := P.initEnv_trace
  loc := r.simLocCh Bad hP
  loc_tp j := (r.simLocCh_spec hP j).1
  loc_ideal _ hj := r.simLocCh_ideal hP hj
  loc_local := r.simLocCh_local Q hdec hgate hP

theorem Realization.simRealCh_state (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : C.GateLocal Λ.blk) (hP : P.CorrectChL Bad) :
    ∀ m, m ≤ n + 2 →
      (r.simRealCh Bad Q hdec hgate hP).toRealization.state m = r.dstate (Bad := Bad) m
  | 0, _ => by
    rw [ChCircuit.Realization.state, StripCircuit.Realization.state, HilbertStrip.KFam.chain,
      KFam.app_one, Realization.dstate]
    change _ = P.dec * P.initState * P.decᴴ
    rw [P.dec_initState]
    rfl
  | m + 1, hm => by
    have ih := Realization.simRealCh_state Q hdec hgate hP m (by omega)
    rw [ChCircuit.Realization.state] at ih ⊢
    rw [StripCircuit.Realization.state_succ, ih]
    have hloc : (r.simRealCh Bad Q hdec hgate hP).toRealization.toShadow.locN m =
        r.simLocCh Bad hP ⟨m, by omega⟩ := by
      simp only [StripCircuit.Realization.locN, show m < n + 2 by omega, dite_true]
      rfl
    rw [hloc]
    exact (r.simLocCh_spec hP ⟨m, by omega⟩).2

/-- **Lemma 14.5 for channel locations, into block-local noise** (Gottesman, p. 266, with
Procedure 14.1): the simulating realization of the noisy channel circuit `C` has the outcome
distribution of the noisy `FT(C)`. -/
theorem Realization.simRealCh_out (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : C.GateLocal Λ.blk) (hP : P.CorrectChL Bad) [DecidableEq Out] :
    (r.simRealCh Bad Q hdec hgate hP).toRealization.out = r.out := by
  funext o
  rw [ChCircuit.Realization.out, r.simRealCh_state Q hdec hgate hP (n + 2) le_rfl,
    Realization.dstate, r.simState_last]
  rfl

end Simulation

end MBSim

/-! ### One level of a tower of channel circuits from simulations by codes -/

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg]

/-- **A simulation of a realization of the next level by `FT(C)`, for a channel circuit `C`**: a
block code `Q`, a simulation `P` of `C` by `Q` with the product \*-decoder whose good exRecs are
correct for channel locations with local filters, and a realization of the noisy `FT(C)` confined
to `Φ` with the outcome distribution `out`. -/
structure ChWitness (C : ChCircuit n (B → Lb) Out) (Λ : Layout n B Lk) (t : ℕ)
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
  /-- The block code. -/
  Q : BlockCode Y Lb Rb
  /-- The simulation `FT(C)`. -/
  P : MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg
  /-- Its \*-decoder is the product of the decoders of the blocks. -/
  dec_eq : P.dec = Q.gDec B
  /-- Theorem 14.1 for channel locations with local filters. -/
  correct : P.CorrectChL (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)
  /-- The realization of the noisy `FT(C)`. -/
  real : P.Realization Φ
  /-- It has the outcome distribution `out`. -/
  out_eq : real.out = out

attribute [instance] ChWitness.instFintypeY ChWitness.instDecEqY ChWitness.instFintypeRb
  ChWitness.instDecEqRb

/-- **One level of a tower of channel circuits from simulations by codes** (Gottesman,
Lemma 14.5 and Theorem 14.6 for circuits with measurement and preparation locations): if every
realization of `C'` with block-local faults is a realization of a simulation `FT(C)` by a code
with correct good exRecs (`ChWitness`), then `C'` and `C` form a level of a channel tower. -/
noncomputable def ChLevel.ofWitness {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B']
    [Fintype Lb'] [DecidableEq Lb'] {C' : ChCircuit n' (B' → Lb') Out}
    {blk' : Fin (n' + 2) → Finset B'} {C : ChCircuit n (B → Lb) Out} {Λ : Layout n B Lk}
    {t : ℕ} (e : Fin (n' + 2) ↪ Site n Lk Le Lg) (hgate : C.GateLocal Λ.blk)
    (sim : ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyLocalRealization blk' F'),
      Nonempty (ChWitness C Λ t Le Lg (F'.map e) r.real.toRealization.out)) :
    ChLevel C' blk' C Λ t Le Lg where
  e := e
  sim r := by
    obtain ⟨w⟩ := sim r
    exact ⟨⟨w.Rb, w.real.simRealCh _ w.Q w.dec_eq hgate w.correct⟩,
      (w.real.simRealCh_out w.Q w.dec_eq hgate w.correct).trans w.out_eq⟩

end Level

/-! ### Theorem 14.1 for channel gadgets of a block code -/

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

section SimCh

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The per-block simulation `FT(C)` of a channel circuit by a code** (Gottesman,
Definitions 10.5, 10.6, 10.10–10.14 for measurement and preparation gadgets): as `mbSimE` for the
shadow of `C`, with gadgets whose every Kraus operator satisfies the multi-block GPP and GCP for
*some* Kraus operator of the ideal channel of its location: on the filtered inputs it acts, in
decoded coordinates, as one Kraus operator of the channel (for a measurement gadget, the logical
projector of its outcome) times an operator on the syndromes. -/
noncomputable def mbSimCh {n : ℕ} {Out : Type} (C : ChCircuit n (B → Lb) Out) {Lk : Type}
    (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) (σ0 : Matrix (B → Rb) (B → Rb) ℂ)
    (hσ0 : σ0.PosSemidef) (hσ1 : σ0.trace = 1) :
    MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg :=
  { Q.mbSimE C.shadow Λ t (fun _ => 1) Le Lg σ0 hσ0 hσ1 with
    admGad := fun j Fs K => K.IsTP ∧
      ∀ a, ∃ g, Q.IsGaMBP t (Λ.blk j) 1 ((C.gate j).op g) (K.op a) Fs.card
    isTP_of_admGad := fun _ _ _ h => h.1
    supp_of_admGad := fun _ _ _ h a => (h.2 a).choose_spec.supp }

end SimCh

section CorrectCh

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {C : ChCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk] {Λ : Layout n B Lk}
  {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] {σ0 : Matrix (B → Rb) (B → Rb) ℂ} {hσ0 : σ0.PosSemidef} {hσ1 : σ0.trace = 1}

/-- The EC gadgets of a realization of `mbSimCh`, with identity gadgets, as a realization of
`mbSimP` for the shadow of `C` (used for the product form of the EC gadgets). -/
def realizationOfCh {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSimCh C Λ t Le Lg σ0 hσ0 hσ1).Realization Φ) :
    (Q.mbSimP C.shadow Λ t (fun _ => 1) Le Lg).Realization Φ :=
  ⟨r.ec, fun _ => KFam.one, r.ec_adm, fun _ => ⟨KFam.isTP_one, fun _ =>
    (isGaMB_one _ _).isGaMBP _⟩⟩

/-- **Theorem 14.1 for channel gadgets, with local filters** (Gottesman, Theorem 14.1,
eqs. (14.9)–(14.14), for measurement, preparation and classically controlled locations): for the
simulation of a channel circuit by a code with any initial syndrome state passing the
`0`-filters, every exRec with at most `t` faults is correct: every Kraus operator of its
rectangle acts on the inputs passing the filters of its leading EC gadgets and fresh blocks as a
Kraus operator of the ideal channel times an operator on the syndromes, the syndrome filter
`⨂_{b ∈ blk j} filt (ρ b)` acting on the blocks of the location only. -/
theorem mbSimCh_correctL (hff : Λ.FedOrFresh) (hσf : ∀ b, place1 b (Q.filt 0) * σ0 = σ0) :
    (Q.mbSimCh C Λ t Le Lg σ0 hσ0 hσ1).CorrectChL
      (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) := by
  intro Φ r j cut hgood
  have hle : (Λ.W.faultsIn Φ j cut).card ≤ t := by
    simp only [DagExRec.Wiring.countBad, not_le] at hgood
    omega
  set S := Λ.blk j with hS
  set ins := univ.filter fun k => Λ.W.cons k = j with hins
  set outs := univ.filter fun k => Λ.W.prod k = j ∧ cut k = false with houts
  set sk : Lk → ℕ := fun k => (ecFaults Φ k).card with hsk
  set ρ : B → ℕ := fun b => ∑ k ∈ ins with Λ.lblk k = b, sk k with hρ
  set s := (gadFaults Φ j).card with hs
  -- counting the faults of the exRec
  have hdisj : Disjoint ins outs := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    have h1 := (Finset.mem_filter.1 hk).2
    have h2 := (Finset.mem_filter.1 hk').2.1
    have := Λ.prod_lt_cons k
    rw [h1, h2] at this
    exact lt_irrefl _ this
  have hcount : ∑ k ∈ ins, sk k + s + ∑ k ∈ outs, sk k ≤ t := by
    have h := Λ.W.sum_card_le_card_faultsIn (Φ := Φ) (cut := cut) (ins ∪ outs)
      (fun k => ecFaults Φ k) (gadFaults Φ j)
      (fun k hk => by
        rcases Finset.mem_union.1 hk with hk | hk
        · exact Or.inl (Finset.mem_filter.1 hk).2
        · exact Or.inr (Finset.mem_filter.1 hk).2)
      (fun k _ a ha => (Finset.mem_filter.1 ha).2) (fun a ha => (Finset.mem_filter.1 ha).2)
    rw [Finset.sum_union hdisj] at h
    change ∑ k ∈ ins, sk k + ∑ k ∈ outs, sk k + s ≤ _ at h
    omega
  have hρsum : ∑ b ∈ S, ρ b = ∑ k ∈ ins, sk k :=
    Finset.sum_fiberwise_of_maps_to (fun k hk => by
      have := Λ.lblk_cons k
      rwa [(Finset.mem_filter.1 hk).2] at this) sk
  have hsk_le : ∀ k ∈ ins, sk k ≤ t := fun k hk => by
    have := Finset.single_le_sum (fun k _ => Nat.zero_le (sk k)) hk
    omega
  -- the input link of a block
  have hρk : ∀ k, Λ.W.cons k = j → ρ (Λ.lblk k) = sk k := by
    intro k hk
    change ∑ k' ∈ ins with Λ.lblk k' = Λ.lblk k, sk k' = sk k
    have hmem : k ∈ ins.filter fun k' => Λ.lblk k' = Λ.lblk k :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩
    refine Finset.sum_eq_single_of_mem k hmem fun k' hk' hne => ?_
    exfalso
    obtain ⟨hk'1, hk'2⟩ := Finset.mem_filter.1 hk'
    exact Λ.lblk_ne_of_live (Λ.live_of_cons_eq (Finset.mem_filter.1 hk'1).2)
      (Λ.live_of_cons_eq hk) hne hk'2
  -- a fresh block has no input link
  have hρfresh : ∀ b, Λ.Fresh j b → ρ b = 0 := by
    intro b hb
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    exact absurd (hk2 ▸ hb) (Λ.not_fresh_lblk (Finset.mem_filter.1 hk1).2)
  -- every Kraus operator of the rectangle is correct for a Kraus operator of the channel
  have hrect : ∀ a, ∃ (g : (C.gate j).idx) (A : Matrix (B → Rb) (B → Rb) ℂ),
      Q.gDec B * (r.rectK j cut).op a * (Q.gDec B)ᴴ *
        ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S ρ) = (C.gate j).op g ⊗ₖ A := by
    rintro ⟨a₁, a₂⟩
    -- Transport `a₂` along `listK` of `realizationOfCh r` (the same maps) without unifying the
    -- two simulation structures, which is expensive. Rewriting with the equation of
    -- `realizationOfCh` before the projection is reduced keeps the kernel from comparing the two
    -- structures (a `simp` or `rfl` proof of `e` costs about a minute of kernel time).
    have e : (Q.realizationOfCh r).listK outs = r.listK outs := by
      rw [MBSim.Realization.listK, MBSim.Realization.listK, realizationOfCh]
    have key : ∀ (X Y : KFam (B → Y)) (e : X = Y) (a : Y.idx),
        X.op (cast (congrArg KFam.idx e).symm a) = Y.op a := by
      rintro X _ rfl a
      rfl
    obtain ⟨K, hK, hKc⟩ := listK_op_eqP (Q.realizationOfCh r) outs (fun k hk k' hk' hkk' =>
        Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.1.trans (Finset.mem_filter.1 hk').2.1.symm)
          hkk') (cast (congrArg KFam.idx e).symm a₂)
    rw [key _ _ e a₂] at hK
    obtain ⟨g, hG⟩ := (r.gad_adm j).2 a₁
    have hρsum' : ∑ b ∈ Λ.blk j, ρ b = ∑ k ∈ ins, sk k := hρsum
    have hr : ∑ b ∈ Λ.blk j, ρ b + s ≤ t := by omega
    obtain ⟨A, hA⟩ := Q.rect_correctP hG hr K fun c => by
      rcases hKc c with h | ⟨k, hk, hkc, hE⟩
      · exact Or.inl h
      · refine Or.inr ⟨?_, sk k, ?_, hE⟩
        · rw [← hkc]
          have := Λ.lblk_prod k
          rwa [(Finset.mem_filter.1 hk).2.1] at this
        · have := Finset.single_le_sum (fun k _ => Nat.zero_le (sk k)) hk
          omega
    refine ⟨g, A, ?_⟩
    change Q.gDec B * ((r.listK outs).op a₂ * (r.gad j).op a₁) *
      (Q.gDec B)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt (Λ.blk j) ρ) = _
    rw [hK]
    rw [Matrix.mul_one] at hA
    exact hA
  choose lab A hA using hrect
  refine ⟨{ Pf := Q.gFilt S ρ
            Q := fun k => place1 (Λ.lblk k) (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D)
            Qi := fun b => place1 b (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt 0) * Q.D)
            lab := lab
            A := A
            Pf_herm := Q.gFilt_isHermitian S ρ
            Pf_idem := Q.gFilt_mul_self S ρ
            Pf_local := ?_
            lead := fun k hk => ⟨?_, ?_, ?_⟩
            fresh := fun b _ _ => ⟨?_, ?_, ?_⟩
            filt := fun σ hσ hσi => ?_
            rect := hA }⟩
  · -- the syndrome filter acts on the blocks of the location
    exact Matrix.isSupportedOn_piKron_ite S fun b => Q.filt (ρ b)
  · -- the filter of a leading EC gadget is Hermitian
    rw [IsHermitian, place1_conjTranspose]
    congr 1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, (Q.filt_isHermitian _).eq, Matrix.mul_assoc]
  · exact isSupportedOn_place1 _ _
  · -- the leading EC gadget outputs filtered states (ECRP)
    intro a
    obtain ⟨N, hN, hEC⟩ := (r.ec_adm k).2 a
    rw [hN, place1_mul]
    congr 1
    have hk' : k ∈ ins := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
    have h := hEC.ecrp (hsk_le k hk')
    calc Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D * N
        = Q.Dᴴ * (((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * (Q.D * N * Q.Dᴴ)) * Q.D := by
          simp only [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]
      _ = N := by
          rw [h]
          simp only [← Matrix.mul_assoc, Q.D_isometry, Matrix.one_mul]
          rw [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]
  · -- the fresh filter is Hermitian
    rw [IsHermitian, place1_conjTranspose]
    congr 1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, (Q.filt_isHermitian _).eq, Matrix.mul_assoc]
  · exact isSupportedOn_place1 _ _
  · -- the fresh filter fixes the initial state
    change place1 b (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt 0) * Q.D) *
      ((Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B) =
      (Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B
    have hX := Q.gDec_conj_place1_inFilter b (1 : Matrix Lb Lb ℂ) 0
    have hQi : place1 b (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt 0) * Q.D) =
        (Q.gDec B)ᴴ * (place1 b (1 : Matrix Lb Lb ℂ) ⊗ₖ place1 b (Q.filt 0)) * Q.gDec B := by
      rw [← hX]
      exact eq_conj_of_isometry _ Q.gDec_isometry _
    rw [hQi]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.gDec B) (Q.gDec B)ᴴ, Q.gDec_unitary, Matrix.one_mul,
      ← Matrix.mul_assoc (place1 b (1 : Matrix Lb Lb ℂ) ⊗ₖ place1 b (Q.filt 0)),
      ← mul_kronecker_mul, place1_one, Matrix.one_mul, hσf b]
  · -- the inputs passing the leading and fresh filters decode into the filter of the exRec
    have h1' : (1 : Matrix (B → Lb) (B → Lb) ℂ) =
        piKron fun b => if b ∈ S then (1 : Matrix Lb Lb ℂ) else 1 := by
      simp only [ite_self, piKron_one]
    rw [h1']
    change ((piKron fun b => if b ∈ S then (1 : Matrix Lb Lb ℂ) else 1) ⊗ₖ
      piKron fun b => if b ∈ S then Q.filt (ρ b) else 1) * (Q.gDec B * σ * (Q.gDec B)ᴴ) = _
    refine piKron_ite_kronecker_mul_eq _ _ fun b hb => ?_
    rcases hff j b hb with ⟨k, hk, hkb⟩ | hfr
    · -- a fed block
      have h1 := congrArg (fun Z => Q.gDec B * Z * (Q.gDec B)ᴴ) (hσ k hk)
      rw [gDec_conj_mul, gDec_conj_place1_filter] at h1
      rw [place1_one, ← hkb, hρk k hk]
      exact h1
    · -- a fresh block
      have h1 := congrArg (fun Z => Q.gDec B * Z * (Q.gDec B)ᴴ) (hσi b hb hfr)
      rw [gDec_conj_mul, Q.gDec_conj_place1_inFilter] at h1
      rw [hρfresh b hfr]
      exact h1

end CorrectCh

/-! ### Unitary simulations are channel simulations -/

section ToCh

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {C : StripCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk] {Λ : Layout n B Lk}
  {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] {σ0 : Matrix (B → Rb) (B → Rb) ℂ} {hσ0 : σ0.PosSemidef} {hσ1 : σ0.trace = 1}

omit [Fintype Lb] [Fintype Lk] [DecidableEq Lk] in
/-- Without lazily prepared logical projectors the logical input filter is trivial. -/
theorem freshProj_const_one (Λ : Layout n B Lk) (j : Fin (n + 2)) :
    freshProj Λ (fun _ : B => (1 : Matrix Lb Lb ℂ)) j = 1 := by
  rw [freshProj_eq]
  simp only [ite_self, piKron_one]

omit [Fintype Lk] in
/-- **A realization of the simulation of a unitary circuit by a code is a realization of the
simulation of its channel circuit**: every gadget satisfying the gadget properties for the gate
satisfies them for the single Kraus operator of the channel. -/
def realizationToCh {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSimE C Λ t (fun _ => 1) Le Lg σ0 hσ0 hσ1).Realization Φ) :
    (Q.mbSimCh C.toCh Λ t Le Lg σ0 hσ0 hσ1).Realization Φ where
  ec := r.ec
  gad := r.gad
  ec_adm := r.ec_adm
  gad_adm j := ⟨(r.gad_adm j).1, fun a => ⟨(), by
    have h := (r.gad_adm j).2 a
    rw [freshProj_const_one] at h
    exact h⟩⟩

theorem realizationToCh_ftState {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSimE C Λ t (fun _ => 1) Le Lg σ0 hσ0 hσ1).Realization Φ) :
    ∀ v, (Q.realizationToCh r).ftState v = r.ftState v
  | 0 => rfl
  | v + 1 => by
    rw [MBSim.Realization.ftState, MBSim.Realization.ftState, realizationToCh_ftState r v]
    rfl

theorem realizationToCh_out [DecidableEq Out] {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSimE C Λ t (fun _ => 1) Le Lg σ0 hσ0 hσ1).Realization Φ) :
    (Q.realizationToCh r).out = r.out := by
  funext o
  rw [MBSim.Realization.out, MBSim.Realization.out, realizationToCh_ftState]
  rfl

end ToCh

end BlockCode

/-! ### Non-vacuity: the depth-one Steane tower through channel simulations -/

namespace DepthOne

open HilbertStrip

variable {Out : Type} [Fintype Out] [DecidableEq Out] {B : Type} [Fintype B] [DecidableEq B]
  {n : ℕ}

/-- **One level of the depth-one Steane tower through `ChWitness`** (non-vacuity of
`mbSimCh_correctL` and `ChLevel.ofWitness`): every realization of the compiled channel circuit
with block-local faults is a realization of the channel simulation `mbSimCh` of the Steane code
with the environments in the syndrome register, whose good exRecs are correct by Theorem 14.1 for
channel gadgets. -/
noncomputable def chLevel [Nonempty B] (D : DSpec B n Out) :
    ChLevel D.compile.circuit.toCh D.compile.blk D.circuit.toCh (Layout.ofUses D.blk) 1 Empty
      (Fin 7) :=
  ChLevel.ofWitness (gEmb n _) (fun j _ => D.gate_local j) fun {_} r => by
    obtain ⟨f⟩ := nonempty_of_trace_eq_one r.real.toRealization.env_trace
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let e₀ : Fin 7 → r.Eb := fun _ => f (b₀, 0)
    let r0 := (ChCircuit.AnyLocalRealization.ofToCh r).real
    exact ⟨{ Y := (Fin 7 → F2) × (Fin 7 → r.Eb)
             Rb := (Fin Steane713.code.rank → F2) × (Fin 7 → r.Eb)
             Q := sCode.envExt (Fin 7 → r.Eb) e₀
             P := (sCode.envExt (Fin 7 → r.Eb) e₀).mbSimCh D.circuit.toCh (Layout.ofUses D.blk)
               1 Empty (Fin 7) (sigma0 D r0) (sigma0_psd D r0) (sigma0_trace D r0)
             dec_eq := rfl
             correct := (sCode.envExt (Fin 7 → r.Eb) e₀).mbSimCh_correctL
               (Layout.ofUses_fedOrFresh _) (place1_filt_mul_sigma0 D r0 e₀)
             real := (sCode.envExt (Fin 7 → r.Eb) e₀).realizationToCh (simReal D r0 e₀)
             out_eq := ((sCode.envExt (Fin 7 → r.Eb) e₀).realizationToCh_out
               (simReal D r0 e₀)).trans (out_simReal D r0 e₀) }⟩

/-- **Theorem 10.4 for channel circuits through the channel level reduction**: the tower of
Steane compilations of a depth-one circuit, as channel circuits with levels given by
`chLevel`, tolerates every rate below `1 / 21` under arbitrary block-local CP faults. -/
theorem toleratesRate_towerSpecW [Nonempty B] (D : DSpec B n Out) (I : Type) [Fintype I]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 21) :
    ToleratesRate I (fun k => (towerSpec D k).circuit.toCh.noisyLocalAny
      (Layout.ofUses (towerSpec D k).blk).blk) p :=
  toleratesRate_chTower (Lb := fun _ => Fin 1 → F2) (Le := fun _ => Empty)
    (Lg := fun _ => Fin 7) (fun k => (towerSpec D k).circuit.toCh)
    (fun k => Layout.ofUses (towerSpec D k).blk) (fun k => chLevel (towerSpec D k))
    one_ne_zero (by norm_num) (card_exRec_towerSpec_le D) I hp0 (thresholdRate_seven ▸ hp)

end DepthOne

end HilbertMB
