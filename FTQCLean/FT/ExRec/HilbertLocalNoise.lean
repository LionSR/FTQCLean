/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertPerBlockProtocol

/-!
# Block-local CP noise is closed under Hilbert-space level reduction

Gottesman's threshold theorem (Theorem 10.4) under *arbitrary* faults (Definitions 10.2, 10.3:
a faulty location applies any trace-preserving completely positive map to the qubits of the
location and an environment) is proved by iterating Lemma 14.5: the noisy `FT(C)` is simulated by
a noisy `C` whose bad locations apply the decoded pieces of `FT(C)`. To iterate, the simulated
noise must be of the same kind as the physical noise. The noisy circuit `C.noisy R` of
`HilbertStrip` allows a faulty location to act on the *whole* register and environment; this file
introduces the class of **block-local** faults and proves that level reduction maps block-local
noise on `FT(C)` (in the multi-block Hilbert-space model of `HilbertMB`) to block-local noise on
`C`.

## Main definitions

* `HilbertMB.IsBlockLocal M S`: the operator `M` on `(B → Lb) × (B → Eb)` (logical blocks and
  their environments) acts on the blocks of `S` and their environments only.
* `HilbertStrip.StripCircuit.LocalRealization C blk Eb F`: a realization of the noisy `C` with a
  persistent environment `Eb` per block (initially in any, possibly correlated, state) in which
  every location `j` acts on its blocks `blk j` and their environments; `C.noisyLocal blk Eb` and
  `C.noisyLocalAny blk` (environments of any type) are the corresponding `NoisyCircuit`s.
* `HilbertMB.MBSim.CorrectFL`: correctness of the good exRecs with filters acting on the blocks
  of the location.
* `HilbertMB.BlockCode.mbSimE`: the per-block simulation by a code with any initial syndrome and
  environment state `σ0` passing the `0`-filters (`mbSimP` is `σ0 = synZeroG`, by `rfl`).

## Main results

* `HilbertMB.isBlockLocal_gDec_conj`: an operator on the blocks of `S` of the physical register,
  in decoded coordinates of a product \*-decoder, acts on the logical blocks of `S` and their
  syndrome registers only; `IsBlockLocal.of_kronecker` extracts the local environment factor.
* `HilbertMB.MBSim.Realization.simLocL_local` (**closure of the noise class**): the simulating
  realization of Lemma 14.5 is block-local when the \*-decoder is a product, the gates of `C` act
  on their blocks and the filters are local: bad locations are decoded pieces of `FT(C)`; good
  locations are the ideal gate times syndrome operators, local because `(G Pi) ⊗ (A Pf)` is.
* `HilbertMB.MBSim.levelReductionLocal`, `levelReduces_countLocal`: Lemma 14.5 and Theorem 14.6
  into block-local noise, `q ↦ A.choose (t + 1) * q ^ (t + 1)`.
* `HilbertMB.BlockCode.mbSimE_correctL`: Theorem 14.1 with local filters for simulations by any
  block code with per-block preparation (a refinement of `mbSimP_correct`).
* `HilbertMB.Stab.steaneMBP_universal_local`: one level for the Steane code and Clifford+`T`
  circuits on at most two blocks per location, into block-local noise, rate `C(224, 2) q²`;
  `htCnot_levelReducesLocal` is a concrete instance.

## Restrictions

* The simulated noise is block-local with the *syndrome registers* of the blocks as their
  environments. The physical noise of `FT(C)` is that of `HilbertMB.MBSim.Realization`: noisy
  gadgets satisfying the gadget properties of the code; turning a compiled `FT(C)` with
  block-local physical faults into such a realization is the hypothesis `HilbertLevel.sim` of
  `FTQCLean.FT.ExRec.HilbertCPTower`.
* Locations are unitary (`HilbertStrip.StripCircuit`): no mid-circuit measurement.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 14.1, Theorems 14.1, 14.6, Lemma 14.5, Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

/-! ### Block-local operators on a register of blocks with environments -/

section BlockLocal

variable {B Lb Eb : Type}

/-- An operator on the logical register `B → Lb` and the environment register `B → Eb`,
regrouped block by block: on `B → Lb × Eb`. -/
def regroupOp (M : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) :
    Matrix (B → Lb × Eb) (B → Lb × Eb) ℂ :=
  M.submatrix (BlockCode.pairEquiv B Lb Eb) (BlockCode.pairEquiv B Lb Eb)

/-- **The operator `M` acts only on the blocks of `S` and their environments**: regrouped block by
block, it is supported on `S`. -/
def IsBlockLocal (M : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) (S : Finset B) :
    Prop :=
  ManyBody.IsSupportedOn (X := fun _ : B => Lb × Eb) (regroupOp M) S

theorem regroupOp_mul [Fintype B] [DecidableEq B] [Fintype Lb] [Fintype Eb]
    (M N : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) :
    regroupOp (M * N) = regroupOp M * regroupOp N :=
  (submatrix_mul_equiv M N _ _ _).symm

theorem IsBlockLocal.mul [Fintype B] [DecidableEq B] [Fintype Lb] [Fintype Eb]
    {M N : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ} {S : Finset B}
    (hM : IsBlockLocal M S) (hN : IsBlockLocal N S) :
    IsBlockLocal (M * N) S := by
  unfold IsBlockLocal at *
  rw [regroupOp_mul]
  exact hM.mul hN

theorem regroupOp_apply (M : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ)
    (σ τ : B → Lb × Eb) :
    regroupOp M σ τ = M (fun b => (σ b).1, fun b => (σ b).2) (fun b => (τ b).1, fun b => (τ b).2) :=
  rfl

/-- **A Kronecker product of a logical and an environment operator, both acting on the blocks of
`S`, acts on the blocks of `S` and their environments.** -/
theorem isBlockLocal_kronecker {X : Matrix (B → Lb) (B → Lb) ℂ} {Y : Matrix (B → Eb) (B → Eb) ℂ}
    {S : Finset B} (hX : ManyBody.IsSupportedOn (X := fun _ : B => Lb) X S)
    (hY : ManyBody.IsSupportedOn (X := fun _ : B => Eb) Y S) : IsBlockLocal (X ⊗ₖ Y) S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [regroupOp_apply, kroneckerMap_apply]
    by_cases h : (σ v).1 = (τ v).1
    · have h' : (σ v).2 ≠ (τ v).2 := fun h' => hne (Prod.ext h h')
      rw [hY.1 (fun b => (σ b).2) (fun b => (τ b).2) ⟨v, hv, h'⟩, mul_zero]
    · rw [hX.1 (fun b => (σ b).1) (fun b => (τ b).1) ⟨v, hv, h⟩, zero_mul]
  · rw [regroupOp_apply, regroupOp_apply, kroneckerMap_apply, kroneckerMap_apply]
    congr 1
    · exact hX.2 _ _ _ _ (fun v hv => congrArg Prod.fst (h1 v hv))
        (fun v hv => congrArg Prod.fst (h2 v hv)) (fun v hv => congrArg Prod.fst (h3 v hv))
        (fun v hv => congrArg Prod.fst (h4 v hv))
    · exact hY.2 _ _ _ _ (fun v hv => congrArg Prod.snd (h1 v hv))
        (fun v hv => congrArg Prod.snd (h2 v hv)) (fun v hv => congrArg Prod.snd (h3 v hv))
        (fun v hv => congrArg Prod.snd (h4 v hv))

/-- **The environment factor of a block-local Kronecker product is local**: if `X ⊗ Y` acts on the
blocks of `S` and their environments and `X ≠ 0` acts on the blocks of `S`, then `Y` acts on the
environments of the blocks of `S`. -/
theorem IsBlockLocal.of_kronecker {X : Matrix (B → Lb) (B → Lb) ℂ}
    {Y : Matrix (B → Eb) (B → Eb) ℂ} {S : Finset B} (h : IsBlockLocal (X ⊗ₖ Y) S)
    (hX : ManyBody.IsSupportedOn (X := fun _ : B => Lb) X S) (hX0 : X ≠ 0) :
    ManyBody.IsSupportedOn (X := fun _ : B => Eb) Y S := by
  obtain ⟨l, l', hll⟩ : ∃ l l', X l l' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hX0 (Matrix.ext hc)
  have hoff : ∀ v ∉ S, l v = l' v := fun v hv => by
    by_contra hne
    exact hll (hX.1 l l' ⟨v, hv, hne⟩)
  have key : ∀ e e' : B → Eb,
      regroupOp (X ⊗ₖ Y) (fun b => (l b, e b)) (fun b => (l' b, e' b)) = X l l' * Y e e' :=
    fun _ _ => rfl
  refine ⟨fun e e' ⟨v, hv, hne⟩ => ?_, fun e e' f f' h1 h2 h3 h4 => ?_⟩
  · have h0 := h.1 (fun b => (l b, e b)) (fun b => (l' b, e' b))
      ⟨v, hv, fun hc => hne (congrArg Prod.snd hc)⟩
    rw [key] at h0
    exact (mul_eq_zero.1 h0).resolve_left hll
  · have h0 := h.2 (fun b => (l b, e b)) (fun b => (l' b, e' b)) (fun b => (l b, f b))
      (fun b => (l' b, f' b)) (fun v hv => by simp [h1 v hv]) (fun v hv => by simp [h2 v hv])
      (fun v hv => by simp [hoff v hv, h3 v hv]) (fun v hv => by simp [hoff v hv, h4 v hv])
    rw [key, key] at h0
    exact mul_left_cancel₀ hll h0

/-- **An operator on the blocks of `S`, in decoded coordinates of a product decoder, acts on the
logical blocks of `S` and their syndromes only.** -/
theorem isBlockLocal_gDec_conj [Fintype B] [DecidableEq B] {Y Rb : Type} [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Q : BlockCode Y Lb Rb)
    {M : Matrix (B → Y) (B → Y) ℂ} {S : Finset B}
    (hM : ManyBody.IsSupportedOn (X := fun _ : B => Y) M S) :
    IsBlockLocal (Q.gDec B * M * (Q.gDec B)ᴴ) S := by
  unfold IsBlockLocal regroupOp
  rw [BlockCode.gDec_conj, submatrix_submatrix]
  simp only [Equiv.symm_comp_self, submatrix_id_id]
  obtain ⟨K, rfl⟩ := ManyBody.mem_supportedOperators_iff_exists_eq_place.1 hM
  rw [BlockCode.piKron_placeOn_conj Q.D_unitary]
  exact ManyBody.place_mem_supportedOperators (D := S) _

end BlockLocal

end HilbertMB

/-! ### The noisy circuit with block-local faults -/

namespace HilbertStrip

namespace StripCircuit

open HilbertMB

variable {n : ℕ} {B Lb Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : StripCircuit n (B → Lb) Out) (blk : Fin (n + 2) → Finset B)

/-- **A realization of `C` with block-local faults** (Definitions 10.2, 10.3 and 14.1 with a
persistent environment per block): a realization of the noisy `C` whose environment is the
register `B → Eb` of the environments of the blocks, and whose every location `j`, faulty or not,
acts only on its blocks `blk j` and their environments. A faulty location applies an arbitrary
trace-preserving completely positive map to its blocks and their environments; a location outside
the fault path applies its ideal gate times an operator on the environments of its blocks. -/
structure LocalRealization (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (F : Finset (Fin (n + 2))) extends C.Realization (B → Eb) F where
  /-- Every location acts on its blocks and their environments only. -/
  loc_local : ∀ j k, IsBlockLocal ((loc j).op k) (blk j)

/-- **The noisy circuit `C` with block-local faults** and the environments `Eb` of the blocks, as a
`NoisyCircuit`. -/
noncomputable def noisyLocal [Fintype Out] [DecidableEq Out] (Eb : Type) [Fintype Eb]
    [DecidableEq Eb] : NoisyCircuit (Fin (n + 2)) Out where
  Real F := C.LocalRealization blk Eb F
  out r := r.toRealization.out
  ideal := C.ideal
  isProbDist_out r := r.toRealization.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.toRealization.out_eq_ideal_of_empty

/-- **A realization of `C` with block-local faults and an environment of any type**: the
environment of a block may be any finite system. -/
structure AnyLocalRealization (F : Finset (Fin (n + 2))) : Type 1 where
  /-- The environment of a block. -/
  Eb : Type
  [instFintype : Fintype Eb]
  [instDecEq : DecidableEq Eb]
  /-- The realization. -/
  real : C.LocalRealization blk Eb F

attribute [instance] AnyLocalRealization.instFintype AnyLocalRealization.instDecEq

/-- **The noisy circuit `C` with block-local faults and environments of any type**, as a
`NoisyCircuit`: a realization may choose the environment of the blocks. This is the class of
noisy circuits that level reduction maps to itself (`HilbertMB.MBSim.levelReductionLocal`). -/
noncomputable def noisyLocalAny [Fintype Out] [DecidableEq Out] :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := C.AnyLocalRealization blk F
  out r := r.real.toRealization.out
  ideal := C.ideal
  isProbDist_out r := r.real.toRealization.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := r.real.toRealization.out_eq_ideal_of_empty

/-- A realization with a fixed environment is a realization with an environment of any type. -/
def LocalRealization.toAny {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (n + 2))}
    (r : C.LocalRealization blk Eb F) : C.AnyLocalRealization blk F :=
  ⟨Eb, r⟩

variable {C blk}

/-- **Fault-free realizations with block-local faults exist** when every gate acts on the blocks
of its location: the environment of every block in the state `e₀ b`, untouched. -/
def trivialLocalRealization (hgate : ∀ j, ManyBody.IsSupportedOn (X := fun _ : B => Lb)
    (C.gate j) (blk j)) (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : B → Eb) :
    C.LocalRealization blk Eb ∅ :=
  { C.trivialRealization (B → Eb) e₀ with
    loc_local := fun j _ => isBlockLocal_kronecker (hgate j) (ManyBody.isSupportedOn_one _) }

end StripCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip

/-! ### Lemma 14.5 with block-local simulated faults -/

namespace MBSim

variable {n : ℕ} {B Lb Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : StripCircuit n (B → Lb) Out} {Lk : Type} {Λ : Layout n B Lk} {Y Rb Le Lg : Type}
  [Fintype Y] [DecidableEq Y] [Fintype Rb] [DecidableEq Rb]
  [Fintype Lk] [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
  {P : MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg}

variable (P) in
/-- **Correctness of good exRecs with local filters**: `MBSim.CorrectF`, with a logical input
filter and a syndrome filter acting on the blocks of the location only (as for every simulation by
a code, `BlockCode.mbSimE_correctL`). -/
def CorrectFL (Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop) : Prop :=
  ∀ (Φ : Finset (Site n Lk Le Lg)) (r : P.Realization Φ) (j : Fin (n + 2)) (cut : Lk → Bool),
    ¬ Bad j cut (Λ.W.faultsIn Φ j cut) → ∃ d : GoodData P r j cut,
      ManyBody.IsSupportedOn (X := fun _ : B => Lb) d.Pi (Λ.blk j) ∧
        ManyBody.IsSupportedOn (X := fun _ : B => Rb) d.Pf (Λ.blk j)

theorem CorrectFL.correctF {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    (h : P.CorrectFL Bad) : P.CorrectF Bad :=
  fun Φ r j cut hb => ⟨(h Φ r j cut hb).choose⟩

section Simulation

variable {Φ : Finset (Site n Lk Le Lg)} (r : P.Realization Φ)
  {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)]

/-- The local data of a good location, chosen. -/
noncomputable def Realization.goodDataL (hP : P.CorrectFL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) : GoodData P r j (Λ.W.cutBy Bad Φ j) :=
  (hP Φ r j (Λ.W.cutBy Bad Φ j) fun hb => hj (Λ.W.mem_badBy_iff.mpr hb)).choose

theorem Realization.goodDataL_local (hP : P.CorrectFL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) :
    ManyBody.IsSupportedOn (X := fun _ : B => Lb) (r.goodDataL hP hj).Pi (Λ.blk j) ∧
      ManyBody.IsSupportedOn (X := fun _ : B => Rb) (r.goodDataL hP hj).Pf (Λ.blk j) :=
  (hP Φ r j (Λ.W.cutBy Bad Φ j) fun hb => hj (Λ.W.mem_badBy_iff.mpr hb)).choose_spec

variable (Bad) in
/-- **The map of the location `j` of `C` in the simulation, with local filters** (Lemma 14.5): as
`MBSim.Realization.simLocF`, with the data of the good locations chosen with local filters. -/
noncomputable def Realization.simLocL (hP : P.CorrectFL Bad) (j : Fin (n + 2)) :
    KFam ((B → Lb) × (B → Rb)) :=
  if hj : j ∈ Λ.W.badBy Bad Φ then
    (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec
  else
    goodFam (C.gate j) (r.goodDataL hP hj).Pf (r.goodDataL hP hj).A

theorem Realization.simLocL_of_bad (hP : P.CorrectFL Bad) {j : Fin (n + 2)}
    (hj : j ∈ Λ.W.badBy Bad Φ) :
    r.simLocL Bad hP j = (r.pieceK (Λ.W.badBy Bad Φ) j).conj P.dec := by
  rw [Realization.simLocL, dite_eq_left hj]

theorem Realization.simLocL_of_not_bad (hP : P.CorrectFL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) :
    r.simLocL Bad hP j = goodFam (C.gate j) (r.goodDataL hP hj).Pf (r.goodDataL hP hj).A := by
  rw [Realization.simLocL, dite_eq_right hj]

theorem Realization.simLocL_spec (hP : P.CorrectFL Bad) (j : Fin (n + 2)) :
    (r.simLocL Bad hP j).IsTP ∧
      (r.simLocL Bad hP j).app (r.dstate (Bad := Bad) j.val) =
        r.dstate (Bad := Bad) (j.val + 1) := by
  rw [r.dstate_succ j.val j.isLt]
  by_cases hj : j ∈ Λ.W.badBy Bad Φ
  · rw [r.simLocL_of_bad hP hj]
    exact ⟨KFam.IsTP.conj P.dec_isometry P.dec_unitary (r.isTP_pieceK _ j), rfl⟩
  · set d := r.goodDataL hP hj
    have hspec := goodFam_spec P.dec_isometry P.dec_unitary (C.gate_isometry j) d.Pi_herm
      d.Pi_idem d.Pi_ne d.Pf_herm d.Pf_idem ((r.isTP_listK _).comp (r.gad_tp j)) d.rect
    obtain ⟨hf1, hf2⟩ := r.dstate_filterF hj d
    rw [r.simLocL_of_not_bad hP hj, r.pieceK_of_not_bad hj]
    exact ⟨hspec.1, hspec.2 _ hf1 hf2⟩

theorem Realization.simLocL_ideal (hP : P.CorrectFL Bad) {j : Fin (n + 2)}
    (hj : j ∉ Λ.W.badBy Bad Φ) (k : (r.simLocL Bad hP j).idx) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, (r.simLocL Bad hP j).op k = C.gate j ⊗ₖ A := by
  revert k
  rw [r.simLocL_of_not_bad hP hj]
  exact goodFam_op_ideal _ _ _

variable (Bad) in
/-- **The realization of the noisy `C` that simulates `r`, with local filters** (Lemma 14.5). -/
noncomputable def Realization.simRealL (hP : P.CorrectFL Bad) :
    C.Realization (B → Rb) (Λ.W.badBy Bad Φ) where
  env := P.initEnv
  env_psd := P.initEnv_psd
  env_trace := P.initEnv_trace
  loc := r.simLocL Bad hP
  loc_tp j := (r.simLocL_spec hP j).1
  loc_ideal _ hj k := r.simLocL_ideal hP hj k

theorem Realization.simRealL_state (hP : P.CorrectFL Bad) :
    ∀ m, m ≤ n + 2 → (r.simRealL Bad hP).state m = r.dstate (Bad := Bad) m
  | 0, _ => by
    rw [StripCircuit.Realization.state, HilbertStrip.KFam.chain, KFam.app_one,
      Realization.dstate]
    change _ = P.dec * P.initState * P.decᴴ
    rw [P.dec_initState]
    rfl
  | m + 1, hm => by
    rw [StripCircuit.Realization.state_succ, Realization.simRealL_state hP m (by omega)]
    have hloc : (r.simRealL Bad hP).locN m = r.simLocL Bad hP ⟨m, by omega⟩ := by
      simp only [StripCircuit.Realization.locN, show m < n + 2 by omega, dite_true]
      rfl
    rw [hloc]
    exact (r.simLocL_spec hP ⟨m, by omega⟩).2

/-- **Lemma 14.5 with local filters**: the simulating realization has the outcome distribution of
`FT(C)`. -/
theorem Realization.simRealL_out (hP : P.CorrectFL Bad) [DecidableEq Out] :
    (r.simRealL Bad hP).out = r.out := by
  funext o
  rw [StripCircuit.Realization.out, r.simRealL_state hP (n + 2) le_rfl, Realization.dstate,
    r.simState_last]
  rfl

/-- **The simulated faults are block-local** (the closure of the noise class under level
reduction). Let the \*-decoder of `FT(C)` be the product `Q.gDec B` of the decoders of a block
code and every gate of `C` act on the blocks of its location. Then every location of the
simulating realization, bad or good, acts on the blocks of its location and their syndrome
registers only: a bad location is the piece of `FT(C)` assigned to it in decoded coordinates, a
piece acting on the blocks of the location; a good location is the ideal gate times syndrome
operators, which are local because the filters of its exRec are. -/
theorem Realization.simLocL_local (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : ∀ j, ManyBody.IsSupportedOn (X := fun _ : B => Lb) (C.gate j) (Λ.blk j))
    (hP : P.CorrectFL Bad) (j : Fin (n + 2)) (k : (r.simLocL Bad hP j).idx) :
    IsBlockLocal ((r.simLocL Bad hP j).op k) (Λ.blk j) := by
  revert k
  by_cases hj : j ∈ Λ.W.badBy Bad Φ
  · rw [r.simLocL_of_bad hP hj]
    intro k
    change IsBlockLocal (P.dec * (r.pieceK (Λ.W.badBy Bad Φ) j).op k * P.decᴴ) (Λ.blk j)
    rw [hdec]
    exact isBlockLocal_gDec_conj Q (r.suppOn_pieceK _ j k)
  · rw [r.simLocL_of_not_bad hP hj]
    set d := r.goodDataL hP hj
    obtain ⟨hPi, hPf⟩ := r.goodDataL_local hP hj
    rintro (_ | k)
    · exact isBlockLocal_kronecker (hgate j) ((ManyBody.isSupportedOn_one _).sub hPf)
    · change IsBlockLocal (C.gate j ⊗ₖ (d.A k * d.Pf)) (Λ.blk j)
      -- the decoded rectangle on the filtered inputs is `(G Pi) ⊗ (A k Pf)`
      have hW : P.dec * (r.rectK j (Λ.W.cutBy Bad Φ j)).op k * P.decᴴ * (d.Pi ⊗ₖ d.Pf) =
          (C.gate j * d.Pi) ⊗ₖ (d.A k * d.Pf) := by
        have hPP : (d.Pi ⊗ₖ d.Pf) * (d.Pi ⊗ₖ d.Pf) = d.Pi ⊗ₖ d.Pf := by
          rw [← mul_kronecker_mul, d.Pi_idem, d.Pf_idem]
        rw [← hPP, ← Matrix.mul_assoc, d.rect k, ← mul_kronecker_mul, Matrix.mul_assoc,
          d.Pi_idem]
      have hloc : IsBlockLocal ((C.gate j * d.Pi) ⊗ₖ (d.A k * d.Pf)) (Λ.blk j) := by
        rw [← hW, hdec]
        refine IsBlockLocal.mul (isBlockLocal_gDec_conj Q ?_) (isBlockLocal_kronecker hPi hPf)
        have h := r.suppOn_pieceK (Λ.W.badBy Bad Φ) j
        rw [r.pieceK_of_not_bad hj] at h
        exact h k
      have hGP : ManyBody.IsSupportedOn (X := fun _ : B => Lb) (C.gate j * d.Pi) (Λ.blk j) :=
        (hgate j).mul hPi
      have hGP0 : C.gate j * d.Pi ≠ 0 := by
        intro h0
        apply d.Pi_ne
        rw [← Matrix.one_mul d.Pi, ← C.gate_isometry j, Matrix.mul_assoc, h0, Matrix.mul_zero]
      exact isBlockLocal_kronecker (hgate j) (hloc.of_kronecker hGP hGP0)

variable (Bad) in
/-- **The simulating realization with block-local faults** (Lemma 14.5 in the class of
block-local noise): the realization `simRealL` of the noisy `C`, every location of which acts on
its blocks and their syndrome registers. -/
noncomputable def Realization.simRealLocal (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : ∀ j, ManyBody.IsSupportedOn (X := fun _ : B => Lb) (C.gate j) (Λ.blk j))
    (hP : P.CorrectFL Bad) : C.LocalRealization Λ.blk Rb (Λ.W.badBy Bad Φ) :=
  { r.simRealL Bad hP with loc_local := r.simLocL_local Q hdec hgate hP }

theorem Realization.simRealLocal_out (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : ∀ j, ManyBody.IsSupportedOn (X := fun _ : B => Lb) (C.gate j) (Λ.blk j))
    (hP : P.CorrectFL Bad) [DecidableEq Out] :
    (r.simRealLocal Bad Q hdec hgate hP).toRealization.out = r.out :=
  r.simRealL_out hP

end Simulation

/-! ### Level reduction into the class of block-local noise -/

section LevelReduction

variable {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
  [∀ j cut S, Decidable (Bad j cut S)] [Fintype Out] [DecidableEq Out]

variable (P Bad) in
/-- **Level reduction into block-local noise** (Gottesman, Lemma 14.5 and Theorem 14.6, with
Procedure 14.1): for a simulation with a product \*-decoder and local filters, the noisy `FT(C)`
reduces to the noisy `C` **with block-local faults**: the bad locations act on their blocks and
the syndrome registers of their blocks only. -/
noncomputable def levelReductionLocal (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : ∀ j, ManyBody.IsSupportedOn (X := fun _ : B => Lb) (C.gate j) (Λ.blk j))
    (hP : P.CorrectFL Bad) (hBad : ∀ j cut, ¬ Bad j cut ∅)
    (mal : Fin (n + 2) → Finset (Finset (Site n Lk Le Lg)))
    (hwit : ∀ Φ : Finset (Site n Lk Le Lg), ∃ g : Fin (n + 2) → Finset (Site n Lk Le Lg),
      (∀ j ∈ Λ.W.badBy Bad Φ, g j ∈ mal j ∧ g j ⊆ Φ) ∧
      ∀ j ∈ Λ.W.badBy Bad Φ, ∀ j' ∈ Λ.W.badBy Bad Φ, j ≠ j' → Disjoint (g j) (g j')) :
    LevelReduction (P.ftNoisyF Bad hP.correctF hBad) (C.noisyLocal Λ.blk Rb) where
  bad := Λ.W.badBy Bad
  malignant := mal
  sim r := ⟨r.simRealLocal Bad Q hdec hgate hP, r.simRealLocal_out Q hdec hgate hP⟩
  exists_disjoint_witness := hwit

variable {t : ℕ}

variable (P) in
/-- The level reduction into block-local noise for the criterion of Definition 14.4. -/
noncomputable def countLevelReductionLocal (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : ∀ j, ManyBody.IsSupportedOn (X := fun _ : B => Lb) (C.gate j) (Λ.blk j))
    (hP : P.CorrectFL (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) :
    LevelReduction (P.ftNoisyF _ hP.correctF not_countBad_empty) (C.noisyLocal Λ.blk Rb) :=
  P.levelReductionLocal _ Q hdec hgate hP not_countBad_empty
    (fun j => (Λ.W.exRec j fun _ => false).powersetCard (t + 1))
    fun Φ => Λ.W.exists_disjoint_witness_full Φ

/-- **Theorem 14.6 into block-local noise** (Gottesman, p. 267, eqs. (14.42), (14.49)):
adversarial local stochastic noise of rate at most `q` on `FT(C)` is simulated by adversarial local
stochastic noise of rate at most `A.choose (t + 1) * q ^ (t + 1)` on `C` whose faulty locations act
on their blocks and the syndrome registers of their blocks only. -/
theorem levelReduces_countLocal (Q : BlockCode Y Lb Rb) (hdec : P.dec = Q.gDec B)
    (hgate : ∀ j, ManyBody.IsSupportedOn (X := fun _ : B => Lb) (C.gate j) (Λ.blk j))
    (hP : P.CorrectFL (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t)) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (P.ftNoisyF _ hP.correctF not_countBad_empty) (C.noisyLocal Λ.blk Rb) q
      (A.choose (t + 1) * q ^ (t + 1)) :=
  (P.countLevelReductionLocal Q hdec hgate hP).levelReduces_choose
    (fun j => Λ.W.exRec j fun _ => false) (fun _ => subset_rfl) hA hq

end LevelReduction

end MBSim

/-! ### Simulations by a code with an arbitrary initial environment, and local filters -/

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

section SimE

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The per-block simulation `FT(C)` by a code with the initial syndrome state `σ0`**: as
`mbSimP`, the physical initial state being the encoded input of `C` with the decoded syndrome and
environment registers in the state `σ0` (`mbSimP` is the case `σ0 = synZeroG`, `mbSimE_synZeroG`).
For a code whose syndrome register holds the environments of its qubits, `σ0` holds their initial
state, which may be correlated between blocks. -/
noncomputable def mbSimE {n : ℕ} {Out : Type} (C : StripCircuit n (B → Lb) Out) {Lk : Type}
    (Λ : Layout n B Lk) (t : ℕ) (pin : B → Matrix Lb Lb ℂ) (Le Lg : Type)
    (σ0 : Matrix (B → Rb) (B → Rb) ℂ) (hσ0 : σ0.PosSemidef) (hσ1 : σ0.trace = 1) :
    MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg :=
  { Q.mbSimP C Λ t pin Le Lg with
    initState := (Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B
    initEnv := σ0
    initEnv_psd := hσ0
    initEnv_trace := hσ1
    dec_initState := by
      change Q.gDec B * ((Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B) *
        (Q.gDec B)ᴴ = _
      simp only [← Matrix.mul_assoc, Q.gDec_unitary, Matrix.one_mul]
      rw [Matrix.mul_assoc, Q.gDec_unitary, Matrix.mul_one] }

theorem mbSimE_synZeroG {n : ℕ} {Out : Type} (C : StripCircuit n (B → Lb) Out) {Lk : Type}
    (Λ : Layout n B Lk) (t : ℕ) (pin : B → Matrix Lb Lb ℂ) (Le Lg : Type) :
    Q.mbSimE C Λ t pin Le Lg (Q.synZeroG B) (posSemidef_vecMulVec_self_star _)
      Q.synZeroG_trace = Q.mbSimP C Λ t pin Le Lg :=
  rfl

end SimE

section CorrectL

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {C : StripCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk] {Λ : Layout n B Lk}
  {t : ℕ} {pin : B → Matrix Lb Lb ℂ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] {σ0 : Matrix (B → Rb) (B → Rb) ℂ} {hσ0 : σ0.PosSemidef} {hσ1 : σ0.trace = 1}

/-- A realization of `mbSimE` is a realization of `mbSimP`, with the same maps. -/
def realizationOfE {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSimE C Λ t pin Le Lg σ0 hσ0 hσ1).Realization Φ) :
    (Q.mbSimP C Λ t pin Le Lg).Realization Φ :=
  ⟨r.ec, r.gad, r.ec_adm, r.gad_adm⟩

/-- **Theorem 14.1 with per-block preparation and local filters, for the simulation by a code with
any initial syndrome state passing the `0`-filters** (Gottesman, Theorem 14.1, eqs.
(14.9)–(14.14), for exRecs of several blocks): as `BlockCode.mbSimP_correct`, every exRec with at
most `t` faults is correct with fresh blocks, and the logical input filter `freshProj Λ pin j`
and the syndrome filter `⨂_{b ∈ blk j} filt (ρ b)` act on the blocks of the location only. -/
theorem mbSimE_correctL (hff : Λ.FedOrFresh) (hp : IsPrepSpec C pin)
    (hσf : ∀ b, place1 b (Q.filt 0) * σ0 = σ0) :
    (Q.mbSimE C Λ t pin Le Lg σ0 hσ0 hσ1).CorrectFL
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
  -- the rectangle is correct
  have hrect : ∀ a, ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      Q.gDec B * (r.rectK j cut).op a * (Q.gDec B)ᴴ *
        (freshProj Λ pin j ⊗ₖ Q.gFilt S ρ) = (C.gate j * freshProj Λ pin j) ⊗ₖ A := by
    rintro ⟨a₁, a₂⟩
    -- Transport `a₂` along `listK` of `realizationOfE r` (the same maps) without unifying the
    -- two simulation structures, which is expensive.
    have e : (Q.realizationOfE r).listK outs = r.listK outs := by
      simp only [MBSim.Realization.listK, realizationOfE]
    have key : ∀ (X Y : KFam (B → Y)) (e : X = Y) (a : Y.idx),
        X.op (cast (congrArg KFam.idx e).symm a) = Y.op a := by
      rintro X _ rfl a
      rfl
    obtain ⟨K, hK, hKc⟩ := listK_op_eqP (Q.realizationOfE r) outs (fun k hk k' hk' hkk' =>
        Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.1.trans (Finset.mem_filter.1 hk').2.1.symm)
          hkk') (cast (congrArg KFam.idx e).symm a₂)
    rw [key _ _ e a₂] at hK
    have hG := (r.gad_adm j).2 a₁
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
    refine ⟨A, ?_⟩
    change Q.gDec B * ((r.listK outs).op a₂ * (r.gad j).op a₁) * (Q.gDec B)ᴴ *
      (freshProj Λ pin j ⊗ₖ Q.gFilt (Λ.blk j) ρ) = _
    rw [hK]
    exact hA
  choose A hA using hrect
  refine ⟨{ Pi := freshProj Λ pin j
            Pf := Q.gFilt S ρ
            Q := fun k => place1 (Λ.lblk k) (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D)
            Qi := fun b => place1 b (Q.Dᴴ * (pin b ⊗ₖ Q.filt 0) * Q.D)
            A := A
            Pi_herm := freshProj_isHermitian Λ pin hp.herm j
            Pi_idem := freshProj_mul_self Λ pin hp.idem j
            Pi_ne := freshProj_ne_zero Λ pin hp.input (C.input_ne_zero') j
            Pf_herm := Q.gFilt_isHermitian S ρ
            Pf_idem := Q.gFilt_mul_self S ρ
            lead := fun k hk => ⟨?_, ?_, ?_⟩
            fresh := fun b _ _ => ⟨?_, ?_, ?_⟩
            filt := fun σ hσ hσi => ?_
            rect := hA }, ?_, ?_⟩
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
      (hp.herm b).eq, (Q.filt_isHermitian _).eq, Matrix.mul_assoc]
  · exact isSupportedOn_place1 _ _
  · -- the fresh filter fixes the initial state
    change place1 b (Q.Dᴴ * (pin b ⊗ₖ Q.filt 0) * Q.D) *
      ((Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B) =
      (Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * Q.gDec B
    have hX := Q.gDec_conj_place1_inFilter b (pin b) 0
    have hQi : place1 b (Q.Dᴴ * (pin b ⊗ₖ Q.filt 0) * Q.D) =
        (Q.gDec B)ᴴ * (place1 b (pin b) ⊗ₖ place1 b (Q.filt 0)) * Q.gDec B := by
      rw [← hX]
      exact eq_conj_of_isometry _ Q.gDec_isometry _
    have hin' : place1 b (pin b) * vecMulVec C.input (star C.input) =
        vecMulVec C.input (star C.input) := by
      rw [Matrix.mul_vecMulVec, hp.input b]
    rw [hQi]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.gDec B) (Q.gDec B)ᴴ, Q.gDec_unitary, Matrix.one_mul,
      ← Matrix.mul_assoc (place1 b (pin b) ⊗ₖ place1 b (Q.filt 0)), ← mul_kronecker_mul, hin',
      hσf b]
  · -- the inputs passing the leading and fresh filters decode into the filter of the exRec
    rw [freshProj_eq]
    change ((piKronecker fun b => if b ∈ S then (if Λ.Fresh j b then pin b else 1) else 1) ⊗ₖ
      piKronecker fun b => if b ∈ S then Q.filt (ρ b) else 1) * (Q.gDec B * σ * (Q.gDec B)ᴴ) = _
    refine piKron_ite_kronecker_mul_eq _ _ fun b hb => ?_
    rcases hff j b hb with ⟨k, hk, hkb⟩ | hfr
    · -- a fed block
      have hnf : ¬ Λ.Fresh j b := hkb ▸ Λ.not_fresh_lblk hk
      have h1 := congrArg (fun Z => Q.gDec B * Z * (Q.gDec B)ᴴ) (hσ k hk)
      rw [gDec_conj_mul, gDec_conj_place1_filter] at h1
      rw [ite_eq_right hnf, place1_one, ← hkb, hρk k hk]
      exact h1
    · -- a fresh block
      have h1 := congrArg (fun Z => Q.gDec B * Z * (Q.gDec B)ᴴ) (hσi b hb hfr)
      rw [gDec_conj_mul, Q.gDec_conj_place1_inFilter] at h1
      rw [ite_eq_left hfr, hρfresh b hfr]
      exact h1
  · -- the logical input filter acts on the blocks of the location
    change ManyBody.IsSupportedOn (X := fun _ : B => Lb) (freshProj Λ pin j) (Λ.blk j)
    rw [freshProj_eq]
    exact (show ManyBody.IsSupportedOn (piKronecker fun b ↦ if b ∈ (Λ.blk j) then if Λ.Fresh j b
        then pin b else 1 else 1) (Λ.blk j) from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  · -- the syndrome filter acts on the blocks of the location
    exact (show ManyBody.IsSupportedOn (piKronecker fun b ↦ if b ∈ S then Q.filt (ρ b) else 1) S
        from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)

end CorrectL

end BlockCode


/-! ### The Steane code: one level into block-local noise -/

namespace Stab

section SteaneLocal

open Steane713 Hamming743 HilbertStrip HilbertStrip.CodeSim BlockCode

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {C : StripCircuit n (B → Fin 1 → F2) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {Λ : Layout n B Lk} {κ : Type} [Fintype κ] [DecidableEq κ]
  {F : Steane713.code.Frame (Fin 1) κ} {z : F.toLogicalFrame.ZeroState}

omit [Fintype Lk] [DecidableEq Lk] in
/-- A Clifford+`T` location acts on its blocks only. -/
theorem IsCliffordTLoc.isSupportedOn {j : Fin (n + 2)} (h : IsCliffordTLoc C Λ j) :
    ManyBody.IsSupportedOn (X := fun _ : B => Fin 1 → F2) (C.gate j) (Λ.blk j) := by
  rcases h with h | ⟨b, hb, h | h⟩ | ⟨b₁, b₂, -, hb, h⟩
  · rw [h]
    exact ManyBody.isSupportedOn_one _
  · rw [h, hb]
    exact isSupportedOn_place1 _ _
  · rw [h, hb]
    exact isSupportedOn_place1 _ _
  · rw [h, hb]
    exact ManyBody.place_mem_supportedOperators _

/-- **Theorem 14.1 for the multi-block Steane simulation with per-block preparation, with local
filters**: the good exRecs are correct with filters acting on the blocks of their location. -/
theorem steaneMBP_correctL (hff : Λ.FedOrFresh) :
    (steaneMBP C Λ F z).CorrectFL
      (DagExRec.Wiring.countBad (Le := SteaneLe) (Lg := fun _ => SteaneLg) 1) :=
  (blockCode F z).mbSimE_correctL (σ0 := (blockCode F z).synZeroG B)
    (hσ0 := posSemidef_vecMulVec_self_star _) (hσ1 := (blockCode F z).synZeroG_trace) hff
    (isPrepSpec_one C) fun b => (blockCode F z).place1_filt_mul_synZeroG b 0

variable [Fintype Out] [DecidableEq Out]

/-- **One level of the threshold theorem under arbitrary CP faults, into block-local noise, for
the Steane code** (Gottesman, Theorems 14.1, 14.6 and Lemma 14.5, `t = 1`, Definitions 10.2,
10.3). Let `C` be a circuit of Clifford+`T` locations on the logical qubits `B`, each on at most
two blocks, with per-block preparation and measurement. Then the good exRecs of the multi-block
Steane `FT(C)` are correct with local filters, realizations exist for every fault path, and
adversarial local stochastic noise of rate at most `q` on `FT(C)` is simulated by adversarial
local stochastic noise of rate at most `C(224, 2) q²` on `C` **whose faulty locations apply
arbitrary trace-preserving CP maps to their blocks and the syndrome registers of their blocks
only** (`StripCircuit.noisyLocal`). This is the hypothesis on the simulated noise at the next
level: the noise class is preserved by the level reduction. -/
theorem steaneMBP_universal_local (C : StripCircuit n (B → Fin 1 → F2) Out)
    (blk : Fin (n + 2) → Finset B) (hblk : ∀ j, (blk j).card ≤ 2)
    (hC : ∀ j, IsCliffordTLoc C (Layout.ofUses blk) j) :
    ∃ (F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank))
      (z : F.toLogicalFrame.ZeroState)
      (hP : (steaneMBP C (Layout.ofUses blk) F z).CorrectFL
        (DagExRec.Wiring.countBad (Le := SteaneLe) (Lg := fun _ => SteaneLg) 1)),
      (∀ Φ, Nonempty ((steaneMBP C (Layout.ofUses blk) F z).Realization Φ)) ∧
      ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q →
        LevelReduces I ((steaneMBP C (Layout.ofUses blk) F z).ftNoisyF _ hP.correctF
          MBSim.not_countBad_empty) (C.noisyLocal blk (Fin Steane713.code.rank → F2)) q
          ((224 : ℕ).choose 2 * q ^ 2) := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  have hff := Layout.ofUses_fedOrFresh blk
  refine ⟨F, z, steaneMBP_correctL hff, fun Φ => steaneMBP_nonempty hZ hX hMin hC Φ,
    fun I _ q hq => ?_⟩
  have h := MBSim.levelReduces_countLocal (P := steaneMBP C (Layout.ofUses blk) F z)
    (blockCode F z) rfl (fun j => (hC j).isSupportedOn) (steaneMBP_correctL hff)
    (fun j => (Layout.ofUses blk).card_exRec_le_of_card_blk hblk j _) I hq
  rw [← steanePBA_eq]
  exact h

/-- **Non-vacuity**: `H`, `T` and `CNOT` on two Steane-encoded qubits, one level into block-local
noise with `A = 224`. -/
theorem htCnot_levelReducesLocal :
    ∃ (F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank))
      (z : F.toLogicalFrame.ZeroState)
      (hP : (steaneMBP Example.htCnot (Layout.ofUses Example.htCnotBlkP) F z).CorrectFL
        (DagExRec.Wiring.countBad (Le := SteaneLe) (Lg := fun _ => SteaneLg) 1)),
      (∀ Φ, Nonempty
        ((steaneMBP Example.htCnot (Layout.ofUses Example.htCnotBlkP) F z).Realization Φ)) ∧
      ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q →
        LevelReduces I ((steaneMBP Example.htCnot (Layout.ofUses Example.htCnotBlkP) F z).ftNoisyF
          _ hP.correctF MBSim.not_countBad_empty)
          (Example.htCnot.noisyLocal Example.htCnotBlkP (Fin Steane713.code.rank → F2)) q
          ((224 : ℕ).choose 2 * q ^ 2) :=
  steaneMBP_universal_local Example.htCnot Example.htCnotBlkP Example.htCnotBlkP_card
    Example.htCnot_isCliffordTLocP

end SteaneLocal

end Stab

end HilbertMB
