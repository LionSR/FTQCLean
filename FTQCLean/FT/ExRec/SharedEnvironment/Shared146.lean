/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompileRect
import FTQCLean.FT.ExRec.SharedEnvironment.View
/-!
# Theorem 14.6 with an environment shared by the gadgets

For a level compiled from gadgets (`HilbertMB.SegLevel`) some of whose blocks are environment
blocks (`FTQCLean.FT.ExRec.SharedEnvironment.Base`): the locations acting on an environment block
share its environments, the EC gadgets reach the environments of the systems of their own block
only. Every adversarial stochastic noise on the compiled circuit in this class is simulated by an
adversarial stochastic noise on the simulated circuit in the class with the same environment
blocks, with the rates of eq. (14.42). The shared environment of the simulated circuit is the
syndrome register of the environment blocks, so the statement applies again one level up.

**Book erratum:** Definition 14.1 and Lemma 14.5 with one environment for all the locations of
`FT(C)`. Lemma 14.5 then fails (`FTQCLean.FT.ExRec.SharedEnvironment.Env146Order`). The statement
proved here keeps the faults of the EC gadgets of different blocks from communicating through the
environment. With one environment for all the locations, the conclusion below also fails for
the family of minimal malignant sets used here (the sets malignant for a truncation that
Procedure 14.1 produces): such a set has at most `t` locations in a trailing EC gadget
(`SegLevel.EMalAt.card_filter_ec_le`), so in the run of `Env146Order` only the two bad
locations of Procedure 14.1 have a nonzero rate, and they cannot reproduce the run.

## Main statements

* `SegLevel.correctAtF_env`, `SegLevel.eCorrectByFr` (**Theorem 14.1**): the exRecs with at most
  `t` faults, none of them at a fragile gadget location, are correct, for a level with frames;
  `SegLevel.correctAt_env`, `SegLevel.eCorrectBy`: the same for the trivial frame.
* `SegLevel.exists_envView`, `SegLevel.envLevelReduction` (**Lemma 14.5, Procedure 14.1**).
* `SegLevel.exists_reduced_noise_sharedFr`, `SegLevel.exists_reduced_noise_shared` (**Theorem
  14.6, eq. (14.42)**), with frames and for the trivial frame.
* `SegLevel.EMalAt.card_filter_ec_le`: a malignant set has at most `t` locations in the EC
  gadget of a link leaving its location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 14.1, 14.2–14.8, Procedure 14.1, Lemma 14.5, Theorems 14.1,
14.6 (eq. (14.42)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)
  {En : Finset B} {t : ℕ} [Nonempty B']

omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] [Nonempty B'] in
/-- No EC gadget brings a block to a location at which it is fresh. -/
theorem leadRho_of_fresh {F' : Finset (Fin (n' + 2))} {j : Fin (n + 2)} {b : B}
    (hb : Λ.Fresh j b) : H.leadRho F' j b = 0 :=
  sum_eq_zero fun _ hk => absurd ((mem_filter.1 hk).2.2 ▸ hb)
    (Λ.not_fresh_lblk (mem_filter.1 hk).2.1)

omit [Fintype Out] in
/-- **Theorem 14.1 for a level with frames, environment blocks and fragile locations**
(Gottesman, Theorem 14.1 with Definition 10.5, Section 12.5.2 and Section 13.5): inside every
realization that reaches the environment blocks through their environments only, the exRec of a
location is correct when it has at most `t` faults and none of the fragile gadget locations is
faulty. -/
theorem correctAtF_env {frag : Fin (n + 2) → Finset Lg} (hft : H.IsFTEFrF t frag En)
    (hlay : H.IsEnvLayout En) {F' : Finset (Fin (n' + 2))}
    (r : C'.AnyEnvRealization blk' (H.envSys En) F') {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (hfr : ∀ a ∈ frag j, ∀ x ∈ F', H.e x ≠ DagExRec.Site.gad (Lg := fun _ => Lg) j a) :
    (H.decSim.dec r.toAny (H.bad t F')).CorrectAt j :=
  H.correctAtF_of r.real.toViewLocalRealization _ hj
    (sdiff_subset.trans (H.inBlk_subset j))
    (fun _ hb => H.frRaw_of_mem_inBlk (mem_sdiff.1 hb).1)
    (fun k _ hk => hft.ec r.real _ k (mem_sdiff.1 hk).2)
    (fun m => hft.gad r.real _ j m _ (fun _ _ hb => H.leadRho_of_fresh hb) hfr)
    fun k x hk hx => ⟨mem_sdiff.2 ⟨Λ.mem_outBlk.2 ⟨k, hk, rfl⟩, hlay.no_ec x k hx⟩,
      hft.ec r.real _ k (hlay.no_ec x k hx)⟩

omit [Fintype Out] in
/-- **Theorem 14.1 for a level with frames and environment blocks** (Gottesman, Theorem 14.1
with Definition 10.5 and Section 12.5.2): inside every realization that reaches the environment
blocks through their environments only, the exRecs with at most `t` faults are correct. -/
theorem eCorrectByFr (hft : H.IsFTEFr t En) (hlay : H.IsEnvLayout En) : H.ECorrectBy En t :=
  fun r _ hj => H.correctAtF_env hft hlay r hj fun a ha => absurd ha (notMem_empty a)

omit [Fintype Out] in
/-- **Lemma 14.5 into the class with environment blocks**: if the decoded rectangles, for a
truncation `Bd`, of a realization of the class are correct outside `Bd₀`, the realization has
the outcome distribution of a realization of the simulated circuit in the class with the same
environment blocks, confined to `Bd₀`. -/
theorem exists_envView (hlay : H.IsEnvLayout En) {F' : Finset (Fin (n' + 2))}
    (r : C'.AnyEnvRealization blk' (H.envSys En) F') (Bd Bd₀ : Finset (Fin (n + 2)))
    (h : ∀ j, j ∉ Bd₀ → (H.decSim.dec r.toAny Bd).CorrectAt j) :
    ∃ r0 : C.AnyEnvRealization Λ.blk En Bd₀,
      r0.real.toViewRealization.out = r.real.toViewRealization.out :=
  (H.decSim.dec r.toAny Bd).exists_envView En Bd₀ hlay.gate_off
    (fun j m p => H.rectOp_regOff hlay r.real _ Bd j m p) h

/-- **Level reduction with minimal malignant sets for a level with environment blocks**
(Gottesman, Lemma 14.5, Procedure 14.1 and Theorem 14.6, eq. (14.42)): the noisy `C'` reduces
to the noisy `C`, both with block-local faults reaching the environment blocks through their
environments only; a location is bad when Procedure 14.1 marks it and its faults are
malignant, and the malignant sets of a location are the minimal malignant sets of its exRec. -/
noncomputable def envLevelReduction (hlay : H.IsEnvLayout En) (hc : H.ECorrectBy En t) :
    LevelReduction (C'.noisyEnvAny blk' (H.envSys En)) (C.noisyEnvAny Λ.blk En) where
  bad F' := H.eBadMal En t F'
  malignant j := H.decSim.pre (H.eMinMal En t j)
  sim r := H.exists_envView hlay r _ _ fun _ hj => correctAt_of_notMem_eBadMal hc r hj
  exists_disjoint_witness F' := exists_disjoint_witness_eMinMal H En t F'

omit [Fintype Out] in
/-- **A measurement exRec is not truncated**: Procedure 14.1 cuts no link at a location with no
outgoing link. -/
theorem EMalAt.cut_eq_of_forall_prod_ne {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : H.EMalAt En t j cut S) (hj : ∀ k, Λ.W.prod k ≠ j) :
    cut = fun _ => false := by
  obtain ⟨F', r, rfl, -, -⟩ := h
  funext k
  simp [DagExRec.Wiring.cutBy, hj k]

omit [Fintype Out] in
/-- **A malignant set has at most `t` locations in a trailing EC gadget**: if the EC gadget of
a link leaving `j` is kept in the exRec of `j`, the consumer of the link is good, and its exRec
contains this EC gadget. In particular the faults of one EC gadget never make the exRec of its
producer malignant, and the family `eMinMal` is smaller than the family of the sets malignant
for the untruncated exRec. -/
theorem EMalAt.card_filter_ec_le {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : H.EMalAt En t j cut S) (k : Lk)
    (hk : Λ.W.prod k = j) :
    #(S.filter fun x => ∃ a, x = DagExRec.Site.ec k a) ≤ t := by
  classical
  obtain ⟨F', r, rfl, rfl, -⟩ := h
  set Bad := DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t
  set Φ := F'.map H.e
  by_cases hcut : Λ.W.cutBy Bad Φ j k = true
  · have hempty : ((Λ.W.faultsIn Φ j (Λ.W.cutBy Bad Φ j)).filter
        fun x => ∃ a, x = DagExRec.Site.ec k a) = ∅ := by
      refine filter_eq_empty_iff.mpr fun x hx ⟨a, ha⟩ => ?_
      subst ha
      rcases (Λ.W.inExRec_ec _ _ k a).mp (mem_filter.mp hx).2 with h1 | ⟨-, h2⟩
      · have := Λ.prod_lt_cons k
        rw [h1, hk] at this
        exact lt_irrefl _ this
      · rw [hcut] at h2
        exact Bool.noConfusion h2
    rw [hempty]
    exact Nat.zero_le _
  · have hgood : Λ.W.cons k ∉ Λ.W.badBy Bad Φ := fun hb =>
      hcut (Λ.W.cutBy_eq_true_iff.mpr ⟨hk, hb⟩)
    have hle : #(Λ.W.faultsIn Φ (Λ.W.cons k) (Λ.W.cutBy Bad Φ (Λ.W.cons k))) ≤ t :=
      Nat.le_of_lt_succ (Nat.lt_of_not_le (Λ.W.mem_badBy_iff.not.mp hgood))
    refine (card_le_card fun x hx => ?_).trans hle
    obtain ⟨hx, a, rfl⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨Λ.W.faultsIn_subset _ _ _ hx,
      (Λ.W.inExRec_ec _ _ k a).mpr (Or.inl rfl)⟩

/-- **Theorem 14.6 with an environment shared by the gadgets** (Gottesman, Theorem 14.6,
eq. (14.42), with the environment of Definition 14.1 shared by the locations that act on the
environment blocks `En` and not reached by the EC gadgets of the other blocks). Let `C'` be
compiled from `C` by gadgets that are fault tolerant for a code correcting `t` errors in the
frames of the level (`SegLevel.IsFTEFr`, Section 12.5.2), the blocks of `En` being environment
blocks (`SegLevel.IsEnvLayout`). Every adversarial stochastic noise `ν` on `C'`, with block-local
faults that reach the systems of the environment blocks through their environments only, is
simulated, with the same outcome distribution, by an adversarial stochastic noise on `C` in the
class with the same environment blocks, whose rate at a location `j` is the sum over the minimal
malignant sets of the exRec of `j` of the products of the rates of their locations. These sets
have more than `t` locations and lie in the exRec of `j`; they are the minimal sets malignant for
the exRec truncated in some way, and at a location with no outgoing link (a measurement) each is
malignant for the untruncated exRec.

**Book erratum:** with one environment for all the locations of `FT(C)`, EC gadgets included,
Lemma 14.5 fails, and so does this conclusion (see the module docstring). -/
theorem exists_reduced_noise_sharedFr (hft : H.IsFTEFr t En) (hlay : H.IsEnvLayout En)
    {I : Type*} [Fintype I] (ν : AdvNoise (C'.noisyEnvAny blk' (H.envSys En)) I) :
    ∃ ν' : AdvNoise (C.noisyEnvAny Λ.blk En) I, ν'.out = ν.out ∧
      (∀ j, ν'.rate j = ∑ T ∈ H.decSim.pre (H.eMinMal En t j), ∏ x ∈ T, ν.rate x) ∧
      (∀ j, ∀ U ∈ H.eMinMal En t j, t + 1 ≤ #U ∧ U ⊆ Λ.W.exRec j fun _ => false) ∧
      ∀ j, (∀ k, Λ.W.prod k ≠ j) → ∀ U ∈ H.eMinMal En t j,
        H.EMalAt En t j (fun _ => false) U := by
  have hc : H.ECorrectBy En t := H.eCorrectByFr hft hlay
  refine ⟨(H.envLevelReduction hlay hc).reduce ν, (H.envLevelReduction hlay hc).reduce_out ν,
    fun _ => rfl, fun j U hU => ⟨lt_card_of_mem_eMinMal hc hU, (mem_eMinMal.mp hU).1⟩,
    fun j hj U hU => ?_⟩
  obtain ⟨cut, h⟩ := (mem_eMinMal.mp hU).2.1
  exact h.cut_eq_of_forall_prod_ne H hj ▸ h

end SegLevel

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {En : Finset B} {t : ℕ} [Nonempty B']

omit [Fintype Out] in
/-- **Theorem 14.1 for a level with environment blocks and fragile locations** (Gottesman,
Theorem 14.1 with Definition 10.5 and Section 13.5): inside every realization that reaches the
environment blocks through their environments only, the exRec of a location is correct when it
has at most `t` faults and none of the fragile gadget locations is faulty. -/
theorem correctAt_env {frag : Fin (n + 2) → Finset Lg} (hft : H.IsFTEF t frag En)
    (hlay : H.IsEnvLayout En) {F' : Finset (Fin (n' + 2))}
    (r : C'.AnyEnvRealization blk' (H.envSys En) F') {j : Fin (n + 2)} (hj : j ∉ H.bad t F')
    (hfr : ∀ a ∈ frag j, ∀ x ∈ F', H.e x ≠ DagExRec.Site.gad (Lg := fun _ => Lg) j a) :
    (H.decSim.dec r.toAny (H.bad t F')).CorrectAt j :=
  H.correctAtF_env hft.isFTEFrF hlay r hj hfr

omit [Fintype Out] in
/-- **Theorem 14.1 for a level with environment blocks** (Gottesman, Theorem 14.1 with
Definition 10.5): inside every realization that reaches the environment blocks through their
environments only, the exRecs with at most `t` faults are correct. -/
theorem eCorrectBy (hft : H.IsFTE t En) (hlay : H.IsEnvLayout En) : H.ECorrectBy En t :=
  H.eCorrectByFr hft.isFTEFr hlay

/-- **Theorem 14.6 with an environment shared by the gadgets** (Gottesman, Theorem 14.6,
eq. (14.42)): `SegLevel.exists_reduced_noise_sharedFr` for the trivial frame, the gadgets being
fault tolerant in the sense of `SegLevel.IsFTE`. -/
theorem exists_reduced_noise_shared (hft : H.IsFTE t En) (hlay : H.IsEnvLayout En)
    {I : Type*} [Fintype I] (ν : AdvNoise (C'.noisyEnvAny blk' (H.envSys En)) I) :
    ∃ ν' : AdvNoise (C.noisyEnvAny Λ.blk En) I, ν'.out = ν.out ∧
      (∀ j, ν'.rate j = ∑ T ∈ H.decSim.pre (H.eMinMal En t j), ∏ x ∈ T, ν.rate x) ∧
      (∀ j, ∀ U ∈ H.eMinMal En t j, t + 1 ≤ #U ∧ U ⊆ Λ.W.exRec j fun _ => false) ∧
      ∀ j, (∀ k, Λ.W.prod k ≠ j) → ∀ U ∈ H.eMinMal En t j,
        H.EMalAt En t j (fun _ => false) U :=
  H.exists_reduced_noise_sharedFr hft.isFTEFr hlay ν

end SegLevel

end HilbertMB
