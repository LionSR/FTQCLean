/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Real

/-!
# Noise on a routed circuit is noise on the original circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): the `SWAP`s that move a qubit next to its partner are locations
like any other, and a fault in them counts as a fault of the gate they serve. The statement holds
for any choice of paths `Routes`.

A realization of the routed circuit `QSpec.rconv` with block-local faults seeing the selected gate
is a realization of the original circuit, the location `j` being the composite of its block, with
the same outcome distribution. The faults of the prefix are absorbed into the initial state of the
environment.

The class of noise: every qubit, ancillas of the paths included, has its own environment, as in
Definitions 10.2, 10.3 and Lemma 14.5; the ancillas of a path are those of the moved qubit, a
choice of the construction. The class contains the independent stochastic error model of
Definitions 10.2 and 10.3, every location a separate channel on its qubits. An environment attached
to a site and passed from one qubit to the next one placed there is outside the class, as it is
outside Definition 10.2: it would let a fault carry quantum information between blocks (compare
`FTQCLean.FT.ExRec.SharedEnvironment.HilbertSharedEnv`).

## Main definitions

* `QSpec.rReal`: the realization of the original circuit whose location `j` is the composite of
  its block, regrouped.

## Main statements

* `QSpec.idealCM_rblock`: the block of a location outside `rbad`, regrouped, is an ideal location
  of the original circuit.
* `QSpec.exists_real_rconv`, `QSpec.exists_advNoise_rconv`: realizations and adversarial noise of
  the routed circuit are realizations and noise of the original circuit; the rate of a location is
  at most the sum of the rates of its block.
* `QSpec.profileReduces_rconv`: the two rates; a location stands for at most `7 K + 1`
  locations, an injection for itself.
-/

open Finset
open scoped Kronecker Matrix ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip SteaneCh MemEC

variable {Q : Type} [Fintype Q] [DecidableEq Q] {R K : ℕ}

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

namespace QSpec

variable {n : ℕ} {Out : Type}

section Real

variable {A : QSpec Q n Out} {rt : Routes Q R K} {F' : Finset (Fin (A.rn rt + 2))}
  (rr : (A.rconv rt).circuit.ViewLocalRealization (A.rconv rt).blk Eb F')

/-- **The block of a location outside `rbad`, regrouped, is an ideal location** of the
instrument it serves. -/
theorem idealCM_rblock {j : Fin (n + 2)} (hj : j ∉ A.rbad rt F') (m : Q → F2) :
    IdealCM (A.circuit.gateK j m)
      ((lmap (rrest rr j)).comp (lmap (rfirst rr j (A.circuit.gate j m)))) fun p =>
        A.rcvt rt j (A.rt0 rt j) (rr.outc _ ((A.rconv rt).circuit.gate _
          (A.lmOf R j (A.circuit.gate j m))) p.1) := by
  by_cases hc : ∃ x y, A.kind j = .cx x y
  · obtain ⟨a, b, hab⟩ := hc
    exact idealCM_of_cx hab (A.valid j a b hab) m (KFam.IsTP.comp
      (isTP_lmap (isTP_rrest rr j)) (isTP_lmap (isTP_rfirst rr j _)))
      (exists_lreg_eq_cxQ rr hj hab _) _
  · have hrest : (lmap (rrest rr j)).IsEnvTP := by
      refine isEnvTP_lmap (KFam.isEnvTP_ofList fun F hF => ?_)
      obtain ⟨t, ht, -⟩ := List.mem_map.1 hF
      exact absurd (A.exists_cx_of_pos rt (pos_of_mem_tail_finRange ht)) hc
    have hk := A.rconv_kind_of_not_cx rt hc (A.rt0 rt j)
    have hι : Function.Injective fun q => ((q, none) : LQ Q R) :=
      fun _ _ h => congrArg Prod.fst h
    have h1 : IdealCM (A.circuit.gateK j m) (lmap (rfirst rr j (A.circuit.gate j m))) fun k =>
        A.rcvt rt j (A.rt0 rt j) (rr.outc _ ((A.rconv rt).circuit.gate _
          (A.lmOf R j (A.circuit.gate j m))) k) := by
      refine idealCM_lmap (G := A.circuit.gateK j m) (G' := (A.rconv rt).circuit.gateK
        (A.rEq rt ⟨j.succ, A.rt0 rt j⟩) (A.lmOf R j (A.circuit.gate j m)))
        (A.rcvt rt j (A.rt0 rt j)) (fromO hk) (fun o a => ?_)
        (fun o => ?_) (rr.ideal _ (rEq_notMem_of_notMem_rbad hj _) _)
      · rw [A.rcvt_of_not_cx rt hc _ o]
        exact toO_eq_iff hk o a
      · rw [A.rcvt_of_not_cx rt hc _ o]
        change ((A.rconv rt).kind _).op.gate _ o = _
        rw [toO_gate hι hk _ o]
        exact congrArg (fun g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ =>
          liftI (fun q => ((q, none) : LQ Q R)) (g (toO hk o))) (A.gate_lmOf R j m)
    exact IdealCM.isEnvTP_comp h1 hrest

/-- **The block of `j`, regrouped, acts on the qubits of `j` and their environments.** -/
theorem isBlockLocal_rblock (j : Fin (n + 2))
    (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ)
    (p : (rfirst rr j g).idx × (rrest rr j).idx) :
    IsBlockLocal (((lmap (rrest rr j)).comp (lmap (rfirst rr j g))).op p) (A.blk j) := by
  refine IsBlockLocal.mul (isBlockLocal_lreg (S := univ.filter fun x : LQ Q R => x.1 ∈ A.blk j)
    (KFam.isBlockLocal_ofList (fun F hF k => ?_) p.2) fun x hx => (mem_filter.1 hx).2)
    (isBlockLocal_lreg (rr.loc_local _ _ p.1) fun x hx =>
      A.fst_mem_blk_of_rpar rt (A.rpar_rEq_succ rt j _) hx)
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  exact (rr.loc_local _ 0 k).mono fun x hx =>
    mem_filter.2 ⟨mem_univ _, A.fst_mem_blk_of_rpar rt (A.rpar_rEq_succ rt j t) hx⟩

/-- **The realization of the original circuit from a realization of the routed circuit**:
the location `j` is its block, regrouped by data qubit; the environment of a data qubit is its
ancillas and the environments of its qubits, initially the effect of the prefix. -/
noncomputable def rReal : A.circuit.ViewLocalRealization A.blk (LEb R Eb) (A.rbad rt F') where
  env := renv rr
  env_psd := posSemidef_renv rr
  env_trace := trace_renv rr
  I j := rr.I (A.rEq rt ⟨j.succ, A.rt0 rt j⟩) × (rrest rr j).idx
  instFintypeI _ := inferInstance
  instDecEqI _ := Classical.decEq _
  op j g := ((lmap (rrest rr j)).comp (lmap (rfirst rr j g))).op
  outc j g p := A.rcvt rt j (A.rt0 rt j)
    (rr.outc _ ((A.rconv rt).circuit.gate _ (A.lmOf R j g)) p.1)
  tp j _ := KFam.IsTP.comp (isTP_lmap (isTP_rrest rr j)) (isTP_lmap (isTP_rfirst rr j _))
  ideal _ hj m := idealCM_rblock rr hj m
  loc_local j _ p := isBlockLocal_rblock rr j _ p

/-- **The prefix** acts on the initial branch of the memory by the composition of its
families. -/
theorem listComp_prefix (X : Matrix ((LQ Q R → F2) × (LQ Q R → Eb))
    ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ) :
    listComp (fun y => (rr.toViewRealization.loc y).step)
      ((List.finRange (A.rblockI rt 0).length).map fun t => A.rEq rt ⟨0, t⟩)
        (Pi.single 0 X) = Pi.single 0 ((rpre rr).app X) := by
  rw [listComp_map]
  refine (listComp_step_of_fixed rr.toViewRealization (fun t => A.rEq rt ⟨0, t⟩)
    (fun t => (A.rconv rt).circuit.gate (A.rEq rt ⟨0, t⟩) 0) _ (fun t _ => ?_) _).trans ?_
  · obtain ⟨q, l, hz⟩ := A.rconv_kind_zero rt t
    exact QK.fixed_of_prep_or_cx (Or.inl ⟨_, hz⟩)
  · funext m
    by_cases hm : m = 0
    · subst hm
      rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm]
      simp [KFam.app]

/-- **The block of `j`, pushed to the original circuit**, is the location `j` of `rReal`. -/
theorem fibreSum_listComp_block (j : Fin (n + 2))
    (ρ : (LQ Q R → F2) → Matrix ((LQ Q R → F2) × (LQ Q R → Eb))
      ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ) :
    fibreSum lres (fun m' => lreg (listComp (fun y => (rr.toViewRealization.loc y).step)
      ((List.finRange (A.rblockI rt j.succ).length).map fun t => A.rEq rt ⟨j.succ, t⟩)
        ρ m')) =
      ((rReal rr).toViewRealization.loc j).step (fibreSum lres fun m' => lreg (ρ m')) := by
  have hpos : 0 < (A.rblockI rt j.succ).length := length_rblock_pos rt (A.kind j)
  set y0 := A.rEq rt ⟨j.succ, A.rt0 rt j⟩ with hy0
  have hblock : listComp (fun y => (rr.toViewRealization.loc y).step)
      ((List.finRange (A.rblockI rt j.succ).length).map fun t => A.rEq rt ⟨j.succ, t⟩) ρ =
      fun m' => (rrest rr j).app ((rr.toViewRealization.loc y0).step ρ m') := by
    rw [listComp_map, finRange_eq_cons_tail hpos, listComp_cons, Function.comp_apply]
    exact listComp_step_of_fixed rr.toViewRealization _ _ _
      (fun t ht => A.fixed_rEq rt t (Or.inr (pos_of_mem_tail_finRange ht))) _
  have hg : ∀ m', (A.rconv rt).circuit.gate y0 m' = (A.rconv rt).circuit.gate y0
      (A.lmOf R j (A.circuit.gate j (lres m'))) := fun m' =>
    A.gate_rEq_congr rt _ (A.gate_lmOf R j (lres m')).symm
  have h0 : (fun m' => lreg ((rr.toViewRealization.loc y0).step ρ m')) =
      (CKFam.uni (rr.I y0) (fun m' p => lreg (rr.op y0 ((A.rconv rt).circuit.gate y0 m') p))
        fun m' p => (A.rconv rt).circuit.upd y0 m'
          (rr.outc y0 ((A.rconv rt).circuit.gate y0 m') p)).step fun m' => lreg (ρ m') :=
    (step_uni_lreg _ _ ρ).symm
  rw [hblock]
  simp only [lreg_app]
  rw [fibreSum_app, h0, fibreSum_step_uni lres
    (opD := fun m p => lreg (rr.op y0 ((A.rconv rt).circuit.gate y0
      (A.lmOf R j (A.circuit.gate j m))) p))
    (nxtD := fun m p => A.circuit.upd j m (A.rcvt rt j (A.rt0 rt j)
      (rr.outc y0 ((A.rconv rt).circuit.gate y0 (A.lmOf R j (A.circuit.gate j m))) p)))
    (fun m' => funext fun p => by rw [hg m']) fun m' p => by rw [A.lres_upd rt, hg m']]
  exact (step_uni_comp (lmap (rrest rr j)) _ _ _).symm

/-- **The final state of `rReal`** is that of the routed circuit, regrouped and summed over
the memories with the same data slots. -/
theorem fibreSum_state :
    fibreSum lres (fun m' => lreg (rr.toViewRealization.toRealization.state (A.rn rt + 2) m')) =
      (rReal rr).toViewRealization.toRealization.state (n + 2) := by
  have h1 : rr.toViewRealization.toRealization.state (A.rn rt + 2) =
      listComp (fun j : Fin (n + 2) => listComp (fun y => (rr.toViewRealization.loc y).step)
        ((List.finRange (A.rblockI rt j.succ).length).map fun t => A.rEq rt ⟨j.succ, t⟩))
          (List.finRange (n + 2)) (Pi.single 0 ((rpre rr).app
            ((A.rconv rt).circuit.inState ⊗ₖ rr.env))) := by
    unfold CMCircuit.Realization.state
    rw [CMCircuit.Realization.step_chain_eq, listComp_rconv, Function.comp_apply]
    exact congrArg _ (listComp_prefix rr _)
  have h2 : (rReal rr).toViewRealization.toRealization.state (n + 2) =
      listComp (fun j => ((rReal rr).toViewRealization.loc j).step) (List.finRange (n + 2))
        (Pi.single 0 (A.circuit.inState ⊗ₖ renv rr)) := by
    unfold CMCircuit.Realization.state
    rw [CMCircuit.Realization.step_chain_eq]
    rfl
  rw [h1, h2, ← lreg_rpre_app rr]
  refine (QSpec.listComp_intertwine (fun ρ => fibreSum lres fun m' => lreg (ρ m')) _ _ _
    (fun j _ ρ => fibreSum_listComp_block rr j ρ) _).trans ?_
  congr 1
  funext m
  simp only [fibreSum]
  by_cases hm : (0 : Q → F2) = m
  · subst hm
    rw [Finset.sum_eq_single_of_mem (s := univ.filter fun x : LQ Q R → F2 => lres x = 0) 0
      (mem_filter.2 ⟨mem_univ _, rfl⟩) fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero],
      Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (Ne.symm hm)]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have h : m' ≠ 0 := fun h => hm (by rw [← (mem_filter.1 hm').2, h]; rfl)
    rw [Pi.single_eq_of_ne h, map_zero]

/-- **`rReal` has the outcome distribution of the realization of the routed circuit.** -/
theorem out_rReal [DecidableEq Out] :
    (rReal rr).toViewRealization.out = rr.toViewRealization.out := by
  funext o
  change (rReal rr).toViewRealization.toRealization.out o =
    rr.toViewRealization.toRealization.out o
  unfold CMCircuit.Realization.out
  rw [← fibreSum_state rr]
  set S := rr.toViewRealization.toRealization.state (A.rn rt + 2)
  have key : ∀ m : Q → F2, ∑ x with A.read m x = o, ∑ ε,
      (fibreSum lres (fun m' => lreg (S m')) m (x, ε) (x, ε)).re =
      ∑ m' with lres m' = m, ∑ x with A.read (lres m') x = o, ∑ ε,
        (S m' ((lregEquiv Q R Eb).symm (x, ε)) ((lregEquiv Q R Eb).symm (x, ε))).re := by
    intro m
    simp only [fibreSum_apply_re, lreg_apply]
    rw [(Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [(mem_filter.1 hm').2]
  calc _ = ∑ m : Q → F2, ∑ m' with lres m' = m, ∑ x with A.read (lres m') x = o, ∑ ε,
        (S m' ((lregEquiv Q R Eb).symm (x, ε)) ((lregEquiv Q R Eb).symm (x, ε))).re :=
        Finset.sum_congr rfl fun m _ => key m
    _ = ∑ m', ∑ x with A.read (lres m') x = o, ∑ ε,
        (S m' ((lregEquiv Q R Eb).symm (x, ε)) ((lregEquiv Q R Eb).symm (x, ε))).re :=
        Finset.sum_fiberwise univ lres _
    _ = _ := Finset.sum_congr rfl fun m' _ =>
        sum_filter_lregEquiv (fun x => A.read (lres m') x = o) fun w => (S m' w w).re

end Real

variable [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
/-- **A realization of the routed circuit is a realization of the original circuit**
(Section 15.2.2 as a refinement of block-local noise): the location `j` is the composite of its
block, regrouped by `lregEquiv`; the environment of a block is `LEb R Eb`; its initial state is
the effect of the prefix on the ancillas in `|0⟩` and the initial environment. A location of the
original circuit is faulty only if a location of its block is (`rbad`); the faults of the prefix
are absorbed into the initial state. The class of noise is that of the module docstring. -/
theorem exists_real_rconv (A : QSpec Q n Out) (rt : Routes Q R K)
    {F' : Finset (Fin (A.rn rt + 2))}
    (r : (A.rconv rt).circuit.AnyViewRealization (A.rconv rt).blk F') :
    ∃ r0 : A.circuit.AnyViewRealization A.blk (A.rbad rt F'),
      r0.real.toViewRealization.out = r.real.toViewRealization.out :=
  ⟨⟨LEb R r.Eb, rReal r.real⟩, out_rReal r.real⟩

/-- **Adversarial noise on the routed circuit is adversarial noise on the original
circuit**: same outcome distribution, the rate of a location at most the sum of the rates of its
block. The preparations of the prefix cost nothing. -/
theorem exists_advNoise_rconv (A : QSpec Q n Out) (rt : Routes Q R K) {I : Type}
    [Fintype I]
    (ν : AdvNoise ((A.rconv rt).circuit.noisyViewAny (A.rconv rt).layout.blk) I) :
    ∃ ν₀ : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ ∑ y with A.rpar rt y = some L, ν.rate y := by
  let Rd : LevelReduction ((A.rconv rt).circuit.noisyViewAny (A.rconv rt).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) :=
    { bad := fun Φ => A.rbad rt Φ
      malignant := fun L => (univ.filter fun y => A.rpar rt y = some L).map
        ⟨fun y => {y}, singleton_injective⟩
      sim := fun r => A.exists_real_rconv rt r
      exists_disjoint_witness := fun Φ => by
        refine ⟨fun L => if h : ∃ y ∈ Φ, A.rpar rt y = some L then {h.choose} else ∅,
          fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
        · have h : ∃ y ∈ Φ, A.rpar rt y = some L := (mem_filter.1 hL).2
          simp only [h, ↓reduceDIte]
          exact ⟨mem_map.2 ⟨h.choose, mem_filter.2 ⟨mem_univ _, h.choose_spec.2⟩, rfl⟩,
            singleton_subset_iff.2 h.choose_spec.1⟩
        · have h : ∃ y ∈ Φ, A.rpar rt y = some L := (mem_filter.1 hL).2
          have h' : ∃ y ∈ Φ, A.rpar rt y = some L' := (mem_filter.1 hL').2
          simp only [h, h', ↓reduceDIte, disjoint_singleton]
          intro he
          exact hne (Option.some_injective _
            (h.choose_spec.2.symm.trans ((congrArg _ he).trans h'.choose_spec.2))) }
  refine ⟨Rd.reduce ν, Rd.reduce_out ν, fun L => le_of_eq ?_⟩
  rw [LevelReduction.reduce_rate]
  change ∑ S ∈ (univ.filter fun y => A.rpar rt y = some L).map _, ∏ l ∈ S, ν.rate l = _
  rw [sum_map]
  simp

/-- **The two rates after the routing**: noise with the rates `r` on the
routed circuit is noise on the original circuit with the rate `r true` at the injections and
`(7 K + 1) r false` at the other locations. -/
theorem profileReduces_rconv (A : QSpec Q n Out) (rt : Routes Q R K) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.rconv rt).circuit.noisyViewAny (A.rconv rt).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.rconv rt).injKind A.injKind r
      (fun b => if b then r true else (7 * K + 1 : ℕ) * r false) := by
  intro ν hν
  obtain ⟨ν₀, ho, hr0⟩ := A.exists_advNoise_rconv rt ν
  refine ⟨ν₀, ho, fun L => (hr0 L).trans ?_⟩
  have hk : ∀ y ∈ univ.filter fun y => A.rpar rt y = some L,
      (A.rconv rt).injKind y = A.injKind L := by
    intro y hy
    have hy' := (mem_filter.1 hy).2
    simp only [injKind, decide_eq_decide]
    refine ⟨fun h => ?_, A.isInj_of_rpar rt y hy'⟩
    obtain ⟨j, hj, hji, -⟩ := A.rpar_of_isInj rt y h
    rwa [Option.some_injective _ (hy'.symm.trans hj)]
  have h1 : ∑ y with A.rpar rt y = some L, ν.rate y ≤
      #(univ.filter fun y => A.rpar rt y = some L) * r (A.injKind L) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun y hy => (hν y).trans_eq (by rw [hk y hy])
  refine h1.trans ?_
  cases hL : A.injKind L
  · simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 (A.card_rpar_le rt L))
      (hr false)
  · have hc : #(univ.filter fun y => A.rpar rt y = some L) ≤ 1 := by
      refine Finset.card_le_one.2 fun y hy y' hy' => ?_
      have hy1 := (mem_filter.1 hy).2
      have hL' : (A.kind L).IsInj := by simpa [injKind] using hL
      obtain ⟨j, hj, -, huniq⟩ := A.rpar_of_isInj rt y (A.isInj_of_rpar rt y hy1 hL')
      obtain rfl := Option.some_injective _ (hy1.symm.trans hj)
      exact (huniq y' (mem_filter.1 hy').2).symm
    simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) (hr true)

end QSpec

end MemTower

end HilbertMB
