/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.DistillFactory

/-!
# Distillation inside the tower: universal fault tolerance without noiseless magic states

`FTQCLean.FT.Tower.Magic.InjectTower` injects the raw magic states at every level of the tower
(`MInj.jlevel`), and its threshold theorem leaves an error `37 |R| p` that is not suppressed with
the level: injection is not fault tolerant. This file feeds every magic qubit of a Clifford
circuit with feed-forward by a factory of `r` rounds of 15-to-1 distillation
(`FTQCLean.FT.Tower.Magic.DistillFactory`), runs the composite in the tower with injection, and
bounds the error by `|L| p_th (p / p_th) ^ (2 ^ n) + |R| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)`, which
is below any `ε > 0` for suitable `r` and `n` (Gottesman, Sections 13.4 and 14.7). The tower part
needs one hypothesis, the causal form of the level reduction (below).

## The composite

* `DistillTower.comp A M F`: the factories `F` of the magic qubits `M.ι r` of the consumer `A`
  (a copy per magic qubit, its output landing on `M.ι r`), then `A`. `DistillTower.compMagic`:
  its magic register, the leaves of the factories, each with an input wait.
* `DistillTower.comp_adaptLaw` (**factories feeding a consumer**): on an input with `|T⟩` on every
  good leaf, arbitrary (possibly entangled) states on the bad leaves, and `|0⟩` on the other qubits
  of the consumer, if no factory has a malignant set of bad leaves, the composite has exactly the
  outcome distribution of `A` on perfect magic states `|T⟩` (`A.adaptLaw (embed M.ι sigmaT)`). The
  proof is branch by branch: the factories put `|T⟩` on the magic qubits in a product with their
  own qubits (`DistillTower.prod_form`), the consumer acts on its qubits only
  (`DistillTower.norm_branch`), and the weights of the factory branches sum to one by the
  normalization of both adaptive Born laws.
* `DistillTower.comp_ideal`: the ideal outcome distribution of the composite is that of `A` on
  perfect magic states.

## Why the faults must be causal

The realizations of the noisy levels of `MTower`/`MInj` (`MTower.anoisyI`) carry Pauli faults
`G κ` that may depend on the **whole** logical record `κ`, future outcomes included. Such faults
defeat any measurement-based distillation at the level `0`: a single faulty input wait (rate
`O(p)`) carrying `Z` on one magic input of a gadget makes the syndrome `s ≠ 0` deterministic,
and choosing the fault on the record (`Z` exactly when `s` and the consumer's outcome are in a
prescribed relation) reweights the consumer's outcomes by `O(1)` while keeping a normalized law.
So the level-`0` information kept by `MInj.jReduction` cannot prove an error below `O(p)` per
magic state. Physical faults are fixed in advance, and the faults the level reduction produces
are, physically, determined by the faults and gates of the extended rectangle of each location,
whose gates depend only on earlier records: they are **causal** (`DistillTower.CausalG`: the
fault of a location depends only on the records of locations of smaller rank than its owner). The
existing level reduction (`MInj.jReduction`, through `STower.exists_run_inv`) produces its faults
by choice, record by record, and does not record this causality.

* `DistillTower.cnoisy`: the noisy level with causal realizations.
* `DistillTower.CausalSim lv` (the hypothesis here, proved at every level in
  `FTQCLean.FT.Tower.Clifford.CausalTower` as `CTower.causalSim`): the simulation of
  `MInj.jReduction` holds with causal faults on both sides (same bad locations).
  `DistillTower.CausalTower M σ n`: it holds at every level below `n`; it is empty for `n = 0`
  (`DistillTower.causalTower_zero`).
* `DistillTower.cReduction`, `DistillTower.credTo`, `DistillTower.rate_credTo`: the causal level
  reduction and its rates, as in `MInj`.

At the level `0` causal faults on the input waits (minimal rank) do not depend on the record:
they are Pauli errors on the raw magic states (`DistillTower.lawG0_waits`,
`DistillTower.waits_props`), which the factories tolerate (`DistillTower.level0_good`).

## Main statements

* `DistillTower.statDist_le_of_good`: the outcome distribution is within the weight of a family of
  malignant sets of the ideal one, if realizations without a malignant set are ideal.
* `DistillTower.distill_statDist_le_of_causal`, `DistillTower.distill_statDist_le`
  (**Theorem 14.7 / 10.4 with magic states distilled inside the tower, under causal level
  reduction**): for `p ≤ p_th / 2`, `p_th = 1 / 327645`, the physical outcome distribution of the
  level `n` of the composite with `r`-round factories is within
  `|L| p_th (p / p_th) ^ (2 ^ n) + |R| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of the outcome
  distribution of `A` on perfect magic states.
* `DistillTower.distill_statDist_le_zero`: the case `n = 0`, unconditional.
* `DistillTower.exists_depth_level`: for `p < p_th / 2` every accuracy `ε > 0` is reached by some
  `r` and `n`.
* `DistillTower.tInj_distilled_statDist_le`, `DistillTower.tInj_distilled_statDist_le_zero`
  (concrete instance): the `T` gate by injection (`MTower.tInj`) with its magic state distilled
  by `r` rounds inside the tower is within `|L| p_th (p / p_th) ^ (2 ^ n) +
  105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of `((2 + √2) / 4, (2 - √2) / 4)`
  (`DistillTower.embed_tMag`: `|0⟩ ⊗ |T⟩` is the input `MTower.rhoA`).

## What remains

* The causal level reduction (`CausalSim`) is a hypothesis in this file; it is proved for every
  level in `FTQCLean.FT.Tower.Clifford.CausalTower` (`CTower.causalSim`), which restates the main
  theorems here without it (`CTower.distill_statDist_le`, `CTower.distill_lt`).
* The faults inside the factories are union-bounded at the level `0` (rate `p_th (p/p_th)^(2^n)`
  each); the factories tolerate faults at their leaves only.
* Pauli faults only; CP faults are not covered.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2–13.4 (injection, Protocol 13.4, distillation), 14.4 (Theorem 14.6),
14.7 (Theorem 14.7) and Theorem 10.4.
-/

open Matrix Finset

open scoped ComplexOrder

namespace DistillTower

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation DistillCircuit

/-! ### The Born rule on a pure input, branch by branch -/

section Pure

variable {Out : Type}

/-- **The Born rule with feed-forward on a pure input, branch by branch**: summed over the
records with a readout `ro`, the record distributions with the gates chosen on the record are
the squared norms of the branch vectors, the gates chosen on the record of the branch. -/
theorem sum_recDistI_pure {Out' : Type} [DecidableEq Out'] (C : STower.Circuit Out)
    (h p : (C.L → Bool) → C.L → Bool) (ro : (C.L → Bool) → Out') (F : C.L → Fault)
    (ψ : (C.Q → F2) → ℂ) (x : Out') :
    ∑ κ, (if ro κ = x then recDistI (reflag C (h κ) (p κ) fun r => r)
        (vecMulVec ψ (star ψ)) F κ else 0) =
      ∑ m, if ro (qrec C.basis F C.prog m) = x then
        ∑ τ, ‖(skprod C.basis (h (qrec C.basis F C.prog m)) (p (qrec C.basis F C.prog m))
          C.dg F C.prog m *ᵥ ψ) τ‖ ^ 2 else 0 := by
  have e : ∀ κ, recDistI (reflag C (h κ) (p κ) fun r => r) (vecMulVec ψ (star ψ)) F κ =
      ∑ m, if qrec C.basis F C.prog m = κ then (trace (skprod C.basis (h κ) (p κ) C.dg F C.prog m *
        vecMulVec ψ (star ψ) * (skprod C.basis (h κ) (p κ) C.dg F C.prog m)ᴴ)).re else 0 :=
    fun κ => rfl
  simp only [e]
  rw [MagicRealize.sum_record_swap ro (fun m => qrec C.basis F C.prog m)
    (fun κ m => (trace (skprod C.basis (h κ) (p κ) C.dg F C.prog m * vecMulVec ψ (star ψ) *
      (skprod C.basis (h κ) (p κ) C.dg F C.prog m)ᴴ)).re) x]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.re_trace_mul_vecMulVec_mul_conjTranspose]

theorem adaptLaw_eq_sum (A : FCircuit Out) [DecidableEq Out]
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (x : Out) :
    A.adaptLaw ρ x = ∑ κ, if A.C.readout κ = x then
      recDistI (reflag A.C (A.had κ) (A.ph κ) fun r => r) ρ 0 κ else 0 := rfl

/-- **The adaptive Born law on a pure input, branch by branch.** -/
theorem adaptLaw_pure (A : FCircuit Out) [DecidableEq Out] (ψ : (A.C.Q → F2) → ℂ) (x : Out) :
    A.adaptLaw (vecMulVec ψ (star ψ)) x =
      ∑ m, if A.C.readout (qrec A.C.basis 0 A.C.prog m) = x then
        ∑ τ, ‖(skprod A.C.basis (A.had (qrec A.C.basis 0 A.C.prog m))
          (A.ph (qrec A.C.basis 0 A.C.prog m)) A.C.dg 0 A.C.prog m *ᵥ ψ) τ‖ ^ 2 else 0 := by
  rw [adaptLaw_eq_sum]
  exact sum_recDistI_pure A.C A.had A.ph A.C.readout 0 ψ x

/-- **The adaptive Born law is normalized** on a density matrix. -/
theorem sum_adaptLaw (A : FCircuit Out) [Fintype Out] [DecidableEq Out]
    {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) :
    ∑ x, A.adaptLaw ρ x = 1 := by
  unfold FCircuit.adaptLaw
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have := sum_adaptive_recDistI A.C (had := A.had) (ph := A.ph) ρ 0 A.rk A.causal A.C.readout
  rw [this, hρ.trace_eq, Complex.one_re]

end Pure

/-! ### Factories feeding a circuit that consumes magic states -/

section Comp

variable {Out Rm : Type} (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

/-- The factory of the magic qubit `r` inside the composite: its output is the magic qubit
`M.ι r` of the consumer, its other qubits are its own. -/
def gr (r : Rm) (q : F.Q) : A.C.Q ⊕ (Rm × F.Q) :=
  if q = F.out then .inl (M.ι r) else .inr (r, q)

theorem gr_injective (r : Rm) : Function.Injective (gr A M F r) := by
  intro q q' h
  unfold gr at h
  by_cases hq : q = F.out <;> by_cases hq' : q' = F.out
  · rw [hq, hq']
  · simp [hq, hq'] at h
  · simp [hq, hq'] at h
  · simp only [hq, hq', ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
    exact h

theorem gr_eq_imp {r r' : Rm} {q q' : F.Q} (h : gr A M F r q = gr A M F r' q') : r = r' := by
  unfold gr at h
  split_ifs at h <;> first | exact M.inj (Sum.inl_injective h) |
    exact (Prod.mk.inj (Sum.inr_injective h)).1

theorem gr_ne_inl {r : Rm} {q : F.Q} {q' : A.C.Q} (hq' : ∀ r, M.ι r ≠ q') :
    gr A M F r q ≠ .inl q' := by
  unfold gr
  split_ifs
  · exact fun h => hq' r (Sum.inl_injective h)
  · simp

theorem gr_out (r : Rm) : gr A M F r F.out = .inl (M.ι r) := by simp [gr]

variable [Fintype Rm]

/-- An enumeration of the magic qubits. -/
noncomputable def eR : Rm ≃ Fin (Fintype.card Rm) := Fintype.equivFin Rm

/-- The block of the factory of the magic qubit `eR.symm k`. -/
noncomputable def facBlk (k : Fin (Fintype.card Rm)) :
    List (((Rm × F.L) ⊕ A.C.L) × Op (A.C.Q ⊕ (Rm × F.Q))) :=
  F.prog.map fun x => (.inl ((eR (Rm := Rm)).symm k, x.1),
    x.2.map (gr A M F ((eR (Rm := Rm)).symm k)) (gr_injective A M F _))

/-- The block of the consumer. -/
def consBlk : List (((Rm × F.L) ⊕ A.C.L) × Op (A.C.Q ⊕ (Rm × F.Q))) :=
  A.C.prog.map fun x => (.inr x.1, x.2.map Sum.inl Sum.inl_injective)

/-- **The program of the composite**: the factories one after the other, then the consumer. -/
noncomputable def compProg : List (((Rm × F.L) ⊕ A.C.L) × Op (A.C.Q ⊕ (Rm × F.Q))) :=
  (List.finRange (Fintype.card Rm)).flatMap (facBlk A M F) ++ consBlk (Rm := Rm) A F

variable {A M F} in
/-- Every location of the composed program is one of a factory or one of the consumer. -/
theorem mem_compProg {x : ((Rm × F.L) ⊕ A.C.L) × Op (A.C.Q ⊕ (Rm × F.Q))}
    (hx : x ∈ compProg A M F) :
    (∃ r, ∃ e ∈ F.prog, x = (.inl (r, e.1), e.2.map (gr A M F r) (gr_injective A M F r))) ∨
      ∃ e ∈ A.C.prog, x = (.inr e.1, e.2.map Sum.inl Sum.inl_injective) := by
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨k, -, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact Or.inl ⟨_, e, he, rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact Or.inr ⟨e, he, rfl⟩

theorem mem_facBlk {r : Rm} {l : F.L} {op : Op F.Q} (h : (l, op) ∈ F.prog) :
    ((Sum.inl (r, l) : (Rm × F.L) ⊕ A.C.L), op.map (gr A M F r) (gr_injective A M F r)) ∈
      compProg A M F :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨eR r, List.mem_finRange _, by
    rw [facBlk]
    refine List.mem_map.mpr ⟨(l, op), h, ?_⟩
    simp⟩)

theorem mem_facBlk' {r : Rm} {l : F.L} {op : Op F.Q} (h : (l, op) ∈ F.prog) :
    ((Sum.inl (r, l) : (Rm × F.L) ⊕ A.C.L), op.map (gr A M F r) (gr_injective A M F r)) ∈
      (List.finRange (Fintype.card Rm)).flatMap (facBlk A M F) :=
  List.mem_flatMap.mpr ⟨eR r, List.mem_finRange _, by
    rw [facBlk]
    refine List.mem_map.mpr ⟨(l, op), h, ?_⟩
    simp⟩

theorem mem_consBlk {l : A.C.L} {op : Op A.C.Q} (h : (l, op) ∈ A.C.prog) :
    ((Sum.inr l : (Rm × F.L) ⊕ A.C.L), op.map Sum.inl Sum.inl_injective) ∈ compProg A M F :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(l, op), h, rfl⟩)

theorem compProg_nodup : ((compProg A M F).map Prod.fst).Nodup := by
  rw [compProg, List.map_append, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · rw [facBlk, List.map_map]
      have : (Prod.fst ∘ fun x : F.L × Op F.Q => ((Sum.inl ((eR (Rm := Rm)).symm k, x.1) :
          (Rm × F.L) ⊕ A.C.L), x.2.map (gr A M F ((eR (Rm := Rm)).symm k))
            (gr_injective A M F _))) =
          (fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) : (Rm × F.L) ⊕ A.C.L)) ∘ Prod.fst :=
        rfl
      rw [this, ← List.map_map]
      exact F.nodup.map fun a b h => (Prod.mk.inj (Sum.inl_injective h)).2
    · refine (List.nodup_finRange _).imp fun {k k'} hne => ?_
      intro x hx hx'
      simp only [facBlk, List.map_map, List.mem_map, Function.comp_apply] at hx hx'
      obtain ⟨y, -, rfl⟩ := hx
      obtain ⟨y', -, he⟩ := hx'
      exact hne ((eR (Rm := Rm)).symm.injective (Prod.mk.inj (Sum.inl_injective he)).1.symm)
  · rw [consBlk, List.map_map]
    have : (Prod.fst ∘ fun x : A.C.L × Op A.C.Q => ((Sum.inr x.1 : (Rm × F.L) ⊕ A.C.L),
        (x.2.map Sum.inl Sum.inl_injective : Op (A.C.Q ⊕ (Rm × F.Q))))) =
        Sum.inr ∘ Prod.fst := rfl
    rw [this, ← List.map_map]
    exact A.C.nodup.map Sum.inr_injective
  · intro a ha b hb
    simp only [List.mem_map, List.mem_flatMap, facBlk, consBlk] at ha hb
    obtain ⟨_, ⟨_, _, ⟨y, _, rfl⟩⟩, rfl⟩ := ha
    obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hb
    simp

theorem compProg_complete (l : (Rm × F.L) ⊕ A.C.L) : l ∈ (compProg A M F).map Prod.fst := by
  rcases l with ⟨r, l⟩ | l
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (F.complete l)
    exact List.mem_map.mpr ⟨_, mem_facBlk A M F hx, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (A.C.complete l)
    exact List.mem_map.mpr ⟨_, mem_consBlk A M F hx, rfl⟩

/-- The ranks of the composite. -/
noncomputable def compRk : (Rm × F.L) ⊕ A.C.L → ℕ :=
  Sum.elim (fun rl => ((eR (Rm := Rm)) rl.1).val * F.D + F.rk rl.2)
    fun l => Fintype.card Rm * F.D + A.rk l

theorem compProg_sorted :
    (compProg A M F).Pairwise fun x y => compRk A F x.1 ≤ compRk A F y.1 := by
  rw [compProg, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine pairwise_flatMap_blocks _ (facBlk A M F) (fun x => compRk A F x.1) (fun k => k.val)
      F.D (List.pairwise_lt_finRange _) (fun k _ => ?_) (fun k _ x hx => ?_)
    · rw [facBlk, List.pairwise_map]
      refine F.sorted.imp fun h => ?_
      simp only [compRk, Sum.elim_inl]
      omega
    · simp only [facBlk, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      have := F.rk_lt y.1
      simp only [compRk, Sum.elim_inl, Equiv.apply_symm_apply]
      constructor
      · omega
      · rw [Nat.succ_mul]
        omega
  · rw [consBlk, List.pairwise_map]
    refine A.causal.sorted.imp fun h => ?_
    simp only [compRk, Sum.elim_inr]
    omega
  · intro a ha b hb
    simp only [List.mem_map, List.mem_flatMap, facBlk, consBlk] at ha hb
    obtain ⟨k, -, y, -, rfl⟩ := ha
    obtain ⟨z, -, rfl⟩ := hb
    have h1 := F.rk_lt y.1
    have h2 : k.val + 1 ≤ Fintype.card Rm := k.isLt
    have h3 : (k.val + 1) * F.D ≤ Fintype.card Rm * F.D := Nat.mul_le_mul_right _ h2
    simp only [compRk, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
    nlinarith

variable [DecidableEq Rm]

/-- **The composite circuit**: the factories, then the consumer. -/
noncomputable abbrev compC : STower.Circuit Out where
  Q := A.C.Q ⊕ (Rm × F.Q)
  L := (Rm × F.L) ⊕ A.C.L
  prog := compProg A M F
  nodup := compProg_nodup A M F
  complete := compProg_complete A M F
  basis := Sum.elim (fun _ => false) A.C.basis
  readout r := A.C.readout (r ∘ Sum.inr)
  had := Sum.elim (fun rl => F.had rl.2) A.C.had
  ph := Sum.elim (fun rl => F.ph 0 rl.2) A.C.ph
  dg := Sum.elim (fun rl => F.dg rl.2) A.C.dg

/-- The Hadamard flags of the composite on a record. -/
def compHad (κ : (Rm × F.L) ⊕ A.C.L → Bool) : (Rm × F.L) ⊕ A.C.L → Bool :=
  Sum.elim (fun rl => F.had rl.2) (A.had (κ ∘ Sum.inr))

/-- The phase flags of the composite on a record: every factory and the consumer read their own
records. -/
def compPh (κ : (Rm × F.L) ⊕ A.C.L → Bool) : (Rm × F.L) ⊕ A.C.L → Bool :=
  Sum.elim (fun rl => F.ph (fun l => κ (.inl (rl.1, l))) rl.2) (A.ph (κ ∘ Sum.inr))

/-- **The composite as a circuit with causal feed-forward.** -/
noncomputable abbrev comp : FCircuit Out where
  C := compC A M F
  had := compHad A F
  ph := compPh A F
  rk := compRk A F
  causal :=
    { sorted := compProg_sorted A M F
      flags := fun κ κ' s h => by
        rcases s with ⟨r, l⟩ | l
        · refine ⟨rfl, F.flags _ _ l fun j hj => h (.inl (r, j)) ?_⟩
          simp only [compRk, Sum.elim_inl]
          omega
        · exact A.causal.flags (κ ∘ Sum.inr) (κ' ∘ Sum.inr) l fun j hj =>
            h (.inr j) (by simp only [compRk, Sum.elim_inr]; omega) }

/-- The leaves of the composite. -/
def leafQ (y : Rm × F.Lv) : A.C.Q ⊕ (Rm × F.Q) := gr A M F y.1 (F.leaf y.2)

omit [Fintype Rm] [DecidableEq Rm] in
theorem leafQ_injective : Function.Injective (leafQ A M F) := by
  rintro ⟨r, x⟩ ⟨r', x'⟩ h
  have hr := gr_eq_imp A M F h
  subst hr
  exact Prod.ext rfl (F.leaf_inj (gr_injective A M F r h))

end Comp

section CompLaw

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm) (F : Fac)

omit [DecidableEq Rm] in
theorem comp_pf (κ : (Rm × F.L) ⊕ A.C.L → Bool) :
    PrepFirstH (fun l => compHad A F κ l || compPh A F κ l) (Set.range (leafQ A M F))
      (compProg A M F) := by
  rw [compProg]
  refine PrepFirstH.append (prepFirstH_flatMap _ _ _ fun k _ => ?_) ?_
  · have e : facBlk A M F k = (F.prog.map fun x => (x.1, x.2.map (gr A M F
        ((eR (Rm := Rm)).symm k)) (gr_injective A M F _))).map
          fun x => ((Sum.inl ((eR (Rm := Rm)).symm k, x.1) : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [facBlk, List.map_map, Function.comp_def]
    rw [e]
    refine MInj.prepFirstH_map (fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) :
      (Rm × F.L) ⊕ A.C.L)) _ ?_
    refine (prepFirstH_mapQ (gr_injective A M F _) _
      (F.pf fun l => κ (.inl ((eR (Rm := Rm)).symm k, l)))).mono ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨((eR (Rm := Rm)).symm k, x), rfl⟩
  · have e : consBlk (Rm := Rm) A F = (A.C.prog.map fun x => (x.1, x.2.map Sum.inl
        Sum.inl_injective)).map fun x => ((Sum.inr x.1 : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [consBlk, List.map_map, Function.comp_def]
    rw [e]
    refine MInj.prepFirstH_map Sum.inr _ ?_
    refine (prepFirstH_mapQ Sum.inl_injective _ (M.pf (κ ∘ Sum.inr))).mono ?_
    rintro _ ⟨q, ⟨r, rfl⟩, rfl⟩
    rw [← gr_out A M F r]
    rcases F.out_mem with ⟨x, hx⟩ | ⟨l, hl⟩
    · exact Or.inl ⟨(r, x), by rw [leafQ, hx]⟩
    · exact Or.inr ⟨.inl (r, l), mem_facBlk' A M F hl⟩

/-- **The magic register of the composite**: its leaves, each with an input wait. -/
noncomputable def compMagic : MInj.MagicIn (MInj.withWaits (comp A M F) (leafQ A M F))
    (Rm × F.Lv) :=
  MInj.MagicIn.ofWaits (comp A M F) (leafQ_injective A M F) (comp_pf A M F)

theorem compRec_inl (m : (Rm × F.L) ⊕ A.C.L → Bool) (r : Rm) (l : F.L) :
    qrec (compC A M F).basis 0 (compProg A M F) m (.inl (r, l)) =
      qrec (fun _ => false) 0 F.prog (fun l => m (.inl (r, l))) l := by
  rw [qrec_zero _ _ (compProg_nodup A M F), qrec_zero _ _ F.nodup]
  have : (∃ op, ((Sum.inl (r, l) : (Rm × F.L) ⊕ A.C.L), op) ∈ compProg A M F ∧
      isMeas op = true) ↔ ∃ op, (l, op) ∈ F.prog ∧ isMeas op = true := by
    constructor
    · rintro ⟨op, hop, hm⟩
      rw [compProg, List.mem_append] at hop
      rcases hop with hop | hop
      · simp only [List.mem_flatMap, facBlk, List.mem_map] at hop
        obtain ⟨k, -, y, hy, he⟩ := hop
        simp only [Prod.mk.injEq, Sum.inl.injEq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        exact ⟨y.2, hy, by rwa [HTower.isMeas_map] at hm⟩
      · simp [consBlk] at hop
    · rintro ⟨op, hop, hm⟩
      exact ⟨_, mem_facBlk A M F hop, by rwa [HTower.isMeas_map]⟩
  by_cases h : ∃ op, (l, op) ∈ F.prog ∧ isMeas op = true
  · rw [ite_eq_left ((any_meas_iff _ _).mpr (this.mpr h)), ite_eq_left ((any_meas_iff _ _).mpr h)]
  · rw [ite_eq_right fun h' => h (this.mp ((any_meas_iff _ _).mp h')),
      ite_eq_right fun h' => h ((any_meas_iff _ _).mp h')]

theorem compRec_inr (m : (Rm × F.L) ⊕ A.C.L → Bool) (l : A.C.L) :
    qrec (compC A M F).basis 0 (compProg A M F) m (.inr l) =
      qrec A.C.basis 0 A.C.prog (m ∘ Sum.inr) l := by
  rw [qrec_zero _ _ (compProg_nodup A M F), qrec_zero _ _ A.C.nodup]
  have : (∃ op, ((Sum.inr l : (Rm × F.L) ⊕ A.C.L), op) ∈ compProg A M F ∧
      isMeas op = true) ↔ ∃ op, (l, op) ∈ A.C.prog ∧ isMeas op = true := by
    constructor
    · rintro ⟨op, hop, hm⟩
      rw [compProg, List.mem_append] at hop
      rcases hop with hop | hop
      · simp [facBlk] at hop
      · simp only [consBlk, List.mem_map, Prod.mk.injEq, Sum.inr.injEq] at hop
        obtain ⟨y, hy, rfl, rfl⟩ := hop
        exact ⟨y.2, hy, by rwa [HTower.isMeas_map] at hm⟩
    · rintro ⟨op, hop, hm⟩
      exact ⟨_, mem_consBlk A M F hop, by rwa [HTower.isMeas_map]⟩
  by_cases h : ∃ op, (l, op) ∈ A.C.prog ∧ isMeas op = true
  · rw [ite_eq_left ((any_meas_iff _ _).mpr (this.mpr h)), ite_eq_left ((any_meas_iff _ _).mpr h)]
    rfl
  · rw [ite_eq_right fun h' => h (this.mp ((any_meas_iff _ _).mp h')),
      ite_eq_right fun h' => h ((any_meas_iff _ _).mp h')]

/-- The state after the factories on the branch `mf`. -/
noncomputable def facState (mf : Rm × F.L → Bool) (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ :=
  (List.finRange (Fintype.card Rm)).foldl (fun v k =>
    liftM (gr A M F ((eR (Rm := Rm)).symm k))
      (F.kraus fun l => mf ((eR (Rm := Rm)).symm k, l)) *ᵥ v) ψ

/-- The Kraus operator of the consumer on its branch. -/
noncomputable def consK (mc : A.C.L → Bool) : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ :=
  skprod A.C.basis (A.had (qrec A.C.basis 0 A.C.prog mc)) (A.ph (qrec A.C.basis 0 A.C.prog mc))
    A.C.dg 0 A.C.prog mc

/-- **The branch of the composite**: the factories, then the consumer on its own qubits. -/
theorem comp_branch (m : (Rm × F.L) ⊕ A.C.L → Bool) (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) :
    skprod (compC A M F).basis (compHad A F (qrec (compC A M F).basis 0 (compProg A M F) m))
      (compPh A F (qrec (compC A M F).basis 0 (compProg A M F) m)) (compC A M F).dg 0
      (compProg A M F) m *ᵥ ψ =
    liftM Sum.inl (consK A (m ∘ Sum.inr)) *ᵥ facState A M F (fun rl => m (.inl rl)) ψ := by
  set R := qrec (compC A M F).basis 0 (compProg A M F) m with hR
  have hblk : ∀ k, skprod (compC A M F).basis (compHad A F R) (compPh A F R) (compC A M F).dg 0
      (facBlk A M F k) m = liftM (gr A M F ((eR (Rm := Rm)).symm k))
        (F.kraus fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
    intro k
    have e : facBlk A M F k = (F.prog.map fun x => (x.1, x.2.map (gr A M F
        ((eR (Rm := Rm)).symm k)) (gr_injective A M F _))).map
          fun x => ((Sum.inl ((eR (Rm := Rm)).symm k, x.1) : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [facBlk, List.map_map, Function.comp_def]
    have e1 : (compPh A F R ∘ fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) :
        (Rm × F.L) ⊕ A.C.L)) = F.ph (qrec (fun _ => false) 0 F.prog
          fun l => m (.inl ((eR (Rm := Rm)).symm k, l))) := by
      funext l
      simp only [Function.comp_apply, compPh, Sum.elim_inl]
      refine congrArg (F.ph · l) ?_
      funext l'
      rw [hR, compRec_inl]
    rw [e, skprod_mapL (fun l => (Sum.inl ((eR (Rm := Rm)).symm k, l) : (Rm × F.L) ⊕ A.C.L)),
      e1, Fac.kraus, liftM_skprod (gr_injective A M F _)]
    rfl
  have hcons : skprod (compC A M F).basis (compHad A F R) (compPh A F R) (compC A M F).dg 0
      (consBlk (Rm := Rm) A F) m = liftM Sum.inl (consK A (m ∘ Sum.inr)) := by
    have e : consBlk (Rm := Rm) A F = (A.C.prog.map fun x => (x.1, x.2.map Sum.inl
        Sum.inl_injective)).map fun x => ((Sum.inr x.1 : (Rm × F.L) ⊕ A.C.L), x.2) := by
      simp [consBlk, List.map_map, Function.comp_def]
    have e1 : R ∘ Sum.inr = qrec A.C.basis 0 A.C.prog (m ∘ Sum.inr) := by
      funext l
      rw [Function.comp_apply, hR, compRec_inr]
    rw [e, skprod_mapL Sum.inr, consK, liftM_skprod Sum.inl_injective]
    simp only [compHad, compPh, Function.comp_def, Sum.elim_inr]
    rw [← Function.comp_def R Sum.inr, e1]
    rfl
  rw [compProg, skprod_append_mulVec, skprod_flatMap_mulVec, hcons, facState]
  simp only [hblk]

end CompLaw

/-! ### The composite reproduces the consumer on perfect magic states -/

section Ideal

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm)

/-- **The ideal magic register**: `|T⟩` on every magic qubit. -/
noncomputable def tT (u : Rm → F2) : ℂ := ∏ r, magicStateT (u r)

/-- The density matrix of the ideal magic register. -/
noncomputable def sigmaT : Matrix (Rm → F2) (Rm → F2) ℂ := vecMulVec (tT (Rm := Rm)) (star tT)

theorem sum_norm_magicStateT : ∑ a, ‖magicStateT a‖ ^ 2 = 1 := by
  have h := star_magicStateT_dotProduct
  simp only [dotProduct, Pi.star_apply] at h
  have : ((∑ a, ‖magicStateT a‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
  exact_mod_cast this

theorem sum_norm_tT : ∑ u, ‖tT (Rm := Rm) u‖ ^ 2 = 1 := by
  simp only [tT, norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Rm) (a : F2) => ‖magicStateT a‖ ^ 2)]
  simp [sum_norm_magicStateT]

theorem isDensity_sigmaT : IsDensity (sigmaT (Rm := Rm)) := MTower.isDensity_pure sum_norm_tT

/-- **`|T⟩` on the qubits `ι`, `|0⟩` elsewhere.** -/
noncomputable def phiT {Q : Type} [Fintype Q] [DecidableEq Q] (ι : Rm → Q) (u : Q → F2) : ℂ :=
  if ∀ q, (∀ r, ι r ≠ q) → u q = 0 then ∏ r, magicStateT (u (ι r)) else 0

theorem isoM_mulVec_tT {Q : Type} [Fintype Q] [DecidableEq Q] {ι : Rm → Q}
    (hι : Function.Injective ι) : MInj.isoM ι *ᵥ tT = phiT ι := by
  funext u
  simp only [mulVec, dotProduct, MInj.isoM, ite_mul, one_mul, zero_mul]
  by_cases h : ∀ q, (∀ r, ι r ≠ q) → u q = 0
  · have hu : u = MInj.ext ι (u ∘ ι) := by
      funext q
      by_cases hq : q ∈ Set.range ι
      · obtain ⟨r, rfl⟩ := hq
        exact (congrFun (MInj.ext_comp hι (u ∘ ι)) r).symm
      · rw [MInj.ext_off _ hq]
        exact h q fun r e => hq ⟨r, e⟩
    rw [Finset.sum_eq_single (u ∘ ι)]
    · rw [ite_eq_left hu, phiT, ite_eq_left h]
      rfl
    · intro t _ ht
      refine ite_eq_right fun he => ht ?_
      rw [he, MInj.ext_comp hι]
    · simp
  · rw [phiT, ite_eq_right h]
    refine Finset.sum_eq_zero fun t _ => ite_eq_right fun he => h fun q hq => ?_
    rw [he, MInj.ext_off _ fun ⟨r, e⟩ => hq r e]

theorem embed_sigmaT {Q : Type} [Fintype Q] [DecidableEq Q] {ι : Rm → Q}
    (hι : Function.Injective ι) :
    MInj.embed ι sigmaT = vecMulVec (phiT ι) (star (phiT ι)) := by
  rw [MInj.embed, sigmaT, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    isoM_mulVec_tT hι]

omit [DecidableEq Rm] in
/-- **The output of the factories in product form**: `|T⟩` on the magic qubits, `|0⟩` on the
other qubits of the consumer, in a product with the qubits of the factories. -/
theorem prod_form {Z : Type} [DecidableEq Z] (w : (A.C.Q ⊕ Z → F2) → ℂ)
    (hT : ∀ r, FacT w (.inl (M.ι r))) (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w (.inl q))
    (τ : A.C.Q ⊕ Z → F2) :
    w τ * ∏ _r : Rm, magicStateT 0 =
      phiT M.ι (τ ∘ Sum.inl) * w (Sum.elim (0 : A.C.Q → F2) (τ ∘ Sum.inr)) := by
  by_cases h : ∀ q, (∀ r, M.ι r ≠ q) → τ (.inl q) = 0
  · have hS := facT_prod ((Finset.univ : Finset Rm).image fun r => (Sum.inl (M.ι r) : A.C.Q ⊕ Z))
      (fun s hs => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hs
        exact hT r) τ
    have hinj : Function.Injective fun r => (Sum.inl (M.ι r) : A.C.Q ⊕ Z) :=
      fun a b e => M.inj (Sum.inl_injective e)
    rw [Finset.prod_image fun a _ b _ e => hinj e, Finset.prod_image fun a _ b _ e => hinj e]
      at hS
    have hr : Finset.piecewise ((Finset.univ : Finset Rm).image fun r =>
        (Sum.inl (M.ι r) : A.C.Q ⊕ Z)) 0 τ = Sum.elim (0 : A.C.Q → F2) (τ ∘ Sum.inr) := by
      funext s
      rcases s with q | z
      · by_cases hq : ∃ r, M.ι r = q
        · obtain ⟨r, rfl⟩ := hq
          simp [Finset.piecewise]
        · have hm : (Sum.inl q : A.C.Q ⊕ Z) ∉ (Finset.univ : Finset Rm).image
              fun r => (Sum.inl (M.ι r) : A.C.Q ⊕ Z) := by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Sum.inl.injEq]
            exact hq
          simp only [Finset.piecewise, hm, ↓reduceIte, Sum.elim_inl]
          exact h q fun r e => hq ⟨r, e⟩
      · simp [Finset.piecewise]
    rw [hr] at hS
    rw [hS, phiT]
    simp only [Function.comp_apply]
    rw [ite_eq_left h]
  · push Not at h
    obtain ⟨q, hq, hne⟩ := h
    rw [hz q hq τ hne, phiT, ite_eq_right fun h' => hne (h' q hq)]
    ring

theorem extend_inl_comp {Z : Type} (u : A.C.Q → F2) (τ : A.C.Q ⊕ Z → F2) :
    Function.extend Sum.inl u τ ∘ Sum.inr = τ ∘ Sum.inr := by
  funext z
  exact Function.extend_apply' _ _ _ fun ⟨q, e⟩ => Sum.inl_ne_inr e

omit [DecidableEq Rm] in
/-- **The consumer acts on `|T⟩`, in a product with the other qubits.** -/
theorem branch_prod {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (w : (A.C.Q ⊕ Z → F2) → ℂ)
    (hT : ∀ r, FacT w (.inl (M.ι r))) (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w (.inl q))
    (τ : A.C.Q ⊕ Z → F2) :
    (liftM Sum.inl K *ᵥ w) τ = (K *ᵥ phiT M.ι) (τ ∘ Sum.inl) *
      (w (Sum.elim (0 : A.C.Q → F2) (τ ∘ Sum.inr)) / ∏ _r : Rm, magicStateT 0) := by
  have hP : (∏ _r : Rm, magicStateT 0) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => GateTeleportation.magicStateT_ne_zero 0
  rw [liftM_mulVec Sum.inl_injective, mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 := prod_form A M w hT hz (Function.extend Sum.inl u τ)
  rw [Function.extend_comp Sum.inl_injective, extend_inl_comp] at h1
  rw [eq_div_of_mul_eq hP h1]
  ring

omit [DecidableEq Rm] in
/-- **The squared norm of a branch**: the consumer acting on `|T⟩` on its magic qubits, times
the squared norm of the factory part. -/
theorem norm_branch {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) (w : (A.C.Q ⊕ Z → F2) → ℂ)
    (hT : ∀ r, FacT w (.inl (M.ι r))) (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt w (.inl q)) :
    ∑ τ, ‖(liftM Sum.inl K *ᵥ w) τ‖ ^ 2 = (∑ u, ‖(K *ᵥ phiT M.ι) u‖ ^ 2) *
      ∑ y : Z → F2, ‖w (Sum.elim (0 : A.C.Q → F2) y) / ∏ _r : Rm, magicStateT 0‖ ^ 2 := by
  simp only [branch_prod A M K w hT hz, norm_mul, mul_pow]
  rw [MagicRealize.sum_sumArrow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  rfl

end Ideal

section CompMain

variable {Out Rm : Type} [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

omit [DecidableEq Out] in
/-- **The output of the factories on every branch**: on an input with `|T⟩` on every good leaf and
`|0⟩` on the other qubits of the consumer, if the bad leaves of every factory contain no malignant
set, the magic qubits of the consumer end in `|T⟩` and its other qubits in `|0⟩`. -/
theorem facState_facT_zeroAt (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (B : Rm → Finset F.Lv) (hB : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ B r)
    (hψ : ∀ r x, x ∉ B r → FacT ψ (leafQ A M F (r, x)))
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) (mf : Rm × F.L → Bool) :
    (∀ r, FacT (facState A M F mf ψ) (.inl (M.ι r))) ∧
      ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt (facState A M F mf ψ) (.inl q) := by
  refine ⟨fun r => ?_, fun q hq => ?_⟩
  · have := seq_facT F (fun k => gr A M F ((eR (Rm := Rm)).symm k))
      (fun k => gr_injective A M F _)
      (fun k k' a b e => (eR (Rm := Rm)).symm.injective (gr_eq_imp A M F e))
      (fun k => B ((eR (Rm := Rm)).symm k)) (fun k l => mf ((eR (Rm := Rm)).symm k, l))
      (List.finRange _) (List.nodup_finRange _) ψ (fun k _ x hx => hψ _ x hx)
      (eR r) (List.mem_finRange _) (by rw [Equiv.symm_apply_apply]; exact hB r)
    rw [Equiv.symm_apply_apply, gr_out] at this
    exact this
  · exact foldl_zeroAt _ (fun k => gr_injective A M F _) _ _
      (fun k _ a => gr_ne_inl A M F hq) ψ (hz q hq)

/-- **Factories that output `|T⟩` on every branch reproduce the consumer**: if on every branch the
magic qubits of the consumer end in `|T⟩` and its other qubits in `|0⟩`, the composite has exactly
the outcome distribution of the consumer on perfect magic states. -/
theorem comp_adaptLaw_of_facState [Finite Out] (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ)
    (hn : ∑ τ, ‖ψ τ‖ ^ 2 = 1)
    (hW : ∀ mf, (∀ r, FacT (facState A M F mf ψ) (.inl (M.ι r))) ∧
      ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt (facState A M F mf ψ) (.inl q)) :
    (comp A M F).adaptLaw (vecMulVec ψ (star ψ)) = A.adaptLaw (MInj.embed M.ι sigmaT) := by
  set c : ℝ := ∑ mf : Rm × F.L → Bool, ∑ y : Rm × F.Q → F2,
    ‖facState A M F mf ψ (Sum.elim (0 : A.C.Q → F2) y) / ∏ _r : Rm, magicStateT 0‖ ^ 2 with hc
  have key : ∀ x, (comp A M F).adaptLaw (vecMulVec ψ (star ψ)) x =
      c * A.adaptLaw (MInj.embed M.ι sigmaT) x := by
    intro x
    rw [adaptLaw_pure, embed_sigmaT M.inj, adaptLaw_pure, MagicRealize.sum_sumArrow, hc,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun mf _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun mc _ => ?_
    have hro : (qrec (compC A M F).basis 0 (compProg A M F) (Sum.elim mf mc)) ∘ Sum.inr =
        qrec A.C.basis 0 A.C.prog mc := by
      funext l
      exact compRec_inr A M F _ l
    change (if A.C.readout ((qrec (compC A M F).basis 0 (compProg A M F) (Sum.elim mf mc)) ∘
      Sum.inr) = x then _ else _) = _
    rw [hro]
    split_ifs
    · have hb := comp_branch A M F (Sum.elim mf mc) ψ
      change ∑ τ, ‖(skprod (compC A M F).basis (compHad A F _) (compPh A F _) (compC A M F).dg 0
        (compProg A M F) (Sum.elim mf mc) *ᵥ ψ) τ‖ ^ 2 = _
      rw [hb]
      have e1 : (Sum.elim mf mc ∘ Sum.inr) = mc := rfl
      have e2 : (fun rl => Sum.elim mf mc (Sum.inl rl)) = mf := rfl
      rw [e1, e2]
      rw [norm_branch A M (consK A mc) _ (hW mf).1 (hW mf).2]
      unfold consK
      ring
    · ring
  have := Fintype.ofFinite Out
  have h1 := sum_adaptLaw (comp A M F) (MTower.isDensity_pure hn)
  have h2 := sum_adaptLaw A (MInj.isDensity_embed M.inj isDensity_sigmaT)
  have hc1 : c = 1 := by
    simp only [key, ← Finset.mul_sum, h2, mul_one] at h1
    exact h1
  funext x
  rw [key, hc1, one_mul]

/-- **Factories feeding a consumer** (Gottesman, Section 13.4): run on an input with `|T⟩` on
every good leaf (arbitrary, possibly entangled states on the bad leaves) and `|0⟩` on the other
qubits of the consumer, if the bad leaves of every factory contain no malignant set, the
composite has exactly the outcome distribution of the consumer on perfect magic states. -/
theorem comp_adaptLaw [Finite Out] (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) (hn : ∑ τ, ‖ψ τ‖ ^ 2 = 1)
    (B : Rm → Finset F.Lv) (hB : ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ B r)
    (hψ : ∀ r x, x ∉ B r → FacT ψ (leafQ A M F (r, x)))
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) :
    (comp A M F).adaptLaw (vecMulVec ψ (star ψ)) = A.adaptLaw (MInj.embed M.ι sigmaT) :=
  comp_adaptLaw_of_facState A M F ψ hn (facState_facT_zeroAt A M F ψ B hB hψ hz)

end CompMain

/-! ### Causal faults and the tower -/

section Causal

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {R : Type} [Fintype R]
  [DecidableEq R] {σ : Matrix (R → F2) (R → F2) ℂ}

/-- **Causal logical faults**: the fault of a location depends only on the logical records of
the locations of smaller rank than its owner. Physical faults fixed in advance are causal. -/
def CausalG (lv : MInj.JLevel A R) (G : (A.C.L → Bool) → lv.B.L → Fault) : Prop :=
  ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → G κ l = G κ' l

/-- **The noisy circuit of a level with causal faults**: the realizations of `MTower.anoisyI`
whose faults are causal. -/
noncomputable def cnoisy (lv : MInj.JLevel A R) (hg : MInj.JGood A lv) (hσ : IsDensity σ) :
    NoisyCircuit lv.B.L Out where
  Real Φ := {G : (A.C.L → Bool) → lv.B.L → Fault //
    (∀ κ l, l ∉ Φ → G κ l = 0) ∧ CausalG lv G ∧ IsProbDist ((lv.toI σ).lawG G)}
  out G := (lv.toI σ).lawG G.val
  ideal := (lv.toI σ).lawG fun _ => 0
  isProbDist_out G := G.property.2.2
  isProbDist_ideal := (anoisyI (lv.toI σ) (hg.igood hσ)).isProbDist_ideal
  out_empty G := by
    have : G.val = fun _ => 0 :=
      funext fun κ => funext fun l => G.property.1 κ l (Finset.notMem_empty l)
    change (lv.toI σ).lawG G.val = _
    exact congrArg (lv.toI σ).lawG this

/-- **A fault pattern fixed in advance is a realization of the causal noisy level**, and its
outcome distribution there is the physical one. -/
theorem exists_cnoisy_out_eq (lv : MInj.JLevel A R) (hg : MInj.JGood A lv) (hσ : IsDensity σ)
    {Φ : Finset lv.B.L} (F : lv.B.L → Fault) (hF : ∀ l, l ∉ Φ → F l = 0) :
    ∃ G : (cnoisy lv hg hσ).Real Φ, (cnoisy lv hg hσ).out G = (lv.toI σ).physLaw F :=
  ⟨⟨fun _ => F, fun _ => hF, fun _ _ _ _ => rfl, by
    convert ILevel.isProbDist_physLaw (hg.igood hσ) F using 1
    exact ILevel.lawG_const (hg.igood hσ) _⟩, ILevel.lawG_const (hg.igood hσ) F⟩

/-- **The causal level reduction**: the simulation theorem of a level of the tower with injected
magic states (`MInj.jReduction`) holds with causal faults on both sides. This is the hypothesis
of the tower theorems of this file; see the module docstring. -/
def CausalSim (lv : MInj.JLevel A R) (hg : MInj.JGood A lv) (hσ : IsDensity σ) : Prop :=
  ∀ {Φ : Finset lv.next.B.L} (G : (cnoisy lv.next hg.next hσ).Real Φ),
    ∃ G' : (cnoisy lv hg hσ).Real ((MInj.jReduction lv hg hσ).bad Φ),
      (cnoisy lv hg hσ).out G' = (cnoisy lv.next hg.next hσ).out G

/-- **Level reduction with causal faults**, from the causal simulation. -/
noncomputable def cReduction (lv : MInj.JLevel A R) (hg : MInj.JGood A lv) (hσ : IsDensity σ)
    (H : CausalSim lv hg hσ) :
    LevelReduction (cnoisy lv.next hg.next hσ) (cnoisy lv hg hσ) where
  bad := (MInj.jReduction lv hg hσ).bad
  malignant := lv.malJ
  sim := H
  exists_disjoint_witness := (MInj.jReduction lv hg hσ).exists_disjoint_witness

variable (M : MInj.MagicIn A R) (hσ : IsDensity σ)

/-- The noisy level `k` with causal faults. -/
noncomputable abbrev cn (k : ℕ) : NoisyCircuit (MInj.jlevel M k).B.L Out :=
  cnoisy (MInj.jlevel M k) (MInj.jgood_level M k) hσ

/-- **The hypothesis of causal level reduction** below the level `n`. -/
def CausalTower (n : ℕ) : Prop :=
  ∀ k < n, CausalSim (MInj.jlevel M k) (MInj.jgood_level M k) hσ

theorem causalTower_zero : CausalTower M hσ 0 := fun _ hk => absurd hk (Nat.not_lt_zero _)

variable {I : Type} [Fintype I]

/-- Level reduction with causal faults from the level `n` to the level `0`. -/
noncomputable def credTo : (n : ℕ) → CausalTower M hσ n → AdvNoise (cn M hσ n) I →
    AdvNoise (cn M hσ 0) I
  | 0, _, ν => ν
  | n + 1, H, ν => credTo n (fun k hk => H k (Nat.lt_succ_of_lt hk))
      ((cReduction _ _ hσ (H n (Nat.lt_succ_self n))).reduce ν)

theorem credTo_out : ∀ (n : ℕ) (H : CausalTower M hσ n) (ν : AdvNoise (cn M hσ n) I),
    (credTo M hσ n H ν).out = ν.out
  | 0, _, _ => rfl
  | n + 1, H, ν => (credTo_out n _ _).trans
      ((cReduction _ _ hσ (H n (Nat.lt_succ_self n))).reduce_out ν)

/-- **The rates after causal level reduction to the level `0`** (as
`MInj.rate_reduceTower`). -/
theorem rate_credTo : ∀ (n : ℕ) (H : CausalTower M hσ n) (ν : AdvNoise (cn M hσ n) I) {c ω : ℝ},
    0 ≤ c → (∀ l, (∀ r, l ≠ (MInj.jlevel M n).wl r) → ν.rate l ≤ c) →
    (∀ r, ν.rate ((MInj.jlevel M n).wl r) ≤ ω) →
    (∀ l, (∀ r, l ≠ M.wl r) → (credTo M hσ n H ν).rate l ≤ MInj.cRate n c) ∧
    ∀ r, (credTo M hσ n H ν).rate (M.wl r) ≤ MInj.ωRate n c ω
  | 0, _, _, _, _, _, hc, hω => ⟨hc, hω⟩
  | n + 1, H, ν, c, ω, hc0, hc, hω => by
    have hg := MInj.jgood_level M n
    have hle : ∀ l, (cReduction _ _ hσ (H n (Nat.lt_succ_self n))).rate ν.rate l ≤
        327645 * c ^ 2 +
          ∑ _r ∈ Finset.univ.filter (fun r => (MInj.jlevel M n).wl r = l), (17 * c + ω) :=
      (MInj.jlevel M n).sum_malJ_le ν.rate_nonneg
        (fun s => hc _ fun r h => Sum.inr_ne_inl h)
        (fun r k hk => hc _ fun r' h => hk (congrArg Prod.snd (Sum.inl_injective h)))
        hω
    refine rate_credTo n _ _ (by positivity) (fun l hl => ?_) fun r => ?_
    · refine (hle l).trans ?_
      have : Finset.univ.filter (fun r => (MInj.jlevel M n).wl r = l) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun r _ h => hl r h.symm
      rw [this, Finset.sum_empty, add_zero]
    · refine (hle _).trans ?_
      have : Finset.univ.filter (fun r' => (MInj.jlevel M n).wl r' =
          (MInj.jlevel M n).wl r) = {r} := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hg.wlinj h, fun h => h ▸ rfl⟩
      rw [this, Finset.sum_singleton]
      linarith

end Causal

/-! ### The last step: malignant sets at the level `0` -/

section Final

variable {Loc Out : Type} [Fintype Out] [DecidableEq Loc]

/-- **The outcome distribution is within the weight of a family of malignant sets** of the
ideal one, if every realization whose fault path contains no malignant set is ideal. -/
theorem statDist_le_of_good {N : NoisyCircuit Loc Out} {I : Type} [Fintype I]
    (ν : AdvNoise N I) (𝓜 : Finset (Finset Loc))
    (h : ∀ i, (∀ S ∈ 𝓜, ¬ S ⊆ ν.path i) → N.out (ν.real i) = N.ideal) :
    statDist ν.out N.ideal ≤ ∑ S ∈ 𝓜, ∏ l ∈ S, ν.rate l := by
  classical
  calc statDist ν.out N.ideal
      ≤ ∑ i with (∃ S ∈ 𝓜, S ⊆ ν.path i), ν.w i :=
        statDist_mixture_le ν.w_nonneg ν.w_sum (fun i => N.isProbDist_out (ν.real i))
          N.isProbDist_ideal _ fun i hi => h i fun S hS hsub => hi ⟨S, hS, hsub⟩
    _ ≤ ∑ i with (∃ S ∈ 𝓜, S ⊆ ν.path i), ∑ S ∈ 𝓜, if S ⊆ ν.path i then ν.w i else 0 := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨S, hS, hsub⟩ := (Finset.mem_filter.mp hi).2
        refine le_trans ?_ (Finset.single_le_sum (f := fun S => if S ⊆ ν.path i then ν.w i
          else 0) (fun S _ => by split_ifs <;> simp [ν.w_nonneg i]) hS)
        simp [hsub]
    _ ≤ ∑ i, ∑ S ∈ 𝓜, if S ⊆ ν.path i then ν.w i else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          Finset.sum_nonneg fun S _ => by split_ifs <;> simp [ν.w_nonneg i]
    _ = ∑ S ∈ 𝓜, ∑ i with S ⊆ ν.path i, ν.w i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ S ∈ 𝓜, ∏ l ∈ S, ν.rate l := Finset.sum_le_sum fun S _ => ν.sum_superset_le S

end Final

/-! ### Faults on the input waits: Pauli errors on the raw magic states -/

section Waits

variable {Q : Type} [Fintype Q] [DecidableEq Q]



theorem facT_pmat {a b : Q → F2} {q : Q} (ha : a q = 0) (hb : b q = 0) {v : (Q → F2) → ℂ}
    (hv : FacT v q) : FacT (pmat a b *ᵥ v) q := by
  intro τ
  have e : ∀ c, Function.update τ q c + a = Function.update (τ + a) q c := fun c => by
    funext x
    by_cases hx : x = q
    · subst hx; simp [ha]
    · simp [Function.update_of_ne hx]
  have hd : ∀ c, b ⬝ᵥ Function.update (τ + a) q c = b ⬝ᵥ (τ + a) := fun c => by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = q
    · subst hx; simp [hb]
    · rw [Function.update_of_ne hx]
  rw [pmat_mulVec_apply, pmat_mulVec_apply, e, e, hd, hd, mul_assoc, mul_assoc, hv]

theorem zeroAt_pmat {a b : Q → F2} {q : Q} (ha : a q = 0) {v : (Q → F2) → ℂ}
    (hv : ZeroAt v q) : ZeroAt (pmat a b *ᵥ v) q := by
  intro τ hτ
  rw [pmat_mulVec_apply, hv _ (by simpa [ha] using hτ), mul_zero]

theorem norm_pmat (a b : Q → F2) (v : (Q → F2) → ℂ) :
    ∑ σ, ‖(pmat a b *ᵥ v) σ‖ ^ 2 = ∑ σ, ‖v σ‖ ^ 2 := by
  simp only [pmat_mulVec_apply, norm_mul, F2.norm_sign, one_mul]
  exact Equiv.sum_comp (Equiv.addRight a) fun σ => ‖v σ‖ ^ 2

variable {Lw : Type}

/-- The Kraus operator of a plain wait with the fault `f`, on the outcome `0`. -/
theorem skraus_wait_zero (q : Q) (f : Fault) :
    skraus false false false false (.wait q) f 0 =
      pmat (toF (faultX (.wait q) f)) (toF (faultZ (.wait q) f)) := by
  simp [skraus, hkraus, baseH, baseKraus]

omit [Fintype Q] in
theorem toF_faultX_wait (q q' : Q) (f : Fault) (h : q' ≠ q) :
    toF (faultX (.wait q') f) q = 0 := by
  simp [faultX, toF, Pi.single_eq_of_ne h.symm]

omit [Fintype Q] in
theorem toF_faultZ_wait (q q' : Q) (f : Fault) (h : q' ≠ q) :
    toF (faultZ (.wait q') f) q = 0 := by
  simp [faultZ, toF, Pi.single_eq_of_ne h.symm]

/-- The faulty waits of the outcome `0`, as an operator. -/
noncomputable def wK (E : Lw → Fault) (P : List (Lw × Op Q)) : Matrix (Q → F2) (Q → F2) ℂ :=
  skprod (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) E P 0

theorem wK_cons (E : Lw → Fault) (l : Lw) (q : Q) (P : List (Lw × Op Q))
    (v : (Q → F2) → ℂ) : wK E ((l, .wait q) :: P) *ᵥ v =
      wK E P *ᵥ (pmat (toF (faultX (.wait q) (E l))) (toF (faultZ (.wait q) (E l))) *ᵥ v) := by
  unfold wK
  rw [DistillCircuit.skprod_cons_mulVec]
  congr 2
  exact skraus_wait_zero q (E l)

/-- **Faulty input waits keep the norm.** -/
theorem norm_wK (E : Lw → Fault) : ∀ (P : List (Lw × Op Q)), (∀ x ∈ P, ∃ q, x.2 = .wait q) →
    ∀ v : (Q → F2) → ℂ, ∑ σ, ‖(wK E P *ᵥ v) σ‖ ^ 2 = ∑ σ, ‖v σ‖ ^ 2
  | [], _, v => by simp [wK, skprod]
  | (l, op) :: P, hP, v => by
    obtain ⟨q', hq'⟩ := hP (l, op) List.mem_cons_self
    simp only at hq'
    subst hq'
    rw [wK_cons, norm_wK E P (fun x hx => hP x (List.mem_cons_of_mem _ hx)), norm_pmat]

/-- **Faulty input waits keep `|T⟩` on the qubits whose waits are fault-free.** -/
theorem facT_wK (E : Lw → Fault) : ∀ (P : List (Lw × Op Q)), (∀ x ∈ P, ∃ q, x.2 = .wait q) →
    ∀ (q : Q), (∀ x ∈ P, x.2 = .wait q → E x.1 = 0) → ∀ v : (Q → F2) → ℂ, FacT v q →
      FacT (wK E P *ᵥ v) q
  | [], _, _, _, v, hv => by simpa [wK, skprod] using hv
  | (l, op) :: P, hP, q, hq, v, hv => by
    obtain ⟨q', hq'⟩ := hP (l, op) List.mem_cons_self
    simp only at hq'
    subst hq'
    rw [wK_cons]
    refine facT_wK E P (fun x hx => hP x (List.mem_cons_of_mem _ hx)) q
      (fun x hx => hq x (List.mem_cons_of_mem _ hx)) _ ?_
    by_cases hqq : q' = q
    · subst hqq
      have h0 := hq (l, .wait q') List.mem_cons_self rfl
      simp only at h0
      rw [h0, DistillCircuit.pmat_fault_noPauli _ DistillCircuit.noPauli_zero, one_mulVec]
      exact hv
    · exact facT_pmat (toF_faultX_wait q q' _ hqq) (toF_faultZ_wait q q' _ hqq) hv

/-- **Faulty input waits keep `0` on the qubits without a wait.** -/
theorem zeroAt_wK (E : Lw → Fault) : ∀ (P : List (Lw × Op Q)), (∀ x ∈ P, ∃ q, x.2 = .wait q) →
    ∀ (q : Q), (∀ x ∈ P, x.2 ≠ .wait q) → ∀ v : (Q → F2) → ℂ, ZeroAt v q →
      ZeroAt (wK E P *ᵥ v) q
  | [], _, _, _, v, hv => by simpa [wK, skprod] using hv
  | (l, op) :: P, hP, q, hq, v, hv => by
    obtain ⟨q', hq'⟩ := hP (l, op) List.mem_cons_self
    simp only at hq'
    subst hq'
    rw [wK_cons]
    refine zeroAt_wK E P (fun x hx => hP x (List.mem_cons_of_mem _ hx)) q
      (fun x hx => hq x (List.mem_cons_of_mem _ hx)) _ ?_
    have hqq : q' ≠ q := fun e => hq (l, .wait q') List.mem_cons_self (by rw [e])
    exact zeroAt_pmat (toF_faultX_wait q q' _ hqq) hv

end Waits

/-! ### The level `0` of the tower of a composite -/

section Level0

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

theorem qrec_eq_of_meas_zero {Q L : Type} [DecidableEq L] (β : L → Bool) (Fl : L → Fault)
    (m : L → Bool) : ∀ (P : List (L × Op Q)) (r : L → Bool),
    (∀ x ∈ P, isMeas x.2 = true → Fl x.1 = 0) →
      P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) (Fl x.1)) r) r =
        P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) ((0 : L → Fault) x.1)) r) r
  | [], _, _ => rfl
  | (l, op) :: P, r, h => by
    rw [List.foldl_cons, List.foldl_cons]
    have e : qupd l op (m l + flipOf (β l) (Fl l)) r =
        qupd l op (m l + flipOf (β l) ((0 : L → Fault) l)) r := by
      cases op with
      | meas q =>
        rw [h (l, .meas q) List.mem_cons_self rfl]
        rfl
      | _ => rfl
    rw [e]
    exact qrec_eq_of_meas_zero β Fl m P _ fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- The composite with its input waits. -/
noncomputable abbrev compW : FCircuit Out := MInj.withWaits (comp A M F) (leafQ A M F)

theorem qupd_comp_inr {Q L1 L2 : Type} [DecidableEq L1] [DecidableEq L2] (l : L2) (op : Op Q)
    (b : Bool) (r : L1 ⊕ L2 → Bool) :
    qupd (Sum.inr l : L1 ⊕ L2) op b r ∘ Sum.inr = qupd l op b (r ∘ Sum.inr) := by
  cases op with
  | meas q =>
    funext z
    simp only [qupd, Function.comp_apply]
    by_cases hz : z = l
    · subst hz; simp
    · rw [Function.update_of_ne (fun e => hz (Sum.inr_injective e)), Function.update_of_ne hz]
      rfl
  | _ => rfl

theorem foldl_qupd_inr {Q L1 L2 : Type} [DecidableEq L1] [DecidableEq L2] (β : L1 ⊕ L2 → Bool)
    (m : L1 ⊕ L2 → Bool) : ∀ (P : List (L2 × Op Q)) (r : L1 ⊕ L2 → Bool) (l : L2),
    (P.map fun x => ((Sum.inr x.1 : L1 ⊕ L2), x.2)).foldl (fun r x =>
      qupd x.1 x.2 (m x.1 + flipOf (β x.1) ((0 : L1 ⊕ L2 → Fault) x.1)) r) r (.inr l) =
    P.foldl (fun r x => qupd x.1 x.2 ((m ∘ Sum.inr) x.1 + flipOf ((β ∘ Sum.inr) x.1)
      ((0 : L2 → Fault) x.1)) r) (r ∘ Sum.inr) l
  | [], _, _ => rfl
  | (l', op) :: P, r, l => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, foldl_qupd_inr β m P, qupd_comp_inr]
    rfl

theorem foldl_qupd_noMeas {Q L : Type} [DecidableEq L] (β : L → Bool) (m : L → Bool) :
    ∀ (P : List (L × Op Q)) (r : L → Bool), (∀ x ∈ P, isMeas x.2 = false) →
    P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) ((0 : L → Fault) x.1)) r) r = r
  | [], _, _ => rfl
  | (l, op) :: P, r, h => by
    rw [List.foldl_cons]
    have e : qupd l op (m l + flipOf (β l) ((0 : L → Fault) l)) r = r := by
      have := h (l, op) List.mem_cons_self
      cases op <;> first | rfl | simp [isMeas] at this
    rw [e]
    exact foldl_qupd_noMeas β m P r fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem qrec_preCat_inr {Q L1 L2 : Type} [DecidableEq L1] [DecidableEq L2]
    (β : L1 ⊕ L2 → Bool) (P1 : List (L1 × Op Q)) (P2 : List (L2 × Op Q))
    (h1 : ∀ x ∈ P1, isMeas x.2 = false) (m : L1 ⊕ L2 → Bool) (l : L2) :
    qrec β 0 (P1.map (fun x => ((Sum.inl x.1 : L1 ⊕ L2), x.2)) ++
      P2.map (fun x => ((Sum.inr x.1 : L1 ⊕ L2), x.2))) m (Sum.inr l) =
      qrec (β ∘ Sum.inr) 0 P2 (m ∘ Sum.inr) l := by
  unfold qrec
  rw [List.foldl_append, foldl_qupd_noMeas β m (P1.map fun x => ((Sum.inl x.1 : L1 ⊕ L2), x.2)) 0,
    foldl_qupd_inr]
  · rfl
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h1 y hy

/-- **The level `0` of the tower with injection**, unfolded. -/
theorem lawG_level0 {Out' R' : Type} [DecidableEq Out'] [Fintype R']
    [DecidableEq R'] {A' : FCircuit Out'} (M' : MInj.MagicIn A' R')
    (σ : Matrix (R' → F2) (R' → F2) ℂ) {ρ : Matrix (A'.C.Q → F2) (A'.C.Q → F2) ℂ}
    (hρ : MInj.embed M'.ι σ = ρ) (G : (A'.C.L → Bool) → A'.C.L → Fault) (x : Out') :
    ((MInj.jlevel M' 0).toI σ).lawG G x = ∑ κ, if A'.C.readout κ = x then
      recDistI (reflag A'.C (A'.had κ) (A'.ph κ) fun r => r) ρ (G κ) κ else 0 := by
  subst hρ
  unfold ILevel.lawG
  refine Finset.sum_congr rfl fun κ _ => ?_
  unfold bornLawI
  congr 1
  exact (Finset.sum_ite_eq' Finset.univ κ _).trans (ite_eq_left (Finset.mem_univ κ))

omit [Fintype Out] [DecidableEq Out] in
theorem wRec_inr (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) (l : (comp A M F).C.L) :
    qrec (compW A M F).C.basis E (compW A M F).C.prog m (.inr l) =
      qrec (comp A M F).C.basis 0 (comp A M F).C.prog (m ∘ Sum.inr) l := by
  have h0 : qrec (compW A M F).C.basis E (compW A M F).C.prog m =
      qrec (compW A M F).C.basis 0 (compW A M F).C.prog m := by
    refine qrec_eq_of_meas_zero _ _ _ _ _ fun x hx hm => ?_
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hy
      simp [isMeas] at hm
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact hE _
  rw [h0]
  refine (qrec_preCat_inr (Sum.elim (fun _ => false) (comp A M F).C.basis)
    (MInj.waitPre (leafQ A M F)).prog (comp A M F).C.prog (fun x hx => ?_) m l).trans rfl
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  rfl

/-- The input waits, written out. -/
noncomputable def waitList : List ((Rm × F.Lv) × Op (comp A M F).C.Q) :=
  (Finset.univ : Finset (Rm × F.Lv)).toList.map fun r => (r, .wait (leafQ A M F r))

/-- **The Pauli errors of the input waits**, as an operator on the raw magic states. -/
noncomputable def uE (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) :
    Matrix ((comp A M F).C.Q → F2) ((comp A M F).C.Q → F2) ℂ :=
  wK (fun y => E (.inl y)) (waitList A M F)

omit [Fintype Out] [DecidableEq Out] in
theorem waits_skprod_ne (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (mw : Rm × F.Lv → Bool)
    (h : mw ≠ 0) : skprod (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
      (fun y => E (.inl y)) (waitList A M F) mw = 0 := by
  obtain ⟨y, hy⟩ : ∃ y, mw y = true := by
    by_contra hc
    push Not at hc
    exact h (funext fun y => (by simpa using hc y : mw y = false))
  refine skprod_eq_zero_of_mem _ _ _ _ _ (x := (y, .wait (leafQ A M F y))) ?_ mw ?_
  · exact List.mem_map.mpr ⟨y, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  · simp [hy, skraus, hkraus, baseH, baseKraus]

/-- The program of the composite with its input waits, written out. -/
noncomputable def wProg : List (((Rm × F.Lv) ⊕ (comp A M F).C.L) × Op (comp A M F).C.Q) :=
  (waitList A M F).map (fun x => ((Sum.inl x.1 :
    (Rm × F.Lv) ⊕ (comp A M F).C.L), x.2)) ++ (comp A M F).C.prog.map (fun x => ((Sum.inr x.1 :
      (Rm × F.Lv) ⊕ (comp A M F).C.L), x.2))

/-- The basis bits of the composite with its input waits. -/
noncomputable def wBasis : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool :=
  Sum.elim (fun _ => false) (comp A M F).C.basis

/-- The record of a branch of the composite with its input waits. -/
noncomputable def wRec (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool :=
  qrec (wBasis A M F) E (wProg A M F) m

omit [Fintype Out] [DecidableEq Out] in
theorem wRec_inr' (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) :
    wRec A M F E m ∘ Sum.inr = qrec (comp A M F).C.basis 0 (comp A M F).C.prog (m ∘ Sum.inr) := by
  funext l
  exact wRec_inr A M F E hE m l

omit [Fintype Rm] [DecidableEq Rm] [Fintype Out] [DecidableEq Out] in
theorem phiT_props {Q R' : Type} [Fintype Q] [DecidableEq Q] [Fintype R']
    {ι : R' → Q} (hι : Function.Injective ι) :
    (∀ r, FacT (phiT ι) (ι r)) ∧ (∀ q, (∀ r, ι r ≠ q) → ZeroAt (phiT ι) q) ∧
      ∑ u, ‖phiT ι u‖ ^ 2 = 1 := by
  classical
  refine ⟨fun r τ => ?_, fun q hq τ hτ => ?_, ?_⟩
  · have hc : ∀ a, (∀ q, (∀ r, ι r ≠ q) → Function.update τ (ι r) a q = 0) ↔
        ∀ q, (∀ r, ι r ≠ q) → τ q = 0 := fun a => by
      refine forall_congr' fun q => imp_congr_right fun hq => ?_
      rw [Function.update_of_ne fun e => hq r e.symm]
    have hp : ∀ a, ∏ r', magicStateT (Function.update τ (ι r) a (ι r')) =
        magicStateT a * ∏ r' ∈ {r}ᶜ, magicStateT (τ (ι r')) := fun a => by
      rw [Fintype.prod_eq_mul_prod_compl r, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun r' hr' => ?_
      rw [Function.update_of_ne fun e => (Finset.mem_compl.mp hr')
        (Finset.mem_singleton.mpr (hι e))]
    unfold phiT
    by_cases h : ∀ q, (∀ r, ι r ≠ q) → τ q = 0
    · rw [ite_eq_left ((hc 1).mpr h), ite_eq_left ((hc 0).mpr h), hp, hp]
      ring
    · rw [ite_eq_right fun h' => h ((hc 1).mp h'), ite_eq_right fun h' => h ((hc 0).mp h')]
      ring
  · unfold phiT
    exact ite_eq_right fun h => hτ (h q hq)
  · have h := (MInj.isDensity_embed hι (isDensity_sigmaT (Rm := R'))).trace_eq
    rw [embed_sigmaT hι, Matrix.trace_vecMulVec] at h
    have e : phiT ι ⬝ᵥ star (phiT ι) = ((∑ u, ‖phiT ι u‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
    rw [e] at h
    exact_mod_cast h

omit [Fintype Out] [DecidableEq Out] in
/-- **A branch of the composite with faults on its input waits only**: the waits, then the
composite. -/
theorem waits_split (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (hE : ∀ l, E (.inr l) = 0)
    (m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool) :
    skprod (wBasis A M F)
        (Sum.elim (fun _ => false) ((comp A M F).had (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) ((comp A M F).ph (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) (comp A M F).C.dg) E (wProg A M F) m *ᵥ
          phiT (leafQ A M F) =
      skprod (comp A M F).C.basis ((comp A M F).had (wRec A M F E m ∘ Sum.inr))
        ((comp A M F).ph (wRec A M F E m ∘ Sum.inr)) (comp A M F).C.dg 0 (comp A M F).C.prog
          (m ∘ Sum.inr) *ᵥ
        (skprod (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
          (fun y => E (.inl y)) (waitList A M F) (m ∘ Sum.inl) *ᵥ phiT (leafQ A M F)) := by
  have hE' : (fun l => E (Sum.inr l)) = (0 : (comp A M F).C.L → Fault) := funext hE
  rw [wProg, skprod_append_mulVec, skprod_mapL Sum.inl, skprod_mapL Sum.inr]
  simp only [Function.comp_def, wBasis, Sum.elim_inl, Sum.elim_inr, hE']

omit [Fintype Out] [DecidableEq Out] in
/-- The raw magic states with the Pauli errors of the input waits: a leaf without a fault is in
`|T⟩`, and the other qubits of the consumer are in `|0⟩`. -/
theorem uE_props (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) :
    (∀ r x, x ∉ (Finset.univ.filter fun x => E (.inl (r, x)) ≠ 0) →
      FacT (uE A M F E *ᵥ phiT (leafQ A M F)) (leafQ A M F (r, x))) ∧
    (∀ q, (∀ r, M.ι r ≠ q) → ZeroAt (uE A M F E *ᵥ phiT (leafQ A M F)) (.inl q)) ∧
    ∑ τ, ‖(uE A M F E *ᵥ phiT (leafQ A M F)) τ‖ ^ 2 = 1 := by
  obtain ⟨h1, h2, h3⟩ := phiT_props (leafQ_injective A M F)
  have hP : ∀ z ∈ waitList A M F, ∃ q, z.2 = .wait q := fun z hz => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    exact ⟨_, rfl⟩
  refine ⟨fun r x hx => ?_, fun q hq => ?_, (norm_wK _ _ hP _).trans h3⟩
  · refine facT_wK _ _ hP _ (fun z hz hzq => ?_) _ (h1 (r, x))
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    have : y = (r, x) := leafQ_injective A M F (Op.wait.inj hzq)
    subst this
    by_contra hne
    exact hx (by simp [hne])
  · refine zeroAt_wK _ _ hP _ (fun z hz hzq => ?_) _ (h2 _ fun y e => gr_ne_inl A M F hq e)
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hz
    exact gr_ne_inl A M F hq (Op.wait.inj hzq)

omit [Fintype Out] in
/-- **The level `0` with faults on the input waits only** has the adaptive Born law of the
composite on the raw magic states with their Pauli errors. -/
theorem lawG0_waits (E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault) (hE : ∀ l, E (.inr l) = 0)
    (x : Out) :
    ((MInj.jlevel (compMagic A M F) 0).toI sigmaT).lawG (fun _ => E) x =
      (comp A M F).adaptLaw (vecMulVec (uE A M F E *ᵥ phiT (leafQ A M F))
        (star (uE A M F E *ᵥ phiT (leafQ A M F)))) x := by
  refine (lawG_level0 (compMagic A M F) sigmaT (embed_sigmaT (leafQ_injective A M F))
    (fun _ => E) x).trans ?_
  refine (sum_recDistI_pure (compW A M F).C (compW A M F).had (compW A M F).ph
    (compW A M F).C.readout E (phiT (leafQ A M F)) x).trans ?_
  rw [adaptLaw_pure]
  change (∑ m : (Rm × F.Lv) ⊕ (comp A M F).C.L → Bool,
    if (comp A M F).C.readout (wRec A M F E m ∘ Sum.inr) = x then
      ∑ τ, ‖(skprod (wBasis A M F)
        (Sum.elim (fun _ => false) ((comp A M F).had (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) ((comp A M F).ph (wRec A M F E m ∘ Sum.inr)))
        (Sum.elim (fun _ => false) (comp A M F).C.dg) E (wProg A M F) m *ᵥ
          phiT (leafQ A M F)) τ‖ ^ 2
    else 0) = _
  simp only [waits_split A M F E hE]
  rw [MagicRealize.sum_sumArrow, Finset.sum_eq_single (0 : Rm × F.Lv → Bool)]
  · refine Finset.sum_congr rfl fun mc _ => ?_
    rw [wRec_inr' A M F E hE]
    rfl
  · intro mw _ hmw
    refine Finset.sum_eq_zero fun mc _ => ?_
    split_ifs
    · refine Finset.sum_eq_zero fun τ _ => ?_
      have : (Sum.elim mw mc ∘ Sum.inl) = mw := rfl
      rw [this, waits_skprod_ne A M F E mw hmw]
      simp
    · rfl
  · simp

end Level0

/-! ### The threshold theorem with distilled magic states -/

section Main

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

/-- **The malignant sets at the level `0`**: every single location of the composite other than
an input wait, and, for every magic qubit, the malignant sets of leaves of its factory. -/
noncomputable def malSet : Finset (Finset (compW A M F).C.L) :=
  (Finset.univ.image fun l : (comp A M F).C.L => ({Sum.inr l} : Finset (compW A M F).C.L)) ∪
    Finset.univ.biUnion fun r : Rm => F.mal.image fun S =>
      S.map ⟨fun x => (Sum.inl (r, x) : (compW A M F).C.L), fun _ _ h =>
        (Prod.mk.inj (Sum.inl_injective h)).2⟩

theorem isDensity_sigmaL : IsDensity (sigmaT (Rm := Rm × F.Lv)) := isDensity_sigmaT

omit [Fintype Out] in
/-- **The ideal outcome distribution of the tower of the composite** is that of the consumer on
perfect magic states. -/
theorem comp_ideal [Finite Out] :
    (MInj.withWaits (comp A M F) (leafQ A M F)).adaptLaw
      (MInj.embed (leafQ A M F) sigmaT) = A.adaptLaw (MInj.embed M.ι sigmaT) := by
  refine (MInj.adaptLaw_withWaits (comp A M F) (leafQ A M F) _).trans ?_
  refine (congrArg (comp A M F).adaptLaw (embed_sigmaT (leafQ_injective A M F))).trans ?_
  obtain ⟨h1, h2, h3⟩ := phiT_props (leafQ_injective A M F)
  refine comp_adaptLaw A M F _ h3 (fun _ => ∅) (fun _ S hS h => ?_) (fun r x _ => h1 (r, x))
    fun q hq => h2 _ fun y e => gr_ne_inl A M F hq e
  have hc := F.card_S S hS
  rw [Finset.subset_empty.mp h, Finset.card_empty] at hc
  exact absurd hc.symm (pow_ne_zero _ two_ne_zero)

omit [Fintype Out] [DecidableEq Out] in
/-- **Causal faults of the level `0` that contain no malignant set** are on the input waits only, do
not depend on the record, and leave a set of bad leaves in every factory that is not malignant. -/
theorem faults_good {Φ : Finset (compW A M F).C.L}
    {G : ((compW A M F).C.L → Bool) → (compW A M F).C.L → Fault}
    (hconf : ∀ κ l, l ∉ Φ → G κ l = 0)
    (hcaus : ∀ κ κ' y, G κ (Sum.inl y) = G κ' (Sum.inl y))
    (hΦ : ∀ S ∈ malSet A M F, ¬ S ⊆ Φ) :
    ∃ E : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault, (∀ κ, G κ = E) ∧ (∀ l, E (.inr l) = 0) ∧
      ∀ r, ∀ S ∈ F.mal, ¬ S ⊆ Finset.univ.filter fun x => E (.inl (r, x)) ≠ 0 := by
  have hinr : ∀ l, (Sum.inr l : (compW A M F).C.L) ∉ Φ := fun l h =>
    hΦ {Sum.inr l} (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩))
      (Finset.singleton_subset_iff.mpr h)
  refine ⟨G fun _ => false, fun κ => funext fun l => ?_, fun l => hconf _ _ (hinr l),
    fun r S hS h => ?_⟩
  · rcases l with y | l
    · exact hcaus κ _ y
    · exact (hconf κ _ (hinr l)).trans (hconf _ _ (hinr l)).symm
  · refine hΦ _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩)) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    have hne := (Finset.mem_filter.mp (h hx)).2
    by_contra hn
    exact hne (hconf _ _ hn)

/-- **At the level `0`, a causal realization whose faults contain no malignant set is ideal**:
its faults are on the input waits (the raw magic states) only, do not depend on the record, and
leave at most a non-malignant set of bad leaves in every factory. -/
theorem level0_good {Φ : Finset (compW A M F).C.L}
    (G : (cn (compMagic A M F) (isDensity_sigmaL F (Rm := Rm)) 0).Real Φ)
    (hΦ : ∀ S ∈ malSet A M F, ¬ S ⊆ Φ) :
    (cn (compMagic A M F) (isDensity_sigmaL F (Rm := Rm)) 0).out G =
      (cn (compMagic A M F) (isDensity_sigmaL F (Rm := Rm)) 0).ideal := by
  obtain ⟨G, hconf, hcaus, -⟩ := G
  obtain ⟨E, hG, hE, hB⟩ := faults_good A M F hconf
    (fun κ κ' y => hcaus κ κ' (.inl y) fun i hi => absurd hi (Nat.not_lt_zero _)) hΦ
  have hG' : G = fun _ => E := funext hG
  change ((MInj.jlevel (compMagic A M F) 0).toI sigmaT).lawG G =
    ((MInj.jlevel (compMagic A M F) 0).toI sigmaT).lawG fun _ => 0
  have hlaw : ∀ E' : (Rm × F.Lv) ⊕ (comp A M F).C.L → Fault, (∀ l, E' (.inr l) = 0) →
      (∀ r, ∀ S ∈ F.mal, ¬ S ⊆ Finset.univ.filter fun x => E' (.inl (r, x)) ≠ 0) →
      ((MInj.jlevel (compMagic A M F) 0).toI sigmaT).lawG (fun _ => E') =
        A.adaptLaw (MInj.embed M.ι sigmaT) := by
    intro E' hE' hB
    funext x
    refine (lawG0_waits A M F E' hE' x).trans ?_
    obtain ⟨h1, h2, h3⟩ := uE_props A M F E'
    exact congrFun (comp_adaptLaw A M F (uE A M F E' *ᵥ phiT (leafQ A M F)) h3 _ hB h1 h2) x
  rw [hG']
  refine (hlaw E hE hB).trans (hlaw 0 (fun _ => rfl) fun r S hS h => ?_).symm
  have hc := F.card_S S hS
  have : S = ∅ := Finset.subset_empty.mp fun x hx => by simpa using h hx
  rw [this, Finset.card_empty] at hc
  exact absurd hc.symm (pow_ne_zero _ two_ne_zero)

end Main

section MainThm

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

theorem sum_union_le_of_nonneg {α : Type} [DecidableEq α] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    (s t : Finset α) : ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a :=
  le_of_add_le_of_nonneg_left (Finset.sum_union_inter).le (Finset.sum_nonneg fun a _ => hf a)

theorem sum_biUnion_le_of_nonneg {α ι : Type} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (t : ι → Finset α) :
    ∀ s : Finset ι, ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg hf _ _).trans (add_le_add le_rfl ih)

theorem sum_image_singleton {α β : Type} [DecidableEq α] [Fintype β] (g : β → α)
    (hg : Function.Injective g) (r : α → ℝ) :
    ∑ S ∈ (Finset.univ.image fun b => ({g b} : Finset α)), ∏ x ∈ S, r x = ∑ b, r (g b) := by
  rw [Finset.sum_image fun a _ b _ h => hg (Finset.singleton_inj.mp h)]
  simp

omit [Fintype Out] [DecidableEq Out] [DecidableEq Rm] in
theorem sum_biUnion_mal {α : Type} [DecidableEq α] (emb : Rm → F.Lv ↪ α) {r : α → ℝ}
    (h0 : ∀ a, 0 ≤ r a) {ε : ℝ} (hε : ∀ i x, r (emb i x) ≤ ε) (hε0 : 0 ≤ ε) :
    ∑ S ∈ Finset.univ.biUnion (fun i => F.mal.image fun S => S.map (emb i)), ∏ a ∈ S, r a ≤
      Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * ε ^ (2 ^ F.dep)) := by
  have hf : ∀ S : Finset α, 0 ≤ ∏ a ∈ S, r a := fun S => Finset.prod_nonneg fun a _ => h0 a
  refine (sum_biUnion_le_of_nonneg hf _ _).trans ?_
  calc ∑ i : Rm, ∑ S ∈ F.mal.image (fun S => S.map (emb i)), ∏ a ∈ S, r a
      ≤ ∑ _i : Rm, 105 ^ (2 ^ F.dep - 1) * ε ^ (2 ^ F.dep) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_image fun a _ b _ h => Finset.map_injective _ h]
        simp only [Finset.prod_map]
        exact F.sum_mal_le (fun x => h0 _) (fun x => hε i x) hε0
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype Out] [DecidableEq Out] in
/-- **The total rate of the malignant sets**, for the rates `c` of the locations and `ω` of the raw
magic states. -/
theorem sum_malSet_le {q : (compW A M F).C.L → ℝ} {c ω : ℝ} (h0 : ∀ l, 0 ≤ q l) (hc0 : 0 ≤ c)
    (hc : ∀ l : (comp A M F).C.L, q (Sum.inr l) ≤ c) (hω : ∀ y, q (Sum.inl y) ≤ ω)
    (hω0 : 0 ≤ ω) : ∑ S ∈ malSet A M F, ∏ l ∈ S, q l ≤
      Fintype.card (compW A M F).C.L * c +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * ω ^ (2 ^ F.dep)) := by
  have hf : ∀ S : Finset (compW A M F).C.L, 0 ≤ ∏ l ∈ S, q l := fun S =>
    Finset.prod_nonneg fun l _ => h0 l
  refine (sum_union_le_of_nonneg hf _ _).trans (add_le_add ?_ ?_)
  · refine (le_of_eq (sum_image_singleton (fun l : (comp A M F).C.L =>
      (Sum.inr l : (compW A M F).C.L)) Sum.inr_injective _)).trans ?_
    calc ∑ l : (comp A M F).C.L, q (Sum.inr l)
        ≤ ∑ _l : (comp A M F).C.L, c := Finset.sum_le_sum fun l _ => hc l
      _ = Fintype.card (comp A M F).C.L * c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card (compW A M F).C.L * c := by
          gcongr
          exact Fintype.card_le_of_injective (fun l : (comp A M F).C.L =>
            (Sum.inr l : (compW A M F).C.L)) Sum.inr_injective
  · exact sum_biUnion_mal F (fun r => ⟨fun x => (Sum.inl (r, x) : (compW A M F).C.L),
      fun _ _ h => (Prod.mk.inj (Sum.inl_injective h)).2⟩) h0
      (fun r x => hω (r, x)) hω0

omit [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm] in
theorem cRate_eq_threshold (n : ℕ) (p : ℝ) :
    MInj.cRate n p = towerThreshold * (p / towerThreshold) ^ (2 ^ n) := by
  rw [MInj.cRate_eq, towerThreshold_eq, one_div, div_inv_eq_mul, mul_comm p, inv_mul_eq_div]

/-- **The threshold theorem with magic states distilled inside the tower, under causal level
reduction.** Let `A` be a Clifford circuit with causal feed-forward consuming the magic states of
its register `M` (never prepared, first waits of minimal rank), and `F` a factory of `F.dep`
rounds of 15-to-1 distillation. Feed every magic qubit of `A` by a copy of `F` whose raw magic
states are injected at every level of the tower (`MInj.jlevel`), and let the faults of the level
`n` be causal and adversarial local stochastic of rate at most `p ≤ p_th / 2`. If the level
reductions of the tower are causal (`CausalTower`, see the module docstring), then the outcome
distribution is within `|L| p_th (p / p_th) ^ (2 ^ n) + |R| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)`
of the outcome distribution of `A` on perfect magic states `|T⟩`, `r = F.dep`. -/
theorem distill_statDist_le_of_causal (n : ℕ)
    (H : CausalTower (compMagic A M F) (isDensity_sigmaL F (Rm := Rm)) n) {I : Type} [Fintype I]
    (ν : AdvNoise (cn (compMagic A M F) (isDensity_sigmaL F (Rm := Rm)) n) I) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Fintype.card (compW A M F).C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (37 * p) ^ (2 ^ F.dep)) := by
  have hσ := isDensity_sigmaL F (Rm := Rm)
  have hK : 327645 * p ≤ 1 / 2 := by
    rw [towerThreshold_eq] at hp
    linarith
  have hideal : (cn (compMagic A M F) hσ 0).ideal = A.adaptLaw (MInj.embed M.ι sigmaT) := by
    change (MInj.jnoisy (compMagic A M F) hσ 0).ideal = _
    rw [MInj.jnoisy_zero_ideal]
    exact comp_ideal A M F
  rw [← hideal, ← credTo_out (compMagic A M F) hσ n H ν]
  refine (statDist_le_of_good _ (malSet A M F) fun i hi => level0_good A M F _ hi).trans ?_
  obtain ⟨hC, hΩ⟩ := rate_credTo (compMagic A M F) hσ n H ν hp0 (fun l _ => hν l) fun r => hν _
  set ν0 := credTo (compMagic A M F) hσ n H ν
  rw [cRate_eq_threshold] at hC
  have hT : 0 < towerThreshold := by rw [towerThreshold_eq]; norm_num
  exact sum_malSet_le A M F ν0.rate_nonneg (by positivity)
    (fun l => hC _ fun r h => Sum.inr_ne_inl h)
    (fun y => (hΩ y).trans (by have := MInj.ωRate_le n p hp0 hK; linarith)) (by positivity)

/-- **The threshold theorem with distilled magic states, physical form, under causal level
reduction**: physical Pauli faults fixed in advance (local stochastic of rate `p ≤ p_th / 2`) on
the level `n`, the controller decoding in time order. -/
theorem distill_statDist_le (n : ℕ)
    (H : CausalTower (compMagic A M F) (isDensity_sigmaL F (Rm := Rm)) n) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (MInj.jlevel (compMagic A M F) n).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    statDist (fun x => ∑ i, ν.w i *
        ((MInj.jlevel (compMagic A M F) n).toI sigmaT).physLaw (ν.real i).val x)
        (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Fintype.card (compW A M F).C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (37 * p) ^ (2 ^ F.dep)) :=
  ν.statDist_law_le (fun _ G => ((MInj.jlevel (compMagic A M F) n).toI sigmaT).physLaw G.val)
    (fun _ G => exists_cnoisy_out_eq _ (MInj.jgood_level (compMagic A M F) n)
      (isDensity_sigmaL F (Rm := Rm)) G.val G.property)
    (fun ν' hν' => distill_statDist_le_of_causal A M F n H ν' hp0 hp hν') hν

/-- **Unconditionally at the level `0`**: the composite run without encoding, under physical
local stochastic noise, is within `|L| p + |R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r)`-type bounds; here in
the form of `distill_statDist_le` at `n = 0`, whose causal hypothesis is empty. -/
theorem distill_statDist_le_zero {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (MInj.jlevel (compMagic A M F) 0).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    statDist (fun x => ∑ i, ν.w i *
        ((MInj.jlevel (compMagic A M F) 0).toI sigmaT).physLaw (ν.real i).val x)
        (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      Fintype.card (compW A M F).C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ 0)) +
        Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (37 * p) ^ (2 ^ F.dep)) :=
  distill_statDist_le A M F 0 (causalTower_zero _ _) ν hp0 hp hν

end MainThm

section Accuracy

theorem exists_mul_pow_two_pow_lt {c q ε : ℝ} (hc : 0 ≤ c) (hq0 : 0 ≤ q) (hq : q < 1)
    (hε : 0 < ε) : ∃ r : ℕ, c * q ^ (2 ^ r) < ε := by
  have ht : Filter.Tendsto (fun r : ℕ => c * q ^ r) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul c
  obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨r, lt_of_le_of_lt ?_ hr⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq.le (Nat.lt_two_pow_self).le) hc

/-- **Any target accuracy** (Theorem 10.4 with distillation, under causal level reduction): for
`0 ≤ p < p_th / 2` and `ε > 0` there are a number of rounds `r` and a level `n` with
`|L_r| p_th (p / p_th) ^ (2 ^ n) + |R| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r) < ε`, whatever the
numbers of locations `L r` of the composites with factories of `r` rounds. -/
theorem exists_depth_level {Rm : Type} [Fintype Rm] (L : ℕ → ℕ) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < towerThreshold / 2) (hε : 0 < ε) :
    ∃ r n : ℕ, (L r : ℝ) * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
      Fintype.card Rm * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r)) < ε := by
  have hth : towerThreshold = 1 / 327645 := towerThreshold_eq
  have hq : 105 * (37 * p) < 1 := by rw [hth] at hp; linarith
  obtain ⟨r, hr⟩ := exists_mul_pow_two_pow_lt (Nat.cast_nonneg (Fintype.card Rm))
    (by positivity : (0 : ℝ) ≤ 105 * (37 * p)) hq (half_pos hε)
  have hfac : (Fintype.card Rm : ℝ) * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r)) < ε / 2 := by
    refine lt_of_le_of_lt ?_ hr
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_pow (105 : ℝ) (37 * p)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (by positivity)
  have h0 : 0 ≤ p / towerThreshold := div_nonneg hp0 (by rw [hth]; norm_num)
  have h1 : p / towerThreshold < 1 := by
    rw [div_lt_one (by rw [hth]; norm_num)]
    linarith [show (0 : ℝ) < towerThreshold by rw [hth]; norm_num]
  obtain ⟨n, hn⟩ := exists_mul_pow_two_pow_lt (by rw [hth]; positivity :
    (0 : ℝ) ≤ L r * towerThreshold) h0 h1 (half_pos hε)
  refine ⟨r, n, ?_⟩
  have : (L r : ℝ) * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) =
      L r * towerThreshold * (p / towerThreshold) ^ (2 ^ n) := by ring
  linarith

end Accuracy

/-! ### Example: the `T` gate with distilled magic states -/

section Example

/-- The magic qubit of the `T` injection `MTower.tInj` (the qubit `0` is prepared by the
circuit). -/
def tMag : Unit → Fin 2 := fun _ => 1

theorem tMag_injective : Function.Injective tMag := fun _ _ _ => rfl

theorem tMag_pf (κ : Fin 6 → Bool) :
    PrepFirstH (fun l => MTower.tInj.had κ l || MTower.tInj.ph κ l) (Set.range tMag)
      MTower.tInj.C.prog :=
  ⟨Or.inl rfl, Or.inr ⟨(), rfl⟩, Or.inr ⟨(), rfl⟩, fun _ => Or.inl rfl, fun _ => Or.inl rfl,
    Or.inl rfl, trivial⟩

/-- **The magic register of the `T` injection**: its magic qubit, with an input wait. -/
noncomputable def tMagicD : MInj.MagicIn (MInj.withWaits MTower.tInj tMag) Unit :=
  MInj.MagicIn.ofWaits MTower.tInj tMag_injective tMag_pf

theorem tPhase_sq : tPhase ^ 2 = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
  have h : tPhase ^ 2 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [tPhase, sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  ring

/-- **`|0⟩ ⊗ |T⟩` is the input `MTower.rhoA` of the `T` injection** (up to a global phase of the
state vector). -/
theorem embed_tMag : MInj.embed tMag sigmaT = MTower.rhoA := by
  rw [embed_sigmaT tMag_injective, MTower.rhoA]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hφ : phiT tMag = fun u => tPhase⁻¹ * MTower.psiA u := by
    funext u
    have hu : u = ![u 0, u 1] := by
      funext i
      fin_cases i <;> rfl
    have hc : (∀ q, (∀ r, tMag r ≠ q) → u q = 0) ↔ u 0 = 0 := by
      constructor
      · intro h
        exact h 0 fun _ e => absurd e (by simp [tMag])
      · intro h q hq
        fin_cases q
        · exact h
        · exact absurd rfl (hq ())
    unfold phiT
    rcases F2.eq_zero_or_eq_one (u 0) with h0 | h0
    · rw [ite_eq_left (hc.mpr h0), Fintype.prod_unique]
      change magicStateT (u 1) = _
      rcases F2.eq_zero_or_eq_one (u 1) with h1 | h1
      · have : u = MTower.s00 := by rw [hu, h0, h1]; rfl
        rw [h1, magicStateT_zero, this, MTower.psiA, ite_eq_left rfl, invSqrt2]
        push_cast
        ring
      · have : u = MTower.s01 := by rw [hu, h0, h1]; rfl
        rw [h1, magicStateT_one, this, MTower.psiA,
          ite_eq_right (by decide : MTower.s01 ≠ MTower.s00), ite_eq_left rfl, invSqrt2]
        have key : tPhase ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 + Complex.I) / 2 := by
          rw [tPhase_sq]
          field_simp
          push_cast
          ring
        calc tPhase * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            = tPhase⁻¹ * (tPhase ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              field_simp [tPhase_ne_zero]
          _ = _ := by rw [key]
    · rw [ite_eq_right fun h => absurd (hc.mp h) (by rw [h0]; decide)]
      have h1 : u ≠ MTower.s00 := fun e => by rw [e] at h0; exact absurd h0 (by decide)
      have h2' : u ≠ MTower.s01 := fun e => by rw [e] at h0; exact absurd h0 (by decide)
      rw [MTower.psiA, ite_eq_right h1, ite_eq_right h2', mul_zero]
  rw [hφ]
  ext i j
  simp only [vecMulVec_apply, Pi.star_apply, star_mul']
  have hc : star tPhase⁻¹ = tPhase := by
    rw [star_inv₀, Complex.star_def, star_tPhase, inv_inv]
  rw [hc]
  have := inv_mul_cancel₀ tPhase_ne_zero
  linear_combination (MTower.psiA i * star (MTower.psiA j)) * this

/-- The law of the `T` injection on the distilled magic state. -/
theorem tInj_waits_adaptLaw :
    (MInj.withWaits MTower.tInj tMag).adaptLaw (MInj.embed tMagicD.ι sigmaT) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 :=
  (MInj.adaptLaw_withWaits MTower.tInj tMag _).trans
    ((congrArg MTower.tInj.adaptLaw embed_tMag).trans MTower.tInj_adaptLaw)

/-- **The `T` gate with magic states distilled inside the tower, under causal level reduction**:
the magic state of the `T` injection is produced by `r` rounds of 15-to-1 distillation from raw
states injected at every level. For `0 ≤ p ≤ p_th / 2` the physical outcome distribution of the
level `n` is within `|L| p_th (p / p_th) ^ (2 ^ n) + 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of
`((2 + √2) / 4, (2 - √2) / 4)`, the statistics of `T† |+⟩` measured in the `X` basis. -/
theorem tInj_distilled_statDist_le (r n : ℕ)
    (H : CausalTower (compMagic (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
      (isDensity_sigmaL (Fac.depth r) (Rm := Unit)) n) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (MInj.jlevel (compMagic (MInj.withWaits MTower.tInj tMag) tMagicD
      (Fac.depth r)) n).B) I) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist (fun x => ∑ i, ν.w i * ((MInj.jlevel (compMagic (MInj.withWaits MTower.tInj tMag)
        tMagicD (Fac.depth r)) n).toI sigmaT).physLaw (ν.real i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      Fintype.card (compW (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r)).C.L *
          (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r) := by
  have h := distill_statDist_le _ tMagicD (Fac.depth r) n H ν hp0 hp hν
  have e : (MInj.withWaits MTower.tInj tMag).adaptLaw (MInj.embed tMagicD.ι sigmaT) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 :=
    (MInj.adaptLaw_withWaits MTower.tInj tMag _).trans
      ((congrArg MTower.tInj.adaptLaw embed_tMag).trans MTower.tInj_adaptLaw)
  rw [e, Fac.dep_depth] at h
  simpa using h

/-- **The `T` gate with distilled magic states at the level `0`**, unconditionally (the causal
hypothesis is empty at `n = 0`). -/
theorem tInj_distilled_statDist_le_zero (r : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (MInj.jlevel (compMagic (MInj.withWaits MTower.tInj tMag) tMagicD
      (Fac.depth r)) 0).B) I) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist (fun x => ∑ i, ν.w i * ((MInj.jlevel (compMagic (MInj.withWaits MTower.tInj tMag)
        tMagicD (Fac.depth r)) 0).toI sigmaT).physLaw (ν.real i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      Fintype.card (compW (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r)).C.L *
          (towerThreshold * (p / towerThreshold) ^ (2 ^ 0)) +
        105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r) :=
  tInj_distilled_statDist_le r 0 (causalTower_zero _ _) ν hp0 hp hν

end Example

end DistillTower
