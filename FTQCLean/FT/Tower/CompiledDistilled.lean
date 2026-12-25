/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CausalTower
import FTQCLean.FT.Tower.MagicCompiledRealized

/-!
# The compiled circuit with its magic states distilled inside the tower

`FTQCLean.FT.Tower.MagicCompiledRealized` proved the end-to-end compiled theorem (any target
unitary circuit to accuracy `ε`, Solovay–Kitaev or `NormEquationHyp`) on the tower `MTower`, whose
magic states are a noiseless input encoded `l` times. `FTQCLean.FT.Tower.CausalTower` proved the
threshold theorem with the magic states distilled inside the tower (`CTower.distill_statDist_le`,
no noiseless magic state, no hypothesis on the levels) for a Clifford circuit with causal
feed-forward and a magic register. This file recomposes the compiled theorem over the distilled
tower (Gottesman, Theorem 10.4 with Sections 13.2–13.4, 14.7 and 15.1.2).

## The physical circuit

For a word of gate symbols `g : Fin k → MagicRealize.RGate ι` (Hadamard, `T`, `T†`, `CNOT`):

* `CDist.pcirc g`: `|0⟩` prepared on the register and on the ancillas of the Hadamard gates and
  `CNOT`s (`CDist.prepPre`, a measurement-free prefix, `CDist.withPre`), then
  `MagicRealize.circ g` (every `T`, `T†` by injection with an outcome-controlled `S`, `S†`).
  `CDist.ccirc g`: with an input wait on every magic qubit (the ancillas of the injections,
  `CDist.tQ`); `CDist.cmag g`: its magic register (`MInj.MagicIn.ofWaits`, every gate acting on a
  magic or a prepared qubit, `CDist.pcirc_pf`).
* `CDist.dlev gl r n`: the level `n` of the tower with injection (`MInj.jlevel`) of the composite
  `DistillTower.compW` of the consumer `ccirc gl.get` with one `r`-round 15-to-1 factory
  (`DistillTower.Fac.depth r`) per magic qubit, the raw magic states injected at every level.
  The only quantum inputs are the raw states `|T⟩` at the inputs of their (noisy) injection
  encoders; every other qubit is prepared by a location before it is used.

## Main statements

* `CDist.adaptLaw_withPre`, `CDist.trace_back_prepPre`: preparations of `|0⟩` on qubits in `|0⟩`
  change no ideal outcome distribution.
* `CDist.adaptLaw_ccirc_word` (**the ideal law of the consumer**): on perfect magic states the
  consumer has the measurement distribution `born (w |0…0⟩)` of the word
  (`CDist.embed_tQ`: `|T⟩` is `MagicRealize.magA` up to the phase `e^{-iπ/8}`).
* `CDist.card_dlevel_le` (**resources**): the level `n` has at most
  `450 ^ n (20 · 15 ^ r k + 4 k + 2 |ι|)` locations (`CDist.locB`); `CDist.card_jlevel_le` (any
  tower with injection: `450 ^ n (|L| + |R|)`), `CDist.card_Lv_depth` (`15 ^ r` raw states per
  factory), `CDist.card_L_depth` (`245 (15 ^ r - 1) / 14` locations per factory).
* `CDist.word_distilled_statDist_le`: for `p ≤ p_th / 2`, the physical outcome distribution of
  `dlev gl r n` is within `(20 · 15 ^ r k + 4 k + 2 |ι|) p_th (p / p_th) ^ (2 ^ n) +
  k 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of `born (w |0…0⟩)`, `k = |gl|`.
* `CDist.compiled_distilled_of_compiler`, `CDist.compiled_distilled` (Solovay–Kitaev,
  unconditional), `CDist.compiled_distilled_log` (under `NormEquationHyp`): for every circuit of
  `T` gates `Vᵢ ∈ U(2^|κ|)` on a register `ι` and `ε ∈ (0, 1]`, the compiled word `gl`
  (`|gl| ≤ T K log^κ (2T/ε)`, resp. `T K log (2T/ε)`), and every `r`, `n`, `p ≤ p_th / 2`, the
  physical output distribution is within `ε / 2` plus the bound above of `born (V |0…0⟩)`.
* `CDist.compiled_distilled_level_of_compiler`, `CDist.compiled_distilled_level`,
  `CDist.compiled_distilled_level_log` (**end to end**): for every `p < p_th / 2` there are `r`
  and `n` such that every local stochastic Pauli noise of rate at most `p` on the level `n`
  gives an output distribution within `ε` of `born (V |0…0⟩)`, with at most
  `450 ^ n (20 · 15 ^ r |gl| + 4 |gl| + 2 |ι|)` locations.
* `CDist.hth_distilled_lt` (non-vacuity): `H T H` on `|0⟩` with its magic state distilled inside
  the tower reproduces the non-Clifford statistic `cos² (π/8) = (2 + √2)/4` to any accuracy.

## Restrictions

* Pauli faults (local stochastic, fixed in advance); CP faults are not covered. The threshold is
  `p_th / 2 = 1 / 655290` (`CTower.distill_lt`). The faults inside the factories are
  union-bounded at the level `0`, as in `DistillTower`.
* The input is `|0…0⟩` (prepared); the target is `born (V |0…0⟩)`. The outcome is the `Z`
  measurement of the whole register at the end. Sequential circuits, three locations per gate.
* In the end-to-end theorems `r` and `n` come from `DistillTower.exists_depth_level`: first `r`
  with `k (105 · 37 p) ^ (2 ^ r) < ε / 4`, then `n` with
  `locB r k |ι| p_th (p / p_th) ^ (2 ^ n) < ε / 4`; the explicit bound holds for every `r`, `n`.

## The nearest-neighbour version

This is now done in `FTQCLean.FT.Tower.DistilledLocal` (`DLocal.local_distill_lt`,
`DLocal.compiled_local_distilled_level`). The analysis below records why the earlier local tower
did not compose directly.

The two-line local tower of `FTQCLean.FT.Tower.MagicLocal` (`MLocal.mtower`,
`MLocal.localize_magic_toleratesRate`) does **not** compose with `DistillTower.comp` and
`MInj.jlevel` as it stands. Precisely:

1. **Placement of the injection levels.** `MLocal.MPlaced.step` converts `FT` of an `MTower` level
   (`MLocal.stepM`, an `ILevel` with an encoded input moved to the data sites by
   `MLocal.transport`). A local version of `MInj.JLevel.next` would convert
   `preCat (sft (fixT B regT)) (injPre …)`, the 18-location injection encoders (`MInj.epre`,
   whose `CNOT`s inside a block are not converted anywhere) included, with the raw states on the
   sites of the encoder inputs, and re-establish `MInj.JGood` (first waits `FirstOn` of the register
   qubits, `PrepFirstH`, ranks of the owners) for the converted program.
2. **Causality of the conversion.** `MLocal.exists_convI_law` produces the faults of the
   converted level slice by slice by `choose` (from `MLocal.bornLawI_conv` and
   `QLocal.exists_frec_conv`), so they are not known to be causal (`DistillTower.CausalG`), which
   the distillation at the level `0` needs (see `DistillTower`). An explicit construction of the
   block frames of the converted circuit as functions of the faults of earlier blocks and of the
   flags of the slice, proved causal as `CFrame.simG_local` does for Lemma 14.5, is missing.
3. **The level `0`.** The factories (`DistillCircuit`, `CNOT`s across the 15-qubit code block) and
   the consumer would have to be placed on the lines, with `DistillTower.level0_good` and the
   union bound `DistillTower.malSet` carried through the conversion fibers (`MLocal.blockA`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2–13.4, 14.7 (Theorem 14.7), 15.1.2 and Theorem 10.4.
-/

open Matrix Finset

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace CDist

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize MagicTwirl
  GateTeleportation CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

/-! ### A prefix of preparations -/

section Prefix

variable {Out : Type}

/-- **A circuit with feed-forward preceded by a measurement-free prefix** `E`: the locations of
the prefix have rank `0` and no Hadamard or phase flag, those of the circuit their rank plus one.
`MInj.withWaits A ι` is `withPre A (MInj.waitPre ι)`. -/
noncomputable def withPre (A : FCircuit Out) (E : Pre A.C.Q) : FCircuit Out where
  C := preCat A.C E
  had κ := Sum.elim (fun _ => false) (A.had (κ ∘ Sum.inr))
  ph κ := Sum.elim (fun _ => false) (A.ph (κ ∘ Sum.inr))
  rk := Sum.elim (fun _ => 0) fun l => A.rk l + 1
  causal :=
    { sorted := by
        refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
        · exact List.pairwise_map.mpr (List.pairwise_of_forall_mem_list fun _ _ _ _ => le_rfl)
        · exact List.pairwise_map.mpr (A.causal.sorted.imp fun h => Nat.add_le_add_right h 1)
        · intro a ha b _
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
          exact Nat.zero_le _
      flags := fun κ κ' s h => by
        rcases s with x | l
        · exact ⟨rfl, rfl⟩
        · exact A.causal.flags (κ ∘ Sum.inr) (κ' ∘ Sum.inr) l fun j hj =>
            h (Sum.inr j) (Nat.succ_lt_succ hj) }

/-- **A prefix invisible on the input changes no ideal outcome distribution**: if the Heisenberg
evolution through the fault-free prefix `E` has the same expectations on `ρ` as the operator
itself, then `withPre A E` has the outcome distribution of `A` on `ρ`. -/
theorem adaptLaw_withPre [DecidableEq Out] (A : FCircuit Out) (E : Pre A.C.Q)
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
    (hE : ∀ W, (trace (ρ * pmatO (E.back 0 W))).re = (trace (ρ * pmatO W)).re) :
    (withPre A E).adaptLaw ρ = A.adaptLaw ρ := by
  funext x
  unfold FCircuit.adaptLaw
  have hr : ∀ κ : E.Lp ⊕ A.C.L → Bool,
      recDistI (reflag (withPre A E).C ((withPre A E).had κ) ((withPre A E).ph κ)
        (withPre A E).C.readout) ρ 0 =
      liftR (reflag A.C (A.had (κ ∘ Sum.inr)) (A.ph (κ ∘ Sum.inr)) A.C.readout) E
        (recDistI (reflag A.C (A.had (κ ∘ Sum.inr)) (A.ph (κ ∘ Sum.inr)) A.C.readout) ρ 0) :=
    fun κ => recDistI_preCat (reflag A.C (A.had (κ ∘ Sum.inr)) (A.ph (κ ∘ Sum.inr))
      A.C.readout) E ρ 0 ρ 0 fun c => hE _
  refine (Finset.sum_congr rfl fun κ _ => congrArg
    (fun z => if (withPre A E).C.readout κ = x then z else (0 : ℝ))
      (congrFun (hr κ) κ)).trans ?_
  unfold MInj.liftR
  change (∑ κ : E.Lp ⊕ A.C.L → Bool, if A.C.readout (κ ∘ Sum.inr) = x then
    (if κ ∘ Sum.inl = 0 then recDistI (reflag A.C (A.had (κ ∘ Sum.inr)) (A.ph (κ ∘ Sum.inr))
      A.C.readout) ρ 0 (κ ∘ Sum.inr) else 0) else 0) = _
  rw [← (Equiv.sumArrowEquivProdArrow E.Lp A.C.L Bool).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single (0 : E.Lp → Bool)]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp A.C.L Bool).symm (0, r)) ∘ Sum.inl = 0 := by
      funext l; rfl
    have e2 : ((Equiv.sumArrowEquivProdArrow E.Lp A.C.L Bool).symm (0, r)) ∘ Sum.inr = r := by
      funext l; rfl
    change (if A.C.readout (_ ∘ Sum.inr) = x then _ else _) = _
    simp only [e1, e2, ↓reduceIte]
    rfl
  · intro b _ hb
    refine Finset.sum_eq_zero fun r _ => ?_
    have e1 : ((Equiv.sumArrowEquivProdArrow E.Lp A.C.L Bool).symm (b, r)) ∘ Sum.inl = b := by
      funext l; rfl
    simp [e1, hb]
  · simp

end Prefix

/-! ### Preparations of `|0⟩` on qubits already in `|0⟩` -/

section Prep

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The preparation prefix**: `|0⟩` prepared on every qubit `ι p`. -/
noncomputable def prepPre {P : Type} [Fintype P] [DecidableEq P] (ι : P → Q) : Pre Q where
  Lp := P
  prog := (Finset.univ : Finset P).toList.map fun p => (p, .prep (ι p))
  nodup := by
    rw [List.map_map]
    exact (Finset.nodup_toList _).map fun _ _ h => h
  complete := fun p => by
    rw [List.map_map]
    exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩
  basis _ := false
  noMeas := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    rfl

theorem trace_vecMulVec_mul (φ : (Q → F2) → ℂ) (M : Matrix (Q → F2) (Q → F2) ℂ) :
    trace (vecMulVec φ (star φ) * M) = star φ ⬝ᵥ (M *ᵥ φ) := by
  simp only [trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  ring

theorem pmat_mulVec_update {φ : (Q → F2) → ℂ} {q : Q} (hφ : ZeroAt φ q) {u : Q → Bool}
    (hu : u q = false) (v : Q → Bool) :
    pmat (toF u) (toF (Function.update v q false)) *ᵥ φ = pmat (toF u) (toF v) *ᵥ φ := by
  funext σ
  rw [DistillTower.pmat_mulVec_apply, DistillTower.pmat_mulVec_apply]
  by_cases h : (σ + toF u) q = 0
  · congr 2
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y = q
    · subst hy
      rw [h, mul_zero, mul_zero]
    · simp [Function.update_of_ne hy]
  · rw [hφ _ h, mul_zero, mul_zero]

theorem dot_pmat_mulVec_eq_zero {φ : (Q → F2) → ℂ} {q : Q} (hφ : ZeroAt φ q) {u : Q → Bool}
    (hu : u q = true) (v : Q → Bool) : star φ ⬝ᵥ (pmat (toF u) (toF v) *ᵥ φ) = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [DistillTower.pmat_mulVec_apply]
  by_cases hσ : σ q = 0
  · have h : (σ + toF u) q ≠ 0 := by
      simp only [Pi.add_apply, toF_apply, hσ, hu, bf_true, zero_add]
      decide
    rw [hφ _ h, mul_zero, mul_zero]
  · simp [hφ _ hσ]

/-- **A preparation of `|0⟩` on a qubit in `|0⟩`, in the Heisenberg picture, is invisible**: on a
pure state vanishing off `τ q = 0`, the fault-free Heisenberg step of the preparation of `q` has
the expectations of the operator itself. -/
theorem trace_sstep_prep {φ : (Q → F2) → ℂ} {q : Q} (hφ : ZeroAt φ q) (W : PW Q) :
    trace (vecMulVec φ (star φ) *
      pmatO (W.bind (sstep false false false false false (.prep q) 0))) =
      trace (vecMulVec φ (star φ) * pmatO W) := by
  rcases W with _ | ⟨k, u, v⟩
  · rfl
  have h0 : (false + ((0 : Q → Bool) ⬝ᵥ u + v ⬝ᵥ 0 +
      (false && measFlip false (Op.prep q) 0)) : Bool) = false := by
    simp [dotProduct]
  simp only [Option.bind_some, sstep, hstep, hbase, fsgn, faultX_zero, faultZ_zero, h0,
    Bool.false_eq_true, ↓reduceIte]
  rw [trace_vecMulVec_mul, trace_vecMulVec_mul]
  cases hu : u q
  · simp only [Bool.false_eq_true, ↓reduceIte, liftW_some, pmatO, pmat4, sgn4, add_zero,
      Matrix.smul_mulVec, dotProduct_smul, pmat_mulVec_update hφ hu]
  · simp only [↓reduceIte, liftW_none, pmatO, pmat4, Matrix.smul_mulVec, dotProduct_smul,
      dot_pmat_mulVec_eq_zero hφ hu, smul_zero, Matrix.zero_mulVec, dotProduct_zero]

/-- **Preparations of `|0⟩` on qubits in `|0⟩` are invisible**, for a program of preparations. -/
theorem trace_sback_preps {L : Type} {φ : (Q → F2) → ℂ} (β : L → Bool) (hβ : ∀ l, β l = false) :
    ∀ (P : List (L × Op Q)), (∀ x ∈ P, ∃ q, x.2 = .prep q ∧ ZeroAt φ q) → ∀ W : PW Q,
      trace (vecMulVec φ (star φ) * pmatO (sback β (fun _ => false) (fun _ => false)
        (fun _ => false) 0 0 P W)) = trace (vecMulVec φ (star φ) * pmatO W)
  | [], _, _ => rfl
  | x :: P, h, W => by
    obtain ⟨q, hq, hz⟩ := h x List.mem_cons_self
    obtain ⟨l, op⟩ := x
    simp only at hq
    subst hq
    rw [sback_cons, hβ l]
    exact (trace_sstep_prep hz _).trans
      (trace_sback_preps β hβ P (fun y hy => h y (List.mem_cons_of_mem _ hy)) W)

/-- **The preparation prefix is invisible on a pure state in `|0⟩` on the prepared qubits.** -/
theorem trace_back_prepPre {P : Type} [Fintype P] [DecidableEq P] (ι : P → Q)
    {φ : (Q → F2) → ℂ} (hφ : ∀ p, ZeroAt φ (ι p)) (W : PW Q) :
    trace (vecMulVec φ (star φ) * pmatO ((prepPre ι).back 0 W)) =
      trace (vecMulVec φ (star φ) * pmatO W) :=
  trace_sback_preps _ (fun _ => rfl) _ (fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, rfl, hφ p⟩) W

end Prep

/-! ### Prepared circuits -/

/-- A circuit whose qubits are prepared, except the magic qubits `S`. -/
theorem prepPre_pf {Out : Type} (A : FCircuit Out) {P : Type} [Fintype P] [DecidableEq P]
    (p : P → A.C.Q) {S : Set A.C.Q} (hS : ∀ q, q ∈ S ∨ ∃ x, p x = q)
    (κ : (withPre A (prepPre p)).C.L → Bool) :
    PrepFirstH (fun l => (withPre A (prepPre p)).had κ l || (withPre A (prepPre p)).ph κ l) S
      (withPre A (prepPre p)).C.prog := by
  have e : (withPre A (prepPre p)).C.prog = (prepPre p).prog.map (fun x => (Sum.inl x.1, x.2)) ++
      A.C.prog.map (fun x => (Sum.inr x.1, x.2)) := rfl
  rw [e]
  refine PrepFirstH.append (prepFirstH_preps _ fun x hx => ?_)
    ((MInj.prepFirstH_univ _ _).mono fun q _ => (hS q).imp_right ?_)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Sum.inl x, List.mem_map.mpr ⟨(x, .prep (p x)),
      List.mem_map.mpr ⟨x, mem_toList.mpr (mem_univ x), rfl⟩, rfl⟩⟩

/-! ### The realized word with its register prepared and its magic register -/

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The gates of the word realized by injection (`T` and `T†`): their ancillas are the magic
qubits. -/
abbrev TIdx := {i : Fin k // (g i).isT = true}

/-- The other gates (Hadamard gates and `CNOT`s): their ancillas are idle. -/
abbrev CIdx := {i : Fin k // ¬ (g i).isT = true}

/-- **The magic qubits**: the ancillas of the injections. -/
def tQ (i : TIdx g) : ι ⊕ Fin k := .inr i.val

omit [Fintype ι] [DecidableEq ι] in
theorem tQ_injective : Function.Injective (tQ g) := fun _ _ h =>
  Subtype.ext (Sum.inr_injective h)

/-- **The prepared qubits**: the register and the ancillas of the other gates. -/
def pQ : ι ⊕ CIdx g → ι ⊕ Fin k := Sum.elim Sum.inl fun i => .inr i.val

omit [Fintype ι] [DecidableEq ι] in
theorem pQ_notMem (x : ι ⊕ CIdx g) (r : TIdx g) : tQ g r ≠ pQ g x := by
  rcases x with j | ⟨i, hi⟩
  · exact Sum.inr_ne_inl
  · intro h
    have e : r.val = i := Sum.inr_injective h
    exact hi (e ▸ r.property)

omit [Fintype ι] [DecidableEq ι] in
theorem mem_tQ_or_pQ (q : ι ⊕ Fin k) : q ∈ Set.range (tQ g) ∨ ∃ x, pQ g x = q := by
  rcases q with j | i
  · exact Or.inr ⟨.inl j, rfl⟩
  · by_cases hi : (g i).isT = true
    · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inr ⟨.inr ⟨i, hi⟩, rfl⟩

/-- **The circuit of the word with its qubits prepared**: `|0⟩` prepared on the register and on
the ancillas of the Hadamard gates and `CNOT`s, then `MagicRealize.circ g`. -/
noncomputable def pcirc : FCircuit (ι → F2) := withPre (circ g) (prepPre (pQ g))

/-- **The consumer**: `pcirc g` with an input wait on every magic qubit. -/
noncomputable def ccirc : FCircuit (ι → F2) := withWaits (pcirc g) (tQ g)

/-- **Every gate acts on a magic qubit or on a prepared qubit.** -/
theorem pcirc_pf (κ : (pcirc g).C.L → Bool) :
    PrepFirstH (fun l => (pcirc g).had κ l || (pcirc g).ph κ l) (Set.range (tQ g))
      (pcirc g).C.prog :=
  prepPre_pf (circ g) (pQ g) (mem_tQ_or_pQ g) κ

/-- **The magic register of the word**: the ancillas of the injections, each with an input
wait. -/
noncomputable def cmag : MagicIn (ccirc g) (TIdx g) :=
  MagicIn.ofWaits (pcirc g) (tQ_injective g) (pcirc_pf g)

end Word

/-! ### The ideal law of the consumer on perfect magic states -/

section Law

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The basis vector `|0…0⟩` of the register. -/
noncomputable def ket0 : (ι → F2) → ℂ := fun u => if u = 0 then 1 else 0

theorem tPhase_mul_self : tPhase * tPhase = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
  rw [tPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `|T⟩ = T |+⟩` is the magic state `|A⟩` of `MagicRealize` up to the phase `e^{-iπ/8}`. -/
theorem magicStateT_eq (a : F2) :
    GateTeleportation.magicStateT a = tPhase⁻¹ * magA a := by
  rcases DistillCircuit.F2_cases a with rfl | rfl
  · simp only [magicStateT_zero, magA, invSqrt2, ↓reduceIte]
    ring
  · simp only [magicStateT_one, magA, invSqrt2, one_ne_zero, ↓reduceIte, ← tPhase_mul_self]
    field_simp [tPhase_ne_zero]

theorem phiT_tQ (u : ι ⊕ Fin k → F2) :
    phiT (tQ g) u = (tPhase⁻¹) ^ Fintype.card (TIdx g) * psi0 g ket0 u := by
  unfold phiT psi0 MagicRealize.pst
  split_ifs with hc
  · have h1 : (fun q => u (Sum.inl q)) = 0 := funext fun j => hc _ fun r => Sum.inr_ne_inl
    have h2 : ∀ i : CIdx g, nu0 g i.val (u (Sum.inr i.val)) = 1 := fun ⟨i, hi⟩ => by
      have : u (Sum.inr i) = 0 := hc _ fun r e => hi (Sum.inr_injective e ▸ r.property)
      simp [nu0, hi, this]
    rw [ket0, ite_eq_left h1, one_mul,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i => (g i).isT = true),
      Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_const_one, mul_one]
    have h3 : ∀ i : TIdx g, nu0 g i.val (u (Sum.inr i.val)) = magA (u (Sum.inr i.val)) :=
      fun ⟨i, hi⟩ => by simp [nu0, hi]
    rw [Finset.prod_congr rfl fun i _ => h3 i, Finset.prod_congr rfl fun i _ =>
      magicStateT_eq (u (tQ g i)), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rfl
  · push Not at hc
    obtain ⟨q, hq, hu⟩ := hc
    symm
    refine mul_eq_zero_of_right _ ?_
    rcases q with j | i
    · refine mul_eq_zero_of_left ?_ _
      rw [ket0, ite_eq_right fun h => hu (congrFun h j)]
    · have hi : ¬ (g i).isT = true := fun h => hq ⟨i, h⟩ rfl
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      simp [nu0, hi, hu]

omit [DecidableEq ι] in
/-- **Perfect magic states on the magic qubits, `|0⟩` elsewhere, is the input `|0…0⟩ ⊗ |A⟩…` of
`MagicRealize.circ`.** -/
theorem embed_tQ : embed (tQ g) sigmaT = inp g ket0 := by
  classical
  rw [embed_sigmaT (tQ_injective g), inp]
  have hφ : phiT (tQ g) = (tPhase⁻¹) ^ Fintype.card (TIdx g) • psi0 g ket0 := funext (phiT_tQ g)
  have hc : (tPhase⁻¹) ^ Fintype.card (TIdx g) * star ((tPhase⁻¹) ^ Fintype.card (TIdx g)) = 1 := by
    rw [star_pow, ← mul_pow, star_inv₀, Complex.star_def, MagicTwirl.star_tPhase, inv_inv,
      inv_mul_cancel₀ MagicTwirl.tPhase_ne_zero, one_pow]
  rw [hφ, star_smul, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm (star _), hc, one_mul]

theorem zeroAt_phiT (x : ι ⊕ CIdx g) : ZeroAt (phiT (tQ g)) (pQ g x) := by
  intro τ hτ
  unfold phiT
  exact ite_eq_right fun h => hτ (h _ fun r => pQ_notMem g x r)

/-- **The ideal law of the consumer**: on perfect magic states `|T⟩` on its magic qubits and
`|0⟩` elsewhere, the consumer (the preparations, the input waits and `circ g`) has the outcome
distribution of `circ g` on `|0…0⟩ ⊗ |A⟩…`. -/
theorem adaptLaw_ccirc :
    (ccirc g).adaptLaw (embed (tQ g) sigmaT) = (circ g).adaptLaw (inp g ket0) := by
  have h1 := adaptLaw_withWaits (pcirc g) (tQ g) (embed (tQ g) sigmaT)
  have e : (embed (tQ g) sigmaT : Matrix ((circ g).C.Q → F2) ((circ g).C.Q → F2) ℂ) =
      vecMulVec (phiT (tQ g)) (star (phiT (tQ g))) := embed_sigmaT (tQ_injective g)
  have h2 := adaptLaw_withPre (circ g) (prepPre (pQ g)) (embed (tQ g) sigmaT) fun W => by
    rw [e]
    exact congrArg Complex.re (trace_back_prepPre (Q := (circ g).C.Q) _ (zeroAt_phiT g) W)
  exact h1.trans (h2.trans (congrArg (circ g).adaptLaw (embed_tQ g)))

/-- **The ideal law of the consumer of a word**: the measurement distribution of the word applied
to `|0…0⟩`. -/
theorem adaptLaw_ccirc_word (gl : List (RGate ι)) :
    (ccirc gl.get).adaptLaw (embed (tQ gl.get) sigmaT) =
      born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)) := by
  rw [adaptLaw_ccirc, ← adaptLaw_word]
  congr 2
  funext u
  simp [ket0]

end Law

/-! ### Resources -/

section Count

/-- **The locations of the tower with injection**: the level `n` has at most
`450 ^ n (|L| + |R|) - |R|` locations (`FT` multiplies by at most `450`, and every level adds the
`18 |R|` locations of the injection encoders). -/
theorem card_jlevel_le {Out R : Type} [Fintype R] [DecidableEq R] {A : FCircuit Out}
    (M : MagicIn A R) : ∀ n, Fintype.card (jlevel M n).B.L + Fintype.card R ≤
      450 ^ n * (Fintype.card A.C.L + Fintype.card R)
  | 0 => by
    change Fintype.card A.C.L + _ ≤ _
    simp
  | n + 1 => by
    have ih := card_jlevel_le M n
    have hs := card_sft_le (fixT (jlevel M n).B (jlevel M n).regT)
    have e : Fintype.card (jlevel M (n + 1)).B.L = Fintype.card (R × Fin 18) +
        Fintype.card (sft (fixT (jlevel M n).B (jlevel M n).regT)).L := by
      change Fintype.card ((R × Fin 18) ⊕ (sft (fixT (jlevel M n).B (jlevel M n).regT)).L) = _
      exact Fintype.card_sum
    have e2 : Fintype.card (fixT (jlevel M n).B (jlevel M n).regT).L =
        Fintype.card (jlevel M n).B.L := rfl
    rw [e, Fintype.card_prod, Fintype.card_fin, pow_succ]
    rw [e2] at hs
    nlinarith

/-- The fifteen points of the `[[15, 1, 3]]` code. -/
theorem card_Q15 : Fintype.card {x : Fin 4 → ZMod 2 // x ≠ 0} = 15 := by decide

set_option maxRecDepth 100000 in
/-- The `245` locations of the distillation gadget. -/
theorem card_DL : Fintype.card DistillCircuit.DL = 245 := by decide

/-- **The raw magic states of `r` rounds of distillation**: `15 ^ r`. -/
theorem card_Lv_depth : ∀ r, Fintype.card (Fac.depth r).Lv = 15 ^ r
  | 0 => rfl
  | r + 1 => by
    change Fintype.card ({x : Fin 4 → ZMod 2 // x ≠ 0} × (Fac.depth r).Lv) = _
    rw [Fintype.card_prod, card_Q15, card_Lv_depth r, pow_succ, mul_comm]

/-- **The locations of `r` rounds of distillation**: `245 (15 ^ r - 1) / 14`. -/
theorem card_L_depth : ∀ r, 14 * Fintype.card (Fac.depth r).L + 245 = 245 * 15 ^ r
  | 0 => rfl
  | r + 1 => by
    have ih := card_L_depth r
    have e : Fintype.card (Fac.depth (r + 1)).L =
        15 * Fintype.card (Fac.depth r).L + 245 := by
      change Fintype.card ({x : Fin 4 → ZMod 2 // x ≠ 0} × (Fac.depth r).L ⊕ DistillCircuit.DL) = _
      rw [Fintype.card_sum, Fintype.card_prod, card_Q15, card_DL]
    rw [e, pow_succ]
    linarith

theorem card_compW {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
    (M : MagicIn A Rm) (F : Fac) : Fintype.card (compW A M F).C.L =
      Fintype.card Rm * Fintype.card F.Lv +
        (Fintype.card Rm * Fintype.card F.L + Fintype.card A.C.L) := by
  change Fintype.card ((Rm × F.Lv) ⊕ ((Rm × F.L) ⊕ A.C.L)) = _
  simp only [Fintype.card_sum, Fintype.card_prod]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

omit [Fintype ι] [DecidableEq ι] in
theorem card_TIdx_le : Fintype.card (TIdx g) ≤ k :=
  (Fintype.card_subtype_le _).trans (Fintype.card_fin k).le

/-- **The locations of the consumer**: the `3 k + |ι|` of `circ g`, one preparation per register
qubit and per ancilla of a Hadamard gate or `CNOT`, one input wait per magic qubit. -/
theorem card_ccirc_L : Fintype.card (ccirc g).C.L = 4 * k + 2 * Fintype.card ι := by
  change Fintype.card (TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι))) = _
  have hc : Fintype.card (CIdx g) = k - Fintype.card (TIdx g) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have ht := card_TIdx_le g
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hc]
  omega

/-- **The bound on the locations** of the compiled circuit with `r` rounds of distillation, per
unit of the overhead `450 ^ n` of the level `n`: `20 · 15 ^ r k + 4 k + 2 |ι|` for a word of `k`
gates on the register `ι`. -/
def locB (r k m : ℕ) : ℕ := 20 * 15 ^ r * k + 4 * k + 2 * m

theorem card_compW_ccirc_le (r : ℕ) :
    Fintype.card (compW (ccirc g) (cmag g) (Fac.depth r)).C.L +
      Fintype.card (TIdx g × (Fac.depth r).Lv) ≤ locB r k (Fintype.card ι) := by
  rw [card_compW, card_ccirc_L, Fintype.card_prod, card_Lv_depth]
  have hL := card_L_depth r
  have ht := card_TIdx_le g
  have hL' : Fintype.card (Fac.depth r).L ≤ 18 * 15 ^ r := by omega
  have h1 := Nat.mul_le_mul ht hL'
  have h2 := Nat.mul_le_mul_right (15 ^ r) ht
  unfold locB
  nlinarith

/-- **The locations of the level `n`** of the compiled circuit with `r` rounds of distillation:
at most `450 ^ n (20 · 15 ^ r k + 4 k + 2 |ι|)`. -/
theorem card_dlevel_le (r n : ℕ) :
    Fintype.card (jlevel (compMagic (ccirc g) (cmag g) (Fac.depth r)) n).B.L ≤
      450 ^ n * locB r k (Fintype.card ι) := by
  have h := card_jlevel_le (compMagic (ccirc g) (cmag g) (Fac.depth r)) n
  have h2 := card_compW_ccirc_le g r
  exact (Nat.le_add_right _ _).trans (h.trans (Nat.mul_le_mul_left _ h2))

end Count

/-! ### The threshold theorem for a realized word with distilled magic states -/

section WordThm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The level `n` of the tower of the word `gl` with `r` rounds of distillation**: the consumer
`ccirc gl.get` fed by `r`-round 15-to-1 factories, the raw magic states injected at every
level. -/
noncomputable abbrev dlev (gl : List (RGate ι)) (r n : ℕ) :
    JLevel (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r))
      (TIdx gl.get × (Fac.depth r).Lv) :=
  jlevel (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) n

/-- **The threshold theorem for a Clifford + `T` word with its magic states distilled inside the
tower**: under every local stochastic Pauli noise of rate at most `p ≤ p_th / 2` on all the
locations of the level `n` (encoders of the raw magic states, factories and consumer included),
the physical outcome distribution is within
`(20 · 15 ^ r k + 4 k + 2 |ι|) p_th (p / p_th) ^ (2 ^ n) + k 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)`
(`k = |gl|`) of the measurement distribution of the word applied to `|0…0⟩`. -/
theorem word_distilled_statDist_le (gl : List (RGate ι)) (r n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (dlev gl r n).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw
        (ν.real i).val x)
        (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
      locB r gl.length (Fintype.card ι) * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        gl.length * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r)) := by
  have h := CTower.distill_statDist_le (ccirc gl.get) (cmag gl.get) (Fac.depth r) n ν hp0 hp hν
  rw [Fac.dep_depth] at h
  rw [← adaptLaw_ccirc_word]
  refine h.trans (add_le_add ?_ ?_)
  · have hc : (Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L : ℝ) ≤
        locB r gl.length (Fintype.card ι) := by
      have := card_compW_ccirc_le gl.get r
      exact_mod_cast (Nat.le_add_right _ _).trans this
    exact mul_le_mul_of_nonneg_right hc (MagicCompiled.towerBound_nonneg hp0 n)
  · have hc : (Fintype.card (TIdx gl.get) : ℝ) ≤ gl.length := by
      exact_mod_cast card_TIdx_le gl.get
    exact mul_le_mul_of_nonneg_right hc (by positivity)

end WordThm

/-! ### The compiled circuit with distilled magic states -/

section Compiled

variable (κ : Type) [Fintype κ] [DecidableEq κ]

/-- **The compiled circuit with its magic states distilled inside the tower, from any per-gate
compiler** (Gottesman, Section 15.1.2 with Sections 13.2–13.4 and Theorem 14.7). Compile a
circuit of `T ≥ 1` gates `V i ∈ U(2^|κ|)` placed on the qubits `e i κ` of a register `ι` gate by
gate into Clifford + `T` words `w i` (`f δ` gates for accuracy `δ`), and realize the whole word
by the gate symbols `gl` (`|gl| = ∑ |w i| ≤ T f(ε/2T)`): the register prepared in `|0⟩`, the
Hadamard gates and `CNOT`s applied directly, every `T` and `T†` by injection of a magic state
produced by an `r`-round 15-to-1 factory from raw magic states injected at every level. Under
every local stochastic Pauli noise of rate `p ≤ p_th / 2` on the level `n`, the physical output
distribution is within
`ε / 2 + (20 · 15 ^ r |gl| + 4 |gl| + 2 |ι|) p_th (p / p_th) ^ (2 ^ n) +
|gl| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of the ideal output distribution `born (V |0…0⟩)`. -/
theorem compiled_distilled_of_compiler {f : ℝ → ℝ}
    (hreg : ∀ (U : Matrix.unitaryGroup (κ → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (κ → F2) (κ → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates κ) ∧
        ‖μ • l.prod - (U : Matrix (κ → F2) (κ → F2) ℂ)‖ < δ ∧ (l.length : ℝ) ≤ f δ)
    (ι : Type) [Fintype ι] [DecidableEq ι] {T : ℕ} (e : Fin T → κ → ι)
    (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ) {ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
      (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
      (∀ i, ((w i).length : ℝ) ≤ f (ε / (2 * T))) ∧
      ∃ gl : List (RGate ι), (gl.length : ℝ) = ∑ i, ((w i).length : ℝ) ∧
        (gl.length : ℝ) ≤ T * f (ε / (2 * T)) ∧
        (ccirc gl.get).adaptLaw (embed (tQ gl.get) sigmaT) =
          born (circuitOut (List.ofFn fun i => (w i).prod).prod (EuclideanSpace.single 0 1)) ∧
        ∀ (r n : ℕ) {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold / 2 →
          ∀ ν : AdvNoise (snoisy (dlev gl r n).B) I, (∀ L, ν.rate L ≤ p) →
          totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw (ν.real
              i).val x)
            (born (circuitOut (List.ofFn fun i =>
              ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) <
            ε / 2 + (locB r gl.length (Fintype.card ι) *
              (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
              gl.length * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r))) := by
  obtain ⟨w, hw, hlen, hsum, hψ⟩ := embedded_budget_of_compiler κ hreg ι e he V hT hε hε1
  have hms : ∀ M ∈ (List.ofFn w).flatten, M ∈ cliffordTRegisterGates ι := by
    intro M hM
    obtain ⟨l, hl, hMl⟩ := List.mem_flatten.mp hM
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact hw i M hMl
  obtain ⟨gl, μ, hμ, hgl, hprod⟩ := exists_rgate_word _ hms
  have hgl' : (gl.length : ℝ) = ∑ i, ((w i).length : ℝ) := by
    rw [← flatten_length, hgl]
  have hborn : ∀ ψ : EuclideanSpace ℂ (ι → F2),
      born (circuitOut (gl.reverse.map RGate.mat).prod ψ) =
        born (circuitOut (List.ofFn fun i => (w i).prod).prod ψ) := fun ψ => by
    rw [← flatten_prod, hprod, born_circuitOut_smul hμ]
  have h0 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℂ (ι → F2))‖ = 1 := by simp
  refine ⟨w, hw, hlen, gl, hgl', hgl'.trans_le hsum, by rw [adaptLaw_ccirc_word, hborn],
    fun r n {I} _ {p} hp0 hp ν hν => ?_⟩
  have h1 := word_distilled_statDist_le gl r n ν hp0 hp hν
  rw [hborn] at h1
  have h2 := (hψ _ h0).1
  have h3 := (totalVariationDistance_triangle _ (born (circuitOut (List.ofFn fun i =>
      (w i).prod).prod
    (EuclideanSpace.single 0 1))) _).trans_lt (add_lt_add_of_le_of_lt h1 h2)
  linarith

/-- **The compiled circuit with its magic states distilled inside the tower, end to end, from any
per-gate compiler**: below half the threshold, `p < p_th / 2`, there are a number of rounds `r`
of distillation and a level `n` such that, under every local stochastic Pauli noise of rate at
most `p` on all the locations of the level `n`, the physical output distribution is within `ε` of
`born (V |0…0⟩)`; the level has at most `450 ^ n (20 · 15 ^ r |gl| + 4 |gl| + 2 |ι|)` locations.
No noiseless magic state is used: the only quantum inputs are raw magic states at the inputs of
their (noisy) injection encoders. -/
theorem compiled_distilled_level_of_compiler {f : ℝ → ℝ}
    (hreg : ∀ (U : Matrix.unitaryGroup (κ → F2) ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
      ∃ (μ : ℂ) (l : List (Matrix (κ → F2) (κ → F2) ℂ)), ‖μ‖ = 1 ∧
        (∀ M ∈ l, M ∈ cliffordTRegisterGates κ) ∧
        ‖μ • l.prod - (U : Matrix (κ → F2) (κ → F2) ℂ)‖ < δ ∧ (l.length : ℝ) ≤ f δ)
    (ι : Type) [Fintype ι] [DecidableEq ι] {T : ℕ} (e : Fin T → κ → ι)
    (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ) {ε : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
      (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
      (∀ i, ((w i).length : ℝ) ≤ f (ε / (2 * T))) ∧
      ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * f (ε / (2 * T)) ∧
        ∀ {p : ℝ}, 0 ≤ p → p < towerThreshold / 2 → ∃ r n : ℕ,
          Fintype.card (dlev gl r n).B.L ≤ 450 ^ n * locB r gl.length (Fintype.card ι) ∧
          ∀ {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlev gl r n).B) I),
            (∀ L, ν.rate L ≤ p) →
            totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw (ν.real
                i).val x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) < ε := by
  obtain ⟨w, hw, hlen, gl, -, hgl, -, hmain⟩ :=
    compiled_distilled_of_compiler κ hreg ι e he V hT hε hε1
  refine ⟨w, hw, hlen, gl, hgl, fun {p} hp0 hp => ?_⟩
  obtain ⟨r, n, h⟩ := exists_depth_level (Rm := Fin gl.length)
    (fun r => locB r gl.length (Fintype.card ι)) hp0 hp (half_pos hε)
  rw [Fintype.card_fin] at h
  refine ⟨r, n, card_dlevel_le gl.get r n, fun {I} _ ν hν => ?_⟩
  have := hmain r n hp0 hp.le ν hν
  linarith

variable [Nonempty κ]

/-- **The compiled circuit with distilled magic states, unconditionally** (Solovay–Kitaev): as
`compiled_distilled_of_compiler` with `K log^κ (2T/ε)` gates per compiled gate, `K` independent of
the register; for every number of rounds `r` and level `n`, the explicit bound
`ε / 2 + (20 · 15 ^ r |gl| + 4 |gl| + 2 |ι|) p_th (p / p_th) ^ (2 ^ n) +
|gl| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)`. -/
theorem compiled_distilled :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent) ∧
          ∀ (r n : ℕ) {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold / 2 →
            ∀ ν : AdvNoise (snoisy (dlev gl r n).B) I, (∀ L, ν.rate L ≤ p) →
            totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw (ν.real
                i).val x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) <
              ε / 2 + (locB r gl.length (Fintype.card ι) *
                (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
                gl.length * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r))) := by
  obtain ⟨K, hK⟩ := exists_cliffordT_register_approx κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_distilled_of_compiler κ
    (f := fun δ => K * Real.log (1 / δ) ^ skExponent) hK ι e he V hT hε hε1
  simp only [hlog] at h
  obtain ⟨w, hw, hlen, gl, -, hgl, -, hmain⟩ := h
  exact ⟨w, hw, hlen, gl, hgl, hmain⟩

/-- **End to end, unconditionally** (Solovay–Kitaev, Gottesman Theorem 10.4 with Sections 13.4
and 15.1.2): for every target circuit `V` of `κ`-qubit unitaries, every `ε ∈ (0, 1]` and every
`p < p_th / 2`, the compiled Clifford + `T` word, realized with `T`-injection and its magic states
distilled inside the tower by `r` rounds, at the level `n`, reproduces `born (V |0…0⟩)` within
`ε` under every local stochastic Pauli noise of rate at most `p`, with at most
`450 ^ n (20 · 15 ^ r |gl| + 4 |gl| + 2 |ι|)` physical locations and
`|gl| ≤ T K log^κ (2T/ε)`. -/
theorem compiled_distilled_level :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent) ∧
          ∀ {p : ℝ}, 0 ≤ p → p < towerThreshold / 2 → ∃ r n : ℕ,
            Fintype.card (dlev gl r n).B.L ≤ 450 ^ n * locB r gl.length (Fintype.card ι) ∧
            ∀ {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlev gl r n).B) I),
              (∀ L, ν.rate L ≤ p) →
              totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw
                  (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) < ε := by
  obtain ⟨K, hK⟩ := exists_cliffordT_register_approx κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_distilled_level_of_compiler κ
    (f := fun δ => K * Real.log (1 / δ) ^ skExponent) hK ι e he V hT hε hε1
  simp only [hlog] at h
  exact h

/-- **The compiled circuit with distilled magic states in `O(log 1/ε)` gates per compiled gate,
conditional only on `NormEquationHyp`**, with the explicit bound of
`compiled_distilled_of_compiler`. -/
theorem compiled_distilled_log {A₀ B₀ : ℝ} (h : CliffordTExact.NormEquationHyp A₀ B₀) :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε)) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε)) ∧
          ∀ (r n : ℕ) {I : Type} [Fintype I] {p : ℝ}, 0 ≤ p → p ≤ towerThreshold / 2 →
            ∀ ν : AdvNoise (snoisy (dlev gl r n).B) I, (∀ L, ν.rate L ≤ p) →
            totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw (ν.real
                i).val x)
              (born (circuitOut (List.ofFn fun i =>
                ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) <
              ε / 2 + (locB r gl.length (Fintype.card ι) *
                (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
                gl.length * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r))) := by
  obtain ⟨K, hK⟩ := exists_register_compile_log_of_normEquationHyp κ h
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_distilled_of_compiler κ (f := fun δ => K * Real.log (1 / δ)) hK ι e he V
    hT hε hε1
  simp only [hlog] at h
  obtain ⟨w, hw, hlen, gl, -, hgl, -, hmain⟩ := h
  exact ⟨w, hw, hlen, gl, hgl, hmain⟩

/-- **End to end in `O(log 1/ε)` gates per compiled gate, conditional only on
`NormEquationHyp`**, with the magic states distilled inside the tower. -/
theorem compiled_distilled_level_log {A₀ B₀ : ℝ} (h : CliffordTExact.NormEquationHyp A₀ B₀) :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ w : Fin T → List (Matrix (ι → F2) (ι → F2) ℂ),
        (∀ i, ∀ M ∈ w i, M ∈ cliffordTRegisterGates ι) ∧
        (∀ i, ((w i).length : ℝ) ≤ K * Real.log (2 * T / ε)) ∧
        ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε)) ∧
          ∀ {p : ℝ}, 0 ≤ p → p < towerThreshold / 2 → ∃ r n : ℕ,
            Fintype.card (dlev gl r n).B.L ≤ 450 ^ n * locB r gl.length (Fintype.card ι) ∧
            ∀ {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlev gl r n).B) I),
              (∀ L, ν.rate L ≤ p) →
              totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw
                  (ν.real i).val x)
                (born (circuitOut (List.ofFn fun i =>
                  ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                    Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) < ε := by
  obtain ⟨K, hK⟩ := exists_register_compile_log_of_normEquationHyp κ h
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, hlog⟩ := div_two_mul_le_half hT hε hε1
  have h := compiled_distilled_level_of_compiler κ (f := fun δ => K * Real.log (1 / δ)) hK ι e he V
    hT hε hε1
  simp only [hlog] at h
  exact h

end Compiled

/-! ### Example: `H T H` with its magic state distilled inside the tower -/

section Example

-- Mathlib's `Real.lt`/`Real.le` unfold to Cauchy sequences; keep them opaque so that comparing
-- the two real-valued bounds does not evaluate them.
attribute [local irreducible] Real.instLT Real.instLE in
/-- **Non-vacuity: `H T H` on `|0⟩` with its magic state distilled inside the tower**: for
`0 ≤ p < p_th / 2` and `ε > 0` there are `r` and `n` such that, under every local stochastic
Pauli noise of rate at most `p` on the level `n`, the physical outcome distribution is within `ε`
of the outcome distribution of `H T H` on `|0⟩`, whose outcome `0` has probability
`cos² (π / 8) = (2 + √2) / 4` (a statistic no Clifford circuit on stabilizer inputs produces). -/
theorem hth_distilled_lt {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold / 2) (hε : 0 < ε) :
    (circ hth.get).adaptLaw (inp hth.get MagicRealize.e0) (fun _ => 0) =
      (2 + Real.sqrt 2) / 4 ∧
    ∃ r n : ℕ, ∀ {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlev hth r n).B) I),
      (∀ L, ν.rate L ≤ p) →
      totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev hth r n).toI sigmaT).physLaw
          (ν.real i).val x)
        ((circ hth.get).adaptLaw (inp hth.get MagicRealize.e0)) < ε := by
  refine ⟨hth_adaptLaw, ?_⟩
  obtain ⟨r, n, h⟩ := exists_depth_level (Rm := Fin hth.length)
    (fun r => locB r hth.length (Fintype.card (Fin 1))) hp0 hp hε
  simp only [Fintype.card_fin] at h
  refine ⟨r, n, fun {I} _ ν hν => ?_⟩
  have h1 := word_distilled_statDist_le hth r n ν hp0 hp.le hν
  rw [← adaptLaw_ccirc_word, adaptLaw_ccirc] at h1
  simp only [Fintype.card_fin] at h1
  have he : (ket0 : (Fin 1 → F2) → ℂ) = MagicRealize.e0 := by
    funext u
    simp only [ket0, MagicRealize.e0]
  rw [he] at h1
  exact h1.trans_lt h

end Example

end CDist
