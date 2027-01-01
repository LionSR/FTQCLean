/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Base
/-!
# Theorem 14.6 with an environment shared by the gadgets: the simulating noise stays in the class

The noisy locations that Lemma 14.5 puts on the simulated circuit are decoded rectangles. When
the realization of the compiled circuit reaches the environment blocks through their
environments only, so do its decoded rectangles: the \*-decoder is a product over the blocks,
and the environments of the systems of a block sit in the syndrome register of the block. The
simulating realization of `CMCircuit.simView` is therefore in the class of the simulated
circuit with the same environment blocks, whose shared environment is the syndrome register of
these blocks.

## Main statements

* `HilbertMB.regOff_one`, `HilbertMB.regOff_zero`, `HilbertMB.RegOff.mul`: the operators leaving
  the registers of some blocks alone are closed under products.
* `HilbertMB.regOff_kronecker`, `HilbertMB.IsBlockLocal.regOff`: a Kronecker product with a
  logical factor supported off the blocks, and an operator acting on the other blocks and their
  environments.
* `CMCircuit.EnvRealization.regOff_pOp`: the Kraus operators of the paths of a realization of
  the class.
* `Compile.regOff_dconj`: decoding keeps the registers of the environment blocks alone.
* `SegLevel.rectOp_regOff`: the decoded rectangles.
* `CMCircuit.DecWitness.exists_envView` (Lemma 14.5 into the class).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 14.1, Section 14.4.2, Section 14.4.3, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

/-- An operator equal to an operator supported on `S` is supported on `S`. -/
theorem Matrix.IsSupportedOn.of_eq {ι : Type*} {X : ι → Type*}
    {A A' : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S : Finset ι} (hA : A.IsSupportedOn S) (h : A = A') :
    A'.IsSupportedOn S :=
  h ▸ hA

namespace HilbertMB

open HilbertStrip

section RegOff

variable {B Lb Eb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype Eb]
  [DecidableEq Eb]

omit [Fintype Lb] [Fintype Eb] in
/-- The identity leaves every register alone. -/
theorem regOff_one (T : Finset B) :
    RegOff (1 : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) T := by
  intro ε ε'
  by_cases h : ε = ε'
  · subst h
    refine (Matrix.isSupportedOn_one (X := fun _ : B => Lb) Tᶜ).of_eq ?_
    funext σ τ
    simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
  · refine (Matrix.IsSupportedOn.zero (X := fun _ : B => Lb) Tᶜ).of_eq ?_
    funext σ τ
    rw [Matrix.zero_apply, Matrix.one_apply_ne fun he => h (congrArg Prod.snd he)]

omit [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] in
/-- The zero operator leaves every register alone. -/
theorem regOff_zero (T : Finset B) :
    RegOff (0 : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) T :=
  fun _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

omit [DecidableEq Lb] [DecidableEq Eb] in
/-- The operators leaving the registers of the blocks of `T` alone are closed under products. -/
theorem RegOff.mul {M N : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ} {T : Finset B}
    (hM : RegOff M T) (hN : RegOff N T) : RegOff (M * N) T := by
  intro ε ε'
  have h : (Matrix.of fun σ τ => (M * N) (σ, ε) (τ, ε') : Matrix (B → Lb) (B → Lb) ℂ) =
      ∑ δ : B → Eb, Matrix.of (fun σ τ => M (σ, ε) (τ, δ)) *
        Matrix.of fun σ τ => N (σ, δ) (τ, ε') := by
    ext σ τ
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    exact Finset.sum_comm
  have key := Finset.sum_induction (s := univ)
    (fun δ : B → Eb => Matrix.of (fun σ τ => M (σ, ε) (τ, δ)) *
      Matrix.of fun σ τ => N (σ, δ) (τ, ε'))
    (fun A => Matrix.IsSupportedOn (X := fun _ : B => Lb) A Tᶜ)
    (fun _ _ => Matrix.IsSupportedOn.add) (Matrix.IsSupportedOn.zero _)
    fun δ _ => (hM ε δ).mul (hN δ ε')
  exact key.of_eq h.symm

omit [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] in
/-- **A Kronecker product `X ⊗ A` with `X` supported off `T`** leaves the registers of the blocks
of `T` alone. -/
theorem regOff_kronecker {X : Matrix (B → Lb) (B → Lb) ℂ} {T : Finset B}
    (hX : Matrix.IsSupportedOn (X := fun _ : B => Lb) X Tᶜ) (A : Matrix (B → Eb) (B → Eb) ℂ) :
    RegOff (X ⊗ₖ A) T := by
  intro ε ε'
  refine (hX.smul (A ε ε')).of_eq ?_
  funext σ τ
  simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] in
/-- **An operator acting on the blocks outside `T` and their environments** leaves the registers
of the blocks of `T` alone. -/
theorem IsBlockLocal.regOff {M : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ}
    {T : Finset B} (h : IsBlockLocal M Tᶜ) : RegOff M T := by
  intro ε ε'
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · exact h.1 (fun b => (σ b, ε b)) (fun b => (τ b, ε' b))
      ⟨v, hv, fun hc => hne (congrArg Prod.fst hc)⟩
  · exact h.apply_eq (σ := fun b => (σ b, ε b)) (τ := fun b => (τ b, ε' b))
      (σ' := fun b => (σ' b, ε b)) (τ' := fun b => (τ' b, ε' b))
      (fun v hv => by simp only [h1 v hv]) (fun v hv => by simp only [h2 v hv])
      fun v hv => by simp only [Prod.mk.injEq, h3 v hv, h4 v hv, true_and]

end RegOff

end HilbertMB

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B}

/-- **The Kraus operators of the paths of a realization of the class leave the registers of the
environment blocks alone.** -/
theorem EnvRealization.regOff_pOp {En : Finset B} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin (n + 2))} (r : C.EnvRealization blk En Eb F) (l : List (Fin (n + 2)))
    (m : M) (p : r.toViewRealization.PIdx l) :
    HilbertMB.RegOff (r.toViewRealization.pOp l m p) En := by
  induction l generalizing m with
  | nil => exact HilbertMB.regOff_one En
  | cons x l ih => exact (ih _ p.2).mul (r.reg_off x m p.1)

/-- **Lemma 14.5 into the class with environment blocks**: if the decoded rectangles leave the
registers of the blocks of `En` alone, the ideal instruments of the circuit do not act on these
blocks, and the rectangles outside `Bd` are correct, the distribution `out` is the outcome
distribution of a realization of `C` with block-local faults seeing the selected gate, confined
to `Bd`, that reaches the blocks of `En` through their environments only. -/
theorem DecWitness.exists_envView [Fintype M] [DecidableEq M] [DecidableEq Out]
    {out : Out → ℝ} (w : DecWitness C blk out) (En : Finset B) (Bd : Finset (Fin (n + 2)))
    (hgate : C.GateLocal fun j => blk j \ En)
    (hop : ∀ j m p, HilbertMB.RegOff (w.R.op j m p) En) (h : ∀ j, j ∉ Bd → w.CorrectAt j) :
    ∃ r0 : C.AnyEnvRealization blk En Bd, r0.real.toViewRealization.out = out := by
  classical
  let G : ∀ j, j ∉ Bd → GoodLoc w.R j := fun j hj => (h j hj).choose
  refine ⟨⟨⟨w.S, inferInstance, inferInstance⟩,
    .ofLocal (simView w.R Bd G w.env0 w.env0_psd w.env0_trace) fun j m k => ?_⟩, ?_⟩
  · rcases k with p | y
    · change HilbertMB.RegOff (if j ∈ Bd then w.R.op j (C.rep j (C.gate j m)) p else 0) En
      split_ifs
      · exact hop _ _ _
      · exact HilbertMB.regOff_zero _
    · obtain ⟨A, hA, -⟩ := (G j y.1).ideal m
      change HilbertMB.RegOff ((G j y.1).K (C.gate j m) y.2) En
      rw [show (G j y.1).K (C.gate j m) y.2 = _ from hA y.2]
      exact HilbertMB.regOff_kronecker ((hgate j m _).mono fun b hb =>
        Finset.mem_compl.mpr (Finset.mem_sdiff.mp hb).2) _
  · funext o
    rw [← w.out_eq o]
    exact simView_out w.R Bd G rfl (fun j hj m => (h j hj).choose_spec m) o

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

namespace Compile

variable {B B' W Lb Lb' Rb Eb : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  [Fintype W] [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Rb] [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb]
  (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)

/-- **Decoding keeps the registers of the environment blocks alone**: an operator on the
physical systems and their environments that does not act on the registers of the systems of
the blocks of `T` is, in decoded coordinates, an operator that does not act on the logical
registers of the blocks of `T`. -/
theorem regOff_dconj {X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ}
    {T : Finset B} (hX : RegOff X (univ.filter fun p => (eb p).1 ∈ T)) :
    RegOff (dconj Q eb e₀ X) T := by
  intro ε ε'
  have hN := isSupportedOn_submatrix_group eb id Function.injective_id
    (T := Tᶜ) (fun p hp => by simpa using hp)
    (hX (cur eb Eb fun b => (ε b).2) (cur eb Eb fun b => (ε' b).2))
  refine ((isBlockLocal_gDec_conj Q hN).regOff (fun b => (ε b).1) (fun b => (ε' b).1)).of_eq ?_
  funext σ τ
  rw [dconj_eq_conj_gDec, BlockCode.conj_gDec_envExt, submatrix_apply]
  change _ = EnvSlice.esl (fun b => (ε b).2) (fun b => (ε' b).2) (_ * _ * _)
    (σ, fun b => (ε b).1) (τ, fun b => (ε' b).1)
  rw [EnvSlice.esl_mul_kron_one, EnvSlice.esl_kron_one_mul]
  rfl

end Compile

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {En : Finset B} {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}

/-- **The decoded rectangles of a realization of the class leave the logical registers of the
environment blocks alone.** -/
theorem rectOp_regOff (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb)
    (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (d : M)
    (q : M × r.toViewRealization.PIdx (rectList H.e Λ Bd j)) :
    RegOff (H.rectOp r.toViewLocalRealization e₀ Bd j d q) En := by
  unfold rectOp
  split_ifs
  · exact regOff_dconj H.code H.eb e₀ (r.regOff_pOp _ _ _)
  · exact regOff_zero _

end SegLevel

end HilbertMB
