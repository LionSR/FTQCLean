/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.StepBorn
import FTQCLean.FT.Generic.Stabilizer.AdaptPure
import FTQCLean.FT.Hamiltonian.Coherent.WaitFill

/-!
# The ideal weights of the branches, step by step

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 and
Section 15.8.3.

A circuit with classical feed-forward is run on `|T⟩` on its magic qubits and `|0⟩` on the others.
The ideal weight of a branch of its outcomes up to the time step `i` is the squared norm of the
consumer before `i` on that branch. Step by step, the weight of a branch up to `i + 1` is the weight
of its part before `i` times the weight, in the vector of the qubits used before `i`, of the
projection on the outcomes of the measurements of the step `i`: the ratio that the cut before the
step `i` of the simulation compares with. After the last step the weights, summed over the branches
with a readout, are the ideal outcome law of the circuit.

## Main definitions

* `FProg.IsBr`: the branches up to the step `i`: every outcome `1` at a measurement before `i`.
* `FProg.consBorn`: the ideal weight of a branch up to the step `i`.

## Main statements

* `MemTower.gramW_projOn_mul`: the weight of a projection on the values of a function.
* `FProg.consBorn_zero`: before the first step, all the weight is on the empty branch.
* `FProg.consBorn_succ`: **the weight up to `i + 1` is the weight before `i` times the weight of
  the outcomes of the step `i`**.
* `FProg.sum_readout_consBorn`: after the last step, the weights give the ideal outcome law.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Section 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open CausalLaw

section Proj

variable {Y R' : Type} [Fintype Y] [DecidableEq Y] [DecidableEq R']

/-- **The weight of the projection on the configurations where `f` takes the value `r'`**, times
the squared norm of the vector, is the squared norm of the vector on those configurations. -/
theorem gramW_projOn_mul (a : Y → ℂ) (f : Y → R') (r' : R') :
    gramW a (projOn f r') * ∑ y, ‖a y‖ ^ 2 = ∑ y, if r' = f y then ‖a y‖ ^ 2 else 0 := by
  have h := congrArg Complex.re (dotProduct_mulVec_eq_gramW (projOn_proj f r') a)
  rw [Complex.re_ofReal_mul] at h
  have h1 : (star a ⬝ᵥ a).re = ∑ y, ‖a y‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul']
    norm_cast
  have h2 : (star a ⬝ᵥ (projOn f r' *ᵥ a)).re = ∑ y, if r' = f y then ‖a y‖ ^ 2 else 0 := by
    simp only [projOn, mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [one_mul, Complex.star_def, Complex.conj_mul']
      norm_cast
    · simp
  rw [← h1, ← h2, h]

end Proj

namespace FProg

open CSSTower HTower STower ATower MTower MInj DistillTower DistillCircuit Kit

section Labels

variable {Out : Type} (A : FCircuit Out)

/-- At a location of the program, a test on the locations with its label is the test on it: the
labels of the locations are distinct. -/
theorem any_label_eq {x : A.C.L × Op A.C.Q} (hx : x ∈ A.C.prog) (G : Op A.C.Q → Bool) :
    (A.C.prog.any fun y => decide (y.1 = x.1) && G y.2) = G x.2 := by
  cases h : G x.2
  · rw [List.any_eq_false]
    rintro y hy hyx
    rw [Bool.and_eq_true, decide_eq_true_eq] at hyx
    rw [List.inj_on_of_nodup_map A.C.nodup hy hx hyx.1, h] at hyx
    exact Bool.false_ne_true hyx.2
  · exact List.any_eq_true.2 ⟨x, hx, by simp [h]⟩

end Labels

section Branch

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **A branch up to the step `i`** (Definition 10.1): every outcome `1` is at a measurement before
the step `i`. -/
def IsBr (θ : (comp A M F).C.L → ℕ) (i : ℕ) (v : A.C.L → Bool) : Prop :=
  ∀ l, v l = true → θ (.inr l) < i ∧
    (A.C.prog.any fun x => decide (x.1 = l) && isMeas x.2) = true

open Classical in
/-- **The ideal weight of the branch `v` up to the step `i`** (Section 15.8.3): the squared norm of
the consumer before `i` on the branch `v` applied to `|T⟩` on the magic qubits and `|0⟩` on the
others; `0` off the branches. -/
noncomputable def consBorn (θ : (comp A M F).C.L → ℕ) (i : ℕ) (v : A.C.L → Bool) : ℝ :=
  if IsBr A M F θ i v then ∑ f, ‖(consPre A M F θ i v *ᵥ phiT M.ι) f‖ ^ 2 else 0

/-- Equality of the configurations of the qubits `X` of the consumer, as qubits of the composite,
is decidable. -/
local instance (X : Finset A.C.Q) : DecidableEq {u // u ∈ compX A M F X} :=
  @Subtype.instDecidableEq _ _ (inferInstance : DecidableEq (UQ (comp A M F)))

/-- The qubits `X` of the consumer and the same qubits of the program of the composite. -/
noncomputable def compE (X : Finset A.C.Q) : {q // q ∈ X} ≃ {u // u ∈ compX A M F X} :=
  (mapSubEquiv (g := (Sum.inl : A.C.Q → (comp A M F).C.Q)) Sum.inl_injective X).trans
    (mapSubEquiv (g := (Sum.inl : (comp A M F).C.Q → UQ (comp A M F))) Sum.inl_injective _)

/-- **The vector of the qubits `X` at the cut before the step `i`** is the block of the consumer
before `i` on `|T⟩` and `|0⟩`, read along the qubits of the composite. -/
theorem preVec_apply (X : Finset A.C.Q) (θ : (comp A M F).C.L → ℕ) (i : ℕ) (v : A.C.L → Bool)
    (y : {u // u ∈ compX A M F X} → F2) :
    preVec A M F X θ i v y =
      blockZt X (univ.image M.ι) (consPre A M F θ i v) (y ∘ compE A M F X) := by
  refine (blockZt_liftM (g := (Sum.inl : (comp A M F).C.Q → UQ (comp A M F))) Sum.inl_injective
    (X.map ⟨Sum.inl, Sum.inl_injective⟩) (compT A M F) _ y).trans
      ((blockZt_liftM (g := (Sum.inl : A.C.Q → (comp A M F).C.Q)) Sum.inl_injective X _
        (consPre A M F θ i v) _).trans ?_)
  congr 1
  ext q
  simp [compT]

variable {A M F}

/-- The value of a configuration of the qubits of the composite at a qubit of `X`. -/
theorem xval_of_mem {X : Finset A.C.Q} (y : {u // u ∈ compX A M F X} → F2) {q : A.C.Q}
    (hq : q ∈ X) : xval A M F y q = y (compE A M F X ⟨q, hq⟩) := by
  have h : (Sum.inl (Sum.inl q) : UQ (comp A M F)) ∈ compX A M F X :=
    (compE A M F X ⟨q, hq⟩).property
  simp only [xval, h, ↓reduceDIte]
  rfl

/-- A branch up to the step `i + 1` is, before `i`, a branch up to `i`. -/
theorem isBr_of_succ {θ : (comp A M F).C.L → ℕ} {i : ℕ} {r' : A.C.L → Bool}
    (hb : IsBr A M F θ (i + 1) r') :
    IsBr A M F θ i fun l => r' l && decide (θ (.inr l) < i) := fun l hl => by
  rw [Bool.and_eq_true, decide_eq_true_eq] at hl
  exact ⟨hl.2, (hb l hl.1).2⟩

/-- **The outcomes of the step `i` shown by the measured qubits** (Definition 10.1): on a branch
up to `i + 1`, the branch shown by the values of the qubits `X` is `r'` exactly when every
measurement of the step `i` finds its outcome under `r'`. -/
theorem stepRec_eq_iff {θ : (comp A M F).C.L → ℕ} {i : ℕ} {r' : A.C.L → Bool}
    (hb : IsBr A M F θ (i + 1) r') {X : Finset A.C.Q}
    (y : {u // u ∈ compX A M F X} → F2) :
    r' = stepRec A M F θ i X (fun l => r' l && decide (θ (.inr l) < i)) y ↔
      ∀ x ∈ A.C.prog, θ (.inr x.1) = i → ∀ q, x.2 = .meas q → xval A M F y q = F2.ofBool (r' x.1) :=
        by
  have hbf : ∀ (z : F2) (b : Bool), b = decide (z = 1) ↔ z = F2.ofBool b := by decide
  have hnm : ∀ x ∈ A.C.prog, isMeas x.2 = false → r' x.1 = false := fun x hx hm => by
    by_contra hr
    have := (hb x.1 (Bool.not_eq_false _ ▸ hr)).2
    rw [any_label_eq A hx, hm] at this
    exact Bool.false_ne_true this
  constructor
  · intro h x hx hθ q hq
    have e := congrFun h x.1
    simp only [stepRec, hθ, ↓reduceIte] at e
    rw [any_label_eq A hx (measBit A (xval A M F y)), hq] at e
    exact (hbf _ _).1 e
  · intro h
    funext l
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (A.C.complete l)
    simp only [stepRec]
    by_cases hθ : θ (.inr x.1) = i
    · simp only [hθ, ↓reduceIte]
      rw [any_label_eq A hx (measBit A (xval A M F y))]
      obtain ⟨l, op⟩ := x
      cases op with
      | meas q => exact (hbf _ _).2 (h _ hx hθ q rfl)
      | prep q => exact hnm _ hx rfl
      | cnot a c hac => exact hnm _ hx rfl
      | wait q => exact hnm _ hx rfl
    · simp only [hθ, ↓reduceIte]
      by_cases hlt : θ (.inr x.1) < i
      · simp [hlt]
      · simp only [hlt, decide_false, Bool.and_false]
        by_contra hr
        have := (hb x.1 (Bool.not_eq_false _ ▸ hr)).1
        omega

/-- **Off the branches up to `i + 1`**, no values of the measured qubits show the branch. -/
theorem stepRec_ne {θ : (comp A M F).C.L → ℕ} {i : ℕ} {r' : A.C.L → Bool}
    (hb : ¬ IsBr A M F θ (i + 1) r')
    (hv : IsBr A M F θ i fun l => r' l && decide (θ (.inr l) < i)) {X : Finset A.C.Q}
    (y : {u // u ∈ compX A M F X} → F2) :
    r' ≠ stepRec A M F θ i X (fun l => r' l && decide (θ (.inr l) < i)) y := by
  intro h
  refine hb fun l hl => ?_
  rw [congrFun h l] at hl
  simp only [stepRec] at hl
  by_cases hθ : θ (.inr l) = i
  · simp only [hθ, ↓reduceIte] at hl
    refine ⟨by omega, ?_⟩
    obtain ⟨⟨l', op⟩, hx, hxl⟩ := List.any_eq_true.1 hl
    rw [Bool.and_eq_true, decide_eq_true_eq] at hxl
    refine List.any_eq_true.2 ⟨(l', op), hx, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hxl.1, ?_⟩
    have h2 := hxl.2
    cases op <;> first | rfl | exact absurd h2 Bool.false_ne_true
  · simp only [hθ, ↓reduceIte, Bool.and_assoc, Bool.and_self] at hl
    exact ⟨Nat.lt_succ_of_lt (hv l hl).1, (hv l hl).2⟩

/-- **The consumer up to the step `i + 1` on the branch `r'`** is the step `i` after the consumer
before `i` on the branch of `r'` before `i` (Definition 10.1): the locations of the step `i` that
are listed before a location of an earlier step act on other qubits, and the phase flags before `i`
read only the outcomes before `i`. -/
theorem consPre_succ (hA : Plain A) {θ : (comp A M F).C.L → ℕ} {i : ℕ}
    (hsched : A.C.prog.Pairwise fun x y => θ (.inr y.1) ≤ θ (.inr x.1) →
      x.2.supp.Disjoint y.2.supp)
    (hph : ∀ κ κ' l, θ (.inr l) < i → (∀ j, θ (.inr j) < i → κ j = κ' j) → A.ph κ l = A.ph κ' l)
    (r' : A.C.L → Bool) :
    consPre A M F θ (i + 1) r' =
      skprod A.C.basis (A.had r') (A.ph r') A.C.dg 0
          (A.C.prog.filter fun x => decide (θ (.inr x.1) = i)) r' *
        consPre A M F θ i fun l => r' l && decide (θ (.inr l) < i) := by
  have hW : ((A.C.prog.filter fun x => decide (θ (.inr x.1) < i + 1)).filter
      fun x => !decide (θ (.inr x.1) < i)) =
        A.C.prog.filter fun x => decide (θ (.inr x.1) = i) := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [← decide_not, ← Bool.decide_and]
    exact decide_eq_decide.2 (by omega)
  have hlt : ((A.C.prog.filter fun x => decide (θ (.inr x.1) < i + 1)).filter
      fun x => decide (θ (.inr x.1) < i)) = A.C.prog.filter fun x => decide (θ (.inr x.1) < i) := by
    rw [List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 (by omega)
  have hv : ∀ j, θ (.inr j) < i → r' j = (r' j && decide (θ (.inr j) < i)) := fun j hj => by
    simp [hj]
  unfold consPre
  rw [skprod_eq_mul_filter _ _ _ _ _ (fun x => decide (θ (.inr x.1) < i)) _
    ((hsched.sublist List.filter_sublist).imp fun h hx hy =>
      h (by have := of_decide_eq_false hx; have := of_decide_eq_true hy; omega)), hW, hlt]
  congr 1
  refine (ATower.skprod_congr_flags (had' := A.had fun l => r' l && decide (θ (.inr l) < i))
    (ph' := A.ph fun l => r' l && decide (θ (.inr l) < i)) _ _ _ _ _ fun x hx =>
      ⟨(hA.had _ _).trans (hA.had _ _).symm, hph _ _ _ (of_decide_eq_true (List.mem_filter.1 hx).2)
        hv⟩).trans (skprod_congr _ _ _ _ _ _ fun x hx => hv _ (of_decide_eq_true
          (List.mem_filter.1 hx).2))

/-- **The vector before the step `i` is `|0⟩` on the qubit of a preparation of the step `i`**: the
qubit is not magic, and no location before `i` touches it. -/
theorem zeroAt_consPre_mulVec {θ : (comp A M F).C.L → ℕ} {i : ℕ}
    (hsched : A.C.prog.Pairwise fun x y => θ (.inr y.1) ≤ θ (.inr x.1) →
      x.2.supp.Disjoint y.2.supp)
    (hfresh : A.C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    (hprep : ∀ x ∈ A.C.prog, ∀ q, x.2 = .prep q → ∀ r, M.ι r ≠ q) (v : A.C.L → Bool)
    {x : A.C.L × Op A.C.Q} (hx : x ∈ A.C.prog) (hθ : θ (.inr x.1) = i) {q : A.C.Q}
    (hq : x.2 = .prep q) : ZeroAt (consPre A M F θ i v *ᵥ phiT M.ι) q := by
  refine zeroAt_mulVec (S := usedX A M F θ i) (isSupportedOn_skprod _ _ _ _ _ _ fun y hy q' hq' =>
    mem_usedX.2 ⟨y, (List.mem_filter.1 hy).1, of_decide_eq_true (List.mem_filter.1 hy).2, hq'⟩)
    (fun hqX => ?_) ((phiT_props M.inj).2.1 q (hprep x hx q hq))
  obtain ⟨y, hy, hyθ, hqy⟩ := mem_usedX.1 hqX
  have hqx : q ∈ x.2.supp := by
    rw [hq]
    exact List.mem_singleton_self q
  rcases QHam.eq_or_rel_of_pairwise (hfresh.and hsched) hy hx with e | h | h
  · rw [e] at hyθ
    omega
  · exact h.1 q hq hqy
  · exact h.2 (by omega) hqx hqy

/-- **The weight up to the step `i + 1` is the weight before `i` times the weight of the outcomes
of the step `i`** (Section 15.8.3): the squared norm of the consumer up to `i + 1` on a branch `r'`
is the squared norm before `i` on the branch of `r'` before `i`, times the weight, in the vector of
the qubits used before `i`, of the projection on the values of the measured qubits that show `r'`.
The locations of a step act on distinct qubits; a location of the step `i` listed before a location
of an earlier step acts on other qubits; the phase flags before `i` read only the outcomes before
`i`; the preparations are on qubits that are not magic and that no earlier location touches
(Definition 10.1, item 1); the measurements of the step `i` are on qubits used before `i`. -/
theorem consBorn_succ (hA : Plain A) {θ : (comp A M F).C.L → ℕ} {i : ℕ}
    (hsched : A.C.prog.Pairwise fun x y => θ (.inr y.1) ≤ θ (.inr x.1) →
      x.2.supp.Disjoint y.2.supp)
    (hph : ∀ κ κ' l, θ (.inr l) < i → (∀ j, θ (.inr j) < i → κ j = κ' j) → A.ph κ l = A.ph κ' l)
    (hfresh : A.C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    (hprep : ∀ x ∈ A.C.prog, ∀ q, x.2 = .prep q → ∀ r, M.ι r ≠ q)
    (hused : ∀ x ∈ A.C.prog, θ (.inr x.1) = i → ∀ q, x.2 = .meas q → q ∈ usedX A M F θ i)
    (r' : A.C.L → Bool) :
    consBorn A M F θ (i + 1) r' =
      gramW (preVec A M F (usedX A M F θ i) θ i fun l => r' l && decide (θ (.inr l) < i))
          (projOn (stepRec A M F θ i (usedX A M F θ i)
            fun l => r' l && decide (θ (.inr l) < i)) r') *
        consBorn A M F θ i fun l => r' l && decide (θ (.inr l) < i) := by
  classical
  set v : A.C.L → Bool := fun l => r' l && decide (θ (.inr l) < i) with hv
  set X := usedX A M F θ i with hX
  by_cases hbv : IsBr A M F θ i v
  swap
  · have hb : ¬ IsBr A M F θ (i + 1) r' := fun hb => hbv (isBr_of_succ hb)
    simp only [consBorn, hb, hbv, ↓reduceIte, mul_zero]
  set N := consPre A M F θ i v with hN
  set E : (X → F2) ≃ ({u // u ∈ compX A M F X} → F2) :=
    (compE A M F X).arrowCongr (Equiv.refl F2) with hE
  have hEe : ∀ x, E x ∘ compE A M F X = x := fun x => funext fun q => by
    simp [hE, Equiv.arrowCongr_apply]
  obtain ⟨C, hC⟩ := exists_sum_mul_norm_sq_mulVec_phiT X M.inj
  have hNX : N.IsSupportedOn (X := fun _ : A.C.Q => F2) X :=
    isSupportedOn_skprod _ _ _ _ _ _ fun y hy q hq =>
      mem_usedX.2 ⟨y, (List.mem_filter.1 hy).1, of_decide_eq_true (List.mem_filter.1 hy).2, hq⟩
  set b := blockZt X (univ.image M.ι) N with hb
  have hpre : ∀ x, preVec A M F X θ i v (E x) = b x := fun x => by
    rw [preVec_apply, hEe]
  set Wt : (X → F2) → ℝ := fun x => if r' = stepRec A M F θ i X v (E x) then 1 else 0 with hWt
  have hNum : ∑ y, (if r' = stepRec A M F θ i X v y then ‖preVec A M F X θ i v y‖ ^ 2 else 0) =
      ∑ x, Wt x * ‖b x‖ ^ 2 := by
    rw [← E.sum_comp]
    refine sum_congr rfl fun x _ => ?_
    rw [hpre]
    simp only [hWt, ite_mul, one_mul, zero_mul]
  have hDen : ∑ y, ‖preVec A M F X θ i v y‖ ^ 2 = ∑ x, ‖b x‖ ^ 2 := by
    rw [← E.sum_comp]
    exact sum_congr rfl fun x _ => by rw [hpre]
  have hR : gramW (preVec A M F X θ i v) (projOn (stepRec A M F θ i X v) r') *
      consBorn A M F θ i v = C * ∑ x, Wt x * ‖b x‖ ^ 2 := by
    simp only [consBorn, hbv, ↓reduceIte]
    rw [show ∑ f, ‖(N *ᵥ phiT M.ι) f‖ ^ 2 = C * ∑ x, ‖b x‖ ^ 2 by
      simpa using hC N hNX fun _ => 1, ← hDen, mul_left_comm, gramW_projOn_mul, hNum]
  rw [hR]
  by_cases hbr : IsBr A M F θ (i + 1) r'
  swap
  · have h0 : ∀ x, Wt x = 0 := fun x => by
      have h : r' ≠ stepRec A M F θ i X v (E x) := stepRec_ne hbr hbv _
      simp only [hWt, h, ↓reduceIte]
    simp only [consBorn, hbr, ↓reduceIte, h0, zero_mul, sum_const_zero, mul_zero]
  simp only [consBorn, hbr, ↓reduceIte]
  rw [consPre_succ hA hsched hph, ← mulVec_mulVec, sum_norm_sq_skprod_step _ _ _ _ _ _
    (fun x _ => hA.basis x.1) ((hsched.sublist List.filter_sublist).imp_of_mem fun hx hy h =>
      h (by rw [of_decide_eq_true (List.mem_filter.1 hx).2, of_decide_eq_true
        (List.mem_filter.1 hy).2]))
    (fun x hx hm => ?_) _ (fun x hx q hq => zeroAt_consPre_mulVec hsched hfresh hprep v
      (List.mem_filter.1 hx).1 (of_decide_eq_true (List.mem_filter.1 hx).2) hq)]
  · rw [← hC N hNX Wt]
    refine sum_congr rfl fun f _ => ?_
    simp only [hWt, ite_mul, one_mul, zero_mul]
    refine if_congr ?_ rfl rfl
    rw [stepRec_eq_iff hbr]
    have hx' : ∀ q (hq : q ∈ X), xval A M F (E (splitX X f).1) q = f q := fun q hq => by
      rw [xval_of_mem _ hq, hE, Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
      rfl
    refine ⟨fun h x hx hθ q hq => ?_, fun h x hx q hq => ?_⟩
    · rw [hx' q (hused x hx hθ q hq)]
      exact h x (List.mem_filter.2 ⟨hx, decide_eq_true hθ⟩) q hq
    · have hx2 := List.mem_filter.1 hx
      have := h x hx2.1 (of_decide_eq_true hx2.2) q hq
      rwa [hx' q (hused x hx2.1 (of_decide_eq_true hx2.2) q hq)] at this
  · by_contra hr
    have := (hbr x.1 (Bool.not_eq_false _ ▸ hr)).2
    rw [any_label_eq A (List.mem_filter.1 hx).1, hm] at this
    exact Bool.false_ne_true this

/-- **Before the first step all the weight is on the empty branch**: the vector `|T⟩` on the magic
qubits and `|0⟩` on the others is a unit vector. -/
theorem consBorn_zero (θ : (comp A M F).C.L → ℕ) (v : A.C.L → Bool) :
    consBorn A M F θ 0 v = if v = fun _ => false then 1 else 0 := by
  classical
  by_cases hv : v = fun _ => false
  · subst hv
    have hb : IsBr A M F θ 0 fun _ => false := fun l hl => absurd hl Bool.false_ne_true
    have hfil : (A.C.prog.filter fun x => decide (θ (.inr x.1) < 0)) = [] :=
      List.filter_eq_nil_iff.2 fun x _ => by simp
    simp only [consBorn, hb, ↓reduceIte, consPre, hfil]
    simpa [skprod] using (phiT_props M.inj).2.2
  · have hb : ¬ IsBr A M F θ 0 v := fun hb => hv (funext fun l => by
      by_contra hl
      exact Nat.not_lt_zero _ (hb l (Bool.not_eq_false _ ▸ hl)).1)
    simp only [consBorn, hb, hv, ↓reduceIte]

/-- **After the last step the weights give the ideal outcome law** (Section 15.8.3): summed over
the branches with the readout `x`, the weights after the last step are the ideal law of the
circuit with feed-forward on `|T⟩` on the magic qubits and `|0⟩` on the others, if the
preparations are on qubits that are not magic and that no earlier location touches (Definition
10.1, item 1). -/
theorem sum_readout_consBorn [DecidableEq Out] (hA : Plain A) {θ : (comp A M F).C.L → ℕ} {T : ℕ}
    (hT : ∀ l, θ (.inr l) < T)
    (hfresh : A.C.prog.Pairwise fun y x => ∀ q, x.2 = .prep q → q ∉ y.2.supp)
    (hprep : ∀ x ∈ A.C.prog, ∀ q, x.2 = .prep q → ∀ r, M.ι r ≠ q) (x : Out) :
    ∑ r', (if A.C.readout r' = x then consBorn A M F θ T r' else 0) =
      A.adaptLaw (vecMulVec (phiT M.ι) (star (phiT M.ι))) x := by
  classical
  rw [adaptLaw_pure]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : IsBr A M F θ T m
  · have hq : qrec A.C.basis 0 A.C.prog m = m := funext fun l => by
      rw [qrec_zero A.C.basis A.C.prog A.C.nodup m l]
      cases hml : m l
      · simp
      · simp [(hm l hml).2]
    have hfil : (A.C.prog.filter fun x => decide (θ (.inr x.1) < T)) = A.C.prog :=
      List.filter_eq_self.2 fun x _ => decide_eq_true (hT x.1)
    simp only [consBorn, hm, ↓reduceIte, consPre, hfil, hq]
  · obtain ⟨l, hl, hn⟩ : ∃ l, m l = true ∧
        (A.C.prog.any fun x => decide (x.1 = l) && isMeas x.2) = false := by
      by_contra h
      exact hm fun l hl => ⟨hT l, by
        by_contra h'
        exact h ⟨l, hl, Bool.not_eq_true _ ▸ h'⟩⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (A.C.complete l)
    rw [any_label_eq A hy] at hn
    have hz := skprod_mulVec_eq_zero A.C.basis (A.had (qrec A.C.basis 0 A.C.prog m))
      (A.ph (qrec A.C.basis 0 A.C.prog m)) A.C.dg m (fun x _ => hA.basis x.1) hfresh hy hl hn
      (fun q hq => (phiT_props M.inj).2.1 q (hprep y hy q hq))
    simp [consBorn, hm, hz]

end Branch

end FProg

end MemTower

end HilbertMB
