/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Tower

/-!
# Lemma 15.7 for a general protocol: circuits with one noiseless run

Gottesman, Section 15.8.3. The lemma simulates a unitary computation: without faults there is one
run, and the outcomes come from the measurement of the final state. In terms of amplitudes, a
fault-path family without faults may give any amplitude to each record of the outcomes, so its
outcome distribution is that of the circuit only when one record of visible outcomes and one final
state occur. This holds for circuits of unitary gates, and for circuits whose preparations and
measurements have certain outcomes.

This file defines these circuits (`Kit.ACircuit.IsPure`) and shows that all pairs of amplitude
vectors of their noiseless runs have a Gram form on the readouts proportional to the ideal outcome
distribution, which is the hypothesis of `QHam.IsSpanFamily.statDist_le`.

## Main definitions

* `Kit.ACircuit.IsPure`: one visible record and one final state without faults.

## Main statements

* `Kit.ACircuit.isPure_of_forall_ne`: a circuit is pure if all records but one have amplitude zero.
* `Kit.ACircuit.isPure_of_subsingleton`: **a circuit of unitary gates is pure**.
* `Kit.ACircuit.IsPure.exists_gramQ_eq`: **the noiseless runs give the ideal outcome
  distribution.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312), eqs. (15.97)-(15.104).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile QHam QCoh

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### Changing the outcomes of the other locations -/

namespace LocData

variable {V Mm I : Type} (D : LocData A V Mm I)

theorem memL_congr {v v' : ∀ i, A.Ov (D.sh i)} : ∀ {l : List I}, (∀ i ∈ l, v i = v' i) →
    ∀ m, D.memL v l m = D.memL v' l m
  | [], _, _ => rfl
  | i :: l, h, m => by
    change D.memL v l (D.upd i m (v i)) = D.memL v' l (D.upd i m (v' i))
    rw [h i List.mem_cons_self, memL_congr fun i' hi' => h i' (List.mem_cons_of_mem _ hi')]

variable [Fintype V] [DecidableEq V]

theorem ops_congr (F : I → Prop) {v v' : ∀ i, A.Ov (D.sh i)} :
    ∀ {l : List I}, (∀ i ∈ l, v i = v' i) → ∀ m, D.ops F v l m = D.ops F v' l m
  | [], _, _ => rfl
  | i :: l, h, m => by
    rw [ops_cons, ops_cons, h i List.mem_cons_self,
      ops_congr F fun i' hi' => h i' (List.mem_cons_of_mem _ hi')]

end LocData

namespace ACircuit

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-! ### Circuits with one noiseless run -/

/-- **The noiseless run of the circuit is unique**: one record of visible outcomes and one final
state, up to a factor, have a nonzero amplitude. -/
def IsPure : Prop :=
  ∃ (v₀ : ∀ j, A.Ov (C.prog.sh j)) (ψ : (B → Lb) → ℂ),
    C.runV ∅ v₀ ≤ Submodule.span ℂ {ψ} ∧ ∀ v, v ≠ v₀ → C.runV ∅ v = ⊥

/-- **The unnormalized final state of the noiseless run with the record `o`**: the product of the
Kraus operators of the outcomes, applied to the input. -/
noncomputable def idealVec (o : C.Rec) : (B → Lb) → ℂ :=
  C.prog.pathOp ∅ (fun _ => 1) o (List.finRange (n + 2)) C.m0 *ᵥ C.input

theorem pathOp_empty
    (U : ∀ i, Matrix (Fin (A.ar (C.prog.sh i)) → Lb) (Fin (A.ar (C.prog.sh i)) → Lb) ℂ)
    (o : C.Rec) : ∀ (l : List (Fin (n + 2))) (m : M),
    C.prog.pathOp ∅ U o l m = C.prog.pathOp ∅ (fun _ => 1) o l m
  | [], _ => rfl
  | i :: l, m => by
    rw [Prog.pathOp, Prog.pathOp, pathOp_empty U o l, ite_eq_right (notMem_empty i),
      ite_eq_right (notMem_empty i)]

/-- The vectors reached without faults with the visible outcomes `v` are combinations of the final
states of the records with these visible outcomes. -/
theorem runV_empty_le (v : ∀ j, A.Ov (C.prog.sh j)) :
    C.runV ∅ v ≤ Submodule.span ℂ {x | ∃ o, C.visR o = v ∧ x = C.idealVec o} := by
  refine (Submodule.map_mono
    (C.prog.ops_le_span_pathOp ∅ v _ (List.nodup_finRange _) C.m0)).trans ?_
  rw [Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨U, o, -, ho, rfl⟩, rfl⟩
  exact ⟨o, funext ho, by rw [C.pathOp_empty, onInput_apply]; rfl⟩

/-- **A circuit is pure if all records but one have amplitude zero**, as when the preparations act
on fresh systems and the outcomes of the measurements are certain. -/
theorem isPure_of_forall_ne (o₀ : C.Rec) (h : ∀ o, o ≠ o₀ → C.idealVec o = 0) : C.IsPure := by
  refine ⟨C.visR o₀, C.idealVec o₀, (C.runV_empty_le _).trans (Submodule.span_le.2 ?_),
    fun v hv => le_bot_iff.1 ((C.runV_empty_le v).trans (Submodule.span_le.2 ?_))⟩
  · rintro _ ⟨o, -, rfl⟩
    by_cases ho : o = o₀
    · rw [ho]
      exact Submodule.mem_span_singleton_self _
    · rw [h o ho]
      exact Submodule.zero_mem _
  · rintro _ ⟨o, rfl, rfl⟩
    rw [h o fun ho => hv (congrArg C.visR ho)]
    exact Submodule.zero_mem _

/-- Every location has an outcome. -/
theorem nonempty_O (j : Fin (n + 2)) : Nonempty (A.O (C.prog.sh j)) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : ∑ k : A.O (C.prog.sh j), (C.cm.gate j C.m0 k)ᴴ * C.cm.gate j C.m0 k = 1 :=
    (C.cm.gate_proj j C.m0).tp
  rw [univ_eq_empty, sum_empty] at h1
  have h2 := C.input_norm
  rw [← one_mulVec C.input, ← h1, zero_mulVec, dotProduct_zero] at h2
  exact zero_ne_one h2

/-- **A circuit of unitary gates is pure** (Gottesman, the computations of Lemma 15.7): every
location has one outcome. The input state is arbitrary, and the final state is measured by the
readout. -/
theorem isPure_of_subsingleton (h : ∀ j, Subsingleton (A.O (C.prog.sh j))) : C.IsPure :=
  C.isPure_of_forall_ne (fun j => (C.nonempty_O j).some) fun _ ho =>
    absurd (funext fun _ => Subsingleton.elim _ _) ho

/-! ### The ideal state -/

variable [Fintype M] [DecidableEq M]

/-- The sums of the projectors onto the vectors reached without faults through the first `k`
locations with the memory `m` after them. -/
noncomputable def runCone (k : ℕ) (m : M) : AddSubmonoid (Matrix (B → Lb) (B → Lb) ℂ) :=
  AddSubmonoid.closure {N | ∃ v x,
    C.prog.data.memL v ((List.finRange (n + 2)).take k) C.m0 = m ∧
    x ∈ (C.prog.data.ops (· ∈ (∅ : Finset (Fin (n + 2)))) v ((List.finRange (n + 2)).take k)
      C.m0).map C.onInput ∧ N = vecMulVec x (star x)}

omit [Fintype M] [DecidableEq M] in
/-- One location maps the sums of projectors before it to those after it. -/
theorem conj_mem_runCone {k : ℕ} (hk : k < n + 2) {m : M} {N : Matrix (B → Lb) (B → Lb) ℂ}
    (hN : N ∈ C.runCone k m) (o : A.O (C.prog.sh ⟨k, hk⟩)) :
    C.cm.gate ⟨k, hk⟩ m o * N * (C.cm.gate ⟨k, hk⟩ m o)ᴴ ∈
      C.runCone (k + 1) (C.cm.upd ⟨k, hk⟩ m o) := by
  have hfr : (List.finRange (n + 2))[k]? = some ⟨k, hk⟩ := by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk)]
    simp
  have hnd : ∀ i ∈ (List.finRange (n + 2)).take k, i ≠ ⟨k, hk⟩ := by
    intro i hi he
    obtain ⟨j, hj, hij⟩ := List.mem_take_iff_getElem.1 hi
    rw [he, List.getElem_finRange] at hij
    have := congrArg Fin.val hij
    simp only [Fin.val_cast] at this
    omega
  induction hN using AddSubmonoid.closure_induction with
  | zero =>
    rw [Matrix.mul_zero, Matrix.zero_mul]
    exact zero_mem _
  | add N N' _ _ h h' =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact add_mem h h'
  | mem N hN =>
    obtain ⟨v, _, rfl, ⟨N', hN', rfl⟩, rfl⟩ := hN
    refine AddSubmonoid.subset_closure ⟨Function.update v ⟨k, hk⟩ (A.vis _ o),
      C.cm.gate ⟨k, hk⟩ (C.prog.data.memL v ((List.finRange (n + 2)).take k) C.m0) o *ᵥ
        C.onInput N', ?_, ?_, ?_⟩
    · rw [List.take_add_one, hfr, LocData.memL_append,
        LocData.memL_congr _ (v' := v) fun i hi => Function.update_of_ne (hnd i hi) _ _]
      exact congrArg (C.prog.upd ⟨k, hk⟩ _) (Function.update_self _ _ _)
    · refine ⟨C.cm.gate ⟨k, hk⟩
        (C.prog.data.memL v ((List.finRange (n + 2)).take k) C.m0) o * N', ?_,
        (mulVec_mulVec _ _ _).symm⟩
      rw [List.take_add_one, hfr, LocData.ops_append,
        LocData.memL_congr _ (v' := v) fun i hi => Function.update_of_ne (hnd i hi) _ _,
        LocData.ops_congr _ _ (v' := v) fun i hi => Function.update_of_ne (hnd i hi) _ _]
      refine Submodule.mul_mem_mul ?_ hN'
      have hu : Function.update v ⟨k, hk⟩ (A.vis (C.prog.data.sh ⟨k, hk⟩) o) ⟨k, hk⟩ =
        A.vis (C.prog.data.sh ⟨k, hk⟩) o := Function.update_self _ _ v
      exact (congrArg (· ∈ _) (Matrix.one_mul _)).mp (Submodule.mul_mem_mul
        (Submodule.one_le.1 le_rfl)
        ⟨_, Submodule.subset_span (Or.inr ⟨o, hu.symm, rfl⟩), rfl⟩)
    · rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

/-- **The ideal state is a sum of projectors onto the vectors reached without faults.** -/
theorem idealState_mem_runCone (v : ∀ j, A.Ov (C.prog.sh j)) :
    ∀ k ≤ n + 2, ∀ m, C.cm.idealState k m ∈ C.runCone k m
  | 0, _, m => by
    have h : C.cm.idealState 0 = Pi.single C.m0 C.cm.inState := CKFam.step_one _
    rw [h]
    by_cases hm : m = C.m0
    · subst hm
      rw [Pi.single_eq_same]
      exact AddSubmonoid.subset_closure ⟨v, C.input, rfl,
        ⟨1, Submodule.one_le.1 le_rfl, one_mulVec _⟩, rfl⟩
    · rw [Pi.single_eq_of_ne hm]
      exact zero_mem _
  | k + 1, hk, m' => by
    rw [CMCircuit.idealState_succ]
    have h : C.cm.idealN k = C.cm.idealLoc ⟨k, hk⟩ := dite_eq_left hk
    rw [h]
    refine sum_mem fun m _ => sum_mem fun (o : A.O (C.prog.sh ⟨k, hk⟩)) _ => ?_
    change (if C.cm.upd ⟨k, hk⟩ m o = m' then _ else (0 : Matrix (B → Lb) (B → Lb) ℂ)) ∈ _
    split_ifs with he
    · rw [← he]
      exact C.conj_mem_runCone hk
        (idealState_mem_runCone v k (Nat.le_of_succ_le hk) m) o
    · exact zero_mem _

/-- **The ideal outcome distribution of a circuit with one noiseless run** is that of its final
state. -/
theorem ideal_eq_of_pure [DecidableEq Out] {v₀ : ∀ j, A.Ov (C.prog.sh j)} {ψ : (B → Lb) → ℂ}
    (h₀ : C.runV ∅ v₀ ≤ Submodule.span ℂ {ψ}) (h : ∀ v, v ≠ v₀ → C.runV ∅ v = ⊥) :
    ∃ c : ℝ, ∀ out, C.cm.ideal out = c * ∑ σ with
      C.read (C.prog.data.memL v₀ (List.finRange (n + 2)) C.m0) (A.rdL ∘ σ) = out, ‖ψ σ‖ ^ 2 := by
  set m₀ := C.prog.data.memL v₀ (List.finRange (n + 2)) C.m0 with hm₀
  have hcone : ∀ m, ∀ N ∈ C.runCone (n + 2) m,
      ∃ c : ℝ, N = (c : ℂ) • vecMulVec ψ (star ψ) ∧ (m ≠ m₀ → c = 0) := by
    intro m N hN
    induction hN using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, by simp, fun _ => rfl⟩
    | add N N' _ _ hN hN' =>
      obtain ⟨c, rfl, hc⟩ := hN
      obtain ⟨c', rfl, hc'⟩ := hN'
      exact ⟨c + c', by rw [Complex.ofReal_add, add_smul],
        fun hm => by rw [hc hm, hc' hm, add_zero]⟩
    | mem N hN =>
      obtain ⟨v, x, hv, hx, rfl⟩ := hN
      rw [List.take_of_length_le List.length_finRange.le] at hv hx
      by_cases hvv : v = v₀
      · subst hvv
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (h₀ hx)
        refine ⟨‖a‖ ^ 2, ?_, fun hm => absurd hv.symm hm⟩
        rw [star_smul, vecMulVec_smul, smul_vecMulVec, smul_smul, Complex.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      · have hx0 : x = 0 := by
          have h1 : x ∈ C.runV ∅ v := hx
          rwa [h v hvv, Submodule.mem_bot] at h1
        exact ⟨0, by simp [hx0], fun _ => rfl⟩
  choose c hc hc0 using fun m =>
    hcone m _ (C.idealState_mem_runCone v₀ (n + 2) le_rfl m)
  refine ⟨c m₀, fun out => ?_⟩
  unfold CMCircuit.ideal
  rw [sum_eq_single m₀ (fun m _ hm => ?_) fun h => absurd (mem_univ _) h, mul_sum]
  · refine sum_congr rfl fun σ _ => ?_
    rw [hc m₀, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  · refine sum_eq_zero fun σ _ => ?_
    rw [hc m, hc0 m hm]
    simp

variable [Finite Out] [DecidableEq Out]

/-- **The noiseless runs give the ideal outcome distribution**: for a circuit with one noiseless
run, any two amplitude vectors without faults have a Gram form on the readouts that is
proportional to the ideal outcome distribution. -/
theorem IsPure.exists_gramQ_eq {C : ACircuit A n B M Out} (hC : C.IsPure)
    {ξ ξ' : C.Rec × (B → Lb) → ℂ} (hξ : ξ ∈ C.runSpan ∅) (hξ' : ξ' ∈ C.runSpan ∅) :
    ∃ c : ℂ, ∀ out, gramQ C.readR ξ ξ' out = c * C.cm.ideal out := by
  classical
  cases nonempty_fintype Out
  obtain ⟨v₀, ψ, h₀, h⟩ := hC
  obtain ⟨c, hc⟩ := C.ideal_eq_of_pure h₀ h
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h1 := C.cm.isProbDist_ideal.sum_eq_one
    simp only [hc, zero_mul, sum_const_zero] at h1
    exact zero_ne_one h1
  have key : ∀ ζ ∈ C.runSpan ∅, ∀ o : C.Rec, ∃ a : ℂ,
      (∀ σ, ζ (o, σ) = a * ψ σ) ∧ (C.visR o ≠ v₀ → a = 0) := by
    intro ζ hζ o
    by_cases ho : C.visR o = v₀
    · have h1 := hζ o
      rw [ho] at h1
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h₀ h1)
      exact ⟨a, fun σ => (congrFun ha σ).symm, fun hne => absurd ho hne⟩
    · have h1 := hζ o
      rw [h _ ho, Submodule.mem_bot] at h1
      exact ⟨0, fun σ => (congrFun h1 σ).trans (zero_mul _).symm, fun _ => rfl⟩
  choose a ha ha0 using key ξ hξ
  choose a' ha' ha0' using key ξ' hξ'
  refine ⟨(∑ o, star (a o) * a' o) * (c : ℂ)⁻¹, fun out => ?_⟩
  rw [hc out, Complex.ofReal_mul, mul_assoc, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hc0),
    gramQ, sum_filter, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun o _ => ?_
  by_cases ho : C.visR o = v₀
  · rw [Complex.ofReal_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    have hr : C.readR (o, σ) =
        C.read (C.prog.data.memL v₀ (List.finRange (n + 2)) C.m0) (A.rdL ∘ σ) := by
      rw [← ho]
      rfl
    rw [hr]
    split_ifs
    · rw [ha, ha', star_mul', Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
      ring
    · rfl
  · rw [ha0 o ho, star_zero, zero_mul, zero_mul]
    refine sum_eq_zero fun σ _ => ?_
    rw [ha, ha0 o ho, zero_mul, star_zero, zero_mul, ite_self]

end ACircuit

end Kit

end HilbertMB
