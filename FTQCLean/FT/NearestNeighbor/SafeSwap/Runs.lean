/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Confined

/-!
# Fault runs and realizations

Gottesman, Sections 14.4 and 15.8.3. If all fault runs of a circuit on a fault path, its faulty
locations performing any operators on their qubits, end in given subspaces, one for every value of
the classical memory, then so do the final states of all realizations with block-local faults on
this fault path, whatever the environments. This is the converse of
`HilbertMB.MemTower.QSpec.Confined.runsIn`. So the outcome law of the good fault paths may be shown
on fault runs, which have no environment.

If moreover the good fault paths have one outcome law, every realization with faults on a good path
has this law, and adversarial noise (Definition 14.1) gives it up to the total probability of the
bad paths.

## Main statements

* `HilbertMB.MemTower.QSpec.RunsIn.confined`, `HilbertMB.MemTower.QSpec.SharpRuns.sharpOn`:
  **from fault runs to realizations**.
* `HilbertMB.MemTower.QSpec.SharpClose.statDist_advNoise_le`: **the bound for adversarial noise**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.2, 10.3, 14.1; Sections 14.4 and 15.8.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip MemEC

/-- **The part of a block-local operator between two configurations of the environments** acts on
the same blocks. -/
theorem IsBlockLocal.slice {B Lb Eb : Type}
    {M : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ} {S : Finset B}
    (h : IsBlockLocal M S) (e e' : B → Eb) :
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (Matrix.of fun x x' => M (x, e) (x', e')) S := by
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · exact h.1 (fun b => (x b, e b)) (fun b => (y b, e' b))
      ⟨v, hv, fun he => hne (congrArg Prod.fst he)⟩
  · exact Matrix.IsSupportedOn.apply_eq (X := fun _ : B => Lb × Eb) h
      (σ := fun b => (x b, e b)) (τ := fun b => (y b, e' b))
      (σ' := fun b => (x' b, e b)) (τ' := fun b => (y' b, e' b))
      (fun b hb => Prod.ext (h1 b hb) rfl) (fun b hb => Prod.ext (h2 b hb) rfl)
      fun b hb => ⟨fun q => Prod.ext (h4 b hb) (congrArg Prod.snd q :),
        fun q => Prod.ext (h3 b hb) (congrArg Prod.snd q :)⟩

/-- **A bit that a location can show is shown by an outcome.** -/
theorem MemEC.QOp.exists_bit_of_canShow {V R : Type} {a : QOp V R} {x : F2}
    (h : a.CanShow x) : ∃ o, a.bit o = x := by
  cases a with
  | meas _ _ => exact ⟨x, rfl⟩
  | measX _ _ => exact ⟨x, rfl⟩
  | prep _ => exact ⟨(0 : F2), (h trivial).symm⟩
  | had _ => exact ⟨(), (h trivial).symm⟩
  | cx _ _ => exact ⟨(), (h trivial).symm⟩
  | pauli _ _ => exact ⟨(), (h trivial).symm⟩
  | phase _ _ => exact ⟨(), (h trivial).symm⟩
  | inj _ => exact ⟨(0 : F2), (h trivial).symm⟩

/-- An outcome of a location. -/
noncomputable def MemEC.QOp.someO {V R : Type} (a : QOp V R) : a.O :=
  (QOp.exists_bit_of_canShow (a := a) (x := 0) fun _ => rfl).choose

namespace MemTower

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
  (S : QSpec Q n Out) (Φ : Finset (Fin (n + 2)))

/-- The runs from the location `t` on. -/
theorem steps_drop_eq_cons (oo : ∀ j, (S.kind j).op.O) {t : ℕ} (ht : t < n + 2) :
    (S.steps Φ oo).drop t = ((S.kind ⟨t, ht⟩).op, (⟨t, ht⟩ : Fin (n + 2)) ∈ Φ,
      (S.kind ⟨t, ht⟩).op.bit (oo ⟨t, ht⟩)) :: (S.steps Φ oo).drop (t + 1) := by
  have h : t < (List.finRange (n + 2)).length := by simpa using ht
  have h1 : (List.finRange (n + 2))[t] = ⟨t, ht⟩ := by simp
  rw [steps, ← List.map_drop, ← List.map_drop, List.drop_eq_getElem_cons h, List.map_cons, h1]

/-- The runs from the location `t + 1` on do not depend on the outcome of the location `t`. -/
theorem steps_drop_update (oo : ∀ j, (S.kind j).op.O) {t : ℕ} (ht : t < n + 2)
    (o : (S.kind ⟨t, ht⟩).op.O) :
    (S.steps Φ (Function.update oo ⟨t, ht⟩ o)).drop (t + 1) = (S.steps Φ oo).drop (t + 1) := by
  rw [steps, steps, ← List.map_drop, ← List.map_drop]
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hj
  have hne : ((List.finRange (n + 2)).drop (t + 1))[i] ≠ ⟨t, ht⟩ := by
    intro h
    have := congrArg Fin.val h
    simp only [List.getElem_drop, List.getElem_finRange] at this
    simp at this
    omega
  rw [Function.update_of_ne hne]

/-- **The vectors from which the remaining runs end well**: the vectors `v` at the time `t` and the
memory `m` such that every fault run on `Φ` from the location `t` on, started in `v`, ends in the
subspace of its final memory. -/
def futureIn (E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)) (t : ℕ) (m : Q → F2) :
    Submodule ℂ ((Q → F2) → ℂ) where
  carrier := {v | ∀ oo, ∀ N ∈ runOps ((S.steps Φ oo).drop t) m,
    N *ᵥ v ∈ E (runMem ((S.steps Φ oo).drop t) m)}
  add_mem' h h' oo N hN := by
    rw [mulVec_add]
    exact Submodule.add_mem _ (h oo N hN) (h' oo N hN)
  zero_mem' oo N _ := by
    rw [mulVec_zero]
    exact Submodule.zero_mem _
  smul_mem' c v h oo N hN := by
    rw [mulVec_smul]
    exact Submodule.smul_mem _ c (h oo N hN)

variable {S Φ} {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)}

/-- **One location**: its operators map the good vectors before it to good vectors after it. -/
theorem mulVec_mem_futureIn {t : ℕ} (ht : t < n + 2) {m : Q → F2} {v : (Q → F2) → ℂ}
    (hv : v ∈ S.futureIn Φ E t m) (o : (S.kind ⟨t, ht⟩).op.O) {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : N ∈ (S.kind ⟨t, ht⟩).op.sp ((⟨t, ht⟩ : Fin (n + 2)) ∈ Φ) m
      ((S.kind ⟨t, ht⟩).op.bit o)) :
    N *ᵥ v ∈ S.futureIn Φ E (t + 1) ((S.kind ⟨t, ht⟩).op.next m ((S.kind ⟨t, ht⟩).op.bit o)) := by
  intro oo N' hN'
  have h := hv (Function.update oo ⟨t, ht⟩ o) (N' * N)
  rw [S.steps_drop_eq_cons Φ _ ht, S.steps_drop_update Φ oo ht o, Function.update_self, runOps_cons,
    runMem_cons, ← mulVec_mulVec] at h
  exact h (Submodule.mul_mem_mul hN' hN)

/-- **From fault runs to realizations** (the converse of `Confined.runsIn`): if every fault run on
`Φ` ends in the subspace of its final memory, so do the final states of the realizations with
block-local faults on `Φ`, whatever the environments. -/
theorem RunsIn.confined (h : S.RunsIn Φ E) : S.Confined Φ E := by
  intro r m e z
  set R := r.real.toViewRealization.toRealization with hR
  have key : ∀ t ≤ n + 2, ∀ (m : Q → F2) (e : Q → r.Eb) z,
      (fun x => R.state t m (x, e) z) ∈ S.futureIn Φ E t m := by
    intro t
    induction t with
    | zero =>
      intro _ m e z
      by_cases hm : m = 0
      · subst hm
        have h0 : R.state 0 (0 : Q → F2) = R.initState := R.state_zero_mr0
        have h1 : (fun x => R.state 0 (0 : Q → F2) (x, e) z) =
            (star (S.input z.1) * r.real.env e z.2) • S.input := by
          funext x
          rw [h0]
          change vecMulVec S.input (star S.input) x z.1 * r.real.env e z.2 = _
          rw [vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [h1]
        refine Submodule.smul_mem _ _ fun oo N hN => ?_
        rw [List.drop_zero] at hN ⊢
        exact h oo N hN
      · have h0 : R.state 0 m = 0 := by
          change (CKFam.one : CKFam _ (Q → F2)).step (Pi.single 0 R.initState) m = 0
          rw [CKFam.step_one, Pi.single_eq_of_ne hm]
        rw [h0]
        exact Submodule.zero_mem _
    | succ t ih =>
      intro ht m' e z
      have ht' : t < n + 2 := ht
      let nx : (Q → F2) → r.real.I ⟨t, ht'⟩ → (Q → F2) := fun m k =>
        S.circuit.upd ⟨t, ht'⟩ m (r.real.outc ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k)
      have hs : R.state (t + 1) m' = ∑ m : Q → F2, ∑ k : r.real.I ⟨t, ht'⟩,
          if nx m k = m' then
            r.real.op ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k * R.state t m *
              (r.real.op ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k)ᴴ else 0 := by
        rw [R.state_succ, CMCircuit.Realization.locN, dite_eq_left ht']
        rfl
      rw [hs]
      have hcol : (fun x => (∑ m : Q → F2, ∑ k : r.real.I ⟨t, ht'⟩,
          if nx m k = m' then
            r.real.op ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k * R.state t m *
              (r.real.op ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k)ᴴ else 0) (x, e) z) =
          ∑ m : Q → F2, ∑ k : r.real.I ⟨t, ht'⟩, fun x =>
            (if nx m k = m' then
              r.real.op ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k * R.state t m *
                (r.real.op ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k)ᴴ else 0) (x, e) z := by
        funext x
        simp only [Matrix.sum_apply, Finset.sum_apply]
      rw [hcol]
      refine Submodule.sum_mem _ fun m _ => Submodule.sum_mem _ fun k _ => ?_
      split_ifs with hnxt
      swap
      · exact Submodule.zero_mem _
      set o := r.real.outc ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k with ho
      have hm' : m' = (S.kind ⟨t, ht'⟩).op.next m ((S.kind ⟨t, ht'⟩).op.bit o) :=
        hnxt.symm.trans (QOp.upd_eq_next _ m o)
      set A := r.real.op ⟨t, ht'⟩ (S.circuit.gate ⟨t, ht'⟩ m) k with hA
      -- the parts of the operator between configurations of the environments
      have hpart : ∀ e₁ e₂ : Q → r.Eb, (Matrix.of fun x x' => A (x, e₁) (x', e₂)) ∈
          (S.kind ⟨t, ht'⟩).op.sp ((⟨t, ht'⟩ : Fin (n + 2)) ∈ Φ) m
            ((S.kind ⟨t, ht'⟩).op.bit o) := by
        intro e₁ e₂
        by_cases hj : (⟨t, ht'⟩ : Fin (n + 2)) ∈ Φ
        · exact QOp.mem_sp_of_fault hj ((r.real.loc_local ⟨t, ht'⟩ m k).slice e₁ e₂)
        · obtain ⟨a, ha, -⟩ := r.real.ideal ⟨t, ht'⟩ hj m
          have h1 : (Matrix.of fun x x' => A (x, e₁) (x', e₂)) =
              a k e₁ e₂ • (S.kind ⟨t, ht'⟩).op.gate m o := by
            ext x x'
            have h2 : A = S.circuit.gate ⟨t, ht'⟩ m o ⊗ₖ a k := ha k
            rw [Matrix.of_apply, h2, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
            rfl
          rw [h1]
          exact Submodule.smul_mem _ _ (QOp.gate_mem_sp _ _ _ _)
      have hAρ : ∀ w, (fun x => (A * R.state t m) (x, e) w) ∈ S.futureIn Φ E (t + 1) m' := by
        intro w
        have h1 : (fun x => (A * R.state t m) (x, e) w) = ∑ e' : Q → r.Eb,
            (Matrix.of fun x x' => A (x, e) (x', e')) *ᵥ fun x' => R.state t m (x', e') w := by
          funext x
          rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm, Finset.sum_apply]
          rfl
        rw [h1, hm']
        exact Submodule.sum_mem _ fun e' _ => mulVec_mem_futureIn ht'
          (ih ht'.le m e' w) o (hpart e e')
      have h2 : (fun x => (A * R.state t m * Aᴴ) (x, e) z) =
          ∑ w, Aᴴ w z • fun x => (A * R.state t m) (x, e) w := by
        funext x
        rw [Matrix.mul_apply, Finset.sum_apply]
        exact sum_congr rfl fun w _ => mul_comm _ _
      rw [h2]
      exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hAρ w)
  have hend := key (n + 2) le_rfl m e z (fun j => (S.kind j).op.someO) 1
  have hlen : ∀ oo, (S.steps Φ oo).drop (n + 2) = [] := fun oo =>
    List.drop_of_length_le (by simp [steps])
  rw [hlen, runOps_nil, runMem_nil, one_mulVec] at hend
  exact hend (Submodule.one_le.1 le_rfl)

/-- **The outcome law of the fault runs is that of the realizations.** -/
theorem SharpRuns.sharpOn [DecidableEq Out] {𝒢 : Set (Finset (Fin (n + 2)))} {τ : Out → ℝ}
    (h : S.SharpRuns 𝒢 τ) : S.SharpOn 𝒢 τ := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun Φ hΦ => (h Φ hΦ).confined⟩

/-! ### Adversarial noise -/

variable [DecidableEq Out]

/-- **The outcome law of a realization confined to subspaces with one outcome law.** -/
theorem Confined.out_eq {τ : Out → ℝ} (hE : S.HasLaw E τ) (h : S.Confined Φ E)
    (r : S.circuit.AnyViewRealization S.layout.blk Φ) : r.real.toViewRealization.out = τ := by
  set R := r.real.toViewRealization.toRealization with hR
  have hm : ∀ (m : Q → F2) (o : Out),
      ∑ x with S.read m x = o, ∑ e, (R.state (n + 2) m (x, e) (x, e)).re =
        τ o * (R.state (n + 2) m).trace.re := by
    intro m o
    obtain ⟨k, v, hv⟩ := posSemidef_iff_eq_sum_vecMulVec.1 (R.posSemidef_state (n + 2) m)
    have hvE : ∀ i e, (fun x => v i (x, e)) ∈ E m := by
      intro i e
      have h1 := col_mem_of_sum (s := univ) (A := fun i => vecMulVec (v i) (star (v i)))
        (fun i _ => posSemidef_vecMulVec_self_star _) (E := E m)
        (fun e z => by rw [← hv]; exact h r m e z) (mem_univ i)
      by_cases h0 : v i = 0
      · rw [h0]
        exact Submodule.zero_mem _
      · obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
        have h2 := Submodule.smul_mem _ (star (v i y))⁻¹ (h1 e y)
        refine (congrArg (· ∈ E m) ?_).mp h2
        funext x
        rw [Pi.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul, mul_left_comm,
          inv_mul_cancel₀ (star_ne_zero.2 hy), mul_one]
    have hent : ∀ x e, R.state (n + 2) m (x, e) (x, e) =
        ∑ i, star (v i (x, e)) * v i (x, e) := by
      intro x e
      rw [hv, Matrix.sum_apply]
      exact sum_congr rfl fun i _ => by rw [vecMulVec_apply, Pi.star_apply, mul_comm]
    have h2 : ∑ x with S.read m x = o, ∑ e, R.state (n + 2) m (x, e) (x, e) =
        (R.state (n + 2) m).trace * τ o := by
      calc ∑ x with S.read m x = o, ∑ e, R.state (n + 2) m (x, e) (x, e)
          = ∑ i, ∑ e, ∑ x with S.read m x = o, star (v i (x, e)) * v i (x, e) := by
            simp only [hent]
            rw [sum_comm, sum_comm (s := univ) (t := univ)]
            exact sum_congr rfl fun e _ => sum_comm
        _ = ∑ i, ∑ e, (∑ x, star (v i (x, e)) * v i (x, e)) * τ o :=
            sum_congr rfl fun i _ => sum_congr rfl fun e _ => hE m _ (hvE i e) _ (hvE i e) o
        _ = _ := by
            simp only [← sum_mul]
            congr 1
            rw [trace, Fintype.sum_prod_type]
            simp only [diag_apply, hent]
            exact (sum_comm.trans ((sum_congr rfl fun e _ => sum_comm).trans sum_comm)).symm
    have h3 := congrArg Complex.re h2
    rw [Complex.re_mul_ofReal, mul_comm] at h3
    rw [← h3, Complex.re_sum]
    exact sum_congr rfl fun x _ => (Complex.re_sum _ _).symm
  funext o
  change ∑ m : Q → F2, ∑ x with S.read m x = o, ∑ e, (R.state (n + 2) m (x, e) (x, e)).re = τ o
  rw [sum_congr rfl fun m _ => hm m o, ← mul_sum, ← Complex.re_sum]
  have h4 : ∑ m : Q → F2, (R.state (n + 2) m).trace = 1 := R.sum_trace_state (n + 2)
  rw [h4, Complex.one_re, mul_one]

/-- **The bound for adversarial noise**: if the good fault paths have the outcome law `τ` and the
bad ones the total amplitude `e` at the rates `ρ`, then under every adversarial noise
(Definition 14.1) with block-local CP faults of the rates at most `ρ` the outcome distribution is
within `e` of `τ`. -/
theorem SharpClose.statDist_advNoise_le [Fintype Out] {ρ : Fin (n + 2) → ℝ} {τ : Out → ℝ} {e : ℝ}
    (h : SharpClose.{0} S ρ τ e) (hτ : IsProbDist τ) {I : Type} [Fintype I]
    (ν : AdvNoise (S.circuit.noisyViewAny S.layout.blk) I) (hν : ∀ L, ν.rate L ≤ ρ L) :
    statDist ν.out τ ≤ e := by
  classical
  obtain ⟨𝒢, ⟨E, hE, hg⟩, hA⟩ := h
  have h1 := hA ℝ ν.pathWeight fun T => (ν.isLocalStochastic_pathWeight.isLocallyBounded T).trans
    (prod_le_prod₀ (fun j _ => ν.rate_nonneg j) fun j _ => hν j)
  refine (statDist_mixture_le ν.w_nonneg ν.w_sum (fun i => (S.circuit.noisyViewAny
    S.layout.blk).isProbDist_out (ν.real i)) hτ (fun i => ν.path i ∉ 𝒢) fun i hi =>
      (hg _ (not_not.1 hi)).out_eq hE (ν.real i)).trans ?_
  exact ((ν.sum_pathWeight fun Φ => Φ ∉ 𝒢).symm.le.trans (le_abs_self _)).trans h1

end QSpec

end MemTower

end HilbertMB
