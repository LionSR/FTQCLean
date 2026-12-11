/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.OutputLaw

/-!
# Causal instruments: the Born law of a run and its distance from the ideal law

A run of `n` steps is described by a path `ω : Fin n → Θ`; the coordinate `ω t` carries the
faults `flt (ω t)` and the record `rec (ω t)` of step `t`, and the operator `A t ω` of step `t`
depends on the coordinates up to `t` only. If, for every past and every fault, the operators of
a step are a complete Kraus family, the run is a quantum instrument for every word of faults
(`sum_vecNormSq_runProd_eq`); this constructs the `BornRun` of a sequence of steps
(`BornRun.ofCausal`). If moreover on the good paths every step acts on encoded states as an
unbiased multiple of an ideal operation selected by the records, the law of the output is
within the probability of the bad paths of the ideal law (`causal_statDist_le`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 and Theorem 10.4 (the output distribution of the simulation).
-/

open Finset Matrix

namespace SurfaceComputation

section Causal

variable {V W Θ Φ R X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype Θ]

/-- **Completeness of a causal run.** If the operator of step `t` depends on the path up to `t`
only and, for every path and every fault `f`, the operators of step `t` with fault `f` preserve
the total squared norm of every vector, then for every word of faults the operators of the
paths with these faults preserve the total squared norm. -/
theorem sum_vecNormSq_runProd_eq [Nonempty Θ] [DecidableEq Φ] (n : ℕ)
    (A : Fin n → (Fin n → Θ) → Matrix V V ℂ) (flt : Θ → Φ)
    (hA : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → A t ω = A t ω')
    (hcomp : ∀ t ω (f : Φ) (ψ : V → ℂ),
      ∑ θ with flt θ = f, vecNormSq (A t (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ)
    (f : Fin n → Φ) (ψ : V → ℂ) :
    ∑ ω with ∀ t, flt (ω t) = f t, vecNormSq (runProd n A ω *ᵥ ψ) = vecNormSq ψ := by
  induction n with
  | zero => simp [runProd]
  | succ n ih =>
    obtain ⟨θ₀⟩ := ‹Nonempty Θ›
    set A' : Fin n → (Fin n → Θ) → Matrix V V ℂ := fun t ω' => A t.castSucc (Fin.snoc ω' θ₀)
    have hAs : ∀ (t : Fin n) (ω' : Fin n → Θ) θ, A t.castSucc (Fin.snoc ω' θ) = A' t ω' := by
      intro t ω' θ
      refine hA _ _ _ fun s hs => ?_
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt (hs.trans_lt
        (Fin.castSucc_lt_last t)))
      simp
    have ih' := ih A'
      (fun t ω ω' h => hA _ _ _ fun s hs => by
        obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt (hs.trans_lt
          (Fin.castSucc_lt_last t)))
        simpa using h s' (Fin.castSucc_le_castSucc_iff.mp hs))
      (fun t ω' f' ψ' => by
        simpa only [A', Fin.snoc_update] using hcomp t.castSucc (Fin.snoc ω' θ₀) f' ψ')
      (fun t => f t.castSucc)
    have hrun : ∀ (ω' : Fin n → Θ) θ, runProd (n + 1) A (Fin.snoc ω' θ) =
        A (Fin.last n) (Fin.snoc ω' θ) * runProd n A' ω' := by
      intro ω' θ
      simp only [runProd, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons,
        hAs]
    rw [sum_filter, ← (Fin.snocEquiv fun _ => Θ).sum_comp, Fintype.sum_prod_type, sum_comm]
    rw [← ih', sum_filter]
    refine sum_congr rfl fun ω' _ => ?_
    simp only [Fin.snocEquiv_apply, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
      hrun, ← mulVec_mulVec]
    split_ifs with hP'
    · simp only [hP', implies_true, true_and]
      rw [← sum_filter]
      simpa only [Fin.update_snoc_last] using
        hcomp (Fin.last n) (Fin.snoc ω' θ₀) (f (Fin.last n)) (runProd n A' ω' *ᵥ ψ)
    · simp [hP']

/-- The operator of a run of a list of steps is the ordered product of their operators. -/
theorem runOp_eq_runProd {Ω : Type*} {S : Submodule ℂ (V → ℂ)} :
    ∀ (l : List (Step Ω V S)) (ω : Ω),
      Step.runOp l ω = runProd l.length (fun t ω => (l.get t).op ω) ω
  | [], ω => by simp [Step.runOp, runProd]
  | g :: l, ω => by
    rw [Step.runOp, runOp_eq_runProd l ω]
    simp [runProd, List.ofFn_succ]

/-- The operator of a run of a list of `n` steps is the ordered product of their operators,
indexed by `Fin n`. -/
theorem runOp_eq_runProd_of_length_eq {Ω : Type*} {S : Submodule ℂ (V → ℂ)} {n : ℕ}
    (l : List (Step Ω V S)) (h : l.length = n) (ω : Ω) :
    Step.runOp l ω = runProd n (fun t ω => (l.get (t.cast h.symm)).op ω) ω := by
  subst h
  exact runOp_eq_runProd l ω

/-- **Completeness of a sequence of steps on causal paths**: the statement of
`sum_vecNormSq_runProd_eq` for the operators `Step.runOp` of a list of steps on the paths
`Fin k → Θ`, the fault pattern of a path being the word of the faults of its coordinates. -/
theorem sum_vecNormSq_runOp_eq [Nonempty Θ] [DecidableEq Φ] {S : Submodule ℂ (V → ℂ)} {k : ℕ}
    (l : List (Step (Fin k → Θ) V S)) (hk : l.length = k) (flt : Θ → Φ)
    (hA : ∀ (t : Fin k) (ω ω' : Fin k → Θ), (∀ s ≤ t, ω s = ω' s) →
      (l.get (t.cast hk.symm)).op ω = (l.get (t.cast hk.symm)).op ω')
    (hcomp : ∀ (t : Fin k) (ω : Fin k → Θ) (f : Φ) (ψ : V → ℂ),
      ∑ θ with flt θ = f,
        vecNormSq ((l.get (t.cast hk.symm)).op (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ)
    (f : Fin k → Φ) (ψ : V → ℂ) :
    ∑ ω with (fun t => flt (ω t)) = f, vecNormSq (Step.runOp l ω *ᵥ ψ) = vecNormSq ψ := by
  simp only [funext_iff, runOp_eq_runProd_of_length_eq l hk]
  exact sum_vecNormSq_runProd_eq _ _ flt hA hcomp f ψ

/-- **The Born run of a sequence of steps with complete operators.** On the paths `Fin k → Θ`,
if every step is causal and its operators are complete for every past and every fault, the
sequence is a `BornRun` for every law `ν` of the words of faults and every normalized initial
code state. -/
noncomputable def BornRun.ofCausal [Nonempty Θ] [Fintype Φ] [DecidableEq Φ]
    {S : Submodule ℂ (V → ℂ)} {k : ℕ} (l : List (Step (Fin k → Θ) V S)) (hk : l.length = k)
    (flt : Θ → Φ)
    (hA : ∀ (t : Fin k) (ω ω' : Fin k → Θ), (∀ s ≤ t, ω s = ω' s) →
      (l.get (t.cast hk.symm)).op ω = (l.get (t.cast hk.symm)).op ω')
    (hcomp : ∀ (t : Fin k) (ω : Fin k → Θ) (f : Φ) (ψ : V → ℂ),
      ∑ θ with flt θ = f,
        vecNormSq ((l.get (t.cast hk.symm)).op (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ)
    (ν : (Fin k → Φ) → ℝ) (hν : ∀ f, 0 ≤ ν f) (hν1 : ∑ f, ν f = 1)
    (out : (Fin k → Θ) → X) (Ψ : V → ℂ) (hΨ : Ψ ∈ S) (hΨ1 : vecNormSq Ψ = 1) :
    BornRun l (Fin k → Φ) X where
  ν := ν
  ν_nonneg := hν
  ν_sum := hν1
  fault ω t := flt (ω t)
  out := out
  Ψ := Ψ
  mem := hΨ
  complete f := by rw [sum_vecNormSq_runOp_eq l hk flt hA hcomp f Ψ, hΨ1]

/-- The law of the output of a causal run from the state `ψ`: the faults have the law `ν`, a
path has its Born weight, and the output is the function `out` of the word of records. -/
def causalLaw [DecidableEq X] (n : ℕ) (A : Fin n → (Fin n → Θ) → Matrix V V ℂ) (flt : Θ → Φ)
    (rec : Θ → R) (ν : (Fin n → Φ) → ℝ) (out : (Fin n → R) → X) (ψ : V → ℂ) (x : X) : ℝ :=
  ∑ ω with out (fun t => rec (ω t)) = x,
    ν (fun t => flt (ω t)) * vecNormSq (runProd n A ω *ᵥ ψ)

/-- The law of the output of the ideal instrument `l ↦ runProd n M l` from the state `φ`. -/
def idealLaw [Fintype R] [DecidableEq X] (n : ℕ) (M : Fin n → (Fin n → R) → Matrix W W ℂ)
    (out : (Fin n → R) → X) (φ : W → ℂ) (x : X) : ℝ :=
  ∑ l with out l = x, vecNormSq (runProd n M l *ᵥ φ)

/-- **Products of operators that act through an encoding as multiples of others.** If `N t`
acts on encoded vectors as `a t` times the encoding of `K t`, then the ordered product of the
`N t` (step `0` first) acts on encoded vectors as `∏ t, a t` times the encoding of the ordered
product of the `K t`. -/
theorem ofFn_reverse_prod_mulVec_enc (enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)) :
    ∀ (n : ℕ) (N : Fin n → Matrix V V ℂ) (K : Fin n → Matrix W W ℂ) (a : Fin n → ℂ),
      (∀ t φ, N t *ᵥ enc φ = a t • enc (K t *ᵥ φ)) →
      ∀ φ, (List.ofFn N).reverse.prod *ᵥ enc φ =
        (∏ t, a t) • enc ((List.ofFn K).reverse.prod *ᵥ φ)
  | 0, N, K, a, _, φ => by simp
  | n + 1, N, K, a, hN, φ => by
    have h1 := ofFn_reverse_prod_mulVec_enc enc n (fun t => N t.castSucc)
      (fun t => K t.castSucc) (fun t => a t.castSucc) (fun t => hN _) φ
    simp only [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, ← mulVec_mulVec, h1,
      mulVec_smul, Fin.prod_univ_castSucc, hN, smul_smul, mul_comm]

open Classical in
/-- **A causal run is dominated through an encoding by its ideal branch.** If step `t` acts on
encoded states, on good paths, as `c t ω` times the encoded ideal operator `M t` of the record
of the path, then the good paths with faults `f` and records `l` have total weight from `enc φ`
at most the weight of the ideal branch `l` from `φ`. -/
theorem sum_vecNormSq_runProd_enc_le (n : ℕ) (A : Fin n → (Fin n → Θ) → Matrix V V ℂ)
    (enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)) (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
    (M : Fin n → (Fin n → R) → Matrix W W ℂ) (c : Fin n → (Fin n → Θ) → ℂ)
    (good : Fin n → (Fin n → Θ) → Prop) (flt : Θ → Φ) (rec : Θ → R)
    (hc : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → c t ω = c t ω' ∧ (good t ω ↔ good t ω'))
    (hsum : ∀ t ω (f : Φ) (l : R),
      ∑ θ with flt θ = f ∧ rec θ = l ∧ good t (Function.update ω t θ),
        Complex.normSq (c t (Function.update ω t θ)) ≤ 1)
    (hlaw : ∀ t ω, good t ω → ∀ φ : W → ℂ,
      A t ω *ᵥ enc φ = c t ω • enc (M t (fun s => rec (ω s)) *ᵥ φ))
    (f : Fin n → Φ) (l : Fin n → R) (φ : W → ℂ) :
    ∑ ω with ∀ t, flt (ω t) = f t ∧ rec (ω t) = l t ∧ good t ω,
      vecNormSq (runProd n A ω *ᵥ enc φ) ≤ vecNormSq (runProd n M l *ᵥ φ) := by
  have hV : 0 ≤ vecNormSq (runProd n M l *ᵥ φ) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  calc _ = ∑ ω with ∀ t, flt (ω t) = f t ∧ rec (ω t) = l t ∧ good t ω,
        (∏ t, Complex.normSq (c t ω)) * vecNormSq (runProd n M l *ᵥ φ) := by
        refine sum_congr rfl fun ω hω => ?_
        have hω := (mem_filter.mp hω).2
        have hrec : (fun s => rec (ω s)) = l := funext fun s => (hω s).2.1
        rw [runProd, runProd, ofFn_reverse_prod_mulVec_enc enc n _ _ _
          (fun t => hrec ▸ hlaw t ω (hω t).2.2) φ, vecNormSq_smul, henc, map_prod]
    _ ≤ 1 * vecNormSq (runProd n M l *ᵥ φ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_prod_normSq_le_one n c good flt rec hc hsum f l) hV
    _ = _ := one_mul _

open Classical in
/-- **The output law of a causal run is close to the ideal law.** Let the steps be causal with
complete operators. Let `enc` be a norm-preserving encoding of an ideal register and suppose
that on good paths step `t` acts on encoded states as `c t ω` times the encoded ideal operation
`M t` of the records, with scalars that are causal and unbiased: for every past, fault and
record, the good continuations have total squared scalar at most one. If the ideal instrument
is complete on the normalized state `φ`, the law of the output of the run from `enc φ` is within
the probability of the paths that are not good, in statistical distance, of the ideal law. -/
theorem causal_statDist_le [Nonempty Θ] [Fintype Φ] [Fintype R] [Fintype X] [DecidableEq X]
    (n : ℕ) (A : Fin n → (Fin n → Θ) → Matrix V V ℂ) (flt : Θ → Φ) (rec : Θ → R)
    (hA : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → A t ω = A t ω')
    (hcomp : ∀ t ω (f : Φ) (ψ : V → ℂ),
      ∑ θ with flt θ = f, vecNormSq (A t (Function.update ω t θ) *ᵥ ψ) = vecNormSq ψ)
    (enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)) (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
    (M : Fin n → (Fin n → R) → Matrix W W ℂ) (c : Fin n → (Fin n → Θ) → ℂ)
    (good : Fin n → (Fin n → Θ) → Prop)
    (hc : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → c t ω = c t ω' ∧ (good t ω ↔ good t ω'))
    (hsum : ∀ t ω (f : Φ) (l : R),
      ∑ θ with flt θ = f ∧ rec θ = l ∧ good t (Function.update ω t θ),
        Complex.normSq (c t (Function.update ω t θ)) ≤ 1)
    (hlaw : ∀ t ω, good t ω → ∀ φ : W → ℂ,
      A t ω *ᵥ enc φ = c t ω • enc (M t (fun s => rec (ω s)) *ᵥ φ))
    (ν : (Fin n → Φ) → ℝ) (hν : ∀ f, 0 ≤ ν f) (hν1 : ∑ f, ν f = 1)
    (out : (Fin n → R) → X) (φ : W → ℂ) (hφ : vecNormSq φ = 1)
    (hM : ∑ l, vecNormSq (runProd n M l *ᵥ φ) = 1) :
    statDist (causalLaw n A flt rec ν out (enc φ)) (idealLaw n M out φ) ≤
      ∑ ω with ¬ ∀ t, good t ω, ν (fun t => flt (ω t)) * vecNormSq (runProd n A ω *ᵥ enc φ) := by
  have key := sum_abs_outputLaw_sub_le ν hν hν1
    (fun ω => vecNormSq (runProd n A ω *ᵥ enc φ))
    (fun ω => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (fun ω t => flt (ω t))
    (fun ω => out fun t => rec (ω t))
    (fun f => by
      simp only [funext_iff]
      rw [sum_vecNormSq_runProd_eq n A flt hA hcomp f, henc, hφ])
    (idealLaw n M out φ) (by rw [← hM]; exact sum_fiberwise _ _ _) (fun ω => ¬ ∀ t, good t ω)
    (fun f x => by
      simp only [not_not]
      rw [idealLaw, ← sum_fiberwise _ (fun ω t => rec (ω t)), sum_filter]
      refine sum_le_sum fun l _ => ?_
      split_ifs with hl
      · refine le_of_eq_of_le (sum_congr ?_ fun _ _ => rfl)
          (sum_vecNormSq_runProd_enc_le n A enc henc M c good flt rec hc hsum hlaw f l φ)
        ext ω
        simp only [filter_filter, mem_filter, mem_univ, true_and, funext_iff]
        constructor
        · rintro ⟨⟨hf, -, hg⟩, hr⟩
          exact fun t => ⟨hf t, hr t, hg t⟩
        · intro h
          have hrec : (fun t => rec (ω t)) = l := funext fun t => (h t).2.1
          exact ⟨⟨fun t => (h t).1, hrec ▸ hl, fun t => (h t).2.2⟩, fun t => (h t).2.1⟩
      · refine (sum_eq_zero fun ω hω => ?_).le
        simp only [filter_filter, mem_filter, mem_univ, true_and] at hω
        exact absurd (hω.2 ▸ hω.1.2.1) hl)
  rw [statDist]
  unfold causalLaw
  linarith

end Causal

end SurfaceComputation
