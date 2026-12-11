/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.Born
import FTQCLean.FT.Tower.MagicRealize
import FTQCSkel.FT.SurfaceUniversal.MagicSlot

/-!
# The output distribution of a surface-code computation

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.5 (the threshold for
surface-code computation) and Theorem 10.4 (the form of the statement: the output distribution
of the simulation is within `ε` of that of the ideal circuit, with polylogarithmic overhead).

## Main definitions

* `vecNormSq`, `runProd`: the squared norm of a vector, and the operator of a run of `n` steps
  whose `t`-th operator depends on the path.
* `BornRun l Φ X`: a run of the steps `l` as a quantum instrument: a law `ν` of fault patterns,
  the fault pattern and the output of every path, an initial code state, and completeness of the
  Kraus operators of the paths with a given fault pattern. `BornRun.μ` is the law of the paths
  (fault law times Born weight), `BornRun.outputLaw` the law of the output.
* `BornRun.Dominated bad q`: for every fault pattern, the Born weight of the paths outside `bad`
  with output `x` is at most `q x`.
* `AnyFail prog`: some operation of the program fails or some magic slot is not good.

## Main statements

* `sum_vecNormSq_runProd_le_ideal`: **domination for causal runs.** If each step depends on the
  path up to its own time, acts on good paths as a scalar multiple of an ideal Kraus operator
  selected by the record, and the squared scalars of the good outcomes with a given fault and
  record sum to at most one, then the total weight of the good paths with output `x` is at most
  the weight of `x` under the ideal instrument. This is the hypothesis `hdom` of
  `sum_abs_outputLaw_sub_le`.
* `universal_surgery_threshold_anyFail`: the threshold bound for the event `AnyFail`.
* `surface_threshold_outputLaw`, `surface_threshold_circuit`: **the threshold for surface-code
  computation in the form of Theorem 10.4.**

## Restrictions of the final theorem

The theorem is about programs of `SurgeryOpV` with a `BornRun` and a law `q` dominating it.
Not constructed in the library: the Hadamard gadgets inside the program (`RotatedHadamard`,
obtained from `RotationDecoder` and `RotationEmbedding`), the factories (`IsMagicSlot`: rounds
given by their Kraus operators, delivered states logical on every run), and the compilation of
a circuit into a program together with `Dominated` for its ideal law (by
`sum_vecNormSq_runProd_le_ideal`, from gadgets with complete Kraus families). The noise is
phenomenological with perfect final readouts, as in the gadgets of the library.
-/

open Finset Matrix

namespace SurfaceComputation

/-- The squared norm of a vector. -/
def vecNormSq {V : Type*} [Fintype V] (ψ : V → ℂ) : ℝ := ∑ v, Complex.normSq (ψ v)

/-- The squared norm of a multiple of a vector. -/
theorem vecNormSq_smul {V : Type*} [Fintype V] (κ : ℂ) (ψ : V → ℂ) :
    vecNormSq (κ • ψ) = Complex.normSq κ * vecNormSq ψ := by
  simp [vecNormSq, Complex.normSq_mul, mul_sum]

section Causal

variable {V Θ Φ R X : Type*} [Fintype V] [DecidableEq V] [Fintype Θ]

/-- The operator of a run of `n` steps, step `0` first; the `t`-th operator is `A t ω`. -/
def runProd {I : Type*} (n : ℕ) (A : Fin n → I → Matrix V V ℂ) (ω : I) : Matrix V V ℂ :=
  (List.ofFn fun t => A t ω).reverse.prod

/-- **Products of operators that act as multiples of others on a subspace.** If `M t` acts on
the subspace `S` as `a t` times `K t`, and every `K t` preserves `S`, then on `S` the ordered
product of the `M t` (step `0` first) is `∏ t, a t` times the ordered product of the `K t`,
which again lies in `S`. -/
theorem ofFn_reverse_prod_mulVec_eq_smul (S : Submodule ℂ (V → ℂ)) :
    ∀ (n : ℕ) (M K : Fin n → Matrix V V ℂ) (a : Fin n → ℂ),
      (∀ t, ∀ ψ ∈ S, M t *ᵥ ψ = a t • (K t *ᵥ ψ)) → (∀ t, ∀ ψ ∈ S, K t *ᵥ ψ ∈ S) →
      ∀ ψ ∈ S, (List.ofFn M).reverse.prod *ᵥ ψ = (∏ t, a t) • ((List.ofFn K).reverse.prod *ᵥ ψ) ∧
        (List.ofFn K).reverse.prod *ᵥ ψ ∈ S
  | 0, M, K, a, _, _, ψ, hψ => by simp [hψ]
  | n + 1, M, K, a, hM, hK, ψ, hψ => by
    obtain ⟨h1, h2⟩ := ofFn_reverse_prod_mulVec_eq_smul S n (fun t => M t.castSucc)
      (fun t => K t.castSucc) (fun t => a t.castSucc) (fun t => hM _) (fun t => hK _) ψ hψ
    simp only [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, ← mulVec_mulVec, h1,
      mulVec_smul, Fin.prod_univ_castSucc]
    refine ⟨?_, hK _ _ h2⟩
    rw [hM _ _ h2, smul_smul, mul_comm]

open Classical in
/-- **Scalars of a causal run.** Paths are words `ω : Fin n → Θ`; the scalar `c t ω` and the
event `good t ω` of step `t` depend on `ω` up to time `t`. If for every step, every past, every
fault `f` and record `l` the squared scalars of the good outcomes with that fault and record
sum to at most one, then for every word of faults and of records the products of the squared
scalars over the good paths sum to at most one. -/
theorem sum_prod_normSq_le_one (n : ℕ) (c : Fin n → (Fin n → Θ) → ℂ)
    (good : Fin n → (Fin n → Θ) → Prop) (flt : Θ → Φ) (rec : Θ → R)
    (hc : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → c t ω = c t ω' ∧ (good t ω ↔ good t ω'))
    (hsum : ∀ t ω (f : Φ) (l : R),
      ∑ θ with flt θ = f ∧ rec θ = l ∧ good t (Function.update ω t θ),
        Complex.normSq (c t (Function.update ω t θ)) ≤ 1)
    (f : Fin n → Φ) (l : Fin n → R) :
    ∑ ω with ∀ t, flt (ω t) = f t ∧ rec (ω t) = l t ∧ good t ω,
      ∏ t, Complex.normSq (c t ω) ≤ 1 := by
  induction n with
  | zero =>
    calc _ ≤ ∑ ω : Fin 0 → Θ, ∏ t, Complex.normSq (c t ω) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by simp
      _ = 1 := by simp
  | succ n ih =>
    rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
    · have : IsEmpty (Fin (n + 1) → Θ) := ⟨fun ω => IsEmpty.false (ω 0)⟩
      simp
    set c' : Fin n → (Fin n → Θ) → ℂ := fun t ω' => c t.castSucc (Fin.snoc ω' θ₀)
    set good' : Fin n → (Fin n → Θ) → Prop := fun t ω' => good t.castSucc (Fin.snoc ω' θ₀)
    have hcs : ∀ (t : Fin n) (ω' : Fin n → Θ) θ, c t.castSucc (Fin.snoc ω' θ) = c' t ω' ∧
        (good t.castSucc (Fin.snoc ω' θ) ↔ good' t ω') := by
      intro t ω' θ
      refine hc _ _ _ fun s hs => ?_
      obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt (hs.trans_lt
        (Fin.castSucc_lt_last t)))
      simp
    have ih' := ih c' good'
      (fun t ω ω' h => hc _ _ _ fun s hs => by
        obtain ⟨s', rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt (hs.trans_lt
          (Fin.castSucc_lt_last t)))
        simpa using h s' (Fin.castSucc_le_castSucc_iff.mp hs))
      (fun t ω' f' l' => by
        simpa only [c', good', Fin.snoc_update] using hsum t.castSucc (Fin.snoc ω' θ₀) f' l')
      (fun t => f t.castSucc) (fun t => l t.castSucc)
    rw [sum_filter, ← (Fin.snocEquiv fun _ => Θ).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine (sum_le_sum fun ω' _ => ?_).trans ((sum_filter _ _).symm.le.trans ih')
    have h1 : ∀ θ t, c t.castSucc (Fin.snoc ω' θ) = c' t ω' := fun θ t => (hcs t ω' θ).1
    have h2 : ∀ θ t, good t.castSucc (Fin.snoc ω' θ) ↔ good' t ω' := fun θ t => (hcs t ω' θ).2
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.forall_fin_succ',
      Fin.snoc_castSucc, Fin.snoc_last, h1, h2]
    have hG : 0 ≤ ∏ t, Complex.normSq (c' t ω') :=
      prod_nonneg fun _ _ => Complex.normSq_nonneg _
    split_ifs with hP'
    · simp only [hP', implies_true, true_and]
      rw [← sum_filter, ← mul_sum]
      refine mul_le_of_le_one_right hG ?_
      simpa only [Fin.update_snoc_last] using hsum (Fin.last n) (Fin.snoc ω' θ₀) (f (Fin.last n))
        (l (Fin.last n))
    · simp [hP']

open Classical in
/-- **A causal run is dominated by its ideal branch, record by record.** If moreover step `t`
acts on the code space `S`, on good paths, as `c t ω` times the ideal operator `N t` of the
record of the path, and the ideal operators preserve `S`, then the good paths with faults `f`
and records `l` have total weight at most that of the ideal branch `l`. -/
theorem sum_vecNormSq_runProd_le (n : ℕ) (S : Submodule ℂ (V → ℂ))
    (A : Fin n → (Fin n → Θ) → Matrix V V ℂ) (N : Fin n → (Fin n → R) → Matrix V V ℂ)
    (c : Fin n → (Fin n → Θ) → ℂ) (good : Fin n → (Fin n → Θ) → Prop) (flt : Θ → Φ)
    (rec : Θ → R)
    (hc : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → c t ω = c t ω' ∧ (good t ω ↔ good t ω'))
    (hsum : ∀ t ω (f : Φ) (l : R),
      ∑ θ with flt θ = f ∧ rec θ = l ∧ good t (Function.update ω t θ),
        Complex.normSq (c t (Function.update ω t θ)) ≤ 1)
    (hlaw : ∀ t ω, good t ω → ∀ ψ ∈ S,
      A t ω *ᵥ ψ = c t ω • (N t (fun s => rec (ω s)) *ᵥ ψ))
    (hmaps : ∀ t l, ∀ ψ ∈ S, N t l *ᵥ ψ ∈ S)
    (f : Fin n → Φ) (l : Fin n → R) (ψ : V → ℂ) (hψ : ψ ∈ S) :
    ∑ ω with ∀ t, flt (ω t) = f t ∧ rec (ω t) = l t ∧ good t ω,
      vecNormSq (runProd n A ω *ᵥ ψ) ≤ vecNormSq (runProd n N l *ᵥ ψ) := by
  have hV : 0 ≤ vecNormSq (runProd n N l *ᵥ ψ) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  calc _ = ∑ ω with ∀ t, flt (ω t) = f t ∧ rec (ω t) = l t ∧ good t ω,
        (∏ t, Complex.normSq (c t ω)) * vecNormSq (runProd n N l *ᵥ ψ) := by
        refine sum_congr rfl fun ω hω => ?_
        have hω := (mem_filter.mp hω).2
        have hrec : (fun s => rec (ω s)) = l := funext fun s => (hω s).2.1
        rw [runProd, runProd, (ofFn_reverse_prod_mulVec_eq_smul S n _ _ _
          (fun t => hrec ▸ hlaw t ω (hω t).2.2) (fun t => hmaps t l) ψ hψ).1, vecNormSq_smul,
          map_prod]
    _ ≤ 1 * vecNormSq (runProd n N l *ᵥ ψ) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_prod_normSq_le_one n c good flt rec hc hsum f l) hV
    _ = _ := one_mul _

open Classical in
/-- **Domination for causal runs** (the hypothesis `hdom` of `sum_abs_outputLaw_sub_le`). With
the output a function `out` of the word of records, the good paths with faults `f` and output
`x` have total weight at most the weight of `x` under the ideal instrument
`l ↦ runProd n N l`. -/
theorem sum_vecNormSq_runProd_le_ideal [Fintype R] [DecidableEq X] (n : ℕ)
    (S : Submodule ℂ (V → ℂ))
    (A : Fin n → (Fin n → Θ) → Matrix V V ℂ) (N : Fin n → (Fin n → R) → Matrix V V ℂ)
    (c : Fin n → (Fin n → Θ) → ℂ) (good : Fin n → (Fin n → Θ) → Prop) (flt : Θ → Φ)
    (rec : Θ → R)
    (hc : ∀ t ω ω', (∀ s ≤ t, ω s = ω' s) → c t ω = c t ω' ∧ (good t ω ↔ good t ω'))
    (hsum : ∀ t ω (f : Φ) (l : R),
      ∑ θ with flt θ = f ∧ rec θ = l ∧ good t (Function.update ω t θ),
        Complex.normSq (c t (Function.update ω t θ)) ≤ 1)
    (hlaw : ∀ t ω, good t ω → ∀ ψ ∈ S,
      A t ω *ᵥ ψ = c t ω • (N t (fun s => rec (ω s)) *ᵥ ψ))
    (hmaps : ∀ t l, ∀ ψ ∈ S, N t l *ᵥ ψ ∈ S)
    (out : (Fin n → R) → X) (f : Fin n → Φ) (x : X) (ψ : V → ℂ) (hψ : ψ ∈ S) :
    ∑ ω with (∀ t, flt (ω t) = f t) ∧ out (fun t => rec (ω t)) = x ∧ ∀ t, good t ω,
      vecNormSq (runProd n A ω *ᵥ ψ) ≤
        ∑ l with out l = x, vecNormSq (runProd n N l *ᵥ ψ) := by
  rw [← sum_fiberwise _ (fun ω t => rec (ω t)), sum_filter]
  refine sum_le_sum fun l _ => ?_
  split_ifs with hl
  · refine le_of_eq_of_le (sum_congr ?_ fun _ _ => rfl)
      (sum_vecNormSq_runProd_le n S A N c good flt rec hc hsum hlaw hmaps f l ψ hψ)
    ext ω
    simp only [filter_filter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hf, -, hg⟩, rfl⟩
      exact fun t => ⟨hf t, rfl, hg t⟩
    · intro h
      have hrec : (fun t => rec (ω t)) = l := funext fun t => (h t).2.1
      exact ⟨⟨fun t => (h t).1, hrec ▸ hl, fun t => (h t).2.2⟩, hrec⟩
  · refine (sum_eq_zero fun ω hω => ?_).le
    simp only [filter_filter, mem_filter, mem_univ, true_and] at hω
    exact absurd (hω.2 ▸ hω.1.2.1) hl

end Causal

section Born

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V] {S : Submodule ℂ (V → ℂ)}

/-- **A run of a sequence of steps as a quantum instrument.** The paths `ω` carry a fault
pattern `fault ω` with law `ν` and an output `out ω`; from the initial code state `Ψ` the Kraus
operators `Step.runOp l ω` of the paths with a given fault pattern are complete: their Born
weights sum to one. -/
structure BornRun (l : List (Step Ω V S)) (Φ X : Type*) [Fintype Φ] [DecidableEq Φ] where
  /-- The law of the fault patterns. -/
  ν : Φ → ℝ
  /-- The law of the fault patterns is nonnegative. -/
  ν_nonneg : ∀ f, 0 ≤ ν f
  /-- The law of the fault patterns sums to one. -/
  ν_sum : ∑ f, ν f = 1
  /-- The fault pattern of a path. -/
  fault : Ω → Φ
  /-- The output read from the record of a path. -/
  out : Ω → X
  /-- The initial state. -/
  Ψ : V → ℂ
  /-- The initial state is a code state. -/
  mem : Ψ ∈ S
  /-- For every fault pattern the Kraus operators of its paths are complete on `Ψ`. -/
  complete : ∀ f, ∑ ω with fault ω = f, vecNormSq (Step.runOp l ω *ᵥ Ψ) = 1

namespace BornRun

variable {l : List (Step Ω V S)} {Φ X : Type*} [Fintype Φ] [DecidableEq Φ]

/-- The Born weight of a path. -/
def w (R : BornRun l Φ X) (ω : Ω) : ℝ := vecNormSq (Step.runOp l ω *ᵥ R.Ψ)

/-- The law of the paths: the law of the fault pattern times the Born weight. -/
def μ (R : BornRun l Φ X) (ω : Ω) : ℝ := R.ν (R.fault ω) * R.w ω

/-- The law of the output. -/
def outputLaw [DecidableEq X] (R : BornRun l Φ X) (x : X) : ℝ := ∑ ω with R.out ω = x, R.μ ω

open Classical in
/-- The law `q` dominates the run outside the event `bad`: for every fault pattern and every
output `x`, the Born weight of the paths outside `bad` with output `x` is at most `q x`. -/
def Dominated [DecidableEq X] (R : BornRun l Φ X) (bad : Ω → Prop) (q : X → ℝ) : Prop :=
  ∀ f x, ∑ ω with R.fault ω = f ∧ R.out ω = x ∧ ¬ bad ω, R.w ω ≤ q x

end BornRun

end Born

/-- The matrix of a Clifford + `T` gate is unitary. -/
theorem _root_.MagicRealize.RGate.mat_mem_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : MagicRealize.RGate ι) : g.mat ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  cases g with
  | had j => exact Clifford.hadamard_mem_unitaryGroup j
  | t j => exact Clifford.rot_mem_unitaryGroup _ j
  | tdg j => exact Clifford.rot_mem_unitaryGroup _ j
  | cx c u h => exact Clifford.cnot_mem_unitaryGroup h

open Distillation LatticeSurgery

variable {Ω Loc : Type*} {path : Ω → Finset Loc} {n d nT : ℕ}
  {slot : Fin nT → Ω → Distillation.Outcome} {p β : ℝ}

/-- Some operation of the program fails, or some magic slot is not good. -/
def AnyFail (prog : List (SurgeryOpV Ω Loc n d path slot p β)) (ω : Ω) : Prop :=
  (∃ g ∈ prog, g.toPairStep.step.fails ω) ∨ ∃ j, slot j ω ≠ .good

open scoped Classical in
/-- **The threshold bound for the event that anything fails.** The statement of
`universal_surgery_threshold_magic` for the event `AnyFail` (which contains every wrong run):
its probability is at most `ε`. -/
theorem universal_surgery_threshold_anyFail {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG cR ε₀ p : ℝ}
    (hc : 36 ≤ c) (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ (n nT : ℕ) (slotRegion : Fin nT → Finset Loc)
            (slot : Fin nT → Ω → Distillation.Outcome) (st : Fin nT → Ω → F2 → ℂ)
            (prog : List (SurgeryOpV Ω Loc n d path slot p (uniformBound (2 * c) Δ p d))),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ j, IsMagicSlot path (fun _ => p) 3 ε₀
            (cR * uniformBound (2 * c) Δ p d) r (slotRegion j) (slot j) (st j)) →
          ∑ ω with AnyFail prog ω, μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := surface_threshold_numbers (Δ := Δ) (c := 2 * c) (cG := cG) (cR := cR)
    (ε₀ := ε₀) (by omega) (by linarith) hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hbound⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise n nT slotRegion slot st prog hG hT hslot
  have hρ : ∀ _ : Loc, (0 : ℝ) ≤ p := fun _ => hp.le
  have hU : 0 ≤ uniformBound (2 * c) Δ p d :=
    clusterBound_nonneg (by positivity) hr
  have hF : 0 ≤ factoryBound 15 3 3 ε₀ (cR * uniformBound (2 * c) Δ p d) r :=
    factoryBound_nonneg hε₀.le (mul_nonneg hcR hU) r
  have hW := Witnessed.biUnion hρ univ fun k (_ : k ∈ univ) =>
    SurgeryOpV.witnessed hd hΔ hc hp.le hr (prog.get k)
  have hS := Witnessed.biUnion hρ univ fun j (_ : j ∈ univ) =>
    ((hslot j).slotBound hρ).2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hW hS
  refine (Witnessed.prob_le hμ noise ((hW.or hρ hS).mono subset_rfl (fun ω hω => ?_)
    le_rfl)).trans ?_
  · rcases hω with ⟨g, hg, hgω⟩ | ⟨j, hj⟩
    · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hg
      exact Or.inl ⟨k, mem_univ _, hgω⟩
    · exact Or.inr ⟨j, mem_univ _, hj⟩
  · have hT' : (nT : ℝ) ≤ N := by exact_mod_cast hT
    calc (prog.length : ℝ) * uniformBound (2 * c) Δ p d +
          nT * factoryBound 15 3 3 ε₀ (cR * uniformBound (2 * c) Δ p d) r
        ≤ cG * N * uniformBound (2 * c) Δ p d +
          N * factoryBound 15 3 3 ε₀ (cR * uniformBound (2 * c) Δ p d) r := by gcongr
      _ ≤ ε := hbound

open scoped Classical in
/-- **The threshold for surface-code computation, for the output distribution** (§17.3.5, in
the form of Theorem 10.4). Below the threshold there are constants `a`, `b` such that for every
size `N` and every `ε` a distance `d` and a factory level `r` with `d, 3 ^ r ≤ a log (N / ε) + b`
suffice: for every program of at most `cG N` operations with at most `N` magic slots of level
`r`, run as a quantum instrument under local stochastic noise of strength `p`, the law of the
output is within `ε` in statistical distance of every law `q` that dominates the run outside
`AnyFail`. For the restrictions see the module documentation. -/
theorem surface_threshold_outputLaw {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG cR ε₀ p : ℝ}
    (hc : 36 ≤ c) (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (n nT : ℕ) (slotRegion : Fin nT → Finset Loc)
          (slot : Fin nT → Ω → Distillation.Outcome) (st : Fin nT → Ω → F2 → ℂ)
          (prog : List (SurgeryOpV Ω Loc n d path slot p (uniformBound (2 * c) Δ p d))),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ j, IsMagicSlot path (fun _ => p) 3 ε₀
            (cR * uniformBound (2 * c) Δ p d) r (slotRegion j) (slot j) (st j)) →
          ∀ {Φ X : Type} [Fintype Φ] [DecidableEq Φ] [Fintype X] [DecidableEq X]
            (R : BornRun ((prog.map SurgeryOpV.toPairStep).map PairStep.lift) Φ X)
            (q : X → ℝ), IsLocalStochastic (pathLaw path R.μ) (fun _ => p) →
            ∑ x, q x = 1 → R.Dominated (AnyFail prog) q → statDist R.outputLaw q ≤ ε := by
  obtain ⟨a, b, h⟩ := universal_surgery_threshold_anyFail hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hall⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path n nT slotRegion slot st prog hG hT hslot Φ X _ _ _ _ R q noise hq1 hdom
  have hw : ∀ ω, 0 ≤ R.w ω := fun ω => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hbad := hall path R.μ (fun ω => mul_nonneg (R.ν_nonneg _) (hw ω)) noise n nT slotRegion
    slot st prog hG hT hslot
  have hl1 := sum_abs_outputLaw_sub_le R.ν R.ν_nonneg R.ν_sum R.w hw R.fault R.out R.complete q
    hq1 (AnyFail prog) hdom
  unfold statDist
  calc 1 / 2 * ∑ x, |R.outputLaw x - q x| ≤ 1 / 2 * (2 * ∑ ω with AnyFail prog ω, R.μ ω) := by
        gcongr; exact hl1
    _ ≤ ε := by linarith

open scoped Classical in
/-- **The threshold for surface-code computation in the form of Theorem 10.4**: the output
distribution of the fault-tolerant simulation is within `ε` of the output distribution
`born (U |0…0⟩)` of the ideal Clifford + `T` circuit `gl`, with `d` and `3 ^ r` logarithmic in
`N / ε`. The simulation is a program with a `BornRun` whose output is a word of bits of the
ideal register and which the ideal law dominates outside `AnyFail`; see the module
documentation for what stands between this and a compiled circuit. -/
theorem surface_threshold_circuit {Δ : ℕ} (hΔ : 10 ≤ Δ) {c cG cR ε₀ p : ℝ}
    (hc : 36 ≤ c) (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (n nT : ℕ) (slotRegion : Fin nT → Finset Loc)
          (slot : Fin nT → Ω → Distillation.Outcome) (st : Fin nT → Ω → F2 → ℂ)
          (prog : List (SurgeryOpV Ω Loc n d path slot p (uniformBound (2 * c) Δ p d))),
          (prog.length : ℝ) ≤ cG * N → nT ≤ N →
          (∀ j, IsMagicSlot path (fun _ => p) 3 ε₀
            (cR * uniformBound (2 * c) Δ p d) r (slotRegion j) (slot j) (st j)) →
          ∀ {ι Φ : Type} [Fintype ι] [DecidableEq ι] [Fintype Φ] [DecidableEq Φ]
            (gl : List (MagicRealize.RGate ι))
            (R : BornRun ((prog.map SurgeryOpV.toPairStep).map PairStep.lift) Φ (ι → F2)),
            IsLocalStochastic (pathLaw path R.μ) (fun _ => p) →
            R.Dominated (AnyFail prog) (CompilingBudget.born (CompilingBudget.circuitOut
              (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1))) →
            statDist R.outputLaw (CompilingBudget.born (CompilingBudget.circuitOut
              (gl.reverse.map MagicRealize.RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
              ε := by
  obtain ⟨a, b, h⟩ := surface_threshold_outputLaw hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hall⟩ := h N ε hN hε hε1
  refine ⟨d, r, hd, hda, hra, ?_⟩
  intro Loc Ω _ _ _ path n nT slotRegion slot st prog hG hT hslot ι Φ _ _ _ _ gl R noise hdom
  refine hall path n nT slotRegion slot st prog hG hT hslot R _ noise ?_ hdom
  have hM : (gl.reverse.map MagicRealize.RGate.mat).prod ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
    Submonoid.list_prod_mem _ fun g hg => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg
      exact MagicRealize.RGate.mat_mem_unitaryGroup g
  refine (CompilingBudget.isProbDist_born ?_).sum_eq_one
  rw [CompilingBudget.norm_circuitOut_of_unitary hM]
  simp

end SurfaceComputation
