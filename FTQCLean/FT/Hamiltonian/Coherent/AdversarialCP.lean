/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.Coherent.InjectThreshold
import FTQCLean.FT.Threshold.Noise.NoisyCircuit

/-!
# Adversarial local stochastic noise with quantum operations, with injected magic states

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 14.1 (p. 246): an
adversary chooses at random a set of faulty locations, the probability that all locations of a set
`S` are faulty being at most the product of their error rates; the faulty locations then suffer any
quantum operation, possibly with an environment that the adversary keeps from one location to the
next. The levels of the scheduled tower with injected magic states are treated here with this
noise, in the shared vocabulary: the realizations of a fault path are coherent noises
(`QCoh.QNoise`) of a level with feed-forward (`QFF.FFNoise`), the noisy circuit is a
`NoisyCircuit`, and the noise is an `AdvNoise`.

A mixture of realizations is a single evolution with a register of the bath that holds the hidden
variable `i` in the state `∑_i √(w i) |i⟩`. The operators of this evolution on the fault paths are
locally bounded with the square roots of the rates: the sum over the paths through `S` has the
squared norm `∑_{i : S ⊆ path i} w i`. So the threshold theorem for locally bounded families of
fault-path operators applies with the rate `√p`.

## Main definitions

* `QFF.CPReal lv H Φ`: the realizations of a level with feed-forward whose faults are confined to
  `Φ`, with a bath `H` and its initial state.
* `QFF.CPReal.ofKraus`: the realization given by an instrument at every faulty location, with
  finitely many Kraus operators, chosen from the branch that the controller applies.
* `QFF.mixFam`: the fault-path operators of a mixture of realizations.
* `QHam.cpNoisy`: the level `n` of the scheduled tower with its factories as a `NoisyCircuit`.
* `QHam.cpNoisyKraus`: the adversarial noise of a local stochastic fault path with any instruments
  at the faulty locations.

## Main statements

* `QFF.isFFFaultFamily_mixFam`: the mixture is a locally bounded family with the rate `√p`.
* `QFF.CPReal.out_ofKraus`: the outcome distribution of instruments is the Born rule over the
  Kraus labels and the records.
* `QHam.exists_statDist_cpNoisy_le`: the statistical distance under adversarial local stochastic
  noise of rate `p`, at every number of rounds of distillation and every level.

## Restrictions

* The raw magic states are perfect; their first locations are noisy.
* The locations without fault act on the bath by an operator that does not depend on the outcome.
* A noiseless classical controller.
-/

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

/-! ### Fault paths of a noise with faults confined to a set -/

namespace QCoh.QNoise

open CSSTower HTower STower CoherentTower

variable {Out : Type} {D : STower.Circuit Out} {q : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A noise whose locations outside `Φ` are ideal has no fault-path operator on a path with a
location outside `Φ`. -/
theorem pathOp_eq_zero (N : QNoise D H q) {Φ Φ' : Finset D.L} (h : ∀ l ∉ Φ, N.V l = N.G l)
    (hΦ : ¬ Φ' ⊆ Φ) : N.pathOp Φ' = 0 := by
  obtain ⟨l, hl, hl'⟩ := Finset.not_subset.mp hΦ
  exact (evolS D _).map_coord_zero l (by rw [piecewise_eq_of_mem _ _ _ hl, h l hl', sub_self])

/-- **A noise whose locations outside `Φ` are ideal gives combinations of fault runs on `Φ`**,
tensored with states of the bath. -/
theorem evolution_mem_runSpanF [Nontrivial H] (N : QNoise D H q) (hB : N.BathIndep)
    {Φ : Finset D.L} (h : ∀ l ∉ Φ, N.V l = N.G l) (ξ₀ : Cfg D.L D.Q → ℂ) (h₀ : H) :
    N.evolution (tensV ξ₀ h₀) ∈ QRead.runSpanF (H := H) D Φ ξ₀ D.prog := by
  rw [← N.sum_pathOp_and_isLocallyBounded.1, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Φ' _ => ?_
  by_cases hΦ : Φ' ⊆ Φ
  · exact QHam.runSpanF_mono D hΦ ξ₀ D.prog (QRead.pathOp_mem_runSpanF N hB Φ' ξ₀ h₀)
  · rw [N.pathOp_eq_zero h hΦ, _root_.zero_apply]
    exact Submodule.zero_mem _

end QCoh.QNoise

namespace QFF

open QCoh CSSTower HTower STower CoherentTower MTower QHam QCohU

/-! ### Operators of the bath and mixtures -/

section Mix

variable {X : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- A linear map of the bath, applied to a state of computer and bath. -/
def mapBath (J : H →ₗ[ℂ] H') : StateSp X H →ₗ[ℂ] StateSp X H' where
  toFun Ψ := WithLp.toLp 2 fun p => J (Ψ p)
  map_add' Ψ Ψ' := by
    ext p
    simp
  map_smul' c Ψ := by
    ext p
    simp

/-- A linear map of the bath acts on the bath factor of a product state. -/
theorem mapBath_tensV (J : H →ₗ[ℂ] H') (ξ : X → ℂ) (h : H) :
    mapBath J (tensV ξ h) = tensV ξ (J h) := by
  ext p
  change J (ξ p • h) = ξ p • J h
  rw [map_smul]

/-- A linear map of the bath preserves the combinations of fault runs. -/
theorem mapBath_mem_runSpanF {Out : Type} {D : STower.Circuit Out} {Φ : Finset D.L}
    {ξ₀ : Cfg D.L D.Q → ℂ} {P : List (D.L × Op D.Q)} (J : H →ₗ[ℂ] H')
    {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ P) :
    mapBath J Ψ ∈ QRead.runSpanF (H := H') D Φ ξ₀ P := by
  refine Submodule.map_span_le (mapBath J) _ _ |>.mpr ?_ (Submodule.mem_map_of_mem hΨ)
  rintro _ ⟨ξ, hξ, h, rfl⟩
  rw [mapBath_tensV]
  exact Submodule.subset_span ⟨ξ, hξ, J h, rfl⟩

variable {I : Type} [Fintype I]

/-- **The purification of a mixture**: the states `E i` with the weights `w i`, the label `i` held
by the bath: `∑_i √(w i) E i ⊗ |i⟩`. -/
noncomputable def mixVec (w : I → ℝ) (E : I → StateSp X H) :
    StateSp X (PiLp 2 fun _ : I => H) :=
  WithLp.toLp 2 fun p => WithLp.toLp 2 fun i => ((√(w i) : ℝ) : ℂ) • E i p

/-- The weights of a purified mixture at a configuration. -/
theorem norm_sq_mixVec_apply {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (E : I → StateSp X H) (p : X) :
    ‖mixVec w E p‖ ^ 2 = ∑ i, w i * ‖E i p‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun i _ => ?_
  change ‖((√(w i) : ℝ) : ℂ) • E i p‖ ^ 2 = _
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i)]

/-- The squared norm of a purified mixture. -/
theorem norm_sq_mixVec [Fintype X] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (E : I → StateSp X H) :
    ‖mixVec w E‖ ^ 2 = ∑ i, w i * ‖E i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [norm_sq_mixVec_apply hw, PiLp.norm_sq_eq_of_L2 _ (E _), mul_sum]
  exact sum_comm

/-- **The outcome distribution of a purified mixture is the mixture of the outcome
distributions.** -/
theorem outDistQ_mixVec [Fintype X] {Out : Type} [DecidableEq Out] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (E : I → StateSp X H) (f : X → Out) (o : Out) :
    outDistQ f (mixVec w E) o = ∑ i, w i * outDistQ f (E i) o := by
  simp only [outDistQ, norm_sq_mixVec_apply hw, mul_sum]
  exact sum_comm

/-- A purified mixture is the sum of its terms, each with its label in the bath. -/
theorem mixVec_eq_sum [DecidableEq I] (w : I → ℝ) (E : I → StateSp X H) :
    mixVec w E = ∑ i, ((√(w i) : ℝ) : ℂ) •
      mapBath ((WithLp.linearEquiv 2 ℂ (I → H)).symm.toLinearMap ∘ₗ LinearMap.single ℂ _ i)
        (E i) := by
  ext p i
  rw [sum_apply_X, sum_apply_X, sum_eq_single i]
  · change _ = ((√(w i) : ℝ) : ℂ) • (Pi.single i (E i p) : I → H) i
    rw [Pi.single_eq_same]
    rfl
  · intro j _ hj
    change ((√(w j) : ℝ) : ℂ) • (Pi.single j (E j p) : I → H) i = 0
    rw [Pi.single_eq_of_ne (Ne.symm hj), smul_zero]
  · exact fun h => absurd (mem_univ i) h

end Mix

/-! ### Realizations with faults confined to a set of locations -/

section Real

variable {Out : Type} {A : FCircuit Out}

/-- **The realizations of a level with feed-forward whose faults are confined to `Φ`** (Gottesman,
Definition 14.1): a coherent noise with feed-forward and a bath `H`, with a normalized initial
state of the bath. Every location preserves the norm, so that tracing out the bath gives trace
preserving quantum operations; the locations outside `Φ` are ideal, with an operator of the bath
that does not depend on the outcome. A location of `Φ` acts by any operator on its qubits, its
cell and the bath: the amplitude `1` is no restriction, since the ideal part of a faulty location
may carry the zero operator of the bath (`QFF.CPReal.ofKraus`). -/
abbrev CPReal (lv : ILevel A) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : Finset lv.B.L) :=
  {x : FFNoise lv H 1 × H // ‖x.2‖ = 1 ∧ ∀ κ, (x.1.N κ).IsIsometric ∧ (x.1.N κ).BathIndep ∧
    ∀ l ∉ Φ, (x.1.N κ).V l = (x.1.N κ).G l}

variable {lv : ILevel A} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The outcome distribution of a realization** from the state `φ` of the qubits: the Born rule
of the final state of computer and bath, read out by the decoded logical record. -/
noncomputable def CPReal.out [DecidableEq Out] {Φ : Finset lv.B.L} (x : CPReal lv H Φ)
    (φ : (lv.B.Q → F2) → ℂ) : Out → ℝ :=
  outDistQ (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
    (x.val.1.evolution (vec 0 φ x.val.2))

/-- The initial state of a realization is normalized. -/
theorem CPReal.norm_vec {Φ : Finset lv.B.L} (x : CPReal lv H Φ) {φ : (lv.B.Q → F2) → ℂ}
    (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) :
    ‖(vec 0 φ x.val.2 : StateSp (Cfg lv.B.L lv.B.Q) H)‖ = 1 := by
  have h1 := QRead.norm_vec_zero (L := lv.B.L) φ x.val.2
  rw [hφ, one_mul, x.property.1] at h1
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1

/-- A realization read through a causal map preserves the norm. -/
theorem CPReal.norm_evolution {Φ : Finset lv.B.L} (x : CPReal lv H Φ) (hg : IGood A lv)
    {φ : (lv.B.Q → F2) → ℂ} (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) : ‖(x.val.1.withCtrl g hc).evolution (vec 0 φ x.val.2)‖ = 1 := by
  have hi : ∀ κ, ((x.val.1.withCtrl g hc).N κ).IsIsometric := fun κ => (x.property.2 (g κ)).1
  have h := (x.val.1.withCtrl g hc).norm_evolution (igood_withCtrl hg hc) hi
    (QRead.vec_zero_clearOff φ x.val.2)
  exact h.trans (x.norm_vec hφ)

/-- The outcome distribution of a realization is a probability distribution. -/
theorem CPReal.isProbDist_out [Fintype Out] [DecidableEq Out] {Φ : Finset lv.B.L}
    (x : CPReal lv H Φ) (hg : IGood A lv) {φ : (lv.B.Q → F2) → ℂ} (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) :
    IsProbDist (x.out φ) :=
  isProbDist_outDistQ _ ((x.val.1.norm_evolution hg (fun κ => (x.property.2 κ).1)
    (QRead.vec_zero_clearOff _ _)).trans (x.norm_vec hφ))

/-! ### The fault-path operators of a mixture -/

variable {I : Type} [Fintype I] {path : I → Finset lv.B.L}

/-- **The fault-path operators of a mixture of realizations**, for every record: on the path `Φ`,
the realizations with the fault path `Φ`, their labels held by the bath. They act on a bath
started in the state `u`. -/
noncomputable def mixFam (w : I → ℝ) (x : ∀ i, CPReal lv H (path i)) (φ : (lv.B.Q → F2) → ℂ)
    (u : H) (κ : A.C.L → Bool) (Φ : Finset lv.B.L) :
    H →L[ℂ] StateSp (Cfg lv.B.L lv.B.Q) (PiLp 2 fun _ : I => H) :=
  (innerSL ℂ u).smulRight (mixVec (fun i => if path i = Φ then w i else 0)
    fun i => ((x i).val.1.N κ).evolution (vec 0 φ (x i).val.2))

/-- **The sum of the operators of a mixture over a set of fault paths**, with feed-forward: the
mixture of the realizations whose fault path is in the set. -/
theorem sum_ffFam_mixFam (hg : IGood A lv) (w : I → ℝ) (x : ∀ i, CPReal lv H (path i))
    (φ : (lv.B.Q → F2) → ℂ) (u : H) {g : (A.C.L → Bool) → A.C.L → Bool} (hc : IsCausalMap A g)
    (s : Finset (Finset lv.B.L)) (h₀ : H) :
    (∑ Φ ∈ s, ffFam lv g (mixFam w x φ u) Φ) h₀ = ⟪u, h₀⟫_ℂ •
      mixVec (fun i => if path i ∈ s then w i else 0)
        fun i => ((x i).val.1.withCtrl g hc).evolution (vec 0 φ (x i).val.2) := by
  ext p i
  rw [sum_ffFam_apply, _root_.sum_apply, sum_apply_X, sum_apply_X]
  have e : ((x i).val.1.withCtrl g hc).evolution (vec 0 φ (x i).val.2) p =
      ((x i).val.1.N (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1)))).evolution
        (vec 0 φ (x i).val.2) p :=
    ((x i).val.1.withCtrl g hc).evolution_apply (igood_withCtrl hg hc) _ p
  change ∑ Φ ∈ s, ⟪u, h₀⟫_ℂ • (((√(if path i = Φ then w i else 0) : ℝ) : ℂ) •
      ((x i).val.1.N (g ((lv.withCtrl g).dec (regRec lv.B.prog p.1)))).evolution
        (vec 0 φ (x i).val.2) p) =
    ⟪u, h₀⟫_ℂ • (((√(if path i ∈ s then w i else 0) : ℝ) : ℂ) •
      ((x i).val.1.withCtrl g hc).evolution (vec 0 φ (x i).val.2) p)
  rw [e, ← smul_sum, ← sum_smul, ← Complex.ofReal_sum]
  congr 3
  simp only [apply_ite Real.sqrt, Real.sqrt_zero]
  rw [sum_ite_eq]

/-- **A mixture of realizations is a locally bounded family** (Definition 14.1 in the form of
eqs. (15.59)-(15.61)): if the probability that all locations of a set `S` are faulty is at most
`p ^ |S|`, then the fault-path operators of the mixture are locally bounded with the rate `√p`. -/
theorem isFFFaultFamily_mixFam [Nontrivial H] (hg : IGood A lv) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : ∀ i, CPReal lv H (path i)) {φ : (lv.B.Q → F2) → ℂ} (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) {u : H}
    (hu : ‖u‖ = 1) {p : ℝ} (hp : 0 ≤ p)
    (hS : ∀ S : Finset lv.B.L, ∑ i with S ⊆ path i, w i ≤ p ^ #S) :
    IsFFFaultFamily lv φ (mixFam w x φ u) fun _ => √p where
  mem κ Φ h₀ := by
    classical
    refine Submodule.smul_mem _ _ ?_
    rw [mixVec_eq_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h : path i = Φ
    · refine Submodule.smul_mem _ _ (mapBath_mem_runSpanF _ ?_)
      obtain ⟨-, hB, hV⟩ := (x i).property.2 κ
      rw [QCoh.vec_eq_tensV]
      exact QNoise.evolution_mem_runSpanF _ hB (h ▸ hV) _ _
    · rw [ite_eq_right h, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
      exact Submodule.zero_mem _
  bound g hc S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      fun h₀ => ?_
    rw [sum_ffFam_mixFam hg w x φ u hc, norm_smul, mul_comm, prod_const]
    have hw' : ∀ i, 0 ≤ if path i ∈ (univ.filter fun Φ => S ⊆ Φ) then w i else 0 := fun i => by
      split_ifs
      exacts [hw i, le_rfl]
    refine mul_le_mul ?_ ((norm_inner_le_norm u h₀).trans_eq (by rw [hu, one_mul]))
      (norm_nonneg _) (by positivity)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [norm_sq_mixVec hw', ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hp]
    refine le_of_eq_of_le ?_ (hS S)
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [(x i).norm_evolution hg hφ hc, one_pow, mul_one]
    simp only [mem_filter, mem_univ, true_and]

/-- The operators of a mixture add up to the purified mixture of the evolutions. -/
theorem sum_univ_ffFam_mixFam (hg : IGood A lv) (w : I → ℝ) (x : ∀ i, CPReal lv H (path i))
    (φ : (lv.B.Q → F2) → ℂ) {u : H} (hu : ‖u‖ = 1) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) : (∑ Φ, ffFam lv g (mixFam w x φ u) Φ) u =
      mixVec w fun i => ((x i).val.1.withCtrl g hc).evolution (vec 0 φ (x i).val.2) := by
  rw [sum_ffFam_mixFam hg w x φ u hc, inner_self_eq_norm_sq_to_K, hu]
  simp only [mem_univ, ite_true, Complex.coe_algebraMap, Complex.ofReal_one, one_pow, one_smul]

/-- The operators of a mixture add up to an evolution that preserves the norm. -/
theorem norm_sum_ffFam_mixFam (hg : IGood A lv) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (x : ∀ i, CPReal lv H (path i)) {φ : (lv.B.Q → F2) → ℂ}
    (hφ : ∑ y, ‖φ y‖ ^ 2 = 1) {u : H} (hu : ‖u‖ = 1) {g : (A.C.L → Bool) → A.C.L → Bool}
    (hc : IsCausalMap A g) : ‖(∑ Φ, ffFam lv g (mixFam w x φ u) Φ) u‖ = 1 := by
  rw [sum_univ_ffFam_mixFam hg w x φ hu hc]
  refine (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp ?_
  rw [norm_sq_mixVec hw, one_pow]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hw1
  rw [(x i).norm_evolution hg hφ hc, one_pow, mul_one]

/-- **The outcome distribution of the operators of a mixture** is the mixture of the outcome
distributions of the realizations. -/
theorem outDistQ_sum_ffFam_mixFam [DecidableEq Out] (hg : IGood A lv) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (x : ∀ i, CPReal lv H (path i)) (φ : (lv.B.Q → F2) → ℂ) {u : H}
    (hu : ‖u‖ = 1) (o : Out) :
    outDistQ (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
      ((∑ Φ, ffFam lv id (mixFam w x φ u) Φ) u) o = ∑ i, w i * (x i).out φ o := by
  rw [sum_univ_ffFam_mixFam hg w x φ hu isCausalMap_id]
  exact outDistQ_mixVec hw _ _ o

end Real

/-! ### Instruments at the faulty locations -/

section Kraus

variable {Out : Type} {A : FCircuit Out} {lv : ILevel A} {K : Type} [Fintype K] [DecidableEq K]
  [Inhabited K]

/-- The Kraus operators of a level whose locations in `Φ` apply the instrument `M l k b` (`k` the
Kraus label, `b` the recorded bit), a function of the ideal instrument that the controller chooses
on the record `κ`, and whose other locations are ideal. -/
noncomputable def faultK (lv : ILevel A) (Φ : Finset lv.B.L)
    (M : lv.B.L → (Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) → K → Bool →
      Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) (κ : A.C.L → Bool) (l : lv.B.L) (k : K) (b : Bool) :
    Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ :=
  if l ∈ Φ then M l (selK lv κ l) k b else if k = default then selK lv κ l b else 0

/-- The amplitudes of the ideal part: none at a faulty location, that of the default Kraus label
at the others. -/
def faultC (Φ : Finset lv.B.L) (l : lv.B.L) (k : K) (_ : Bool) : ℂ :=
  if l ∈ Φ then 0 else if k = default then 1 else 0

variable {Φ : Finset lv.B.L} {M : lv.B.L → (Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) → K →
    Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ}

omit [Fintype K] in
/-- A location outside the fault path has no faulty part. -/
theorem faultK_sub {κ : A.C.L → Bool} {l : lv.B.L} (hl : l ∉ Φ) (k : K) (b : Bool) :
    faultK lv Φ M κ l k b - faultC Φ l k b • selK lv κ l b = 0 := by
  rw [faultK, faultC, ite_eq_right hl, ite_eq_right hl]
  split_ifs <;> simp

omit [Fintype K] in
/-- The Kraus operators of a location act on its qubits. -/
theorem isLocalMat_faultK (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b)) (κ : A.C.L → Bool) (l : lv.B.L)
    (k : K) (b : Bool) : IsLocalMat (opSupp (opOf lv.B l)) (faultK lv Φ M κ l k b) := by
  unfold faultK
  split_ifs with h1 h2
  · exact hloc κ l h1 k b
  · exact isLocalMat_selK lv κ l b
  · have h := (isLocalMat_selK lv κ l b).smul (0 : ℂ)
    rwa [zero_smul] at h

/-- The Kraus operators of every location are trace preserving. -/
theorem sum_faultK (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ *
      M l (selK lv κ l) k b = 1) (κ : A.C.L → Bool) (l : lv.B.L) :
    ∑ k, ∑ b, (faultK lv Φ M κ l k b)ᴴ * faultK lv Φ M κ l k b = 1 := by
  by_cases h : l ∈ Φ
  · simp only [faultK, ite_eq_left h]
    exact hsum κ l h
  · simp only [faultK, ite_eq_right h]
    rw [sum_eq_single default]
    · simp only [ite_true]
      exact sum_selK_conj lv κ l
    · intro k _ hk
      simp [hk]
    · exact fun h => absurd (mem_univ _) h

/-- The amplitudes are within `1` of the ideal instrument. -/
theorem posSemidef_faultK (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ *
      M l (selK lv κ l) k b = 1) (κ : A.C.L → Bool) (l : lv.B.L) :
    ((((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) -
      ∑ k, ∑ b, (faultK lv Φ M κ l k b - faultC Φ l k b • selK lv κ l b)ᴴ *
        (faultK lv Φ M κ l k b - faultC Φ l k b • selK lv κ l b)).PosSemidef := by
  rw [one_pow, Complex.ofReal_one, one_smul]
  by_cases h : l ∈ Φ
  · have e : ∀ (k : K) b, faultC Φ l k b = 0 := fun k b => ite_eq_left h
    simp only [e, zero_smul, sub_zero]
    rw [sum_faultK hsum κ l, sub_self]
    exact PosSemidef.zero
  · simp only [faultK_sub h, Matrix.mul_zero, sum_const_zero, sub_zero]
    exact PosSemidef.one

/-- **The noise of the record `κ` of instruments at the faulty locations.** -/
noncomputable def krausSlice (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b))
    (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ * M l (selK lv κ l) k b = 1)
    (κ : A.C.L → Bool) : QNoise (lv.slice κ) (Bath K) 1 :=
  QNoise.ofKraus zero_le_one (faultK lv Φ M κ) (faultC Φ) bathS bathS_orth
    (fun x hx k b => by
      rw [← opOf_eq' (lv.slice κ) hx]
      exact isLocalMat_faultK hloc κ x.1 k b)
    (sum_faultK hsum κ) fun x hx => by
      have h := posSemidef_faultK hsum κ x.1
      rwa [selK_eq_idealK lv κ hx] at h

/-- **Instruments at the faulty locations as a coherent noise with feed-forward.** -/
noncomputable def krausNoise (hg : IGood A lv) (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b))
    (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ * M l (selK lv κ l) k b = 1) :
    FFNoise lv (Bath K) 1 where
  N := krausSlice hloc hsum
  causal κ κ' l h := by
    have e := selK_eq lv hg l h
    have e' : faultK lv Φ M κ l = faultK lv Φ M κ' l := by
      unfold faultK
      rw [e]
    refine ⟨congrArg (fun X => slotSum l X bathS) e', ?_⟩
    exact congrArg (fun X => slotOp l X
      fun b => ∑ k, faultC Φ l k b • (bathS k).toContinuousLinearMap) e

/-- Instruments at the faulty locations preserve the norm of computer and bath. -/
theorem krausSlice_isIsometric (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b))
    (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ * M l (selK lv κ l) k b = 1)
    (κ : A.C.L → Bool) : (krausSlice hloc hsum κ).IsIsometric := by
  unfold krausSlice
  exact QNoise.ofKraus_isIsometric

/-- The ideal parts of instruments at the faulty locations act on the bath independently of the
outcome. -/
theorem krausSlice_bathIndep (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b))
    (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ * M l (selK lv κ l) k b = 1)
    (κ : A.C.L → Bool) : (krausSlice hloc hsum κ).BathIndep := fun x hx =>
  ⟨∑ k : K, faultC Φ x.1 k false • (bathS k).toContinuousLinearMap,
    congrArg (fun X => slotOp x.1 X
      fun _ => ∑ k : K, faultC Φ x.1 k false • (bathS k).toContinuousLinearMap)
      (selK_eq_idealK lv κ hx)⟩

/-- The locations without fault are ideal. -/
theorem krausSlice_V (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b))
    (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ * M l (selK lv κ l) k b = 1)
    (κ : A.C.L → Bool) (l : lv.B.L) (hl : l ∉ Φ) :
    (krausSlice hloc hsum κ).V l = (krausSlice hloc hsum κ).G l := by
  refine sub_eq_zero.mp ((slotSum_sub_slotOp l (faultK lv Φ M κ l) (selK lv κ l)
    (faultC Φ l) bathS).trans ?_)
  simp only [faultK_sub hl]
  ext Ψ p
  simp [slotSum_apply]

/-- **Quantum operations at the faulty locations are a realization** (Definition 14.1): the
location `l ∈ Φ` applies any instrument with Kraus operators `M l k b` on its qubits (`k` in a
finite set of labels, `b` the recorded bit), which may depend on the ideal instrument that the
controller chooses; the other locations are ideal. The bath holds the Kraus labels. -/
noncomputable def CPReal.ofKraus (hg : IGood A lv) (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b))
    (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ * M l (selK lv κ l) k b = 1) :
    CPReal lv (Bath K) Φ :=
  ⟨(krausNoise hg hloc hsum, bathVac K), norm_bathVac K, fun κ =>
    ⟨krausSlice_isIsometric hloc hsum κ, krausSlice_bathIndep hloc hsum κ,
      krausSlice_V hloc hsum κ⟩⟩

/-- The weights of instruments at the faulty locations on a record: the Born rule over the Kraus
labels. -/
theorem norm_sq_krausSlice_evolution (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b))
    (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ * M l (selK lv κ l) k b = 1)
    (κ : A.C.L → Bool) (φ : (lv.B.Q → F2) → ℂ) (s : lv.B.L → Bool) (y : lv.B.Q → F2) :
    ‖(krausSlice hloc hsum κ).evolution (vec 0 φ (bathVac K)) (s, y)‖ ^ 2 =
      ∑ c : lv.B.L → K, Complex.normSq (((lv.B.prog.map fun x =>
        faultK lv Φ M κ x.1 (c x.1) (s x.1)).reverse.prod *ᵥ φ) y) := by
  unfold krausSlice
  exact QNoise.norm_sq_ofKraus_evolution_apply (D := lv.slice κ) φ (norm_bathVac K) (s, y)

/-- **The outcome distribution of instruments at the faulty locations** is the Born rule over the
Kraus labels `λ` and the records `s`, the gates of the branch being chosen on the logical record
decoded from `s`. -/
theorem CPReal.out_ofKraus [DecidableEq Out] (hg : IGood A lv) (hloc : ∀ κ, ∀ l ∈ Φ, ∀ k b,
      IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) k b))
    (hsum : ∀ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M l (selK lv κ l) k b)ᴴ * M l (selK lv κ l) k b = 1)
    (φ : (lv.B.Q → F2) → ℂ) (o : Out) :
    (CPReal.ofKraus hg hloc hsum).out φ o =
      ∑ s : lv.B.L → Bool with A.C.readout (lv.dec (regRec lv.B.prog s)) = o,
        ∑ y, ∑ c : lv.B.L → K, Complex.normSq (((lv.B.prog.map fun x =>
          faultK lv Φ M (lv.dec (regRec lv.B.prog s)) x.1 (c x.1) (s x.1)).reverse.prod *ᵥ φ)
            y) := by
  rw [CPReal.out, outDistQ, sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : A.C.readout (lv.dec (regRec lv.B.prog s)) = o
  · rw [ite_eq_left h]
    refine sum_congr rfl fun y _ => ?_
    rw [ite_eq_left h]
    refine (congrArg (fun v => ‖v‖ ^ 2) ((krausNoise hg hloc hsum).evolution_apply hg
      (vec 0 φ (bathVac K)) (s, y))).trans ?_
    exact norm_sq_krausSlice_evolution hloc hsum _ φ s y
  · rw [ite_eq_right h]
    exact sum_eq_zero fun y _ => ite_eq_right h

end Kraus

end QFF

/-! ### The scheduled tower under adversarial noise -/

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

universe u

/-- The bound on the bad fault paths vanishes at the rate `0`. -/
theorem malBound_zero (a b : ℝ) (N₀ N K r n : ℕ) : malBound a b N₀ N K r n 0 = 0 := by
  have h : ∀ r, malCost r 0 = 0 := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => simp [malCost, ih]
  simp [malBound, h]

/-- **Mixtures of realizations on the scheduled tower with distillation factories, at every number
of rounds and every level.** There are constants `a, b ≥ 1` with the following property. Take a
circuit `A` consuming magic states, each fed by a factory of `r` rounds, the composite circuit with
its locations in any order (`QHam.Listing`), a magic register consisting of its leaves, and a
mixture of realizations of the level `n` of the scheduled tower (`QFF.CPReal`), such that all
locations of a set `S` are faulty with probability at most `p ^ |S|`, where `√p ≤ 1`, `a √p ≤ 1`
and `N₀ (a √p) ^ (2 ^ n) ≤ 1`. From perfect raw magic states on the leaves, the outcome
distribution is within statistical distance `e (2 + 2 e)` of the law of `A` on perfect magic
states, `e` the bound `QHam.malBound` at the rate `√p`. -/
theorem exists_statDist_mixture_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
      {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜},
      IsLeafReg A M (Fac.depth r) S → ∀ (n : ℕ) {H : Type u} [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [Nontrivial H] {I : Type} [Fintype I] {w : I → ℝ},
        (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∀ {path : I → Finset (SMagic.lvn S n).B.L}
        (x : ∀ i, CPReal (SMagic.lvn S n) H (path i)) {p : ℝ}, 0 ≤ p →
        (∀ T : Finset (SMagic.lvn S n).B.L, ∑ i with T ⊆ path i, w i ≤ p ^ #T) →
        √p ≤ 1 → a * √p ≤ 1 → (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * √p) ^ 2 ^ n ≤ 1 →
        ∀ e : ℝ, e = malBound a b (Fintype.card (jlevelW S 0).B.L)
            (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n √p →
          statDist (fun o => ∑ i, w i * (x i).out (isoM (jlevelW S n).ι *ᵥ tT) o)
            (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_of_isFFFaultFamily.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out Rm _ _ _ _ A M r Λ 𝓜 _ S hS n H _ _ _ I _ w hw hw1 path x p hp hT h1 h2 hN e he
  have hj := SMagic.jgood_levelW S n
  have hg : IGood _ (SMagic.lvn S n) := hj.igood isDensity_sigmaT
  have hφ : ∑ y, ‖(isoM (jlevelW S n).ι *ᵥ tT) y‖ ^ 2 = 1 := sum_norm_isoM hj.inj isDensity_sigmaT
  obtain ⟨u, hu⟩ := exists_norm_eq H zero_le_one
  have h := hab hS n (isFFFaultFamily_mixFam hg hw x hφ hu hp hT) (Real.sqrt_nonneg p) h1 h2 hN u
    hu.le (fun g hc => norm_sum_ffFam_mixFam hg hw hw1 x hφ hu hc) e he
  exact le_of_eq_of_le (congrArg (fun d => statDist d _)
    (funext fun o => (outDistQ_sum_ffFam_mixFam hg hw x _ hu o).symm)) h

/-! ### The scheduled tower as a noisy circuit -/

section Noisy

variable {Out Rm : Type} [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
  {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)]

/-- A realization of the level `n` without faults has the law of `A` on perfect magic states. -/
theorem cpReal_out_empty [Finite Out] {S : 𝓜} (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    (x : CPReal (SMagic.lvn S n) H ∅) :
    x.out (isoM (jlevelW S n).ι *ᵥ tT) = A.adaptLaw (embed M.ι sigmaT) := by
  have := Fintype.ofFinite Out
  obtain ⟨a, b, -, -, hab⟩ := exists_statDist_mixture_le.{u}
  have h := hab hS n (I := Unit) (w := fun _ => 1) (fun _ => zero_le_one) (by simp)
    (path := fun _ => ∅) (fun _ => x) le_rfl (fun T => by
      rcases T.eq_empty_or_nonempty with rfl | hT
      · simp
      · simp [subset_empty, hT.ne_empty, zero_pow (card_pos.mpr hT).ne']) (by simp) (by simp)
    (by simp) _ rfl
  rw [Real.sqrt_zero, malBound_zero, zero_mul] at h
  simp only [univ_unique, sum_singleton, one_mul] at h
  unfold statDist at h
  have h0 : ∑ o, |x.out (isoM (jlevelW S n).ι *ᵥ tT) o - A.adaptLaw (embed M.ι sigmaT) o| = 0 :=
    le_antisymm (by linarith) (sum_nonneg fun _ _ => abs_nonneg _)
  exact funext fun o => sub_eq_zero.mp
    (abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h0 o (mem_univ o)))

/-- **The level `n` of the scheduled tower with its factories as a noisy circuit** in the sense of
Definition 14.1: the realizations of a fault path are the coherent noises with feed-forward and a
bath `H` whose faults are confined to the path (`QFF.CPReal`), from perfect raw magic states on the
leaves; the ideal distribution is the law of the consumer `A` on perfect magic states. An
adversarial local stochastic noise on it is an `AdvNoise`. -/
noncomputable def cpNoisy [Fintype Out] {S : 𝓜} (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ)
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    NoisyCircuit.{0, 0, u} (SMagic.lvn S n).B.L Out where
  Real Φ := CPReal (SMagic.lvn S n) H Φ
  out x := x.out (isoM (jlevelW S n).ι *ᵥ tT)
  ideal := A.adaptLaw (embed M.ι sigmaT)
  isProbDist_out x := x.isProbDist_out ((SMagic.jgood_levelW S n).igood isDensity_sigmaT)
    (sum_norm_isoM (SMagic.jgood_levelW S n).inj isDensity_sigmaT)
  isProbDist_ideal := MTower.isProbDist_adaptLaw A (isDensity_embed M.inj isDensity_sigmaT)
  out_empty x := cpReal_out_empty hS n x

/-- **Quantum operations at the faulty locations as adversarial local stochastic noise**
(Definition 14.1): a fault path `Φ` with a local stochastic distribution, and at every location
`l ∈ Φ` any instrument with the Kraus operators `M Φ l k b` on the qubits of `l`, which may depend
on the whole fault path and on the ideal instrument that the controller chooses. The outcome
distribution of a fault path is the Born rule (`QFF.CPReal.out_ofKraus`). -/
noncomputable def cpNoisyKraus [Fintype Out] {S : 𝓜} (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ)
    {K : Type} [Fintype K] [DecidableEq K] [Inhabited K] {w : Finset (SMagic.lvn S n).B.L → ℝ}
    {p : (SMagic.lvn S n).B.L → ℝ} (h : IsLocalStochastic w p)
    (M' : Finset (SMagic.lvn S n).B.L → (SMagic.lvn S n).B.L →
      (Bool → Matrix ((SMagic.lvn S n).B.Q → F2) ((SMagic.lvn S n).B.Q → F2) ℂ) → K → Bool →
        Matrix ((SMagic.lvn S n).B.Q → F2) ((SMagic.lvn S n).B.Q → F2) ℂ)
    (hloc : ∀ Φ κ, ∀ l ∈ Φ, ∀ k b, IsLocalMat (opSupp (opOf (SMagic.lvn S n).B l))
      (M' Φ l (QCohU.selK (SMagic.lvn S n) κ l) k b))
    (hsum : ∀ Φ κ, ∀ l ∈ Φ, ∑ k, ∑ b, (M' Φ l (QCohU.selK (SMagic.lvn S n) κ l) k b)ᴴ *
      M' Φ l (QCohU.selK (SMagic.lvn S n) κ l) k b = 1) :
    AdvNoise (cpNoisy hS n (Bath K)) (Finset (SMagic.lvn S n).B.L) :=
  AdvNoise.ofLocalStochastic (cpNoisy hS n (Bath K)) h fun Φ =>
    CPReal.ofKraus ((SMagic.jgood_levelW S n).igood isDensity_sigmaT) (hloc Φ) (hsum Φ)

end Noisy

/-- **Adversarial local stochastic noise with quantum operations on the scheduled tower with
distillation factories, at every number of rounds and every level** (Definition 14.1 for circuits
that consume magic states). There are constants `a, b ≥ 1` with the following property. Take a
circuit `A` consuming magic states, each fed by a factory of `r` rounds, the composite circuit
with its locations in any order (`QHam.Listing`), a magic register consisting of its leaves, a
bath `H`, and an adversarial local stochastic noise with rates at most `p` on the level `n` of the
scheduled tower, where `√p ≤ 1`, `a √p ≤ 1` and `N₀ (a √p) ^ (2 ^ n) ≤ 1`. Then the outcome
distribution is within statistical distance `e (2 + 2 e)` of the law of `A` on perfect magic
states, `e` the bound `QHam.malBound` at the rate `√p`. -/
theorem exists_statDist_cpNoisy_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      {A : FCircuit Out} {M : MagicIn A Rm} {r : ℕ} {Λ : Listing (compW A M (Fac.depth r))}
      {𝓜 : Type} [SMagic 𝓜 (relist (compW A M (Fac.depth r)) Λ) (Rm × (Fac.depth r).Lv)] {S : 𝓜}
      (hS : IsLeafReg A M (Fac.depth r) S) (n : ℕ) {H : Type u} [NormedAddCommGroup H]
        [InnerProductSpace ℂ H] [Nontrivial H] {I : Type*} [Fintype I]
        (ν : AdvNoise (cpNoisy hS n H) I) {p : ℝ}, 0 ≤ p → (∀ l, ν.rate l ≤ p) →
        √p ≤ 1 → a * √p ≤ 1 → (Fintype.card (jlevelW S 0).B.L : ℝ) * (a * √p) ^ 2 ^ n ≤ 1 →
        ∀ e : ℝ, e = malBound a b (Fintype.card (jlevelW S 0).B.L)
            (Fintype.card (comp A M (Fac.depth r)).C.L) (Fintype.card Rm) r n √p →
          statDist ν.out (A.adaptLaw (embed M.ι sigmaT)) ≤ e * (2 + 2 * e) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_mixture_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out Rm _ _ _ _ A M r Λ 𝓜 _ S hS n H _ _ _ I _ ν p hp hr h1 h2 hN e he
  let c := (Fintype.equivFin I).symm
  have h := hab hS n (w := fun i => ν.w (c i)) (fun i => ν.w_nonneg _)
    ((c.sum_comp ν.w).trans ν.w_sum) (fun i => ν.real (c i)) hp (fun T => by
      rw [sum_filter]
      refine ((c.sum_comp fun i => if T ⊆ ν.path i then ν.w i else 0).trans
        (sum_filter _ _).symm).trans_le ((ν.sum_superset_le T).trans ?_)
      rw [← prod_const]
      exact prod_le_prod₀ (fun l _ => ν.rate_nonneg l) fun l _ => hr l) h1 h2 hN e he
  exact le_of_eq_of_le (congrArg (fun d => statDist d _)
    (funext fun o => (c.sum_comp fun i => ν.w i * (cpNoisy hS n H).out (ν.real i) o).symm)) h

end QHam
