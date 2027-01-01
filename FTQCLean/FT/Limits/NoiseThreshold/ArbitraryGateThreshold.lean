/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.NoiseThreshold.ChiSquare
import FTQCLean.Quantum.Channel.Operations

/-!
# An upper bound on the threshold for arbitrary `k`-qubit operations

**Theorem** (`ArbitraryGates.abs_sub_le_of_fanIn`). Consider a circuit of arbitrary quantum
operations (trace-preserving channels) of fan-in at most `k`, in which every input qubit of every
gate is depolarized with strength `q`, that is, replaced by the maximally mixed state with
probability `q`. For any two input states, any set `S` of output qubits and any test on `S`, the
probabilities of the test after `t` steps differ by at most `√(|S| (k η) ^ t)`, where
`η = 3 (1 - q)² / (1 + 2 (1 - q))`.

Hence the output forgets the input, in depth `O(log |S|)`, as soon as `k η < 1`, which means
`q > 1 - (1 + √(1 + 3 k)) / (3 k)` (`mul_eta_lt_one_iff`). In particular `q ≥ 1 - 1 / √(3 k)`
suffices (`mul_eta_lt_one_of_sqrt_le`), and `q ≥ 0.3925` for two-qubit operations
(`two_mul_eta_lt_one`).

## Comparison

Noise above which circuits of gates of fan-in `k` forget their input:

* arbitrary gates, Razborov (arXiv:quant-ph/0310136): `1 - 1 / k`, that is `0.5` for `k = 2`;
* mixtures of unitaries and arbitrary one-qubit gates, Kempe, Regev, Unger and de Wolf
  (arXiv:0802.1464, Theorem 1): `1 - √(2 ^ (1 / k) - 1)`, that is `0.357` for `k = 2`;
* arbitrary gates, this file: `1 - (1 + √(1 + 3 k)) / (3 k) ≤ 1 - 1 / √(3 k)`, that is `0.3925`
  for `k = 2`.

Kempe et al. (Section 1) call the first two results incomparable, because Razborov "allows arbitrary
`k`-qubit gates and not just mixtures of unitaries". The theorem here has arbitrary gates and the
square-root dependence on `k`. For mixtures of unitaries the constant of Kempe et al. is better.
Their model has almost noiseless one-qubit gates; it is covered by `abs_sub_le_of_gates`, where
the noise strength may be different for every qubit and time and only
`∑ η (1 - q i) ≤ r < 1` over the inputs of each gate is needed.

## Other consequences

* `abs_sub_le_of_backwardCone` allows a set `R` of qubits on which the two inputs agree. If the
  circuit does not write to `R`, this is a noiseless quantum reference system, entangled with the
  input.
* `abs_sub_le_memory`, `abs_sub_le_memory_exp`: between rounds of noise the `n` qubits undergo
  arbitrary global channels. The advantage after `t` rounds is at most
  `exp (- (1 - η) ^ n t / 2)`. This is an explicit form, for depolarizing noise, of Theorem 1 of
  Fawzi, Müller-Hermes and Shayeghi (arXiv:2202.00119).

## Method

The divergence of `FTQCLean.FT.Limits.NoiseThreshold.ChiSquare` contracts quadratically under noise
and decreases under every channel. Every depolarized qubit acts at most like a qubit erased with
probability `1 - η`, so the bound on `S` is at most the expected number of surviving paths from `S`
back to the input. This is the scheme of Evans and Schulman for classical circuits.

## Not proved

* Noise acts on every wire that carries information, classical information included. With noiseless
  classical memory the input is not forgotten. For the transmission of quantum information, with
  free classical computation and gates of any fan-in, arXiv:2202.00119 excludes `q > 1/3`; that
  result is stronger than this one for its task and is not formalized here.
* The noise is depolarizing. The register has a fixed number of qubits; fresh qubits are produced by
  gates that ignore and overwrite some qubits (`IsGate`).
* The constant is not claimed to be optimal.
-/

open Matrix Finset FreshAncilla UpperBounds
open scoped ComplexOrder MatrixOrder

namespace ArbitraryGates

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Depolarizing noise with a strength for every qubit -/

section Noise

/-- Depolarizing the qubits of the list, the qubit `i` with strength `q i`: with probability `q i`
it is replaced by the maximally mixed state. -/
noncomputable def noise (q : ι → ℝ) : List ι → QubitOp ι →ₗ[ℂ] QubitOp ι
  | [] => LinearMap.id
  | i :: l => (noise q l).comp (depolSite (q i) i)

omit [Fintype ι] in
/-- For equal strengths this is the noise of `FreshAncilla.evolve`. -/
theorem noise_const (q : ℝ) : ∀ l : List ι, noise (fun _ => q) l = depolList q l
  | [] => rfl
  | i :: l => by rw [noise, noise_const q l, depolList]

theorem trace_noise (q : ι → ℝ) : ∀ (l : List ι) (X : QubitOp ι), (noise q l X).trace = X.trace
  | [], _ => rfl
  | i :: l, X => by
    rw [noise, LinearMap.comp_apply, trace_noise q l, depolSite_apply, trace_add, trace_smul,
      trace_smul, trace_twirl, ← add_smul]
    push_cast
    simp

omit [Fintype ι] in
theorem posSemidef_depolSite [Finite ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i : ι) {M : QubitOp ι}
    (hM : M.PosSemidef) : (depolSite q i M).PosSemidef := by
  rw [depolSite_apply]
  refine (hM.smul ?_).add ((posSemidef_twirl i hM).smul ?_)
  · exact_mod_cast sub_nonneg.2 hq1
  · exact_mod_cast hq0

omit [Fintype ι] in
theorem posSemidef_noise [Finite ι] {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    ∀ (l : List ι) {M : QubitOp ι}, M.PosSemidef → (noise q l M).PosSemidef
  | [], _, hM => hM
  | i :: l, _, hM => posSemidef_noise hq0 hq1 l (posSemidef_depolSite (hq0 i) (hq1 i) i hM)

/-- **Additive weights.** If the bound on every set `S` is a sum of weights over `S`, the noise
multiplies the weight of every depolarized qubit by its contraction coefficient. -/
theorem chiBound_noise {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    ∀ (l : List ι), l.Nodup → ∀ {w : ι → ℝ} {X M : QubitOp ι}, (∀ i, 0 ≤ w i) → M.PosSemidef →
      (∀ S : Finset ι, ChiBound S (∑ i ∈ S, w i) X M) → ∀ S : Finset ι,
        ChiBound S (∑ i ∈ S, w i * if i ∈ l then eta (1 - q i) else 1) (noise q l X) (noise q l M)
  | [], _, w, X, M, _, _, h, S => by simpa [noise] using h S
  | i :: l, hnd, w, X, M, hw, hM, h, S => by
    have hil : i ∉ l := (List.nodup_cons.1 hnd).1
    have he0 : 0 ≤ eta (1 - q i) := eta_nonneg (sub_nonneg.2 (hq1 i))
    set w' : ι → ℝ := fun j => if j = i then w j * eta (1 - q i) else w j with hw'
    have hw'0 (j : ι) : 0 ≤ w' j := by
      simp only [hw']
      split_ifs
      · exact mul_nonneg (hw j) he0
      · exact hw j
    have hstep (T : Finset ι) :
        ChiBound T (∑ j ∈ T, w' j) (depolSite (q i) i X) (depolSite (q i) i M) := by
      have h1 := (h T).depolSite (i := i) (hq0 i) (hq1 i) hM (sum_nonneg fun j _ => hw j)
        (sum_nonneg fun j _ => hw j) (h (T.erase i))
      convert h1 using 1
      by_cases hi : i ∈ T
      · rw [← add_sum_erase _ _ hi, ← add_sum_erase _ w hi]
        have : ∑ j ∈ T.erase i, w' j = ∑ j ∈ T.erase i, w j :=
          sum_congr rfl fun j hj => by simp [hw', ne_of_mem_erase hj]
        rw [this]
        simp only [hw', ite_true]
        ring
      · rw [erase_eq_of_notMem hi]
        have : ∑ j ∈ T, w' j = ∑ j ∈ T, w j :=
          sum_congr rfl fun j hj => by
            have : j ≠ i := fun e => hi (e ▸ hj)
            simp [hw', this]
        rw [this]
        ring
    have h2 := chiBound_noise hq0 hq1 l (List.nodup_cons.1 hnd).2 hw'0
      (posSemidef_depolSite (hq0 i) (hq1 i) i hM) hstep S
    rw [noise, LinearMap.comp_apply, LinearMap.comp_apply]
    convert h2 using 2 with j hj
    by_cases hji : j = i
    · subst hji
      simp [hw', hil]
    · simp [hw', hji]

/-- The noise on the whole register. -/
theorem chiBound_noise_all {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {w : ι → ℝ}
    {X M : QubitOp ι} (hw : ∀ i, 0 ≤ w i) (hM : M.PosSemidef)
    (h : ∀ S : Finset ι, ChiBound S (∑ i ∈ S, w i) X M) (S : Finset ι) :
    ChiBound S (∑ i ∈ S, w i * eta (1 - q i)) (noise q (Fintype.univList _) X)
        (noise q (Fintype.univList _) M) := by
  have h1 := chiBound_noise hq0 hq1 (Fintype.univList _) (nodup_toList _) hw hM h S
  simpa [Fintype.mem_univList] using h1

end Noise

/-! ## Noisy circuits of arbitrary channels -/

section Circuit

/-- The channel `K` has the *backward cone* `N`: in the Heisenberg picture an observable on the
qubits `S` becomes an observable on `⋃ j ∈ S, N j`. -/
def HasBackwardCone (N : ι → Finset ι) (K : KrausFamily (ι → ZMod 2) (ι → ZMod 2)) : Prop :=
  ∀ (S : Finset ι) (W : QubitOp ι), IsLocal S W → IsLocal (S.biUnion N) (K.adjoint.map W)

/-- A noisy circuit: in the step `t` every qubit `i` is depolarized with strength `q t i`, then the
layer `K t`, an arbitrary channel of the register, is applied. -/
noncomputable def run (q : ℕ → ι → ℝ) (K : ℕ → KrausFamily (ι → ZMod 2) (ι → ZMod 2)) (ρ :
    QubitOp ι) :
    ℕ → QubitOp ι
  | 0 => ρ
  | t + 1 => (K t).map (noise (q t) (Fintype.univList _) (run q K ρ t))

variable {q : ℕ → ι → ℝ} {K : ℕ → KrausFamily (ι → ZMod 2) (ι → ZMod 2)}

theorem run_sub (ρ σ : QubitOp ι) : ∀ t, run q K (ρ - σ) t = run q K ρ t - run q K σ t
  | 0 => rfl
  | t + 1 => by simp only [run, run_sub ρ σ t, map_sub]

theorem run_add (ρ σ : QubitOp ι) : ∀ t, run q K (ρ + σ) t = run q K ρ t + run q K σ t
  | 0 => rfl
  | t + 1 => by simp only [run, run_add ρ σ t, map_add]

theorem trace_run (hK : ∀ t, (K t).IsTP) (ρ : QubitOp ι) : ∀ t, (run q K ρ t).trace = ρ.trace
  | 0 => rfl
  | t + 1 => by rw [run, KrausFamily.trace_map (hK t), trace_noise, trace_run hK ρ t]

theorem posSemidef_run (hq0 : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t i, q t i ≤ 1) {ρ : QubitOp ι}
    (hρ : ρ.PosSemidef) : ∀ t, (run q K ρ t).PosSemidef
  | 0 => hρ
  | t + 1 => KrausFamily.map_posSemidef _
      (posSemidef_noise (hq0 t) (hq1 t) _ (posSemidef_run hq0 hq1 hρ t))

omit [Fintype ι] in
theorem sum_biUnion_le_sum (S : Finset ι) (N : ι → Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ S.biUnion N, f i ≤ ∑ j ∈ S, ∑ i ∈ N j, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [biUnion_insert, sum_insert hj]
    have h := sum_union_inter (s₁ := N j) (s₂ := S.biUnion N) (f := f)
    have h0 : 0 ≤ ∑ i ∈ N j ∩ S.biUnion N, f i := sum_nonneg fun i _ => hf i
    linarith

/-- **Forgetting, for layers given by their backward cones.** `R` is a set of qubits on which the
two inputs agree; it is an arbitrary quantum reference system or noiseless side memory when no
layer writes to it from outside (`hRcone`). -/
theorem abs_sub_le_of_backwardCone (hq0 : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t i, q t i ≤ 1)
    (hK : ∀ t, (K t).IsTP) {N : ℕ → ι → Finset ι} (hN : ∀ t, HasBackwardCone (N t) (K t))
    {R : Finset ι} {r : ℝ} (hr0 : 0 ≤ r) (hRcone : ∀ t, ∀ j ∈ R, N t j ⊆ R)
    (hr : ∀ t, ∀ j ∉ R, ∑ i ∈ N t j \ R, eta (1 - q t i) ≤ r)
    {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
      (hσ1 : σ.trace = 1)
    (hρσ : ∀ W, IsLocal R W → (W * ρ).trace = (W * σ).trace) (t : ℕ) {S : Finset ι} {E : QubitOp ι}
    (hE : IsLocal S E) (hEe : IsEffect E) :
    |(E * run q K ρ t).trace.re - (E * run q K σ t).trace.re| ≤ √((S \ R).card * r ^ t) := by
  have hM (t : ℕ) : (run q K (ρ + σ) t).PosSemidef := posSemidef_run hq0 hq1 (hρ.add hσ) t
  have key : ∀ t, ∀ S : Finset ι,
      ChiBound S (∑ i ∈ S, if i ∈ R then 0 else 2 * r ^ t) (run q K (ρ - σ) t)
        (run q K (ρ + σ) t) := by
    intro t
    induction t with
    | zero =>
      intro S
      by_cases hSR : S ⊆ R
      · intro W hW hWh
        have : (W * (ρ - σ)).trace = 0 := by
          rw [Matrix.mul_sub, trace_sub, hρσ W (hW.mono hSR), sub_self]
        have h0 : ∑ i ∈ S, (if i ∈ R then (0 : ℝ) else 2 * r ^ 0) = 0 :=
          sum_eq_zero fun i hi => by simp [hSR hi]
        rw [h0]
        simp [run, this]
      · obtain ⟨i, hiS, hiR⟩ := not_subset.1 hSR
        refine (chiBound_two hρ hσ hρ1 hσ1 S).mono_const ?_ (hρ.add hσ)
        have := single_le_sum (f := fun i => if i ∈ R then (0 : ℝ) else 2 * r ^ 0)
          (fun j _ => by split_ifs <;> positivity) hiS
        simpa [hiR] using this
    | succ t ih =>
      intro S
      have hw (i : ι) : (0 : ℝ) ≤ if i ∈ R then 0 else 2 * r ^ t := by split_ifs <;> positivity
      have h1 := chiBound_noise_all (hq0 t) (hq1 t) hw (hM t) ih (S.biUnion (N t))
      have hMn := posSemidef_noise (hq0 t) (hq1 t) (Fintype.univList _) (hM t)
      have hterm (i : ι) : 0 ≤ (if i ∈ R then (0 : ℝ) else 2 * r ^ t) * eta (1 - q t i) :=
        mul_nonneg (hw i) (eta_nonneg (sub_nonneg.2 (hq1 t i)))
      refine ((h1.map (hK t) (sum_nonneg fun i _ => hterm i) hMn (hN t S))).mono_const ?_
        (KrausFamily.map_posSemidef _ hMn)
      refine (sum_biUnion_le_sum S (N t) hterm).trans (sum_le_sum fun j _ => ?_)
      by_cases hj : j ∈ R
      · rw [ite_eq_left hj]
        exact (sum_eq_zero fun i hi => by simp [hRcone t j hj hi]).le
      · rw [ite_eq_right hj]
        calc ∑ i ∈ N t j, (if i ∈ R then (0 : ℝ) else 2 * r ^ t) * eta (1 - q t i)
            = ∑ i ∈ N t j \ R, 2 * r ^ t * eta (1 - q t i) := by
              rw [sdiff_eq_filter, sum_filter]
              refine sum_congr rfl fun i _ => ?_
              by_cases hi : i ∈ R <;> simp [hi]
          _ = 2 * r ^ t * ∑ i ∈ N t j \ R, eta (1 - q t i) := by rw [mul_sum]
          _ ≤ 2 * r ^ t * r := mul_le_mul_of_nonneg_left (hr t j hj) (by positivity)
          _ = 2 * r ^ (t + 1) := by ring
  have h := key t S
  rw [run_sub, run_add] at h
  refine (h.abs_sub_le (posSemidef_run hq0 hq1 hρ t) (posSemidef_run hq0 hq1 hσ t)
    (by rw [trace_run hK, hρ1]) (by rw [trace_run hK, hσ1])
    (sum_nonneg fun i _ => by split_ifs <;> positivity) hE hEe).trans_eq ?_
  congr 1
  have : ∑ i ∈ S, (if i ∈ R then (0 : ℝ) else 2 * r ^ t) = ∑ i ∈ S \ R, 2 * r ^ t := by
    rw [sdiff_eq_filter, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ R <;> simp [hi]
  rw [this, sum_const, nsmul_eq_mul]
  ring

end Circuit

/-! ## Layers of gates of bounded fan-in -/

section Gates

/-- `K` is a *gate on the qubits `B` with inputs `A`*: an arbitrary trace-preserving channel (Kraus
operators on `B`) whose result does not depend on the qubits of `B` outside `A`. Those qubits only
receive outputs, for instance fresh ancillas or measurement results. The case `A = B` is an
arbitrary channel on `B`. -/
structure IsGate (B A : Finset ι) (K : KrausFamily (ι → ZMod 2) (ι → ZMod 2)) : Prop where
  isTP : K.IsTP
  subset : A ⊆ B
  isLocal : ∀ j, IsLocal B (K.op j)
  ignores : ∀ i ∈ B, i ∉ A → ∀ X, K.map (twirl i X) = K.map X

/-- Every trace-preserving channel acting on the qubits `B` is a gate with inputs `B`. -/
theorem isGate_self {B : Finset ι} {K : KrausFamily (ι → ZMod 2) (ι → ZMod 2)} (hK : K.IsTP)
    (hB : ∀ j, IsLocal B (K.op j)) : IsGate B B K :=
  ⟨hK, Subset.rfl, hB, fun _ h h' => absurd h h'⟩

theorem trace_mul_map (K : KrausFamily (ι → ZMod 2) (ι → ZMod 2)) (A Z : QubitOp ι) :
    (A * K.map Z).trace = (K.adjoint.map A * Z).trace := by
  rw [trace_mul_comm, KrausFamily.trace_map_mul, trace_mul_comm]

/-- The Heisenberg picture of a channel that ignores the qubit `i` gives observables that act
trivially on it. -/
theorem twirl_adjoint_map_of_ignores {i : ι} {K : KrausFamily (ι → ZMod 2) (ι → ZMod 2)}
    (h : ∀ X, K.map (twirl i X) = K.map X) (W : QubitOp ι) :
    twirl i (K.adjoint.map W) = K.adjoint.map W := by
  refine Matrix.ext_iff_trace_mul_right.2 fun X => ?_
  rw [← trace_mul_twirl, ← trace_mul_map, ← trace_mul_map, h]

variable {β : Type} [DecidableEq β]

/-- The qubits on which an observable on `T` acts after the gate of the block `b` with inputs `A`
in the Heisenberg picture. -/
def pullBack (blk : ι → β) (b : β) (A T : Finset ι) : Finset ι :=
  univ.filter fun i => if blk i = b then (∃ j ∈ T, blk j = b) ∧ i ∈ A else i ∈ T

/-- One gate in the Heisenberg picture. -/
theorem IsGate.isLocal_adjoint_map {blk : ι → β} {b : β} {A T : Finset ι}
    {K : KrausFamily (ι → ZMod 2) (ι → ZMod 2)} (hK : IsGate (blockSet blk b) A K) {W : QubitOp ι}
    (hW : IsLocal T W) : IsLocal (pullBack blk b A T) (K.adjoint.map W) := by
  have hsum : K.adjoint.map W = ∑ j, (K.op j)ᴴ * W * K.op j := by
    simp [KrausFamily.map_apply, KrausFamily.adjoint]
  intro i hi
  simp only [pullBack, mem_filter, mem_univ, true_and] at hi
  by_cases hib : blk i = b
  · rw [ite_eq_left hib] at hi
    have hiB : i ∈ blockSet blk b := by simp [blockSet, hib]
    by_cases hT : ∃ j ∈ T, blk j = b
    · exact twirl_adjoint_map_of_ignores (hK.ignores i hiB fun hA => hi ⟨hT, hA⟩) W
    · -- the observable commutes with the gate
      have hdisj : Disjoint T (blockSet blk b) := disjoint_left.2 fun j hj hjb =>
        hT ⟨j, hj, by simpa [blockSet] using hjb⟩
      have h1 : ∑ j, (K.op j)ᴴ * K.op j = (1 : QubitOp ι) :=
        KrausFamily.isTP_iff_effect_eq_one.1 hK.isTP
      have hE : K.adjoint.map W = W := by
        rw [hsum]
        calc ∑ j, (K.op j)ᴴ * W * K.op j = ∑ j, (K.op j)ᴴ * K.op j * W := by
              refine sum_congr rfl fun j _ => ?_
              rw [Matrix.mul_assoc, hW.commute_of_disjoint (hK.isLocal j) hdisj, Matrix.mul_assoc]
          _ = W := by rw [← Matrix.sum_mul, h1, Matrix.one_mul]
      rw [hE]
      exact hW i fun hiT => hT ⟨i, hiT, hib⟩
  · rw [ite_eq_right hib] at hi
    have hiB : i ∉ blockSet blk b := by simp [blockSet, hib]
    rw [hsum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    have h1 := hK.isLocal j i hiB
    exact twirl_mul_of_eq (twirl_mul_of_eq (twirl_conjTranspose_of_eq h1) (hW i hi)) h1

/-- The identity channel. -/
def idKraus : KrausFamily (ι → ZMod 2) (ι → ZMod 2) := KrausFamily.single 1

/-- The layer of the gates `G b` for `b` in a list. -/
noncomputable def layer (G : β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)) :
    List β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)
  | [] => idKraus
  | b :: L => (layer G L).comp (G b)

omit [DecidableEq β] in
theorem isTP_layer {G : β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)} (hG : ∀ b, (G b).IsTP) :
    ∀ L, (layer G L).IsTP
  | [] => by
    rw [KrausFamily.isTP_iff_effect_eq_one, layer, idKraus, KrausFamily.effect_single]
    simp
  | b :: L => (isTP_layer hG L).comp (hG b)

/-- A layer of gates on disjoint blocks in the Heisenberg picture. -/
theorem isLocal_adjoint_map_layer {blk : ι → β} {A : β → Finset ι}
    {G : β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)}
    (hG : ∀ b, IsGate (blockSet blk b) (A b) (G b)) :
    ∀ (L : List β), L.Nodup → ∀ {S : Finset ι} {W : QubitOp ι}, IsLocal S W →
      IsLocal (univ.filter fun i => if blk i ∈ L then (∃ j ∈ S, blk j = blk i) ∧ i ∈ A (blk i)
        else i ∈ S) ((layer G L).adjoint.map W)
  | [], _, S, W, hW => by
    have : (layer G []).adjoint.map W = W := by
      refine Matrix.ext_iff_trace_mul_right.2 fun X => ?_
      rw [← trace_mul_map, layer, idKraus, KrausFamily.map_single]
      simp
    rw [this]
    exact hW.mono fun i hi => by simpa using hi
  | b :: L, hnd, S, W, hW => by
    have hbL : b ∉ L := (List.nodup_cons.1 hnd).1
    have hcomp : (layer G (b :: L)).adjoint.map W =
        (G b).adjoint.map ((layer G L).adjoint.map W) := by
      refine Matrix.ext_iff_trace_mul_right.2 fun X => ?_
      rw [← trace_mul_map, layer, KrausFamily.map_comp, trace_mul_map, trace_mul_map]
    rw [hcomp]
    refine ((hG b).isLocal_adjoint_map
      (isLocal_adjoint_map_layer hG L (List.nodup_cons.1 hnd).2 hW)).mono fun i hi => ?_
    simp only [pullBack, mem_filter, mem_univ, true_and] at hi ⊢
    by_cases hib : blk i = b
    · rw [ite_eq_left hib] at hi
      obtain ⟨⟨j, hj, hjb⟩, hiA⟩ := hi
      rw [hjb, ite_eq_right hbL] at hj
      rw [ite_eq_left (by simp [hib])]
      exact ⟨⟨j, hj, by rw [hjb, hib]⟩, by rwa [hib]⟩
    · rw [ite_eq_right hib] at hi
      by_cases hiL : blk i ∈ L
      · rw [ite_eq_left hiL] at hi
        rwa [ite_eq_left (by simp [hiL])]
      · rw [ite_eq_right hiL] at hi
        rwa [ite_eq_right (by simp [hib, hiL])]

/-- The backward cone of a qubit through a layer of gates on all blocks is the set of inputs of its
gate. -/
theorem hasBackwardCone_layer [Fintype β] {blk : ι → β} {A : β → Finset ι}
    {G : β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)}
    (hG : ∀ b, IsGate (blockSet blk b) (A b) (G b)) :
    HasBackwardCone (fun j => A (blk j)) (layer G univ.toList) := by
  intro S W hW
  refine (isLocal_adjoint_map_layer hG _ (nodup_toList _) hW).mono fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and, mem_toList, ite_true] at hi
  obtain ⟨⟨j, hj, hji⟩, hiA⟩ := hi
  exact mem_biUnion.2 ⟨j, hj, by rwa [hji]⟩

end Gates

/-! ## The threshold for arbitrary gates -/

section Threshold

variable {β : Type} [DecidableEq β] [Fintype β]

/-- **Noisy circuits of arbitrary gates forget their input.** In the step `t` the qubits are
partitioned into the blocks of `blk t`. The gate `G t b` is an arbitrary channel on its block with
the inputs `A t b`, and every qubit `i` is depolarized with strength `q t i` before the gate. If
the contraction coefficients `η (1 - q)` of the inputs of every gate add up to at most `r`, then
after `t` steps every test on the qubits `S` distinguishes any two input states with advantage at
most `√(|S| r ^ t)`.

This contains the model of Razborov (Theorem on `𝒢_k`, arXiv:quant-ph/0310136: arbitrary gates of
fan-in at most `k`) and that of Kempe, Regev, Unger and de Wolf (Theorem 1, arXiv:0802.1464: noise
of strength `ε_k` at the inputs of the `k`-qubit gates and arbitrarily weak noise on one-qubit
gates), and allows arbitrary channels where the second paper has mixtures of unitaries. -/
theorem abs_sub_le_of_gates {q : ℕ → ι → ℝ} (hq0 : ∀ t i, 0 ≤ q t i) (hq1 : ∀ t i, q t i ≤ 1)
    {blk : ℕ → ι → β} {A : ℕ → β → Finset ι}
    {G : ℕ → β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)}
    (hG : ∀ t b, IsGate (blockSet (blk t) b) (A t b) (G t b)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ t b, ∑ i ∈ A t b, eta (1 - q t i) ≤ r) {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) (t : ℕ) {S : Finset ι} {E :
      QubitOp ι}
    (hE : IsLocal S E) (hEe : IsEffect E) :
    |(E * run q (fun t => layer (G t) univ.toList) ρ t).trace.re -
      (E * run q (fun t => layer (G t) univ.toList) σ t).trace.re| ≤ √(S.card * r ^ t) := by
  have h := abs_sub_le_of_backwardCone (R := ∅) hq0 hq1
    (fun t => isTP_layer (fun b => (hG t b).isTP) univ.toList)
    (fun t => hasBackwardCone_layer (hG t)) hr0 (by simp)
    (fun t j _ => by simpa using hr t (blk t j)) hρ hσ hρ1 hσ1
    (fun W hW => by rw [hW.eq_smul_one_of_empty]; simp [hρ1, hσ1]) t hE hEe
  simpa using h

/-- **Gates of fan-in at most `k` and uniform noise.** The advantage of a test on `S` after `t`
steps is at most `√(|S| (k η (1 - q)) ^ t)`. Razborov's argument gives `|S| (k (1 - q)) ^ t`
(`UpperBounds.abs_sub_le_card_mul_pow`, there for layers of unitary gates). -/
theorem abs_sub_le_of_fanIn {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k : ℕ}
    {blk : ℕ → ι → β} {A : ℕ → β → Finset ι}
    {G : ℕ → β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)}
    (hG : ∀ t b, IsGate (blockSet (blk t) b) (A t b) (G t b)) (hk : ∀ t b, (A t b).card ≤ k)
    {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (t : ℕ) {S : Finset ι} {E : QubitOp ι} (hE : IsLocal S E)
      (hEe : IsEffect E) :
    |(E * run (fun _ _ => q) (fun t => layer (G t) univ.toList) ρ t).trace.re -
      (E * run (fun _ _ => q) (fun t => layer (G t) univ.toList) σ t).trace.re| ≤
        √(S.card * (k * eta (1 - q)) ^ t) := by
  have he := eta_nonneg (sub_nonneg.2 hq1)
  refine abs_sub_le_of_gates (fun _ _ => hq0) (fun _ _ => hq1) hG (by positivity)
    (fun t b => ?_) hρ hσ hρ1 hσ1 t hE hEe
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk t b) he

/-- **The threshold condition.** `k η (1 - q) < 1` exactly when
`1 - q < (1 + √(1 + 3 k)) / (3 k)`. -/
theorem mul_eta_lt_one_iff {k : ℕ} (hk : 0 < k) {q : ℝ} (hq1 : q ≤ 1) :
    k * eta (1 - q) < 1 ↔ 1 - (1 + √(1 + 3 * k)) / (3 * k) < q := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : 0 ≤ 1 - q := sub_nonneg.2 hq1
  have hs : √(1 + 3 * (k : ℝ)) ^ 2 = 1 + 3 * k := Real.sq_sqrt (by positivity)
  have hs1 : 1 < √(1 + 3 * (k : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  rw [eta, ← mul_div_assoc, div_lt_one (by positivity), sub_lt_comm, lt_div_iff₀ (by positivity)]
  set l := 1 - q
  set s := √(1 + 3 * (k : ℝ))
  -- `3 k (3 k l² - 2 l - 1) = (3 k l - 1)² - s²`
  have e : 3 * k * (k * (3 * l ^ 2) - (1 + 2 * l)) = 
      (l * (3 * k) - 1 - s) * (l * (3 * k) - 1 + s) := by
    linear_combination hs
  have hpos : 0 < l * (3 * k) - 1 + s := by
    have : 0 ≤ l * (3 * k) := by positivity
    linarith
  constructor
  · intro h
    have h1 : (l * (3 * k) - 1 - s) * (l * (3 * k) - 1 + s) < 0 := by
      rw [← e]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    by_contra hc
    exact absurd (mul_nonneg (by linarith) hpos.le) (not_le.2 h1)
  · intro h
    have h1 : (l * (3 * k) - 1 - s) * (l * (3 * k) - 1 + s) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hpos
    rw [← e] at h1
    by_contra hc
    exact absurd (mul_nonneg (by positivity) (by linarith)) (not_le.2 h1)

/-- **The power of `k`**: noise of strength `q ≥ 1 - 1 / √(3 k)` is above the threshold for
arbitrary gates of fan-in `k`. Razborov's bound for arbitrary gates is `1 - 1 / k`. -/
theorem mul_eta_lt_one_of_sqrt_le {k : ℕ} (hk : 0 < k) {q : ℝ} (hq1 : q ≤ 1)
    (hq : 1 - 1 / √(3 * k) ≤ q) : k * eta (1 - q) < 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl : 0 ≤ 1 - q := sub_nonneg.2 hq1
  rcases eq_or_lt_of_le hl with h0 | h0
  · rw [← h0]
    simp [eta]
  · have h1 : (1 - q) ^ 2 * (3 * k) ≤ 1 := by
      have h2 : (1 - q) * √(3 * k) ≤ 1 := by
        rw [← le_div_iff₀ (by positivity)]
        linarith
      calc (1 - q) ^ 2 * (3 * k) = ((1 - q) * √(3 * k)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ 1 := pow_le_one₀ (by positivity) h2
    rw [eta, ← mul_div_assoc, div_lt_one (by positivity)]
    linarith

/-- The new condition is weaker than Razborov's for every `k`, and strictly weaker for `k ≥ 2`:
it also holds at his bound `q = 1 - 1 / k`. -/
theorem mul_eta_lt_one_of_razborov {k : ℕ} (hk : 2 ≤ k) {q : ℝ} (hq1 : q ≤ 1)
    (hq : 1 - 1 / (k : ℝ) ≤ q) : k * eta (1 - q) < 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ 1 - q := sub_nonneg.2 hq1
  have h1 : (1 - q) * k ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    linarith
  rw [eta, ← mul_div_assoc, div_lt_one (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hl]

/-- **Two-qubit gates.** Every circuit of arbitrary two-qubit operations with depolarizing noise of
strength `q ≥ 0.3925` forgets its input: `2 η (1 - q) < 1`. Razborov's bound for these circuits is
`0.5`; Kempe, Regev, Unger and de Wolf have `0.357` when the two-qubit gates are mixtures of
unitaries. -/
theorem two_mul_eta_lt_one {q : ℝ} (hq : 0.3925 ≤ q) (hq1 : q ≤ 1) :
    ((2 : ℕ) : ℝ) * eta (1 - q) < 1 := by
  have hl : 0 ≤ 1 - q := sub_nonneg.2 hq1
  rw [eta, ← mul_div_assoc, div_lt_one (by positivity)]
  push_cast
  nlinarith

/-- **Logarithmic depth suffices.** Above the threshold, after
`t ≥ log (|S| / ε²) / log (1 / (k η (1 - q)))` steps no test on `S` distinguishes two inputs with
advantage more than `ε`. -/
theorem abs_sub_le_of_log_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {k : ℕ} (hk0 : 0 < k)
    (hkq : 1 - (1 + √(1 + 3 * k)) / (3 * k) < q)
    {blk : ℕ → ι → β} {A : ℕ → β → Finset ι}
    {G : ℕ → β → KrausFamily (ι → ZMod 2) (ι → ZMod 2)}
    (hG : ∀ t b, IsGate (blockSet (blk t) b) (A t b) (G t b)) (hk : ∀ t b, (A t b).card ≤ k)
    {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) {t : ℕ} {S : Finset ι} (hS : S.Nonempty) {E : QubitOp ι} (hE : IsLocal S E)
    (hEe : IsEffect E) {ε : ℝ} (hε : 0 < ε)
    (ht : Real.log (S.card / ε ^ 2) / Real.log (1 / (k * eta (1 - q))) ≤ t) :
    |(E * run (fun _ _ => q) (fun t => layer (G t) univ.toList) ρ t).trace.re -
      (E * run (fun _ _ => q) (fun t => layer (G t) univ.toList) σ t).trace.re| ≤ ε := by
  refine (abs_sub_le_of_fanIn hq0 hq1.le hG hk hρ hσ hρ1 hσ1 t hE hEe).trans ?_
  have hl : 0 < 1 - q := sub_pos.2 hq1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hx0 : 0 < k * eta (1 - q) := by unfold eta; positivity
  have hx1 : k * eta (1 - q) < 1 := (mul_eta_lt_one_iff hk0 hq1.le).2 hkq
  set x := k * eta (1 - q)
  have hlog : 0 < Real.log (1 / x) := Real.log_pos (one_lt_one_div hx0 hx1)
  rw [div_le_iff₀ hlog, ← Real.log_pow, Real.log_le_log_iff (by positivity) (by positivity),
    _root_.one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at ht
  exact Real.sqrt_le_iff.2 ⟨hε.le, ht⟩

end Threshold

/-! ## The lifetime of a noisy memory under arbitrary global operations -/

section Memory

/-- After the qubits of the list have been depolarized, the bound on a set `S` of depolarized
qubits is `c (1 - ∏ i ∈ S, (1 - η_i))`: all the qubits of `S` are erased with probability
`∏ i ∈ S, (1 - η_i)`. -/
theorem chiBound_noise_prod {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) {c : ℝ}
    (hc : 0 ≤ c) : ∀ (l : List ι), l.Nodup → ∀ (D : Finset ι), (∀ i ∈ l, i ∉ D) →
      ∀ {X M : QubitOp ι}, M.PosSemidef →
      (∀ S : Finset ι, ChiBound S (c * (1 - if S ⊆ D then ∏ i ∈ S, (1 - eta (1 - q i)) else 0))
        X M) → ∀ S : Finset ι,
        ChiBound S (c * (1 - if S ⊆ D ∪ l.toFinset then ∏ i ∈ S, (1 - eta (1 - q i)) else 0))
          (noise q l X) (noise q l M)
  | [], _, D, _, X, M, _, h, S => by simpa [noise] using h S
  | i :: l, hnd, D, hD, X, M, hM, h, S => by
    have hil : i ∉ l := (List.nodup_cons.1 hnd).1
    have hiD : i ∉ D := hD i (by simp)
    have he0 (j : ι) : 0 ≤ 1 - eta (1 - q j) :=
      sub_nonneg.2 (eta_le_one (sub_nonneg.2 (hq1 j)) (by linarith [hq0 j]))
    have he1 (j : ι) : 1 - eta (1 - q j) ≤ 1 := by
      linarith [eta_nonneg (sub_nonneg.2 (hq1 j))]
    have hb (T D' : Finset ι) :
        0 ≤ c * (1 - if T ⊆ D' then ∏ i ∈ T, (1 - eta (1 - q i)) else 0) := by
      refine mul_nonneg hc ?_
      split_ifs
      · exact sub_nonneg.2 (prod_le_one₀ (fun j _ => he0 j) fun j _ => he1 j)
      · norm_num
    have hstep (T : Finset ι) : ChiBound T
        (c * (1 - if T ⊆ insert i D then ∏ i ∈ T, (1 - eta (1 - q i)) else 0))
          (depolSite (q i) i X) (depolSite (q i) i M) := by
      have h1 := (h T).depolSite (i := i) (hq0 i) (hq1 i) hM (hb T D) (hb _ D) (h (T.erase i))
      convert h1 using 1
      by_cases hi : i ∈ T
      · have hTD : ¬ T ⊆ D := fun e => hiD (e hi)
        rw [ite_eq_right hTD]
        by_cases hT : T ⊆ insert i D
        · rw [ite_eq_left hT, ite_eq_left (subset_insert_iff.1 hT), ← mul_prod_erase _ _ hi]
          ring
        · rw [ite_eq_right hT, ite_eq_right fun e => hT (subset_insert_iff.2 e)]
          ring
      · rw [erase_eq_of_notMem hi]
        have : T ⊆ insert i D ↔ T ⊆ D := subset_insert_iff_of_notMem hi
        simp only [this]
        ring
    have hD' : ∀ j ∈ l, j ∉ insert i D := by
      intro j hj hjD
      rcases mem_insert.1 hjD with rfl | hjD
      · exact hil hj
      · exact hD j (by simp [hj]) hjD
    have h2 := chiBound_noise_prod hq0 hq1 hc l (List.nodup_cons.1 hnd).2 (insert i D) hD'
      (posSemidef_depolSite (hq0 i) (hq1 i) i hM) hstep S
    have e : insert i D ∪ l.toFinset = D ∪ (i :: l).toFinset := by
      rw [List.toFinset_cons, insert_union, union_insert]
    rw [e] at h2
    exact h2

/-- **The lifetime of `n` noisy qubits.** Between two rounds of noise the whole register undergoes
an arbitrary channel `K t`, of any fan-in, which may use fresh ancillas inside. Then any two input
states are distinguished after `t` rounds with advantage at most
`√((1 - ∏ i, (1 - η (1 - q i))) ^ t)`. -/
theorem abs_sub_le_memory {q : ι → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    {K : ℕ → KrausFamily (ι → ZMod 2) (ι → ZMod 2)} (hK : ∀ t, (K t).IsTP)
    {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (t : ℕ) {E : QubitOp ι} (hEe : IsEffect E) :
    |(E * run (fun _ => q) K ρ t).trace.re - (E * run (fun _ => q) K σ t).trace.re| ≤
      √((1 - ∏ i, (1 - eta (1 - q i))) ^ t) := by
  set x := 1 - ∏ i, (1 - eta (1 - q i)) with hx
  have hx0 : 0 ≤ x := by
    refine sub_nonneg.2 (prod_le_one₀ (fun j _ => ?_) fun j _ => ?_)
    · exact sub_nonneg.2 (eta_le_one (sub_nonneg.2 (hq1 j)) (by linarith [hq0 j]))
    · linarith [eta_nonneg (sub_nonneg.2 (hq1 j))]
  have hM (t : ℕ) : (run (fun _ => q) K (ρ + σ) t).PosSemidef :=
    posSemidef_run (fun _ => hq0) (fun _ => hq1) (hρ.add hσ) t
  have htr0 (t : ℕ) : (run (fun _ => q) K (ρ - σ) t).trace = 0 := by
    rw [trace_run hK, trace_sub, hρ1, hσ1, sub_self]
  have hempty {X M : QubitOp ι} (h0 : X.trace = 0) (c : ℝ) (hc : 0 ≤ c) (hMp : M.PosSemidef) :
      ChiBound ∅ c X M := by
    intro W hW hWh
    rw [hW.eq_smul_one_of_empty] at hWh ⊢
    have h1 : ((W 0 0 • (1 : QubitOp ι) * X).trace.re) ^ 2 = 0 := by simp [h0]
    rw [h1]
    exact mul_nonneg hc (re_trace_sq_mul_nonneg hWh hMp)
  have key : ∀ t, ChiBound univ (2 * x ^ t) (run (fun _ => q) K (ρ - σ) t)
      (run (fun _ => q) K (ρ + σ) t) := by
    intro t
    induction t with
    | zero => simpa [run] using chiBound_two hρ hσ hρ1 hσ1 univ
    | succ t ih =>
      have hstart (S : Finset ι) : ChiBound S
          (2 * x ^ t * (1 - if S ⊆ ∅ then ∏ i ∈ S, (1 - eta (1 - q i)) else 0))
          (run (fun _ => q) K (ρ - σ) t) (run (fun _ => q) K (ρ + σ) t) := by
        by_cases hS : S = ∅
        · subst hS
          exact hempty (htr0 t) _ (by simp) (hM t)
        · rw [ite_eq_right (fun e => hS (subset_empty.1 e)), sub_zero, mul_one]
          exact ih.mono_set (subset_univ S)
      have h1 := chiBound_noise_prod hq0 hq1 (by positivity : 0 ≤ 2 * x ^ t) (Fintype.univList _)
        (nodup_toList _) ∅ (by simp) (hM t) hstart univ
      have hall : (univ : Finset ι) ⊆ ∅ ∪ (Fintype.univList ι).toFinset := fun i _ => by
        simp [Fintype.mem_univList]
      rw [ite_eq_left hall, ← hx] at h1
      have h2 := h1.map (S := univ) (hK t) (by positivity)
        (posSemidef_noise hq0 hq1 (Fintype.univList _) (hM t)) (fun W _ => fun i hi => absurd
            (mem_univ i) hi)
      rw [pow_succ, ← mul_assoc]
      exact h2
  have h := key t
  rw [run_sub, run_add] at h
  refine (h.abs_sub_le (posSemidef_run (fun _ => hq0) (fun _ => hq1) hρ t)
    (posSemidef_run (fun _ => hq0) (fun _ => hq1) hσ t) (by rw [trace_run hK, hρ1])
    (by rw [trace_run hK, hσ1]) (by positivity)
    (fun i hi => absurd (mem_univ i) hi) hEe).trans_eq ?_
  rw [mul_div_cancel_left₀ _ (two_ne_zero)]

/-- **No memory longer than exponential, with an explicit rate**: for uniform noise on `n` qubits
the advantage after `t` rounds is at most `exp (- (1 - η (1 - q)) ^ n t / 2)`. So the memory is lost
once `t ≫ (1 / (1 - η (1 - q))) ^ n`, and a memory for `T` rounds needs
`n ≥ (log T - O(1)) / log (1 / (1 - η (1 - q)))` qubits. Fawzi, Müller-Hermes and Shayeghi
(Theorem 1, arXiv:2202.00119) prove such a statement for every non-unitary qubit channel with the
lifetime `(2 / p) ^ (2 n)` and an unspecified constant `p`. -/
theorem abs_sub_le_memory_exp {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {K : ℕ → KrausFamily (ι → ZMod 2) (ι → ZMod 2)} (hK : ∀ t, (K t).IsTP)
    {ρ σ : QubitOp ι} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hσ1 : σ.trace = 1) (t : ℕ) {E : QubitOp ι} (hEe : IsEffect E) :
    |(E * run (fun _ _ => q) K ρ t).trace.re - (E * run (fun _ _ => q) K σ t).trace.re| ≤
      Real.exp (-((1 - eta (1 - q)) ^ Fintype.card ι * t / 2)) := by
  refine (abs_sub_le_memory (fun _ => hq0) (fun _ => hq1) hK hρ hσ hρ1 hσ1 t hEe).trans ?_
  rw [prod_const, card_univ]
  set y := (1 - eta (1 - q)) ^ Fintype.card ι
  have hy : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hy1 : y ≤ 1 := pow_le_one₀
    (sub_nonneg.2 (eta_le_one (sub_nonneg.2 hq1) (by linarith)))
    (by linarith [eta_nonneg (sub_nonneg.2 hq1)])
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  calc (1 - y) ^ t ≤ Real.exp (-y) ^ t := pow_le_pow_left₀ (sub_nonneg.2 hy1) hy t
    _ = Real.exp (-(y * t / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring

end Memory

end ArbitraryGates
