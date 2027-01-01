/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.TimeVarying.ErrorBounds

/-!
# The decoded error of a CSS memory with a fixed check schedule

The memory of a CSS code measures the checks of a fixed schedule `sh` in `T + 1` rounds, keeps every
comparison and reads out logical operators `zL o`. The decoded error `memErr b` is the distance of
the decoded outcomes from the Born law of the `zL o` on the input, in the basis `b = Z` or `b = X`.

Let `D` be the circuit distance. The upper bound is of order `T p^⌈D/2⌉`. For the lower bound, take
hooks `H` and idle faults on `Y` in one round that add up to a logical bit flip: these `|H| + |Y|`
faults can happen in every round. If `|H| + |Y| = D`, no decoder has a smaller order.

## Main definitions

* `TVExtraction.IsMemory`: orthogonal checks, logical operators that commute with them, and bounded
  slot degrees.
* `TVExtraction.memErr`: the decoded error of the memory.
* `TVExtraction.MemoryErrorTheta`: the decoded error is `Θ((T + 1) p^⌈D/2⌉)`.

## Main results

* `TVExtraction.IsMemory.memErr_le_clusterBound`: the threshold bound.
* `TVExtraction.IsMemory.rounds_le_memErr`: the lower bound for every decoder.
* `TVExtraction.IsMemory.theta`, `TVExtraction.IsMemory.theta_logical`: **both bounds have the same
  order** if hooks and idle faults of one round, or a logical operator, attain the distance.
* `TVExtraction.ofSched_not_distGE`: the circuit distance is at most `|H| + |Y|`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The data qubits of the `X`-check `a` in the slots `K`, for a fixed schedule `sh`. -/
def sSlotVec (sh : Sched V) (a : Fin sh.nX) (K : Finset (Fin sh.W)) : V → F2 :=
  fun q => ∑ k ∈ K, if sh.sX a k = some q then 1 else 0

/-- The data error of the hooks `H` of a fixed schedule `sh`: the hook of `X`-check `a` after slot
`k` acts on the qubits of the later slots. -/
def sHookVec (sh : Sched V) (H : Finset (Fin sh.nX × Fin sh.W)) : V → F2 :=
  ∑ p ∈ H, sSlotVec sh p.1 (upSlots sh.W (p.2.val + 1))

/-- The hook in the middle of a check with four slots spreads to the last two. -/
theorem sum_upSlots_two (g : Fin 4 → F2) : ∑ k ∈ upSlots 4 2, g k = g 2 + g 3 := by
  simp [upSlots, Finset.sum_filter, Fin.sum_univ_four]

omit [Fintype V] in
theorem sHookVec_empty (sh : Sched V) : sHookVec sh ∅ = 0 := sum_empty

/-- The hooks `H` and the idle faults on `Y` of round `r` trigger no detector if their data error
commutes with the `Z`-checks. -/
theorem H_ofSched_faultSetAt {O : Type} [Fintype O] {sh : Sched V} {T : ℕ} (zL : O → V → F2)
    {H : Finset (Fin sh.nX × Fin sh.W)} {Y : Finset V}
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0) (r : Fin (T + 1)) :
    (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)).H *ᵥ
      F2.indicator (faultSetAt (TSched.ofSched sh T) r H Y) = 0 :=
  H_faultSetAt (S := TSched.ofSched sh T) fun d _ =>
    dReg_detRow_dotProduct_of_ge (S := TSched.ofSched sh T) (fun _ _ b => hxZ b) d

/-- The logical operators flipped by the hooks `H` and the idle faults on `Y` of round `r`. -/
theorem L_ofSched_faultSetAt {O : Type} [Fintype O] {sh : Sched V} {T : ℕ} (zL : O → V → F2)
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V) (r : Fin (T + 1)) :
    (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)).L *ᵥ
      F2.indicator (faultSetAt (TSched.ofSched sh T) r H Y) =
      fun o => zL o ⬝ᵥ (sHookVec sh H + F2.indicator Y) :=
  (L_faultSetAt (S := TSched.ofSched sh T) ∅ _ (fun o => zSupp_obsRow (zL o)) r H Y).trans
    (funext fun _ => congrArg (· ⬝ᵥ (sHookVec sh H + F2.indicator Y)) (dReg_obsRow _ _))

/-- The circuit distance of a fixed schedule is at most the number of hooks and idle faults of one
round that add up to a logical bit flip. -/
theorem ofSched_not_distGE (sh : Sched V) (T : ℕ) (zL : V → F2)
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0)
    (hxo : zL ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0) :
    ¬ (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE
      (H.card + Y.card + 1) := fun hd => by
  have h := hd _ ⟨H_ofSched_faultSetAt (fun _ => zL) hxZ 0, fun h0 =>
    hxo (congrFun ((L_ofSched_faultSetAt (fun _ => zL) H Y 0).symm.trans h0) ())⟩
  have hc := card_faultSetAt (S := TSched.ofSched sh T) 0 H Y
  rw [F2.hammingNorm_indicator] at h
  exact Nat.not_succ_le_self _ (h.trans_eq hc)

/-- Idle faults on the support of `x` have the data error `x`. -/
theorem sHookVec_empty_add_support (sh : Sched V) (x : V → F2) :
    sHookVec sh ∅ + F2.indicator (F2.support x) = x := by
  rw [sHookVec_empty, zero_add, F2.indicator_support]

/-- **The circuit distance of a fixed schedule is at most the code distance**: idle faults on a
logical bit flip `x`. -/
theorem ofSched_not_distGE_logical (sh : Sched V) (T : ℕ) (zL x : V → F2)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ x = 0) (hxo : zL ⬝ᵥ x ≠ 0) :
    ¬ (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE (hammingNorm x + 1) := by
  have h := ofSched_not_distGE sh T zL ∅ (F2.support x)
    (by simpa only [sHookVec_empty_add_support] using hxZ)
    (by simpa only [sHookVec_empty_add_support] using hxo)
  rwa [card_empty, zero_add, F2.card_support] at h

variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The decoded error of a memory** of `T + 1` rounds in the basis `b`: the distance of the
decoded law of the readouts `zL o` from their Born law on the input `ψ`, for the fixed schedule `sh`
with every comparison kept, under the noise `wt`. For `b = X` the circuit is the Hadamard dual: it
measures the checks of `sh` with `X` and `Z` exchanged. -/
noncomputable def memErr (b : CheckBasis) (sh : Sched V) (T : ℕ) (zL : O → V → F2)
    (dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)))
    (ψ : (Qb V sh T → F2) → ℂ) (wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ) : ℝ :=
  bornErr (TSched.ofSched sh T) b ∅ (fun o => obsRow (zL o)) dec ψ wt

/-- The checks of the schedule `sh` are orthogonal, the logical operators `zL o` commute with them,
and every qubit is in at most `cX` slots of `X`-checks and `cZ` slots of `Z`-checks. -/
structure IsMemory (sh : Sched V) (zL : O → V → F2) (cX cZ : ℕ) : Prop where
  orth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0
  logical : ∀ o a, sh.hX a ⬝ᵥ zL o = 0
  card_sX_le : ∀ q, (univ.filter fun p : Fin sh.nX × Fin sh.W => sh.sX p.1 p.2 = some q).card ≤ cX
  card_sZ_le : ∀ q, (univ.filter fun p : Fin sh.nZ × Fin sh.W => sh.sZ p.1 p.2 = some q).card ≤ cZ

/-- **The decoded error of the memory is `Θ((T + 1) p^⌈D/2⌉)`**, in the basis `b` and below the
threshold `(2 e Δ)⁻²`. -/
structure MemoryErrorTheta (b : CheckBasis) (sh : Sched V) (T : ℕ) (zL : V → F2) (Δ D : ℕ) :
    Prop where
  /-- Under depolarizing noise of strength `p ≤ 1`, no decoder is better than
  `n a / (2 (1 + n a))` on the product input, where `n = T + 1` and `a = depolTerm D k p`. -/
  lower : ∀ (dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)) (k : ℕ)
    {p : ℝ}, 0 ≤ p → p ≤ 1 →
      (T + 1 : ℕ) * depolTerm D k p / (2 * (1 + (T + 1 : ℕ) * depolTerm D k p)) ≤
        memErr b sh T (fun _ : Unit => zL) dec (basisInput sh T b) (depolWeight sh T p)
  /-- Minimum-weight decoding is within the cluster bound, on every input and for every
  local-stochastic noise of strength `p`. -/
  upper : ∀ {ψ : (Qb V sh T → F2) → ℂ}, ψ ∈ (inputCode sh T b (zSpan sh)).codeSpace →
    star ψ ⬝ᵥ ψ = 1 → ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
      IsLocalStochastic wt (fun _ => p) → 0 ≤ p →
      p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹ →
      memErr b sh T (fun _ : Unit => zL) (DistProblem.minWeightDecoder _) ψ wt ≤
        clusterBound (Fintype.card (Mech V sh.nX sh.nZ sh.W T)) Δ D p

namespace IsMemory

variable {sh : Sched V} {zL : O → V → F2} {cX cZ : ℕ}

omit [Fintype O] [DecidableEq O] in
theorem isExperiment (h : IsMemory sh zL cX cZ) (T : ℕ) :
    IsExperiment (TSched.ofSched sh T) (zSpan sh) ∅ (fun o => obsRow (zL o)) cX cZ where
  isSub := ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  const _ _ _ _ := rfl
  det d _ := detCond_ofSched sh h.orth d fun _ => Submodule.subset_span ⟨d.2, rfl⟩
  obs o := ⟨zSupp_obsRow _, LinearCode.mem_dual.2 fun y hy => by
      rw [(Submodule.mem_bot F2).1 hy, zero_dotProduct],
    fun _ a => by rw [dReg_obsRow]; exact h.logical o a⟩
  card_sX_le := h.card_sX_le
  card_sZ_le := h.card_sZ_le

/-- **The threshold bound** for a memory. -/
theorem memErr_le_clusterBound (h : IsMemory sh zL cX cZ) (b : CheckBasis) {T D : ℕ} (hD1 : 1 ≤ D)
    (hdist : (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)).DistGE D)
    {dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))}
    (hdec : dec.IsClusterHalving) {ψ : (Qb V sh T → F2) → ℂ}
    (hψ : ψ ∈ (inputCode sh T b (zSpan sh)).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ} (hw : IsLocalStochastic wt fun _ => p)
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    memErr b sh T zL dec ψ wt ≤
      clusterBound (Fintype.card (Mech V sh.nX sh.nZ sh.W T)) (memDelta sh.W cX cZ) D p :=
  (h.isExperiment T).bornErr_le_clusterBound b hD1 hdist hdec hψ hnorm hw hp0 hp

/-- **The lower bound for every decoder** from hooks `H` and idle faults on `Y` that commute with
the `Z`-checks and flip some logical operator: under depolarizing noise they can happen in each of
the `T + 1` rounds. -/
theorem rounds_le_memErr (h : IsMemory sh zL cX cZ) (b : CheckBasis) {T : ℕ}
    (dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)))
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0) {o₁ : O}
    (hxo : zL o₁ ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0) (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (1 - (1 - depolTerm (H.card + Y.card) k p) ^ (T + 1)) / 2 ≤
      memErr b sh T zL dec (basisInput sh T b) (depolWeight sh T p) := by
  have hr := (h.isExperiment T).rounds_le_bornErr dec b
    (faultSetAt (TSched.ofSched sh T) · H Y) univ
    (fun r _ => mechLoc_injOn_faultSetAt (S := TSched.ofSched sh T) r H Y)
    (fun _ _ _ _ hne => disjoint_faultSetAt (S := TSched.ofSched sh T) hne H Y)
    (v := fun o => zL o ⬝ᵥ (sHookVec sh H + F2.indicator Y)) (fun h0 => hxo (congrFun h0 o₁))
    (fun r _ => H_ofSched_faultSetAt zL hxZ r) (fun r _ => L_ofSched_faultSetAt zL H Y r)
    (fun r _ => card_faultSetAt (S := TSched.ofSched sh T) r H Y) k hp0 hp1
  rwa [card_univ, Fintype.card_fin] at hr

variable {zL : V → F2} (h : IsMemory sh (fun _ : Unit => zL) cX cZ) (b : CheckBasis) {T D : ℕ}
  (hD1 : 1 ≤ D) (hdist : (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE D)
include h hD1 hdist

/-- **The decoded error of every CSS memory is `Θ((T + 1) p^⌈D/2⌉)`** if hooks `H` and idle faults
on `Y` of one round attain its circuit distance `D ≥ 1`. -/
theorem theta (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0)
    (hxo : zL ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0) (hcard : H.card + Y.card = D) :
    MemoryErrorTheta b sh T zL (memDelta sh.W cX cZ) D where
  lower dec k p hp0 hp1 := by
    refine le_trans ?_ (h.rounds_le_memErr b dec H Y hxZ (o₁ := ()) hxo k hp0 hp1)
    rw [hcard, mul_comm 2, ← div_div]
    exact div_le_div_of_nonneg_right
      (frac_le_one_sub_pow (depolTerm_nonneg _ _ hp0 hp1) (depolTerm_le_one _ _ hp0 hp1) _)
      zero_le_two
  upper hψ hnorm _ _ hw hp0 hp := h.memErr_le_clusterBound b hD1 hdist
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving hψ hnorm hw hp0 hp

/-- **The decoded error of every CSS memory whose circuit distance is the weight of a logical
operator** `x` is `Θ((T + 1) p^⌈D/2⌉)`. -/
theorem theta_logical (x : V → F2) (hxZ : ∀ b, sh.hZ b ⬝ᵥ x = 0) (hxo : zL ⬝ᵥ x ≠ 0)
    (hx : hammingNorm x = D) : MemoryErrorTheta b sh T zL (memDelta sh.W cX cZ) D :=
  h.theta b hD1 hdist ∅ (F2.support x)
    (by simpa only [sHookVec_empty_add_support] using hxZ)
    (by simpa only [sHookVec_empty_add_support] using hxo)
    (by rw [card_empty, zero_add, F2.card_support, hx])

end IsMemory

end TVExtraction
