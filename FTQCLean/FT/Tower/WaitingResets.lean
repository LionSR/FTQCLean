/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BitThreshold
import FTQCLean.FT.Tower.QuantumThreshold
import FTQCLean.FT.Assumptions.WaitingAncillas

/-!
# Thresholds without fresh ancillas, unconditionally

# Thresholds without fresh ancillas, unconditionally

Gottesman's Section 15.4.3: without fresh ancillas, amplitude damping supplies them ("we let them
sit for a while. They eventually relax back to the ground state ... For a weak enough amplitude
damping channel, a threshold theorem is once again possible", p. 294), the fixed point of a hot
bath "just acts like a small preparation error rate `p_P`" (p. 295), and dephasing keeps stored
`|0⟩` fresh, giving "a weakened threshold theorem" (p. 295).
`FTQCLean.FT.Assumptions.WaitingAncillas` shows the waiting in diamond norm and assembles the
threshold claim *given* the accuracy `ε` of the fresh-ancilla circuit (its hypothesis `hε`). This
file discharges that
hypothesis for the concrete concatenated towers of the library, which have no hypothesis on the
levels: the repetition-code tower of bit circuits (`BitTower.tower`) and the Steane-code tower of
CSS circuits (`CSSTower.tower`).

**Waiting is a stochastic preparation fault on measured qubits** (Hilbert space). On a basis
state, `k` steps of generalized amplitude damping `p` towards ground population `η` give
`Φ^k |b⟩⟨b| = (1 - s) thermal + s |b⟩⟨b|`, `s = (1 - p) ^ k` (`gad_pow_single`), and after a
complete dephasing (a `Z` measurement) `Φ^k ∘ Δ = (1 - s) prep(thermal) + s Δ`
(`gad_pow_comp_dephase`): a used and measured ancilla left to wait is a fresh `|0⟩` except with
probability `(1 - η) + s` — a stochastic preparation fault, with no diamond-norm residue.
The coins `gadCoin` (keep the bit / thermalize to `0` / thermalize to `1`) reproduce these
populations exactly (`sum_gadCoin_therm`).

**State-dependent faults.** A reset that fails keeps the *old* bit, and a decayed gate output
depends on the gate's input, so these faults depend on the state. In a bit circuit the run is
deterministic, so state-dependent faults are ordinary faults of the bit-flip model at the same
locations (`exists_run_eq_runG`). Independent coins on top of an adversarial local stochastic
noise keep it local stochastic, the rates adding (`sum_superset_union_le`, `exists_advNoise`).

**Results.**

* **Amplitude damping without fresh ancillas** (`ad_tower_statDist_le`, `ad_threshold`). In the
  level-`l` repetition-code simulation of any bit circuit `C` with `T` locations, let every
  location be followed by generalized amplitude damping `p_d` of its outputs (rate `2 p_d`), let
  the preparations of any set `R` be done by letting the used bit wait `k` steps (rate
  `(1 - p_d) ^ k + (1 - η)`), and add any adversarial local stochastic noise of rate `p`. If
  `p' = p + max (2 p_d) ((1 - p_d) ^ k + (1 - η)) ≤ p_th = A.choose (t + 1) ^ (-1 / t)`
  (`A = 9 (2 t + 1)`; `1 / 351` for `t = 1`), the outcome distribution is within
  `T p_th (p' / p_th) ^ ((t + 1) ^ l)` of the ideal one. For amplitude damping (`η = 1`) with
  `0 < p_d` and `p + 2 p_d < p_th` there is a waiting time `k` for which all high levels reach any
  accuracy: a threshold theorem for weak amplitude damping without fresh ancillas.
* **Dephasing** (`deph_tower_statDist_le`). Dephasing `p_z` on every qubit of every location of the
  level-`l` Steane simulation of a CSS circuit is adversarial local stochastic Pauli noise of rate
  `2 p_z`; with any further noise of rate `p` and `p + 2 p_z ≤ 1 / 327645`, the outcome
  distribution is within `T p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the ideal one. A `Z` flip on a
  preparation of `|0⟩` does not change the outcome distribution (`lawOf_outcome_add_zflip_prep`):
  stored `|0⟩` ancillas stay fresh, as `WaitingAncillas.dephasing_pow_comp_prepMap_ground` says in
  Hilbert space.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, pp. 294–295; Definition 14.1, Theorems 10.4 and 14.7.

## Main definitions

* `WaitReset.runG`, `WaitReset.behav`, `WaitReset.physOut`: runs with state-dependent faults.
* `WaitReset.gadCoin`, `WaitReset.therm`, `WaitReset.resetBeh`, `WaitReset.gateBeh`,
  `WaitReset.adBeh`, `WaitReset.adCoin`, `WaitReset.adRate`, `WaitReset.adOut`.
* `WaitReset.zFault`, `WaitReset.zCoin`, `WaitReset.dephOut`.

## Main statements

* `WaitReset.sum_superset_union_le`, `WaitReset.exists_run_eq_runG`, `WaitReset.exists_advNoise`.
* `WaitReset.gad_pow_single`, `WaitReset.gad_pow_comp_dephase`, `WaitReset.sum_gadCoin_therm`.
* `WaitReset.ad_tower_statDist_le`, `WaitReset.ad_threshold`.
* `WaitReset.exists_advNoise_deph`, `WaitReset.deph_tower_statDist_le`,
  `WaitReset.lawOf_outcome_add_zflip_prep`.

## Restrictions (explicit)

* **Amplitude damping is analysed in the bit-flip model** of `FTQCLean.FT.Tower.BitCircuit`: the
  qubits of the repetition-code tower are in computational basis states, on which damping is the
  stochastic process `gad_pow_single`. Coherent superpositions, on which damping is not
  stochastic, are not in this class; for them only the diamond-norm transfer of
  `WaitingAncillas.diamondNorm_sem_wait_sub_target_le` (with its hypothesis `hε`) is available.
  The Steane tower does not contain amplitude damping because it is not a Pauli channel.
* **The waiting preparations are the locations of a set `R`**: the bound holds for every `R`;
  `apply_resetBeh_prep` shows that on a preparation the coins are the waiting reset. The waiting
  is modelled at the location of the preparation (as in `WaitingAncillas`), in parallel with the
  rest of the circuit, and idle damping of bits between their locations is not modelled (the
  bit circuits have no automatic wait locations).
* **Dephasing is analysed in the Pauli-frame (phase-space) model** of the CSS tower, where it is
  exactly Pauli `Z` noise; the Hilbert-space semantics of the CSS tower is not derived. The
  relabelling of qubits that gives every preparation its own stored qubit (`O(n T)` qubits) and
  the optimality of polynomial overhead are not formalized.
-/

open Finset

namespace WaitReset

/-! ### Independent extra faults on top of an adversarial local stochastic noise -/

section Union

variable {I Γ Loc : Type} [Fintype I] [Fintype Γ] [Fintype Loc] [DecidableEq Loc]

/-- The probability, under independent coins with laws `μ l`, that every location of `U` has a
bad coin, is at most `∏ l ∈ U, q l` when each location has a bad coin with probability at most
`q l`. -/
theorem sum_coins_subset_le (μ : Loc → Γ → ℝ) (hμ : ∀ l γ, 0 ≤ μ l γ) (hμ1 : ∀ l, ∑ γ, μ l γ = 1)
    (bad : Loc → Γ → Prop) [∀ l, DecidablePred (bad l)] (q : Loc → ℝ)
    (hq : ∀ l, ∑ γ with bad l γ, μ l γ ≤ q l) (U : Finset Loc) :
    ∑ c : Loc → Γ, (if U ⊆ univ.filter (fun l => bad l (c l)) then 1 else 0) *
      ∏ l, μ l (c l) ≤ ∏ l ∈ U, q l := by
  have hind : ∀ c : Loc → Γ, (if U ⊆ univ.filter (fun l => bad l (c l)) then (1 : ℝ) else 0) *
      ∏ l, μ l (c l) =
      ∏ l, (if l ∈ U then (if bad l (c l) then μ l (c l) else 0) else μ l (c l)) := by
    intro c
    by_cases h : U ⊆ univ.filter (fun l => bad l (c l))
    · rw [ite_eq_left h, one_mul]
      refine prod_congr rfl fun l _ => ?_
      by_cases hl : l ∈ U
      · have := h hl
        simp only [mem_filter, mem_univ, true_and] at this
        simp [hl, this]
      · simp [hl]
    · rw [ite_eq_right h, zero_mul]
      obtain ⟨l, hlU, hlb⟩ := Finset.not_subset.mp h
      simp only [mem_filter, mem_univ, true_and] at hlb
      exact (Finset.prod_eq_zero (mem_univ l) (by simp [hlU, hlb])).symm
  simp_rw [hind]
  rw [← Fintype.prod_sum (fun l γ =>
    if l ∈ U then (if bad l γ then μ l γ else 0) else μ l γ)]
  have : ∀ l, (∑ γ, if l ∈ U then (if bad l γ then μ l γ else 0) else μ l γ) =
      if l ∈ U then ∑ γ with bad l γ, μ l γ else 1 := by
    intro l
    by_cases hl : l ∈ U
    · simp [hl, sum_filter]
    · simp [hl, hμ1 l]
  simp_rw [this]
  rw [Fintype.prod_ite_mem]
  exact prod_le_prod₀ (fun l _ => sum_nonneg fun γ _ => hμ l γ) fun l _ => hq l

/-- **Independent extra faults keep the noise local stochastic** (the rates add). Let the hidden
variable `i` of an adversarial local stochastic noise choose the fault path `path i` with
probabilities `w`, with rates `r`, and let every location draw, independently of `i` and of the
other locations, a coin `γ` with law `μ l`, which is bad with probability at most `q l`. Then
the probability that every location of `S` is faulty or has a bad coin is at most
`∏ l ∈ S, (r l + q l)`. -/
theorem sum_superset_union_le (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (path : I → Finset Loc)
    (r : Loc → ℝ) (hr : ∀ S : Finset Loc, ∑ i with S ⊆ path i, w i ≤ ∏ l ∈ S, r l)
    (μ : Loc → Γ → ℝ) (hμ : ∀ l γ, 0 ≤ μ l γ) (hμ1 : ∀ l, ∑ γ, μ l γ = 1)
    (bad : Loc → Γ → Prop) [∀ l, DecidablePred (bad l)] (q : Loc → ℝ)
    (hq : ∀ l, ∑ γ with bad l γ, μ l γ ≤ q l) (S : Finset Loc) :
    ∑ x : I × (Loc → Γ) with S ⊆ path x.1 ∪ univ.filter (fun l => bad l (x.2 l)),
      w x.1 * ∏ l, μ l (x.2 l) ≤ ∏ l ∈ S, (r l + q l) := by
  set B : (Loc → Γ) → Finset Loc := fun c => univ.filter (fun l => bad l (c l)) with hB
  have hr0 : ∀ l, 0 ≤ r l := fun l => by
    have h := hr {l}
    rw [prod_singleton] at h
    exact (sum_nonneg fun i _ => hw i).trans h
  have hq0 : ∀ l, 0 ≤ q l := fun l =>
    (sum_nonneg fun γ _ => hμ l γ).trans (hq l)
  have hf0 : ∀ x : I × (Loc → Γ), 0 ≤ w x.1 * ∏ l, μ l (x.2 l) := fun x =>
    mul_nonneg (hw _) (prod_nonneg fun l _ => hμ l _)
  -- the indicator of `S ⊆ P ∪ B` is at most the sum over the splittings `S = T ∪ (S \ T)`
  have hsplit : ∀ x : I × (Loc → Γ), (if S ⊆ path x.1 ∪ B x.2 then w x.1 * ∏ l, μ l (x.2 l)
      else 0) ≤ ∑ T ∈ S.powerset, ((if T ⊆ path x.1 then w x.1 else 0) *
        ((if S \ T ⊆ B x.2 then 1 else 0) * ∏ l, μ l (x.2 l))) := by
    intro x
    by_cases h : S ⊆ path x.1 ∪ B x.2
    · rw [ite_eq_left h]
      have hT : S \ B x.2 ∈ S.powerset := mem_powerset.mpr sdiff_subset
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun T => (if T ⊆ path x.1 then w x.1
        else 0) * ((if S \ T ⊆ B x.2 then 1 else 0) * ∏ l, μ l (x.2 l)))
        (fun T _ => mul_nonneg (by split_ifs <;> simp [hw]) (mul_nonneg (by split_ifs <;> simp)
          (prod_nonneg fun l _ => hμ l _))) hT)
      have h1 : S \ B x.2 ⊆ path x.1 := fun l hl => by
        obtain ⟨hlS, hlB⟩ := mem_sdiff.mp hl
        rcases mem_union.mp (h hlS) with h' | h'
        · exact h'
        · exact absurd h' hlB
      have h2 : S \ (S \ B x.2) ⊆ B x.2 := fun l hl => by
        rw [sdiff_sdiff_right_self] at hl
        exact (mem_inter.mp hl).2
      rw [ite_eq_left h1, ite_eq_left h2, one_mul]
    · rw [ite_eq_right h]
      exact sum_nonneg fun T _ => mul_nonneg (by split_ifs <;> simp [hw])
        (mul_nonneg (by split_ifs <;> simp) (prod_nonneg fun l _ => hμ l _))
  calc ∑ x : I × (Loc → Γ) with S ⊆ path x.1 ∪ B x.2, w x.1 * ∏ l, μ l (x.2 l)
      = ∑ x : I × (Loc → Γ), if S ⊆ path x.1 ∪ B x.2 then w x.1 * ∏ l, μ l (x.2 l) else 0 :=
        sum_filter _ _
    _ ≤ ∑ x : I × (Loc → Γ), ∑ T ∈ S.powerset, ((if T ⊆ path x.1 then w x.1 else 0) *
        ((if S \ T ⊆ B x.2 then 1 else 0) * ∏ l, μ l (x.2 l))) := sum_le_sum fun x _ => hsplit x
    _ = ∑ T ∈ S.powerset, (∑ i, if T ⊆ path i then w i else 0) *
        ∑ c : Loc → Γ, (if S \ T ⊆ B c then 1 else 0) * ∏ l, μ l (c l) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [Fintype.sum_prod_type, sum_mul_sum]
    _ ≤ ∑ T ∈ S.powerset, (∏ l ∈ T, r l) * ∏ l ∈ S \ T, q l := by
        refine sum_le_sum fun T _ => mul_le_mul ?_ ?_ ?_ (prod_nonneg fun l _ => hr0 l)
        · rw [← sum_filter]; exact hr T
        · exact sum_coins_subset_le μ hμ hμ1 bad q hq (S \ T)
        · exact sum_nonneg fun c _ => mul_nonneg (by split_ifs <;> simp)
            (prod_nonneg fun l _ => hμ l _)
    _ = ∏ l ∈ S, (r l + q l) := (prod_add r q S).symm

end Union

/-! ### Bit circuits with faults that depend on the state -/

section Bit

open BitTower

variable {Q K L : Type} [DecidableEq Q] [DecidableEq K]

/-- **A run with state-dependent faults**: the location labelled `l` is ideal when `G l = none`,
and when `G l = some f` it outputs `f s`, a function of the state `s` just before it (a stuck
bit, a reset that fails and keeps the old value, a decay of the output of a gate, …). -/
def runG (P : List (L × Instr Q K)) (G : L → Option (St Q K → Fault)) (s : St Q K) : St Q K :=
  P.foldl (fun s x => x.2.apply ((G x.1).map fun f => f s) s) s

/-- **State-dependent faults are faults of the bit-flip model**: since a run is deterministic,
the output of every location is a function of the earlier faults, and a faulty location of the
bit-flip model may output any bits. For every assignment of state-dependent faults there are
ordinary faults at the same locations with the same run. -/
theorem exists_run_eq_runG :
    ∀ (P : List (L × Instr Q K)), (P.map Prod.fst).Nodup →
      ∀ (G : L → Option (St Q K → Fault)) (s : St Q K),
        ∃ F : L → Option Fault, (∀ l, G l = none → F l = none) ∧ run P F s = runG P G s
  | [], _, _, _ => ⟨fun _ => none, fun _ _ => rfl, rfl⟩
  | (l, ins) :: P, hP, G, s => by
    classical
    rw [List.map_cons, List.nodup_cons] at hP
    obtain ⟨F, hF, hrun⟩ := exists_run_eq_runG P hP.2 G (ins.apply ((G l).map fun f => f s) s)
    refine ⟨Function.update F l ((G l).map fun f => f s), fun l' hl' => ?_, ?_⟩
    · by_cases h : l' = l
      · subst h; simp [hl']
      · rw [Function.update_of_ne h]; exact hF l' hl'
    · rw [run_cons, Function.update_self]
      refine (run_congr (fun x hx => ?_) _).trans hrun
      have hm : x.1 ∈ P.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) (a := x) hx
      have : x.1 ≠ l := fun he => hP.1 (he ▸ hm)
      exact Function.update_of_ne this _ _

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I Γ : Type} [Fintype I] [Fintype Γ]

/-- The faults of a run: those chosen by the adversary where its realization is faulty, and
otherwise the state-dependent behaviour `β l γ` given by the coin `γ` of the location. -/
def behav (C : BitCircuit Out) {Φ : Finset C.L} (F : (noisy C).Real Φ)
    (β : C.L → Γ → Option (St C.Q C.K → Fault)) (c : C.L → Γ) :
    C.L → Option (St C.Q C.K → Fault) :=
  fun l => match F.val l with
    | some v => some fun _ => v
    | none => β l (c l)

/-- **The outcome distribution of the physical process**: an adversarial local stochastic noise
`ν`, and in addition, independently at every location, a coin with law `μ l` that selects the
state-dependent behaviour `β l γ` of the location (`none`: ideal). -/
noncomputable def physOut (C : BitCircuit Out) (ν : AdvNoise (noisy C) I) (μ : C.L → Γ → ℝ)
    (β : C.L → Γ → Option (St C.Q C.K → Fault)) (o : Out) : ℝ :=
  ∑ i, ∑ c : C.L → Γ, ν.w i * (∏ l, μ l (c l)) *
    PauliFrame.pointDistOn (C.readout (runG C.prog (behav C (ν.real i) β c) St.init).r) o

/-- **The physical process is an adversarial local stochastic noise** whose rates are those of
`ν` plus the probabilities `q l` of the coins that make a location misbehave. -/
theorem exists_advNoise (C : BitCircuit Out) (ν : AdvNoise (noisy C) I) (μ : C.L → Γ → ℝ)
    (hμ : ∀ l γ, 0 ≤ μ l γ) (hμ1 : ∀ l, ∑ γ, μ l γ = 1)
    (β : C.L → Γ → Option (St C.Q C.K → Fault)) (q : C.L → ℝ)
    (hq : ∀ l, ∑ γ with (β l γ).isSome, μ l γ ≤ q l) :
    ∃ ν' : AdvNoise (noisy C) (I × (C.L → Γ)),
      (∀ l, ν'.rate l = ν.rate l + q l) ∧ ν'.out = physOut C ν μ β := by
  classical
  set B : (C.L → Γ) → Finset C.L := fun c => univ.filter fun l => (β l (c l)).isSome
  have hex := fun x : I × (C.L → Γ) =>
    exists_run_eq_runG C.prog C.nodup (behav C (ν.real x.1) β x.2) St.init
  choose F hF hrun using hex
  have hconf : ∀ x : I × (C.L → Γ), ∀ l, l ∉ ν.path x.1 ∪ B x.2 → F x l = none := by
    intro x l hl
    rw [mem_union, not_or] at hl
    refine hF x l ?_
    have h1 : (ν.real x.1).val l = none := (ν.real x.1).property l hl.1
    have h2 : β l (x.2 l) = none := by
      have := hl.2
      simp only [B, mem_filter, mem_univ, true_and, Option.isSome_iff_ne_none, not_not] at this
      exact this
    simp [behav, h1, h2]
  refine ⟨{ w := fun x => ν.w x.1 * ∏ l, μ l (x.2 l)
            w_nonneg := fun x => mul_nonneg (ν.w_nonneg _) (prod_nonneg fun l _ => hμ l _)
            w_sum := ?_
            path := fun x => ν.path x.1 ∪ B x.2
            real := fun x => ⟨F x, hconf x⟩
            rate := fun l => ν.rate l + q l
            sum_superset_le := fun S => sum_superset_union_le ν.w ν.w_nonneg ν.path ν.rate
              ν.sum_superset_le μ hμ hμ1 (fun l γ => (β l γ).isSome) q hq S }, fun l => rfl, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    rw [← Fintype.prod_sum]
    simp [hμ1, ν.w_sum]
  · funext o
    simp only [AdvNoise.out, physOut, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun c _ => ?_
    change _ * PauliFrame.pointDistOn (C.readout (run C.prog (F (i, c)) St.init).r) o = _
    rw [hrun]

end Bit

/-! ### Generalized amplitude damping on basis states -/

section Damping

open Matrix NonUnital WaitingAncillas

/-- **Waiting `k` steps under generalized amplitude damping, on a basis state** (Hilbert space):
`Φ^k |b⟩⟨b| = (1 - s) · thermal + s · |b⟩⟨b|`, `s = (1 - p) ^ k`. A qubit that has been measured
(or is otherwise classical) and left to wait is thermalized with probability `1 - s` and keeps
its value with probability `s`: the waiting is a stochastic process on basis states. -/
theorem gad_pow_single {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (b : ZMod 2) :
    ((gadChannel p η).map ^ k) (Matrix.single b b 1) =
      ((1 - (1 - p) ^ k : ℝ) : ℂ) • thermal η + (((1 - p) ^ k : ℝ) : ℂ) • Matrix.single b b 1 := by
  rw [(isDamping_gadChannel hp hp1 hη hη1).pow_eq k]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  obtain ⟨t0, t1, t01, t10⟩ := thermal_apply η
  simp only [LinearMap.add_apply, LinearMap.smul_apply, prepMap_apply, popMap_apply,
    cohMap_apply, trace_qubit]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    apply m2_ext <;> simp [zdiff, t0, t1, t01, t10, h10, h10.symm] <;> ring

/-- The law of a damped bit: with probability `1 - r` it keeps its value (coin `0`), otherwise it
is replaced by a thermal bit, `0` with probability `η` (coin `1`) and `1` with probability
`1 - η` (coin `2`). -/
noncomputable def gadCoin (r η : ℝ) : Fin 3 → ℝ := ![1 - r, r * η, r * (1 - η)]

/-- The value of a damped bit `b` for the coin `c`. -/
def therm (c : Fin 3) (b : Bool) : Bool := if c = 0 then b else decide (c = 2)

theorem gadCoin_nonneg {r η : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (c : Fin 3) : 0 ≤ gadCoin r η c := by
  fin_cases c <;> simp [gadCoin] <;> nlinarith

theorem sum_gadCoin (r η : ℝ) : ∑ c, gadCoin r η c = 1 := by
  simp [gadCoin, Fin.sum_univ_three]
  ring

/-- The bit `b` as a basis label. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

/-- **The coins are generalized amplitude damping**: for every input bit `b` and output bit `b'`,
the probability that the damped bit is `b'` under the coins of `gadCoin (1 - (1 - p) ^ k) η` is
the population of `|b'⟩` after `k` steps of generalized amplitude damping on `|b⟩`. -/
theorem sum_gadCoin_therm {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (b b' : Bool) :
    (((∑ c, gadCoin (1 - (1 - p) ^ k) η c * if therm c b = b' then 1 else 0 : ℝ)) : ℂ) =
      ((gadChannel p η).map ^ k) (Matrix.single (bz b) (bz b) 1) (bz b') (bz b') := by
  rw [gad_pow_single hp hp1 hη hη1]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  obtain ⟨t0, t1, -, -⟩ := thermal_apply η
  cases b <;> cases b' <;>
    simp [Fin.sum_univ_three, gadCoin, therm, bz, t0, t1, h10, h10.symm] <;> ring

/-- **Waiting after a measurement is a stochastic preparation error, exactly** (Hilbert space).
Let `Δ` be the complete dephasing (a `Z` measurement whose outcome is discarded). Then
`Φ^k ∘ Δ = (1 - s) prep(thermal η) + s Δ`, `s = (1 - p) ^ k`: a measured qubit left to wait is
prepared in the thermal state, itself `|0⟩` with a bit flip of probability `1 - η`
(`WaitingAncillas.prepMap_thermal_eq`), except with probability `s`, when it keeps its measured
value. Unlike the waiting of an unmeasured qubit (`WaitingAncillas.IsDamping.pow_eq`), whose
coherences survive with weight `√(1 - p) ^ k` and give only a diamond-norm error, this is a
stochastic preparation fault of probability at most `(1 - η) + s`. -/
theorem gad_pow_comp_dephase {p η : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (k : ℕ) :
    ((gadChannel p η).map ^ k) ∘ₗ (dephasingChannel (1 / 2)).map =
      ((1 - (1 - p) ^ k : ℝ) : ℂ) • prepMap (thermal η) +
        (((1 - p) ^ k : ℝ) : ℂ) • (dephasingChannel (1 / 2)).map := by
  refine LinearMap.ext fun X => ?_
  have hd : ∀ a b : ZMod 2, (dephasingChannel (1 / 2)).map X a b = if a = b then X a b else 0 :=
    fun a b => by
      rw [map_dephasingChannel_apply (by norm_num) (by norm_num)]
      norm_num
  rw [LinearMap.comp_apply, (isDamping_gadChannel hp hp1 hη hη1).pow_eq k]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have e00 := hd 0 0
  have e11 := hd 1 1
  have e01 := hd 0 1
  have e10 := hd 1 0
  simp only [ite_true, h10, h10.symm, ite_false] at e00 e11 e01 e10
  simp only [LinearMap.add_apply, LinearMap.smul_apply, prepMap_apply, popMap_apply,
    cohMap_apply, trace_qubit]
  generalize (dephasingChannel (1 / 2)).map X = D at e00 e11 e01 e10 ⊢
  obtain ⟨t0, t1, t01, t10⟩ := thermal_apply η
  apply m2_ext <;> simp [e00, e11, e01, e10, zdiff, t0, t1, t01, t10, h10, h10.symm] <;> ring

end Damping

/-! ### Waiting resets and damped gates in a bit circuit -/

section Physical

open BitTower

variable {Q K : Type} [DecidableEq Q] [DecidableEq K]

/-- The bits a location outputs (and the bit it records), read off a state: for a one-bit gate
the bit, for a two-bit gate the two bits, for a measurement the bit and the recorded cell. -/
def outVal : Instr Q K → St Q K → Fault
  | .gate q _, s => (s.x q, false)
  | .gate2 a b _ _, s => (s.x a, s.x b)
  | .meas q c, s => (s.x q, s.r c)

/-- Whether a location is a measurement. -/
def isMeas : Instr Q K → Bool
  | .meas _ _ => true
  | _ => false

/-- **A preparation done by waiting** (coin of `gadCoin (1 - s) η`): coin `1`, the thermalized
bit is `0` and the preparation is ideal; coin `2`, the bit is `1`; coin `0`, the bit has not
relaxed and keeps its old value (the location acts as the identity). -/
def resetBeh (ins : Instr Q K) (c : Fin 3) : Option (St Q K → Fault) :=
  if c = 1 then none else some fun st => (therm c (outVal ins st).1, (outVal ins st).2)

/-- **A gate followed by damping of its outputs** (coins of `gadCoin p η` for each output bit):
the ideal outputs, each kept (coin `0`) or replaced by a thermal bit; a recorded bit is not
damped. -/
def gateBeh (ins : Instr Q K) (c : Fin 3 × Fin 3) : Option (St Q K → Fault) :=
  if c = (0, 0) then none else some fun st =>
    (therm c.1 (outVal ins (ins.apply none st)).1,
      if isMeas ins then (outVal ins (ins.apply none st)).2
      else therm c.2 (outVal ins (ins.apply none st)).2)

/-- The waiting reset of a preparation: coin `1` is the ideal preparation of `|0⟩`, coin `2`
prepares `|1⟩`, coin `0` leaves the old bit. -/
theorem apply_resetBeh_prep (q : Q) (c : Fin 3) (st : St Q K) :
    ((Instr.prep q).apply ((resetBeh (Instr.prep q) c).map fun f => f st) st).x =
      Function.update st.x q (therm c (st.x q)) := by
  unfold resetBeh
  split_ifs with h
  · subst h
    simp [Instr.apply, Instr.applyC, Instr.qact, Instr.prep, therm]
  · simp [Instr.apply, Instr.applyC, Instr.qfault, Instr.prep, outVal]

/-- A one-bit gate followed by damping: its bit is the damped ideal output. -/
theorem apply_gateBeh_gate (q : Q) (f : (K → Bool) → Bool → Bool) (c : Fin 3 × Fin 3)
    (st : St Q K) :
    ((Instr.gate q f).apply ((gateBeh (Instr.gate q f) c).map fun g => g st) st).x =
      Function.update st.x q (therm c.1 (f st.r (st.x q))) := by
  unfold gateBeh
  by_cases h : c = (0, 0)
  · subst h
    simp [Instr.apply, Instr.applyC, Instr.qact, therm]
  · simp [h, Instr.apply, Instr.applyC, Instr.qfault, Instr.qact, outVal, isMeas]

variable {Out : Type}

/-- The behaviour of the location `l` of `C` when the locations of `R` are preparations done by
waiting `k` steps and every other location is followed by damping of its outputs. -/
def adBeh (C : BitCircuit Out) (R : Finset C.L) (l : C.L) (c : Fin 3 × Fin 3) :
    Option (St C.Q C.K → Fault) :=
  match C.prog.lookup l with
    | none => none
    | some ins => if l ∈ R then resetBeh ins c.1 else gateBeh ins c

/-- The law of the coins of the location `l`: waiting `k` steps under damping `p_d` towards a
bath of ground population `η` (the decay probability is `1 - (1 - p_d) ^ k`) at the
preparations of `R`, one step of damping `p_d` on each output bit elsewhere. -/
noncomputable def adCoin (C : BitCircuit Out) (R : Finset C.L) (pd η : ℝ) (k : ℕ) (l : C.L)
    (c : Fin 3 × Fin 3) : ℝ :=
  (if l ∈ R then gadCoin (1 - (1 - pd) ^ k) η c.1 else gadCoin pd η c.1) * gadCoin pd η c.2

/-- The added rate of a location: `(1 - p_d) ^ k + (1 - η)` at a waiting preparation (the old
bit has survived, or the bath has prepared `1`), `2 p_d` at a damped gate. -/
noncomputable def adRate (C : BitCircuit Out) (R : Finset C.L) (pd η : ℝ) (k : ℕ) (l : C.L) :
    ℝ :=
  if l ∈ R then (1 - pd) ^ k + (1 - η) else 2 * pd

variable (C : BitCircuit Out) (R : Finset C.L) {pd η : ℝ} (k : ℕ)

theorem adCoin_nonneg (hpd : 0 ≤ pd) (hpd1 : pd ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (l : C.L)
    (c : Fin 3 × Fin 3) : 0 ≤ adCoin C R pd η k l c := by
  have hs : 0 ≤ (1 - pd) ^ k := pow_nonneg (by linarith) k
  have hs1 : (1 - pd) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold adCoin
  refine mul_nonneg ?_ (gadCoin_nonneg hpd hpd1 hη hη1 _)
  split_ifs
  · exact gadCoin_nonneg (by linarith) (by linarith) hη hη1 _
  · exact gadCoin_nonneg hpd hpd1 hη hη1 _

theorem sum_adCoin (l : C.L) : ∑ c, adCoin C R pd η k l c = 1 := by
  unfold adCoin
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum, sum_gadCoin, mul_one]
  split_ifs <;> exact sum_gadCoin _ _

theorem sum_adCoin_bad_le (hpd : 0 ≤ pd) (hpd1 : pd ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (l : C.L) :
    ∑ c with (adBeh C R l c).isSome, adCoin C R pd η k l c ≤ adRate C R pd η k l := by
  have h0 := adCoin_nonneg C R k hpd hpd1 hη hη1 l
  by_cases hl : l ∈ R
  · have hsub : (univ.filter fun c => (adBeh C R l c).isSome) ⊆
        univ.filter fun c : Fin 3 × Fin 3 => c.1 ≠ 1 := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      intro h1
      revert hc
      unfold adBeh
      split
      · simp
      · simp [hl, resetBeh, h1]
    refine (sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => h0 c).trans ?_
    rw [sum_filter, Fintype.sum_prod_type]
    have hs1 : (1 - pd) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hs0 : 0 ≤ (1 - pd) ^ k := pow_nonneg (by linarith) k
    simp only [adCoin, hl, ite_true, adRate, Fin.sum_univ_three]
    simp [gadCoin]
    nlinarith
  · have hsub : (univ.filter fun c => (adBeh C R l c).isSome) ⊆
        univ.filter fun c : Fin 3 × Fin 3 => c ≠ (0, 0) := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      intro h1
      revert hc
      unfold adBeh
      split
      · simp
      · simp [hl, gateBeh, h1]
    refine (sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => h0 c).trans ?_
    rw [sum_filter, Fintype.sum_prod_type]
    simp only [adCoin, hl, ite_false, adRate, Fin.sum_univ_three]
    simp [gadCoin]
    nlinarith

end Physical

/-! ### The threshold theorem with waiting resets and damping -/

section Threshold

open BitTower

variable (t : ℕ) {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The outcome distribution under damping without fresh preparations**: the adversarial local
stochastic noise `ν`, generalized amplitude damping `p_d` (towards ground population `η`) of
the outputs of every location outside `R`, and the preparations of `R` done by letting the bit
wait `k` steps under the same damping instead of preparing a fresh `|0⟩`. -/
noncomputable def adOut (C : BitCircuit Out) (R : Finset C.L) (pd η : ℝ) (k : ℕ)
    (ν : AdvNoise (noisy C) I) : Out → ℝ :=
  physOut C ν (adCoin C R pd η k) (adBeh C R)

/-- The damped process with waiting resets is an adversarial local stochastic noise, with rate
`(1 - p_d) ^ k + (1 - η)` added at the waiting preparations and `2 p_d` at the damped gates. -/
theorem exists_advNoise_ad (C : BitCircuit Out) (R : Finset C.L) {pd η : ℝ} (k : ℕ)
    (hpd : 0 ≤ pd) (hpd1 : pd ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (ν : AdvNoise (noisy C) I) :
    ∃ ν' : AdvNoise (noisy C) (I × (C.L → Fin 3 × Fin 3)),
      (∀ l, ν'.rate l = ν.rate l + adRate C R pd η k l) ∧ ν'.out = adOut C R pd η k ν :=
  exists_advNoise C ν _ (adCoin_nonneg C R k hpd hpd1 hη hη1) (sum_adCoin C R k) _ _
    (sum_adCoin_bad_le C R k hpd hpd1 hη hη1)

omit [Fintype Out] [DecidableEq Out] in
theorem adRate_le (C : BitCircuit Out) (R : Finset C.L) (pd η : ℝ) (k : ℕ) (l : C.L) :
    adRate C R pd η k l ≤ max (2 * pd) ((1 - pd) ^ k + (1 - η)) := by
  unfold adRate
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- **The threshold theorem without fresh ancillas under damping, unconditionally** (Gottesman,
Section 15.4.3, pp. 294–295: "We prepare ancillas at the beginning of the computation, then use
them for error correction. The used ancillas will contain a lot of entropy, so we let them sit for
a while. They eventually relax back to the ground state ... For a weak enough amplitude damping
channel, a threshold theorem is once again possible", and "the entropy in a qubit at the fixed
point just acts like a small preparation error rate `p_P`. If this error rate is below the
threshold, we can simply treat it as a source of preparation errors and go through the usual
threshold argument"). Take the level-`l` simulation of a bit circuit `C` by the repetition code
(`BitTower.tower`), let every location outside `R` be followed by generalized amplitude damping
`p_d` of its outputs, let the preparations of `R` be done by letting the (used) bit wait `k`
steps under the same damping, and add any adversarial local stochastic noise of rate `p`. If
`p' = p + max (2 p_d) ((1 - p_d) ^ k + (1 - η)) ≤ p_th`, the outcome distribution is within
`T p_th (p' / p_th) ^ ((t + 1) ^ l)` of the ideal one. -/
theorem ad_tower_statDist_le (C : BitCircuit Out) (ht : t ≠ 0) (l : ℕ) (R : Finset (tower t C l).L)
    {p pd η : ℝ} (k : ℕ) (hp0 : 0 ≤ p) (hpd : 0 ≤ pd) (hpd1 : pd ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hth : p + max (2 * pd) ((1 - pd) ^ k + (1 - η)) ≤ towerThreshold t)
    (ν : AdvNoise (noisy (tower t C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (adOut (tower t C l) R pd η k ν) (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold t *
        ((p + max (2 * pd) ((1 - pd) ^ k + (1 - η))) / towerThreshold t) ^ ((t + 1) ^ l)) := by
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_ad (tower t C l) R k hpd hpd1 hη hη1 ν
  rw [← hout]
  have hm : 0 ≤ max (2 * pd) ((1 - pd) ^ k + (1 - η)) := le_max_of_le_left (by linarith)
  exact tower_statDist_le t C ht (by linarith) hth l ν' fun L => by
    rw [hrate]; exact add_le_add (hν L) (adRate_le _ R pd η k L)

/-- The bound of the tower tends to zero below the threshold. -/
theorem exists_level_le (ht : t ≠ 0) {T x th : ℝ} (hT : 0 ≤ T) (hth : 0 < th) (hx0 : 0 ≤ x)
    (hx : x < th)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → T * (th * (x / th) ^ ((t + 1) ^ l)) ≤ ε := by
  set ρ := x / th
  have hρ0 : 0 ≤ ρ := div_nonneg hx0 hth.le
  have hρ1 : ρ < 1 := (div_lt_one hth).mpr hx
  have hpos : 0 < ε / (T * th + 1) := div_pos hε (by positivity)
  obtain ⟨l₀, hl₀⟩ := exists_pow_lt_of_lt_one hpos hρ1
  refine ⟨l₀, fun l hl => ?_⟩
  have h1 : ρ ^ ((t + 1) ^ l) ≤ ρ ^ l₀ := pow_le_pow_of_le_one hρ0 hρ1.le
    (hl.trans (Nat.lt_pow_self (by omega)).le)
  have h2 : T * th * ρ ^ l₀ ≤ T * th * (ε / (T * th + 1)) :=
    mul_le_mul_of_nonneg_left hl₀.le (by positivity)
  have h3 : T * th * (ε / (T * th + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  calc T * (th * ρ ^ ((t + 1) ^ l)) = T * th * ρ ^ ((t + 1) ^ l) := by ring
    _ ≤ T * th * ρ ^ l₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ε := h2.trans h3

/-- **A threshold for amplitude damping without fresh ancillas** (Gottesman, Section 15.4.3,
p. 294: "For a weak enough amplitude damping channel, a threshold theorem is once again
possible"). For amplitude damping `0 < p_d` (the bath at zero temperature, `η = 1`) and any
additional adversarial local stochastic noise of rate `p`, if `p + 2 p_d` is below the threshold
`p_th` of the repetition-code tower, then there is a waiting time `k` such that, with every
preparation of `R` done by waiting `k` steps on a used bit, every accuracy `ε > 0` is reached by
all high enough levels of the tower, whatever the set `R` of waiting preparations and the noise
of rate `p`. -/
theorem ad_threshold (C : BitCircuit Out) (ht : t ≠ 0) {p pd : ℝ} (hp0 : 0 ≤ p) (hpd : 0 < pd)
    (hpd1 : pd ≤ 1) (hth : p + 2 * pd < towerThreshold t) :
    ∃ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (R : Finset (tower t C l).L)
      (J : Type) [Fintype J] (ν : AdvNoise (noisy (tower t C l)) J), (∀ L, ν.rate L ≤ p) →
        totalVariationDistance (adOut (tower t C l) R pd 1 k ν) (noisy C).ideal ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by linarith : (0 : ℝ) < 2 * pd)
    (by linarith : 1 - pd < 1)
  have hmax : max (2 * pd) ((1 - pd) ^ k + (1 - 1)) = 2 * pd :=
    max_eq_left (by rw [sub_self, add_zero]; exact hk.le)
  refine ⟨k, fun ε hε => ?_⟩
  obtain ⟨l₀, hl₀⟩ := exists_level_le t ht (Nat.cast_nonneg (Fintype.card C.L))
    (towerThreshold_pos t) (by linarith : 0 ≤ p + 2 * pd) hth hε
  refine ⟨l₀, fun l hl R J _ ν hν => ?_⟩
  have h := ad_tower_statDist_le t C ht l R k hp0 hpd.le hpd1 zero_le_one le_rfl
    (by rw [hmax]; exact hth.le) ν hν
  rw [hmax] at h
  exact h.trans (hl₀ l hl)

end Threshold

/-! ### Dephasing on the Steane-coded tower of CSS circuits -/

section Dephasing

open CSSTower

/-- `Z` flips of the (at most two) qubits of a location, as a fault of the Pauli-frame model:
nothing in the X picture, the qubit flips `c` in the Z picture. -/
def zFault (c : Bool × Bool) : CSSTower.Fault := (0, ((c.1, c.2), false))

/-- The law of the `Z` flips of a location under dephasing: each of its qubits independently
suffers `Z` with probability `p_z` (the dephasing channel `ρ ↦ (1 - p_z) ρ + p_z Z ρ Z`). -/
noncomputable def zCoin (pz : ℝ) (c : Bool × Bool) : ℝ :=
  (if c.1 then pz else 1 - pz) * (if c.2 then pz else 1 - pz)

theorem zCoin_nonneg {pz : ℝ} (h0 : 0 ≤ pz) (h1 : pz ≤ 1) (c : Bool × Bool) : 0 ≤ zCoin pz c := by
  unfold zCoin
  apply mul_nonneg <;> split_ifs <;> linarith

theorem sum_zCoin (pz : ℝ) : ∑ c, zCoin pz c = 1 := by
  simp [zCoin, Fintype.sum_prod_type]
  ring

theorem sum_zCoin_bad_le (pz : ℝ) :
    ∑ c with c ≠ (false, false), zCoin pz c ≤ 2 * pz := by
  rw [sum_filter, Fintype.sum_prod_type]
  simp [zCoin]
  nlinarith

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **The outcome distribution under dephasing**: any adversarial local stochastic noise `ν`, and
in addition dephasing of strength `p_z` on every qubit of every location. -/
noncomputable def dephOut (C : Circuit Out) (pz : ℝ) (ν : AdvNoise (noisy C) I) (o : Out) : ℝ :=
  ∑ i, ∑ c : C.L → Bool × Bool, ν.w i * (∏ l, zCoin pz (c l)) *
    lawOf (C.outcome ((ν.real i).val + fun l => zFault (c l))) o

/-- Dephasing adds `2 p_z` to the rates: it is an adversarial local stochastic Pauli noise. -/
theorem exists_advNoise_deph (C : Circuit Out) {pz : ℝ} (h0 : 0 ≤ pz) (h1 : pz ≤ 1)
    (ν : AdvNoise (noisy C) I) :
    ∃ ν' : AdvNoise (noisy C) (I × (C.L → Bool × Bool)),
      (∀ l, ν'.rate l = ν.rate l + 2 * pz) ∧ ν'.out = dephOut C pz ν := by
  set B : (C.L → Bool × Bool) → Finset C.L := fun c => univ.filter fun l => c l ≠ (false, false)
  have hconf : ∀ x : I × (C.L → Bool × Bool), ∀ l, l ∉ ν.path x.1 ∪ B x.2 →
      ((ν.real x.1).val + fun l => zFault (x.2 l)) l = 0 := by
    intro x l hl
    rw [mem_union, not_or] at hl
    have h1 : (ν.real x.1).val l = 0 := (ν.real x.1).property l hl.1
    have h2 : x.2 l = (false, false) := by
      have := hl.2
      simpa [B] using this
    simp only [Pi.add_apply, h1, h2, zero_add]
    rfl
  refine ⟨{ w := fun x => ν.w x.1 * ∏ l, zCoin pz (x.2 l)
            w_nonneg := fun x => mul_nonneg (ν.w_nonneg _) (prod_nonneg fun l _ =>
              zCoin_nonneg h0 h1 _)
            w_sum := ?_
            path := fun x => ν.path x.1 ∪ B x.2
            real := fun x => ⟨_, hconf x⟩
            rate := fun l => ν.rate l + 2 * pz
            sum_superset_le := fun S => sum_superset_union_le ν.w ν.w_nonneg ν.path ν.rate
              ν.sum_superset_le (fun _ => zCoin pz) (fun _ => zCoin_nonneg h0 h1)
              (fun _ => sum_zCoin pz) (fun _ c => c ≠ (false, false)) (fun _ => 2 * pz)
              (fun _ => sum_zCoin_bad_le pz) S }, fun l => rfl, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    rw [← Fintype.prod_sum (fun _ => zCoin pz)]
    simp [sum_zCoin, ν.w_sum]
  · funext o
    simp only [AdvNoise.out, dephOut, Fintype.sum_prod_type]
    rfl

/-- **The threshold theorem under dephasing, for the Steane-coded tower of CSS circuits**
(Gottesman, Section 15.4.3, p. 295: "for weak dephasing noise below the threshold, arbitrarily
long quantum computation is possible"). Dephasing of strength `p_z` on every qubit of every
location of the level-`l` simulation of a CSS circuit `C` with `T` locations, together with any
adversarial local stochastic noise of rate `p`, gives an outcome distribution within
`T p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the ideal one, `p_th = 1 / 327645`, provided
`p + 2 p_z ≤ p_th`. No hypothesis on the levels is made (`CSSTower.tower_statDist_le`). -/
theorem deph_tower_statDist_le (C : Circuit Out) {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz)
    (h1 : pz ≤ 1) (hth : p + 2 * pz ≤ CSSTower.towerThreshold) (l : ℕ)
    (ν : AdvNoise (noisy (CSSTower.tower C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (dephOut (CSSTower.tower C l) pz ν) (noisy C).ideal ≤
      Fintype.card C.L * (CSSTower.towerThreshold *
        ((p + 2 * pz) / CSSTower.towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_deph (CSSTower.tower C l) h0 h1 ν
  rw [← hout]
  exact CSSTower.tower_statDist_le C (by linarith) hth l ν' fun L => by
    rw [hrate]; linarith [hν L]

omit [Fintype Out] [DecidableEq Out] in
theorem run_eq_of_step_eq {Q L : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool}
    {P : List (L × Op Q)} {F F' : L → PF} {ω ω' : L → Bool}
    (h : ∀ x ∈ P, ∀ s : PSt Q L, step (β x.1) x.1 x.2 (F x.1) (ω x.1) s =
      step (β x.1) x.1 x.2 (F' x.1) (ω' x.1) s) (s : PSt Q L) :
    run β P F ω s = run β P F' ω' s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, run_cons, h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

omit [Fintype Out] [DecidableEq Out] in
/-- A `Z` flip right after a preparation of `|0⟩` is a relabelling of the fresh random bit of the
preparation: the run with the flip on the tape `ω` is the run without it on `ω + e_l`. -/
theorem outcome_add_zflip_prep (C : Circuit Out) (F : C.L → CSSTower.Fault) {l : C.L} {q : C.Q}
    (hl : (l, Op.prep q) ∈ C.prog) (hb : C.basis l = false) (ω : C.L → Bool) :
    C.outcome (F + Pi.single l (zFault (true, false))) ω =
      C.outcome F (ω + Pi.single l true) := by
  have hx : ∀ x ∈ C.prog, x.1 = l → x = (l, Op.prep q) := fun x hxP he =>
    List.inj_on_of_nodup_map C.nodup hxP hl he
  have hX : C.xRun (F + Pi.single l (zFault (true, false))) ω =
      C.xRun F (ω + Pi.single l true) := by
    refine run_eq_of_step_eq (fun x hxP s => ?_) _
    by_cases h : x.1 = l
    · obtain rfl := hx x hxP h
      simp [hb, step, zFault]
    · simp [h, zFault]
  have hZ : C.zRun (F + Pi.single l (zFault (true, false))) ω =
      C.zRun F (ω + Pi.single l true) := by
    refine run_eq_of_step_eq (fun x hxP s => ?_) _
    by_cases h : x.1 = l
    · obtain rfl := hx x hxP h
      simp only [hb, Bool.not_false, step, ite_true, Pi.add_apply, Pi.single_eq_same, zFault]
      congr 2
      simp only [Prod.fst_add, Prod.snd_add]
      grind
    · simp [h, zFault]
  have hr : C.record (F + Pi.single l (zFault (true, false))) ω =
      C.record F (ω + Pi.single l true) := funext fun l' => by
    simp only [Circuit.record, hX, hZ]
  simp only [Circuit.outcome, hr]

omit [Fintype Out] in
/-- **Dephasing does not spoil a stored `|0⟩`**, in the Pauli-frame model (the Hilbert-space form
is `WaitingAncillas.dephasing_pow_comp_prepMap_ground`; Gottesman, Section 15.4.3, p. 295: "If we
prepare ancillas at the beginning of the computation in the state `|0⟩`, they will stay there
unchanged until we need them"): a `Z` flip on a preparation of `|0⟩` does not change the outcome
distribution, whatever the other faults. -/
theorem lawOf_outcome_add_zflip_prep (C : Circuit Out) (F : C.L → CSSTower.Fault) {l : C.L}
    {q : C.Q} (hl : (l, Op.prep q) ∈ C.prog) (hb : C.basis l = false) :
    lawOf (C.outcome (F + Pi.single l (zFault (true, false)))) = lawOf (C.outcome F) := by
  have h : C.outcome (F + Pi.single l (zFault (true, false))) =
      fun ω => C.outcome F (AddMonoidHom.id _ ω + Pi.single l true) :=
    funext fun ω => outcome_add_zflip_prep C F hl hb ω
  rw [h]
  exact lawOf_comp_add (AddMonoidHom.id _) Function.surjective_id _ _

end Dephasing

end WaitReset
