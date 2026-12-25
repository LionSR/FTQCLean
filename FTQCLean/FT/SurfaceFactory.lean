/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceComputation
import FTQCLean.FT.SurfaceGateSet
import FTQCLean.Codes.Quantum.Distillation

/-!
# Threshold with surface codes: memory, lattice surgery, injection and distillation

§17.3.5: "the family of surface codes has a threshold error rate below which arbitrarily long
quantum computations are possible, just as in theorem 10.4". This file proves that statement for
a whole Clifford+T computation built from surface-code gadgets — idle memory rounds, lattice
surgery merges and splits, patch rotations, magic-state injection by growth and 15-to-1
distillation — in **one** fault model: a single local stochastic law on the faulty locations of
the entire computation (`FTQCLean.FT.SurfaceComputation`). It concludes that `N` logical gates can
be simulated with total failure probability `ε` using patches of distance `d = O(log (N / ε))` and
`r = O(log log (N / ε))` levels of distillation, i.e. polylogarithmic overhead.

## Magic-state factories

A level-`0` slot is an injected magic state: a small patch encoded by a non-fault-tolerant circuit
and grown by `Z̄ Z̄` merges (Protocol 17.7, §17.3.4). It is bad if the encoding has a fault or a
growth merge fails (`witnessed_injection`, weight `(N₀ + 3 V (2 e · 10)² / (e · 10)) p = O(p)`,
from `SurfaceGateSet.growth_error_le`). A level-`k + 1` slot has `K` candidate rounds of
distillation; each round runs the code `C` (here `QRM15`) on `|ι| = 15` level-`k` slots with
Clifford gadgets made of surface-code operations, and the slot outputs the first accepted
candidate (`firstAccepted`; rejected candidates are discarded, as in "take the surviving magic
states and repeat", Protocol 13.4). `IsFactorySlot` records this construction together with its
**only semantic hypothesis**: a round whose Clifford gadgets all succeed acts as the ideal round of
the library, `Distillation.combine C` (accept and output the logical value if the bad inputs form
an undetectable pattern, reject otherwise).

Every slot has its bad-output event and its not-good (bad or rejected) event witnessed with the
same weight `factoryBound`, defined by
`u₀ = ε₀`, `u_{k+1} = K (δ + |ι|.choose t · u_k^t) + (δ + |ι| u_k)^K` (`IsFactorySlot.slotBound`):
a bad round needs a node failure (weight `δ`, the Clifford gadgets of the round) or `t = 3` bad
inputs in disjoint regions (`Witnessed.atLeast`, the code-distance bound
`QRM15.three_le_hammingNorm_logicalZ`); a rejected slot needs all `K` candidates to fail in disjoint
regions (`Witnessed.biInter`). For `QRM15` and `K = 3` (`factoryBound_le`):

`u_r ≤ ε₀ (4 A ε₀²)^((3^r - 1)/2) + 2 (3 δ + 4 δ³)`, `A = 14865`,

doubly exponential in `r` plus a term linear in the gadget failure weight
`δ = G_round · C (c p)^{d/2}`.
Under independent noise the exact one-round coefficient is `35` (`Distillation.distill15Step`,
`Distillation.treeError_eq_distill15Err`); for local stochastic noise, which may correlate the
inputs, the witness count `15.choose 3 = 455` replaces it, and rejection by the retry factor
`(δ + 15 u)^3`.

## The computation

`Computation` is a list of `G` certified Clifford gadgets and `nT` magic slots with one soundness
hypothesis: if no gadget fails and every magic slot is good, the logical output is correct. Its
failure probability is at most `G β + nT u_r` (`Computation.prob_wrong_le`).

## Main results

* `IsFactorySlot.slotBound`, `factoryBound_le`: the factory recursion and its closed form.
* `witnessed_injection`: an injected and grown magic state is bad with weight `O(p)`.
* `Computation.prob_wrong_le`, `surface_computation_bound`: the union bound over gadgets and
  slots, with the closed-form factory bound.
* `threshold_choice`: the choice of `d` and `r` of `surface_threshold`, as a numerical statement.
* `surface_threshold`: **the threshold theorem.** For `2 e Δ √p < 1` and `4 A ε₀² < 1` there are
  constants `a, b` such that for every `N ≥ 1` and `0 < ε ≤ 1` there are `d ≤ a log (N / ε) + b`
  and `r` with `3^r ≤ a log (N / ε) + b` for which every computation with at most `cG N` gadgets
  and `N` magic slots, gadget bounds `uniformBound c Δ p d` and level-`r` factories, fails with
  probability at most `ε`.
* `surface_threshold_of_lt`: the same with `ε₀ = c_inj p`, below the explicit threshold
  `p < thresholdRate Δ c_inj = min ((2 e Δ)⁻², (80 e)⁻², 1 / (244 c_inj))`.
* `factory_overhead`: `45^r ≤ (3^r)^{log₃ 45}`, so the factory size and the gadget volumes
  `c d³` are polylogarithmic in `N / ε`.
* `isFactorySlot_noiseless`: the factory hypotheses are satisfiable at every level.

## What is imported and what is assumed

Imported, with the library's cluster witnesses (`FTQCLean.FT.SurfaceComputation`): the failure
bounds of idle planar memory (`witnessed_surfaceMemory`), toric circuit memory
(`witnessed_toricMemory`), the `Z̄ Z̄` merge (`witnessed_mergeZZ`), and through them the injection
growth bound (`SurfaceGateSet.growth_error_le`); the distillation round logic
(`Distillation.combine`) and the `QRM15` distance. Assumed, as explicit hypotheses: the cluster
witness of the `X̄ X̄` merge, splits and patch rotation (through `Witnessed.ofCluster`), the
decoders being cluster-halving (e.g. minimum weight), and the deterministic soundness statements
(`IsFactorySlot.step`'s `round`, `Computation.sound`, the injection coupling of
`witnessed_injection`): a gadget whose failure event does not occur implements its ideal logical
operation. The probabilistic and combinatorial content (one fault model, union bounds, disjoint
products, distillation recursion with retries, choice of `d` and `r`) is proved.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.5 ("Threshold with Surface Codes"), with §17.3.4 (Protocol 17.7), §13.5 (Protocols
13.2-13.4) and Theorem 10.4.
-/

open Finset Distillation

namespace SurfaceComputation

/-! ### Accepting the first good candidate -/

/-- The output of a slot with several candidate rounds: the first candidate that was not
rejected, or `reject` if all were. -/
def firstAccepted : List Outcome → Outcome
  | [] => .reject
  | o :: os => if o = .reject then firstAccepted os else o

theorem firstAccepted_eq_bad : ∀ l : List Outcome, firstAccepted l = .bad → .bad ∈ l
  | [], h => by simp [firstAccepted] at h
  | o :: os, h => by
    unfold firstAccepted at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (firstAccepted_eq_bad os h)
    · exact h ▸ List.mem_cons_self

theorem firstAccepted_ne_good : ∀ l : List Outcome, firstAccepted l ≠ .good →
    .bad ∈ l ∨ ∀ o ∈ l, o ≠ .good
  | [], _ => Or.inr (by simp)
  | o :: os, h => by
    unfold firstAccepted at h
    split_ifs at h with ho
    · rcases firstAccepted_ne_good os h with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · refine Or.inr fun o' ho' => ?_
        rcases List.mem_cons.mp ho' with rfl | ho'
        · rw [ho]; decide
        · exact h' o' ho'
    · cases o with
      | reject => exact absurd rfl ho
      | good => exact absurd rfl h
      | bad => exact Or.inl List.mem_cons_self

theorem firstAccepted_ofFn_good {K : ℕ} (hK : 0 < K) :
    firstAccepted (List.ofFn fun _ : Fin K => Outcome.good) = .good := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rw [List.ofFn_succ]
  simp [firstAccepted]

/-! ### The ideal distillation round -/

section Combine

variable {ι : Type} [Fintype ι] (C : CSSCode ι)

/-- An accepted bad round needs at least `t` bad inputs when every undetected logical `Z` error of
`C` has weight at least `t`. -/
theorem combine_eq_bad {t : ℕ} (hC : ∀ z ∈ C.C_X.dual, z ∉ C.C_Z → t ≤ hammingNorm z)
    {o : ι → Outcome} (h : combine C o = .bad) :
    ∃ S ∈ (univ : Finset ι).powersetCard t, ∀ i ∈ S, o i = .bad := by
  classical
  unfold combine at h
  split_ifs at h with h1 h2 h3
  have hw := hC _ h2 h3
  rw [hammingNorm_badVec] at hw
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hw
  refine ⟨S, mem_powersetCard.mpr ⟨subset_univ S, hcard⟩, fun i hi => ?_⟩
  exact (mem_filter.mp (hS hi)).2

/-- A round with all inputs good is accepted with a good output. -/
theorem combine_good {o : ι → Outcome} (h : ∀ i, o i = .good) : combine C o = .good := by
  classical
  have ho : o = fun _ => .good := funext h
  subst ho
  have hb : badVec (fun _ : ι => Outcome.good) = 0 := by
    funext q
    simp [badVec]
  simp [combine, hb]

end Combine

/-! ### Slot bounds -/

section Slots

variable {Loc : Type*} [DecidableEq Loc] {Ω : Type*} {path : Ω → Finset Loc} {ρ : Loc → ℝ}

/-- A magic-state slot with output `out` has *slot bound* `b` in the region `R` if both its
bad-output event and its not-good (bad or rejected) event are witnessed in `R` with weight `b`. -/
def SlotBound (path : Ω → Finset Loc) (ρ : Loc → ℝ) (R : Finset Loc) (out : Ω → Outcome)
    (b : ℝ) : Prop :=
  Witnessed path ρ R (fun ω => out ω = .bad) b ∧ Witnessed path ρ R (fun ω => out ω ≠ .good) b

/-- **One round of distillation.** Inputs from slots with bound `b` in pairwise disjoint regions;
the Clifford gadgets of the round fail with weight `δ`; if they do not fail, the round is the
ideal round `combine C`. Then the round is bad with weight `δ + n.choose t · b^t` and not good
with weight `δ + n b`. -/
theorem round_witnessed (hρ : ∀ l, 0 ≤ ρ l) {ι : Type} [Fintype ι] (C : CSSCode ι) {t : ℕ}
    (hC : ∀ z ∈ C.C_X.dual, z ∉ C.C_Z → t ≤ hammingNorm z) {child : ι → Ω → Outcome}
    {Rc : ι → Finset Loc} (hdisj : ∀ i j, i ≠ j → Disjoint (Rc i) (Rc j)) {b : ℝ}
    (hchild : ∀ i, SlotBound path ρ (Rc i) (child i) b) {nodeFail : Ω → Prop}
    {Rn : Finset Loc} {δ : ℝ} (hnode : Witnessed path ρ Rn nodeFail δ) {out : Ω → Outcome}
    (hout : ∀ ω, ¬ nodeFail ω → out ω = combine C fun i => child i ω) :
    Witnessed path ρ (Rn ∪ univ.biUnion Rc) (fun ω => out ω = .bad)
        (δ + (Fintype.card ι).choose t * b ^ t) ∧
      Witnessed path ρ (Rn ∪ univ.biUnion Rc) (fun ω => out ω ≠ .good)
        (δ + Fintype.card ι * b) := by
  constructor
  · refine (hnode.or hρ (Witnessed.atLeast hρ t hdisj fun i => (hchild i).1)).mono
      subset_rfl (fun ω h => ?_) le_rfl
    by_cases hn : nodeFail ω
    · exact Or.inl hn
    · rw [hout ω hn] at h
      exact Or.inr (combine_eq_bad C hC h)
  · refine (hnode.or hρ (Witnessed.biUnion hρ univ fun i _ => (hchild i).2)).mono
      subset_rfl (fun ω h => ?_) (by rw [sum_const, card_univ, nsmul_eq_mul])
    by_cases hn : nodeFail ω
    · exact Or.inl hn
    · refine Or.inr ?_
      by_contra hall
      push Not at hall
      exact h ((hout ω hn).trans (combine_good C fun i => hall i (mem_univ i)))

/-- **A slot with `K` candidates.** Candidates in pairwise disjoint regions, bad with weight
`b₁` and not good with weight `b₂`; the slot outputs the first accepted candidate. Then the slot
has bound `K b₁ + b₂^K`. -/
theorem slot_witnessed (hρ : ∀ l, 0 ≤ ρ l) {K : ℕ} {cand : Fin K → Ω → Outcome}
    {Rk : Fin K → Finset Loc} (hdisj : ∀ c c', c ≠ c' → Disjoint (Rk c) (Rk c')) {b₁ b₂ : ℝ}
    (hbad : ∀ c, Witnessed path ρ (Rk c) (fun ω => cand c ω = .bad) b₁)
    (hng : ∀ c, Witnessed path ρ (Rk c) (fun ω => cand c ω ≠ .good) b₂) {out : Ω → Outcome}
    (hout : ∀ ω, out ω = firstAccepted (List.ofFn fun c => cand c ω)) :
    SlotBound path ρ (univ.biUnion Rk) out (K * b₁ + b₂ ^ K) := by
  have hpow : 0 ≤ b₂ ^ K := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · exact pow_nonneg ((hng ⟨0, hK⟩).nonneg hρ) _
  have hB := Witnessed.biUnion hρ univ fun c _ => hbad c
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hB
  have hbad_of : ∀ ω, out ω = .bad → ∃ c ∈ univ, cand c ω = .bad := fun ω h => by
    rw [hout ω] at h
    obtain ⟨c, hc⟩ := List.mem_ofFn.mp (firstAccepted_eq_bad _ h)
    exact ⟨c, mem_univ _, hc⟩
  constructor
  · exact hB.mono subset_rfl hbad_of (by linarith)
  · have hN := Witnessed.biInter hρ univ (fun c _ c' _ h => hdisj c c' h) fun c _ => hng c
    rw [prod_const, card_univ, Fintype.card_fin] at hN
    refine (hB.or hρ hN).mono (by rw [union_self]) (fun ω h => ?_) le_rfl
    have h' := h
    rw [hout ω] at h'
    rcases firstAccepted_ne_good _ h' with hb | hall
    · obtain ⟨c, hc⟩ := List.mem_ofFn.mp hb
      exact Or.inl ⟨c, mem_univ _, hc⟩
    · exact Or.inr fun c _ => hall _ (List.mem_ofFn.mpr ⟨c, rfl⟩)

/-! ### Factories -/

/-- **A level-`k` magic-state slot of a surface-code factory** with distillation code `C`, `K`
candidates per slot, injection weight `ε₀` and round-failure weight `δ`.

* `leaf`: an injected magic state never rejects, and is bad only on a witnessed event of weight
  `ε₀` in its region (see `witnessed_injection`).
* `step`: `K` candidate rounds; candidate `c` takes `|ι|` level-`k` slots in pairwise disjoint
  regions `Rc c i`, its Clifford gadgets fail on `nodeFail c` (witnessed in `Rn c` with weight
  `δ`), the candidates occupy pairwise disjoint regions, a round whose gadgets do not fail is the
  ideal round `combine C` (the semantic hypothesis), and the slot outputs the first accepted
  candidate. -/
inductive IsFactorySlot (path : Ω → Finset Loc) (ρ : Loc → ℝ) {ι : Type} [Fintype ι]
    (C : CSSCode ι) (K : ℕ) (ε₀ δ : ℝ) : ℕ → Finset Loc → (Ω → Outcome) → Prop
  | leaf {R : Finset Loc} {out : Ω → Outcome} (never : ∀ ω, out ω ≠ .reject)
      (inj : Witnessed path ρ R (fun ω => out ω = .bad) ε₀) :
      IsFactorySlot path ρ C K ε₀ δ 0 R out
  | step {k : ℕ} {child : Fin K → ι → Ω → Outcome} {Rc : Fin K → ι → Finset Loc}
      {nodeFail : Fin K → Ω → Prop} {Rn : Fin K → Finset Loc} {cand : Fin K → Ω → Outcome}
      {out : Ω → Outcome}
      (hchild : ∀ c i, IsFactorySlot path ρ C K ε₀ δ k (Rc c i) (child c i))
      (hnode : ∀ c, Witnessed path ρ (Rn c) (nodeFail c) δ)
      (disjChild : ∀ c i j, i ≠ j → Disjoint (Rc c i) (Rc c j))
      (disjCand : ∀ c c', c ≠ c' →
        Disjoint (Rn c ∪ univ.biUnion (Rc c)) (Rn c' ∪ univ.biUnion (Rc c')))
      (round : ∀ c ω, ¬ nodeFail c ω → cand c ω = combine C fun i => child c i ω)
      (first : ∀ ω, out ω = firstAccepted (List.ofFn fun c => cand c ω)) :
      IsFactorySlot path ρ C K ε₀ δ (k + 1) (univ.biUnion fun c => Rn c ∪ univ.biUnion (Rc c))
        out

/-- The factory recursion `u₀ = ε₀`, `u_{k+1} = K (δ + n.choose t · u_k^t) + (δ + n u_k)^K`. -/
noncomputable def factoryBound (n t K : ℕ) (ε₀ δ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | k + 1 => K * (δ + n.choose t * factoryBound n t K ε₀ δ k ^ t) +
      (δ + n * factoryBound n t K ε₀ δ k) ^ K

theorem factoryBound_nonneg {n t K : ℕ} {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ) :
    ∀ k, 0 ≤ factoryBound n t K ε₀ δ k
  | 0 => hε
  | k + 1 => by
    have := factoryBound_nonneg (n := n) (t := t) (K := K) hε hδ k
    simp only [factoryBound]
    positivity

/-- **The factory bound.** Every level-`k` slot has slot bound `factoryBound |ι| t K ε₀ δ k`. -/
theorem IsFactorySlot.slotBound (hρ : ∀ l, 0 ≤ ρ l) {ι : Type} [Fintype ι] {C : CSSCode ι}
    {t : ℕ} (hC : ∀ z ∈ C.C_X.dual, z ∉ C.C_Z → t ≤ hammingNorm z) {K : ℕ} {ε₀ δ : ℝ}
    {k : ℕ} {R : Finset Loc} {out : Ω → Outcome}
    (h : IsFactorySlot path ρ C K ε₀ δ k R out) :
    SlotBound path ρ R out (factoryBound (Fintype.card ι) t K ε₀ δ k) := by
  induction h with
  | leaf never inj =>
    have key : ∀ o : Outcome, o ≠ .reject → o ≠ .good → o = .bad := by decide
    exact ⟨inj, inj.mono subset_rfl (fun ω h => key _ (never ω) h) le_rfl⟩
  | @step k child Rc nodeFail Rn cand out hchild hnode disjChild disjCand round first ih =>
    have hround := fun c => round_witnessed hρ C hC (disjChild c) (fun i => ih c i) (hnode c)
      (round c)
    exact slot_witnessed hρ disjCand (fun c => (hround c).1) (fun c => (hround c).2) first

/-! ### The closed form for 15-to-1 with three candidates -/

/-- `(a + b)³ ≤ 4 (a³ + b³)` for `a, b ≥ 0`. -/
theorem add_pow_three_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b))]

theorem three_pow_half_succ (k : ℕ) : (3 ^ (k + 1) - 1) / 2 = 3 * ((3 ^ k - 1) / 2) + 1 := by
  obtain ⟨j, hj⟩ : Odd (3 ^ k) := Odd.pow (by decide)
  rw [pow_succ, hj]
  omega

/-- **Closed form of the factory bound** for `QRM15` (`n = 15`, `t = 3`) with `K = 3` candidates:
with `A = 14865` and `D = 3 δ + 4 δ³`, if `32 A D² ≤ 1` then
`u_k ≤ ε₀ (4 A ε₀²)^((3^k - 1) / 2) + 2 D`. -/
theorem factoryBound_le {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ)
    (hD : 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1) :
    ∀ k, factoryBound 15 3 3 ε₀ δ k ≤
      ε₀ * (4 * 14865 * ε₀ ^ 2) ^ ((3 ^ k - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3)
  | 0 => by
    simp only [factoryBound, pow_zero, Nat.sub_self, Nat.zero_div, mul_one]
    have : 0 ≤ 3 * δ + 4 * δ ^ 3 := by positivity
    linarith
  | k + 1 => by
    set D := 3 * δ + 4 * δ ^ 3 with hDdef
    set u := factoryBound 15 3 3 ε₀ δ k with hu
    set x := ε₀ * (4 * 14865 * ε₀ ^ 2) ^ ((3 ^ k - 1) / 2) with hx
    have hD0 : 0 ≤ D := by positivity
    have hu0 : 0 ≤ u := factoryBound_nonneg hε hδ k
    have hx0 : 0 ≤ x := by positivity
    have ih : u ≤ x + 2 * D := factoryBound_le hε hδ hD k
    have hstep : factoryBound 15 3 3 ε₀ δ (k + 1) ≤ D + 14865 * u ^ 3 := by
      simp only [factoryBound]
      rw [← hu]
      have h1 := add_pow_three_le hδ (by positivity : (0 : ℝ) ≤ 15 * u)
      have hc : ((15 : ℕ).choose 3 : ℝ) = 455 := by norm_num [Nat.choose]
      push_cast at h1 ⊢
      rw [hc]
      nlinarith
    have hcube : u ^ 3 ≤ 4 * (x ^ 3 + (2 * D) ^ 3) :=
      (pow_le_pow_left₀ hu0 ih 3).trans (add_pow_three_le hx0 (by positivity))
    have hsmall : 32 * 14865 * D ^ 3 ≤ D := by
      have := mul_le_mul_of_nonneg_right hD hD0
      nlinarith
    have hx3 : 4 * 14865 * x ^ 3 =
        ε₀ * (4 * 14865 * ε₀ ^ 2) ^ ((3 ^ (k + 1) - 1) / 2) := by
      rw [three_pow_half_succ, pow_succ (4 * 14865 * ε₀ ^ 2) (3 * ((3 ^ k - 1) / 2)), pow_mul',
        hx]
      ring
    rw [← hx3]
    nlinarith

/-! ### Non-vacuity: factories in a noiseless run -/

/-- In a run where nothing fails, the all-good slot is a level-`k` factory slot (with empty
regions) for every `k`: the hypotheses of `IsFactorySlot` are satisfiable at every level. -/
theorem isFactorySlot_noiseless {ι : Type} [Fintype ι] (C : CSSCode ι) {K : ℕ} (hK : 0 < K)
    {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ) (path : Ω → Finset Loc) (ρ : Loc → ℝ) :
    ∀ k, IsFactorySlot path ρ C K ε₀ δ k ∅ fun _ => .good
  | 0 => IsFactorySlot.leaf (fun _ => by decide)
      ((Witnessed.bot ∅).mono subset_rfl (fun _ h => absurd h (by decide)) hε)
  | k + 1 => by
    have h := IsFactorySlot.step (path := path) (ρ := ρ) (C := C) (K := K) (ε₀ := ε₀) (δ := δ)
      (child := fun _ _ _ => .good) (Rc := fun _ _ => ∅) (nodeFail := fun _ _ => False)
      (Rn := fun _ => ∅) (cand := fun _ _ => .good) (out := fun _ => .good)
      (fun _ _ => isFactorySlot_noiseless C hK hε hδ path ρ k)
      (fun _ => (Witnessed.bot ∅).mono subset_rfl (fun _ h => h) hδ) (by simp)
      (fun _ _ _ => by rw [Finset.disjoint_left]; intro l hl; simp at hl)
      (fun _ _ _ => (combine_good C fun _ => rfl).symm)
      (fun _ => (firstAccepted_ofFn_good hK).symm)
    convert h using 1
    ext l
    simp

/-! ### Injected magic states -/

open LatticeSurgery.Seam.Time LatticeSurgery.Seam.Time.Detector in
/-- **An injected magic state is bad with weight `O(p)`** (§17.3.4, Protocol 17.7, steps 1-2).
The small patch is encoded by a non-fault-tolerant circuit on the locations `Renc` (`#Renc ≤ N₀`)
and grown by `Z̄ Z̄` merges `k < stages` with at most `V 2^k` locations and distance at least
`k + 2`. If the state is bad only when the encoding has a fault or some growth merge decodes a
wrong parity (the semantic hypothesis `hbad`: below the decoding radius a merge with a `|0⟩` patch
keeps the magic state, `LatticeSurgery.grow_by_merge`), then badness is witnessed with weight
`(N₀ + 3 V (2 e · 10)² / (e · 10)) p`, uniformly in the number of stages. -/
theorem witnessed_injection {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4)
    (Renc : Finset Loc) {N₀ : ℝ} (hN₀ : (#Renc : ℝ) ≤ N₀) (alg : Selection) (stages : ℕ)
    (m T : ℕ → ℕ) (emb : (k : ℕ) → Slot (m k) (T k) ↪ Loc)
    (loc : (k : ℕ) → Ω → Finset (Slot (m k) (T k)))
    (hloc : ∀ k ω, (loc k ω).map (emb k) ⊆ path ω) {V : ℝ} (hV0 : 0 ≤ V)
    (hcard : ∀ k, (Fintype.card (Slot (m k) (T k)) : ℝ) ≤ V * 2 ^ k)
    (hd : ∀ k, k + 2 ≤ distance (m k) (T k)) {bad : Ω → Prop}
    (hbad : ∀ ω, bad ω → (∃ l ∈ Renc, l ∈ path ω) ∨
      ∃ k ∈ range stages, mergeZZFails alg (loc k) ω) :
    Witnessed path (fun _ => p) (Renc ∪ (range stages).biUnion fun k => univ.map (emb k)) bad
      ((N₀ + 3 * V * (2 * Real.exp 1 * 10) ^ 2 / (Real.exp 1 * 10)) * p) := by
  have hr' : 2 * Real.exp 1 * 10 * Real.sqrt p < 1 := by linarith
  have h1 : Witnessed path (fun _ => p) Renc (fun ω => ∃ l ∈ Renc, l ∈ path ω) (∑ _l ∈ Renc, p) :=
    Witnessed.ofAnyFault Renc fun _ h => h
  have h2 := Witnessed.biUnion (fun _ => hp) (range stages) fun k _ =>
    witnessed_mergeZZ (path := path) alg (m k) (T k) (emb k) hp hr' (loc k) (hloc k)
  refine (h1.or (fun _ => hp) h2).mono subset_rfl hbad ?_
  rw [sum_const, nsmul_eq_mul]
  have hg := SurfaceGateSet.growth_error_le stages (N₀ := N₀)
    (fun k => clusterBound (Fintype.card (Slot (m k) (T k))) 10 (distance (m k) (T k)) p)
    (fun k => (Fintype.card (Slot (m k) (T k)) : ℝ)) (fun k => distance (m k) (T k)) hp hV0 hr
    hcard hd fun k => by simp only [clusterBound, Nat.cast_ofNat]; exact le_rfl
  have : (#Renc : ℝ) * p ≤ N₀ * p := mul_le_mul_of_nonneg_right hN₀ hp
  linarith

/-! ### The computation -/

/-- **A surface-code computation in the common fault model.** `G` Clifford gadgets (idle rounds,
merges, splits, rotations, the gadgets of the magic-state teleportations) with regions and failure
events, `nT` magic-state slots with outputs, and the event `wrong` that the logical output is
wrong or the run aborts. The soundness hypothesis: a run on which no gadget fails and every slot
delivers a good magic state computes the right answer. -/
structure Computation (Loc Ω : Type*) where
  /-- The number of Clifford gadgets. -/
  G : ℕ
  /-- The locations of each gadget. -/
  region : Fin G → Finset Loc
  /-- The failure event of each gadget. -/
  fails : Fin G → Ω → Prop
  /-- The number of magic states consumed. -/
  nT : ℕ
  /-- The locations of the factory of each magic state. -/
  slotRegion : Fin nT → Finset Loc
  /-- The magic state delivered to each `T` gate. -/
  slot : Fin nT → Ω → Outcome
  /-- The run gives a wrong logical answer or aborts. -/
  wrong : Ω → Prop
  /-- If no gadget fails and every magic state is good, the answer is right. -/
  sound : ∀ ω, wrong ω → (∃ g, fails g ω) ∨ ∃ j, slot j ω ≠ .good

/-- **Union bound over the computation.** With every gadget witnessed with weight `β` and every
slot with slot bound `u`, the computation fails with probability at most `G β + nT u`. -/
theorem Computation.prob_wrong_le [Fintype Loc] [Fintype Ω] (hρ : ∀ l, 0 ≤ ρ l) {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (pathLaw path μ) ρ) (P : Computation Loc Ω)
    [DecidablePred P.wrong] {β u : ℝ}
    (hgad : ∀ g, Witnessed path ρ (P.region g) (P.fails g) β)
    (hslot : ∀ j, SlotBound path ρ (P.slotRegion j) (P.slot j) u) :
    ∑ ω with P.wrong ω, μ ω ≤ P.G * β + P.nT * u := by
  have hG := Witnessed.biUnion hρ univ fun g _ => hgad g
  have hS := Witnessed.biUnion hρ univ fun j _ => (hslot j).2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hG hS
  refine Witnessed.prob_le hμ noise ((hG.or hρ hS).mono subset_rfl (fun ω h => ?_) le_rfl)
  rcases P.sound ω h with ⟨g, hg⟩ | ⟨j, hj⟩
  · exact Or.inl ⟨g, mem_univ _, hg⟩
  · exact Or.inr ⟨j, mem_univ _, hj⟩

/-- **The failure bound of a surface-code computation**, in terms of `factoryBound`: gadgets
witnessed with weight `β` and magic states from level-`r` 15-to-1 factories with three candidates
per slot, injection weight `ε₀` and round weight `δ`. -/
theorem surface_computation_le_factoryBound [Fintype Loc] [Fintype Ω] {p : ℝ} (hp : 0 ≤ p)
    {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (pathLaw path μ) fun _ => p)
    (P : Computation Loc Ω) [DecidablePred P.wrong] {β ε₀ δ : ℝ} {r : ℕ}
    (hgad : ∀ g, Witnessed path (fun _ => p) (P.region g) (P.fails g) β)
    (hslot : ∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀ δ r (P.slotRegion j) (P.slot j)) :
    ∑ ω with P.wrong ω, μ ω ≤ P.G * β + P.nT * factoryBound 15 3 3 ε₀ δ r := by
  refine P.prob_wrong_le (fun _ => hp) hμ noise hgad fun j => ?_
  have h := (hslot j).slotBound (fun _ => hp)
    (fun z h1 h2 => QRM15.three_le_hammingNorm_logicalZ h1 h2)
  rwa [QRM15.card] at h

/-- **The failure bound of a surface-code computation.** Gadgets witnessed with weight `β`,
magic states from level-`r` 15-to-1 factories with three candidates per slot, injection weight
`ε₀` and round weight `δ` (with `32 A D² ≤ 1`, `D = 3 δ + 4 δ³`, `A = 14865`): the computation
fails with probability at most
`G β + nT (ε₀ (4 A ε₀²)^((3^r - 1)/2) + 2 (3 δ + 4 δ³))`. -/
theorem surface_computation_bound [Fintype Loc] [Fintype Ω] {p : ℝ} (hp : 0 ≤ p) {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (pathLaw path μ) fun _ => p)
    (P : Computation Loc Ω) [DecidablePred P.wrong] {β ε₀ δ : ℝ} {r : ℕ} (hε₀ : 0 ≤ ε₀)
    (hδ : 0 ≤ δ) (hD : 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1)
    (hgad : ∀ g, Witnessed path (fun _ => p) (P.region g) (P.fails g) β)
    (hslot : ∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀ δ r (P.slotRegion j) (P.slot j)) :
    ∑ ω with P.wrong ω, μ ω ≤ P.G * β +
      P.nT * (ε₀ * (4 * 14865 * ε₀ ^ 2) ^ ((3 ^ r - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3)) := by
  refine (surface_computation_le_factoryBound hp hμ noise P hgad hslot).trans ?_
  have := factoryBound_le hε₀ hδ hD r
  gcongr

/-! ### Choosing `d` and `r` -/

/-- For `0 < q < 1` and `x > 0` there is `j ≤ max 0 (log x / log q) + 1` with `q^j ≤ x`. -/
theorem exists_pow_le_of_log {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    ∃ j : ℕ, q ^ j ≤ x ∧ (j : ℝ) ≤ max 0 (Real.log x / Real.log q) + 1 := by
  set y := Real.log x / Real.log q with hy
  have hlq : Real.log q < 0 := Real.log_neg hq0 hq1
  refine ⟨⌈y⌉₊, ?_, ?_⟩
  · have hyc : y ≤ ⌈y⌉₊ := Nat.le_ceil y
    have hyq : y * Real.log q = Real.log x := by rw [hy, div_mul_cancel₀ _ hlq.ne]
    have hle : (⌈y⌉₊ : ℝ) * Real.log q ≤ Real.log x := by
      have := mul_le_mul_of_nonpos_right hyc hlq.le
      linarith
    calc q ^ ⌈y⌉₊ = Real.exp (⌈y⌉₊ * Real.log q) := by
          rw [Real.exp_natCast_mul, Real.exp_log hq0]
      _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr hle
      _ = x := Real.exp_log hx
  · rcases le_or_gt y 0 with h0 | h0
    · rw [Nat.ceil_eq_zero.mpr h0]
      have := le_max_left 0 y
      push_cast
      linarith
    · exact (Nat.ceil_lt_add_one h0.le).le.trans (by gcongr; exact le_max_right _ _)

/-- Every `j` lies in a window `2 j + 1 ≤ 3^r ≤ 3 (2 j + 1)`. -/
theorem exists_three_pow (j : ℕ) : ∃ r : ℕ, 2 * j + 1 ≤ 3 ^ r ∧ 3 ^ r ≤ 3 * (2 * j + 1) := by
  refine ⟨Nat.log 3 (2 * j + 1) + 1, (Nat.lt_pow_succ_log_self (by norm_num) _).le, ?_⟩
  rw [pow_succ]
  have := Nat.pow_log_le_self 3 (show 2 * j + 1 ≠ 0 by omega)
  omega

/-- The uniform gadget bound is `c' d³ ρ^d` with `ρ = 2 e Δ √p`. -/
theorem uniformBound_eq (c : ℝ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {p : ℝ} (d : ℕ)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    uniformBound c Δ p d = c / (Real.exp 1 * Δ * (1 - 2 * Real.exp 1 * Δ * Real.sqrt p)) *
      (d : ℝ) ^ 3 * (2 * Real.exp 1 * Δ * Real.sqrt p) ^ d := by
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have h1 : 0 < 1 - 2 * Real.exp 1 * Δ * Real.sqrt p := by linarith
  unfold uniformBound clusterBound
  field_simp

/-- `exists_distance_le_log` with `d ≥ 2` (so that a grown patch of size `d - 1 ≥ 1` exists). -/
theorem exists_distance_le_log_two {c ρ η : ℝ} (hc : 0 ≤ c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη : 0 < η) :
    ∃ d : ℕ, 2 ≤ d ∧ c * (d : ℝ) ^ 3 * ρ ^ d ≤ η ∧
      (d : ℝ) ≤ max 2 (2 / Real.log ρ⁻¹ * Real.log (48 * c / (Real.log ρ⁻¹ ^ 3 * η)) + 1) := by
  set s := Real.log ρ⁻¹ with hs
  have hs0 : 0 < s := Real.log_pos ((one_lt_inv₀ hρ0).mpr hρ1)
  set K := 48 * c / (s ^ 3 * η) with hK
  set x := 2 / s * Real.log K with hx
  refine ⟨max 2 ⌈x⌉₊, le_max_left _ _, ?_, ?_⟩
  · set d := max 2 ⌈x⌉₊
    have hd : x ≤ d := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right _ _)
    have hcube : (d : ℝ) ^ 3 ≤ 48 / s ^ 3 * Real.exp (s * d / 2) := by
      have h := Real.pow_div_factorial_le_exp (x := s * d / 2) (by positivity) 3
      have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hf, div_le_iff₀ (by norm_num)] at h
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [h]
    have hρd : ρ ^ d = Real.exp (-(s * d)) := by
      have hsl : s = -Real.log ρ := by rw [hs, Real.log_inv]
      rw [hsl, show -(-Real.log ρ * d) = d * Real.log ρ by ring, Real.exp_natCast_mul,
        Real.exp_log hρ0]
    have hexp : Real.exp (s * d / 2) * Real.exp (-(s * d)) = Real.exp (-(s * d / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have hmain : c * (d : ℝ) ^ 3 * ρ ^ d ≤ c * (48 / s ^ 3) * Real.exp (-(s * d / 2)) := by
      rw [hρd, ← hexp]
      have := mul_le_mul_of_nonneg_left hcube hc
      have h2 : 0 ≤ Real.exp (-(s * d)) := (Real.exp_pos _).le
      calc c * (d : ℝ) ^ 3 * Real.exp (-(s * d))
          ≤ c * (48 / s ^ 3 * Real.exp (s * d / 2)) * Real.exp (-(s * d)) :=
            mul_le_mul_of_nonneg_right this h2
        _ = _ := by ring
    refine hmain.trans ?_
    rcases hc.eq_or_lt with hc0 | hc0
    · rw [← hc0]; simp [hη.le]
    · have hK0 : 0 < K := by positivity
      have hKe : c * (48 / s ^ 3) = K * η := by
        rw [hK]; field_simp
      rw [hKe]
      have hlog : Real.log K ≤ s * d / 2 := by
        have : Real.log K = s * x / 2 := by rw [hx]; field_simp
        rw [this]
        have := mul_le_mul_of_nonneg_left hd hs0.le
        linarith
      have : K * Real.exp (-(s * d / 2)) ≤ 1 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
          _ ≤ Real.exp (s * d / 2) := Real.exp_le_exp.mpr hlog
          _ = 1 * Real.exp (s * d / 2) := (one_mul _).symm
      calc K * η * Real.exp (-(s * ↑d / 2)) = η * (K * Real.exp (-(s * d / 2))) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left this hη.le
        _ = η := mul_one η
  · push_cast
    refine max_le (le_max_left _ _) ?_
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [Nat.ceil_eq_zero.mpr hx0]
      simp
    · exact le_max_of_le_right (Nat.ceil_lt_add_one hx0.le).le

/-- **The choice of `d` and `r` of `surface_threshold`, as a numerical statement**, with
`d ≥ 2`: for gadget weights `uniformBound c Δ p d` and level-`r` factories with injection weight
`ε₀` and round weight `cR · uniformBound c Δ p d`, `G` gadgets and `nT` slots with `G ≤ cG N`,
`nT ≤ N` give a total weight `≤ ε`. -/
theorem threshold_choice {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c) (hcG : 0 ≤ cG)
    (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀)
    (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 2 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ G nT : ℕ, (G : ℝ) ≤ cG * N → nT ≤ N →
          G * uniformBound c Δ p d +
            nT * factoryBound 15 3 3 ε₀ (cR * uniformBound c Δ p d) r ≤ ε := by
  set ρ := 2 * Real.exp 1 * Δ * Real.sqrt p with hρdef
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hρ0 : 0 < ρ := by have := Real.sqrt_pos.2 hp; positivity
  set s := Real.log ρ⁻¹ with hs
  have hs0 : 0 < s := Real.log_pos ((one_lt_inv₀ hρ0).mpr hr)
  set c' := c / (Real.exp 1 * Δ * (1 - ρ)) with hc'def
  have hc' : 0 ≤ c' := by
    have : 0 < 1 - ρ := by linarith
    positivity
  set M := 2 * (cG + 8 * cR) + 2800 * cR + 1 with hMdef
  have hM : 0 < M := by positivity
  set X := 48 * c' * M / s ^ 3 with hX
  set q := 4 * 14865 * ε₀ ^ 2 with hqdef
  have hq0 : 0 < q := by positivity
  set Lq := Real.log q⁻¹ with hLq
  have hLq0 : 0 < Lq := Real.log_pos ((one_lt_inv₀ hq0).mpr hq)
  have hlq : Real.log q = -Lq := by rw [hLq, Real.log_inv, neg_neg]
  refine ⟨max (2 / s) (6 / Lq),
    max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9), ?_⟩
  intro N ε hN hε hε1
  set Y := (N : ℝ) / ε with hYdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hY : 1 ≤ Y := by rw [hYdef, le_div_iff₀ hε]; linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have ha1 : 2 / s ≤ max (2 / s) (6 / Lq) := le_max_left _ _
  have ha2 : 6 / Lq ≤ max (2 / s) (6 / Lq) := le_max_right _ _
  have hb1 : 2 / s * |Real.log X| + 2 ≤
      max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9) := le_max_left _ _
  have hb2 : 6 * |Real.log (2 * ε₀)| / Lq + 9 ≤
      max (2 / s * |Real.log X| + 2) (6 * |Real.log (2 * ε₀)| / Lq + 9) := le_max_right _ _
  set η := ε / (N * M) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨d, hd1, hdβ, hdlog⟩ := exists_distance_le_log_two hc' hρ0 hr hη
  have hXY : 48 * c' / (Real.log ρ⁻¹ ^ 3 * η) = X * Y := by
    rw [hX, hYdef, hηdef, ← hs]
    field_simp
  have hlogXY : Real.log (X * Y) ≤ |Real.log X| + Real.log Y := by
    rcases eq_or_ne X 0 with h0 | h0
    · rw [h0, zero_mul, Real.log_zero]
      positivity
    · rw [Real.log_mul h0 (by positivity)]
      linarith [le_abs_self (Real.log X)]
  set β := uniformBound c Δ p d with hβdef
  have hβeq : β = c' * (d : ℝ) ^ 3 * ρ ^ d := uniformBound_eq c hΔ d hr
  have hβ : β ≤ η := hβeq ▸ hdβ
  have hβ0 : 0 ≤ β := by rw [hβeq]; positivity
  set x := ε / (2 * N * ε₀) with hxdef
  have hx : 0 < x := by positivity
  obtain ⟨j, hqj, hjlog⟩ := exists_pow_le_of_log hq0 hq hx
  obtain ⟨r, hr1, hr2⟩ := exists_three_pow j
  have hlogx : Real.log x / Real.log q ≤ (Real.log Y + |Real.log (2 * ε₀)|) / Lq := by
    have hxe : x = (2 * ε₀ * Y)⁻¹ := by
      rw [hxdef, hYdef]
      field_simp
    rw [hxe, Real.log_inv, Real.log_mul (by positivity) (by positivity), hlq, neg_div_neg_eq]
    apply div_le_div_of_nonneg_right _ hLq0.le
    linarith [le_abs_self (Real.log (2 * ε₀))]
  have hj : (j : ℝ) ≤ (Real.log Y + |Real.log (2 * ε₀)|) / Lq + 1 := by
    refine hjlog.trans ?_
    gcongr
    exact max_le (by positivity) hlogx
  refine ⟨d, r, hd1, ?_, ?_, ?_⟩
  · rw [hXY] at hdlog
    refine hdlog.trans (max_le ?_ ?_)
    · have : 0 ≤ max (2 / s) (6 / Lq) * Real.log Y := by
        have := le_trans (by positivity : (0 : ℝ) ≤ 2 / s) ha1
        positivity
      linarith [hb1, (by positivity : (0 : ℝ) ≤ 2 / s * |Real.log X|)]
    · have h1 : 2 / s * Real.log (X * Y) ≤ 2 / s * (|Real.log X| + Real.log Y) := by
        gcongr
      have h2 : 2 / s * Real.log Y ≤ max (2 / s) (6 / Lq) * Real.log Y :=
        mul_le_mul_of_nonneg_right ha1 hlogY
      nlinarith
  · have h3 : (3 : ℝ) ^ r ≤ 3 * (2 * j + 1) := by exact_mod_cast hr2
    have h4 : (3 : ℝ) * (2 * j + 1) ≤
        6 / Lq * Real.log Y + (6 * |Real.log (2 * ε₀)| / Lq + 9) := by
      have e : (6 : ℝ) * ((Real.log Y + |Real.log (2 * ε₀)|) / Lq + 1) + 3 =
          6 / Lq * Real.log Y + (6 * |Real.log (2 * ε₀)| / Lq + 9) := by
        ring
      have e2 : (3 : ℝ) * (2 * j + 1) = 6 * j + 3 := by ring
      linarith
    have h5 : 6 / Lq * Real.log Y ≤ max (2 / s) (6 / Lq) * Real.log Y :=
      mul_le_mul_of_nonneg_right ha2 hlogY
    linarith
  · intro G nT hG hT
    set δ := cR * β with hδdef
    have hδ0 : 0 ≤ δ := by positivity
    have hδs : δ ≤ 1 / 2800 := by
      have h1 : δ ≤ cR * η := mul_le_mul_of_nonneg_left hβ hcR
      have h2 : η ≤ 1 / M := by
        rw [hηdef, div_le_div_iff₀ (by positivity) hM, one_mul]
        exact mul_le_mul_of_nonneg_right (hε1.trans hN1) hM.le
      have h3 : cR * (1 / M) ≤ 1 / 2800 := by
        rw [mul_one_div, div_le_div_iff₀ hM (by norm_num)]
        linarith
      calc δ ≤ cR * η := h1
        _ ≤ cR * (1 / M) := mul_le_mul_of_nonneg_left h2 hcR
        _ ≤ 1 / 2800 := h3
    have hD : 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ 3 * δ + 4 * δ ^ 3 := by positivity
      have hsq : δ ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hδ0 hδs 2
        norm_num at this ⊢
        linarith
      have hD4 : 3 * δ + 4 * δ ^ 3 ≤ 4 * δ := by
        have e : δ ^ 3 = δ * δ ^ 2 := by ring
        rw [e]
        linarith [mul_le_mul_of_nonneg_left hsq hδ0]
      have : (3 * δ + 4 * δ ^ 3) ^ 2 ≤ (4 / 2800) ^ 2 := by
        apply pow_le_pow_left₀ h0
        linarith
      calc 32 * 14865 * (3 * δ + 4 * δ ^ 3) ^ 2 ≤ 32 * 14865 * (4 / 2800) ^ 2 := by gcongr
        _ ≤ 1 := by norm_num
    have hD4 : 3 * δ + 4 * δ ^ 3 ≤ 4 * δ := by
      have hsq : δ ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ hδ0 hδs 2
        norm_num at this ⊢
        linarith
      have e : δ ^ 3 = δ * δ ^ 2 := by ring
      rw [e]
      linarith [mul_le_mul_of_nonneg_left hsq hδ0]
    have hfb : factoryBound 15 3 3 ε₀ δ r ≤
        ε₀ * q ^ ((3 ^ r - 1) / 2) + 2 * (3 * δ + 4 * δ ^ 3) := factoryBound_le hε₀.le hδ0 hD r
    have hqJ : q ^ ((3 ^ r - 1) / 2) ≤ q ^ j :=
      pow_le_pow_of_le_one hq0.le hq.le (by omega)
    have hslotb : factoryBound 15 3 3 ε₀ δ r ≤ ε / (2 * N) + 8 * δ := by
      have h1 : ε₀ * q ^ ((3 ^ r - 1) / 2) ≤ ε₀ * x :=
        mul_le_mul_of_nonneg_left (hqJ.trans hqj) hε₀.le
      have h2 : ε₀ * x = ε / (2 * N) := by rw [hxdef]; field_simp
      linarith
    have hu0 : 0 ≤ ε / (2 * N) + 8 * δ := by positivity
    have hGβ : (G : ℝ) * β ≤ cG * N * β := mul_le_mul_of_nonneg_right hG hβ0
    have hTu : (nT : ℝ) * factoryBound 15 3 3 ε₀ δ r ≤ N * (ε / (2 * N) + 8 * δ) := by
      have hT' : (nT : ℝ) ≤ N := by exact_mod_cast hT
      have hfb0 : 0 ≤ factoryBound 15 3 3 ε₀ δ r := factoryBound_nonneg hε₀.le hδ0 r
      calc (nT : ℝ) * factoryBound 15 3 3 ε₀ δ r
          ≤ nT * (ε / (2 * N) + 8 * δ) := mul_le_mul_of_nonneg_left hslotb (by positivity)
        _ ≤ N * (ε / (2 * N) + 8 * δ) := mul_le_mul_of_nonneg_right hT' hu0
    have hfin : cG * N * β + N * (ε / (2 * N) + 8 * δ) ≤ ε := by
      have e1 : (N : ℝ) * (ε / (2 * N)) = ε / 2 := by field_simp
      have e2 : (cG + 8 * cR) * N * η ≤ ε / 2 := by
        rw [hηdef]
        have : (cG + 8 * cR) * N * (ε / (N * M)) = (cG + 8 * cR) / M * ε := by
          field_simp
        rw [this]
        have : (cG + 8 * cR) / M ≤ 1 / 2 := by
          rw [div_le_iff₀ hM]
          linarith
        calc (cG + 8 * cR) / M * ε ≤ 1 / 2 * ε := mul_le_mul_of_nonneg_right this hε.le
          _ = ε / 2 := by ring
      have e3 : (cG + 8 * cR) * N * β ≤ (cG + 8 * cR) * N * η :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      calc cG * N * β + N * (ε / (2 * N) + 8 * δ)
          = (cG + 8 * cR) * N * β + N * (ε / (2 * N)) := by rw [hδdef]; ring
        _ ≤ (cG + 8 * cR) * N * η + ε / 2 := by rw [e1]; linarith
        _ ≤ ε := by linarith
    linarith

open scoped Classical in
/-- **Threshold theorem for surface-code computations (§17.3.5).** Let the gadgets have counting
degree `≤ Δ` and at most `c d³` locations at distance `d`, the physical rate satisfy
`2 e Δ √p < 1`, and the injected magic states have weight `ε₀` with `4 A ε₀² < 1`
(`A = 14865`). Then there are constants `a, b` such that for every `N ≥ 1` and `0 < ε ≤ 1` there
are a distance `d ≤ a log (N / ε) + b` and a number of distillation levels `r` with
`3^r ≤ a log (N / ε) + b` (so `r = O(log log (N / ε))`) such that **every** computation in the
common local stochastic fault model with at most `cG N` Clifford gadgets, each witnessed with
weight `uniformBound c Δ p d`, and at most `N` magic states, each from a level-`r` 15-to-1 factory
whose rounds fail with weight `cR · uniformBound c Δ p d`, gives a wrong answer or aborts with
probability at most `ε`. -/
theorem surface_threshold {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR ε₀ p : ℝ} (hc : 0 ≤ c) (hcG : 0 ≤ cG)
    (hcR : 0 ≤ cR) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀)
    (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ P : Computation Loc Ω, (P.G : ℝ) ≤ cG * N → P.nT ≤ N →
          (∀ g, Witnessed path (fun _ => p) (P.region g) (P.fails g) (uniformBound c Δ p d)) →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀ (cR * uniformBound c Δ p d) r
            (P.slotRegion j) (P.slot j)) →
          ∑ ω with P.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, h⟩ := threshold_choice hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hda, hra, hle⟩ := h N ε hN hε hε1
  refine ⟨d, r, by omega, hda, hra, fun path μ hμ noise P hG hT hgad hslot => ?_⟩
  exact (surface_computation_le_factoryBound hp.le hμ noise P hgad hslot).trans (hle _ _ hG hT)

/-! ### The explicit threshold -/

/-- The explicit threshold rate: `min ((2 e Δ)⁻², (80 e)⁻², 1 / (244 c_inj))`. Below it the
gadgets decay (`2 e Δ √p < 1`), the growth of injected patches converges
(`2 e · 10 · √p ≤ 1/4`) and distillation converges (`4 A (c_inj p)² < 1`). -/
noncomputable def thresholdRate (Δ : ℕ) (cinj : ℝ) : ℝ :=
  min ((2 * Real.exp 1 * Δ) ^ 2)⁻¹ (min ((80 * Real.exp 1) ^ 2)⁻¹ (1 / (244 * cinj)))

theorem thresholdRate_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) {cinj : ℝ} (hcinj : 0 < cinj) :
    0 < thresholdRate Δ cinj := by
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  unfold thresholdRate
  refine lt_min (by positivity) (lt_min (by positivity) (by positivity))

theorem rates_of_lt_thresholdRate {Δ : ℕ} (hΔ : 1 ≤ Δ) {cinj p : ℝ} (hcinj : 0 < cinj)
    (hp : 0 < p) (h : p < thresholdRate Δ cinj) :
    2 * Real.exp 1 * Δ * Real.sqrt p < 1 ∧ 2 * Real.exp 1 * 10 * Real.sqrt p ≤ 1 / 4 ∧
      4 * 14865 * (cinj * p) ^ 2 < 1 := by
  unfold thresholdRate at h
  refine ⟨two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq hΔ hp.le (lt_of_lt_of_le h (min_le_left _ _)),
    ?_, ?_⟩
  · have h40 := two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq (Δ := 40) (by norm_num) hp.le
      (lt_of_lt_of_le h ((min_le_right _ _).trans (min_le_left _ _)) |>.trans_eq (by
        push_cast; ring_nf))
    push_cast at h40
    linarith
  · have h1 : p < 1 / (244 * cinj) :=
      lt_of_lt_of_le h ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : cinj * p < 1 / 244 := by
      rw [lt_div_iff₀ (by positivity)] at h1
      rw [lt_div_iff₀ (by norm_num)]
      linarith
    have h3 : 0 ≤ cinj * p := by positivity
    have : (cinj * p) ^ 2 < (1 / 244) ^ 2 := by
      exact pow_lt_pow_left₀ h2 h3 (by norm_num)
    nlinarith

open scoped Classical in
/-- **The threshold theorem with injected magic states of weight `c_inj p`** (e.g.
`c_inj = N₀ + 3 V (2 e · 10)² / (e · 10)` from `witnessed_injection`): for every rate
`0 < p < thresholdRate Δ c_inj`, computations of `N` gates fail with probability at most `ε`
using `d = O(log (N / ε))` and `3^r = O(log (N / ε))`. -/
theorem surface_threshold_of_lt {Δ : ℕ} (hΔ : 1 ≤ Δ) {c cG cR cinj p : ℝ} (hc : 0 ≤ c)
    (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hcinj : 0 < cinj) (hp : 0 < p)
    (hth : p < thresholdRate Δ cinj) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ P : Computation Loc Ω, (P.G : ℝ) ≤ cG * N → P.nT ≤ N →
          (∀ g, Witnessed path (fun _ => p) (P.region g) (P.fails g) (uniformBound c Δ p d)) →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 (cinj * p) (cR * uniformBound c Δ p d)
            r (P.slotRegion j) (P.slot j)) →
          ∑ ω with P.wrong ω, μ ω ≤ ε := by
  obtain ⟨hr, -, hq⟩ := rates_of_lt_thresholdRate hΔ hcinj hp hth
  exact surface_threshold hΔ hc hcG hcR hp hr (by positivity) hq

/-- **Polylogarithmic overhead.** A level-`r` slot with three candidates per slot consumes
`(3 · 15)^r = 45^r` injected states and fewer than `45^r` rounds; if `3^r ≤ Y` then
`45^r ≤ Y^{log₃ 45}`. With `3^r ≤ a log (N / ε) + b` and gadgets of `c d³` locations,
`d ≤ a log (N / ε) + b`, the total number of locations is `N` times a polynomial in
`log (N / ε)`. -/
theorem factory_overhead (r : ℕ) {Y : ℝ} (hY : (3 : ℝ) ^ r ≤ Y) :
    (45 : ℝ) ^ r ≤ Y ^ (Real.log 45 / Real.log 3) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h45 : (45 : ℝ) ^ r = ((3 : ℝ) ^ r) ^ (Real.log 45 / Real.log 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  rw [h45]
  exact Real.rpow_le_rpow (by positivity) hY (div_nonneg (Real.log_nonneg (by norm_num)) hl3.le)

end Slots

end SurfaceComputation
