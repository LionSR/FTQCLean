/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadTeleport
import FTQCLean.FT.ConstantOverhead

/-!
# Constant-overhead fault tolerance: the noise of teleported logical gates

`FTQCLean.FT.ConstantOverheadTeleport` proves, in Hilbert space, that a logical gate teleported
through an ancilla `(I ⊗ Ū)|Φ̄⟩` onto a CSS block is exact whenever the binary decoders of the
code identify the record error, and that the output block then carries only the error of the
second ancilla block and the fault of the correction. This file supplies the probabilities
(Gottesman `arXiv:1310.2984v3`, Section 7, eqs. (28)–(29)): under local stochastic noise on the
data, on the Bell measurement and on the correction, and ancillas from a factory that fails
completely with probability at most `δ` and otherwise delivers local stochastic errors of rate
`ε`, the record errors are local stochastic with rate `O(p + ε)` up to `2 δ`, every step decodes
except with the Peierls probability, and a whole computation of `N` teleported gates is exact
except with probability `N (2 Peierls + 2 δ)`.

## Laws of random sets

* `mapLaw f μ`: the law of the set `f x` when `x` has law `μ`; `unionLaw w₁ w₂`: the law of the
  union of two independent random sets; `prodW μ ν`: the product weight.
* `isLocalStochastic_unionLaw`: **the union of two independent local stochastic sets is local
  stochastic with the sum of the rates** (`∏ (p₁ + p₂) = ∑_{T ⊆ S} ∏_T p₁ ∏_{S \ T} p₂`).
* `isLocalStochastic_mapLaw_restrict`: the restriction of a local stochastic set to a subset of
  the locations (one block of a two-block ancilla) is local stochastic.
* `mapLaw_prodW_union`, `mapLaw_prodW_fst`, `mapLaw_prodW_snd`, `mapLaw_comp`,
  `mapLaw_prodWeight_two`, `mapLaw_prodWeight_one`: laws of functions of independent pieces, and
  the marginals of a product weight over `Fin N`.

## Factories: local stochastic up to a complete failure

* `IsNearLS w p δ`: the law `w` is dominated by a local stochastic law of rate `p` plus a weight
  of mass at most `δ`. A factory that fails completely (arbitrary output) with probability
  `θ ≤ δ` and otherwise delivers local stochastic errors is `IsNearLS` (`isNearLS_mixture`);
  the probability of any event is at most its bound for local stochastic laws plus `δ`
  (`IsNearLS.sum_le`). `IsNearLS.unionLaw`: independent unions add rates and `δ`s.

## One teleportation step and a computation

* `HalfBad P d Φ`: the set `Φ` contains at least half of a connected cluster of size `≥ d` of the
  adjacency graph of `P`. `HalfBad.of_fail`: a cluster-halving decoder fails on an error
  supported in `Φ` only if `HalfBad P d Φ` (`Decoder.IsClusterHalving` of
  `FTQCLean.FT.Counting.Peierls`). `IsNearLS.sum_halfBad_le`: the Peierls bound plus `δ`.
* `StepNoise ι`: the fault sets of one step: the memory errors `M` of the data, the errors `A` of
  the two ancilla blocks (from the factory), the faults `F` of the Bell measurement and `K` of the
  correction; `stepWeight`: independent laws. `inSet` (`M`, the first ancilla block, `F`) and
  `outSet` (the second ancilla block, `K`) are what a step puts into its own record error and
  into the record error of the next step; `isNearLS_inSet`, `isNearLS_outSet`.
* `recSet ω t`: the support of the record error of step `t`; `isNearLS_recSet`: rate
  `pM + pF + pK + 2 ε` up to `2 δ` — Gottesman's condition (28), with the previous output
  block as the input of the step.
* `prob_badRun_le` (**a computation of `N` teleported gates**): the probability that the
  record set of some step is half-bad for the phase or the bit problem is at most
  `N (Peierls_p + Peierls_b + 2 δ)`.
* `run_eq_of_good` (**exactness on the good event**): on every fault configuration outside that
  event, every choice of Pauli errors and faults supported in the fault sets (adversarial), every
  measurement record, the computation by successive teleportations with the readout decoders is
  `z • P(f) Ū_{N-1} P_{u_{N-1}} ⋯ Ū_0 P_{u_0} χ₀` (`run_eq`): the logical computation is exact.
* `teleported_computation_threshold`: the two together, as one statement;
  `prob_badRun_le_faultWeight`: the hypotheses hold for independent noise and a factory that
  fails completely with probability `θ ≤ δ` (non-vacuity).

## Restrictions

* The decoding of each step uses the final transversal readout only (no syndrome history): the
  memory error between two teleportations is a local stochastic set of rate `pM` (for instance the
  union of `T` rounds of rate `p`, `isLocalStochastic_unionLaw` iterated). The repeated noisy
  syndrome extraction of `FTQCLean.FT.ConstantOverheadCSS`, decoded on the spacetime problem, is
  the alternative for long memory periods; `FTQCLean.FT.ConstantOverheadProtocol` combines it with
  the teleportations.
* The corrections are kept in the Pauli frame (`c = 0`): the controller knows the decoded Bell
  outcomes `u_t`, and the ideal state is `Ū_{N-1} P_{u_{N-1}} ⋯ Ū_0 P_{u_0} χ₀`.
* The steps act on one block; for a register of many blocks see
  `FTQCLean.FT.ConstantOverheadProtocol`.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*, Quantum Inf. Comput.
  14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 6–7 (eqs. (28), (29) and the factory
  error model);
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Definition
  14.1 (local stochastic noise), Section 15.8.1, Chapter 16 (titled only).
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead

namespace ConstantOverheadTeleport

/-! ## Laws of random sets -/

section Laws

variable {L L' X Y : Type*} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
  [Fintype X] [Fintype Y]

/-- The law of the set `f x` when `x` has the law `μ`. -/
noncomputable def mapLaw (f : X → Finset L) (μ : X → ℝ) (Φ : Finset L) : ℝ :=
  ∑ x, if f x = Φ then μ x else 0

/-- The product of two weights: two independent random variables. -/
def prodW (μ : X → ℝ) (ν : Y → ℝ) (z : X × Y) : ℝ := μ z.1 * ν z.2

/-- The law of the union of two independent random sets. -/
noncomputable def unionLaw (w₁ w₂ : Finset L → ℝ) : Finset L → ℝ :=
  mapLaw (fun z : Finset L × Finset L => z.1 ∪ z.2) (prodW w₁ w₂)

/-- The probability of an event of the image is computed on the variable. -/
theorem sum_mapLaw_filter (f : X → Finset L) (μ : X → ℝ) (P : Finset L → Prop)
    [DecidablePred P] : ∑ Φ with P Φ, mapLaw f μ Φ = ∑ x with P (f x), μ x := by
  unfold mapLaw
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]

theorem sum_mapLaw (f : X → Finset L) (μ : X → ℝ) : ∑ Φ, mapLaw f μ Φ = ∑ x, μ x := by
  have h := sum_mapLaw_filter f μ (fun _ => True)
  rwa [filter_true_of_mem fun _ _ => trivial, filter_true_of_mem fun _ _ => trivial] at h

omit [Fintype L] in
theorem mapLaw_nonneg {f : X → Finset L} {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (Φ : Finset L) :
    0 ≤ mapLaw f μ Φ :=
  sum_nonneg fun x _ => by split_ifs; exacts [hμ x, le_rfl]

omit [Fintype L] in
theorem mapLaw_mono {f : X → Finset L} {μ μ' : X → ℝ} (h : ∀ x, μ x ≤ μ' x) (Φ : Finset L) :
    mapLaw f μ Φ ≤ mapLaw f μ' Φ :=
  sum_le_sum fun x _ => by split_ifs; exacts [h x, le_rfl]

omit [Fintype L] in
theorem mapLaw_add (f : X → Finset L) (μ μ' : X → ℝ) :
    mapLaw f (μ + μ') = mapLaw f μ + mapLaw f μ' := by
  funext Φ
  simp only [mapLaw, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

omit [Fintype X] [Fintype Y] in
theorem prodW_nonneg {μ : X → ℝ} {ν : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (z : X × Y) : 0 ≤ prodW μ ν z := mul_nonneg (hμ z.1) (hν z.2)

theorem sum_prodW (μ : X → ℝ) (ν : Y → ℝ) : ∑ z, prodW μ ν z = (∑ x, μ x) * ∑ y, ν y := by
  rw [Fintype.sum_prod_type, sum_mul_sum]
  rfl

/-- The probability of an event of the union is computed on the two sets. -/
theorem sum_unionLaw_filter (w₁ w₂ : Finset L → ℝ) (P : Finset L → Prop) [DecidablePred P] :
    ∑ Φ with P Φ, unionLaw w₁ w₂ Φ = ∑ A, ∑ B, if P (A ∪ B) then w₁ A * w₂ B else 0 := by
  rw [unionLaw, sum_mapLaw_filter, sum_filter, Fintype.sum_prod_type]
  rfl

theorem sum_unionLaw (w₁ w₂ : Finset L → ℝ) :
    ∑ Φ, unionLaw w₁ w₂ Φ = (∑ A, w₁ A) * ∑ B, w₂ B := by
  rw [unionLaw, sum_mapLaw, sum_prodW]

theorem unionLaw_nonneg {w₁ w₂ : Finset L → ℝ} (h₁ : ∀ A, 0 ≤ w₁ A) (h₂ : ∀ B, 0 ≤ w₂ B)
    (Φ : Finset L) : 0 ≤ unionLaw w₁ w₂ Φ :=
  mapLaw_nonneg (prodW_nonneg h₁ h₂) Φ

/-- **The union of two independent local stochastic sets is local stochastic, with the sum of
the rates.** All of `S` is covered by `A ∪ B` only if some `T ⊆ S` lies in `A` and `S \ T` in `B`,
and `∑_{T ⊆ S} ∏_T p₁ ∏_{S \ T} p₂ = ∏_S (p₁ + p₂)`. -/
theorem isLocalStochastic_unionLaw {w₁ w₂ : Finset L → ℝ} {p₁ p₂ : L → ℝ}
    (h₁ : IsLocalStochastic w₁ p₁) (h₂ : IsLocalStochastic w₂ p₂) :
    IsLocalStochastic (unionLaw w₁ w₂) (fun l => p₁ l + p₂ l) where
  nonneg := unionLaw_nonneg h₁.nonneg h₂.nonneg
  sum_eq_one := by rw [sum_unionLaw, h₁.sum_eq_one, h₂.sum_eq_one, one_mul]
  sum_superset_le S := by
    rw [sum_unionLaw_filter w₁ w₂ (S ⊆ ·)]
    have hterm : ∀ A B, (if S ⊆ A ∪ B then w₁ A * w₂ B else 0) ≤
        ∑ T ∈ S.powerset, if T ⊆ A ∧ S \ T ⊆ B then w₁ A * w₂ B else 0 := by
      intro A B
      have h0 := mul_nonneg (h₁.nonneg A) (h₂.nonneg B)
      have hnn : ∀ T ∈ S.powerset, 0 ≤ (if T ⊆ A ∧ S \ T ⊆ B then w₁ A * w₂ B else 0) :=
        fun T _ => by split_ifs; exacts [h0, le_rfl]
      split_ifs with hS
      · have hc : S ∩ A ⊆ A ∧ S \ (S ∩ A) ⊆ B := by
          refine ⟨inter_subset_right, fun x hx => ?_⟩
          obtain ⟨hxS, hxA⟩ := mem_sdiff.1 hx
          rcases mem_union.1 (hS hxS) with h | h
          · exact absurd (mem_inter.2 ⟨hxS, h⟩) hxA
          · exact h
        refine le_trans (le_of_eq ?_) (single_le_sum hnn (mem_powerset.2 (inter_subset_left
          (s₁ := S) (s₂ := A))))
        simp only [hc, and_self, ↓reduceIte]
      · exact sum_nonneg hnn
    calc ∑ A, ∑ B, (if S ⊆ A ∪ B then w₁ A * w₂ B else 0)
        ≤ ∑ A, ∑ B, ∑ T ∈ S.powerset, (if T ⊆ A ∧ S \ T ⊆ B then w₁ A * w₂ B else 0) :=
          sum_le_sum fun A _ => sum_le_sum fun B _ => hterm A B
      _ = ∑ T ∈ S.powerset, (∑ A with T ⊆ A, w₁ A) * ∑ B with S \ T ⊆ B, w₂ B := by
          refine (sum_congr rfl fun A _ => sum_comm).trans ?_
          rw [sum_comm]
          refine sum_congr rfl fun T _ => ?_
          rw [sum_filter, sum_filter, sum_mul_sum]
          refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
          by_cases hA : T ⊆ A <;> by_cases hB : S \ T ⊆ B <;> simp [hA, hB]
      _ ≤ ∑ T ∈ S.powerset, (∏ l ∈ T, p₁ l) * ∏ l ∈ S \ T, p₂ l :=
          sum_le_sum fun T _ => mul_le_mul (h₁.sum_superset_le T) (h₂.sum_superset_le _)
            (sum_nonneg fun B _ => h₂.nonneg B) (prod_nonneg fun l _ => h₁.rate_nonneg l)
      _ = ∏ l ∈ S, (p₁ l + p₂ l) := (prod_add p₁ p₂ S).symm

/-- The law of the union of two functions of independent variables is the union law of their
laws. -/
theorem mapLaw_prodW_union (f : X → Finset L) (g : Y → Finset L) (μ : X → ℝ) (ν : Y → ℝ) :
    mapLaw (fun z : X × Y => f z.1 ∪ g z.2) (prodW μ ν) =
      unionLaw (mapLaw f μ) (mapLaw g ν) := by
  funext Φ
  have hprod : ∀ A B : Finset L, mapLaw f μ A * mapLaw g ν B = ∑ z : X × Y,
      (if f z.1 = A then μ z.1 else 0) * (if g z.2 = B then ν z.2 else 0) := by
    intro A B
    rw [mapLaw, mapLaw, sum_mul_sum, Fintype.sum_prod_type]
  have hk : ∀ z : X × Y, ∑ w : Finset L × Finset L, (if w.1 ∪ w.2 = Φ then
      (if f z.1 = w.1 then μ z.1 else 0) * (if g z.2 = w.2 then ν z.2 else 0) else 0) =
      if f z.1 ∪ g z.2 = Φ then prodW μ ν z else 0 := by
    intro z
    rw [Fintype.sum_eq_single (f z.1, g z.2)]
    · simp [prodW]
    · intro w hw
      by_cases h1 : f z.1 = w.1
      · by_cases h2 : g z.2 = w.2
        · exact absurd (Prod.ext h1.symm h2.symm) hw
        · simp [h2]
      · simp [h1]
  calc mapLaw (fun z : X × Y => f z.1 ∪ g z.2) (prodW μ ν) Φ
      = ∑ z : X × Y, if f z.1 ∪ g z.2 = Φ then prodW μ ν z else 0 := rfl
    _ = ∑ z : X × Y, ∑ w : Finset L × Finset L, (if w.1 ∪ w.2 = Φ then
          (if f z.1 = w.1 then μ z.1 else 0) * (if g z.2 = w.2 then ν z.2 else 0) else 0) :=
        sum_congr rfl fun z _ => (hk z).symm
    _ = ∑ w : Finset L × Finset L, ∑ z : X × Y, (if w.1 ∪ w.2 = Φ then
          (if f z.1 = w.1 then μ z.1 else 0) * (if g z.2 = w.2 then ν z.2 else 0) else 0) :=
        sum_comm
    _ = unionLaw (mapLaw f μ) (mapLaw g ν) Φ := by
        change _ = ∑ w : Finset L × Finset L,
          if w.1 ∪ w.2 = Φ then prodW (mapLaw f μ) (mapLaw g ν) w else 0
        refine sum_congr rfl fun w _ => ?_
        split_ifs
        · rw [prodW, hprod]
        · simp

omit [Fintype L] in
/-- The law of a function of the first of two independent variables. -/
theorem mapLaw_prodW_fst (f : X → Finset L) (μ : X → ℝ) {ν : Y → ℝ} (hν : ∑ y, ν y = 1) :
    mapLaw (fun z : X × Y => f z.1) (prodW μ ν) = mapLaw f μ := by
  funext Φ
  unfold mapLaw prodW
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · simp only [← mul_sum, hν, mul_one]
  · simp

omit [Fintype L] in
/-- The law of a function of the second of two independent variables. -/
theorem mapLaw_prodW_snd (g : Y → Finset L) {μ : X → ℝ} (ν : Y → ℝ) (hμ : ∑ x, μ x = 1) :
    mapLaw (fun z : X × Y => g z.2) (prodW μ ν) = mapLaw g ν := by
  funext Φ
  unfold mapLaw prodW
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split_ifs
  · simp only [← sum_mul, hμ, one_mul]
  · simp

/-- The law of the identity. -/
theorem mapLaw_id (w : Finset L → ℝ) : mapLaw id w = w := by
  funext Φ
  unfold mapLaw
  rw [Fintype.sum_eq_single Φ (fun A hA => by simp [hA])]
  simp

omit [Fintype L'] in
/-- Laws compose. -/
theorem mapLaw_comp (f : X → Finset L) (g : Finset L → Finset L') (μ : X → ℝ) :
    mapLaw g (mapLaw f μ) = mapLaw (g ∘ f) μ := by
  funext Φ
  unfold mapLaw
  have hk : ∀ x, ∑ A : Finset L, (if g A = Φ then (if f x = A then μ x else 0) else 0) =
      if g (f x) = Φ then μ x else 0 := by
    intro x
    rw [Fintype.sum_eq_single (f x) (fun A hA => by simp [Ne.symm hA])]
    simp
  calc ∑ A : Finset L, (if g A = Φ then ∑ x, (if f x = A then μ x else 0) else 0)
      = ∑ A : Finset L, ∑ x, (if g A = Φ then (if f x = A then μ x else 0) else 0) := by
        refine sum_congr rfl fun A _ => ?_
        split_ifs <;> simp
    _ = ∑ x, ∑ A : Finset L, (if g A = Φ then (if f x = A then μ x else 0) else 0) := sum_comm
    _ = ∑ x, (if (g ∘ f) x = Φ then μ x else 0) := sum_congr rfl fun x _ => hk x

/-- The restriction of a set of locations of `L` to the locations `e l'`, `l' : L'`. -/
def restrict (e : L' → L) (Φ : Finset L) : Finset L' := univ.filter fun l' => e l' ∈ Φ

omit [Fintype L] [DecidableEq L'] in
theorem mem_restrict {e : L' → L} {Φ : Finset L} {l' : L'} : l' ∈ restrict e Φ ↔ e l' ∈ Φ := by
  simp [restrict]

omit [Fintype L] [DecidableEq L'] in
theorem subset_restrict_iff {e : L' → L} {S : Finset L'} {Φ : Finset L} :
    S ⊆ restrict e Φ ↔ S.image e ⊆ Φ := by
  constructor
  · intro h l hl
    obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
    exact (mem_filter.1 (h hl')).2
  · intro h l' hl'
    exact mem_filter.2 ⟨mem_univ _, h (mem_image_of_mem e hl')⟩

/-- **Restriction preserves local stochasticity** (one block of a two-block ancilla). -/
theorem isLocalStochastic_mapLaw_restrict {w : Finset L → ℝ} {p : L → ℝ}
    (h : IsLocalStochastic w p) {e : L' → L} (he : Function.Injective e) :
    IsLocalStochastic (mapLaw (restrict e) w) (fun l' => p (e l')) where
  nonneg := mapLaw_nonneg h.nonneg
  sum_eq_one := by rw [sum_mapLaw, h.sum_eq_one]
  sum_superset_le S := by
    rw [sum_mapLaw_filter]
    calc ∑ Φ with S ⊆ restrict e Φ, w Φ = ∑ Φ with S.image e ⊆ Φ, w Φ := by
          refine sum_congr ?_ fun _ _ => rfl
          ext Φ
          simp only [mem_filter, mem_univ, true_and, subset_restrict_iff]
      _ ≤ ∏ l ∈ S.image e, p l := h.sum_superset_le _
      _ = ∏ l' ∈ S, p (e l') := prod_image fun _ _ _ _ h => he h

/-! ### Products over the steps of a computation -/

/-- The product weight of `N` independent copies of a variable of law `ν`. -/
def prodWeight {N : ℕ} (ν : X → ℝ) (ω : Fin N → X) : ℝ := ∏ t, ν (ω t)

omit [Fintype X] in
theorem prodWeight_nonneg {N : ℕ} {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) (ω : Fin N → X) :
    0 ≤ prodWeight ν ω :=
  prod_nonneg fun t _ => hν (ω t)

/-- The sum of a function of two distinct coordinates against a product weight. -/
theorem sum_prodWeight_two {N : ℕ} {ν : X → ℝ} (hν : ∑ x, ν x = 1)
    {i j : Fin N} (hij : i ≠ j) (F : X → X → ℝ) :
    ∑ ω : Fin N → X, F (ω i) (ω j) * prodWeight ν ω = ∑ a, ∑ b, F a b * (ν a * ν b) := by
  classical
  have hab : ∀ a b, ∑ ω : Fin N → X, (if ω i = a ∧ ω j = b then 1 else 0) * prodWeight ν ω =
      ν a * ν b := by
    intro a b
    set g : Fin N → X → ℝ := fun t x => ν x * (if t = i then (if x = a then 1 else 0) else 1) *
      (if t = j then (if x = b then 1 else 0) else 1)
    have h1 : ∀ ω : Fin N → X, (if ω i = a ∧ ω j = b then 1 else 0) * prodWeight ν ω =
        ∏ t, g t (ω t) := by
      intro ω
      simp only [g, prodWeight, prod_mul_distrib]
      rw [prod_ite_eq' univ i, prod_ite_eq' univ j]
      simp only [mem_univ, ite_true]
      by_cases ha : ω i = a <;> by_cases hb : ω j = b <;> simp [ha, hb, mul_comm]
    have h2 : ∀ t, ∑ x, g t x = if t = i then ν a else if t = j then ν b else 1 := by
      intro t
      by_cases hti : t = i
      · subst hti
        simp [g, hij]
      · by_cases htj : t = j
        · subst htj
          simp [g, hti]
        · simp [g, hti, htj, hν]
    rw [sum_congr rfl fun ω _ => h1 ω, ← Fintype.prod_sum, prod_congr rfl fun t _ => h2 t]
    have h3 : ∀ t : Fin N, (if t = i then ν a else if t = j then ν b else 1) =
        (if t = i then ν a else 1) * (if t = j then ν b else 1) := by
      intro t
      by_cases hti : t = i
      · subst hti
        simp [hij]
      · simp [hti]
    rw [prod_congr rfl fun t _ => h3 t, prod_mul_distrib, prod_ite_eq' univ i, prod_ite_eq' univ j]
    simp
  calc ∑ ω : Fin N → X, F (ω i) (ω j) * prodWeight ν ω
      = ∑ ω : Fin N → X, ∑ a, ∑ b,
          F a b * ((if ω i = a ∧ ω j = b then 1 else 0) * prodWeight ν ω) := by
        refine sum_congr rfl fun ω _ => ?_
        rw [Fintype.sum_eq_single (ω i) (fun a ha => sum_eq_zero fun b _ => by
          simp [Ne.symm ha]), Fintype.sum_eq_single (ω j) (fun b hb => by simp [Ne.symm hb])]
        simp
    _ = ∑ a, ∑ b, F a b * ∑ ω : Fin N → X,
          (if ω i = a ∧ ω j = b then 1 else 0) * prodWeight ν ω := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
    _ = ∑ a, ∑ b, F a b * (ν a * ν b) := by simp_rw [hab]

/-- The sum of a function of one coordinate against a product weight. -/
theorem sum_prodWeight_one {N : ℕ} {ν : X → ℝ} (hν : ∑ x, ν x = 1)
    (i : Fin N) (F : X → ℝ) :
    ∑ ω : Fin N → X, F (ω i) * prodWeight ν ω = ∑ a, F a * ν a := by
  classical
  have ha : ∀ a, ∑ ω : Fin N → X, (if ω i = a then 1 else 0) * prodWeight ν ω = ν a := by
    intro a
    set g : Fin N → X → ℝ := fun t x => ν x * (if t = i then (if x = a then 1 else 0) else 1)
    have h1 : ∀ ω : Fin N → X, (if ω i = a then 1 else 0) * prodWeight ν ω =
        ∏ t, g t (ω t) := by
      intro ω
      simp only [g, prodWeight, prod_mul_distrib]
      rw [prod_ite_eq' univ i]
      simp only [mem_univ, ite_true]
      by_cases h : ω i = a <;> simp [h, mul_comm]
    have h2 : ∀ t, ∑ x, g t x = if t = i then ν a else 1 := by
      intro t
      by_cases hti : t = i <;> simp [g, hti, hν]
    rw [sum_congr rfl fun ω _ => h1 ω, ← Fintype.prod_sum, prod_congr rfl fun t _ => h2 t,
      prod_ite_eq' univ i]
    simp
  calc ∑ ω : Fin N → X, F (ω i) * prodWeight ν ω
      = ∑ ω : Fin N → X, ∑ a, F a * ((if ω i = a then 1 else 0) * prodWeight ν ω) := by
        refine sum_congr rfl fun ω _ => ?_
        rw [Fintype.sum_eq_single (ω i) (fun a ha => by simp [Ne.symm ha])]
        simp
    _ = ∑ a, F a * ∑ ω : Fin N → X, (if ω i = a then 1 else 0) * prodWeight ν ω := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
    _ = ∑ a, F a * ν a := by simp_rw [ha]

/-- **The law of a set built from two distinct steps** of a product over the steps: the union
law of the laws of the two pieces. -/
theorem mapLaw_prodWeight_two {N : ℕ} {ν : X → ℝ} (hν : ∑ x, ν x = 1)
    {i j : Fin N} (hij : i ≠ j) (f g : X → Finset L) :
    mapLaw (fun ω : Fin N → X => f (ω i) ∪ g (ω j)) (prodWeight ν) =
      unionLaw (mapLaw f ν) (mapLaw g ν) := by
  rw [← mapLaw_prodW_union]
  funext Φ
  unfold mapLaw
  have h := sum_prodWeight_two hν hij (fun a b => if f a ∪ g b = Φ then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [h, Fintype.sum_prod_type]
  rfl

omit [Fintype L] in
/-- The law of a set built from one step of a product over the steps. -/
theorem mapLaw_prodWeight_one {N : ℕ} {ν : X → ℝ} (hν : ∑ x, ν x = 1)
    (i : Fin N) (f : X → Finset L) :
    mapLaw (fun ω : Fin N → X => f (ω i)) (prodWeight ν) = mapLaw f ν := by
  funext Φ
  unfold mapLaw
  have h := sum_prodWeight_one hν i (fun a => if f a = Φ then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  exact h

end Laws

/-! ## Factories: local stochastic up to a complete failure -/

section NearLS

variable {L L' : Type*} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']

/-- **A law that is local stochastic up to a small weight**: `w` is a probability distribution
dominated by a local stochastic law of rates `p` plus a weight of total mass at most `δ`. This
is the output of an ancilla factory in Gottesman's scheme (`arXiv:1310.2984v3`, Section 7: "a
small probability of complete failure of the ancilla, plus local stochastic noise"). -/
structure IsNearLS (w : Finset L → ℝ) (p : L → ℝ) (δ : ℝ) : Prop where
  nonneg : ∀ Φ, 0 ≤ w Φ
  sum_eq_one : ∑ Φ, w Φ = 1
  dom : ∃ v d : Finset L → ℝ, IsLocalStochastic v p ∧ (∀ Φ, 0 ≤ d Φ) ∧ ∑ Φ, d Φ ≤ δ ∧
    ∀ Φ, w Φ ≤ v Φ + d Φ

/-- A local stochastic law is `IsNearLS` for every `δ ≥ 0`. -/
theorem isNearLS_of_isLocalStochastic {w : Finset L → ℝ} {p : L → ℝ}
    (h : IsLocalStochastic w p) {δ : ℝ} (hδ : 0 ≤ δ) : IsNearLS w p δ :=
  ⟨h.nonneg, h.sum_eq_one, w, 0, h, fun _ => le_rfl, by simpa using hδ, fun Φ => by simp⟩

/-- **A factory that fails completely with probability `θ ≤ δ`** (its output `u` is then
arbitrary) and otherwise delivers local stochastic errors `v` has an `IsNearLS` output law. -/
theorem isNearLS_mixture {v u : Finset L → ℝ} {p : L → ℝ} {θ δ : ℝ}
    (hv : IsLocalStochastic v p) (hu0 : ∀ Φ, 0 ≤ u Φ) (hu1 : ∑ Φ, u Φ = 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hθ : θ ≤ δ) : IsNearLS (fun Φ => (1 - θ) * v Φ + θ * u Φ) p δ where
  nonneg Φ := add_nonneg (mul_nonneg (by linarith) (hv.nonneg Φ)) (mul_nonneg hθ0 (hu0 Φ))
  sum_eq_one := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hv.sum_eq_one, hu1]; ring
  dom := ⟨v, fun Φ => θ * u Φ, hv, fun Φ => mul_nonneg hθ0 (hu0 Φ),
    by rw [← mul_sum, hu1, mul_one]; exact hθ, fun Φ => by
      have := hv.nonneg Φ
      nlinarith⟩

namespace IsNearLS

variable {w : Finset L → ℝ} {p : L → ℝ} {δ : ℝ}

/-- The probability of any event is at most its bound for local stochastic laws plus `δ`. -/
theorem sum_le (h : IsNearLS w p δ) (E : Finset L → Prop) [DecidablePred E] {b : ℝ}
    (hb : ∀ v, IsLocalStochastic v p → ∑ Φ with E Φ, v Φ ≤ b) : ∑ Φ with E Φ, w Φ ≤ b + δ := by
  obtain ⟨v, d, hv, hd0, hd, hwd⟩ := h.dom
  calc ∑ Φ with E Φ, w Φ ≤ ∑ Φ with E Φ, (v Φ + d Φ) := sum_le_sum fun Φ _ => hwd Φ
    _ = ∑ Φ with E Φ, v Φ + ∑ Φ with E Φ, d Φ := sum_add_distrib
    _ ≤ b + ∑ Φ, d Φ := add_le_add (hb v hv)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ => hd0 Φ)
    _ ≤ b + δ := by linarith

/-- Rates and `δ` may be increased. -/
theorem mono (h : IsNearLS w p δ) {q : L → ℝ} (hpq : ∀ l, p l ≤ q l) {δ' : ℝ} (hδ : δ ≤ δ') :
    IsNearLS w q δ' := by
  obtain ⟨v, d, hv, hd0, hd, hwd⟩ := h.dom
  exact ⟨h.nonneg, h.sum_eq_one, v, d, hv.mono hpq, hd0, hd.trans hδ, hwd⟩

theorem delta_nonneg (h : IsNearLS w p δ) : 0 ≤ δ := by
  obtain ⟨v, d, -, hd0, hd, -⟩ := h.dom
  exact (sum_nonneg fun Φ _ => hd0 Φ).trans hd

/-- The image of an `IsNearLS` law under a map preserving local stochasticity. -/
theorem map {f : Finset L → Finset L'} {q : L' → ℝ}
    (hf : ∀ v, IsLocalStochastic v p → IsLocalStochastic (mapLaw f v) q)
    (h : IsNearLS w p δ) : IsNearLS (mapLaw f w) q δ := by
  obtain ⟨v, d, hv, hd0, hd, hwd⟩ := h.dom
  refine ⟨mapLaw_nonneg h.nonneg, by rw [sum_mapLaw, h.sum_eq_one], mapLaw f v,
    mapLaw f d, hf v hv, mapLaw_nonneg hd0, by rwa [sum_mapLaw], fun Φ => ?_⟩
  have := mapLaw_mono (f := f) (μ := w) (μ' := v + d) (fun Φ => hwd Φ) Φ
  rwa [mapLaw_add] at this

end IsNearLS

theorem unionLaw_le {w₁ w₁' w₂ w₂' : Finset L → ℝ} (h₁ : ∀ A, 0 ≤ w₁ A)
    (h₁' : ∀ A, w₁ A ≤ w₁' A) (h₂ : ∀ B, 0 ≤ w₂ B) (h₂' : ∀ B, w₂ B ≤ w₂' B) (Φ : Finset L) :
    unionLaw w₁ w₂ Φ ≤ unionLaw w₁' w₂' Φ :=
  mapLaw_mono (fun z : Finset L × Finset L =>
    mul_le_mul (h₁' z.1) (h₂' z.2) (h₂ z.2) ((h₁ z.1).trans (h₁' z.1))) Φ

theorem unionLaw_add_left (f g h : Finset L → ℝ) :
    unionLaw (f + g) h = unionLaw f h + unionLaw g h := by
  rw [unionLaw, unionLaw, unionLaw, ← mapLaw_add]
  congr 1
  funext z
  simp [prodW, add_mul]

theorem unionLaw_add_right (f g h : Finset L → ℝ) :
    unionLaw f (g + h) = unionLaw f g + unionLaw f h := by
  rw [unionLaw, unionLaw, unionLaw, ← mapLaw_add]
  congr 1
  funext z
  simp [prodW, mul_add]

/-- **Independent unions of `IsNearLS` laws** add the rates and the `δ`s. -/
theorem IsNearLS.union {w₁ w₂ : Finset L → ℝ} {p₁ p₂ : L → ℝ} {δ₁ δ₂ : ℝ}
    (h₁ : IsNearLS w₁ p₁ δ₁) (h₂ : IsNearLS w₂ p₂ δ₂) :
    IsNearLS (unionLaw w₁ w₂) (fun l => p₁ l + p₂ l) (δ₁ + δ₂) := by
  obtain ⟨v₁, d₁, hv₁, hd₁0, hd₁, hw₁⟩ := h₁.dom
  obtain ⟨v₂, d₂, hv₂, hd₂0, hd₂, hw₂⟩ := h₂.dom
  refine ⟨unionLaw_nonneg h₁.nonneg h₂.nonneg, by rw [sum_unionLaw, h₁.sum_eq_one,
    h₂.sum_eq_one, one_mul], unionLaw v₁ v₂, unionLaw v₁ d₂ + unionLaw d₁ w₂,
    isLocalStochastic_unionLaw hv₁ hv₂,
    fun Φ => add_nonneg (unionLaw_nonneg hv₁.nonneg hd₂0 Φ) (unionLaw_nonneg hd₁0 h₂.nonneg Φ),
    ?_, fun Φ => ?_⟩
  · simp only [Pi.add_apply, sum_add_distrib, sum_unionLaw, hv₁.sum_eq_one, h₂.sum_eq_one,
      one_mul, mul_one]
    linarith
  · calc unionLaw w₁ w₂ Φ ≤ unionLaw (v₁ + d₁) w₂ Φ :=
          unionLaw_le h₁.nonneg hw₁ h₂.nonneg (fun _ => le_rfl) Φ
      _ = unionLaw v₁ w₂ Φ + unionLaw d₁ w₂ Φ := by rw [unionLaw_add_left]; rfl
      _ ≤ unionLaw v₁ (v₂ + d₂) Φ + unionLaw d₁ w₂ Φ :=
          add_le_add_left (unionLaw_le hv₁.nonneg (fun _ => le_rfl) h₂.nonneg hw₂ Φ) _
      _ = unionLaw v₁ v₂ Φ + (unionLaw v₁ d₂ + unionLaw d₁ w₂) Φ := by
          rw [unionLaw_add_right, Pi.add_apply, Pi.add_apply]
          ring

end NearLS

/-! ## Decoding failure as a half-bad set -/

section HalfBad

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]

/-- The set `Φ` covers at least half of a connected cluster of size at least `d` of the
adjacency graph of `P`: the event of the Peierls argument. -/
def HalfBad (P : DistProblem Con Obs ι) (d : ℕ) (Φ : Finset ι) : Prop :=
  ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card

/-- The half-bad sets. -/
noncomputable def halfBadSet (P : DistProblem Con Obs ι) (d : ℕ) : Finset (Finset ι) := by
  classical exact univ.filter (HalfBad P d)

theorem mem_halfBadSet {P : DistProblem Con Obs ι} {d : ℕ} {Φ : Finset ι} :
    Φ ∈ halfBadSet P d ↔ HalfBad P d Φ := by
  classical
  simp [halfBadSet]

/-- Half-badness is monotone. -/
theorem HalfBad.mono {P : DistProblem Con Obs ι} {d : ℕ} {Φ Ψ : Finset ι} (h : HalfBad P d Φ)
    (hΦ : Φ ⊆ Ψ) : HalfBad P d Ψ := by
  obtain ⟨C, hdC, hconn, hC⟩ := h
  exact ⟨C, hdC, hconn, hC.trans (Nat.mul_le_mul_left 2 (card_le_card
    (inter_subset_inter_left hΦ)))⟩

/-- **A cluster-halving decoder fails only on half-bad sets**: if it fails logically on an error
supported in `Φ`, then `Φ` is half-bad (Gottesman `1310.2984v3`, Theorem 3). -/
theorem halfBad_of_fail {P : DistProblem Con Obs ι} {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {d : ℕ} (hd : P.DistGE d) {e : ι → F2} {Φ : Finset ι}
    (he : F2.support e ⊆ Φ) (hfail : P.L *ᵥ (e + dec.decode (P.H *ᵥ e)) ≠ 0) :
    HalfBad P d Φ := by
  obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hd hfail
  exact HalfBad.mono ⟨C, hdC, hconn, hhalf⟩ he

/-- **The Peierls bound** for half-bad sets under local stochastic noise. -/
theorem sum_halfBadSet_le (P : DistProblem Con Obs ι) {Δ d : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset ι → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : peierlsRatio Δ p < 1) :
    ∑ Φ ∈ halfBadSet P d, w Φ ≤ peierlsBlockFail (Fintype.card ι) Δ d p := by
  classical
  have hb := P.adjGraph.prob_exists_halfFaulty_connected_le hΔ hΔ1 hd1 h hr
  refine le_trans (le_of_eq ?_) hb
  refine sum_congr ?_ fun _ _ => rfl
  ext Φ
  simp [mem_halfBadSet, HalfBad]

end HalfBad

/-! ## One teleportation step -/

section Step

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fault sets of one teleportation step: `((M, A), (F, K))` with `M` the memory errors of the
data block since the previous step, `A` the errors of the two ancilla blocks delivered by the
factory, `F` the faulty locations of the transversal Bell measurement and `K` those of the
correction. -/
abbrev StepNoise (ι : Type*) := (Finset ι × Finset (Fin 2 × ι)) × (Finset ι × Finset ι)

/-- Independent laws of the four fault sets of a step. -/
def stepWeight (wM : Finset ι → ℝ) (wA : Finset (Fin 2 × ι) → ℝ) (wF wK : Finset ι → ℝ) :
    StepNoise ι → ℝ :=
  prodW (prodW wM wA) (prodW wF wK)

/-- The qubit `i` of the ancilla block `b`. -/
def blk (b : Fin 2) (i : ι) : Fin 2 × ι := (b, i)

omit [Fintype ι] [DecidableEq ι] in
theorem blk_injective (b : Fin 2) : Function.Injective (blk (ι := ι) b) :=
  fun _ _ h => (Prod.mk.inj h).2

/-- What a step puts into its own record error: its memory errors, the errors of the first
ancilla block and the faults of the Bell measurement. -/
def inSet (ω : StepNoise ι) : Finset ι := (ω.1.1 ∪ restrict (blk 0) ω.1.2) ∪ ω.2.1

/-- What a step leaves on its output block: the errors of the second ancilla block and the faults
of the correction. -/
def outSet (ω : StepNoise ι) : Finset ι := restrict (blk 1) ω.1.2 ∪ ω.2.2

variable {wM : Finset ι → ℝ} {wA : Finset (Fin 2 × ι) → ℝ} {wF wK : Finset ι → ℝ}
  {pM pF pK ε δ : ℝ}

theorem sum_stepWeight (hM : IsLocalStochastic wM (fun _ => pM)) (hA : IsNearLS wA (fun _ => ε) δ)
    (hF : IsLocalStochastic wF (fun _ => pF)) (hK : IsLocalStochastic wK (fun _ => pK)) :
    ∑ ω, stepWeight wM wA wF wK ω = 1 := by
  rw [stepWeight, sum_prodW, sum_prodW, sum_prodW, hM.sum_eq_one, hA.sum_eq_one, hF.sum_eq_one,
    hK.sum_eq_one]
  norm_num

theorem stepWeight_nonneg (hM : IsLocalStochastic wM (fun _ => pM))
    (hA : IsNearLS wA (fun _ => ε) δ) (hF : IsLocalStochastic wF (fun _ => pF))
    (hK : IsLocalStochastic wK (fun _ => pK)) (ω : StepNoise ι) :
    0 ≤ stepWeight wM wA wF wK ω :=
  prodW_nonneg (prodW_nonneg hM.nonneg hA.nonneg) (prodW_nonneg hF.nonneg hK.nonneg) ω

/-- One block of the factory output is `IsNearLS` with the same rate. -/
theorem isNearLS_restrict (hA : IsNearLS wA (fun _ => ε) δ) (b : Fin 2) :
    IsNearLS (mapLaw (restrict (blk b)) wA) (fun _ => ε) δ :=
  hA.map fun _ hv => isLocalStochastic_mapLaw_restrict hv (blk_injective b)

/-- **The input part of a record error** is `IsNearLS` with rate `pM + ε + pF`. -/
theorem isNearLS_inSet (hM : IsLocalStochastic wM (fun _ => pM))
    (hA : IsNearLS wA (fun _ => ε) δ) (hF : IsLocalStochastic wF (fun _ => pF))
    (hK : IsLocalStochastic wK (fun _ => pK)) :
    IsNearLS (mapLaw inSet (stepWeight wM wA wF wK)) (fun _ => pM + ε + pF) δ := by
  have e1 : mapLaw inSet (stepWeight wM wA wF wK) =
      unionLaw (mapLaw (fun z : Finset ι × Finset (Fin 2 × ι) => z.1 ∪ restrict (blk 0) z.2)
        (prodW wM wA)) (mapLaw (fun z : Finset ι × Finset ι => z.1) (prodW wF wK)) :=
    mapLaw_prodW_union (fun z : Finset ι × Finset (Fin 2 × ι) => z.1 ∪ restrict (blk 0) z.2)
      (fun z : Finset ι × Finset ι => z.1) _ _
  have e2 : mapLaw (fun z : Finset ι × Finset (Fin 2 × ι) => z.1 ∪ restrict (blk 0) z.2)
      (prodW wM wA) = unionLaw (mapLaw id wM) (mapLaw (restrict (blk 0)) wA) :=
    mapLaw_prodW_union id (restrict (blk 0)) wM wA
  have e3 : mapLaw (fun z : Finset ι × Finset ι => z.1) (prodW wF wK) = mapLaw id wF :=
    mapLaw_prodW_fst id wF hK.sum_eq_one
  rw [e1, e2, e3, mapLaw_id, mapLaw_id]
  have h := ((isNearLS_of_isLocalStochastic hM le_rfl).union (isNearLS_restrict hA 0)).union
    (isNearLS_of_isLocalStochastic hF le_rfl)
  exact h.mono (fun _ => le_rfl) (by linarith)

/-- **The output block of a step** is `IsNearLS` with rate `ε + pK`. -/
theorem isNearLS_outSet (hM : IsLocalStochastic wM (fun _ => pM))
    (hA : IsNearLS wA (fun _ => ε) δ) (hF : IsLocalStochastic wF (fun _ => pF))
    (hK : IsLocalStochastic wK (fun _ => pK)) :
    IsNearLS (mapLaw outSet (stepWeight wM wA wF wK)) (fun _ => ε + pK) δ := by
  have e1 : mapLaw outSet (stepWeight wM wA wF wK) =
      unionLaw (mapLaw (fun z : Finset ι × Finset (Fin 2 × ι) => restrict (blk 1) z.2)
        (prodW wM wA)) (mapLaw (fun z : Finset ι × Finset ι => z.2) (prodW wF wK)) :=
    mapLaw_prodW_union (fun z : Finset ι × Finset (Fin 2 × ι) => restrict (blk 1) z.2)
      (fun z : Finset ι × Finset ι => z.2) _ _
  have e2 : mapLaw (fun z : Finset ι × Finset (Fin 2 × ι) => restrict (blk 1) z.2)
      (prodW wM wA) = mapLaw (restrict (blk 1)) wA :=
    mapLaw_prodW_snd (restrict (blk 1)) wA hM.sum_eq_one
  have e3 : mapLaw (fun z : Finset ι × Finset ι => z.2) (prodW wF wK) = mapLaw id wK :=
    mapLaw_prodW_snd id wK hF.sum_eq_one
  rw [e1, e2, e3, mapLaw_id]
  have h := (isNearLS_restrict hA 1).union (isNearLS_of_isLocalStochastic hK le_rfl)
  exact h.mono (fun _ => le_rfl) (by linarith)

end Step

/-! ## A computation of `N` teleported gates -/

section Chain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The support of the record error of step `t`**: the output block of step `t - 1` (none for
the first step) and the input part of step `t`. -/
def recSet {N : ℕ} (ω : Fin N → StepNoise ι) (t : Fin N) : Finset ι :=
  (if ht : 0 < (t : ℕ) then outSet (ω ⟨t - 1, by omega⟩) else ∅) ∪ inSet (ω t)

variable {wM : Finset ι → ℝ} {wA : Finset (Fin 2 × ι) → ℝ} {wF wK : Finset ι → ℝ}
  {pM pF pK ε δ : ℝ}

/-- **The record errors of a computation are `IsNearLS`** with rate `pM + pF + pK + 2 ε` up to
`2 δ`: the record error of step `t` comes from two independent steps, the output of the previous
one and the input of this one (Gottesman `1310.2984v3`, eq. (28)). -/
theorem isNearLS_recSet (hM : IsLocalStochastic wM (fun _ => pM))
    (hA : IsNearLS wA (fun _ => ε) δ) (hF : IsLocalStochastic wF (fun _ => pF))
    (hK : IsLocalStochastic wK (fun _ => pK)) (hε : 0 ≤ ε) (hpK : 0 ≤ pK) {N : ℕ} (t : Fin N) :
    IsNearLS (mapLaw (fun ω => recSet ω t) (prodWeight (stepWeight wM wA wF wK)))
      (fun _ => pM + pF + pK + 2 * ε) (2 * δ) := by
  have hν := sum_stepWeight hM hA hF hK
  have hδ := hA.delta_nonneg
  by_cases ht : 0 < (t : ℕ)
  · have hij : (⟨t - 1, by omega⟩ : Fin N) ≠ t := by
      intro h
      have := congrArg Fin.val h
      simp only at this
      omega
    have e : (fun ω : Fin N → StepNoise ι => recSet ω t) =
        fun ω => outSet (ω ⟨t - 1, by omega⟩) ∪ inSet (ω t) := by
      funext ω
      simp [recSet, ht]
    rw [e, mapLaw_prodWeight_two hν hij outSet inSet]
    exact ((isNearLS_outSet hM hA hF hK).union (isNearLS_inSet hM hA hF hK)).mono
      (fun _ => by linarith) (by linarith)
  · have e : (fun ω : Fin N → StepNoise ι => recSet ω t) = fun ω => inSet (ω t) := by
      funext ω
      simp [recSet, ht]
    rw [e, mapLaw_prodWeight_one hν t inSet]
    exact (isNearLS_inSet hM hA hF hK).mono (fun _ => by linarith) (by linarith)

variable {Con₁ Obs₁ Con₂ Obs₂ : Type*} [Fintype Con₁] [Fintype Obs₁] [Fintype Con₂]
  [Fintype Obs₂]

/-- **The bad event of a computation**: the record set of some step is half-bad for the phase
problem or for the bit problem. -/
def BadRun (Pp : DistProblem Con₁ Obs₁ ι) (Pb : DistProblem Con₂ Obs₂ ι) (d : ℕ) {N : ℕ}
    (ω : Fin N → StepNoise ι) : Prop :=
  ∃ t ∈ (univ : Finset (Fin N)), recSet ω t ∈ halfBadSet Pp d ∨ recSet ω t ∈ halfBadSet Pb d

noncomputable instance (Pp : DistProblem Con₁ Obs₁ ι) (Pb : DistProblem Con₂ Obs₂ ι) (d N : ℕ) :
    DecidablePred (BadRun Pp Pb d (N := N)) :=
  fun ω => by unfold BadRun; infer_instance

/-- **A computation of `N` teleported gates fails rarely** (Gottesman `1310.2984v3`, Section 7).
Under local stochastic memory noise of rate `pM`, Bell-measurement faults of rate `pF`,
correction faults of rate `pK`, and ancillas from a factory delivering local stochastic errors
of rate `ε` except with probability `δ`, all independent, the probability that the record set of
some step is half-bad for the phase or the bit problem is at most
`N (Peierls_p + Peierls_b + 2 δ)`, the Peierls bounds at the rate `r = pM + pF + pK + 2 ε`. -/
theorem prob_badRun_le (Pp : DistProblem Con₁ Obs₁ ι) (Pb : DistProblem Con₂ Obs₂ ι)
    {Δp Δb d : ℕ} (hΔp : ∀ v, (Pp.adjGraph.neighborFinset v).card ≤ Δp)
    (hΔb : ∀ v, (Pb.adjGraph.neighborFinset v).card ≤ Δb) (hΔp1 : 1 ≤ Δp) (hΔb1 : 1 ≤ Δb)
    (hd1 : 1 ≤ d) (hM : IsLocalStochastic wM (fun _ => pM)) (hA : IsNearLS wA (fun _ => ε) δ)
    (hF : IsLocalStochastic wF (fun _ => pF)) (hK : IsLocalStochastic wK (fun _ => pK))
    (hε : 0 ≤ ε) (hpK : 0 ≤ pK)
    (hrp : peierlsRatio Δp (pM + pF + pK + 2 * ε) < 1)
    (hrb : peierlsRatio Δb (pM + pF + pK + 2 * ε) < 1) (N : ℕ) :
    ∑ ω : Fin N → StepNoise ι with BadRun Pp Pb d ω, prodWeight (stepWeight wM wA wF wK) ω ≤
      N * (peierlsBlockFail (Fintype.card ι) Δp d (pM + pF + pK + 2 * ε) +
        peierlsBlockFail (Fintype.card ι) Δb d (pM + pF + pK + 2 * ε) + 2 * δ) := by
  set r := pM + pF + pK + 2 * ε
  have hμ : ∀ ω : Fin N → StepNoise ι, 0 ≤ prodWeight (stepWeight wM wA wF wK) ω :=
    prodWeight_nonneg (stepWeight_nonneg hM hA hF hK)
  have hstep : ∀ t : Fin N, ∑ ω with (recSet ω t ∈ halfBadSet Pp d ∨
      recSet ω t ∈ halfBadSet Pb d), prodWeight (stepWeight wM wA wF wK) ω ≤
      peierlsBlockFail (Fintype.card ι) Δp d r + peierlsBlockFail (Fintype.card ι) Δb d r +
        2 * δ := by
    intro t
    rw [← sum_mapLaw_filter (fun ω => recSet ω t) _
      (fun Φ => Φ ∈ halfBadSet Pp d ∨ Φ ∈ halfBadSet Pb d)]
    refine (isNearLS_recSet hM hA hF hK hε hpK t).sum_le _ fun v hv => ?_
    calc ∑ Φ with (Φ ∈ halfBadSet Pp d ∨ Φ ∈ halfBadSet Pb d), v Φ
        = ∑ Φ ∈ halfBadSet Pp d ∪ halfBadSet Pb d, v Φ := by
          refine sum_congr ?_ fun _ _ => rfl
          ext Φ
          simp
      _ ≤ ∑ Φ ∈ halfBadSet Pp d, v Φ + ∑ Φ ∈ halfBadSet Pb d, v Φ := by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun Φ _ => hv.nonneg Φ)
      _ ≤ _ := add_le_add (sum_halfBadSet_le Pp hΔp hΔp1 hd1 hv hrp)
          (sum_halfBadSet_le Pb hΔb hΔb1 hd1 hv hrb)
  calc ∑ ω : Fin N → StepNoise ι with BadRun Pp Pb d ω, prodWeight (stepWeight wM wA wF wK) ω
      ≤ ∑ t : Fin N, ∑ ω with (recSet ω t ∈ halfBadSet Pp d ∨ recSet ω t ∈ halfBadSet Pb d),
          prodWeight (stepWeight wM wA wF wK) ω := by
        unfold BadRun
        exact sum_filter_exists_le univ _ _ hμ
    _ ≤ ∑ _t : Fin N, (peierlsBlockFail (Fintype.card ι) Δp d r +
          peierlsBlockFail (Fintype.card ι) Δb d r + 2 * δ) := sum_le_sum fun t _ => hstep t
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Exactness on the good event -/

/-- **A choice of Pauli errors and faults of a step supported in its fault sets**: the memory
error on `M`, the ancilla errors on the two blocks of `A`, the faults of the Bell measurement on
`F` (on the qubits of `F` the faults are arbitrary), the fault of the correction on `K`. The
choice is otherwise arbitrary (adversarial). -/
structure Supported (ω : StepNoise ι) (s : Step ι) : Prop where
  mem : ∀ i ∉ ω.1.1, s.mem.x i = 0 ∧ s.mem.z i = 0
  anc₁ : ∀ i, (0, i) ∉ ω.1.2 → Symp.x s.a₁ i = 0 ∧ Symp.z s.a₁ i = 0
  anc₂ : ∀ i, (1, i) ∉ ω.1.2 → Symp.x s.a₂ i = 0 ∧ Symp.z s.a₂ i = 0
  bell : ∀ i ∉ ω.2.1, s.G.x (1, i) = 0 ∧ s.G.z (0, i) = 0 ∧ s.Mz.x (1, i) = 0 ∧ s.Mx.z (0, i) = 0
  corr : ∀ i ∉ ω.2.2, s.Cf.x (2, i) = 0 ∧ s.Cf.z (2, i) = 0

omit [DecidableEq ι] in
theorem recErr_x_apply (e a₁ : Symp ι F2) (G Mx Mz : Pauli (Fin 3 × ι)) (i : ι) :
    Symp.x (recErr e a₁ G Mx Mz) i = Symp.x e i + Symp.x a₁ i + (G.x (1, i) + Mz.x (1, i)) := by
  simp [recErr, bellRecord, blkSymp]

omit [DecidableEq ι] in
theorem recErr_z_apply (e a₁ : Symp ι F2) (G Mx Mz : Pauli (Fin 3 × ι)) (i : ι) :
    Symp.z (recErr e a₁ G Mx Mz) i = Symp.z e i + Symp.z a₁ i + (G.z (0, i) + Mx.z (0, i)) := by
  simp [recErr, bellRecord, blkSymp]

/-- The record error of step `t` of a computation, with the error of the previous output block
as part of the data error. -/
def stepRecErr (steps : ℕ → Step ι) (t : ℕ) : Symp ι F2 :=
  recErr ((steps t).mem.toSymp + frameIn steps t) (steps t).a₁ (steps t).G (steps t).Mx
    (steps t).Mz

/-- **The record error of a step vanishes outside its record set** when the errors and faults of
the step and of the previous one are supported in their fault sets and the corrections are kept
in the Pauli frame. -/
theorem stepRecErr_eq_zero {steps : ℕ → Step ι} (hc : ∀ t, (steps t).c = 0) {N : ℕ}
    {ω : Fin N → StepNoise ι} (hsup : ∀ t : Fin N, Supported (ω t) (steps t)) (t : Fin N)
    {i : ι} (hi : i ∉ recSet ω t) :
    Symp.x (stepRecErr steps t) i = 0 ∧ Symp.z (stepRecErr steps t) i = 0 := by
  have hin : i ∉ inSet (ω t) := fun h => hi (mem_union_right _ h)
  simp only [inSet, mem_union, not_or] at hin
  obtain ⟨⟨hM, hA⟩, hF⟩ := hin
  replace hA : ((0 : Fin 2), i) ∉ (ω t).1.2 := fun h => hA (mem_restrict.2 h)
  have hfr : Symp.x (frameIn steps t) i = 0 ∧ Symp.z (frameIn steps t) i = 0 := by
    rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
    · rw [h0]
      simp [frameIn]
    · have hout : i ∉ outSet (ω ⟨t - 1, by omega⟩) := fun h =>
        hi (mem_union_left _ (by simp only [hpos, ↓reduceDIte]; exact h))
      simp only [outSet, mem_union, not_or] at hout
      have hs := hsup ⟨t - 1, by omega⟩
      have hk : (t : ℕ) = (t - 1) + 1 := by omega
      have h2 := hs.anc₂ i fun h => hout.1 (mem_restrict.2 h)
      have hK := hs.corr i hout.2
      rw [hk]
      simp only [frameIn, Step.outErr, hc, blkSymp, map_add, Pi.add_apply, Symp.x_mk,
        Symp.z_mk, add_zero]
      exact ⟨by rw [hK.1, h2.1, add_zero], by rw [hK.2, h2.2, add_zero]⟩
  have hm := (hsup t).mem i hM
  have ha := (hsup t).anc₁ i hA
  have hb := (hsup t).bell i hF
  refine ⟨?_, ?_⟩
  · rw [stepRecErr, recErr_x_apply, map_add, Pi.add_apply, GenPauli.x_toSymp, hm.1, hfr.1,
      ha.1, hb.1, hb.2.2.1]
    simp
  · rw [stepRecErr, recErr_z_apply, map_add, Pi.add_apply, GenPauli.z_toSymp, hm.2, hfr.2,
      ha.2, hb.2.1, hb.2.2.2]
    simp

/-- **Exactness on the good event** (Gottesman `1310.2984v3`, Sections 6–7). Let `C` be a CSS
code with checks `Hp ⊆ C_X`, `Hb ⊆ C_Z`, decoded by cluster-halving decoders of its phase and bit
problems of distance at least `d`. On every fault configuration `ω` of `N` steps outside the bad
event (`¬ BadRun`), for every choice of Pauli errors and faults supported in the fault sets, every
measurement record, readout estimates, corrections kept in the Pauli frame, and gates `Ū_t`
mapping the code space into itself, the data block after the `N` teleportations is
`z • P(f) Ū_{N-1} P_{u_{N-1}} ⋯ Ū_0 P_{u_0} χ₀`: the logical computation is exact. -/
theorem run_eq_of_good (C : CSSCode ι) {Cp Cb : Type*} [Fintype Cp] [Fintype Cb]
    {Hp : Matrix Cp ι F2} {Hb : Matrix Cb ι F2} (hHp : ∀ j, Hp j ∈ C.C_X)
    (hHb : ∀ j, Hb j ∈ C.C_Z) {decP : Decoder (C.zDistProblem Hp)}
    {decB : Decoder (C.xDistProblem Hb)} (hdecP : decP.IsClusterHalving)
    (hdecB : decB.IsClusterHalving) {d : ℕ} (hdp : (C.zDistProblem Hp).DistGE d)
    (hdb : (C.xDistProblem Hb).DistGE d) {N : ℕ} {ω : Fin N → StepNoise ι}
    (hgood : ¬ BadRun (C.zDistProblem Hp) (C.xDistProblem Hb) d ω) {steps : ℕ → Step ι}
    (hsup : ∀ t : Fin N, Supported (ω t) (steps t)) (hc : ∀ t, (steps t).c = 0)
    (hest : ∀ t, (steps t).est = readoutEst C decP decB (steps t).mx (steps t).mz)
    (hU : ∀ t, ∀ χ ∈ C.toStabCode.codeSpace, (steps t).U *ᵥ χ ∈ C.toStabCode.codeSpace)
    (hF : ∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf)
    {χ₀ : (ι → F2) → ℂ} (hχ₀ : χ₀ ∈ C.toStabCode.codeSpace) :
    ∃ z : ℂ, (z ≠ 0 → ideal steps χ₀ N ∈ C.toStabCode.codeSpace) ∧
      run C.toStabCode steps χ₀ N =
        z • (Pauli.toMatrix (GenPauli.ofSymp (frameIn steps N)) *ᵥ ideal steps χ₀ N) := by
  refine run_eq C.toStabCode steps hχ₀ hU hF N fun t ht => ?_
  have hgp : recSet ω ⟨t, ht⟩ ∉ halfBadSet (C.zDistProblem Hp) d :=
    fun h => hgood ⟨⟨t, ht⟩, mem_univ _, Or.inl h⟩
  have hgb : recSet ω ⟨t, ht⟩ ∉ halfBadSet (C.xDistProblem Hb) d :=
    fun h => hgood ⟨⟨t, ht⟩, mem_univ _, Or.inr h⟩
  have hzero := fun i hi => stepRecErr_eq_zero hc hsup ⟨t, ht⟩ (i := i) hi
  set e := stepRecErr steps t with he
  have hsx : F2.support (Symp.x e) ⊆ recSet ω ⟨t, ht⟩ := by
    intro i hi
    by_contra hni
    exact F2.mem_support.1 hi (hzero i hni).1
  have hsz : F2.support (Symp.z e) ⊆ recSet ω ⟨t, ht⟩ := by
    intro i hi
    by_contra hni
    exact F2.mem_support.1 hi (hzero i hni).2
  have hP : (C.zDistProblem Hp).L *ᵥ (Symp.z e + decP.decode ((C.zDistProblem Hp).H *ᵥ
      Symp.z e)) = 0 := by
    by_contra hfail
    exact hgp (mem_halfBadSet.2 (halfBad_of_fail hdecP hdp hsz hfail))
  have hB : (C.xDistProblem Hb).L *ᵥ (Symp.x e + decB.decode ((C.xDistProblem Hb).H *ᵥ
      Symp.x e)) = 0 := by
    by_contra hfail
    exact hgb (mem_halfBadSet.2 (halfBad_of_fail hdecB hdb hsx hfail))
  intro hρ
  have h := readoutEst_residual C hHp hHb decP decB e (steps t).mx (steps t).mz hP hB hρ
  rwa [add_add_add_comm, F2.vec_add_self, zero_add, ← hest t] at h

/-- **Teleported logical gates on a CSS LDPC block** (Gottesman `1310.2984v3`, Sections 6–7;
the factory error model of Section 7). Let `C` be a CSS code with checks `Hp ⊆ C_X`, `Hb ⊆ C_Z`
whose phase and bit problems have adjacency degrees at most `Δp`, `Δb` and distance at least
`d ≥ 1`, decoded by cluster-halving decoders. Let the memory errors, the Bell-measurement faults
and the correction faults be independent local stochastic sets of rates `pM`, `pF`, `pK`, and the
ancillas come from a factory whose output errors are local stochastic of rate `ε` except with
probability `δ`, independently at every step, with `r = pM + pF + pK + 2 ε` below the Peierls
thresholds. Then a computation of `N` teleported gates has a bad event of probability at most
`N (Peierls_p(r) + Peierls_b(r) + 2 δ)` outside of which, for every adversarial choice of the
Pauli errors and faults within the fault sets and every record, the computation is exact
(`run_eq_of_good`). -/
theorem teleported_computation_threshold (C : CSSCode ι) {Cp Cb : Type*} [Fintype Cp]
    [Fintype Cb] {Hp : Matrix Cp ι F2} {Hb : Matrix Cb ι F2} (hHp : ∀ j, Hp j ∈ C.C_X)
    (hHb : ∀ j, Hb j ∈ C.C_Z) {decP : Decoder (C.zDistProblem Hp)}
    {decB : Decoder (C.xDistProblem Hb)} (hdecP : decP.IsClusterHalving)
    (hdecB : decB.IsClusterHalving) {Δp Δb d : ℕ}
    (hΔp : ∀ v, ((C.zDistProblem Hp).adjGraph.neighborFinset v).card ≤ Δp)
    (hΔb : ∀ v, ((C.xDistProblem Hb).adjGraph.neighborFinset v).card ≤ Δb) (hΔp1 : 1 ≤ Δp)
    (hΔb1 : 1 ≤ Δb) (hd1 : 1 ≤ d) (hdp : (C.zDistProblem Hp).DistGE d)
    (hdb : (C.xDistProblem Hb).DistGE d) (hM : IsLocalStochastic wM (fun _ => pM))
    (hA : IsNearLS wA (fun _ => ε) δ) (hF : IsLocalStochastic wF (fun _ => pF))
    (hK : IsLocalStochastic wK (fun _ => pK)) (hε : 0 ≤ ε) (hpK : 0 ≤ pK)
    (hrp : peierlsRatio Δp (pM + pF + pK + 2 * ε) < 1)
    (hrb : peierlsRatio Δb (pM + pF + pK + 2 * ε) < 1) (N : ℕ) :
    ∑ ω : Fin N → StepNoise ι with BadRun (C.zDistProblem Hp) (C.xDistProblem Hb) d ω,
        prodWeight (stepWeight wM wA wF wK) ω ≤
      N * (peierlsBlockFail (Fintype.card ι) Δp d (pM + pF + pK + 2 * ε) +
        peierlsBlockFail (Fintype.card ι) Δb d (pM + pF + pK + 2 * ε) + 2 * δ) ∧
    ∀ ω : Fin N → StepNoise ι, ¬ BadRun (C.zDistProblem Hp) (C.xDistProblem Hb) d ω →
      ∀ steps : ℕ → Step ι, (∀ t : Fin N, Supported (ω t) (steps t)) →
        (∀ t, (steps t).c = 0) →
        (∀ t, (steps t).est = readoutEst C decP decB (steps t).mx (steps t).mz) →
        (∀ t, ∀ χ ∈ C.toStabCode.codeSpace, (steps t).U *ᵥ χ ∈ C.toStabCode.codeSpace) →
        (∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf) →
        ∀ χ₀ ∈ C.toStabCode.codeSpace, ∃ z : ℂ,
          run C.toStabCode steps χ₀ N =
            z • (Pauli.toMatrix (GenPauli.ofSymp (frameIn steps N)) *ᵥ ideal steps χ₀ N) := by
  refine ⟨prob_badRun_le _ _ hΔp hΔb hΔp1 hΔb1 hd1 hM hA hF hK hε hpK hrp hrb N,
    fun _ hgood _ hsup hc hest hU hFs χ₀ hχ₀ => ?_⟩
  obtain ⟨z, -, h⟩ := run_eq_of_good C hHp hHb hdecP hdecB hdp hdb hgood hsup hc hest hU hFs hχ₀
  exact ⟨z, h⟩

/-- **Non-vacuity: independent noise and a mixture factory.** Independent faults of rates
`pM`, `pF`, `pK` on the memory, the Bell measurement and the correction, and a factory that fails
completely with probability `θ ≤ δ` (arbitrary output `u`) and otherwise delivers independent
errors of rate `ε` on its two blocks, satisfy the hypotheses of `prob_badRun_le`. -/
theorem prob_badRun_le_faultWeight (Pp : DistProblem Con₁ Obs₁ ι) (Pb : DistProblem Con₂ Obs₂ ι)
    {Δp Δb d : ℕ} (hΔp : ∀ v, (Pp.adjGraph.neighborFinset v).card ≤ Δp)
    (hΔb : ∀ v, (Pb.adjGraph.neighborFinset v).card ≤ Δb) (hΔp1 : 1 ≤ Δp) (hΔb1 : 1 ≤ Δb)
    (hd1 : 1 ≤ d) (hpM : 0 ≤ pM) (hpM1 : pM ≤ 1) (hpF : 0 ≤ pF) (hpF1 : pF ≤ 1) (hpK : 0 ≤ pK)
    (hpK1 : pK ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : θ ≤ δ) {u : Finset (Fin 2 × ι) → ℝ} (hu0 : ∀ Φ, 0 ≤ u Φ) (hu1 : ∑ Φ, u Φ = 1)
    (hrp : peierlsRatio Δp (pM + pF + pK + 2 * ε) < 1)
    (hrb : peierlsRatio Δb (pM + pF + pK + 2 * ε) < 1) (N : ℕ) :
    ∑ ω : Fin N → StepNoise ι with BadRun Pp Pb d ω,
        prodWeight (stepWeight (faultWeight fun _ => pM)
          (fun Φ => (1 - θ) * faultWeight (fun _ => ε) Φ + θ * u Φ)
          (faultWeight fun _ => pF) (faultWeight fun _ => pK)) ω ≤
      N * (peierlsBlockFail (Fintype.card ι) Δp d (pM + pF + pK + 2 * ε) +
        peierlsBlockFail (Fintype.card ι) Δb d (pM + pF + pK + 2 * ε) + 2 * δ) :=
  prob_badRun_le Pp Pb hΔp hΔb hΔp1 hΔb1 hd1
    (isLocalStochastic_faultWeight (fun _ => hpM) fun _ => hpM1)
    (isNearLS_mixture (isLocalStochastic_faultWeight (fun _ => hε) fun _ => hε1) hu0 hu1 hθ0
      hθ1 hθ)
    (isLocalStochastic_faultWeight (fun _ => hpF) fun _ => hpF1)
    (isLocalStochastic_faultWeight (fun _ => hpK) fun _ => hpK1) hε hpK hrp hrb N

end Chain

end ConstantOverheadTeleport
