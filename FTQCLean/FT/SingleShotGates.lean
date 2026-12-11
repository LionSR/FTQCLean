/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotMemory

/-!
# Single-shot decoding with gates between rounds

Between two rounds of noisy syndrome measurement a logical circuit may act on the code blocks.
For transversal gates such as a layer of transversal CNOTs between blocks, the circuit maps an
`X` error `u` to `L u` for a linear map `L` that preserves the stabilizer space `S`. In this file
the map `L t` acts at the start of round `t`, before the fresh errors of the round. The decoder is
unchanged: each round is decoded once from its noisy syndrome.

The map `L t` is **local**: the output `(L t u) x` depends only on the inputs `nbr t x`, with at
most `a` inputs per output and at most `b` outputs per input. A local map transports local
stochastic laws: if `u` is local stochastic with parameter `ρ ≤ σ^b` (`σ ≤ 1`), then `L u` is local
stochastic with parameter `a σ` (`sum_map_ne_zero_le`). For a layer of transversal CNOTs,
`a = b = 2` and the parameter becomes `2 √ρ`.

The residual after a successful round is local stochastic with a parameter `ρ` that depends only
on the syndrome-error rate (`SingleShotPerc.single_shot_rounds`). Hence the parameters do not
compound over rounds: the gate changes the effective error of the next round from `ρ` to `a σ`,
and the residual after that round is again `ρ`.

## Main statements

* `SingleShotPerc.sum_map_ne_zero_le`: local maps transport local stochastic laws.
* `SingleShotPerc.physG_add_residG_mem`: the physical residual tracks the representative through
  the gates.
* `SingleShotPerc.single_shot_rounds_gates`: single-shot decoding over `T` rounds with gates.
* `SingleShotPerc.single_shot_memory_gates`: the probability that the total error ends outside
  `S` after `T` rounds with gates and a final perfect round is at most `T + 1` times the failure
  probability of one round.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 and Section 1 (single-shot decoding between
the gates of a computation).
-/

open Finset Matrix Relation SingleShot

namespace SingleShotPerc

variable {κ Q ι : Type*}

/-! ### Local maps transport local stochastic laws -/

section Transport

variable [Fintype Q] [DecidableEq Q]

/-- A choice of one input `g x ∈ nbr x` for each output `x ∈ A` hits at least `|A| / b` inputs,
when every input lies in at most `b` of the sets `nbr x`. -/
theorem card_le_mul_card_image_pi {nbr : Q → Finset Q} {b : ℕ}
    (hb : ∀ y, #(univ.filter fun x => y ∈ nbr x) ≤ b) (A : Finset Q)
    (g : ∀ x ∈ A, Q) (hg : ∀ x hx, g x hx ∈ nbr x) :
    #A ≤ b * #(A.attach.image fun x => g x.val x.property) := by
  rw [← card_attach (s := A)]
  refine card_le_mul_card_image _ _ fun y _ => ?_
  calc #(A.attach.filter fun x => g x.val x.property = y)
      ≤ #(univ.filter fun x => y ∈ nbr x) := by
        refine card_le_card_of_injOn Subtype.val (by
          intro x hx
          have h := (mem_filter.1 hx).2
          simp only [Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
          rw [← h]
          exact hg _ _) Subtype.val_injective.injOn
    _ ≤ b := hb y

/-- **Local maps transport local stochastic laws.** Let `v Φ` be a random vector whose support
contains a given set `A` with probability at most `ρ^{|A|}`, and let `f` be a map whose output at
`x` depends only on the inputs `nbr x`, with `|nbr x| ≤ a` and every input in at most `b` of these
sets. If `ρ ≤ σ^b` with `0 ≤ σ ≤ 1`, the support of `f (v Φ)` contains `A` with probability at most
`(a σ)^{|A|}`. -/
theorem sum_map_ne_zero_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ Φ, 0 ≤ w Φ)
    (v : Ω → Q → F2) {ρ σ : ℝ} (hρ0 : 0 ≤ ρ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {a b : ℕ}
    (hρσ : ρ ≤ σ ^ b) (hv : ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, v Φ x ≠ 0, w Φ ≤ ρ ^ #A)
    (f : (Q → F2) → Q → F2) (nbr : Q → Finset Q)
    (hloc : ∀ u x, (∀ y ∈ nbr x, u y = 0) → f u x = 0)
    (ha : ∀ x, #(nbr x) ≤ a) (hb : ∀ y, #(univ.filter fun x => y ∈ nbr x) ≤ b)
    (A : Finset Q) :
    ∑ Φ with ∀ x ∈ A, f (v Φ) x ≠ 0, w Φ ≤ ((a : ℝ) * σ) ^ #A := by
  classical
  set img : (∀ x ∈ A, Q) → Finset Q := fun g => A.attach.image fun x => g x.val x.property
  have hcover : ∀ Φ, (∀ x ∈ A, f (v Φ) x ≠ 0) → ∃ g ∈ A.pi nbr, ∀ y ∈ img g, v Φ y ≠ 0 := by
    intro Φ hΦ
    have hex : ∀ x ∈ A, ∃ y ∈ nbr x, v Φ y ≠ 0 := fun x hx => by
      by_contra hcon
      push Not at hcon
      exact hΦ x hx (hloc _ x hcon)
    choose g hg1 hg2 using hex
    refine ⟨g, mem_pi.2 hg1, fun y hy => ?_⟩
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact hg2 x.val x.property
  have hone : ∀ g ∈ A.pi nbr, ∑ Φ with ∀ y ∈ img g, v Φ y ≠ 0, w Φ ≤ σ ^ #A := by
    intro g hg
    have hcard := card_le_mul_card_image_pi hb A g (mem_pi.1 hg)
    calc _ ≤ ρ ^ #(img g) := hv _
      _ ≤ (σ ^ b) ^ #(img g) := pow_le_pow_left₀ hρ0 hρσ _
      _ = σ ^ (b * #(img g)) := (pow_mul σ b _).symm
      _ ≤ σ ^ #A := pow_le_pow_of_le_one hσ0 hσ1 hcard
  have hpi : (#(A.pi nbr) : ℝ) ≤ (a : ℝ) ^ #A := by
    rw [card_pi]
    exact_mod_cast prod_le_pow_card A (fun x => #(nbr x)) a fun x _ => ha x
  calc ∑ Φ with ∀ x ∈ A, f (v Φ) x ≠ 0, w Φ
      ≤ ∑ g ∈ A.pi nbr, ∑ Φ with ∀ y ∈ img g, v Φ y ≠ 0, w Φ := by
        refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw Φ).trans
          (sum_exists_le hw (A.pi nbr) fun g Φ => ∀ y ∈ img g, v Φ y ≠ 0)
        obtain ⟨g, hg, h⟩ := hcover Φ (mem_filter.1 hΦ).2
        exact mem_filter.2 ⟨mem_univ _, g, hg, h⟩
    _ ≤ ∑ _g ∈ A.pi nbr, σ ^ #A := sum_le_sum hone
    _ = #(A.pi nbr) * σ ^ #A := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (a : ℝ) ^ #A * σ ^ #A := by gcongr
    _ = ((a : ℝ) * σ) ^ #A := (mul_pow _ _ _).symm

end Transport

/-! ### Rounds with gates -/

section Gates

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ} {T : ℕ}

/-- The faults of round `t` with incoming qubit error `v Φ`: the support of `v Φ` plus the fresh
qubit error, and the fresh syndrome errors. -/
def effOf (v : Finset (Fin T × (Q ⊕ κ)) → Q → F2) (t : ℕ) (Φ : Finset (Fin T × (Q ⊕ κ))) :
    Finset (Q ⊕ κ) :=
  mk (v Φ + errQ (slice t Φ)) (slice t Φ).toRight

/-- The representative of the residual after `t` rounds with the gates `L`: the gate `L t` acts
on the residual at the start of round `t`. -/
def residG (rep : Finset (Q ⊕ κ) → Q → F2) (L : ℕ → (Q → F2) → Q → F2) :
    ℕ → Finset (Fin T × (Q ⊕ κ)) → Q → F2
  | 0, _ => 0
  | t + 1, Φ => rep (mk (L t (residG rep L t Φ) + errQ (slice t Φ)) (slice t Φ).toRight)

/-- The effective faults of round `t` with the gates `L`. -/
def effG (rep : Finset (Q ⊕ κ) → Q → F2) (L : ℕ → (Q → F2) → Q → F2) (t : ℕ)
    (Φ : Finset (Fin T × (Q ⊕ κ))) : Finset (Q ⊕ κ) :=
  effOf (fun Φ => L t (residG rep L t Φ)) t Φ

theorem residG_succ (rep : Finset (Q ⊕ κ) → Q → F2) (L : ℕ → (Q → F2) → Q → F2) (t : ℕ)
    (Φ : Finset (Fin T × (Q ⊕ κ))) : residG rep L (t + 1) Φ = rep (effG rep L t Φ) := rfl

theorem errQ_effG (rep : Finset (Q ⊕ κ) → Q → F2) (L : ℕ → (Q → F2) → Q → F2) (t : ℕ)
    (Φ : Finset (Fin T × (Q ⊕ κ))) :
    errQ (effG rep L t Φ) = L t (residG rep L t Φ) + errQ (slice t Φ) := errQ_mk _ _

theorem errC_effG (rep : Finset (Q ⊕ κ) → Q → F2) (L : ℕ → (Q → F2) → Q → F2) (t : ℕ)
    (Φ : Finset (Fin T × (Q ⊕ κ))) : errC (effG rep L t Φ) = errC (slice t Φ) := errC_mk _ _

variable (HX) in
/-- The physical residual after `t` rounds with the gates `L`. -/
def physG (decS : (κ → F2) → (κ → F2) × (Q → F2)) (L : ℕ → (Q → F2) → Q → F2) :
    ℕ → Finset (Fin T × (Q ⊕ κ)) → Q → F2
  | 0, _ => 0
  | t + 1, Φ => L t (physG decS L t Φ) + errQ (slice t Φ) +
      (decS (HX *ᵥ (L t (physG decS L t Φ) + errQ (slice t Φ)) + errC (slice t Φ))).2

omit [Fintype κ] [DecidableEq κ] [DecidableEq Q] in
theorem mulVec_eq_of_add_mem {S : Submodule F2 (Q → F2)} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    {P R : Q → F2} (h : P + R ∈ S) : HX *ᵥ P = HX *ᵥ R := by
  have h0 := hS0 _ h
  rw [mulVec_add] at h0
  have := congrArg (· + HX *ᵥ R) h0
  simpa [add_assoc, vec_add_self] using this

/-- **The physical residual tracks the representative through the gates.** Let every gate be
additive and preserve `S`. If every round up to `t` is good, the physical residual after `t`
rounds equals `residG t Φ` up to `S`. -/
theorem physG_add_residG_mem {S : Submodule F2 (Q → F2)} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (L : ℕ → (Q → F2) → Q → F2)
    (hadd : ∀ t u u', L t (u + u') = L t u + L t u') (hLS : ∀ t z, z ∈ S → L t z ∈ S)
    (good : Finset (Q ⊕ κ) → Prop) (rep : Finset (Q ⊕ κ) → Q → F2)
    (hrep : ∀ Ψ, good Ψ → rep Ψ + (errQ Ψ + (decS (HX *ᵥ errQ Ψ + errC Ψ)).2) ∈ S)
    (Φ : Finset (Fin T × (Q ⊕ κ))) :
    ∀ t, (∀ s < t, good (effG rep L s Φ)) → physG HX decS L t Φ + residG rep L t Φ ∈ S := by
  intro t
  induction t with
  | zero => intro _; simp [physG, residG]
  | succ t ih =>
    intro hgood
    have hmem := ih fun s hs => hgood s (Nat.lt_succ_of_lt hs)
    have hmemL : L t (physG HX decS L t Φ) + L t (residG rep L t Φ) ∈ S := by
      rw [← hadd]
      exact hLS t _ hmem
    have hσ := mulVec_eq_of_add_mem hS0 hmemL
    have hR := hrep _ (hgood t (Nat.lt_succ_self t))
    rw [errQ_effG, errC_effG, mulVec_add HX (L t (residG rep L t Φ)), ← hσ, ← mulVec_add] at hR
    rw [residG_succ]
    change L t (physG HX decS L t Φ) + errQ (slice t Φ) +
      (decS (HX *ᵥ (L t (physG HX decS L t Φ) + errQ (slice t Φ)) + errC (slice t Φ))).2 +
        rep (effG rep L t Φ) ∈ S
    rw [vec_identity _ _ _ _ (L t (residG rep L t Φ))]
    exact S.add_mem hmemL hR

/-- **The effective faults of a round are local stochastic**, for any incoming qubit error `v Φ`
that is local stochastic with parameter `ρ`: the qubit rate is `√ρ + √p_Q` and the syndrome rate
`√p_D`. -/
theorem sum_effOf_superset_le {w : Finset (Fin T × (Q ⊕ κ)) → ℝ}
    {p : Fin T × (Q ⊕ κ) → ℝ} (h : IsLocalStochastic w p) {pQ pD ρ : ℝ} (hpQ0 : 0 ≤ pQ)
    (hpD0 : 0 ≤ pD) (hρ0 : 0 ≤ ρ)
    (hpQ : ∀ t q, p (t, .inl q) ≤ pQ) (hpD : ∀ t k, p (t, .inr k) ≤ pD)
    (v : Finset (Fin T × (Q ⊕ κ)) → Q → F2) {t : ℕ} (ht : t < T)
    (hres : ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, v Φ x ≠ 0, w Φ ≤ ρ ^ #A)
    (A : Finset (Q ⊕ κ)) :
    ∑ Φ with A ⊆ effOf v t Φ, w Φ ≤
      ∏ l ∈ A, Sum.elim (fun _ => Real.sqrt ρ + Real.sqrt pQ) (fun _ => Real.sqrt pD) l := by
  classical
  set AL := A.toLeft
  set AR := A.toRight
  set E : Finset Q → Finset (Fin T × (Q ⊕ κ)) → Prop := fun A₁ Φ =>
    (∀ x ∈ A₁, v Φ x ≠ 0) ∧ (AL \ A₁).disjSum AR ⊆ slice t Φ
  have hcover : ∀ Φ, A ⊆ effOf v t Φ → ∃ A₁ ∈ AL.powerset, E A₁ Φ := by
    intro Φ hA
    refine ⟨AL.filter fun x => v Φ x ≠ 0, mem_powerset.2 (filter_subset _ _),
      fun x hx => (mem_filter.1 hx).2, ?_⟩
    intro l hl
    rcases l with q | k
    · rw [inl_mem_disjSum, mem_sdiff, mem_filter, not_and, not_not] at hl
      have hq := hA (mem_toLeft.1 hl.1)
      simp only [effOf, mk, inl_mem_disjSum, mem_filter, mem_univ, true_and, Pi.add_apply] at hq
      rw [hl.2 hl.1, zero_add] at hq
      exact errQ_ne_zero.1 hq
    · rw [inr_mem_disjSum] at hl
      have hk := hA (mem_toRight.1 hl)
      simp only [effOf, mk, inr_mem_disjSum, mem_toRight] at hk
      exact hk
  have hE : ∀ A₁ ∈ AL.powerset, ∑ Φ with E A₁ Φ, w Φ ≤
      Real.sqrt ρ ^ #A₁ * Real.sqrt pQ ^ (#AL - #A₁) * Real.sqrt pD ^ #AR := by
    intro A₁ hA₁
    have hA₁L := mem_powerset.1 hA₁
    have h1 : ∑ Φ with E A₁ Φ, w Φ ≤ ρ ^ #A₁ :=
      (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 hΦ).2.1⟩) fun _ _ _ => h.nonneg _).trans (hres A₁)
    have h2 : ∑ Φ with E A₁ Φ, w Φ ≤ pQ ^ (#AL - #A₁) * pD ^ #AR := by
      refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 hΦ).2.2⟩) fun _ _ _ => h.nonneg _).trans ?_
      have := sum_slice_superset_le h hpQ hpD ht ((AL \ A₁).disjSum AR)
      rwa [toLeft_disjSum, toRight_disjSum, card_sdiff_of_subset hA₁L] at this
    refine (le_sqrt_mul_of_le (sum_nonneg fun _ _ => h.nonneg _) h1 h2).trans_eq ?_
    rw [Real.sqrt_mul (pow_nonneg hρ0 _), Real.sqrt_mul (pow_nonneg hpQ0 _),
      sqrt_pow_eq hρ0, sqrt_pow_eq hpQ0, sqrt_pow_eq hpD0, mul_assoc]
  calc ∑ Φ with A ⊆ effOf v t Φ, w Φ
      ≤ ∑ Φ ∈ AL.powerset.biUnion fun A₁ => univ.filter (E A₁), w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun _ _ _ => h.nonneg _
        obtain ⟨A₁, hA₁, hE⟩ := hcover Φ (mem_filter.1 hΦ).2
        exact mem_biUnion.2 ⟨A₁, hA₁, mem_filter.2 ⟨mem_univ _, hE⟩⟩
    _ ≤ ∑ A₁ ∈ AL.powerset, ∑ Φ with E A₁ Φ, w Φ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ fun _ => h.nonneg _
    _ ≤ ∑ A₁ ∈ AL.powerset,
          Real.sqrt ρ ^ #A₁ * Real.sqrt pQ ^ (#AL - #A₁) * Real.sqrt pD ^ #AR := sum_le_sum hE
    _ = (Real.sqrt ρ + Real.sqrt pQ) ^ #AL * Real.sqrt pD ^ #AR := by
        rw [← sum_mul, sum_pow_mul_eq_add_pow]
    _ = ∏ l ∈ A, Sum.elim (fun _ => Real.sqrt ρ + Real.sqrt pQ) (fun _ => Real.sqrt pD) l := by
        conv_rhs => rw [← toLeft_disjSum_toRight (u := A)]
        rw [prod_disjSum]
        simp [AL, AR]

/-- **Single-shot decoding over many rounds with gates.** Under the hypotheses of
`single_shot_rounds`, let the gate `L t` act at the start of round `t`, additive, preserving `S`,
and local: `(L t u) x` depends only on `u` on `nbr t x`, with `|nbr t x| ≤ a` and every input in
at most `b` of the sets `nbr t x`. Let `ρ = 2 e q / (1 - 2 e Δ_G q) ≤ σ^b` with `0 ≤ σ ≤ 1`, and
replace the condition on `√ρ + √p_Q` by `√(a σ) + √p_Q ≤ q₀^M`. Then:

* if no round before `t` fails, the physical residual equals `residG t Φ` up to `S`;
* each round fails with probability at most `(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`;
* for every `s ≤ T`, `residG s` is local stochastic with parameter `ρ`. -/
theorem single_shot_rounds_gates [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    (L : ℕ → (Q → F2) → Q → F2)
    (hadd : ∀ t u u', L t (u + u') = L t u + L t u') (hLmem : ∀ t z, z ∈ S → L t z ∈ S)
    (nbr : ℕ → Q → Finset Q) (hloc : ∀ t u x, (∀ y ∈ nbr t x, u y = 0) → L t u x = 0)
    {a b : ℕ} (ha : ∀ t x, #(nbr t x) ≤ a)
    (hb : ∀ t y, #(univ.filter fun x => y ∈ nbr t x) ≤ b)
    {w : Finset (Fin T × (Q ⊕ κ)) → ℝ} {p : Fin T × (Q ⊕ κ) → ℝ} (h : IsLocalStochastic w p)
    {pQ pD q₀ q σ : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) ≤ σ ^ b)
    (hρQ : Real.sqrt ((a : ℝ) * σ) + Real.sqrt pQ ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρD : Real.sqrt pD ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hqD : Real.sqrt pD ≤ q ^ (20 * K + 1)) :
    ∃ rep : Finset (Q ⊕ κ) → Q → F2,
      (∀ (Φ : Finset (Fin T × (Q ⊕ κ))) t',
        (∀ s < t', NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t (effG rep L s Φ)) →
        physG HX decS L t' Φ + residG rep L t' Φ ∈ S) ∧
      (∀ s < T, ∑ Φ with ¬ NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t (effG rep L s Φ), w Φ ≤
        (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
          (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) ∧
      (∀ s ≤ T, ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, residG rep L s Φ x ≠ 0, w Φ ≤
        (2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q)) ^ #A) := by
  classical
  obtain ⟨rep, hrep⟩ := exists_rep hS0 hdist hkey hcol ht decS hdecS
  set ρ := 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) with hρdef
  have hr0 : 0 ≤ 2 * Real.exp 1 * (ΔG : ℝ) * q := by positivity
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  have haσ0 : 0 ≤ (a : ℝ) * σ := by positivity
  have hle1 : ∀ (P : Finset (Fin T × (Q ⊕ κ)) → Prop) [DecidablePred P],
      ∑ Φ with P Φ, w Φ ≤ 1 := fun P _ =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => h.nonneg _).trans_eq
      h.sum_eq_one
  have hin : ∀ s, (∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, residG rep L s Φ x ≠ 0, w Φ ≤ ρ ^ #A) →
      ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, L s (residG rep L s Φ) x ≠ 0, w Φ ≤
        ((a : ℝ) * σ) ^ #A := fun s hs =>
    sum_map_ne_zero_le h.nonneg (residG rep L s) hρ0 hσ0 hσ1 hρσ hs (L s) (nbr s) (hloc s)
      (ha s) (hb s)
  have hLS : ∀ s ≤ T, ∀ A : Finset Q,
      ∑ Φ with ∀ x ∈ A, residG rep L s Φ x ≠ 0, w Φ ≤ ρ ^ #A := by
    intro s
    induction s with
    | zero =>
      intro _ A
      rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simpa using hle1 fun _ => True
      · have : (univ.filter fun Φ : Finset (Fin T × (Q ⊕ κ)) =>
            ∀ y ∈ A, residG rep L 0 Φ y ≠ 0) = ∅ :=
          filter_eq_empty_iff.2 fun Φ _ hΦ => hΦ x hx (by simp [residG])
        rw [this, sum_empty]
        positivity
    | succ s ih =>
      intro hs A
      rcases A.eq_empty_or_nonempty with rfl | hA
      · simpa using hle1 fun _ => True
      have hlaw := isLocalStochastic_push h (effG rep L s)
        (sum_effOf_superset_le h hpQ0 hpD0 haσ0 hpQ hpD (fun Φ => L s (residG rep L s Φ))
          (by omega) (hin s (ih (by omega))))
      calc ∑ Φ with ∀ x ∈ A, residG rep L (s + 1) Φ x ≠ 0, w Φ
          = ∑ B with ∀ x ∈ A, rep B x ≠ 0, push w (effG rep L s) B :=
            (sum_push_filter w (effG rep L s) fun B => ∀ x ∈ A, rep B x ≠ 0).symm
        _ ≤ ∑ B with Good HX G (20 * K + 1) B A, push w (effG rep L s) B := by
            refine sum_le_sum_of_subset_of_nonneg (fun B hB => ?_) fun _ _ _ => hlaw.nonneg _
            rw [mem_filter] at hB ⊢
            refine ⟨hB.1, ?_⟩
            by_cases hgood : NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t B
            · exact (hrep B).1 hgood |>.2 A hB.2
            · obtain ⟨x, hx⟩ := hA
              exact absurd (by rw [(hrep B).2 hgood]; rfl) (hB.2 x hx)
        _ ≤ Real.exp ((#A : ℝ) - 1) * (2 * q) ^ #A /
              (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) :=
            prob_good_le hΔG hΔG1 (by omega) hlaw hq0 hq1 (fun k => hqD) hr A hA
        _ ≤ ρ ^ #A := pow_bound hq0 hr0 hr hA.card_pos
  refine ⟨rep, fun Φ t' hgood => physG_add_residG_mem hS0 decS L hadd hLmem _ rep
    (fun Ψ hΨ => ((hrep Ψ).1 hΨ).1) Φ t' hgood, fun s hs => ?_, hLS⟩
  have hlaw := isLocalStochastic_push h (effG rep L s)
    (sum_effOf_superset_le h hpQ0 hpD0 haσ0 hpQ hpD (fun Φ => L s (residG rep L s Φ)) hs
      (hin s (hLS s hs.le)))
  have hlaw' : IsLocalStochastic (push w (effG rep L s))
      (fun _ => q₀ ^ ((1 + 2 * K) * (1 + Δ))) := hlaw.mono fun l => by
    rcases l with x | k
    · exact hρQ
    · exact hρD
  rw [← sum_push_filter w (effG rep L s) fun B => ¬ NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t B]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hlaw.nonneg _)
    (SimpleGraph.prob_exists_fracFaulty_connected_le (clusterGraph HX G)
      (M := (1 + 2 * K) * (1 + Δ))
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hΔG hΔG1 ht1 hlaw'
      (pow_nonneg hq₀0 _) hq₀0 hq₀1 le_rfl hr₀)
  intro B hB
  simp only [mem_filter, mem_univ, true_and, NoFrac, not_forall, not_lt] at hB ⊢
  obtain ⟨C, h1, h2, h3⟩ := hB
  exact ⟨C, h1, h2, h3⟩

/-! ### The memory with gates -/

variable (HX) in
/-- The total physical error after `T` noisy rounds with the gates `L` and a final round with a
perfect syndrome. -/
def physFinalG (decS : (κ → F2) → (κ → F2) × (Q → F2)) (L : ℕ → (Q → F2) → Q → F2)
    (Φ : Finset (Fin T × (Q ⊕ κ))) : Q → F2 :=
  physG HX decS L T Φ + (decS (HX *ᵥ physG HX decS L T Φ)).2

/-- **A perfect round decodes a good representative.** If `P + R ∈ S` and the faults `R` have no
large cluster with a fraction `1/M` of faults, decoding the perfect syndrome of `P` leaves an
error in `S`. -/
theorem add_corr_mem_of_noFrac [Finite ι] {S : Submodule F2 (Q → F2)} {W t : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    {P R : Q → F2} (hmem : P + R ∈ S)
    (hfin : NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t (mk R ∅)) :
    P + (decS (HX *ᵥ P)).2 ∈ S := by
  have hσ := mulVec_eq_of_add_mem hS0 hmem
  have hin : HX *ᵥ errQ (mk R (∅ : Finset κ)) + errC (mk R (∅ : Finset κ)) = HX *ᵥ P := by
    rw [errQ_mk, errC_mk_empty, add_zero, hσ]
  obtain ⟨y, hy, hle⟩ := decodes_of_noFracCluster hS0 hdist hkey hcol ht
    (fun C h1 h2 => hfin C h1 h2) (decS (HX *ᵥ P)) (hin ▸ (hdecS _).1) (hdecS _).2
  rw [errQ_mk, errC_mk_empty, hammingNorm_zero, mul_zero, Nat.le_zero,
    hammingNorm_eq_zero] at hle
  have hC : R + (decS (HX *ᵥ P)).2 = y := by
    have := congrArg (· + y) hle
    simpa [add_assoc, vec_add_self] using this
  have : P + (decS (HX *ᵥ P)).2 = (P + R) + (R + (decS (HX *ᵥ P)).2) := by
    rw [add_assoc, ← add_assoc R, vec_add_self, zero_add]
  rw [this, hC]
  exact S.add_mem hmem hy

variable (HX) in
/-- A **logical error** with the gates `L`: the total physical error ends outside `S`. -/
def LogicalErrorG (S : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (L : ℕ → (Q → F2) → Q → F2) (Φ : Finset (Fin T × (Q ⊕ κ))) : Prop :=
  physFinalG HX decS L Φ ∉ S

noncomputable instance (S : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (L : ℕ → (Q → F2) → Q → F2) : DecidablePred (LogicalErrorG (T := T) HX S decS L) :=
  Classical.decPred _

/-- **A quantum memory with gates from single-shot decoding.** Under the hypotheses of
`single_shot_rounds_gates` with `1 ≤ a` and `1 ≤ b`, run `T` noisy rounds with the gates `L` and
a final round with a perfect syndrome. The total physical error ends outside `S` with probability
at most `(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`. -/
theorem single_shot_memory_gates [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    (L : ℕ → (Q → F2) → Q → F2)
    (hadd : ∀ t u u', L t (u + u') = L t u + L t u') (hLmem : ∀ t z, z ∈ S → L t z ∈ S)
    (nbr : ℕ → Q → Finset Q) (hloc : ∀ t u x, (∀ y ∈ nbr t x, u y = 0) → L t u x = 0)
    {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (ha : ∀ t x, #(nbr t x) ≤ a)
    (hb : ∀ t y, #(univ.filter fun x => y ∈ nbr t x) ≤ b)
    {w : Finset (Fin T × (Q ⊕ κ)) → ℝ} {p : Fin T × (Q ⊕ κ) → ℝ} (h : IsLocalStochastic w p)
    {pQ pD q₀ q σ : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) ≤ σ ^ b)
    (hρQ : Real.sqrt ((a : ℝ) * σ) + Real.sqrt pQ ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρD : Real.sqrt pD ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hqD : Real.sqrt pD ≤ q ^ (20 * K + 1)) :
    ∑ Φ with LogicalErrorG HX S decS L Φ, w Φ ≤
      ((T : ℝ) + 1) * ((Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) := by
  classical
  obtain ⟨rep, htrack, hfail, hLS⟩ := single_shot_rounds_gates hS0 hdist hkey hcol ht ht1 hΔG
    hΔG1 decS hdecS L hadd hLmem nbr hloc ha hb h hpQ0 hpD0 hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1 hr
    hσ0 hσ1 hρσ hρQ hρD hqD
  set M := (1 + 2 * K) * (1 + Δ)
  set fail := (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
    (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)
  set ρ := 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) with hρdef
  have hr0 : 0 ≤ 2 * Real.exp 1 * (ΔG : ℝ) * q := by positivity
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  have hqM1 : q₀ ^ M ≤ 1 := pow_le_one₀ hq₀0 hq₀1
  have haσ0 : 0 ≤ (a : ℝ) * σ := by positivity
  have haσM : (a : ℝ) * σ ≤ q₀ ^ M := by
    have hs : Real.sqrt ((a : ℝ) * σ) ≤ q₀ ^ M :=
      le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hρQ
    calc (a : ℝ) * σ = Real.sqrt ((a : ℝ) * σ) * Real.sqrt ((a : ℝ) * σ) :=
          (Real.mul_self_sqrt haσ0).symm
      _ ≤ Real.sqrt ((a : ℝ) * σ) * 1 :=
          mul_le_mul_of_nonneg_left (hs.trans hqM1) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((a : ℝ) * σ) := mul_one _
      _ ≤ q₀ ^ M := hs
  have hρM : ρ ≤ q₀ ^ M :=
    calc ρ ≤ σ ^ b := hρσ
      _ ≤ σ ^ 1 := pow_le_pow_of_le_one hσ0 hσ1 hb1
      _ = σ := pow_one σ
      _ ≤ (a : ℝ) * σ := le_mul_of_one_le_left hσ0 (by exact_mod_cast ha1)
      _ ≤ q₀ ^ M := haσM
  -- The final round fails rarely.
  set fin : Finset (Fin T × (Q ⊕ κ)) → Finset (Q ⊕ κ) := fun Φ => mk (residG rep L T Φ) ∅
  have hlaw : IsLocalStochastic (push w fin) (fun _ => q₀ ^ M) := by
    refine isLocalStochastic_push h fin fun A => ?_
    rw [prod_const]
    by_cases hR : A.toRight = ∅
    · have hA : #A = #A.toLeft := by
        rw [← card_toLeft_add_card_toRight (u := A), hR, card_empty, add_zero]
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _,
        fun x hx => ?_⟩) fun _ _ _ => h.nonneg _) ((hLS T le_rfl A.toLeft).trans ?_)
      · have := (mem_filter.1 hΦ).2 (mem_toLeft.1 hx)
        simpa [fin, mk] using this
      · rw [← hA]
        exact pow_le_pow_left₀ hρ0 hρM _
    · obtain ⟨k, hk⟩ := ne_empty_iff_nonempty.1 hR
      have : (univ.filter fun Φ => A ⊆ fin Φ) = ∅ := by
        refine filter_eq_empty_iff.2 fun Φ _ hA => ?_
        have := hA (mem_toRight.1 hk)
        simp [fin, mk] at this
      rw [this, sum_empty]
      positivity
  have hfin : ∑ Φ with ¬ NoFrac HX G M t (fin Φ), w Φ ≤ fail := by
    rw [← sum_push_filter w fin fun B => ¬ NoFrac HX G M t B]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hlaw.nonneg _)
      (SimpleGraph.prob_exists_fracFaulty_connected_le (clusterGraph HX G) (M := M)
        (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hΔG hΔG1 ht1 hlaw
        (pow_nonneg hq₀0 _) hq₀0 hq₀1 le_rfl hr₀)
    intro B hB
    simp only [mem_filter, mem_univ, true_and, NoFrac, not_forall, not_lt] at hB ⊢
    obtain ⟨C, h1, h2, h3⟩ := hB
    exact ⟨C, h1, h2, h3⟩
  -- The union bound.
  have hsub : ∀ Φ, LogicalErrorG HX S decS L Φ →
      (∃ s ∈ range T, ¬ NoFrac HX G M t (effG rep L s Φ)) ∨ ¬ NoFrac HX G M t (fin Φ) := by
    intro Φ hΦ
    by_contra hcon
    push Not at hcon
    obtain ⟨hgood, hgfin⟩ := hcon
    exact hΦ (add_corr_mem_of_noFrac hS0 hdist hkey hcol ht decS hdecS
      (htrack Φ T fun s hs => hgood s (mem_range.2 hs)) hgfin)
  have hw0 : ∀ Φ, 0 ≤ w Φ := h.nonneg
  calc ∑ Φ with LogicalErrorG HX S decS L Φ, w Φ
      ≤ ∑ Φ ∈ (univ.filter fun Φ => ∃ s ∈ range T, ¬ NoFrac HX G M t (effG rep L s Φ)) ∪
          univ.filter fun Φ => ¬ NoFrac HX G M t (fin Φ), w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw0 Φ
        rcases hsub Φ (mem_filter.1 hΦ).2 with h1 | h1
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1⟩)
    _ ≤ ∑ Φ with ∃ s ∈ range T, ¬ NoFrac HX G M t (effG rep L s Φ), w Φ +
          ∑ Φ with ¬ NoFrac HX G M t (fin Φ), w Φ := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun Φ _ => hw0 Φ)
    _ ≤ ∑ s ∈ range T, ∑ Φ with ¬ NoFrac HX G M t (effG rep L s Φ), w Φ + fail :=
        add_le_add (sum_exists_le hw0 (range T) fun s Φ => ¬ NoFrac HX G M t (effG rep L s Φ))
          hfin
    _ ≤ ∑ _s ∈ range T, fail + fail :=
        add_le_add (sum_le_sum fun s hs => hfail s (mem_range.1 hs)) le_rfl
    _ = ((T : ℝ) + 1) * fail := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end Gates

end SingleShotPerc
