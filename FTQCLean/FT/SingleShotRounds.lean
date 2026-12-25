/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotResidual

/-!
# Single-shot decoding over many rounds of random noise

The noisy-syndrome small-set-flip decoder is run once per round. In round `t`, the qubit error
is the residual left by the previous rounds plus a fresh qubit error, and the syndrome is
measured with a fresh syndrome error. The faults of all rounds form one spacetime fault set
`Φ ⊆ Fin T × (Q ⊕ κ)`, drawn from a local stochastic distribution with qubit rates at most `p_Q`
and syndrome-error rates at most `p_D`.

`SingleShotPerc.exists_residual_localStochastic` handles one round. This file iterates it, a
step toward Fawzi–Grospellier–Leverrier, Theorem 1 (arXiv:1808.03821), which is about circuits:

* the physical residual (accumulated errors plus corrections) equals, up to `S`, a representative
  `resid t Φ`, as long as no round failed (`phys_add_resid_mem`);
* `resid t Φ` is local stochastic with a parameter `ρ` of order `q`, where `p_D ≤ q^{2(20K+1)}`.
  The parameter does not grow with the number of rounds, because the bound for one round
  involves only the syndrome-error rate;
* each round fails with probability at most `(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`.

The effective faults of round `t` are the support of `resid t Φ + e_t` with the syndrome errors
`D_t`. The residual depends on the earlier rounds, which may be correlated with round `t`. We use
`P[X ∧ Y] ≤ min(P[X], P[Y]) ≤ √(P[X] P[Y])`, so the effective faults are local stochastic with
qubit rate `√ρ + √p_Q` and syndrome rate `√p_D` (`sum_eff_superset_le`).

## Main statements

* `SingleShotPerc.isLocalStochastic_push`: the law of a function of local stochastic faults is
  local stochastic if its superset probabilities are bounded.
* `SingleShotPerc.phys_add_resid_mem`: the physical residual tracks the representative.
* `SingleShotPerc.sum_eff_superset_le`: the effective faults of a round are local stochastic.
* `SingleShotPerc.single_shot_rounds`: the theorem over `T` rounds.
-/

open Finset Matrix Relation SingleShot

namespace SingleShotPerc

variable {κ Q ι : Type*}

/-! ### Laws of functions of the faults -/

section Push

variable {Ω V : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype V] [DecidableEq V]

/-- The law of `f Φ` when `Φ` has law `w`. -/
def push (w : Finset Ω → ℝ) (f : Finset Ω → Finset V) (B : Finset V) : ℝ :=
  ∑ Φ with f Φ = B, w Φ

omit [DecidableEq Ω] in
theorem sum_push_filter (w : Finset Ω → ℝ) (f : Finset Ω → Finset V) (P : Finset V → Prop)
    [DecidablePred P] : ∑ B with P B, push w f B = ∑ Φ with P (f Φ), w Φ := by
  unfold push
  calc ∑ B with P B, ∑ Φ with f Φ = B, w Φ
      = ∑ B with P B, ∑ Φ ∈ (univ.filter fun Φ => P (f Φ)).filter (f · = B), w Φ := by
        refine sum_congr rfl fun B hB => sum_congr ?_ fun _ _ => rfl
        ext Φ
        simp only [mem_filter, mem_univ, true_and, iff_and_self]
        rintro rfl
        exact (mem_filter.1 hB).2
    _ = ∑ Φ with P (f Φ), w Φ :=
        sum_fiberwise_of_maps_to (fun Φ hΦ => by simpa using hΦ) _

/-- **Laws of functions of local stochastic faults.** If the faults have law `w`, a probability
distribution, and every `A ⊆ f Φ` has probability at most `∏_{l ∈ A} r l`, then the law of `f Φ`
is local stochastic with rates `r`. -/
theorem isLocalStochastic_push {w : Finset Ω → ℝ} {p : Ω → ℝ} (h : IsLocalStochastic w p)
    (f : Finset Ω → Finset V) {r : V → ℝ}
    (hr : ∀ A : Finset V, ∑ Φ with A ⊆ f Φ, w Φ ≤ ∏ l ∈ A, r l) :
    IsLocalStochastic (push w f) r where
  nonneg _ := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := by
    have := sum_push_filter w f fun _ => True
    simpa [h.sum_eq_one] using this
  sum_superset_le A := (sum_push_filter w f (A ⊆ ·)).trans_le (hr A)

end Push

theorem sqrt_pow_eq {x : ℝ} (h : 0 ≤ x) (n : ℕ) : Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg h n), ih, pow_succ]

theorem le_sqrt_mul_of_le {x a b : ℝ} (h0 : 0 ≤ x) (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ Real.sqrt (a * b) :=
  calc x = Real.sqrt (x * x) := (Real.sqrt_mul_self h0).symm
    _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (mul_le_mul ha hb h0 (h0.trans ha))

/-! ### Rounds -/

section Rounds

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ} {T : ℕ}

/-- The fault set with qubit error `v` and syndrome errors `B`. -/
def mk (v : Q → F2) (B : Finset κ) : Finset (Q ⊕ κ) := (univ.filter fun q => v q ≠ 0).disjSum B

omit [Fintype κ] [DecidableEq κ] in
theorem errQ_mk (v : Q → F2) (B : Finset κ) : errQ (mk v B) = v := by
  funext q
  simp only [errQ, mk, toLeft_disjSum, mem_filter, mem_univ, true_and]
  generalize v q = a
  revert a
  decide

omit [Fintype κ] [DecidableEq Q] in
theorem errC_mk (v : Q → F2) (Φ : Finset (Q ⊕ κ)) : errC (mk v Φ.toRight) = errC Φ := by
  classical
  funext k
  simp [errC, mk]

/-- The faults of round `t` (empty for `t ≥ T`). -/
def slice (t : ℕ) (Φ : Finset (Fin T × (Q ⊕ κ))) : Finset (Q ⊕ κ) :=
  univ.filter fun l => ∃ s ∈ Φ, (s.1 : ℕ) = t ∧ s.2 = l

theorem mem_slice {t : ℕ} {Φ : Finset (Fin T × (Q ⊕ κ))} {l : Q ⊕ κ} :
    l ∈ slice t Φ ↔ ∃ h : t < T, (⟨t, h⟩, l) ∈ Φ := by
  simp only [slice, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨t', ht'⟩, l'⟩, hs, rfl, rfl⟩
    exact ⟨ht', hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨_, hs, rfl, rfl⟩

/-- The representative of the residual after `t` rounds, for a choice `rep` of representatives
of one round. -/
def resid (rep : Finset (Q ⊕ κ) → Q → F2) : ℕ → Finset (Fin T × (Q ⊕ κ)) → Q → F2
  | 0, _ => 0
  | t + 1, Φ => rep (mk (resid rep t Φ + errQ (slice t Φ)) (slice t Φ).toRight)

/-- The effective faults of round `t`: the residual plus the fresh qubit error, and the fresh
syndrome errors. -/
def eff (rep : Finset (Q ⊕ κ) → Q → F2) (t : ℕ) (Φ : Finset (Fin T × (Q ⊕ κ))) :
    Finset (Q ⊕ κ) :=
  mk (resid rep t Φ + errQ (slice t Φ)) (slice t Φ).toRight

theorem resid_succ (rep : Finset (Q ⊕ κ) → Q → F2) (t : ℕ) (Φ : Finset (Fin T × (Q ⊕ κ))) :
    resid rep (t + 1) Φ = rep (eff rep t Φ) := rfl

theorem errQ_eff (rep : Finset (Q ⊕ κ) → Q → F2) (t : ℕ) (Φ : Finset (Fin T × (Q ⊕ κ))) :
    errQ (eff rep t Φ) = resid rep t Φ + errQ (slice t Φ) := errQ_mk _ _

theorem errC_eff (rep : Finset (Q ⊕ κ) → Q → F2) (t : ℕ) (Φ : Finset (Fin T × (Q ⊕ κ))) :
    errC (eff rep t Φ) = errC (slice t Φ) := errC_mk _ _

variable (HX) in
/-- The physical residual after `t` rounds: the accumulated qubit errors plus the corrections,
where `decS σ` is the stopped state the decoder reaches from the observed syndrome `σ`. -/
def phys (decS : (κ → F2) → (κ → F2) × (Q → F2)) : ℕ → Finset (Fin T × (Q ⊕ κ)) → Q → F2
  | 0, _ => 0
  | t + 1, Φ => phys decS t Φ + errQ (slice t Φ) +
      (decS (HX *ᵥ (phys decS t Φ + errQ (slice t Φ)) + errC (slice t Φ))).2

omit [Fintype Q] [DecidableEq Q] in
theorem vec_identity (E e C R r : Q → F2) : E + e + C + R = (E + r) + (R + (r + e + C)) := by
  funext x
  simp only [Pi.add_apply]
  generalize E x = a, e x = b, C x = c, R x = d, r x = f
  revert a b c d f
  decide

/-- **The physical residual tracks the representative.** Suppose that, for every good fault set
`Ψ`, `rep Ψ` is a representative up to `S` of the residual left by the decoder on `Ψ`. If every
round up to `t` is good, the physical residual after `t` rounds equals `resid t Φ` up to `S`. -/
theorem phys_add_resid_mem {S : Submodule F2 (Q → F2)} (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (good : Finset (Q ⊕ κ) → Prop)
    (rep : Finset (Q ⊕ κ) → Q → F2)
    (hrep : ∀ Ψ, good Ψ → rep Ψ + (errQ Ψ + (decS (HX *ᵥ errQ Ψ + errC Ψ)).2) ∈ S)
    (Φ : Finset (Fin T × (Q ⊕ κ))) :
    ∀ t, (∀ s < t, good (eff rep s Φ)) → phys HX decS t Φ + resid rep t Φ ∈ S := by
  intro t
  induction t with
  | zero => intro _; simp [phys, resid]
  | succ t ih =>
    intro hgood
    have hmem := ih fun s hs => hgood s (Nat.lt_succ_of_lt hs)
    have hσ : HX *ᵥ phys HX decS t Φ = HX *ᵥ resid rep t Φ := by
      have h0 := hS0 _ hmem
      rw [mulVec_add] at h0
      have := congrArg (· + HX *ᵥ resid rep t Φ) h0
      simpa [add_assoc, vec_add_self] using this
    have hR := hrep _ (hgood t (Nat.lt_succ_self t))
    rw [errQ_eff, errC_eff, mulVec_add HX (resid rep t Φ), ← hσ, ← mulVec_add] at hR
    rw [resid_succ]
    change phys HX decS t Φ + errQ (slice t Φ) +
      (decS (HX *ᵥ (phys HX decS t Φ + errQ (slice t Φ)) + errC (slice t Φ))).2 +
        rep (eff rep t Φ) ∈ S
    rw [vec_identity _ _ _ _ (resid rep t Φ)]
    exact S.add_mem hmem hR

/-! ### The effective faults are local stochastic -/

omit [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] in
theorem prod_sum_elim_le {A : Finset (Q ⊕ κ)} {f : Q ⊕ κ → ℝ} {a b : ℝ}
    (hf0 : ∀ l, 0 ≤ f l) (ha : ∀ q, f (.inl q) ≤ a) (hb : ∀ k, f (.inr k) ≤ b) :
    ∏ l ∈ A, f l ≤ a ^ #A.toLeft * b ^ #A.toRight := by
  have hL : ∏ x ∈ A.toLeft, f (.inl x) ≤ a ^ #A.toLeft :=
    (prod_le_prod₀ (fun _ _ => hf0 _) fun x _ => ha x).trans_eq (prod_const a)
  have hR : ∏ x ∈ A.toRight, f (.inr x) ≤ b ^ #A.toRight :=
    (prod_le_prod₀ (fun _ _ => hf0 _) fun x _ => hb x).trans_eq (prod_const b)
  conv_lhs => rw [← toLeft_disjSum_toRight (u := A)]
  rw [prod_disjSum]
  exact mul_le_mul hL hR (prod_nonneg fun _ _ => hf0 _)
    ((prod_nonneg fun _ _ => hf0 _).trans hL)

/-- Fresh faults of a round are local stochastic. -/
theorem sum_slice_superset_le {w : Finset (Fin T × (Q ⊕ κ)) → ℝ}
    {p : Fin T × (Q ⊕ κ) → ℝ} (h : IsLocalStochastic w p) {pQ pD : ℝ}
    (hpQ : ∀ t q, p (t, .inl q) ≤ pQ) (hpD : ∀ t k, p (t, .inr k) ≤ pD) {t : ℕ} (ht : t < T)
    (A : Finset (Q ⊕ κ)) :
    ∑ Φ with A ⊆ slice t Φ, w Φ ≤ pQ ^ #A.toLeft * pD ^ #A.toRight := by
  set e : Q ⊕ κ ↪ Fin T × (Q ⊕ κ) := ⟨fun l => (⟨t, ht⟩, l), fun a b h => (Prod.mk.inj h).2⟩
  have hsub : ∀ Φ, A ⊆ slice t Φ ↔ A.map e ⊆ Φ := by
    intro Φ
    constructor
    · intro hA x hx
      obtain ⟨l, hl, rfl⟩ := mem_map.1 hx
      obtain ⟨_, hs⟩ := mem_slice.1 (hA hl)
      exact hs
    · intro hA l hl
      exact mem_slice.2 ⟨ht, hA (mem_map.2 ⟨l, hl, rfl⟩)⟩
  calc ∑ Φ with A ⊆ slice t Φ, w Φ = ∑ Φ with A.map e ⊆ Φ, w Φ := by
        refine sum_congr ?_ fun _ _ => rfl
        ext Φ
        simp [hsub Φ]
    _ ≤ ∏ x ∈ A.map e, p x := h.sum_superset_le _
    _ = ∏ l ∈ A, p (⟨t, ht⟩, l) := prod_map _ _ _
    _ ≤ pQ ^ #A.toLeft * pD ^ #A.toRight :=
        prod_sum_elim_le (fun l => h.rate_nonneg _) (fun q => hpQ _ q) (fun k => hpD _ k)

/-- **The effective faults of a round are local stochastic.** If `resid t` is local stochastic
with parameter `ρ`, the effective faults of round `t < T` are local stochastic with qubit rate
`√ρ + √p_Q` and syndrome rate `√p_D`. -/
theorem sum_eff_superset_le {w : Finset (Fin T × (Q ⊕ κ)) → ℝ}
    {p : Fin T × (Q ⊕ κ) → ℝ} (h : IsLocalStochastic w p) {pQ pD ρ : ℝ} (hpQ0 : 0 ≤ pQ)
    (hpD0 : 0 ≤ pD) (hρ0 : 0 ≤ ρ)
    (hpQ : ∀ t q, p (t, .inl q) ≤ pQ) (hpD : ∀ t k, p (t, .inr k) ≤ pD)
    (rep : Finset (Q ⊕ κ) → Q → F2) {t : ℕ} (ht : t < T)
    (hres : ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, resid rep t Φ x ≠ 0, w Φ ≤ ρ ^ #A)
    (A : Finset (Q ⊕ κ)) :
    ∑ Φ with A ⊆ eff rep t Φ, w Φ ≤
      ∏ l ∈ A, Sum.elim (fun _ => Real.sqrt ρ + Real.sqrt pQ) (fun _ => Real.sqrt pD) l := by
  classical
  set AL := A.toLeft
  set AR := A.toRight
  -- The event, split by which qubits of `A` carry residual.
  set E : Finset Q → Finset (Fin T × (Q ⊕ κ)) → Prop := fun A₁ Φ =>
    (∀ x ∈ A₁, resid rep t Φ x ≠ 0) ∧ (AL \ A₁).disjSum AR ⊆ slice t Φ
  have hcover : ∀ Φ, A ⊆ eff rep t Φ → ∃ A₁ ∈ AL.powerset, E A₁ Φ := by
    intro Φ hA
    refine ⟨AL.filter fun x => resid rep t Φ x ≠ 0, mem_powerset.2 (filter_subset _ _),
      fun x hx => (mem_filter.1 hx).2, ?_⟩
    intro l hl
    rcases l with q | k
    · rw [inl_mem_disjSum, mem_sdiff, mem_filter, not_and, not_not] at hl
      have hq := hA (mem_toLeft.1 hl.1)
      simp only [eff, mk, inl_mem_disjSum, mem_filter, mem_univ, true_and, Pi.add_apply] at hq
      rw [hl.2 hl.1, zero_add] at hq
      exact errQ_ne_zero.1 hq
    · rw [inr_mem_disjSum] at hl
      have hk := hA (mem_toRight.1 hl)
      simp only [eff, mk, inr_mem_disjSum, mem_toRight] at hk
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
  calc ∑ Φ with A ⊆ eff rep t Φ, w Φ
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

end Rounds

/-! ### The theorem over many rounds -/

section Main

variable [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ} {T : ℕ}

/-- **Representatives for one round**, vanishing when the round fails. -/
theorem exists_rep [Finite ι] {S : Submodule F2 (Q → F2)} {W t : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ)) :
    ∃ rep : Finset (Q ⊕ κ) → Q → F2, ∀ Ψ,
      (NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Ψ →
        rep Ψ + (errQ Ψ + (decS (HX *ᵥ errQ Ψ + errC Ψ)).2) ∈ S ∧
        ∀ A : Finset Q, (∀ x ∈ A, rep Ψ x ≠ 0) → Good HX G (20 * K + 1) Ψ A) ∧
      (¬ NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Ψ → rep Ψ = 0) := by
  classical
  have hW : ∀ Ψ, NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Ψ → ∃ y ∈ S, ∀ A : Finset Q,
      (∀ x ∈ A, (errQ Ψ + (decS (HX *ᵥ errQ Ψ + errC Ψ)).2 + y) x ≠ 0) →
        Good HX G (20 * K + 1) Ψ A :=
    fun Ψ hΨ => witnessed_of_noFracCluster hS0 hdist hkey hcol ht (fun C h1 h2 => hΨ C h1 h2)
      _ (hdecS _).1 (hdecS _).2
  choose! y hyS hyW using hW
  refine ⟨fun Ψ => if NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t Ψ then
    errQ Ψ + (decS (HX *ᵥ errQ Ψ + errC Ψ)).2 + y Ψ else 0, fun Ψ => ⟨fun hΨ => ?_, fun hΨ => ?_⟩⟩
  · simp only [hΨ, ↓reduceIte]
    refine ⟨?_, hyW Ψ hΨ⟩
    rw [add_comm (errQ Ψ + _) (y Ψ), add_assoc, vec_add_self, add_zero]
    exact hyS Ψ hΨ
  · simp [hΨ]

theorem pow_bound {q r : ℝ} (hq0 : 0 ≤ q) (hr0 : 0 ≤ r) (hr : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp ((n : ℝ) - 1) * (2 * q) ^ n / (1 - r) ≤ (2 * Real.exp 1 * q / (1 - r)) ^ n := by
  have h1r : 0 < 1 - r := by linarith
  have he : Real.exp ((n : ℝ) - 1) ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_natCast_mul, mul_one]
    exact Real.exp_le_exp.2 (by linarith)
  have hpow : (1 - r) ^ n ≤ 1 - r := pow_le_of_le_one h1r.le (by linarith) (by omega)
  calc Real.exp ((n : ℝ) - 1) * (2 * q) ^ n / (1 - r)
      ≤ Real.exp 1 ^ n * (2 * q) ^ n / (1 - r) := by gcongr
    _ ≤ Real.exp 1 ^ n * (2 * q) ^ n / (1 - r) ^ n := by
        gcongr
    _ = (2 * Real.exp 1 * q / (1 - r)) ^ n := by rw [div_pow, mul_pow, mul_pow]; ring

/-- **Single-shot decoding over many rounds of random noise** (a step toward
Fawzi–Grospellier–Leverrier, Theorem 1). Let `Δ` bound the column weights, `M = (1 + 2 K)(1 + Δ)`,
`Δ_G ≥ 1` the degrees of the cluster graph, `1 ≤ t` and `(1 + 2 K (Δ + 1)) t ≤ W`. Let the
spacetime faults `Φ ⊆ Fin T × (Q ⊕ κ)` of `T` rounds follow a local stochastic distribution with
qubit rates at most `p_Q` and syndrome-error rates at most `p_D`, and let `decS σ` be a stopped
state of the decoder from the observed syndrome `σ`. Put `ρ = 2 e q / (1 - 2 e Δ_G q)` and suppose
`2 e Δ_G q₀ < 1`, `2 e Δ_G q < 1`, `√ρ + √p_Q ≤ q₀^M`, `√p_D ≤ q₀^M` and `√p_D ≤ q^{20 K + 1}`.
Then there are representatives `resid t Φ` of the residuals such that:

* if no round before `t` fails (`NoFrac` of the effective faults), the physical residual after
  `t` rounds equals `resid t Φ` up to `S`;
* each round fails with probability at most `(|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`;
* for every `s ≤ T`, `resid s` is local stochastic with parameter `ρ`: every set `A` of qubits
  lies in its support with probability at most `ρ^{|A|}`. -/
theorem single_shot_rounds [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G K) (σ, 0) (decS σ) ∧ Terminal HX G K (decS σ))
    {w : Finset (Fin T × (Q ⊕ κ)) → ℝ} {p : Fin T × (Q ⊕ κ) → ℝ} (h : IsLocalStochastic w p)
    {pQ pD q₀ q : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (hρQ : Real.sqrt (2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q)) + Real.sqrt pQ ≤
      q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρD : Real.sqrt pD ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hqD : Real.sqrt pD ≤ q ^ (20 * K + 1)) :
    ∃ rep : Finset (Q ⊕ κ) → Q → F2,
      (∀ (Φ : Finset (Fin T × (Q ⊕ κ))) t',
        (∀ s < t', NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t (eff rep s Φ)) →
        phys HX decS t' Φ + resid rep t' Φ ∈ S) ∧
      (∀ s < T, ∑ Φ with ¬ NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t (eff rep s Φ), w Φ ≤
        (Fintype.card (Q ⊕ κ) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
          (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) ∧
      (∀ s ≤ T, ∀ A : Finset Q, ∑ Φ with ∀ x ∈ A, resid rep s Φ x ≠ 0, w Φ ≤
        (2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q)) ^ #A) := by
  classical
  obtain ⟨rep, hrep⟩ := exists_rep hS0 hdist hkey hcol ht decS hdecS
  set ρ := 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) with hρdef
  have hr0 : 0 ≤ 2 * Real.exp 1 * (ΔG : ℝ) * q := by positivity
  have hρ0 : 0 ≤ ρ := div_nonneg (by positivity) (by linarith)
  set rate : Q ⊕ κ → ℝ := Sum.elim (fun _ => Real.sqrt ρ + Real.sqrt pQ) (fun _ => Real.sqrt pD)
  have hle1 : ∀ (P : Finset (Fin T × (Q ⊕ κ)) → Prop) [DecidablePred P],
      ∑ Φ with P Φ, w Φ ≤ 1 := fun P _ =>
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => h.nonneg _).trans_eq
      h.sum_eq_one
  have hLS : ∀ s ≤ T, ∀ A : Finset Q,
      ∑ Φ with ∀ x ∈ A, resid rep s Φ x ≠ 0, w Φ ≤ ρ ^ #A := by
    intro s
    induction s with
    | zero =>
      intro _ A
      rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simpa using hle1 fun _ => True
      · have : (univ.filter fun Φ : Finset (Fin T × (Q ⊕ κ)) =>
            ∀ y ∈ A, resid rep 0 Φ y ≠ 0) = ∅ :=
          filter_eq_empty_iff.2 fun Φ _ hΦ => hΦ x hx (by simp [resid])
        rw [this, sum_empty]
        positivity
    | succ s ih =>
      intro hs A
      rcases A.eq_empty_or_nonempty with rfl | hA
      · simpa using hle1 fun _ => True
      have hlaw := isLocalStochastic_push h (eff rep s)
        (sum_eff_superset_le h hpQ0 hpD0 hρ0 hpQ hpD rep (by omega) (ih (by omega)))
      calc ∑ Φ with ∀ x ∈ A, resid rep (s + 1) Φ x ≠ 0, w Φ
          = ∑ B with ∀ x ∈ A, rep B x ≠ 0, push w (eff rep s) B :=
            (sum_push_filter w (eff rep s) fun B => ∀ x ∈ A, rep B x ≠ 0).symm
        _ ≤ ∑ B with Good HX G (20 * K + 1) B A, push w (eff rep s) B := by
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
  refine ⟨rep, fun Φ t' hgood => phys_add_resid_mem hS0 decS _ rep
    (fun Ψ hΨ => ((hrep Ψ).1 hΨ).1) Φ t' hgood, fun s hs => ?_, hLS⟩
  have hlaw := isLocalStochastic_push h (eff rep s)
    (sum_eff_superset_le h hpQ0 hpD0 hρ0 hpQ hpD rep hs (hLS s hs.le))
  have hlaw' : IsLocalStochastic (push w (eff rep s))
      (fun _ => q₀ ^ ((1 + 2 * K) * (1 + Δ))) := hlaw.mono fun l => by
    rcases l with x | k
    · exact hρQ
    · exact hρD
  rw [← sum_push_filter w (eff rep s) fun B => ¬ NoFrac HX G ((1 + 2 * K) * (1 + Δ)) t B]
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hlaw.nonneg _)
    (SimpleGraph.prob_exists_fracFaulty_connected_le (clusterGraph HX G)
      (M := (1 + 2 * K) * (1 + Δ))
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) hΔG hΔG1 ht1 hlaw'
      (pow_nonneg hq₀0 _) hq₀0 hq₀1 le_rfl hr₀)
  intro B hB
  simp only [mem_filter, mem_univ, true_and, NoFrac, not_forall, not_lt] at hB ⊢
  obtain ⟨C, h1, h2, h3⟩ := hB
  exact ⟨C, h1, h2, h3⟩

end Main

end SingleShotPerc
