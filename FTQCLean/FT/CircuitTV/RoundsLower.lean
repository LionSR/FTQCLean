/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.SharpEven
import FTQCLean.FT.ParityLower
import FTQCLean.FT.CircuitTV.ErrorSandwich

/-!
# A lower bound that grows with the number of rounds

The idle `X` faults at the start of round `r` on a logical `X` operator form a logical fault path
for every round `r`, provided the operator commutes with the `Z`-checks of every round and the
observables do not depend on the round. These paths sit at disjoint locations, so the parity
lower bound of `FT/ParityLower.lean` applies with one block per round. Under depolarizing noise,
no decoder of the `T`-round memory gets closer to the Born law than
`(1 - (1 - C(d, k) (p/16)^k (1 - p)^k)^(T+1)) / 2`. For small `p` this is about `(T + 1)` times
the one-round bound: the logical error grows linearly with the number of rounds.

## Main results

* `TVExtraction.region_round_dq`: the region of a mask at the start of round `r` on the data is
  its data region of round `r`.
* `TVExtraction.tvR_depol_rounds_ge`: the lower bound with one block per round.
* `TVExtraction.tvR_threshold_depol_rounds`: the sharp cluster bound together with it.
* `TVChain.memory_theta`, `TVChain.memoryX_theta`: the decoded error of the `T`-round memory is
  `Θ((T + 1) p^⌈d/2⌉)`, both bounds explicit.
* `TVChain.memory_rounds`, `TVChain.memoryX_rounds`: the `T`-round surface-code memory in both
  bases, and `memory_rounds_linear`, `memoryX_rounds_linear`: the bound
  `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(d, k) (p/16)^k (1 - p)^k`.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-! ### Regions at the start of a round -/

/-- The region of a `Z`-check readout of the same or a later round at the start of round `r₀`. -/
theorem rho_zm_dq_of_le {r₀ r : Fin (T + 1)} (hr : r₀.val ≤ r.val) (b : Fin S.sh.nZ) (q : V) :
    rho (S := S) (Sum.inl (r, b)) (S.sh.K * r₀.val) (dq q) = S.hZ r b q := by
  rw [rho_zm_dq, TSched.hZ]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle : S.sh.K * r₀.val ≤
      code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S.sh T) := by
    rw [code_round]; exact le_add_left (Nat.mul_le_mul_left _ hr)
  by_cases hq : S.tZ r b k = some q
  · rw [ite_eq_left ⟨hle, hq⟩, ite_eq_left hq]
  · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq]

/-- **The region at the start of round `r₀` on the data** is the data region of round `r₀`. -/
theorem region_round_dq (w : Fin (circT S).numMeas → F2) (r₀ : Fin (T + 1)) (q : V) :
    region w (S.sh.K * r₀.val) (dq q) = dReg w r₀.val q := by
  have hs : S.sh.K * r₀.val ≤ (T + 1) * S.sh.K := by
    rw [Nat.mul_comm (T + 1)]; exact Nat.mul_le_mul_left _ (by omega)
  have hreg : region w (S.sh.K * r₀.val) (dq q) =
      ∑ ℓ : MLabel V S.sh T, w (mIdx ℓ) * rho ℓ (S.sh.K * r₀.val) (dq q) := by
    simp only [region, rho, mul_ite, mul_zero]
  rw [hreg, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [dReg, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finPart]
  congr 1
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hr : r₀.val ≤ r.val
    · rw [rho_zm_dq_of_le hr, ite_eq_left hr]
    · have hK : 0 < S.sh.K := lt_of_le_of_lt (Nat.zero_le _)
        (off_lt (Sum.inr (Sum.inr (Sum.inr b)) : RSlot S.sh))
      have h0 := rho_zm_of_lt (S := S) hK (r₀ := r₀) (r := r) (by omega) b (dq q)
      rw [zero_add] at h0
      rw [h0, ite_eq_right hr, mul_zero, zero_mul]
  · simp only [rho_fin_dq _ hs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]

/-! ### Idle faults at the start of a round -/

variable (S) in
/-- The idle `X` faults at the start of round `r` on the data qubits of `X`. -/
def idleSetAt (r : Fin (T + 1)) (X : Finset V) : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  X.image fun q => .idle r q .X

omit [DecidableEq V] [Fintype V] in
theorem idleAt_injective (r : Fin (T + 1)) :
    Function.Injective fun q : V => (Mech.idle r q .X : Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  fun _ _ h => (Mech.idle.inj h).2.1

omit [Fintype V] in
theorem card_idleSetAt (r : Fin (T + 1)) (X : Finset V) : (idleSetAt S r X).card = X.card :=
  card_image_of_injective _ (idleAt_injective r)

omit [Fintype V] in
theorem mechLoc_injOn_idleSetAt (r : Fin (T + 1)) (X : Finset V) :
    Set.InjOn (mechLoc (S := S.sh) (T := T))
      (idleSetAt S r X : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) := by
  intro μ hμ ν hν h
  obtain ⟨a, _, rfl⟩ := mem_image.1 hμ
  obtain ⟨b, _, rfl⟩ := mem_image.1 hν
  simp only [mechLoc, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
  rw [h]

omit [Fintype V] in
/-- Idle faults of different rounds sit at different locations. -/
theorem disjoint_idleSetAt {r r' : Fin (T + 1)} (h : r ≠ r') (X : Finset V) :
    Disjoint ((idleSetAt S r X).image (mechLoc (S := S.sh) (T := T)))
      ((idleSetAt S r' X).image (mechLoc (S := S.sh) (T := T))) := by
  rw [Finset.disjoint_left]
  intro l hl hl'
  obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hl
  obtain ⟨ν, hν, he⟩ := mem_image.1 hl'
  obtain ⟨a, _, rfl⟩ := mem_image.1 hμ
  obtain ⟨b, _, rfl⟩ := mem_image.1 hν
  simp only [mechLoc, Prod.mk.injEq] at he
  exact h he.1.symm

/-- The flips of a `Z`-supported parity by the idle `X` faults of round `r` on `X`. -/
theorem sum_flip_idleSetAt {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (X : Finset V) :
    ∑ μ ∈ idleSetAt S r X, w ⬝ᵥ (faultModelT S).flipVec μ = ∑ q ∈ X, dReg w r.val q := by
  rw [idleSetAt, sum_image fun a _ b _ h => idleAt_injective r h]
  refine sum_congr rfl fun q _ => ?_
  rw [flip_idle hw]
  simp [xBit, region_round_dq]

/-- The data region of a comparison, in every round, is a sum of `Z`-checks. -/
theorem dReg_detRow_dotProduct {x : V → F2} (hx : ∀ r b, S.hZ r b ⬝ᵥ x = 0)
    (d : Fin (T + 2) × Fin S.sh.nZ) (r : ℕ) :
    dReg (detRow d : Fin (circT S).numMeas → F2) r ⬝ᵥ x = 0 := by
  obtain ⟨t, b⟩ := d
  simp only [detRow]
  split_ifs
  · rw [dReg_add, dReg_mZ, dReg_mZ, add_dotProduct]
    simp only [apply_ite (· ⬝ᵥ x), hx, zero_dotProduct, ite_self, add_zero]
  · rw [dReg_add, dReg_mZ, dReg_zero, add_dotProduct]
    simp only [apply_ite (· ⬝ᵥ x), hx, zero_dotProduct, ite_self, add_zero]
  · rw [dReg_add, dReg_sum, dReg_mZ, add_dotProduct]
    simp only [dReg_smul, dReg_mF, apply_ite (· ⬝ᵥ x), hx, zero_dotProduct, ite_self, add_zero]
    have e : ∑ q, S.hZ (Fin.last T) b q • (Pi.single q 1 : V → F2) = S.hZ (Fin.last T) b := by
      funext q'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e, hx]

/-- The data region of a comparison at round `r` only involves the `Z`-checks of the rounds
`≥ r`. -/
theorem dReg_detRow_dotProduct_of_ge {x : V → F2} {r : Fin (T + 1)}
    (hx : ∀ r' : Fin (T + 1), r.val ≤ r'.val → ∀ b, S.hZ r' b ⬝ᵥ x = 0)
    (d : Fin (T + 2) × Fin S.sh.nZ) :
    dReg (detRow d : Fin (circT S).numMeas → F2) r.val ⬝ᵥ x = 0 := by
  obtain ⟨t, b⟩ := d
  simp only [detRow]
  split_ifs with h1 h2
  · rw [dReg_add, dReg_mZ, dReg_mZ, add_dotProduct]
    simp only [apply_ite (· ⬝ᵥ x), zero_dotProduct]
    split_ifs with h3 h4 h4
    · rw [hx _ h3, hx _ h4, add_zero]
    · rw [hx _ h3, add_zero]
    · exact absurd (h4.trans (by simp)) h3
    · rw [add_zero]
  · rw [dReg_add, dReg_mZ, dReg_zero, add_dotProduct]
    simp only [apply_ite (· ⬝ᵥ x), zero_dotProduct, add_zero]
    split_ifs with h3
    · exact hx _ h3 b
    · rfl
  · rw [dReg_add, dReg_sum, dReg_mZ, add_dotProduct]
    simp only [dReg_smul, dReg_mF, apply_ite (· ⬝ᵥ x), zero_dotProduct]
    have e : ∑ q, S.hZ (Fin.last T) b q • (Pi.single q 1 : V → F2) = S.hZ (Fin.last T) b := by
      funext q'
      simp [Finset.sum_apply, Pi.single_apply]
    have hl := hx (Fin.last T) (by simpa using r.is_le) b
    rw [e, hl, ite_self, add_zero]

variable {O : Type} [Fintype O]

/-- **The idle `X` faults of round `r` trigger no detector** if `X` commutes with the `Z`-checks
of every round. -/
theorem H_idleSetAt (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    {X : Finset V} (hXZ : ∀ r b, S.hZ r b ⬝ᵥ F2.indicator X = 0) (r : Fin (T + 1)) :
    (memDemTM S E W).H *ᵥ F2.indicator (idleSetAt S r X) = 0 := by
  funext d
  rw [F2.mulVec_indicator_apply]
  change ∑ μ ∈ idleSetAt S r X, detRowE E d ⬝ᵥ (faultModelT S).flipVec μ = 0
  rw [sum_flip_idleSetAt (zSupp_detRowE E d), F2.sum_eq_dotProduct_indicator]
  by_cases hd : d ∈ E
  · simp only [detRowE, hd, ↓reduceIte, dReg_zero_mask, zero_dotProduct]
  · simp only [detRowE, hd, ↓reduceIte]
    exact dReg_detRow_dotProduct hXZ d r.val

/-- **The idle `X` faults of round `r` trigger no detector** if `X` is orthogonal to the data
region of round `r` of every comparison kept. -/
theorem H_idleSetAt_of (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) {X : Finset V} {r : Fin (T + 1)}
    (hH : ∀ d ∉ E, dReg (detRow d : Fin (circT S).numMeas → F2) r.val ⬝ᵥ F2.indicator X = 0) :
    (memDemTM S E W).H *ᵥ F2.indicator (idleSetAt S r X) = 0 := by
  funext d
  rw [F2.mulVec_indicator_apply]
  change ∑ μ ∈ idleSetAt S r X, detRowE E d ⬝ᵥ (faultModelT S).flipVec μ = 0
  rw [sum_flip_idleSetAt (zSupp_detRowE E d), F2.sum_eq_dotProduct_indicator]
  by_cases hd : d ∈ E
  · simp only [detRowE, hd, ↓reduceIte, dReg_zero_mask, zero_dotProduct]
  · simp only [detRowE, hd, ↓reduceIte]
    exact hH d hd

/-- **The observables flipped by the idle `X` faults of round `r`.** -/
theorem L_idleSetAt (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (W : O → Fin (circT S).numMeas → F2)
    (hWz : ∀ o, ZSupp (W o)) (X : Finset V) (r : Fin (T + 1)) :
    (memDemTM S E W).L *ᵥ F2.indicator (idleSetAt S r X) =
      fun o => dReg (W o) r.val ⬝ᵥ F2.indicator X := by
  funext o
  rw [F2.mulVec_indicator_apply]
  change ∑ μ ∈ idleSetAt S r X, W o ⬝ᵥ (faultModelT S).flipVec μ = _
  rw [sum_flip_idleSetAt (hWz o), F2.sum_eq_dotProduct_indicator]

variable [DecidableEq O]

/-- **A lower bound from the idle faults of a set of rounds.** Let `𝓑` be a set of rounds such
that, in each round `r ∈ 𝓑`, `X` is orthogonal to the data regions of the kept comparisons and has
overlap `v o` with the data region of observable `o`, with `v ≠ 0`. For every decoder and every
reference syndrome `d₀` of the logical `|0⟩` input, under depolarizing noise of strength
`p ∈ [0, 1]`, the decoded law is at least `(1 - (1 - C(|X|, k) (p/16)^k (1 - p)^k)^|𝓑|) / 2`
away from the Born law, for every `k` with `|X| ≤ 2k ≤ 2|X|`. -/
theorem tvR_depol_rounds_on_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (dec : Decoder (memDemTM S E W))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) (d, o) = 0)
    (𝓑 : Finset (Fin (T + 1))) {X : Finset V}
    (hH : ∀ r ∈ 𝓑, ∀ d ∉ E,
      dReg (detRow d : Fin (circT S).numMeas → F2) r.val ⬝ᵥ F2.indicator X = 0)
    {v : O → F2} (hv : v ≠ 0) (hWr : ∀ o, ∀ r ∈ 𝓑, dReg (W o) r.val ⬝ᵥ F2.indicator X = v o)
    {k : ℕ} (hk : X.card ≤ 2 * k) (hkX : k ≤ X.card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ 𝓑.card) / 2 ≤
      tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
          (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
            (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
        (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (zeroInput (S := S.sh) (T := T) B hB))) := by
  rw [zBornLaw_zeroInput]
  have hdet' : ∀ x, cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) x = if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circT ⊥ B hB (zeroInput_mem (S := S.sh) (T := T) B hB) E
        W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), zBornLaw_zeroInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
  have hL : ∀ r ∈ 𝓑, (memDemTM S E W).L *ᵥ F2.indicator (idleSetAt S r X) = v := by
    intro r hr
    rw [L_idleSetAt E W hWz X r]
    funext o
    exact hWr o r hr
  exact le_tvDist_mixedDecodedOutLaw_parity_pow_of_le _ _ _ dec _ d₀ 0 hdet'
    (σ := mechLoc (S := S.sh) (T := T)) (fun r => idleSetAt S r X) 𝓑
    (fun r _ => mechLoc_injOn_idleSetAt r X) (fun r _ r' _ h => disjoint_idleSetAt h X) hv
    (fun r hr => H_idleSetAt_of E W (hH r hr)) hL (fun r _ => card_idleSetAt r X) hk hkX
    (r := p / 16) (p := p) (by positivity) (by linarith) hp0 hp1 (sum_fiber_mechLoc_le hp0)

/-- **A lower bound that grows with the number of rounds.** Let `X` commute with the `Z`-checks of
every round and have odd overlap with the data region of an observable, and let the data regions
of the observables be the same in every round. For every decoder and every reference syndrome
`d₀` of the logical `|0⟩` input, under depolarizing noise of strength `p ∈ [0, 1]`, the decoded
law is at least `(1 - (1 - C(|X|, k) (p/16)^k (1 - p)^k)^(T+1)) / 2` away from the Born law, for
every `k` with `|X| ≤ 2k ≤ 2|X|`. -/
theorem tvR_depol_rounds_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (dec : Decoder (memDemTM S E W))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) (d, o) = 0)
    {X : Finset V} (hXZ : ∀ r b, S.hZ r b ⬝ᵥ F2.indicator X = 0)
    (hWr : ∀ o (r : Fin (T + 1)), dReg (W o) r.val = dReg (W o) 0) {o₁ : O}
    (ho : dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0) {k : ℕ} (hk : X.card ≤ 2 * k)
    (hkX : k ≤ X.card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
      tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
          (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
            (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
        (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (zeroInput (S := S.sh) (T := T) B hB))) := by
  rw [zBornLaw_zeroInput]
  have hdet' : ∀ x, cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) x = if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circT ⊥ B hB (zeroInput_mem (S := S.sh) (T := T) B hB) E
        W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), zBornLaw_zeroInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
  set v : O → F2 := fun o => dReg (W o) 0 ⬝ᵥ F2.indicator X
  have hv0 : v ≠ 0 := fun h => ho (congrFun h o₁)
  have hL : ∀ r ∈ (univ : Finset (Fin (T + 1))),
      (memDemTM S E W).L *ᵥ F2.indicator (idleSetAt S r X) = v := by
    intro r _
    rw [L_idleSetAt E W hWz X r]
    funext o
    rw [hWr o r]
  have h := le_tvDist_mixedDecodedOutLaw_parity_pow_of_le _ _ _ dec _ d₀ 0 hdet'
    (σ := mechLoc (S := S.sh) (T := T)) (fun r => idleSetAt S r X) univ
    (fun r _ => mechLoc_injOn_idleSetAt r X) (fun r _ r' _ h => disjoint_idleSetAt h X) hv0
    (fun r _ => H_idleSetAt E W hXZ r) hL (fun r _ => card_idleSetAt r X) hk hkX
    (r := p / 16) (p := p) (by positivity) (by linarith) hp0 hp1 (sum_fiber_mechLoc_le hp0)
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-- **The sharp cluster bound and a lower bound that grows with the number of rounds.** There is
one reference syndrome `d₀` for which both of the following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ)^N p^((N+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|0⟩` input under depolarizing noise of strength
  `p ∈ [0, 1]`, the decoded law is at least `(1 - (1 - C(|X|, k) (p/16)^k (1 - p)^k)^(T+1)) / 2`
  away from the Born law, for every `X` that commutes with the `Z`-checks of every round and has
  odd overlap with an observable, if the observables do not depend on the round, and every `k`
  with `|X| ≤ 2k ≤ 2|X|`. -/
theorem tvR_threshold_depol_rounds (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) {X : Finset V},
        (∀ r b, S.hZ r b ⬝ᵥ F2.indicator X = 0) →
        (∀ o (r : Fin (T + 1)), dReg (W o) r.val = dReg (W o) 0) →
        ∀ {o₁ : O}, dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card ≤ 2 * k →
        k ≤ X.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' _ hXZ hWr _ ho _ hk hkX _ hp0' hp1' =>
    tvR_depol_rounds_ge B hB E W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXZ hWr ho hk hkX hp0' hp1'⟩
  have hlaw : cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  exact qicCircuit_decoded_tv_le_random_ceil (circT S) (detectorsTM S E W) (faultModelT S)
    hmin.isClusterHalving (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hd
    hN1 _ d₀ (hz hψ) (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ))
    hw hp0 hp

/-- **The sharp cluster bound and the lower bound from a set of rounds.** As
`tvR_threshold_depol_rounds`, with the lower bound of `tvR_depol_rounds_on_ge`. -/
theorem tvR_threshold_depol_rounds_on (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) (𝓑 : Finset (Fin (T + 1))) {X : Finset V},
        (∀ r ∈ 𝓑, ∀ d ∉ E,
          dReg (detRow d : Fin (circT S).numMeas → F2) r.val ⬝ᵥ F2.indicator X = 0) →
        ∀ {v : O → F2}, v ≠ 0 → (∀ o, ∀ r ∈ 𝓑, dReg (W o) r.val ⬝ᵥ F2.indicator X = v o) →
        ∀ {k : ℕ}, X.card ≤ 2 * k → k ≤ X.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ 𝓑.card) / 2 ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' 𝓑 _ hH _ hv hWr _ hk hkX _ hp0' hp1' =>
    tvR_depol_rounds_on_ge B hB E W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) 𝓑 hH hv hWr hk hkX hp0' hp1'⟩
  have hlaw : cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  exact qicCircuit_decoded_tv_le_random_ceil (circT S) (detectorsTM S E W) (faultModelT S)
    hmin.isClusterHalving (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hd
    hN1 _ d₀ (hz hψ) (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ))
    hw hp0 hp

/-- **A lower bound that grows with the number of rounds, `X`-basis version.** Let `X` commute
with the `Z`-checks of every round and have odd overlap with the data region of an observable, and
let the data regions of the observables be the same in every round. For every decoder of the
Hadamard-conjugated circuit and every reference syndrome `d₀` of the logical `|+⟩` input, under
depolarizing noise of strength `p ∈ [0, 1]`, the decoded law is at least
`(1 - (1 - C(|X|, k) (p/16)^k (1 - p)^k)^(T+1)) / 2` away from the Born law, for every `k` with
`|X| ≤ 2k ≤ 2|X|`. -/
theorem tvRH_depol_rounds_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    (dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) (d, o) = 0)
    {X : Finset V} (hXZ : ∀ r b, S.hZ r b ⬝ᵥ F2.indicator X = 0)
    (hWr : ∀ o (r : Fin (T + 1)), dReg (W o) r.val = dReg (W o) 0) {o₁ : O}
    (ho : dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0) {k : ℕ} (hk : X.card ≤ 2 * k)
    (hkX : k ≤ X.card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
      tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
          (vecMulVec (plusInput S.sh T)
            (star (plusInput S.sh T))) (depolWeight S.sh T p))
        (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (plusInput S.sh T))) := by
  rw [xBornLaw_plusInput]
  have hdet' : ∀ x, cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) x = if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circHT ⊥ B hB (plusInput_mem (S := S.sh) (T := T) B hB) E
        W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), xBornLaw_plusInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
  set v : O → F2 := fun o => dReg (W o) 0 ⬝ᵥ F2.indicator X
  have hv0 : v ≠ 0 := fun h => ho (congrFun h o₁)
  have hL : ∀ r ∈ (univ : Finset (Fin (T + 1))),
      (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)).L *ᵥ
        F2.indicator (idleSetAt S r X) = v := by
    intro r _
    rw [dem_circHT (S := S) E W]
    erw [L_idleSetAt E W hWz X r]
    funext o
    rw [hWr o r]
  have h := le_tvDist_mixedDecodedOutLaw_parity_pow_of_le _ _ _ dec _ d₀ 0 hdet'
    (σ := mechLoc (S := S.sh) (T := T)) (fun r => idleSetAt S r X) univ
    (fun r _ => mechLoc_injOn_idleSetAt r X) (fun r _ r' _ h => disjoint_idleSetAt h X) hv0
    (fun r _ => by rw [dem_circHT (S := S) E W]; exact H_idleSetAt E W hXZ r) hL
    (fun r _ => card_idleSetAt r X) hk hkX
    (r := p / 16) (p := p) (by positivity) (by linarith) hp0 hp1 (sum_fiber_mechLoc_le hp0)
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-- **The sharp cluster bound and a lower bound that grows with the number of rounds,
`X`-basis version.** As `tvR_threshold_depol_rounds`, for the Hadamard-conjugated circuit on the
logical `|+⟩` input. -/
theorem tvRH_threshold_depol_rounds (B : LinearCode F2 V)
    (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))) {X : Finset V},
        (∀ r b, S.hZ r b ⬝ᵥ F2.indicator X = 0) →
        (∀ o (r : Fin (T + 1)), dReg (W o) r.val = dReg (W o) 0) →
        ∀ {o₁ : O}, dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card ≤ 2 * k →
        k ≤ X.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
            tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T)
                  (star (plusInput S.sh T))) (depolWeight S.sh T p))
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  have hdem := dem_circHT (S := S) E W
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circHT S) measHermitian_circHT (detectorsHTM S E W)
    (stateHCodeB (S := S.sh) (T := T) ⊥ B hB)
    (fun k => (deterministicCheck_hc _ isZInstr_circT (mem_stateHCodeB_hat ⊥ B hB) _).2
      (detectorsTM_isDeterministic_B ⊥ B hB E W hdet k))
    (fun k => (isCommutingCheck_hc _ isZInstr_circT _).2
      (isCommutingCheck_of_zSupp (zSupp_detRowE E k)))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' _ hXZ hWr _ ho _ hk hkX _ hp0' hp1' =>
    tvRH_depol_rounds_ge B hB E W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) hXZ hWr ho hk hkX hp0' hp1'⟩
  have hlaw : cleanObsLaw (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circHT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  refine qicCircuit_decoded_tv_le_random_ceil (circHT S) (detectorsHTM S E W)
    (faultModelHT S) hmin.isClusterHalving ?_ (one_le_memDelta _ _ _) ?_ hN1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ (hz hψ)) hw hp0 hp
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hd

/-- **A lower bound from the idle faults of a set of rounds, `X`-basis version.** As
`tvR_depol_rounds_on_ge`, for every decoder of the Hadamard-conjugated circuit and every
reference syndrome `d₀` of the logical `|+⟩` input, under depolarizing noise of strength
`p ∈ [0, 1]`, the decoded law is at least `(1 - (1 - C(|X|, k) (p/16)^k (1 - p)^k)^|𝓑|) / 2`
away from the Born law, for every `k` with `|X| ≤ 2k ≤ 2|X|`. -/
theorem tvRH_depol_rounds_on_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    (dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) (d, o) = 0)
    (𝓑 : Finset (Fin (T + 1))) {X : Finset V}
    (hH : ∀ r ∈ 𝓑, ∀ d ∉ E,
      dReg (detRow d : Fin (circT S).numMeas → F2) r.val ⬝ᵥ F2.indicator X = 0)
    {v : O → F2} (hv : v ≠ 0) (hWr : ∀ o, ∀ r ∈ 𝓑, dReg (W o) r.val ⬝ᵥ F2.indicator X = v o)
    {k : ℕ} (hk : X.card ≤ 2 * k) (hkX : k ≤ X.card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ 𝓑.card) / 2 ≤
      tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
          (vecMulVec (plusInput S.sh T)
            (star (plusInput S.sh T))) (depolWeight S.sh T p))
        (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (plusInput S.sh T))) := by
  rw [xBornLaw_plusInput]
  have hdet' : ∀ x, cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) x = if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circHT ⊥ B hB (plusInput_mem (S := S.sh) (T := T) B hB) E
        W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), xBornLaw_plusInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
  have hL : ∀ r ∈ 𝓑, (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)).L *ᵥ
      F2.indicator (idleSetAt S r X) = v := by
    intro r hr
    rw [dem_circHT (S := S) E W]
    erw [L_idleSetAt E W hWz X r]
    funext o
    exact hWr o r hr
  exact le_tvDist_mixedDecodedOutLaw_parity_pow_of_le _ _ _ dec _ d₀ 0 hdet'
    (σ := mechLoc (S := S.sh) (T := T)) (fun r => idleSetAt S r X) 𝓑
    (fun r _ => mechLoc_injOn_idleSetAt r X) (fun r _ r' _ h => disjoint_idleSetAt h X) hv
    (fun r hr => by rw [dem_circHT (S := S) E W]; exact H_idleSetAt_of E W (hH r hr))
    hL (fun r _ => card_idleSetAt r X) hk hkX
    (r := p / 16) (p := p) (by positivity) (by linarith) hp0 hp1 (sum_fiber_mechLoc_le hp0)

/-- **The sharp cluster bound and the lower bound from a set of rounds, `X`-basis version.** -/
theorem tvRH_threshold_depol_rounds_on (B : LinearCode F2 V)
    (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)))
        (𝓑 : Finset (Fin (T + 1))) {X : Finset V},
        (∀ r ∈ 𝓑, ∀ d ∉ E,
          dReg (detRow d : Fin (circT S).numMeas → F2) r.val ⬝ᵥ F2.indicator X = 0) →
        ∀ {v : O → F2}, v ≠ 0 → (∀ o, ∀ r ∈ 𝓑, dReg (W o) r.val ⬝ᵥ F2.indicator X = v o) →
        ∀ {k : ℕ}, X.card ≤ 2 * k → k ≤ X.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ 𝓑.card) / 2 ≤
            tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T) (star (plusInput S.sh T))) (depolWeight S.sh T p))
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  have hdem := dem_circHT (S := S) E W
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circHT S) measHermitian_circHT (detectorsHTM S E W)
    (stateHCodeB (S := S.sh) (T := T) ⊥ B hB)
    (fun k => (deterministicCheck_hc _ isZInstr_circT (mem_stateHCodeB_hat ⊥ B hB) _).2
      (detectorsTM_isDeterministic_B ⊥ B hB E W hdet k))
    (fun k => (isCommutingCheck_hc _ isZInstr_circT _).2
      (isCommutingCheck_of_zSupp (zSupp_detRowE E k)))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' 𝓑 _ hH _ hv hWr _ hk hkX _ hp0' hp1' =>
    tvRH_depol_rounds_on_ge B hB E W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) 𝓑 hH hv hWr hk hkX hp0' hp1'⟩
  have hlaw : cleanObsLaw (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circHT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  refine qicCircuit_decoded_tv_le_random_ceil (circHT S) (detectorsHTM S E W)
    (faultModelHT S) hmin.isClusterHalving ?_ (one_le_memDelta _ _ _) ?_ hN1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ (hz hψ)) hw hp0 hp
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hd

end TVExtraction

namespace TVChain

/-- `1 - (1 - a)^n ≥ n a / (1 + n a)` for `a ∈ [0, 1]`: at least `min(1, n a) / 2`. -/
theorem frac_le_one_sub_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    n * a / (1 + n * a) ≤ 1 - (1 - a) ^ n := by
  have hpos : 0 < 1 + n * a := by positivity
  have h1 : (1 - a) ^ n * (1 + a) ^ n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 + n * a ≤ (1 + a) ^ n := one_add_mul_le_pow (by linarith) n
  have h3 : (1 - a) ^ n * (1 + n * a) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) n)).trans h1
  rw [div_le_iff₀ hpos]
  nlinarith

/-- The one-round depolarizing weight `C(d, k) (p/16)^k (1 - p)^k` is at most `1` if `d ≤ 2k`. -/
theorem choose_mul_depol_le_one {d k : ℕ} (hk : d ≤ 2 * k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤ 1 := by
  have hc : (d.choose k : ℝ) ≤ 4 ^ k := by
    have h : d.choose k ≤ 4 ^ k :=
      (Nat.choose_le_two_pow d k).trans ((Nat.pow_le_pow_right (by norm_num) hk).trans
        (by rw [pow_mul]; norm_num))
    exact_mod_cast h
  have hq : (p / 16) ^ k * (1 - p) ^ k ≤ (1 / 16) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith))
      (by nlinarith) k
  calc (d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤ 4 ^ k * (1 / 16) ^ k :=
        mul_le_mul hc hq (by positivity) (by positivity)
    _ = (1 / 4) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)


/-! ### The surface-code memory -/

/-- **The logical error of the surface-code memory grows with the number of rounds.** For the
`T`-round `Z`-basis memory of the distance-`d` rotated surface code under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|0⟩` input closer to its Born law than
`(1 - (1 - C(d, k) (p/16)^k (1 - p)^k)^(T+1)) / 2`, for every `k` with `d ≤ 2k ≤ 2d`. The lower
bound is at least `min(1, (T + 1) C(d, k) (p/16)^k (1 - p)^k) / 4`: the logical error per round
is bounded below independently of `T`. -/
theorem memory_rounds (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T))
              (memDemTM (memSch d T) (memEs d T) (memWs d T)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)), ∀ {k : ℕ}, d ≤ 2 * k →
        k ≤ d →
        (1 - (1 - (d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d 0) d) (T := T) hp0 hp1
  have hM : Windows 0 T (fun _ => 0) (fun _ => 0) d := fun _ h1 h2 => absurd h2 (by omega)
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist := distGE_chainJoint hd hM
  rw [min_self] at hdist
  have e : (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
      (dReg (S := memSch d T) (memWs d T o) 0)) =
      fun o => dataZ (chainLog d 0 o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  have hdet : ∀ c ∉ memEs d T, DetCond (S := memSch d T) (patchZ d 0).dual (detRow c) :=
    cut_detCond (patchZ d 0).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_rounds (patchZ d 0) (patchZ_le_dual_bot d 0)
    cut_isSub (memEs d T) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec k hk hkd => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have hXZ : ∀ r b, (memSch d T).hZ r b ⬝ᵥ F2.indicator (patchCol d 0) = 0 := by
      intro r b
      rw [indicator_patchCol, cut_hZ]
      split_ifs
      · exact zero_dotProduct _
      · obtain ⟨⟨r', c⟩, rfl⟩ := finProdFinEquiv.surjective b
        exact hZ_dotProduct_xcolLow r' c 0 (Or.inr (by simp [chainR]))
    have hWr : ∀ o (r : Fin (T + 1)), dReg (S := memSch d T) (memWs d T o) r.val =
        dReg (memWs d T o) 0 := by
      rintro (j | j) r
      · exact j.elim0
      · simp only [memWs, chainW, dReg_obsRow]
    have ho : dReg (S := memSch d T) (memWs d T (.inr 0)) 0 ⬝ᵥ
        F2.indicator (patchCol d 0) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < 0 * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have hcard : (patchCol d 0).card = d := card_patchCol d 0 hd
    have h := hlow dec hXZ hWr ho (k := k) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **The logical error per round of the surface-code memory.** With
`a = C(d, k) (p/16)^k (1 - p)^k`, no decoder gets the logical `|0⟩` input of the `T`-round memory
closer to its Born law than `(T + 1) a / (2 (1 + (T + 1) a))`, which is at least
`min(1, (T + 1) a) / 4`; minimum-weight decoding reaches the sharp cluster bound. -/
theorem memory_rounds_linear (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T))
              (memDemTM (memSch d T) (memEs d T) (memWs d T)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)), ∀ {k : ℕ}, d ≤ 2 * k →
        k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  obtain ⟨d₀, hup, hlow⟩ := memory_rounds d T hd hp0 hp1
  refine ⟨d₀, hup, fun dec k hk hkd => le_trans ?_ (hlow dec hk hkd)⟩
  have ha0 : 0 ≤ (d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) k))
  have h := frac_le_one_sub_pow ha0 (choose_mul_depol_le_one hk hp0 hp1) (T + 1)
  rw [mul_comm 2, ← div_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- **The logical error of the surface-code `X`-memory grows with the number of rounds.** For the
`T`-round `X`-basis memory of the distance-`d` rotated surface code under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|+⟩` input closer to its Born law than
`(1 - (1 - C(d, k) (p/16)^k (1 - p)^k)^(T+1)) / 2`, for every `k` with `d ≤ 2k ≤ 2d`. The lower
bound is at least `min(1, (T + 1) C(d, k) (p/16)^k (1 - p)^k) / 4`: the logical error per round
is bounded below independently of `T`. -/
theorem memoryX_rounds (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T))
              (dem (circHT (memSch d T))
                (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
                (faultModelHT (memSch d T))).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))), ∀ {k : ℕ}, d ≤ 2 * k → k ≤ d →
        (1 - (1 - (d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d 0) d) (T := T) hp0 hp1
  have hM : Windows 0 T (fun _ => 0) (fun _ => 0) d := fun _ h1 h2 => absurd h2 (by omega)
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist := distGE_chainJoint hd hM
  rw [min_self] at hdist
  have e : (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
      (dReg (S := memSch d T) (memWs d T o) 0)) =
      fun o => dataZ (chainLog d 0 o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  have hdet : ∀ c ∉ memEs d T, DetCond (S := memSch d T) (patchZ d 0).dual (detRow c) :=
    cut_detCond (patchZ d 0).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_rounds (patchZ d 0) (patchZ_le_dual_bot d 0)
    cut_isSub (memEs d T) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec k hk hkd => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have hXZ : ∀ r b, (memSch d T).hZ r b ⬝ᵥ F2.indicator (patchCol d 0) = 0 := by
      intro r b
      rw [indicator_patchCol, cut_hZ]
      split_ifs
      · exact zero_dotProduct _
      · obtain ⟨⟨r', c⟩, rfl⟩ := finProdFinEquiv.surjective b
        exact hZ_dotProduct_xcolLow r' c 0 (Or.inr (by simp [chainR]))
    have hWr : ∀ o (r : Fin (T + 1)), dReg (S := memSch d T) (memWs d T o) r.val =
        dReg (memWs d T o) 0 := by
      rintro (j | j) r
      · exact j.elim0
      · simp only [memWs, chainW, dReg_obsRow]
    have ho : dReg (S := memSch d T) (memWs d T (.inr 0)) 0 ⬝ᵥ
        F2.indicator (patchCol d 0) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < 0 * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have hcard : (patchCol d 0).card = d := card_patchCol d 0 hd
    have h := hlow dec hXZ hWr ho (k := k) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **The logical error per round of the surface-code `X`-memory.** With
`a = C(d, k) (p/16)^k (1 - p)^k`, no decoder gets the logical `|+⟩` input of the `T`-round memory
closer to its Born law than `(T + 1) a / (2 (1 + (T + 1) a))`, which is at least
`min(1, (T + 1) a) / 4`; minimum-weight decoding reaches the sharp cluster bound. -/
theorem memoryX_rounds_linear (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T))
              (dem (circHT (memSch d T))
                (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
                (faultModelHT (memSch d T))).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))), ∀ {k : ℕ}, d ≤ 2 * k → k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) := by
  obtain ⟨d₀, hup, hlow⟩ := memoryX_rounds d T hd hp0 hp1
  refine ⟨d₀, hup, fun dec k hk hkd => le_trans ?_ (hlow dec hk hkd)⟩
  have ha0 : 0 ≤ (d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) k))
  have h := frac_le_one_sub_pow ha0 (choose_mul_depol_le_one hk hp0 hp1) (T + 1)
  rw [mul_comm 2, ← div_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- The number of fault mechanisms of the `T`-round memory of one patch is linear in `T`. -/
theorem card_mech_mem_le (d T : ℕ) :
    (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
      (rectSched (chainR d 0) d).nZ 4 T) : ℝ) ≤ 140 * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 := by
  have h : Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
      (rectSched (chainR d 0) d).nZ 4 T) =
      (T + 1) * (3 * ((0 * (d + 1) + d) * d) +
        16 * 4 * ((0 * (d + 1) + d + 1) * (d + 1)) +
        16 * 4 * ((0 * (d + 1) + d + 1) * (d + 1)) + 3 * ((0 * (d + 1) + d + 1) * (d + 1)) +
        4 * ((0 * (d + 1) + d + 1) * (d + 1))) + (0 * (d + 1) + d) * d := by
    refine (card_mech (S := rectSched (chainR d 0) d) (T := T)).trans ?_
    simp only [rectSched, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
      (rectSched (chainR d 0) d).nZ 4 T) ≤ 140 * (T + 1) * (d + 1) ^ 2 := by
    rw [h]
    have e1 : (0 * (d + 1) + d + 1) * (d + 1) = (d + 1) ^ 2 := by ring
    have e2 : (0 * (d + 1) + d) * d ≤ (d + 1) ^ 2 := by nlinarith
    rw [e1]
    generalize (0 * (d + 1) + d) * d = X at e2 ⊢
    generalize (d + 1) ^ 2 = Y at e2 ⊢
    have h3 : (T + 1) * X ≤ (T + 1) * Y := Nat.mul_le_mul_left _ e2
    have h4 : X ≤ (T + 1) * Y := e2.trans (Nat.le_mul_of_pos_left _ (by omega))
    nlinarith
  exact_mod_cast hn

/-- **The decoded error of the surface-code memory is `Θ((T + 1) p^⌈d/2⌉)`.** For the `T`-round
`Z`-basis memory of the distance-`d` rotated surface code under location-wise depolarizing noise
of strength `p` below threshold, there is one reference syndrome `d₀` for which, on the logical
`|0⟩` input, no decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(d, k) (p/16)^k (1 - p)^k` and `d ≤ 2k ≤ 2d`, while minimum-weight decoding is within
`140 (T + 1) (d + 1)^2 / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. Taking
`k = ⌈d/2⌉`, both are linear in the number of rounds and of order `p^⌈d/2⌉`. -/
theorem memory_theta (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)), ∀ {k : ℕ}, d ≤ 2 * k →
        k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
                (patchZ d 0) (patchZ_le_dual_bot d 0))))) ∧
      tvDist (mixedDecodedOutLaw (circT (memSch d T))
          (detectorsTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelT (memSch d T))
          (memDemTM (memSch d T) (memEs d T) (memWs d T)).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
              (patchZ_le_dual_bot d 0))
            (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
              (patchZ_le_dual_bot d 0))))
          (depolWeight (rectSched (chainR d 0) d) T p))
        (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
          (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
            (patchZ d 0) (patchZ_le_dual_bot d 0)))) ≤
        140 * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  obtain ⟨d₀, hup, hlow⟩ := memory_rounds_linear d T hd hp0 hp1
  refine ⟨d₀, hlow, ?_⟩
  refine (hup (zeroInput_mem (S := rectSched (chainR d 0) d) (T := T) _ _)
    (zeroInput_norm _ _) hp).trans ?_
  gcongr
  exact card_mech_mem_le d T

/-- **The decoded error of the surface-code `X`-memory is `Θ((T + 1) p^⌈d/2⌉)`.** For the `T`-round
`X`-basis memory of the distance-`d` rotated surface code under location-wise depolarizing noise
of strength `p` below threshold, there is one reference syndrome `d₀` for which, on the logical
`|+⟩` input, no decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(d, k) (p/16)^k (1 - p)^k` and `d ≤ 2k ≤ 2d`, while minimum-weight decoding is within
`140 (T + 1) (d + 1)^2 / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. Taking
`k = ⌈d/2⌉`, both are linear in the number of rounds and of order `p^⌈d/2⌉`. -/
theorem memoryX_theta (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ dec : Decoder (dem (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))), ∀ {k : ℕ}, d ≤ 2 * k → k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T)))) ∧
      tvDist (mixedDecodedOutLaw (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))
          (dem (circHT (memSch d T))
            (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
            (faultModelHT (memSch d T))).minWeightDecoder d₀
          (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
            (star (plusInput (rectSched (chainR d 0) d) T)))
          (depolWeight (rectSched (chainR d 0) d) T p))
        (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
          (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) ≤
        140 * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  obtain ⟨d₀, hup, hlow⟩ := memoryX_rounds_linear d T hd hp0 hp1
  refine ⟨d₀, hlow, ?_⟩
  refine (hup (plusInput_mem (S := rectSched (chainR d 0) d) (T := T) _ _)
    plusInput_norm hp).trans ?_
  gcongr
  exact card_mech_mem_le d T

end TVChain
