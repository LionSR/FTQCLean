/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.GenericColumns

/-!
# Lower bounds from hook faults

An `X` fault on the ancilla of an `X`-check right after slot `k` spreads, through the remaining
`CNOT`s, to the data qubits of the slots after `k`. Every `X`-check of a round runs before every
`Z`-check of that round, so for every `Z`-supported parity this *hook* acts as the idle `X` faults
of that round on the data of the slots after `k` (`flip_hookX`).

A set of hooks and idle faults of one round whose data errors add up to a logical bit-flip pattern
is therefore an undetectable logical fault, and the parity lower bound applies: every decoder errs
on the logical `|0⟩` input with probability of order `(T + 1) p^⌈N/2⌉`, where `N` is the number of
faults (`tvR_depol_hooks_ge`, `ofSched_hook_lower`). A bad order of the `CNOT`s of a check thus
caps the circuit distance by the number of hooks needed to build a logical, whatever the code
distance.

## Main results

* `TVExtraction.flip_hookX`: the parities flipped by a hook.
* `TVExtraction.tvR_depol_hooks_ge`: the lower bound for every decoder from hooks and idle faults.
* `TVExtraction.ofSched_hook_lower`: the same for a fixed schedule of a CSS code.
* `TVExtraction.tvR_threshold_depol_hooks`, `TVExtraction.ofSched_hook_rounds`: the cluster upper
  bound and the hook lower bound for one reference syndrome.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction MinWeightConverse

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]

/-! ### The flips of a hook -/

theorem region_eq_sum_rho (w : Fin (circT S).numMeas → F2) (s : ℕ) (j : Qb V S.sh T) :
    region w s j = ∑ ℓ : MLabel V S.sh T, w (mIdx ℓ) * rho ℓ s j := by
  simp only [region, rho, mul_ite, mul_zero]

omit [Fintype V] in
theorem dotProduct_slotVec [Fintype V] (v : V → F2) (r : Fin (T + 1)) (a : Fin S.sh.nX)
    (P : Finset (Fin S.sh.W)) :
    v ⬝ᵥ slotVec S r a P = ∑ k ∈ P, zAt v (S.tX r a k) := by
  simp only [dotProduct, slotVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases S.tX r a k with
  | none => simp
  | some q => simp [zAt]

omit [DecidableEq V] in
theorem le_code_xs_iff (r : Fin (T + 1)) (a : Fin S.sh.nX) (k k' : Fin S.sh.W) :
    code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) + 1 ≤
        code (Sum.inl (r, Sum.inl (a, k')) : Slot V S.sh T) ↔
      k' ∈ upSlots S.sh.W (k.val + 1) := by
  simp only [upSlots, mem_filter, mem_univ, true_and, code_round, off_xs]
  omega

/-- The region, right after slot `k` of `X`-check `a`, on its ancilla: the region at the start of
the round on the data of the later slots. -/
theorem rho_xa_hook (ℓ : MLabel V S.sh T) (r : Fin (T + 1)) (a : Fin S.sh.nX) (k : Fin S.sh.W) :
    rho ℓ (code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) + 1) (xa r a) =
      (fun q => rho ℓ (S.sh.K * r.val) (dq q)) ⬝ᵥ slotVec S r a (upSlots S.sh.W (k.val + 1)) := by
  rw [dotProduct_slotVec]
  have hfilt : (univ.filter fun k' : Fin S.sh.W =>
      code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) + 1 ≤
        code (Sum.inl (r, Sum.inl (a, k')) : Slot V S.sh T)) = upSlots S.sh.W (k.val + 1) := by
    ext k'
    rw [mem_filter, le_code_xs_iff]
    simp
  rcases ℓ with ⟨r₂, b⟩ | q₀
  · rw [rho_zm_xa]
    by_cases hr : r ≤ r₂
    · rw [ite_eq_left hr, ← Finset.sum_filter, hfilt]
      refine Finset.sum_congr rfl fun k' _ => ?_
      congr 1
      funext q
      exact (rho_zm_dq_of_le hr b q).symm
    · rw [ite_eq_right hr]
      symm
      refine Finset.sum_eq_zero fun k' _ => ?_
      have h0 : (fun q => rho (S := S) (Sum.inl (r₂, b)) (S.sh.K * r.val) (dq q)) = 0 := by
        funext q
        rw [rho_zm_dq]
        refine Finset.sum_eq_zero fun k'' _ => ite_eq_right ?_
        rintro ⟨h1, -⟩
        rw [code_round] at h1
        have h2 := off_lt (Sum.inr (Sum.inl (b, k'')) : RSlot S.sh)
        have h3 : r₂.val + 1 ≤ r.val := by
          have := not_le.1 hr
          exact this
        have h4 : S.sh.K * (r₂.val + 1) ≤ S.sh.K * r.val := Nat.mul_le_mul_left _ h3
        rw [Nat.mul_succ] at h4
        omega
      rw [h0]
      cases S.tX r a k' <;> rfl
  · have hs1 : code (Sum.inl (r, Sum.inl (a, k)) : Slot V S.sh T) + 1 ≤ (T + 1) * S.sh.K := by
      rw [code_round]
      have h1 := off_lt (Sum.inl (a, k) : RSlot S.sh)
      have h2 : S.sh.K * (r.val + 1) ≤ S.sh.K * (T + 1) := Nat.mul_le_mul_left _ r.isLt
      rw [Nat.mul_succ] at h2
      rw [Nat.mul_comm (T + 1)]
      omega
    have hs2 : S.sh.K * r.val ≤ (T + 1) * S.sh.K := by
      rw [Nat.mul_comm (T + 1)]; exact Nat.mul_le_mul_left _ (by omega)
    rw [rho_fin_xa q₀ hs1]
    have e : (fun q => rho (S := S) (Sum.inr q₀ : MLabel V S.sh T) (S.sh.K * r.val) (dq q)) =
        fun q => if q = q₀ then 1 else 0 := funext fun q => rho_fin_dq q₀ hs2 q
    rw [e]
    simp_rw [ite_and]
    rw [← Finset.sum_filter, hfilt]
    refine Finset.sum_congr rfl fun k' _ => ?_
    cases S.tX r a k' with
    | none => simp [zAt]
    | some q => simp [zAt, eq_comm]

/-- **The flips of a hook.** For every `Z`-supported parity, an `X` fault on the ancilla of
`X`-check `a` right after slot `k` of round `r` acts as the idle `X` faults of round `r` on the
data of the slots after `k`. -/
theorem flip_hookX {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (a : Fin S.sh.nX) (k : Fin S.sh.W) :
    w ⬝ᵥ (faultModelT S).flipVec (.xg r a k (some .X) none) =
      dReg w r.val ⬝ᵥ slotVec S r a (upSlots S.sh.W (k.val + 1)) := by
  rw [flip_xg hw]
  simp only [oxBit, xBit, one_mul, zero_mul, add_zero]
  rw [region_eq_sum_rho]
  simp_rw [rho_xa_hook]
  have e : dReg w r.val = fun q => ∑ ℓ : MLabel V S.sh T, w (mIdx ℓ) *
      rho ℓ (S.sh.K * r.val) (dq q) := by
    funext q
    rw [← region_round_dq, region_eq_sum_rho]
  rw [e]
  simp only [dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-! ### Sets of hooks and idle faults -/

variable (S) in
/-- The hooks of round `r` after the slots `H` (an `X` fault on the ancilla of `X`-check `a`
right after slot `k`, for `(a, k) ∈ H`). -/
def hookSetAt (r : Fin (T + 1)) (H : Finset (Fin S.sh.nX × Fin S.sh.W)) :
    Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  H.image fun p => .xg r p.1 p.2 (some .X) none

variable (S) in
/-- The data error of the hooks `H` of round `r`. -/
def hookVec (r : Fin (T + 1)) (H : Finset (Fin S.sh.nX × Fin S.sh.W)) : V → F2 :=
  ∑ p ∈ H, slotVec S r p.1 (upSlots S.sh.W (p.2.val + 1))

variable (S) in
/-- The hooks `H` and the idle `X` faults on `Y` of round `r`. -/
def faultSetAt (r : Fin (T + 1)) (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V) :
    Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  hookSetAt S r H ∪ idleSetAt S r Y

omit [DecidableEq V] [Fintype V] in
theorem hook_injective (r : Fin (T + 1)) :
    Function.Injective fun p : Fin S.sh.nX × Fin S.sh.W =>
      (Mech.xg r p.1 p.2 (some .X) none : Mech V S.sh.nX S.sh.nZ S.sh.W T) := by
  intro p p' h
  obtain ⟨-, h1, h2, -⟩ := Mech.xg.inj h
  exact Prod.ext h1 h2

omit [Fintype V] in
theorem disjoint_hook_idle (r r' : Fin (T + 1)) (H : Finset (Fin S.sh.nX × Fin S.sh.W))
    (Y : Finset V) :
    Disjoint ((hookSetAt S r H).image (mechLoc (S := S.sh) (T := T)))
      ((idleSetAt S r' Y).image (mechLoc (S := S.sh) (T := T))) := by
  rw [Finset.disjoint_left]
  intro l hl hl'
  obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hl
  obtain ⟨ν, hν, he⟩ := mem_image.1 hl'
  obtain ⟨p, _, rfl⟩ := mem_image.1 hμ
  obtain ⟨q, _, rfl⟩ := mem_image.1 hν
  simp [mechLoc] at he

omit [Fintype V] in
theorem card_faultSetAt (r : Fin (T + 1)) (H : Finset (Fin S.sh.nX × Fin S.sh.W))
    (Y : Finset V) : (faultSetAt S r H Y).card = H.card + Y.card := by
  rw [faultSetAt, card_union_of_disjoint, hookSetAt, card_image_of_injective _ (hook_injective r),
    card_idleSetAt]
  rw [Finset.disjoint_left]
  intro μ hμ hμ'
  have := Finset.disjoint_left.1 (disjoint_hook_idle (S := S) r r H Y) (mem_image_of_mem _ hμ)
  exact this (mem_image_of_mem _ hμ')

omit [Fintype V] in
theorem mechLoc_injOn_faultSetAt (r : Fin (T + 1)) (H : Finset (Fin S.sh.nX × Fin S.sh.W))
    (Y : Finset V) :
    Set.InjOn (mechLoc (S := S.sh) (T := T))
      (faultSetAt S r H Y : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) := by
  intro μ hμ ν hν h
  simp only [faultSetAt, coe_union, Set.mem_union, mem_coe] at hμ hν
  rcases hμ with hμ | hμ <;> rcases hν with hν | hν
  · obtain ⟨p, _, rfl⟩ := mem_image.1 hμ
    obtain ⟨p', _, rfl⟩ := mem_image.1 hν
    simp only [mechLoc, Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, true_and] at h
    rw [Prod.ext h.1 h.2]
  · exact absurd (mem_image_of_mem _ hν) (Finset.disjoint_left.1
      (disjoint_hook_idle (S := S) r r H Y) (h ▸ mem_image_of_mem _ hμ))
  · exact absurd (mem_image_of_mem _ hμ) (Finset.disjoint_left.1
      (disjoint_hook_idle (S := S) r r H Y) (h.symm ▸ mem_image_of_mem _ hν))
  · exact mechLoc_injOn_idleSetAt r Y hμ hν h

omit [Fintype V] in
/-- Faults of different rounds sit at different locations. -/
theorem disjoint_faultSetAt {r r' : Fin (T + 1)} (h : r ≠ r')
    (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V) :
    Disjoint ((faultSetAt S r H Y).image (mechLoc (S := S.sh) (T := T)))
      ((faultSetAt S r' H Y).image (mechLoc (S := S.sh) (T := T))) := by
  rw [Finset.disjoint_left]
  intro l hl hl'
  obtain ⟨μ, hμ, rfl⟩ := mem_image.1 hl
  obtain ⟨ν, hν, he⟩ := mem_image.1 hl'
  have hr : ∀ {ρ : Fin (T + 1)} {κ}, κ ∈ faultSetAt S ρ H Y → (mechLoc κ).1 = ρ := by
    intro ρ κ hκ
    rcases mem_union.1 hκ with hκ | hκ
    · obtain ⟨p, _, rfl⟩ := mem_image.1 hκ; rfl
    · obtain ⟨q, _, rfl⟩ := mem_image.1 hκ; rfl
  exact h ((hr hμ).symm.trans ((congrArg Prod.fst he).symm.trans (hr hν)))

/-- The flips of a `Z`-supported parity by the hooks `H` and the idle faults on `Y` of round
`r`: the overlap of their data error with the data region of round `r`. -/
theorem sum_flip_faultSetAt {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V) :
    ∑ μ ∈ faultSetAt S r H Y, w ⬝ᵥ (faultModelT S).flipVec μ =
      dReg w r.val ⬝ᵥ (hookVec S r H + F2.indicator Y) := by
  have hd : Disjoint (hookSetAt S r H) (idleSetAt S r Y) := by
    rw [Finset.disjoint_left]
    intro μ hμ hμ'
    exact Finset.disjoint_left.1 (disjoint_hook_idle (S := S) r r H Y) (mem_image_of_mem _ hμ)
      (mem_image_of_mem _ hμ')
  rw [faultSetAt, sum_union hd, sum_flip_idleSetAt hw, hookSetAt,
    sum_image fun p _ p' _ h => hook_injective r h, dotProduct_add, hookVec, dotProduct_sum]
  congr 1
  · exact Finset.sum_congr rfl fun p _ => flip_hookX hw r p.1 p.2
  · rw [F2.sum_eq_dotProduct_indicator]

variable {O : Type} [Fintype O]

/-- **Hooks and idle faults of one round trigger no detector** if their data error commutes with
the `Z`-checks of every round. -/
theorem H_faultSetAt (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (r : Fin (T + 1))
    (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V)
    (hxZ : ∀ r' b, S.hZ r' b ⬝ᵥ (hookVec S r H + F2.indicator Y) = 0) :
    (memDemTM S E W).H *ᵥ F2.indicator (faultSetAt S r H Y) = 0 := by
  funext d
  rw [F2.mulVec_indicator_apply]
  change ∑ μ ∈ faultSetAt S r H Y, detRowE E d ⬝ᵥ (faultModelT S).flipVec μ = 0
  rw [sum_flip_faultSetAt (zSupp_detRowE E d)]
  by_cases hd : d ∈ E
  · simp only [detRowE, hd, ↓reduceIte, dReg_zero_mask, zero_dotProduct]
  · simp only [detRowE, hd, ↓reduceIte]
    exact dReg_detRow_dotProduct hxZ d r.val

/-- The observables flipped by the hooks and idle faults of round `r`. -/
theorem L_faultSetAt (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o)) (r : Fin (T + 1))
    (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V) :
    (memDemTM S E W).L *ᵥ F2.indicator (faultSetAt S r H Y) =
      fun o => dReg (W o) r.val ⬝ᵥ (hookVec S r H + F2.indicator Y) := by
  funext o
  rw [F2.mulVec_indicator_apply]
  change ∑ μ ∈ faultSetAt S r H Y, W o ⬝ᵥ (faultModelT S).flipVec μ = _
  rw [sum_flip_faultSetAt (hWz o)]

/-- **Hooks and idle faults of one round adding up to a logical bit flip form a logical fault of
the detector error model.** -/
theorem isLogical_faultSetAt (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o)) (r : Fin (T + 1))
    (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V)
    (hxZ : ∀ r' b, S.hZ r' b ⬝ᵥ (hookVec S r H + F2.indicator Y) = 0) {v : O → F2} (hv : v ≠ 0)
    (hWr : ∀ o, dReg (W o) r.val ⬝ᵥ (hookVec S r H + F2.indicator Y) = v o) :
    (memDemTM S E W).IsLogical (F2.indicator (faultSetAt S r H Y)) := by
  refine ⟨H_faultSetAt E W r H Y hxZ, fun h => hv (funext fun o => ?_)⟩
  rw [L_faultSetAt E W hWz r H Y] at h
  exact (hWr o).symm.trans (congrFun h o)

omit [Fintype V] [DecidableEq V] in
theorem hammingNorm_F2_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Finset ι) :
    hammingNorm (F2.indicator F) = F.card := by
  unfold hammingNorm
  congr 1
  ext i
  simp [F2.indicator_apply]

/-- **The circuit distance is at most the number of hooks and idle faults** adding up to a logical
bit flip. -/
theorem not_distGE_faultSetAt (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o)) (r : Fin (T + 1))
    (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V)
    (hxZ : ∀ r' b, S.hZ r' b ⬝ᵥ (hookVec S r H + F2.indicator Y) = 0) {v : O → F2} (hv : v ≠ 0)
    (hWr : ∀ o, dReg (W o) r.val ⬝ᵥ (hookVec S r H + F2.indicator Y) = v o) :
    ¬ (memDemTM S E W).DistGE (H.card + Y.card + 1) := fun hd => by
  have h := hd _ (isLogical_faultSetAt E W hWz r H Y hxZ hv hWr)
  rw [hammingNorm_F2_indicator, card_faultSetAt] at h
  omega

variable [DecidableEq O]

/-- **The lower bound for every decoder from hooks and idle faults.** Let the hooks `H` and the
idle `X` faults on `Y` of every round have a data error that commutes with the `Z`-checks of every
round and has overlap `v o ≠ 0` with the data region of observable `o`. For every decoder and
every reference syndrome `d₀` of the logical `|0⟩` input, under depolarizing noise of strength
`p ∈ [0, 1]`, the decoded law is at least `(1 - (1 - C(N, k) (p/16)^k (1 - p)^k)^(T+1)) / 2` away
from the Born law, with `N = |H| + |Y|` and `N ≤ 2k ≤ 2N`. -/
theorem tvR_depol_hooks_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (dec : Decoder (memDemTM S E W))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) (d, o) = 0)
    (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V)
    (hxZ : ∀ r r' b, S.hZ r' b ⬝ᵥ (hookVec S r H + F2.indicator Y) = 0)
    {v : O → F2} (hv : v ≠ 0)
    (hWr : ∀ o r, dReg (W o) r.val ⬝ᵥ (hookVec S r H + F2.indicator Y) = v o)
    {k : ℕ} (hk : H.card + Y.card ≤ 2 * k) (hkN : k ≤ H.card + Y.card) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (1 - (1 - ((H.card + Y.card).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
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
  have hL : ∀ r ∈ (univ : Finset (Fin (T + 1))),
      (memDemTM S E W).L *ᵥ F2.indicator (faultSetAt S r H Y) = v := by
    intro r _
    rw [L_faultSetAt E W hWz r H Y]
    funext o
    exact hWr o r
  have h := le_tvDist_mixedDecodedOutLaw_parity_pow_of_le _ _ _ dec _ d₀ 0 hdet'
    (σ := mechLoc (S := S.sh) (T := T)) (fun r => faultSetAt S r H Y) univ
    (fun r _ => mechLoc_injOn_faultSetAt r H Y) (fun r _ r' _ h => disjoint_faultSetAt h H Y) hv
    (fun r _ => H_faultSetAt E W r H Y (hxZ r)) hL (fun r _ => card_faultSetAt r H Y) hk hkN
    (r := p / 16) (p := p) (by positivity) (by linarith) hp0 hp1 (sum_fiber_mechLoc_le hp0)
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-- **The sharp cluster bound and the hook lower bound.** As `tvR_threshold_depol_rounds`, with
the lower bound of `tvR_depol_hooks_ge` for the same reference syndrome. -/
theorem tvR_threshold_depol_hooks (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
      ∀ (dec' : Decoder (memDemTM S E W)) (H : Finset (Fin S.sh.nX × Fin S.sh.W))
        (Y : Finset V), (∀ r r' b, S.hZ r' b ⬝ᵥ (hookVec S r H + F2.indicator Y) = 0) →
        ∀ {v : O → F2}, v ≠ 0 →
        (∀ o r, dReg (W o) r.val ⬝ᵥ (hookVec S r H + F2.indicator Y) = v o) →
        ∀ {k : ℕ}, H.card + Y.card ≤ 2 * k → k ≤ H.card + Y.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - ((H.card + Y.card).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) /
              2 ≤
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
    fun dec' H Y hxZ _ hv hWr _ hk hkN _ hp0' hp1' =>
    tvR_depol_hooks_ge B hB E W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) H Y hxZ hv hWr hk hkN hp0' hp1'⟩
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

/-! ### Fixed schedules -/

/-- The data error of the hooks `H` of a fixed schedule `sh`. -/
def sHookVec (sh : Sched V) (H : Finset (Fin sh.nX × Fin sh.W)) : V → F2 :=
  ∑ p ∈ H, sSlotVec sh p.1 (upSlots sh.W (p.2.val + 1))

/-- **Hooks cap the circuit distance of a fixed schedule.** Let the checks of the schedule `sh` of
a CSS code be orthogonal, let `zL` commute with the `X`-checks, and let the hooks `H` (an `X` fault
on the ancilla of `X`-check `a` right after slot `k`, for `(a, k) ∈ H`) together with idle `X`
faults on `Y` leave a data error commuting with the `Z`-checks and with odd overlap with `zL`.
There is one reference syndrome `d₀` of the logical `|0⟩` input for which, under depolarizing
noise of strength `p ∈ [0, 1]`, no decoder is closer to the Born law than
`(1 - (1 - C(N, k) (p/16)^k (1 - p)^k)^(T+1)) / 2`, with `N = |H| + |Y|` and `N ≤ 2k ≤ 2N`. -/
theorem ofSched_hook_lower (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0)
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0)
    (hxo : zL ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      ∀ (dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)) {k : ℕ},
        H.card + Y.card ≤ 2 * k → k ≤ H.card + Y.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - ((H.card + Y.card).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) /
              2 ≤
            tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
                (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
                (faultModelT (TSched.ofSched sh T)) dec d₀
                (vecMulVec (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))
                  (star (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))
                (depolWeight sh T p))
              (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
                (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh)))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := Unit)
    (circT (TSched.ofSched sh T)) measHermitian_circT
    (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
    (stateCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh))
    (detectorsTM_isDeterministic_B ⊥ (zSpan sh) (zSpan_le_dual_bot sh) ∅ _
      fun d _ => detCond_ofSched sh horth d)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE ∅ d))
  refine ⟨d₀, fun dec k hk hkN p hp0 hp1 => ?_⟩
  have h := tvR_depol_hooks_ge (S := TSched.ofSched sh T) (zSpan sh) (zSpan_le_dual_bot sh) ∅
    (fun _ : Unit => obsRow zL) (fun _ => zSupp_obsRow zL)
    (fun _ _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL a) dec d₀
    (hz (zeroInput_mem (S := sh) (T := T) _ _)) H Y
    (fun _ _ b => by erw [ofSched_hZ]; exact hxZ b) (v := fun _ => zL ⬝ᵥ (sHookVec sh H +
      F2.indicator Y)) (fun h => hxo (congrFun h ())) (fun _ _ => by rw [dReg_obsRow]; rfl) hk
    hkN hp0 hp1
  simp only [dReg_obsRow] at h
  exact h

/-- **The sharp threshold and the hook lower bound for a fixed schedule.** As `ofSched_rounds`,
with one reference syndrome `d₀` that also gives the lower bound of `ofSched_hook_lower`: if the
hooks `H` and the idle faults on `Y` add up to a logical bit flip, then on the logical `|0⟩` input
under depolarizing noise of strength `p ∈ [0, 1]` no decoder is closer to the Born law than
`(1 - (1 - C(N', k) (p/16)^k (1 - p)^k)^(T+1)) / 2`, with `N' = |H| + |Y|` and
`N' ≤ 2k ≤ 2N'`. -/
theorem ofSched_hook_rounds (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (N - 1) * max 1 (sh.W / 2) < D)
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0)
    (hxo : zL ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0)
    {dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
              (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelT (TSched.ofSched sh T)) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)) {k : ℕ},
        H.card + Y.card ≤ 2 * k → k ≤ H.card + Y.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - ((H.card + Y.card).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) /
              2 ≤
            tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
                (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
                (faultModelT (TSched.ofSched sh T)) dec' d₀
                (vecMulVec (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))
                  (star (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))
                (depolWeight sh T p))
              (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
                (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh)))) := by
  have hdist : (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE N :=
    distGE_hook ∅ _ univ (fun _ _ _ => Finset.notMem_empty _)
      (fun _ => ⟨zL, rfl, fun _ a => by rw [dotProduct_comm]; exact hzL a,
        fun x hx hz => hD x (fun b => by
          have h := hx b (mem_univ _)
          erw [ofSched_hZ] at h
          exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth a b) hN
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_hooks (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun _ : Unit => obsRow zL)
    (fun _ => zSupp_obsRow zL) (fun _ _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL a)
    hX hZ hN1 hdist hmin
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' k hk hkN p hp0 hp1 => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    simp only [dReg_obsRow] at h
    exact h
  · have h := hlow dec' H Y (fun _ _ b => by erw [ofSched_hZ]; exact hxZ b)
      (v := fun _ => zL ⬝ᵥ (sHookVec sh H + F2.indicator Y)) (fun h => hxo (congrFun h ()))
      (fun _ _ => by rw [dReg_obsRow]; rfl) hk hkN hp0 hp1
    simp only [dReg_obsRow] at h
    exact h

/-- **The circuit distance of a fixed schedule is at most the number of hooks and idle faults**
adding up to a logical bit flip. -/
theorem ofSched_not_distGE (sh : Sched V) (T : ℕ) (zL : V → F2)
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0)
    (hxo : zL ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0) :
    ¬ (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE
      (H.card + Y.card + 1) :=
  not_distGE_faultSetAt (S := TSched.ofSched sh T) ∅ (fun _ : Unit => obsRow zL)
    (fun _ => zSupp_obsRow zL) 0 H Y (fun _ b => by erw [ofSched_hZ]; exact hxZ b)
    (v := fun _ => zL ⬝ᵥ (sHookVec sh H + F2.indicator Y)) (fun h => hxo (congrFun h ()))
    (fun _ => by rw [dReg_obsRow]; rfl)

end TVExtraction
