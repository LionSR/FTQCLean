/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Depolarizing
import FTQCLean.FT.CircuitMemory.TimeVarying.GenericDistance

/-!
# Fault sets without syndrome

Three kinds of faults of the time-varying extraction circuit build the logical operators of its
detector error model.

* An idle `X` fault on a data qubit at the start of round `r` flips a parity `w` of `Z`-type
  measurements by the value of the data region `dReg w r` on this qubit.
* A *hook*, an `X` fault on the ancilla of an `X`-check after slot `k`, spreads to the data qubits
  of the later slots: it acts as the idle faults of the same round on these qubits.
* A readout error of a `Z`-check in round `r` flips the parities that contain this readout.

So hooks `H` and idle faults on `Y` in one round act as the data error `hookVec S r H + 1_Y`
(`sum_flip_faultSetAt`): they trigger no detector if this error commutes with the checks, and flip
the observables that it anticommutes with. The readout errors of one check in the rounds
`m0, …, m1` are seen only by the comparisons at the ends of the window (`sum_detRow_roZ_window`).

## Main definitions

* `TVExtraction.idleSetAt`, `TVExtraction.hookSetAt`, `TVExtraction.faultSetAt`: idle faults, hooks
  and both, in one round.
* `TVExtraction.roZSet`: the readout errors of a check in a set of rounds.

## Main results

* `TVExtraction.region_round_dq`: the region of a parity at the start of round `r` is `dReg w r`.
* `TVExtraction.flip_hookX`: the parities flipped by a hook.
* `TVExtraction.H_faultSetAt`, `TVExtraction.L_faultSetAt`: the detectors and observables flipped by
  hooks and idle faults of one round.
* `TVExtraction.isLogical_roZSet`: the timelike logical.
-/

open Finset Matrix FlatCircuit CSSExtraction

theorem F2.mulVec_indicator_apply {D ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix D ι F2) (F : Finset ι) (d : D) :
    (M *ᵥ F2.indicator F) d = ∑ μ ∈ F, M d μ := by
  simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext
  simp

theorem F2.sum_eq_dotProduct_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → F2)
    (X : Finset ι) : ∑ q ∈ X, v q = v ⬝ᵥ F2.indicator X := by
  simp only [dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  congr 1
  ext
  simp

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

/-- The flips of a `Z`-supported parity by the idle `X` faults of round `r` on `X`. -/
theorem sum_flip_idleSetAt {w : Fin (circT S).numMeas → F2} (hw : ZSupp w) (r : Fin (T + 1))
    (X : Finset V) :
    ∑ μ ∈ idleSetAt S r X, w ⬝ᵥ (faultModelT S).flipVec μ = ∑ q ∈ X, dReg w r.val q := by
  rw [idleSetAt, sum_image fun a _ b _ h => idleAt_injective r h]
  refine sum_congr rfl fun q _ => ?_
  rw [flip_idle hw]
  simp [xBit, region_round_dq]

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

/-! ### The flips of a hook -/

/-- The upper slots `k' ≥ j` of a check. -/
def upSlots (W j : ℕ) : Finset (Fin W) := univ.filter fun k' => j ≤ k'.val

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

omit [Fintype V] in
theorem hookVec_empty (r : Fin (T + 1)) : hookVec S r ∅ = 0 := sum_empty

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

/-- **Hooks and idle faults of round `r` trigger no detector** if their data error is orthogonal to
the data region of round `r` of every comparison kept. -/
theorem H_faultSetAt {E : Finset (Fin (T + 2) × Fin S.sh.nZ)}
    {W : O → Fin (circT S).numMeas → F2} {r : Fin (T + 1)}
    {H : Finset (Fin S.sh.nX × Fin S.sh.W)} {Y : Finset V}
    (hH : ∀ d ∉ E, dReg (detRow d : Fin (circT S).numMeas → F2) r.val ⬝ᵥ
      (hookVec S r H + F2.indicator Y) = 0) :
    (memDemTM S E W).H *ᵥ F2.indicator (faultSetAt S r H Y) = 0 := by
  funext d
  rw [F2.mulVec_indicator_apply]
  change ∑ μ ∈ faultSetAt S r H Y, detRowE E d ⬝ᵥ (faultModelT S).flipVec μ = 0
  rw [sum_flip_faultSetAt (zSupp_detRowE E d)]
  by_cases hd : d ∈ E
  · simp only [detRowE, hd, ↓reduceIte, dReg_zero, zero_dotProduct]
  · simp only [detRowE, hd, ↓reduceIte]
    exact hH d hd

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

/-! ### Readout errors of one check -/

/-- The rounds `m0, …, m1`. -/
def window (T m0 m1 : ℕ) : Finset (Fin (T + 1)) :=
  univ.filter fun r => m0 ≤ r.val ∧ r.val ≤ m1

theorem card_window {m0 m1 : ℕ} (hm1 : m1 ≤ T) :
    (window T m0 m1).card = m1 + 1 - m0 := by
  rw [← card_map Fin.valEmbedding, show (window T m0 m1).map Fin.valEmbedding = Icc m0 m1 from ?_,
    Nat.card_Icc]
  ext x
  simp only [window, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Icc]
  exact ⟨fun ⟨r, h, e⟩ => e ▸ h, fun h => ⟨⟨x, by omega⟩, h, rfl⟩⟩

variable (S) in
/-- The readout errors of check `b` in the rounds of `R`. -/
def roZSet (b : Fin S.sh.nZ) (R : Finset (Fin (T + 1))) :
    Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  R.image fun r => .roZ r b

omit [DecidableEq V] [Fintype V] in
theorem roZ_injective (b : Fin S.sh.nZ) :
    Function.Injective (fun r : Fin (T + 1) => (Mech.roZ r b : Mech V S.sh.nX S.sh.nZ S.sh.W T)) :=
  fun _ _ h => (Mech.roZ.inj h).1

omit [Fintype V] in
theorem card_roZSet (b : Fin S.sh.nZ) (R : Finset (Fin (T + 1))) :
    (roZSet S b R).card = R.card :=
  card_image_of_injective _ (roZ_injective b)

omit [Fintype V] in
/-- The readout errors of a check in the rounds `m0, …, m1` are `m1 + 1 - m0` faults. -/
theorem card_roZSet_window (b : Fin S.sh.nZ) {m0 m1 : ℕ} (hm1 : m1 ≤ T) :
    (roZSet S b (window T m0 m1)).card = m1 + 1 - m0 := by
  rw [card_roZSet, card_window hm1]

omit [Fintype V] in
theorem mechLoc_injOn_roZSet (b : Fin S.sh.nZ) (R : Finset (Fin (T + 1))) :
    Set.InjOn (mechLoc (S := S.sh) (T := T))
      (roZSet S b R : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) := by
  intro μ hμ ν hν h
  obtain ⟨a, _, rfl⟩ := mem_image.1 hμ
  obtain ⟨c, _, rfl⟩ := mem_image.1 hν
  simp only [mechLoc, Prod.mk.injEq] at h
  rw [h.1]

theorem window_arith {t m0 m1 : ℕ} (hm : m0 ≤ m1) :
    (if m0 ≤ t ∧ t ≤ m1 then (1 : F2) else 0) +
        (if 0 < t ∧ m0 ≤ t - 1 ∧ t - 1 ≤ m1 then 1 else 0) =
      if t = m0 ∨ t = m1 + 1 then 1 else 0 := by
  by_cases h1 : m0 ≤ t ∧ t ≤ m1 <;> by_cases h2 : 0 < t ∧ m0 ≤ t - 1 ∧ t - 1 ≤ m1 <;>
    by_cases h3 : t = m0 ∨ t = m1 + 1 <;> simp only [h1, h2, h3, ↓reduceIte] <;>
    first | decide | (exfalso; omega)

/-- **A comparison sees the readout errors of a window only at its ends.** The comparison
`(t, b')` flips under the readout errors of check `b` in rounds `m0, …, m1` (`m1 < T`) iff
`b' = b` and `t` is `m0` or `m1 + 1`. -/
theorem sum_detRow_roZ_window (t : Fin (T + 2)) (b b' : Fin S.sh.nZ) {m0 m1 : ℕ} (hm : m0 ≤ m1)
    (hm1 : m1 < T) :
    ∑ r ∈ window T m0 m1, (detRow (t, b') : Fin (circT S).numMeas → F2) (mIdx (Sum.inl (r, b))) =
      if b' = b ∧ (t.val = m0 ∨ t.val = m1 + 1) then 1 else 0 := by
  by_cases hb : b' = b
  · subst hb
    simp only [true_and]
    by_cases ht : t.val ≤ T
    · simp only [detRow, ht, ↓reduceDIte, Pi.add_apply, mZ_apply_inl, and_true]
      rw [sum_add_distrib]
      have e1 : ∑ r ∈ window T m0 m1, (if r = (⟨t.val, by omega⟩ : Fin (T + 1)) then (1 : F2)
          else 0) = if m0 ≤ t.val ∧ t.val ≤ m1 then 1 else 0 := by
        rw [sum_ite_eq']
        simp [window]
      have e2 : ∑ r ∈ window T m0 m1, (if h' : 0 < t.val then
          (mZ ⟨t.val - 1, by omega⟩ b' : Fin (circT S).numMeas → F2) else 0)
            (mIdx (Sum.inl (r, b'))) =
          if 0 < t.val ∧ m0 ≤ t.val - 1 ∧ t.val - 1 ≤ m1 then 1 else 0 := by
        by_cases h0 : 0 < t.val
        · simp only [h0, ↓reduceDIte, mZ_apply_inl, and_true, true_and]
          rw [sum_ite_eq']
          simp [window]
        · simp [h0]
      rw [e1, e2, window_arith hm]
    · have htT : t.val = T + 1 := by omega
      simp only [detRow, ht, ↓reduceDIte, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        mF_apply_inl, smul_zero, sum_const_zero, zero_add, mZ_apply_inl, and_true]
      rw [sum_ite_eq']
      simp only [window, mem_filter, mem_univ, true_and, Fin.val_last]
      split_ifs <;> first | rfl | (exfalso; omega)
  · have h0 : ∀ r : Fin (T + 1),
        (detRow (t, b') : Fin (circT S).numMeas → F2) (mIdx (Sum.inl (r, b))) = 0 := by
      intro r
      simp only [detRow]
      split_ifs <;> simp [mZ_apply_inl, mF_apply_inl, Finset.sum_apply, Ne.symm hb]
    simp only [h0, sum_const_zero, hb, false_and, ↓reduceIte]

/-- **The timelike logical.** If the comparisons of check `b` at rounds `m0` and `m1 + 1`
(`m1 < T`) are excluded and the observable `W o₁` reads check `b` an odd number of times in the
rounds `m0, …, m1`, then the readout errors of `b` in these rounds trigger no detector and flip
`W o₁`. -/
theorem isLogical_roZSet (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o)) (b : Fin S.sh.nZ)
    {m0 m1 : ℕ} (hm : m0 ≤ m1) (hm1 : m1 < T) (hE0 : ∀ t : Fin (T + 2), t.val = m0 → (t, b) ∈ E)
    (hE1 : ∀ t : Fin (T + 2), t.val = m1 + 1 → (t, b) ∈ E) {o₁ : O}
    (ho : ∑ r ∈ window T m0 m1, W o₁ (mIdx (Sum.inl (r, b))) ≠ 0) :
    (memDemTM S E W).IsLogical (F2.indicator (roZSet S b (window T m0 m1))) := by
  refine ⟨funext fun dd => ?_, fun h => ho ?_⟩
  · rw [F2.mulVec_indicator_apply]
    change ∑ μ ∈ roZSet S b (window T m0 m1), detRowE E dd ⬝ᵥ (faultModelT S).flipVec μ = 0
    rw [roZSet, sum_image fun r _ r' _ h => roZ_injective b h]
    simp_rw [flip_roZ (zSupp_detRowE E dd)]
    obtain ⟨t, b'⟩ := dd
    by_cases hE : (t, b') ∈ E
    · simp only [detRowE, hE, ↓reduceIte, Pi.zero_apply, sum_const_zero]
    · simp only [detRowE, hE, ↓reduceIte]
      rw [sum_detRow_roZ_window t b b' hm hm1, ite_eq_right_iff]
      rintro ⟨rfl, h | h⟩
      · exact absurd (hE0 t h) hE
      · exact absurd (hE1 t h) hE
  · have h1 := congrFun h o₁
    rw [F2.mulVec_indicator_apply] at h1
    change ∑ μ ∈ roZSet S b (window T m0 m1), W o₁ ⬝ᵥ (faultModelT S).flipVec μ = 0 at h1
    rwa [roZSet, sum_image fun r _ r' _ h => roZ_injective b h,
      sum_congr rfl fun r _ => flip_roZ (hWz o₁) r b] at h1

end TVExtraction
