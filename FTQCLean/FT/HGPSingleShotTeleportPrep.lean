/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotTeleportDefect
import FTQCLean.FT.HGPSingleShotTeleportLogicalLaw

/-!
# Chains of teleported gates with prepared initial blocks
-/

open Finset Matrix ConstantOverheadCircuit

namespace SingleShotBlocks

variable {B T : ℕ}

section Init

variable {Ni : ℕ}

/-- **The placement of the initial pair `j`**: the qubit `q` of the first (second) block of the
pair sits on the data location of qubit `q` of block `i₁ j` (`i₂ j`) at the first time step of
round `0`. -/
def initPl {P D : Type*} {S : ℕ} (hT : 0 < T) (i₁ i₂ : Fin Ni → Fin B) (j : Fin Ni)
    (o : P ⊕ P) : ExtLoc (Fin B × P) D S T :=
  .inl ((Sum.elim (fun _ => i₁ j) (fun _ => i₂ j) o, Sum.elim id id o), 0, ⟨0, hT⟩)

variable {Q : Type*}

/-- **The initial errors of the blocks**: block `i` holds the first half `f₁ j` of every pair
`j` with `i₁ j = i` and the second half `f₂ j` of every pair with `i₂ j = i`. -/
def initBlock (i₁ i₂ : Fin Ni → Fin B) {V : Type*} [AddCommMonoid V] (f₁ f₂ : Fin Ni → V)
    (i : Fin B) : V :=
  ∑ j, ((if i₁ j = i then f₁ j else 0) + (if i₂ j = i then f₂ j else 0))

theorem initBlock_apply (i₁ i₂ : Fin Ni → Fin B) {X V : Type*} [AddCommMonoid V]
    (f₁ f₂ : Fin Ni → X → V) (i : Fin B) (x : X) :
    initBlock i₁ i₂ f₁ f₂ i x = initBlock i₁ i₂ (fun j => f₁ j x) (fun j => f₂ j x) i := by
  simp only [initBlock, Finset.sum_apply, Pi.add_apply, apply_ite (fun f : X → V => f x),
    Pi.zero_apply]

variable [Fintype Q] [DecidableEq Q]

/-- **The flips injected by the initial pairs** `g j` along `initPl`. -/
def initInj {κ : Type*} [DecidableEq κ] {S : ℕ} (hT : 0 < T) (i₁ i₂ : Fin Ni → Fin B)
    (g : Fin Ni → Q ⊕ Q → F2) :
    ExtLoc (Fin B × Q) (Fin B × κ) S T → F2 :=
  ∑ j, fun e => ∑ o with initPl hT i₁ i₂ j o = e, g j o

theorem initInj_inl {κ : Type*} [DecidableEq κ] {S : ℕ} (hT : 0 < T) (i₁ i₂ : Fin Ni → Fin B)
    (g : Fin Ni → Q ⊕ Q → F2) (i : Fin B) (q : Q) (k : Fin (S + 1)) (t : Fin T) :
    initInj (κ := κ) hT i₁ i₂ g (.inl ((i, q), k, t)) =
      if k = 0 then (if t = ⟨0, hT⟩ then
        initBlock i₁ i₂ (fun j (q : Q) => g j (Sum.inl q)) (fun j (q : Q) => g j (Sum.inr q)) i q
        else 0)
      else 0 := by
  unfold initInj initBlock
  rw [Finset.sum_apply, Finset.sum_apply]
  split_ifs with hk ht
  · subst hk ht
    refine sum_congr rfl fun j _ => ?_
    rw [sum_filter, Fintype.sum_sum_type]
    simp only [initPl, Sum.inl.injEq, Prod.mk.injEq, Sum.elim_inl, Sum.elim_inr, id, and_true,
      Pi.add_apply]
    by_cases h1 : i₁ j = i <;> by_cases h2 : i₂ j = i <;> simp [h1, h2]
  · refine sum_eq_zero fun j _ => sum_eq_zero fun o ho => ?_
    simp only [mem_filter, initPl, Sum.inl.injEq, Prod.mk.injEq] at ho
    exact absurd ho.2.2.2.symm ht
  · refine sum_eq_zero fun j _ => sum_eq_zero fun o ho => ?_
    simp only [mem_filter, initPl, Sum.inl.injEq, Prod.mk.injEq] at ho
    exact absurd ho.2.2.1.symm hk

theorem initInj_inr {κ : Type*} [DecidableEq κ] {S : ℕ} (hT : 0 < T) (i₁ i₂ : Fin Ni → Fin B)
    (g : Fin Ni → Q ⊕ Q → F2) (c : (Fin B × κ) × Fin T ⊕ Fin B × Q) :
    initInj (κ := κ) (S := S) hT i₁ i₂ g (.inr c) = 0 := by
  unfold initInj
  rw [Finset.sum_apply]
  refine sum_eq_zero fun j _ => sum_eq_zero fun o ho => ?_
  simp [initPl] at ho

theorem roundFlip_initInj {κ : Type*} [DecidableEq κ] {S : ℕ} (hT : 0 < T) (i₁ i₂ : Fin Ni → Fin B)
    (g : Fin Ni → Q ⊕ Q → F2) (iq : Fin B × Q) (t : Fin T) :
    roundFlip (initInj (κ := κ) (S := S) hT i₁ i₂ g) iq t =
      if t = ⟨0, hT⟩ then
        initBlock i₁ i₂ (fun j (q : Q) => g j (Sum.inl q)) (fun j (q : Q) => g j (Sum.inr q)) iq.1
          iq.2
      else 0 := by
  obtain ⟨i, q⟩ := iq
  unfold roundFlip
  simp only [initInj_inl, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

/-- The initial pairs flip no outcome. -/
theorem bitVec_initInj {κ : Type*} [DecidableEq κ] {S : ℕ} (hT : 0 < T) (i₁ i₂ : Fin Ni → Fin B)
    (HX : Matrix (Fin B × κ) (Fin B × Q) F2) (τ : Fin B × κ → Fin B × Q → Fin S)
    (g : Fin Ni → Q ⊕ Q → F2) (c : (Fin B × κ) × Fin T) :
    bitVec HX τ (initInj hT i₁ i₂ g) (.inr c) = 0 := by
  simp only [bitVec, initInj_inr, add_zero]
  refine sum_eq_zero fun q _ => ?_
  rw [sum_eq_zero fun k hk => ?_, mul_zero]
  rw [initInj_inl, ite_eq_right_iff]
  intro h
  have := (mem_filter.1 hk).2
  rw [h] at this
  exact absurd this (Nat.not_lt_zero _)

end Init

namespace TeleChain

variable {Nt : ℕ} (C : TeleChain B T Nt)

section Flow

variable {Q : Type*}

/-- **Errors present on the blocks at the start, moved by the gate steps** of the chain in the
sector `rev`, with nothing injected. -/
def flowRun (rev : Bool) (u : Fin B × Q → F2) : ℕ → Fin B × Q → F2
  | 0 => u
  | t + 1 => blin (C.mat rev t) (flowRun rev u t)

/-- A chain with a step has a round. -/
theorem pos_rounds (C : TeleChain B T Nt) (hNt : 0 < Nt) : 0 < T :=
  lt_of_lt_of_le (Nat.mul_pos C.period_pos hNt) C.period_mul_le

theorem flowRun_succ (rev : Bool) (u : Fin B × Q → F2) (t : ℕ) :
    C.flowRun rev u (t + 1) = blin (C.mat rev t) (C.flowRun rev u t) := rfl

/-- The reset of the ancilla blocks of step `k`. -/
theorem flowRun_period_mul_add_one (rev : Bool) (u : Fin B × Q → F2) {k : ℕ} (hk : k < Nt)
    (i : Fin B) (q : Q) :
    C.flowRun rev u (C.period * k + 1) (i, q) =
      if i = (C.gate ⟨k, hk⟩).anc₁ ∨ i = (C.gate ⟨k, hk⟩).anc₂ then 0
      else C.flowRun rev u (C.period * k) (i, q) := by
  have hm := C.mat_mul_add rev hk (r := 0) C.period_pos
  rw [add_zero] at hm
  rw [flowRun_succ, hm, TeleGate.stepMat_zero, blin_resetSetMat]
  simp only [mem_insert, mem_singleton]

/-- After the CNOT of step `k` the target holds the error of the data block. -/
theorem flowRun_period_mul_add_two_tgt (rev : Bool) (u : Fin B × Q → F2) {k : ℕ}
    (hk : k < Nt) (q : Q) :
    C.flowRun rev u (C.period * k + 2) ((C.gate ⟨k, hk⟩).tgt rev, q) =
      C.flowRun rev u (C.period * k) ((C.gate ⟨k, hk⟩).data, q) := by
  have hm := C.mat_mul_add rev hk (r := 1) (by have := C.three_le_period; omega)
  rw [show C.period * k + 2 = (C.period * k + 1) + 1 from rfl, flowRun_succ, hm,
    TeleGate.stepMat_one,
    blin_cnotLayerMat_target (isCnotLayer_singleton ((C.gate ⟨k, hk⟩).ctl_ne_tgt rev))
      (mem_singleton_self _),
    flowRun_period_mul_add_one _ _ _ hk, flowRun_period_mul_add_one _ _ _ hk]
  have h01 := (C.gate ⟨k, hk⟩).data_ne_anc₁
  have h02 := (C.gate ⟨k, hk⟩).data_ne_anc₂
  cases rev
  · simp [TeleGate.ctl, TeleGate.tgt, h01, h02]
  · simp [TeleGate.ctl, TeleGate.tgt, h01, h02]

/-- After the CNOT of step `k` the blocks other than the target are unchanged. -/
theorem flowRun_period_mul_add_two_ne (rev : Bool) (u : Fin B × Q → F2) {k : ℕ}
    (hk : k < Nt) {i : Fin B} (hi : i ≠ (C.gate ⟨k, hk⟩).tgt rev) (q : Q) :
    C.flowRun rev u (C.period * k + 2) (i, q) = C.flowRun rev u (C.period * k + 1) (i, q) := by
  have hm := C.mat_mul_add rev hk (r := 1) (by have := C.three_le_period; omega)
  rw [show C.period * k + 2 = (C.period * k + 1) + 1 from rfl, flowRun_succ, hm,
    TeleGate.stepMat_one]
  refine blin_cnotLayerMat_ne (fun c h => hi ?_) _ q
  exact (congrArg Prod.snd (mem_singleton.1 h))

/-- After the reset of the measured blocks of step `k`. -/
theorem flowRun_period_mul_add_three (rev : Bool) (u : Fin B × Q → F2) {k : ℕ}
    (hk : k < Nt) (i : Fin B) (q : Q) :
    C.flowRun rev u (C.period * k + 3) (i, q) =
      if i = (C.gate ⟨k, hk⟩).data ∨ i = (C.gate ⟨k, hk⟩).anc₁ then 0
      else C.flowRun rev u (C.period * k + 1) (i, q) := by
  have hm := C.mat_mul_add rev hk (r := 2) (by have := C.three_le_period; omega)
  rw [show C.period * k + 3 = (C.period * k + 2) + 1 from rfl, flowRun_succ, hm,
    TeleGate.stepMat_two, blin_resetSetMat]
  simp only [mem_insert, mem_singleton]
  split_ifs with h
  · rfl
  · refine C.flowRun_period_mul_add_two_ne rev u hk (fun e => h ?_) q
    cases rev
    · exact Or.inr e
    · exact Or.inl e

/-- The rounds `3, …, period` of step `k` have no gate. -/
theorem flowRun_period_mul_add_of_le (rev : Bool) (u : Fin B × Q → F2) {k : ℕ}
    (hk : k < Nt) : ∀ r, 3 ≤ r → r ≤ C.period →
      C.flowRun rev u (C.period * k + r) = C.flowRun rev u (C.period * k + 3) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro h3 hr
    rcases Nat.eq_or_lt_of_le h3 with h | h
    · rw [← h]
    · have hr' : r < C.period := by omega
      rw [← add_assoc, flowRun_succ, C.mat_mul_add rev hk hr',
        TeleGate.stepMat_of_three_le _ _ (by omega), blin_resetSetMat_empty,
        ih (by omega) hr'.le]

/-- **One step of the chain on the initial errors**: the data block and both ancilla blocks are
cleared, the other blocks are unchanged. -/
theorem flowRun_period_mul_succ (rev : Bool) (u : Fin B × Q → F2) {k : ℕ} (hk : k < Nt)
    (i : Fin B) (q : Q) :
    C.flowRun rev u (C.period * (k + 1)) (i, q) =
      if i = (C.gate ⟨k, hk⟩).anc₂ then 0
      else if i = (C.gate ⟨k, hk⟩).data ∨ i = (C.gate ⟨k, hk⟩).anc₁ then 0
      else C.flowRun rev u (C.period * k) (i, q) := by
  rw [mul_add, mul_one, C.flowRun_period_mul_add_of_le rev u hk C.period C.three_le_period
    le_rfl, flowRun_period_mul_add_three _ _ _ hk, flowRun_period_mul_add_one _ _ _ hk]
  by_cases h2 : i = (C.gate ⟨k, hk⟩).anc₂
  · simp [h2]
  · by_cases h0 : i = (C.gate ⟨k, hk⟩).data ∨ i = (C.gate ⟨k, hk⟩).anc₁
    · simp [h2, h0]
    · have h1 : i ≠ (C.gate ⟨k, hk⟩).anc₁ := fun e => h0 (Or.inr e)
      simp [h2, h1]

/-- **The initial errors at the start of step `k`** are those carried along the chain with
nothing written on the output blocks. -/
theorem flowRun_period_mul (rev : Bool) (u : Fin B × Q → F2) :
    ∀ k ≤ Nt, ∀ i q, C.flowRun rev u (C.period * k) (i, q) =
      C.blockRun (fun i q => u (i, q)) (fun _ _ => 0) k i q := by
  intro k
  induction k with
  | zero => intro _ i q; rfl
  | succ k ih =>
    intro hk i q
    have hk' : k < Nt := hk
    rw [C.flowRun_period_mul_succ rev u hk', C.blockRun_succ _ _ hk']
    split_ifs
    · rfl
    · rfl
    · exact ih hk'.le i q

/-- **The measured outcome of step `k`**: the target of the CNOT holds the initial error carried
by the data block. -/
theorem flowRun_measTime_tgt (rev : Bool) (u : Fin B × Q → F2) (k : Fin Nt) (q : Q) :
    C.flowRun rev u (C.measTime k) ((C.gate k).tgt rev, q) =
      C.blockRun (fun i q => u (i, q)) (fun _ _ => 0) k (C.gate k).data q := by
  have h := C.flowRun_period_mul_add_two_tgt rev u k.isLt q
  simp only [Fin.eta] at h
  rw [measTime, h, C.flowRun_period_mul rev u k k.isLt.le]

/-- **After the last step** the initial errors are those carried along the chain. -/
theorem flowRun_of_le (rev : Bool) (u : Fin B × Q → F2) :
    ∀ t, C.period * Nt ≤ t → ∀ i q, C.flowRun rev u t (i, q) =
      C.blockRun (fun i q => u (i, q)) (fun _ _ => 0) Nt i q := by
  intro t
  induction t with
  | zero =>
    intro ht i q
    have h := C.flowRun_period_mul rev u Nt le_rfl i q
    have hN : C.period * Nt = 0 := by omega
    rwa [hN] at h
  | succ t ih =>
    intro ht i q
    rcases Nat.eq_or_lt_of_le ht with h | h
    · rw [← h]
      exact C.flowRun_period_mul rev u Nt le_rfl i q
    · rw [flowRun_succ, C.mat_of_le rev (by omega), blin_resetSetMat_empty]
      exact ih (by omega) i q

/-- **The initial errors keep zero syndrome.** -/
theorem flowRun_mem_bker [Fintype Q] {K : Type*} {HX : Matrix K Q F2} (rev : Bool)
    {u : Fin B × Q → F2} (hu : u ∈ bker (Fin B) HX) : ∀ t, C.flowRun rev u t ∈ bker (Fin B) HX := by
  intro t
  induction t with
  | zero => exact hu
  | succ t ih => exact blin_mem_bker _ ih

/-- The initial errors are untouched by the reset before the first round when the initial blocks
are not the ancilla blocks of the first step. -/
theorem blin_mat_zero_initBlock {Ni : ℕ} (rev : Bool) (i₁ i₂ : Fin Ni → Fin B)
    (hI : ∀ (h : 0 < Nt) j, i₁ j ≠ (C.gate ⟨0, h⟩).anc₁ ∧ i₁ j ≠ (C.gate ⟨0, h⟩).anc₂ ∧
      i₂ j ≠ (C.gate ⟨0, h⟩).anc₁ ∧ i₂ j ≠ (C.gate ⟨0, h⟩).anc₂)
    (f₁ f₂ : Fin Ni → Q → F2) :
    blin (C.mat rev 0) (fun iq => initBlock i₁ i₂ f₁ f₂ iq.1 iq.2) =
      fun iq => initBlock i₁ i₂ f₁ f₂ iq.1 iq.2 := by
  funext ⟨i, q⟩
  by_cases hN : 0 < Nt
  · have hm := C.mat_mul_add rev hN (r := 0) C.period_pos
    rw [mul_zero, add_zero] at hm
    rw [hm, TeleGate.stepMat_zero, blin_resetSetMat]
    split_ifs with hi
    · simp only [mem_insert, mem_singleton] at hi
      simp only [initBlock, Finset.sum_apply, Pi.add_apply]
      refine (sum_eq_zero fun j _ => ?_).symm
      obtain ⟨a, b, c, d⟩ := hI hN j
      rcases hi with rfl | rfl <;> simp [a, b, c, d]
    · rfl
  · have h0 : C.period * Nt ≤ 0 := by
      have : Nt = 0 := Nat.eq_zero_of_not_pos hN
      simp [this]
    rw [C.mat_of_le rev h0, blin_resetSetMat_empty]

end Flow

section InitSector

variable {Q κ : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq κ] {S Ni : ℕ}
  (hT : 0 < T) (i₁ i₂ : Fin Ni → Fin B)

open SingleShotCirc

/-- **The injected data errors of the initial pairs are the initial errors moved by the chain**,
after the first round. -/
theorem dataG_initInj (rev : Bool)
    (hI : ∀ (h : 0 < Nt) j, i₁ j ≠ (C.gate ⟨0, h⟩).anc₁ ∧ i₁ j ≠ (C.gate ⟨0, h⟩).anc₂ ∧
      i₂ j ≠ (C.gate ⟨0, h⟩).anc₁ ∧ i₂ j ≠ (C.gate ⟨0, h⟩).anc₂)
    (g : Fin Ni → Q ⊕ Q → F2) :
    ∀ t ≤ T, 0 < t → dataG (fun s => blin (C.mat rev s)) (initInj (κ := κ) (S := S) hT i₁ i₂ g) t =
      C.flowRun rev (fun iq => initBlock i₁ i₂ (fun j q => g j (.inl q))
        (fun j q => g j (.inr q)) iq.1 iq.2) t := by
  intro t
  induction t with
  | zero => intro _ h; omega
  | succ t ih =>
    intro ht _
    have h : t < T := ht
    rw [dataG_succ _ _ ⟨t, h⟩, flowRun_succ]
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · refine Eq.trans ?_ (C.blin_mat_zero_initBlock rev i₁ i₂ hI _ _).symm
      funext iq
      simp [roundFlip_initInj, dataG, blin_zero]
    · rw [ih h.le ht0]
      funext iq
      have hne : (⟨t, h⟩ : Fin T) ≠ ⟨0, hT⟩ := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      simp only [Pi.add_apply, roundFlip_initInj, hne, ↓reduceIte, add_zero]

/-- **One sector of the chain with the initial pairs injected**: if both halves of every initial
pair error have zero syndrome, the decoded outcome of every measurement after the first round
moves by the initial errors moved by the chain to the measured block. -/
theorem measDec_add_initInj (Hm : Matrix κ Q F2) (τ : Fin B × κ → Fin B × Q → Fin S)
    (rev : Bool) (decS : (Fin B × κ → F2) → (Fin B × κ → F2) × (Fin B × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2))
    (hI : ∀ (h : 0 < Nt) j, i₁ j ≠ (C.gate ⟨0, h⟩).anc₁ ∧ i₁ j ≠ (C.gate ⟨0, h⟩).anc₂ ∧
      i₂ j ≠ (C.gate ⟨0, h⟩).anc₁ ∧ i₂ j ≠ (C.gate ⟨0, h⟩).anc₂)
    (g : Fin Ni → Q ⊕ Q → F2) (h₁ : ∀ j, Hm *ᵥ (fun q => g j (.inl q)) = 0)
    (h₂ : ∀ j, Hm *ᵥ (fun q => g j (.inr q)) = 0) (m : Fin (T + 1) × Fin B) (hm0 : 0 < m.1.val)
    (x : ExtLoc (Fin B × Q) (Fin B × κ) S T → F2) (r : RLoc (Fin B) Q T → F2) :
    measDec Hm τ (fun s => blin (C.mat rev s)) decS decS₁ m (x + initInj hT i₁ i₂ g) r =
      measDec Hm τ (fun s => blin (C.mat rev s)) decS decS₁ m x r +
        fun q => C.flowRun rev (fun iq => initBlock i₁ i₂ (fun j q => g j (.inl q))
          (fun j q => g j (.inr q)) iq.1 iq.2) m.1 (m.2, q) := by
  have hu : (fun iq : Fin B × Q => initBlock i₁ i₂ (fun j q => g j (.inl q))
      (fun j q => g j (.inr q)) iq.1 iq.2) ∈ bker (Fin B) Hm := by
    rw [mem_bker]
    funext ⟨i, c⟩
    rw [mulVec_bdiag]
    have e : blk (fun iq : Fin B × Q => initBlock i₁ i₂ (fun j q => g j (.inl q))
        (fun j q => g j (.inr q)) iq.1 iq.2) i =
        initBlock i₁ i₂ (fun j q => g j (.inl q)) (fun j q => g j (.inr q)) i := rfl
    rw [e, initBlock, mulVec_sum]
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine sum_eq_zero fun j _ => ?_
    split_ifs <;> simp [mulVec_add, h₁, h₂]
  have hd : ∀ t ≤ T, 0 < t → bdiag Hm *ᵥ dataG (fun s => blin (C.mat rev s))
      (initInj (κ := κ) (S := S) hT i₁ i₂ g) t = 0 := fun t ht h0 => by
    rw [C.dataG_initInj hT i₁ i₂ rev hI g t ht h0, ← mem_bker]
    exact C.flowRun_mem_bker rev hu t
  have hm1 : m.1.val ≤ T := Nat.lt_succ_iff.mp m.1.isLt
  have hm : Hm *ᵥ blk (dataG (fun s => blin (C.mat rev s))
      (initInj (κ := κ) (S := S) hT i₁ i₂ g) m.1) m.2 = 0 := by
    funext c
    have := congrFun (hd _ hm1 hm0) (m.2, c)
    rwa [mulVec_bdiag] at this
  rw [measDec_add_of Hm τ _ (fun t u v => blin_add _ u v) decS decS₁ m x _ r
    (fun t => hd _ t.isLt (Nat.succ_pos _)) (bitVec_initInj hT i₁ i₂ _ τ g) hm,
    C.dataG_initInj hT i₁ i₂ rev hI g _ hm1 hm0]
  rfl

end InitSector

section Shift

variable {V : Type*} [AddCommGroup V] [Module F2 V]

private theorem f2_add_self₃ (v : V) : v + v = 0 := by
  rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]

/-- **The frame is additive in the records**: the frame kept from records `d + e` is the frame
kept from `d` plus the frame kept from `e` starting from zero. -/
theorem frameRun_add (Γ : Fin Nt → V →ₗ[F2] V) (F0 : Fin B → V) (d e : Fin Nt → V) :
    ∀ n i, C.frameRun Γ F0 (d + e) n i = C.frameRun Γ F0 d n i + C.frameRun Γ 0 e n i := by
  intro n i
  have := C.blockRun_add F0 0 (fun k F => Γ k ((d + e) k + F (C.gate k).data))
    (fun k F => Γ k (d k + F (C.gate k).data)) (fun k F => Γ k (e k + F (C.gate k).data))
    (fun k F G => by
      simp only [Pi.add_apply, ← map_add]
      congr 1
      abel) n i
  rw [add_zero] at this
  exact this

/-- **The frame of the initial errors**: the frame kept from the records of the carried initial
errors `W = blockRun e0 0` is `W` plus the frame image `blockRun e0 (fun k F => Γ k (F data))`
of the initial errors. -/
theorem frameRun_zero_blockRun (Γ : Fin Nt → V →ₗ[F2] V) (e0 : Fin B → V) :
    ∀ n i, C.frameRun Γ 0 (fun k => C.blockRun e0 (fun _ _ => 0) k (C.gate k).data) n i =
      C.blockRun e0 (fun _ _ => 0) n i +
        C.blockRun e0 (fun k F => Γ k (F (C.gate k).data)) n i := by
  intro n
  induction n with
  | zero => intro i; simp [frameRun, blockRun, f2_add_self₃]
  | succ n ih =>
    intro i
    by_cases hn : n < Nt
    · simp only [frameRun] at ih ⊢
      rw [blockRun_succ _ _ _ hn, blockRun_succ _ _ _ hn, blockRun_succ _ _ _ hn]
      split_ifs
      · rw [ih, ← add_assoc, f2_add_self₃, zero_add, zero_add]
      · rw [add_zero]
      · exact ih i
    · simp only [frameRun, blockRun, hn, dite_false] at ih ⊢
      exact ih i

end Shift

end TeleChain

end SingleShotBlocks

namespace SingleShotCSS

open Relation SingleShot SingleShotPerc SingleShotCirc SingleShotBlocks HGPSSF CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip FTQCLean FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
variable {S T B Nt Ni : ℕ}

private theorem f2_shift {V : Type*} [AddCommGroup V] [Module F2 V] (a b c d w v : V) :
    a + (w + v) + b + (c + w) + (d + v) = a + b + c + d := by
  have hw : w + w = 0 := by rw [← two_smul F2 w, show (2 : F2) = 0 from rfl, zero_smul]
  have hv : v + v = 0 := by rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]
  calc _ = a + b + c + d + (w + w) + (v + v) := by abel
    _ = _ := by rw [hw, hv, add_zero, add_zero]

private theorem f2_shift₂ {V : Type*} [AddCommGroup V] [Module F2 V] (a b c d w v : V) :
    a + w + (b + (w + v)) + c + (d + v) = a + b + c + d := by
  have hw : w + w = 0 := by rw [← two_smul F2 w, show (2 : F2) = 0 from rfl, zero_smul]
  have hv : v + v = 0 := by rw [← two_smul F2 v, show (2 : F2) = 0 from rfl, zero_smul]
  calc _ = a + b + c + d + (w + w) + (v + v) := by abel
    _ = _ := by rw [hw, hv, add_zero, add_zero]

/-- **The initial errors of the blocks from the initial pairs** `s0 j`: block `i₁ j` holds the
first half and block `i₂ j` the second half of `s0 j`. -/
def initErr (i₁ i₂ : Fin Ni → Fin B) (s0 : Fin Ni → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :
    Fin B → Symp (Qb κ ι) F2 :=
  initBlock i₁ i₂ (fun j => fstBlock (s0 j)) (fun j => sndBlock (s0 j))

/-- **Records moved by initial errors move the correctness up to carried defects**: if a run is
correct up to carried defects with no initial errors, and the decoded records of a second run
are those of the first plus the initial errors `e0` carried along the chain
(`blockRun e0 0`, nothing written on the output blocks), then the second run is correct up to
carried defects with initial errors `e0`. -/
theorem TeleFrameGoodDefect.of_shift {H : Matrix κ ι F2} {C : TeleChain B T Nt}
    {fin : Finset (Fin (T + 1) × Fin B)}
    {τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S}
    {τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S}
    {decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)}
    {decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)}
    {Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2}
    {a a' : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T} {b b' : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T}
    {p : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2}
    (h : TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ a b p 0) (e0 : Fin B → Symp (Qb κ ι) F2)
    (hrec : ∀ k, sympMeasDec H C τX τZ decS decS₁ a' b' (C.measTime k, (C.gate k).anc₁)
        (C.measTime k, (C.gate k).data) =
      sympMeasDec H C τX τZ decS decS₁ a b (C.measTime k, (C.gate k).anc₁)
        (C.measTime k, (C.gate k).data) + C.blockRun e0 (fun _ _ => 0) k (C.gate k).data)
    (hfin : ∀ m ∈ fin, C.period * Nt ≤ m.1 → sympMeasDec H C τX τZ decS decS₁ a' b' m m =
      sympMeasDec H C τX τZ decS decS₁ a b m m + C.blockRun e0 (fun _ _ => 0) Nt m.2) :
    TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ a' b' p e0 := by
  intro c F0
  obtain ⟨h1, h2⟩ := h c F0
  have hd : (c + fun k => sympMeasDec H C τX τZ decS decS₁ a' b' (C.measTime k, (C.gate k).anc₁)
      (C.measTime k, (C.gate k).data)) =
      (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b (C.measTime k, (C.gate k).anc₁)
        (C.measTime k, (C.gate k).data)) +
        fun k : Fin Nt => C.blockRun e0 (fun _ _ => 0) k (C.gate k).data := by
    funext k
    simp only [Pi.add_apply, hrec]
    abel
  have hF : ∀ n i, C.frameRun Γ F0 (c + fun k => sympMeasDec H C τX τZ decS decS₁ a' b'
      (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) n i =
      C.frameRun Γ F0 (c + fun k => sympMeasDec H C τX τZ decS decS₁ a b
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data)) n i +
      C.frameRun Γ 0 (fun k => C.blockRun e0 (fun _ _ => 0) k (C.gate k).data) n i := by
    rw [hd]
    exact C.frameRun_add Γ F0 _ _
  have hP : ∀ n i, C.blockRun e0 (fun k _ => sndBlock (p k)) n i =
      C.blockRun 0 (fun k _ => sndBlock (p k)) n i + C.blockRun e0 (fun _ _ => 0) n i := by
    intro n i
    have := C.blockRun_add 0 e0 (fun k _ => sndBlock (p k)) (fun k _ => sndBlock (p k))
      (fun _ _ => 0) (fun _ _ _ => (add_zero _).symm) n i
    rwa [zero_add] at this
  have hD : ∀ n i, C.blockRun e0 (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) +
      Γ k (F (C.gate k).data)) n i =
      C.blockRun 0 (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) +
        Γ k (F (C.gate k).data)) n i +
      C.blockRun e0 (fun k F => Γ k (F (C.gate k).data)) n i := by
    intro n i
    have := C.blockRun_add 0 e0
      (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) + Γ k (F (C.gate k).data))
      (fun k F => Γ k (fstBlock (p k)) + sndBlock (p k) + Γ k (F (C.gate k).data))
      (fun k F => Γ k (F (C.gate k).data)) (fun k F G => by
      simp only [Pi.add_apply, map_add]
      abel) n i
    rwa [zero_add] at this
  have hZ := C.frameRun_zero_blockRun Γ e0
  refine ⟨fun n i => ?_, fun m hm hT => ?_⟩
  · rw [hF, hP, hD, hZ]
    convert h1 n i using 1
    exact f2_shift _ _ _ _ _ _
  · rw [hfin m hm hT, hF, hD, hZ]
    convert h2 m hm hT using 1
    exact f2_shift₂ _ _ _ _ _ _

/-- **The decoded records move by the carried initial errors.** Inject the initial pairs `s0 j`
(both halves of zero syndrome) on the blocks `i₁ j`, `i₂ j` at the start of round `0`, the blocks
being distinct from the ancilla blocks of the first step. Then the decoded Bell record of step
`k` moves by the initial errors carried to its data block, and every final read-out after the
last step by the initial errors carried to its block. -/
theorem sympMeasDec_add_initInj (H : Matrix κ ι F2) (C : TeleChain B T Nt) (hNt : 0 < Nt)
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) (i₁ i₂ : Fin Ni → Fin B)
    (hI : ∀ j, i₁ j ≠ (C.gate ⟨0, hNt⟩).anc₁ ∧ i₁ j ≠ (C.gate ⟨0, hNt⟩).anc₂ ∧
      i₂ j ≠ (C.gate ⟨0, hNt⟩).anc₁ ∧ i₂ j ≠ (C.gate ⟨0, hNt⟩).anc₂)
    (s0 : Fin Ni → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hs0 : ∀ j, hgpSympCheck H *ᵥ fstBlock (s0 j) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (s0 j) = 0)
    (a : SectorErr (Fin B) (Qb κ ι) (κ × ι) S T) (b : SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) :
    (∀ k, sympMeasDec H C τX τZ decS decS₁
        (a.1 + ∑ j, pairInjX (initPl (C.pos_rounds hNt) i₁ i₂ j) (s0 j), a.2)
        (b.1 + ∑ j, pairInjZ (initPl (C.pos_rounds hNt) i₁ i₂ j) (s0 j), b.2)
        (C.measTime k, (C.gate k).anc₁) (C.measTime k, (C.gate k).data) =
      sympMeasDec H C τX τZ decS decS₁ a b (C.measTime k, (C.gate k).anc₁)
        (C.measTime k, (C.gate k).data) +
        C.blockRun (initErr i₁ i₂ s0) (fun _ _ => 0) k (C.gate k).data) ∧
    ∀ m : Fin (T + 1) × Fin B, C.period * Nt ≤ m.1 → sympMeasDec H C τX τZ decS decS₁
        (a.1 + ∑ j, pairInjX (initPl (C.pos_rounds hNt) i₁ i₂ j) (s0 j), a.2)
        (b.1 + ∑ j, pairInjZ (initPl (C.pos_rounds hNt) i₁ i₂ j) (s0 j), b.2) m m =
      sympMeasDec H C τX τZ decS decS₁ a b m m +
        C.blockRun (initErr i₁ i₂ s0) (fun _ _ => 0) Nt m.2 := by
  have hI' : ∀ (h : 0 < Nt) j, i₁ j ≠ (C.gate ⟨0, h⟩).anc₁ ∧ i₁ j ≠ (C.gate ⟨0, h⟩).anc₂ ∧
      i₂ j ≠ (C.gate ⟨0, h⟩).anc₁ ∧ i₂ j ≠ (C.gate ⟨0, h⟩).anc₂ := fun _ => hI
  have hT := C.pos_rounds hNt
  have eX : (fun iq : Fin B × Qb κ ι => initBlock i₁ i₂ (fun j q => s0 j (xCoord (Sum.inl q)))
      (fun j q => s0 j (xCoord (Sum.inr q))) iq.1 iq.2) =
      fun iq => initErr i₁ i₂ s0 iq.1 (Sum.inl iq.2) := by
    funext iq
    rw [initErr, initBlock_apply, initBlock_apply]
    rfl
  have eZ : (fun iq : Fin B × Qb κ ι => initBlock i₁ i₂ (fun j q => s0 j (zCoord (Sum.inl q)))
      (fun j q => s0 j (zCoord (Sum.inr q))) iq.1 iq.2) =
      fun iq => initErr i₁ i₂ s0 iq.1 (Sum.inr iq.2) := by
    funext iq
    rw [initErr, initBlock_apply, initBlock_apply]
    rfl
  have hX : ∀ m : Fin (T + 1) × Fin B, 0 < m.1.val →
      measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁ m
        (a.1 + ∑ j, pairInjX (initPl hT i₁ i₂ j) (s0 j)) a.2 =
      measDec (hgpHX H H) τX (fun s => blin (C.mat false s)) decS decS₁ m a.1 a.2 +
        fun q => C.flowRun false (fun iq => initErr i₁ i₂ s0 iq.1 (Sum.inl iq.2)) m.1 (m.2, q) :=
    fun m hm => by
      rw [← eX]
      exact C.measDec_add_initInj hT i₁ i₂ (hgpHX H H) τX false decS decS₁ hI'
        (fun j o => s0 j (xCoord o)) (fun j => hgpHX_mulVec_x_of_hgpSympCheck (hs0 j).1)
        (fun j => hgpHX_mulVec_x_of_hgpSympCheck (hs0 j).2) m hm a.1 a.2
  have hLZ : (fun s => blin (C.mat false s)ᵀ : ℕ → (Fin B × Qb κ ι → F2) → Fin B × Qb κ ι → F2) =
      fun s => blin (C.mat true s) := funext fun s => by rw [C.mat_transpose]
  have hZ : ∀ m : Fin (T + 1) × Fin B, 0 < m.1.val →
      measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS) (zDecS₁ decS₁) m
        (b.1 + ∑ j, pairInjZ (initPl hT i₁ i₂ j) (s0 j)) b.2 =
      measDec (hgpHZ H H) τZ (fun s => blin (C.mat true s)) (zDecS decS) (zDecS₁ decS₁) m
        b.1 b.2 +
        fun q => C.flowRun true (fun iq => initErr i₁ i₂ s0 iq.1 (Sum.inr iq.2)) m.1 (m.2, q) :=
    fun m hm => by
      rw [← eZ]
      exact C.measDec_add_initInj hT i₁ i₂ (hgpHZ H H) τZ true (zDecS decS) (zDecS₁ decS₁) hI'
        (fun j o => s0 j (zCoord o)) (fun j => hgpHZ_mulVec_z_of_hgpSympCheck (hs0 j).1)
        (fun j => hgpHZ_mulVec_z_of_hgpSympCheck (hs0 j).2) m hm b.1 b.2
  have cX : ∀ n i q, C.blockRun (fun i q => initErr i₁ i₂ s0 i (Sum.inl q)) (fun _ _ => 0) n i q =
      C.blockRun (initErr i₁ i₂ s0) (fun _ _ => 0) n i (Sum.inl q) := fun n i q =>
    (congrFun (C.blockRun_map (fun v : Symp (Qb κ ι) F2 => fun q => v (Sum.inl q)) rfl
      (initErr i₁ i₂ s0) (fun _ => 0) n i) q).symm
  have cZ : ∀ n i q, C.blockRun (fun i q => initErr i₁ i₂ s0 i (Sum.inr q)) (fun _ _ => 0) n i q =
      C.blockRun (initErr i₁ i₂ s0) (fun _ _ => 0) n i (Sum.inr q) := fun n i q =>
    (congrFun (C.blockRun_map (fun v : Symp (Qb κ ι) F2 => fun q => v (Sum.inr q)) rfl
      (initErr i₁ i₂ s0) (fun _ => 0) n i) q).symm
  have hmeas : ∀ k : Fin Nt, 0 < (C.measTime k).val := fun k => by
    simp [TeleChain.measTime]
  refine ⟨fun k => ?_, fun m hT' => ?_⟩
  · funext c
    rcases c with q | q
    · rw [Pi.add_apply, sympMeasDec, sympMeasDec, Sum.elim_inl, Sum.elim_inl, hX _ (hmeas k),
        Pi.add_apply, ← cX]
      exact congrArg _ (C.flowRun_measTime_tgt false _ k q)
    · rw [Pi.add_apply, sympMeasDec, sympMeasDec, Sum.elim_inr, Sum.elim_inr, hZ _ (hmeas k),
        Pi.add_apply, ← cZ]
      exact congrArg _ (C.flowRun_measTime_tgt true _ k q)
  · have hm : 0 < m.1.val := lt_of_lt_of_le (Nat.mul_pos C.period_pos hNt) hT'
    funext c
    rcases c with q | q
    · rw [Pi.add_apply, sympMeasDec, sympMeasDec, Sum.elim_inl, Sum.elim_inl, hX _ hm,
        Pi.add_apply, ← cX]
      exact congrArg _ (C.flowRun_of_le false _ _ hT' _ q)
    · rw [Pi.add_apply, sympMeasDec, sympMeasDec, Sum.elim_inr, Sum.elim_inr, hZ _ hm,
        Pi.add_apply, ← cZ]
      exact congrArg _ (C.flowRun_of_le true _ _ hT' _ q)

/-- **Frame-level correctness of one run of a chain with prepared initial blocks, up to carried
defects** (Gottesman `arXiv:1310.2984v3`, Theorem 1 and Section 5). As in
`teleChain_frame_defect_of_not_fail`, and moreover initial pairs `A0 j` are injected at the
start of round `0` on the blocks `i₁ j`, `i₂ j`, distinct from the ancilla blocks of the first
step; they differ from their representatives `R0 j` by elements of subspaces `Sp0 j` both halves
of whose elements have zero syndrome. If the block circuit with all representatives injected
does not fail, the run with the pair errors injected is correct up to carried defects with
initial errors `initErr i₁ i₂ (A0 + R0)`. -/
theorem teleChain_frame_init_of_not_fail (H : Matrix κ ι F2) (C : TeleChain B T Nt)
    (hNt : 0 < Nt) (fin : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓS : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H)
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp : ∀ k, ∀ v ∈ Sp k,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (i₁ i₂ : Fin Ni → Fin B)
    (hI : ∀ j, i₁ j ≠ (C.gate ⟨0, hNt⟩).anc₁ ∧ i₁ j ≠ (C.gate ⟨0, hNt⟩).anc₂ ∧
      i₂ j ≠ (C.gate ⟨0, hNt⟩).anc₁ ∧ i₂ j ≠ (C.gate ⟨0, hNt⟩).anc₂)
    (Sp0 : Fin Ni → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (hSp0 : ∀ j, ∀ v ∈ Sp0 j,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0)
    (xX : ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T → F2)
    (rX : RLoc (Fin B) (Qb κ ι) T → F2)
    (xZ : ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T → F2)
    (rZ : RLoc (Fin B) (Qb κ ι) T → F2)
    (A R : Fin Nt → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) (hAR : ∀ k, A k + R k ∈ Sp k)
    (A0 R0 : Fin Ni → (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
    (hAR0 : ∀ j, A0 j + R0 j ∈ Sp0 j)
    (hfail : ¬ BlockCircFail H τX τZ (C.mat false) (C.meas ∪ fin) decS decS₁
      (xX + ∑ j, pairInjX (initPl (C.pos_rounds hNt) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjX (C.pl j) (R j), rX)
      (xZ + ∑ j, pairInjZ (initPl (C.pos_rounds hNt) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjZ (C.pl j) (R j), rZ)) :
    TeleFrameGoodDefect H C fin τX τZ decS decS₁ Γ
      (xX + ∑ j, pairInjX (initPl (C.pos_rounds hNt) i₁ i₂ j) (A0 j) +
        ∑ j, pairInjX (C.pl j) (A j), rX)
      (xZ + ∑ j, pairInjZ (initPl (C.pos_rounds hNt) i₁ i₂ j) (A0 j) +
        ∑ j, pairInjZ (C.pl j) (A j), rZ)
      (fun j => A j + R j) (initErr i₁ i₂ fun j => A0 j + R0 j) := by
  have h0 := teleChain_frame_defect_of_not_fail H C fin τX τZ decS decS₁ Γ hΓS Sp hSp _ rX _ rZ
    A R hAR hfail
  obtain ⟨hrec, hfin⟩ := sympMeasDec_add_initInj H C hNt τX τZ decS decS₁ i₁ i₂ hI
    (fun j => A0 j + R0 j) (fun j => hSp0 j _ (hAR0 j))
    (xX + ∑ j, pairInjX (initPl (C.pos_rounds hNt) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjX (C.pl j) (A j), rX)
    (xZ + ∑ j, pairInjZ (initPl (C.pos_rounds hNt) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjZ (C.pl j) (A j), rZ)
  have eX : xX + ∑ j, pairInjX (initPl (C.pos_rounds hNt) i₁ i₂ j) (A0 j) +
      ∑ j, pairInjX (C.pl j) (A j) =
      xX + ∑ j, pairInjX (initPl (C.pos_rounds hNt) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjX (C.pl j) (A j) +
      ∑ j, pairInjX (initPl (C.pos_rounds hNt) i₁ i₂ j) (A0 j + R0 j) := by
    rw [sum_pairInjX_eq_add _ A0 R0]
    abel
  have eZ : xZ + ∑ j, pairInjZ (initPl (C.pos_rounds hNt) i₁ i₂ j) (A0 j) +
      ∑ j, pairInjZ (C.pl j) (A j) =
      xZ + ∑ j, pairInjZ (initPl (C.pos_rounds hNt) i₁ i₂ j) (R0 j) +
        ∑ j, pairInjZ (C.pl j) (A j) +
      ∑ j, pairInjZ (initPl (C.pos_rounds hNt) i₁ i₂ j) (A0 j + R0 j) := by
    rw [sum_pairInjZ_eq_add _ A0 R0]
    abel
  rw [eX, eZ]
  exact h0.of_shift _ hrec fun m _ hm => hfin m hm

end SingleShotCSS
