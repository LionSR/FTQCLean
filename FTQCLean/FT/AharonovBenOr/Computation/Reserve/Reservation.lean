/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Factorization

/-!
# Rectangles with reserved work blocks

A gate followed by its inverse with work blocks in between, one fault allowance for the whole
rectangle, and parallel reservations on arbitrary incoming data.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Target

namespace Reserve

/-!
## Projective density supplies an executable letter
-/

section

variable {W : SetUp Q}

open PolynomialDensity ClosedSubgroupTangent

theorem has_gate {N : Type} [Fintype N] [DecidableEq N] [Nontrivial N]
    {U : Set (Matrix.unitaryGroup N ℂ)} (h : Universal U) : Nonempty U := by
  by_contra he
  let J := Matrix.unitaryGroup N ℂ
  let K := Subgroup.closure (U ∪ ScalarSet N)
  have scalar (v : J) (hv : v ∈ K) : ∃ z : ℂ, v.val = z • (1 : Matrix N N ℂ) := by
    induction hv using Subgroup.closure_induction with
    | mem g hg => exact hg.elim (fun h => False.elim (he ⟨⟨g, h⟩⟩)) id
    | one => exact ⟨1, (one_smul ℂ _).symm⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x * y, by rw [Submonoid.coe_mul, hx, hy, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]⟩
    | inv a _ ha =>
      obtain ⟨x, hx⟩ := ha
      exact ⟨star x, by rw [coe_inv', hx, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne N
  have hc : IsClosed {g : J | g.val i j = 0} :=
    isClosed_eq (continuous_subtypeVal.matrix_elem i j) continuous_const
  have hz (v : J) (hv : v ∈ K) : v.val i j = 0 := by
    obtain ⟨z, rfl'⟩ := scalar v hv
    simp [rfl', hij]
  have hv : (PolynomialDensity.exchange i j).val i j = 0 :=
    closure_minimal (fun _ hg => hz _ hg) hc (h.projective (PolynomialDensity.exchange i j))
  have hz' := congrFun (exchange_apply (a := i) (b := j) (Pi.single j 1)) i
  simp [Matrix.mulVec_single, hv] at hz'

theorem valid_gate (h : W.Valid) : Nonempty W.letters := by
  let _ := h.alphabet_size
  let _ := h.fan_in
  exact has_gate h.universal

end

section

variable {W : SetUp Q} {c : Code Q S} {D : Type}

/-!
## The noiseless inverse gate after a disturbed forward gate
-/

section

variable (h : Definition20 G W S q ℓ)

theorem back (g : W.letters) {M : Act (words S Q) W.arity W.arity}
    (hm : (run h g).act 0 M)
    {N : Matrix (Wire W.arity (words S Q)) (Wire W.arity Q) ℂ}
    {E : Act Q W.arity W.arity} (hn : N ∈ (cut h.code q).sent (ray E)) :
    ∃ z : ℂ, M * N = z • (encoded h.code W.arity * g.val.val * E) := by
  let V := Submodule.span ℂ
    ({encoded h.code W.arity * g.val.val * E} :
      Set (Matrix (Wire W.arity (words S Q)) (Wire W.arity Q) ℂ))
  suffices hh : M * N ∈ V from by
    obtain ⟨z, he⟩ := Submodule.mem_span_singleton.mp hh
    exact ⟨z, he.symm⟩
  refine Submodule.span_induction (p := fun K : Matrix (Wire W.arity (words S Q))
      (Wire W.arity Q) ℂ => fun _ => M * K ∈ V) ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨R, Y, hr, hy, rfl⟩
    choose T ht he using hr
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨v, hv⟩ := restored h g hm ht (fun _ => le_rfl)
    rw [funext he, ← Matrix.mul_assoc, hv, ← hz, Matrix.smul_mul, Matrix.mul_smul]
    exact V.smul_mem _ (V.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)))
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem z hx

end

/-!
## One fault across the inverse rectangle and the final wait
-/

section

variable (h : Definition20 (alphabet W) W S q ℓ)

def undo (g : W.letters) : W.letters :=
  ⟨g.val⁻¹, h.universal.universal.inverse g.val g.property⟩

theorem undo_pair (g : W.letters) : (undo h g).val.val * g.val.val = 1 :=
  g.val.property.1

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem back_out {g : W.letters} {e : W.arity ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire W.arity (words S Q)) ℂ}
    (hm : (release W S e).act n M)
    {N : Matrix (Wire W.arity (words S Q)) (Wire W.arity Q) ℂ}
    (hn : N ∈ (cut h.code k).sent (ray (undo h g).val.val))
    (hb : n + k ≤ b) :
    M * N * g.val.val * insertWord e W.blank ∈ sector h.code b := by
  let V := sector h.code b
  refine Submodule.span_induction (p := fun K : Matrix (Wire W.arity (words S Q))
    (Wire W.arity Q) ℂ => fun _ => M * K * g.val.val * insertWord e W.blank ∈ V)
    ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨U, L, hu, hl, rfl⟩
    choose Y hy he using hu
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hl
    rw [← hz, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc _ (undo h g).val.val, undo_pair, Matrix.mul_one,
      Matrix.smul_mul, funext he]
    exact V.smul_mem z (eject W hm hy hb)
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    exact V.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  exact V.smul_mem z hx

end

section

variable (h : Definition20 (alphabet W) W S q ℓ)
    [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S] {e : W.arity ≃ Unit ⊕ D}
    {g : W.letters} {F : Matrix (Wire W.arity (words S Q)) (Wire S Q) ℂ}
    {N : Act (words S Q) W.arity W.arity}
    {R : Matrix (Wire S Q) (Wire W.arity (words S Q)) ℂ}

/-!
## Correcting an early fault while keeping a range statement on every input
-/

theorem early_word (hl : 1 < ℓ) (hq : (k + 1) * ℓ ≤ q)
    (hn : n ≤ 1) (hf : (first h e g).act n F)
    (hu : (run h (undo h g)).act 0 N) (hr : (release W S e).act 0 R)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    ∃ z : ℂ, R * (N * F) * T = z • h.code.embed := by
  obtain ⟨Y, hy, he⟩ := forward h hl hq hn hf ht
  obtain ⟨z, hz⟩ := back h (undo h g) hu hy
  rw [Matrix.mul_assoc, undo_pair, Matrix.mul_one] at hz
  have hh : R * encoded h.code W.arity * insertWord e W.blank ∈ sector h.code 0 :=
    eject W hr (Y := fun _ => h.code.embed) (fun _ => sector_own _ 0) le_rfl
  obtain ⟨w, hw⟩ := sector_zero hh
  refine ⟨z * w, ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, he, ← Matrix.mul_assoc N, hz,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hw, smul_smul]

theorem early (hl : 1 < ℓ) (hq : (k + 1) * ℓ ≤ q)
    (hn : n ≤ 1) (hf : (first h e g).act n F)
    (hu : (run h (undo h g)).act 0 N) (hr : (release W S e).act 0 R) :
    ∃ L, Reads h.code k L ∧ R * (N * F) = h.code.embed * L := by
  obtain ⟨K, hK⟩ := whole W hr h.code
  obtain ⟨L, z, _, hN⟩ := clean_run h (undo h g) hu
  let V := (undo h g).val.val * bank (fun i => inputBlock (L i))
  have he : R * (N * F) = h.code.embed * (z • (K * (V * F))) := by
    rw [hN, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hK]
    simp only [V, Matrix.mul_assoc]
  refine ⟨_, reads_of_embed ?_, he⟩
  intro T ht
  rw [← he]
  exact early_word h hl hq hn hf hu hr ht

/-!
## One new fault after a clean first rectangle
-/

theorem late {a : ℕ} (hl : 1 < ℓ) (hq : ℓ ≤ q)
    (hn : a + b ≤ 1) (hf : (first h e g).act 0 F)
    (hu : (run h (undo h g)).act a N) (hr : (release W S e).act b R) :
    ∃ L T, Reads h.code ℓ L ∧ T ∈ sector h.code ((a + b) * ℓ) ∧ R * (N * F) = T * L := by
  obtain ⟨L, hL, rfl⟩ := first_clean h hf
  have ha : a * ℓ ≤ q := (Nat.mul_le_mul_right ℓ (show a ≤ 1 by omega)).trans
    (by simpa using hq)
  have hb : b + a * ℓ ≤ (a + b) * ℓ := by
    have := Nat.le_mul_of_pos_right b (show 0 < ℓ by omega)
    rw [Nat.add_mul]
    omega
  have ht := back_out h hr (disturbed_clean h hl ha hu) hb
  refine ⟨L, _, fun T hT => hL T (sector_mono _ hq hT), ht, ?_⟩
  simp only [Matrix.mul_assoc]

end

/-!
## One shared fault allowance through reservation, both gates and release
-/

section

variable (h : Definition20 (alphabet W) W S q ℓ)
    [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

def guard (e : W.arity ≃ Unit ⊕ D) (g : W.letters) :
    Program (alphabet W).clocked (block Q S) (block Q S) :=
  ((first h e g).seq (run h (undo h g))).seq (release W S e)

theorem restore (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    {e : W.arity ≃ Unit ⊕ D} {g : W.letters}
    {M : Act Q S S} (hn : n ≤ 1) (hm : Branch (guard h e g).net n M) :
    ∃ L T, Reads h.code k L ∧ T ∈ sector h.code (n * ℓ) ∧ M = T * L := by
  have hv : (guard h e g).act n M := ⟨M, hm, rfl⟩
  obtain ⟨i, j, P, R, rfl, hp, hr, rfl⟩ := Program.seq_act hv
  obtain ⟨a, b, F, N, rfl, hf, hu, rfl⟩ := Program.seq_act hp
  by_cases ha : a = 0
  · subst a
    rw [Nat.zero_add] at hn ⊢
    obtain ⟨L, T, hL, ht, he⟩ := late h hl hq hn hf hu hr
    exact ⟨L, T, fun X hx => hL X (sector_mono _ hk hx), ht, he⟩
  have hb : b = 0 := by omega
  have hj : j = 0 := by omega
  subst b j
  obtain ⟨L, hL, he⟩ := early h hl (hc.resolve_left (by omega)) (by omega) hf hu hr
  exact ⟨L, h.code.embed, hL, sector_own _ _, he⟩

end

end

end Reserve

/-!
## A timed recovery with no assumption on faults in the standalone recovery circuit
-/

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

def rest (W : SetUp Q) := Fintype.card W.arity - 1

def partition (h : W.Valid) : W.arity ≃ Unit ⊕ Fin (rest W) := by
  let _ := h.fan_in
  have ht := Fintype.one_lt_card (α := W.arity)
  exact Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    unfold rest
    omega)

theorem remaining (h : W.Valid) : Nonempty (Fin (rest W)) := by
  let _ := h.fan_in
  have ht := Fintype.one_lt_card (α := W.arity)
  exact ⟨0, by unfold rest; omega⟩

end Reserve

namespace Definition20

variable {W : SetUp Q} (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S]

def reserved : Script (alphabet W).clocked S S :=
  let _ := Reserve.remaining h.universal
  (Reserve.guard h (Reserve.partition h.universal)
    (Classical.choice (Reserve.valid_gate h.universal))).net

theorem reserved_timed : h.reserved.Timed := by
  let _ := Reserve.remaining h.universal
  exact (Reserve.guard h (Reserve.partition h.universal)
    (Classical.choice (Reserve.valid_gate h.universal))).timed

theorem reserve_at (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    {M : Act Q S S} (hn : n ≤ 1) (hm : Branch h.reserved n M) :
    ∃ L T, Reads h.code k L ∧ T ∈ sector h.code (n * ℓ) ∧ M = T * L := by
  let _ := Reserve.remaining h.universal
  exact Reserve.restore h hl hq hk hc (e := Reserve.partition h.universal)
    (g := Classical.choice (Reserve.valid_gate h.universal)) hn hm

theorem reserve_reset (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {M : Act Q S S} (hn : n ≤ 1) (hm : Branch h.reserved n M) :
    ∃ L T, Reads h.code ℓ L ∧ T ∈ sector h.code (n * ℓ) ∧ M = T * L := by
  exact h.reserve_at hl ((Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq) le_rfl
    (Or.inr hq) hn hm

end Definition20

section

variable {W : SetUp Q}

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ) [Nonempty S]

/-!
## Disjoint reservations read every block and keep the total outgoing radius
-/

section

theorem reserved_parallel_at (A : Ports) [Nonempty A] (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    (hn : n ≤ 1) {M : Act Q (grid A S) (grid A S)}
    (hm : Branch (parallelRecovery h.reserved A) n M) :
    ∃ (w : A → ℕ) (L : A → Act Q one S) (T : A → Act Q S one),
      (∑ i, w i) = n * ℓ ∧ (∀ i, Reads h.code k (L i)) ∧ (∀ i, T i ∈ sector h.code (w i)) ∧
      blocks M = bank (fun i => outputBlock (T i)) * bank (fun i => inputBlock (L i)) := by
  obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ A).split hm
  have lt : ∀ i, w i ≤ ∑ j, w j :=
    fun i => single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  choose L T hl ht e using fun i => h.reserve_at hl hq hk
    (hc.imp_left (fun h => by have := lt i; omega)) ((lt i).trans hn) (hh i)
  refine ⟨fun i => w i * ℓ, L, T, (sum_mul _ _ _).symm, hl, ht, ?_⟩
  rw [he, bank_mul, funext e]
  exact congrArg (bank (A := A) (Q := words S Q) (X := words S Q))
    (funext fun i => (block_product _ _).symm)

theorem reserved_parallel (A : Ports) [Nonempty A] (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    (hn : n ≤ 1) {M : Act Q (grid A S) (grid A S)}
    (hm : Branch (parallelRecovery h.reserved A) n M) :
    ∃ (w : A → ℕ) (L : A → Act Q one S) (T : A → Act Q S one),
      (∑ i, w i) = n * ℓ ∧ (∀ i, Reads h.code ℓ (L i)) ∧ (∀ i, T i ∈ sector h.code (w i)) ∧
      blocks M = bank (fun i => outputBlock (T i)) * bank (fun i => inputBlock (L i)) :=
  h.reserved_parallel_at A hl ((Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq)
    le_rfl (Or.inr hq) hn hm

local instance holdOne : Nonempty one.Carrier := ⟨()⟩

def hold := parallelRecovery h.reserved one

theorem hold_timed : h.hold.Timed := parallel_timed h.reserved_timed one

theorem hold_step_at (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    {Y : Space Q one one} (hg : 1 ∈ Y) (hn : n ≤ 1)
    {M : Act Q (grid one S) (grid one S)} (hm : Branch h.hold n M) :
    blocks M ∈ rectangleSpace h.code k (n * ℓ) Y := by
  obtain ⟨w, L, T, he, hL, ht, hv⟩ := h.reserved_parallel_at one hl hq hk hc hn hm
  refine Submodule.subset_span ⟨L, T, 1, hL, ?_, hg, ?_⟩
  · intro i
    have hi := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he.le
    exact sector_mono _ hi (ht i)
  rw [Matrix.mul_one, hv]

theorem hold_step (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {Y : Space Q one one} (hg : 1 ∈ Y) (hn : n ≤ 1)
    {M : Act Q (grid one S) (grid one S)} (hm : Branch h.hold n M) :
    blocks M ∈ rectangleSpace h.code ℓ (n * ℓ) Y :=
  h.hold_step_at hl ((Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq)
    le_rfl (Or.inr hq) hg hn hm

end

/-!
## Active rectangles for arbitrary incoming data and larger spread
-/

section

def armed (g : W.letters) :=
  rectangle h.reserved (h.step g) h.universal.fan_in

theorem armed_timed (g : W.letters) : (h.armed g).Timed := by
  let _ := h.universal.fan_in
  exact ⟨parallel_timed h.reserved_timed W.arity, h.step_timed g⟩

open Reserve

theorem armed_step_at (g : W.letters) (hl : 1 < ℓ) (hq : ℓ ≤ q) (hk : k ≤ ℓ)
    (hc : n = 0 ∨ (k + 1) * ℓ ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) (hn : n ≤ 1)
    {M : Act Q (grid W.arity S) (grid W.arity S)} (hm : Branch (h.armed g) n M) :
    blocks M ∈ rectangleSpace h.code k (n * ℓ) Y := by
  let _ := h.universal.fan_in
  obtain ⟨a, b, P, R, rfl, hp, hr, rfl⟩ := hm
  obtain ⟨w, L, T, he, hL, ht, hv⟩ :=
    h.reserved_parallel_at W.arity hl hq hk (hc.imp_left (fun _ => by omega))
      (by omega) hp
  have hm' : (run h g).act b (blocks R) := ⟨R, hr, rfl⟩
  rw [blocks_mul, hv, ← Matrix.mul_assoc]
  refine rectangleSpace.of_sent ?_ hL
  suffices hh : blocks R * bank (fun i => outputBlock (T i)) ∈
      (cut h.code ((a + b) * ℓ)).sent (ray g.val.val) by
    refine Submodule.span_mono ?_ hh
    rintro _ ⟨U, V, hu, hv, rfl⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨U, _, hu, Y.smul_mem z hg, rfl⟩
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul] at he
    rw [zero_add]
    exact disturbed h hl hm' ht (by omega : b + ∑ i, w i ≤ b) le_rfl
      ((Nat.mul_le_mul_right ℓ (show b ≤ 1 by omega)).trans (by simpa using hq))
  have hb : b = 0 := by omega
  subst b
  refine sent_exact (restored h g hm' ht (fun i => ?_)) _
  have hi := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans he.le
  exact hi.trans ((Nat.mul_le_mul_right ℓ (show a ≤ 1 by omega)).trans (by simpa using hq))

theorem armed_step (g : W.letters) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) (hn : n ≤ 1)
    {M : Act Q (grid W.arity S) (grid W.arity S)} (hm : Branch (h.armed g) n M) :
    blocks M ∈ rectangleSpace h.code ℓ (n * ℓ) Y :=
  h.armed_step_at g hl ((Nat.le_mul_of_pos_left ℓ (Nat.succ_pos ℓ)).trans hq)
    le_rfl (Or.inr hq) hg hn hm

end

/-!
## Charged physical schedule with joint noise on each struck row
-/

def armedRows (g : W.letters) := schedule (h.armed g) (h.armed_timed g)

theorem armed_size (g : W.letters) :
    (h.armed g).events.length =
      Fintype.card W.arity * h.reserved.events.length + (h.step g).events.length := by
  let _ := h.universal.fan_in
  rw [armed, rectangle, Net.events, List.length_append, (parallel_runs _ _).size]

theorem armed_time (g : W.letters) :
    (h.armed g).ticks = h.reserved.ticks + (h.step g).ticks := by
  rw [armed, rectangle, Net.ticks, parallel_time]

theorem armed_space (g : W.letters) :
    (h.armed g).space = max (Fintype.card W.arity * h.reserved.space) (h.step g).space := by
  rw [armed, rectangle, Net.space, parallel_space]

theorem armed_physical (g : W.letters) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) :
    let z := h.armedRows g
    ∀ (F : Finset z.net.Live), F.card ≤ 1 →
    ∀ (d : z.Fault F) (i : (z.operate (z.flags F) d).Index),
      blocks ((z.operate (z.flags F) d).op i) ∈
        rectangleSpace h.code ℓ (F.card * ℓ) Y := by
  intro z F hn d i
  let V := rectangleSpace h.code ℓ (F.card * ℓ) Y
  refine Submodule.span_induction (p := fun M _ => blocks M ∈ V)
    (fun _ hm => h.armed_step g hl hq hg hn hm) V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a)
    (operated_branch _ (h.armed_timed g) F d i)

end Definition20

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
