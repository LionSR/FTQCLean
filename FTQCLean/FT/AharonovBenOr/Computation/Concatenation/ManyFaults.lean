/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ManyFaultsCoding

/-!
# Error correction with several faults on a concatenated code

The sites of a code block are arranged in inner blocks. The boundary of a gadget with at most `k`
faults writes encoding operators that are damaged in at most `k` inner blocks, and reads the
operators that remove such damage. A recovery that is repeated `k + 1` times has a run without
faults. The runs before it only change the operator that is read, and the runs after it act on
correct input. Hence the repeated recovery with at most `k` faults is a combination of products of
a write and a read.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H : Alphabet Q} {j k n l N : ℕ}

namespace ComputationCode

theorem near_mono {p : F → B} {T : Act Q F X} (h : n ≤ k) : near p n T ≤ near p k T :=
  Submodule.span_mono fun _ ⟨D, hD, hM⟩ => ⟨D, hD.trans h, hM⟩

theorem near_own (p : F → B) (n : ℕ) (T : Act Q F X) : T ∈ near p n T :=
  Submodule.subset_span ⟨∅, Nat.zero_le _, 1, one_hurt _, (Matrix.one_mul T).symm⟩

theorem near_mul {p : F → B} {T : Act Q F X} {M : Act Q F X} (hm : M ∈ near p n T)
    (R : Act Q X Y) : M * R ∈ near p n (T * R) := by
  induction hm using Submodule.span_induction with
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul a X _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ a hx
  | mem M hM =>
    obtain ⟨D, hD, N, hN, rfl⟩ := hM
    exact Submodule.subset_span ⟨D, hD, N, hN, Matrix.mul_assoc _ _ _⟩

/-- Damage on the sites of few blocks is damage on few sites. -/
theorem near_hurt {p : F → B} {T : Act Q F X} {P : Act Q F X → Prop}
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (a : ℂ) x, P x → P (a • x))
    (h : ∀ D : Finset B, D.card ≤ n → ∀ K ∈ hurt Q (fun y => decide (y ∈ blockSites p D)),
      P (K * T)) {M : Act Q F X} (hm : M ∈ near p n T) : P M := by
  induction hm using Submodule.span_induction with
  | zero => exact hz
  | add X Y _ _ hx hy => exact ha _ _ hx hy
  | smul a X _ hx => exact hs a _ hx
  | mem M hM =>
    obtain ⟨D, hD, N, hN, rfl⟩ := hM
    refine h D hD N (hurt_mono (fun y hy => ?_) hN)
    exact decide_eq_true (mem_blockSites.mpr (@of_decide_eq_true _ (_) hy))

variable {d : Code Q S} {p : S → B} {v : Script G S S}

/-! ### The boundary -/

/-- The operators that remove the damage on at most `k` inner blocks. -/
def NearReads (d : Code Q S) (p : S → B) (k : ℕ) (L : Act Q one S) : Prop :=
  ∀ T ∈ near p k d.embed, ∃ z : ℂ, L * T = z • (1 : Act Q one one)

/-- The boundary of a gadget with at most `k` faults. -/
def nearCut (d : Code Q S) (p : S → B) (k : ℕ) : Boundary Q (words S Q) where
  read L := ∃ R, NearReads d p k R ∧ L = inputBlock R
  write T := ∃ H, H ∈ near p k d.embed ∧ T = outputBlock H
  pair := by
    rintro _ _ ⟨L, hl, rfl⟩ ⟨T, ht, rfl⟩
    obtain ⟨a, ha⟩ := hl T ht
    refine ⟨a, ?_⟩
    rw [block_pair, ha]
    ext i j
    simp [Matrix.one_apply]

/-- An operator that removes the damage of every write is a read of the boundary. -/
theorem nearCut_read {L : Mat Q (words S Q)}
    (h : ∀ T, (nearCut d p k).write T → ∃ z : ℂ, L * T = z • (1 : Mat Q Q)) :
    (nearCut d p k).read L := by
  let R : Act Q one S := L.submatrix (oneBasis Q) (Equiv.refl _)
  have hh : inputBlock R = L := by
    ext a x
    exact congrArg (fun b => L b x) ((oneBasis Q).apply_symm_apply a)
  refine ⟨R, fun T ht => ?_, hh.symm⟩
  obtain ⟨z, hz⟩ := h _ ⟨T, ht, rfl⟩
  refine ⟨z, ?_⟩
  rw [← hh, block_pair] at hz
  ext a b
  have hab := congrFun (congrFun hz (oneBasis _ a)) (oneBasis _ b)
  simpa [Matrix.one_apply] using hab

/-! ### Repeated recovery -/

/-- `v` is a recovery for `d` that tolerates `k` faults: with `l ≤ k` faults on a word damaged on
few sites, it leaves damage in at most `l` inner blocks. -/
structure Tolerant (d : Code Q S) (p : S → B) (v : Script G S S) (k N : ℕ) : Prop where
  few : ∀ D : Finset B, D.card ≤ k → (blockSites p D).card + k ≤ N
  contained : ∀ (l : ℕ) (s : Finset S), l ≤ k → s.card + l ≤ N → ∀ M, Branch v l M →
    ∀ K ∈ hurt Q (fun a => decide (a ∈ s)), M * (K * d.embed) ∈ near p l d.embed
  range : RecoveryRange d v

variable [Nonempty Q]

omit [Nonempty Q] in
theorem Tolerant.keeps (h : Tolerant d p v k N) (hl : l ≤ k) (hn : n ≤ k) {M : Act Q S S}
    (hm : Branch v l M) {T : Act Q S one} (ht : T ∈ near p n d.embed) :
    M * T ∈ near p l d.embed := by
  refine near_hurt (P := fun T => M * T ∈ near p l d.embed) ?_ ?_ ?_ (fun D hD K hK => ?_) ht
  · rw [Matrix.mul_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hx hy
  · intro a x hx
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ a hx
  have := h.few D (hD.trans hn)
  exact h.contained l _ hl (by omega) M hm K hK

omit [Nonempty Q] in
/-- The repeated recovery with at most `k` faults keeps damage in at most `k` inner blocks. -/
theorem Tolerant.passes_keep (h : Tolerant d p v k N) (j : ℕ) (hn : n ≤ k) {M : Act Q S S}
    (hm : Branch (passes v j) n M) {T : Act Q S one} (ht : T ∈ near p k d.embed) :
    M * T ∈ near p k d.embed := by
  induction j generalizing n M with
  | zero => exact near_mono hn (h.keeps hn le_rfl hm ht)
  | succ j ih =>
    obtain ⟨a, b, Y, Z, rfl, hy, hz, rfl⟩ := hm
    rw [Matrix.mul_assoc]
    exact near_mono (by omega) (h.keeps (by omega) le_rfl hz (ih (by omega) hy))

theorem Tolerant.clean (h : Tolerant d p v k N) {M : Act Q S S} (hm : Branch v 0 M) :
    ∃ L, NearReads d p k L ∧ M = d.embed * L := by
  obtain ⟨L, rfl⟩ := h.range.branch hm
  refine ⟨L, fun T ht => ?_, rfl⟩
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp
    (near_none (h.keeps (Nat.zero_le _) le_rfl hm ht))
  refine ⟨z, ?_⟩
  have e := congrArg (d.embedᴴ * ·) hz
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, d.gram, Matrix.one_mul] at e
  exact e.symm

/-- A repeated recovery with fewer faults than runs is a product of a write and a read. -/
theorem Tolerant.reset (h : Tolerant d p v k N) (hn : n ≤ j) (hk : n ≤ k) {M : Act Q S S}
    (hm : Branch (passes v j) n M) :
    ∃ (L : Act Q one S) (T : Act Q S one),
      NearReads d p k L ∧ T ∈ near p n d.embed ∧ M = T * L := by
  induction j generalizing n M with
  | zero =>
    obtain rfl : n = 0 := by omega
    obtain ⟨L, hl, rfl⟩ := h.clean hm
    exact ⟨L, d.embed, hl, near_own _ _ _, rfl⟩
  | succ j ih =>
    obtain ⟨a, b, Y, Z, rfl, hy, hz, rfl⟩ := hm
    by_cases hb : b = 0
    · subst b
      obtain ⟨L, hl, rfl⟩ := h.clean hz
      refine ⟨L * Y, d.embed, fun T ht => ?_, near_own _ _ _, Matrix.mul_assoc _ _ _⟩
      rw [Matrix.mul_assoc]
      exact hl _ (h.passes_keep j (by omega) hy ht)
    obtain ⟨L, T, hl, ht, rfl⟩ := ih (by omega) (by omega) hy
    exact ⟨L, Z * T, hl, near_mono (Nat.le_add_left _ _)
      (h.keeps (by omega) (by omega) hz ht), (Matrix.mul_assoc _ _ _).symm⟩

/-- The repeated recovery on every block of a register. -/
theorem Tolerant.parallel (h : Tolerant d p v k N) (hn : n ≤ k) [Nonempty A]
    {M : Act Q (grid A S) (grid A S)} (hm : Branch (parallelRecovery (passes v k) A) n M) :
    ∃ (w : A → ℕ) (L : A → Act Q one S) (T : A → Act Q S one),
      (∑ i, w i) = n ∧ (∀ i, NearReads d p k (L i)) ∧ (∀ i, T i ∈ near p (w i) d.embed) ∧
      blocks M = bank (fun i => outputBlock (T i)) * bank (fun i => inputBlock (L i)) := by
  obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ A).split hm
  have lt : ∀ i, w i ≤ ∑ j, w j :=
    fun i => single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  choose L T hl ht e using fun i => h.reset ((lt i).trans hn) ((lt i).trans hn) (hh i)
  refine ⟨w, L, T, rfl, hl, ht, ?_⟩
  rw [he, bank_mul, funext e]
  exact congrArg (bank (A := A) (Q := words S Q) (X := words S Q))
    (funext fun i => (block_product _ _).symm)

/-! ### Registers of blocks -/

omit [Nonempty Q] in
/-- Blocks damaged separately form a register damaged in as many inner blocks. -/
theorem rows_near {w : A → ℕ} {T : A → Act Q S one} (ht : ∀ i, T i ∈ near p (w i) d.embed) :
    ∃ Y ∈ near (B := grid A B) (gridBlock A p) (∑ i, w i) (d.columns A),
      groupOutputs Y = bank fun i => outputBlock (T i) := by
  refine ⟨rename (Equiv.refl _) (withOne A) (tensorRows T), ?_, rfl⟩
  · have hr := tensorRows_span fun a => near_banks (ht a)
    refine Submodule.span_induction (p := fun M _ => rename (Equiv.refl _) (withOne A) M ∈
      near (B := grid A B) (gridBlock A p) (∑ a, w a) (d.columns A)) ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun a _ _ hx => Submodule.smul_mem _ a hx) hr
    rintro _ ⟨R, hR, rfl⟩
    choose D N hD hN hR using hR
    obtain rfl : R = fun a => bank (N a) * d.embed := funext hR
    refine Submodule.subset_span ⟨univ.biUnion fun a =>
      (D a).map ⟨fun b => (a, b), Prod.mk_right_injective a⟩, ?_, _,
        hurt_bank (N := fun x : grid A S => N x.1 x.2) ?_, ?_⟩
    · refine card_biUnion_le.trans (sum_le_sum fun a _ => ?_)
      rw [card_map]
      exact hD a
    · rintro ⟨a, x⟩ hx
      refine hN a x fun hn => @of_decide_eq_false _ (_) hx ?_
      exact mem_biUnion.mpr ⟨a, mem_univ a, mem_map_of_mem _ hn⟩
    rw [mul_rows, ← tensorRows_bank, tensorRows_mul]

omit [Nonempty Q] in
/-- A register damaged in few inner blocks is written on the boundary. -/
theorem near_sent {V : Act Q A C} {Y : Space Q A C} (hV : V ∈ Y) {P : Act Q (grid A S) C}
    (hP : P ∈ near (B := grid A B) (gridBlock A p) k (d.columns A * V)) :
    groupOutputs P ∈ (nearCut d p k).sent Y := by
  let U := (nearCut d p k).sent Y
  refine Submodule.span_induction (p := fun H _ => groupOutputs H ∈ U) ?_ U.zero_mem
    (fun _ _ _ _ => U.add_mem) (fun a _ _ => U.smul_mem a) (near_banks hP)
  rintro _ ⟨D, L, hD, hL, rfl⟩
  rw [← Matrix.mul_assoc, group_right, group_error]
  refine Submodule.subset_span ⟨_, _, fun i => ?_, hV, rfl⟩
  let D' : Finset B := D.preimage (fun b => ((i, b) : A × B)) (Prod.mk_right_injective i).injOn
  have hc : D'.card ≤ D.card := by
    rw [← card_map ⟨fun b => ((i, b) : A × B), Prod.mk_right_injective i⟩]
    refine card_le_card fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
    exact mem_preimage.mp hb
  refine ⟨bank (fun j => L (i, j)) * d.embed, Submodule.subset_span ⟨D', hc.trans hD, _,
    hurt_bank fun y hy => hL (i, y) fun hn => @of_decide_eq_false _ (_) hy ?_, rfl⟩, ?_⟩
  · exact mem_preimage.mpr hn
  exact Matrix.submatrix_mul_equiv (bank fun j => L (i, j)) d.embed (Equiv.refl _) (Equiv.refl _)
    (oneBasis Q).symm

omit [Nonempty Q] in
theorem near_through {Y : Space Q B A} {b : Boundary Q (words S Q)}
    {M : Matrix (Wire B (words S Q)) (Wire A Q) ℂ} (hm : M ∈ b.sent Y)
    {L : A → Act Q one S} (hl : ∀ i, b.read (inputBlock (L i))) :
    M * bank (fun i => inputBlock (L i)) ∈ b.through (Clean A) (Clean B) Y := by
  let V := b.through (Clean A) (Clean B) Y
  refine Submodule.span_induction
    (p := fun T _ => T * bank (fun i => inputBlock (L i)) ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨R, G, hr, hg, rfl⟩
    exact b.factor (Allows.clean hl) (Allows.clean hr) hg
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem a hx

/-! ### Recipes that consist of recovery -/

/-- A permutation of the blocks of a register, after recovery of every block. -/
def shuffle (v : Script G S S) (k : ℕ) [Nonempty A] (e : C ≃ A) :
    Script G (grid A S) (grid C S) :=
  (parallelRecovery (passes v k) A).wires (Equiv.refl _) (gridMove S e)

omit [Nonempty Q] in
theorem shuffle_timed (hv : v.Timed) [Nonempty A] (e : C ≃ A) : (shuffle v k e).Timed :=
  parallel_timed (passes_timed hv k) A

theorem Tolerant.shuffle_branch (h : Tolerant d p v k N) (hn : n ≤ k) [Nonempty A] (e : C ≃ A)
    {M : Act Q (grid C S) (grid A S)} (hm : Branch (shuffle v k e) n M) {Y : Space Q C A}
    (hY : rename e (Equiv.refl _) (1 : Act Q A A) ∈ Y) :
    blocks M ∈ (nearCut d p k).through (Clean A) (Clean C) Y := by
  obtain ⟨M, hm, rfl⟩ := hm
  obtain ⟨w, L, T, rfl, hl, ht, he⟩ := h.parallel hn hm
  have h₁ : blocks (rename (gridMove S e) (Equiv.refl _) M) =
      rename e (Equiv.refl _) (blocks M) := blocks_route (S := S) e (Equiv.refl _) M
  rw [h₁, he]
  let P := bank fun i => outputBlock (T i)
  let R := bank fun i => inputBlock (L i)
  have h₂ : rename e (Equiv.refl _) (P * R) =
      bank (fun i => outputBlock (T (e i))) * rename e (Equiv.refl _) (1 : Act Q A A) * R := by
    have h₃ : bank (fun i => outputBlock (T (e i))) = rename e e P :=
      (rename_bank (Q := words S Q) (X := Q) e fun i => outputBlock (T i)).symm
    rw [h₃, rename_mul, Matrix.mul_one]
    exact (rename_mul e (Equiv.refl _) (Equiv.refl _) P R).symm
  rw [h₂]
  refine (nearCut d p k).factor (Allows.clean fun i => ⟨_, hl i, rfl⟩)
    (Allows.clean fun i => ⟨_, near_mono ?_ (ht _), rfl⟩) hY
  exact (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans hn

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
