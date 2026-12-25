/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ManyFaults
import FTQCLean.FT.AharonovBenOr.Computation.Layout.Sites

/-!
# Gates that tolerate several faults on a concatenated code

Every gate of a universal set, the wait, the preparation of the blank and SWAP on two blocks have a
procedure on blocks of the concatenated code that acts correctly on the boundary `nearCut` with at
most `k` faults. A gate is preceded by the repeated recovery of its blocks. For SWAP the two blocks
are exchanged after the repeated recovery, without gates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H : Alphabet Q} {j k n l m N t r : ℕ}

/-- The blocks may be merged or renamed. -/
theorem near_comp {p : F → B} (e : B → C) {T : Act Q F X} : near p n T ≤ near (e ∘ p) n T := by
  classical
  refine Submodule.span_mono ?_
  rintro _ ⟨D, hD, N, hN, rfl⟩
  refine ⟨D.image e, card_image_le.trans hD, N, hurt_mono (fun y hy => ?_) hN, rfl⟩
  exact @decide_eq_true _ (_) (mem_image_of_mem _ (@of_decide_eq_true _ (_) hy))

variable {c : Code Q S}

/-- The inner blocks of a register, in two orders of the levels. -/
theorem grid_root (t r : ℕ) (A : Ports) :
    (splitRegion S (r + 1) A A one (withOne A) : region S (r + 1) A → grid A (block S r)) ∘
      (root S (t + 1) (region S (r + 1) A) ∘ (towerSites S (t + 1) r A).symm) =
        gridBlock A (root S (t + 1) (block S r)) := by
  funext y
  have h := root_split (t + 1) (splitRegion S (r + 1) A A one (withOne A))
    ((towerSites S (t + 1) r A).symm y)
  refine h.trans ?_
  change gridBlock A (root S (t + 1) (block S r))
    (towerSites S (t + 1) r A ((towerSites S (t + 1) r A).symm y)) = _
  rw [Equiv.apply_symm_apply]

namespace Level

variable (L : Level G c m) [Nonempty S]

/-- The recovery of the concatenated code tolerates `k` faults. -/
theorem towerRecovery_tolerant [Nonempty Q] (hk : k < 2 ^ (t + 1))
    (hN : spreadSize S k t + k < 2 ^ (r + 1)) :
    Tolerant (c.tower (t + 1) r) (root S (t + 1) (block S r)) (L.towerRecovery t r) k
      (spreadSize S k t + k) where
  few D hD := Nat.add_le_add_right (root_bound D hD) k
  contained _ _ hl hs _ hm _ hK := L.towerRecovery_branch hN (hl.trans_lt hk) hs hm hK
  range := L.towerRecovery_range

/-- The repeated recovery of every block, followed by a gate. -/
def corrected (k t r : ℕ) (u : Script G A A) [Nonempty A] :
    Script G (grid A (region S (t + 1) (block S r))) (grid A (region S (t + 1) (block S r))) :=
  (parallelRecovery (passes (L.towerRecovery t r) k) A).thenDo (L.gateway t r u)

theorem corrected_timed {u : Script G A A} (hu : u.Timed) [Nonempty A] :
    (L.corrected k t r u).Timed :=
  ⟨parallel_timed (passes_timed (L.towerRecovery_timed t r) k) A, L.gateway_timed t r hu⟩

theorem corrected_branch [Nonempty Q] [Nonempty A] (hk : k < 2 ^ (t + 1))
    (hN : spreadSize S k t + k < 2 ^ (r + 1)) {u : Script G A A} {V : Act Q A A}
    (hu : Acts u (fun _ => false) 1 V) {Y : Space Q A A} (hV : V ∈ Y) (hn : n ≤ k)
    {M : Act Q (grid A (region S (t + 1) (block S r))) (grid A (region S (t + 1) (block S r)))}
    (hm : Branch (L.corrected k t r u) n M) :
    blocks M ∈ (nearCut (c.tower (t + 1) r) (root S (t + 1) (block S r)) k).through
      (Clean A) (Clean A) Y := by
  obtain ⟨a, b, P, R, rfl, hp, ⟨b₁, b₂, R₁, R₂, rfl, h₁, h₂, rfl⟩, rfl⟩ := hm
  obtain ⟨w, K, T, rfl, hl, ht, he⟩ :=
    (L.towerRecovery_tolerant hk hN).parallel (by omega) hp
  rw [blocks_mul, he, ← Matrix.mul_assoc]
  refine near_through ?_ fun i => ⟨_, hl i, rfl⟩
  have hZ := rows_near ht
  rw [show bank (fun i => outputBlock (T i)) = groupOutputs (rename (Equiv.refl _) (withOne A)
    (tensorRows T)) from rfl, ← group_mul, Matrix.mul_assoc]
  refine near_sent hV ?_
  have hf := (L.gateBack_finish t r A).near h₂ fun i =>
    L.gateFront_branch hu (by omega) (N := k) (by omega) h₁ (near_mono (by omega) hZ) i
  rw [gate_word] at hf
  have hg := near_comp (splitRegion S (r + 1) A A one (withOne A)) hf
  rw [grid_root] at hg
  exact near_mono (by omega) hg

/-- The preparation of a block in one row. -/
def blankRow (t r : ℕ) (u : Script G start one) :
    Script G (grid start (region S (t + 1) (block S r)))
      (grid one (region S (t + 1) (block S r))) :=
  (L.towerPrepare t r u).wires (emptyInput _) (Panel.oneRow _)

theorem blankRow_timed {u : Script G start one} (hu : u.Timed) : (L.blankRow t r u).Timed :=
  ⟨L.prepareFront_timed t r hu, repair_timed L.schedule L.timed t (block S r)⟩

theorem prepare_near [Nonempty Q] (hk : n < 2 ^ (t + 1)) {u : Script G start one}
    {V : Act Q one start} (hu : Acts u (fun _ => false) 1 V)
    {M : Act Q (region S (t + 1) (block S r)) start} (hm : Branch (L.towerPrepare t r u) n M) :
    M ∈ near (root S (t + 1) (block S r)) n ((c.tower (t + 1) r).embed * V) := by
  obtain ⟨a, b, P, R, rfl, hp, hr, rfl⟩ := hm
  have h := (L.repair_finish t (block S r)).near hr fun i => by
    have h := L.prepareFront_branch hu (by omega) hp 1 i
    rwa [Matrix.mul_one] at h
  have e : c.deep (t + 1) (block S r) * (c.deep (r + 1) one * V) =
      (c.tower (t + 1) r).embed * V := (Matrix.mul_assoc _ _ _).symm
  rw [e] at h
  exact near_mono (by omega) h

theorem blankRow_branch [Nonempty Q] (hk : k < 2 ^ (t + 1)) {u : Script G start one} {o : Q}
    (hu : Acts u (fun _ => false) 1 (loadWord (A := one) fun _ => o)) {Y : Space Q one start}
    (hV : loadWord (fun _ => o) ∈ Y) (hn : n ≤ k)
    {M : Act Q (grid one (region S (t + 1) (block S r)))
      (grid start (region S (t + 1) (block S r)))} (hm : Branch (L.blankRow t r u) n M) :
    blocks M ∈ (nearCut (c.tower (t + 1) r) (root S (t + 1) (block S r)) k).through
      (Clean start) (Clean one) Y := by
  obtain ⟨M, hm, rfl⟩ := hm
  let V := (nearCut (c.tower (t + 1) r) (root S (t + 1) (block S r)) k).through
    (Clean start) (Clean one) Y
  have h := near_mono hn (L.prepare_near (by omega) hu hm)
  refine Submodule.span_induction
    (p := fun R _ => blocks (rename (Panel.oneRow _) (emptyInput _) R) ∈ V)
    ?_ V.zero_mem (fun _ _ _ _ => V.add_mem) (fun a _ _ => V.smul_mem a) h
  rintro _ ⟨D, hD, K, hK, rfl⟩
  rw [← Matrix.mul_assoc, one_blank]
  exact (nearCut _ _ k).factor (Allows.clean fun i => Empty.elim i)
    (Allows.clean fun _ => ⟨_, Submodule.subset_span ⟨D, hD, K, hK, rfl⟩, rfl⟩) hV

open Target

/-- Every symbol except the discard has a procedure on blocks of the concatenated code that
tolerates `k` faults. -/
theorem exists_recipe [Nonempty Q] {W : SetUp Q} (L : Level (alphabet W).clocked c m)
    (hW : W.Valid) {fresh : Script (alphabet W).clocked start one} (hf : fresh.Timed)
    (hf' : Performs fresh (1 : Act Q start start) (loadWord (A := one) fun _ => W.blank))
    {play : W.letters → Script (alphabet W).clocked W.arity W.arity} (hp : ∀ g, (play g).Timed)
    (hp' : ∀ g, Performs (play g) (1 : Act Q W.arity W.arity) g.val.val)
    (hk : k < 2 ^ (t + 1)) (hN : spreadSize S k t + k < 2 ^ (r + 1))
    (g : (alphabet W).clocked.withSwap.Symbol) (hg : g ≠ .inl (some Instruction.discard)) :
    ∃ u : Script (alphabet W).clocked
        (grid ((alphabet W).clocked.withSwap.input g) (region S (t + 1) (block S r)))
        (grid ((alphabet W).clocked.withSwap.output g) (region S (t + 1) (block S r))),
      u.Timed ∧ ∀ n ≤ k, ∀ M, Branch u n M →
        blocks M ∈ (nearCut (c.tower (t + 1) r) (root S (t + 1) (block S r)) k).through
          (Clean _) (Clean _) (alphabetSpace (alphabet W).clocked.withSwap g) := by
  let _ : Nonempty W.arity := hW.fan_in.to_nonempty
  have hv := L.towerRecovery_tolerant hk hN
  have hw := L.towerRecovery_timed t r
  have rest (Y : Space Q one one) (hY : (1 : Act Q one one) ∈ Y) :
      ∃ u : Script (alphabet W).clocked
        (grid one (region S (t + 1) (block S r))) (grid one (region S (t + 1) (block S r))),
      u.Timed ∧ ∀ n ≤ k, ∀ M, Branch u n M →
        blocks M ∈ (nearCut (c.tower (t + 1) r) (root S (t + 1) (block S r)) k).through
          (Clean _) (Clean _) Y :=
    ⟨shuffle (L.towerRecovery t r) k (Equiv.refl one), shuffle_timed hw _, fun n hn M hm =>
      hv.shuffle_branch hn (Equiv.refl one) hm hY⟩
  let _ : Nonempty two := ⟨none⟩
  let K := (alphabet W).clocked.withSwap
  have mem (g : K.Symbol) (i : (K.gate g).Index) : (K.gate g).op i ∈ alphabetSpace K g :=
    Submodule.subset_span ⟨i, rfl⟩
  match g, hg with
  | .inr (), _ =>
    let Y : Space Q two two := alphabetSpace K (.inr ())
    exact ⟨shuffle (A := two) (C := two) (L.towerRecovery t r) k (Equiv.swap none (some ())),
      shuffle_timed (A := two) (C := two) hw _, fun n hn M hm =>
        hv.shuffle_branch (A := two) (C := two) (Y := Y) hn _ hm (mem (.inr ()) ())⟩
  | .inl none, _ => exact rest (alphabetSpace K (.inl none)) (mem (.inl none) ())
  | .inl (some .wait), _ =>
    exact rest (alphabetSpace K (.inl (some .wait))) (mem (.inl (some .wait)) ())
  | .inl (some .fresh), _ =>
    let Y : Space Q one start := alphabetSpace K (.inl (some .fresh))
    exact ⟨L.blankRow t r fresh, L.blankRow_timed hf, fun n hn M hm =>
      L.blankRow_branch (Y := Y) hk hf'.acts (mem (.inl (some .fresh)) ()) hn hm⟩
  | .inl (some (.apply u)), _ =>
    let Y : Space Q W.arity W.arity := alphabetSpace K (.inl (some (.apply u)))
    exact ⟨L.corrected (A := W.arity) k t r (play u), L.corrected_timed (hp u), fun n hn M hm =>
      L.corrected_branch (Y := Y) hk hN (hp' u).acts (mem (.inl (some (.apply u))) ()) hn hm⟩
  | .inl (some .discard), h => exact absurd rfl h

end Level

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
