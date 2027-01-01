/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Close
import FTQCLean.FT.Generic.CoherentNoise.QOp
import FTQCLean.FT.Universal.Schedule.ParAbsorb

/-!
# Lemma 15.7 for a circuit whose locations are replaced by blocks

Gottesman, Section 15.8.3, Lemma 15.7, and Sections 10.1.1 and 15.2. A circuit in which every
location `a` of a circuit of the qubit family is replaced by a block of locations with the same
noiseless effect, perhaps using further qubits, has a decoder: the bad locations are those with a
fault in their block. The blocks here are the location with wait locations before and after it, and
the routing of a `CNOT` through ancillas.

## Main definitions

* `MemEC.IsBlock`: a list of locations has the noiseless effect of one location.
* `MemEC.IsIdle`: a location without effect on the qubits of the circuit.

## Main statements

* `MemEC.IsBlock.append`: idle locations may be added to a block.
* `SteaneKit.cohClose_of_isBlock`: the step of Lemma 15.7 for circuits made of blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7; Definition 10.1; Section 15.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Kit QHam

/-- **The locations of a circuit made of blocks, in order**: block by block. -/
theorem finRange_eq_flatMap {k m : ℕ} {len : Fin k → ℕ} (e : (Σ j, Fin (len j)) ≃ Fin m)
    (he : ∀ p p', e p < e p' ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2.val < p'.2.val) :
    List.finRange m =
      (List.finRange k).flatMap fun j => (List.finRange (len j)).map fun t => e ⟨j, t⟩ := by
  have hs : ((List.finRange k).flatMap fun j =>
      (List.finRange (len j)).map fun t => e ⟨j, t⟩).Pairwise (· < ·) := by
    refine List.pairwise_flatMap.2 ⟨fun j _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange (len j)).imp fun {t t'} h =>
        (he ⟨j, t⟩ ⟨j, t'⟩).2 (Or.inr ⟨rfl, h⟩)
    · refine (List.pairwise_lt_finRange _).imp fun {j j'} h x hx y hy => ?_
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t', -, rfl⟩ := List.mem_map.1 hy
      exact (he _ _).2 (Or.inl h)
  refine List.Perm.eq_of_pairwise (le := (· < ·))
    (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl a)) (List.pairwise_lt_finRange _) hs ?_
  refine (List.perm_ext_iff_of_nodup (List.nodup_finRange _)
    (hs.imp fun h => ne_of_lt h)).2 fun y => ?_
  simp only [List.mem_finRange, List.mem_flatMap, List.mem_map, true_and, true_iff]
  exact ⟨(e.symm y).1, (e.symm y).2, e.apply_symm_apply y⟩

namespace MemEC

/-! ### Blocks -/

section Block

variable {V V' R R' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

/-- **The noiseless run of a list of locations with given bits.** -/
def noFault (l : List (QOp V R × F2)) : List (Step V R) :=
  l.map fun s => (s.1, False, s.2)

omit [Fintype V] [DecidableEq V] in
theorem noFault_append (l l' : List (QOp V R × F2)) :
    noFault (l ++ l') = noFault l ++ noFault l' :=
  List.map_append

/-- **A block of the location `a`** along the embedding `ι` of its qubits: its locations act, on
the qubits of the circuit, on those of `a` only; it measures only if `a` does; and without faults
it performs `a`, with the sum of its bits as the bit of `a`, the memory being read through `ρ`. -/
def IsBlock (ι : V ↪ V') (ρ : R' → R) (K : List (QOp V' R')) (a : QOp V R) : Prop :=
  (∀ b ∈ K, ∀ v, ι v ∈ b.supp → v ∈ a.supp) ∧ (a.NoMeas → ∀ b ∈ K, b.NoMeas) ∧
    ∀ l : List (QOp V' R' × F2), l.map Prod.fst = K → (∀ s ∈ l, s.1.CanShow s.2) → ∀ r,
      ρ (runMem (noFault l) r) = a.next (ρ r) (l.map Prod.snd).sum ∧
        runOps (noFault l) r ≤ slicesM (splitEmb ι) (a.sp False (ρ r) (l.map Prod.snd).sum)

/-- **A location without effect on the qubits of the circuit**: it does not measure and without a
fault it is a multiple of the identity on them, for each configuration of the others. -/
def IsIdle (ι : V ↪ V') (b : QOp V' R') : Prop :=
  b.NoMeas ∧ ∀ r x, b.sp False r x ≤
    slicesM (splitEmb ι) (1 : Submodule ℂ (Matrix (V → F2) (V → F2) ℂ))

/-- A location on other qubits that does not measure is idle. -/
theorem isIdle_of_notMem {ι : V ↪ V'} {b : QOp V' R'} (hb : b.NoMeas)
    (h : ∀ v, ι v ∉ b.supp) : IsIdle ι b :=
  ⟨hb, fun _ _ _ hN => mem_slicesM_one_of_isSupportedOn ι (QOp.isSupportedOn_of_mem_sp hN) h⟩

/-- **The run of idle locations** keeps the memory, shows only zeros, and performs multiples of the
identity on the qubits of the circuit. -/
theorem run_isIdle {ι : V ↪ V'} : ∀ {l : List (QOp V' R' × F2)},
    (∀ s ∈ l, IsIdle ι s.1) → (∀ s ∈ l, s.1.CanShow s.2) → ∀ r,
      runMem (noFault l) r = r ∧ (l.map Prod.snd).sum = 0 ∧
        runOps (noFault l) r ≤
          slicesM (splitEmb ι) (1 : Submodule ℂ (Matrix (V → F2) (V → F2) ℂ))
  | [], _, _, _ => ⟨rfl, rfl, one_le_slicesM _⟩
  | s :: l, h, hc, r => by
    have hs := h s List.mem_cons_self
    obtain ⟨h1, h2, h3⟩ := run_isIdle (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => hc s' (List.mem_cons_of_mem _ hs')) r
    have hn : s.1.next r s.2 = r := QOp.next_of_noMeas hs.1 r s.2
    refine ⟨?_, ?_, ?_⟩
    · change runMem (noFault l) (s.1.next r s.2) = r
      rw [hn, h1]
    · rw [List.map_cons, List.sum_cons, h2, add_zero]
      exact hc s List.mem_cons_self hs.1
    · change runOps (noFault l) (s.1.next r s.2) * s.1.sp False r s.2 ≤ _
      rw [hn]
      exact (mul_le_mul' h3 (hs.2 r s.2)).trans
        ((slicesM_mul_le _ _ _).trans (slicesM_mono _ (one_mul _).le))

/-- **Idle locations before and after a block.** -/
theorem IsBlock.append {ι : V ↪ V'} {ρ : R' → R} {K₁ K K₂ : List (QOp V' R')} {a : QOp V R}
    (h : IsBlock ι ρ K a) (h₁ : ∀ b ∈ K₁, IsIdle ι b) (h₂ : ∀ b ∈ K₂, IsIdle ι b)
    (hs₁ : ∀ b ∈ K₁, ∀ v, ι v ∈ b.supp → v ∈ a.supp)
    (hs₂ : ∀ b ∈ K₂, ∀ v, ι v ∈ b.supp → v ∈ a.supp) :
    IsBlock ι ρ (K₁ ++ (K ++ K₂)) a := by
  refine ⟨fun b hb => ?_, fun ha b hb => ?_, fun l hl hc r => ?_⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact hs₁ b hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact h.1 b hb
      · exact hs₂ b hb
  · rcases List.mem_append.1 hb with hb | hb
    · exact (h₁ b hb).1
    · rcases List.mem_append.1 hb with hb | hb
      · exact h.2.1 ha b hb
      · exact (h₂ b hb).1
  · obtain ⟨l₁, l', rfl, rfl, hl'⟩ := List.map_eq_append_iff.1 hl
    obtain ⟨l₀, l₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hl'
    have hc₁ : ∀ s ∈ l₁, s.1.CanShow s.2 := fun s hs => hc s (List.mem_append_left _ hs)
    have hc₀ : ∀ s ∈ l₀, s.1.CanShow s.2 := fun s hs =>
      hc s (List.mem_append_right _ (List.mem_append_left _ hs))
    have hc₂ : ∀ s ∈ l₂, s.1.CanShow s.2 := fun s hs =>
      hc s (List.mem_append_right _ (List.mem_append_right _ hs))
    obtain ⟨a1, a2, a3⟩ := run_isIdle (fun s hs => h₁ _ (List.mem_map_of_mem hs)) hc₁ r
    obtain ⟨b1, b2⟩ := h.2.2 l₀ rfl hc₀ r
    obtain ⟨c1, c2, c3⟩ := run_isIdle (fun s hs => h₂ _ (List.mem_map_of_mem hs)) hc₂
      (runMem (noFault l₀) r)
    have hsum : ((l₁ ++ (l₀ ++ l₂)).map Prod.snd).sum = (l₀.map Prod.snd).sum := by
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append, a2, c2, zero_add,
        add_zero]
    rw [hsum, noFault_append, noFault_append, runMem_append, runMem_append, runOps_append,
      runOps_append, a1, c1]
    refine ⟨b1, (mul_le_mul' ((mul_le_mul' c3 b2).trans (slicesM_mul_le _ _ _)) a3).trans
      ((slicesM_mul_le _ _ _).trans (slicesM_mono _ ?_))⟩
    rw [one_mul, mul_one]

omit [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] in
/-- A placed location measures only if the location does. -/
theorem QOp.IsPlaced.noMeas {ι : V ↪ V'} {ρ : R' → R} {a : QOp V R} {a' : QOp V' R'}
    (h : a.IsPlaced ι ρ a') (ha : a.NoMeas) : a'.NoMeas := by
  cases a <;> cases a' <;> first | exact False.elim h | exact ha

/-- **The placed location is a block.** -/
theorem QOp.IsPlaced.isBlock {ι : V ↪ V'} {ρ : R' → R} {a : QOp V R} {a' : QOp V' R'}
    (h : a.IsPlaced ι ρ a') : IsBlock ι ρ [a'] a := by
  refine ⟨fun b hb v hv => ?_, fun ha b hb => ?_, fun l hl _ r => ?_⟩
  · rw [List.mem_singleton.1 hb, h.supp] at hv
    exact (mem_map' ι).1 hv
  · rw [List.mem_singleton.1 hb]
    exact h.noMeas ha
  · obtain ⟨s, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hl
    rw [List.map_singleton, List.sum_singleton]
    refine ⟨h.next r s.2, ?_⟩
    change runOps [(s.1, False, s.2)] r ≤ _
    rw [runOps_singleton, h.sp]
    exact map_liftA_le_slicesM ι _

end Block

/-- Every location is placed along the identity. -/
theorem isPlaced_refl {V R : Type} (a : QOp V R) : a.IsPlaced (Function.Embedding.refl V) id a := by
  cases a with
  | cx _ _ => exact ⟨rfl, rfl⟩
  | meas _ _ => exact ⟨rfl, fun _ _ => rfl⟩
  | measX _ _ => exact ⟨rfl, fun _ _ => rfl⟩
  | pauli _ _ => exact ⟨rfl, fun _ => rfl⟩
  | phase _ _ => exact ⟨rfl, fun _ => rfl⟩
  | _ => exact rfl

/-- **A wait location is idle.** -/
theorem isIdle_idle {V Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (ι : V ↪ Q) (q : Q) : IsIdle ι (MemTower.QK.idle q).op := by
  refine ⟨trivial, fun r x => Submodule.span_le.2 ?_⟩
  rintro N (⟨h, -⟩ | ⟨o, -, rfl⟩)
  · exact h.elim
  · rw [MemTower.QK.gate_idle]
    exact Submodule.one_le.1 (one_le_slicesM _)

end MemEC

/-! ### Circuits made of blocks -/

namespace SteaneKit

open MemEC MemTower Kit.ACircuit

universe w

variable {u : Prop} {Q Q₁ Q₂ : Type} [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁]
  [Fintype Q₂] [DecidableEq Q₂] {n n₁ n₂ : ℕ} {Out : Type}

/-- The memory of a run of a circuit of the qubit family. -/
theorem memL_circOf (S : QSpec Q n Out) (h : ∀ j, InjOK u (S.kind j).op)
    (F : Fin (n + 2) → Prop) (v : ∀ j, (alphabet u).Ov ((circOf S h).prog.data.sh j))
    (l : List (Fin (n + 2))) (m : Q → F2) :
    (circOf S h).prog.data.memL v l m =
      runMem (l.map fun j => ((S.kind j).op, F j, ovb _ (v j))) m :=
  memL_eq_runMem (D := (circOf S h).prog.data) (q := fun j => (S.kind j).op) id
    (fun j m v => updOf_eq_next (S.kind j).op (h j) m v) F v l m

/-- **The fault runs of a circuit of the qubit family.** -/
theorem ops_circOf (S : QSpec Q n Out) (h : ∀ j, InjOK u (S.kind j).op)
    (F : Fin (n + 2) → Prop) (v : ∀ j, (alphabet u).Ov ((circOf S h).prog.data.sh j))
    (l : List (Fin (n + 2))) (m : Q → F2) :
    (circOf S h).prog.data.ops F v l m =
      runOps (l.map fun j => ((S.kind j).op, F j, ovb _ (v j))) m :=
  ops_eq_runOps (D := (circOf S h).prog.data) (q := fun j => (S.kind j).op) id
    (fun j m F v => locSp_shOf (S.kind j).op (h j) (cxNe_op (S.valid j)) F m v)
    (fun j m v => updOf_eq_next (S.kind j).op (h j) m v) F v l m

section Decoder

variable {S₁ : QSpec Q₁ n₁ Out} {S₂ : QSpec Q₂ n₂ Out} (h₁ : ∀ j, InjOK u (S₁.kind j).op)
  (h₂ : ∀ j, InjOK u (S₂.kind j).op) (ι : Q₂ ↪ Q₁) {l₀ : List (Fin (n₁ + 2))}
  {blk : Fin (n₂ + 2) → List (Fin (n₁ + 2))}

/-- **The decoder of a circuit made of blocks** (Lemma 15.7, eqs. (15.62), (15.63)): the locations
of `S₁` are idle locations `l₀` on further qubits, and then, for the locations `j` of `S₂` in
order, a block `blk j` of the location `j`. The bad locations are those with a fault in their
block. -/
theorem exists_isSpanDecoder_of_isBlock
    (hl : List.finRange (n₁ + 2) = l₀ ++ (List.finRange (n₂ + 2)).flatMap blk)
    (hl₀ : ∀ y ∈ l₀, (S₁.kind y).op.NoMeas ∧ ∀ v, ι v ∉ (S₁.kind y).op.supp)
    (hb : ∀ j, IsBlock ι (fun m => m ∘ ι) ((blk j).map fun y => (S₁.kind y).op) (S₂.kind j).op)
    (hin : ∃ c : ({b // b ∉ univ.map ι} → F2) → ℂ,
      ∀ x z, S₁.input ((splitEmb ι).symm (x, z)) = c z * S₂.input x)
    (hread : ∀ m σ, S₂.read (m ∘ ι) (σ ∘ ι) = S₁.read m σ) :
    ∃ Dec, IsSpanDecoder (circOf S₁ h₁).runSpan (circOf S₂ h₂).runSpan (blkBad blk)
      (circOf S₁ h₁).readR (circOf S₂ h₂).readR
      ((circOf S₁ h₁).Rec × ({b // b ∉ univ.map ι} → F2)) Dec := by
  classical
  -- the bits of a record and the decoded record
  let x : (circOf S₁ h₁).Rec → Fin (n₁ + 2) → F2 := fun o y => ovb _ ((circOf S₁ h₁).visR o y)
  have hx : ∀ o y, (S₁.kind y).op.CanShow (x o y) := fun o y => canShow_ovb _ (h₁ y) _
  have hsum : ∀ o j, (S₂.kind j).op.CanShow ((blk j).map (x o)).sum := by
    intro o j hj
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    exact hx o y ((hb j).2.1 hj _ (List.mem_map_of_mem hy))
  let ρ : (circOf S₁ h₁).Rec → (circOf S₂ h₂).Rec := fun o j =>
    (exists_ovb_eq (S₂.kind j).op (h₂ j) (hsum o j)).choose
  have hρ : ∀ o j, ovb _ ((circOf S₂ h₂).visR (ρ o) j) = ((blk j).map (x o)).sum := fun o j =>
    (exists_ovb_eq (S₂.kind j).op (h₂ j) (hsum o j)).choose_spec
  -- the runs without faults through the block of `j`
  have key : ∀ o j m,
      runMem (noFault ((blk j).map fun y => ((S₁.kind y).op, x o y))) m ∘ ι =
          (S₂.kind j).op.next (m ∘ ι) ((blk j).map (x o)).sum ∧
        runOps (noFault ((blk j).map fun y => ((S₁.kind y).op, x o y))) m ≤
          slicesM (splitEmb ι) ((S₂.kind j).op.sp False (m ∘ ι) ((blk j).map (x o)).sum) := by
    intro o j m
    have h := (hb j).2.2 ((blk j).map fun y => ((S₁.kind y).op, x o y))
      (by rw [List.map_map]; rfl) (fun s hs => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hs
        exact hx o y) m
    rw [List.map_map] at h
    exact h
  -- the memories and the operators of the two circuits
  have m₁ : ∀ o l m, (circOf S₁ h₁).prog.data.memL ((circOf S₁ h₁).visR o) l m =
      runMem (l.map fun y => ((S₁.kind y).op, False, x o y)) m := fun o l m =>
    memL_circOf S₁ h₁ (fun _ => False) ((circOf S₁ h₁).visR o) l m
  have p₁ : ∀ (F : Fin (n₁ + 2) → Prop) o l m,
      (circOf S₁ h₁).prog.data.ops F ((circOf S₁ h₁).visR o) l m =
        runOps (l.map fun y => ((S₁.kind y).op, F y, x o y)) m := fun F o l m =>
    ops_circOf S₁ h₁ F ((circOf S₁ h₁).visR o) l m
  have m₂ : ∀ o j m, (circOf S₂ h₂).prog.data.memL ((circOf S₂ h₂).visR (ρ o)) [j] m =
      (S₂.kind j).op.next m ((blk j).map (x o)).sum := fun o j m =>
    (memL_circOf S₂ h₂ (fun _ => False) ((circOf S₂ h₂).visR (ρ o)) [j] m).trans
      (congrArg ((S₂.kind j).op.next m) (hρ o j))
  have p₂ : ∀ (F : Fin (n₂ + 2) → Prop) o j m,
      (circOf S₂ h₂).prog.data.ops F ((circOf S₂ h₂).visR (ρ o)) [j] m =
        (S₂.kind j).op.sp (F j) m ((blk j).map (x o)).sum := fun F o j m =>
    ((ops_circOf S₂ h₂ F ((circOf S₂ h₂).visR (ρ o)) [j] m).trans (runOps_singleton _ _)).trans
      (congrArg ((S₂.kind j).op.sp (F j) m) (hρ o j))
  have hmemblk : ∀ o j m, (circOf S₁ h₁).prog.data.memL ((circOf S₁ h₁).visR o) (blk j) m ∘ ι =
      (circOf S₂ h₂).prog.data.memL ((circOf S₂ h₂).visR (ρ o)) [j] (m ∘ ι) := by
    intro o j m
    have h := (key o j m).1
    rw [noFault, List.map_map] at h
    exact ((congrArg (fun m : Q₁ → F2 => m ∘ ι) (m₁ o (blk j) m)).trans h).trans (m₂ o j _).symm
  have hopsblk : ∀ (Φ : Finset (Fin (n₁ + 2))) o j m,
      (circOf S₁ h₁).prog.data.ops (· ∈ Φ) ((circOf S₁ h₁).visR o) (blk j) m ≤
        slicesM (splitEmb ι) ((circOf S₂ h₂).prog.data.ops (· ∈ blkBad blk Φ)
          ((circOf S₂ h₂).visR (ρ o)) [j] (m ∘ ι)) := by
    intro Φ o j m
    rw [p₁, p₂]
    by_cases hj : j ∈ blkBad blk Φ
    · intro N hN z z'
      refine QOp.mem_sp_of_fault hj (isSupportedOn_block ι
        (isSupportedOn_of_mem_runOps (S := univ.filter fun b => ∀ v, ι v = b →
          v ∈ (S₂.kind j).op.supp) (fun s hs => ?_) hN) (fun v hv => ?_) z z')
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
        refine fun b hbs => mem_filter.2 ⟨mem_univ _, ?_⟩
        rintro v rfl
        exact (hb j).1 _ (List.mem_map_of_mem hy) v hbs
      · exact (mem_filter.1 hv).2 v rfl
    · have h := (key o j m).2
      rw [noFault, List.map_map] at h
      refine le_trans (le_of_eq ?_) (h.trans (slicesM_mono _ (QOp.sp_mono False.elim _ _)))
      refine congrArg (fun l => runOps l m) (List.map_congr_left fun y hy => ?_)
      have hy' : (y ∈ Φ) = False := eq_false fun h' => hj (mem_blkBad.2 ⟨y, hy, h'⟩)
      change ((S₁.kind y).op, y ∈ Φ, x o y) = ((S₁.kind y).op, False, x o y)
      rw [hy']
  -- the idle prefix
  have hpre : ∀ (Φ : Finset (Fin (n₁ + 2))) o,
      (circOf S₁ h₁).prog.data.memL ((circOf S₁ h₁).visR o) l₀ 0 = 0 ∧
        (circOf S₁ h₁).prog.data.ops (· ∈ Φ) ((circOf S₁ h₁).visR o) l₀ 0 ≤
          slicesM (splitEmb ι) (1 : Submodule ℂ (Matrix (Q₂ → F2) (Q₂ → F2) ℂ)) := by
    intro Φ o
    rw [m₁, p₁]
    refine ⟨runMem_of_noMeas (fun s hs => ?_) 0, fun N hN => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
      exact (hl₀ y hy).1
    · refine mem_slicesM_one_of_isSupportedOn ι
        (isSupportedOn_of_mem_runOps (S := univ.filter fun b => ∀ v, ι v ≠ b) (fun s hs => ?_) hN)
        fun v hv => (mem_filter.1 hv).2 v rfl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
      refine fun b hbs => mem_filter.2 ⟨mem_univ _, ?_⟩
      rintro v rfl
      exact (hl₀ y hy).2 v hbs
  have hfl : (List.finRange (n₂ + 2)).flatMap (fun j => [j]) = List.finRange (n₂ + 2) :=
    List.flatMap_singleton' _
  have hm0 : ∀ o, (circOf S₁ h₁).prog.data.memL ((circOf S₁ h₁).visR o) (List.finRange (n₁ + 2)) 0 =
      (circOf S₁ h₁).prog.data.memL ((circOf S₁ h₁).visR o)
        ((List.finRange (n₂ + 2)).flatMap blk) 0 := by
    intro o
    rw [hl]
    exact (LocData.memL_append _ _ _ _ _).trans (congrArg _ (hpre ∅ o).1)
  refine (circOf S₁ h₁).exists_isSpanDecoder_of_ops_le (circOf S₂ h₂) (splitEmb ι)
    (fun m => m ∘ ι) ρ (blkBad blk) (fun o => ?_) (fun Φ o => ?_) hin fun m σ => hread m σ
  · have h2 := LocData.memL_flatMap (D₁ := (circOf S₁ h₁).prog.data)
      (D₂ := (circOf S₂ h₂).prog.data) (fun m : Q₁ → F2 => m ∘ ι)
      (ks := List.finRange (n₂ + 2)) (g := fun j => [j]) (fun j _ m => hmemblk o j m) 0
    rw [hfl] at h2
    exact (congrArg (fun m : Q₁ → F2 => m ∘ ι) (hm0 o)).trans h2
  · have h2 := LocData.ops_flatMap_le (D₁ := (circOf S₁ h₁).prog.data)
      (D₂ := (circOf S₂ h₂).prog.data) (splitEmb ι) (fun m : Q₁ → F2 => m ∘ ι)
      (ks := List.finRange (n₂ + 2)) (g := fun j => [j]) (fun j _ m => hmemblk o j m)
      (fun j _ m => hopsblk Φ o j m) 0
    rw [hfl] at h2
    have h3 : (circOf S₁ h₁).prog.data.ops (· ∈ Φ) ((circOf S₁ h₁).visR o)
        (List.finRange (n₁ + 2)) 0 =
          (circOf S₁ h₁).prog.data.ops (· ∈ Φ) ((circOf S₁ h₁).visR o)
            ((List.finRange (n₂ + 2)).flatMap blk) 0 *
          (circOf S₁ h₁).prog.data.ops (· ∈ Φ) ((circOf S₁ h₁).visR o) l₀ 0 := by
      rw [hl]
      refine (LocData.ops_append _ _ _ _ _ _).trans ?_
      exact congrArg (fun m => (circOf S₁ h₁).prog.data.ops (· ∈ Φ) ((circOf S₁ h₁).visR o)
        ((List.finRange (n₂ + 2)).flatMap blk) m *
          (circOf S₁ h₁).prog.data.ops (· ∈ Φ) ((circOf S₁ h₁).visR o) l₀ 0) (hpre Φ o).1
    exact (h3.le.trans (mul_le_mul' h2 (hpre Φ o).2)).trans
      ((slicesM_mul_le _ _ _).trans (slicesM_mono _ (mul_one _).le))

/-- **The step of Lemma 15.7 for a circuit made of blocks** of at most `m` locations: a bound for
all coherent families of `S₂` with the rate `(1 + p) ^ m - 1` holds for those of `S₁` with the
rate `p`. -/
theorem cohClose_of_isBlock [Fintype Out] [DecidableEq Out]
    (hl : List.finRange (n₁ + 2) = l₀ ++ (List.finRange (n₂ + 2)).flatMap blk)
    (hl₀ : ∀ y ∈ l₀, (S₁.kind y).op.NoMeas ∧ ∀ v, ι v ∉ (S₁.kind y).op.supp)
    (hb : ∀ j, IsBlock ι (fun m => m ∘ ι) ((blk j).map fun y => (S₁.kind y).op) (S₂.kind j).op)
    (hin : ∃ c : ({b // b ∉ univ.map ι} → F2) → ℂ,
      ∀ x z, S₁.input ((splitEmb ι).symm (x, z)) = c z * S₂.input x)
    (hread : ∀ m σ, S₂.read (m ∘ ι) (σ ∘ ι) = S₁.read m σ) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ j, (blk j).length ≤ m) {p ε : ℝ} {τ : Out → ℝ} (hp : 0 ≤ p)
    (h : CohClose.{w} (circOf S₂ h₂) ((1 + p) ^ m - 1) τ ε) :
    CohClose.{w} (circOf S₁ h₁) p τ ε := by
  classical
  obtain ⟨Dec, hDec⟩ := exists_isSpanDecoder_of_isBlock h₁ h₂ ι hl hl₀ hb hin hread
  refine h.of_blkBad hDec (fun j j' y hy hy' => by_contra fun hne => ?_) hm1 hm hp
  have hnd := List.nodup_finRange (n₁ + 2)
  rw [hl] at hnd
  have hpw := (List.nodup_flatMap.1 (List.nodup_append.1 hnd).2.1).2
  have hsymm : Std.Symm (Function.onFun List.Disjoint blk) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  exact hpw.forall (List.mem_finRange j) (List.mem_finRange j') hne hy hy'

end Decoder

end SteaneKit

end HilbertMB
