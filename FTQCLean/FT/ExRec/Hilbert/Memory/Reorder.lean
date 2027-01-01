/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Compile
import FTQCLean.FT.ExRec.Hilbert.Memory.ClassicalMemoryLevel

/-!
# Lemma 14.5 in the memory model: moving the cut EC gadgets into the exRec of their consumer

In `FT(C)` built by `HilbertMB.MemTower.QSpec.compile` (`FTQCLean.FT.ExRec.Hilbert.Memory.Compile`)
the EC gadget of the link from a location `j` to the next location `c` acting on a block `q` runs
right after the gadget of `j`, and the locations of `C` strictly between `j` and `c` (on other
blocks) run after it. Procedure 14.1 (`DagExRec.Wiring.cutBy`) gives the faults of that EC gadget
to the exRec of `c` alone when `c` is bad. In the class of faults seeing the selected gate
(`FTQCLean.FT.ExRec.Hilbert.Memory.ViewNoise`) the gadget can be moved to just before the gadget of
`c`: it commutes with every location in between. This file proves that reordering for every
realization of every compiled circuit and every truncation.

## Main definitions

* `HilbertStrip.listComp`: the composition of maps along a list.
* `HilbertStrip.CKFam.uni`: a memory-controlled instrument with a constant index type (the
  locations of a `ViewRealization` are of this form).
* `MemTower.QK.wr`, `QK.ReadsOn`: the memory slots a location of the family writes (the slot of a
  measured qubit) and the slots its instrument depends on.
* `MemTower.QSpec.tgt`, `QSpec.rkey`, `QSpec.rectL` (**the rectangles for a truncation `cut`**):
  the locations of the compiled circuit belonging to the rectangle of the location `j` of `C`: the
  cut trailing EC gadgets of the links entering `j`, then the segment of `j` without its cut
  trailing EC gadgets, each in time order.

## Main results

* `HilbertStrip.listComp_eq_of_perm` (**reordering commuting maps**): the compositions along two
  orders of the same list agree when every inverted pair commutes; `listComp_finRange_regroup`:
  regrouping by a key.
* `HilbertStrip.CKFam.commute_step_uni`: two memory-controlled instruments commute when neither
  changes the other's operators through the memory, their updates commute and their operators
  commute.
* `QSpec.commute_loc`, `QSpec.commute_loc_local`: in a realization with (block-local) faults
  seeing the selected gate, locations on disjoint blocks commute when neither reads the slots the
  other writes. A faulty location reads the memory only through its selected instrument, hence
  only on the slots its ideal instrument reads.
* `ecK_supp`, `ecK_wr`, `ecK_reads`, `segOp_supp`, `segOp_reads`: the footprints of the compiled
  locations. The EC gadget of `q` acts on the block `q`, reads and writes only record slots of
  `q`, never a data slot; every location of the segment of `j` acts on the blocks of `j` and reads
  only the slots of the blocks of `j` and the data slots of all blocks (through the decoded
  memory `memDecQ`).
* `QSpec.commute_ecK`, `commute_ecK_seg`, `commute_ecK_ecK`: an EC location of the block `q`
  commutes with the locations of the segments of locations not acting on `q`, and with the EC
  locations of other blocks.
* `QSpec.commute_of_tgt`: every inversion of the regrouping is such a pair.
* `QSpec.state_eq_listComp_rect` (**the compiled circuit regrouped into rectangles**): for every
  realization of the compiled circuit with block-local faults seeing the selected gate and every
  truncation, the final classical-quantum state is that of the rectangles of `j = 0, …, n + 1`
  applied in order.

The rectangles read the memory only through the decoded memory and update it as their location:
`FTQCLean.FT.ExRec.Hilbert.Memory.Fibre`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, 14.2, 14.3, Procedure 14.1,
Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertStrip

/-! ### Composing maps along a list, and reordering commuting maps -/

section ListComp

variable {ι α : Type*} (T : ι → α → α)

/-- **The maps `T a` for `a` in the list, applied first to last.** -/
def listComp : List ι → α → α
  | [] => id
  | a :: l => listComp l ∘ T a

@[simp]
theorem listComp_nil : listComp T [] = id :=
  rfl

@[simp]
theorem listComp_cons (a : ι) (l : List ι) : listComp T (a :: l) = listComp T l ∘ T a :=
  rfl

theorem listComp_append (l₁ l₂ : List ι) :
    listComp T (l₁ ++ l₂) = listComp T l₂ ∘ listComp T l₁ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, listComp_cons, ih, listComp_cons, Function.comp_assoc]

theorem listComp_flatMap {κ : Type*} (f : κ → List ι) (ks : List κ) :
    listComp T (ks.flatMap f) = listComp (fun k => listComp T (f k)) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [List.flatMap_cons, listComp_append, ih, listComp_cons]

variable {T}

/-- A map commuting with every map of a list commutes with their composition. -/
theorem commute_listComp {a : ι} :
    ∀ {l : List ι}, (∀ b ∈ l, Function.Commute (T a) (T b)) →
      Function.Commute (T a) (listComp T l)
  | [], _ => Function.Commute.id_right
  | b :: _, h => (commute_listComp fun c hc => h c (List.mem_cons_of_mem b hc)).comp_right
      (h b List.mem_cons_self)

/-- **Reordering commuting maps.** If `l'` is a permutation of the list without repetition `l`,
and every two members of `l` whose order is inverted in `l'` (`a` before `b` in `l` by `R₁`, `b`
before `a` in `l'` by `R₂`) commute, the compositions along `l` and `l'` agree. -/
theorem listComp_eq_of_perm {R₁ R₂ : ι → ι → Prop} :
    ∀ {l l' : List ι}, l.Perm l' → l.Nodup → l.Pairwise R₁ → l'.Pairwise R₂ →
      (∀ a ∈ l, ∀ b ∈ l, R₁ a b → R₂ b a → Function.Commute (T a) (T b)) →
      listComp T l = listComp T l'
  | [], l', hp, _, _, _, _ => by rw [hp.nil_eq]
  | a :: l₀, l', hp, hnd, h₁, h₂, hc => by
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (hp.subset List.mem_cons_self)
    have hnd' : (u ++ a :: v).Nodup := hp.nodup_iff.1 hnd
    have hau : a ∉ u := fun h => by
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 a h a List.mem_cons_self rfl
    have hu : ∀ x ∈ u, Function.Commute (T a) (T x) := by
      intro x hx
      have hxl : x ∈ a :: l₀ := hp.symm.subset (List.mem_append_left _ hx)
      have hxa : x ≠ a := fun h => hau (h ▸ hx)
      have hx₀ : x ∈ l₀ := (List.mem_cons.1 hxl).resolve_left hxa
      have hR₁ : R₁ a x := (List.pairwise_cons.1 h₁).1 x hx₀
      have hR₂ : R₂ x a := (List.pairwise_append.1 h₂).2.2 x hx a List.mem_cons_self
      exact hc a List.mem_cons_self x hxl hR₁ hR₂
    have hp₀ : l₀.Perm (u ++ v) :=
      (List.perm_cons a).1 (hp.trans List.perm_middle)
    have hsub : (u ++ v).Sublist (u ++ a :: v) :=
      (List.Sublist.refl u).append (List.sublist_cons_self a v)
    have ih : listComp T l₀ = listComp T (u ++ v) :=
      listComp_eq_of_perm hp₀ hnd.of_cons h₁.of_cons (h₂.sublist hsub)
        fun x hx y hy => hc x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    rw [listComp_cons, ih, listComp_append, listComp_append, listComp_cons]
    funext x
    exact congrArg (listComp T v) ((commute_listComp hu) x).symm

end ListComp

/-! ### Memory-controlled instruments with a constant index type -/

namespace CKFam

variable {X M : Type}

/-- **A memory-controlled instrument with a constant index type**: the Kraus operators `op m`
indexed by `I` for every memory value `m`, and the next memory value `nxt m k`. -/
def uni (I : Type) [Fintype I] (op : M → I → Matrix X X ℂ) (nxt : M → I → M) : CKFam X M :=
  ⟨fun m => ⟨I, op m⟩, nxt⟩

variable [Fintype X] [Fintype M] [DecidableEq M]

/-- **Two memory-controlled instruments commute** when neither changes the operators of the
other through the memory, their memory updates commute, and their Kraus operators commute. -/
theorem commute_step_uni {I J : Type} [Fintype I] [Fintype J] {opF : M → I → Matrix X X ℂ}
    {nxtF : M → I → M} {opG : M → J → Matrix X X ℂ} {nxtG : M → J → M}
    (hF : ∀ m b, opF (nxtG m b) = opF m) (hG : ∀ m a, opG (nxtF m a) = opG m)
    (hn : ∀ m a b, nxtF (nxtG m b) a = nxtG (nxtF m a) b)
    (hc : ∀ m a b, opG m b * opF m a = opF m a * opG m b) :
    Function.Commute (uni I opF nxtF).step (uni J opG nxtG).step := by
  intro ρ
  rw [← step_comp, ← step_comp]
  funext m''
  simp only [step]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ∑ p : (Σ _ : J, I), (if nxtF (nxtG m p.1) p.2 = m'' then
      (opF (nxtG m p.1) p.2 * opG m p.1) * ρ m * (opF (nxtG m p.1) p.2 * opG m p.1)ᴴ else 0) =
    ∑ p : (Σ _ : I, J), (if nxtG (nxtF m p.1) p.2 = m'' then
      (opG (nxtF m p.1) p.2 * opF m p.1) * ρ m * (opG (nxtF m p.1) p.2 * opF m p.1)ᴴ else 0)
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hF, hG, hn, hc]

/-- **A chain of memory-controlled instruments is the composition of their steps.** -/
theorem step_chain_eq_listComp [DecidableEq X] (f : ℕ → CKFam X M) (a : ℕ) :
    ∀ m, (chain f a m).step = listComp (fun i => (f i).step) (List.range' a m)
  | 0 => funext fun ρ => step_one ρ
  | m + 1 => by
    funext ρ
    rw [chain, step_comp, step_chain_eq_listComp f a m, List.range'_concat, listComp_append]
    simp

end CKFam

theorem listComp_map {ι κ α : Type*} (T : κ → α → α) (g : ι → κ) (l : List ι) :
    listComp T (l.map g) = listComp (T ∘ g) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, listComp_cons, ih, listComp_cons]; rfl

/-- **Regrouping commuting maps by a key.** The maps `T y` of `y = 0, …, N - 1`, applied in
order, act as the maps of the key `0`, then those of the key `1`, …, each group in order,
provided every two maps whose order is inverted commute. -/
theorem listComp_finRange_regroup {α : Type*} {N K : ℕ} (T : Fin N → α → α) (g : Fin N → ℕ)
    (hg : ∀ y, g y < K) (hc : ∀ a b, a < b → g b < g a → Function.Commute (T a) (T b)) :
    listComp T (List.finRange N) =
      listComp (fun k => listComp T ((List.finRange N).filter fun y => g y = k))
        (List.range K) := by
  rw [← listComp_flatMap]
  have hnd :
      ((List.range K).flatMap fun k => (List.finRange N).filter fun y => g y = k).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => (List.nodup_finRange N).filter _, ?_⟩
    refine (List.pairwise_lt_range (n := K)).imp fun {k₁ k₂} hk => ?_
    intro y h₁ h₂
    simp only [List.mem_filter, decide_eq_true_eq] at h₁ h₂
    omega
  refine listComp_eq_of_perm (R₁ := (· < ·)) (R₂ := fun a b => g a < g b ∨ (g a = g b ∧ a < b))
    ?_ (List.nodup_finRange N) (List.pairwise_lt_finRange N) ?_ ?_
  · refine (List.perm_ext_iff_of_nodup (List.nodup_finRange N) hnd).2 fun y => ?_
    simp only [List.mem_finRange, List.mem_flatMap, List.mem_range, List.mem_filter,
      decide_eq_true_eq, true_iff]
    exact ⟨g y, hg y, trivial, rfl⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun k _ => ((List.pairwise_lt_finRange N).filter _).imp_of_mem fun {a b} ha hb hab =>
      Or.inr ⟨?_, hab⟩, (List.pairwise_lt_range (n := K)).imp fun {k₁ k₂} hk => ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      rw [ha.2, hb.2]
    · intro a ha b hb
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      left
      omega
  · intro a _ b _ hab hba
    rcases hba with h | ⟨-, h⟩
    · exact hc a b hab h
    · exact absurd (lt_trans hab h) (lt_irrefl a)

end HilbertStrip

/-! ### Footprints of the locations of the family -/

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

namespace QK

variable {Q : Type} [DecidableEq Q]

/-- **The memory slots a location writes**: the slot of a measured qubit. -/
def wr : QK Q → Finset Q
  | measZ q => {q}
  | measX q => {q}
  | _ => ∅

/-- The value a location writes into its slots. -/
def wv : (a : QK Q) → a.op.O → F2
  | prep _, _ => 0
  | had _, _ => 0
  | cx _ _, _ => 0
  | measZ _, o => o
  | measX _, o => o
  | pauli _ _, _ => 0
  | phase _ _, _ => 0
  | inj _, _ => 0

theorem wr_subset_supp : ∀ a : QK Q, a.wr ⊆ a.supp
  | prep _ => empty_subset _
  | had _ => empty_subset _
  | cx _ _ => empty_subset _
  | measZ _ => subset_rfl
  | measX _ => subset_rfl
  | pauli _ _ => empty_subset _
  | phase _ _ => empty_subset _
  | inj _ => empty_subset _

/-- **The memory update of a location overwrites its slots only.** -/
theorem upd_eq : ∀ (a : QK Q) (m : Q → F2) (o : a.op.O),
    a.op.upd m o = fun x => if x ∈ a.wr then a.wv o else m x
  | prep _, _, _ => by simp [wr]; rfl
  | had _, _, _ => by simp [wr]; rfl
  | cx _ _, _, _ => by simp [wr]; rfl
  | measZ q, m, o => by
    funext x
    simp only [wr, mem_singleton, wv]
    exact Function.update_apply m q o x
  | measX q, m, o => by
    funext x
    simp only [wr, mem_singleton, wv]
    exact Function.update_apply m q o x
  | pauli _ _, _, _ => by simp [wr]; rfl
  | phase _ _, _, _ => by simp [wr]; rfl
  | inj _, _, _ => by simp [wr]; rfl

theorem upd_apply_of_notMem (a : QK Q) (m : Q → F2) (o : a.op.O) {x : Q} (hx : x ∉ a.wr) :
    a.op.upd m o x = m x := by
  rw [upd_eq]
  exact ite_eq_right_iff.2 fun h => absurd h hx

/-- **Locations writing disjoint slots update the memory in either order.** -/
theorem upd_comm (a b : QK Q) (h : Disjoint a.wr b.wr) (m : Q → F2) (oa : a.op.O)
    (ob : b.op.O) : a.op.upd (b.op.upd m ob) oa = b.op.upd (a.op.upd m oa) ob := by
  rw [upd_eq, upd_eq, upd_eq, upd_eq]
  funext x
  by_cases ha : x ∈ a.wr
  · have hb : x ∉ b.wr := disjoint_left.1 h ha
    simp [ha, hb]
  · simp [ha]

variable [Fintype Q]

/-- **A location reading the memory on the slots `S` only**: its instrument is the same for two
memories agreeing on `S`. -/
def ReadsOn (a : QK Q) (S : Set Q) : Prop :=
  ∀ m m' : Q → F2, (∀ x ∈ S, m x = m' x) → a.op.gate m = a.op.gate m'

theorem ReadsOn.mono {a : QK Q} {S S' : Set Q} (h : a.ReadsOn S) (hS : S ⊆ S') :
    a.ReadsOn S' :=
  fun m m' hm => h m m' fun x hx => hm x (hS hx)

/-- **A location that reads the memory on two sets of slots** reads it on their intersection. -/
theorem ReadsOn.inter {a : QK Q} {S S' : Set Q} (h : a.ReadsOn S) (h' : a.ReadsOn S') :
    a.ReadsOn (S ∩ S') := by
  classical
  intro m m' hm
  refine (h m (fun x => if x ∈ S then m x else m' x) fun x hx => (ite_eq_left hx).symm).trans
    (h' _ m' fun x hx => ?_)
  by_cases hs : x ∈ S
  · exact (ite_eq_left hs).trans (hm x ⟨hs, hx⟩)
  · exact ite_eq_right hs

theorem readsOn_prep (q : Q) (S : Set Q) : (prep q).ReadsOn S := fun _ _ _ => rfl

theorem readsOn_had (q : Q) (S : Set Q) : (had q).ReadsOn S := fun _ _ _ => rfl

theorem readsOn_cx (q q' : Q) (S : Set Q) : (cx q q').ReadsOn S := fun _ _ _ => rfl

theorem readsOn_measZ (q : Q) (S : Set Q) : (measZ q).ReadsOn S := fun _ _ _ => rfl

theorem readsOn_measX (q : Q) (S : Set Q) : (measX q).ReadsOn S := fun _ _ _ => rfl

theorem readsOn_pauli (q : Q) {f : (Q → F2) → F2 × F2} {S : Set Q}
    (hf : ∀ m m' : Q → F2, (∀ x ∈ S, m x = m' x) → f m = f m') : (pauli q f).ReadsOn S :=
  fun m m' hm => by
    funext o
    change place1 q (xzMat (f m).1 (f m).2) = place1 q (xzMat (f m').1 (f m').2)
    rw [hf m m' hm]

/-- A classically controlled phase gate whose control depends only on the memory slots of `S`
reads the memory only on `S`. -/
theorem readsOn_phase (q : Q) {f : (Q → F2) → ZMod 4} {S : Set Q}
    (hf : ∀ m m' : Q → F2, (∀ x ∈ S, m x = m' x) → f m = f m') : (phase q f).ReadsOn S :=
  fun m m' hm => by
    funext o
    change place1 q (phaseM (f m)) = place1 q (phaseM (f m'))
    rw [hf m m' hm]

/-- An injection reads no memory. -/
theorem readsOn_inj (q : Q) (S : Set Q) : (inj q).ReadsOn S := fun _ _ _ => rfl

end QK

/-! ### Commuting locations in a realization with faults seeing the selected gate -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

/-- **Two locations commute** in a realization with faults seeing the selected gate when they
write disjoint slots, neither reads the slots the other writes, and their Kraus operators
commute. -/
theorem commute_loc {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
    (r : A.circuit.ViewRealization R F) {y₁ y₂ : Fin (n + 2)}
    (hw : Disjoint (A.kind y₁).wr (A.kind y₂).wr)
    (h₁ : (A.kind y₁).ReadsOn {x | x ∉ (A.kind y₂).wr})
    (h₂ : (A.kind y₂).ReadsOn {x | x ∉ (A.kind y₁).wr})
    (hc : ∀ m k₁ k₂, r.op y₂ ((A.kind y₂).op.gate m) k₂ * r.op y₁ ((A.kind y₁).op.gate m) k₁ =
      r.op y₁ ((A.kind y₁).op.gate m) k₁ * r.op y₂ ((A.kind y₂).op.gate m) k₂) :
    Function.Commute (r.loc y₁).step (r.loc y₂).step := by
  have g₁ : ∀ m o, (A.kind y₁).op.gate ((A.kind y₂).op.upd m o) = (A.kind y₁).op.gate m :=
    fun m o => h₁ _ _ fun x hx => QK.upd_apply_of_notMem _ _ _ hx
  have g₂ : ∀ m o, (A.kind y₂).op.gate ((A.kind y₁).op.upd m o) = (A.kind y₂).op.gate m :=
    fun m o => h₂ _ _ fun x hx => QK.upd_apply_of_notMem _ _ _ hx
  refine CKFam.commute_step_uni (I := r.I y₁) (J := r.I y₂)
    (opF := fun m => r.op y₁ ((A.kind y₁).op.gate m))
    (nxtF := fun m k => (A.kind y₁).op.upd m (r.outc y₁ ((A.kind y₁).op.gate m) k))
    (opG := fun m => r.op y₂ ((A.kind y₂).op.gate m))
    (nxtG := fun m k => (A.kind y₂).op.upd m (r.outc y₂ ((A.kind y₂).op.gate m) k))
    (fun m b => ?_) (fun m a => ?_) (fun m a b => ?_) hc
  · exact congrArg (r.op y₁) (g₁ m _)
  · exact congrArg (r.op y₂) (g₂ m _)
  · erw [g₁, g₂]
    exact QK.upd_comm _ _ hw _ _ _

/-- **Locations on disjoint qubits commute** in a realization with block-local faults seeing the
selected gate, when neither reads the slots the other writes. -/
theorem commute_loc_local {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (n + 2))}
    (r : A.circuit.ViewLocalRealization A.blk Eb F) {y₁ y₂ : Fin (n + 2)}
    (hd : Disjoint (A.blk y₁) (A.blk y₂))
    (h₁ : (A.kind y₁).ReadsOn {x | x ∉ (A.kind y₂).wr})
    (h₂ : (A.kind y₂).ReadsOn {x | x ∉ (A.kind y₁).wr}) :
    Function.Commute (r.loc y₁).step (r.loc y₂).step :=
  A.commute_loc r.toViewRealization
    (hd.mono (QK.wr_subset_supp _) (QK.wr_subset_supp _)) h₁ h₂ fun m k₁ k₂ =>
      AdaptiveCM.isBlockLocal_commute (r.loc_local y₂ m k₂) (r.loc_local y₁ m k₁) hd.symm

end QSpec

/-! ### Footprints of the locations of the compiled circuit -/

section Footprints

variable {Q' : Type} {α R : Type}

theorem conv_wr (ι : α → Q') (rd : (Q' → F2) → R) :
    ∀ (a : QOp α R) {x : Q'}, x ∈ (conv ι rd a).wr →
      ∃ y w, (a = .meas y w ∨ a = .measX y w) ∧ x = ι y
  | .meas y w, x, hx => ⟨y, w, Or.inl rfl, by simpa [conv, QK.wr] using hx⟩
  | .measX y w, x, hx => ⟨y, w, Or.inr rfl, by simpa [conv, QK.wr] using hx⟩
  | .prep _, _, hx => by simp [conv, QK.wr] at hx
  | .had _, _, hx => by simp [conv, QK.wr] at hx
  | .cx _ _, _, hx => by simp [conv, QK.wr] at hx
  | .pauli _ _, _, hx => by simp [conv, QK.wr] at hx
  | .phase _ _, _, hx => by simp [conv, QK.wr] at hx
  | .inj _, _, hx => by simp [conv, QK.wr] at hx

theorem conv_reads [Fintype Q'] [DecidableEq Q'] (ι : α → Q') {rd : (Q' → F2) → R} {S : Set Q'}
    (hrd : ∀ m m' : Q' → F2, (∀ x ∈ S, m x = m' x) → rd m = rd m') :
    ∀ a : QOp α R, (conv ι rd a).ReadsOn S
  | .prep _ => QK.readsOn_prep _ _
  | .had _ => QK.readsOn_had _ _
  | .cx _ _ => QK.readsOn_cx _ _ _
  | .meas _ _ => QK.readsOn_measZ _ _
  | .measX _ _ => QK.readsOn_measX _ _
  | .pauli _ f => QK.readsOn_pauli _ fun m m' h => by
      change f (rd m) = f (rd m')
      rw [hrd m m' h]
  | .phase _ f => QK.readsOn_phase _ fun m m' h => by
      change f (rd m) = f (rd m')
      rw [hrd m m' h]
  | .inj _ => QK.readsOn_inj _ _

variable {Q : Type}

theorem memDecQ_congr {m m' : Q × MQ → F2} (h : ∀ x ∈ {x : Q × MQ | ∃ i, x.2 = dq i},
    m x = m' x) : memDecQ m = memDecQ m' := by
  funext q
  simp only [memDecQ]
  congr 1
  funext i
  exact h (q, dq i) ⟨i, rfl⟩

/-- The EC gadget of the block `q` acts on the qubits of the block. -/
theorem ecK_supp [DecidableEq Q] (q : Q) (l : ℕ) : ∀ x ∈ (ecK q l).supp, x.1 = q := by
  intro x hx
  rw [ecK, conv_supp (ecRd q) (ιB_injective q)] at hx
  obtain ⟨y, -, rfl⟩ := mem_map.1 hx
  rfl

/-- **The EC gadget of the block `q` writes record slots of the block only**, never a data
slot. -/
theorem ecK_wr (q : Q) (l : ℕ) : ∀ x ∈ (ecK q l).wr, x.1 = q ∧ ∀ i, x.2 ≠ dq i := by
  intro x hx
  obtain ⟨y, w, hy, rfl⟩ := conv_wr (ιB q) (ecRd q) (ecOp l) hx
  obtain ⟨c, u, rfl, -⟩ := ecOp_meas l hy
  exact ⟨rfl, ecSlot_ne_dq c (vSlot u)⟩

/-- **The EC gadget of the block `q` reads record slots of the block only.** -/
theorem ecK_reads [Fintype Q] [DecidableEq Q] (q : Q) (l : ℕ) :
    (ecK q l).ReadsOn {x | x.1 = q ∧ ∀ i, x.2 ≠ dq i} :=
  conv_reads (ιB q) (fun m m' h => by
    funext c p
    exact h (q, ecSlot c p) ⟨rfl, ecSlot_ne_dq c p⟩) (ecOp l)

theorem vK_supp [DecidableEq Q] (q : Q) (l : ℕ) : ∀ x ∈ (vK q l).supp, x.1 = q := by
  intro x hx
  rw [vK, conv_supp (vRd q) (ιP_injective q)] at hx
  obtain ⟨y, -, rfl⟩ := mem_map.1 hx
  rfl

theorem vK_reads [Fintype Q] [DecidableEq Q] (q : Q) (l : ℕ) : (vK q l).ReadsOn {x | x.1 = q} :=
  conv_reads (ιP q) (fun m m' h => by
    funext p
    exact h (q, .inl (p.1.succ, p.2)) rfl) (vOp l)

/-- The encoder of an injected state acts on the block `q` only. -/
theorem iK_supp [DecidableEq Q] (q : Q) (l : ℕ) : ∀ x ∈ (iK q l).supp, x.1 = q := by
  intro x hx
  rw [iK, conv_supp (fun _ => ()) (ιD_injective q)] at hx
  obtain ⟨y, -, rfl⟩ := mem_map.1 hx
  rfl

/-- The encoder of an injected state reads no memory. -/
theorem iK_reads [Fintype Q] [DecidableEq Q] (q : Q) (l : ℕ) (S : Set (Q × MQ)) :
    (iK q l).ReadsOn S :=
  conv_reads (ιD q) (fun _ _ _ => rfl) (injOp l)

/-- **The locations of the segment of `a` act on the blocks of `a`.** -/
theorem segOp_supp [DecidableEq Q] (a : QK Q) (t : ℕ) : ∀ x ∈ (segOp a t).supp, x.1 ∈ a.supp := by
  intro x hx
  cases a with
  | prep q =>
    simp only [segOp, segPrep] at hx
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton]
    split_ifs at hx
    · exact vK_supp q t x hx
    · exact ecK_supp q _ x hx
  | had q =>
    simp only [segOp, seg1] at hx
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton]
    split_ifs at hx
    · simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hx
      rw [hx]
    · exact ecK_supp q _ x hx
  | cx q q' =>
    simp only [segOp, segCx] at hx
    simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton]
    split_ifs at hx
    · simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact Or.inl (ecK_supp q _ x hx)
    · right
      generalize t - 233 = u at hx
      exact ecK_supp q' u x hx
  | measZ q =>
    simp only [segOp, segMeas] at hx
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton]
    split_ifs at hx
    · simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hx
      rw [hx]
    · exact vK_supp q _ x hx
    · simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hx
      rw [hx]
    · exact ecK_supp q _ x hx
  | measX q =>
    simp only [segOp, segMeas] at hx
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton]
    split_ifs at hx
    · simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hx
      rw [hx]
    · exact vK_supp q _ x hx
    · simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hx
      rw [hx]
    · exact ecK_supp q _ x hx
  | pauli q f =>
    simp only [segOp, seg1] at hx
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton]
    split_ifs at hx
    · simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hx
      rw [hx]
    · exact ecK_supp q _ x hx
  | phase q f =>
    simp only [segOp, seg1] at hx
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton]
    split_ifs at hx
    · simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at hx
      rw [hx]
    · exact ecK_supp q _ x hx
  | inj q =>
    simp only [segOp, segInj] at hx
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton]
    split_ifs at hx
    · exact iK_supp q t x hx
    · exact ecK_supp q _ x hx

/-- **The locations of the segment of `a` read the data slots of all blocks (through the decoded
memory) and the slots of the blocks of `a` only.** -/
theorem segOp_reads [Fintype Q] [DecidableEq Q] (a : QK Q) (t : ℕ) :
    (segOp a t).ReadsOn {x | x.1 ∈ a.supp ∨ ∃ i, x.2 = dq i} := by
  have hdec : ∀ m m' : Q × MQ → F2,
      (∀ x ∈ {x : Q × MQ | x.1 ∈ a.supp ∨ ∃ i, x.2 = dq i}, m x = m' x) →
        memDecQ m = memDecQ m' :=
    fun m m' h => memDecQ_congr fun x hx => h x (Or.inr hx)
  have hec : ∀ q ∈ a.supp, ∀ l, (ecK q l).ReadsOn {x | x.1 ∈ a.supp ∨ ∃ i, x.2 = dq i} :=
    fun q hq l => (ecK_reads q l).mono fun x hx => Or.inl (by rw [hx.1]; exact hq)
  have hv : ∀ q ∈ a.supp, ∀ l, (vK q l).ReadsOn {x | x.1 ∈ a.supp ∨ ∃ i, x.2 = dq i} :=
    fun q hq l => (vK_reads q l).mono fun x hx => Or.inl (by rw [hx]; exact hq)
  have hq1 : ∀ q : Q, a.supp = {q} → q ∈ a.supp := fun q h => by rw [h]; exact mem_singleton_self q
  cases a with
  | prep q =>
    simp only [segOp, segPrep]
    split_ifs
    · exact hv q (hq1 q rfl) t
    · exact hec q (hq1 q rfl) _
  | had q =>
    simp only [segOp, seg1]
    split_ifs
    · exact QK.readsOn_had _ _
    · exact hec q (hq1 q rfl) _
  | cx q q' =>
    simp only [segOp, segCx]
    split_ifs
    · exact QK.readsOn_cx _ _ _
    · exact hec q (by simp [QK.supp, QK.op, QOp.supp]) _
    · exact hec q' (by simp [QK.supp, QK.op, QOp.supp]) _
  | measZ q =>
    simp only [segOp, segMeas]
    split_ifs
    · exact QK.readsOn_measZ _ _
    · exact hv q (hq1 q rfl) _
    · exact QK.readsOn_pauli _ fun m m' h => by rw [hdec m m' h]
    · exact hec q (hq1 q rfl) _
  | measX q =>
    simp only [segOp, segMeas]
    split_ifs
    · exact QK.readsOn_measX _ _
    · exact hv q (hq1 q rfl) _
    · exact QK.readsOn_pauli _ fun m m' h => by rw [hdec m m' h]
    · exact hec q (hq1 q rfl) _
  | pauli q f =>
    simp only [segOp, seg1]
    split_ifs
    · exact QK.readsOn_pauli _ fun m m' h => by
        change f (memDecQ m) = f (memDecQ m')
        rw [hdec m m' h]
    · exact hec q (hq1 q rfl) _
  | phase q f =>
    simp only [segOp, seg1]
    split_ifs
    · exact QK.readsOn_phase _ fun m m' h => by
        rw [hdec m m' h]
    · exact hec q (hq1 q rfl) _
  | inj q =>
    simp only [segOp, segInj]
    split_ifs
    · exact iK_reads q t _
    · exact hec q (hq1 q rfl) _

/-- **The EC position of a segment is an EC location.** -/
theorem segOp_of_ecPos {a : QK Q} {t : ℕ} {x : Q × Fin 226} (h : ecPos a t = some x) :
    segOp a t = ecK x.1 x.2.val := by
  cases a with
  | prep q =>
    simp only [ecPos] at h
    split_ifs at h with hh
    cases h
    simp only [segOp, segPrep]
    rw [ite_eq_right (by omega)]
  | had q =>
    simp only [ecPos] at h
    split_ifs at h with hh
    cases h
    simp only [segOp, seg1]
    rw [ite_eq_right (by omega)]
  | cx q q' =>
    simp only [ecPos] at h
    split_ifs at h with hh hh'
    · cases h
      simp only [segOp, segCx]
      rw [ite_eq_right (by omega), ite_eq_left hh.2]
    · cases h
      simp only [segOp, segCx]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | measZ q =>
    simp only [ecPos] at h
    split_ifs at h with hh
    cases h
    simp only [segOp, segMeas]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  | measX q =>
    simp only [ecPos] at h
    split_ifs at h with hh
    cases h
    simp only [segOp, segMeas]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  | pauli q f =>
    simp only [ecPos] at h
    split_ifs at h with hh
    cases h
    simp only [segOp, seg1]
    rw [ite_eq_right (by omega)]
  | phase q f =>
    simp only [ecPos] at h
    split_ifs at h with hh
    cases h
    simp only [segOp, seg1]
    rw [ite_eq_right (by omega)]
  | inj q =>
    simp only [ecPos] at h
    split_ifs at h with hh
    cases h
    simp only [segOp, segInj]
    rw [ite_eq_right (by omega)]

/-- **The EC gadgets end the segments**: every position of a segment after an EC position is an
EC position. -/
theorem ecPos_some_of_le {a : QK Q} {t t' : ℕ} {x : Q × Fin 226} (h : ecPos a t = some x)
    (ht : t ≤ t') (ht' : t' < a.len) : ∃ x', ecPos a t' = some x' := by
  cases a with
  | cx q q' =>
    simp only [ecPos, QK.len] at h ht' ⊢
    split_ifs at h with hh hh'
    · by_cases h2 : t' < 233
      · exact ⟨_, dite_eq_left ⟨by omega, h2⟩⟩
      · rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, ht'⟩]
        exact ⟨_, rfl⟩
    · rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, ht'⟩]
      exact ⟨_, rfl⟩
  | _ =>
    simp only [ecPos, QK.len] at h ht' ⊢
    split_ifs at h with hh
    exact ⟨_, dite_eq_left ⟨by omega, ht'⟩⟩

end Footprints

/-! ### Commuting EC gadgets past the locations on other blocks -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

set_option synthInstance.maxSize 256

/-- **An EC location of the block `q` commutes with every location acting on other blocks** and
reading the block `q` at most on its data slots, in every realization of the compiled circuit
with block-local faults seeing the selected gate. -/
theorem commute_ecK {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F) {y₁ y₂ : Fin (A.nc + 2)}
    {q : Q} {l : ℕ} (h₁ : A.compile.kind y₁ = ecK q l)
    (hs : ∀ x ∈ (A.compile.kind y₂).supp, x.1 ≠ q)
    (hr : (A.compile.kind y₂).ReadsOn {x | x.1 ≠ q ∨ ∃ i, x.2 = dq i}) :
    Function.Commute (r.loc y₁).step (r.loc y₂).step := by
  refine A.compile.commute_loc_local r ?_ ?_ ?_
  · rw [disjoint_left]
    intro x hx hx'
    change x ∈ (A.compile.kind y₁).supp at hx
    rw [h₁] at hx
    exact hs x hx' (ecK_supp q l x hx)
  · rw [h₁]
    refine (ecK_reads q l).mono fun x hx => ?_
    simp only [Set.mem_ofPred_eq]
    intro hw
    exact hs x (QK.wr_subset_supp _ hw) hx.1
  · refine hr.mono fun x hx => ?_
    simp only [Set.mem_ofPred_eq]
    intro hw
    rw [h₁] at hw
    obtain ⟨h1, h2⟩ := ecK_wr q l x hw
    rcases hx with hx | ⟨i, hi⟩
    · exact hx h1
    · exact h2 i hi

/-- An EC location of the block `q` commutes with the locations of the segment of a location
not acting on `q`. -/
theorem commute_ecK_seg {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F) {y₁ : Fin (A.nc + 2)}
    {q : Q} {l : ℕ} (h₁ : A.compile.kind y₁ = ecK q l) {j : Fin (n + 2)}
    (t : Fin (A.kind j).len) (hq : q ∉ A.blk j) :
    Function.Commute (r.loc y₁).step (r.loc (A.locEq ⟨j, t⟩)).step := by
  refine A.commute_ecK r h₁ (fun x hx => ?_) ?_
  · rw [compile_kind] at hx
    exact fun h => hq (h ▸ segOp_supp _ _ x hx)
  · rw [compile_kind]
    exact (segOp_reads _ _).mono fun x hx => hx.imp (fun h h' => hq (h' ▸ h)) id

/-- EC locations of different blocks commute. -/
theorem commute_ecK_ecK {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F) {y₁ y₂ : Fin (A.nc + 2)}
    {q q' : Q} {l l' : ℕ} (h₁ : A.compile.kind y₁ = ecK q l) (h₂ : A.compile.kind y₂ = ecK q' l')
    (hq : q' ≠ q) : Function.Commute (r.loc y₁).step (r.loc y₂).step := by
  refine A.commute_ecK r h₁ (fun x hx => ?_) ?_
  · rw [h₂] at hx
    rw [ecK_supp q' l' x hx]
    exact hq
  · rw [h₂]
    exact (ecK_reads q' l').mono fun x hx => Or.inl (hx.1 ▸ hq)

/-! ### The compiled circuit regrouped into rectangles -/

/-- The length of the segment of the location `i`, `0` past the last location. -/
def lenN (A : QSpec Q n Out) (i : ℕ) : ℕ :=
  if h : i < n + 2 then (A.kind ⟨i, h⟩).len else 0

theorem off_eq_sum (j : Fin (n + 2)) : A.off j = ∑ i ∈ range j.val, A.lenN i := by
  rw [off, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lenN, dite_eq_left (by omega)]
  rfl

theorem off_add_len_le {j j' : Fin (n + 2)} (h : j < j') :
    A.off j + (A.kind j).len ≤ A.off j' := by
  rw [off_eq_sum, off_eq_sum]
  have h1 : A.lenN j.val = (A.kind j).len := by rw [lenN, dite_eq_left j.isLt]
  rw [← h1, ← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (range_subset_range.2 (Nat.succ_le_of_lt h))

/-- **The locations of the compiled circuit are in the order of the segments.** -/
theorem locEq_lt {p p' : Σ j : Fin (n + 2), Fin (A.kind j).len} (h : A.locEq p < A.locEq p') :
    p.1 ≤ p'.1 ∧ (p.1 = p'.1 → p.2.val < p'.2.val) := by
  have hv : A.off p.1 + p.2.val < A.off p'.1 + p'.2.val := by
    rw [← locEq_val, ← locEq_val]
    exact h
  obtain ⟨j, t⟩ := p
  obtain ⟨j', t'⟩ := p'
  refine ⟨le_of_not_gt fun hlt => ?_, fun he => ?_⟩
  · have h1 : A.off j' + (A.kind j').len ≤ A.off j := A.off_add_len_le hlt
    have h2 : t'.val < (A.kind j').len := t'.isLt
    have h3 : A.off j + t.val < A.off j' + t'.val := hv
    omega
  · simp only at he hv ⊢
    subst he
    omega

/-- **The rectangle of a position of a segment** for the truncation `cut` (Procedure 14.1: the
trailing EC gadget of the location `j` on the block `q` goes to the exRec of the next location on
`q` when `cut j q`): `2 j'` for an EC location of a link from `j` cut to its consumer `j'`, and
`2 j + 1` for the other locations of the segment of `j`. -/
noncomputable def tgt (cut : Fin (n + 2) → Q → Prop) [∀ j q, Decidable (cut j q)]
    (j : Fin (n + 2)) (t : ℕ) : ℕ :=
  match ecPos (A.kind j) t with
  | some x => if h : Layout.HasNext A.blk j.val x.1 ∧ cut j x.1 then
      2 * Layout.nextUse A.blk j.val x.1 h.1 else 2 * j.val + 1
  | none => 2 * j.val + 1

variable (cut : Fin (n + 2) → Q → Prop) [∀ j q, Decidable (cut j q)]

theorem tgt_cases (j : Fin (n + 2)) (t : ℕ) :
    A.tgt cut j t = 2 * j.val + 1 ∨ ∃ x, ecPos (A.kind j) t = some x ∧
      ∃ h : Layout.HasNext A.blk j.val x.1, cut j x.1 ∧
        A.tgt cut j t = 2 * Layout.nextUse A.blk j.val x.1 h := by
  unfold tgt
  rcases hx : ecPos (A.kind j) t with _ | x
  · exact Or.inl rfl
  · by_cases h : Layout.HasNext A.blk j.val x.1 ∧ cut j x.1
    · exact Or.inr ⟨x, rfl, h.1, h.2, by simp only [dite_eq_left h]⟩
    · exact Or.inl (by simp only [dite_eq_right h])

theorem tgt_of_ecPos {j : Fin (n + 2)} {t : ℕ} {x : Q × Fin 226}
    (hx : ecPos (A.kind j) t = some x) (h : Layout.HasNext A.blk j.val x.1 ∧ cut j x.1) :
    A.tgt cut j t = 2 * Layout.nextUse A.blk j.val x.1 h.1 := by
  unfold tgt
  rw [hx]
  simp only [dite_eq_left h]

theorem tgt_ge (j : Fin (n + 2)) (t : ℕ) : 2 * j.val + 1 ≤ A.tgt cut j t := by
  rcases A.tgt_cases cut j t with h | ⟨x, -, hn, -, h⟩
  · omega
  · have := (Layout.nextUse_spec A.blk j.val x.1 hn).1
    omega

theorem tgt_lt (j : Fin (n + 2)) (t : ℕ) : A.tgt cut j t < 2 * (n + 2) := by
  rcases A.tgt_cases cut j t with h | ⟨x, -, hn, -, h⟩
  · omega
  · have := Layout.nextUse_lt A.blk j.val x.1 hn
    omega

/-- The rectangle of a location of the compiled circuit. -/
noncomputable def rkey (y : Fin (A.nc + 2)) : ℕ :=
  A.tgt cut (A.locEq.symm y).1 (A.locEq.symm y).2

theorem nextUse_congr {v : ℕ} {b b' : Q} (h : b = b') (hb : Layout.HasNext A.blk v b)
    (hb' : Layout.HasNext A.blk v b') :
    Layout.nextUse A.blk v b hb = Layout.nextUse A.blk v b' hb' := by
  subst h
  rfl

/-- **The inversions of the regrouping commute**: if a location `p` of the compiled circuit comes
before `p'` but its rectangle comes after, `p` is an EC location of a link from `j` cut to its
consumer `c`, and `p'` is a location of a segment between `j` and `c` acting on other blocks, or
an EC location of another block of the segment of `j`. -/
theorem commute_of_tgt {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F)
    (p p' : Σ j : Fin (n + 2), Fin (A.kind j).len) (hlt : A.locEq p < A.locEq p')
    (hk : A.tgt cut p'.1 p'.2 < A.tgt cut p.1 p.2) :
    Function.Commute (r.loc (A.locEq p)).step (r.loc (A.locEq p')).step := by
  obtain ⟨j, t⟩ := p
  obtain ⟨j', t'⟩ := p'
  obtain ⟨hjj, htt⟩ := A.locEq_lt hlt
  simp only at hjj htt hk
  have hge := A.tgt_ge cut j' t'
  rcases A.tgt_cases cut j t with h | ⟨x, hx, hn, hc, h⟩
  · have : j.val ≤ j'.val := hjj
    omega
  · have hkind : A.compile.kind (A.locEq ⟨j, t⟩) = ecK x.1 x.2.val :=
      (compile_kind A j t).trans (segOp_of_ecPos hx)
    have hj'c : j'.val < Layout.nextUse A.blk j.val x.1 hn := by omega
    rcases lt_or_eq_of_le hjj with hlt' | heq
    · have hq : x.1 ∉ A.blk j' :=
        Layout.notMem_of_lt_nextUse A.blk j.val x.1 hn hlt' hj'c j'.isLt
      exact A.commute_ecK_seg r hkind t' hq
    · subst heq
      obtain ⟨x', hx'⟩ := ecPos_some_of_le hx (htt rfl).le t'.isLt
      have hkind' : A.compile.kind (A.locEq ⟨j, t'⟩) = ecK x'.1 x'.2.val :=
        (compile_kind A j t').trans (segOp_of_ecPos hx')
      by_cases hq : x'.1 = x.1
      · exfalso
        have hn' : Layout.HasNext A.blk j.val x'.1 ∧ cut j x'.1 := hq ▸ ⟨hn, hc⟩
        rw [A.tgt_of_ecPos cut hx' hn', A.nextUse_congr hq hn'.1 hn, h] at hk
        exact lt_irrefl _ hk
      · exact A.commute_ecK_ecK r hkind hkind' hq

/-- **The locations of the rectangle of `j`** for the truncation `cut`, in time order: the cut
trailing EC gadgets of the links entering `j`, then the segment of `j` without its cut trailing
EC gadgets. -/
noncomputable def rectL (j : ℕ) : List (Fin (A.nc + 2)) :=
  (List.finRange (A.nc + 2)).filter fun y => A.rkey cut y / 2 = j

/-- **Lemma 14.5, the reordering step: the compiled circuit, regrouped into rectangles.** In
every realization of the compiled circuit with block-local faults seeing the selected gate, and
for every truncation `cut`, the final classical-quantum state is obtained by applying the
rectangles `rectL cut j` of `j = 0, 1, …, n + 1` in this order, each in time order. The EC
gadgets moved past locations on other blocks commute with them: they act on their block and its
environments only, and read and write record slots of their block that the other locations
neither write nor read. -/
theorem state_eq_listComp_rect {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin (A.nc + 2))} (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F) :
    r.toViewRealization.toRealization.state (A.nc + 2) =
      listComp (fun j => listComp (fun y => (r.loc y).step) (A.rectL cut j)) (List.range (n + 2))
        (r.toViewRealization.toRealization.state 0) := by
  have hloc : (fun i => (r.toViewRealization.toRealization.locN i).step) ∘ Fin.val =
      fun y : Fin (A.nc + 2) => (r.loc y).step := by
    funext y
    simp only [Function.comp, CMCircuit.Realization.locN, dite_eq_left y.isLt]
    rfl
  have h0 : r.toViewRealization.toRealization.state 0 =
      Pi.single r.toViewRealization.toRealization.mr0
        r.toViewRealization.toRealization.initState := CKFam.step_one _
  rw [h0, CMCircuit.Realization.state, CKFam.step_chain_eq_listComp, ← List.range_eq_range',
    ← List.map_coe_finRange_eq_range, listComp_map, hloc]
  have hc : ∀ a b : Fin (A.nc + 2), a < b → A.rkey cut b / 2 < A.rkey cut a / 2 →
      Function.Commute (r.loc a).step (r.loc b).step := fun a b hab hba => by
    have := A.commute_of_tgt cut r (A.locEq.symm a) (A.locEq.symm b)
      (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hab)
      (by change A.rkey cut b < A.rkey cut a; omega)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact congrFun (listComp_finRange_regroup _ (fun y => A.rkey cut y / 2)
    (fun y => by have := A.tgt_lt cut (A.locEq.symm y).1 (A.locEq.symm y).2; unfold rkey; omega)
    hc) _

end QSpec

end MemTower

end HilbertMB
